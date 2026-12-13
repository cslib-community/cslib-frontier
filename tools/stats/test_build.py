# Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Christian Reitwiessner
"""Integration tests use real Git snapshots and the pinned Tokei when available."""
import datetime as dt
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import build


class HistoryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.repo = self.root / 'repo'
        self.repo.mkdir()
        self.git('init', '-q')
        self.git('config', 'user.email', 'test@example.invalid')
        self.git('config', 'user.name', 'Stats Test')

    def git(self, *args, env=None):
        return subprocess.check_output(['git','-C',str(self.repo),*args], env=env).decode().strip()

    def commit(self, date):
        self.git('add', '.')
        env = {**os.environ, 'GIT_AUTHOR_DATE':date, 'GIT_COMMITTER_DATE':date}
        self.git('commit', '-qm', date, env=env)
        return self.git('rev-parse', 'HEAD')

    def test_rename_quiet_days_and_clock_skew(self):
        (self.repo / 'Complexity').mkdir()
        (self.repo / 'Complexity/A.lean').write_text('-- comment\ndef x := 1\n\n')
        first = self.commit('2026-01-01T12:00:00Z')
        self.git('mv','Complexity','CslibFrontier')
        second = self.commit('2026-01-03T12:00:00Z')
        rows = build.daily_snapshots(self.repo,'HEAD',dt.date(2026,1,4))
        self.assertEqual([sha for _,sha in rows], [first,first,second,second])
        (self.repo / 'z.lean').write_text('def z := 2\n')
        third = self.commit('2026-01-02T18:00:00Z')
        # Ancestry order, not sorted commit clocks, determines each day's last ancestor.
        self.assertEqual(build.daily_snapshots(self.repo,'HEAD',dt.date(2026,1,3))[-1][1],third)

    def test_category_rename_and_fallback(self):
        config = json.loads((build.HERE / 'config.json').read_text())['categories']
        for path in ['Complexity/A.lean','CslibFrontier/A.lean','CslibFrontier.lean']:
            self.assertEqual(build.category(path,config),'library')
        self.assertEqual(build.category('guide/Main.lean',config),'other')
        self.assertEqual(build.category('abstracts/Test.lean',config),'results')

    def test_real_counts_cache_and_exports(self):
        tokei = os.environ.get('TOKEI') or shutil.which('tokei')
        if not tokei:
            self.skipTest('Set TOKEI to the pinned Tokei 12.1.2 executable')
        (self.repo / 'Complexity').mkdir()
        (self.repo / 'Complexity/A.lean').write_text('-- comment\ndef x := 1\n\n/- block\n   comment -/\n')
        sha = self.commit('2026-01-01T12:00:00Z')
        # Untracked source and symlinks must never be counted.
        (self.repo / 'untracked.lean').write_text('def ignored := 0\n')
        (self.repo / 'link.lean').symlink_to('Complexity/A.lean')
        sha = self.commit('2026-01-02T12:00:00Z')
        (self.repo / 'untracked2.lean').write_text('def ignored := 0\n')
        config = json.loads((build.HERE / 'config.json').read_text())
        output, cache = self.root / 'site', self.root / 'cache'
        build.build(self.repo,'HEAD',dt.date(2026,1,3),tokei,config,cache,output)
        data = json.loads((output/'data.json').read_text())
        counts = data['snapshots'][0]['categories']['library']
        self.assertEqual(counts,dict(code=1,comments=3,blanks=1,files=1))
        self.assertEqual(data['snapshots'][-1]['categories']['other']['files'],1)
        self.assertEqual(data['head'],sha)
        self.assertIn('date,commit,category,code,comments,blanks,files', (output/'data.csv').read_text())
        with patch.object(build,'count_snapshot',side_effect=AssertionError('Cache missed')):
            build.build(self.repo,'HEAD',dt.date(2026,1,3),tokei,config,cache,output)
        changed = {**config,'extra':'invalidate-cache'}
        with patch.object(build,'count_snapshot',side_effect=RuntimeError('New fingerprint')):
            with self.assertRaisesRegex(RuntimeError,'New fingerprint'):
                build.build(self.repo,'HEAD',dt.date(2026,1,3),tokei,changed,cache,output)

    def test_epoch_zero_clamping_and_atomic_csv_write(self):
        # A skewed 1970-01-01 commit alongside 2026 commits must not emit 20,796 duplicate rows.
        ts_2026 = int(dt.datetime(2026, 12, 1, 12, 0, tzinfo=dt.timezone.utc).timestamp())
        raw = f"0 {'0' * 40}\n{ts_2026} {'1' * 40}\n".encode()
        with patch.object(build, 'git', return_value=raw):
            rows = build.daily_snapshots(self.repo, 'HEAD', dt.date(2026, 12, 8))
        self.assertEqual(len(rows), 8)
        self.assertEqual(rows[0], ('2026-12-01', '1' * 40))
        self.assertEqual(rows[-1], ('2026-12-08', '1' * 40))

        # Epoch-0-only history emits a single snapshot at `until` rather than 20,796 duplicates.
        with patch.object(build, 'git', return_value=f"0 {'0' * 40}\n".encode()):
            only_epoch = build.daily_snapshots(self.repo, 'HEAD', dt.date(2026, 12, 8))
        self.assertEqual(only_epoch, [('2026-12-08', '0' * 40)])

        # Atomic data.csv write preserves existing file and cleans temp files if os.replace fails.
        output = self.root / 'atomic_site'
        output.mkdir()
        (output / 'data.csv').write_text('sentinel\n')
        config = json.loads((build.HERE / 'config.json').read_text())
        real_replace = os.replace

        def fail_on_csv(src, dst):
            if Path(dst).name == 'data.csv':
                raise OSError('simulated csv replace failure')
            return real_replace(src, dst)

        with patch.object(build.subprocess, 'check_output', return_value='tokei 12.1.2\n'), \
             patch.object(build, 'git', side_effect=[b'false\n', f"{ts_2026} {'1' * 40}\n".encode(), b'1' * 40 + b'\n']), \
             patch.object(build, 'count_snapshot', return_value={c['id']: dict.fromkeys(build.METRICS, 1) for c in config['categories']}), \
             patch.object(build.os, 'replace', side_effect=fail_on_csv):
            with self.assertRaises(OSError):
                build.build(self.repo, 'HEAD', dt.date(2026, 12, 1), 'tokei', config, self.root / 'c2', output)
        self.assertEqual((output / 'data.csv').read_text(), 'sentinel\n')
        self.assertFalse([p for p in output.iterdir() if p.suffix == '.tmp'])


if __name__ == '__main__':
    unittest.main()
