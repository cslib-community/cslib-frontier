"""Tests for `.lake` on the `main` runner's cache volume (#12122)."""

import io
import json
from pathlib import Path
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest import mock

from scripts.ci import lake_volume
from scripts.test_full_check import job_steps

ROOT = Path(__file__).resolve().parents[1]
KEY = "lake-packages-0-Linux-X64-toolchain-manifest"


class LakeVolumeTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.volume = Path(temporary.name) / "cache"
        self.volume.mkdir()
        self.workspace = Path(temporary.name) / "workspace"
        self.workspace.mkdir()
        self.directory = self.volume / "cslib-frontier-lake" / KEY
        self.mounts = []

    def env(self, key=KEY, sha="aaa", run="1", **extra):
        return {"NSC_CACHE_PATH": str(self.volume), "GITHUB_WORKSPACE": str(self.workspace),
                "LAKE_VOLUME_KEY": key, "LAKE_VOLUME_MIN_FREE_GIB": "0", "GITHUB_SHA": sha,
                "GITHUB_RUN_ID": run, "GITHUB_RUN_ATTEMPT": "1", **extra}

    def attach(self, now=1000.0, **arguments):
        return lake_volume.attach(self.env(**arguments), now,
                                  mount=lambda source, target: self.mounts.append((source, target)))

    def test_a_sealed_copy_is_a_hit_for_the_next_job_and_loses_its_marker_until_resealed(self):
        first = self.attach()
        self.assertEqual((first["attached"], first["hit"], first["marker"]), (True, False, None))
        self.assertEqual(self.mounts, [(self.directory / "lake",
                                        self.workspace.resolve() / ".lake")])
        self.assertEqual(first["lake_cache_dir"],
                         str(self.workspace.resolve() / ".lake/artifact-cache"))
        (self.directory / "lake/build").mkdir()
        self.assertTrue(lake_volume.seal(self.env(), 1000.0)["sealed"])
        second = self.attach(now=1090.0, sha="bbb", run="2")
        self.assertEqual((second["attached"], second["hit"]), (True, True))
        self.assertEqual(second["marker"], {"sha": "aaa", "run": "1-1", "age_s": 90})
        self.assertTrue((self.directory / "lake/build").is_dir())
        # The second job did not seal, so the third starts from an empty directory.
        third = self.attach(now=1100.0)
        self.assertEqual((third["attached"], third["hit"]), (True, False))
        self.assertEqual(list((self.directory / "lake").iterdir()), [])

    def test_attach_removes_other_keys_the_probe_directory_and_the_artifact_cache(self):
        self.attach()
        (self.directory / "lake/artifact-cache").mkdir()
        (self.directory / "lake/artifact-cache/blob").write_text("x")
        lake_volume.seal(self.env(), 1000.0)
        other = self.volume / "cslib-frontier-lake" / "lake-packages-0-Linux-X64-old-old"
        (other / "lake").mkdir(parents=True)
        (self.volume / "cslib-frontier-probe/merge-group").mkdir(parents=True)
        (self.volume / "unrelated").mkdir()
        self.assertTrue(self.attach()["hit"])
        self.assertEqual(sorted(p.name for p in self.volume.iterdir()),
                         ["cslib-frontier-lake", "unrelated"])
        self.assertEqual([p.name for p in self.directory.parent.iterdir()], [KEY])
        self.assertFalse((self.directory / "lake/artifact-cache").exists())

    def test_a_changed_key_is_a_miss(self):
        self.attach()
        lake_volume.seal(self.env(), 1000.0)
        result = self.attach(key="lake-packages-0-Linux-X64-new-new")
        self.assertEqual((result["attached"], result["hit"]), (True, False))
        self.assertFalse(self.directory.exists())

    def test_no_volume_no_key_or_an_unsafe_key_attaches_nothing(self):
        for arguments in ({"key": ""}, {"key": "../escape"}, {"key": ".hidden"},
                          {"NSC_CACHE_PATH": str(self.volume / "absent")}):
            with self.subTest(arguments=arguments):
                result = self.attach(**arguments)
                self.assertEqual((result["attached"], result["hit"]), (False, False))
                self.assertEqual(lake_volume.seal(self.env(**arguments), 1000.0),
                                 {"sealed": False})
        self.assertEqual((self.mounts, list(self.volume.iterdir())), ([], []))

    def test_low_free_space_leaves_a_sealed_copy_alone_and_attaches_nothing(self):
        self.attach()
        lake_volume.seal(self.env(), 1000.0)
        self.mounts.clear()
        result = self.attach(LAKE_VOLUME_MIN_FREE_GIB="1000000")
        self.assertEqual((result["attached"], result["hit"], result["low_space"]),
                         (False, False, True))
        self.assertEqual(self.mounts, [])
        self.assertTrue((self.directory / lake_volume.MARKER).is_file())

    def test_a_nonempty_dot_lake_is_not_mounted_over(self):
        (self.workspace / ".lake/build").mkdir(parents=True)
        self.assertFalse(self.attach()["attached"])
        self.assertEqual(self.mounts, [])

    def test_main_exits_zero_and_exports_only_after_an_attach(self):
        with tempfile.TemporaryDirectory() as temporary:
            files = {name: Path(temporary) / name
                     for name in ("GITHUB_ENV", "GITHUB_OUTPUT", "GITHUB_STEP_SUMMARY")}
            environment = {name: str(path) for name, path in files.items()}
            for patched, expected in (
                    ({"side_effect": RuntimeError("boom")}, None),
                    ({"return_value": {"attached": True, "hit": True, "marker": None,
                                       "lake_cache_dir": "/w/.lake/artifact-cache"}},
                     ("LAKE_CACHE_DIR=/w/.lake/artifact-cache\n", "attached=true\nhit=true\n"))):
                output = io.StringIO()
                with mock.patch.object(lake_volume, "attach", **patched), \
                        mock.patch.object(lake_volume.sys, "argv", ["lake_volume.py", "attach"]), \
                        mock.patch.dict("os.environ", environment, clear=True), \
                        redirect_stdout(output):
                    self.assertEqual(lake_volume.main(), 0)
                line, = output.getvalue().splitlines()
                result = json.loads(line.removeprefix("LAKE_VOLUME "))
                if expected is None:
                    self.assertIn("boom", result["error"])
                    self.assertFalse(files["GITHUB_ENV"].exists())
                    self.assertFalse(files["GITHUB_OUTPUT"].exists())
                else:
                    self.assertEqual((files["GITHUB_ENV"].read_text(),
                                      files["GITHUB_OUTPUT"].read_text()), expected)


class WorkflowTests(unittest.TestCase):
    MAIN = "github.event_name == 'push' && github.ref == 'refs/heads/main'"

    def setUp(self):
        text = (ROOT / ".github/workflows/lean_action_ci.yml").read_text()
        self.steps = job_steps(text, "lean-checks")
        self.names = [step.get("name") for step in self.steps]

    def step(self, name):
        return self.steps[self.names.index(name)]

    def test_only_main_pushes_attach_the_volume_and_the_steps_cannot_fail_the_job(self):
        attach = self.step("Attach .lake from the runner's cache volume")
        seal = self.step("Mark .lake on the cache volume complete")
        self.assertEqual(attach.get("id"), "lake-volume")
        self.assertEqual(
            attach["if"],
            "vars.LAKE_CACHE_VOLUME == 'main' && " + self.MAIN + " && "
            "vars.DISABLE_CACHE_RESTORE != 'true' && vars.DISABLE_CACHE_RESTORE != '1'")
        self.assertTrue(seal["if"].startswith(
            "steps.lake-volume.outputs.attached == 'true' && "
            "(steps.build.outcome == 'success' || steps.build-fail-fast.outcome == 'success') &&"))
        for step in (attach, seal):
            self.assertEqual(step["continue-on-error"], "true")
        packages = self.step("Restore .lake/packages from the Actions cache")
        key = packages["with"].splitlines()[1].removeprefix("key: ")
        for step in (attach, seal):
            self.assertIn(f"LAKE_VOLUME_KEY: {key}", step["env"])

    def test_the_volume_is_attached_before_any_restore_and_sealed_after_the_last_save(self):
        attach = self.names.index("Attach .lake from the runner's cache volume")
        seal = self.names.index("Mark .lake on the cache volume complete")
        self.assertLess(attach, self.names.index("Restore .lake/packages from the Actions cache"))
        self.assertLess(self.names.index("Save .lake/build to the Actions cache"), seal)
        self.assertNotIn("Probe the runner's cache volume", self.names)


if __name__ == "__main__":
    unittest.main()
