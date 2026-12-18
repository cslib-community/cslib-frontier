"""Unit tests for scripts/check_negative_witnesses.py."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_negative_witnesses as cnw  # noqa: E402

HEADER = (
    "module\n"
    "-- upstream: candidate\n"
    "public import CslibFrontier.Crypto.Game\n"
    "public section\n"
    "namespace Cslib.Crypto.Demo\n\n"
)


class NegativeWitnessesTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="negative-witnesses-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.write(
            "CslibFrontier/Crypto/Legacy/Old.lean",
            HEADER
            + "def legacyUnwitnessedGame : Game := PMF.pure false\n"
            + "end Cslib.Crypto.Demo\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.base_sha = self.git("rev-parse", "HEAD").strip()

    def git(self, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=self.root, text=True)

    def write(self, rel: str, text: str) -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def run_main(self, *args: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = cnw.main(["--root", str(self.root), *args])
        return code, out.getvalue(), err.getvalue()

    def test_unchanged_and_renamed_legacy_games_are_grandfathered(self) -> None:
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("passed", out)

        self.git("mv", "CslibFrontier/Crypto/Legacy/Old.lean", "CslibFrontier/Crypto/Legacy/Moved.lean")
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))

    def test_unwitnessed_new_game_fails_and_direct_attacks_pass(self) -> None:
        self.write(
            "CslibFrontier/Crypto/NewScheme/Security.lean",
            HEADER
            + "def toyForgingGame (adv : Nat) : Game := PMF.pure false\n"
            + "-- Reduction upper bound with `0 < n` hypothesis and `=> 0` lambda must NOT satisfy check!\n"
            + "theorem toyForgingGame_le (hn : 0 < n) :\n"
            + "    Game.succProbability (toyForgingGame n) ≤ Game.succProbability (otherGame n) := rfl\n"
            + "theorem toyForgingGame_zero_collapse :\n"
            + "    Game.SuccWithin (fun a _ => toyForgingGame a) Within (fun _ _ => 0) := rfl\n"
            + "theorem toyForgingGame_sorry : Game.succProbability (toyForgingGame 0) = 1 := by sorry\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("toyForgingGame", err)

        # Each checked attack form satisfies the check.
        attack_theorems = [
            "theorem attack_eq_one : Game.succProbability (toyForgingGame 0) = 1 := rfl",
            "theorem attack_gt_zero : Game.succProbability (toyForgingGame 0) > 0 := rfl",
            "theorem attack_lt_zero : 0 < Game.advantage (toyForgingGame 0) (PMF.pure false) := rfl",
            "theorem attack_ne_zero : Game.succProbability (toyForgingGame 0) ≠ 0 := rfl",
            "theorem attack_lower : 1 / 2 ≤ Game.advantage (toyForgingGame 0) (PMF.pure false) := rfl",
            "theorem attack_pure : toyForgingGame 0 = PMF.pure true := rfl",
            "private example : Game.succProbability (toyForgingGame 0) = 1 := rfl",
        ]
        for thm in attack_theorems:
            with self.subTest(thm=thm):
                self.write(
                    "CslibFrontier/Crypto/NewScheme/Security.lean",
                    HEADER
                    + "def toyForgingGame (adv : Nat) : Game := PMF.pure false\n"
                    + thm + "\n"
                    + "end Cslib.Crypto.Demo\n",
                )
                code, out, err = self.run_main("--base", self.base_sha)
                self.assertEqual((code, err), (0, ""))
                self.assertIn("passed", out)

    def test_linked_predicate_refutation_in_test_file_passes_and_unrelated_test_rejected(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Alpha/Security.lean",
            "module\n"
            "public section\n"
            "namespace Cslib.Crypto.Alpha\n"
            "def realExperiment (x : Nat) : Experiment := pure true\n"
            "def AlphaSecure (s : Nat) : Prop := Game.Indistinguishable (fun _ => ProbComp.eval (realExperiment s)) (fun _ => PMF.pure false)\n"
            "end Cslib.Crypto.Alpha\n",
        )
        # Unrelated test file mentioning a generic `realExperiment` without importing Alpha must NOT satisfy Alpha.
        self.write(
            "CslibFrontierTests/Crypto/Unrelated.lean",
            "module\n"
            "import CslibFrontier.Crypto.Beta.Security\n"
            "theorem unrelated_eq_one : Game.succProbability (ProbComp.eval (realExperiment 0)) = 1 := rfl\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("Cslib.Crypto.Alpha.realExperiment", err)

        # Adding a test file importing Alpha and refuting AlphaSecure satisfies the check.
        self.write(
            "CslibFrontierTests/Crypto/AlphaSecurity.lean",
            "module\n"
            "import CslibFrontier.Crypto.Alpha.Security\n"
            "open Cslib.Crypto.Alpha\n"
            "theorem not_alphaSecure_zero : ¬ AlphaSecure 0 := by intro h; exact h\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("passed", out)

    def test_annotations_verified_refs_and_exemptions(self) -> None:
        self.write(
            "CslibFrontierTests/Crypto/RefTest.lean",
            "module\n"
            "theorem checked_attack : True := trivial\n"
            "theorem sorry_attack : True := by sorry\n",
        )
        # Valid reference passes.
        self.write(
            "CslibFrontier/Crypto/RefDemo/Security.lean",
            HEADER
            + "-- negative-witness: CslibFrontierTests/Crypto/RefTest.lean checked_attack\n"
            + "def annotatedGame : Game := PMF.pure false\n"
            + "-- negative-witness: exempt (paired ideal world witnessed via real game)\n"
            + "def idealGame : Game := PMF.pure false\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("passed", out)

        # Reference pointing to a sorry-ed theorem or missing theorem fails.
        self.write(
            "CslibFrontier/Crypto/RefDemo/Security.lean",
            HEADER
            + "-- negative-witness: CslibFrontierTests/Crypto/RefTest.lean sorry_attack\n"
            + "def badRefGame : Game := PMF.pure false\n"
            + "-- negative-witness: exempt ()\n"
            + "def emptyExemptGame : Game := PMF.pure false\n"
            + "def decoy : String := \"-- negative-witness: exempt (inside string)\"\n"
            + "def stringDecoyGame : Game := PMF.pure false\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("invalid_ref", err)
        self.assertIn("badRefGame", err)
        self.assertIn("emptyExemptGame", err)
        self.assertIn("stringDecoyGame", err)

    def test_ignores_non_game_helpers_private_defs_and_game_framework(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Game/Helper.lean",
            HEADER + "def helperGame : Game := PMF.pure false\nend Cslib.Crypto.Demo\n",
        )
        self.write(
            "CslibFrontier/Crypto/NonGames/Helpers.lean",
            HEADER
            + "private def privateGame : Game := PMF.pure false\n"
            + "def myDistinguisher : Experiment := pure true\n"
            + "def myAdversary : Experiment := pure true\n"
            + "def myGameRounds : ℕ := 4\n"
            + "def myGameType : Type := Bool\n"
            + "namespace Internal\n"
            + "def internalGame : Game := PMF.pure false\n"
            + "end Internal\n"
            + "end Cslib.Crypto.Demo\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("0 new game(s)", out)

    def test_report_and_json_modes(self) -> None:
        code, out, err = self.run_main("--report")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("1 game(s)", out)
        self.assertIn("1 missing", out)

        code, out, err = self.run_main("--report", "--json")
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual(payload["tool"], "check_negative_witnesses")
        self.assertEqual(payload["summary"]["games_checked"], 1)
        self.assertEqual(payload["summary"]["missing"], 1)
        self.assertFalse(payload["summary"]["ok"])

        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertIn("legacyUnwitnessedGame", err)


if __name__ == "__main__":
    unittest.main()
