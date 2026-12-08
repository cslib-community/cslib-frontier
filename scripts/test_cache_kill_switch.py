"""Unit tests for scripts/cache/kill-switch/main.py."""

from __future__ import annotations

import base64
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import types
from types import SimpleNamespace
import unittest
from unittest.mock import MagicMock, patch

REPO = Path(__file__).resolve().parents[1]
KILL_SWITCH_PATH = REPO / "scripts/cache/kill-switch/main.py"


def _load_kill_switch():
    spec = importlib.util.spec_from_file_location("cache_kill_switch_main", KILL_SWITCH_PATH)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


kill_switch = _load_kill_switch()


class KillSwitchTests(unittest.TestCase):
    def test_should_stop_valid_budget_notifications(self) -> None:
        self.assertFalse(kill_switch.should_stop({"costAmount": 10, "budgetAmount": 100}))
        self.assertTrue(kill_switch.should_stop({"costAmount": 100, "budgetAmount": 100}))
        self.assertTrue(kill_switch.should_stop({"costAmount": 125.5, "budgetAmount": 100.0}))
        self.assertTrue(kill_switch.should_stop({"costAmount": "100.01", "budgetAmount": "100"}))
        self.assertFalse(kill_switch.should_stop({"costAmount": "99.99", "budgetAmount": "100"}))

    def test_should_stop_valid_incident_notifications(self) -> None:
        self.assertTrue(kill_switch.should_stop({"incident": {"state": "open"}}))
        self.assertFalse(kill_switch.should_stop({"incident": {"state": "closed"}}))
        self.assertFalse(kill_switch.should_stop({"incident": {}}))
        self.assertFalse(kill_switch.should_stop({}))

    def test_should_stop_malformed_and_null_payloads_fail_safely(self) -> None:
        malformed = [
            None,
            [],
            "open",
            123,
            {"incident": None},
            {"incident": "open"},
            {"incident": ["open"]},
            {"incident": 1},
            {"costAmount": None, "budgetAmount": 100},
            {"costAmount": 50, "budgetAmount": None},
            {"costAmount": None, "budgetAmount": None},
            {"costAmount": "not-a-number", "budgetAmount": 100},
            {"costAmount": 50, "budgetAmount": "bad"},
            {"costAmount": True, "budgetAmount": 1},
            {"costAmount": 1, "budgetAmount": False},
            {"costAmount": "nan", "budgetAmount": 100},
            {"costAmount": 100, "budgetAmount": "nan"},
            {"costAmount": "inf", "budgetAmount": 100},
            {"costAmount": "1e999", "budgetAmount": 100},
            {"costAmount": 10**400, "budgetAmount": 100},
            {"costAmount": {}, "budgetAmount": []},
        ]
        for payload in malformed:
            with self.subTest(payload=payload):
                self.assertFalse(kill_switch.should_stop(payload))

    def test_should_stop_open_incident_still_triggers_alongside_null_budget(self) -> None:
        self.assertTrue(
            kill_switch.should_stop({
                "costAmount": None,
                "budgetAmount": None,
                "incident": {"state": "open"},
            })
        )

    def test_handle_removes_all_users_and_ignores_null_incident(self) -> None:
        def make_event(payload: object) -> SimpleNamespace:
            encoded = base64.b64encode(json.dumps(payload).encode("utf-8")).decode("ascii")
            return SimpleNamespace(data={"message": {"data": encoded}})

        fake_storage = MagicMock()
        bucket = fake_storage.Client.return_value.bucket.return_value
        policy = SimpleNamespace(
            bindings=[
                {"role": "roles/storage.objectViewer", "members": {"allUsers"}},
                {"role": "roles/storage.objectAdmin", "members": {"serviceAccount:w@p.iam.gserviceaccount.com", "allUsers"}},
            ]
        )
        bucket.get_iam_policy.return_value = policy

        buf = io.StringIO()
        with patch.object(kill_switch, "storage", fake_storage), \
             patch.object(kill_switch, "BUCKET", "test-bucket"), \
             contextlib.redirect_stdout(buf):
            # Null incident payload must not crash or touch GCS.
            kill_switch.handle(make_event({"incident": None}))
            fake_storage.Client.assert_not_called()

            # Budget exceeded removes allUsers and drops empty bindings.
            kill_switch.handle(make_event({"costAmount": 100, "budgetAmount": 100}))
            fake_storage.Client.return_value.bucket.assert_called_once_with("test-bucket")
            bucket.set_iam_policy.assert_called_once_with(policy)
            self.assertEqual(
                policy.bindings,
                [{"role": "roles/storage.objectAdmin", "members": {"serviceAccount:w@p.iam.gserviceaccount.com"}}],
            )
        self.assertIn("Removed public read from gs://test-bucket", buf.getvalue())

    def test_import_survives_partial_google_cloud_namespace_package(self) -> None:
        google_ns = types.ModuleType("google")
        google_ns.__path__ = []
        cloud_ns = types.ModuleType("google.cloud")
        cloud_ns.__path__ = []
        with patch.dict(sys.modules, {"google": google_ns, "google.cloud": cloud_ns}):
            sys.modules.pop("google.cloud.storage", None)
            reloaded = _load_kill_switch()
        self.assertIsNone(reloaded.storage)
        self.assertFalse(reloaded.should_stop({"incident": None}))
        self.assertTrue(reloaded.should_stop({"costAmount": 10, "budgetAmount": 10}))


if __name__ == "__main__":
    unittest.main()
