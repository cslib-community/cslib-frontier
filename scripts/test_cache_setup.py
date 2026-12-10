"""Tests for scripts/cache/setup-gcs.sh, run against a `gcloud` that only records its calls."""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
SCRIPT = REPO / "scripts/cache/setup-gcs.sh"
FAKE_GCLOUD = r"""#!/usr/bin/env bash
# Nothing exists yet, so every step creates its resources, unless FAKE_BUCKET says that the
# bucket exists (`exists`) or that asking about it is refused (`denied`, with a message that
# happens to contain "404" and "not found"). FAKE_POLICY is the bucket's IAM policy,
# FAKE_POLICY_FAILS makes reading it fail, and FAKE_CREATE_FAILS makes creating the bucket fail,
# as it does when the bucket exists.
printf 'gcloud %s\n' "$*" >> "$FAKE_LOG"
for arg in "$@"; do
  case "$arg" in --policy-from-file=*|--lifecycle-file=*) cat "${arg#*=}" >> "$FAKE_LOG" ;; esac
done
case "$*" in
  *"get-iam-policy"*)
    [ -z "${FAKE_POLICY_FAILS:-}" ] || { echo "ERROR: 403 storage.buckets.getIamPolicy" >&2; exit 1; }
    printf '%s' "${FAKE_POLICY:-}" ;;
  *"storage buckets describe"*)
    case "${FAKE_BUCKET:-}" in
      exists) echo bucket; exit 0 ;;
      denied) echo "ERROR: 403 no storage.buckets.get access to gs://not-found-404-cache" >&2; exit 1 ;;
      *) echo "ERROR: (gcloud.storage.buckets.describe) gs://bucket not found: 404." >&2; exit 1 ;;
    esac ;;
  *"storage buckets create"*)
    [ -z "${FAKE_CREATE_FAILS:-}" ] || { echo "ERROR: 409 the bucket already exists" >&2; exit 1; }
    ;;
  *"projects describe"*"--format"*) echo 123456789 ;;
  *describe*) exit 1 ;;
  *"channels list"*) ;;
  *"channels create"*) echo "projects/p/notificationChannels/$1$4" ;;
esac
exit 0
"""


@unittest.skipUnless(os.name == "posix" and shutil.which("bash"), "needs bash")
class SetupTests(unittest.TestCase):
    def run_refused(self, *steps: str, **settings: str) -> tuple[str, str]:
        """Run the script expecting exit status 2; return the recorded calls and its stderr."""
        with tempfile.TemporaryDirectory() as directory:
            fake = Path(directory) / "gcloud"
            fake.write_text(FAKE_GCLOUD)
            fake.chmod(0o755)
            log = Path(directory) / "log"
            env = {key: value for key, value in os.environ.items()
                   if key not in {"PROFILE", "BUCKET", "BUMP_BUCKET", "REGION", "BUDGET_USD",
                                  "EGRESS_ALERT_GB"}}
            env.update(PATH=directory + os.pathsep + env["PATH"], FAKE_LOG=str(log),
                       PROJECT="proj", **settings)
            result = subprocess.run(["bash", str(SCRIPT), *steps], env=env,
                                    capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 2, result.stderr)
            return (log.read_text() if log.exists() else ""), result.stderr

    def run_setup(self, *steps: str, **settings: str) -> tuple[str, str]:
        with tempfile.TemporaryDirectory() as directory:
            fake = Path(directory) / "gcloud"
            fake.write_text(FAKE_GCLOUD)
            fake.chmod(0o755)
            log = Path(directory) / "log"
            env = {key: value for key, value in os.environ.items()
                   if key not in {"PROFILE", "BUCKET", "BUMP_BUCKET", "REGION", "BUDGET_USD",
                                  "EGRESS_ALERT_GB"}}
            env.update(PATH=directory + os.pathsep + env["PATH"], FAKE_LOG=str(log),
                       PROJECT="proj", BILLING_ACCOUNT="billing", ALERT_EMAIL="a@example.com",
                       **settings)
            result = subprocess.run(["bash", str(SCRIPT), *steps], env=env, capture_output=True,
                                    text=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stderr)
            return (log.read_text() if log.exists() else ""), result.stdout

    def test_main_profile_keeps_its_names_and_condition(self) -> None:
        log, printed = self.run_setup()
        for expected in (
                "storage buckets create gs://complexitylib-lake-cache ",
                '"age":180',
                "workload-identity-pools create github ",
                "providers create-oidc complexitylib ",
                "assertion.ref == 'refs/heads/main' && assertion.event_name == 'push'",
                "service-accounts create lake-cache-writer ",
                "workloadIdentityPools/github/attribute.repository_id/1420662136",
                "pubsub topics create lake-cache-limits ",
                "functions deploy lake-cache-kill-switch ",
                "--trigger-topic=lake-cache-limits ",
                "--display-name=Cache kill switch ",
                '"displayName": "Remote cache egress above 20 GB per hour"',
                '"thresholdValue": 20000000000'):
            self.assertIn(expected, log)
        self.assertNotIn("bump", log)
        self.assertIn('gh variable set LAKE_CACHE_BUCKET --repo cslib-community/cslib-frontier '
                      '--body "complexitylib-lake-cache"', printed)
        self.assertNotIn("BUMP_CACHE", printed)

    def test_bump_profile_shares_nothing_that_can_write_or_close_the_main_bucket(self) -> None:
        log, printed = self.run_setup(PROFILE="bump")
        for expected in (
                "storage buckets create gs://complexitylib-bump-cache --project=proj ",
                '"age":30',
                "workload-identity-pools create github-bump ",
                "providers create-oidc bump-next --project=proj --location=global "
                "--workload-identity-pool=github-bump ",
                "assertion.repository_id == '1420662136' && "
                "assertion.ref == 'refs/heads/bump/next' && "
                "assertion.event_name == 'workflow_dispatch'",
                "service-accounts create bump-cache-writer ",
                "workloadIdentityPools/github-bump/attribute.repository_id/1420662136",
                "pubsub topics create bump-cache-limits ",
                "functions deploy bump-cache-kill-switch --project=proj",
                "--display-name=Bump cache kill switch "
                "--channel-labels=topic=projects/proj/topics/bump-cache-limits",
                'resource.labels.bucket_name = \\"complexitylib-bump-cache\\"',
                '"thresholdValue": 10000000000'):
            self.assertIn(expected, log)
        # No project, billing or budget step, and nothing granted on or to the main bucket,
        # its writer, its identity pool or its kill switch.
        for forbidden in ("projects create", "billing ", "complexitylib-lake-cache",
                          "lake-cache-writer", "lake-cache-kill-switch", "refs/heads/main",
                          "pubsub topics create lake-cache-limits",
                          "pubsub topics add-iam-policy-binding lake-cache-limits"):
            self.assertNotIn(forbidden, log)
        self.assertIsNone(re.search(r"workload-identity-pool(s create|=)\s*github(\s|$)", log,
                                    re.M))
        # The one use of the main topic: a second switch that closes the *bump* bucket on it.
        main_topic = [line for line in log.splitlines() if "lake-cache-limits" in line]
        self.assertEqual(len(main_topic), 1)
        self.assertIn("functions deploy bump-cache-kill-switch-budget ", main_topic[0])
        self.assertIn("--set-env-vars=BUCKET=complexitylib-bump-cache ", main_topic[0])
        # Every function, role binding and public grant names the bump bucket.
        for line in log.splitlines():
            if "BUCKET=" in line or "buckets add-iam-policy-binding" in line:
                self.assertIn("complexitylib-bump-cache", line)
        for name in ("BUMP_CACHE_BUCKET", "BUMP_CACHE_SERVICE_ACCOUNT", "BUMP_CACHE_WIF_PROVIDER"):
            self.assertIn(f"gh variable set {name} ", printed)
        self.assertIn("workloadIdentityPools/github-bump/providers/bump-next", printed)
        self.assertNotIn("LAKE_CACHE", printed)

    def test_steps_and_settings_can_be_chosen(self) -> None:
        log, _ = self.run_setup("alert", PROFILE="bump", EGRESS_ALERT_GB="3",
                                BUMP_BUCKET="other-bump")
        self.assertIn('"thresholdValue": 3000000000', log)
        self.assertIn('bucket_name = \\"other-bump\\"', log)
        self.assertNotIn("functions deploy", log)

    def test_main_bucket_setting_carried_into_the_bump_profile_is_not_the_target(self) -> None:
        # `BUCKET` belongs to the main setup. Carried into the bump profile, with the default
        # name or another, it must not become the bucket that the profile changes.
        for main_bucket in ("complexitylib-lake-cache", "our-main-cache"):
            with self.subTest(BUCKET=main_bucket):
                log, printed = self.run_setup(PROFILE="bump", BUCKET=main_bucket)
                self.assertNotIn(main_bucket, log)
                self.assertIn("storage buckets create gs://complexitylib-bump-cache ", log)
                self.assertIn('--body "complexitylib-bump-cache"', printed)

    def test_bump_target_equal_to_the_main_bucket_is_refused_before_any_change(self) -> None:
        for settings in ({"BUMP_BUCKET": "complexitylib-lake-cache"},
                         {"BUMP_BUCKET": "our-main-cache", "BUCKET": "our-main-cache"},
                         {"BUMP_BUCKET": "complexitylib-lake-cache", "BUCKET": "our-main-cache"}):
            with self.subTest(**settings):
                log, error = self.run_refused(PROFILE="bump", **settings)
                self.assertEqual(log, "")
                self.assertIn("needs a bucket of its own", error)

    def test_bucket_the_main_writer_can_write_is_refused_before_any_change(self) -> None:
        # A main bucket set up under another name, with no `BUCKET` given this time.
        policy = ('{"bindings":[{"members":["serviceAccount:lake-cache-writer@proj.iam.'
                  'gserviceaccount.com"],"role":"roles/storage.objectCreator"}]}')
        log, error = self.run_refused(PROFILE="bump", BUMP_BUCKET="renamed-main",
                                      FAKE_BUCKET="exists", FAKE_POLICY=policy)
        self.assertEqual(log.splitlines(), self.READS("renamed-main"))
        self.assertIn("the main writer has access to gs://renamed-main", error)
        # The bump writer's own bindings, on a rerun, are no reason to refuse.
        log, _ = self.run_setup(
            PROFILE="bump", FAKE_BUCKET="exists",
            FAKE_POLICY=policy.replace("lake-cache-writer", "bump-cache-writer"))
        self.assertEqual(log.splitlines()[:2], self.READS("complexitylib-bump-cache"))
        self.assertIn("storage buckets update gs://complexitylib-bump-cache ", log)
        self.assertNotIn("storage buckets create", log)

    @staticmethod
    def READS(bucket: str) -> list[str]:
        return [f"gcloud storage buckets describe gs://{bucket} --format=value(name)",
                f"gcloud storage buckets get-iam-policy gs://{bucket} --format=json"]

    def test_existing_target_whose_policy_cannot_be_read_is_not_changed(self) -> None:
        # Reading a policy and updating a bucket are separate rights, so a failed read is not
        # "no main-writer binding": the lifecycle update of the `bucket` step must not run.
        log, error = self.run_refused(PROFILE="bump", BUMP_BUCKET="renamed-main",
                                      FAKE_BUCKET="exists", FAKE_POLICY_FAILS="1")
        self.assertEqual(log.splitlines(), self.READS("renamed-main"))
        self.assertIn("IAM policy could not be read", error)
        self.assertIn("nothing was changed", error)

    CREATE = ("gcloud storage buckets create gs://{0} --project=proj --location=us-east1 "
              "--uniform-bucket-level-access --soft-delete-duration=0 "
              "--default-storage-class=STANDARD")

    def test_unverified_target_proceeds_only_if_this_run_creates_it(self) -> None:
        # A failed lookup says nothing, whatever it prints: here it is a refusal whose message
        # contains "404" and "not found", and a plain not-found answer for a bucket that then
        # appears before the `bucket` step. In both the bucket exists, so creating it fails, and
        # the run must stop before the lifecycle update and every grant.
        for lookup in ("denied", "absent"):
            with self.subTest(lookup=lookup):
                log, error = self.run_refused(PROFILE="bump", FAKE_BUCKET=lookup,
                                              FAKE_CREATE_FAILS="1")
                bucket = "complexitylib-bump-cache"
                self.assertEqual(log.splitlines(),
                                 [self.READS(bucket)[0], self.CREATE.format(bucket)])
                self.assertIn("could not be created and was not verified", error)
                self.assertIn("nothing was changed", error)

    def test_later_steps_alone_refuse_an_unverified_target(self) -> None:
        # Rerunning one step skips `bucket`, so nothing has created the target in this run.
        for step in ("writer", "killswitch"):
            for lookup in ("denied", "absent"):
                with self.subTest(step=step, lookup=lookup):
                    log, error = self.run_refused(step, PROFILE="bump", FAKE_BUCKET=lookup)
                    self.assertEqual(log.splitlines(),
                                     self.READS("complexitylib-bump-cache")[:1])
                    self.assertIn("neither verified as a bucket of its own nor created", error)
        # With the bucket verified, the same single step runs.
        log, _ = self.run_setup("writer", PROFILE="bump", FAKE_BUCKET="exists",
                                FAKE_POLICY='{"bindings":[]}')
        self.assertIn("service-accounts create bump-cache-writer ", log)

    def test_new_bucket_is_still_created(self) -> None:
        log, _ = self.run_setup("bucket", PROFILE="bump")
        bucket = "complexitylib-bump-cache"
        self.assertEqual(log.splitlines()[:2], [self.READS(bucket)[0], self.CREATE.format(bucket)])
        self.assertNotIn("get-iam-policy", log)
        self.assertIn('"age":30', log)
        # A whole first-time run goes on to the grants and the kill switch.
        log, _ = self.run_setup(PROFILE="bump")
        self.assertIn("service-accounts create bump-cache-writer ", log)
        self.assertIn("functions deploy bump-cache-kill-switch ", log)

    def test_unknown_profile_runs_nothing(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                ["bash", str(SCRIPT)], capture_output=True, text=True, timeout=60,
                env={**os.environ, "PROJECT": "proj", "PROFILE": "other",
                     "PATH": directory + os.pathsep + os.environ["PATH"]})
        self.assertEqual(result.returncode, 2)
        self.assertIn("PROFILE must be main or bump", result.stderr)


if __name__ == "__main__":
    unittest.main()
