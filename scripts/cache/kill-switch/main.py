"""Stop public downloads from the remote cache when spending or egress crosses its limit.

Deployed as a Pub/Sub-triggered Cloud Run function by scripts/cache/setup-gcs.sh. It receives
two kinds of message on the same topic:

* Cloud Billing budget notifications (`costAmount`, `budgetAmount`): acts once the cost reaches
  the budget;
* Cloud Monitoring alert notifications (`incident.state`): acts when the egress alert opens.

Acting means removing `allUsers` from the bucket's IAM policy. Objects are kept, so the
maintainer restores service by re-granting public read (see scripts/cache/README.md).
"""

import base64
import json
import math
import os

try:
    import functions_framework
except ModuleNotFoundError:  # pragma: no cover - local unit tests without GCP SDK
    functions_framework = None

try:
    from google.cloud import storage
except ModuleNotFoundError:  # pragma: no cover - local unit tests without GCP SDK
    storage = None

BUCKET = os.environ.get("BUCKET")


def _cloud_event(fn):
    return functions_framework.cloud_event(fn) if functions_framework is not None else fn


def _parse_finite_number(value: object) -> float | None:
    if isinstance(value, bool) or not isinstance(value, (int, float, str)):
        return None
    try:
        number = float(value)
    except (TypeError, ValueError, OverflowError):
        return None
    return number if math.isfinite(number) else None


def should_stop(message: object) -> bool:
    if not isinstance(message, dict):
        return False
    if "costAmount" in message and "budgetAmount" in message:
        cost = _parse_finite_number(message["costAmount"])
        budget = _parse_finite_number(message["budgetAmount"])
        if cost is not None and budget is not None and cost >= budget:
            return True
    incident = message.get("incident")
    return isinstance(incident, dict) and incident.get("state") == "open"


@_cloud_event
def handle(cloud_event) -> None:
    message = json.loads(base64.b64decode(cloud_event.data["message"]["data"]))
    if not should_stop(message):
        return
    bucket_name = BUCKET or os.environ["BUCKET"]
    if storage is None:
        raise RuntimeError("google-cloud-storage is required to update bucket IAM policy")
    bucket = storage.Client().bucket(bucket_name)
    policy = bucket.get_iam_policy(requested_policy_version=3)
    changed = False
    for binding in policy.bindings:
        if "allUsers" in binding["members"]:
            binding["members"].discard("allUsers")
            changed = True
    policy.bindings = [b for b in policy.bindings if b["members"]]
    if changed:
        bucket.set_iam_policy(policy)
        print(f"Removed public read from gs://{bucket_name}: {json.dumps(message)[:500]}")
