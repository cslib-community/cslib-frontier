#!/usr/bin/env bash
# One-time maintainer setup of the remote build cache on Google Cloud. See scripts/cache/README.md.
#
# Usage:
#   PROJECT=<new-project-id> BILLING_ACCOUNT=<id> [ALERT_EMAIL=<address>] \
#     scripts/cache/setup-gcs.sh [step...]
#
# Steps (default: all, in order): project bucket writer budget killswitch alert variables.
# Each step can be rerun on its own. Optional settings: BUCKET (complexitylib-lake-cache),
# REGION (us-east1, inside Cloud Storage's free tier), BUDGET_USD (100), EGRESS_ALERT_GB (20 per
# hour). Billing account and e-mail are arguments so that they never enter the repository.
#
# PROFILE=bump sets up the second bucket, which CI on the branch `bump/next` writes
# (README: "The bump/next bucket"), in the existing project:
#   PROJECT=<existing-project-id> PROFILE=bump [ALERT_EMAIL=<address>] scripts/cache/setup-gcs.sh
# Its steps (default: all, in order) are bucket writer killswitch alert variables. Nothing it
# creates is shared with the main bucket's writer or egress alert: the bucket (BUMP_BUCKET,
# complexitylib-bump-cache; BUCKET keeps naming the main bucket and is never the target), a
# writer service account, an identity pool of its own whose provider
# admits only `workflow_dispatch` runs on `refs/heads/bump/next`, a kill switch on a topic of its
# own, and an egress alert (EGRESS_ALERT_GB, 10 per hour) that notifies only that topic. A second
# kill switch for this bucket listens on the main topic, so that the project's budget closes both
# buckets; nothing that happens to this bucket closes the main one, except that its cost counts
# towards the project's one budget.
set -euo pipefail
cd "$(dirname "$0")"

: "${PROJECT:?set PROJECT to the id of a new, dedicated Google Cloud project}"
PROFILE="${PROFILE:-main}"
REGION="${REGION:-us-east1}"
BUDGET_USD="${BUDGET_USD:-100}"
REPO="cslib-community/cslib-frontier"
REPO_ID="1420662136"          # `gh api repos/cslib-community/cslib-frontier --jq .id`
MAIN_TOPIC="lake-cache-limits"
case "$PROFILE" in
  main)
    BUCKET="${BUCKET:-complexitylib-lake-cache}"
    EGRESS_ALERT_GB="${EGRESS_ALERT_GB:-20}"
    WRITER_ID="lake-cache-writer"
    WRITER_NAME="Complexitylib main CI cache upload"
    KILLER_ID="lake-cache-kill-switch"
    KILLER_NAME="Complexitylib cache kill switch"
    TOPIC="$MAIN_TOPIC"
    POOL="github"
    PROVIDER="complexitylib"
    WIF_REF="refs/heads/main"
    WIF_EVENT="push"
    MAPPING_DAYS=180
    CHANNEL="Cache kill switch"
    ALERT_NAME="Remote cache egress"
    VARIABLE_PREFIX="LAKE_CACHE"
    DEFAULT_STEPS="project bucket writer budget killswitch alert variables"
    ;;
  bump)
    # The target has a name of its own, so a BUCKET setting carried over from the main setup
    # cannot point this profile at the main bucket, where it would shorten the mappings'
    # retention and give the bump writer and kill switch access. BUCKET names the main bucket.
    MAIN_BUCKET="${BUCKET:-complexitylib-lake-cache}"
    BUCKET="${BUMP_BUCKET:-complexitylib-bump-cache}"
    if [ "$BUCKET" = "$MAIN_BUCKET" ] || [ "$BUCKET" = complexitylib-lake-cache ]; then
      echo "PROFILE=bump needs a bucket of its own: BUMP_BUCKET ($BUCKET) is the main bucket" >&2
      exit 2
    fi
    EGRESS_ALERT_GB="${EGRESS_ALERT_GB:-10}"
    WRITER_ID="bump-cache-writer"
    WRITER_NAME="Complexitylib bump/next CI cache upload"
    KILLER_ID="bump-cache-kill-switch"
    KILLER_NAME="Complexitylib bump/next cache kill switch"
    TOPIC="bump-cache-limits"
    # A pool of its own: the main writer admits every identity of the pool `github` that carries
    # this repository's id, so a second provider there could impersonate the main writer.
    POOL="github-bump"
    PROVIDER="bump-next"
    WIF_REF="refs/heads/bump/next"
    WIF_EVENT="workflow_dispatch"   # bump_next.py starts Lean CI on the branch with `gh workflow run`
    MAPPING_DAYS=30
    CHANNEL="Bump cache kill switch"
    ALERT_NAME="bump/next cache egress"
    VARIABLE_PREFIX="BUMP_CACHE"
    DEFAULT_STEPS="bucket writer killswitch alert variables"
    ;;
  *) echo "PROFILE must be main or bump" >&2; exit 2 ;;
esac

# shellcheck disable=SC2086  # the default steps are a word list
[ $# -gt 0 ] || set -- $DEFAULT_STEPS
for step in "$@"; do
  case "$PROFILE:$step" in
    main:project|main:budget|*:bucket|*:writer|*:killswitch|*:alert|*:variables) ;;
    *)
      echo "unknown step '$step' for PROFILE=$PROFILE (expected one of: $DEFAULT_STEPS)" >&2
      exit 2 ;;
  esac
done

TMPFILES=()
cleanup_tmpfiles() {
  if [ "${#TMPFILES[@]}" -gt 0 ]; then
    rm -f -- "${TMPFILES[@]}"
    TMPFILES=()
  fi
}
on_signal() {
  local sig=$1
  cleanup_tmpfiles
  trap - "$sig" EXIT
  kill -s "$sig" "$$"
}
trap cleanup_tmpfiles EXIT
trap 'on_signal INT' INT
trap 'on_signal TERM' TERM
WRITER="$WRITER_ID@$PROJECT.iam.gserviceaccount.com"
# The bump profile changes a bucket only in one of two states, and `require_target` stops every
# step that would touch it in any other:
#   verified  the bucket existed, its IAM policy was read in full, and the policy gives the main
#             writer nothing (a main bucket set up under another name is recognised by its writer);
#   created   this run created it.
# A lookup that fails says nothing either way, whatever its message: the bucket may exist and be
# unreadable, so the state stays `unknown` and only a successful creation can change it. The
# right to change a bucket's lifecycle is separate from the right to read its policy, and a
# bucket can appear after this check, so neither a failed read nor an earlier "not found" lets
# an existing bucket through.
TARGET_STATE=unknown
if [ "$PROFILE" = bump ]; then
  if gcloud storage buckets describe "gs://$BUCKET" --format='value(name)' >/dev/null 2>&1; then
    if ! policy="$(gcloud storage buckets get-iam-policy "gs://$BUCKET" --format=json 2>/dev/null)"; then
      echo "PROFILE=bump: gs://$BUCKET exists but its IAM policy could not be read, so it" \
        "cannot be told apart from the main bucket; nothing was changed" >&2
      exit 2
    fi
    case "$policy" in
      *"lake-cache-writer@"*)
        echo "PROFILE=bump needs a bucket of its own: the main writer has access to gs://$BUCKET" >&2
        exit 2 ;;
    esac
    TARGET_STATE=verified
  fi
fi

# require_target: in the bump profile, stop unless the bucket was verified or created by this run.
require_target() {
  [ "$PROFILE" != bump ] && return 0
  case "$TARGET_STATE" in
    verified|created) ;;
    *)
      echo "PROFILE=bump: gs://$BUCKET was neither verified as a bucket of its own nor created" \
        "by this run; nothing more was changed. Run the \`bucket\` step first for a new bucket." >&2
      exit 2 ;;
  esac
}
KILLER="$KILLER_ID@$PROJECT.iam.gserviceaccount.com"

gc() { echo "+ gcloud $*" >&2; gcloud "$@"; }
project_number() { gcloud projects describe "$PROJECT" --format='value(projectNumber)'; }

step_project() {
  gcloud projects describe "$PROJECT" >/dev/null 2>&1 || gc projects create "$PROJECT"
  gc billing projects link "$PROJECT" --billing-account="${BILLING_ACCOUNT:?set BILLING_ACCOUNT}"
  gc services enable --project="$PROJECT" storage.googleapis.com iam.googleapis.com \
    iamcredentials.googleapis.com sts.googleapis.com pubsub.googleapis.com \
    billingbudgets.googleapis.com monitoring.googleapis.com cloudfunctions.googleapis.com \
    run.googleapis.com cloudbuild.googleapis.com artifactregistry.googleapis.com \
    eventarc.googleapis.com
}

step_bucket() {
  if [ "$PROFILE" = bump ]; then
    # An unverified target must be created here: a creation that fails, as it does for a bucket
    # that already exists, stops the run before the updates and grants below.
    if [ "$TARGET_STATE" != verified ]; then
      if ! gc storage buckets create "gs://$BUCKET" --project="$PROJECT" --location="$REGION" \
          --uniform-bucket-level-access --soft-delete-duration=0 --default-storage-class=STANDARD
      then
        echo "PROFILE=bump: gs://$BUCKET could not be created and was not verified as a bucket" \
          "of its own (it may exist already); nothing was changed" >&2
        exit 2
      fi
      TARGET_STATE=created
    fi
  else
    gcloud storage buckets describe "gs://$BUCKET" >/dev/null 2>&1 ||
      gc storage buckets create "gs://$BUCKET" --project="$PROJECT" --location="$REGION" \
        --uniform-bucket-level-access --soft-delete-duration=0 --default-storage-class=STANDARD
  fi
  require_target
  # Revision mappings older than MAPPING_DAYS (180; 30 for the bump bucket) are dropped; artifacts
  # are shared between revisions and are pruned separately (README: "Pruning").
  local lifecycle
  lifecycle="$(mktemp)"
  TMPFILES+=("$lifecycle")
  echo '{"rule":[{"action":{"type":"Delete"},"condition":{"age":'"$MAPPING_DAYS"',"matchesPrefix":["r0/"]}}]}' \
    > "$lifecycle"
  gc storage buckets update "gs://$BUCKET" --no-versioning --lifecycle-file="$lifecycle"
  rm -f -- "$lifecycle"
  # Anyone may read an object by name (Lake downloads without credentials); nobody may list.
  gc storage buckets add-iam-policy-binding "gs://$BUCKET" \
    --member=allUsers --role=roles/storage.legacyObjectReader
}

step_writer() {
  require_target
  gcloud iam workload-identity-pools describe "$POOL" --project="$PROJECT" --location=global \
    >/dev/null 2>&1 ||
    gc iam workload-identity-pools create "$POOL" --project="$PROJECT" --location=global \
      --display-name="GitHub Actions"
  gcloud iam workload-identity-pools providers describe "$PROVIDER" --project="$PROJECT" \
    --location=global --workload-identity-pool="$POOL" >/dev/null 2>&1 ||
    gc iam workload-identity-pools providers create-oidc "$PROVIDER" --project="$PROJECT" \
      --location=global --workload-identity-pool="$POOL" \
      --issuer-uri=https://token.actions.githubusercontent.com \
      --attribute-mapping='google.subject=assertion.sub,attribute.repository_id=assertion.repository_id,attribute.ref=assertion.ref,attribute.event_name=assertion.event_name' \
      --attribute-condition="assertion.repository_id == '$REPO_ID' && assertion.ref == '$WIF_REF' && assertion.event_name == '$WIF_EVENT'"
  gcloud iam service-accounts describe "$WRITER" --project="$PROJECT" >/dev/null 2>&1 ||
    gc iam service-accounts create "$WRITER_ID" --project="$PROJECT" \
      --display-name="$WRITER_NAME"
  # Create and read, but no delete, so existing objects cannot be overwritten. A service account
  # created a moment ago can be unknown to Cloud Storage for a while ("does not exist").
  local role attempt
  for role in roles/storage.objectCreator roles/storage.objectViewer; do
    for attempt in 1 2 3 4 5 6; do
      gc storage buckets add-iam-policy-binding "gs://$BUCKET" \
        --member="serviceAccount:$WRITER" --role="$role" >/dev/null && break
      [ "$attempt" -lt 6 ] || return 1
      echo "Service account not yet visible; retrying in 30 s" >&2
      sleep 30
    done
  done
  gc iam service-accounts add-iam-policy-binding "$WRITER" --project="$PROJECT" \
    --role=roles/iam.workloadIdentityUser \
    --member="principalSet://iam.googleapis.com/projects/$(project_number)/locations/global/workloadIdentityPools/$POOL/attribute.repository_id/$REPO_ID"
}

step_budget() {
  gcloud pubsub topics describe "$TOPIC" --project="$PROJECT" >/dev/null 2>&1 ||
    gc pubsub topics create "$TOPIC" --project="$PROJECT"
  gc billing budgets create --billing-account="${BILLING_ACCOUNT:?set BILLING_ACCOUNT}" \
    --display-name="Complexitylib remote cache" --budget-amount="${BUDGET_USD}USD" \
    --filter-projects="projects/$PROJECT" \
    --threshold-rule=percent=0.5 --threshold-rule=percent=0.9 --threshold-rule=percent=1.0 \
    --notifications-rule-pubsub-topic="projects/$PROJECT/topics/$TOPIC"
}

step_killswitch() {
  require_target
  gcloud iam service-accounts describe "$KILLER" --project="$PROJECT" >/dev/null 2>&1 ||
    gc iam service-accounts create "$KILLER_ID" --project="$PROJECT" \
      --display-name="$KILLER_NAME"
  gcloud iam roles describe lakeCacheKillSwitch --project="$PROJECT" >/dev/null 2>&1 ||
    gc iam roles create lakeCacheKillSwitch --project="$PROJECT" \
      --title="Remove public access from the cache bucket" \
      --permissions=storage.buckets.get,storage.buckets.getIamPolicy,storage.buckets.setIamPolicy
  # A new custom role takes a minute or two to become grantable.
  local attempt
  for attempt in 1 2 3 4 5 6; do
    gc storage buckets add-iam-policy-binding "gs://$BUCKET" --member="serviceAccount:$KILLER" \
      --role="projects/$PROJECT/roles/lakeCacheKillSwitch" >/dev/null && break
    [ "$attempt" -lt 6 ] || return 1
    echo "Role not yet grantable; retrying in 30 s" >&2
    sleep 30
  done
  # The main topic comes from the `budget` step; the bump profile has no budget of its own.
  if [ "$PROFILE" = bump ]; then
    gcloud pubsub topics describe "$TOPIC" --project="$PROJECT" >/dev/null 2>&1 ||
      gc pubsub topics create "$TOPIC" --project="$PROJECT"
  fi
  deploy_kill_switch "$KILLER_ID" "$TOPIC"
  # The bump bucket also closes when the project's budget is reached (or the main bucket's
  # alert fires): both arrive on the main topic.
  if [ "$PROFILE" = bump ]; then
    deploy_kill_switch "$KILLER_ID-budget" "$MAIN_TOPIC"
  fi
}

# deploy_kill_switch <function name> <topic>: a function that removes public read from $BUCKET
# on a message to the topic (kill-switch/main.py).
deploy_kill_switch() {
  gc functions deploy "$1" --project="$PROJECT" --region="$REGION" --gen2 \
    --runtime=python312 --source=kill-switch --entry-point=handle --trigger-topic="$2" \
    --service-account="$KILLER" --trigger-service-account="$KILLER" \
    --set-env-vars="BUCKET=$BUCKET" --max-instances=1 --ingress-settings=internal-only
  # The trigger delivers messages as $KILLER, which must be allowed to invoke the function.
  gc run services add-iam-policy-binding "$1" --project="$PROJECT" \
    --region="$REGION" --member="serviceAccount:$KILLER" --role=roles/run.invoker >/dev/null
}

# channel <type> <display name> <label>: print the name of the notification channel, creating it
# unless one with this display name exists, so that rerunning the step adds no duplicates.
channel() {
  local existing
  existing="$(gcloud beta monitoring channels list --project="$PROJECT" \
    --filter="displayName=\"$2\"" --format='value(name)' | head -n 1)"
  if [ -n "$existing" ]; then
    echo "$existing"
  else
    gc beta monitoring channels create --project="$PROJECT" --type="$1" --display-name="$2" \
      --channel-labels="$3" --format='value(name)'
  fi
}

step_alert() {
  # Billing data lags by hours; this fires within minutes of an unusual download rate, notifies
  # the maintainer (when ALERT_EMAIL is set) and triggers the kill switch through the topic.
  local channels policy attempt
  # Monitoring's notification service agent only exists once created; it publishes to the topic.
  gc beta services identity create --service=monitoring.googleapis.com --project="$PROJECT" >/dev/null
  for attempt in 1 2 3 4 5 6; do
    gc pubsub topics add-iam-policy-binding "$TOPIC" --project="$PROJECT" \
      --role=roles/pubsub.publisher >/dev/null \
      --member="serviceAccount:service-$(project_number)@gcp-sa-monitoring-notification.iam.gserviceaccount.com" &&
      break
    [ "$attempt" -lt 6 ] || return 1
    echo "Monitoring service agent not yet visible; retrying in 30 s" >&2
    sleep 30
  done
  channels="$(channel pubsub "$CHANNEL" "topic=projects/$PROJECT/topics/$TOPIC")"
  if [ -n "${ALERT_EMAIL:-}" ]; then
    channels="$channels,$(channel email "Cache maintainer" "email_address=$ALERT_EMAIL")"
  fi
  policy="$(mktemp)"
  TMPFILES+=("$policy")
  cat > "$policy" <<EOF
{
  "displayName": "$ALERT_NAME above ${EGRESS_ALERT_GB} GB per hour",
  "combiner": "OR",
  "conditions": [{
    "displayName": "Bytes sent from gs://$BUCKET",
    "conditionThreshold": {
      "filter": "resource.type = \"gcs_bucket\" AND resource.labels.bucket_name = \"$BUCKET\" AND metric.type = \"storage.googleapis.com/network/sent_bytes_count\"",
      "aggregations": [{"alignmentPeriod": "3600s", "perSeriesAligner": "ALIGN_SUM",
                        "crossSeriesReducer": "REDUCE_SUM"}],
      "comparison": "COMPARISON_GT",
      "thresholdValue": $((EGRESS_ALERT_GB * 1000 * 1000 * 1000)),
      "duration": "0s"
    }
  }]
}
EOF
  gc beta monitoring policies create --project="$PROJECT" --policy-from-file="$policy" \
    --notification-channels="$channels"
  rm -f -- "$policy"
}

step_variables() {
  cat <<EOF
Set these GitHub Actions repository variables (not secrets; none of them grants access):
  gh variable set ${VARIABLE_PREFIX}_BUCKET --repo $REPO --body "$BUCKET"
  gh variable set ${VARIABLE_PREFIX}_SERVICE_ACCOUNT --repo $REPO --body "$WRITER"
  gh variable set ${VARIABLE_PREFIX}_WIF_PROVIDER --repo $REPO --body "projects/$(project_number)/locations/global/workloadIdentityPools/$POOL/providers/$PROVIDER"
EOF
}

for step in "$@"; do
  echo "== $step" >&2
  case "$step" in
    project) step_project ;;
    bucket) step_bucket ;;
    writer) step_writer ;;
    budget) step_budget ;;
    killswitch) step_killswitch ;;
    alert) step_alert ;;
    variables) step_variables ;;
  esac
done
