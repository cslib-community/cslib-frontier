"""Report what a job finds on its runner's cache volume (#12122). Never fails the job."""

import json
import os
from pathlib import Path
import sys
import time

MAIN_REF = "refs/heads/main"


def probe(env, now):
    result = {"event": env.get("GITHUB_EVENT_NAME"), "sha": env.get("GITHUB_SHA"),
              "run": f"{env.get('GITHUB_RUN_ID')}-{env.get('GITHUB_RUN_ATTEMPT')}",
              "volume": False, "marker": None, "merge_group_files": 0}
    volume = Path(env.get("NSC_CACHE_PATH") or "/cache")
    if not volume.is_dir():
        return result
    result["volume"] = True
    directory = volume / "cslib-frontier-probe"
    marker = directory / "main.json"
    queue = directory / "merge-group"
    try:
        found = json.loads(marker.read_text())
        result["marker"] = {"sha": found["sha"], "run": found["run"],
                            "age_s": round(now - found["time"])}
    except (OSError, ValueError, KeyError, TypeError):
        pass
    if queue.is_dir():
        result["merge_group_files"] = sum(1 for _ in queue.iterdir())
    if result["event"] == "push" and env.get("GITHUB_REF") == MAIN_REF:
        directory.mkdir(parents=True, exist_ok=True)
        pending = directory / "main.json.tmp"
        pending.write_text(json.dumps({"sha": result["sha"], "run": result["run"], "time": now}))
        pending.replace(marker)
    elif result["event"] == "merge_group":
        queue.mkdir(parents=True, exist_ok=True)
        (queue / result["run"]).touch()
    return result


def main():
    try:
        result = probe(os.environ, time.time())
    except Exception as error:  # noqa: BLE001 - a measurement must not fail the job
        result = {"error": repr(error)}
    print("CACHE_VOLUME_PROBE " + json.dumps(result, sort_keys=True), flush=True)
    if result.get("merge_group_files"):
        print("::warning title=Cache volume probe::A file written by a merge-group job is "
              "visible on the cache volume (#12122).", flush=True)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        try:
            with open(summary, "a", encoding="utf-8") as output:
                output.write(f"Cache volume probe: `{json.dumps(result, sort_keys=True)}`\n")
        except OSError:
            pass
    return 0


if __name__ == "__main__":
    sys.exit(main())
