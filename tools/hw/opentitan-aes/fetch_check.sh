#!/bin/sh
# Re-fetch the recorded OpenTitan commit and check that the vendored files in `upstream/` are
# byte-identical to it (SHA-256 in `upstream.sha256`). Needs git, network access and sha256sum
# (or shasum). Only the listed files are downloaded; nothing from OpenTitan is run.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
commit=$(sed -n 's/^- Commit: `\([0-9a-f]*\)`.*/\1/p' "$here/UPSTREAM.md")
[ -n "$commit" ] || { echo "no commit in UPSTREAM.md" >&2; exit 1; }
if command -v sha256sum >/dev/null 2>&1; then sha="sha256sum"; else sha="shasum -a 256"; fi
work=$(mktemp -d "${TMPDIR:-/tmp}/opentitan-aes-fetch.XXXXXX")
trap 'rm -rf "$work"' EXIT
# no file in upstream/ beyond those listed in upstream.sha256
(cd "$here/upstream" && find . -type f | sed 's#^\./##' | LC_ALL=C sort) > "$work/present"
sed 's/^[0-9a-f]*  //' "$here/upstream.sha256" | LC_ALL=C sort > "$work/listed"
if ! cmp -s "$work/present" "$work/listed"; then
    echo "upstream/ and upstream.sha256 list different files" >&2; exit 1
fi
printf 'Fetching lowRISC/opentitan %s into %s\n' "$commit" "$work"
git -c init.defaultBranch=main init --quiet "$work/ot"
git -C "$work/ot" remote add origin https://github.com/lowRISC/opentitan.git
git -C "$work/ot" sparse-checkout set --no-cone $(sed 's/^[0-9a-f]*  /\//' "$here/upstream.sha256")
git -C "$work/ot" fetch --quiet --depth 1 --filter=blob:none origin "$commit"
git -C "$work/ot" checkout --quiet FETCH_HEAD
(cd "$work/ot" && $sha -c --quiet "$here/upstream.sha256")
(cd "$here/upstream" && $sha -c --quiet "$here/upstream.sha256")
printf 'The vendored files match lowRISC/opentitan %s.\n' "$commit"
