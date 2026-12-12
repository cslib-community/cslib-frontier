# Vendored OpenTitan files

`upstream/` holds files of OpenTitan, unmodified, at the paths they have in that repository.

- Repository: https://github.com/lowRISC/opentitan
- Commit: `5b9b68456fbfad3f23f837c9fe025561b0c6e9a4` (committed 2026-12-10)
- Licence: Apache License 2.0 (`upstream/LICENSE`); every HDL file carries its
  `SPDX-License-Identifier: Apache-2.0` header and the copyright line "lowRISC contributors
  (OpenTitan project)".
- Files: the HDL of OpenTitan's AES cipher core and its packages (`files.txt`, in the order given
  to sv2v by the generators under `tools/hw/`), the assertion and flip-flop macro files they
  include, and the 2-share DOM AND gadget `prim_dom_and_2share.sv` for the masked 8-bit CTR_DRBG
  core (`tools/hw/ctr-drbg8-dom/`), whose dependencies are already in the list; SHA-256 of each in
  `upstream.sha256`.
- Check: `sh tools/hw/opentitan-aes/fetch_check.sh` re-fetches only these files at this commit and
  compares both copies with `upstream.sha256`.

Local modifications are never made in `upstream/`; they are patch stacks in `patches/` (see
`patches/README.md`).
