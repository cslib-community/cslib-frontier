#!/usr/bin/env python3
"""Catch orphaned `private` declarations and unused imports in changed Lean files.

Usage: python3 scripts/check_dead_code.py [--base REF [--ref TARGET] [--whole-file]
           | --all [--ref TARGET] | --report [--ref TARGET] | --list [PREFIX] [--ref TARGET]]
           [--root DIR]
       python3 scripts/check_dead_code.py --pure-imports [--base REF [--ref TARGET] [--whole-file]
           [--github] [--limit N] | --report [--ref TARGET] | --list [PREFIX] [--ref TARGET]]
           [--root DIR]

Mechanical dead-code checks that read only Lean sources (no Lean installation or build outputs).
Checks 1 and 2 are the default blocking gate; check 3 is opt-in and strictly advisory
(`--pure-imports`, always exiting 0, run in CI's non-blocking `pr-notices` job):

1. Orphaned `private` declarations (under `CslibFrontier/`, `CslibFrontierTests/`,
   `CslibFrontierKiCadTests/`).
   Flags top-level `private theorem`, `private lemma`, `private def` and `private abbrev`
   declarations under `CslibFrontier/`, and `private def` / `private abbrev` declarations under
   `CslibFrontierTests/` and `CslibFrontierKiCadTests/` (never `private theorem`/`lemma` in tests,
   which serve as top-level test assertions), that have zero references outside their own command
   span within the file.
   Exemptions that avoid false positives:
   - Attribute-registered declarations (`@[simp]`, `@[fun_prop]`, `@[ext]`, `@[local ...]`,
     `@[aesop ...]`, `@[wram_arith]`, etc.) and non-checked kinds (`private instance`,
     `private structure`, `private inductive`, `private class`, `private opaque`, `private axiom`).
   - Files imported via `import all` anywhere in the repository (`CslibFrontier/`,
     `CslibFrontierTests/`, `CslibFrontierKiCadTests/`, `CslibFrontierResults/`, `guide/`,
     `scripts/`, `tools/`), since `import all` exposes private declarations to downstream modules.
   - Declarations explicitly listed in a `## Main ...` section of the file's module docstring
     (e.g., modules whose main results are `private` because they speak about `import all`
     internals).
   - Under test roots (`CslibFrontierTests/`, `CslibFrontierKiCadTests/`): `: Unit` / `: PUnit`
     tactic/elaboration checks, documented parameterless `where` structure witnesses, and
     declarations marked with `-- shake: keep` on the preceding comment block or declaration line.
   - References via dot notation (`.bar`), qualified names (`Foo.bar`), unqualified names (`bar`),
     guillemet-escaped names (`«bar»`), and Lean interpolated strings (`s!"... {bar}"`) all count
     as uses; comments and docstrings are masked.
   - If a reference appears inside the declaration's inferred span after an intervening
     unclassified column-0 non-comment, non-closing-delimiter starter (word, symbol, Unicode,
     numeric, or literal), an indented separate command, or a depth-0 reserved command keyword,
     the finding is suppressed rather than risking a false positive on an uncertain command
     boundary.

2. Unused tactic-only imports and duplicate/subsumed imports (under `CslibFrontier/`,
   `CslibFrontierTests/`, `CslibFrontierKiCadTests/`).
   Flags plain private `import Mathlib.Tactic.<X>` and leaf pure-tactic
   `import CslibFrontier.Tactic.<X>` lines when none of the tactics, attributes, simp sets, helper
   lemmas, or implicit dischargers provided or publicly re-exported by `<X>` appears in
   uncommented, non-string code outside the import header. Skips `public import`, `meta import`,
   `import all`, import lines carrying `-- shake: keep`, files carrying `-- shake: keep-all`,
   and import-only re-export hub files.
   Also flags exact duplicate imports and same-phase subsumed imports (`public import M` or
   `import all M` subsuming plain `import M`; `public meta import M` or `meta import all M`
   subsuming `meta import M`), while preserving valid incomparable pairs (`public import M` +
   `import all M`) and cross-phase pairs (`import M` + `meta import M`).

3. Unused pure-lemma leaf imports (advisory only, via `--pure-imports`; under `CslibFrontier/`,
   `CslibFrontierTests/`, `CslibFrontierKiCadTests/`).
   Dynamically classifies local `CslibFrontier.<M>` `module` files (no hand-maintained allowlist)
   and flags a plain private `import CslibFrontier.<M>` in a `module` file (not imported via
   `import all`) when all of the following hold:
   - `CslibFrontier/<M>.lean` is a `module` with zero `@[...]` attribute annotations anywhere in
     masked syntax, no `public meta import` / `public import all`, only pure `theorem`/`lemma`
     declarations (no `def`, `abbrev`, `structure`, `inductive`, `class`, `instance`, `attribute`,
     `notation`, `macro`, `syntax`, `elab`, `export`, `alias`, `deriving`, `mutual`, `universe`,
     `where`, `#`-commands, or unknown commands), and at least one exported public `theorem` or
     `lemma` with plain (non-guillemet) identifier segments ending at a token boundary.
   - None of `<M>`'s exported theorem/lemma short names (nor `<M>` itself) appears in uncommented
     code outside the import header (including dot notation `.foo` and qualified names `Bar.foo`),
     the module is not dynamically probed via `env.contains` by a tactic invoked in the importer
     (`growth_poly`, `negligible`, `mem_frame`, `regs_frame`, `struct_frame`, `wram_call`,
     `cp_step`), and the importer does not use whole-environment search, suggestion
     (`+suggestions`, `suggestions :=`), translation (`to_additive` / `to_dual`), or environment
     inspection constructs (`getEnv`, `.contains`, `.find?`, `.constants`, `assert_not_exists`,
     etc.).
   - Every direct `public import` of `<M>` is covered by the transitive non-meta `public import`
     closure of the importer's kept non-meta imports (checked via a single partition pass against
     all other imports followed by filtering to candidates covered by `kept` alone, keeping
     simultaneous removal sound and order-independent on diamonds and chains).
   - Every namespace declared by `<M>` that appears in an `open`, `export`, or `scoped[...]`
     clause of the importer is already publicly exported by another kept import.
   - Bails out conservatively on files containing guillemet-escaped identifiers (`«...»`) or
     unescaped `{` inside non-raw string literals (covering `s!"... {expr}"` and custom
     `interpolatedStr` macros), and skips `public import`, `meta import`, `import all`, lines with
     `-- shake: keep`, files with `-- shake: keep-all`, import-only hub files, non-`module`
     importers, and modules already tracked by check #2 (`TACTIC_IMPORTS`).
   - Note: downstream non-`module` files (e.g., tests or results modules) transitively inherit
     private imports of `module` files in Lean 4, so removing a flagged private import from a
     library module can occasionally require adding a direct `import` to a non-`module` client.
   - Under `CslibFrontier/`, `--pure-imports` also reports proof-only or unused `public import
     CslibFrontier.<M>` lines (`public_pure_import`) in library `module` files (not imported via
     `import all`) when `<M>` is a pure-lemma module (not dynamically probed or in an
     environment-searching file) whose exported lemmas are referenced only inside top-level
     `theorem`/`lemma`/`example` proof bodies (or nowhere in the file) and whose `public import`s
     and opened namespaces are already covered by the file's other `public` non-meta imports. Demote proof-only ones to plain `import`, remove
     unused ones, or add `-- shake: keep` if downstream clients intentionally rely on re-export.

In the default `--base REF` mode (default `origin/main`), checks 1 and 2 compare the working tree
against the merge base of `REF` and `HEAD` (or `REF` itself in shallow CI checkouts). It fails
(exit 1) when an added or modified file introduces a finding that was not already dead at the
comparison base—catching both newly added dead code and existing private helpers or tracked
imports left unused after a refactor—while reporting any pre-existing findings in touched files as
informational notes (pass `--whole-file` to fail on those too).

`--all` checks every file under the checked roots (checks 1 and 2) and exits 1 if any findings
exist. `--report` and `--list [PREFIX]` print all findings (whole repo or under `PREFIX`) and
always exit 0. Pass `--pure-imports` with `--base`, `--report`, or `--list` to run check #3 as an
advisory report (always exits 0; add `--github` with `--base` for `::warning` annotations and a
`$GITHUB_STEP_SUMMARY` table).
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_changed_files as ccf  # noqa: E402
from proof_lengths import (  # noqa: E402
    CHAR_LITERAL,
    COMMAND_PREFIX,
    COMMENT_SPECIAL,
    escape_github,
    masks,
    scope_prefixes,
    signature_end,
)
from upstream import comment_spans  # noqa: E402
try:
    from ci.select_guide import (  # noqa: E402
        AmbiguousHeader,
        parse_header_details_text,
        parse_header_spans_text,
    )
except ModuleNotFoundError:
    from scripts.ci.select_guide import (  # noqa: E402
        AmbiguousHeader,
        parse_header_details_text,
        parse_header_spans_text,
    )

LIBRARY_ROOT = "CslibFrontier/"
TEST_ROOTS = ("CslibFrontierTests/", "CslibFrontierKiCadTests/")
CHECKED_ROOTS = (LIBRARY_ROOT, *TEST_ROOTS)
IMPORT_ALL_SCAN_ROOTS = (
    "CslibFrontier",
    "CslibFrontierTests",
    "CslibFrontierKiCadTests",
    "CslibFrontierResults",
    "guide",
    "scripts",
    "tools",
)

# Lean identifier characters (shared with check_changed_files.py).
_ID_FIRST = ccf._ID_FIRST
_ID_REST = ccf._ID_REST
# `!` (Boolean-not prefix, `!foo x`) and `?` (metavariable/pattern prefix, `?foo`) can precede an
# identifier without whitespace, so exclude them from the negative lookbehind while keeping the
# full `_ID_REST` in the negative lookahead (`foo` still does not match `foo!` or `foo?`).
_ID_LOOKBEHIND = _ID_REST.replace("!", "").replace("?", "")
_NAME_RE = ccf.NAME

# Keep the advisory scanner's identifier ranges separate from the blocking parser.
_ADVISORY_LATIN_LETTERS = "\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
_ADVISORY_ID_FIRST = _ID_FIRST + _ADVISORY_LATIN_LETTERS
_ADVISORY_ID_REST = _ID_REST + _ADVISORY_LATIN_LETTERS
_ADVISORY_ID_LOOKBEHIND = _ID_LOOKBEHIND + _ADVISORY_LATIN_LETTERS

# Declaration and command modifiers (including `scoped[Namespace]` / `scoped [Namespace]`).
_SINGLE_MODIFIER = (
    r"(?:public|private|protected|noncomputable|unsafe|partial|nonrec|"
    r"scoped(?:\s*\[[^\]]*\])?|local|meta)"
)
_EXT_MODIFIERS = rf"(?:{_SINGLE_MODIFIER}\s+)*"

# Command starters valid both at column 0 and (in the boundary-reliability guard) when indented at
# bracket depth 0. Covers Lean 4 core, Batteries, Aesop, Mathlib, CSLib, and repository custom
# commands; excludes words that also occur inside proofs or records (`open`, `set_option`,
# `unset_option`, `sudo`, `include`, `omit`, `seal`, `unseal`, `constant`, `prefix`, `postfix`,
# `infix`, `alias`, `module`, `prelude`).
_SHARED_COMMAND_WORDS = (
    r"theorem|lemma|def|abbrev|opaque|axiom|instance|structure|class|inductive|coinductive|"
    r"example|namespace|section|end|universe|variable|variables|attribute|syntax|macro|"
    r"macro_rules|elab|elab_rules|notation|notation3|local_notation|infixl|infixr|initialize|"
    r"builtin_initialize|initialize_simps_projections|mutual|export|irreducible_def|add_decl_doc|"
    r"extend_docs|run_cmd|run_elab|run_meta|aux_def|simproc|dsimproc|builtin_simproc|"
    r"builtin_dsimproc|simproc_decl|dsimproc_decl|builtin_simproc_decl|builtin_dsimproc_decl|"
    r"simproc_pattern|builtin_simproc_pattern|cbv_simproc|builtin_cbv_simproc|cbv_simproc_decl|"
    r"builtin_cbv_simproc_decl|cbv_simproc_pattern|builtin_cbv_simproc_pattern|grind_pattern|"
    r"init_grind_norm|grind_annotated|grind_propagator|builtin_grind_propagator|reset_grind_attrs|"
    r"unif_hint|recall|deprecated_module|deprecated_syntax|recommended_spelling|docs_to_verso|"
    r"init_quot|norm_cast_add_elim|set_library_suggestions|reprove|show_panel_widgets|"
    r"postprocess_traces|store_traces_as|binder_predicate|elab_stx_quot|def_eval_config_item|"
    r"ensure_eval_term_instance|ensure_eval_expr_instance|ensure_eval_term_expr_instances|"
    r"derive_eval_expr_instance_using_meta_eval|enc_structure|word_enc_structure|enc_inductive|"
    r"derive_encoding|dec_structure|dec_inductive|port_equiv|tactic_extension|linear_rule|"
    r"ram_eval_simp_set|ram_eval_simp_set_for|allow_unused_tactic|mk_iff_of_inductive_prop|"
    r"gen_injective_theorems|add_aesop_rules|erase_aesop_rules|assert_not_exists|"
    r"assert_not_imported|assert_no_sorry|library_note|theorem_wanted|proof_wanted|def_wanted|"
    r"instance_wanted|name_poly_vars|name_power_vars|lrat_proof|suppress_compilation|"
    r"unsuppress_compilation|unlock_limits|with_weak_namespace|without_check_deprecated|"
    r"end_local_scope|compile_def|compile_inductive|whatsnew|reduction_notation|create_lts|"
    r"lts_transition_notation|import|register_\w+|declare_\w+|to_additive|to_dual|"
    r"to_additive_name_hint|insert_to_additive_translation|to_dual_for|to_dual_insert_cast|"
    r"to_dual_insert_cast_fun|insert_to_dual_translation|to_dual_name_hint|"
    r"deriving\s+(?:noncomputable\s+)?instance"
)
_COL0_ONLY_COMMAND_WORDS = (
    r"open|set_option|unset_option|sudo|include|omit|seal|unseal|constant|prefix|postfix|"
    r"infix|alias|module|prelude"
)

# Top-level command starts, extending `proof_lengths.COMMAND` with Lean 4, Batteries, Aesop,
# Mathlib, CSLib, and repository custom commands so subsequent commands are not absorbed into a
# preceding private declaration.
EXT_COMMAND = re.compile(
    rf"^(?:@\[|#[A-Za-z_]|{_EXT_MODIFIERS}"
    rf"(?:{_SHARED_COMMAND_WORDS}|{_COL0_ONLY_COMMAND_WORDS})\b)",
    re.M,
)

# Known `#`-commands recognized on indented lines (excludes `Finset.card` notation like `#s`).
_INDENTED_HASH_CMD = (
    r"#(?:check|check_failure|check_tactic|check_tactic_failure|check_simp|check_assertions|"
    r"eval|synth|exit|print|where|version|reduce|guard|guard_expr|guard_msgs|guard_panic|"
    r"info_trees|time|discr_tree_key|discr_tree_simp_key|with_exporting|import_path|"
    r"show_deprecated_modules|dump_async_env_state|grind_lint|widget|html|lint|list_linters|"
    r"show_unused|instances|help|find|find_syntax|find_home|conv|whnf|whnfR|simp|norm_num|push|"
    r"explode|min_imports|reset_min_imports|import_bumps|count_heartbeats|whats_new|defeq_abuse|"
    r"deprecate|adaptation_note|show_imports|norm_imports|redundant_imports|trans_imports|"
    r"long_names|long_instances|clear_deprecations|allow_unused_tactic|sample|test|"
    r"postprocess_traces|print_fun_prop_theorems|unfold\?|rw\?\?|parse|loogle|leansearch|search)"
)

# Indented line starters at bracket depth 0 that begin a separate command rather than a term/tactic
# inside a declaration body.
_INDENTED_COMMAND_START = re.compile(
    rf"^(?:@\[|{_INDENTED_HASH_CMD}(?![A-Za-z0-9_])|{_SINGLE_MODIFIER}\s+|(?:{_SHARED_COMMAND_WORDS})\b)"
)

# Strictly reserved Lean 4 command keywords (plus Mathlib `lemma`) that cannot occur as bare terms
# at bracket depth 0 inside a declaration body (excluding dot-projections, backtick Name literals,
# and guillemet-escaped identifiers). Catches same-line commands and `open ... in theorem ...`.
_INLINE_COMMAND_KW = re.compile(
    r"(?<![\w'.!?`«])(?:theorem|lemma|def|abbrev|opaque|axiom|instance|structure|class|"
    r"inductive|coinductive|example|namespace|section|end|mutual|universe|variable|attribute|"
    r"syntax|macro|macro_rules|elab|elab_rules|notation|initialize|builtin_initialize|export|"
    r"grind_pattern|init_grind_norm|simproc|dsimproc|unif_hint|run_cmd|run_elab|run_meta)"
    r"(?![\w'!?»])"
)

_CLOSING_DELIMS = ")]}⟩⦄"
# Column-0 words that legitimately continue a theorem/lemma/def/abbrev body rather than start a new
# unrecognized command (matched only at a token boundary so e.g. `by! helper` is not misclassified).
_COL0_CONTINUATION = re.compile(
    r"(?:where|termination_by|decreasing_by|deriving|by|in|with|then|else|do)"
    r"(?:$|[ \t\r([{⟨⦃;])"
)
# Column-0 string, raw-string, or char literals (masked to spaces in `syntax`, preserved in `code`).
_COL0_LITERAL = re.compile(r'["\']|r#*"')
_DEPTH_OR_NL = re.compile(r"[([{⟨⦃)\]}⟩⦄\n]")

_DECL_HEADER = re.compile(rf"({_EXT_MODIFIERS})(theorem|lemma|def|abbrev)(?![\w'!?])")
_PREFIX_HEAD = re.compile(
    r"(?:open|set_option|unset_option|sudo\s+set_option|unlock_limits|include|omit|variable|"
    r"attribute|unseal|seal|unsuppress_compilation|postprocess_traces|store_traces_as|"
    r"whatsnew|#[A-Za-z_]\w*)\b"
)
_PREFIX_SCAN = re.compile(
    r"(?P<open>[(\[{⟨⦃])|(?P<close>[)\]}⟩⦄])"
    r"|(?<![\w'.!?])(?P<in>in)(?![\w'!?])"
    r"|(?<![\w'.!?])(?P<stop>theorem|lemma|def|abbrev|structure|class|inductive|coinductive|"
    r"instance|opaque|axiom|example|namespace|section|end|mutual)(?![\w'!?])"
)
_PLAIN_IDENT = re.compile(rf"^[{_ID_FIRST}][{_ID_REST}]*$")

_IMPORT_MOD_PAT = rf"[{_ID_FIRST}][{_ID_REST}]*(?:\.[{_ID_FIRST}][{_ID_REST}]*)*"
_IMPORT_LINE_RE = re.compile(
    rf"^[ \t]*(?P<pub>public\s+)?(?:private\s+)?(?P<meta>meta\s+)?import\s+(?P<all>all\s+)?(?P<mod>{_IMPORT_MOD_PAT})",
    re.M,
)
_IMPORT_ALL_RE = re.compile(
    rf"^[ \t]*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+all\s+({_IMPORT_MOD_PAT})",
    re.M,
)
_IMPORT_ALL_GIT_GREP_RE = (
    r"(^|[^[:alnum:]_'!?])import"
    r"([[:space:]]+all([[:space:]]|«|$|--|/-)|[[:space:]]*($|--|/-))"
)
_MODULE_LINE_RE = re.compile(r"^[ \t]*(?:module|prelude)\b[^\n]*$", re.M)
_SHAKE_KEEP_ALL_RE = re.compile(r"(?:^|[^-\w])shake:\s*keep-all\b")
_SHAKE_KEEP_LINE_RE = re.compile(r"(?:^|[^-\w])shake:\s*keep(?![-\w])")


def _tactic_pat(*tokens: str, extra: str | None = None) -> re.Pattern[str]:
    """Build a word-boundary pattern allowing trailing `!` or `?` on tactic names."""
    body = "|".join(re.escape(t) for t in tokens)
    pat = rf"(?<![A-Za-z0-9_'])(?:{body})(?![A-Za-z0-9_'])"
    if extra:
        pat = f"(?:{pat}|{extra})"
    return re.compile(pat)


def _tactic_spec(
    hint: str, *tokens: str, extra: str | None = None
) -> tuple[str, tuple[str, ...], str | None]:
    """Bundle a display hint, deduplicated usage tokens, and optional extra regex."""
    return (hint, tuple(dict.fromkeys(tokens)), extra)


_WRAM_OMEGA_INIT_TOKENS: tuple[str, ...] = (
    "wram_arith", "wramArith", "wramArithExt", "isPowerOfTwo",
    "WramOmega", "Tactic.WramOmega",
)
_STRIDE_OMEGA_TOKENS: tuple[str, ...] = (
    "stride_omega", "strideOmega", "runOnGoal", "prove?",
    "mul_add_le_of_lt", "mul_trichotomy",
    "two_mul_pow_le_of_lt", "two_pow_trichotomy",
    "StrideOmega", "Tactic.StrideOmega",
    *_WRAM_OMEGA_INIT_TOKENS,
)

# Single-tactic Mathlib modules and leaf pure-tactic `CslibFrontier.Tactic.*` modules mapped to
# `(display_hint, tokens, optional_extra_regex)`.
# Each entry covers the module's tactic names (including `!`/`?` variants via boundary),
# attributes, simp sets, exported helper lemmas/simprocs, implicit discharger callers (e.g.
# `positivity`/`field_simp`/`bound` calling `NormNum` extensions, or
# `gcongr`/`field_simp`/`linear_combination` calling `Positivity`), `hint`/`try?` where
# registered, the module's meta/tactic namespace for metaprogramming code, and every token of any
# tracked `CslibFrontier.Tactic.*` module it publicly re-exports.
_TACTIC_IMPORT_SPECS: dict[str, tuple[str, tuple[str, ...], str | None]] = {
    "Mathlib.Tactic.Ring": _tactic_spec(
        "`ring` / `ring_nf`",
        "ring", "ring1", "ring_nf", "ring1_nf", "ring2",
        "linear_combination", "linear_combination'", "polyrith",
        "name_poly_vars", "name_power_vars", "hint", "Tactic.Ring", "Tactic.RingNF",
    ),
    "Mathlib.Tactic.Ring.RingNF": _tactic_spec(
        "`ring_nf` / `ring`",
        "ring_nf", "ring1_nf", "ring", "ring1", "hint", "Tactic.Ring", "Tactic.RingNF",
    ),
    "Mathlib.Tactic.Linarith": _tactic_spec(
        "`linarith` / `nlinarith`",
        "linarith", "nlinarith", "polyrith", "hint", "Tactic.Linarith",
    ),
    "Mathlib.Tactic.NormNum": _tactic_spec(
        "`norm_num` (or an implicit caller such as `positivity`/`field_simp`/`bound`/`gcongr`)",
        "norm_num", "norm_num1", "norm_cast", "push_cast",
        "positivity", "field_simp", "field", "bound",
        "gcongr", "gconvert", "gcongr_discharger", "grw",
        "finiteness", "cancel_denoms", "linear_combination", "linear_combination'",
        "hint", "try?", "Tactic.NormNum", "Meta.NormNum",
    ),
    "Mathlib.Tactic.Positivity": _tactic_spec(
        "`positivity` (or a discharger caller such as `gcongr`/`field_simp`/`linarith`)",
        "positivity", "gcongr", "gconvert", "gcongr_discharger", "grw",
        "field_simp", "field", "finiteness", "bound",
        "linear_combination", "linear_combination'",
        "nlinarith", "linarith", "aesop", "hint", "try?",
        "Tactic.Positivity", "Meta.Positivity",
    ),
    "Mathlib.Tactic.FieldSimp": _tactic_spec(
        "`field_simp`",
        "field_simp", "field_simp_discharge", "field_simps",
        "fieldEq", "fieldLe", "fieldLt", "hint", "try?", "Tactic.FieldSimp",
        extra=(
            r"(?<![A-Za-z0-9_'])(?:d?simp(?:_all)?|simpa)[!?]?"
            r"(?:\s+(?:[+-][A-Za-z0-9_]+|only|\((?:[^()\n]|\([^()\n]*\))*\)))*"
            r"\s*\[[^\]]*\bfield\b"
            r"|(?:(?<![A-Za-z0-9_'])(?:attribute|(?:builtin_)?d?simproc)\s*|@)\[[^\]]*\bfield\b"
        ),
    ),
    "Mathlib.Tactic.FinCases": _tactic_spec(
        "`fin_cases`",
        "fin_cases", "Tactic.FinCases",
    ),
    "Mathlib.Tactic.IntervalCases": _tactic_spec(
        "`interval_cases`",
        "interval_cases", "Tactic.IntervalCases",
    ),
    "Mathlib.Tactic.LinearCombination": _tactic_spec(
        "`linear_combination`",
        "linear_combination", "linear_combination'", "Tactic.LinearCombination",
    ),
    "Mathlib.Tactic.Abel": _tactic_spec(
        "`abel` / `abel_nf`",
        "abel", "abel1", "abel_nf", "hint", "Tactic.Abel",
    ),
    "Mathlib.Tactic.GCongr": _tactic_spec(
        "`gcongr` / `gconvert` / `rel`",
        "gcongr", "gconvert", "gcongr_discharger", "gcongr_forward",
        "rel", "hint", "Tactic.GCongr",
        extra=r"(?<![A-Za-z0-9_'])gcongrHole%",
    ),
    "Mathlib.Tactic.NoncommRing": _tactic_spec(
        "`noncomm_ring`",
        "noncomm_ring", "hint", "try?", "Tactic.NoncommRing",
    ),
    "Mathlib.Tactic.Tauto": _tactic_spec(
        "`tauto`",
        "tauto", "hint", "Tactic.Tauto",
    ),
    "Mathlib.Tactic.SplitIfs": _tactic_spec(
        "`split_ifs`",
        "split_ifs", "Tactic.SplitIfs",
    ),
    "Mathlib.Tactic.Group": _tactic_spec(
        "`group`",
        "group", "hint", "Tactic.Group",
    ),
    "Mathlib.Tactic.Zify": _tactic_spec(
        "`zify`",
        "zify", "zify_simps", "qify", "Tactic.Zify",
    ),
    # Leaf pure-tactic `CslibFrontier.Tactic.*` modules whose transitive `public import` closure
    # contains ONLY `CslibFrontier.Init`, `CslibFrontier.Tactic.*.Init`, and other tracked
    # `CslibFrontier.Tactic.*` modules (with every re-exported module's tokens unioned in), with
    # NO external `Mathlib.*` or library `public import`s and NO global `simp`, `fun_prop`, Aesop,
    # or `positivity` extensions.
    #
    # Modules that `public import` library or Mathlib modules—including `LinarithCast` (whose
    # `public import Mathlib.Tactic.Linarith` transitively re-exports `NormNum`, `Zify`, etc.),
    # `GameHop`, `EncLen`, `LRATTauto`, `Fits`, `FinIndex`, `FinsetCard`, `CircuitBound`,
    # `CommuteLeft`, `ENNRealToReal`, `PMFSwap`, `Realize`, `SuppCases`, `Synthesis`, and
    # `UniformRelabel`—are intentionally excluded because clients may legitimately import them for
    # re-exported declarations or tactics without naming this module's tactic. Internal helpers
    # (`BindChain`, `CertificatePreparation`, `FailureNote`) and global extension/rule-bundle
    # modules (`Degree`, `FOOperator`, `FirstOrder`, `LogSpace`, `Negligible`, `PPT`, `PolyTime`,
    # `PositivityLemma`, `RealizePPT`, `Space`, `ValidProg`) are likewise excluded.
    "CslibFrontier.Tactic.OptionMatch": _tactic_spec(
        "`option_match_to_elim`",
        "option_match_to_elim", "optionMatchToElim", "OptionMatch", "Tactic.OptionMatch",
    ),
    "CslibFrontier.Tactic.StrideOmega": _tactic_spec(
        "`stride_omega` / `wram_arith`",
        *_STRIDE_OMEGA_TOKENS,
    ),
    "CslibFrontier.Tactic.SumMatch": _tactic_spec(
        "`sum_match_to_elim`",
        "sum_match_to_elim", "sumMatchToElim", "SumMatch", "Tactic.SumMatch",
    ),
    "CslibFrontier.Tactic.UpdateSimp": _tactic_spec(
        "`update_simp` / `stride_omega` / `wram_arith`",
        "update_simp", "updateSimp", "reduceUpdate", "reduceUpdateStep",
        "ite_update_of_ne", "ite_update_else_same_of_ne",
        "ite_update_then_of_ne", "ite_update_else_of_ne",
        "ite_update_then_of_eq", "ite_update_else_of_eq",
        "UpdateSimp", "Tactic.UpdateSimp",
        *_STRIDE_OMEGA_TOKENS,
    ),
    "CslibFrontier.Tactic.WramOmega": _tactic_spec(
        "`wram_omega` / `wram_arith`",
        "wram_omega", "wram_omega_silent", "wramOmega", "wramOmegaSilent",
        "unnecessaryWramOmega", "tryProve", "proveOmega?",
        *_WRAM_OMEGA_INIT_TOKENS,
    ),
}

TACTIC_IMPORT_TOKENS: dict[str, tuple[str, ...]] = {
    mod: tokens for mod, (_, tokens, _) in _TACTIC_IMPORT_SPECS.items()
}

TACTIC_IMPORTS: dict[str, tuple[str, re.Pattern[str]]] = {
    mod: (hint, _tactic_pat(*tokens, extra=extra))
    for mod, (hint, tokens, extra) in _TACTIC_IMPORT_SPECS.items()
}

_TACTIC_IMPORT_PREFIXES = ("Tactic.", "«Tactic»")


def _has_tracked_tactic_prefix(text: str) -> bool:
    return any(prefix in text for prefix in _TACTIC_IMPORT_PREFIXES)


def _has_shake_keep_all(text: str, code: str | None = None) -> bool:
    """Whether `text` carries a `-- ... shake: keep-all` pragma in an actual Lean line comment."""
    if "keep-all" not in text:
        return False
    if code is None:
        try:
            code = masks(text)[0]
        except ValueError:
            return False
    return any(
        text.startswith("--", s) and _SHAKE_KEEP_ALL_RE.search(text, s + 2, e) is not None
        for s, e in comment_spans(text, code)
    )


def _line_comment_spans(text: str, code: str) -> list[tuple[int, int]]:
    """Sorted `(start, end)` spans of `-- ...` line comments in `text`."""
    return [(s, e) for s, e in comment_spans(text, code) if text.startswith("--", s)]


def _has_shake_keep_on_span(
    text: str,
    line_comments: list[tuple[int, int]],
    start: int,
    end: int,
    *,
    next_start: int | None = None,
) -> bool:
    """Whether any `--` line comment within `[start, line_end)` (before any following import on
    the same line) carries `shake: keep`."""
    if not line_comments:
        return False
    nl = text.find("\n", end)
    line_end = len(text) if nl == -1 else nl
    if next_start is not None and next_start < line_end:
        line_end = next_start
    idx = bisect.bisect_left(line_comments, (start, 0))
    while idx < len(line_comments):
        cs, ce = line_comments[idx]
        if cs >= line_end:
            break
        if _SHAKE_KEEP_LINE_RE.search(text, cs + 2, ce):
            return True
        idx += 1
    return False


def _skip_header_ws_and_comments(text: str, pos: int) -> int:
    """Advance past header whitespace, `--` line comments, and nested `/- -/` block comments.

    Stops before `/-!` and `/--` doc comments (excluding `/---` dividers), matching
    `scripts/ci/select_guide._skip_ws_and_comments`.
    """
    n = len(text)
    while pos < n:
        ch = text[pos]
        if ch.isspace():
            pos += 1
            continue
        if ch == "-" and pos + 1 < n and text[pos + 1] == "-":
            nl = text.find("\n", pos + 2)
            pos = n if nl < 0 else nl + 1
            continue
        if ch == "/" and pos + 1 < n and text[pos + 1] == "-":
            if text.startswith(("/-!", "/--"), pos) and not text.startswith("/---", pos):
                break
            depth = 1
            pos += 2
            while pos < n and depth > 0:
                if text[pos] == "/" and pos + 1 < n and text[pos + 1] == "-":
                    depth += 1
                    pos += 2
                elif text[pos] == "-" and pos + 1 < n and text[pos + 1] == "/":
                    depth -= 1
                    pos += 2
                else:
                    pos += 1
            continue
        break
    return pos


def _consume_module_ident(text: str, pos: int) -> int:
    """Advance past a `.`-separated Lean module identifier (including `«...»`) in unmasked `text`."""
    n = len(text)
    while pos < n:
        if text[pos] == "«":
            close = text.find("»", pos + 1)
            if close < 0:
                return n
            pos = close + 1
        else:
            start = pos
            while (
                pos < n
                and not text[pos].isspace()
                and text[pos] not in ".«"
                and not text.startswith(("--", "/-"), pos)
            ):
                pos += 1
            if pos == start:
                break
        if pos < n and text[pos] == ".":
            pos += 1
            continue
        break
    return pos


def _line_starts(text: str) -> list[int]:
    """Sorted 0-based start offset of every line in `text` (line 1 starts at 0)."""
    starts = [0]
    pos = text.find("\n")
    while pos != -1:
        starts.append(pos + 1)
        pos = text.find("\n", pos + 1)
    return starts


def _offset_to_line(line_starts: list[int], offset: int) -> int:
    """1-based line number for 0-based character `offset`."""
    return bisect.bisect_right(line_starts, offset)


_HeaderImportSpan = tuple[int, int, bool, bool, bool, str]
_ParsedHeader = tuple[bool, bool, list[_HeaderImportSpan], int]


def _at_header_kw_boundary(text: str, end: int) -> bool:
    return end >= len(text) or text[end].isspace() or text.startswith(("--", "/-"), end)


def _parse_header(text: str) -> _ParsedHeader | None:
    """Parse Lean 4 header returning `(is_module, has_prelude, imports, body_off)` or `None`.

    Each entry in `imports` is `(start, end, is_pub, is_meta, is_all, mod)` using
    `parse_header_spans_text` (preserving 1-to-1 character offsets even with tabs, line-wrapped
    imports, `private import`, comments, and guillemet-quoted `--` / `/-` components).
    `body_off` is positioned past `module`/`prelude` and the final import directive.
    """
    for candidate in (text, text.replace("\t", " ")) if "\t" in text else (text,):
        try:
            seen_module, spans = parse_header_spans_text(candidate, resolve_module_paths=False)
        except AmbiguousHeader:
            continue
        has_prelude = False
        hdr_end = 0
        pos = _skip_header_ws_and_comments(candidate, 0)
        if seen_module and candidate.startswith("module", pos) and _at_header_kw_boundary(candidate, pos + 6):
            hdr_end = pos + 6
            pos = _skip_header_ws_and_comments(candidate, hdr_end)
        if candidate.startswith("prelude", pos) and _at_header_kw_boundary(candidate, pos + 7):
            has_prelude = True
            hdr_end = pos + 7
        parsed: list[_HeaderImportSpan] = []
        body_off = hdr_end
        for stmt_start, imp in spans:
            pos = stmt_start
            if imp.is_public and candidate.startswith("public", pos):
                pos = _skip_header_ws_and_comments(candidate, pos + 6)
            elif not imp.is_public and candidate.startswith("private", pos):
                pos = _skip_header_ws_and_comments(candidate, pos + 7)
            if imp.is_meta and candidate.startswith("meta", pos):
                pos = _skip_header_ws_and_comments(candidate, pos + 4)
            if candidate.startswith("import", pos):
                pos = _skip_header_ws_and_comments(candidate, pos + 6)
            if imp.is_all and candidate.startswith("all", pos):
                pos = _skip_header_ws_and_comments(candidate, pos + 3)
            stmt_end = _consume_module_ident(candidate, pos)
            parsed.append((stmt_start, stmt_end, imp.is_public, imp.is_meta, imp.is_all, imp.module))
            body_off = max(body_off, stmt_end)
        return seen_module, has_prelude, parsed, body_off
    return None


@dataclass(frozen=True)
class Finding:
    """A single dead-code finding in a Lean source file."""

    path: str
    line: int
    kind: str  # "private", "import", "duplicate_import", "pure_import", or "public_pure_import"
    name: str  # full declaration name ("private") or imported module ("import" / "duplicate_import" / "pure_import" / "public_pure_import")
    detail: str

    @property
    def key(self) -> tuple[str, str]:
        return (self.kind, self.name)

    def format(self) -> str:
        return f"{self.path}:{self.line}: {self.detail}"


def _skip_brackets(text: str, pos: int) -> int:
    """Offset immediately after the bracket group opening at `pos`."""
    depth = 0
    for i in range(pos, len(text)):
        ch = text[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth -= 1
            if depth == 0:
                return i + 1
    return len(text)


def _skip_space(text: str, pos: int) -> int:
    while pos < len(text) and text[pos].isspace():
        pos += 1
    return pos


def ext_command_starts(syntax: str) -> list[int]:
    """Offsets of top-level commands in comment/string-masked Lean source."""
    starts: list[int] = []
    header_end = -1
    for match in EXT_COMMAND.finditer(syntax):
        start = match.start()
        if start <= header_end:
            continue
        header_end = start
        while syntax.startswith("@[", header_end):
            header_end = _skip_brackets(syntax, header_end + 1)
            header_end = _skip_space(syntax, header_end)
        if not starts:
            starts.append(start)
            continue
        prev = starts[-1]
        k = start
        while k > prev and syntax[k - 1].isspace():
            k -= 1
        if not COMMAND_PREFIX.search(syntax[max(prev, k - 4):k]):
            starts.append(start)
    return starts


def _parse_private_decl_with_mod(cmd: str) -> tuple[str, str, int, int, int] | None:
    """Internal helper returning `(kw, name, mod_off, kw_off, name_end_off)` for an unattributed
    `private theorem|lemma|def|abbrev`, where `mod_off` is the offset of the declaration's
    modifier span (after any `open ... in` / `set_option ... in` prefixes)."""
    pos = _skip_space(cmd, 0)
    has_attr = False
    while pos < len(cmd):
        if cmd.startswith("@[", pos):
            has_attr = True
            pos = _skip_space(cmd, _skip_brackets(cmd, pos + 1))
            continue
        if _PREFIX_HEAD.match(cmd, pos):
            depth = 0
            in_end: int | None = None
            for tok in _PREFIX_SCAN.finditer(cmd, pos):
                grp = tok.lastgroup
                if grp == "open":
                    depth += 1
                elif grp == "close":
                    depth = max(0, depth - 1)
                elif depth:
                    continue
                elif grp == "in":
                    in_end = tok.end()
                    break
                elif grp == "stop":
                    break
            if in_end is not None:
                pos = _skip_space(cmd, in_end)
                continue
        break
    match = _DECL_HEADER.match(cmd, pos)
    if not match:
        return None
    mods = set(match.group(1).split())
    if "private" not in mods or has_attr:
        return None
    kw = match.group(2)
    name_pos = _skip_space(cmd, match.end())
    name_match = _NAME_RE.match(cmd, name_pos)
    if not name_match:
        return None
    return kw, name_match.group(0), match.start(1), match.start(2), name_match.end()


def parse_private_decl(cmd: str) -> tuple[str, str, int, int] | None:
    """If `cmd` is an unattributed `private theorem|lemma|def|abbrev`, return
    `(kw, name, kw_off, name_end_off)`.

    Handles arbitrarily ordered `@[...]` attribute blocks and `open ... in` / `set_option ... in` /
    `omit ... in` / `include ... in` / `variable ... in` / `attribute ... in` prefixes. Any `@[...]`
    attribute on the declaration suppresses reporting.
    """
    parsed = _parse_private_decl_with_mod(cmd)
    if parsed is None:
        return None
    kw, name, _mod_off, kw_off, name_end_off = parsed
    return kw, name, kw_off, name_end_off


def _has_intervening_command(
    syntax: str, name_end: int, hit_off: int, *, code: str | None = None
) -> bool:
    """Whether `syntax[name_end:hit_off]` contains an unsplit command boundary at bracket depth 0.

    Suppresses false positives when a subsequent command's use of a private declaration stays inside
    the declaration's inferred span:
    1. Any unclassified column-0 non-comment, non-closing-delimiter line (word, symbol, Unicode,
       numeric, or string/char literal, excluding `_COL0_CONTINUATION` words).
    2. An indented separate command (e.g. `  theorem used ...` or `  local ...`).
    3. A reserved Lean command keyword at bracket depth 0 (e.g. two commands on one line, or an
       indented `open ... in theorem ...`).
    """
    depth = 0
    seg_start = name_end
    for tok in _DEPTH_OR_NL.finditer(syntax, name_end, hit_off):
        ch = tok.group(0)
        pos = tok.start()
        if depth == 0 and pos > seg_start:
            if _INLINE_COMMAND_KW.search(syntax, seg_start, pos):
                return True
        if ch in "([{⟨⦃":
            depth += 1
            seg_start = pos + 1
        elif ch in _CLOSING_DELIMS:
            depth = max(0, depth - 1)
            seg_start = pos + 1
        else:
            line_start = pos + 1
            seg_start = line_start
            if depth == 0 and line_start <= hit_off:
                nl = syntax.find("\n", line_start)
                full_end = len(syntax) if nl == -1 else nl
                line = syntax[line_start:full_end].rstrip("\r")
                if line:
                    if line[0] in " \t":
                        if code is not None and _COL0_LITERAL.match(code, line_start):
                            return True
                        if line_start < hit_off:
                            prefix_end = hit_off if nl == -1 or hit_off < nl else nl
                            stripped = syntax[line_start:prefix_end].lstrip(" \t")
                            if stripped and _INDENTED_COMMAND_START.match(stripped):
                                return True
                    elif line[0] not in _CLOSING_DELIMS and not _COL0_CONTINUATION.match(line):
                        return True
    if depth == 0 and hit_off > seg_start:
        if _INLINE_COMMAND_KW.search(syntax, seg_start, hit_off):
            return True
    return False


_ID_REST_RUN_RE = re.compile(rf"[{_ID_REST}]+")
_GUILLEMET_RUN_RE = re.compile(r"«[^«»\n]*»")
_ID_REST_CHAR_RE = re.compile(rf"[{_ID_REST}]")
_ID_LOOKBEHIND_CHAR_RE = re.compile(rf"[{_ID_LOOKBEHIND}]")
_UNIT_RETURN_TYPES = frozenset({"Unit", "PUnit", "_root_.Unit", "_root_.PUnit"})


def _reference_pattern(name: str) -> re.Pattern[str]:
    """Regex matching references to `name` via bare, qualified, dot-notation, or escaped forms."""
    last = name.rsplit(".", 1)[-1]
    alts = [re.escape(last)]
    if last.startswith("«") and last.endswith("»"):
        inner = last[1:-1]
        if _PLAIN_IDENT.fullmatch(inner):
            alts.append(re.escape(inner))
    return re.compile(rf"(?<![{_ID_LOOKBEHIND}])(?:{'|'.join(alts)})(?![{_ID_REST}])")


def _build_rev_trie(targets: set[str]) -> dict[str, object]:
    """Reversed-character trie for linear-time suffix matching after internal `!` / `?`."""
    root: dict[str, object] = {}
    for target in targets:
        node = root
        for ch in reversed(target):
            nxt = node.get(ch)
            if nxt is None:
                nxt = {}
                node[ch] = nxt
            node = nxt  # type: ignore[assignment]
        node[""] = target
    return root


def _index_private_refs(
    code: str,
    plain_targets: set[str],
    guillemet_targets: set[str],
) -> dict[str, list[int]]:
    """Index all boundary-valid start offsets of candidate names in `code` in a single `O(N)` pass.

    Matches `_reference_pattern` identically: for plain identifiers, every match ends at the end of
    a maximal `[_ID_REST]+` run and starts either at the run's beginning or immediately after an
    internal `!` or `?` (matched in linear time via a lazily built reversed trie).
    """
    positions: dict[str, list[int]] = {}
    if plain_targets:
        rev_trie: dict[str, object] | None = None
        has_bang_or_q = "!" in code or "?" in code
        for m in _ID_REST_RUN_RE.finditer(code):
            tok = m.group(0)
            if tok in plain_targets:
                lst = positions.get(tok)
                if lst is None:
                    positions[tok] = [m.start()]
                else:
                    lst.append(m.start())
            if has_bang_or_q and ("!" in tok or "?" in tok) and len(tok) > 1 and (
                "!" in tok[:-1] or "?" in tok[:-1]
            ):
                if rev_trie is None:
                    rev_trie = _build_rev_trie(plain_targets)
                run_start = m.start()
                node: dict[str, object] = rev_trie
                internal_hits: list[tuple[str, int]] = []
                for idx in range(len(tok) - 1, 0, -1):
                    nxt = node.get(tok[idx])
                    if nxt is None:
                        break
                    node = nxt  # type: ignore[assignment]
                    matched = node.get("")
                    if matched is not None and tok[idx - 1] in ("!", "?"):
                        internal_hits.append((matched, run_start + idx))  # type: ignore[arg-type]
                for matched, off in reversed(internal_hits):
                    lst = positions.get(matched)
                    if lst is None:
                        positions[matched] = [off]
                    else:
                        lst.append(off)
    if guillemet_targets:
        size = len(code)
        for m in _GUILLEMET_RUN_RE.finditer(code):
            tok = m.group(0)
            if tok not in guillemet_targets:
                continue
            s, e = m.start(), m.end()
            if s > 0 and _ID_LOOKBEHIND_CHAR_RE.fullmatch(code[s - 1]):
                continue
            if e < size and _ID_REST_CHAR_RE.fullmatch(code[e]):
                continue
            lst = positions.get(tok)
            if lst is None:
                positions[tok] = [s]
            else:
                lst.append(s)
    return positions


def _extract_decl_sig_info(
    cmd: str, kw_off: int, name_end_off: int
) -> tuple[str, str, str] | None:
    """Return `(binders, return_type, body_op)` for a declaration command, or `None`."""
    try:
        sig_end_rel, body_start_rel = signature_end(cmd[kw_off:])
    except ValueError:
        return None
    sig_end = kw_off + sig_end_rel
    body_op = cmd[sig_end : kw_off + body_start_rel].strip()
    sig_tail = cmd[name_end_off:sig_end]
    depth = 0
    n = len(sig_tail)
    for i, ch in enumerate(sig_tail):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in _CLOSING_DELIMS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            if (i > 0 and sig_tail[i - 1] == ":") or (i + 1 < n and sig_tail[i + 1] == ":"):
                continue
            return sig_tail[:i].strip(), sig_tail[i + 1 :].strip(), body_op
    return sig_tail.strip(), "", body_op


def _has_shake_keep_for_decl(
    text: str,
    code: str,
    all_comments: list[tuple[int, int]],
    line_comments: list[tuple[int, int]],
    start: int,
    name_end: int,
) -> bool:
    """Whether a declaration carries `-- shake: keep` on its header line or immediately preceding
    standalone `--` comment lines (including directly above a preceding `/-- ... -/` docstring)."""
    if not line_comments:
        return False
    if _has_shake_keep_on_span(text, line_comments, start, name_end):
        return True
    # If `start` is immediately preceded by a `/-- ... -/` docstring (without blank lines),
    # allow `-- shake: keep` directly above that docstring as well.
    anchor = start
    if all_comments:
        cidx = bisect.bisect_right(all_comments, (anchor, anchor)) - 1
        while cidx >= 0 and all_comments[cidx][1] > anchor:
            cidx -= 1
        if cidx >= 0:
            dcs, dce = all_comments[cidx]
            if (
                text.startswith("/--", dcs)
                and not text.startswith("/---", dcs)
                and not text[dce:anchor].strip()
                and text[dce:anchor].count("\n") <= 1
            ):
                nl = text.rfind("\n", 0, dcs)
                doc_line_start = 0 if nl == -1 else nl + 1
                if not text[doc_line_start:dcs].strip():
                    anchor = doc_line_start
    idx = bisect.bisect_left(line_comments, (anchor, 0)) - 1
    cur = anchor
    while idx >= 0:
        cs, ce = line_comments[idx]
        gap = text[ce:cur]
        if gap.count("\n") > 1 or (code[ce:cur] and not code[ce:cur].isspace()):
            break
        nl = text.rfind("\n", 0, cs)
        line_start = 0 if nl == -1 else nl + 1
        if text[line_start:cs].strip():
            break
        if _SHAKE_KEEP_LINE_RE.search(text, cs + 2, ce):
            return True
        cur = line_start
        idx -= 1
    return False


def _has_preceding_docstring(
    text: str,
    all_comments: list[tuple[int, int]],
    pos: int,
) -> bool:
    """Whether `pos` is immediately preceded (modulo whitespace and ordinary comments) by a
    `/-- ... -/` doc comment."""
    if not all_comments:
        return False
    idx = bisect.bisect_right(all_comments, (pos, pos)) - 1
    cur = pos
    while idx >= 0:
        cs, ce = all_comments[idx]
        if ce > cur:
            idx -= 1
            continue
        if text[ce:cur].strip():
            return False
        if text.startswith("/--", cs) and not text.startswith("/---", cs):
            return True
        if text.startswith("/-!", cs):
            return False
        cur = cs
        idx -= 1
    return False


def orphaned_private_decls(
    text: str,
    rel: str,
    *,
    code: str | None = None,
    syntax: str | None = None,
) -> list[Finding]:
    """Return orphaned `private` declarations in a checked Lean source file.

    Checks `private theorem|lemma|def|abbrev` under `CslibFrontier/` and `private def|abbrev`
    under `TEST_ROOTS` (never `private theorem|lemma` in tests, and exempting `: Unit`/`: PUnit`
    tactic checks, documented parameterless `where` structure witnesses, and `-- shake: keep`).
    """
    if "private" not in text:
        return []
    is_test = rel.startswith(TEST_ROOTS)
    if is_test and "def" not in text and "abbrev" not in text:
        return []
    if code is None or syntax is None:
        try:
            code, syntax = masks(text)
        except ValueError:
            return []
    if "private" not in syntax:
        return []
    starts = ext_command_starts(syntax)
    if not starts:
        return []
    bounds = starts + [len(syntax)]

    # Collect candidate private declarations in one pass, then index all identifier occurrences in
    # a single O(N) pass over `code` instead of scanning the file per declaration.
    candidates: list[tuple[int, int, str, str, int, int, int, tuple[str, ...], bool]] = []
    plain_targets: set[str] = set()
    guillemet_targets: set[str] = set()
    for start, end in zip(starts, bounds[1:]):
        parsed = _parse_private_decl_with_mod(syntax[start:end])
        if parsed is None:
            continue
        kw, name, mod_off, kw_off, name_end_off = parsed
        if is_test and kw not in ("def", "abbrev"):
            continue
        last = name.rsplit(".", 1)[-1]
        alts: list[str] = []
        use_fallback = False
        if _PLAIN_IDENT.fullmatch(last):
            plain_targets.add(last)
            alts.append(last)
        elif (
            last.startswith("«")
            and last.endswith("»")
            and "«" not in last[1:-1]
            and "»" not in last[1:-1]
            and "\n" not in last
        ):
            guillemet_targets.add(last)
            alts.append(last)
            inner = last[1:-1]
            if _PLAIN_IDENT.fullmatch(inner):
                plain_targets.add(inner)
                alts.append(inner)
        else:
            use_fallback = True
        candidates.append(
            (start, end, kw, name, mod_off, kw_off, name_end_off, tuple(alts), use_fallback)
        )

    if not candidates:
        return []

    ref_positions = _index_private_refs(code, plain_targets, guillemet_targets)
    prefixes: list[tuple[int, str]] | None = None
    listed: set[str] | None = None
    listed_suffixes: set[str] = set()
    line_starts: list[int] | None = None
    all_comments: list[tuple[int, int]] | None = None
    line_comments: list[tuple[int, int]] | None = None
    findings: list[Finding] = []

    for start, end, kw, name, mod_off, kw_off, name_end_off, alts, use_fallback in candidates:
        name_end = start + name_end_off
        if use_fallback:
            ref_pat = _reference_pattern(name)
            if ref_pat.search(code, 0, start) or ref_pat.search(code, end):
                continue
            last_hit: int | None = None
            for m in ref_pat.finditer(code, name_end, end):
                last_hit = m.start()
        else:
            used_outside = False
            last_hit = None
            for alt in alts:
                pos_list = ref_positions.get(alt)
                if not pos_list:
                    continue
                if pos_list[0] < start or pos_list[-1] >= end:
                    used_outside = True
                    break
                hi = bisect.bisect_left(pos_list, end) - 1
                if hi >= 0 and pos_list[hi] >= name_end:
                    if last_hit is None or pos_list[hi] > last_hit:
                        last_hit = pos_list[hi]
            if used_outside:
                continue

        if last_hit is not None and _has_intervening_command(
            syntax, name_end, last_hit, code=code
        ):
            continue

        if is_test:
            cmd = syntax[start:end]
            sig_info = _extract_decl_sig_info(cmd, kw_off, name_end_off)
            if sig_info is not None:
                binders, ret_type, body_op = sig_info
                if kw == "def" and ret_type in _UNIT_RETURN_TYPES:
                    continue
                if kw == "def" and body_op == "where" and not binders:
                    if all_comments is None:
                        all_comments = comment_spans(text, code)
                    if _has_preceding_docstring(text, all_comments, start + mod_off):
                        continue
            if "keep" in text:
                if all_comments is None:
                    all_comments = comment_spans(text, code)
                if line_comments is None:
                    line_comments = [(s, e) for s, e in all_comments if text.startswith("--", s)]
                if _has_shake_keep_for_decl(text, code, all_comments, line_comments, start, name_end):
                    continue

        if listed is None:
            listed = set(ccf.listed_identifiers(text))
            listed_suffixes = {tok.rsplit(".", 1)[-1] for tok in listed if "." in tok}
        last = name.rsplit(".", 1)[-1]
        if listed and (name in listed or last in listed or last in listed_suffixes):
            continue
        decl_off = start + kw_off
        if prefixes is None:
            prefixes = scope_prefixes(syntax)
        prefix = prefixes[bisect.bisect_right(prefixes, decl_off, key=lambda x: x[0]) - 1][1]
        full_name = name.removeprefix("_root_.") if name.startswith("_root_.") else prefix + name
        if line_starts is None:
            line_starts = _line_starts(text)
        line = _offset_to_line(line_starts, decl_off)
        if is_test:
            detail = (
                f"orphaned `private {kw} {name}` has no references in this file "
                "(remove it, use it, turn a witness into `example`, or add `-- shake: keep` "
                "if it is an intentional compile-time witness)"
            )
        else:
            detail = (
                f"orphaned `private {kw} {name}` has no references in this file "
                "(remove it, use it, or make it public if it is intended API)"
            )
        findings.append(
            Finding(
                path=rel,
                line=line,
                kind="private",
                name=full_name,
                detail=detail,
            )
        )
    return findings


def _format_import_directive(is_pub: bool, is_meta: bool, is_all: bool, mod: str) -> str:
    parts: list[str] = []
    if is_pub:
        parts.append("public")
    if is_meta:
        parts.append("meta")
    parts.append("import")
    if is_all:
        parts.append("all")
    parts.append(mod)
    return " ".join(parts)


def duplicate_imports(
    text: str,
    rel: str,
    *,
    parsed_header: _ParsedHeader | None = None,
) -> list[Finding]:
    """Return exact duplicate and same-phase subsumed import directives in a Lean header.

    Preserves valid Lean 4 incomparable pairs (`public import M` + `import all M`) and valid
    cross-phase pairs (`import M` + `meta import M`).
    """
    if "import" not in text:
        return []
    header = parsed_header if parsed_header is not None else _parse_header(text)
    if header is None:
        return []
    _, _, header_imports, _ = header
    if len(header_imports) < 2:
        return []

    by_phase_mod: dict[tuple[str, bool], list[tuple[int, int, bool, bool, bool, str]]] = defaultdict(
        list
    )
    for idx, (start, _end, is_pub, is_meta, is_all, mod) in enumerate(header_imports):
        by_phase_mod[(mod, is_meta)].append((idx, start, is_pub, is_meta, is_all, mod))

    if len(by_phase_mod) == len(header_imports):
        return []

    line_starts: list[int] | None = None
    findings: list[Finding] = []
    for entries in by_phase_mod.values():
        if len(entries) < 2:
            continue
        # First flag any entry strictly subsumed by another directive in the same phase.
        subsumed_idxs: set[int] = set()
        for idx, start, is_pub, is_meta, is_all, mod in entries:
            subsumer = next(
                (
                    other
                    for other in entries
                    if other[0] != idx
                    and other[2] >= is_pub
                    and other[4] >= is_all
                    and (other[2], other[4]) != (is_pub, is_all)
                ),
                None,
            )
            if subsumer is not None:
                subsumed_idxs.add(idx)
                if line_starts is None:
                    line_starts = _line_starts(text)
                line = _offset_to_line(line_starts, start)
                sup_line = _offset_to_line(line_starts, subsumer[1])
                sub_form = _format_import_directive(is_pub, is_meta, is_all, mod)
                sup_form = _format_import_directive(subsumer[2], subsumer[3], subsumer[4], mod)
                findings.append(
                    Finding(
                        path=rel,
                        line=line,
                        kind="duplicate_import",
                        name=mod,
                        detail=(
                            f"redundant `{sub_form}` is subsumed by `{sup_form}` on line {sup_line} "
                            "(remove the redundant import)"
                        ),
                    )
                )
        # Among non-subsumed entries, flag exact duplicates of an earlier identical directive.
        first_by_kind: dict[tuple[bool, bool], int] = {}
        for idx, start, is_pub, is_meta, is_all, mod in entries:
            if idx in subsumed_idxs:
                continue
            kind_key = (is_pub, is_all)
            if kind_key not in first_by_kind:
                first_by_kind[kind_key] = start
                continue
            if line_starts is None:
                line_starts = _line_starts(text)
            line = _offset_to_line(line_starts, start)
            first_line = _offset_to_line(line_starts, first_by_kind[kind_key])
            dup_form = _format_import_directive(is_pub, is_meta, is_all, mod)
            findings.append(
                Finding(
                    path=rel,
                    line=line,
                    kind="duplicate_import",
                    name=mod,
                    detail=(
                        f"duplicate `{dup_form}` (already imported on line {first_line}; "
                        "remove the duplicate)"
                    ),
                )
            )
    findings.sort(key=lambda f: (f.line, f.name))
    return findings


def _is_import_only_hub(syntax: str, body_off: int | None = None) -> bool:
    """Whether `syntax` (comments/strings masked) contains only `module`/`prelude` and `import`s."""
    if body_off is not None:
        tail = syntax[body_off:]
        if body_off == 0:
            tail = _MODULE_LINE_RE.sub("", tail)
        return not tail.strip()
    stripped = _IMPORT_LINE_RE.sub("", syntax)
    stripped = _MODULE_LINE_RE.sub("", stripped)
    return not stripped.strip()


def unused_tactic_imports(
    text: str,
    rel: str,
    *,
    code: str | None = None,
    syntax: str | None = None,
    parsed_header: _ParsedHeader | None = None,
) -> list[Finding]:
    """Return clearly unused single-tactic imports (`Mathlib.Tactic.*` / `CslibFrontier.Tactic.*`)."""
    if not _has_tracked_tactic_prefix(text):
        return []
    if code is None or syntax is None:
        try:
            code, syntax = masks(text)
        except ValueError:
            return []
    if _has_shake_keep_all(text, code):
        return []
    header = parsed_header if parsed_header is not None else _parse_header(text)
    if header is not None:
        _, _, header_imports, body_off = header
        if _is_import_only_hub(syntax, body_off):
            return []
        body = syntax[body_off:]
    else:
        if _is_import_only_hub(syntax):
            return []
        header_imports = [
            (
                m.start(),
                m.end(),
                bool(m.group("pub")),
                bool(m.group("meta")),
                bool(m.group("all")),
                m.group("mod"),
            )
            for m in _IMPORT_LINE_RE.finditer(syntax)
        ]
        body = _IMPORT_LINE_RE.sub("", syntax)
    line_comments = _line_comment_spans(text, code) if "keep" in text else []
    keep_marked: set[str] = set()
    private_tactics: list[tuple[int, str]] = []
    for idx, (start, end, is_pub, is_meta, is_all, mod) in enumerate(header_imports):
        if is_pub or is_meta or is_all:
            continue
        if mod in TACTIC_IMPORTS:
            next_start = header_imports[idx + 1][0] if idx + 1 < len(header_imports) else None
            if _has_shake_keep_on_span(text, line_comments, start, end, next_start=next_start):
                keep_marked.add(mod)
                continue
            private_tactics.append((start, mod))
    if not private_tactics:
        return []
    line_starts: list[int] | None = None
    findings: list[Finding] = []
    seen_mods: set[str] = set()
    for offset, mod in private_tactics:
        if mod in seen_mods or mod in keep_marked:
            continue
        seen_mods.add(mod)
        hint, pattern = TACTIC_IMPORTS[mod]
        if pattern.search(body):
            continue
        if line_starts is None:
            line_starts = _line_starts(text)
        line = _offset_to_line(line_starts, offset)
        findings.append(
            Finding(
                path=rel,
                line=line,
                kind="import",
                name=mod,
                detail=(
                    f"unused tactic import `{mod}` ({hint} never appears in this file; "
                    "remove it, or replace with a specific math import if needed)"
                ),
            )
        )
    return findings


_PLAIN_IDENT_SEG = rf"[{_ADVISORY_ID_FIRST}][{_ADVISORY_ID_REST}]*"
_PLAIN_DOTTED = rf"{_PLAIN_IDENT_SEG}(?:\.{_PLAIN_IDENT_SEG})*"
_PLAIN_DOTTED_RE = re.compile(rf"^{_PLAIN_DOTTED}$")
_ADVISORY_NAME_RE = re.compile(_PLAIN_DOTTED)
_IDENT_TOKEN_RE = re.compile(_PLAIN_IDENT_SEG)
_DECL_NAME_BOUNDARY_RE = re.compile(r"(?:\Z|[\s:(\[{⟨⦃]|\.\{)")
_PURE_SCOPE_HEAD_RE = re.compile(r"(?:variable|open|set_option|include|omit)\b")
_PURE_SECTION_RE = re.compile(rf"(?P<pub>public\s+)?section(?:\s+(?P<name>{_PLAIN_DOTTED}))?\Z")
_PURE_NAMESPACE_RE = re.compile(rf"namespace\s+(?P<name>{_PLAIN_DOTTED})\Z")
_PURE_END_RE = re.compile(rf"end(?:\s+(?P<name>{_PLAIN_DOTTED}))?\Z")
_PURE_THM_HEADER_RE = re.compile(
    r"((?:(?:public|private|protected|nonrec)\s+)*)(theorem|lemma)(?![\w'!?])"
)
_PURE_FORBIDDEN_CMD_RE = re.compile(
    rf"(?<![\w'.!?`«])(?:where|deriving|local|public|private|protected|noncomputable|"
    rf"unsafe|partial|nonrec|meta|constant|unset_option|sudo|seal|unseal|alias|prefix|"
    rf"postfix|infix|infixl|infixr|notation|notation3|local_notation|module|prelude|"
    rf"add_tactic_doc|add_hint_tactic|deprecate|initialize_simps_projections\?|"
    rf"builtin_\w+|{_SHARED_COMMAND_WORDS})(?![\w'!?»])"
    rf"|{_INDENTED_HASH_CMD}(?![A-Za-z0-9_])"
)
_PUB_NS_SECTION_RE = re.compile(
    rf"(?P<mods>(?:(?:public|noncomputable|meta)\s+)*)section(?:\s+(?P<name>{_PLAIN_DOTTED}))?\Z"
)
_PUB_NS_SCOPE_START_RE = re.compile(
    rf"{_EXT_MODIFIERS}(?:section|namespace|mutual|end)(?![\w'!?])"
)
_PUB_NS_INLINE_SCOPE_RE = re.compile(
    r"(?<![\w'.!?`«])(?:section|namespace|mutual|end)(?![\w'!?»])"
)
_PUB_NS_DECL_RE = re.compile(
    rf"({_EXT_MODIFIERS})(theorem|lemma|def|abbrev|structure|class|inductive|coinductive|"
    rf"opaque|axiom)(?![\w'!?])"
)
_GROWTH_POLY_RE = _tactic_pat("growth_poly")
_MEM_FRAME_RE = _tactic_pat("mem_frame", "struct_frame", "wram_call")
_REGS_FRAME_RE = _tactic_pat("regs_frame", "mem_frame", "struct_frame", "wram_call")
_CP_STEP_RE = _tactic_pat("cp_step")
# Pure-lemma modules (and CounterProgram rule modules) whose unattributed lemmas are probed
# dynamically via `env.contains` by repo tactics without being named at the call site. Kept when
# a probing tactic appears in the importer. Consistency against `Automation.lean`,
# `Negligible.lean`, and `CounterProgram/Step.lean` is checked in `test_check_dead_code.py`.
_DYNAMICALLY_PROBED_MODULES: dict[str, re.Pattern[str]] = {
    "CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength": _GROWTH_POLY_RE,
    "CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts": _GROWTH_POLY_RE,
    "CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops": _tactic_pat(
        "growth_poly", "negligible"
    ),
    "CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.AllBranches": (
        _CP_STEP_RE
    ),
    "CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Block": (
        _CP_STEP_RE
    ),
}
# Exact lemma short names probed dynamically by repo tactics via `J ++ `<name>`` (`MemFrame.lean:829`,
# `Frame.lean:97`). Suffix `*_apply` is handled alongside for `Automation.lean:350`.
_DYNAMIC_SHORT_NAME_PROBES: dict[str, re.Pattern[str]] = {
    "mem_eq": _MEM_FRAME_RE,
    "regs_eq": _REGS_FRAME_RE,
}
_ENV_SEARCH_TACTIC_RE = re.compile(
    r"(?<![\w'.`«])(?:"
    r"exact\?|apply\?|rw\?\??|have\?|hint|try\?|"
    r"library_search|loogle|leansearch|set_library_suggestions|"
    r"assert_not_exists|assert_not_imported|assert_no_sorry|"
    r"(?:insert_)?to_(?:additive|dual)(?:_for|_translation|_name_hint|_insert_cast(?:_fun)?)?"
    r")(?![\w'!?»])"
    r"|(?<![\w'`«])(?:"
    r"getEnv|getConstInfo[\w']*|findConstVal\?|"
    r"(?:resolve|realize)GlobalConst[\w']*|containsOnBranch|findAsync\?"
    r")(?![\w'!?»])"
    r"|\.(?:constants|contains|find\?)(?![\w'!?»])"
    r"|(?<![\w'!?`«])suggestions\s*:="
    r"|(?<![\w'])\+suggestions(?![\w'!?»])"
    r"|#find(?![\w'!?»])"
)
_OPEN_OR_EXPORT_RE = re.compile(r"(?<![\w'.!?`«])(?:open|export)(?![\w'!?»])")
_SCOPED_BRACKET_RE = re.compile(r"(?<![\w'.!?`«])scoped\s*\[([^\]]+)\]")
_OPEN_STOP_SCAN_RE = re.compile(
    r"(?P<open>[(\[{⟨⦃])|(?P<close>[)\]}⟩⦄])"
    r"|(?P<semi>;)|(?P<assign>:=)|(?P<nl>\n)"
    r"|(?<![\w'.!?`«])(?P<in>in)(?![\w'!?»])"
)
# Strictly core-reserved Lean 4 command starters (cannot be bare namespace segments in `open` /
# `export`; excludes non-reserved names such as `linear_rule`, `register_*`, `alias`, `lemma`, and
# `scoped`).
_OPEN_STOP_LINE_RE = re.compile(
    r"^(?:@\[|#|(?:"
    r"theorem|def|abbrev|opaque|axiom|instance|structure|class|inductive|coinductive|"
    r"example|namespace|section|end|mutual|universe|variable|attribute|set_option|"
    r"include|omit|open|export|syntax|macro|macro_rules|elab|elab_rules|notation|"
    r"infixl|infixr|initialize|builtin_initialize|deriving|public|private|protected|"
    r"noncomputable|unsafe|partial|nonrec|local|meta|run_cmd|import"
    r")(?![\w'!?]))"
)
_UNSAFE_LEX_SPECIAL = re.compile(r'--|/-|«|(?<![\w\'!?.])r#+"|"|\'')
_STR_BRACE_OR_END = re.compile(r'[\\"{]')
_LIB_MOD_PREFIX = "CslibFrontier."
DEFAULT_ANNOTATION_LIMIT = 20
_SUMMARY_ROW_LIMIT = 50
_ScopeEntry = tuple[str, str | None, bool, bool]


@dataclass(frozen=True)
class PureLemmaInfo:
    """Summary of a strictly pure-lemma, zero-attribute `CslibFrontier` `module`."""

    short_names: tuple[str, ...]
    pub_imports: tuple[str, ...]
    namespaces: frozenset[str]


def _ns_prefixes(dotted: str) -> set[str]:
    parts = [p for p in dotted.split(".") if p]
    return {".".join(parts[: i + 1]) for i in range(len(parts))}


def _has_balanced_brackets(text: str, start: int, end: int) -> bool:
    depth = 0
    for tok in _DEPTH_OR_NL.finditer(text, start, end):
        ch = tok.group(0)
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in _CLOSING_DELIMS:
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def _has_unsafe_lex_syntax(text: str) -> bool:
    """Whether `text` contains syntax that `proof_lengths.masks` cannot safely blank for check #3:
    guillemet-escaped identifiers (`«...»`), any unescaped `{` inside a non-raw string literal
    (covering both `s!"... {expr}"` interpolations and custom `interpolatedStr` macros), or an
    unterminated block comment, raw string, or string literal."""
    if "«" not in text and ('"' not in text or "{" not in text):
        return False
    size = len(text)
    depth = 0
    i = 0
    while i < size:
        if depth:
            match = COMMENT_SPECIAL.search(text, i)
            if not match:
                return True
            depth += 1 if match[0] == "/-" else -1
            i = match.end()
            continue
        match = _UNSAFE_LEX_SPECIAL.search(text, i)
        if not match:
            return False
        j = match.start()
        tok = match[0]
        if tok == "--":
            end = text.find("\n", j + 2)
            i = size if end < 0 else end + 1
        elif tok == "/-":
            depth = 1
            i = j + 2
        elif tok == "«":
            return True
        elif tok == "'":
            lit = CHAR_LITERAL.match(text, j)
            i = lit.end() if lit else j + 1
        elif tok != '"':
            close = '"' + tok[1:-1]
            end = text.find(close, match.end())
            if end < 0:
                return True
            i = end + len(close)
        else:
            k = j + 1
            while k < size:
                m = _STR_BRACE_OR_END.search(text, k)
                if not m:
                    return True
                ch = m[0]
                if ch == "\\":
                    k = m.start() + 2
                elif ch == "{":
                    return True
                else:
                    k = m.end()
                    break
            else:
                return True
            i = k
    return depth != 0


def _pop_scope(stack: list[_ScopeEntry], name: str | None) -> bool:
    """Pop scope entry/entries matching `end [name]`; return False on mismatch."""
    if name is None:
        if not stack or stack[-1][1] is not None:
            return False
        stack.pop()
        return True
    parts = name.split(".")
    if len(stack) < len(parts):
        return False
    for part in reversed(parts):
        if stack[-1][1] != part:
            return False
        stack.pop()
    return True


def _iter_header_imports(
    text: str,
    *,
    parsed_header: _ParsedHeader | None = None,
) -> tuple[bool, list[_HeaderImportSpan], int]:
    """Parse Lean 4 header imports via `_parse_header` (handling line-wrapped imports, `private
    import`, tabs, comments, and guillemets consistently).

    Returns `(is_module, imports, body_off)` where each entry is
    `(start, end, is_pub, is_meta, is_all, mod)` and `body_off` lies past `module`/`prelude` and
    the final import directive. Returns `(False, [], pos)` on `prelude` or ambiguous headers.
    """
    header = parsed_header if parsed_header is not None else _parse_header(text)
    if header is None:
        return False, [], 0
    seen_module, has_prelude, imports, body_off = header
    if has_prelude:
        return False, [], body_off
    return seen_module, imports, body_off


def _extract_header_pub_imports(text: str) -> tuple[str, ...]:
    """Deduplicated non-meta, non-`all` `public import`s from a `module` header (reusing
    `scripts/ci/select_guide.parse_header_details_text`)."""
    try:
        is_mod, header_imports = parse_header_details_text(text)
    except AmbiguousHeader:
        return ()
    if not is_mod:
        return ()
    return tuple(
        dict.fromkeys(
            imp.module
            for imp in header_imports
            if imp.is_public and not imp.is_meta and not imp.is_all
        )
    )


def _full_name_in_stack(stack: list[_ScopeEntry], name: str) -> str:
    if name.startswith("_root_."):
        return name.removeprefix("_root_.")
    ns_parts = [item[1] for item in stack if item[0] == "ns" and item[1] is not None]
    return ".".join((*ns_parts, name)) if ns_parts else name


def _advance_ns_depth(syntax: str, start: int, end: int, depth: int) -> tuple[int, bool]:
    """Advance bracket `depth` across `syntax[start:end]`; report negative depth or any depth-0
    inline/indented scope keyword (`section`/`namespace`/`mutual`/`end`)."""
    seg_start = start
    for tok in _DEPTH_OR_NL.finditer(syntax, start, end):
        ch = tok.group(0)
        tpos = tok.start()
        if depth == 0 and tpos > seg_start and _PUB_NS_INLINE_SCOPE_RE.search(syntax, seg_start, tpos):
            return depth, True
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in _CLOSING_DELIMS:
            depth -= 1
            if depth < 0:
                return depth, True
        seg_start = tpos + 1
    if depth == 0 and end > seg_start and _PUB_NS_INLINE_SCOPE_RE.search(syntax, seg_start, end):
        return depth, True
    return depth, False


def _extract_public_namespaces(syntax: str, *, text: str | None = None) -> frozenset[str]:
    """Under-approximate namespaces guaranteed to be publicly registered by a `module` file.

    Only records namespace prefixes of non-`private`, non-`meta` top-level declarations at bracket
    depth 0 marked `public` or inside a non-`meta` `public section` (plus the type's own namespace
    for `structure`, `class`, `inductive`, and `coinductive`). Stops conservatively on unbalanced
    brackets, scope mismatches, or inline/indented scope commands.
    """
    if "«" in syntax:
        return frozenset()
    is_mod, _, body_off = _iter_header_imports(text if text is not None else syntax)
    if not is_mod:
        return frozenset()
    starts = [body_off + s for s in ext_command_starts(syntax[body_off:])]
    if not starts:
        return frozenset()
    depth, drift = _advance_ns_depth(syntax, body_off, starts[0], 0)
    if drift:
        return frozenset()
    bounds = starts + [len(syntax)]
    stack: list[_ScopeEntry] = []
    pub_ns: set[str] = set()
    for start, end in zip(starts, bounds[1:]):
        if depth != 0:
            depth, drift = _advance_ns_depth(syntax, start, end, depth)
            if drift:
                break
            continue
        cmd = syntax[start:end].rstrip()
        pos = _skip_space(cmd, 0)
        while cmd.startswith("@[", pos):
            pos = _skip_space(cmd, _skip_brackets(cmd, pos + 1))
        if pos and not _has_balanced_brackets(cmd, 0, pos):
            break
        rest = cmd[pos:]
        in_public = stack[-1][2] if stack else False
        in_meta = stack[-1][3] if stack else False
        sec_m = _PUB_NS_SECTION_RE.match(rest)
        if sec_m:
            mods = set(sec_m.group("mods").split())
            sec_meta = in_meta or "meta" in mods
            sec_pub = False if sec_meta else (True if "public" in mods else in_public)
            sec_name = sec_m.group("name")
            if sec_name is None:
                stack.append(("sec", None, sec_pub, sec_meta))
            else:
                for part in sec_name.split("."):
                    stack.append(("sec", part, sec_pub, sec_meta))
            continue
        ns_m = _PURE_NAMESPACE_RE.match(rest)
        if ns_m:
            for part in ns_m.group("name").split("."):
                stack.append(("ns", part, in_public, in_meta))
            continue
        if rest == "mutual" or rest.startswith(("mutual ", "mutual\n", "mutual\t")):
            stack.append(("mut", None, in_public, in_meta))
            depth, drift = _advance_ns_depth(syntax, start + pos + len("mutual"), end, 0)
            if drift:
                break
            continue
        end_m = _PURE_END_RE.match(rest)
        if end_m:
            if not _pop_scope(stack, end_m.group("name")):
                break
            continue
        if _PUB_NS_SCOPE_START_RE.match(rest):
            break
        decl_m = _PUB_NS_DECL_RE.match(rest)
        if decl_m and not in_meta:
            mods = set(decl_m.group(1).split())
            if (
                "private" not in mods
                and "meta" not in mods
                and "local" not in mods
                and (in_public or "public" in mods)
            ):
                kw = decl_m.group(2)
                name_pos = _skip_space(rest, decl_m.end())
                name_m = _ADVISORY_NAME_RE.match(rest, name_pos)
                if name_m and _DECL_NAME_BOUNDARY_RE.match(rest, name_m.end()):
                    name = name_m.group(0)
                    if "«" not in name and "_" not in name.split("."):
                        full = _full_name_in_stack(stack, name)
                        if "." in full:
                            pub_ns |= _ns_prefixes(full.rsplit(".", 1)[0])
                        if kw in ("structure", "class", "inductive", "coinductive"):
                            pub_ns |= _ns_prefixes(full)
        depth, drift = _advance_ns_depth(syntax, start + pos, end, 0)
        if drift:
            break
    return frozenset(pub_ns)


def _has_open_scoped_violation(text: str) -> bool:
    """Whether `scoped` appears outside `open scoped` (handles multi-space separation)."""
    for match in re.finditer(r"(?<![\w'.!?`«])scoped(?![\w'!?»])", text):
        k = match.start()
        while k > 0 and text[k - 1].isspace():
            k -= 1
        if not re.search(r"(?<![\w'.!?`«])open\Z", text[max(0, k - 6):k]):
            return True
    return False


def classify_pure_lemma_module(
    text: str,
    *,
    code: str | None = None,
    syntax: str | None = None,
) -> PureLemmaInfo | None:
    """Classify `text` as a strictly pure-lemma, zero-attribute `module`, or return `None`."""
    if ("theorem" not in text and "lemma" not in text) or _has_unsafe_lex_syntax(text):
        return None
    if code is None or syntax is None:
        try:
            code, syntax = masks(text)
        except ValueError:
            return None
    if "@[" in syntax:
        return None
    is_mod, header_imports, body_off = _iter_header_imports(text)
    if not is_mod:
        return None
    pub_imports: list[str] = []
    for _start, _end, is_pub, is_meta, is_all, mod in header_imports:
        if is_pub and (is_meta or is_all):
            return None
        if is_pub:
            pub_imports.append(mod)
    starts = [body_off + s for s in ext_command_starts(syntax[body_off:])]
    if not starts or syntax[body_off : starts[0]].strip():
        return None
    bounds = starts + [len(syntax)]
    has_public = False
    short_names: list[str] = []
    namespaces: set[str] = set()
    stack: list[_ScopeEntry] = []

    for start, end in zip(starts, bounds[1:]):
        cmd = syntax[start:end].rstrip()
        cmd_end = start + len(cmd)
        pos = _skip_space(cmd, 0)
        if not _has_balanced_brackets(syntax, start + pos, cmd_end):
            return None
        while pos < len(cmd) and _PURE_SCOPE_HEAD_RE.match(cmd, pos):
            depth = 0
            in_end: int | None = None
            for tok in _PREFIX_SCAN.finditer(cmd, pos):
                grp = tok.lastgroup
                if grp == "open":
                    depth += 1
                elif grp == "close":
                    depth = max(0, depth - 1)
                elif depth:
                    continue
                elif grp == "in":
                    in_end = tok.end()
                    break
                elif grp == "stop":
                    break
            if in_end is None:
                break
            head_len = len(cmd[pos:in_end].split(None, 1)[0])
            prefix_seg = cmd[pos + head_len : in_end]
            if (
                _has_intervening_command(syntax, start + pos + head_len, start + in_end, code=code)
                or _PURE_FORBIDDEN_CMD_RE.search(prefix_seg)
                or _has_open_scoped_violation(cmd[pos:in_end])
            ):
                return None
            pos = _skip_space(cmd, in_end)
        rest = cmd[pos:]
        in_public = stack[-1][2] if stack else False
        sec_m = _PURE_SECTION_RE.match(rest)
        if sec_m:
            if pos != 0:
                return None
            sec_pub = True if sec_m.group("pub") else in_public
            sec_name = sec_m.group("name")
            if sec_name is None:
                stack.append(("sec", None, sec_pub, False))
            else:
                for part in sec_name.split("."):
                    stack.append(("sec", part, sec_pub, False))
            continue
        ns_m = _PURE_NAMESPACE_RE.match(rest)
        if ns_m:
            if pos != 0:
                return None
            for part in ns_m.group("name").split("."):
                stack.append(("ns", part, in_public, False))
            ns_parts = [item[1] for item in stack if item[0] == "ns" and item[1] is not None]
            if ns_parts:
                namespaces |= _ns_prefixes(".".join(ns_parts))
            continue
        end_m = _PURE_END_RE.match(rest)
        if end_m:
            if pos != 0 or not _pop_scope(stack, end_m.group("name")):
                return None
            continue
        if _PURE_SCOPE_HEAD_RE.match(rest):
            head_len = len(rest.split(None, 1)[0])
            tail = rest[head_len:]
            if (
                _has_intervening_command(syntax, start + pos + head_len, cmd_end, code=code)
                or _PURE_FORBIDDEN_CMD_RE.search(tail)
                or _has_open_scoped_violation(rest)
            ):
                return None
            continue
        thm_m = _PURE_THM_HEADER_RE.match(rest)
        if not thm_m:
            return None
        mods = set(thm_m.group(1).split())
        name_pos = _skip_space(rest, thm_m.end())
        name_m = _ADVISORY_NAME_RE.match(rest, name_pos)
        if not name_m or not _DECL_NAME_BOUNDARY_RE.match(rest, name_m.end()):
            return None
        name = name_m.group(0)
        if not _PLAIN_DOTTED_RE.fullmatch(name) or "_" in name.split("."):
            return None
        # Even `private theorem PrivNs.h` registers `PrivNs` as an openable namespace in `.olean`.
        full = _full_name_in_stack(stack, name)
        if "." in full:
            namespaces |= _ns_prefixes(full.rsplit(".", 1)[0])
        if "private" not in mods:
            short_names.append(name.rsplit(".", 1)[-1])
            if in_public or "public" in mods:
                has_public = True
        body_tail = rest[name_m.end() :]
        if (
            _has_intervening_command(syntax, start + pos + name_m.end(), cmd_end, code=code)
            or _PURE_FORBIDDEN_CMD_RE.search(body_tail)
            or _has_open_scoped_violation(body_tail)
        ):
            return None
    if not has_public or not short_names:
        return None
    return PureLemmaInfo(
        short_names=tuple(dict.fromkeys(short_names)),
        pub_imports=tuple(dict.fromkeys(pub_imports)),
        namespaces=frozenset(namespaces),
    )


class ModuleIndex:
    """Cached local-source index of `CslibFrontier.*` pure-lemma summaries, public imports, and
    guaranteed public namespaces."""

    def __init__(
        self,
        root: Path,
        *,
        preloaded_pub: dict[str, tuple[str, ...]] | None = None,
        preloaded_pure: dict[str, PureLemmaInfo | None] | None = None,
        git_ref: str | None = None,
        override_rels: set[str] | None = None,
        fallback: ModuleIndex | None = None,
    ) -> None:
        self.root = root
        self._git_ref = git_ref
        self._override_rels = override_rels
        self._fallback = fallback
        self._pub_cache: dict[str, tuple[str, ...]] = (
            dict(preloaded_pub) if preloaded_pub is not None else {}
        )
        self._pure_cache: dict[str, PureLemmaInfo | None] = (
            dict(preloaded_pure) if preloaded_pure is not None else {}
        )
        self._pub_ns_cache: dict[str, frozenset[str]] = {}
        self._closure_cache: dict[str, frozenset[str]] = {}

    def _rel_for(self, mod: str) -> str | None:
        if not mod.startswith(_LIB_MOD_PREFIX):
            return None
        return mod.replace(".", "/") + ".lean"

    def _use_fallback(self, rel: str) -> bool:
        return (
            self._fallback is not None
            and self._override_rels is not None
            and rel not in self._override_rels
        )

    def _read_module(self, mod: str) -> str | None:
        rel = self._rel_for(mod)
        if rel is None:
            return None
        if self._git_ref is not None:
            show = ccf.git(self.root, "show", f"{self._git_ref}:{rel}")
            return show.stdout if show.returncode == 0 else None
        path = self.root / rel
        if not path.is_file():
            return None
        return path.read_text(encoding="utf-8", errors="replace")

    def at_git_ref(self, ref: str) -> ModuleIndex:
        """Return a view reading changed/added/deleted `CslibFrontier` files from git commit `ref`
        while reusing per-file caches for untouched files (with an independent closure cache)."""
        override: set[str] | None = set()
        diff_args = [
            "diff",
            "--no-ext-diff",
            "--no-renames",
            "--name-only",
            "-z",
            ref,
        ]
        if self._git_ref is not None:
            diff_args.append(self._git_ref)
        diff_args.extend(["--", "CslibFrontier"])
        diff = ccf.git(self.root, *diff_args)
        if diff.returncode != 0:
            override = None
        else:
            for rel in diff.stdout.split("\0"):
                if rel.endswith(".lean"):
                    override.add(rel)
            if self._git_ref is None:
                untracked = ccf.git(
                    self.root,
                    "ls-files",
                    "--others",
                    "--exclude-standard",
                    "-z",
                    "--",
                    "CslibFrontier",
                )
                if untracked.returncode != 0:
                    override = None
                else:
                    for rel in untracked.stdout.split("\0"):
                        if rel.endswith(".lean"):
                            override.add(rel)
        return ModuleIndex(
            self.root,
            git_ref=ref,
            override_rels=override,
            fallback=self if override is not None else None,
        )

    def _lookup(
        self, mod: str, cache: dict[str, object], fallback_method: str, default: object, parse: object
    ) -> object:
        if mod in cache:
            return cache[mod]
        rel = self._rel_for(mod)
        if rel is None:
            cache[mod] = default
            return default
        if self._use_fallback(rel):
            val = getattr(self._fallback, fallback_method)(mod)
            cache[mod] = val
            return val
        text = self._read_module(mod)
        val = parse(text) if text is not None else default  # type: ignore[operator]
        cache[mod] = val
        return val

    def pub_imports(self, mod: str) -> tuple[str, ...]:
        return self._lookup(  # type: ignore[return-value]
            mod, self._pub_cache, "pub_imports", (), _extract_header_pub_imports
        )

    def pure_lemma_info(self, mod: str) -> PureLemmaInfo | None:
        val: PureLemmaInfo | None = self._lookup(  # type: ignore[assignment]
            mod, self._pure_cache, "pure_lemma_info", None, classify_pure_lemma_module
        )
        if val is not None and mod not in self._pub_cache:
            self._pub_cache[mod] = val.pub_imports
        return val

    def pub_closure(self, mod: str) -> frozenset[str]:
        if mod in self._closure_cache:
            return self._closure_cache[mod]
        visited: set[str] = set()
        stack = [mod]
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited.add(cur)
            for dep in self.pub_imports(cur):
                if dep not in visited:
                    stack.append(dep)
        result = frozenset(visited)
        self._closure_cache[mod] = result
        return result

    @staticmethod
    def _parse_pub_ns(text: str) -> frozenset[str]:
        if _has_unsafe_lex_syntax(text):
            return frozenset()
        try:
            _, syn = masks(text)
        except ValueError:
            return frozenset()
        return _extract_public_namespaces(syn, text=text)

    def public_namespaces(self, mod: str) -> frozenset[str]:
        return self._lookup(  # type: ignore[return-value]
            mod, self._pub_ns_cache, "public_namespaces", frozenset(), self._parse_pub_ns
        )


def _extract_open_tokens(body_syntax: str) -> frozenset[str]:
    """Identifier segments referenced inside `open`, `export`, or `scoped[...]` clauses."""
    tokens: set[str] = set()
    for sm in _SCOPED_BRACKET_RE.finditer(body_syntax):
        tokens.update(_IDENT_TOKEN_RE.findall(sm.group(1)))
    size = len(body_syntax)
    covered_end: dict[str, int] = {"open": 0, "export": 0}
    for om in _OPEN_OR_EXPORT_RE.finditer(body_syntax):
        kind = om.group(0)
        if om.start() < covered_end[kind]:
            continue
        start = om.end()
        end = size
        depth = 0
        for tok in _OPEN_STOP_SCAN_RE.finditer(body_syntax, start):
            grp = tok.lastgroup
            if grp == "open":
                depth += 1
            elif grp == "close":
                depth = max(0, depth - 1)
            elif depth:
                continue
            elif grp in ("in", "semi", "assign"):
                end = tok.start()
                break
            elif grp == "nl":
                nxt = tok.end()
                nl2 = body_syntax.find("\n", nxt)
                line = body_syntax[nxt:] if nl2 == -1 else body_syntax[nxt:nl2]
                stripped = line.lstrip(" \t")
                if not stripped:
                    continue
                if (kind == "open" and line[0] not in " \t") or _OPEN_STOP_LINE_RE.match(
                    stripped
                ):
                    end = tok.start()
                    break
        covered_end[kind] = max(covered_end[kind], end)
        tokens.update(_IDENT_TOKEN_RE.findall(body_syntax[start:end]))
    return frozenset(tokens)


class _CoverageIndex:
    """Reference-counted transitive `public import` coverage across a set of source imports.

    Supports `O(|info.pub_imports|)` module-coverage checks and lazy `O(|needed_ns|)` namespace
    checks when excluding at most one source import, avoiding `O(M^2 * C)` closure rebuilds.
    """

    def __init__(self, sources: set[str], index: ModuleIndex) -> None:
        self.index = index
        self.counts: Counter[str] = Counter()
        self.unique_owner: dict[str, str] = {}
        for src in sources:
            for dep in index.pub_closure(src):
                new_cnt = self.counts[dep] + 1
                self.counts[dep] = new_cnt
                if new_cnt == 1:
                    self.unique_owner[dep] = src
        self._always_ns: set[str] | None = None
        self._single_ns_owner: dict[str, str] = {}

    def covers_mods(self, reqs: tuple[str, ...], excluded_src: str | None) -> bool:
        if not reqs:
            return True
        excl_closure = self.index.pub_closure(excluded_src) if excluded_src is not None else frozenset()
        return all(self.counts[req] > (1 if req in excl_closure else 0) for req in reqs)

    def covers_namespaces(self, needed_ns: set[str], excluded_src: str | None) -> bool:
        if not needed_ns:
            return True
        if self._always_ns is None:
            always_ns: set[str] = set()
            single_owner: dict[str, str] = {}
            for cmod, cnt in self.counts.items():
                ns_set = self.index.public_namespaces(cmod)
                if not ns_set:
                    continue
                if cnt >= 2:
                    always_ns |= ns_set
                    for ns in ns_set:
                        single_owner.pop(ns, None)
                else:
                    owner = self.unique_owner[cmod]
                    for ns in ns_set:
                        if ns in always_ns:
                            continue
                        prev = single_owner.get(ns)
                        if prev is None:
                            single_owner[ns] = owner
                        elif prev != owner:
                            always_ns.add(ns)
                            del single_owner[ns]
            self._always_ns = always_ns
            self._single_ns_owner = single_owner
        always_ns = self._always_ns
        single_owner = self._single_ns_owner
        return all(
            ns in always_ns or (ns in single_owner and single_owner[ns] != excluded_src)
            for ns in needed_ns
        )


_ADVISORY_ID_REST_RUN_RE = re.compile(rf"[{_ADVISORY_ID_REST}]+")
_LIB_MOD_START_RE = re.compile(rf"(?<![{_ADVISORY_ID_LOOKBEHIND}])CslibFrontier\.")


def _find_matched_pure_refs(body: str, cand_info: dict[str, PureLemmaInfo]) -> set[str]:
    """Return subset of `cand_info` keys referenced in `body` in a single `O(|body|)` pass."""
    short_to_mods: dict[str, list[str]] = defaultdict(list)
    for mod, info in cand_info.items():
        for short_name in info.short_names:
            short_to_mods[short_name].append(mod)

    matched_mods: set[str] = set()
    if short_to_mods:
        rev_trie: dict[str, object] | None = None
        has_bang_or_q = "!" in body or "?" in body
        for m in _ADVISORY_ID_REST_RUN_RE.finditer(body):
            tok = m.group(0)
            mods = short_to_mods.get(tok)
            if mods is not None:
                matched_mods.update(mods)
            if has_bang_or_q and ("!" in tok or "?" in tok) and len(tok) > 1 and (
                "!" in tok[:-1] or "?" in tok[:-1]
            ):
                if rev_trie is None:
                    rev_trie = _build_rev_trie(set(short_to_mods))
                node: dict[str, object] = rev_trie
                for idx in range(len(tok) - 1, 0, -1):
                    nxt = node.get(tok[idx])
                    if nxt is None:
                        break
                    node = nxt  # type: ignore[assignment]
                    hit = node.get("")
                    if hit is not None and tok[idx - 1] in ("!", "?"):
                        matched_mods.update(short_to_mods[hit])  # type: ignore[index]

    if len(matched_mods) < len(cand_info) and _LIB_MOD_PREFIX in body:
        mod_trie: dict[str, object] = {}
        for mod in cand_info:
            if mod in matched_mods:
                continue
            parts = mod.split(".")
            if parts[0] != "CslibFrontier" or len(parts) < 2:
                continue
            tnode = mod_trie
            for seg in parts[1:]:
                nxt = tnode.get(seg)
                if nxt is None:
                    nxt = {}
                    tnode[seg] = nxt
                tnode = nxt  # type: ignore[assignment]
            tnode[""] = mod
        if mod_trie:
            size = len(body)
            for m in _LIB_MOD_START_RE.finditer(body):
                pos = m.end()
                tnode = mod_trie
                while pos < size:
                    seg_m = _ADVISORY_ID_REST_RUN_RE.match(body, pos)
                    if seg_m is None:
                        break
                    nxt = tnode.get(seg_m.group(0))
                    if nxt is None:
                        break
                    tnode = nxt  # type: ignore[assignment]
                    hit = tnode.get("")
                    if hit is not None:
                        matched_mods.add(hit)  # type: ignore[arg-type]
                    pos = seg_m.end()
                    if pos >= size or body[pos] != ".":
                        break
                    pos += 1
    return matched_mods


def _is_pure_import_covered(
    info: PureLemmaInfo,
    base_mods: set[str] | frozenset[str] | None,
    index: ModuleIndex,
    open_tokens: frozenset[str] | None,
    *,
    coverage: _CoverageIndex | None = None,
    excluded_src: str | None = None,
    covered_mods: set[str] | frozenset[str] | None = None,
    covered_ns_box: list[set[str] | None] | None = None,
    kept_self: bool = False,
) -> bool:
    """Whether `info`'s direct `public import`s and any opened namespaces are covered by `base_mods`."""
    if kept_self:
        return True
    needed_ns = (
        {ns for ns in info.namespaces if ns.rsplit(".", 1)[-1] in open_tokens}
        if info.namespaces and open_tokens
        else set()
    )
    if not info.pub_imports and not needed_ns:
        return True
    if coverage is not None:
        if not coverage.covers_mods(info.pub_imports, excluded_src):
            return False
        if needed_ns:
            for cmod in info.pub_imports:
                needed_ns -= index.public_namespaces(cmod)
                if not needed_ns:
                    return True
            return coverage.covers_namespaces(needed_ns, excluded_src)
        return True
    if covered_mods is None:
        assert base_mods is not None
        computed: set[str] = set()
        for bmod in base_mods:
            computed |= index.pub_closure(bmod)
        covered_mods = computed
    if any(req not in covered_mods for req in info.pub_imports):
        return False
    if needed_ns:
        # Check direct public imports first: they usually expose the same namespace immediately.
        for cmod in info.pub_imports:
            needed_ns -= index.public_namespaces(cmod)
            if not needed_ns:
                return True
        if covered_ns_box is not None:
            if covered_ns_box[0] is None:
                all_ns: set[str] = set()
                for cmod in covered_mods:
                    all_ns |= index.public_namespaces(cmod)
                covered_ns_box[0] = all_ns
            return needed_ns <= covered_ns_box[0]
        direct_set = set(info.pub_imports)
        for cmod in covered_mods:
            if cmod in direct_set:
                continue
            needed_ns -= index.public_namespaces(cmod)
            if not needed_ns:
                return True
        return False
    return True


def unused_pure_lemma_imports(
    text: str,
    rel: str,
    module_index: ModuleIndex,
    *,
    code: str | None = None,
    syntax: str | None = None,
    exclude_mods: set[str] | frozenset[str] = frozenset(),
    parsed_header: _ParsedHeader | None = None,
) -> list[Finding]:
    """Return unused plain private `import CslibFrontier.<M>` lines for pure-lemma leaf modules."""
    if _LIB_MOD_PREFIX not in text or _has_unsafe_lex_syntax(text):
        return []
    if code is None or syntax is None:
        try:
            code, syntax = masks(text)
        except ValueError:
            return []
    if _has_shake_keep_all(text, code):
        return []
    is_mod, header_imports, body_off = _iter_header_imports(text, parsed_header=parsed_header)
    if not is_mod or not header_imports or _is_import_only_hub(syntax, body_off):
        return []

    line_comments = _line_comment_spans(text, code) if "keep" in text else []
    kept_fixed: set[str] = set()
    keep_marked: set[str] = set()
    cand_offsets: dict[str, int] = {}
    cand_info: dict[str, PureLemmaInfo] = {}
    for idx, (start, end, is_pub, is_meta, is_all, mod) in enumerate(header_imports):
        if is_meta:
            continue
        next_start = header_imports[idx + 1][0] if idx + 1 < len(header_imports) else None
        has_keep = _has_shake_keep_on_span(text, line_comments, start, end, next_start=next_start)
        if has_keep:
            keep_marked.add(mod)
            cand_offsets.pop(mod, None)
            cand_info.pop(mod, None)
            if mod not in exclude_mods:
                kept_fixed.add(mod)
            continue
        if is_pub or is_all or mod in TACTIC_IMPORTS or mod in exclude_mods:
            if mod not in exclude_mods:
                kept_fixed.add(mod)
            continue
        info = module_index.pure_lemma_info(mod)
        if info is None:
            kept_fixed.add(mod)
            continue
        if mod not in keep_marked and mod not in cand_offsets:
            cand_offsets[mod] = start
            cand_info[mod] = info

    if not cand_offsets:
        return []

    body_code = code[body_off:]
    body_syntax = syntax[body_off:]

    if _ENV_SEARCH_TACTIC_RE.search(body_syntax):
        return []

    probe_hits: dict[re.Pattern[str], bool] = {}

    def _uses_tactic(pat: re.Pattern[str]) -> bool:
        hit = probe_hits.get(pat)
        if hit is None:
            hit = pat.search(body_syntax) is not None
            probe_hits[pat] = hit
        return hit

    unprobed_cands: dict[str, PureLemmaInfo] = {}
    for mod in sorted(cand_offsets):
        info = cand_info[mod]
        probe_pat = _DYNAMICALLY_PROBED_MODULES.get(mod)
        if probe_pat is not None and _uses_tactic(probe_pat):
            kept_fixed.add(mod)
            continue
        if any(
            _uses_tactic(_DYNAMIC_SHORT_NAME_PROBES[n])
            for n in info.short_names
            if n in _DYNAMIC_SHORT_NAME_PROBES
        ) or (
            any(n.endswith("_apply") for n in info.short_names) and _uses_tactic(_GROWTH_POLY_RE)
        ):
            kept_fixed.add(mod)
            continue
        unprobed_cands[mod] = info
    if not unprobed_cands:
        return []

    matched_in_body = _find_matched_pure_refs(body_code, unprobed_cands)
    remaining: set[str] = set()
    for mod in unprobed_cands:
        if mod in matched_in_body:
            kept_fixed.add(mod)
        else:
            remaining.add(mod)
    if not remaining:
        return []

    open_tokens: frozenset[str] | None = None
    if any(cand_info[m].namespaces for m in remaining):
        open_tokens = _extract_open_tokens(body_syntax)

    # Single partition pass with reference-counted closure coverage (`O(M * C)`). Modules that also
    # appear in `kept_fixed` (e.g. `public import M` or `import all M` alongside plain `import M`)
    # remain imported via `kept_fixed`, so dropping the plain `import M` loses no coverage.
    all_imports = kept_fixed | remaining
    coverage = _CoverageIndex(all_imports, module_index)
    kept = set(kept_fixed)
    droppable: list[str] = []
    for mod in sorted(remaining, key=lambda m: (cand_offsets[m], m)):
        in_kept_fixed = mod in kept_fixed
        if _is_pure_import_covered(
            cand_info[mod],
            None,
            module_index,
            open_tokens,
            coverage=coverage,
            excluded_src=None if in_kept_fixed else mod,
            kept_self=in_kept_fixed,
        ):
            droppable.append(mod)
        else:
            kept.add(mod)

    if not droppable:
        return []

    kept_closure: set[str] = set()
    for kmod in kept:
        kept_closure |= module_index.pub_closure(kmod)
    kept_ns_box: list[set[str] | None] = [None]
    line_starts: list[int] | None = None
    findings: list[Finding] = []
    for mod in droppable:
        if not _is_pure_import_covered(
            cand_info[mod],
            None,
            module_index,
            open_tokens,
            covered_mods=kept_closure,
            covered_ns_box=kept_ns_box,
            kept_self=mod in kept_fixed,
        ):
            continue
        if line_starts is None:
            line_starts = _line_starts(text)
        line = _offset_to_line(line_starts, cand_offsets[mod])
        findings.append(
            Finding(
                path=rel,
                line=line,
                kind="pure_import",
                name=mod,
                detail=(
                    f"unused pure-lemma import `{mod}` (none of its exported lemmas appears in "
                    "this file and its public imports are already covered; remove it—adding a "
                    "direct import to any downstream non-`module` test if needed—or add "
                    "`-- shake: keep` if probed dynamically)"
                ),
            )
        )
    return findings


_PROOF_DECL_HEADER = re.compile(rf"({_EXT_MODIFIERS})(theorem|lemma|example)(?![\w'!?])")


def _proof_decl_offset(cmd: str) -> int | None:
    """Offset of the `theorem`/`lemma`/`example` header within a top-level command, or None."""
    pos = _skip_space(cmd, 0)
    while pos < len(cmd):
        if cmd.startswith("@[", pos):
            pos = _skip_space(cmd, _skip_brackets(cmd, pos + 1))
            continue
        if _PREFIX_HEAD.match(cmd, pos):
            depth = 0
            in_end: int | None = None
            for tok in _PREFIX_SCAN.finditer(cmd, pos):
                grp = tok.lastgroup
                if grp == "open":
                    depth += 1
                elif grp == "close":
                    depth = max(0, depth - 1)
                elif depth:
                    continue
                elif grp == "in":
                    in_end = tok.end()
                    break
                elif grp == "stop":
                    break
            if in_end is not None:
                pos = _skip_space(cmd, in_end)
                continue
        break
    return pos if _PROOF_DECL_HEADER.match(cmd, pos) else None


def _mask_proof_bodies(body_code: str, syntax: str, body_off: int) -> str | None:
    """Mask proof bodies of top-level `theorem`/`lemma`/`example` commands in `body_code`.

    Preserves all signatures (including proof terms in dependent types before `:=`/`where`/`|`)
    and all non-proof commands (`def`, `abbrev`, `structure`, `inductive`, `class`, `instance`,
    `notation`, `macro`, `elab`, custom commands). Returns `None` if `signature_end` raises
    `ValueError` on any top-level proof command.
    """
    starts = [body_off + s for s in ext_command_starts(syntax[body_off:])]
    if not starts:
        return body_code
    bounds = starts + [len(syntax)]
    chars = list(body_code)
    for start, end in zip(starts, bounds[1:]):
        cmd = syntax[start:end]
        decl_off = _proof_decl_offset(cmd)
        if decl_off is None:
            continue
        try:
            _, body_rel = signature_end(cmd[decl_off:])
        except ValueError:
            return None
        proof_start = start + decl_off + body_rel
        cmd_end = start + len(cmd.rstrip())
        if proof_start >= cmd_end:
            continue
        if _has_intervening_command(syntax, proof_start, cmd_end, code=body_code):
            continue
        for i in range(proof_start, cmd_end):
            if chars[i] != "\n":
                chars[i] = " "
    return "".join(chars)


def public_pure_lemma_imports(
    text: str,
    rel: str,
    module_index: ModuleIndex,
    *,
    code: str | None = None,
    syntax: str | None = None,
    exclude_mods: set[str] | frozenset[str] = frozenset(),
    parsed_header: _ParsedHeader | None = None,
) -> list[Finding]:
    """Return proof-only or unused `public import CslibFrontier.<M>` lines for pure-lemma modules."""
    if (
        not rel.startswith(LIBRARY_ROOT)
        or _LIB_MOD_PREFIX not in text
        or "public" not in text
        or _has_unsafe_lex_syntax(text)
    ):
        return []
    if code is None or syntax is None:
        try:
            code, syntax = masks(text)
        except ValueError:
            return []
    if _has_shake_keep_all(text, code):
        return []
    is_mod, header_imports, body_off = _iter_header_imports(text, parsed_header=parsed_header)
    if not is_mod or not header_imports or _is_import_only_hub(syntax, body_off):
        return []

    line_comments = _line_comment_spans(text, code) if "keep" in text else []
    pub_kept_fixed: set[str] = set()
    priv_non_meta_imports: set[str] = set()
    keep_marked: set[str] = set()
    cand_offsets: dict[str, int] = {}
    cand_info: dict[str, PureLemmaInfo] = {}
    for idx, (start, end, is_pub, is_meta, is_all, mod) in enumerate(header_imports):
        if is_meta:
            continue
        if not is_pub:
            priv_non_meta_imports.add(mod)
            continue
        next_start = header_imports[idx + 1][0] if idx + 1 < len(header_imports) else None
        has_keep = _has_shake_keep_on_span(text, line_comments, start, end, next_start=next_start)
        if has_keep or is_all:
            keep_marked.add(mod)
            cand_offsets.pop(mod, None)
            cand_info.pop(mod, None)
            if mod not in exclude_mods:
                pub_kept_fixed.add(mod)
            continue
        if mod in TACTIC_IMPORTS or mod in exclude_mods:
            if mod not in exclude_mods:
                pub_kept_fixed.add(mod)
            continue
        info = module_index.pure_lemma_info(mod)
        if info is None:
            pub_kept_fixed.add(mod)
            continue
        if mod not in keep_marked and mod not in cand_offsets:
            cand_offsets[mod] = start
            cand_info[mod] = info

    if not cand_offsets:
        return []

    body_code = code[body_off:]
    body_syntax = syntax[body_off:]

    if _ENV_SEARCH_TACTIC_RE.search(body_syntax):
        return []

    non_proof_code = _mask_proof_bodies(code, syntax, body_off)
    if non_proof_code is None:
        return []
    non_proof_body = non_proof_code[body_off:]

    probe_hits: dict[re.Pattern[str], bool] = {}

    def _uses_tactic(pat: re.Pattern[str]) -> bool:
        hit = probe_hits.get(pat)
        if hit is None:
            hit = pat.search(body_syntax) is not None
            probe_hits[pat] = hit
        return hit

    def _is_dynamically_probed(mod: str, info: PureLemmaInfo) -> bool:
        probe_pat = _DYNAMICALLY_PROBED_MODULES.get(mod)
        if probe_pat is not None and _uses_tactic(probe_pat):
            return True
        return any(
            _uses_tactic(_DYNAMIC_SHORT_NAME_PROBES[n])
            for n in info.short_names
            if n in _DYNAMIC_SHORT_NAME_PROBES
        ) or (
            any(n.endswith("_apply") for n in info.short_names) and _uses_tactic(_GROWTH_POLY_RE)
        )

    unprobed_cands: dict[str, PureLemmaInfo] = {}
    for mod in sorted(cand_offsets):
        info = cand_info[mod]
        if _is_dynamically_probed(mod, info):
            pub_kept_fixed.add(mod)
        else:
            unprobed_cands[mod] = info
    if not unprobed_cands:
        return []

    matched_non_proof = _find_matched_pure_refs(non_proof_body, unprobed_cands)
    remaining_cands: dict[str, PureLemmaInfo] = {}
    for mod, info in unprobed_cands.items():
        if mod in matched_non_proof:
            pub_kept_fixed.add(mod)
        else:
            remaining_cands[mod] = info
    if not remaining_cands:
        return []

    used_in_proofs = _find_matched_pure_refs(body_code, remaining_cands)
    pub_remaining = set(remaining_cands)

    open_tokens: frozenset[str] | None = None
    if any(cand_info[m].namespaces for m in pub_remaining):
        open_tokens = _extract_open_tokens(body_syntax)

    # Single partition pass over the file's `public` non-meta imports only (`O(M * C)`).
    all_pub_imports = pub_kept_fixed | pub_remaining
    coverage = _CoverageIndex(all_pub_imports, module_index)
    pub_kept = set(pub_kept_fixed)
    droppable: list[str] = []
    for mod in sorted(pub_remaining, key=lambda m: (cand_offsets[m], m)):
        in_kept_fixed = mod in pub_kept_fixed
        if _is_pure_import_covered(
            cand_info[mod],
            None,
            module_index,
            open_tokens,
            coverage=coverage,
            excluded_src=None if in_kept_fixed else mod,
            kept_self=in_kept_fixed,
        ):
            droppable.append(mod)
        else:
            pub_kept.add(mod)

    if not droppable:
        return []

    kept_closure: set[str] = set()
    for kmod in pub_kept:
        kept_closure |= module_index.pub_closure(kmod)
    kept_ns_box: list[set[str] | None] = [None]
    line_starts: list[int] | None = None
    findings: list[Finding] = []
    for mod in droppable:
        if not _is_pure_import_covered(
            cand_info[mod],
            None,
            module_index,
            open_tokens,
            covered_mods=kept_closure,
            covered_ns_box=kept_ns_box,
            kept_self=mod in pub_kept_fixed,
        ):
            continue
        if line_starts is None:
            line_starts = _line_starts(text)
        line = _offset_to_line(line_starts, cand_offsets[mod])
        if mod in used_in_proofs:
            if mod in priv_non_meta_imports:
                detail = (
                    f"proof-only public pure-lemma import `{mod}` (only referenced in "
                    "theorem/lemma/example proof bodies and its public imports are already covered "
                    "by other `public import`s; remove it—a private import already exists in this "
                    "file—or add `-- shake: keep` if downstream clients intentionally rely on its "
                    "re-export)"
                )
            else:
                detail = (
                    f"proof-only public pure-lemma import `{mod}` (only referenced in "
                    "theorem/lemma/example proof bodies and its public imports are already covered "
                    "by other `public import`s; demote to plain `import`, or add `-- shake: keep` "
                    "if downstream clients intentionally rely on its re-export)"
                )
        else:
            detail = (
                f"unused public pure-lemma import `{mod}` (none of its exported lemmas appears "
                "in this file and its public imports are already covered by other `public import`s; "
                "remove it or add `-- shake: keep` if intentionally re-exported)"
            )
        findings.append(
            Finding(
                path=rel,
                line=line,
                kind="public_pure_import",
                name=mod,
                detail=detail,
            )
        )
    return findings


def _extract_import_all_targets(text: str) -> set[str]:
    """Return module names imported via uncommented `import all` in the blocking scan."""
    if "import" not in text or "all" not in text:
        return set()
    parsed = _advisory_import_all_targets(text)
    if parsed is not None:
        return parsed
    try:
        _, syntax = masks(text)
    except ValueError:
        return set()
    return {m.group(1) for m in _IMPORT_ALL_RE.finditer(syntax)}


def _advisory_import_all_targets(text: str) -> set[str] | None:
    """Recognize parsed directives, or return None when coverage cannot be established."""
    for candidate in (text, text.replace("\t", " ")) if "\t" in text else (text,):
        try:
            _, header_imports = parse_header_details_text(candidate, resolve_module_paths=False)
            return {imp.module for imp in header_imports if imp.is_all}
        except AmbiguousHeader:
            continue
    # Once header parsing is inconclusive, a comment-like substring in a quoted name
    # cannot safely tell us whether a later directive is absent.
    return None


def _read_git_batch(
    root: Path, specs: list[str], *, chunk_size: int = 2000
) -> list[str | None]:
    """Read `specs` (blob OIDs or `rev:path`) via batched `git cat-file --batch` calls.

    Returns a list aligned with `specs`, with `None` for missing, ambiguous, non-blob, or
    unreadable entries. Decodes blobs as UTF-8 with universal-newline normalization matching
    `Path.read_text` and `git show`.
    """
    if not specs:
        return []
    out: list[str | None] = []
    for start in range(0, len(specs), chunk_size):
        chunk = specs[start : start + chunk_size]
        valid_indices: list[int] = []
        valid_specs: list[str] = []
        for idx, spec in enumerate(chunk):
            if "\n" not in spec and "\r" not in spec:
                valid_indices.append(idx)
                valid_specs.append(spec)
        chunk_out: list[str | None] = [None] * len(chunk)
        if not valid_specs:
            out.extend(chunk_out)
            continue
        stdin_bytes = "".join(f"{spec}\n" for spec in valid_specs).encode("utf-8")
        proc = subprocess.run(
            ["git", "cat-file", "--batch"],
            cwd=root,
            input=stdin_bytes,
            capture_output=True,
        )
        if proc.returncode != 0:
            out.extend(chunk_out)
            continue
        buf = proc.stdout
        pos = 0
        for idx in valid_indices:
            nl = buf.find(b"\n", pos)
            if nl < 0:
                break
            header = buf[pos:nl].decode("utf-8", errors="replace")
            pos = nl + 1
            parts = header.split()
            if (
                len(parts) == 3
                and parts[1] in ("blob", "tree", "commit", "tag")
                and parts[2].isdigit()
            ):
                obj_type = parts[1]
                size = int(parts[2])
                payload = buf[pos : pos + size]
                pos += size + 1
                if obj_type == "blob":
                    chunk_out[idx] = (
                        payload.decode("utf-8", errors="replace")
                        .replace("\r\n", "\n")
                        .replace("\r", "\n")
                    )
        out.extend(chunk_out)
    return out


def _find_import_all_targets_at_ref(
    root: Path,
    git_ref: str,
    candidates: set[str] | None,
    *,
    advisory: bool,
) -> set[str] | None:
    """Find `import all` targets in the git tree at `git_ref` without reading the working tree."""
    rels: set[str] = set()
    ls_root = ccf.git(root, "ls-tree", "-z", git_ref)
    if ls_root.returncode == 0:
        for entry in ls_root.stdout.split("\0"):
            if not entry or "\t" not in entry:
                continue
            meta, name = entry.split("\t", 1)
            mode = meta.split(" ", 1)[0]
            if mode in ("100644", "100755") and name.endswith(".lean"):
                rels.add(name)
    grep = ccf.git(
        root,
        "grep",
        "-l",
        "-I",
        "-z",
        "-E",
        _IMPORT_ALL_GIT_GREP_RE,
        git_ref,
        "--",
        *[f"{top}/*.lean" for top in IMPORT_ALL_SCAN_ROOTS],
    )
    if grep.returncode in (0, 1):
        prefix = f"{git_ref}:"
        for item in grep.stdout.split("\0"):
            if item:
                rels.add(item.removeprefix(prefix))
    elif grep.returncode > 1:
        return None if advisory else set()
    extract_targets = _advisory_import_all_targets if advisory else _extract_import_all_targets
    sorted_rels = sorted(rels)
    texts = _read_git_batch(root, [f"{git_ref}:{rel}" for rel in sorted_rels])
    targets: set[str] = set()
    for text in texts:
        if text is None:
            continue
        if "import" in text and "all" in text:
            found = extract_targets(text)
            if found is None:
                return None
            targets |= found
    if candidates is not None:
        return targets & candidates
    return targets


def find_import_all_targets(
    root: Path,
    candidates: set[str] | None = None,
    *,
    advisory: bool = False,
    git_ref: str | None = None,
) -> set[str] | None:
    """Find exemptions for the blocking scan or the optional pure-import notice.

    Both modes check tracked, untracked, and root-level Lean files and parse Lean module headers
    so that comments do not create exemptions while multi-space, tab, multiline, comment-interleaved,
    and guillemet-quoted `import all` directives are recognized. Only the advisory can return None,
    which means its import-all coverage is incomplete. Pass `git_ref` to inspect a historical commit.
    """
    if candidates is not None and not candidates:
        return set()
    if git_ref is not None:
        return _find_import_all_targets_at_ref(root, git_ref, candidates, advisory=advisory)
    candidate_paths: set[Path] = {
        p for p in root.iterdir()
        if p.is_file() and not p.is_symlink() and p.suffix == ".lean"
    }
    existing_roots = [top for top in IMPORT_ALL_SCAN_ROOTS if (root / top).is_dir()]
    if not existing_roots and not candidate_paths:
        return set()
    used_git = False
    if existing_roots and (root / ".git").exists():
        grep = ccf.git(
            root,
            "grep",
            "-l",
            "-I",
            "-z",
            "-E",
            _IMPORT_ALL_GIT_GREP_RE,
            "--",
            *[f"{top}/*.lean" for top in existing_roots],
        )
        # `git grep` returns 0 on matches, 1 on no matches, >1 on error.
        if grep.returncode in (0, 1):
            used_git = True
            for rel in grep.stdout.split("\0"):
                if rel:
                    candidate_paths.add(root / rel)
            untracked = ccf.git(
                root,
                "ls-files",
                "--others",
                "--exclude-standard",
                "-z",
                "--",
                *existing_roots,
            )
            if untracked.returncode == 0:
                for rel in untracked.stdout.split("\0"):
                    if rel.endswith(".lean"):
                        candidate_paths.add(root / rel)
    if existing_roots and not used_git:
        for top in existing_roots:
            for dirpath, dirnames, filenames in os.walk(root / top):
                dirnames[:] = [d for d in dirnames if d != ".lake"]
                for fn in filenames:
                    if fn.endswith(".lean"):
                        candidate_paths.add(Path(dirpath) / fn)
    extract_targets = _advisory_import_all_targets if advisory else _extract_import_all_targets
    targets: set[str] = set()
    for path in candidate_paths:
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        if "import" in text and "all" in text:
            found = extract_targets(text)
            if found is None:
                return None
            targets |= found
    if candidates is not None:
        return targets & candidates
    return targets


def _module_name(rel: str) -> str:
    return rel.removesuffix(".lean").replace("/", ".")


def scan_text(
    text: str,
    rel: str,
    *,
    check_private: bool = True,
    check_imports: bool = True,
    check_pure_imports: bool = False,
    module_index: ModuleIndex | None = None,
) -> list[Finding]:
    """Run enabled dead-code checks on a single file's source text."""
    in_checked = rel.startswith(CHECKED_ROOTS)
    if not in_checked:
        return []
    findings: list[Finding] = []
    need_private = (
        check_private
        and "private" in text
        and (
            rel.startswith(LIBRARY_ROOT)
            or (rel.startswith(TEST_ROOTS) and ("def" in text or "abbrev" in text))
        )
    )
    need_tactic_imports = check_imports and _has_tracked_tactic_prefix(text)
    need_pure_imports = (
        check_pure_imports and module_index is not None and _LIB_MOD_PREFIX in text
    )
    parsed_header: _ParsedHeader | None = None
    if (check_imports or need_pure_imports) and "import" in text:
        parsed_header = _parse_header(text)
        if check_imports and parsed_header is not None:
            findings.extend(duplicate_imports(text, rel, parsed_header=parsed_header))
    if not need_private and not need_tactic_imports and not need_pure_imports:
        findings.sort(key=lambda f: (f.line, f.kind, f.name))
        return findings
    try:
        code, syntax = masks(text)
    except ValueError:
        findings.sort(key=lambda f: (f.line, f.kind, f.name))
        return findings
    if _has_shake_keep_all(text, code):
        need_tactic_imports = False
        need_pure_imports = False
    if need_private:
        findings.extend(orphaned_private_decls(text, rel, code=code, syntax=syntax))
    tactic_flagged: set[str] = set()
    if need_tactic_imports or (need_pure_imports and _has_tracked_tactic_prefix(text)):
        tac_findings = unused_tactic_imports(
            text, rel, code=code, syntax=syntax, parsed_header=parsed_header
        )
        if need_tactic_imports:
            findings.extend(tac_findings)
        tactic_flagged = {f.name for f in tac_findings}
    if need_pure_imports:
        assert module_index is not None
        findings.extend(
            unused_pure_lemma_imports(
                text,
                rel,
                module_index,
                code=code,
                syntax=syntax,
                exclude_mods=tactic_flagged,
                parsed_header=parsed_header,
            )
        )
        if rel.startswith(LIBRARY_ROOT):
            findings.extend(
                public_pure_lemma_imports(
                    text,
                    rel,
                    module_index,
                    code=code,
                    syntax=syntax,
                    exclude_mods=tactic_flagged,
                    parsed_header=parsed_header,
                )
            )
    findings.sort(key=lambda f: (f.line, f.kind, f.name))
    return findings


_WORKER_INDEX: ModuleIndex | None = None


def _index_lib_worker(args: tuple[str, str]) -> tuple[str, tuple[str, ...], PureLemmaInfo | None]:
    abs_path, rel = args
    text = Path(abs_path).read_text(encoding="utf-8", errors="replace")
    info = classify_pure_lemma_module(text)
    pub = info.pub_imports if info is not None else _extract_header_pub_imports(text)
    return _module_name(rel), pub, info


def _init_scan_worker(
    root_str: str,
    pub_map: dict[str, tuple[str, ...]],
    pure_map: dict[str, PureLemmaInfo | None],
) -> None:
    global _WORKER_INDEX
    _WORKER_INDEX = ModuleIndex(
        Path(root_str),
        preloaded_pub=pub_map,
        preloaded_pure=pure_map,
    )


def _scan_worker(args: tuple[str, str, bool, bool, bool]) -> list[Finding]:
    abs_path, rel, do_private, do_imports, do_pure = args
    text = Path(abs_path).read_text(encoding="utf-8", errors="replace")
    return scan_text(
        text,
        rel,
        check_private=do_private,
        check_imports=do_imports,
        check_pure_imports=do_pure,
        module_index=_WORKER_INDEX if do_pure else None,
    )


def all_checked_files(
    root: Path, prefix: str = "", *, git_ref: str | None = None
) -> list[str]:
    """All `.lean` files under `CHECKED_ROOTS`, optionally filtered by a repo-relative prefix."""
    norm = prefix.strip("/")
    if git_ref is not None:
        tops = [top.rstrip("/") for top in CHECKED_ROOTS]
        ls = ccf.git(root, "ls-tree", "-r", "-z", git_ref, "--", *tops)
        if ls.returncode != 0:
            sys.exit(f"git ls-tree failed for {git_ref}: {ls.stderr.strip()}")
        files: list[str] = []
        for entry in ls.stdout.split("\0"):
            if not entry or "\t" not in entry:
                continue
            meta, rel = entry.split("\t", 1)
            mode = meta.split(" ", 1)[0]
            if mode not in ("100644", "100755") or not rel.endswith(".lean"):
                continue
            if not norm or rel == norm or rel.startswith(norm + "/"):
                files.append(rel)
        return sorted(files)
    files = []
    for top in CHECKED_ROOTS:
        top_dir = top.rstrip("/")
        base = root / top_dir
        if not base.is_dir():
            continue
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = sorted(d for d in dirnames if d != ".lake")
            for fn in sorted(filenames):
                if not fn.endswith(".lean"):
                    continue
                rel = (Path(dirpath) / fn).relative_to(root).as_posix()
                if not norm or rel == norm or rel.startswith(norm + "/"):
                    files.append(rel)
    return sorted(files)


def _index_lib_text_worker(
    args: tuple[str, str],
) -> tuple[str, tuple[str, ...], PureLemmaInfo | None]:
    text, rel = args
    info = classify_pure_lemma_module(text)
    pub = info.pub_imports if info is not None else _extract_header_pub_imports(text)
    return _module_name(rel), pub, info


def _build_parallel_index(
    root: Path, workers: int, *, git_ref: str | None = None
) -> tuple[dict[str, tuple[str, ...]], dict[str, PureLemmaInfo | None]]:
    """Pre-index all `CslibFrontier/**/*.lean` headers and pure-lemma summaries in parallel."""
    lib_rels = all_checked_files(root, "CslibFrontier", git_ref=git_ref)
    if not lib_rels:
        return {}, {}
    pub_map: dict[str, tuple[str, ...]] = {}
    pure_map: dict[str, PureLemmaInfo | None] = {}
    if git_ref is not None:
        texts = _read_git_batch(root, [f"{git_ref}:{rel}" for rel in lib_rels])
        lib_work = [
            (text, rel)
            for rel, text in zip(lib_rels, texts)
            if text is not None
        ]
        if not lib_work:
            return {}, {}
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for mod, pub, info in pool.map(_index_lib_text_worker, lib_work, chunksize=128):
                pub_map[mod] = pub
                pure_map[mod] = info
        return pub_map, pure_map
    lib_work_paths = [(str(root / rel), rel) for rel in lib_rels if (root / rel).is_file()]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for mod, pub, info in pool.map(_index_lib_worker, lib_work_paths, chunksize=128):
            pub_map[mod] = pub
            pure_map[mod] = info
    return pub_map, pure_map


def scan_tree(
    root: Path,
    rels: list[str],
    *,
    parallel: bool = True,
    check_private: bool = True,
    check_imports: bool = True,
    check_pure_imports: bool = False,
    module_index: ModuleIndex | None = None,
    git_ref: str | None = None,
) -> list[Finding]:
    """Scan the given repo-relative `.lean` files, filtering out `import all` targets."""
    if not rels:
        return []
    if git_ref is None and parallel and len(rels) > 64:
        private_import_all = (find_import_all_targets(root) or set()) if check_private else set()
        pure_import_all = (
            find_import_all_targets(root, advisory=True) if check_pure_imports else set()
        )
        workers = max(1, min(os.cpu_count() or 1, 8))
        pub_map, pure_map = (
            _build_parallel_index(root, workers) if check_pure_imports else ({}, {})
        )
        work = [
            (
                str(root / rel),
                rel,
                check_private and _module_name(rel) not in private_import_all,
                check_imports,
                check_pure_imports and pure_import_all is not None
                and _module_name(rel) not in pure_import_all,
            )
            for rel in rels
            if (root / rel).is_file()
        ]
        findings: list[Finding] = []
        pool_kwargs: dict[str, object] = {"max_workers": workers}
        if check_pure_imports:
            pool_kwargs["initializer"] = _init_scan_worker
            pool_kwargs["initargs"] = (str(root), pub_map, pure_map)
        with ProcessPoolExecutor(**pool_kwargs) as pool:  # type: ignore[arg-type]
            for chunk in pool.map(_scan_worker, work, chunksize=64):
                findings.extend(chunk)
        findings.sort(key=lambda f: (f.path, f.line, f.kind, f.name))
        return findings

    if check_pure_imports:
        if module_index is not None:
            index: ModuleIndex | None = module_index
        elif git_ref is not None and len(rels) > 64:
            workers = max(1, min(os.cpu_count() or 1, 8))
            pub_map, pure_map = _build_parallel_index(root, workers, git_ref=git_ref)
            index = ModuleIndex(
                root,
                preloaded_pub=pub_map,
                preloaded_pure=pure_map,
                git_ref=git_ref,
            )
        else:
            index = ModuleIndex(root, git_ref=git_ref)
    else:
        index = None

    raw_findings: list[Finding] = []
    if git_ref is not None:
        texts = _read_git_batch(root, [f"{git_ref}:{rel}" for rel in rels])
        for rel, text in zip(rels, texts):
            if text is None:
                continue
            raw_findings.extend(
                scan_text(
                    text,
                    rel,
                    check_private=check_private,
                    check_imports=check_imports,
                    check_pure_imports=check_pure_imports,
                    module_index=index,
                )
            )
    else:
        for rel in rels:
            path = root / rel
            if not path.is_file():
                continue
            text = path.read_text(encoding="utf-8", errors="replace")
            raw_findings.extend(
                scan_text(
                    text,
                    rel,
                    check_private=check_private,
                    check_imports=check_imports,
                    check_pure_imports=check_pure_imports,
                    module_index=index,
                )
            )
    private_exempt = find_import_all_targets(
        root,
        {_module_name(f.path) for f in raw_findings if f.kind == "private"},
        advisory=False,
        git_ref=git_ref,
    )
    pure_exempt = find_import_all_targets(
        root,
        {
            _module_name(f.path)
            for f in raw_findings
            if f.kind in ("pure_import", "public_pure_import")
        },
        advisory=True,
        git_ref=git_ref,
    )
    exempt_modules = {
        "private": private_exempt,
        "pure_import": pure_exempt,
        "public_pure_import": pure_exempt,
    }
    findings = []
    for finding in raw_findings:
        modules = exempt_modules.get(finding.kind, set())
        if modules is not None and _module_name(finding.path) not in modules:
            findings.append(finding)
    findings.sort(key=lambda f: (f.path, f.line, f.kind, f.name))
    return findings


def _resolve_commit(root: Path, rev: str, label: str = "revision") -> str:
    """Resolve `rev` to a commit SHA, exiting cleanly on invalid refs."""
    resolved = ccf.git(root, "rev-parse", "--verify", "--end-of-options", f"{rev}^{{commit}}")
    if resolved.returncode:
        sys.exit(f"cannot resolve the {label} {rev}: {resolved.stderr.strip()}")
    return resolved.stdout.strip()


def _comparison_base(root: Path, ref: str, *, target_ref: str | None = None) -> str:
    """The merge base of `ref` and `target_ref` (or `HEAD`), or `ref` itself when there is none."""
    base_sha = _resolve_commit(root, ref, label="comparison base")
    target = _resolve_commit(root, target_ref, label="target revision") if target_ref is not None else "HEAD"
    mb = ccf.git(root, "merge-base", base_sha, target).stdout.strip()
    return mb or base_sha


def _changed_files_with_renames(
    root: Path, base_sha: str, *, target_ref: str | None = None
) -> tuple[list[str], dict[str, str]]:
    """Return `(added, modified_map)` between `base_sha` and `target_ref` (or working tree).

    Uses git rename detection (`-M`) so moved/renamed files appear in `modified_map` mapping
    `new_path -> old_path` (while in-place edits map `path -> path`), preventing pre-existing
    findings in moved files from becoming false newly-added blocking errors.
    """
    diff_args = ["diff", "--no-ext-diff", "-M", "--name-status", "-z", base_sha]
    if target_ref is not None:
        diff_args.append(target_ref)
    diff_args.append("--")
    diff = ccf.git(root, *diff_args)
    if diff.returncode:
        sys.exit(f"git diff failed: {diff.stderr.strip()}")
    fields = diff.stdout.split("\0")
    added: list[str] = []
    modified: dict[str, str] = {}
    i = 0
    n = len(fields)
    while i < n:
        status = fields[i]
        if not status:
            break
        if status.startswith(("R", "C")):
            if i + 2 >= n:
                break
            old_path, new_path = fields[i + 1], fields[i + 2]
            i += 3
            if status.startswith("R"):
                modified[new_path] = old_path
            else:
                added.append(new_path)
        else:
            if i + 1 >= n:
                break
            path = fields[i + 1]
            i += 2
            if status == "A":
                added.append(path)
            elif status in ("M", "T"):
                modified[path] = path
    if target_ref is None:
        untracked = ccf.git(root, "ls-files", "--others", "--exclude-standard", "-z")
        for path in untracked.stdout.split("\0"):
            if path and path not in modified:
                added.append(path)
    return sorted(set(added) - set(modified)), modified


def check_against_base(
    root: Path,
    ref: str,
    *,
    target_ref: str | None = None,
    check_private: bool = True,
    check_imports: bool = True,
    check_pure_imports: bool = False,
) -> tuple[list[Finding], list[Finding], int]:
    """Compare dead-code findings in added/modified/renamed files against the comparison base.

    Pass `target_ref` to audit a committed revision without checking it out in the working tree.
    Returns `(new_findings, preexisting_findings, checked_file_count)`.
    """
    resolved_target = (
        _resolve_commit(root, target_ref, label="target revision")
        if target_ref is not None
        else None
    )
    base = _comparison_base(root, ref, target_ref=resolved_target)
    added, modified_map = _changed_files_with_renames(root, base, target_ref=resolved_target)
    added_lean = [p for p in added if p.endswith(".lean") and p.startswith(CHECKED_ROOTS)]
    modified_lean = {
        new_p: old_p
        for new_p, old_p in modified_map.items()
        if new_p.endswith(".lean") and new_p.startswith(CHECKED_ROOTS)
    }
    all_changed = sorted(set(added_lean) | set(modified_lean))
    if not all_changed:
        return [], [], 0

    current_index = ModuleIndex(root, git_ref=resolved_target) if check_pure_imports else None
    current = scan_tree(
        root,
        all_changed,
        parallel=False,
        check_private=check_private,
        check_imports=check_imports,
        check_pure_imports=check_pure_imports,
        module_index=current_index,
        git_ref=resolved_target,
    )
    if not current:
        return [], [], len(all_changed)

    added_set = set(added_lean)
    by_path: dict[str, list[Finding]] = defaultdict(list)
    for finding in current:
        by_path[finding.path].append(finding)

    mod_private_cands = {
        _module_name(modified_lean[rel])
        for rel, path_findings in by_path.items()
        if rel not in added_set
        and rel in modified_lean
        and any(f.kind == "private" for f in path_findings)
    }
    mod_pure_cands = {
        _module_name(modified_lean[rel])
        for rel, path_findings in by_path.items()
        if rel not in added_set
        and rel in modified_lean
        and any(f.kind in ("pure_import", "public_pure_import") for f in path_findings)
    }
    base_private_exempt = (
        find_import_all_targets(root, mod_private_cands, advisory=False, git_ref=base) or set()
        if mod_private_cands
        else set()
    )
    base_pure_exempt = (
        find_import_all_targets(root, mod_pure_cands, advisory=True, git_ref=base)
        if mod_pure_cands
        else set()
    )

    mod_rels = [rel for rel in sorted(by_path) if rel not in added_set and rel in modified_lean]
    base_texts = dict(
        zip(
            mod_rels,
            _read_git_batch(root, [f"{base}:{modified_lean[rel]}" for rel in mod_rels]),
        )
    )

    base_index: ModuleIndex | None = None
    new_findings: list[Finding] = []
    preexisting: list[Finding] = []
    for rel, path_findings in sorted(by_path.items()):
        if rel in added_set or rel not in modified_lean:
            new_findings.extend(path_findings)
            continue
        base_rel = modified_lean[rel]
        base_text = base_texts.get(rel)
        if base_text is None:
            new_findings.extend(path_findings)
            continue
        base_mod = _module_name(base_rel)
        # If `base_rel` was exempted by `import all` at `base`, its `private` declarations and
        # pure-lemma imports were NOT dead at `base` (tactic/duplicate imports are never `import all`-exempt).
        need_base_private = check_private and base_mod not in base_private_exempt
        need_base_pure = (
            check_pure_imports
            and (base_pure_exempt is None or base_mod not in base_pure_exempt)
            and any(f.kind in ("pure_import", "public_pure_import") for f in path_findings)
        )
        if need_base_pure and base_index is None:
            assert current_index is not None
            base_index = current_index.at_git_ref(base)
        base_counts = Counter(
            f.key
            for f in scan_text(
                base_text,
                base_rel,
                check_private=need_base_private,
                check_imports=check_imports,
                check_pure_imports=need_base_pure,
                module_index=base_index if need_base_pure else None,
            )
        )
        for finding in path_findings:
            if base_counts[finding.key] > 0:
                base_counts[finding.key] -= 1
                preexisting.append(finding)
            else:
                new_findings.append(finding)
    return new_findings, preexisting, len(all_changed)


def format_summary(
    findings: list[Finding],
    checked_count: int,
    *,
    pure_only: bool = False,
) -> str:
    """Format a compact grouped summary for `--report` / `--list`."""
    counts = Counter(f.kind for f in findings)
    if pure_only:
        pub_count = counts["public_pure_import"]
        pub_suffix = f", {pub_count} public pure-lemma import(s)" if pub_count else ""
        header = (
            f"Scanned {checked_count} file(s): "
            f"{counts['pure_import']} unused pure-lemma import(s){pub_suffix}."
        )
    else:
        dup_count = counts["duplicate_import"]
        dup_suffix = f", {dup_count} duplicate/subsumed import(s)" if dup_count else ""
        header = (
            f"Scanned {checked_count} file(s): "
            f"{counts['private']} orphaned private declaration(s), "
            f"{counts['import']} unused tactic import(s){dup_suffix}."
        )
    lines = [header]
    if findings:
        lines.append("")
        for finding in findings:
            lines.append(f"  {finding.format()}")
    return "\n".join(lines)


def format_pure_import_markdown(
    reported: list[Finding],
    preexisting_count: int,
    checked_count: int,
    *,
    whole_file: bool = False,
) -> str:
    """Format an advisory Markdown summary for `$GITHUB_STEP_SUMMARY`."""
    scope_word = "unused" if whole_file else "newly unused"
    pub_count = sum(1 for f in reported if f.kind == "public_pure_import")
    priv_count = len(reported) - pub_count
    if pub_count and priv_count:
        summary_desc = (
            f"Found **{len(reported)}** pure-lemma import finding(s) "
            f"({priv_count} {scope_word} plain private, {pub_count} proof-only/unused `public`) "
            f"across {checked_count} changed Lean file(s) (non-blocking)."
        )
    elif pub_count:
        pub_scope = "proof-only/unused" if whole_file else "newly proof-only/unused"
        summary_desc = (
            f"Found **{pub_count}** {pub_scope} `public` pure-lemma import(s) across "
            f"{checked_count} changed Lean file(s) (non-blocking)."
        )
    else:
        summary_desc = (
            f"Found **{len(reported)}** {scope_word} plain private pure-lemma import(s) across "
            f"{checked_count} changed Lean file(s) (non-blocking)."
        )
    if pub_count:
        table_header = [
            "| File | Line | Kind | Import |",
            "| --- | ---: | --- | --- |",
        ]
        table_rows = [
            f"| `{finding.path}` | {finding.line} | "
            f"{'`public import`' if finding.kind == 'public_pure_import' else '`import`'} | "
            f"`{finding.name}` |"
            for finding in reported[:_SUMMARY_ROW_LIMIT]
        ]
    else:
        table_header = [
            "| File | Line | Unused import |",
            "| --- | ---: | --- |",
        ]
        table_rows = [
            f"| `{finding.path}` | {finding.line} | `{finding.name}` |"
            for finding in reported[:_SUMMARY_ROW_LIMIT]
        ]
    lines = [
        "### Unused pure-lemma imports (advisory)",
        "",
        summary_desc,
        "",
        *table_header,
        *table_rows,
    ]
    if len(reported) > _SUMMARY_ROW_LIMIT:
        lines.append(
            f"\n*{len(reported) - _SUMMARY_ROW_LIMIT} additional finding(s) omitted; "
            "see step log for the full list.*"
        )
    if preexisting_count and not whole_file:
        lines.append(
            f"\n*Also noted {preexisting_count} pre-existing unused pure-lemma import(s) in "
            "modified file(s) (already unused at comparison base).*"
        )
    footer = (
        "Remove genuinely unused private imports, or add `-- shake: keep` on the import line if "
        "probed dynamically. Note: removing a private import from a `module` file can require "
        "adding a direct `import` to a downstream non-`module` file (such as a test) that "
        "inherited it transitively."
    )
    if pub_count:
        footer += (
            " For proof-only `public import`s, demote to plain `import` (or add "
            "`-- shake: keep` if downstream clients intentionally rely on the re-export)."
        )
    lines += ["", footer]
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument(
        "--base",
        default="origin/main",
        help="check added/modified files against the merge base of REF and HEAD (default origin/main)",
    )
    scope.add_argument(
        "--all",
        action="store_true",
        help="check every Lean file under the checked roots and fail on any finding",
    )
    scope.add_argument(
        "--report",
        action="store_true",
        help="report every finding across the repository and exit 0",
    )
    scope.add_argument(
        "--list",
        nargs="?",
        const="",
        metavar="PREFIX",
        help="list findings under PREFIX (or the whole repository) and exit 0",
    )
    parser.add_argument(
        "--pure-imports",
        action="store_true",
        help="run the strictly advisory unused pure-lemma leaf import check instead of blocking "
        "private/tactic checks (always exits 0)",
    )
    parser.add_argument(
        "--github",
        action="store_true",
        help="with --pure-imports --base, emit ::warning annotations and append to $GITHUB_STEP_SUMMARY",
    )
    parser.add_argument(
        "--limit",
        type=int,
        default=DEFAULT_ANNOTATION_LIMIT,
        metavar="N",
        help=f"maximum ::warning annotations emitted with --github (0 = unlimited, default {DEFAULT_ANNOTATION_LIMIT})",
    )
    parser.add_argument(
        "--ref",
        default=None,
        help="inspect a committed revision instead of the working tree",
    )
    parser.add_argument(
        "--whole-file",
        action="store_true",
        help="with --base, include pre-existing findings in modified files too",
    )
    parser.add_argument("--root", type=Path, default=root, help="repository root")
    args = parser.parse_args(argv)
    if args.limit < 0:
        parser.error("--limit must be non-negative")
    is_base_mode = not (args.all or args.report or args.list is not None)
    if args.whole_file and not is_base_mode:
        parser.error("--whole-file only applies to --base mode")
    if args.pure_imports and args.all:
        parser.error("--pure-imports is advisory; use --report instead of --all")
    if args.github and not (args.pure_imports and is_base_mode):
        parser.error("--github only applies to --pure-imports with --base")

    scan_flags = (
        {"check_private": False, "check_imports": False, "check_pure_imports": True}
        if args.pure_imports
        else {"check_private": True, "check_imports": True, "check_pure_imports": False}
    )

    if args.list is not None:
        resolved_ref = _resolve_commit(args.root, args.ref, label="target revision") if args.ref is not None else None
        rels = all_checked_files(args.root, args.list, git_ref=resolved_ref)
        findings = scan_tree(args.root, rels, parallel=True, git_ref=resolved_ref, **scan_flags)
        print(format_summary(findings, len(rels), pure_only=args.pure_imports))
        return 0

    if args.report or args.all:
        resolved_ref = _resolve_commit(args.root, args.ref, label="target revision") if args.ref is not None else None
        rels = all_checked_files(args.root, git_ref=resolved_ref)
        findings = scan_tree(args.root, rels, parallel=True, git_ref=resolved_ref, **scan_flags)
        print(format_summary(findings, len(rels), pure_only=args.pure_imports))
        return 1 if (args.all and findings) else 0

    new_findings, preexisting, checked_count = check_against_base(
        args.root, args.base, target_ref=args.ref, **scan_flags
    )
    reported = new_findings + preexisting if args.whole_file else new_findings
    if args.pure_imports:
        if preexisting and not args.whole_file:
            print(
                f"Note: {len(preexisting)} pre-existing unused pure-lemma import(s) in modified "
                "file(s) (already unused at comparison base; advisory):"
            )
            for finding in preexisting:
                print(f"  {finding.format()}")
        if reported:
            for finding in reported:
                print(f"advisory: {finding.format()}")
            if args.github:
                emitted = reported if args.limit == 0 else reported[: args.limit]
                for finding in emitted:
                    title = (
                        "Public pure-lemma import (advisory)"
                        if finding.kind == "public_pure_import"
                        else "Unused pure-lemma import (advisory)"
                    )
                    print(
                        f"::warning file={escape_github(finding.path, prop=True)},"
                        f"line={finding.line},"
                        f"title={title}::"
                        f"{escape_github(finding.detail)}"
                    )
                if args.limit and len(reported) > args.limit:
                    print(
                        f"Note: omitted {len(reported) - args.limit} additional ::warning "
                        f"annotation(s) beyond --limit {args.limit}."
                    )
                summary = os.environ.get("GITHUB_STEP_SUMMARY")
                if summary:
                    with Path(summary).open("a", encoding="utf-8") as handle:
                        handle.write(
                            "\n"
                            + format_pure_import_markdown(
                                reported,
                                len(preexisting),
                                checked_count,
                                whole_file=args.whole_file,
                            )
                        )
        else:
            print(f"No newly unused pure-lemma imports found ({checked_count} changed Lean file(s)).")
        return 0

    if preexisting and not args.whole_file:
        print(
            f"Note: {len(preexisting)} pre-existing dead-code finding(s) in modified file(s) "
            "(already dead at comparison base; not blocking):"
        )
        for finding in preexisting:
            print(f"  {finding.format()}")
    if reported:
        for finding in reported:
            print(f"ERROR: {finding.format()}", file=sys.stderr)
        return 1
    print(f"Dead-code check passed ({checked_count} changed Lean file(s)).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
