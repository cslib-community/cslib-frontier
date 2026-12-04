#!/usr/bin/env python3
"""Catch orphaned `private` declarations and unused tactic-only imports in changed Lean files.

Usage: python3 scripts/check_dead_code.py [--base REF [--whole-file] | --all | --report | --list [PREFIX]]
           [--root DIR]

Two mechanical dead-code checks that read only Lean sources (no Lean installation or build outputs):

1. Orphaned `private` declarations (under `CslibFrontier/`).
   Flags top-level `private theorem`, `private lemma`, `private def` and `private abbrev`
   declarations that have zero references outside their own command span within the file.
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
   - References via dot notation (`.bar`), qualified names (`Foo.bar`), unqualified names (`bar`),
     guillemet-escaped names (`«bar»`), and Lean interpolated strings (`s!"... {bar}"`) all count
     as uses; comments and docstrings are masked.
   - If a reference appears inside the declaration's inferred span after an intervening
     unclassified column-0 non-comment, non-closing-delimiter starter (word, symbol, Unicode,
     numeric, or literal), an indented separate command, or a depth-0 reserved command keyword,
     the finding is suppressed rather than risking a false positive on an uncertain command
     boundary.

2. Unused tactic-only imports (under `CslibFrontier/`, `CslibFrontierTests/`,
   `CslibFrontierKiCadTests/`).
   Flags plain private `import Mathlib.Tactic.<X>` and pure single-tactic
   `import CslibFrontier.Tactic.<X>` lines when none of the tactics, attributes, simp sets, helper
   lemmas, or implicit dischargers provided by `<X>` appears in uncommented, non-string code
   outside the import header. Skips `public import`, `meta import`, `import all`, import lines
   carrying `-- shake: keep`, files carrying `-- shake: keep-all`, and import-only re-export hub
   files.

In the default `--base REF` mode (default `origin/main`), the check compares the working tree
against the merge base of `REF` and `HEAD` (or `REF` itself in shallow CI checkouts). It fails
(exit 1) when an added or modified file introduces a finding that was not already dead at the
comparison base—catching both newly added dead code and existing private helpers or tactic
imports left unused after a refactor—while reporting any pre-existing findings in touched files as
informational notes (pass `--whole-file` to fail on those too).

`--all` checks every file under the checked roots and exits 1 if any findings exist. `--report`
and `--list [PREFIX]` print all findings (whole repo or under `PREFIX`) and always exit 0.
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
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_changed_files as ccf  # noqa: E402
from proof_lengths import (  # noqa: E402
    COMMAND_PREFIX,
    masks,
    scope_prefixes,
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

_IMPORT_LINE_RE = re.compile(
    r"^[ \t]*(?P<pub>public\s+)?(?P<meta>meta\s+)?import\s+(?P<all>all\s+)?(?P<mod>[A-Za-z0-9_.]+)",
    re.M,
)
_IMPORT_ALL_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+all\s+([A-Za-z0-9_.]+)",
    re.M,
)
_MODULE_LINE_RE = re.compile(r"^[ \t]*module\b[^\n]*$", re.M)
_SHAKE_KEEP_ALL_RE = re.compile(r"--\s*shake:\s*keep-all\b")
_SHAKE_KEEP_LINE_RE = re.compile(r"--\s*shake:\s*keep(?![-\w])")


def _tactic_pat(*tokens: str, extra: str | None = None) -> re.Pattern[str]:
    """Build a word-boundary pattern allowing trailing `!` or `?` on tactic names."""
    body = "|".join(re.escape(t) for t in tokens)
    pat = rf"(?<![A-Za-z0-9_'])(?:{body})(?![A-Za-z0-9_'])"
    if extra:
        pat = f"(?:{pat}|{extra})"
    return re.compile(pat)


# Single-tactic Mathlib modules mapped to (display_hint, usage_regex).
# Each regex covers the module's tactic names (including `!`/`?` variants via boundary), attributes,
# simp sets, implicit discharger callers (e.g. `positivity`/`field_simp`/`bound` calling `NormNum`
# extensions, or `gcongr`/`field_simp`/`linear_combination` calling `Positivity`), `hint`/`try?`
# where registered, and the module's meta/tactic namespace for metaprogramming code.
TACTIC_IMPORTS: dict[str, tuple[str, re.Pattern[str]]] = {
    "Mathlib.Tactic.Ring": (
        "`ring` / `ring_nf`",
        _tactic_pat(
            "ring", "ring1", "ring_nf", "ring1_nf", "ring2",
            "linear_combination", "linear_combination'", "polyrith",
            "name_poly_vars", "name_power_vars", "hint", "Tactic.Ring", "Tactic.RingNF",
        ),
    ),
    "Mathlib.Tactic.Ring.RingNF": (
        "`ring_nf` / `ring`",
        _tactic_pat("ring_nf", "ring1_nf", "ring", "ring1", "hint", "Tactic.Ring", "Tactic.RingNF"),
    ),
    "Mathlib.Tactic.Linarith": (
        "`linarith` / `nlinarith`",
        _tactic_pat("linarith", "nlinarith", "polyrith", "hint", "Tactic.Linarith"),
    ),
    "Mathlib.Tactic.NormNum": (
        "`norm_num` (or an implicit caller such as `positivity`/`field_simp`/`bound`/`gcongr`)",
        _tactic_pat(
            "norm_num", "norm_num1", "norm_cast", "push_cast",
            "positivity", "field_simp", "field", "bound",
            "gcongr", "gconvert", "gcongr_discharger", "grw",
            "finiteness", "cancel_denoms", "linear_combination", "linear_combination'",
            "hint", "try?", "Tactic.NormNum", "Meta.NormNum",
        ),
    ),
    "Mathlib.Tactic.Positivity": (
        "`positivity` (or a discharger caller such as `gcongr`/`field_simp`/`linarith`)",
        _tactic_pat(
            "positivity", "gcongr", "gconvert", "gcongr_discharger", "grw",
            "field_simp", "field", "finiteness", "bound",
            "linear_combination", "linear_combination'",
            "nlinarith", "linarith", "aesop", "hint", "try?",
            "Tactic.Positivity", "Meta.Positivity",
        ),
    ),
    "Mathlib.Tactic.FieldSimp": (
        "`field_simp`",
        _tactic_pat(
            "field_simp", "field_simp_discharge", "field_simps",
            "fieldEq", "fieldLe", "fieldLt", "hint", "try?", "Tactic.FieldSimp",
            extra=(
                r"(?<![A-Za-z0-9_'])(?:d?simp(?:_all)?|simpa)[!?]?"
                r"(?:\s+(?:[+-][A-Za-z0-9_]+|only|\((?:[^()\n]|\([^()\n]*\))*\)))*"
                r"\s*\[[^\]]*\bfield\b"
                r"|(?:(?<![A-Za-z0-9_'])(?:attribute|(?:builtin_)?d?simproc)\s*|@)\[[^\]]*\bfield\b"
            ),
        ),
    ),
    "Mathlib.Tactic.FinCases": (
        "`fin_cases`",
        _tactic_pat("fin_cases", "Tactic.FinCases"),
    ),
    "Mathlib.Tactic.IntervalCases": (
        "`interval_cases`",
        _tactic_pat("interval_cases", "Tactic.IntervalCases"),
    ),
    "Mathlib.Tactic.LinearCombination": (
        "`linear_combination`",
        _tactic_pat("linear_combination", "linear_combination'", "Tactic.LinearCombination"),
    ),
    "Mathlib.Tactic.Abel": (
        "`abel` / `abel_nf`",
        _tactic_pat("abel", "abel1", "abel_nf", "hint", "Tactic.Abel"),
    ),
    "Mathlib.Tactic.GCongr": (
        "`gcongr` / `gconvert` / `rel`",
        _tactic_pat(
            "gcongr", "gconvert", "gcongr_discharger", "gcongr_forward",
            "rel", "hint", "Tactic.GCongr",
            extra=r"(?<![A-Za-z0-9_'])gcongrHole%",
        ),
    ),
    "Mathlib.Tactic.NoncommRing": (
        "`noncomm_ring`",
        _tactic_pat("noncomm_ring", "hint", "try?", "Tactic.NoncommRing"),
    ),
    "Mathlib.Tactic.Tauto": (
        "`tauto`",
        _tactic_pat("tauto", "hint", "Tactic.Tauto"),
    ),
    "Mathlib.Tactic.SplitIfs": (
        "`split_ifs`",
        _tactic_pat("split_ifs", "Tactic.SplitIfs"),
    ),
    "Mathlib.Tactic.Group": (
        "`group`",
        _tactic_pat("group", "hint", "Tactic.Group"),
    ),
    "Mathlib.Tactic.Zify": (
        "`zify`",
        _tactic_pat("zify", "zify_simps", "qify", "Tactic.Zify"),
    ),
    # Pure/self-contained `CslibFrontier.Tactic.*` modules whose syntax, simp sets, and exported
    # helper lemmas can be checked syntactically without false positives.
    # Intentionally omitted `CslibFrontier.Tactic.*` modules:
    # - Internal helper libraries (not user-facing tactics): `BindChain`, `CertificatePreparation`,
    #   `FailureNote`.
    # - Modules that register global/scoped `fun_prop`, Aesop, `simp`, or `positivity` extensions
    #   or re-export domain rule libraries used without naming the tactic: `Degree`, `FOOperator`,
    #   `FirstOrder`, `LogSpace`, `Negligible`, `PPT`, `PolyTime`, `PositivityLemma`,
    #   `RealizePPT`, `Space`, `ValidProg`.
    "CslibFrontier.Tactic.CircuitBound": (
        "`circuit_bound` / `circuit_simps`",
        _tactic_pat(
            "circuit_bound", "circuit_simps",
            "dite_le_max", "forall_mem_ofFn", "sum_map_le_length_mul",
            "Tactic.CircuitBound",
        ),
    ),
    "CslibFrontier.Tactic.CommuteLeft": (
        "`commute_left`",
        _tactic_pat("commute_left", "Tactic.CommuteLeft"),
    ),
    "CslibFrontier.Tactic.ENNRealToReal": (
        "`ennreal_to_real` / `ennreal_toReal`",
        _tactic_pat(
            "ennreal_to_real", "ennreal_to_real_side", "ennreal_toReal",
            "toReal_ite", "Tactic.ENNRealToReal",
        ),
    ),
    "CslibFrontier.Tactic.EncLen": (
        "`enc_len`",
        _tactic_pat("enc_len", "Tactic.EncLen"),
    ),
    "CslibFrontier.Tactic.FinIndex": (
        "`fin_index` / `fin_index_simps`",
        _tactic_pat("fin_index", "fin_index_simps", "Tactic.FinIndex"),
    ),
    "CslibFrontier.Tactic.FinsetCard": (
        "`finset_card`",
        _tactic_pat("finset_card", "Tactic.FinsetCard"),
    ),
    "CslibFrontier.Tactic.Fits": (
        "`fits`",
        _tactic_pat("fits", "wram_arith", "Tactic.Fits"),
    ),
    "CslibFrontier.Tactic.GameHop": (
        "`game_trans` / `peel_binds`",
        _tactic_pat(
            "game_trans", "peel_binds",
            "coe_advantage_triangle_add",
            "succProbability_le_of_advantage_pure_false_le",
            "coe_succProbability_le_of_advantage_pure_false_le",
            "coe_advantage_bind_le_of_support",
            "coe_advantage_runStatelessOracle_le_of_support",
            "closeTo_runStatelessOracle",
            "runStatelessOracle_congr_on_support",
            "runStatelessOracle_comm",
            "Tactic.GameHop",
        ),
    ),
    "CslibFrontier.Tactic.LRATTauto": (
        "`lrat_tauto`",
        _tactic_pat("lrat_tauto", "Tactic.LRATTauto"),
    ),
    "CslibFrontier.Tactic.LinarithCast": (
        "`cast_linarith` / `cast_nlinarith`",
        _tactic_pat("cast_linarith", "cast_nlinarith", "castToField", "Tactic.LinarithCast"),
    ),
    "CslibFrontier.Tactic.OptionMatch": (
        "`option_match_to_elim`",
        _tactic_pat("option_match_to_elim", "Tactic.OptionMatch"),
    ),
    "CslibFrontier.Tactic.PMFSwap": (
        "`pmf_swap` / `pmf_hoist`",
        _tactic_pat("pmf_swap", "pmf_hoist", "Tactic.PMFSwap"),
    ),
    "CslibFrontier.Tactic.Realize": (
        "`realize`",
        _tactic_pat("realize", "realizeDict", "realizeDictWith", "elabRealize", "Tactic.Realize"),
    ),
    "CslibFrontier.Tactic.StrideOmega": (
        "`stride_omega`",
        _tactic_pat(
            "stride_omega", "wram_arith",
            "mul_add_le_of_lt", "mul_trichotomy",
            "two_mul_pow_le_of_lt", "two_pow_trichotomy",
            "Tactic.StrideOmega",
        ),
    ),
    "CslibFrontier.Tactic.SuppCases": (
        "`supp_cases` / `supp_norm`",
        _tactic_pat(
            "supp_cases", "supp_norm",
            "mem_support_ite_iff", "mem_support_dite_iff", "mem_supportWith_ite_iff",
            "Tactic.SuppCases",
        ),
    ),
    "CslibFrontier.Tactic.Synthesis": (
        "`synthesis_available` / `synthesis_step`",
        _tactic_pat("synthesis_available", "synthesis_step", "Tactic.Synthesis"),
    ),
    "CslibFrontier.Tactic.UniformRelabel": (
        "`relabel_uniform` / `drop_uniform`",
        _tactic_pat(
            "relabel_uniform", "drop_uniform",
            "uniformOfFintype_map_bijective", "bind_const_of_eq",
            "Tactic.UniformRelabel",
        ),
    ),
    "CslibFrontier.Tactic.UpdateSimp": (
        "`update_simp`",
        _tactic_pat(
            "update_simp", "reduceUpdateStep",
            "ite_update_of_ne", "ite_update_else_same_of_ne",
            "ite_update_then_of_ne", "ite_update_else_of_ne",
            "ite_update_then_of_eq", "ite_update_else_of_eq",
            "Tactic.UpdateSimp",
        ),
    ),
    "CslibFrontier.Tactic.WramOmega": (
        "`wram_omega` / `wram_arith`",
        _tactic_pat("wram_omega", "wram_omega_silent", "wram_arith", "Tactic.WramOmega"),
    ),
}

_TACTIC_IMPORT_PREFIXES = ("Mathlib.Tactic.", "CslibFrontier.Tactic.")


def _has_tracked_tactic_prefix(text: str) -> bool:
    return any(prefix in text for prefix in _TACTIC_IMPORT_PREFIXES)


@dataclass(frozen=True)
class Finding:
    """A single dead-code finding in a Lean source file."""

    path: str
    line: int
    kind: str  # "private" or "import"
    name: str  # full declaration name (for "private") or imported module (for "import")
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
        if not starts or not COMMAND_PREFIX.search(syntax[starts[-1]:start].rstrip()):
            starts.append(start)
    return starts


def parse_private_decl(cmd: str) -> tuple[str, str, int, int] | None:
    """If `cmd` is an unattributed `private theorem|lemma|def|abbrev`, return
    `(kw, name, kw_off, name_end_off)`.

    Handles arbitrarily ordered `@[...]` attribute blocks and `open ... in` / `set_option ... in` /
    `omit ... in` / `include ... in` / `variable ... in` / `attribute ... in` prefixes. Any `@[...]`
    attribute on the declaration suppresses reporting.
    """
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
    return kw, name_match.group(0), match.start(2), name_match.end()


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


def _reference_pattern(name: str) -> re.Pattern[str]:
    """Regex matching references to `name` via bare, qualified, dot-notation, or escaped forms."""
    last = name.rsplit(".", 1)[-1]
    alts = [re.escape(last)]
    if last.startswith("«") and last.endswith("»"):
        inner = last[1:-1]
        if _PLAIN_IDENT.fullmatch(inner):
            alts.append(re.escape(inner))
    return re.compile(rf"(?<![{_ID_LOOKBEHIND}])(?:{'|'.join(alts)})(?![{_ID_REST}])")


def orphaned_private_decls(
    text: str,
    rel: str,
    *,
    code: str | None = None,
    syntax: str | None = None,
) -> list[Finding]:
    """Return orphaned `private theorem|lemma|def|abbrev` declarations in a library source file."""
    if "private" not in text:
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
    prefixes = scope_prefixes(syntax)
    listed: set[str] | None = None
    findings: list[Finding] = []
    for start, end in zip(starts, bounds[1:]):
        parsed = parse_private_decl(syntax[start:end])
        if parsed is None:
            continue
        kw, name, kw_off, name_end_off = parsed
        ref_pat = _reference_pattern(name)
        if ref_pat.search(code, 0, start) or ref_pat.search(code, end):
            continue
        name_end = start + name_end_off
        if any(
            _has_intervening_command(syntax, name_end, m.start(), code=code)
            for m in ref_pat.finditer(code, name_end, end)
        ):
            continue
        if listed is None:
            listed = set(ccf.listed_identifiers(text))
        last = name.rsplit(".", 1)[-1]
        if listed and (
            name in listed
            or last in listed
            or any(tok.endswith("." + last) for tok in listed)
        ):
            continue
        decl_off = start + kw_off
        prefix = prefixes[bisect.bisect_right(prefixes, decl_off, key=lambda x: x[0]) - 1][1]
        full_name = name.removeprefix("_root_.") if name.startswith("_root_.") else prefix + name
        line = text.count("\n", 0, decl_off) + 1
        findings.append(
            Finding(
                path=rel,
                line=line,
                kind="private",
                name=full_name,
                detail=(
                    f"orphaned `private {kw} {name}` has no references in this file "
                    "(remove it, use it, or make it public if it is intended API)"
                ),
            )
        )
    return findings


def _is_import_only_hub(syntax: str) -> bool:
    """Whether `syntax` (comments/strings masked) contains only `module` and `import` lines."""
    stripped = _IMPORT_LINE_RE.sub("", syntax)
    stripped = _MODULE_LINE_RE.sub("", stripped)
    return not stripped.strip()


def unused_tactic_imports(
    text: str,
    rel: str,
    *,
    syntax: str | None = None,
) -> list[Finding]:
    """Return clearly unused single-tactic imports (`Mathlib.Tactic.*` / `CslibFrontier.Tactic.*`)."""
    if not _has_tracked_tactic_prefix(text):
        return []
    if _SHAKE_KEEP_ALL_RE.search(text):
        return []
    if syntax is None:
        try:
            _, syntax = masks(text)
        except ValueError:
            return []
    if _is_import_only_hub(syntax):
        return []
    private_tactics: list[tuple[int, str]] = []
    for match in _IMPORT_LINE_RE.finditer(syntax):
        if match.group("pub") or match.group("meta") or match.group("all"):
            continue
        mod = match.group("mod")
        if mod in TACTIC_IMPORTS:
            line_end = text.find("\n", match.start())
            raw_line = text[match.start():] if line_end == -1 else text[match.start():line_end]
            if _SHAKE_KEEP_LINE_RE.search(raw_line):
                continue
            private_tactics.append((match.start(), mod))
    if not private_tactics:
        return []
    body = _IMPORT_LINE_RE.sub("", syntax)
    findings: list[Finding] = []
    seen_mods: set[str] = set()
    for offset, mod in private_tactics:
        if mod in seen_mods:
            continue
        seen_mods.add(mod)
        hint, pattern = TACTIC_IMPORTS[mod]
        if pattern.search(body):
            continue
        line = text.count("\n", 0, offset) + 1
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


def _extract_import_all_targets(text: str) -> set[str]:
    """Return module names imported via uncommented `import all` in `text`."""
    if "import all" not in text:
        return set()
    try:
        _, syntax = masks(text)
    except ValueError:
        syntax = text
    return {m.group(1) for m in _IMPORT_ALL_RE.finditer(syntax)}


def find_import_all_targets(root: Path, candidates: set[str] | None = None) -> set[str]:
    """Discover module names imported via `import all` anywhere in `root`.

    When `candidates` is an empty set, returns immediately with zero filesystem scan. Uses `git
    grep` plus untracked Lean files when `root` is a Git repository, falling back to `os.walk`
    otherwise, and confirms every hit after comment masking so comments cannot spoof `import all`.
    """
    if candidates is not None and not candidates:
        return set()
    candidate_paths: set[Path] = set()
    existing_roots = [top for top in IMPORT_ALL_SCAN_ROOTS if (root / top).is_dir()]
    if not existing_roots:
        return set()
    used_git = False
    if (root / ".git").exists():
        grep = ccf.git(
            root,
            "grep",
            "-l",
            "-I",
            "-z",
            "-E",
            r"^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+all[[:space:]]+",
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
    if not used_git:
        for top in existing_roots:
            for dirpath, dirnames, filenames in os.walk(root / top):
                dirnames[:] = [d for d in dirnames if d != ".lake"]
                for fn in filenames:
                    if fn.endswith(".lean"):
                        candidate_paths.add(Path(dirpath) / fn)
    targets: set[str] = set()
    for path in candidate_paths:
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        if "import all" in text:
            targets |= _extract_import_all_targets(text)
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
) -> list[Finding]:
    """Run enabled dead-code checks on a single file's source text."""
    need_private = check_private and rel.startswith(LIBRARY_ROOT) and "private" in text
    need_imports = (
        check_imports
        and rel.startswith(CHECKED_ROOTS)
        and _has_tracked_tactic_prefix(text)
        and not _SHAKE_KEEP_ALL_RE.search(text)
    )
    if not need_private and not need_imports:
        return []
    try:
        code, syntax = masks(text)
    except ValueError:
        return []
    findings: list[Finding] = []
    if need_private:
        findings.extend(orphaned_private_decls(text, rel, code=code, syntax=syntax))
    if need_imports:
        findings.extend(unused_tactic_imports(text, rel, syntax=syntax))
    findings.sort(key=lambda f: (f.line, f.kind, f.name))
    return findings


def _scan_worker(args: tuple[str, str, bool]) -> list[Finding]:
    abs_path, rel, check_private = args
    text = Path(abs_path).read_text(encoding="utf-8", errors="replace")
    return scan_text(text, rel, check_private=check_private, check_imports=True)


def all_checked_files(root: Path, prefix: str = "") -> list[str]:
    """All `.lean` files under `CHECKED_ROOTS`, optionally filtered by a repo-relative prefix."""
    norm = prefix.strip("/")
    files: list[str] = []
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


def scan_tree(root: Path, rels: list[str], *, parallel: bool = True) -> list[Finding]:
    """Scan the given repo-relative `.lean` files, filtering out `import all` targets."""
    if not rels:
        return []
    if parallel and len(rels) > 64:
        import_all = find_import_all_targets(root)
        work = [
            (str(root / rel), rel, _module_name(rel) not in import_all)
            for rel in rels
            if (root / rel).is_file()
        ]
        workers = max(1, min(os.cpu_count() or 1, 8))
        findings: list[Finding] = []
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for chunk in pool.map(_scan_worker, work, chunksize=64):
                findings.extend(chunk)
        findings.sort(key=lambda f: (f.path, f.line, f.kind, f.name))
        return findings

    raw_findings: list[Finding] = []
    for rel in rels:
        path = root / rel
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        raw_findings.extend(scan_text(text, rel, check_private=True, check_imports=True))
    private_mods = {_module_name(f.path) for f in raw_findings if f.kind == "private"}
    if private_mods:
        import_all = find_import_all_targets(root, private_mods)
        if import_all:
            raw_findings = [
                f
                for f in raw_findings
                if f.kind != "private" or _module_name(f.path) not in import_all
            ]
    raw_findings.sort(key=lambda f: (f.path, f.line, f.kind, f.name))
    return raw_findings


def check_against_base(
    root: Path, ref: str
) -> tuple[list[Finding], list[Finding], int]:
    """Compare dead-code findings in added/modified files against the comparison base.

    Returns `(new_findings, preexisting_findings, checked_file_count)`.
    """
    base = ccf.comparison_base(root, ref)
    added, modified = ccf.changed_files(root, ref)
    added_lean = [p for p in added if p.endswith(".lean") and p.startswith(CHECKED_ROOTS)]
    modified_lean = [p for p in modified if p.endswith(".lean") and p.startswith(CHECKED_ROOTS)]
    all_changed = sorted(set(added_lean + modified_lean))
    if not all_changed:
        return [], [], 0

    current = scan_tree(root, all_changed, parallel=False)
    if not current:
        return [], [], len(all_changed)

    added_set = set(added_lean)
    by_path: dict[str, list[Finding]] = defaultdict(list)
    for finding in current:
        by_path[finding.path].append(finding)

    new_findings: list[Finding] = []
    preexisting: list[Finding] = []
    for rel, path_findings in sorted(by_path.items()):
        if rel in added_set:
            new_findings.extend(path_findings)
            continue
        show = ccf.git(root, "show", f"{base}:{rel}")
        if show.returncode != 0:
            new_findings.extend(path_findings)
            continue
        base_keys = {
            f.key
            for f in scan_text(show.stdout, rel, check_private=True, check_imports=True)
        }
        for finding in path_findings:
            if finding.key in base_keys:
                preexisting.append(finding)
            else:
                new_findings.append(finding)
    return new_findings, preexisting, len(all_changed)


def format_summary(findings: list[Finding], checked_count: int) -> str:
    """Format a compact grouped summary for `--report` / `--list`."""
    counts = Counter(f.kind for f in findings)
    lines = [
        f"Scanned {checked_count} file(s): "
        f"{counts['private']} orphaned private declaration(s), "
        f"{counts['import']} unused tactic import(s)."
    ]
    if findings:
        lines.append("")
        for finding in findings:
            lines.append(f"  {finding.format()}")
    return "\n".join(lines)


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
        "--whole-file",
        action="store_true",
        help="with --base, fail on pre-existing findings in modified files too",
    )
    parser.add_argument("--root", type=Path, default=root, help="repository root")
    args = parser.parse_args(argv)
    if args.whole_file and (args.all or args.report or args.list is not None):
        parser.error("--whole-file only applies to --base mode")

    if args.list is not None:
        rels = all_checked_files(args.root, args.list)
        findings = scan_tree(args.root, rels, parallel=True)
        print(format_summary(findings, len(rels)))
        return 0

    if args.report or args.all:
        rels = all_checked_files(args.root)
        findings = scan_tree(args.root, rels, parallel=True)
        print(format_summary(findings, len(rels)))
        return 1 if (args.all and findings) else 0

    new_findings, preexisting, checked_count = check_against_base(args.root, args.base)
    enforced = new_findings + preexisting if args.whole_file else new_findings
    if preexisting and not args.whole_file:
        print(
            f"Note: {len(preexisting)} pre-existing dead-code finding(s) in modified file(s) "
            "(already dead at comparison base; not blocking):"
        )
        for finding in preexisting:
            print(f"  {finding.format()}")
    if enforced:
        for finding in enforced:
            print(f"ERROR: {finding.format()}", file=sys.stderr)
        return 1
    print(f"Dead-code check passed ({checked_count} changed Lean file(s)).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
