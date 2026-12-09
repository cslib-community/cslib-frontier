#!/usr/bin/env python3
"""Advisory check for pre-landing tactic adoption and proof-hygiene anti-patterns.

Usage: python3 scripts/check_tactic_adoption.py [--base REF] [--ref REV] [--github] [--limit N]
       python3 scripts/check_tactic_adoption.py [--all | --report] [--ref REV] [--limit N]

Scans added or modified lines in `CslibFrontier/` (or the whole library with `--all` / `--report`)
using pure Python without invoking Lean. Comments and string literals are masked via
`proof_lengths.masks`, except when checking for a reason comment or module docstring on `import all`.

Detected rules:
1. `polytime-bypass`: >= 3 manual `ComputableInPolyTime` combinator calls added in one
   `theorem`/`lemma` declaration (qualified `ComputableInPolyTime.{comp,prod,cons,fst,snd,fst',
   snd',unary_*,binary_*,bool_*}`, dot-notation `.{fst',snd',unary_*',binary_*',bool_*'}` inside a
   `ComputableInPolyTime` command, body-side dot-notation `.{comp,prod,cons}` inside a
   `ComputableInPolyTime`-returning or `ComputableInPolyTime.*`-calling command, or under
   `open ... ComputableInPolyTime` — including inline `by open ... in` and local `open ... in`
   inside mixed `ComputableInO` proofs, while excluding `open scoped`, `hiding`/`renaming`,
   parenthesized explicit-identifier opens, `attribute`, `Polynomial.comp`, and `def`/`abbrev`/
   `instance` commands — unqualified `fst`/`snd`/`fst'`/`snd'`/`unary_*`/`binary_*`/`bool_*` or
   anonymous `.fst`/`.snd`) outside the import closure of
   `CslibFrontier.Tactic.{PolyTime,RealizePPT}` when that declaration does not invoke `polytime`,
   `ppt`, or `realize_ppt` in tactic position (invoking the tactic in another declaration of the
   file or merely importing `Tactic.PolyTime` does not exempt).
2. `cast-linarith-bypass`: in an ordered-field proof (`ℝ`/`ℚ`/`Field`), `push_cast` (without extra
   rewrite arguments, a trailing closing tactic, or a non-field enclosing `have`/`calc` target)
   immediately before a standalone `(n)linarith` (or `constructor <;> (n)linarith`), or a
   non-parameterized field-targeted `have ... := by exact_mod_cast` (with `exact_mod_cast` as the
   sole tactic after `:= by`, excluding downward/non-field casts and intervening `field_simp`) in
   the same proof scope followed within 3 lines by `(n)linarith` that can consume and eliminate it
   (excluding hypotheses omitted from `(n)linarith only [...]`, used as non-bare arguments, or
   still referenced later in the same proof scope).
3. `pmf-bypass`: `PMF.bind_comm` paired with `congrArg (PMF.bind ...)` or paired within 4 lines in
   the same branch (without crossing a `have` boundary) with `congr 1; funext`/`congr 1; ext`/
   `congr 1 with`/`congr 1` + `funext`/`ext` or `congrArg _ (funext ...)` in a command not
   invoking `pmf_swap`/`pmf_hoist`, or `simp only` containing both `PMF.bind_bind` and
   `PMF.bind_map` (outside the `PMFSwap`/`Probabilistic.Norm` closures).
4. `finset-card-bypass`: >= 2 Boolean-algebra `Finset.card_*` lemmas within 6 lines before
   `omega` in the same proof branch (scoped via `_same_branch_within` and rejecting inline-`by`
   subproof leakage across lines) of a theorem/lemma body not invoking `finset_card` (outside the
   `FinsetCard` closure, excluding side-goal `omega` inside `Nat.cast_sub` and
   `Finset.card_image_of_inj{ective,On}`).
5. `eqvgen-induction`: `induction ... with`, dot-notation `.induction ... with`, or
   `EqvGen.rec ... with` block handling `| rel`, `| refl`, `| symm`, `| trans` where `refl`,
   `symm`, and `trans` are one-line reflexivity/symmetry/transitivity boilerplate (or term-mode
   `EqvGen.rec` with trivial `rfl`/`.symm`/`.trans` lambdas).
6. `function-extend-handroll`: `if h : ∃ x [: T], f x = y then ... h.choose ... else` (or reversed
   `y = f x`) with a single unbounded binder, an identifier/dotted-projection target not appearing
   in `T` or `f x`, no nested `if`/`match` in the `then` branch, no `let`/`match`/`if`/multi-line
   block in `else`, and `h` used only via `choose` (not as a proof term in `then` or `else`).
7. `tactic-mode-def`: newly added `def ... := by` (stripping leading `omit`/`include`/`open ... in`
   prefixes, excluding `instance`/`theorem`/`lemma`/`abbrev`), suggesting `open Classical in` when
   `classical` is the first tactic.
8. `added-import-all`: newly added `(public )?(meta )?import all <Mod>` in `CslibFrontier/`
   without a reason comment beside the import or in the module docstring (`CONTRIBUTING.md`).
9. `foundations-mono-type`: public declaration header or public-section `variable` command in
   `CslibFrontier/Foundations/` with a top-level bare `(X : Type)` or `{X : Type}` binder instead
   of `Type*`, excluding binders pinned to `Type` by a `Type → Type _` functor/monad binder, a
   dependent `... → Type` family referencing the bound variable, or a `Type`-pinned type
   constructor/predicate (`PartyTensor` family, `PPExpr`/`DimCalculus`, `HadamardClass`,
   `Covering`/`CoveredBy`, `ClockedComp`/`OracleComp.interpret`, while still flagging unpinned
   scalar/module rings such as `[Field K]`), and excluding binders annotated with
   `-- mono-type: <reason>`.
10. `long-inline-def-by`: non-`meta` `def`/`abbrev`/`instance` command (excluding top-level
    `def ... := by` covered by rule 7, and excluding trailing `termination_by`/`decreasing_by`
    clauses while still measuring the definition body before them) whose body embeds >= 30
    non-blank code lines across multi-line (> 3 lines) `by` tactic blocks (in `--base` diff mode,
    suppressed for pre-existing declarations whose embedded tactic-line count did not grow).
11. `junk-boundary-lemma`: public `theorem`/`lemma` whose name has no standalone
    `zero`/`empty`/`bot`/`nil` word segment when its statement mentions `(Real.)?log(b)` and its
    proof invokes `(Real.)?log(b)_zero`, or its statement contains `/` with a non-literal
    denominator (outside `ComputableInPolyTime (fun ... => ...)`) and its proof invokes a
    totalized-junk `div_zero` (excluding extended-real `ENNReal.div_zero` / `EReal.div_zero` /
    `WithTop.div_zero`, and ignoring `_zero` rewrites solely inside `at <ident>` without `⊢`/`*`
    when `<ident>` is purely local or the step immediately discharges a contradiction).
12. `public-tactic-import`: `public import` of pure proof/deriving tactics outside `.../Tactic/...`
    and non-tactic-defining files (covering allowlisted `Mathlib.Tactic.*` and strictly pure-proof
    `CslibFrontier.Tactic.*` modules, excluding `.Init`, attribute-defining, and internal meta
    helper modules), respecting `-- shake: keep` / `-- shake: keep-all`.
13. `update-simp-bypass`: chained or conditional `Function.update` peeling inside a theorem/lemma
    body outside the `UpdateSimp` closure and `CslibFrontier/Tactic/` (`rw`/`simp` bracket with
    >= 2 top-level `Function.update_{of_ne,noteq,self}` including at least one inline
    `by`/`show ... by`/`fun ... by`/`Nat.ne_of_* (by ...)` proof using
    `omega`/`wram_omega`/`stride_omega`/`decide`/`contradiction`, OR >= 3 qualifying
    hypothesis-/helper-arg `Function.update_{of_ne,noteq}` in one `rw`/`simp` bracket,
    same-target `;`-chain, or consecutive standalone same-target `rw`/`erw`/`simp [only]` lines
    at matching proof indentation (or >= 2 consecutive lines when at least one has an inline tactic
    proof), same-line `;`-chained or consecutive-line `rw [Function.update_{of_ne,noteq} ...]`
    steps with inline `omega`/`decide`, `repeat` with `Function.update_{of_ne,noteq}`,
    `split_ifs <;>` with `Function.update_{of_ne,noteq}` and inline `omega`/`decide`,
    `simp (disch := omega|decide) [only] [... Function.update_apply ...]`, or non-`funext`
    `rw`/`simp [only] [... Function.update_apply ...]` paired directly with `split_ifs`/`if_neg` +
    `omega`/`decide`).
14. `enc-len-bypass`: `simp [only] [...]` or `rw [...]` expanding standard encoding-length lemmas
    (`length_encProd`, `length_delimit`, `length_encSum`, `encList_{nil,cons}`, `encSum_{inl,inr}`,
    `encSilentOption_{none,some}`, `encOption_{none,some}`, or `{encUnary,encBits,encBool}_apply`
    paired with `List.length_{replicate,nil,cons,append}`) immediately before `omega`, `lia`, or
    `linarith` in a theorem/lemma body outside the `EncLen` closure and `CslibFrontier/Tactic/`.
15. `supp-cases-bypass`: `simp only [...] at <h₁ ...>` or `rw [...] at <h₁ ...>` (one or more named
    hypotheses, without `*` or `⊢`) with >= 2 `supp_norm` support lemmas, or >= 2 forward
    `.mp`/`.1` inversions of `mem_support_*_iff`/`mem_supportWith_*_iff` within 10 lines in the
    same proof branch (without crossing `have`, `by`-subproof, or `intro`/`refine`/`apply`/`exact`
    boundaries), inside a theorem/lemma body outside the `SuppCases` closure and
    `CslibFrontier/Tactic/`.
16. `wram-omega-bypass`: manual `unfold`/`dsimp only` (or `simp only` for `Fits` / locally
    `@[wram_arith]` definitions) immediately before `omega` in a theorem/lemma body outside the
    `WramOmega` closure and `CslibFrontier/Tactic/` (unfolding `Fits` in a WordRAM file, unfolding
    a locally `@[wram_arith]`-tagged definition, or unfolding >= 2 non-stdlib, non-local
    `let`/`set`/`intro` definitions in a `WordRAM` file).
17. `realize-ppt-bypass`: >= 3 manual `IsPPTOn`/`IsOraclePPTOn`/`ComputableInPolyTime.{isPPTOn,
    isOraclePPTOn}` combinator calls added in one `theorem`/`lemma` declaration (excluding
    `IsTidyOraclePPT(On)`, `Computes*InTime*` targets/prefixes, `CountingFunction` dot prefixes,
    and `iterateWith_of_bounded_growth`/`mapM_with_of_bounded_output` wrappers) outside the
    `RealizePPT` closure and `CslibFrontier/Tactic/` when that declaration does not invoke
    `realize_ppt` in tactic position (invoking `realize_ppt` in another declaration of the file or
    merely importing `Tactic.RealizePPT` does not exempt).
18. `negligible-bypass`: manual `negligible_of_(eventually_)(coe_)le` paired in the same
    statement and proof branch with a `Negligible` closure combinator / `Real.toNNReal`, or >= 2
    explicit `Negligible`-specific closure combinators in one theorem/lemma body (excluding
    `not_negligible_` contradiction proofs) outside the `Negligible` closure,
    `CslibFrontier/Crypto/Negligible*`, and `CslibFrontier/Tactic/` when that declaration does not
    invoke `negligible` in tactic position.
19. `ennreal-to-real-bypass`: `simp only [...]` or `rw [...]` with >= 3 distinct `ennreal_toReal`
    push-through lemmas (or >= 2 including a side-condition-bearing push-through such as
    `toReal_add`, `toReal_sum`, `toReal_sub_of_le`, `tsum_toReal_eq`, `toReal_ofReal`,
    `toReal_rpow`), or an `ENNReal` bridge lemma paired within 8 lines in the same proof branch
    with a push-through or compound `ne_top` proof, in a theorem/lemma body not invoking
    `ennreal_to_real` outside the `ENNRealToReal` closure and `CslibFrontier/Tactic/`.
20. `game-hop-bypass`: in a theorem/lemma body outside the `GameHop` closure and
    `CslibFrontier/Tactic/`, independently checking: (a) when not invoking `game_trans`, >= 2
    game-hop triangle steps (`advantage_triangle` / `CloseTo.trans`) or a triangle step paired
    within 6 lines with `NNReal.{coe_le_coe,coe_add}` / `advantage_comm` (suggesting `game_trans`),
    and (b) when not invoking `peel_binds`, >= 2 bind-peeling steps (`advantage_bind_le*` /
    `CloseTo.bind_right`) within 15 lines in the same proof branch without crossing a `have`
    boundary (suggesting `peel_binds`).
21. `logspace-bypass`: per `theorem`/`lemma` declaration, >= 3 manual `ComputableInLogSpace.*`
    combinator calls in `ComputableInLogSpace` declarations (outside the `LogSpace` closure and
    `.../Complexity/{LogSpace,InSpace}/`) without invoking `logspace` in that declaration, or >= 3
    manual `ComputableInSpace.*` / `budget_*` combinator calls in `ComputableInSpace` declarations
    (outside the `Space` closure and `.../Complexity/InSpace/`) without invoking `space` in that
    declaration.
22. `fits-bypass`: manual `Fits.of_le` or `hfit*.of_le`/`hwb*.of_le`/`hw*.of_le` whose balanced
    inequality argument span (stopping at top-level `,`, `)`, `]`, `⟩`, `}`, `;`, or standalone `|`)
    is a top-level linear bound (`by omega`/`by linarith`/`by decide`, `Nat.le_add_*`,
    `Nat.le_succ`, `le_rfl`/`rfl`, or `Nat.le_of_lt` on a bare hypothesis / `Nat.mod_lt` /
    `Nat.lt_*` / `Fin.isLt` / `.isLt`, excluding nonlinear `nlinarith`/`Nat.mul_*`/`Nat.pow_*`/
    `Nat.one_le_pow`/`Nat.pow_pos`, unfolding `unfold`/`dsimp`/`simp`, and arbitrary nested
    external lemma calls) in a theorem/lemma body not invoking `fits` (outside the `Fits` closure
    and `CslibFrontier/Tactic/`).
23. `stride-omega-bypass`: in `WordRAM` theorem/lemma bodies not invoking `stride_omega` (outside
    the `StrideOmega` closure and `CslibFrontier/Tactic/`, excluding `nlinarith`/`ring`/`Nat.clog`/
    `Nat.log`/`Nat.iterLog`/`Nat.iterClog*`/`Nat.pow_{add,clog,log,le_pow*,lt_pow*}`/`Real`/`ℝ`),
    manual single-sided strided product arithmetic
    (`Nat.mul_{le,lt}_mul_{left,right,of_pos_left,of_pos_right}` paired on the same goal—without
    crossing goal-selection/splitting tactics or tuple separators—and linked to
    `Nat.{succ_mul,mul_succ,add_one_mul,mul_add_one}`, or a `have` without `^` followed on the same
    goal by a closing tactic-level `omega`) or variable-divisor `div`/`mod` reconstruction
    (`Nat.{div_add_mod'?,mul_add_div,add_mul_div_*,mul_add_mod,div_lt_of_lt_mul,lt_div_iff_mul_lt,
    le_div_iff_mul_le}`) paired on the same goal with non-trivial `div`/`mod` rewrite support
    (excluding 1-line term-mode `have`/`let` pairs and non-arithmetic `simp`/`simpa`) or a forward
    closing tactic-level `omega`.
24. `growth-poly-bypass`: >= 2 `PolyBounded.*` combinator calls (or 1 paired in-branch with a
    lowercase/expression dot-notation `.{add,mul,pow,mono,max,comp}` call) in a theorem/lemma body
    outside the `growth_poly` closure, `.../ResourceBounds/Polynomial/`, and
    `CslibFrontier/Tactic/` when the file never invokes `growth_poly` in tactic position.
25. `compute-degree-bypass`: in a univariate `Polynomial` file, a theorem/lemma body (not invoking
    `compute_degree` and excluding `MvPolynomial`/`MonomialOrder`/`totalDegree`/`degreeOf`/
    `MLPoly`) with a combining univariate `(nat)degree_*_le` / `_le_of_(degree_)le` /
    `C_mul_X_pow_le` lemma supported by `compute_degree` paired within 8 lines in the same proof
    branch (without crossing `have` or `calc` boundaries) with another distinct supported univariate
    `(nat)degree_*` lemma, excluding `Finset.sum`/`Finset.prod`, strict `<`, and unsupported
    `comp_le`.
26. `valid-prog-bypass`: in a theorem/lemma body outside the `ValidProg` closure and
    `CslibFrontier/Tactic/` when the file never invokes `valid_prog` or `prog_cost`, a goal-side
    (no `at` clause) `simp only`/`rw` bracket with >= 2 non-pure `memoryCost_*` lemmas (or >= 2
    `memoryCost_*` lemmas including a non-pure one immediately before `omega`) suggesting
    `prog_cost`, or >= 3 `ValidProg.*`/`validProg_*` combinator calls suggesting `valid_prog`.
27. `circuit-bound-bypass`: in a theorem/lemma with a `≤` signature not invoking `circuit_bound`
    (outside the `CircuitBound` + `Circuit/Simps` closures and `CslibFrontier/Tactic/`), a
    qualified `@[circuit_bound]` `{Circuit,Formula,Unbounded}.{depth,depthWith,size}_*_le` call
    paired at a distinct span in the same proof branch with another circuit bound lemma within 8
    lines or `max_le`/`Nat.add_le_add`/`Circuit.{depth,depthWith,size}_{wiring,oneGate}` within 6
    lines.
28. `fin-index-bypass`: `simp only [...]` or `rw [...]` with >= 2 `fin_index_simps` lemmas
    (including a core `Fin` cast/comparison lemma, excluding `-Fin.` erases and
    set/list/logic/modular/`Formula.realize_` lemmas), or bare `simp [Fin.val_*]` containing only
    `Fin.val_*` lemmas, immediately before `omega` in a theorem/lemma body not invoking `fin_index`
    in that declaration (outside the `FinIndex` closure and `CslibFrontier/Tactic/`).
29. `ennreal-to-nnreal-bypass`: `simp only [...]` or `rw [...]` with >= 3 distinct
    `ENNReal.toNNReal_*` push-through lemmas (or >= 2 including a side-condition-bearing
    push-through such as `toNNReal_add`, `toNNReal_sum`, `toNNReal_sub`, `coe_toNNReal`), or an
    `ENNReal` `≤`/`=` `toNNReal` bridge lemma paired within 8 lines in the same proof branch with
    a nontrivial `toNNReal` push-through or compound `ne_top` lemma, in a theorem/lemma body not
    invoking `ennreal_to_nnreal` outside the `ENNRealToNNReal` closure and `CslibFrontier/Tactic/`.
30. `total-degree-bypass`: in a `MvPolynomial` file, a theorem/lemma body (not invoking
    `total_degree` and excluding non-`MvPolynomial.` dotted receivers like `r.totalDegree_mul_le`
    and strict-`<` targets) with a combining `MvPolynomial.totalDegree_*` lemma paired within 10
    lines in the same proof branch (without crossing `have` or `calc` boundaries) with another
    distinct supported `totalDegree_*` lemma on a `≤` bound, outside the `TotalDegree` closure and
    `CslibFrontier/Tactic/`.
31. `uniform-relabel-bypass`: in a theorem/lemma body outside the `UniformRelabel` closure and
    `CslibFrontier/Tactic/`, independently checking: (a) when not invoking `relabel_uniform`, a
    goal-side manual `uniformOfFintype_{bind,map}_{bijective,equiv}` /
    `uniformOfFintype_bind_bind_equiv` call paired within 10 lines in the same proof branch
    (without crossing `have`, excluding non-bijective projection/surjection lemmas and `at <hyp>`
    rewrites) with compound `PMF.{bind_map,map_bind,map_comp,bind_bind}` / product-equiv /
    bijectivity / `congr 1; funext` plumbing (restricting standalone `exact ...` lines to
    relabel-specific product-equiv/bijectivity or immediate `congrArg _ (funext ...)` plumbing,
    gating out 1-line `exact uniformOfFintype_map_equiv e`), and (b) when not invoking
    `drop_uniform`, reverse `← PMF.bind_const` inside `conv`/`conv_{lhs,rhs}` or paired with
    `congr 1`/`funext`, or same-step `congr 1; funext` / `congrArg ... (funext ...)` /
    `.trans (PMF.bind_const ...)` plumbing.
32. `wram-framed-bypass`: in WordRAM theorem/lemma bodies (excluding `CslibFrontier/Tactic/`,
    `WordRAM/Signed/`, `PointerMachine`, `Program.ExecWithin`, and respective tactic closures):
    (a) >= 3 manual `FramedTriple.*` stepping calls (including >= 2 non-`pure` steps) when not
    invoking `framed_triple`/`framed_walk`/`framed_triple_step`, (b) >= 2 manual
    `WP.{seq,of_spec*,of_execWithin*,Exact.of_*}` / `{ExecWithin,Exec}.rename_post` calls
    (including >= 1 contract consumer) when not invoking `wram_call`, or (c) manual list induction
    (`| nil`, `| cons`) with `{ExecWithin,WP}.loop_iter` and `{ExecWithin,WP}.loop_exit` when not
    invoking `wram_fold` or `WP.loop_list`.
33. `framed-triple-unpack-bypass`: in non-`↔` `FramedTriple`-returning `theorem`/`lemma`
    declarations (outside `CslibFrontier/Tactic/` and the `FramedLoop` import closure, and not
    already flagged by rule 32 `wram-framed-bypass`), manual unpacking of `FramedTriple` hypotheses
    via `(Memory.)?framedTriple_iff(_realization)?` (`.mp`/`.1` or hypothesis-side `rw`/`simp`
    `at <hyp>`), optionally followed by `.mpr`/`.2` repacking, instead of composing via
    `FramedTriple.{call,seq,weaken,exists_eq}`, `.post`/`.modifies`/`.validHistory`, or
    `framed_triple`/`framed_walk`. One-way raw-spec-to-`FramedTriple` lifting bridges (`.mpr` or
    goal-only `rw`) and non-`FramedTriple`-returning consumers are excluded.

Advisory only: always exits 0. With `--github`, writes the Markdown summary to
`$GITHUB_STEP_SUMMARY` and emits up to `--limit` `::notice` (and incomplete-coverage `::warning`)
annotations.
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from functools import lru_cache
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from proof_lengths import (  # noqa: E402
    DECL,
    MODIFIERS,
    command_starts,
    escape_github,
    masks,
    signature_end,
)

TITLE = "Tactic adoption and hygiene notice"
DEFAULT_LIMIT = 20

# --- Regexes ------------------------------------------------------------------------------------

_HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")
_CSLIB_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(CslibFrontier\.[A-Za-z0-9_.]+)",
    re.M,
)

_POLYTIME_ARITH_BASE = (
    r"unary_(?:add|mul|sub|pow|eval|succ|pred|div|mod|max|min|sum|beq|lt|le|to_binary|"
    r"lt_two_pow|nthRoot|unpair)|"
    r"binary_(?:add|mul|sub|lt|le|eq|div|mod|pow|two_pow|sum|prod|pred|succ|max|min|"
    r"shift[A-Za-z]*|and|or|xor|to_unary[A-Za-z_]*|sqrt|ceilSqrt|choose|clog_two_nat|"
    r"gcd|jacobiSym|lcm|min_unary|modInv|nthRoot|pair)|"
    r"bool_(?:and|or|not|xor)"
)
_POLYTIME_ARITH_COMBINATORS = rf"(?:{_POLYTIME_ARITH_BASE})'?"
_POLYTIME_CALL_RE = re.compile(
    rf"\bComputableInPolyTime\.(?:comp|prod|cons|fst'?|snd'?|{_POLYTIME_ARITH_COMBINATORS})"
    r"(?![A-Za-z0-9_'])"
)
_POLYTIME_DOT_PRIMED_RE = re.compile(
    rf"\.(?:fst'|snd'|(?:{_POLYTIME_ARITH_BASE})')(?![A-Za-z0-9_'])"
)
_OPEN_CMD_RE = re.compile(r"^[ \t]*open(?![A-Za-z0-9_'])")
_OPEN_CLAUSE_START_RE = re.compile(
    r"(?:^[ \t]*(?:·[ \t]*)?|(?<![A-Za-z0-9_'.])by[ \t]+)(open)(?![A-Za-z0-9_'])",
    re.M,
)
_OPEN_SCOPED_RE = re.compile(r"^(?:·\s*)?open\s+scoped(?![A-Za-z0-9_'])")
_OPEN_POLYTIME_NAME_RE = re.compile(r"(?<![A-Za-z0-9_'])ComputableInPolyTime(?![A-Za-z0-9_'.])")
_OPEN_HIDING_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:hiding|renaming)(?![A-Za-z0-9_'])")
_OPEN_HEADER_STOP_RE = re.compile(
    r":=|;|(?<![A-Za-z0-9_'])(?:open|theorem|lemma|def|abbrev|instance|structure|class|"
    r"inductive|example|where|by|have|let|set|exact|refine|apply)(?![A-Za-z0-9_'])"
)
_POLYTIME_OPEN_IN_RE = re.compile(r"(?<![A-Za-z0-9_'])in(?![A-Za-z0-9_'])")
_ATTR_CMD_RE = re.compile(r"^\s*(?:(?:local|scoped)\s+)?attribute(?![A-Za-z0-9_'])")
_NON_POLYTIME_COMP_RE = re.compile(
    r"\bComputableIn(?:LogSpace|Space|PolySpace|TimeAndSpace|Time|Degree|O)\b"
)
_POLYTIME_UNQUAL_UNAMBIG_RE = re.compile(
    rf"(?<![A-Za-z0-9_.'])(?:fst'|snd'|{_POLYTIME_ARITH_COMBINATORS})"
    r"(?![A-Za-z0-9_']|\s*(?::|=>))"
    r"|\.(?:fst'|snd')(?![A-Za-z0-9_'])"
)
_POLYTIME_DOT_CP_RE = re.compile(r"\.(comp|prod|cons)(?![A-Za-z0-9_'])")
_POLYTIME_POLY_LINE_RE = re.compile(r":\s*Polynomial\b|\bPolynomial\.(?:X|C)\b")
_PROD_FUN_RE = re.compile(r"(?:\(\s*)?fun(?![A-Za-z0-9_'])")
_POLYTIME_ANON_FS_RE = re.compile(r"(?<![A-Za-z0-9_'\)\]}⟩>])\.(?:fst|snd)(?![A-Za-z0-9_'])")
_POLYTIME_BARE_FS_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:fst|snd)(?![A-Za-z0-9_']|\s*(?::|=>|\)|,|\}|\]|⟩))"
)
_NON_POLYTIME_LOWER_RECEIVERS = frozenset({
    "injective", "surjective", "bijective", "encode",
})
_POLYTIME_NEXTLINE_TACTIC_STOPWORDS = frozenset({
    "have", "haveI", "let", "letI", "set", "exact", "exacts", "refine", "rw", "erw",
    "simp", "simpa", "dsimp", "obtain", "unfold", "show", "apply", "eapply", "cases",
    "rcases", "intro", "rintro", "by_cases", "by_contra", "calc", "suffices", "induction",
    "constructor", "rfl", "trivial", "omega", "linarith", "nlinarith", "lia", "ring",
    "norm_num", "positivity", "fun_prop", "decide", "end", "theorem", "lemma", "def",
    "abbrev", "private", "protected", "public", "noncomputable",
})
_POLYTIME_CMD_CTX_RE = re.compile(
    r"\b(?:ComputableInPolyTime|IsPPT(?:On)?|PolyTime|PolyTimeReducible|encoding_length|"
    r"encProd|encUnary|encNat|encBits|encBool|encList|encSilentOption|encOption|encSum|encFin)\b"
)
_POLYTIME_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?"
    r"CslibFrontier\.Tactic\.(?:PolyTime|PPT|RealizePPT)\b",
    re.M,
)
def _tactic_call_prefix(*, allow_bracket: bool = True) -> str:
    bracket = r"|\[[ \t]*" if allow_bracket else ""
    return (
        r"(?:(?:^[ \t]*(?:·[ \t]*)*"
        r"|^[ \t]*(?:·[ \t]*)*(?:\||case\b|next\b)[^\n]*=>[ \t]*"
        rf"|(?<![A-Za-z0-9_'.])by[ \t]+|;[ \t]*|<;>[ \t]*|\{{[ \t]*{bracket}"
        r"|(?<![A-Za-z0-9_'.])first[ \t]*(?:\n[ \t]*)*\|"
        r"(?:(?:(?!\bfirst\b)[^\n|])*(?:\n[ \t]*)*\|)*[ \t]*))"
        r"(?:(?:try|all_goals|any_goals|repeat|focus)[ \t]+)*"
    )


_TACTIC_CALL_PREFIX = _tactic_call_prefix(allow_bracket=True)
_EXPLICIT_TACTIC_PREFIX = (
    r"(?:(?<![A-Za-z0-9_'.])by[ \t]+|;[ \t]*|<;>[ \t]*)"
    r"(?:(?:try|all_goals|any_goals|repeat|focus)[ \t]+)*"
)


def _tactic_call_re(names_pattern: str) -> re.Pattern[str]:
    return re.compile(
        rf"{_TACTIC_CALL_PREFIX}(?:{names_pattern})(?![A-Za-z0-9_']|[ \t]*(?::|=>))",
        re.M,
    )


def _strict_tactic_call_re(name: str, *, allow_bracket: bool = True) -> re.Pattern[str]:
    prefix = _TACTIC_CALL_PREFIX if allow_bracket else _tactic_call_prefix(allow_bracket=False)
    return re.compile(
        rf"(?:{prefix}(?:{name})(?=[ \t]*(?:$|;|<;>|\[|\)|\}}))"
        rf"|{_EXPLICIT_TACTIC_PREFIX}(?:{name})(?=[ \t]*(?:,|⟩)))",
        re.M,
    )


_POLYTIME_TACTIC_CALL_RE = _tactic_call_re(r"polytime|ppt|realize_ppt")

_EXACT_MOD_CAST_RE = re.compile(r"(?<![A-Za-z0-9_'])exact_mod_cast(?![A-Za-z0-9_'])")
_PUSH_CAST_RE = re.compile(r"(?<![A-Za-z0-9_'])push_cast(?![A-Za-z0-9_'])")
_PUSH_CAST_ARGS_RE = re.compile(r"(?<![A-Za-z0-9_'])push_cast\s*\[")
_PUSH_CAST_CLOSING_RE = re.compile(
    r";\s*(?:rfl|ring|ring_nf|exact|omega|norm_num|simp|field_simp|positivity|decide|trivial"
    r"|assumption|done)\b"
)
_PUSH_CAST_TO_LIN_RE = re.compile(
    r"^(?:\s+at\b[^;<]*)?\s*(?:;|<;>)\s*(?:constructor\s*<;>\s*)?$"
)
_STANDALONE_LINARITH_RE = re.compile(
    r"^\s*(?:constructor\s*<;>\s*)?n?linarith(?![A-Za-z0-9_'])"
)
_LINARITH_RE = re.compile(r"(?<![A-Za-z0-9_'])(n?linarith)(?![A-Za-z0-9_'])")
_LINARITH_BRACKET_OPEN_RE = re.compile(r"^\s*!?\s*(only\b\s*)?\[")
_FIELD_HINT_RE = re.compile(r"ℝ(?!≥)|ℚ|\b(?:Real|Rat|Field)\b")
_FIELD_VAR_RE = re.compile(r"\[\s*Field\s+([A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)\s*\]")
_COLON_IDENT_RE = re.compile(r":\s*([A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)(?![A-Za-z0-9_'])")
_EMC_SOLE_TACTIC_RE = re.compile(r":=\s*by\s+exact_mod_cast(?![A-Za-z0-9_'])")
_NONFIELD_CAST_RE = re.compile(r":\s*(?:ℤ|Int|ℕ|Nat|ℝ≥0∞?|ENNReal|NNReal)\b")
_NEQ_RE = re.compile(r"≠|!=|\bNe\b")
_CALC_LINE_RE = re.compile(r"^\s*(?:calc\b|_\s*[≤<≥>=])")
_FIELD_SIMP_RE = re.compile(r"(?<![A-Za-z0-9_'])field_simp(?![A-Za-z0-9_'])")
_HAVE_NAME_RE = re.compile(r"\bhaveI?\s+([A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)\s*:")
_HAVE_PARAM_RE = re.compile(r"^\s*(?:·\s*)?haveI?\s+[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*\s*[({\[⦃]")
_HAVE_LINE_RE = re.compile(r"^\s*(?:·\s*)?haveI?\b")
_HAVE_BY_OPEN_RE = re.compile(r"^\s*(?:·\s*)?haveI?\b[^\n]*:=\s*by\s*$")
_INLINE_BY_EMC_RE = re.compile(
    r"\(\s*(?:by|show\b[^\n]*?\bby)\b[^\n]*?\bexact_mod_cast\b"
)
_START_EMC_RE = re.compile(r"^\s*(?:·\s*)?exact_mod_cast\b")

_PMF_BIND_COMM_RE = re.compile(r"\bPMF\.bind_comm\b")
_PMF_CONGR_BIND_RE = re.compile(r"\bcongrArg\s*\(\s*PMF\.bind\b")
_PMF_SWAP_TACTIC_CALL_RE = _tactic_call_re(r"pmf_swap|pmf_hoist")
_PMF_CONGR1_RE = re.compile(r"\bcongr\s+1(?![A-Za-z0-9_'])")
_PMF_CONGR1_SAME_LINE_RE = re.compile(
    r"congr\s+1\s*(?:(?:;|<;>)\s*(?:funext|ext)(?![A-Za-z0-9_'])|with(?![A-Za-z0-9_']))"
)
_PMF_FUNEXT_LINE_RE = re.compile(r"^\s*(?:funext|ext)(?![A-Za-z0-9_'])")
_PMF_CONGR_ARG_FUNEXT_RE = re.compile(r"\bcongrArg\s+_\s*\(\s*funext(?![A-Za-z0-9_'])")
_SIMP_ONLY_RE = re.compile(r"(?<![A-Za-z0-9_'])simp\s+only\s*\[")
_PMF_BIND_BIND_RE = re.compile(r"\bPMF\.bind_bind\b")
_PMF_BIND_MAP_RE = re.compile(r"\bPMF\.bind_map\b")

_FINSET_CARD_CALL_RE = _tactic_call_re(r"finset_card")
_BAPA_CARD_RE = re.compile(
    r"\bFinset\.card_(?:union|inter|sdiff|compl|le_card|lt_card|filter_|insert|erase)[A-Za-z0-9_']*"
)
_BRANCH_BOUNDARY_RE = re.compile(r"^\s*(?:\||·)")
_CASE_NEXT_BRANCH_RE = re.compile(r"^\s*(?:case|next)(?![A-Za-z0-9_'])[^\n]*=>")
_CASE_NEXT_EOL_RE = re.compile(r"^\s*(?:case|next)(?![A-Za-z0-9_'])[^\n]*=>\s*$")
_OMEGA_RE = re.compile(r"(?<![A-Za-z0-9_'])omega(?![A-Za-z0-9_'])")
_CAST_SUB_OMEGA_RE = re.compile(r"Nat\.cast_sub\s*\(\s*by\s+omega\s*\)")
_CARD_IMAGE_INJ_RE = re.compile(r"\bFinset\.card_image_of_inj(?:ective|On)\b")

_INDUCTION_RE = re.compile(
    r"(?:(?<![A-Za-z0-9_'])induction|\.(?:induction)|(?<![A-Za-z0-9_'])EqvGen\.rec)"
    r"(?![A-Za-z0-9_'])"
)
_EQVGEN_REC_RE = re.compile(r"(?<![A-Za-z0-9_'])EqvGen\.rec(?![A-Za-z0-9_'])")
_EQVGEN_TERM_REFL_RE = re.compile(r"\bfun\b[^=\n]{0,40}=>\s*(?:rfl|Iff\.rfl|\.rfl|Eq\.refl\b)")
_EQVGEN_TERM_SYMM_RE = re.compile(
    r"\bfun\b[^=\n]{0,60}=>\s*[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*\.symm(?![A-Za-z0-9_'])"
)
_EQVGEN_TERM_TRANS_RE = re.compile(
    r"\bfun\b[^=\n]{0,80}=>\s*[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*\.trans[ \t]+"
    r"[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*(?![A-Za-z0-9_'])"
)
_WITH_RE = re.compile(r"(?<![A-Za-z0-9_'])with(?![A-Za-z0-9_'])")
_EQVGEN_REL_RE = re.compile(r"\|\s*rel(?![A-Za-z0-9_'])")
_EQVGEN_TRIV_REFL_RE = re.compile(
    r"\|\s*refl(?![A-Za-z0-9_'])[^\n]*=>\s*"
    r"(?:exact\s+)?(?:rfl|Iff\.rfl|\.rfl|Eq\.refl\b[^\n]*|Relation\.EqvGen\.refl\b[^\n]*)\s*$",
    re.M,
)
_EQVGEN_TRIV_SYMM_RE = re.compile(
    r"\|\s*symm(?![A-Za-z0-9_'])[^\n]*=>\s*(?:exact\s+)?[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*\.symm\s*$",
    re.M,
)
_EQVGEN_TRIV_TRANS_RE = re.compile(
    r"\|\s*trans(?![A-Za-z0-9_'])[^\n]*=>\s*"
    r"(?:exact\s+)?[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*\.trans\s+[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*\s*$",
    re.M,
)

_FUNCTION_EXTEND_HEAD_RE = re.compile(
    r"(?<![A-Za-z0-9_'])if\s+([A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)\s*:\s*∃\s*"
    r"([A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)(?![A-Za-z0-9_'])"
)
_FUNCTION_EXTEND_THEN_RE = re.compile(r"(?<![A-Za-z0-9_'])then(?![A-Za-z0-9_'])")
_FUNCTION_EXTEND_ELSE_RE = re.compile(r"(?<![A-Za-z0-9_'])else(?![A-Za-z0-9_'])")
_FUNCTION_EXTEND_BAD_BTYPE_RE = re.compile(r"[∈∉⊆≤<≥>∧∨∀∃→↔\n]")
_FUNCTION_EXTEND_BAD_COND_RE = re.compile(r"[∧∨∀∃→↔∈∉⊆\n]")
_FUNCTION_EXTEND_EQ_RE = re.compile(r"(?<![:!<>≤≥=])=(?![=>])")
_FUNCTION_EXTEND_SIMPLE_TARGET_RE = re.compile(
    r"^[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*(?:\.[A-Za-z0-9_']+)*$"
)
_FUNCTION_EXTEND_BAD_RHS = frozenset({
    "true", "false", "none", "nil", "zero", "one", "unit", "rfl",
})
_FUNCTION_EXTEND_COMPLEX_THEN_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:if|match)(?![A-Za-z0-9_'])")
_FUNCTION_EXTEND_COMPLEX_ELSE_RE = re.compile(
    r"^\s*(?:let|match|if|have)(?![A-Za-z0-9_'])"
)

_DEF_HEADER_RE = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)*(" + MODIFIERS + r")def\s+((?:(?!\.\{)\S)+)",
    re.M,
)
_BY_PREFIX_RE = re.compile(r"^\s*by(?![A-Za-z0-9_'])")
_BY_CLASSICAL_FIRST_RE = re.compile(r"^\s*classical(?![A-Za-z0-9_'])")

_IMPORT_ALL_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+all\s+([A-Za-z0-9_.]+)",
    re.M,
)
_IMPORT_ALL_MENTION_RE = re.compile(r"\bimport\s+all\b")
_IMPORT_ALL_DOWNSTREAM_RE = re.compile(
    r"`?import\s+all`?\s+by\b"
    r"|\b(?:imported|used|read|consumed|accessed)\s+by\b[^.!?;]*\b(?:via|through|with)\s+`?import\s+all`?\b",
    re.I,
)

_PUB_DECL_RE = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)*(" + MODIFIERS + r")"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|opaque)\s+((?:(?!\.\{)\S)+)",
    re.M,
)
_SCOPE_PUBLIC_RE = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)*(" + MODIFIERS + r")(namespace|section|mutual|end)\b(?:[ \t]+([^\s«]+))?",
    re.M,
)
_MODULE_HEADER_RE = re.compile(r"^[ \t]*module(?![A-Za-z0-9_'])", re.M)
_TOP_MONO_TYPE_BINDER_RE = re.compile(
    r"^[({⦃]\s*[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*(?:\s+[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)*"
    r"\s*:\s*Type(?![A-Za-z0-9_'.*])\s*[)}⦄]$"
)
_MONO_TYPE_CTOR_BINDER_RE = re.compile(
    r"^[({⦃][^)}⦄]*:\s*Type(?![A-Za-z0-9_'.*])\s*(?:→|->)\s*Type"
)
_MONO_TYPE_REASON_RE = re.compile(r"--\s*mono-type:\s*\S")
_VAR_CMD_RE = re.compile(r"^[ \t]*variable(?![A-Za-z0-9_'])")
_MONO_TYPE_PINNED_ANY_RE = re.compile(
    r"\b(?:ClockedComp|HadamardClass|PPExpr|DimCalculus|Covering|CoveredBy)\b"
)
_MONO_TYPE_PINNED_PARTY_RE = re.compile(
    r"\b(?:PartyTensor|UpperFunctional|SpectralPoint|AdditiveSpectralPoint|"
    r"PricedSpace|SpectralSpace|IsPrice|prices|priceCone|twoSite)\b"
)
_MONO_TYPE_PARTY_OPS_RE = re.compile(r"\b(?:push|unit|prod|wire|toPricedSpace|CoveredBy)\b")
_MONO_TYPE_UNARY_SCALAR_TCS = frozenset({
    "CommSemiring",
    "Field",
    "Semiring",
    "Ring",
    "CommRing",
    "AddCommGroup",
})
_MONO_TYPE_DEP_ARROW_RE = re.compile(r"(?:→|->)\s*Type(?![A-Za-z0-9_'.*])")
_MONO_TYPE_FILE_CTOR_RE = re.compile(r":\s*Type(?![A-Za-z0-9_'.*])\s*(?:→|->)\s*Type")
_MONO_TYPE_VAR_SEC_PIN_RE = re.compile(r"\b(?:ClockedComp|OracleComp\.interpret)\b")
_IDENT_RE = re.compile(r"[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*")

_OPEN_BRACKETS = "([{⟨⦃"
_CLOSE_BRACKETS = ")]}⟩⦄"

_LONG_INLINE_DEF_BY_MIN_LINES = 30
_LONG_INLINE_DEF_BY_MIN_BLOCK_LINES = 4
_EXT_MODIFIERS = (
    r"(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|"
    r"scoped(?:\s*\[[^\]]*\])?|local|meta)\s+)*"
)
_PREFIX_HEAD_RE = re.compile(
    r"(?:open|set_option|unset_option|sudo\s+set_option|include|omit|variable|"
    r"attribute|unseal|seal|#[A-Za-z_]\w*)\b"
)
_PREFIX_SCAN_RE = re.compile(
    r"(?P<open>[(\[{⟨⦃])|(?P<close>[)\]}⟩⦄])"
    r"|(?<![\w'.!?])(?P<in>in)(?![\w'!?])"
    r"|(?<![\w'.!?])(?P<stop>theorem|lemma|def|abbrev|structure|class|inductive|coinductive|"
    r"instance|opaque|axiom|example|namespace|section|end|mutual)(?![\w'!?])"
)
_DEF_OR_INST_HEADER_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(" + _EXT_MODIFIERS + r")(def|abbrev|instance)(?![A-Za-z0-9_'])"
    r"(?:[ \t]+(?![:(\[{⟨⦃])((?:(?!\.\{)\S)+))?"
)
_BY_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_'.«`])by(?![A-Za-z0-9_'»])")
_RECURSIVE_TERM_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:termination_by|decreasing_by)(?![A-Za-z0-9_'])"
)

_THM_HEADER_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(" + _EXT_MODIFIERS + r")(theorem|lemma)\s+((?:(?!\.\{)\S)+)"
)
_JUNK_BOUNDARY_EXEMPT_WORDS = frozenset({"zero", "empty", "bot", "nil"})
_CAMEL_BOUNDARY_RE = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")
_LOG_STMT_RE = re.compile(r"(?<![A-Za-z0-9_.'])(?:Real\.)?logb?(?![A-Za-z0-9_'])")
_LOG_ZERO_RE = re.compile(r"(?<![A-Za-z0-9_.'])(?:Real\.)?logb?_zero(?![A-Za-z0-9_'])")
_DIV_ZERO_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:(?:Real|Rat|NNReal|Nat|Int|GroupWithZero|DivisionRing|Field)\.)?"
    r"div_zero(?![A-Za-z0-9_'])"
)
_LOCAL_AT_RW_START_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:e?rw|simp(?:_rw)?(?:\s+only)?)\s*(?:\([^()\n]*\)\s*)*\["
)
_LOCAL_AT_CLAUSE_RE = re.compile(r"\s+at[ \t]+([^\n;<)\]}⟩]+)")
_JUNK_CONTRA_DIRECT_RE = re.compile(
    r"\b(?:contradiction|absurd|lt_irrefl|False\.elim|exfalso)(?![A-Za-z0-9_'])"
)
_JUNK_CONTRA_ARITH_RE = re.compile(r"^(?:·\s*)?(?:omega|n?linarith)(?![A-Za-z0-9_'])")
_JUNK_CONTRA_TACTIC_OPENER_RE = re.compile(
    r"^\s*(?:·\s*)?(?:by_contra|exfalso)(?![A-Za-z0-9_'])"
)
_JUNK_CONTRA_HEADER_OPENER_RE = re.compile(
    r"(?:\b(?:pos_of_ne_zero|ne_zero)(?![A-Za-z0-9_'])|≠\s*0(?![A-Za-z0-9_'])|¬)"
)
_JUNK_CONTRA_INLINE_TACTIC_RE = re.compile(
    r"(?<![A-Za-z0-9_.'])(?:by_contra|exfalso)(?![A-Za-z0-9_'])"
)
_JUNK_SEMI_START_RE = re.compile(r"[ \t]*(?:<;>|;)[ \t]*")
_POLYTIME_FUN_OPEN_RE = re.compile(r"\bComputableInPolyTime\s*\(\s*fun(?![A-Za-z0-9_'])")
_SLASH_OP_RE = re.compile(r"(?<![/\\])/(?![/\\])")
_NONZERO_LIT_DENOM_RE = re.compile(
    r"^\s*(?:"
    r"(?:0*[1-9]\d*(?:\.\d+)?|0+\.\d*[1-9]\d*)(?![A-Za-z0-9_'.]|\s*\^)"
    r"|\(\s*(?:0*[1-9]\d*(?:\.\d+)?|0+\.\d*[1-9]\d*)\s*(?::[^()\n]+)?\)(?!\s*\^)"
    r")"
)

# Strictly pure-proof `Mathlib.Tactic.*` modules whose public import is never needed by ordinary
# library interfaces (verified free of public attributes/types required in declaration signatures).
_MATHLIB_PURE_PROOF_TACTICS: tuple[str, ...] = (
    "Abel",
    "ByContra",
    "Contrapose",
    "DeriveFintype",
    "FieldSimp",
    "FinCases",
    "Group",
    "IntervalCases",
    "Linarith",
    "LinearCombination",
    "Module",
    "NormNum",
    "Omega",
    "Peel",
    "Positivity",
    "Push",
    "Ring",
    "SplitIfs",
    "Tauto",
    "WLOG",
)
# Strictly pure-proof `CslibFrontier.Tactic.*` modules whose public import is never needed by
# ordinary (non-tactic-defining) library interfaces. Excludes all `.Init` attribute/simp-set
# modules, attribute-defining `PositivityLemma`, and internal meta helper libraries (`BindChain`,
# `CertificatePreparation`, `FailureNote`, `KernelExplain`, `WramOmega.Prove`).
_CSLIB_PURE_PROOF_TACTICS: tuple[str, ...] = (
    "CircuitBound",
    "CommuteLeft",
    "DecideParse",
    "DecideStepBand",
    "Degree",
    "ENNRealToNNReal",
    "ENNRealToReal",
    "EncLen",
    "FOOperator",
    "FinIndex",
    "FinsetCard",
    "FirstOrder",
    "FirstOrder.Simp",
    "Fits",
    "GameHop",
    "LRATTauto",
    "LinarithCast",
    "LogSpace",
    "NatDegree",
    "NatLog",
    "Negligible",
    "OptionMatch",
    "PMFSwap",
    "PPT",
    "PolyTime",
    "RealLog",
    "Realize",
    "RealizePPT",
    "RealizeRand",
    "Space",
    "StrideOmega",
    "SumBound",
    "SumMatch",
    "SumRing",
    "SuppCases",
    "Synthesis",
    "TotalDegree",
    "UniformRelabel",
    "UpdateSimp",
    "ValidProg",
    "WramOmega",
)
# Companion `.Init` modules for allowlisted `CslibFrontier.Tactic.*` modules that expose
# attributes, simp sets, or Aesop rule sets through a separate lightweight `.Init` module.
_CSLIB_TACTIC_INIT_COMPANION: dict[str, str] = {
    "CslibFrontier.Tactic.CircuitBound": "CslibFrontier.Tactic.CircuitBound.Init",
    "CslibFrontier.Tactic.ENNRealToReal": "CslibFrontier.Tactic.ENNRealToReal.Init",
    "CslibFrontier.Tactic.FOOperator": "CslibFrontier.Tactic.FOOperator.Init",
    "CslibFrontier.Tactic.FinIndex": "CslibFrontier.Tactic.FinIndex.Init",
    "CslibFrontier.Tactic.FirstOrder": "CslibFrontier.Tactic.FirstOrder.Init",
    "CslibFrontier.Tactic.FirstOrder.Simp": "CslibFrontier.Tactic.FirstOrder.Init",
    "CslibFrontier.Tactic.Fits": "CslibFrontier.Tactic.WramOmega.Init",
    "CslibFrontier.Tactic.LogSpace": "CslibFrontier.Tactic.LogSpace.Init",
    "CslibFrontier.Tactic.PPT": "CslibFrontier.Tactic.PPT.Init",
    "CslibFrontier.Tactic.PolyTime": "CslibFrontier.Tactic.PolyTime.Init",
    "CslibFrontier.Tactic.StrideOmega": "CslibFrontier.Tactic.WramOmega.Init",
    "CslibFrontier.Tactic.SuppCases": "CslibFrontier.Tactic.SuppCases.Init",
    "CslibFrontier.Tactic.ValidProg": "CslibFrontier.Tactic.ValidProg.Init",
    "CslibFrontier.Tactic.WramOmega": "CslibFrontier.Tactic.WramOmega.Init",
}
_MATHLIB_PURE_TACTIC_ALTS = "|".join(
    re.escape(name) for name in sorted(_MATHLIB_PURE_PROOF_TACTICS, key=len, reverse=True)
)
_CSLIB_PURE_TACTIC_ALTS = "|".join(
    re.escape(name) for name in sorted(_CSLIB_PURE_PROOF_TACTICS, key=len, reverse=True)
)
_PUBLIC_TACTIC_IMPORT_RE = re.compile(
    r"^[ \t]*public\s+import\s+"
    rf"(Mathlib\.Tactic\.(?:{_MATHLIB_PURE_TACTIC_ALTS})"
    rf"|CslibFrontier\.Tactic\.(?:{_CSLIB_PURE_TACTIC_ALTS}))"
    r"(?![A-Za-z0-9_.])",
    re.M,
)
_PUBLIC_TACTIC_DEF_RE = re.compile(
    r"^[ \t]*(?:(?:public|scoped)\s+)*(?:(?:syntax|macro|elab)\b[^\n]*:\s*tactic\b"
    r"|elab_rules\s*:\s*tactic\b|d?simproc\b)",
    re.M,
)
_SHAKE_KEEP_ALL_RE = re.compile(r"--\s*shake:\s*keep-all\b")
_SHAKE_KEEP_LINE_RE = re.compile(r"--\s*shake:\s*keep(?![-\w])")

_POLYTIME_EXEMPT_PREFIXES = (
    "CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/",
    "CslibFrontier/Tactic/",
)
_POLYTIME_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/PolyTime.lean",
    "CslibFrontier/Tactic/RealizePPT.lean",
)
_PMF_SWAP_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/PMFSwap.lean",
)
_PMF_NORM_CLOSURE_ROOTS = (
    "CslibFrontier/Languages/Probabilistic/Norm.lean",
)
_FINSET_CARD_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/FinsetCard.lean",
)
_CAST_LINARITH_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/LinarithCast.lean",
)
_UPDATE_SIMP_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/UpdateSimp.lean",
)
_ENC_LEN_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/EncLen.lean",
)
_SUPP_CASES_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/SuppCases.lean",
)
_WRAM_OMEGA_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/WramOmega.lean",
)
_FITS_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/Fits.lean",
)
_REALIZE_PPT_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/RealizePPT.lean",
)
_NEGLIGIBLE_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/Negligible.lean",
)
_ENNREAL_TO_REAL_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/ENNRealToReal.lean",
)
_GAME_HOP_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/GameHop.lean",
)
_LOGSPACE_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/LogSpace.lean",
)
_SPACE_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/Space.lean",
)
_STRIDE_OMEGA_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/StrideOmega.lean",
)
_GROWTH_POLY_CLOSURE_ROOTS = (
    "CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean",
)
_VALID_PROG_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/ValidProg.lean",
)
_CIRCUIT_BOUND_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/CircuitBound.lean",
    "CslibFrontier/Computability/Circuit/Simps.lean",
)
_FIN_INDEX_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/FinIndex.lean",
)
_ENNREAL_TO_NNREAL_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/ENNRealToNNReal.lean",
)
_TOTAL_DEGREE_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/TotalDegree.lean",
)
_UNIFORM_RELABEL_CLOSURE_ROOTS = (
    "CslibFrontier/Tactic/UniformRelabel.lean",
)
_WRAM_FRAMED_TRIPLE_CLOSURE_ROOTS = (
    "CslibFrontier/Computability/WordRAM/Realization/FramedLoop.lean",
)
_WRAM_CALL_CLOSURE_ROOTS = (
    "CslibFrontier/Computability/WordRAM/SymbolicExec/Call.lean",
    "CslibFrontier/Computability/WordRAM/SymbolicExec/Havoc.lean",
)
_WRAM_FOLD_CLOSURE_ROOTS = (
    "CslibFrontier/Computability/WordRAM/SymbolicExec/ListLoop.lean",
)
_LOGSPACE_EXEMPT_PREFIXES = (
    "CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/LogSpace/",
    "CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/InSpace/",
    "CslibFrontier/Tactic/",
)
_SPACE_EXEMPT_PREFIXES = (
    "CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/InSpace/",
    "CslibFrontier/Tactic/",
)
_GROWTH_POLY_EXEMPT_PREFIXES = (
    "CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/",
    "CslibFrontier/Tactic/",
)

# Rule 13: update-simp-bypass
_UPD_BRACKET_START_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:e?rw|simp(?:\s+only)?)\s*\[")
_UPD_LEMMA_RE = re.compile(r"\bFunction\.update_(?:of_ne|noteq|self)(?![A-Za-z0-9_'])")
_UPD_NE_TOK_RE = re.compile(r"\bFunction\.update_(?:of_ne|noteq)(?![A-Za-z0-9_'])")
_UPD_NE_OPEN_RE = re.compile(r"\bFunction\.update_(?:of_ne|noteq)\s*\(")
_UPD_OMEGA_HEAD_RE = re.compile(
    r"\s*(?:by(?![A-Za-z0-9_'])|Nat\.ne_of_(?:lt|gt)\s*\(\s*by(?![A-Za-z0-9_']))"
)
_UPD_TACTIC_HEAD_RE = re.compile(
    r"\s*(?:"
    r"by(?![A-Za-z0-9_'])"
    r"|show(?![A-Za-z0-9_'])"
    r"|fun(?![A-Za-z0-9_'])"
    r"|Nat\.ne_of_(?:lt|gt)[ \t]*\([ \t]*by(?![A-Za-z0-9_'])"
    r")"
)
_ANY_OMEGA_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:(?:wram_|stride_)?omega|decide)(?![A-Za-z0-9_'])"
)
_UPD_TACTIC_BODY_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:(?:wram_|stride_)?omega|decide|contradiction)(?![A-Za-z0-9_'])"
)
_UPD_SIMPLE_HYP_ARG_RE = re.compile(
    r"[ \t]+([A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*(?:\.(?:[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*|\d+))*)"
    r"(?=\s*(?:[,\]\);⟩}]|$))"
)
_UPD_PAREN_AFTER_OK_RE = re.compile(
    r"(?:\.(?!injective(?![A-Za-z0-9_']))(?:[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*|\d+))*"
    r"\s*(?:[,\]\);⟩}]|$)"
)
_UPD_SIMPLE_CALL_ARG_RE = re.compile(
    r"[ \t]*(?!(?:by|show|fun|if|match|let)(?![A-Za-z0-9_']))"
    r"[A-Za-z_α-ωΑ-Ω][\w'.α-ωΑ-Ω]*"
    r"(?:[ \t]+(?:[A-Za-z0-9_α-ωΑ-Ω'.]+|\([^()]{1,60}\))){1,3}[ \t]*"
)
_UPD_EXCL_ARG_RE = re.compile(r"▸|\.injective(?![A-Za-z0-9_'])")
_UPD_FUN_WORD_RE = re.compile(r"(?<![A-Za-z0-9_'])fun(?![A-Za-z0-9_'])")
_UPD_HYP_SKIP_TOKS = frozenset({"fun", "show", "by", "if", "match", "let"})
_UPD_STEP_LINE_START_RE = re.compile(r"[ \t]*(?:·[ \t]*)?(?:e?rw|simp(?:\s+only)?)\s*\[")
_UPD_STEP_LINE_TAIL_RE = re.compile(r"(?:[ \t]+at(?![A-Za-z0-9_'])[^;<\[\]()\n]*|[ \t]*)")
_UPD_AT_TAIL_RE = re.compile(r"[ \t]+at[ \t]+([^\n;]+)")
_UPD_RW_LINE_RE = re.compile(r"^\s*(?:·\s*)?rw\s*\[")
_UPD_SAME_LINE_SEMI_RE = re.compile(
    r"(?:[ \t]+at(?![A-Za-z0-9_'])[^;<,\[\]()\}⟩\n]*|[ \t]*);[ \t]*$"
)
_UPD_REPEAT_RE = re.compile(
    r"\brepeat\b[^\n]*\bFunction\.update_(?:of_ne|noteq)(?![A-Za-z0-9_'])"
)
_UPD_SPLIT_IFS_RE = re.compile(
    r"\bsplit_ifs\b[^\n]*<;>[^\n]*\bFunction\.update_(?:of_ne|noteq)(?![A-Za-z0-9_'])"
)
_UPD_APPLY_SIMP_DISCH_RE = re.compile(
    r"(?<![A-Za-z0-9_'])simp[ \t]*\([ \t]*disch[ \t]*:=[ \t]*"
    r"(?:(?:wram_|stride_)?omega|decide)[ \t]*\)[ \t]*(?:only[ \t]*)?\["
)
_UPD_APPLY_TOK_RE = re.compile(r"\bFunction\.update_apply(?![A-Za-z0-9_'])")
_UPD_APPLY_SPLIT_LINE_RE = re.compile(r"^[ \t]*(?:·[ \t]*)?split_ifs(?![A-Za-z0-9_'])")
_UPD_APPLY_IF_NEG_RE = re.compile(r"(?<![A-Za-z0-9_'])if_neg(?![A-Za-z0-9_'])")
_UPD_APPLY_COND_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:split_ifs|if_neg)(?![A-Za-z0-9_'])")
_UPD_APPLY_FUNEXT_RE = re.compile(r"(?<![A-Za-z0-9_'])funext(?![A-Za-z0-9_'])")

# Rule 14: enc-len-bypass
_SIMP_ONLY_OR_RW_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:simp\s+only|rw)\s*\[")
_SIMP_OR_RW_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:simp(?:\s+only)?|rw)\s*\[")
_ENC_LEN_PREGATE_TOKS = (
    "length_encProd",
    "length_delimit",
    "length_encSum",
    "encList_",
    "encSum_",
    "encSilentOption_",
    "encOption_",
    "encUnary_apply",
    "encBits_apply",
    "encBool_apply",
)
_ENC_LEN_STRUCT_RE = re.compile(
    r"\b(?:length_encProd|length_delimit|length_encSum|encList_cons|encList_nil|"
    r"encSum_inl|encSum_inr|encSilentOption_some|encSilentOption_none|"
    r"encOption_some|encOption_none)(?![A-Za-z0-9_'])"
)
_ENC_LEN_LEAF_RE = re.compile(r"\b(?:encUnary_apply|encBits_apply|encBool_apply)(?![A-Za-z0-9_'])")
_ENC_LEN_LIST_LEN_RE = re.compile(
    r"\bList\.length_(?:replicate|nil|cons|append)(?![A-Za-z0-9_'])"
)
_SAME_LINE_OMEGA_AT_RE = re.compile(
    r"(?:[ \t]+at(?![A-Za-z0-9_'])[^;<\[\]()\n]*|[ \t]*)(?:;|<;>)[ \t]*(?:·[ \t]*)?omega(?![A-Za-z0-9_'])"
)
_SAME_LINE_ARITH_AT_RE = re.compile(
    r"(?:[ \t]+at(?![A-Za-z0-9_'])[^;<\[\]()\n]*|[ \t]*)(?:;|<;>)[ \t]*(?:·[ \t]*)?"
    r"(omega|lia|linarith)(?![A-Za-z0-9_'])"
)
_SAME_LINE_OMEGA_RE = re.compile(r"[ \t]*(?:;|<;>)[ \t]*(?:·[ \t]*)?omega(?![A-Za-z0-9_'])")
_END_OF_SIMP_LINE_AT_RE = re.compile(r"(?:[ \t]+at(?![A-Za-z0-9_'])[^;<\[\]()\n]*|[ \t]*)$")
_WHITESPACE_ONLY_RE = re.compile(r"[ \t]*$")
_STANDALONE_OMEGA_RE = re.compile(r"^\s*omega(?![A-Za-z0-9_'])\s*$")
_STANDALONE_ARITH_RE = re.compile(r"^\s*(omega|lia|linarith)(?![A-Za-z0-9_'])\s*$")
_TACTIC_STEP_LINE_PREFIX_RE = re.compile(r"^[ \t]*(?:·[ \t]*)*$")

# Rule 15: supp-cases-bypass
_SUPP_LEMMA_RE = re.compile(
    r"\b(?:(?:PMF|Probability\.PMF)\.mem_support_(?:bind|map|pure|ite|dite|uniformOfFintype)_iff|"
    r"(?:OracleComp\.)?mem_supportWith_(?:bind|freeMBind|map|freeMMap|ite)_iff|"
    r"OracleComp\.supportWith_(?:pure|query)|"
    r"ProbComp\.mem_support_unifFin|"
    r"Probability\.PMF\.mem_support_uniformOfFintype)(?![A-Za-z0-9_'])"
)
_SUPP_IFF_NAME = (
    r"(?:(?:PMF|Probability\.PMF)\.mem_support_(?:bind|map|pure|ite|dite)_iff|"
    r"(?:OracleComp\.)?mem_supportWith_(?:bind|freeMBind|map|freeMMap|ite)_iff)"
)
_SUPP_MP_DIRECT_RE = re.compile(rf"\b{_SUPP_IFF_NAME}\.(?:mp|1)(?![A-Za-z0-9_'])")
_SUPP_MP_PAREN_OPEN_RE = re.compile(rf"\(\s*{_SUPP_IFF_NAME}(?=\s|\))")
_SUPP_MP_DOT_SUFFIX_RE = re.compile(r"\.(?:mp|1)(?![A-Za-z0-9_'])")
_AT_HYPS_RE = re.compile(
    r"[ \t]+at[ \t]+([A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*(?:[ \t]+[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)*)"
    r"(?:[ \t]*$|[ \t]*(?:;|<;>|\)|,|\]|⟩))"
)
_SUPP_MP_BOUNDARY_RE = re.compile(
    r"^\s*(?:·\s*)?(?:intro|rintro|refine'?|apply|exact)(?![A-Za-z0-9_'])"
    r"|(?<![A-Za-z0-9_'])by\s*$"
)

# Rule 16: wram-omega-bypass
_WRAM_ARITH_ATTR_DECL_RE = re.compile(
    r"@\[[^\]]*(?<![A-Za-z0-9_-])wram_arith(?![A-Za-z0-9_'])[^\]]*\](?:\s*@\[[^\]]*\])*\s+"
    r"(?:(?:public|private|protected|noncomputable|local|scoped)\s+)*"
    r"(?:abbrev|def)\s+([A-Za-z_α-ωΑ-Ω][\w'.α-ωΑ-Ω]*)"
)
_WRAM_ARITH_ATTR_CMD_RE = re.compile(
    r"^[ \t]*(?:local\s+)?attribute\s+\[[^\]]*(?<![A-Za-z0-9_-])wram_arith(?![A-Za-z0-9_'])"
    r"[^\]]*\]([^\n]+)",
    re.M,
)
_WRAM_UNFOLD_CMD_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:(unfold)\s+([^\n;<\]\)\}]+)|(dsimp\s+only|simp\s+only)\s*\[)"
)
_WRAM_FITS_TOK_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])(?:(?:Cslib\.)?(?:WordRAM\.)?Fits)(?![A-Za-z0-9_'])"
)
_WRAM_TRY_PREFIX_RE = re.compile(r"(?<![A-Za-z0-9_'])try\s+$")
_WRAM_IDENT_RE = re.compile(r"[A-Za-z_α-ωΑ-Ω][\w'.α-ωΑ-Ω]*")
_WRAM_AT_RE = re.compile(r"(?<![A-Za-z0-9_'])at(?![A-Za-z0-9_'])")
_WRAM_NON_LOCAL_STOP_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:with|using|only)(?![A-Za-z0-9_'])")
_WRAM_WORD_FILE_RE = re.compile(r"\bWordRAM\b")
_LOCAL_LET_SET_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])(?:"
    r"letI?\s+(?!rec(?![A-Za-z0-9_']))([A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)(?=[ \t]*(?::=|:(?!=)|[({\[⦃]))"
    r"|set\s+([A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)(?=[ \t]*(?::=|:(?!=)))"
    r")"
)
_LOCAL_INTRO_RE = re.compile(
    r"(?:^[ \t]*(?:·[ \t]*)*|;[ \t]*|<;>[ \t]*|(?<![A-Za-z0-9_'.])by[ \t]+)"
    r"r?intros?[ \t]+([^\n;]+)",
    re.M,
)
_INTRO_SKIP_TOKENS = frozenset({"rfl", "at", "using", "with", "fun", "match", "if", "then", "else"})
_WRAM_STDLIB_PREFIXES = (
    "Nat.", "Int.", "List.", "Prod.", "Fin.", "Option.", "Sum.", "Bool.", "Set.",
    "Function.", "Eq.", "Subtype.", "Vector.", "Array.", "BitVec.", "Finset.",
    "ite_", "dite_", "reduce", "id_eq",
)

# Rule 17: realize-ppt-bypass
_REALIZE_PPT_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?CslibFrontier\.Tactic\.RealizePPT\b",
    re.M,
)
_REALIZE_PPT_TACTIC_CALL_RE = _tactic_call_re(r"realize_ppt")
_PPT_QUAL_RE = re.compile(
    r"\b(?:IsPPTOn|IsOraclePPTOn)\.(?:bind_with|map_with|preprocess|query_take|query_take_with|"
    r"cond|ite|optionElim|sumElim|sumElimSnd|isOraclePPTOn)(?![A-Za-z0-9_'])"
    r"|\bComputableInPolyTime\.(?:isPPTOn|isOraclePPTOn)(?![A-Za-z0-9_'])"
)
_PPT_DOT_RE = re.compile(
    r"\.(?:bind_with|map_with|preprocess|query_take|query_take_with)(?![A-Za-z0-9_'])"
)
_PPT_CTX_RE = re.compile(r"\b(?:IsPPT(?:On)?|IsOraclePPT(?:On)?)\b")
_PPT_TIDY_RE = re.compile(r"\bIsTidyOraclePPT(?:On)?\b")
_PPT_COMPUTES_TIME_RE = re.compile(r"\bComputes(?:Oracle)?InTime(?:On)?\b")
_PPT_NON_PPT_PREFIXES = frozenset({
    "ComputesInTime",
    "ComputesInTimeOn",
    "ComputesOracleInTime",
    "ComputesOracleInTimeOn",
    "CountingFunction",
})
_PPT_EXCL_WRAPPER_RE = re.compile(
    r"\b(?:iterateWith_of_bounded_growth|mapM_with_of_bounded_output)(?![A-Za-z0-9_'])"
)

# Rule 18: negligible-bypass
_NEG_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?CslibFrontier\.Tactic\.Negligible\b",
    re.M,
)
_NEG_TACTIC_CALL_RE = _tactic_call_re(r"negligible")
_NEG_BOUND_RE = re.compile(
    r"\b(?:negligible_of_(?:eventually_)?(?:coe_)?le"
    r"|Negligible\.of_(?:eventually_)?le)(?![A-Za-z0-9_'])"
)
_NEG_COMB_RE = re.compile(
    r"(?:\bNegligible\.(?:add|add_fun|mul|const_mul|mul_const|div_const|div_const_right|sqrt|pow|"
    r"shift|shift_left|polynomiallyBounded(?:NNReal)?_(?:mul|div)|"
    r"mul_polynomiallyBounded(?:NNReal)?|mul_param_(?:left|right)|sum_range_(?:const|of_le)|"
    r"inv_mul_(?:left|right)|const_div|div_of_inv|comp_polynomiallyLowerBounded)"
    r"|\bnegligible_(?:inv_two_pow(?:_of_polynomiallyLowerBounded)?|one_div_two_pow|"
    r"const_div_two_pow|seven_div_two_pow|div_two_pow|mul_inv_two_pow|"
    r"choose_two_(?:mul_inv|div)_two_pow|sqrt_pow_two_div_pow_two|mul_sqrt_pow_two_div_pow_two)"
    r"|\.(?:add_fun|const_mul|mul_const|div_const|div_const_right|"
    r"polynomiallyBounded(?:NNReal)?_(?:mul|div)|mul_polynomiallyBounded(?:NNReal)?|"
    r"mul_param_(?:left|right)|shift_left))(?![A-Za-z0-9_'])"
)
_NEG_NEAR_COMB_RE = re.compile(
    r"(?:\.(?:add|mul|sqrt|pow|shift)(?![A-Za-z0-9_'])"
    r"|\bReal\.toNNReal(?![A-Za-z0-9_'])"
    r"|\bnegligible_geometric(?![A-Za-z0-9_']))"
)
_NEG_POLY_LINE_RE = re.compile(r"\bPolynomiallyBounded\b")
_NEG_HAVE_NAME_RE = re.compile(
    r"^\s*(?:·\s*)?(?:haveI?|letI?)\s+([A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)"
)
_NEG_NOT_RE = re.compile(r"\bnot_negligible_")

# Rule 19: ennreal-to-real-bypass
_ENN_BRIDGE_RE = re.compile(
    r"\bENNReal\.(?:toReal_mono|toReal_strict_mono|toReal_le_toReal|toReal_lt_toReal|"
    r"toReal_eq_toReal_iff'?|ofReal_le_iff_le_toReal|le_ofReal_iff_toReal_le)(?![A-Za-z0-9_'])"
)
_ENN_PUSH_ALL_RE = re.compile(
    r"\bENNReal\.(?:toReal_add|toReal_mul|toReal_sum|toReal_prod|toReal_pow|toReal_inv|toReal_div|"
    r"toReal_natCast|toReal_ofNat|toReal_one|toReal_zero|toReal_ofReal|toReal_sub_of_le|"
    r"tsum_toReal_eq|coe_toReal|toReal_rpow)(?![A-Za-z0-9_'])"
)
_ENN_PUSH_SIDE_RE = re.compile(
    r"\bENNReal\.(?:toReal_add|toReal_sum|toReal_sub_of_le|tsum_toReal_eq|toReal_ofReal|"
    r"toReal_rpow)(?![A-Za-z0-9_'])"
)
_ENN_PUSH_NONTRIV_RE = re.compile(
    r"\bENNReal\.(?:toReal_add|toReal_mul|toReal_sum|toReal_prod|toReal_pow|toReal_inv|toReal_div|"
    r"toReal_ofReal|toReal_sub_of_le|tsum_toReal_eq|toReal_rpow|coe_toReal)(?![A-Za-z0-9_'])"
)
_ENN_COMPOUND_NETOP_RE = re.compile(
    r"\bENNReal\.(?:add_ne_top|mul_ne_top|sum_ne_top|pow_ne_top|inv_ne_top|div_ne_top|"
    r"prod_ne_top)(?![A-Za-z0-9_'])"
)

# Rule 20: game-hop-bypass
_GH_TRANS_CALL_RE = _tactic_call_re(r"game_trans")
_GH_PEEL_CALL_RE = _tactic_call_re(r"peel_binds")
_GH_TRIANGLE_RE = re.compile(
    r"\b(?:(?:Game|Encryption|Experiment)\.(?:advantage_triangle|coe_advantage_triangle_add)|"
    r"CloseTo\.trans)(?![A-Za-z0-9_'])"
)
_GH_PEEL_RE = re.compile(
    r"\b(?:(?:Game|Encryption|Experiment)\.(?:advantage_bind_le(?:_of_support|_nnreal)?|"
    r"coe_advantage_bind_le_of_support|coe_advantage_runStatelessOracle_le_of_support|"
    r"runStatelessOracle_congr_on_support)|"
    r"CloseTo\.bind_right)(?![A-Za-z0-9_'])"
)
_GH_TRI_SUPPORT_RE = re.compile(
    r"\b(?:NNReal\.(?:coe_le_coe|coe_add)|(?:Game|Encryption|Experiment)\.advantage_comm)"
    r"(?![A-Za-z0-9_'])"
)

# Rule 21: logspace-bypass (LogSpace + Space)
_LS_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?CslibFrontier\.Tactic\.LogSpace\b",
    re.M,
)
_SP_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?CslibFrontier\.Tactic\.Space\b",
    re.M,
)
_LS_TACTIC_CALL_RE = _tactic_call_re(r"logspace")
_SP_TACTIC_CALL_RE = _strict_tactic_call_re(r"space", allow_bracket=True)
_LS_CALL_RE = re.compile(
    r"\bComputableInLogSpace\.(?:comp|pair|prod|fst|snd|id|const|ite|ite_decide|ite_subtype|"
    r"bool_and|bool_not|bool_or|equal|bitsLength|bitsAppend|listLength|listHeadD|unaryToBinary|"
    r"optionGetD|mapToBits_range_of_le|of_eq)(?![A-Za-z0-9_'])"
)
_SP_CALL_RE = re.compile(
    r"\b(?:ComputableInSpace\.(?:comp|prod|pair|fst'?|snd'?|id|const|ite|budget_[A-Za-z0-9_']+)|"
    r"budget_(?:const|prod|comp|comp_linear|comp_lin|ite|iteProp|id|"
    r"natSucc|natPred|natIsZero|natEq|natAdd|natMul|natDiv|natSub|natMod|natLt|natLe|natPow|"
    r"natMin|natTestBit|natModTwoPow|lowBits|twoPow|"
    r"cons|snoc|headD|tail|isEmpty|length|getD|set|"
    r"optionSome|optionGetD|optionIsSome|optionIsNone|"
    r"finite|finite_encFinite|finMod|decideNot|decideEq|decideEq_encFinite|decideAnd|decideOr|"
    r"boolNot|boolAnd|boolOr|boolXor|sumInl|sumInr|"
    r"bitsAll|bitsIncrement|bitsReplicate|ofBits|bitsAppend|unaryToNat|"
    r"listAll|listAny|registers|ofInput|subst|inputLength|let|inputBit|toeplitzHashNat))"
    r"(?![A-Za-z0-9_'])"
)

# Rule 22: fits-bypass
# Exclude bare `[` before `fits` so lemma/hypothesis names like `simp only [fits]` do not match.
_FITS_TACTIC_CALL_RE = _strict_tactic_call_re(r"fits", allow_bracket=False)
_FITS_OF_LE_RE = re.compile(
    r"(?:\bFits\.of_le\b|\b(?:hfit\w*|h\w*[Ff]it\w*|hwb\w*|hw\w*)\.of_le\b)"
)
_FITS_NONLINEAR_RE = re.compile(
    r"\b(?:nlinarith|unfold|dsimp|simp|Nat\.mul_(?:le|lt)_mul\w*|"
    r"Nat\.pow_(?:le|lt)_pow\w*|Nat\.one_le_pow|Nat\.pow_pos)\b"
)
_FITS_TOP_BY_RE = re.compile(r"^(?:show\b[^\n]*?\bby|by)(?![A-Za-z0-9_'])\s*(.*)$")
_FITS_OMEGA_OR_LIN_RE = re.compile(r"\b(?:omega|linarith)\b")
_FITS_PLAIN_DECIDE_RE = re.compile(r"^decide(?![A-Za-z0-9_'])(?:\s*(?::[^\n]*)?)$")
_FITS_BARE_IDENT_RE = re.compile(r"[A-Za-z_α-ωΑ-Ω][\w'.α-ωΑ-Ω]*")
_FITS_LE_OF_LT_INNER_RE = re.compile(
    r"^(?:Nat\.(?:mod_lt|lt_\w+)|Fin\.isLt|by\s+(?:omega|linarith))(?![A-Za-z0-9_'])"
)
_FITS_TOP_LINEAR_HEAD_RE = re.compile(
    r"^(?:le_add_left|le_add_right|Nat\.le_add_left|Nat\.le_add_right|"
    r"Nat\.le_succ|le_rfl|rfl|"
    r"Nat\.succ_le_succ\s*\(\s*(?:Nat\.)?le_add_(?:left|right)\b|"
    r"\(\s*(?:Nat\.)?le_add_(?:left|right)\b[^)]*\)\.trans\b|"
    r"\(\s*Nat\.div_le_self\b[^)]*\)\.trans\s+\(?\s*by\s+(?:omega|linarith)\b|"
    r"Nat\.add_le_add(?:_left|_right)?\s*\(\s*"
    r"(?:by\s+(?:omega|linarith)|(?:Nat\.)?le_add_(?:left|right)|le_rfl)\b)"
    r"(?![A-Za-z0-9_'])"
)

# Rule 23: stride-omega-bypass
_STRIDE_OMEGA_CALL_RE = _tactic_call_re(r"stride_omega")
_STRIDE_EXCL_RE = re.compile(
    r"\b(?:nlinarith|ring|Nat\.clog|Nat\.log|Nat\.iter(?:C)?[Ll]og\w*|"
    r"Nat\.pow_(?:add|clog|log|le_pow\w*|lt_pow\w*)|Real\.)|ℝ"
)
_STRIDE_MUL_RE = re.compile(
    r"\bNat\.mul_(?:le|lt)_mul_(?:left|right|of_pos_left|of_pos_right)(?![A-Za-z0-9_'])"
)
_STRIDE_SUCC_MUL_RE = re.compile(
    r"\bNat\.(?:succ_mul|mul_succ|add_one_mul|mul_add_one)(?![A-Za-z0-9_'])"
)
_STRIDE_DIVMOD_RE = re.compile(
    r"\bNat\.(?:div_add_mod'?|mul_add_div|add_mul_div_left|add_mul_div_right|mul_add_mod|"
    r"div_lt_of_lt_mul|lt_div_iff_mul_lt|le_div_iff_mul_le)(?![A-Za-z0-9_'])"
)
_STRIDE_DIVMOD_SUP_RE = re.compile(
    r"\b(?:Nat\.div_eq_of_lt|Nat\.mod_lt|Nat\.mul_comm|mul_comm)(?![A-Za-z0-9_'])"
)
_STRIDE_SIMP_HEAD_RE = re.compile(r"^\s*(?:·\s*)?simpa?(?:\s+only)?(?![A-Za-z0-9_'])")
_STRIDE_TERM_HAVE_LET_RE = re.compile(r"^\s*(?:·\s*)?(?:haveI?|letI?)\b[^\n]*:=(?!\s*by\b)")
_STRIDE_RW_AT_RE = re.compile(r"^\s*(?:·\s*)?e?rw\s*\[[^\n]*\]\s*at(?![A-Za-z0-9_'])")
_STRIDE_DIV_EQ_LT_RE = re.compile(r"\bNat\.div_eq_of_lt(?![A-Za-z0-9_'])")
_STRIDE_MUL_ADD_DIV_RE = re.compile(
    r"\bNat\.(?:mul_add_div|add_mul_div_left|add_mul_div_right)(?![A-Za-z0-9_'])"
)
_STRIDE_SEMI_ARITH_RE = re.compile(r"(?:;|<;>)\s*(?:omega|linarith)(?![A-Za-z0-9_'])")
_STRIDE_CLOSING_SEMI_OMEGA_RE = re.compile(r"(?:;|<;>)[ \t]*omega(?![A-Za-z0-9_'])[ \t]*$")
_STRIDE_SAME_LINE_OMEGA_RE = re.compile(r"(?:;|<;>)[ \t]*(?:·[ \t]*)?omega(?![A-Za-z0-9_'])")
_STRIDE_HAVE_RE = re.compile(r"(?<![A-Za-z0-9_'])have(?![A-Za-z0-9_'])")
_STRIDE_GOAL_STEP_NAMES = (
    r"refine'|refine|constructor|constructors|exact|apply|eapply|cases|rcases|induction|"
    r"split_ifs|split|left|right|use|exists|ext|funext|focus|all_goals|any_goals|swap|"
    r"rotate_left|rotate_right|pick_goal|case|next|by_cases|by_contra|exfalso|suffices|"
    r"wram_exec|wram_call|trivial|rfl|assumption|contradiction|decide|omega|linarith|"
    r"nlinarith|norm_num|ring|simpa"
)
_STRIDE_GOAL_BOUNDARY_RE = re.compile(
    rf"^[ \t]*(?:·[ \t]*)?(?:{_STRIDE_GOAL_STEP_NAMES})(?![A-Za-z0-9_'])"
)
_STRIDE_INLINE_GOAL_BOUNDARY_RE = re.compile(
    rf"(?:;|<;>)[ \t]*(?:·[ \t]*)?(?:{_STRIDE_GOAL_STEP_NAMES})(?![A-Za-z0-9_'])"
)
_STRIDE_HAVE_BINDER_RE = re.compile(
    r"(?<![A-Za-z0-9_'])have[ \t]+(?:([A-Za-z_][A-Za-z0-9_']*)[ \t]*(?::|:=|\(|\{)|(?::|:=))"
)
_STRIDE_GOAL_RW_RE = re.compile(
    r"^[ \t]*(?:·[ \t]*)?(?:rw|erw|simp(?:\s+only)?|dsimp(?:\s+only)?|simpa(?:\s+only)?)"
    r"(?![A-Za-z0-9_'])"
)
_STRIDE_AT_RE = re.compile(r"(?<![A-Za-z0-9_'])at(?![A-Za-z0-9_'])")
_STRIDE_IDENT_RE = re.compile(r"\b[A-Za-z][A-Za-z0-9_']*\b")
_STRIDE_OPERAND_STOPWORDS = frozenset({
    "Nat", "Fin", "Int", "Bool", "Prop", "True", "False", "Type", "Unit",
    "have", "let", "set", "by", "rw", "erw", "simp", "only", "dsimp", "simpa",
    "using", "exact", "apply", "refine", "at", "this", "from", "show", "fun",
    "omega", "linarith", "nlinarith", "norm_num", "ring", "decide", "rfl", "trivial",
    "mul_le_mul_left", "mul_le_mul_right", "mul_le_mul_of_pos_left", "mul_le_mul_of_pos_right",
    "mul_lt_mul_left", "mul_lt_mul_right", "mul_lt_mul_of_pos_left", "mul_lt_mul_of_pos_right",
    "succ_mul", "mul_succ", "add_one_mul", "mul_add_one", "mul_comm", "add_comm",
    "succ_le_of_lt", "le_of_lt", "lt_of_lt_of_le", "le_trans", "trans", "symm",
    "mp", "mpr", "val", "isLt", "of_le", "of_lt", "succ", "zero", "one", "add", "mul",
    "sub", "div", "mod", "le", "lt", "eq", "ne", "pos", "succ_pos", "zero_le",
})

# Rule 24: growth-poly-bypass
_GP_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?"
    r"CslibFrontier\.Computability\.Machines\.Turing\.MultiTape\.ResourceBounds\.Polynomial\.Automation\b",
    re.M,
)
_GP_TACTIC_CALL_RE = _tactic_call_re(r"growth_poly")
_GP_QUAL_RE = re.compile(
    r"\bPolyBounded\.(?:const|self|add|mul|pow|mono|of_le|max|comp|ite|cond|dite|"
    r"min_left|min_right|sum|log|clog|sqrt|natLog|log2|sub|div|mod)(?![A-Za-z0-9_'])"
)
_GP_DOT_RE = re.compile(
    r"(?:\.[0-9]+|[\)\]\}]|(?<![A-Za-z0-9_'])[a-z_][A-Za-z0-9_']*)"
    r"\.(?:add|mul|pow|mono|max|comp)(?![A-Za-z0-9_'])"
)

# Rule 25: compute-degree-bypass
_UNIV_POLY_FILE_RE = re.compile(
    r"\bPolynomial\.|\[X\]|\bopen\b[^\n]*\bPolynomial\b|\bMathlib\.Algebra\.Polynomial\b"
)
_COMPUTE_DEG_CALL_RE = _tactic_call_re(r"compute_degree!?")
_POLY_DEG_ALL_RE = re.compile(
    r"\b(?:Polynomial\.)?(?:natDegree|degree)_(?:add|sub|mul|pow|C_mul|C|X|X_pow|smul|neg|"
    r"monomial|X_sub_C|X_add_C|C_mul_X|one|natCast|ofNat|"
    r"mul_X_pow|C_mul_X_pow|sub_C|add_C)(?:_le_of_(?:degree_)?le|_le|_eq|_of|_C)?(?![A-Za-z0-9_'])"
)
_POLY_DEG_COMB_RE = re.compile(
    r"\b(?:Polynomial\.)?(?:natDegree|degree)_(?:"
    r"(?:add|sub|mul|pow|C_mul|C_mul_X|C_mul_X_pow|X_pow|smul|monomial|X_sub_C|X_add_C)_le"
    r"|(?:add|sub|mul|pow|smul)_le_of_(?:degree_)?le"
    r")(?![A-Za-z0-9_'])"
)
_POLY_DEG_SUM_PROD_RE = re.compile(
    r"\b(?:Polynomial\.)?(?:natDegree|degree)_(?:sum|prod)_le\w*|\bFinset\.(?:sum|prod)\b|[∑∏]"
)
_POLY_DEG_STRICT_LT_RE = re.compile(r"\.trans_lt\b|\b(?:lt_of_le_of_lt|max_lt)\b")
_POLY_DEG_COMP_LE_RE = re.compile(r"\b(?:Polynomial\.)?(?:natDegree|degree)_comp_le\b")
_POLY_DEG_LT_TARGET_RE = re.compile(r"\.(?:natDegree|degree)\s*<")
_MV_POLY_RE = re.compile(r"\b(?:MvPolynomial|MonomialOrder|totalDegree|degreeOf|MLPoly)\b")

# Rule 26: valid-prog-bypass
_VP_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?CslibFrontier\.Tactic\.ValidProg\b",
    re.M,
)
_VP_TACTIC_CALL_RE = _tactic_call_re(r"valid_prog|prog_cost")
_VP_AT_RE = re.compile(r"\s+at(?![A-Za-z0-9_'])")
_PC_LEMMA_RE = re.compile(
    r"\b(?:Realization\.)?memoryCost_(?:pure|bind'?|ite|read|write|alloc|allocDirty)"
    r"(?![A-Za-z0-9_'])"
)
_PC_NONPURE_RE = re.compile(
    r"\b(?:Realization\.)?memoryCost_(?:bind'?|ite|read|write|alloc|allocDirty)(?![A-Za-z0-9_'])"
)
_VP_LEMMA_RE = re.compile(
    r"\b(?:ValidProg\.(?:pure|bind|read|write|alloc|ite|cond)"
    r"|validProg_(?:pure|bind|read|write|alloc|ite))(?![A-Za-z0-9_'])"
)

# Rule 27: circuit-bound-bypass
_CB_TACTIC_CALL_RE = _tactic_call_re(r"circuit_bound")
_CB_QUAL_LEMMAS = (
    r"Circuit\.(?:depth|depthWith)_(?:comp|append|pi|iterate)_le"
    r"|Circuit\.size_balanced_le"
    r"|Circuit\.depth_balanced_le_max"
    r"|Formula\.(?:depth|depthWith)_toCircuit_le"
    r"|Formula\.(?:depth|size)_bind_le"
    r"|Unbounded\.depth_(?:constCircuit|notCircuit)_le"
)
_CB_CIRCUIT_QUAL_RE = re.compile(rf"\b(?:{_CB_QUAL_LEMMAS})(?![A-Za-z0-9_'])")
_CB_CORE_RE = re.compile(
    rf"\b(?:{_CB_QUAL_LEMMAS}|(?:depth|depthWith|size)_[A-Za-z0-9_]+Circuit_le)(?![A-Za-z0-9_'])"
)
_CB_SUPPORT_RE = re.compile(
    r"\b(?:max_le|Nat\.add_le_add|Circuit\.(?:depth|depthWith|size)_(?:wiring|oneGate))"
    r"(?![A-Za-z0-9_'])"
)

# Rule 28: fin-index-bypass
_FIN_INDEX_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?CslibFrontier\.Tactic\.FinIndex\b",
    re.M,
)
_FIN_INDEX_CALL_RE = _tactic_call_re(r"fin_index")
_FIN_ALL_RE = re.compile(
    r"\bFin\.(?:ext_iff|lt_def|le_def|val_castAdd|val_natAdd|val_addNat|val_castSucc|"
    r"coe_castPred|val_succ|val_pred|val_last|val_cast|val_castLE|val_rev|val_zero|val_one|"
    r"append_left|append_right|ite_val|dite_val|mk\.injEq)\b"
)
_FIN_CORE_RE = re.compile(
    r"\bFin\.(?:ext_iff|lt_def|le_def|val_castAdd|val_natAdd|val_addNat|val_castSucc|"
    r"coe_castPred|val_cast|val_castLE|val_rev|append_left|append_right|ite_val|dite_val|"
    r"mk\.injEq)\b"
)
_FIN_EXCL_RE = re.compile(
    r"\b(?:Finset\.|Set\.|List\.|PMF\.|Multiset\.|Fintype\.|Option\.|Sum\.|Bool\.|"
    r"Formula\.realize_|"
    r"mem_|not_mem_|notMem|reduceCtorEq|iff_false|iff_true|Fin\.val_neg|Nat\.mod_eq|zero_sub)"
)
_FIN_ERASE_RE = re.compile(r"[\[,]\s*(-[ \t]*Fin\.)")
_FIN_VAL_ONLY_RE = re.compile(
    r"\s*Fin\.val_[A-Za-z0-9_']+(?:\s*,\s*Fin\.val_[A-Za-z0-9_']+)*\s*$"
)

# Rule 29: ennreal-to-nnreal-bypass
_ENN_NN_TACTIC_CALL_RE = _tactic_call_re(r"ennreal_to_nnreal")
_ENN_NN_BRIDGE_RE = re.compile(
    r"\bENNReal\.(?:toNNReal_mono|toNNReal_le_toNNReal|toNNReal_eq_toNNReal_iff'?|"
    r"coe_le_iff_le_toNNReal|le_coe_iff_toNNReal_le|toNNReal_le_iff_le_coe|"
    r"coe_le_toNNReal_iff)(?![A-Za-z0-9_'])"
)
_ENN_NN_PUSH_ALL_RE = re.compile(
    r"\bENNReal\.(?:toNNReal_add|toNNReal_mul|toNNReal_sum|toNNReal_prod|toNNReal_pow|"
    r"toNNReal_inv|toNNReal_div|toNNReal_natCast|toNNReal_ofNat|toNNReal_one|toNNReal_zero|"
    r"toNNReal_coe|toNNReal_sub|coe_toNNReal)(?![A-Za-z0-9_'])"
)
_ENN_NN_PUSH_SIDE_RE = re.compile(
    r"\bENNReal\.(?:toNNReal_add|toNNReal_sum|toNNReal_sub|coe_toNNReal)(?![A-Za-z0-9_'])"
)
_ENN_NN_PUSH_NONTRIV_RE = re.compile(
    r"\bENNReal\.(?:toNNReal_add|toNNReal_mul|toNNReal_sum|toNNReal_prod|toNNReal_pow|"
    r"toNNReal_inv|toNNReal_div|toNNReal_sub|coe_toNNReal|toNNReal_coe)(?![A-Za-z0-9_'])"
)

# Rule 30: total-degree-bypass
_TD_TACTIC_CALL_RE = _tactic_call_re(r"total_degree")
_TD_LEMMA_RE = re.compile(
    r"(?:(?<![A-Za-z0-9_.'])|\bMvPolynomial\.)"
    r"(totalDegree_(?:add|sub|mul|pow|neg|C|X|X_le|X_pow_le|pow_le|zero|one|monomial_le|"
    r"rename_le|map_le|finset_sum|finset_prod|finsetSum|finsetProd|finsetSum_le|finsetProd_le|"
    r"finsetProd_le_card_mul|add_le|sub_le|mul_le|le_of_support_subset|smul_le|C_mul_le))"
    r"(?![A-Za-z0-9_'])"
)
_TD_COMB_RE = re.compile(
    r"(?:(?<![A-Za-z0-9_.'])|\bMvPolynomial\.)"
    r"(totalDegree_(?:add|sub|mul|pow|pow_le|finset_sum|finset_prod|finsetSum|finsetProd|"
    r"finsetSum_le|finsetProd_le|finsetProd_le_card_mul|add_le|sub_le|mul_le|"
    r"rename_le|map_le|smul_le|C_mul_le))"
    r"(?![A-Za-z0-9_'])"
)
_TD_LT_TARGET_RE = re.compile(r"\.totalDegree\s*<")

# Rule 31: uniform-relabel-bypass
_UR_RELABEL_CALL_RE = _tactic_call_re(r"relabel_uniform")
_UR_DROP_CALL_RE = _tactic_call_re(r"drop_uniform")
_UR_RELABEL_RE = re.compile(
    r"\b(?:(?:Cslib\.Probability\.)?(?:PMF\.)?uniformOfFintype_(?:bind|map)_(?:bijective|equiv)|"
    r"(?:Cslib\.Probability\.)?(?:PMF\.)?uniformOfFintype_bind_bind_equiv)"
    r"(?![A-Za-z0-9_'])"
)
_UR_NONBIJ_EXCL_RE = re.compile(
    r"\buniformOfFintype_(?:prod_map_(?:fst|snd)|pi_map_comp_embedding|"
    r"map_addHom|map_surjective|map_linearMap)(?![A-Za-z0-9_'])"
)
_UR_AT_HYP_RE = re.compile(r"\][ \t]+at(?![A-Za-z0-9_'])")
_UR_RELABEL_SPECIFIC_PLUMB_RE = re.compile(
    r"\b(?:Equiv\.prodAssoc|Equiv\.prodComm|Equiv\.prodCongr|PMF\.uniformOfFintype_prod|"
    r"Fintype\.bijective_iff_injective_and_card|Function\.Involutive\.bijective|"
    r"Finite\.injective_iff_bijective)(?![A-Za-z0-9_'])"
)
_UR_CONGR_ARG_FUNEXT_RE = re.compile(
    r"\bcongrArg[ \t]+_[ \t]*\([ \t]*funext(?![A-Za-z0-9_'])"
)
_UR_RELABEL_GENERAL_PLUMB_RE = re.compile(
    r"\b(?:PMF\.bind_map|PMF\.map_bind|PMF\.map_comp|PMF\.bind_bind|"
    r"congr[ \t]+1(?:[ \t]*(?:;|<;>)[ \t]*(?:funext|ext)|[ \t]+with))(?![A-Za-z0-9_'])"
)
_UR_EXACT_LINE_RE = re.compile(r"^[ \t]*(?:·[ \t]*)?exact(?![A-Za-z0-9_'])")
_UR_BIND_CONST_RE = re.compile(r"\bPMF\.bind_const(?![A-Za-z0-9_'])")
_UR_REV_BIND_CONST_RE = re.compile(r"←[ \t]*PMF\.bind_const(?![A-Za-z0-9_'])")
_UR_CONV_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:conv(?:_lhs|_rhs)?)(?![A-Za-z0-9_'])")
_UR_FUNEXT_RE = re.compile(r"(?<![A-Za-z0-9_'])funext(?![A-Za-z0-9_'])")
_UR_DROP_PEEL_RE = re.compile(
    r"\b(?:congr[ \t]+1(?:[ \t]*(?:;|<;>)[ \t]*(?:funext|ext)|[ \t]+with)|"
    r"congrArg[ \t]+(?:[^\n( \t][^\n(]{0,39})?\([ \t]*funext)(?![A-Za-z0-9_'])"
)

# Rule 32: wram-framed-bypass
_WF_FT_CALL_RE = _tactic_call_re(r"framed_triple|framed_walk|framed_triple_step")
_WF_CALL_CALL_RE = _tactic_call_re(r"wram_call")
_WF_FOLD_CALL_RE = _tactic_call_re(r"wram_fold")
_WF_FT_STEP_RE = re.compile(
    r"\b(?:Memory\.)?FramedTriple\.(?:pure|read_bind|write_bind(?:_of_mem)?|write|read|"
    r"allocDirty_bind|allocBlockDirty_bind|alloc_bind|call_eq_tail|call_eq|call|seq|"
    r"bind_same|ite_max|dite_max|ite|dite)(?![A-Za-z0-9_'])"
)
_WF_FT_NONPURE_RE = re.compile(
    r"\b(?:Memory\.)?FramedTriple\.(?:read_bind|write_bind(?:_of_mem)?|write|read|"
    r"allocDirty_bind|allocBlockDirty_bind|alloc_bind|call_eq_tail|call_eq|call|seq|"
    r"bind_same|ite_max|dite_max|ite|dite)(?![A-Za-z0-9_'])"
)
_WF_WP_CALL_RE = re.compile(
    r"\b(?:WP\.(?:of_spec'?|of_execWithin(?:_eq|_wit|_and)?|"
    r"Exact\.of_spec'?|Exact\.of_exec(?:_eq|_wit|_and)?|seq)|"
    r"ExecWithin\.rename_post|Exec\.rename_post)(?![A-Za-z0-9_'])"
)
_WF_WP_CONSUMER_RE = re.compile(
    r"\b(?:WP\.(?:of_spec'?|of_execWithin(?:_eq|_wit|_and)?|"
    r"Exact\.of_spec'?|Exact\.of_exec(?:_eq|_wit|_and)?)|"
    r"ExecWithin\.rename_post|Exec\.rename_post)(?![A-Za-z0-9_'])"
)
_WF_LOOP_ITER_RE = re.compile(r"\b(?:ExecWithin|WP)\.loop_iter(?![A-Za-z0-9_'])")
_WF_LOOP_EXIT_RE = re.compile(r"\b(?:ExecWithin|WP)\.loop_exit(?![A-Za-z0-9_'])")
_WF_IND_NIL_RE = re.compile(r"\|\s*nil(?![A-Za-z0-9_'])")
_WF_IND_CONS_RE = re.compile(r"\|\s*cons(?![A-Za-z0-9_'])")
_WF_PM_EXCL_RE = re.compile(r"\b(?:Program\.ExecWithin|PointerMachine)\b")

# Rule 33: framed-triple-unpack-bypass
_FT_IFF_RE = re.compile(r"\b(?:Memory\.)?framedTriple_iff(?:_realization)?(?![A-Za-z0-9_'])")
_FT_RET_RE = re.compile(r"\b(?:Memory\.)?FramedTriple(?![A-Za-z0-9_'])")
_FT_MP_DOT_RE = re.compile(r"\.(?:mp|1)(?![A-Za-z0-9_'])")
_FT_MPR_DOT_RE = re.compile(r"\.(?:mpr|2)(?![A-Za-z0-9_'])")
_FT_RW_OPEN_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:e?rw|rwa|simp(?:_rw)?(?:\s+only)?)[ \t]*\["
)
_FT_RW_AT_HYP_RE = re.compile(r"[ \t]+at[ \t]+([^\n;<)\]}⟩]+)")

_C_UNESCAPE_MAP = {
    "\\": ord("\\"),
    '"': ord('"'),
    "a": 0x07,
    "b": 0x08,
    "f": 0x0C,
    "n": 0x0A,
    "r": 0x0D,
    "t": 0x09,
    "v": 0x0B,
}


def _fits_of_le_arg_span(text: str, start: int) -> str:
    """Return the balanced same-line argument span of `Fits.of_le` / `<h>.of_le`.

    Stops at the first top-level separator (`,`, `)`, `]`, `⟩`, `}`, `;`, or a standalone `|`
    that is not part of `<|`/`|>`) so sibling tuple fields and later arguments on the same line
    do not bleed into the check.
    """
    end = min(len(text), start + 140)
    line = text[start:end].split("\n", 1)[0]
    depth = 0
    for idx, ch in enumerate(line):
        if ch in "([⟨{":
            depth += 1
        elif ch in ")]⟩}":
            if depth == 0:
                return line[:idx]
            depth -= 1
        elif depth == 0:
            if ch in ",;":
                return line[:idx]
            if ch == "|":
                prev_ch = line[idx - 1] if idx > 0 else ""
                next_ch = line[idx + 1] if idx + 1 < len(line) else ""
                if prev_ch != "<" and next_ch != ">":
                    return line[:idx]
    return line


def _strip_outer_parens(text: str) -> str:
    """Strip balanced outer parentheses enclosing all of `text` in linear O(n) time."""
    s = text.strip()
    n = len(s)
    if n < 2 or s[0] != "(" or s[-1] != ")":
        return s
    match_close: dict[int, int] = {}
    stack: list[int] = []
    for idx, ch in enumerate(s):
        if ch == "(":
            stack.append(idx)
        elif ch == ")":
            if not stack:
                return s
            match_close[stack.pop()] = idx
    if stack:
        return s
    lo, hi = 0, n - 1
    while lo < hi and s[lo] == "(" and s[hi] == ")" and match_close.get(lo) == hi:
        lo += 1
        hi -= 1
        while lo <= hi and s[lo].isspace():
            lo += 1
        while lo <= hi and s[hi].isspace():
            hi -= 1
    return s[lo:hi + 1]


def _fits_extract_le_arg(callee: str, arg_span: str) -> str:
    """Extract the inequality proof argument from a `Fits.of_le` or `<h>.of_le` span."""
    s = arg_span.strip()
    if callee == "Fits.of_le":
        if not s:
            return ""
        if s[0] in "([⟨{":
            depth = 0
            i = 0
            while i < len(s):
                if s[i] in "([⟨{":
                    depth += 1
                elif s[i] in ")]⟩}":
                    depth -= 1
                    if depth == 0:
                        i += 1
                        break
                i += 1
            s = s[i:].strip()
        else:
            tok = re.match(r"\S+", s)
            s = s[tok.end():].strip() if tok else ""
    if s.startswith("<|"):
        s = s[2:].strip()
    return _strip_outer_parens(s)


def _fits_is_linear_bound(callee: str, arg_span: str) -> bool:
    """Whether `arg_span` is a top-level linear bound suitable for `fits`."""
    if _FITS_NONLINEAR_RE.search(arg_span):
        return False
    le_arg = _fits_extract_le_arg(callee, arg_span)
    if not le_arg:
        return False
    bm = _FITS_TOP_BY_RE.match(le_arg)
    if bm is not None:
        tactic_body = bm.group(1).strip()
        return bool(
            _FITS_OMEGA_OR_LIN_RE.search(tactic_body)
            or _FITS_PLAIN_DECIDE_RE.match(tactic_body)
        )
    if _FITS_TOP_LINEAR_HEAD_RE.match(le_arg):
        return True
    if le_arg.startswith("Nat.le_of_lt") and (
        len(le_arg) == len("Nat.le_of_lt") or le_arg[len("Nat.le_of_lt")].isspace()
    ):
        inner = le_arg[len("Nat.le_of_lt"):].strip()
        if inner.startswith("<|"):
            inner = inner[2:].strip()
        inner = _strip_outer_parens(inner)
        if not inner:
            return False
        if _FITS_BARE_IDENT_RE.fullmatch(inner) or inner.endswith(".isLt"):
            return True
        return bool(_FITS_LE_OF_LT_INNER_RE.match(inner))
    return False


def _is_closing_omega_line(line: str) -> bool:
    """Return True if `line` is a standalone `omega` or top-level tactic ending with `; omega`."""
    if _STANDALONE_OMEGA_RE.match(line):
        return True
    if _STRIDE_HAVE_RE.search(line) or _STRIDE_GOAL_BOUNDARY_RE.match(line):
        return False
    m = _STRIDE_CLOSING_SEMI_OMEGA_RE.search(line)
    if m is None:
        return False
    prefix = line[:m.start()]
    depths = _bracket_depths(prefix)
    if any(depths[bm.start()] == 0 for bm in _BY_TOKEN_RE.finditer(prefix)):
        return False
    if any(depths[gm.start()] == 0 for gm in _STRIDE_INLINE_GOAL_BOUNDARY_RE.finditer(prefix)):
        return False
    depth = 0
    for ch in prefix:
        if ch in "([⟨{":
            depth += 1
        elif ch in ")]⟩}":
            if depth == 0:
                return False
            depth -= 1
    return depth == 0


def _has_same_line_closing_omega(line: str, match_col_end: int) -> bool:
    """Return True if `line[match_col_end:]` has a top-level `; omega` / `<;> omega` on the same goal.

    Rejects matches inside brackets or across a depth-0 `by`, `have`, comma, or goal-changing
    tactic on the same line.
    """
    if _STRIDE_GOAL_BOUNDARY_RE.match(line):
        return False
    init_stack: list[str] = []
    for ch in line[:match_col_end]:
        if ch in "([⟨{":
            init_stack.append(ch)
        elif ch in ")]⟩}":
            if not init_stack:
                return False
            init_stack.pop()
    tail = line[match_col_end:]
    stack = list(init_stack)
    depths: list[int] = []
    prev = 0
    for m in _STRIDE_SAME_LINE_OMEGA_RE.finditer(tail):
        end = m.start()
        for idx in range(prev, end):
            ch = tail[idx]
            d = len(stack)
            depths.append(d)
            if ch in "([⟨{":
                stack.append(ch)
            elif ch in ")]⟩}":
                if not stack:
                    return False
                stack.pop()
            elif ch == "," and d == 0:
                return False
        if any(depths[bm.start()] == 0 for bm in _BY_TOKEN_RE.finditer(tail, prev, end)):
            return False
        if any(depths[hm.start()] == 0 for hm in _STRIDE_HAVE_RE.finditer(tail, prev, end)):
            return False
        if any(
            depths[gm.start()] == 0
            for gm in _STRIDE_INLINE_GOAL_BOUNDARY_RE.finditer(tail, prev, end)
        ):
            return False
        prev = end
        if len(stack) == 0:
            return True
    return False


def _stride_bracket_state(tb_body: str) -> tuple[list[int], list[bool]]:
    """Precompute `(depth_at, top_is_sq)` before each character offset of `tb_body` in O(n)."""
    depths: list[int] = []
    top_sq: list[bool] = []
    stack: list[str] = []
    for ch in tb_body:
        depths.append(len(stack))
        top_sq.append(bool(stack) and stack[-1] == "[")
        if ch in "([⟨{":
            stack.append(ch)
        elif ch in ")]⟩}":
            if stack:
                stack.pop()
    depths.append(len(stack))
    top_sq.append(bool(stack) and stack[-1] == "[")
    return (depths, top_sq)


def _stride_same_goal_within(
    tb_body: str,
    syntax_lines: list[str],
    ln_a: int,
    pos_a: int,
    ln_b: int,
    pos_b: int,
    max_dist: int,
    *,
    scope_index: _LineScopeIndex | None = None,
    bracket_state: tuple[list[int], list[bool]] | None = None,
) -> bool:
    """Whether two `stride-omega-bypass` matches lie on the same goal within `max_dist` lines.

    Extends `_same_branch_within(..., stop_on_calc=True)` by rejecting intervening
    goal-selection/splitting/closing tactics (`refine`, `constructor`, `exact`, etc.) and
    separating top-level or tuple-field commas (outside `[...]`).
    """
    if not _same_branch_within(
        syntax_lines, ln_a, ln_b, max_dist, stop_on_calc=True, scope_index=scope_index
    ):
        return False
    if (ln_a, pos_a) <= (ln_b, pos_b):
        lo, p_lo, hi, p_hi = ln_a, pos_a, ln_b, pos_b
    else:
        lo, p_lo, hi, p_hi = ln_b, pos_b, ln_a, pos_a
    has_comma = tb_body.find(",", p_lo, p_hi) >= 0
    inline_goals = list(_STRIDE_INLINE_GOAL_BOUNDARY_RE.finditer(tb_body, p_lo, p_hi))
    if has_comma or inline_goals:
        need_outer = bool(inline_goals)
        at_outer_level: list[bool] = []
        if bracket_state is not None:
            depths_arr, top_sq_arr = bracket_state
            base_depth = depths_arr[p_lo]
            for idx in range(p_lo, p_hi):
                d = depths_arr[idx]
                outer = d <= base_depth
                if need_outer:
                    at_outer_level.append(outer)
                ch = tb_body[idx]
                if ch in ")]⟩}":
                    new_d = max(0, d - 1)
                    if new_d < base_depth:
                        base_depth = new_d
                elif ch == "," and outer and not top_sq_arr[idx]:
                    return False
        else:
            # Track exact bracket nesting from start of theorem body up to `p_lo`, then scan
            # `p_lo..p_hi`.
            stack: list[str] = []
            for ch in tb_body[:p_lo]:
                if ch in "([⟨{":
                    stack.append(ch)
                elif ch in ")]⟩}":
                    if stack:
                        stack.pop()
            base_depth = len(stack)
            for idx in range(p_lo, p_hi):
                ch = tb_body[idx]
                outer = len(stack) <= base_depth
                if need_outer:
                    at_outer_level.append(outer)
                if ch in "([⟨{":
                    stack.append(ch)
                elif ch in ")]⟩}":
                    if stack:
                        stack.pop()
                    if len(stack) < base_depth:
                        base_depth = len(stack)
                elif ch == "," and outer and (not stack or stack[-1] != "["):
                    return False
        for gm in inline_goals:
            if at_outer_level[gm.start() - p_lo]:
                return False
    if lo < hi:
        # If `lo` (or the statement head of which `lo` is a continuation) is a goal-closing or
        # goal-splitting tactic and `hi` is not indented as a continuation of that statement, they
        # are on different goals (e.g. `exact ...` or `refine\n  pack (...) ?_` then `omega`).
        stmt_head = (
            scope_index.stmt_head[lo]
            if scope_index is not None and 1 <= lo < len(scope_index.stmt_head)
            else _enclosing_stmt_head(syntax_lines, lo)
        )
        if (
            _STRIDE_GOAL_BOUNDARY_RE.match(syntax_lines[stmt_head - 1])
            and _indent_of(syntax_lines[hi - 1]) <= _indent_of(syntax_lines[stmt_head - 1])
        ):
            return False
        for mid in range(lo + 1, hi):
            if _STRIDE_GOAL_BOUNDARY_RE.match(syntax_lines[mid - 1]):
                return False
    return True


def _stride_is_simp_stmt(
    syntax_lines: list[str],
    scope: _LineScopeIndex,
    ln: int,
) -> bool:
    """Whether 1-based line `ln` lies inside a `simp`/`simpa` tactic statement."""
    cur_ind = _indent_of(syntax_lines[ln - 1])
    head_floor = max(1, scope.stmt_head[ln], ln - 8)
    for k in range(ln, head_floor - 1, -1):
        txt = syntax_lines[k - 1]
        if not txt.strip():
            continue
        k_ind = _indent_of(txt)
        if k == ln or k_ind < cur_ind:
            if _STRIDE_SIMP_HEAD_RE.match(txt):
                return True
            cur_ind = k_ind
    return False


def _stride_divmod_sup_valid(
    syntax_lines: list[str],
    scope: _LineScopeIndex,
    dln: int,
    dname: str,
    sln: int,
    sname: str,
) -> bool:
    """Whether a `div`/`mod` support match at `sln` genuinely pairs with `dname` at `dln`."""
    if _stride_is_simp_stmt(syntax_lines, scope, dln) or _stride_is_simp_stmt(
        syntax_lines, scope, sln
    ):
        return False
    d_head = syntax_lines[scope.stmt_head[dln] - 1]
    s_head = syntax_lines[scope.stmt_head[sln] - 1]
    d_line = syntax_lines[dln - 1]
    s_line = syntax_lines[sln - 1]
    if sname == "Nat.div_eq_of_lt" and _STRIDE_MUL_ADD_DIV_RE.search(d_line):
        return True
    if dname == "Nat.div_lt_of_lt_mul":
        return False
    if _STRIDE_TERM_HAVE_LET_RE.match(d_head) and not _BY_TOKEN_RE.search(d_line):
        if (
            sname == "Nat.mod_lt"
            and _STRIDE_TERM_HAVE_LET_RE.match(s_head)
            and not _BY_TOKEN_RE.search(s_line)
        ):
            return False
        return bool(
            _STRIDE_RW_AT_RE.match(s_head)
            or _STRIDE_SEMI_ARITH_RE.search(s_line)
            or sname == "Nat.div_eq_of_lt"
        )
    if sname in ("Nat.mul_comm", "mul_comm"):
        if (
            _STRIDE_RW_AT_RE.match(s_head)
            or _STRIDE_SEMI_ARITH_RE.search(s_line)
            or _STRIDE_SEMI_ARITH_RE.search(d_line)
        ):
            return True
        return bool(
            _STRIDE_MUL_ADD_DIV_RE.search(d_line) and _STRIDE_DIV_EQ_LT_RE.search(d_line)
        )
    return bool(_STRIDE_SEMI_ARITH_RE.search(d_line))


def _dedup_line_hits(
    hits: list,
    *,
    max_per_line: int = 2,
) -> list:
    """Keep at most `max_per_line` entries per 1-based line (first tuple element) in order."""
    out: list = []
    cur_ln = -1
    count = 0
    for item in hits:
        ln = item[0]
        if ln != cur_ln:
            cur_ln = ln
            count = 1
            out.append(item)
        elif count < max_per_line:
            count += 1
            out.append(item)
    return out


def _poly_deg_excl_context(
    sig_syn: str,
    body_lines: list[str],
    body_first_line: int,
) -> tuple[set[int], dict[int, bool]]:
    """Precompute `compute-degree-bypass` exclusion lines and per-line target-exclusion flags."""
    sig_excl = bool(_POLY_DEG_SUM_PROD_RE.search(sig_syn) or _POLY_DEG_LT_TARGET_RE.search(sig_syn))
    excl_lines: set[int] = set()
    target_excl: dict[int, bool] = {}
    # Stack of `[have_indent, header_has_excl, saw_assign]` for enclosing `have` blocks.
    have_stack: list[list[int | bool]] = []
    for b_idx, txt in enumerate(body_lines):
        ln = body_first_line + b_idx
        if (
            _POLY_DEG_SUM_PROD_RE.search(txt)
            or _POLY_DEG_STRICT_LT_RE.search(txt)
            or _POLY_DEG_COMP_LE_RE.search(txt)
            or _POLY_DEG_LT_TARGET_RE.search(txt)
        ):
            excl_lines.add(ln)
        if not txt.strip():
            target_excl[ln] = bool(have_stack[-1][1]) if have_stack else sig_excl
            continue
        raw_ind = _indent_of(txt)
        while have_stack and raw_ind <= int(have_stack[-1][0]):
            have_stack.pop()
        if _HAVE_LINE_RE.match(txt):
            h_excl = bool(_POLY_DEG_SUM_PROD_RE.search(txt) or _POLY_DEG_LT_TARGET_RE.search(txt))
            have_stack.append([_proof_indent_of(txt), h_excl, ":=" in txt])
        elif have_stack and not bool(have_stack[-1][2]):
            if _POLY_DEG_SUM_PROD_RE.search(txt) or _POLY_DEG_LT_TARGET_RE.search(txt):
                have_stack[-1][1] = True
            if ":=" in txt:
                have_stack[-1][2] = True
        target_excl[ln] = bool(have_stack[-1][1]) if have_stack else sig_excl
    return (excl_lines, target_excl)


def _stride_extract_operands(stmt: str) -> set[str]:
    """Extract non-trivial operand identifiers from a `stride-omega-bypass` line/statement."""
    cleaned = _STRIDE_HAVE_BINDER_RE.sub("have ", stmt, count=1)
    return {
        tok
        for tok in _STRIDE_IDENT_RE.findall(cleaned)
        if tok not in _STRIDE_OPERAND_STOPWORDS
    }


def _stride_a1_linked(
    syntax_lines: list[str],
    mln: int,
    sln: int,
    has_have_same: bool,
    has_have_prev: bool,
) -> bool:
    """Return True if Pattern A1 (`mul_le_mul_*` and `succ_mul`/`mul_succ`) are linked."""
    if mln == sln:
        return True
    lo, hi = (mln, sln) if mln < sln else (sln, mln)
    ind_lo = _indent_of(syntax_lines[lo - 1])
    if all(
        syntax_lines[k - 1].strip() and _indent_of(syntax_lines[k - 1]) > ind_lo
        for k in range(lo + 1, hi + 1)
    ) and not any(
        _BY_TOKEN_RE.search(syntax_lines[k - 1]) for k in range(lo, hi)
    ):
        return True
    s_line = syntax_lines[sln - 1]
    if has_have_same or has_have_prev:
        have_line = syntax_lines[mln - 1] if has_have_same else syntax_lines[mln - 2]
        hm = _STRIDE_HAVE_BINDER_RE.search(have_line)
        if hm is not None:
            hname = hm.group(1) or "this"
            if hname != "_" and re.search(
                rf"(?<![A-Za-z0-9_']){re.escape(hname)}(?![A-Za-z0-9_'])", s_line
            ):
                return True
    if _STRIDE_GOAL_RW_RE.match(s_line) and not _STRIDE_AT_RE.search(s_line):
        return True
    m_stmt = (
        syntax_lines[mln - 2] + "\n" + syntax_lines[mln - 1]
        if has_have_prev
        else syntax_lines[mln - 1]
    )
    return bool(_stride_extract_operands(m_stmt) & _stride_extract_operands(s_line))


# --- Data types & helpers -----------------------------------------------------------------------

@dataclass(frozen=True)
class Finding:
    rule: str
    path: str
    line: int
    message: str


@dataclass(frozen=True)
class ParsedDiff:
    ranges_by_file: dict[str, list[tuple[int, int]]]
    hunk_files: frozenset[str]
    binary_files: frozenset[str]
    mode_only_files: frozenset[str]


@dataclass(frozen=True)
class LoadResult:
    targets: list[tuple[str, str, list[tuple[int, int]] | None]]
    incomplete: list[str]
    had_changed_files: bool
    base_texts: dict[str, str] = field(default_factory=dict)


@dataclass(frozen=True)
class ClosureExemptions:
    polytime: frozenset[str]
    pmf_swap: frozenset[str]
    pmf_norm: frozenset[str]
    finset_card: frozenset[str]
    cast_linarith: frozenset[str]
    update_simp: frozenset[str] = frozenset()
    enc_len: frozenset[str] = frozenset()
    supp_cases: frozenset[str] = frozenset()
    wram_omega: frozenset[str] = frozenset()
    fits: frozenset[str] = frozenset()
    realize_ppt: frozenset[str] = frozenset()
    negligible: frozenset[str] = frozenset()
    ennreal_to_real: frozenset[str] = frozenset()
    game_hop: frozenset[str] = frozenset()
    logspace: frozenset[str] = frozenset()
    space: frozenset[str] = frozenset()
    stride_omega: frozenset[str] = frozenset()
    growth_poly: frozenset[str] = frozenset()
    valid_prog: frozenset[str] = frozenset()
    circuit_bound: frozenset[str] = frozenset()
    fin_index: frozenset[str] = frozenset()
    ennreal_to_nnreal: frozenset[str] = frozenset()
    total_degree: frozenset[str] = frozenset()
    uniform_relabel: frozenset[str] = frozenset()
    wram_framed_triple: frozenset[str] = frozenset()
    wram_call: frozenset[str] = frozenset()
    wram_fold: frozenset[str] = frozenset()


def _line_starts(text: str) -> list[int]:
    return [0] + [m.end() for m in re.finditer("\n", text)]


def _line_of(starts: list[int], offset: int) -> int:
    return bisect.bisect_right(starts, offset)


def _line_in_ranges(line: int, ranges: list[tuple[int, int]] | None) -> bool:
    if ranges is None:
        return True
    return any(a <= line <= b for a, b in ranges)


def _span_in_ranges(start_line: int, end_line: int, ranges: list[tuple[int, int]] | None) -> bool:
    if ranges is None:
        return True
    return any(a <= end_line and start_line <= b for a, b in ranges)


def _indent_of(line: str) -> int:
    return len(line) - len(line.lstrip(" "))


def _proof_indent_of(line: str) -> int:
    """Effective proof indentation, advancing past a leading Lean bullet `· `."""
    indent = _indent_of(line)
    if line[indent:].startswith("· "):
        return indent + 2
    return indent


def _open_opens_polytime(header: str) -> bool:
    """Whether an `open` clause header (before any `in`) opens the `ComputableInPolyTime` namespace."""
    stripped = header.lstrip()
    if _OPEN_SCOPED_RE.match(stripped):
        return False
    for m in _OPEN_POLYTIME_NAME_RE.finditer(stripped):
        before = stripped[:m.start()]
        if before.count("(") > before.count(")"):
            continue
        if _OPEN_HIDING_RE.search(before):
            continue
        return True
    return False


def _open_polytime_checkpoints(
    syntax: str, cmd_spans: list[tuple[int, int]]
) -> list[tuple[int, bool]]:
    """Return `(offset, in_open_polytime)` checkpoints for persistent top-level `open` commands."""
    events: list[tuple[int, str, str | None, str | None]] = []
    for m in _SCOPE_PUBLIC_RE.finditer(syntax):
        events.append((m.start(), "scope", m[2], m[3]))
    for cmd_start, cmd_end in cmd_spans:
        cmd = syntax[cmd_start:cmd_end]
        if not _OPEN_CMD_RE.match(cmd):
            continue
        if _POLYTIME_OPEN_IN_RE.search(cmd):
            continue
        if _open_opens_polytime(cmd):
            events.append((cmd_start, "open", None, None))
    events.sort(key=lambda e: e[0])
    file_open = False
    scopes: list[bool] = []
    checkpoints: list[tuple[int, bool]] = [(0, False)]
    for pos, ev_type, kind, name in events:
        if ev_type == "open":
            if scopes:
                scopes[-1] = True
            else:
                file_open = True
        else:
            components = name.split(".") if name else [""]
            if kind == "end":
                del scopes[max(0, len(scopes) - len(components)):]
            else:
                scopes.extend([False] * len(components))
        checkpoints.append((pos, file_open or any(scopes)))
    return checkpoints


def _local_open_polytime_spans(cmd: str) -> list[tuple[int, int]]:
    """Return `(start, end)` spans inside `cmd` covered by `open ... ComputableInPolyTime in`."""
    decl_off = _cmd_decl_offset(cmd)
    spans: list[tuple[int, int]] = []
    lines = cmd.split("\n")
    line_offs = [0]
    for ln in lines[:-1]:
        line_offs.append(line_offs[-1] + len(ln) + 1)
    for om in _OPEN_CLAUSE_START_RE.finditer(cmd):
        open_start = om.start(1)
        open_end = om.end(1)
        tail = cmd[open_start:]
        in_m = _POLYTIME_OPEN_IN_RE.search(tail)
        if not in_m:
            continue
        header = tail[:in_m.start()]
        after_kw = header[open_end - open_start:]
        if _OPEN_HEADER_STOP_RE.search(after_kw):
            continue
        if not _open_opens_polytime(header):
            continue
        scope_start = open_start + in_m.end()
        open_li = _line_of(line_offs, open_start) - 1
        in_li = _line_of(line_offs, open_start + in_m.start()) - 1
        open_line = lines[open_li]
        prefix_on_line = open_line[:open_start - line_offs[open_li]]
        is_inline_by = bool(prefix_on_line.lstrip(" \t·"))
        if open_start < decl_off or (_indent_of(open_line) == 0 and not is_inline_by):
            scope_end = len(cmd)
        else:
            open_indent = _proof_indent_of(open_line)
            scope_end = len(cmd)
            if is_inline_by:
                # For inline `by open ... in`, stop at closing unmatched bracket or when leaving
                # the block's indentation: `have ... := by open ... in` terminates at `<= open_indent`,
                # while a line starting with `by open ... in` (or `· by open ... in`) keeps
                # subsequent lines at `== open_indent` and terminates at `< open_indent`.
                prefix_before_by = re.sub(r"by[ \t]+$", "", prefix_on_line).lstrip(" \t·")
                if _indent_of(open_line) > 0:
                    for j in range(in_li + 1, len(lines)):
                        if not lines[j].strip():
                            continue
                        j_ind = _indent_of(lines[j])
                        if (j_ind <= open_indent) if prefix_before_by else (j_ind < open_indent):
                            scope_end = line_offs[j]
                            break
                depth = 0
                for idx_c in range(scope_start, scope_end):
                    ch = cmd[idx_c]
                    if ch in _OPEN_BRACKETS:
                        depth += 1
                    elif ch in _CLOSE_BRACKETS:
                        depth -= 1
                        if depth < 0:
                            scope_end = idx_c
                            break
            else:
                for j in range(in_li + 1, len(lines)):
                    if lines[j].strip() and _indent_of(lines[j]) < open_indent:
                        scope_end = line_offs[j]
                        break
        spans.append((scope_start, scope_end))
    return spans


def _in_sorted_spans(spans: list[tuple[int, int]], pos: int) -> bool:
    """Whether `pos` lies inside any half-open `[start, end)` span in sorted, non-overlapping `spans`."""
    if not spans:
        return False
    idx = bisect.bisect_right(spans, pos, key=lambda s: s[0]) - 1
    return idx >= 0 and pos < spans[idx][1]


def _polytime_decl_calls(
    syntax: str,
    starts: list[int],
    cmd_spans: list[tuple[int, int]],
    changed_ranges: list[tuple[int, int]] | None,
) -> list[tuple[str, list[int], bool]]:
    """Return `[(decl_name, changed_lines, used_unqualified)]` per `theorem`/`lemma` command."""
    if "ComputableInPolyTime" not in syntax:
        return []
    open_cps = _open_polytime_checkpoints(syntax, cmd_spans)
    results: list[tuple[str, list[int], bool]] = []
    for cmd_start, cmd_end in cmd_spans:
        cmd = syntax[cmd_start:cmd_end]
        if _ATTR_CMD_RE.match(cmd):
            continue
        decl_off = _cmd_decl_offset(cmd)
        dm = DECL.match(cmd[decl_off:])
        if not dm:
            continue
        if _cmd_has_tactic_call(cmd, ("polytime", "ppt", "realize_ppt"), _POLYTIME_TACTIC_CALL_RE):
            continue
        offset_is_unqual: dict[int, bool] = {}
        qual_spans: list[tuple[int, int]] = []
        for m in _POLYTIME_CALL_RE.finditer(cmd):
            qual_spans.append((m.start(), m.end()))
            offset_is_unqual[cmd_start + m.start()] = False
        has_non_poly = bool(_NON_POLYTIME_COMP_RE.search(cmd))
        # Dot-notation primed combinators (`.fst'`, `.snd'`, `.unary_*'`, `.binary_*'`,
        # `.bool_*'`) apply inside a `ComputableInPolyTime` command even without
        # `open ComputableInPolyTime` (unless the command also uses another `ComputableIn*` class).
        if not has_non_poly and "ComputableInPolyTime" in cmd:
            for m in _POLYTIME_DOT_PRIMED_RE.finditer(cmd):
                off = m.start()
                if not _in_sorted_spans(qual_spans, off):
                    offset_is_unqual.setdefault(cmd_start + off, True)
        if not has_non_poly and _in_section(cmd_start, open_cps):
            active = [(0, len(cmd))]
        elif "ComputableInPolyTime" in cmd:
            active = _local_open_polytime_spans(cmd)
        else:
            active = []
        try:
            sig_start_p, body_off = signature_end(cmd)
        except ValueError:
            sig_start_p, body_off = len(cmd), len(cmd)
        ret_type = _sig_return_type(cmd[:sig_start_p], decl_off)
        # Body-side dot-notation `.comp` / `.prod` / `.cons` works in Lean without
        # `open ComputableInPolyTime` (e.g. `hinner.comp (hkey.prod hmask)`), so collect it
        # whenever `ComputableInPolyTime` is in the return type or an explicit qualified call
        # appears (and no competing `ComputableIn*` class is in the command).
        dot_cp_spans: list[tuple[int, int]] = []
        if not has_non_poly:
            if "ComputableInPolyTime" in ret_type or qual_spans:
                if body_off < len(cmd):
                    dot_cp_spans = [(body_off, len(cmd))]
            elif active:
                for sa, sb in active:
                    bsa = max(sa, body_off)
                    if bsa < sb:
                        dot_cp_spans.append((bsa, sb))
        for bsa, bsb in dot_cp_spans:
            bsub = cmd[bsa:bsb]
            bsub_len = len(bsub)
            has_poly_word = "Polynomial" in bsub
            poly_ln_end = -1
            poly_ln_flag = False
            for m in _POLYTIME_DOT_CP_RE.finditer(bsub):
                dot_pos = m.start()
                if dot_pos > 0 and bsub[dot_pos - 1] == "·":
                    continue
                k = m.end()
                if k >= bsub_len or not bsub[k].isspace():
                    continue
                saw_nl = False
                while k < bsub_len and bsub[k].isspace():
                    if bsub[k] == "\n":
                        saw_nl = True
                    k += 1
                if k >= bsub_len or not (
                    bsub[k].isalpha() or bsub[k] in "_([⟨.@" or bsub.startswith("<|", k)
                ):
                    continue
                if saw_nl and (bsub[k].isalpha() or bsub[k] == "_"):
                    k_end = k
                    while k_end < bsub_len and (bsub[k_end].isalnum() or bsub[k_end] in "_'"):
                        k_end += 1
                    if bsub[k:k_end] in _POLYTIME_NEXTLINE_TACTIC_STOPWORDS:
                        continue
                p = dot_pos
                while p > 0 and (bsub[p - 1].isalnum() or bsub[p - 1] in "_'"):
                    p -= 1
                if p < dot_pos:
                    recv = bsub[p:dot_pos]
                    if (
                        recv[0].isdigit()
                        or recv[0].isupper()
                        or recv in _NON_POLYTIME_LOWER_RECEIVERS
                    ):
                        continue
                if m.group(1) == "prod" and _PROD_FUN_RE.match(bsub, k):
                    continue
                if m.group(1) == "comp" and has_poly_word:
                    if dot_pos >= poly_ln_end:
                        ln_s = bsub.rfind("\n", 0, dot_pos) + 1
                        ln_e = bsub.find("\n", m.end())
                        poly_ln_end = bsub_len if ln_e < 0 else ln_e
                        poly_ln_flag = bool(_POLYTIME_POLY_LINE_RE.search(bsub, ln_s, poly_ln_end))
                    if poly_ln_flag:
                        continue
                dot_off = bsa + dot_pos
                if _in_sorted_spans(qual_spans, dot_off):
                    continue
                offset_is_unqual.setdefault(cmd_start + dot_off, True)
        if active:
            has_unambig = bool(qual_spans)
            for sa, sb in active:
                sub = cmd[sa:sb]
                for m in _POLYTIME_UNQUAL_UNAMBIG_RE.finditer(sub):
                    off = sa + m.start()
                    if _in_sorted_spans(qual_spans, off):
                        continue
                    has_unambig = True
                    offset_is_unqual.setdefault(cmd_start + off, True)
            if has_unambig or _POLYTIME_CMD_CTX_RE.search(cmd):
                for sa, sb in active:
                    bsa = max(sa, body_off)
                    if bsa < sb:
                        bsub = cmd[bsa:sb]
                        for pat in (_POLYTIME_ANON_FS_RE, _POLYTIME_BARE_FS_RE):
                            for m in pat.finditer(bsub):
                                off = bsa + m.start()
                                if _in_sorted_spans(qual_spans, off):
                                    continue
                                offset_is_unqual.setdefault(cmd_start + off, True)
        if not offset_is_unqual:
            continue
        filtered = [
            (_line_of(starts, off), is_unqual)
            for off, is_unqual in sorted(offset_is_unqual.items())
            if _line_in_ranges(_line_of(starts, off), changed_ranges)
        ]
        if len(filtered) >= 3:
            results.append((
                dm[2],
                [ln for ln, _ in filtered],
                any(is_unqual for _, is_unqual in filtered),
            ))
    return results


def _linarith_bracket_span(
    nonblank: list[tuple[int, str]],
    nb_idx: int,
    lin_end_col: int,
) -> tuple[int, str, bool] | None:
    """If `(n)linarith` at `nb_idx` takes `[...]`, return `(end_nb_idx, inside, is_only)`."""
    rest = nonblank[nb_idx][1][lin_end_col:]
    bm = _LINARITH_BRACKET_OPEN_RE.match(rest)
    if not bm:
        return None
    is_only = bool(bm.group(1))
    chunks = [rest]
    max_k = min(len(nonblank), nb_idx + 12)
    for k in range(nb_idx + 1, max_k):
        chunks.append(nonblank[k][1])
    joined = "\n".join(chunks)
    open_idx = bm.end() - 1
    close_idx = _matching_bracket(joined, open_idx)
    if close_idx is None:
        return None
    end_nb_idx = nb_idx + joined[:close_idx].count("\n")
    return (end_nb_idx, joined[open_idx + 1:close_idx], is_only)


def _hname_disqualifies_cast_linarith(
    nonblank: list[tuple[int, str]],
    nb_idx: int,
    lin_start_col: int,
    lin_end_col: int,
    have_pi: int,
    hname: str,
) -> bool:
    """Whether `hname` cannot be eliminated into `(n)linarith` at `nb_idx`.

    Returns True when `hname` is omitted from `(n)linarith only [...]`, used as a non-bare
    proof argument inside `(n)linarith [...]` or later on the same line after an inline
    `(by linarith)`, or still referenced later in the same proof scope.
    """
    esc = re.escape(hname)
    hname_re = re.compile(rf"(?<![A-Za-z0-9_.']){esc}(?![A-Za-z0-9_'])")
    ln_text = nonblank[nb_idx][1]
    before_lin = ln_text[:lin_start_col]
    after_lin = ln_text[lin_end_col:]

    bracket = _linarith_bracket_span(nonblank, nb_idx, lin_end_col)
    if bracket is not None:
        end_nb_idx, inside, is_only = bracket
        matches = list(hname_re.finditer(inside))
        if is_only and not matches:
            return True
        # Inside `[...]`, `hname` is eliminable only when passed as a bare list element
        # (`[hname, ...]`), never as a function argument (`[f hname]`, `[hname.le]`, etc.).
        for m in matches:
            pre = inside[:m.start()].rstrip()
            post = inside[m.end():].lstrip()
            if (pre and pre[-1] != ",") or (post and post[0] != ","):
                return True
    else:
        end_nb_idx = nb_idx
        non_bare_re = re.compile(
            rf"(?:[A-Za-z_][\w'.]*|\.[A-Za-z0-9_']+|[)\]}}⟩])\s+{esc}(?![A-Za-z0-9_'])"
            rf"|(?<![A-Za-z0-9_.']){esc}\.[A-Za-z0-9_']+"
        )
        if non_bare_re.search(after_lin):
            return True

    # Inline `(by linarith ...)` followed on the same line by a later use of `hname` outside `(...)`.
    if before_lin.count("(") > before_lin.count(")"):
        depth = 1
        close_pos: int | None = None
        for idx, ch in enumerate(after_lin):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    close_pos = idx
                    break
        if close_pos is not None and hname_re.search(after_lin[close_pos + 1:]):
            return True

    # Scan forward in the same proof scope strictly after the `(n)linarith` call.
    rebind_re = re.compile(rf"^\s*(?:·\s*)?(?:haveI?|let|set)\s+{esc}(?![A-Za-z0-9_'])")
    for j in range(end_nb_idx + 1, len(nonblank)):
        _, txt = nonblank[j]
        ind = _indent_of(txt)
        if ind < have_pi:
            break
        if ind == have_pi and rebind_re.match(txt):
            # Rebinding `hname` ends its scope, unless the RHS of the rebinding itself uses `hname`.
            if ":=" in txt and hname_re.search(txt.split(":=", 1)[1]):
                return True
            break
        if hname_re.search(txt):
            return True
    return False


def _excluded_omega_spans(body_syntax: str) -> list[tuple[int, int]]:
    """Return `(start, end)` spans of side-goal `omega` arguments inside `body_syntax`.

    Excludes `Nat.cast_sub (by omega)` and parenthesized injectivity arguments to
    `Finset.card_image_of_injective` / `Finset.card_image_of_injOn`, since `finset_card` only
    emits `Finset.card_image_le` and does not prove injectivity side-goals.
    """
    spans = [(m.start(), m.end()) for m in _CAST_SUB_OMEGA_RE.finditer(body_syntax)]
    n = len(body_syntax)
    p_matches: dict[int, int] | None = None
    for m in _CARD_IMAGE_INJ_RE.finditer(body_syntax):
        line_start = body_syntax.rfind("\n", 0, m.start()) + 1
        call_indent = _proof_indent_of(body_syntax[line_start:m.start()])
        i = m.end()
        arg_count = 0
        while i < n and arg_count < 6:
            while i < n and body_syntax[i] in " \t\r\n":
                if body_syntax[i] == "\n":
                    j = i + 1
                    while j < n and body_syntax[j] in " \t":
                        j += 1
                    if j >= n or body_syntax[j] in "\r\n,];)|·" or (j - (i + 1)) <= call_indent:
                        i = n
                        break
                    i = j
                    continue
                i += 1
            if i >= n:
                break
            ch = body_syntax[i]
            if ch == "(":
                if p_matches is None:
                    p_matches = _paren_matches(body_syntax)
                close_p = p_matches.get(i)
                if close_p is None:
                    break
                spans.append((i, close_p + 1))
                i = close_p + 1
                arg_count += 1
            elif ch == "_" or ch.isalnum() or ch in ".'@":
                while i < n and (body_syntax[i].isalnum() or body_syntax[i] in "_.'@"):
                    i += 1
                arg_count += 1
            else:
                break
    return spans


def _enclosing_have_ctx(
    nonblank: list[tuple[int, str]],
    back_idx: int,
    lin_proof_indent: int,
) -> tuple[int, int, str] | None:
    """Return `(have_idx, have_proof_indent, joined_ctx)` if `exact_mod_cast` at `back_idx`
    is the sole tactic proving a `have` hypothesis in scope at `lin_proof_indent`, or `None`.

    Rejects inline `(by exact_mod_cast ...)` / `(show ... by exact_mod_cast ...)` terms,
    multi-step `have ... := by <other>; exact_mod_cast` blocks, non-`have` closing steps, and
    `have` bindings inside deeper closed subproofs.
    """
    back_no, back_text = nonblank[back_idx]
    if _INLINE_BY_EMC_RE.search(back_text):
        return None
    back_pi = _proof_indent_of(back_text)
    if _HAVE_LINE_RE.match(back_text):
        if back_pi > lin_proof_indent or not _EMC_SOLE_TACTIC_RE.search(back_text):
            return None
        return (back_idx, back_pi, back_text)
    if not (_START_EMC_RE.match(back_text) or _EMC_SOLE_TACTIC_RE.search(back_text)):
        return None
    for k in range(back_idx - 1, max(-1, back_idx - 7), -1):
        k_no, k_text = nonblank[k]
        if back_no - k_no > 8:
            break
        k_pi = _proof_indent_of(k_text)
        if _HAVE_LINE_RE.match(k_text):
            if k_pi > lin_proof_indent:
                return None
            for mid in range(k + 1, back_idx + 1):
                if _indent_of(nonblank[mid][1]) <= k_pi:
                    return None
            joined = " ".join(nonblank[mid][1] for mid in range(k, back_idx + 1))
            if not _EMC_SOLE_TACTIC_RE.search(joined):
                return None
            return (k, k_pi, joined)
        if _indent_of(k_text) <= lin_proof_indent and not k_text.lstrip().startswith(
            ("(", ")", "|", "+", "-", "*", "/")
        ):
            return None
    return None


def _has_field_target_hint(text: str, field_vars: frozenset[str]) -> bool:
    """Whether `text` names an ordered field (`ℝ`/`ℚ`/`Real`/`Rat` or a `[Field K]` variable)."""
    if _FIELD_HINT_RE.search(text):
        return True
    if not field_vars:
        return False
    return any(m.group(1) in field_vars for m in _COLON_IDENT_RE.finditer(text))


def _has_nonfield_enclosing_by_header(
    nonblank: list[tuple[int, str]],
    nb_idx: int,
    cur_pi: int,
    field_vars: frozenset[str],
) -> bool:
    """Whether `nonblank[nb_idx]` is indented inside a `:= by` `have`/`calc` header typed non-field."""
    min_ind = cur_pi
    for k in range(nb_idx - 1, max(-1, nb_idx - 10), -1):
        _, k_text = nonblank[k]
        k_pi = _proof_indent_of(k_text)
        if k_pi < min_ind:
            min_ind = k_pi
            if _ENDS_WITH_BY_RE.search(k_text) and (
                _HAVE_LINE_RE.match(k_text) or _CALC_LINE_RE.match(k_text)
            ):
                if _NONFIELD_CAST_RE.search(k_text) and not _has_field_target_hint(
                    k_text, field_vars
                ):
                    return True
                return False
            if min_ind == 0:
                break
    return False


def _modifier_sections(syntax: str, modifier: str) -> list[tuple[int, bool]]:
    """Return `(offset, in_modifier_section)` checkpoints across `syntax`."""
    checkpoints: list[tuple[int, bool]] = [(0, False)]
    # Stack entries: True for `<modifier> section`, False for other scopes.
    scopes: list[bool] = []
    mod_re = re.compile(rf"\b{modifier}\b")
    for m in _SCOPE_PUBLIC_RE.finditer(syntax):
        mods, kind, name = m[1], m[2], m[3]
        components = name.split(".") if name else [""]
        if kind == "end":
            del scopes[max(0, len(scopes) - len(components)):]
        elif kind == "section":
            scopes.append(bool(mod_re.search(mods)))
        else:
            scopes.extend([False] * len(components))
        checkpoints.append((m.start(), any(scopes)))
    return checkpoints


def _public_sections(syntax: str) -> list[tuple[int, bool]]:
    """Return `(offset, in_public_section)` checkpoints across `syntax`."""
    return _modifier_sections(syntax, "public")


def _meta_sections(syntax: str) -> list[tuple[int, bool]]:
    """Return `(offset, in_meta_section)` checkpoints across `syntax`."""
    return _modifier_sections(syntax, "meta")


def _cmd_has_tactic_call(
    cmd: str,
    tokens: tuple[str, ...],
    call_re: re.Pattern[str],
) -> bool:
    """Whether one command `cmd` invokes any tactic matched by `call_re` inside a `by` block."""
    if not any(tok in cmd for tok in tokens):
        return False
    by_m = _BY_TOKEN_RE.search(cmd)
    if by_m is None:
        return False
    return bool(call_re.search(cmd[by_m.start():]))


def _has_tactic_call(
    syntax: str,
    cmd_spans: list[tuple[int, int]],
    tokens: tuple[str, ...],
    call_re: re.Pattern[str],
) -> bool:
    """Whether `syntax` invokes any tactic matched by `call_re` inside a `by` tactic block."""
    if not any(tok in syntax for tok in tokens):
        return False
    return any(
        _cmd_has_tactic_call(syntax[cmd_start:cmd_end], tokens, call_re)
        for cmd_start, cmd_end in cmd_spans
    )


def _has_polytime_tactic_call(syntax: str, cmd_spans: list[tuple[int, int]]) -> bool:
    """Whether `syntax` invokes `polytime`, `ppt`, or `realize_ppt` inside a `by` tactic block."""
    return _has_tactic_call(
        syntax, cmd_spans, ("polytime", "ppt", "realize_ppt"), _POLYTIME_TACTIC_CALL_RE
    )


def _has_realize_ppt_call(syntax: str, cmd_spans: list[tuple[int, int]]) -> bool:
    """Whether `syntax` invokes `realize_ppt` inside a `by` tactic block."""
    return _has_tactic_call(syntax, cmd_spans, ("realize_ppt",), _REALIZE_PPT_TACTIC_CALL_RE)


def _bracket_depths(text: str) -> list[int]:
    """Return nesting depth across `()[]{}⟨⟩⦃⦄` at each character offset of `text`."""
    depths: list[int] = []
    depth = 0
    for ch in text:
        if ch in _OPEN_BRACKETS:
            depths.append(depth)
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            depths.append(depth)
        else:
            depths.append(depth)
    return depths


def _paren_matches(text: str) -> dict[int, int]:
    """Map each matched `(` offset in `text` to its closing `)` offset in a single O(n) pass."""
    matches: dict[int, int] = {}
    stack: list[int] = []
    for idx, ch in enumerate(text):
        if ch == "(":
            stack.append(idx)
        elif ch == ")" and stack:
            matches[stack.pop()] = idx
    return matches


def _merge_sorted_spans(spans: list[tuple[int, int]]) -> list[tuple[int, int]]:
    """Sort and merge overlapping `[start, end)` spans for O(log n) `_in_sorted_spans` queries."""
    if len(spans) <= 1:
        return spans
    merged: list[tuple[int, int]] = []
    for a, b in sorted(spans):
        if merged and a <= merged[-1][1]:
            if b > merged[-1][1]:
                merged[-1] = (merged[-1][0], b)
        else:
            merged.append((a, b))
    return merged


def _scan_ennreal_push_bypass(
    findings: list[Finding],
    *,
    rule: str,
    push_label: str,
    tactic_name: str,
    module_name: str,
    push_all_re: re.Pattern[str],
    push_side_re: re.Pattern[str],
    bridge_re: re.Pattern[str],
    push_nontriv_re: re.Pattern[str],
    rel_path: str,
    tb_body: str,
    body_abs: int,
    starts: list[int],
    syntax_lines: list[str],
    changed_ranges: list[tuple[int, int]] | None,
    get_scope_index: object,
) -> None:
    """Scan one theorem body for manual `ENNReal.{toReal,toNNReal}` push-through/bridge plumbing."""
    seen_enn: set[int] = set()
    push_by_name: dict[str, list[int]] = {}
    for m in push_all_re.finditer(tb_body):
        push_by_name.setdefault(m.group(0), []).append(m.start())
    if len(push_by_name) >= 2:
        side_offs = [m.start() for m in push_side_re.finditer(tb_body)]
        enn_brackets: dict[int, int] | None = None
        for em in _SIMP_ONLY_OR_RW_RE.finditer(tb_body):
            if enn_brackets is None:
                enn_brackets = _square_bracket_matches(tb_body)
            close_idx = enn_brackets.get(em.end() - 1)
            if close_idx is None:
                continue
            s_ln = _line_of(starts, body_abs + em.start())
            if s_ln in seen_enn:
                continue
            open_end = em.end()
            push_count = sum(
                1 for offs in push_by_name.values()
                if _has_offset_in_range(offs, open_end, close_idx)
            )
            if push_count >= 3 or (
                push_count >= 2 and _has_offset_in_range(side_offs, open_end, close_idx)
            ):
                e_ln = _line_of(starts, body_abs + close_idx)
                if _span_in_ranges(s_ln, e_ln, changed_ranges):
                    findings.append(Finding(
                        rule=rule,
                        path=rel_path,
                        line=s_ln,
                        message=(
                            f"Manual `{push_label}` push-through ({push_count} lemmas); "
                            f"consider `{tactic_name}` from `{module_name}`."
                        ),
                    ))
                    seen_enn.add(s_ln)
    br_by_line: dict[int, str] = {}
    for m in bridge_re.finditer(tb_body):
        bln = _line_of(starts, body_abs + m.start())
        br_by_line.setdefault(bln, m.group(0))
    if not br_by_line:
        return
    sup_lines = sorted({
        _line_of(starts, body_abs + m.start())
        for m in push_nontriv_re.finditer(tb_body)
    } | {
        _line_of(starts, body_abs + m.start())
        for m in _ENN_COMPOUND_NETOP_RE.finditer(tb_body)
    })
    if not sup_lines:
        return
    enn_scope = get_scope_index()  # type: ignore[operator]
    for bln, bname in sorted(br_by_line.items()):
        if any(ln in seen_enn for ln in range(bln - 3, bln + 4)):
            continue
        s_lo = bisect.bisect_left(sup_lines, bln - 8)
        s_hi = bisect.bisect_right(sup_lines, bln + 8)
        near_sup = [
            sln for sln in sup_lines[s_lo:s_hi]
            if _same_branch_within(
                syntax_lines,
                bln,
                sln,
                8,
                stop_on_calc=True,
                scope_index=enn_scope,
            )
        ]
        if near_sup and any(_line_in_ranges(ln, changed_ranges) for ln in (bln, *near_sup)):
            findings.append(Finding(
                rule=rule,
                path=rel_path,
                line=bln,
                message=(
                    f"Manual `{bname}` transfer paired with `ENNReal` "
                    f"push-through/finiteness plumbing; consider `{tactic_name}` from "
                    f"`{module_name}`."
                ),
            ))
            seen_enn.add(bln)
            break


def _has_update_omega_arg(text: str) -> bool:
    """Whether `text` contains `Function.update_{of_ne,noteq} (by ... omega|decide)` or `Nat.ne_of_* (by ...)`."""
    ne_matches = list(_UPD_NE_OPEN_RE.finditer(text))
    if not ne_matches:
        return False
    omega_offs = [m.start() for m in _ANY_OMEGA_RE.finditer(text)]
    if not omega_offs:
        return False
    p_matches = _paren_matches(text)
    for m in ne_matches:
        close_p = p_matches.get(m.end() - 1)
        if (
            close_p is not None
            and _UPD_OMEGA_HEAD_RE.match(text, m.end(), close_p)
            and _has_offset_in_range(omega_offs, m.end(), close_p)
        ):
            return True
    return False


def _update_qualifying_ne_args(
    tb_body: str,
    p_matches: dict[int, int] | None = None,
) -> list[tuple[int, bool]]:
    """Return `[(offset, is_tactic)]` for qualifying `Function.update_{of_ne,noteq}` args in O(n log n).

    `is_tactic=True` marks inline `by`/`show ... by`/`fun ... by`/`Nat.ne_of_* (by ...)` proofs
    containing `omega`/`wram_omega`/`stride_omega`/`decide`/`contradiction` (excluding `▸` and
    `.injective`). `is_tactic=False` marks bare hypothesis/projection chains (`h`, `h.symm`,
    `hne.2.1`) or short helper calls (`(ne_of_lt_26_le hr (by decide))`, `(hl _)`, `(ne 0)`).
    """
    ne_matches = list(_UPD_NE_TOK_RE.finditer(tb_body))
    if not ne_matches:
        return []
    tactic_body_offs = [m.start() for m in _UPD_TACTIC_BODY_RE.finditer(tb_body)]
    by_offs = [m.start() for m in _BY_TOKEN_RE.finditer(tb_body)]
    excl_offs = [m.start() for m in _UPD_EXCL_ARG_RE.finditer(tb_body)]
    fun_offs = [m.start() for m in _UPD_FUN_WORD_RE.finditer(tb_body)]
    out: list[tuple[int, bool]] = []
    n = len(tb_body)
    for m in ne_matches:
        pos = m.end()
        hm = _UPD_SIMPLE_HYP_ARG_RE.match(tb_body, pos)
        if (
            hm is not None
            and hm.group(1) not in _UPD_HYP_SKIP_TOKS
            and not _UPD_EXCL_ARG_RE.search(hm.group(1))
        ):
            out.append((m.start(), False))
            continue
        i = pos
        while i < n and tb_body[i].isspace():
            i += 1
        if i >= n or tb_body[i] != "(":
            continue
        if p_matches is None:
            p_matches = _paren_matches(tb_body)
        cp = p_matches.get(i)
        if cp is None:
            continue
        if not _UPD_PAREN_AFTER_OK_RE.match(tb_body, cp + 1):
            continue
        arg_start = i + 1
        if _has_offset_in_range(excl_offs, arg_start, cp):
            continue
        if (
            _UPD_TACTIC_HEAD_RE.match(tb_body, arg_start, cp)
            and _has_offset_in_range(by_offs, arg_start, cp)
            and _has_offset_in_range(tactic_body_offs, arg_start, cp)
        ):
            out.append((m.start(), True))
            continue
        if (
            cp - arg_start <= 160
            and not _has_offset_in_range(fun_offs, arg_start, cp)
            and _UPD_SIMPLE_CALL_ARG_RE.fullmatch(tb_body, arg_start, cp)
        ):
            out.append((m.start(), False))
    return out


def _sig_codomain(ret_type: str) -> str:
    """Strip leading top-level implication premises (`A → B`) from `ret_type` in O(n) time.

    Preserves `→` inside brackets, inside `let ... := ...` declarations, inside `fun`/`∃` bodies,
    and inside trailing `∀` conjuncts appearing after `∧`/`∨`/`↔`.
    """
    if "→" not in ret_type and "->" not in ret_type:
        return ret_type
    depths = _bracket_depths(ret_type)
    n = len(ret_type)
    cod_start = 0
    saw_conj = False
    in_binder = False
    in_let = False
    i = 0
    while i < n:
        if depths[i] != 0:
            i += 1
            continue
        ch = ret_type[i]
        if in_let:
            if ch in "\n;":
                in_let = False
                in_binder = False
            i += 1
            continue
        if ch in "∧∨↔":
            saw_conj = True
            i += 1
            continue
        if ch == "∃":
            in_binder = True
            i += 1
            continue
        if ch == "∀":
            if saw_conj:
                in_binder = True
            i += 1
            continue
        prev_ok = i == 0 or not (ret_type[i - 1].isalnum() or ret_type[i - 1] in "_'.")
        if prev_ok and ch == "l" and ret_type.startswith("let", i):
            after_ok = i + 3 == n or not (ret_type[i + 3].isalnum() or ret_type[i + 3] in "_'")
            if after_ok:
                in_let = True
                i += 3
                continue
        if prev_ok and ch == "f" and ret_type.startswith("fun", i):
            after_ok = i + 3 == n or not (ret_type[i + 3].isalnum() or ret_type[i + 3] in "_'")
            if after_ok:
                in_binder = True
                i += 3
                continue
        if not in_binder:
            if ch == "→":
                cod_start = i + 1
                saw_conj = False
                i += 1
                continue
            if ch == "-" and i + 1 < n and ret_type[i + 1] == ">":
                cod_start = i + 2
                saw_conj = False
                i += 2
                continue
        i += 1
    return ret_type[cod_start:]


def _is_top_level_iff(ret_type: str) -> bool:
    """Return True if `ret_type` has a top-level `↔` equating a `FramedTriple` proposition.

    Ignores `↔` inside brackets or inside a postcondition `fun ... => ...` / trailing `∀`/`∃`
    conjunct appearing after `FramedTriple`.
    """
    if "↔" not in ret_type:
        return False
    ft_match = _FT_RET_RE.search(ret_type)
    ft_pos = ft_match.start() if ft_match is not None else len(ret_type)
    depths = _bracket_depths(ret_type)
    n = len(ret_type)
    saw_binder_after_ft = False
    for i, ch in enumerate(ret_type):
        if depths[i] != 0:
            continue
        if i > ft_pos and (
            ch in "∀∃"
            or (
                ch == "f"
                and ret_type.startswith("fun", i)
                and (i == 0 or not (ret_type[i - 1].isalnum() or ret_type[i - 1] in "_'."))
                and (i + 3 == n or not (ret_type[i + 3].isalnum() or ret_type[i + 3] in "_'"))
            )
        ):
            saw_binder_after_ft = True
        elif ch == "↔" and not saw_binder_after_ft:
            return True
    return False


def _framed_triple_unpack_info(tb_body: str) -> tuple[list[int], bool]:
    """Return `(unpack_offsets, has_repack)` for `framedTriple_iff*` unpacks in `tb_body` in O(n)."""
    iff_matches = list(_FT_IFF_RE.finditer(tb_body))
    if not iff_matches:
        return ([], False)
    p_matches: dict[int, int] | None = None
    unpack_offs: list[int] = []
    bare_iff_offs: list[int] = []
    has_repack = False
    prev_end = 0
    for m in iff_matches:
        if _FT_MP_DOT_RE.match(tb_body, m.end()):
            unpack_offs.append(m.start())
            prev_end = m.end()
            continue
        if _FT_MPR_DOT_RE.match(tb_body, m.end()):
            has_repack = True
            prev_end = m.end()
            continue
        j = m.start() - 1
        found_dir: str | None = None
        while j >= prev_end:
            ch = tb_body[j]
            if ch in " \t\n":
                j -= 1
                continue
            if ch == "(":
                if p_matches is None:
                    p_matches = _paren_matches(tb_body)
                cp = p_matches.get(j)
                if cp is not None:
                    if _FT_MP_DOT_RE.match(tb_body, cp + 1):
                        found_dir = "mp"
                        break
                    if _FT_MPR_DOT_RE.match(tb_body, cp + 1):
                        found_dir = "mpr"
                        break
                j -= 1
                continue
            break
        if found_dir == "mp":
            unpack_offs.append(m.start())
        elif found_dir == "mpr":
            has_repack = True
        else:
            # Bare rewrite candidate only if directly preceded by `[`, `,`, or `←` (top-level item).
            k = m.start() - 1
            while k >= prev_end and tb_body[k] in " \t\n←":
                k -= 1
            if k >= 0 and tb_body[k] in "[,":
                bare_iff_offs.append(m.start())
        prev_end = m.end()
    if "at" in tb_body and bare_iff_offs:
        body_depths = _bracket_depths(tb_body)
        bare_by_depth: dict[int, list[int]] = {}
        for off in bare_iff_offs:
            bare_by_depth.setdefault(body_depths[off], []).append(off)
        sq_matches: dict[int, int] | None = None
        for rm in _FT_RW_OPEN_RE.finditer(tb_body):
            if sq_matches is None:
                sq_matches = _square_bracket_matches(tb_body)
            close_sq = sq_matches.get(rm.end() - 1)
            if close_sq is None:
                continue
            rw_depth = body_depths[rm.start()]
            if not _has_offset_in_range(
                bare_by_depth.get(rw_depth + 1, []), rm.end(), close_sq
            ):
                continue
            am = _FT_RW_AT_HYP_RE.match(tb_body, close_sq + 1)
            if am is None:
                continue
            at_tokens = am.group(1).split()
            if any(tok != "⊢" for tok in at_tokens):
                unpack_offs.append(rm.start())
                if "⊢" in at_tokens or "*" in at_tokens:
                    has_repack = True
    if len(unpack_offs) > 1:
        unpack_offs.sort()
    return (unpack_offs, has_repack)


def _starts_tactic_step(before_match: str) -> bool:
    """Whether `before_match` (prefix on the same line) places the tactic at step start.

    Accepts line start, leading bullet(s) `·`, or a top-level `;` chain without a depth-0
    `by` token or unclosed delimiters (rejecting `have h : ... := by ...` while accepting
    `rw [h (by omega)]; ...`).
    """
    if _TACTIC_STEP_LINE_PREFIX_RE.match(before_match):
        return True
    stripped = before_match.rstrip(" \t")
    if not stripped.endswith(";"):
        return False
    depths = _bracket_depths(stripped)
    if any(depths[m.start()] == 0 for m in _BY_TOKEN_RE.finditer(stripped)):
        return False
    return all(
        stripped.count(o) == stripped.count(c)
        for o, c in zip(_OPEN_BRACKETS, _CLOSE_BRACKETS)
    )


def _immediately_followed_by_omega(
    body_lines: list[str],
    body_first_line: int,
    start_line: int,
    end_line: int,
    after_buf: str,
    after_start: int,
    after_end: int,
    *,
    allow_at: bool = True,
    before_buf: str = "",
    before_start: int = 0,
    before_end: int = 0,
    allow_lia_linarith: bool = False,
) -> int | None:
    """Return 1-based line number of a standalone/same-line `omega` (or `lia`/`linarith` when
    `allow_lia_linarith=True`) directly following a tactic, without O(n) per-match slicing."""
    if allow_lia_linarith:
        same_re = _SAME_LINE_ARITH_AT_RE
        standalone_re = _STANDALONE_ARITH_RE
    else:
        same_re = _SAME_LINE_OMEGA_AT_RE if allow_at else _SAME_LINE_OMEGA_RE
        standalone_re = _STANDALONE_OMEGA_RE
    if same_re.match(after_buf, after_start, after_end):
        return end_line
    end_re = _END_OF_SIMP_LINE_AT_RE if allow_at else _WHITESPACE_ONLY_RE
    if not end_re.match(after_buf, after_start, after_end):
        return None
    if before_end > before_start and not _starts_tactic_step(before_buf[before_start:before_end]):
        return None
    start_li = start_line - body_first_line
    end_li = end_line - body_first_line
    nxt = end_li + 1
    while nxt < len(body_lines) and not body_lines[nxt].strip():
        nxt += 1
    if (
        nxt < len(body_lines)
        and standalone_re.match(body_lines[nxt])
        and _proof_indent_of(body_lines[nxt]) == _proof_indent_of(body_lines[start_li])
    ):
        return body_first_line + nxt
    return None


def _iter_function_extend_matches(
    cmd_syntax: str,
) -> list[tuple[int, int, int, str, str, str, str, str, str]]:
    """Find `if h : ∃ x [: T], side_l = side_r then <then_body> else` spans in linear O(n) time."""
    out: list[tuple[int, int, int, str, str, str, str, str, str]] = []
    n = len(cmd_syntax)
    for m in _FUNCTION_EXTEND_HEAD_RE.finditer(cmd_syntax):
        h_name, bvar = m.group(1), m.group(2)
        base = m.end()
        comma = cmd_syntax.find(",", base, min(n, base + 140))
        if comma < 0:
            continue
        pre_comma = cmd_syntax[base:comma].strip()
        if pre_comma:
            if not pre_comma.startswith(":"):
                continue
            btype = pre_comma[1:].strip()
            if _FUNCTION_EXTEND_BAD_BTYPE_RE.search(btype):
                continue
        else:
            btype = ""
        cond_start = comma + 1
        then_m = _FUNCTION_EXTEND_THEN_RE.search(cmd_syntax, cond_start, min(n, cond_start + 200))
        if then_m is None:
            continue
        cond = cmd_syntax[cond_start:then_m.start()].strip()
        if not cond or _FUNCTION_EXTEND_BAD_COND_RE.search(cond):
            continue
        eqs = list(_FUNCTION_EXTEND_EQ_RE.finditer(cond))
        if len(eqs) != 1:
            continue
        side_l = cond[:eqs[0].start()].strip()
        side_r = cond[eqs[0].end():].strip()
        then_start = then_m.end()
        else_m = _FUNCTION_EXTEND_ELSE_RE.search(cmd_syntax, then_start, min(n, then_start + 245))
        if else_m is None or else_m.start() - then_start > 240:
            continue
        out.append((
            m.start(),
            else_m.start(),
            else_m.end(),
            h_name,
            bvar,
            btype,
            side_l,
            side_r,
            cmd_syntax[then_start:else_m.start()],
        ))
    return out


def _count_supp_mp_inversions(line: str) -> int:
    """Count forward `.mp`/`.1` support-membership inversions on `line` with balanced parens."""
    count = len(_SUPP_MP_DIRECT_RE.findall(line))
    paren_starts = [m.start() for m in _SUPP_MP_PAREN_OPEN_RE.finditer(line)]
    if not paren_starts:
        return count
    paren_close: dict[int, int] = {}
    stack: list[int] = []
    for idx, ch in enumerate(line):
        if ch == "(":
            stack.append(idx)
        elif ch == ")" and stack:
            paren_close[stack.pop()] = idx
    for start in paren_starts:
        close_idx = paren_close.get(start)
        if close_idx is not None and _SUPP_MP_DOT_SUFFIX_RE.match(line, close_idx + 1):
            count += 1
    return count


def _local_wram_arith_names(syntax: str) -> frozenset[str]:
    """Return leaf names of definitions locally tagged `@[wram_arith]` in `syntax`."""
    if "wram_arith" not in syntax:
        return frozenset()
    names: set[str] = set()
    for m in _WRAM_ARITH_ATTR_DECL_RE.finditer(syntax):
        names.add(m.group(1).rsplit(".", 1)[-1])
    for m in _WRAM_ARITH_ATTR_CMD_RE.finditer(syntax):
        for tok in _WRAM_IDENT_RE.findall(m.group(1)):
            names.add(tok.rsplit(".", 1)[-1])
    return frozenset(names)


def _sig_return_type(sig: str, start: int = 0) -> str:
    """Return the portion of `sig[start:]` after the first bracket-depth-0 `:`."""
    depth = 0
    for i in range(start, len(sig)):
        ch = sig[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            return sig[i + 1:]
    return ""


def _cmd_return_type_and_body(cmd: str) -> tuple[str, str]:
    """Return `(return_type, body)` of a command (or `('', '')` if `signature_end` fails)."""
    decl_off = _cmd_decl_offset(cmd)
    decl = cmd[decl_off:]
    try:
        sig_start, sig_end = signature_end(decl)
    except ValueError:
        return ("", "")
    return (_sig_return_type(decl[:sig_start]), decl[sig_end:])


def _local_intro_bindings(body: str) -> list[tuple[int, str]]:
    """Return `[(offset, ident)]` for local `intro`/`rintro` binder names in `body`."""
    if "intro" not in body:
        return []
    bindings: list[tuple[int, str]] = []
    for m in _LOCAL_INTRO_RE.finditer(body):
        raw_arg = m.group(1)
        # Drop any type annotations after `:` (either top-level or inside `(...)` binders).
        cleaned_chars: list[str] = []
        depth = 0
        skip_until_depth: int | None = None
        for ch in raw_arg:
            if skip_until_depth is not None:
                if ch in _OPEN_BRACKETS:
                    depth += 1
                elif ch in _CLOSE_BRACKETS:
                    depth = max(0, depth - 1)
                    if depth <= skip_until_depth:
                        skip_until_depth = None
                        cleaned_chars.append(" ")
                continue
            if ch in _OPEN_BRACKETS:
                depth += 1
                cleaned_chars.append(" ")
            elif ch in _CLOSE_BRACKETS:
                depth = max(0, depth - 1)
                cleaned_chars.append(" ")
            elif ch == ":":
                if depth == 0:
                    break
                skip_until_depth = depth - 1
            else:
                cleaned_chars.append(ch)
        for tok in _IDENT_RE.findall("".join(cleaned_chars)):
            if tok != "_" and tok not in _INTRO_SKIP_TOKENS:
                bindings.append((m.start(), tok))
    return bindings


def _local_wram_bindings(tb_body: str) -> list[tuple[int, str]]:
    """Return `[(offset, ident)]` for local `let`/`set`/`intro`/`rintro` bindings in `tb_body`."""
    bindings: list[tuple[int, str]] = []
    for m in _LOCAL_LET_SET_RE.finditer(tb_body):
        name = m.group(1) or m.group(2)
        if name:
            bindings.append((m.start(), name))
    bindings.extend(_local_intro_bindings(tb_body))
    return bindings


def _realize_ppt_decl_calls(
    syntax: str,
    starts: list[int],
    cmd_spans: list[tuple[int, int]],
    changed_ranges: list[tuple[int, int]] | None,
) -> list[tuple[str, list[int]]]:
    """Return `[(decl_name, changed_lines)]` for `theorem`/`lemma` decls with >= 3 PPT calls."""
    results: list[tuple[str, list[int]]] = []
    for cmd_start, cmd_end in cmd_spans:
        cmd = syntax[cmd_start:cmd_end]
        if (
            _ATTR_CMD_RE.match(cmd)
            or _PPT_TIDY_RE.search(cmd)
            or _PPT_EXCL_WRAPPER_RE.search(cmd)
        ):
            continue
        decl_off = _cmd_decl_offset(cmd)
        dm = DECL.match(cmd[decl_off:])
        if not dm:
            continue
        if _cmd_has_tactic_call(cmd, ("realize_ppt",), _REALIZE_PPT_TACTIC_CALL_RE):
            continue
        qual_spans: list[tuple[int, int]] = []
        cmd_offs: set[int] = set()
        for m in _PPT_QUAL_RE.finditer(cmd):
            qual_spans.append((m.start(), m.end()))
            cmd_offs.add(cmd_start + m.start())
        ret_type, _ = _cmd_return_type_and_body(cmd)
        targets_computes_time = (
            bool(_PPT_COMPUTES_TIME_RE.search(ret_type))
            and not bool(_PPT_CTX_RE.search(ret_type))
        )
        if _PPT_CTX_RE.search(cmd) and not targets_computes_time:
            for m in _PPT_DOT_RE.finditer(cmd):
                dot_pos = m.start()
                if _in_sorted_spans(qual_spans, dot_pos):
                    continue
                p = dot_pos
                while p > 0 and (cmd[p - 1].isalnum() or cmd[p - 1] in "_'"):
                    p -= 1
                if p < dot_pos and cmd[p:dot_pos] in _PPT_NON_PPT_PREFIXES:
                    continue
                cmd_offs.add(cmd_start + dot_pos)
        if len(cmd_offs) < 3:
            continue
        cmd_lines = [
            _line_of(starts, off)
            for off in sorted(cmd_offs)
            if _line_in_ranges(_line_of(starts, off), changed_ranges)
        ]
        if len(cmd_lines) >= 3:
            results.append((dm[2], cmd_lines))
    return results


_ENDS_WITH_BY_RE = re.compile(r"(?<![A-Za-z0-9_'])by\s*$")


@dataclass(frozen=True)
class _LineScopeIndex:
    """Precomputed O(n) per-line tactic block indents and enclosing statement heads (1-based)."""

    block_indent: list[int]
    stmt_head: list[int]


def _build_line_scope_index(syntax_lines: list[str]) -> _LineScopeIndex:
    """Precompute `block_indent` and `stmt_head` for all 1-based lines in a single O(n) pass."""
    n = len(syntax_lines)
    block_indent = [0] * (n + 1)
    stmt_head = [0] * (n + 1)
    # Monotonic stack of `(pind, kind, resolved_indent)` with strictly increasing `pind`,
    # where `kind` is `"norm"` or `"calc"`.
    blk_stack: list[tuple[int, str, int]] = []
    # Monotonic stack of `(raw_indent, line_no)` with strictly increasing `raw_indent`.
    ind_stack: list[tuple[int, int]] = []
    for ln in range(1, n + 1):
        txt = syntax_lines[ln - 1]
        raw_ind = _indent_of(txt)
        if not txt.strip():
            cur = _proof_indent_of(txt)
            idx = bisect.bisect_left(blk_stack, (cur, "", -1)) - 1
            blk = blk_stack[idx][2] if idx >= 0 and blk_stack[idx][1] == "norm" else cur
            block_indent[ln] = blk
            if raw_ind <= blk:
                stmt_head[ln] = ln
            else:
                h_idx = bisect.bisect_right(ind_stack, (blk, n + 1)) - 1
                stmt_head[ln] = ind_stack[h_idx][1] if h_idx >= 0 else 1
            continue
        pind = _proof_indent_of(txt)
        idx = bisect.bisect_left(blk_stack, (pind, "", -1)) - 1
        blk = blk_stack[idx][2] if idx >= 0 and blk_stack[idx][1] == "norm" else pind
        block_indent[ln] = blk

        while ind_stack and ind_stack[-1][0] >= raw_ind:
            ind_stack.pop()
        ind_stack.append((raw_ind, ln))
        if raw_ind <= blk:
            stmt_head[ln] = ln
        else:
            h_idx = bisect.bisect_right(ind_stack, (blk, n + 1)) - 1
            stmt_head[ln] = ind_stack[h_idx][1] if h_idx >= 0 else 1

        if _ENDS_WITH_BY_RE.search(txt) or _CASE_NEXT_EOL_RE.match(txt):
            blk_stack.clear()
        elif _BRANCH_BOUNDARY_RE.match(txt) or _CASE_NEXT_BRANCH_RE.match(txt):
            blk_stack = [(pind, "norm", pind)]
        elif _CALC_LINE_RE.match(txt):
            while blk_stack and blk_stack[-1][0] >= pind:
                blk_stack.pop()
            blk_stack.append((pind, "calc", pind))
        else:
            while blk_stack and blk_stack[-1][0] >= pind:
                blk_stack.pop()
            resolved = (
                blk_stack[-1][2]
                if blk_stack and blk_stack[-1][1] == "norm"
                else pind
            )
            blk_stack.append((pind, "norm", resolved))
    return _LineScopeIndex(block_indent=block_indent, stmt_head=stmt_head)


def _tactic_block_indent(syntax_lines: list[str], ln: int) -> int:
    """Effective tactic-block indentation for 1-based line `ln`.

    Walks upward from `ln` through wrapped continuation lines (such as a multi-line `rw [...]` or
    term-mode `have h : ... :=\\n  term`) until hitting the `by`, `calc`, or branch boundary that
    opened the enclosing tactic block.
    """
    if not (1 <= ln <= len(syntax_lines)):
        return 0
    best = _proof_indent_of(syntax_lines[ln - 1])
    for k in range(ln - 1, 0, -1):
        txt = syntax_lines[k - 1]
        if not txt.strip():
            continue
        if _ENDS_WITH_BY_RE.search(txt) or _CASE_NEXT_EOL_RE.match(txt):
            break
        if _CALC_LINE_RE.match(txt) and _proof_indent_of(txt) < best:
            break
        if _BRANCH_BOUNDARY_RE.match(txt) or _CASE_NEXT_BRANCH_RE.match(txt):
            pind = _proof_indent_of(txt)
            if pind < best:
                best = pind
            break
        ind = _proof_indent_of(txt)
        if ind < best:
            best = ind
            if best == 0:
                break
    return best


def _enclosing_stmt_head(syntax_lines: list[str], ln: int) -> int:
    """Return the 1-based head line of the tactic/statement enclosing 1-based line `ln`."""
    blk_ind = _tactic_block_indent(syntax_lines, ln)
    head = ln
    while head > 1 and _indent_of(syntax_lines[head - 1]) > blk_ind:
        head -= 1
        while head > 1 and not syntax_lines[head - 1].strip():
            head -= 1
    return head


def _same_branch_within(
    syntax_lines: list[str],
    ln_a: int,
    ln_b: int,
    max_dist: int,
    *,
    stop_on_calc: bool = False,
    stop_on_have: bool = False,
    scope_index: _LineScopeIndex | None = None,
) -> bool:
    """Whether 1-based lines `ln_a` and `ln_b` lie within `max_dist` in the same tactic scope.

    Rejects pairs separated by a branch boundary (`·`/`|`/`case ... =>`/`next ... =>`), an
    optional `calc` header, a dedent exiting the earlier line's enclosing `by`/`calc` block, an
    indent entering a nested `by`/`calc` block that encloses only the later line, or (when
    `stop_on_have=True`) exiting an enclosing term-mode/inline `have` or entering a later `have`.
    """
    lo, hi = (ln_a, ln_b) if ln_a <= ln_b else (ln_b, ln_a)
    if hi - lo > max_dist:
        return False
    if lo == hi:
        return True
    n_lines = len(syntax_lines)
    for mid in range(lo + 1, hi + 1):
        if 1 <= mid <= n_lines:
            txt = syntax_lines[mid - 1]
            if (
                _BRANCH_BOUNDARY_RE.match(txt)
                or _CASE_NEXT_BRANCH_RE.match(txt)
                or (stop_on_calc and _CALC_LINE_RE.match(txt))
            ):
                return False
    if (
        1 <= lo <= n_lines
        and 1 <= hi <= n_lines
        and _CASE_NEXT_BRANCH_RE.match(syntax_lines[lo - 1])
        and not _CASE_NEXT_EOL_RE.match(syntax_lines[lo - 1])
    ):
        lo_case_ind = _indent_of(syntax_lines[lo - 1])
        for mid in range(lo + 1, hi + 1):
            txt = syntax_lines[mid - 1]
            if txt.strip() and _indent_of(txt) <= lo_case_ind:
                return False
    if scope_index is not None and 1 <= lo < len(scope_index.block_indent):
        ind_lo = scope_index.block_indent[lo]
    else:
        ind_lo = _tactic_block_indent(syntax_lines, lo)
    for mid in range(lo + 1, hi + 1):
        if 1 <= mid <= n_lines:
            txt = syntax_lines[mid - 1]
            if txt.strip() and _indent_of(txt) < ind_lo:
                return False
    if scope_index is not None and 1 <= hi < len(scope_index.block_indent):
        ind_hi = scope_index.block_indent[hi]
    else:
        ind_hi = _tactic_block_indent(syntax_lines, hi)
    for mid in range(lo, hi):
        if 1 <= mid <= n_lines:
            txt = syntax_lines[mid - 1]
            ind_m = _proof_indent_of(txt) if mid == lo else _indent_of(txt)
            if txt.strip() and ind_m < ind_hi:
                return False
    if stop_on_have and 1 <= lo <= n_lines and 1 <= hi <= n_lines:
        lo_head = (
            scope_index.stmt_head[lo]
            if scope_index is not None and lo < len(scope_index.stmt_head)
            else _enclosing_stmt_head(syntax_lines, lo)
        )
        if _HAVE_LINE_RE.match(syntax_lines[lo_head - 1]):
            h_ind = _proof_indent_of(syntax_lines[lo_head - 1])
            for mid in range(lo + 1, hi + 1):
                txt = syntax_lines[mid - 1]
                if txt.strip() and _indent_of(txt) <= h_ind:
                    return False
        hi_head = (
            scope_index.stmt_head[hi]
            if scope_index is not None and hi < len(scope_index.stmt_head)
            else _enclosing_stmt_head(syntax_lines, hi)
        )
        if hi_head > lo and _HAVE_LINE_RE.match(syntax_lines[hi_head - 1]):
            return False
    return True


def _pmf_swap_peel_lines(
    cmd_syntax: str,
    cmd_start: int,
    starts: list[int],
    syntax_lines: list[str],
    *,
    scope_index: _LineScopeIndex | None = None,
) -> list[int]:
    """Return 1-based line numbers of bind-peeling steps (`congr 1; funext/ext`, `congr 1 with`,
    multiline `congr 1` + `funext`/`ext`, or `congrArg _ (funext ...)`) in `cmd_syntax`."""
    peels: list[int] = []
    if "congr" in cmd_syntax:
        n_lines = len(syntax_lines)
        for cm in _PMF_CONGR1_RE.finditer(cmd_syntax):
            ln = _line_of(starts, cmd_start + cm.start())
            if not (1 <= ln <= n_lines):
                continue
            col = cmd_start + cm.start() - starts[ln - 1]
            if _PMF_CONGR1_SAME_LINE_RE.match(syntax_lines[ln - 1], col):
                peels.append(ln)
                continue
            for nxt in range(ln + 1, min(n_lines, ln + 2) + 1):
                ntxt = syntax_lines[nxt - 1]
                if not ntxt.strip():
                    continue
                if _PMF_FUNEXT_LINE_RE.match(ntxt) and _same_branch_within(
                    syntax_lines, ln, nxt, 2, stop_on_have=True, scope_index=scope_index
                ):
                    peels.append(ln)
                break
        if "congrArg" in cmd_syntax and "funext" in cmd_syntax:
            for cm in _PMF_CONGR_ARG_FUNEXT_RE.finditer(cmd_syntax):
                peels.append(_line_of(starts, cmd_start + cm.start()))
    return peels


def _logspace_decl_calls(
    syntax: str,
    starts: list[int],
    cmd_spans: list[tuple[int, int]],
    changed_ranges: list[tuple[int, int]] | None,
) -> list[tuple[str, list[int]]]:
    """Return `[(decl_name, changed_lines)]` for `ComputableInLogSpace` decls with >= 3 calls."""
    results: list[tuple[str, list[int]]] = []
    for cmd_start, cmd_end in cmd_spans:
        cmd = syntax[cmd_start:cmd_end]
        if _ATTR_CMD_RE.match(cmd) or "ComputableInLogSpace." not in cmd:
            continue
        decl_off = _cmd_decl_offset(cmd)
        decl = cmd[decl_off:]
        dm = DECL.match(decl)
        if not dm:
            continue
        if _cmd_has_tactic_call(cmd, ("logspace",), _LS_TACTIC_CALL_RE):
            continue
        try:
            sig_end, _ = signature_end(decl)
        except ValueError:
            sig_end = len(decl)
        # Skip `ComputableInSpace` lemmas that only coerce a `ComputableInLogSpace` primitive via
        # `.inSpace_context` / `.inSpace_of_length_log`.
        if "ComputableInLogSpace" not in decl[:sig_end]:
            continue
        lines_out = [
            _line_of(starts, cmd_start + m.start())
            for m in _LS_CALL_RE.finditer(cmd)
            if _line_in_ranges(_line_of(starts, cmd_start + m.start()), changed_ranges)
        ]
        if len(lines_out) >= 3:
            results.append((dm[2], lines_out))
    return results


def _space_decl_calls(
    syntax: str,
    starts: list[int],
    cmd_spans: list[tuple[int, int]],
    changed_ranges: list[tuple[int, int]] | None,
) -> list[tuple[str, list[int]]]:
    """Return `[(decl_name, changed_lines)]` for `ComputableInSpace` decls with >= 3 calls."""
    results: list[tuple[str, list[int]]] = []
    for cmd_start, cmd_end in cmd_spans:
        cmd = syntax[cmd_start:cmd_end]
        if _ATTR_CMD_RE.match(cmd) or "ComputableInSpace" not in cmd:
            continue
        decl_off = _cmd_decl_offset(cmd)
        decl = cmd[decl_off:]
        dm = DECL.match(decl)
        if not dm:
            continue
        if _cmd_has_tactic_call(cmd, ("space",), _SP_TACTIC_CALL_RE):
            continue
        lines_out = [
            _line_of(starts, cmd_start + m.start())
            for m in _SP_CALL_RE.finditer(cmd)
            if _line_in_ranges(_line_of(starts, cmd_start + m.start()), changed_ranges)
        ]
        if len(lines_out) >= 3:
            results.append((dm[2], lines_out))
    return results



def _in_section(offset: int, sections: list[tuple[int, bool]]) -> bool:
    idx = bisect.bisect_right(sections, offset, key=lambda item: item[0]) - 1
    return sections[idx][1]


def _is_public_decl(
    mods: str, offset: int, has_module: bool, pub_sections: list[tuple[int, bool]]
) -> bool:
    if re.search(r"\bprivate\b", mods):
        return False
    if re.search(r"\bpublic\b", mods):
        return True
    if not has_module:
        return True
    return _in_section(offset, pub_sections)


def _is_meta_decl(mods: str, offset: int, meta_sections: list[tuple[int, bool]]) -> bool:
    return bool(re.search(r"\bmeta\b", mods)) or _in_section(offset, meta_sections)


def _is_junk_boundary_exempt_name(name: str) -> bool:
    """Whether `name` contains a standalone `zero`/`empty`/`bot`/`nil` word segment.

    Splits on `.`, `_`, and camelCase boundaries so names like `log_at_zero`, `fooZero`,
    `bar_empty`, and `eq_bot` are exempted while substrings such as `both`, `nonzero`,
    `nonempty`, `nonZero`, `nonEmpty`, `bootstrap`, and `subtotal` are not.
    """
    for part in re.split(r"[._]+", name):
        cleaned = part.strip("«»'!?")
        if not cleaned:
            continue
        words = [w.lower() for w in _CAMEL_BOUNDARY_RE.split(cleaned) if w]
        for idx, word in enumerate(words):
            if word in _JUNK_BOUNDARY_EXEMPT_WORDS and not (
                idx > 0 and words[idx - 1] == "non"
            ):
                return True
    return False


def _cmd_decl_offset(cmd_syntax: str) -> int:
    """Offset of the declaration header in `cmd_syntax`, skipping leading `... in` prefixes."""
    pos = 0
    n = len(cmd_syntax)
    while pos < n and cmd_syntax[pos].isspace():
        pos += 1
    while pos < n and _PREFIX_HEAD_RE.match(cmd_syntax, pos):
        depth = 0
        in_end: int | None = None
        for tok in _PREFIX_SCAN_RE.finditer(cmd_syntax, pos):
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
        pos = in_end
        while pos < n and cmd_syntax[pos].isspace():
            pos += 1
    return pos


def _embedded_by_block_lines(
    body_code: str,
    body_syntax: str,
    line0_col_offset: int,
) -> list[set[int]]:
    """Return non-blank line-index sets for each top-level embedded `by` block in a body.

    Uses `body_syntax` (comments and strings masked) to detect `by` tokens and track bracket
    balance, and `body_code` (comments masked, strings kept) to measure non-blank code lines and
    indentation. Nested `by` blocks inside an already-captured `by` block are folded into the
    outer block rather than double-counted.
    """
    syn_lines = body_syntax.split("\n")
    code_lines = body_code.split("\n")
    n = len(syn_lines)
    line_offs = [0]
    for ln in syn_lines[:-1]:
        line_offs.append(line_offs[-1] + len(ln) + 1)

    covered_end = -1
    blocks: list[set[int]] = []
    for m in _BY_TOKEN_RE.finditer(body_syntax):
        if m.start() < covered_end:
            continue
        li = bisect.bisect_right(line_offs, m.start()) - 1
        col_after_by = m.end() - line_offs[li]
        syn_line = syn_lines[li]
        code_line = code_lines[li]
        line_len = len(code_line)
        blk: set[int] = set()
        end_off = m.end()

        start_j: int | None = None
        min_indent = 0
        depth = 0
        first_nonws = col_after_by
        while first_nonws < line_len and code_line[first_nonws] in " \t":
            first_nonws += 1
        if first_nonws < line_len:
            # Same-line tactic after `by`: block column is the column of the first tactic token.
            min_indent = (line0_col_offset if li == 0 else 0) + first_nonws
            closed_early = False
            close_col = line_len
            for idx_c in range(col_after_by, len(syn_line)):
                ch = syn_line[idx_c]
                if ch in _OPEN_BRACKETS:
                    depth += 1
                elif ch in _CLOSE_BRACKETS:
                    depth -= 1
                    if depth < 0:
                        closed_early = True
                        close_col = idx_c
                        end_off = line_offs[li] + idx_c
                        break
            if first_nonws < close_col:
                blk.add(li)
            if not closed_early:
                end_off = line_offs[li] + len(syn_line)
                start_j = li + 1
        else:
            # `by` at end of line: tactic block starts at the next non-blank line.
            first_j = next((j for j in range(li + 1, n) if code_lines[j].strip()), None)
            if first_j is not None and syn_lines[first_j].lstrip(" \t")[:1] not in _CLOSE_BRACKETS:
                min_indent = _indent_of(code_lines[first_j])
                start_j = first_j

        if start_j is not None:
            for j in range(start_j, n):
                if not code_lines[j].strip():
                    continue
                if depth == 0 and _indent_of(code_lines[j]) < min_indent:
                    break
                hit_close = False
                close_j = len(syn_lines[j])
                for idx_c, ch in enumerate(syn_lines[j]):
                    if ch in _OPEN_BRACKETS:
                        depth += 1
                    elif ch in _CLOSE_BRACKETS:
                        depth -= 1
                        if depth < 0:
                            hit_close = True
                            close_j = idx_c
                            break
                if hit_close:
                    if code_lines[j][:close_j].strip():
                        blk.add(j)
                    end_off = line_offs[j] + close_j
                    break
                blk.add(j)
                end_off = line_offs[j] + len(syn_lines[j])

        if blk:
            if end_off > covered_end:
                covered_end = end_off
            blocks.append(blk)
    return blocks


def _top_level_binders(decl_syntax: str, after_name: int) -> list[tuple[int, str]]:
    """Return `[(offset, binder_text)]` for top-level binder groups before top-level `:`/`where`."""
    depth = 0
    i = after_name
    n = len(decl_syntax)
    out: list[tuple[int, str]] = []
    start: int | None = None
    while i < n:
        ch = decl_syntax[i]
        if ch in _OPEN_BRACKETS:
            if depth == 0:
                start = i
            depth += 1
            i += 1
            continue
        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            if depth == 0 and start is not None:
                out.append((start, decl_syntax[start:i + 1]))
                start = None
            i += 1
            continue
        if depth == 0:
            if ch == ":":
                break
            if decl_syntax.startswith("where", i) and (
                i == 0 or not (decl_syntax[i - 1].isalnum() or decl_syntax[i - 1] in "_'")
            ) and (
                i + 5 == n or not (decl_syntax[i + 5].isalnum() or decl_syntax[i + 5] in "_'")
            ):
                break
        i += 1
    return out


def _matching_bracket(text: str, open_idx: int) -> int | None:
    """Index of the closing `]` matching `[` at `open_idx`, or `None`."""
    depth = 0
    for idx in range(open_idx, len(text)):
        ch = text[idx]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                return idx
    return None


def _has_reason_text(comment_body: str) -> bool:
    """Whether a comment body carries non-empty explanation text (not bare punctuation)."""
    return bool(re.search(r"[A-Za-z0-9]", comment_body))


def _has_adjacent_import_all_reason(raw_lines: list[str], line_no: int) -> bool:
    """Whether `import all` at 1-based `line_no` has an inline or immediately preceding reason.

    An inline comment on the same line (`-- ...` or `/- ... -/`) or a comment block (`-- ...` or
    `/- ... -/`, excluding `-- upstream:` and `/-! ... -/` module docs) directly above a
    contiguous block of `import all` lines (with no intervening blank line or non-`import all`
    line) counts as a reason per `CONTRIBUTING.md`.
    """
    idx = line_no - 1
    if idx < 0 or idx >= len(raw_lines):
        return False
    cur = raw_lines[idx]
    m_imp = _IMPORT_ALL_RE.match(cur)
    tail = cur[m_imp.end():] if m_imp else cur
    if "--" in tail:
        if _has_reason_text(tail.split("--", 1)[1]):
            return True
    if "/-" in tail and "-/" in tail:
        block = tail.split("/-", 1)[1].rsplit("-/", 1)[0]
        if not block.startswith("!") and _has_reason_text(block):
            return True

    # Walk upward through contiguous `import all` lines in the same block.
    i = idx - 1
    while i >= 0 and _IMPORT_ALL_RE.match(raw_lines[i]):
        i -= 1
    if i < 0:
        return False

    prev = raw_lines[i].strip()
    if not prev:
        return False
    if prev.startswith("--"):
        # Walk up contiguous `--` lines and accept if any non-`upstream:` line gives a reason.
        while i >= 0 and raw_lines[i].strip().startswith("--"):
            s = raw_lines[i].strip()
            if not s.lower().startswith("-- upstream:") and _has_reason_text(s[2:]):
                return True
            i -= 1
        return False
    if prev.endswith("-/"):
        # Walk up to the matching opening `/-` and exclude `/-!` module docstrings.
        j = i
        collected: list[str] = []
        while j >= 0:
            s = raw_lines[j].strip()
            collected.append(s)
            if "/-" in s:
                opener = s[s.index("/-"):]
                if opener.startswith("/-!"):
                    return False
                body = " ".join(reversed(collected))
                body = body.split("/-", 1)[1].rsplit("-/", 1)[0]
                return _has_reason_text(body)
            j -= 1
    return False


def _extract_module_docstrings(text: str, limit: int) -> str:
    """Return concatenated top-level `/-! ... -/` module docstrings before offset `limit`."""
    docs: list[str] = []
    i = 0
    n = min(limit, len(text))
    while i < n:
        if text.startswith("--", i):
            nl = text.find("\n", i)
            i = n if nl < 0 or nl >= n else nl + 1
            continue
        if text.startswith("/-", i):
            is_mod_doc = text.startswith("/-!", i)
            start = i + 3 if is_mod_doc else i + 2
            depth = 1
            i = start
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    if depth == 0 and is_mod_doc:
                        docs.append(text[start:i])
                    i += 2
                else:
                    i += 1
            continue
        i += 1
    return "\n\n".join(docs)


def _docstring_mentions_mod(paragraph: str, mod: str) -> bool:
    """Whether `paragraph` mentions `mod`'s qualified or leaf name as a standalone token."""
    leaf = mod.rsplit(".", 1)[-1]
    return bool(
        re.search(rf"(?<![A-Za-z0-9_]){re.escape(mod)}(?![A-Za-z0-9_])", paragraph)
        or re.search(rf"(?<![A-Za-z0-9_]){re.escape(leaf)}(?![A-Za-z0-9_])", paragraph)
    )


def _module_docstring_explains_import_all(
    mod_doc: str, mod: str, all_import_all_mods: list[str]
) -> bool:
    """Whether the module docstring explains this file's own `import all <mod>` per CONTRIBUTING.md.

    Accepts a paragraph containing a non-empty explanation sentence mentioning `import all` that
    describes this file's own import (ignoring sentences describing downstream files importing
    this module via `import all`), provided either `mod` (qualified or leaf) is named in that
    paragraph or the paragraph explains `import all` generically without singling out only other
    `import all` targets of this file.
    """
    if not mod_doc or not _IMPORT_ALL_MENTION_RE.search(mod_doc):
        return False
    for raw_para in re.split(r"\n\s*\n", mod_doc):
        para = " ".join(raw_para.split())
        if not _IMPORT_ALL_MENTION_RE.search(para):
            continue
        sentences = re.split(r"(?<=[.!?])\s+|;\s+", para)
        has_own_explanation = False
        for sent in sentences:
            if not _IMPORT_ALL_MENTION_RE.search(sent):
                continue
            if _IMPORT_ALL_DOWNSTREAM_RE.search(sent):
                continue
            if len(re.findall(r"[A-Za-z0-9_]+", sent)) >= 4:
                has_own_explanation = True
                break
        if not has_own_explanation:
            continue
        if _docstring_mentions_mod(para, mod):
            return True
        if not any(_docstring_mentions_mod(para, other) for other in all_import_all_mods):
            return True
    return False


def _namespace_checkpoints(syntax: str) -> list[tuple[int, str]]:
    """Return `(offset, qualified_namespace)` checkpoints across `syntax`.

    Tracks `mutual ... end` blocks separately so `end` closing a `mutual` block inside a
    namespace never pops the enclosing namespace (even for `mutual @[...]` or `... in mutual`).
    """
    checkpoints: list[tuple[int, str]] = [(0, "")]
    events: list[tuple[int, str, str | None]] = [
        (m.start(), m[2], m[3]) for m in _SCOPE_PUBLIC_RE.finditer(syntax)
    ]
    if "mutual" in syntax:
        for m in re.finditer(r"(?<![A-Za-z0-9_'])in[ \t]+mutual(?![A-Za-z0-9_'])", syntax):
            events.append((m.start(), "mutual", None))
        events.sort(key=lambda e: e[0])
    scopes: list[str] = []
    mutual_depth = 0
    for pos, kind, name in events:
        if kind == "mutual":
            mutual_depth += 1
            continue
        if kind == "end":
            if name is None and mutual_depth > 0:
                mutual_depth -= 1
                continue
            components = name.split(".") if name else [""]
            del scopes[max(0, len(scopes) - len(components)):]
        elif kind == "namespace":
            components = name.split(".") if name else [""]
            scopes.extend(components)
        else:
            components = name.split(".") if name else [""]
            scopes.extend([""] * len(components))
        ns = ".".join(c for c in scopes if c)
        checkpoints.append((pos, ns))
    return checkpoints


def _namespace_at(offset: int, checkpoints: list[tuple[int, str]]) -> str:
    idx = bisect.bisect_right(checkpoints, offset, key=lambda item: item[0]) - 1
    return checkpoints[idx][1]


def _long_inline_def_by_key(
    ns: str,
    di_kind: str,
    di_name: str | None,
    decl_syntax: str,
    di_sig_start: int,
) -> tuple[str, str, str]:
    """Stable identifier for matching a `def`/`instance` across base and head revisions."""
    if di_name is not None:
        return (ns, di_kind, di_name)
    return (ns, di_kind, " ".join(decl_syntax[:di_sig_start].split()))


def _measure_long_inline_def_by(
    code: str,
    syntax: str,
    starts: list[int],
    cmd_start: int,
    cmd_end: int,
    decl_off: int,
    meta_sections: list[tuple[int, bool]],
) -> tuple[str, str | None, int, int, int, int, list[int]] | None:
    """Measure embedded multi-line `by` blocks in a `def`/`abbrev`/`instance`, or return `None` if < 30 lines.

    Returns `(di_kind, di_name, di_line, di_sig_start, total_by_lines, num_long_blocks,
    counted_file_lines)`.
    """
    decl_syntax = syntax[cmd_start + decl_off:cmd_end]
    if "by" not in decl_syntax:
        return None
    di_m = _DEF_OR_INST_HEADER_RE.match(decl_syntax)
    if (
        not di_m
        or _is_meta_decl(di_m[1], cmd_start + decl_off, meta_sections)
    ):
        return None
    di_kind = di_m[2]
    di_name = di_m[3] if di_m[3] not in (None, "where", ":=") else None
    try:
        di_sig_start, di_sig_end = signature_end(decl_syntax)
    except ValueError:
        return None
    is_top_tactic_def = (
        di_kind == "def"
        and decl_syntax[di_sig_start:di_sig_end] == ":="
        and bool(_BY_PREFIX_RE.match(decl_syntax[di_sig_end:]))
    )
    body_syn = decl_syntax[di_sig_end:]
    if is_top_tactic_def or "by" not in body_syn:
        return None
    decl_code = code[cmd_start + decl_off:cmd_end]
    body_code = decl_code[di_sig_end:]
    # Exclude trailing `termination_by` / `decreasing_by` measure & proof clauses while still
    # measuring embedded `by` blocks inside the definition body itself.
    term_m = _RECURSIVE_TERM_RE.search(body_syn)
    if term_m is not None:
        body_syn = body_syn[:term_m.start()]
        body_code = body_code[:term_m.start()]
        if "by" not in body_syn:
            return None
    body_abs_off = cmd_start + decl_off + di_sig_end
    body_start_line = _line_of(starts, body_abs_off)
    line0_col_offset = body_abs_off - starts[body_start_line - 1]
    blocks = _embedded_by_block_lines(
        body_code,
        body_syn,
        line0_col_offset,
    )
    long_blocks = [blk for blk in blocks if len(blk) >= _LONG_INLINE_DEF_BY_MIN_BLOCK_LINES]
    counted_rel_lines = set().union(*long_blocks) if long_blocks else set()
    total_by_lines = len(counted_rel_lines)
    if total_by_lines < _LONG_INLINE_DEF_BY_MIN_LINES:
        return None
    di_line = _line_of(starts, cmd_start + decl_off + di_m.start(2))
    counted_file_lines = [body_start_line + rel_li for rel_li in counted_rel_lines]
    return (
        di_kind,
        di_name,
        di_line,
        di_sig_start,
        total_by_lines,
        len(long_blocks),
        counted_file_lines,
    )


def _base_long_inline_def_by_counts(base_text: str) -> dict[tuple[str, str, str], int]:
    """Return `{decl_key: embedded_by_line_count}` for pre-existing `long-inline-def-by` defs."""
    try:
        code, syntax = masks(base_text)
    except ValueError:
        return {}
    if "by" not in syntax:
        return {}
    starts = _line_starts(base_text)
    boundaries = command_starts(syntax) + [len(syntax)]
    meta_sections = _meta_sections(syntax) if "meta" in syntax else [(0, False)]
    ns_cps = _namespace_checkpoints(syntax)
    counts: dict[tuple[str, str, str], int] = {}
    for cmd_start, cmd_end in zip(boundaries, boundaries[1:]):
        decl_off = _cmd_decl_offset(syntax[cmd_start:cmd_end])
        measured = _measure_long_inline_def_by(
            code, syntax, starts, cmd_start, cmd_end, decl_off, meta_sections
        )
        if measured is None:
            continue
        di_kind, di_name, _di_line, di_sig_start, total_by_lines, _nblk, _lines = measured
        key = _long_inline_def_by_key(
            _namespace_at(cmd_start + decl_off, ns_cps),
            di_kind,
            di_name,
            syntax[cmd_start + decl_off:cmd_end],
            di_sig_start,
        )
        if total_by_lines > counts.get(key, 0):
            counts[key] = total_by_lines
    return counts


def _split_binder(btext: str) -> tuple[list[str], str]:
    """Split a top-level binder `(...)`/`{...}`/`[...]`/`⦃...⦄` into `(names, type_str)` at depth-0 `:`."""
    inner = btext[1:-1].strip()
    if not inner:
        return ([], "")
    depth = 0
    colon_idx: int | None = None
    for idx, ch in enumerate(inner):
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            colon_idx = idx
            break
    if colon_idx is not None:
        names = [tok for tok in _IDENT_RE.findall(inner[:colon_idx]) if tok != "_"]
        return (names, inner[colon_idx + 1:])
    if btext[0] == "[":
        return ([], inner)
    return ([tok for tok in _IDENT_RE.findall(inner) if tok != "_"], "")


def _stmt_binder_names(decl_syntax: str, after_name: int) -> frozenset[str]:
    """Return identifier names introduced by top-level binders before `:` in `decl_syntax`."""
    names: set[str] = set()
    for _, btext in _top_level_binders(decl_syntax, after_name):
        names.update(_split_binder(btext)[0])
    return frozenset(names)


def _square_bracket_matches(text: str) -> dict[int, int]:
    """Map each `[` index in `text` to its matching `]` index in a single O(n) pass."""
    matches: dict[int, int] = {}
    stack: list[int] = []
    for idx, ch in enumerate(text):
        if ch == "[":
            stack.append(idx)
        elif ch == "]" and stack:
            matches[stack.pop()] = idx
    return matches


def _has_upward_contra_opener(body_lines: list[str], start_li: int) -> bool:
    """Whether `body_lines[start_li]` has an enclosing contradiction opener on an earlier line."""
    cur_line = body_lines[start_li]
    raw_ind = _indent_of(cur_line)
    cur_pi = _proof_indent_of(cur_line)
    in_same_branch = not (
        _BRANCH_BOUNDARY_RE.match(cur_line) or _CASE_NEXT_BRANCH_RE.match(cur_line)
    )
    min_ind = cur_pi if in_same_branch else raw_ind
    at_block_top = True
    for k in range(start_li - 1, max(-1, start_li - 16), -1):
        txt = body_lines[k]
        if not txt.strip():
            continue
        k_raw = _indent_of(txt)
        k_pi = _proof_indent_of(txt)
        if at_block_top and _ENDS_WITH_BY_RE.search(txt):
            header_parts = [txt]
            if k_pi >= min_ind:
                for j in range(k - 1, max(-1, k - 7), -1):
                    jtxt = body_lines[j]
                    if not jtxt.strip():
                        continue
                    header_parts.append(jtxt)
                    if _proof_indent_of(jtxt) < min_ind:
                        break
            return bool(_JUNK_CONTRA_HEADER_OPENER_RE.search("\n".join(header_parts)))
        if k_pi > min_ind:
            at_block_top = False
            continue
        if k_pi == min_ind:
            if _JUNK_CONTRA_TACTIC_OPENER_RE.match(txt):
                return True
            if _BRANCH_BOUNDARY_RE.match(txt) or _CASE_NEXT_BRANCH_RE.match(txt):
                min_ind = k_raw
            at_block_top = True
            continue
        if _ENDS_WITH_BY_RE.search(txt):
            return bool(_JUNK_CONTRA_HEADER_OPENER_RE.search(txt))
        if _JUNK_CONTRA_TACTIC_OPENER_RE.match(txt):
            return True
        min_ind = k_raw if (
            _BRANCH_BOUNDARY_RE.match(txt) or _CASE_NEXT_BRANCH_RE.match(txt)
        ) else k_pi
        at_block_top = True
    return False


def _has_enclosing_contra_opener(
    body_lines: list[str],
    body_line_offs: list[int],
    rm_start: int,
    start_li: int,
    line_cache: dict[int, tuple[list[tuple[int, bool]], list[int], bool]],
) -> bool:
    """Whether `body_lines[start_li]` at offset `rm_start` sits inside a contradiction block."""
    cached = line_cache.get(start_li)
    if cached is None:
        line_txt = body_lines[start_li]
        line_off = body_line_offs[start_li]
        by_events: list[tuple[int, bool]] = []
        prev_end = 0
        for bm in _BY_TOKEN_RE.finditer(line_txt):
            semi = line_txt.rfind(";", prev_end, bm.start())
            seg_start = semi + 1 if semi >= 0 else prev_end
            has_hdr = bool(_JUNK_CONTRA_HEADER_OPENER_RE.search(line_txt, seg_start, bm.start()))
            by_events.append((line_off + bm.start(), has_hdr))
            prev_end = bm.end()
        inline_tactics = [
            line_off + m.start() for m in _JUNK_CONTRA_INLINE_TACTIC_RE.finditer(line_txt)
        ]
        upward = _has_upward_contra_opener(body_lines, start_li)
        cached = (by_events, inline_tactics, upward)
        line_cache[start_li] = cached
    by_events, inline_tactics, upward = cached
    bi = bisect.bisect_left(by_events, (rm_start, False)) - 1
    if bi >= 0:
        last_by_pos, has_hdr = by_events[bi]
        ti = bisect.bisect_right(inline_tactics, last_by_pos)
        if ti < len(inline_tactics) and inline_tactics[ti] < rm_start:
            return True
        return has_hdr
    if inline_tactics and inline_tactics[0] < rm_start:
        return True
    return upward


def _is_contradiction_at_rw(
    body_syntax: str,
    body_lines: list[str],
    body_line_offs: list[int],
    rm_start: int,
    at_end: int,
    line_cache: dict[int, tuple[list[tuple[int, bool]], list[int], bool]],
) -> bool:
    """Whether a hypothesis-only `rw`/`simp [...] at <hyps>` immediately discharges a contradiction."""
    start_li = _line_of(body_line_offs, rm_start) - 1
    end_li = _line_of(body_line_offs, at_end) - 1
    if not (0 <= start_li < len(body_lines) and 0 <= end_li < len(body_lines)):
        return False
    eol = body_syntax.find("\n", at_end)
    if eol < 0:
        eol = len(body_syntax)
    semi_m = _JUNK_SEMI_START_RE.match(body_syntax, at_end, eol)
    if semi_m is not None:
        step_start = semi_m.end()
        next_semi = body_syntax.find(";", step_start, eol)
        step_end = next_semi if next_semi >= 0 else eol
        if step_end > step_start and body_syntax[step_end - 1] == "<":
            step_end -= 1
        step_txt = body_syntax[step_start:step_end].strip()
        if _JUNK_CONTRA_DIRECT_RE.search(step_txt):
            return True
        return bool(
            _JUNK_CONTRA_ARITH_RE.match(step_txt)
            and _has_enclosing_contra_opener(
                body_lines, body_line_offs, rm_start, start_li, line_cache
            )
        )
    # Check that only horizontal whitespace remains on this line (without slicing to EOL).
    pos = at_end
    while pos < eol and body_syntax[pos] in " \t\r":
        pos += 1
    if pos < eol:
        return False
    start_pi = _proof_indent_of(body_lines[start_li])
    for nxt in range(end_li + 1, min(len(body_lines), end_li + 6)):
        ntxt = body_lines[nxt]
        if not ntxt.strip():
            continue
        if _proof_indent_of(ntxt) != start_pi:
            return False
        stripped = ntxt.lstrip()
        if _JUNK_CONTRA_DIRECT_RE.search(stripped):
            return True
        return bool(
            _JUNK_CONTRA_ARITH_RE.match(stripped)
            and _has_enclosing_contra_opener(
                body_lines, body_line_offs, rm_start, start_li, line_cache
            )
        )
    return False


def _local_at_rw_spans(
    body_syntax: str, stmt_binders: frozenset[str]
) -> list[tuple[int, int]]:
    """Return `(open_after, close_idx)` spans of `rw`/`simp [...] at <hyps>` (without `⊢`/`*`)
    that rewrite purely local hypotheses or immediately discharge a contradiction."""
    spans: list[tuple[int, int]] = []
    bracket_close: dict[int, int] | None = None
    intro_bindings: list[tuple[int, str]] | None = None
    intro_idx = 0
    prior_intros: set[str] = set()
    body_lines: list[str] | None = None
    body_line_offs: list[int] | None = None
    line_contra_cache: dict[int, tuple[list[tuple[int, bool]], list[int], bool]] = {}
    for rm in _LOCAL_AT_RW_START_RE.finditer(body_syntax):
        if bracket_close is None:
            bracket_close = _square_bracket_matches(body_syntax)
        close_idx = bracket_close.get(rm.end() - 1)
        if close_idx is None:
            continue
        at_m = _LOCAL_AT_CLAUSE_RE.match(body_syntax, close_idx + 1)
        if not at_m:
            continue
        target_str = at_m.group(1).strip()
        if not target_str or "*" in target_str or "⊢" in target_str:
            continue
        tokens = target_str.split()
        if not (tokens and all(_IDENT_RE.fullmatch(tok) for tok in tokens)):
            continue
        if intro_bindings is None:
            intro_bindings = _local_intro_bindings(body_syntax)
        while intro_idx < len(intro_bindings) and intro_bindings[intro_idx][0] < rm.start():
            prior_intros.add(intro_bindings[intro_idx][1])
            intro_idx += 1
        if all(tok not in stmt_binders and tok not in prior_intros for tok in tokens):
            spans.append((rm.end(), close_idx))
            continue
        if body_lines is None:
            body_lines = body_syntax.split("\n")
            body_line_offs = _line_starts(body_syntax)
        assert body_line_offs is not None
        if _is_contradiction_at_rw(
            body_syntax, body_lines, body_line_offs, rm.start(), at_m.end(), line_contra_cache
        ):
            spans.append((rm.end(), close_idx))
    return spans


def _filter_non_local_zero_matches(
    body_syntax: str,
    matches: list[re.Match[str]],
    local_spans: list[tuple[int, int]],
    body_depths: list[int] | None,
) -> tuple[list[re.Match[str]], list[int] | None]:
    """Filter out `_zero` matches at depth 0 inside any `(a, b)` span of `local_spans` in O(n)."""
    if not local_spans or not matches:
        return (matches, body_depths)
    if body_depths is None:
        body_depths = _bracket_depths(body_syntax)
    kept: list[re.Match[str]] = []
    # `local_spans` is ordered by ascending `a`; maintain a stack of active enclosing spans.
    active: list[tuple[int, int, int]] = []
    sp_idx = 0
    n_spans = len(local_spans)
    for m in matches:
        pos = m.start()
        while sp_idx < n_spans and local_spans[sp_idx][0] <= pos:
            a, b = local_spans[sp_idx]
            sp_idx += 1
            if pos < b:
                while active and active[-1][1] <= a:
                    active.pop()
                # Depth immediately inside `[` (at index `a`) is `body_depths[a - 1] + 1`.
                active.append((a, b, body_depths[a - 1] + 1))
        while active and active[-1][1] <= pos:
            active.pop()
        if active and body_depths[pos] == active[-1][2]:
            continue
        kept.append(m)
    return (kept, body_depths)


def _has_nonliteral_div_in_stmt(stmt_syntax: str) -> bool:
    """Whether `stmt_syntax` has a `/` with a non-literal denominator outside `ComputableInPolyTime (fun ...)`."""
    if "/" not in stmt_syntax:
        return False
    cleaned = stmt_syntax
    if "ComputableInPolyTime" in cleaned:
        chars = list(cleaned)
        n = len(cleaned)
        for m in _POLYTIME_FUN_OPEN_RE.finditer(cleaned):
            paren_pos = cleaned.find("(", m.start(), m.end())
            if paren_pos < 0:
                continue
            depth = 0
            i = paren_pos
            while i < n:
                ch = cleaned[i]
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        for j in range(paren_pos, i + 1):
                            if chars[j] != "\n":
                                chars[j] = " "
                        break
                i += 1
        cleaned = "".join(chars)
    for sm in _SLASH_OP_RE.finditer(cleaned):
        if not _NONZERO_LIT_DENOM_RE.match(cleaned[sm.end():]):
            return True
    return False


def _function_extend_has_complex_else(
    cmd_syntax: str, else_start: int, else_end: int
) -> bool:
    """Whether the `else` branch of an `if h : ∃ x, f x = y` is a complex or multi-line block."""
    after = cmd_syntax[else_end:]
    if _FUNCTION_EXTEND_COMPLEX_ELSE_RE.match(after):
        return True
    nl = after.find("\n")
    same_line_rest = after if nl < 0 else after[:nl]
    if same_line_rest.strip():
        return False
    if nl < 0:
        return False
    else_line_start = cmd_syntax.rfind("\n", 0, else_start) + 1
    else_indent = _indent_of(cmd_syntax[else_line_start:else_end])
    indented_nonblank = 0
    for ln in after[nl + 1:].split("\n"):
        if not ln.strip():
            continue
        if _indent_of(ln) <= else_indent:
            break
        indented_nonblank += 1
        if indented_nonblank >= 2:
            return True
    return False


def _has_mono_type_reason(raw_lines: list[str], cmd_first_line: int, binder_line: int) -> bool:
    """Whether `-- mono-type: <reason>` annotates the declaration, binder, or attached header block.

    Walks upward past attached `--` comments, `@[...]` attribute lines, and `/-- ... -/` / `/- ... -/`
    block comments directly preceding the declaration (stopping at blank lines or other commands).
    """
    for ln_no in range(max(1, cmd_first_line), min(len(raw_lines), binder_line) + 1):
        if _MONO_TYPE_REASON_RE.search(raw_lines[ln_no - 1]):
            return True
    i = cmd_first_line - 2
    in_block_comment = False
    while i >= 0:
        s = raw_lines[i].strip()
        if in_block_comment:
            if s.startswith("/-"):
                in_block_comment = False
            i -= 1
            continue
        if not s:
            break
        if s.startswith("--"):
            if _MONO_TYPE_REASON_RE.search(raw_lines[i]):
                return True
            i -= 1
            continue
        if s.startswith("@["):
            if _MONO_TYPE_REASON_RE.search(raw_lines[i]):
                return True
            i -= 1
            continue
        if s.endswith("-/"):
            if not s.startswith("/-"):
                in_block_comment = True
            i -= 1
            continue
        break
    return False


def _mono_type_dep_pinned_vars(text: str) -> set[str]:
    """Return binder variable names referenced in dependent `... → Type` clauses of `text`."""
    pinned: set[str] = set()
    for m in _MONO_TYPE_DEP_ARROW_RE.finditer(text):
        start = max(0, m.start() - 80)
        pre = text[start:m.start()]
        colon = pre.rfind(":")
        seg = pre[colon + 1:] if colon >= 0 else pre
        pinned.update(_IDENT_RE.findall(seg))
    return pinned


def _mono_type_scalar_vars(binders: list[tuple[int, str]]) -> set[str]:
    """Return type variables carrying algebraic scalar/module typeclasses in `binders`."""
    out: set[str] = set()
    for _, bt in binders:
        s = bt.strip()
        if not (len(s) >= 2 and s[0] == "[" and s[-1] == "]"):
            continue
        parts = s[1:-1].split()
        if len(parts) == 2 and parts[0] in _MONO_TYPE_UNARY_SCALAR_TCS:
            if _IDENT_RE.fullmatch(parts[1]):
                out.add(parts[1])
        elif len(parts) >= 3 and parts[0] == "Module":
            if _IDENT_RE.fullmatch(parts[-1]):
                out.add(parts[-1])
    return out


def _scope_end_for_positions(syntax: str, positions: list[int]) -> list[int]:
    """Return closing `end` offset (or `len(syntax)`) of the innermost scope at each sorted pos."""
    if not positions:
        return []
    events: list[tuple[int, str, str | None]] = [
        (m.start(), m[2], m[3]) for m in _SCOPE_PUBLIC_RE.finditer(syntax)
    ]
    if "mutual" in syntax:
        for m in re.finditer(r"(?<![A-Za-z0-9_'])in[ \t]+mutual(?![A-Za-z0-9_'])", syntax):
            events.append((m.start(), "mutual", None))
        events.sort(key=lambda e: e[0])
    n_ev = len(events)
    close_off: list[int] = [len(syntax)] * n_ev
    stack: list[int] = []
    mutual_depth = 0
    for idx, (pos, kind, name) in enumerate(events):
        if kind == "mutual":
            mutual_depth += 1
            continue
        if kind == "end":
            if name is None and mutual_depth > 0:
                mutual_depth -= 1
                continue
            comps = len(name.split(".")) if name else 1
            for _ in range(min(comps, len(stack))):
                close_off[stack.pop()] = pos
        else:
            comps = len(name.split(".")) if name else 1
            stack.extend([idx] * comps)
    out: list[int] = []
    ev_i = 0
    active: list[int] = []
    mutual_depth = 0
    for p in positions:
        while ev_i < n_ev and events[ev_i][0] <= p:
            _, kind, name = events[ev_i]
            if kind == "mutual":
                mutual_depth += 1
            elif kind == "end":
                if name is None and mutual_depth > 0:
                    mutual_depth -= 1
                else:
                    comps = len(name.split(".")) if name else 1
                    del active[max(0, len(active) - comps):]
            else:
                comps = len(name.split(".")) if name else 1
                active.extend([close_off[ev_i]] * comps)
            ev_i += 1
        out.append(active[-1] if active else len(syntax))
    return out


def _has_offset_in_range(sorted_offs: list[int], lo: int, hi: int) -> bool:
    """Whether any offset in sorted `sorted_offs` lies in `[lo, hi)`."""
    if not sorted_offs:
        return False
    idx = bisect.bisect_left(sorted_offs, lo)
    return idx < len(sorted_offs) and sorted_offs[idx] < hi


# --- Import-closure computation -----------------------------------------------------------------

def _module_to_path(mod: str) -> str:
    return mod.replace(".", "/") + ".lean"


def _compute_import_closure_from_texts(
    roots: tuple[str, ...],
    read_file: object,
) -> frozenset[str]:
    """Compute transitive `CslibFrontier.*` import closure starting from repo-relative `roots`."""
    visited: set[str] = set()
    stack: list[str] = list(roots)
    while stack:
        rel = stack.pop()
        if rel in visited:
            continue
        visited.add(rel)
        text = read_file(rel)  # type: ignore[operator]
        if not text:
            continue
        for m in _CSLIB_IMPORT_RE.finditer(text):
            dep = _module_to_path(m.group(1))
            if dep not in visited:
                stack.append(dep)
    return frozenset(visited)


def _compute_exemptions(
    root: Path,
    head_commit: str | None = None,
    preloaded: dict[str, str] | None = None,
) -> ClosureExemptions:
    """Compute import-closure exemptions so notices never suggest import cycles."""
    cache: dict[str, str | None] = {}
    if preloaded is not None:
        def read_text(rel: str) -> str | None:
            return preloaded.get(rel)
    elif head_commit is not None:
        # Batch-BFS per frontier wave via `git cat-file --batch`.
        def closure_at_commit(roots: tuple[str, ...]) -> frozenset[str]:
            visited: set[str] = set()
            frontier: list[str] = list(roots)
            while frontier:
                to_fetch = [p for p in frontier if p not in visited]
                if not to_fetch:
                    break
                visited.update(to_fetch)
                uncached = [p for p in to_fetch if p not in cache]
                if uncached:
                    fetched = _batch_read_commit_files(root, head_commit, uncached)
                    for p in uncached:
                        cache[p] = fetched.get(p)
                next_frontier: list[str] = []
                for p in to_fetch:
                    txt = cache.get(p)
                    if not txt:
                        continue
                    for m in _CSLIB_IMPORT_RE.finditer(txt):
                        dep = _module_to_path(m.group(1))
                        if dep not in visited:
                            next_frontier.append(dep)
                frontier = next_frontier
            return frozenset(visited)

        return ClosureExemptions(
            polytime=closure_at_commit(_POLYTIME_CLOSURE_ROOTS),
            pmf_swap=closure_at_commit(_PMF_SWAP_CLOSURE_ROOTS),
            pmf_norm=closure_at_commit(_PMF_NORM_CLOSURE_ROOTS),
            finset_card=closure_at_commit(_FINSET_CARD_CLOSURE_ROOTS),
            cast_linarith=closure_at_commit(_CAST_LINARITH_CLOSURE_ROOTS),
            update_simp=closure_at_commit(_UPDATE_SIMP_CLOSURE_ROOTS),
            enc_len=closure_at_commit(_ENC_LEN_CLOSURE_ROOTS),
            supp_cases=closure_at_commit(_SUPP_CASES_CLOSURE_ROOTS),
            wram_omega=closure_at_commit(_WRAM_OMEGA_CLOSURE_ROOTS),
            fits=closure_at_commit(_FITS_CLOSURE_ROOTS),
            realize_ppt=closure_at_commit(_REALIZE_PPT_CLOSURE_ROOTS),
            negligible=closure_at_commit(_NEGLIGIBLE_CLOSURE_ROOTS),
            ennreal_to_real=closure_at_commit(_ENNREAL_TO_REAL_CLOSURE_ROOTS),
            game_hop=closure_at_commit(_GAME_HOP_CLOSURE_ROOTS),
            logspace=closure_at_commit(_LOGSPACE_CLOSURE_ROOTS),
            space=closure_at_commit(_SPACE_CLOSURE_ROOTS),
            stride_omega=closure_at_commit(_STRIDE_OMEGA_CLOSURE_ROOTS),
            growth_poly=closure_at_commit(_GROWTH_POLY_CLOSURE_ROOTS),
            valid_prog=closure_at_commit(_VALID_PROG_CLOSURE_ROOTS),
            circuit_bound=closure_at_commit(_CIRCUIT_BOUND_CLOSURE_ROOTS),
            fin_index=closure_at_commit(_FIN_INDEX_CLOSURE_ROOTS),
            ennreal_to_nnreal=closure_at_commit(_ENNREAL_TO_NNREAL_CLOSURE_ROOTS),
            total_degree=closure_at_commit(_TOTAL_DEGREE_CLOSURE_ROOTS),
            uniform_relabel=closure_at_commit(_UNIFORM_RELABEL_CLOSURE_ROOTS),
            wram_framed_triple=closure_at_commit(_WRAM_FRAMED_TRIPLE_CLOSURE_ROOTS),
            wram_call=closure_at_commit(_WRAM_CALL_CLOSURE_ROOTS),
            wram_fold=closure_at_commit(_WRAM_FOLD_CLOSURE_ROOTS),
        )
    else:
        def read_text(rel: str) -> str | None:
            if rel in cache:
                return cache[rel]
            p = root / rel
            if p.is_file():
                try:
                    cache[rel] = p.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    cache[rel] = None
            else:
                cache[rel] = None
            return cache[rel]

    return ClosureExemptions(
        polytime=_compute_import_closure_from_texts(_POLYTIME_CLOSURE_ROOTS, read_text),
        pmf_swap=_compute_import_closure_from_texts(_PMF_SWAP_CLOSURE_ROOTS, read_text),
        pmf_norm=_compute_import_closure_from_texts(_PMF_NORM_CLOSURE_ROOTS, read_text),
        finset_card=_compute_import_closure_from_texts(_FINSET_CARD_CLOSURE_ROOTS, read_text),
        cast_linarith=_compute_import_closure_from_texts(_CAST_LINARITH_CLOSURE_ROOTS, read_text),
        update_simp=_compute_import_closure_from_texts(_UPDATE_SIMP_CLOSURE_ROOTS, read_text),
        enc_len=_compute_import_closure_from_texts(_ENC_LEN_CLOSURE_ROOTS, read_text),
        supp_cases=_compute_import_closure_from_texts(_SUPP_CASES_CLOSURE_ROOTS, read_text),
        wram_omega=_compute_import_closure_from_texts(_WRAM_OMEGA_CLOSURE_ROOTS, read_text),
        fits=_compute_import_closure_from_texts(_FITS_CLOSURE_ROOTS, read_text),
        realize_ppt=_compute_import_closure_from_texts(_REALIZE_PPT_CLOSURE_ROOTS, read_text),
        negligible=_compute_import_closure_from_texts(_NEGLIGIBLE_CLOSURE_ROOTS, read_text),
        ennreal_to_real=_compute_import_closure_from_texts(
            _ENNREAL_TO_REAL_CLOSURE_ROOTS, read_text
        ),
        game_hop=_compute_import_closure_from_texts(_GAME_HOP_CLOSURE_ROOTS, read_text),
        logspace=_compute_import_closure_from_texts(_LOGSPACE_CLOSURE_ROOTS, read_text),
        space=_compute_import_closure_from_texts(_SPACE_CLOSURE_ROOTS, read_text),
        stride_omega=_compute_import_closure_from_texts(_STRIDE_OMEGA_CLOSURE_ROOTS, read_text),
        growth_poly=_compute_import_closure_from_texts(_GROWTH_POLY_CLOSURE_ROOTS, read_text),
        valid_prog=_compute_import_closure_from_texts(_VALID_PROG_CLOSURE_ROOTS, read_text),
        circuit_bound=_compute_import_closure_from_texts(_CIRCUIT_BOUND_CLOSURE_ROOTS, read_text),
        fin_index=_compute_import_closure_from_texts(_FIN_INDEX_CLOSURE_ROOTS, read_text),
        ennreal_to_nnreal=_compute_import_closure_from_texts(
            _ENNREAL_TO_NNREAL_CLOSURE_ROOTS, read_text
        ),
        total_degree=_compute_import_closure_from_texts(_TOTAL_DEGREE_CLOSURE_ROOTS, read_text),
        uniform_relabel=_compute_import_closure_from_texts(
            _UNIFORM_RELABEL_CLOSURE_ROOTS, read_text
        ),
        wram_framed_triple=_compute_import_closure_from_texts(
            _WRAM_FRAMED_TRIPLE_CLOSURE_ROOTS, read_text
        ),
        wram_call=_compute_import_closure_from_texts(_WRAM_CALL_CLOSURE_ROOTS, read_text),
        wram_fold=_compute_import_closure_from_texts(_WRAM_FOLD_CLOSURE_ROOTS, read_text),
    )


@lru_cache(maxsize=1)
def _default_exemptions() -> ClosureExemptions:
    return _compute_exemptions(ROOT)


# --- Scanner ------------------------------------------------------------------------------------

def scan_file(
    rel_path: str,
    text: str,
    changed_ranges: list[tuple[int, int]] | None = None,
    *,
    exemptions: ClosureExemptions | None = None,
    incomplete: list[str] | None = None,
    base_text: str | None = None,
) -> list[Finding]:
    """Scan one Lean file under `CslibFrontier/` for tactic-adoption and hygiene anti-patterns.

    When `masks(text)` fails (e.g., an unclosed block comment), records an incomplete-coverage
    entry in `incomplete` (if provided) and returns `[]`, or re-raises `ValueError` if `incomplete`
    is `None` so callers never mistake an unparsed file for a clean scan.
    """
    try:
        code, syntax = masks(text)
    except ValueError as err:
        if incomplete is not None:
            incomplete.append(f"{rel_path}: could not mask comments/strings ({err})")
            return []
        raise

    ex = exemptions if exemptions is not None else _default_exemptions()
    findings: list[Finding] = []
    starts = _line_starts(text)
    raw_lines = text.splitlines()
    syntax_lines = syntax.splitlines()
    scope_index: _LineScopeIndex | None = None

    def _get_scope_index() -> _LineScopeIndex:
        nonlocal scope_index
        if scope_index is None:
            scope_index = _build_line_scope_index(syntax_lines)
        return scope_index

    boundaries = command_starts(syntax) + [len(syntax)]
    cmd_spans = list(zip(boundaries, boundaries[1:]))

    # 1. polytime-bypass (per theorem/lemma; invoking the tactic elsewhere in the file does not mask)
    if (
        rel_path not in ex.polytime
        and not rel_path.startswith(_POLYTIME_EXEMPT_PREFIXES)
        and "ComputableInPolyTime" in syntax
    ):
        poly_decls = _polytime_decl_calls(syntax, starts, cmd_spans, changed_ranges)
        if poly_decls:
            has_poly_import = bool(_POLYTIME_IMPORT_RE.search(syntax))
            has_file_poly_tactic = _has_polytime_tactic_call(syntax, cmd_spans)
            for decl_name, poly_lines, used_unqualified in poly_decls:
                detail = (
                    "`ComputableInPolyTime` combinator"
                    if used_unqualified
                    else "`ComputableInPolyTime.{comp,prod,fst,snd,unary_*,binary_*,bool_*}`"
                )
                if has_poly_import and not has_file_poly_tactic:
                    poly_msg = (
                        f"`{decl_name}` has {len(poly_lines)} manual {detail} calls added "
                        "(`CslibFrontier.Tactic.{PolyTime,PPT,RealizePPT}` is imported, but "
                        "`polytime`/`ppt`/`realize_ppt` is never invoked); consider "
                        "`polytime` / `ppt` / `realize_ppt`."
                    )
                elif has_file_poly_tactic:
                    poly_msg = (
                        f"`{decl_name}` has {len(poly_lines)} manual {detail} calls added "
                        "without invoking `polytime`/`ppt`/`realize_ppt` in this declaration; "
                        "consider `polytime` / `ppt` / `realize_ppt`."
                    )
                else:
                    poly_msg = (
                        f"`{decl_name}` has {len(poly_lines)} manual {detail} calls added "
                        "without invoking `polytime`/`ppt`/`realize_ppt` (from "
                        "`CslibFrontier.Tactic.{PolyTime,PPT,RealizePPT}`); consider "
                        "`polytime` / `ppt` / `realize_ppt`."
                    )
                findings.append(Finding(
                    rule="polytime-bypass",
                    path=rel_path,
                    line=poly_lines[0],
                    message=poly_msg,
                ))

    # 17. realize-ppt-bypass (per theorem/lemma; invoking `realize_ppt` elsewhere does not mask)
    is_tactic_file = rel_path.startswith("CslibFrontier/Tactic/")
    if (
        not is_tactic_file
        and rel_path not in ex.realize_ppt
        and _PPT_CTX_RE.search(syntax)
    ):
        ppt_decls = _realize_ppt_decl_calls(syntax, starts, cmd_spans, changed_ranges)
        if ppt_decls:
            has_ppt_import = bool(_REALIZE_PPT_IMPORT_RE.search(syntax))
            has_file_ppt_tactic = _has_realize_ppt_call(syntax, cmd_spans)
            for decl_name, ppt_lines in ppt_decls:
                count_desc = f"`{decl_name}` has {len(ppt_lines)} manual PPT combinator calls added"
                if has_ppt_import and not has_file_ppt_tactic:
                    ppt_msg = (
                        f"{count_desc} (`CslibFrontier.Tactic.RealizePPT` is imported, but "
                        "`realize_ppt` is never invoked); consider `realize_ppt`."
                    )
                elif has_file_ppt_tactic:
                    ppt_msg = (
                        f"{count_desc} without invoking `realize_ppt` in this declaration; "
                        "consider `realize_ppt`."
                    )
                else:
                    ppt_msg = (
                        f"{count_desc} without invoking `realize_ppt` (from "
                        "`CslibFrontier.Tactic.RealizePPT`); consider `realize_ppt`."
                    )
                findings.append(Finding(
                    rule="realize-ppt-bypass",
                    path=rel_path,
                    line=ppt_lines[0],
                    message=ppt_msg,
                ))

    # 21. logspace-bypass (per theorem/lemma: `logspace` for `ComputableInLogSpace`,
    # `space` for `ComputableInSpace`)
    if (
        rel_path not in ex.logspace
        and not rel_path.startswith(_LOGSPACE_EXEMPT_PREFIXES)
        and "ComputableInLogSpace." in syntax
    ):
        ls_decls = _logspace_decl_calls(syntax, starts, cmd_spans, changed_ranges)
        if ls_decls:
            has_ls_import = bool(_LS_IMPORT_RE.search(syntax))
            has_file_ls_tactic = _has_tactic_call(
                syntax, cmd_spans, ("logspace",), _LS_TACTIC_CALL_RE
            )
            for decl_name, ls_lines in ls_decls:
                if has_ls_import and not has_file_ls_tactic:
                    ls_msg = (
                        f"`{decl_name}` has {len(ls_lines)} manual `ComputableInLogSpace` "
                        "combinator calls added (`CslibFrontier.Tactic.LogSpace` is imported, "
                        "but `logspace` is never invoked); consider `logspace`."
                    )
                elif has_file_ls_tactic:
                    ls_msg = (
                        f"`{decl_name}` has {len(ls_lines)} manual `ComputableInLogSpace` "
                        "combinator calls added without invoking `logspace` in this declaration; "
                        "consider `logspace`."
                    )
                else:
                    ls_msg = (
                        f"`{decl_name}` has {len(ls_lines)} manual `ComputableInLogSpace` "
                        "combinator calls added without invoking `logspace` (from "
                        "`CslibFrontier.Tactic.LogSpace`); consider `logspace`."
                    )
                findings.append(Finding(
                    rule="logspace-bypass",
                    path=rel_path,
                    line=ls_lines[0],
                    message=ls_msg,
                ))

    if (
        rel_path not in ex.space
        and not rel_path.startswith(_SPACE_EXEMPT_PREFIXES)
        and "ComputableInSpace" in syntax
        and ("budget_" in syntax or "ComputableInSpace." in syntax)
    ):
        sp_decls = _space_decl_calls(syntax, starts, cmd_spans, changed_ranges)
        if sp_decls:
            has_sp_import = bool(_SP_IMPORT_RE.search(syntax))
            has_file_sp_tactic = _has_tactic_call(
                syntax, cmd_spans, ("space",), _SP_TACTIC_CALL_RE
            )
            for decl_name, sp_lines in sp_decls:
                if has_sp_import and not has_file_sp_tactic:
                    sp_msg = (
                        f"`{decl_name}` has {len(sp_lines)} manual `ComputableInSpace` / "
                        "`budget_*` combinator calls added (`CslibFrontier.Tactic.Space` is "
                        "imported, but `space` is never invoked); consider `space`."
                    )
                elif has_file_sp_tactic:
                    sp_msg = (
                        f"`{decl_name}` has {len(sp_lines)} manual `ComputableInSpace` / "
                        "`budget_*` combinator calls added without invoking `space` in this "
                        "declaration; consider `space`."
                    )
                else:
                    sp_msg = (
                        f"`{decl_name}` has {len(sp_lines)} manual `ComputableInSpace` / "
                        "`budget_*` combinator calls added without invoking `space` (from "
                        "`CslibFrontier.Tactic.Space`); consider `space`."
                    )
                findings.append(Finding(
                    rule="logspace-bypass",
                    path=rel_path,
                    line=sp_lines[0],
                    message=sp_msg,
                ))

    # 8. added-import-all (only when no adjacent comment or module-docstring reason is present)
    import_all_matches = list(_IMPORT_ALL_RE.finditer(syntax))
    if import_all_matches:
        all_import_all_mods = [m.group(1) for m in import_all_matches]
        mod_doc = _extract_module_docstrings(text, boundaries[0])
        for m in import_all_matches:
            line_no = _line_of(starts, m.start())
            mod = m.group(1)
            if (
                _line_in_ranges(line_no, changed_ranges)
                and not _has_adjacent_import_all_reason(raw_lines, line_no)
                and not _module_docstring_explains_import_all(mod_doc, mod, all_import_all_mods)
            ):
                if mod.startswith("CslibFrontier."):
                    msg = (
                        f"`import all {mod}` has no reason in a comment beside the import or in "
                        "the module docstring; per `CONTRIBUTING.md`, prefer a public lemma or "
                        "`@[expose]` on the needed definition, or add a one-sentence reason "
                        "(beside the import or in the module docstring) naming the private lemmas "
                        f"or unexposed bodies read (private/body edits in `{mod}` rebuild this "
                        f"client and `check_dead_code.py` exempts `{mod}`'s private declarations)."
                    )
                else:
                    msg = (
                        f"`import all {mod}` has no reason in a comment beside the import or in "
                        "the module docstring; per `CONTRIBUTING.md`, add a one-sentence reason "
                        "(beside the import or in the module docstring) naming the private lemmas "
                        f"or unexposed bodies read from `{mod}`."
                    )
                findings.append(Finding(
                    rule="added-import-all",
                    path=rel_path,
                    line=line_no,
                    message=msg,
                ))

    # 12. public-tactic-import
    if (
        "/Tactic/" not in rel_path
        and ("Mathlib.Tactic." in syntax or "CslibFrontier.Tactic." in syntax)
        and "public" in syntax
        and not _SHAKE_KEEP_ALL_RE.search(text)
        and not _PUBLIC_TACTIC_DEF_RE.search(syntax)
    ):
        for m in _PUBLIC_TACTIC_IMPORT_RE.finditer(syntax):
            line_no = _line_of(starts, m.start())
            if not _line_in_ranges(line_no, changed_ranges):
                continue
            if _SHAKE_KEEP_LINE_RE.search(raw_lines[line_no - 1]):
                continue
            mod = m.group(1)
            init_mod = _CSLIB_TACTIC_INIT_COMPANION.get(mod)
            if mod == "Mathlib.Tactic.DeriveFintype":
                msg = (
                    f"`public import {mod}` re-exports a pure deriving tactic into the public "
                    f"module interface; demote to plain `import {mod}` (adding "
                    "`public import Mathlib.Data.Fintype.Defs` if `Fintype` is not already "
                    "publicly imported, or add `-- shake: keep` if re-export is intentional; "
                    "`policy/build-and-files.md`)."
                )
            elif init_mod is not None:
                msg = (
                    f"`public import {mod}` re-exports a pure proof tactic into the public "
                    f"module interface; demote to plain `import {mod}` (using "
                    f"`public import {init_mod}` only if a public declaration registers its "
                    "attribute/simp set, or add `-- shake: keep` if re-export is intentional; "
                    "`policy/build-and-files.md`)."
                )
            else:
                msg = (
                    f"`public import {mod}` re-exports a pure proof/deriving tactic into the "
                    f"public module interface; demote to plain `import {mod}` (or add "
                    "`-- shake: keep` if re-export is intentional; `policy/build-and-files.md`)."
                )
            findings.append(Finding(
                rule="public-tactic-import",
                path=rel_path,
                line=line_no,
                message=msg,
            ))

    # Per-command checks (2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20)
    check_cast_linarith = rel_path not in ex.cast_linarith
    check_pmf_swap = rel_path not in ex.pmf_swap
    check_pmf_norm = rel_path not in ex.pmf_norm
    check_finset_card = rel_path not in ex.finset_card
    check_update_simp = (
        not is_tactic_file
        and rel_path not in ex.update_simp
        and "Function.update_" in syntax
    )
    check_enc_len = (
        not is_tactic_file
        and rel_path not in ex.enc_len
        and ("omega" in syntax or "lia" in syntax or "linarith" in syntax)
        and any(tok in syntax for tok in _ENC_LEN_PREGATE_TOKS)
    )
    check_supp_cases = (
        not is_tactic_file
        and rel_path not in ex.supp_cases
        and ("mem_support_" in syntax or "mem_supportWith_" in syntax)
    )
    is_wram_file = "WordRAM" in rel_path or bool(_WRAM_WORD_FILE_RE.search(syntax))
    local_wram_arith = (
        _local_wram_arith_names(syntax)
        if not is_tactic_file and rel_path not in ex.wram_omega
        else frozenset()
    )
    check_wram_omega = (
        not is_tactic_file
        and rel_path not in ex.wram_omega
        and "omega" in syntax
        and ("unfold" in syntax or "dsimp" in syntax or "simp" in syntax)
        and (is_wram_file or bool(local_wram_arith))
    )
    check_fits_suggest = rel_path not in ex.fits
    check_negligible = (
        not is_tactic_file
        and rel_path not in ex.negligible
        and not rel_path.startswith("CslibFrontier/Crypto/Negligible")
        and ("Negligible" in syntax or "negligible_" in syntax)
    )
    has_neg_import = bool(_NEG_IMPORT_RE.search(syntax)) if check_negligible else False
    has_file_neg_tactic: bool | None = None
    check_ennreal_to_real = (
        not is_tactic_file
        and rel_path not in ex.ennreal_to_real
        and "ENNReal." in syntax
    )
    check_game_hop = (
        not is_tactic_file
        and rel_path not in ex.game_hop
        and ("advantage_" in syntax or "CloseTo." in syntax)
    )
    check_fits_bypass = (
        not is_tactic_file
        and rel_path not in ex.fits
        and "Fits" in syntax
        and "of_le" in syntax
    )
    check_stride_omega = (
        not is_tactic_file
        and rel_path not in ex.stride_omega
        and "WordRAM" in rel_path
        and "Nat." in syntax
    )
    check_growth_poly = (
        not is_tactic_file
        and rel_path not in ex.growth_poly
        and not rel_path.startswith(_GROWTH_POLY_EXEMPT_PREFIXES)
        and "PolyBounded." in syntax
        and not _has_tactic_call(syntax, cmd_spans, ("growth_poly",), _GP_TACTIC_CALL_RE)
    )
    has_gp_import = bool(_GP_IMPORT_RE.search(syntax)) if check_growth_poly else False
    check_compute_degree = (
        not is_tactic_file
        and ("natDegree_" in syntax or "degree_" in syntax)
        and bool(_UNIV_POLY_FILE_RE.search(syntax))
    )
    check_valid_prog = (
        not is_tactic_file
        and rel_path not in ex.valid_prog
        and (
            "memoryCost_" in syntax
            or "ValidProg." in syntax
            or "validProg_" in syntax
        )
        and not _has_tactic_call(syntax, cmd_spans, ("valid_prog", "prog_cost"), _VP_TACTIC_CALL_RE)
    )
    has_vp_import = bool(_VP_IMPORT_RE.search(syntax)) if check_valid_prog else False
    check_circuit_bound = (
        not is_tactic_file
        and rel_path not in ex.circuit_bound
        and ("depth_" in syntax or "depthWith_" in syntax or "size_" in syntax)
    )
    check_fin_index = (
        not is_tactic_file
        and rel_path not in ex.fin_index
        and "Fin." in syntax
        and "omega" in syntax
    )
    has_fin_index_import = (
        bool(_FIN_INDEX_IMPORT_RE.search(syntax)) if check_fin_index else False
    )
    has_file_fin_index_tactic: bool | None = None
    check_ennreal_to_nnreal = (
        not is_tactic_file
        and rel_path not in ex.ennreal_to_nnreal
        and "ENNReal." in syntax
        and "toNNReal" in syntax
    )
    check_total_degree = (
        not is_tactic_file
        and rel_path not in ex.total_degree
        and "MvPolynomial" in syntax
        and "totalDegree_" in syntax
    )
    check_uniform_relabel = (
        not is_tactic_file
        and rel_path not in ex.uniform_relabel
        and ("uniformOfFintype_" in syntax or "PMF.bind_const" in syntax)
    )
    is_wram_signed = rel_path.startswith("CslibFrontier/Computability/WordRAM/Signed/")
    check_wram_framed_triple = (
        not is_tactic_file
        and "WordRAM" in rel_path
        and not is_wram_signed
        and rel_path not in ex.wram_framed_triple
        and "FramedTriple." in syntax
    )
    check_wram_call = (
        not is_tactic_file
        and "WordRAM" in rel_path
        and not is_wram_signed
        and rel_path not in ex.wram_call
        and ("WP." in syntax or "rename_post" in syntax)
    )
    check_wram_fold = (
        not is_tactic_file
        and "WordRAM" in rel_path
        and not is_wram_signed
        and rel_path not in ex.wram_fold
        and "loop_iter" in syntax
        and "loop_exit" in syntax
    )
    check_wram_framed = check_wram_framed_triple or check_wram_call or check_wram_fold
    check_framed_triple_unpack = (
        not is_tactic_file
        and rel_path not in ex.wram_framed_triple
        and "framedTriple_iff" in syntax
        and "FramedTriple" in syntax
    )
    check_mono_type = rel_path.startswith("CslibFrontier/Foundations/")
    if check_mono_type:
        file_has_mono_ctor = bool(_MONO_TYPE_FILE_CTOR_RE.search(syntax))
        mono_party_offs = [m.start() for m in _MONO_TYPE_PINNED_PARTY_RE.finditer(syntax)]
        mono_sec_pin_offs = [m.start() for m in _MONO_TYPE_VAR_SEC_PIN_RE.finditer(syntax)]
        var_sec_ends: dict[int, int] | None = None
    else:
        file_has_mono_ctor = False
        mono_party_offs = []
        mono_sec_pin_offs = []
        var_sec_ends = None
    check_junk_boundary = (
        "log_zero" in syntax or "logb_zero" in syntax or "div_zero" in syntax
    )
    need_pub_visibility = check_mono_type or check_junk_boundary
    has_module = bool(_MODULE_HEADER_RE.search(syntax)) if need_pub_visibility else False
    pub_sections = _public_sections(syntax) if need_pub_visibility else []
    meta_sections = _meta_sections(syntax) if "meta" in syntax else [(0, False)]
    ns_cps: list[tuple[int, str]] | None = None
    base_by_counts: dict[tuple[str, str, str], int] | None = None

    for cmd_start, cmd_end in cmd_spans:
        cmd_syntax = syntax[cmd_start:cmd_end]
        cmd_first_line = _line_of(starts, cmd_start)
        cmd_last_line = _line_of(starts, max(cmd_start, cmd_end - 1))
        cmd_touched = _span_in_ranges(cmd_first_line, cmd_last_line, changed_ranges)

        if not cmd_touched:
            continue

        # 2. cast-linarith-bypass
        if (
            check_cast_linarith
            and ("exact_mod_cast" in cmd_syntax or "push_cast" in cmd_syntax)
            and "linarith" in cmd_syntax
            and _FIELD_HINT_RE.search(cmd_syntax)
        ):
            cmd_lines = cmd_syntax.split("\n")
            nonblank: list[tuple[int, str]] = [
                (cmd_first_line + idx, ln)
                for idx, ln in enumerate(cmd_lines)
                if ln.strip()
            ]
            field_vars = frozenset(_FIELD_VAR_RE.findall(cmd_syntax))
            used_triggers: set[int] = set()
            for nb_idx, (ln_no, ln_text) in enumerate(nonblank):
                lin_m = _LINARITH_RE.search(ln_text)
                if not lin_m:
                    continue
                tactic_used = lin_m.group(1)
                suggestion = "cast_nlinarith" if tactic_used == "nlinarith" else "cast_linarith"
                before_lin = ln_text[:lin_m.start()]
                lin_proof_indent = _proof_indent_of(ln_text)
                # Same-line `push_cast ...; (n)linarith` or `push_cast <;> (n)linarith`
                # (no `push_cast [...]`, no `field_simp`, no intervening tactic between `push_cast`
                # and `(n)linarith`, and not inside a non-field `have`/`calc` block).
                same_push_matches = list(_PUSH_CAST_RE.finditer(before_lin))
                same_push_m = same_push_matches[-1] if same_push_matches else None
                if (
                    ";" in before_lin
                    and same_push_m
                    and _PUSH_CAST_TO_LIN_RE.match(before_lin[same_push_m.end():])
                    and not _PUSH_CAST_ARGS_RE.search(before_lin[same_push_m.start():])
                    and not _FIELD_SIMP_RE.search(before_lin)
                    and not _NONFIELD_CAST_RE.search(before_lin)
                    and not _has_nonfield_enclosing_by_header(
                        nonblank, nb_idx, lin_proof_indent, field_vars
                    )
                    and _line_in_ranges(ln_no, changed_ranges)
                ):
                    findings.append(Finding(
                        rule="cast-linarith-bypass",
                        path=rel_path,
                        line=ln_no,
                        message=(
                            f"`push_cast` immediately before `{tactic_used}`; consider "
                            f"`{suggestion}` from `CslibFrontier.Tactic.LinarithCast`."
                        ),
                    ))
                    used_triggers.add(ln_no)
                    continue
                if _FIELD_SIMP_RE.search(before_lin):
                    continue
                # Immediately preceding non-blank line has `push_cast` (without `[...]`) at
                # matching proof indentation and without a trailing closing tactic, followed by a
                # standalone `(n)linarith` (or `constructor <;> (n)linarith`) in the same branch.
                if nb_idx > 0 and _STANDALONE_LINARITH_RE.match(ln_text):
                    prev_no, prev_text = nonblank[nb_idx - 1]
                    prev_push_m = _PUSH_CAST_RE.search(prev_text)
                    if (
                        prev_no not in used_triggers
                        and prev_push_m
                        and _proof_indent_of(prev_text) == lin_proof_indent
                        and not _PUSH_CAST_ARGS_RE.search(prev_text)
                        and not _LINARITH_RE.search(prev_text)
                        and not _NONFIELD_CAST_RE.search(prev_text)
                        and not _FIELD_SIMP_RE.search(prev_text)
                        and not _PUSH_CAST_CLOSING_RE.search(prev_text[prev_push_m.end():])
                        and not _has_nonfield_enclosing_by_header(
                            nonblank, nb_idx - 1, lin_proof_indent, field_vars
                        )
                        and (
                            _line_in_ranges(prev_no, changed_ranges)
                            or _line_in_ranges(ln_no, changed_ranges)
                        )
                    ):
                        findings.append(Finding(
                            rule="cast-linarith-bypass",
                            path=rel_path,
                            line=prev_no,
                            message=(
                                f"`push_cast` immediately before `{tactic_used}` (line {ln_no}); "
                                f"consider `{suggestion}` from `CslibFrontier.Tactic.LinarithCast`."
                            ),
                        ))
                        used_triggers.add(prev_no)
                        continue
                # Skip a `have` whose own explicit target type is non-field (e.g. `ℤ`/`ℕ`).
                if (
                    _HAVE_LINE_RE.match(ln_text)
                    and _NONFIELD_CAST_RE.search(ln_text)
                    and not _has_field_target_hint(ln_text, field_vars)
                ):
                    continue
                # Earlier line within 3 physical lines has a `have ... := by exact_mod_cast`
                # casting into an ordered field in the same proof scope (excluding inline
                # `(by exact_mod_cast ...)`, multi-step proofs, closed deeper subproofs,
                # parameterized `have`s, `≠`, `calc` steps, downward/non-field casts, intervening
                # `field_simp`, hypotheses omitted from `(n)linarith only [...]`, and hypotheses
                # consumed before/outside or still needed after `(n)linarith`).
                lin_indent = _indent_of(ln_text)
                crossed_nested_have = False
                for back_idx in range(nb_idx - 1, -1, -1):
                    back_no, back_text = nonblank[back_idx]
                    if ln_no - back_no > 3:
                        break
                    if _HAVE_BY_OPEN_RE.match(back_text) and _indent_of(back_text) < lin_indent:
                        crossed_nested_have = True
                    if back_no in used_triggers or not _EXACT_MOD_CAST_RE.search(back_text):
                        continue
                    if _LINARITH_RE.search(back_text) or _CALC_LINE_RE.match(back_text):
                        continue
                    enclosing = _enclosing_have_ctx(nonblank, back_idx, lin_proof_indent)
                    if enclosing is None:
                        continue
                    have_idx, have_pi, ctx_line = enclosing
                    if crossed_nested_have and have_pi < lin_proof_indent:
                        continue
                    # Ensure `have` did not go out of scope before `nb_idx` (e.g. sibling bullet).
                    if any(
                        _indent_of(nonblank[mid][1]) < have_pi
                        for mid in range(have_idx + 1, nb_idx + 1)
                    ):
                        continue
                    if any(
                        _FIELD_SIMP_RE.search(nonblank[mid][1])
                        for mid in range(back_idx + 1, nb_idx)
                    ):
                        continue
                    have_hdr = ctx_line.split(":=", 1)[0]
                    if (
                        _CALC_LINE_RE.match(ctx_line)
                        or _NONFIELD_CAST_RE.search(ctx_line)
                        or not _has_field_target_hint(have_hdr, field_vars)
                        or _NEQ_RE.search(ctx_line)
                        or _HAVE_PARAM_RE.match(ctx_line)
                    ):
                        continue
                    hm = _HAVE_NAME_RE.search(ctx_line)
                    if hm:
                        hname = hm.group(1)
                        hname_re = re.compile(
                            rf"(?<![A-Za-z0-9_.']){re.escape(hname)}(?![A-Za-z0-9_'])"
                        )
                        if hname_re.search(before_lin):
                            continue
                        if any(
                            hname_re.search(nonblank[mid][1])
                            for mid in range(back_idx + 1, nb_idx)
                        ):
                            continue
                        if _hname_disqualifies_cast_linarith(
                            nonblank, nb_idx, lin_m.start(), lin_m.end(), have_pi, hname
                        ):
                            continue
                    if _line_in_ranges(back_no, changed_ranges) or _line_in_ranges(
                        ln_no, changed_ranges
                    ):
                        findings.append(Finding(
                            rule="cast-linarith-bypass",
                            path=rel_path,
                            line=back_no,
                            message=(
                                f"`exact_mod_cast` followed within {ln_no - back_no} line(s) by "
                                f"`{tactic_used}` (line {ln_no}); consider `{suggestion}` from "
                                "`CslibFrontier.Tactic.LinarithCast`."
                            ),
                        ))
                        used_triggers.add(back_no)
                        break

        # 3. pmf-bypass
        if "PMF.bind" in cmd_syntax:
            if check_pmf_swap and not _cmd_has_tactic_call(
                cmd_syntax, ("pmf_swap", "pmf_hoist"), _PMF_SWAP_TACTIC_CALL_RE
            ):
                comm_matches = list(_PMF_BIND_COMM_RE.finditer(cmd_syntax))
                if comm_matches:
                    congr_matches = list(_PMF_CONGR_BIND_RE.finditer(cmd_syntax))
                    if congr_matches:
                        hit_lines = [
                            _line_of(starts, cmd_start + m.start())
                            for m in comm_matches + congr_matches
                        ]
                        if any(_line_in_ranges(ln, changed_ranges) for ln in hit_lines):
                            findings.append(Finding(
                                rule="pmf-bypass",
                                path=rel_path,
                                line=min(hit_lines),
                                message=(
                                    "`PMF.bind_comm` paired with `congrArg (PMF.bind ...)` in one "
                                    "proof; consider `pmf_swap` from `CslibFrontier.Tactic.PMFSwap`."
                                ),
                            ))
                    else:
                        pmf_scope = _get_scope_index()
                        peel_lines = sorted(set(_pmf_swap_peel_lines(
                            cmd_syntax, cmd_start, starts, syntax_lines, scope_index=pmf_scope
                        )))
                        if peel_lines:
                            comm_lines = sorted(set(
                                _line_of(starts, cmd_start + m.start()) for m in comm_matches
                            ))
                            swap_hit_ln: int | None = None
                            for cln in comm_lines:
                                lo_i = bisect.bisect_left(peel_lines, cln - 4)
                                hi_i = bisect.bisect_right(peel_lines, cln + 4)
                                for pln in peel_lines[lo_i:hi_i]:
                                    if _same_branch_within(
                                        syntax_lines,
                                        cln,
                                        pln,
                                        4,
                                        stop_on_have=True,
                                        scope_index=pmf_scope,
                                    ) and (
                                        _line_in_ranges(cln, changed_ranges)
                                        or _line_in_ranges(pln, changed_ranges)
                                    ):
                                        swap_hit_ln = min(cln, pln)
                                        break
                                if swap_hit_ln is not None:
                                    break
                            if swap_hit_ln is not None:
                                findings.append(Finding(
                                    rule="pmf-bypass",
                                    path=rel_path,
                                    line=swap_hit_ln,
                                    message=(
                                        "`PMF.bind_comm` paired with manual bind-peeling "
                                        "(`congr 1; funext`/`congr 1 with`/`congrArg _ (funext ...)`); "
                                        "consider `pmf_swap` from `CslibFrontier.Tactic.PMFSwap`."
                                    ),
                                ))
            if check_pmf_norm:
                for sm in _SIMP_ONLY_RE.finditer(cmd_syntax):
                    close_idx = _matching_bracket(cmd_syntax, sm.end() - 1)
                    if close_idx is None:
                        continue
                    inside = cmd_syntax[sm.end():close_idx]
                    if _PMF_BIND_BIND_RE.search(inside) and _PMF_BIND_MAP_RE.search(inside):
                        s_line = _line_of(starts, cmd_start + sm.start())
                        e_line = _line_of(starts, cmd_start + close_idx)
                        if _span_in_ranges(s_line, e_line, changed_ranges):
                            findings.append(Finding(
                                rule="pmf-bypass",
                                path=rel_path,
                                line=s_line,
                                message=(
                                    "`simp only` rewrites with both `PMF.bind_bind` and "
                                    "`PMF.bind_map`; consider `simp only [pmf_norm]` from "
                                    "`CslibFrontier.Languages.Probabilistic.Norm`."
                                ),
                            ))

        # 5. eqvgen-induction (trivial refl/symm/trans boilerplate only)
        if ("induction" in cmd_syntax or "EqvGen.rec" in cmd_syntax) and "trans" in cmd_syntax:
            ind_starts = [m.start() for m in _INDUCTION_RE.finditer(cmd_syntax)]
            for idx, i_pos in enumerate(ind_starts):
                next_pos = ind_starts[idx + 1] if idx + 1 < len(ind_starts) else len(cmd_syntax)
                seg = cmd_syntax[i_pos:next_pos]
                wm = _WITH_RE.search(seg)
                if wm is not None:
                    after_with = seg[wm.end():]
                    m_rel = _EQVGEN_REL_RE.search(after_with)
                    m_refl = _EQVGEN_TRIV_REFL_RE.search(after_with)
                    m_symm = _EQVGEN_TRIV_SYMM_RE.search(after_with)
                    m_trans = _EQVGEN_TRIV_TRANS_RE.search(after_with)
                    if m_rel and m_refl and m_symm and m_trans:
                        ind_line = _line_of(starts, cmd_start + i_pos)
                        last_end = max(m_rel.end(), m_refl.end(), m_symm.end(), m_trans.end())
                        end_line = _line_of(starts, cmd_start + i_pos + wm.end() + last_end)
                        if _span_in_ranges(ind_line, end_line, changed_ranges):
                            head_desc = (
                                "`EqvGen.rec ... with`"
                                if seg.startswith("EqvGen.rec")
                                else "`.induction ... with`"
                                if seg.startswith(".")
                                else "`induction ... with`"
                            )
                            findings.append(Finding(
                                rule="eqvgen-induction",
                                path=rel_path,
                                line=ind_line,
                                message=(
                                    f"{head_desc} uses boilerplate `| refl`, `| symm`, "
                                    "`| trans` branches; consider Mathlib's `Relation.eqvGen_le`, "
                                    "`Equivalence.eqvGen_iff`, or `Quot.eqvGen_sound`."
                                ),
                            ))
                elif _EQVGEN_REC_RE.match(seg):
                    m_refl = _EQVGEN_TERM_REFL_RE.search(seg)
                    m_symm = _EQVGEN_TERM_SYMM_RE.search(seg)
                    m_trans = _EQVGEN_TERM_TRANS_RE.search(seg)
                    if m_refl and m_symm and m_trans:
                        ind_line = _line_of(starts, cmd_start + i_pos)
                        last_end = max(m_refl.end(), m_symm.end(), m_trans.end())
                        end_line = _line_of(starts, cmd_start + i_pos + last_end)
                        if _span_in_ranges(ind_line, end_line, changed_ranges):
                            findings.append(Finding(
                                rule="eqvgen-induction",
                                path=rel_path,
                                line=ind_line,
                                message=(
                                    "`EqvGen.rec` uses boilerplate `refl`/`symm`/`trans` lambdas; "
                                    "consider Mathlib's `Relation.eqvGen_le`, "
                                    "`Equivalence.eqvGen_iff`, or `Quot.eqvGen_sound`."
                                ),
                            ))

        # 6. function-extend-handroll (single unbounded `∃ x, f x = y` / `y = f x` with `h.choose`)
        if "∃" in cmd_syntax and "choose" in cmd_syntax:
            for (
                m_start,
                else_start,
                else_end,
                h_name,
                bvar,
                btype,
                side_l,
                side_r,
                then_body,
            ) in _iter_function_extend_matches(cmd_syntax):
                bvar_re = re.compile(rf"(?<![A-Za-z0-9_']){re.escape(bvar)}(?![A-Za-z0-9_'])")
                in_l = bool(bvar_re.search(side_l))
                in_r = bool(bvar_re.search(side_r))
                if in_l and not in_r:
                    fn_side, target = side_l, side_r
                elif in_r and not in_l:
                    fn_side, target = side_r, side_l
                else:
                    continue
                if not _FUNCTION_EXTEND_SIMPLE_TARGET_RE.fullmatch(target):
                    continue
                if target.lower() in _FUNCTION_EXTEND_BAD_RHS or target.startswith("."):
                    continue
                if any(tok in fn_side for tok in ("fun ", "match ", "if ")):
                    continue
                # Skip when `f` or its domain type depends on `target`: `Function.extend` is
                # non-dependent and requires a fixed function `f : α → β` independent of `y`.
                target_root = target.split(".", 1)[0]
                target_re = re.compile(
                    rf"(?<![A-Za-z0-9_.']){re.escape(target_root)}(?![A-Za-z0-9_'])"
                )
                if target_re.search(btype) or target_re.search(fn_side):
                    continue
                # Skip nested `if`/`match` inside `then_body` and complex/multi-line `else` blocks.
                if _FUNCTION_EXTEND_COMPLEX_THEN_RE.search(then_body):
                    continue
                if _function_extend_has_complex_else(cmd_syntax, else_start, else_end):
                    continue
                choose_pat = re.compile(
                    rf"(?:\b{re.escape(h_name)}\.choose\b|\bClassical\.choose\s+{re.escape(h_name)}\b)"
                )
                if not choose_pat.search(then_body):
                    continue
                # Skip when `h` is also used as a proof term in `then` (not just `h.choose`) or
                # in the `else` branch (e.g. `else .inl ⟨v, fun x heq => h ⟨x, heq⟩⟩`).
                h_use_re = re.compile(rf"(?<![A-Za-z0-9_.']){re.escape(h_name)}(?![A-Za-z0-9_'])")
                stripped_then = choose_pat.sub("", then_body)
                if h_use_re.search(stripped_then):
                    continue
                else_win = cmd_syntax[else_end:min(len(cmd_syntax), else_end + 240)]
                else_nl = else_win.find("\n")
                else_head = else_win if else_nl < 0 else else_win[:else_nl]
                if not else_head.strip() and else_nl >= 0:
                    rest_after_nl = else_win[else_nl + 1:]
                    nl2 = rest_after_nl.find("\n")
                    else_head = rest_after_nl if nl2 < 0 else rest_after_nl[:nl2]
                if h_use_re.search(else_head):
                    continue
                s_line = _line_of(starts, cmd_start + m_start)
                e_line = _line_of(starts, cmd_start + else_end)
                if _span_in_ranges(s_line, e_line, changed_ranges):
                    findings.append(Finding(
                        rule="function-extend-handroll",
                        path=rel_path,
                        line=s_line,
                        message=(
                            "Hand-rolled `if h : ∃ x, f x = y then ... h.choose`; "
                            "consider `Function.extend`."
                        ),
                    ))

        decl_off = _cmd_decl_offset(cmd_syntax)
        decl_syntax = cmd_syntax[decl_off:]

        # 4. finset-card-bypass (>= 2 BAPA `Finset.card_*` within 6 lines before `omega`)
        decl_m = DECL.match(decl_syntax)
        if (
            decl_m
            and check_finset_card
            and not _cmd_has_tactic_call(decl_syntax, ("finset_card",), _FINSET_CARD_CALL_RE)
        ):
            try:
                _, body_off = signature_end(decl_syntax)
            except ValueError:
                body_off = None
            if body_off is not None:
                body_syntax = decl_syntax[body_off:]
                if "Finset.card_" in body_syntax and "omega" in body_syntax:
                    card_by_line_map: dict[int, list[int]] = {}
                    total_card_hits = 0
                    for m in _BAPA_CARD_RE.finditer(body_syntax):
                        abs_off = cmd_start + decl_off + body_off + m.start()
                        ln = _line_of(starts, abs_off)
                        col = abs_off - starts[ln - 1]
                        card_by_line_map.setdefault(ln, []).append(col)
                        total_card_hits += 1
                    if total_card_hits >= 2:
                        excl_omega_spans = _merge_sorted_spans(_excluded_omega_spans(body_syntax))
                        omega_lines = sorted({
                            _line_of(starts, cmd_start + decl_off + body_off + m.start())
                            for m in _OMEGA_RE.finditer(body_syntax)
                            if not _in_sorted_spans(excl_omega_spans, m.start())
                        })
                        if omega_lines:
                            card_by_line: list[tuple[int, int, int]] = []
                            for ln in sorted(card_by_line_map):
                                cols = card_by_line_map[ln]
                                if 1 <= ln <= len(syntax_lines):
                                    bm = _BY_TOKEN_RE.search(syntax_lines[ln - 1])
                                    first_by = bm.start() if bm is not None else -1
                                    n_no_by = (
                                        sum(1 for col in cols if col < first_by)
                                        if first_by >= 0
                                        else len(cols)
                                    )
                                else:
                                    n_no_by = len(cols)
                                card_by_line.append((ln, n_no_by, len(cols)))
                            card_line_nos = [ln for ln, _, _ in card_by_line]
                            fc_scope = _get_scope_index()
                            for om_line in omega_lines:
                                c_lo = bisect.bisect_left(card_line_nos, om_line - 6)
                                c_hi = bisect.bisect_right(card_line_nos, om_line)
                                near_count = 0
                                near_lines: list[int] = []
                                for ln, n_no_by, n_total in card_by_line[c_lo:c_hi]:
                                    cnt = n_total if ln == om_line else n_no_by
                                    if cnt > 0 and _same_branch_within(
                                        syntax_lines, ln, om_line, 6, scope_index=fc_scope
                                    ):
                                        near_count += cnt
                                        near_lines.append(ln)
                                if near_count >= 2 and any(
                                    _line_in_ranges(ln, changed_ranges)
                                    for ln in (*near_lines, om_line)
                                ):
                                    findings.append(Finding(
                                        rule="finset-card-bypass",
                                        path=rel_path,
                                        line=near_lines[0],
                                        message=(
                                            f"`{decl_m[2]}` combines {near_count} `Finset.card_*` "
                                            f"lemmas with `omega` (line {om_line}); consider "
                                            "`finset_card` from `CslibFrontier.Tactic.FinsetCard`."
                                        ),
                                    ))
                                    break

        # 7. tactic-mode-def
        def_m = _DEF_HEADER_RE.match(decl_syntax)
        if def_m:
            def_name = def_m[2]
            def_line = _line_of(starts, cmd_start + decl_off + def_m.start(2))
            try:
                sig_start, sig_end = signature_end(decl_syntax)
            except ValueError:
                sig_start, sig_end = None, None
            if (
                sig_start is not None
                and sig_end is not None
                and decl_syntax[sig_start:sig_end] == ":="
                and (by_m := _BY_PREFIX_RE.match(decl_syntax[sig_end:])) is not None
            ):
                assign_line = _line_of(starts, cmd_start + decl_off + sig_start)
                if _line_in_ranges(def_line, changed_ranges) or _line_in_ranges(
                    assign_line, changed_ranges
                ):
                    after_by = decl_syntax[sig_end + by_m.end():]
                    if _BY_CLASSICAL_FIRST_RE.match(after_by):
                        tmd_msg = (
                            f"`def {def_name} ... := by` uses tactic mode starting with "
                            "`classical`; prefer a term-mode definition with `open Classical in` "
                            "where possible (AGENTS.md, Proof hygiene)."
                        )
                    else:
                        tmd_msg = (
                            f"`def {def_name} ... := by` uses tactic mode; prefer a "
                            "term-mode definition where possible (AGENTS.md, Proof hygiene)."
                        )
                    findings.append(Finding(
                        rule="tactic-mode-def",
                        path=rel_path,
                        line=def_line,
                        message=tmd_msg,
                    ))

        # 9. foundations-mono-type (top-level binders on public decls and public-section `variable`)
        if check_mono_type:
            is_bare_var = decl_off == 0 and bool(_VAR_CMD_RE.match(cmd_syntax))
            pub_m = None if is_bare_var else _PUB_DECL_RE.match(decl_syntax)
            if is_bare_var and (not has_module or _in_section(cmd_start, pub_sections)):
                vm = _VAR_CMD_RE.match(cmd_syntax)
                assert vm is not None
                binders = _top_level_binders(cmd_syntax, vm.end())
                has_mono_type_ctor = any(
                    _MONO_TYPE_CTOR_BINDER_RE.match(btext) for _, btext in binders
                )
                if not has_mono_type_ctor and not _MONO_TYPE_PINNED_ANY_RE.search(cmd_syntax):
                    if var_sec_ends is None:
                        var_starts = [
                            cs for cs, ce in cmd_spans
                            if _VAR_CMD_RE.match(syntax[cs:ce])
                            and _cmd_decl_offset(syntax[cs:ce]) == 0
                        ]
                        var_sec_ends = dict(
                            zip(var_starts, _scope_end_for_positions(syntax, var_starts))
                        )
                    sec_end = var_sec_ends.get(cmd_start, len(syntax))
                    if not file_has_mono_ctor and not _has_offset_in_range(
                        mono_sec_pin_offs, cmd_start, sec_end
                    ):
                        dep_pinned = _mono_type_dep_pinned_vars(cmd_syntax)
                        scalar_vars = _mono_type_scalar_vars(binders)
                        sec_has_party = _has_offset_in_range(mono_party_offs, cmd_start, sec_end)
                        if not _has_mono_type_reason(raw_lines, cmd_first_line, cmd_first_line):
                            reason_checked_ln = cmd_first_line
                            has_reason = False
                            for boff, btext in binders:
                                if not _TOP_MONO_TYPE_BINDER_RE.match(btext):
                                    continue
                                bvars = set(_IDENT_RE.findall(btext.split(":", 1)[0]))
                                if bvars & dep_pinned:
                                    continue
                                if sec_has_party and not (bvars and bvars <= scalar_vars):
                                    continue
                                b_line = _line_of(starts, cmd_start + boff)
                                while reason_checked_ln < b_line:
                                    reason_checked_ln += 1
                                    if _MONO_TYPE_REASON_RE.search(raw_lines[reason_checked_ln - 1]):
                                        has_reason = True
                                        break
                                if has_reason:
                                    break
                                if not _line_in_ranges(b_line, changed_ranges):
                                    continue
                                findings.append(Finding(
                                    rule="foundations-mono-type",
                                    path=rel_path,
                                    line=b_line,
                                    message=(
                                        f"Public-section `variable` in `Foundations/` binds "
                                        f"`{btext.strip()}` at universe `Type`; prefer "
                                        "`Type*` (or an explicit universe parameter) unless "
                                        "fixed to `Type` by an existing definition (or "
                                        "annotate with `-- mono-type: <reason>`)."
                                    ),
                                ))
            elif pub_m is not None:
                mods, kind, decl_name = pub_m[1], pub_m[2], pub_m[3]
                if _is_public_decl(mods, cmd_start + decl_off, has_module, pub_sections):
                    binders = _top_level_binders(decl_syntax, pub_m.end())
                    # A `Type → Type _` functor/monad binder (e.g. Lean core `List.filterM`/
                    # `findM?` wrappers) fixes type parameters passed through it to `Type`.
                    has_mono_type_ctor = any(
                        _MONO_TYPE_CTOR_BINDER_RE.match(btext) for _, btext in binders
                    )
                    if not has_mono_type_ctor:
                        if kind in ("structure", "class", "inductive"):
                            check_ctx = decl_syntax
                        else:
                            try:
                                mono_sig_end, _ = signature_end(decl_syntax)
                            except ValueError:
                                mono_sig_end = len(decl_syntax)
                            check_ctx = decl_syntax[:mono_sig_end]
                        if not _MONO_TYPE_PINNED_ANY_RE.search(check_ctx):
                            dep_pinned = _mono_type_dep_pinned_vars(check_ctx)
                            scalar_vars = _mono_type_scalar_vars(binders)
                            has_party_pin = bool(_MONO_TYPE_PINNED_PARTY_RE.search(check_ctx)) or (
                                "HadamardClass" in syntax and ".Mem" in check_ctx
                            ) or (
                                bool(mono_party_offs)
                                and bool(_MONO_TYPE_PARTY_OPS_RE.search(check_ctx))
                            )
                            if not _has_mono_type_reason(raw_lines, cmd_first_line, cmd_first_line):
                                reason_checked_ln = cmd_first_line
                                has_reason = False
                                for boff, btext in binders:
                                    if not _TOP_MONO_TYPE_BINDER_RE.match(btext):
                                        continue
                                    bvars = set(_IDENT_RE.findall(btext.split(":", 1)[0]))
                                    if bvars & dep_pinned:
                                        continue
                                    if has_party_pin and not (bvars and bvars <= scalar_vars):
                                        continue
                                    b_line = _line_of(starts, cmd_start + decl_off + boff)
                                    while reason_checked_ln < b_line:
                                        reason_checked_ln += 1
                                        if _MONO_TYPE_REASON_RE.search(
                                            raw_lines[reason_checked_ln - 1]
                                        ):
                                            has_reason = True
                                            break
                                    if has_reason:
                                        break
                                    if not _line_in_ranges(b_line, changed_ranges):
                                        continue
                                    findings.append(Finding(
                                        rule="foundations-mono-type",
                                        path=rel_path,
                                        line=b_line,
                                        message=(
                                            f"Public `{kind} {decl_name}` in `Foundations/` binds "
                                            f"`{btext.strip()}` at universe `Type`; prefer "
                                            "`Type*` (or an explicit universe parameter) unless "
                                            "fixed to `Type` by an existing definition (or "
                                            "annotate with `-- mono-type: <reason>`)."
                                        ),
                                    ))

        # 10. long-inline-def-by
        measured = _measure_long_inline_def_by(
            code, syntax, starts, cmd_start, cmd_end, decl_off, meta_sections
        )
        if measured is not None:
            (
                di_kind,
                di_name,
                di_line,
                di_sig_start,
                total_by_lines,
                num_long_blocks,
                counted_file_lines,
            ) = measured
            if _line_in_ranges(di_line, changed_ranges) or any(
                _line_in_ranges(ln, changed_ranges) for ln in counted_file_lines
            ):
                prev_by_lines: int | None = None
                if changed_ranges is not None and base_text is not None:
                    if base_by_counts is None:
                        base_by_counts = _base_long_inline_def_by_counts(base_text)
                    if ns_cps is None:
                        ns_cps = _namespace_checkpoints(syntax)
                    di_key = _long_inline_def_by_key(
                        _namespace_at(cmd_start + decl_off, ns_cps),
                        di_kind,
                        di_name,
                        decl_syntax,
                        di_sig_start,
                    )
                    prev_by_lines = base_by_counts.get(di_key)
                if prev_by_lines is None or total_by_lines > prev_by_lines:
                    label = f"{di_kind} {di_name}" if di_name else di_kind
                    delta_note = (
                        f" (up from {prev_by_lines})"
                        if prev_by_lines is not None
                        else ""
                    )
                    findings.append(Finding(
                        rule="long-inline-def-by",
                        path=rel_path,
                        line=di_line,
                        message=(
                            f"`{label}` embeds {total_by_lines} non-blank tactic "
                            f"line(s){delta_note} across {num_long_blocks} "
                            "multi-line `by` block(s); extract long embedded "
                            f"proof blocks to `private theorem`s so `{di_kind}` "
                            "stays term-mode and proof lengths remain visible to "
                            "`proof_lengths.py`."
                        ),
                    ))

        # 11. junk-boundary-lemma
        if check_junk_boundary and (
            "log_zero" in decl_syntax or "logb_zero" in decl_syntax or "div_zero" in decl_syntax
        ):
            thm_m = _THM_HEADER_RE.match(decl_syntax)
            if thm_m:
                thm_mods, thm_kind, thm_name = thm_m[1], thm_m[2], thm_m[3]
                if (
                    _is_public_decl(thm_mods, cmd_start + decl_off, has_module, pub_sections)
                    and not _is_junk_boundary_exempt_name(thm_name)
                ):
                    try:
                        j_sig_start, j_sig_end = signature_end(decl_syntax)
                    except ValueError:
                        j_sig_start, j_sig_end = None, None
                    if j_sig_start is not None and j_sig_end is not None:
                        stmt_syntax = decl_syntax[thm_m.end():j_sig_start]
                        body_syntax = decl_syntax[j_sig_end:]
                        stmt_binders = _stmt_binder_names(decl_syntax, thm_m.end())
                        local_at_spans = (
                            _local_at_rw_spans(body_syntax, stmt_binders)
                            if "at" in body_syntax
                            else []
                        )
                        invoked: list[str] = []
                        hit_lines: list[int] = []
                        junk_depths: list[int] | None = None
                        if _LOG_STMT_RE.search(stmt_syntax):
                            log_matches, junk_depths = _filter_non_local_zero_matches(
                                body_syntax,
                                list(_LOG_ZERO_RE.finditer(body_syntax)),
                                local_at_spans,
                                junk_depths,
                            )
                            if log_matches:
                                invoked.append(f"`{log_matches[0].group(0)}`")
                                hit_lines.extend(
                                    _line_of(starts, cmd_start + decl_off + j_sig_end + m.start())
                                    for m in log_matches
                                )
                        if _has_nonliteral_div_in_stmt(stmt_syntax):
                            div_matches, junk_depths = _filter_non_local_zero_matches(
                                body_syntax,
                                list(_DIV_ZERO_RE.finditer(body_syntax)),
                                local_at_spans,
                                junk_depths,
                            )
                            if div_matches:
                                invoked.append(f"`{div_matches[0].group(0)}`")
                                hit_lines.extend(
                                    _line_of(starts, cmd_start + decl_off + j_sig_end + m.start())
                                    for m in div_matches
                                )
                        if invoked:
                            thm_line = _line_of(starts, cmd_start + decl_off + thm_m.start(2))
                            stmt_end_line = _line_of(starts, cmd_start + decl_off + j_sig_start)
                            if _span_in_ranges(thm_line, stmt_end_line, changed_ranges) or any(
                                _line_in_ranges(ln, changed_ranges) for ln in hit_lines
                            ):
                                invoked_str = " and ".join(invoked)
                                findings.append(Finding(
                                    rule="junk-boundary-lemma",
                                    path=rel_path,
                                    line=min(hit_lines),
                                    message=(
                                        f"Public `{thm_kind} {thm_name}` invokes {invoked_str} in "
                                        "its proof; invoking `log_zero`/`logb_zero`/`div_zero` in "
                                        "a public proof often masks an omitted domain guard "
                                        "(`0 < n`, `H.Nonempty`, `d ≠ 0`) via Lean's totalized "
                                        "junk value (`policy/statements.md`)."
                                    ),
                                ))

        # Per-theorem/lemma body checks (13, 14, 15, 16, 18, 19, 20, 22-33)
        if (
            check_update_simp
            or check_enc_len
            or check_supp_cases
            or check_wram_omega
            or check_negligible
            or check_ennreal_to_real
            or check_game_hop
            or check_fits_bypass
            or check_stride_omega
            or check_growth_poly
            or check_compute_degree
            or check_valid_prog
            or check_circuit_bound
            or check_fin_index
            or check_ennreal_to_nnreal
            or check_total_degree
            or check_uniform_relabel
            or check_wram_framed
            or check_framed_triple_unpack
        ):
            thm_body_m = DECL.match(decl_syntax)
            if thm_body_m:
                try:
                    tb_sig_end, tb_body_off = signature_end(decl_syntax)
                except ValueError:
                    tb_sig_end = None
                    tb_body_off = None
                if tb_body_off is not None and tb_sig_end is not None:
                    sig_syn = decl_syntax[:tb_sig_end]
                    body_abs = cmd_start + decl_off + tb_body_off
                    tb_body = decl_syntax[tb_body_off:]
                    body_first_line = _line_of(starts, body_abs)
                    body_lines = tb_body.split("\n")

                    # 13. update-simp-bypass
                    if check_update_simp and "Function.update_" in tb_body:
                        seen_upd: set[int] = set()
                        upd_brackets: dict[int, int] | None = None
                        upd_apply_offs = (
                            [m.start() for m in _UPD_APPLY_TOK_RE.finditer(tb_body)]
                            if "update_apply" in tb_body
                            else []
                        )
                        tb_len_upd = len(tb_body)
                        n_starts_upd = len(starts)
                        if upd_apply_offs and "disch" in tb_body:
                            for dm in _UPD_APPLY_SIMP_DISCH_RE.finditer(tb_body):
                                if upd_brackets is None:
                                    upd_brackets = _square_bracket_matches(tb_body)
                                close_idx = upd_brackets.get(dm.end() - 1)
                                if close_idx is None:
                                    continue
                                if _has_offset_in_range(upd_apply_offs, dm.end(), close_idx):
                                    s_ln = _line_of(starts, body_abs + dm.start())
                                    e_ln = _line_of(starts, body_abs + close_idx)
                                    if s_ln not in seen_upd and _span_in_ranges(
                                        s_ln, e_ln, changed_ranges
                                    ):
                                        findings.append(Finding(
                                            rule="update-simp-bypass",
                                            path=rel_path,
                                            line=s_ln,
                                            message=(
                                                "Manual `simp (disch := ...)` unfolding of "
                                                "`Function.update_apply`; consider `update_simp` "
                                                "from `CslibFrontier.Tactic.UpdateSimp`."
                                            ),
                                        ))
                                        seen_upd.add(s_ln)
                        body_depths: list[int] | None = None
                        upd_lem_by_depth: dict[int, list[int]] | None = None
                        upd_omega_by_depth: dict[int, list[int]] | None = None
                        upd_qne_by_depth: dict[int, list[int]] | None = None
                        prev_nb_of: list[int] | None = None
                        next_nb_of: list[int] | None = None
                        funext_line_cache: dict[int, bool] = {}
                        apply_tail_cache: dict[int, tuple[int, int]] = {}
                        # Track previous `[...]` rewrite state in a monotonic stack of
                        # `(depth, (close_idx, chain_s_ln, e_ln, chain_u_cnt, chain_has_omega, chain_q_cnt, at_tgt))`
                        # so nested `rw [bar]` inside `rw [Function.update_of_ne ..., foo (by rw [bar])]`
                        # does not clobber outer `;`-chain tracking in O(1) amortized time.
                        prev_stack: list[
                            tuple[int, tuple[int, int, int, int, bool, int, str]]
                        ] = []
                        # Track consecutive standalone lines:
                        # `(chain_s_ln, prev_e_ln, ind, at_tgt, chain_q_cnt, chain_has_omega)`
                        prev_consec: tuple[int, int, int, str, int, bool] | None = None
                        for um in _UPD_BRACKET_START_RE.finditer(tb_body):
                            if upd_brackets is None:
                                upd_brackets = _square_bracket_matches(tb_body)
                            close_idx = upd_brackets.get(um.end() - 1)
                            if close_idx is None:
                                continue
                            if body_depths is None:
                                body_depths = _bracket_depths(tb_body)
                                upd_lem_by_depth = {}
                                for m2 in _UPD_LEMMA_RE.finditer(tb_body):
                                    upd_lem_by_depth.setdefault(
                                        body_depths[m2.start()], []
                                    ).append(m2.start())
                                upd_omega_by_depth = {}
                                upd_qne_by_depth = {}
                                for q_off, is_tac in _update_qualifying_ne_args(tb_body):
                                    q_d = body_depths[q_off]
                                    upd_qne_by_depth.setdefault(q_d, []).append(q_off)
                                    if is_tac:
                                        upd_omega_by_depth.setdefault(q_d, []).append(q_off)
                            assert upd_lem_by_depth is not None
                            assert upd_omega_by_depth is not None
                            assert upd_qne_by_depth is not None
                            u_depth = body_depths[um.start()]
                            while prev_stack and prev_stack[-1][0] > u_depth:
                                prev_stack.pop()
                            prev_state = (
                                prev_stack[-1][1]
                                if prev_stack and prev_stack[-1][0] == u_depth
                                else None
                            )
                            lem_offs = upd_lem_by_depth.get(u_depth + 1)
                            u_count = (
                                bisect.bisect_left(lem_offs, close_idx)
                                - bisect.bisect_left(lem_offs, um.end())
                                if lem_offs
                                else 0
                            )
                            qne_offs = upd_qne_by_depth.get(u_depth + 1)
                            q_ne_count = (
                                bisect.bisect_left(qne_offs, close_idx)
                                - bisect.bisect_left(qne_offs, um.end())
                                if qne_offs
                                else 0
                            )
                            has_omega = u_count >= 1 and _has_offset_in_range(
                                upd_omega_by_depth.get(u_depth + 1, []), um.end(), close_idx
                            )
                            s_ln = _line_of(starts, body_abs + um.start())
                            e_ln = _line_of(starts, body_abs + close_idx)
                            s_li = s_ln - body_first_line
                            e_li = e_ln - body_first_line
                            line_end = (
                                min(tb_len_upd, starts[e_ln] - 1 - body_abs)
                                if e_ln < n_starts_upd
                                else tb_len_upd
                            )
                            am_at = _UPD_AT_TAIL_RE.match(tb_body, close_idx + 1, line_end)
                            at_tgt = " ".join(am_at.group(1).split()) if am_at is not None else ""
                            chain_u_cnt = u_count
                            chain_has_omega = has_omega
                            chain_q_cnt = q_ne_count
                            chain_start_ln = s_ln
                            if u_count >= 2 and has_omega:
                                if s_ln not in seen_upd and _span_in_ranges(
                                    s_ln, e_ln, changed_ranges
                                ):
                                    findings.append(Finding(
                                        rule="update-simp-bypass",
                                        path=rel_path,
                                        line=s_ln,
                                        message=(
                                            f"Chained `Function.update` rewrite ({u_count} "
                                            "lemmas with inline `omega`/`decide`/`contradiction`); "
                                            "consider `update_simp` from "
                                            "`CslibFrontier.Tactic.UpdateSimp`."
                                        ),
                                    ))
                                    seen_upd.add(s_ln)
                            elif q_ne_count >= 3:
                                if s_ln not in seen_upd and _span_in_ranges(
                                    s_ln, e_ln, changed_ranges
                                ):
                                    findings.append(Finding(
                                        rule="update-simp-bypass",
                                        path=rel_path,
                                        line=s_ln,
                                        message=(
                                            f"Chained `Function.update` rewrite ({q_ne_count} "
                                            "`Function.update_of_ne`/`noteq` lemmas); consider "
                                            "`update_simp` from `CslibFrontier.Tactic.UpdateSimp`."
                                        ),
                                    ))
                                    seen_upd.add(s_ln)
                            elif (
                                u_count >= 1
                                and prev_state is not None
                                and prev_state[2] == s_ln
                                and prev_state[0] + 1 <= um.start()
                                and _UPD_SAME_LINE_SEMI_RE.match(
                                    tb_body, prev_state[0] + 1, um.start()
                                )
                                and (
                                    (has_omega or prev_state[4])
                                    or (
                                        q_ne_count >= 1
                                        and prev_state[6] == at_tgt
                                        and prev_state[5] + q_ne_count >= 3
                                    )
                                )
                            ):
                                chain_s = prev_state[1]
                                chain_u_cnt = prev_state[3] + u_count
                                chain_has_omega = has_omega or prev_state[4]
                                chain_q_cnt = prev_state[5] + q_ne_count
                                chain_start_ln = chain_s
                                if chain_s not in seen_upd and _span_in_ranges(
                                    chain_s, e_ln, changed_ranges
                                ):
                                    findings.append(Finding(
                                        rule="update-simp-bypass",
                                        path=rel_path,
                                        line=chain_s,
                                        message=(
                                            "Chained `;`-separated `Function.update` rewrites "
                                            f"({chain_u_cnt} lemmas); consider "
                                            "`update_simp` from `CslibFrontier.Tactic.UpdateSimp`."
                                        ),
                                    ))
                                    seen_upd.add(chain_s)
                                    seen_upd.add(s_ln)
                            elif (
                                q_ne_count >= 1
                                and prev_state is not None
                                and prev_state[2] == s_ln
                                and prev_state[6] == at_tgt
                                and prev_state[0] + 1 <= um.start()
                                and _UPD_SAME_LINE_SEMI_RE.match(
                                    tb_body, prev_state[0] + 1, um.start()
                                )
                            ):
                                chain_u_cnt = prev_state[3] + u_count
                                chain_has_omega = has_omega or prev_state[4]
                                chain_q_cnt = prev_state[5] + q_ne_count
                                chain_start_ln = prev_state[1]
                            elif (
                                s_ln not in seen_upd
                                and upd_apply_offs
                                and _has_offset_in_range(upd_apply_offs, um.end(), close_idx)
                            ):
                                if prev_nb_of is None:
                                    n_bl = len(body_lines)
                                    prev_nb_of = [-1] * n_bl
                                    last_nb = -1
                                    for bi, bl in enumerate(body_lines):
                                        prev_nb_of[bi] = last_nb
                                        if bl.strip():
                                            last_nb = bi
                                    next_nb_of = [-1] * n_bl
                                    nxt_nb = -1
                                    for bi in range(n_bl - 1, -1, -1):
                                        next_nb_of[bi] = nxt_nb
                                        if body_lines[bi].strip():
                                            nxt_nb = bi
                                assert next_nb_of is not None
                                cur_line_txt = (
                                    body_lines[s_li] if 0 <= s_li < len(body_lines) else ""
                                )
                                has_funext = funext_line_cache.get(s_li)
                                if has_funext is None:
                                    p_idx = prev_nb_of[s_li] if 0 <= s_li < len(prev_nb_of) else -1
                                    prev_nb_txt = body_lines[p_idx] if p_idx >= 0 else ""
                                    has_funext = bool(
                                        _UPD_APPLY_FUNEXT_RE.search(cur_line_txt)
                                        or _UPD_APPLY_FUNEXT_RE.search(prev_nb_txt)
                                    )
                                    funext_line_cache[s_li] = has_funext
                                if not has_funext:
                                    tail_info = apply_tail_cache.get(e_ln)
                                    if tail_info is None:
                                        line_s = max(0, starts[e_ln - 1] - body_abs)
                                        last_cond = -1
                                        for im in _UPD_APPLY_COND_RE.finditer(
                                            tb_body, line_s, line_end
                                        ):
                                            last_cond = im.start()
                                        last_om = -1
                                        for om in _ANY_OMEGA_RE.finditer(
                                            tb_body, line_s, line_end
                                        ):
                                            last_om = om.start()
                                        tail_info = (last_cond, last_om)
                                        apply_tail_cache[e_ln] = tail_info
                                    paired_end_ln: int | None = None
                                    if (
                                        tail_info[0] >= close_idx + 1
                                        and tail_info[1] >= close_idx + 1
                                    ):
                                        paired_end_ln = e_ln
                                    elif _END_OF_SIMP_LINE_AT_RE.match(
                                        tb_body, close_idx + 1, line_end
                                    ):
                                        nxt = (
                                            next_nb_of[e_li]
                                            if 0 <= e_li < len(next_nb_of)
                                            else -1
                                        )
                                        if (
                                            nxt >= 0
                                            and _proof_indent_of(body_lines[nxt])
                                            == _proof_indent_of(cur_line_txt)
                                        ):
                                            nxt_txt = body_lines[nxt]
                                            if (
                                                (
                                                    _UPD_APPLY_SPLIT_LINE_RE.match(nxt_txt)
                                                    and (";" in nxt_txt or "<;>" in nxt_txt)
                                                )
                                                or _UPD_APPLY_IF_NEG_RE.search(nxt_txt)
                                            ) and _ANY_OMEGA_RE.search(nxt_txt):
                                                paired_end_ln = body_first_line + nxt
                                    if paired_end_ln is not None and _span_in_ranges(
                                        s_ln, paired_end_ln, changed_ranges
                                    ):
                                        findings.append(Finding(
                                            rule="update-simp-bypass",
                                            path=rel_path,
                                            line=s_ln,
                                            message=(
                                                "Manual `Function.update_apply` + "
                                                f"`split_ifs`/`if_neg` peeling (lines "
                                                f"{s_ln}-{paired_end_ln}); consider `update_simp` "
                                                "from `CslibFrontier.Tactic.UpdateSimp`."
                                            ),
                                        ))
                                        seen_upd.add(s_ln)
                            line_start_off = max(0, starts[s_ln - 1] - body_abs)
                            if (
                                0 <= s_li < len(body_lines)
                                and _UPD_STEP_LINE_START_RE.fullmatch(
                                    tb_body, line_start_off, um.end()
                                )
                            ):
                                tail_ok = bool(
                                    _UPD_STEP_LINE_TAIL_RE.fullmatch(
                                        tb_body, close_idx + 1, line_end
                                    )
                                )
                                if tail_ok and q_ne_count >= 1:
                                    if prev_nb_of is None:
                                        n_bl = len(body_lines)
                                        prev_nb_of = [-1] * n_bl
                                        last_nb = -1
                                        for bi, bl in enumerate(body_lines):
                                            prev_nb_of[bi] = last_nb
                                            if bl.strip():
                                                last_nb = bi
                                        next_nb_of = [-1] * n_bl
                                        nxt_nb = -1
                                        for bi in range(n_bl - 1, -1, -1):
                                            next_nb_of[bi] = nxt_nb
                                            if body_lines[bi].strip():
                                                nxt_nb = bi
                                    cur_ln_txt = body_lines[s_li]
                                    cur_ind = _proof_indent_of(cur_ln_txt)
                                    if (
                                        prev_consec is not None
                                        and prev_consec[2] == cur_ind
                                        and prev_consec[3] == at_tgt
                                        and not _BRANCH_BOUNDARY_RE.match(cur_ln_txt)
                                        and prev_nb_of[s_li] == prev_consec[1] - body_first_line
                                    ):
                                        consec_s = prev_consec[0]
                                        consec_q = prev_consec[4] + q_ne_count
                                        consec_tac = prev_consec[5] or has_omega
                                        if (
                                            (consec_q >= 3 or (consec_q >= 2 and consec_tac))
                                            and consec_s not in seen_upd
                                            and s_ln not in seen_upd
                                            and _span_in_ranges(consec_s, e_ln, changed_ranges)
                                        ):
                                            findings.append(Finding(
                                                rule="update-simp-bypass",
                                                path=rel_path,
                                                line=consec_s,
                                                message=(
                                                    "Consecutive `Function.update_of_ne`/`noteq` "
                                                    f"rewrites (lines {consec_s}-{s_ln}); "
                                                    "consider `update_simp` from "
                                                    "`CslibFrontier.Tactic.UpdateSimp`."
                                                ),
                                            ))
                                            seen_upd.add(consec_s)
                                            seen_upd.add(s_ln)
                                        prev_consec = (
                                            consec_s,
                                            e_ln,
                                            cur_ind,
                                            at_tgt,
                                            consec_q,
                                            consec_tac,
                                        )
                                    else:
                                        prev_consec = (
                                            s_ln,
                                            e_ln,
                                            cur_ind,
                                            at_tgt,
                                            q_ne_count,
                                            has_omega,
                                        )
                                else:
                                    prev_consec = None
                            if u_count >= 1:
                                new_state = (
                                    close_idx,
                                    chain_start_ln,
                                    e_ln,
                                    chain_u_cnt,
                                    chain_has_omega,
                                    chain_q_cnt,
                                    at_tgt,
                                )
                                if prev_stack and prev_stack[-1][0] == u_depth:
                                    prev_stack[-1] = (u_depth, new_state)
                                else:
                                    prev_stack.append((u_depth, new_state))
                            elif prev_stack and prev_stack[-1][0] == u_depth:
                                prev_stack.pop()
                        prev_rw_ln: int | None = None
                        prev_rw_ind: int | None = None
                        for b_idx, ln_txt in enumerate(body_lines):
                            if not ln_txt.strip():
                                continue
                            ln_no = body_first_line + b_idx
                            if _UPD_REPEAT_RE.search(ln_txt) or (
                                _UPD_SPLIT_IFS_RE.search(ln_txt) and _has_update_omega_arg(ln_txt)
                            ):
                                if ln_no not in seen_upd and _line_in_ranges(
                                    ln_no, changed_ranges
                                ):
                                    findings.append(Finding(
                                        rule="update-simp-bypass",
                                        path=rel_path,
                                        line=ln_no,
                                        message=(
                                            "Manual `repeat`/`split_ifs` peeling of "
                                            "`Function.update`; consider `update_simp` from "
                                            "`CslibFrontier.Tactic.UpdateSimp`."
                                        ),
                                    ))
                                    seen_upd.add(ln_no)
                                prev_rw_ln = None
                                prev_rw_ind = None
                                continue
                            if _UPD_RW_LINE_RE.match(ln_txt) and _has_update_omega_arg(ln_txt):
                                ind = _proof_indent_of(ln_txt)
                                if (
                                    prev_rw_ln is not None
                                    and prev_rw_ind == ind
                                    and not _BRANCH_BOUNDARY_RE.match(ln_txt)
                                    and prev_rw_ln not in seen_upd
                                    and (
                                        _line_in_ranges(prev_rw_ln, changed_ranges)
                                        or _line_in_ranges(ln_no, changed_ranges)
                                    )
                                ):
                                    findings.append(Finding(
                                        rule="update-simp-bypass",
                                        path=rel_path,
                                        line=prev_rw_ln,
                                        message=(
                                            "Consecutive `rw [Function.update_* (by omega)]` "
                                            f"steps (lines {prev_rw_ln}-{ln_no}); consider "
                                            "`update_simp` from `CslibFrontier.Tactic.UpdateSimp`."
                                        ),
                                    ))
                                    seen_upd.add(prev_rw_ln)
                                    seen_upd.add(ln_no)
                                prev_rw_ln = ln_no
                                prev_rw_ind = ind
                            else:
                                prev_rw_ln = None
                                prev_rw_ind = None

                    # 14. enc-len-bypass
                    if check_enc_len and (
                        "omega" in tb_body or "lia" in tb_body or "linarith" in tb_body
                    ):
                        enc_struct_offs = [m.start() for m in _ENC_LEN_STRUCT_RE.finditer(tb_body)]
                        enc_leaf_offs = [m.start() for m in _ENC_LEN_LEAF_RE.finditer(tb_body)]
                        enc_list_offs = (
                            [m.start() for m in _ENC_LEN_LIST_LEN_RE.finditer(tb_body)]
                            if enc_leaf_offs
                            else []
                        )
                        if enc_struct_offs or (enc_leaf_offs and enc_list_offs):
                            seen_enc: set[int] = set()
                            enc_brackets: dict[int, int] | None = None
                            tb_len_enc = len(tb_body)
                            n_starts_enc = len(starts)
                            for em in _SIMP_OR_RW_RE.finditer(tb_body):
                                if enc_brackets is None:
                                    enc_brackets = _square_bracket_matches(tb_body)
                                close_idx = enc_brackets.get(em.end() - 1)
                                if close_idx is None:
                                    continue
                                open_end = em.end()
                                if not (
                                    _has_offset_in_range(enc_struct_offs, open_end, close_idx)
                                    or (
                                        _has_offset_in_range(enc_leaf_offs, open_end, close_idx)
                                        and _has_offset_in_range(enc_list_offs, open_end, close_idx)
                                    )
                                ):
                                    continue
                                s_ln = _line_of(starts, body_abs + em.start())
                                if s_ln in seen_enc:
                                    continue
                                e_ln = _line_of(starts, body_abs + close_idx)
                                line_end = (
                                    min(tb_len_enc, starts[e_ln] - 1 - body_abs)
                                    if e_ln < n_starts_enc
                                    else tb_len_enc
                                )
                                om_ln = _immediately_followed_by_omega(
                                    body_lines,
                                    body_first_line,
                                    s_ln,
                                    e_ln,
                                    tb_body,
                                    close_idx + 1,
                                    line_end,
                                    allow_at=True,
                                    before_buf=syntax,
                                    before_start=starts[s_ln - 1],
                                    before_end=body_abs + em.start(),
                                    allow_lia_linarith=True,
                                )
                                if om_ln is not None and _span_in_ranges(
                                    s_ln, om_ln, changed_ranges
                                ):
                                    if om_ln == e_ln:
                                        am = _SAME_LINE_ARITH_AT_RE.match(
                                            tb_body, close_idx + 1, line_end
                                        )
                                        arith_tok = am.group(1) if am else "omega"
                                    else:
                                        am = _STANDALONE_ARITH_RE.match(
                                            body_lines[om_ln - body_first_line]
                                        )
                                        arith_tok = am.group(1) if am else "omega"
                                    findings.append(Finding(
                                        rule="enc-len-bypass",
                                        path=rel_path,
                                        line=s_ln,
                                        message=(
                                            "Manual encoding-length expansion immediately before "
                                            f"`{arith_tok}` (line {om_ln}); consider `enc_len` "
                                            "from `CslibFrontier.Tactic.EncLen`."
                                        ),
                                    ))
                                    seen_enc.add(s_ln)

                    # 15. supp-cases-bypass
                    if check_supp_cases and (
                        "mem_support_" in tb_body or "mem_supportWith_" in tb_body
                    ):
                        seen_supp: set[int] = set()
                        supp_lem_offs = [m.start() for m in _SUPP_LEMMA_RE.finditer(tb_body)]
                        if len(supp_lem_offs) >= 2:
                            supp_brackets: dict[int, int] | None = None
                            tb_len = len(tb_body)
                            n_starts = len(starts)
                            for sm in _SIMP_ONLY_OR_RW_RE.finditer(tb_body):
                                if supp_brackets is None:
                                    supp_brackets = _square_bracket_matches(tb_body)
                                close_idx = supp_brackets.get(sm.end() - 1)
                                if close_idx is None:
                                    continue
                                lo_i = bisect.bisect_left(supp_lem_offs, sm.end())
                                if (
                                    lo_i + 1 >= len(supp_lem_offs)
                                    or supp_lem_offs[lo_i + 1] >= close_idx
                                ):
                                    continue
                                e_ln = _line_of(starts, body_abs + close_idx)
                                line_end = (
                                    min(tb_len, starts[e_ln] - 1 - body_abs)
                                    if e_ln < n_starts
                                    else tb_len
                                )
                                at_m = _AT_HYPS_RE.match(tb_body, close_idx + 1, line_end)
                                if at_m is None:
                                    continue
                                s_ln = _line_of(starts, body_abs + sm.start())
                                if s_ln not in seen_supp and _span_in_ranges(
                                    s_ln, e_ln, changed_ranges
                                ):
                                    hyps = at_m.group(1).split()
                                    if len(hyps) == 1:
                                        supp_msg = (
                                            f"Manual support-membership expansion at `{hyps[0]}`; "
                                            f"consider `supp_cases {hyps[0]}` from "
                                            "`CslibFrontier.Tactic.SuppCases`."
                                        )
                                    else:
                                        hyp_list = ", ".join(f"`{h}`" for h in hyps)
                                        supp_msg = (
                                            f"Manual support-membership expansion at {hyp_list}; "
                                            "consider `supp_cases` from "
                                            "`CslibFrontier.Tactic.SuppCases`."
                                        )
                                    findings.append(Finding(
                                        rule="supp-cases-bypass",
                                        path=rel_path,
                                        line=s_ln,
                                        message=supp_msg,
                                    ))
                                    seen_supp.add(s_ln)
                        supp_scope: _LineScopeIndex | None = None
                        prev_mp_ln: int | None = None
                        for b_idx, ln_txt in enumerate(body_lines):
                            if not ln_txt.strip():
                                continue
                            mp_count = _count_supp_mp_inversions(ln_txt)
                            if not mp_count:
                                continue
                            ln_no = body_first_line + b_idx
                            if supp_scope is None:
                                supp_scope = _get_scope_index()
                            paired_start: int | None = None
                            if (
                                prev_mp_ln is not None
                                and _same_branch_within(
                                    syntax_lines,
                                    prev_mp_ln,
                                    ln_no,
                                    10,
                                    stop_on_have=True,
                                    scope_index=supp_scope,
                                )
                                and not any(
                                    _SUPP_MP_BOUNDARY_RE.search(syntax_lines[mid - 1])
                                    for mid in range(prev_mp_ln + 1, ln_no)
                                )
                            ):
                                paired_start = prev_mp_ln
                            elif mp_count >= 2:
                                paired_start = ln_no
                            if paired_start is not None:
                                if paired_start not in seen_supp and (
                                    _line_in_ranges(paired_start, changed_ranges)
                                    or _line_in_ranges(ln_no, changed_ranges)
                                ):
                                    findings.append(Finding(
                                        rule="supp-cases-bypass",
                                        path=rel_path,
                                        line=paired_start,
                                        message=(
                                            "Chained manual `.mp`/`.1` support-membership "
                                            f"inversions (lines {paired_start}-{ln_no}); "
                                            "consider `supp_cases` from "
                                            "`CslibFrontier.Tactic.SuppCases`."
                                        ),
                                    ))
                                    seen_supp.add(paired_start)
                                    prev_mp_ln = None
                                else:
                                    prev_mp_ln = ln_no
                            else:
                                prev_mp_ln = ln_no

                    # 16. wram-omega-bypass
                    if (
                        check_wram_omega
                        and "omega" in tb_body
                        and ("unfold" in tb_body or "dsimp" in tb_body or "simp" in tb_body)
                    ):
                        seen_wram: set[int] = set()
                        local_bindings: list[tuple[int, str]] | None = None
                        wram_brackets: dict[int, int] | None = None
                        tb_len_wram = len(tb_body)
                        n_starts_wram = len(starts)
                        for wm in _WRAM_UNFOLD_CMD_RE.finditer(tb_body):
                            if _WRAM_TRY_PREFIX_RE.search(tb_body[max(0, wm.start() - 8):wm.start()]):
                                continue
                            s_ln = _line_of(starts, body_abs + wm.start())
                            if s_ln in seen_wram:
                                continue
                            is_unfold = wm.group(1) is not None
                            close_idx: int | None = None
                            if is_unfold:
                                end_off = wm.end()
                                is_simp_only = False
                            else:
                                if wram_brackets is None:
                                    wram_brackets = _square_bracket_matches(tb_body)
                                close_idx = wram_brackets.get(wm.end() - 1)
                                if close_idx is None:
                                    continue
                                end_off = close_idx + 1
                                is_simp_only = wm.group(3).startswith("simp")
                            e_ln = _line_of(starts, body_abs + end_off - 1)
                            line_end = max(
                                end_off,
                                min(tb_len_wram, starts[e_ln] - 1 - body_abs)
                                if e_ln < n_starts_wram
                                else tb_len_wram,
                            )
                            om_ln = _immediately_followed_by_omega(
                                body_lines,
                                body_first_line,
                                s_ln,
                                e_ln,
                                tb_body,
                                end_off,
                                line_end,
                                allow_at=not is_unfold,
                                before_buf=syntax,
                                before_start=starts[s_ln - 1],
                                before_end=body_abs + wm.start(),
                            )
                            if om_ln is None or not _span_in_ranges(s_ln, om_ln, changed_ranges):
                                continue
                            if is_unfold:
                                raw_args = wm.group(2)
                                at_m = _WRAM_AT_RE.search(raw_args)
                                defs_part = raw_args[:at_m.start()] if at_m else raw_args
                            else:
                                assert close_idx is not None
                                defs_part = tb_body[wm.end():close_idx]
                            raw_toks = _WRAM_IDENT_RE.findall(defs_part)
                            if not raw_toks:
                                continue
                            if is_simp_only and not all(
                                _WRAM_FITS_TOK_RE.fullmatch(t)
                                or t.rsplit(".", 1)[-1] in local_wram_arith
                                for t in raw_toks
                            ):
                                continue
                            leaf_toks = {t.rsplit(".", 1)[-1] for t in raw_toks}
                            matched_wa = sorted(leaf_toks & local_wram_arith)
                            if is_wram_file and _WRAM_FITS_TOK_RE.search(defs_part):
                                if check_fits_suggest and not matched_wa:
                                    wram_msg = (
                                        "Manual unfolding of `Fits` immediately before `omega` "
                                        f"(line {om_ln}); consider `fits` (from "
                                        "`CslibFrontier.Tactic.Fits`) or `wram_omega` (from "
                                        "`CslibFrontier.Tactic.WramOmega`)."
                                    )
                                else:
                                    wram_msg = (
                                        "Manual unfolding of `Fits` immediately before `omega` "
                                        f"(line {om_ln}); consider `wram_omega` from "
                                        "`CslibFrontier.Tactic.WramOmega`."
                                    )
                            elif matched_wa:
                                shown = ", ".join(f"`{name}`" for name in matched_wa[:3])
                                wram_msg = (
                                    f"Manual unfolding of `@[wram_arith]` definition(s) ({shown}) "
                                    f"immediately before `omega` (line {om_ln}); consider "
                                    "`wram_omega` from `CslibFrontier.Tactic.WramOmega`."
                                )
                            elif (
                                not is_simp_only
                                and "WordRAM" in rel_path
                                and not _WRAM_NON_LOCAL_STOP_RE.search(defs_part)
                            ):
                                if local_bindings is None:
                                    local_bindings = _local_wram_bindings(tb_body)
                                active_locals = {
                                    name for off, name in local_bindings if off < wm.start()
                                }
                                domain_toks = {
                                    t for t in raw_toks
                                    if not t.startswith(_WRAM_STDLIB_PREFIXES)
                                    and t not in active_locals
                                }
                                if len(domain_toks) < 2:
                                    continue
                                wram_msg = (
                                    f"Manual `unfold`/`dsimp only` of {len(domain_toks)} "
                                    f"definitions immediately before `omega` (line {om_ln}) in a "
                                    "WordRAM proof; consider tagging layout/bound definitions "
                                    "`@[wram_arith]` and using `wram_omega` from "
                                    "`CslibFrontier.Tactic.WramOmega`."
                                )
                            else:
                                continue
                            findings.append(Finding(
                                rule="wram-omega-bypass",
                                path=rel_path,
                                line=s_ln,
                                message=wram_msg,
                            ))
                            seen_wram.add(s_ln)

                    # 18. negligible-bypass
                    if (
                        check_negligible
                        and not _cmd_has_tactic_call(
                            decl_syntax, ("negligible",), _NEG_TACTIC_CALL_RE
                        )
                        and not _NEG_NOT_RE.search(tb_body)
                        and (
                            "negligible_" in tb_body
                            or "Negligible." in tb_body
                            or "Negligible" in sig_syn
                        )
                    ):
                        b_lines = sorted({
                            _line_of(starts, body_abs + m.start())
                            for m in _NEG_BOUND_RE.finditer(tb_body)
                        })
                        cm_lines = [
                            _line_of(starts, body_abs + m.start())
                            for m in _NEG_COMB_RE.finditer(tb_body)
                        ]
                        neg_hit_ln: int | None = None
                        neg_kind = ""
                        if b_lines:
                            neg_scope = _get_scope_index()
                            cm_line_set = set(cm_lines)
                            all_comb_set = set(cm_line_set)
                            for m in _NEG_NEAR_COMB_RE.finditer(tb_body):
                                mln = _line_of(starts, body_abs + m.start())
                                if 1 <= mln <= len(syntax_lines) and not _NEG_POLY_LINE_RE.search(
                                    syntax_lines[mln - 1]
                                ):
                                    all_comb_set.add(mln)
                            comb_by_head: dict[int, list[int]] = {}
                            for cln in sorted(all_comb_set):
                                comb_by_head.setdefault(neg_scope.stmt_head[cln], []).append(cln)
                            have_comb_entries: list[tuple[int, str]] = []
                            for cln in sorted(all_comb_set):
                                if 1 <= cln <= len(syntax_lines):
                                    ct = syntax_lines[cln - 1]
                                    if _STRIDE_TERM_HAVE_LET_RE.match(ct):
                                        hm = _NEG_HAVE_NAME_RE.match(ct)
                                        if hm is not None:
                                            have_comb_entries.append((cln, hm.group(1)))
                            have_comb_lines = [cln for cln, _ in have_comb_entries]
                            for bln in b_lines:
                                comb_lines: list[int] = []
                                cands = comb_by_head.get(neg_scope.stmt_head[bln])
                                if cands:
                                    lo_i = bisect.bisect_left(cands, bln - 10)
                                    hi_i = bisect.bisect_right(cands, bln + 10)
                                    comb_lines.extend(
                                        cln for cln in cands[lo_i:hi_i]
                                        if _same_branch_within(
                                            syntax_lines,
                                            bln,
                                            cln,
                                            10,
                                            stop_on_have=True,
                                            scope_index=neg_scope,
                                        )
                                    )
                                if not comb_lines and have_comb_entries:
                                    h_lo = bisect.bisect_left(have_comb_lines, bln - 3)
                                    h_hi = bisect.bisect_left(have_comb_lines, bln)
                                    if h_lo < h_hi:
                                        b_idents = set(_IDENT_RE.findall(syntax_lines[bln - 1]))
                                        comb_lines.extend(
                                            cln for cln, hname in have_comb_entries[h_lo:h_hi]
                                            if hname in b_idents
                                            and _same_branch_within(
                                                syntax_lines,
                                                cln,
                                                bln,
                                                3,
                                                stop_on_have=False,
                                                scope_index=neg_scope,
                                            )
                                            and not any(
                                                _SUPP_MP_BOUNDARY_RE.search(
                                                    syntax_lines[mid - 1]
                                                )
                                                for mid in range(cln + 1, bln)
                                            )
                                        )
                                if comb_lines and any(
                                    _line_in_ranges(ln, changed_ranges)
                                    for ln in (bln, *comb_lines)
                                ):
                                    neg_hit_ln = bln
                                    neg_kind = "upper-bound + closure combinator"
                                    break
                        if neg_hit_ln is None and len(cm_lines) >= 2:
                            if any(_line_in_ranges(ln, changed_ranges) for ln in cm_lines):
                                neg_hit_ln = cm_lines[0]
                                neg_kind = f"{len(cm_lines)} closure combinators"
                        if neg_hit_ln is not None:
                            if has_file_neg_tactic is None:
                                has_file_neg_tactic = _has_tactic_call(
                                    syntax, cmd_spans, ("negligible",), _NEG_TACTIC_CALL_RE
                                )
                            if has_neg_import and not has_file_neg_tactic:
                                neg_msg = (
                                    f"Manual `Negligible` proof ({neg_kind}; "
                                    "`CslibFrontier.Tactic.Negligible` is imported, but "
                                    "`negligible` is never invoked); consider `negligible` / "
                                    "`negligible using`."
                                )
                            elif has_file_neg_tactic:
                                neg_msg = (
                                    f"Manual `Negligible` proof ({neg_kind}) without invoking "
                                    "`negligible` in this declaration; consider `negligible` / "
                                    "`negligible using`."
                                )
                            else:
                                neg_msg = (
                                    f"Manual `Negligible` proof ({neg_kind}); consider "
                                    "`negligible` / `negligible using` from "
                                    "`CslibFrontier.Tactic.Negligible`."
                                )
                            findings.append(Finding(
                                rule="negligible-bypass",
                                path=rel_path,
                                line=neg_hit_ln,
                                message=neg_msg,
                            ))

                    # 19. ennreal-to-real-bypass
                    if (
                        check_ennreal_to_real
                        and "ENNReal." in tb_body
                        and "ennreal_to_real" not in tb_body
                    ):
                        _scan_ennreal_push_bypass(
                            findings,
                            rule="ennreal-to-real-bypass",
                            push_label="ENNReal.toReal",
                            tactic_name="ennreal_to_real",
                            module_name="CslibFrontier.Tactic.ENNRealToReal",
                            push_all_re=_ENN_PUSH_ALL_RE,
                            push_side_re=_ENN_PUSH_SIDE_RE,
                            bridge_re=_ENN_BRIDGE_RE,
                            push_nontriv_re=_ENN_PUSH_NONTRIV_RE,
                            rel_path=rel_path,
                            tb_body=tb_body,
                            body_abs=body_abs,
                            starts=starts,
                            syntax_lines=syntax_lines,
                            changed_ranges=changed_ranges,
                            get_scope_index=_get_scope_index,
                        )

                    # 20. game-hop-bypass
                    if (
                        check_game_hop
                        and ("advantage_" in tb_body or "CloseTo." in tb_body)
                    ):
                        tri_hit_ln: int | None = None
                        if not _GH_TRANS_CALL_RE.search(tb_body):
                            tri_lines = [
                                _line_of(starts, body_abs + m.start())
                                for m in _GH_TRIANGLE_RE.finditer(tb_body)
                            ]
                            if len(tri_lines) >= 2 and any(
                                _line_in_ranges(ln, changed_ranges) for ln in tri_lines
                            ):
                                findings.append(Finding(
                                    rule="game-hop-bypass",
                                    path=rel_path,
                                    line=tri_lines[0],
                                    message=(
                                        f"Chained manual game-hop triangle steps ({len(tri_lines)} "
                                        "calls); consider `game_trans` from "
                                        "`CslibFrontier.Tactic.GameHop`."
                                    ),
                                ))
                                tri_hit_ln = tri_lines[0]
                            elif len(tri_lines) == 1:
                                tln = tri_lines[0]
                                tri_sup_lines = [
                                    _line_of(starts, body_abs + m.start())
                                    for m in _GH_TRI_SUPPORT_RE.finditer(tb_body)
                                ]
                                near_tri_sup = [
                                    sln for sln in tri_sup_lines
                                    if _same_branch_within(
                                        syntax_lines, tln, sln, 6, scope_index=_get_scope_index()
                                    )
                                ]
                                if near_tri_sup and any(
                                    _line_in_ranges(ln, changed_ranges)
                                    for ln in [tln, *near_tri_sup]
                                ):
                                    findings.append(Finding(
                                        rule="game-hop-bypass",
                                        path=rel_path,
                                        line=tln,
                                        message=(
                                            "Manual game-hop triangle step with symmetry/coercion "
                                            "plumbing; consider `game_trans` from "
                                            "`CslibFrontier.Tactic.GameHop`."
                                        ),
                                    ))
                                    tri_hit_ln = tln
                        if not _GH_PEEL_CALL_RE.search(tb_body):
                            peel_lines = [
                                _line_of(starts, body_abs + m.start())
                                for m in _GH_PEEL_RE.finditer(tb_body)
                            ]
                            if len(peel_lines) >= 2:
                                gh_scope = _get_scope_index()
                                for p_idx in range(len(peel_lines) - 1):
                                    l1, l2 = peel_lines[p_idx], peel_lines[p_idx + 1]
                                    if (
                                        l1 != tri_hit_ln
                                        and _same_branch_within(
                                            syntax_lines,
                                            l1,
                                            l2,
                                            15,
                                            stop_on_have=True,
                                            scope_index=gh_scope,
                                        )
                                        and (
                                            _line_in_ranges(l1, changed_ranges)
                                            or _line_in_ranges(l2, changed_ranges)
                                        )
                                    ):
                                        findings.append(Finding(
                                            rule="game-hop-bypass",
                                            path=rel_path,
                                            line=l1,
                                            message=(
                                                "Chained manual bind-peeling steps "
                                                f"(lines {l1}-{l2}); consider `peel_binds` from "
                                                "`CslibFrontier.Tactic.GameHop`."
                                            ),
                                        ))
                                        break

                    # 22. fits-bypass
                    if (
                        check_fits_bypass
                        and "of_le" in tb_body
                        and not _FITS_TACTIC_CALL_RE.search(tb_body)
                    ):
                        for fm in _FITS_OF_LE_RE.finditer(tb_body):
                            f_ln = _line_of(starts, body_abs + fm.start())
                            arg_span = _fits_of_le_arg_span(tb_body, fm.end())
                            if (
                                _fits_is_linear_bound(fm.group(0), arg_span)
                                and _line_in_ranges(f_ln, changed_ranges)
                            ):
                                findings.append(Finding(
                                    rule="fits-bypass",
                                    path=rel_path,
                                    line=f_ln,
                                    message=(
                                        f"Manual linear `{fm.group(0)}` word-size bound; consider "
                                        "`fits` from `CslibFrontier.Tactic.Fits`."
                                    ),
                                ))
                                break

                    # 23. stride-omega-bypass
                    if (
                        check_stride_omega
                        and "Nat." in tb_body
                        and not _STRIDE_OMEGA_CALL_RE.search(tb_body)
                        and not _STRIDE_EXCL_RE.search(decl_syntax)
                    ):
                        mul_hits = _dedup_line_hits(
                            [
                                (_line_of(starts, body_abs + m.start()), m.start(), m.end())
                                for m in _STRIDE_MUL_RE.finditer(tb_body)
                            ],
                            max_per_line=2,
                        )
                        succ_hits = _dedup_line_hits(
                            [
                                (_line_of(starts, body_abs + m.start()), m.start())
                                for m in _STRIDE_SUCC_MUL_RE.finditer(tb_body)
                            ],
                            max_per_line=2,
                        )
                        dm_hits = _dedup_line_hits(
                            [
                                (
                                    _line_of(starts, body_abs + m.start()),
                                    m.start(),
                                    m.end(),
                                    m.group(0),
                                )
                                for m in _STRIDE_DIVMOD_RE.finditer(tb_body)
                            ],
                            max_per_line=2,
                        )
                        dm_sup_hits = _dedup_line_hits(
                            [
                                (
                                    _line_of(starts, body_abs + m.start()),
                                    m.start(),
                                    m.group(0),
                                )
                                for m in _STRIDE_DIVMOD_SUP_RE.finditer(tb_body)
                            ],
                            max_per_line=2,
                        )
                        closing_om_hits = [
                            (
                                body_first_line + b_idx,
                                max(0, starts[body_first_line + b_idx - 1] - body_abs)
                                + max(0, ln_txt.rfind("omega")),
                            )
                            for b_idx, ln_txt in enumerate(body_lines)
                            if "omega" in ln_txt and _is_closing_omega_line(ln_txt)
                        ]
                        st_hit_ln: int | None = None
                        st_kind = ""
                        if mul_hits or dm_hits:
                            stride_scope = _get_scope_index()
                            stride_brackets = _stride_bracket_state(tb_body)
                            succ_lines = [ln for ln, _ in succ_hits]
                            dm_sup_lines = [ln for ln, _, _ in dm_sup_hits]
                            om_lines = [ln for ln, _ in closing_om_hits]
                        else:
                            stride_scope = None
                            stride_brackets = None
                            succ_lines = []
                            dm_sup_lines = []
                            om_lines = []
                        for mln, mstart, mend in mul_hits:
                            m_line = syntax_lines[mln - 1]
                            if _FITS_TACTIC_CALL_RE.search(m_line):
                                continue
                            has_have_same = bool(_STRIDE_HAVE_RE.search(m_line))
                            has_have_prev = (
                                not has_have_same
                                and mln > body_first_line
                                and bool(_STRIDE_HAVE_RE.search(syntax_lines[mln - 2]))
                                and _same_branch_within(
                                    syntax_lines,
                                    mln - 1,
                                    mln,
                                    1,
                                    stop_on_calc=True,
                                    scope_index=stride_scope,
                                )
                            )
                            s_lo = bisect.bisect_left(succ_lines, mln - 4)
                            s_hi = bisect.bisect_right(succ_lines, mln + 4)
                            near_succ = [
                                sln for sln, sstart in succ_hits[s_lo:s_hi]
                                if _stride_same_goal_within(
                                    tb_body,
                                    syntax_lines,
                                    mln,
                                    mstart,
                                    sln,
                                    sstart,
                                    4,
                                    scope_index=stride_scope,
                                    bracket_state=stride_brackets,
                                )
                                and _stride_a1_linked(
                                    syntax_lines, mln, sln, has_have_same, has_have_prev
                                )
                            ]
                            if near_succ and any(
                                _line_in_ranges(ln, changed_ranges) for ln in (mln, *near_succ)
                            ):
                                st_hit_ln = mln
                                st_kind = "strided product monotonicity + `succ_mul`/`mul_succ`"
                                break
                            has_pow_on_have = "^" in m_line or (
                                has_have_prev and "^" in syntax_lines[mln - 2]
                            )
                            if (has_have_same or has_have_prev) and not has_pow_on_have:
                                o_lo = bisect.bisect_right(om_lines, mln)
                                o_hi = bisect.bisect_right(om_lines, mln + 3)
                                near_om = [
                                    oln for oln, opos in closing_om_hits[o_lo:o_hi]
                                    if _stride_same_goal_within(
                                        tb_body,
                                        syntax_lines,
                                        mln,
                                        mstart,
                                        oln,
                                        opos,
                                        3,
                                        scope_index=stride_scope,
                                        bracket_state=stride_brackets,
                                    )
                                ]
                                m_col_end = body_abs + mend - starts[mln - 1]
                                has_same_om = _has_same_line_closing_omega(m_line, m_col_end)
                                if (
                                    near_om
                                    and any(
                                        _line_in_ranges(ln, changed_ranges)
                                        for ln in (mln, *near_om)
                                    )
                                ) or (
                                    has_same_om and _line_in_ranges(mln, changed_ranges)
                                ):
                                    st_hit_ln = mln
                                    st_kind = "strided product `have` + `omega`"
                                    break
                        if st_hit_ln is None and dm_hits:
                            assert stride_scope is not None
                            for dln, dstart, dend, dname in dm_hits:
                                d_line = syntax_lines[dln - 1]
                                if "^" in d_line or _FITS_TACTIC_CALL_RE.search(d_line):
                                    continue
                                ds_lo = bisect.bisect_left(dm_sup_lines, dln - 5)
                                ds_hi = bisect.bisect_right(dm_sup_lines, dln + 5)
                                near_dm_sup = [
                                    sln for sln, sstart, sname in dm_sup_hits[ds_lo:ds_hi]
                                    if _stride_divmod_sup_valid(
                                        syntax_lines, stride_scope, dln, dname, sln, sname
                                    )
                                    and _stride_same_goal_within(
                                        tb_body,
                                        syntax_lines,
                                        dln,
                                        dstart,
                                        sln,
                                        sstart,
                                        5,
                                        scope_index=stride_scope,
                                        bracket_state=stride_brackets,
                                    )
                                ]
                                if d_line.lstrip().startswith("(by"):
                                    near_dm_om = []
                                else:
                                    do_lo = bisect.bisect_right(om_lines, dln)
                                    do_hi = bisect.bisect_right(om_lines, dln + 5)
                                    near_dm_om = [
                                        oln for oln, opos in closing_om_hits[do_lo:do_hi]
                                        if _stride_same_goal_within(
                                            tb_body,
                                            syntax_lines,
                                            dln,
                                            dstart,
                                            oln,
                                            opos,
                                            5,
                                            scope_index=stride_scope,
                                            bracket_state=stride_brackets,
                                        )
                                    ]
                                d_col_end = body_abs + dend - starts[dln - 1]
                                has_same_dm_om = _has_same_line_closing_omega(d_line, d_col_end)
                                dm_partners = (*near_dm_sup, *near_dm_om)
                                if (
                                    dm_partners
                                    and any(
                                        _line_in_ranges(ln, changed_ranges)
                                        for ln in (dln, *dm_partners)
                                    )
                                ) or (
                                    has_same_dm_om and _line_in_ranges(dln, changed_ranges)
                                ):
                                    st_hit_ln = dln
                                    st_kind = "variable-divisor `div`/`mod` arithmetic"
                                    break
                        if st_hit_ln is not None:
                            findings.append(Finding(
                                rule="stride-omega-bypass",
                                path=rel_path,
                                line=st_hit_ln,
                                message=(
                                    f"Manual WordRAM {st_kind}; consider `stride_omega` from "
                                    "`CslibFrontier.Tactic.StrideOmega`."
                                ),
                            ))

                    # 24. growth-poly-bypass
                    if check_growth_poly and "PolyBounded." in tb_body:
                        gp_quals = list(_GP_QUAL_RE.finditer(tb_body))
                        gp_hit_ln: int | None = None
                        gp_kind = ""
                        if len(gp_quals) >= 2:
                            q_lines = [
                                _line_of(starts, body_abs + m.start()) for m in gp_quals
                            ]
                            if any(_line_in_ranges(ln, changed_ranges) for ln in q_lines):
                                gp_hit_ln = q_lines[0]
                                gp_kind = f"{len(gp_quals)} `PolyBounded.*` combinators"
                        elif len(gp_quals) == 1:
                            qm0 = gp_quals[0]
                            q_ln = _line_of(starts, body_abs + qm0.start())
                            win_start = qm0.start()
                            dot_win = tb_body[win_start:min(len(tb_body), qm0.end() + 120)]
                            dot_lines = [
                                _line_of(starts, body_abs + win_start + dm.end() - 1)
                                for dm in _GP_DOT_RE.finditer(dot_win)
                                if win_start + dm.end() > qm0.end()
                            ]
                            near_dots = [
                                dln for dln in dot_lines
                                if _same_branch_within(
                                    syntax_lines,
                                    q_ln,
                                    dln,
                                    6,
                                    stop_on_calc=True,
                                    scope_index=_get_scope_index(),
                                )
                            ]
                            if near_dots and any(
                                _line_in_ranges(ln, changed_ranges) for ln in (q_ln, *near_dots)
                            ):
                                gp_hit_ln = q_ln
                                gp_kind = "`PolyBounded.*` chained with dot combinator"
                        if gp_hit_ln is not None:
                            if has_gp_import:
                                gp_msg = (
                                    f"Manual `PolyBounded` proof ({gp_kind}; "
                                    "`ResourceBounds.Polynomial.Automation` is imported, but "
                                    "`growth_poly` is never invoked); consider `growth_poly`."
                                )
                            else:
                                gp_msg = (
                                    f"Manual `PolyBounded` proof ({gp_kind}); consider "
                                    "`growth_poly` from `CslibFrontier.Computability.Machines."
                                    "Turing.MultiTape.ResourceBounds.Polynomial.Automation`."
                                )
                            findings.append(Finding(
                                rule="growth-poly-bypass",
                                path=rel_path,
                                line=gp_hit_ln,
                                message=gp_msg,
                            ))

                    # 25. compute-degree-bypass
                    if (
                        check_compute_degree
                        and ("natDegree_" in tb_body or "degree_" in tb_body)
                        and not _COMPUTE_DEG_CALL_RE.search(tb_body)
                        and not _MV_POLY_RE.search(decl_syntax)
                    ):
                        comb_lines = sorted({
                            _line_of(starts, body_abs + m.start())
                            for m in _POLY_DEG_COMB_RE.finditer(tb_body)
                        })
                        all_deg_hits = _dedup_line_hits(
                            [
                                (_line_of(starts, body_abs + m.start()), m.start())
                                for m in _POLY_DEG_ALL_RE.finditer(tb_body)
                            ],
                            max_per_line=2,
                        )
                        if comb_lines and len(all_deg_hits) >= 2:
                            deg_scope = _get_scope_index()
                            deg_excl_lines, deg_target_excl = _poly_deg_excl_context(
                                sig_syn, body_lines, body_first_line
                            )
                            all_deg_lines = [ln for ln, _ in all_deg_hits]
                            body_last_line = body_first_line + len(body_lines) - 1
                            for cln in comb_lines:
                                if deg_target_excl.get(cln, False):
                                    continue
                                d_lo = bisect.bisect_left(all_deg_lines, cln - 8)
                                d_hi = bisect.bisect_right(all_deg_lines, cln + 8)
                                near_deg = [
                                    aln for aln, _ in all_deg_hits[d_lo:d_hi]
                                    if _same_branch_within(
                                        syntax_lines,
                                        cln,
                                        aln,
                                        8,
                                        stop_on_calc=True,
                                        stop_on_have=True,
                                        scope_index=deg_scope,
                                    )
                                ]
                                if len(near_deg) < 2:
                                    continue
                                win_lo = max(body_first_line, min(near_deg) - 2)
                                win_hi = min(body_last_line, max(near_deg) + 2)
                                if any(
                                    eln in deg_excl_lines
                                    and _same_branch_within(
                                        syntax_lines,
                                        cln,
                                        eln,
                                        10,
                                        stop_on_calc=True,
                                        stop_on_have=True,
                                        scope_index=deg_scope,
                                    )
                                    for eln in range(win_lo, win_hi + 1)
                                ):
                                    continue
                                if any(
                                    _line_in_ranges(ln, changed_ranges) for ln in near_deg
                                ):
                                    findings.append(Finding(
                                        rule="compute-degree-bypass",
                                        path=rel_path,
                                        line=cln,
                                        message=(
                                            f"Manual univariate polynomial degree bound "
                                            f"({len(near_deg)} degree lemmas); consider "
                                            "`compute_degree` / `compute_degree!` from "
                                            "`Mathlib.Tactic.ComputeDegree`."
                                        ),
                                    ))
                                    break

                    # 26. valid-prog-bypass
                    if check_valid_prog and (
                        "memoryCost_" in tb_body
                        or "ValidProg." in tb_body
                        or "validProg_" in tb_body
                    ):
                        emitted_vp = False
                        if "memoryCost_" in tb_body:
                            pc_nonpure_offs = [m.start() for m in _PC_NONPURE_RE.finditer(tb_body)]
                            if pc_nonpure_offs:
                                pc_all_offs = [m.start() for m in _PC_LEMMA_RE.finditer(tb_body)]
                                vp_brackets: dict[int, int] | None = None
                                tb_len_vp = len(tb_body)
                                n_starts_vp = len(starts)
                                for sm in _SIMP_ONLY_OR_RW_RE.finditer(tb_body):
                                    if vp_brackets is None:
                                        vp_brackets = _square_bracket_matches(tb_body)
                                    close_idx = vp_brackets.get(sm.end() - 1)
                                    if close_idx is None:
                                        continue
                                    open_end = sm.end()
                                    nonpure_count = (
                                        bisect.bisect_left(pc_nonpure_offs, close_idx)
                                        - bisect.bisect_left(pc_nonpure_offs, open_end)
                                    )
                                    if not nonpure_count:
                                        continue
                                    all_pc_count = (
                                        bisect.bisect_left(pc_all_offs, close_idx)
                                        - bisect.bisect_left(pc_all_offs, open_end)
                                    )
                                    e_ln = _line_of(starts, body_abs + close_idx)
                                    line_end = (
                                        min(tb_len_vp, starts[e_ln] - 1 - body_abs)
                                        if e_ln < n_starts_vp
                                        else tb_len_vp
                                    )
                                    if _VP_AT_RE.match(tb_body, close_idx + 1, line_end):
                                        continue
                                    s_ln = _line_of(starts, body_abs + sm.start())
                                    pc_span_end: int | None = None
                                    if nonpure_count >= 2 and _span_in_ranges(
                                        s_ln, e_ln, changed_ranges
                                    ):
                                        pc_span_end = e_ln
                                    elif all_pc_count >= 2:
                                        om_ln = _immediately_followed_by_omega(
                                            body_lines,
                                            body_first_line,
                                            s_ln,
                                            e_ln,
                                            tb_body,
                                            close_idx + 1,
                                            line_end,
                                            allow_at=False,
                                            before_buf=syntax,
                                            before_start=starts[s_ln - 1],
                                            before_end=body_abs + sm.start(),
                                        )
                                        if om_ln is not None and _span_in_ranges(
                                            s_ln, om_ln, changed_ranges
                                        ):
                                            pc_span_end = om_ln
                                    if pc_span_end is not None:
                                        if has_vp_import:
                                            pc_msg = (
                                                f"Manual `memoryCost` unfolding ({all_pc_count} "
                                                "lemmas; `CslibFrontier.Tactic.ValidProg` is "
                                                "imported, but `prog_cost`/`valid_prog` is never "
                                                "invoked); consider `prog_cost`."
                                            )
                                        else:
                                            pc_msg = (
                                                f"Manual `memoryCost` unfolding ({all_pc_count} "
                                                "lemmas); consider `prog_cost` from "
                                                "`CslibFrontier.Tactic.ValidProg`."
                                            )
                                        findings.append(Finding(
                                            rule="valid-prog-bypass",
                                            path=rel_path,
                                            line=s_ln,
                                            message=pc_msg,
                                        ))
                                        emitted_vp = True
                                        break
                        if not emitted_vp and (
                            "ValidProg." in tb_body or "validProg_" in tb_body
                        ):
                            vps = list(_VP_LEMMA_RE.finditer(tb_body))
                            if len(vps) >= 3:
                                vp_lines = [
                                    _line_of(starts, body_abs + m.start()) for m in vps
                                ]
                                if any(_line_in_ranges(ln, changed_ranges) for ln in vp_lines):
                                    if has_vp_import:
                                        vp_msg = (
                                            f"Manual `ValidProg` decomposition ({len(vps)} steps; "
                                            "`CslibFrontier.Tactic.ValidProg` is imported, but "
                                            "`valid_prog`/`prog_cost` is never invoked); consider "
                                            "`valid_prog`."
                                        )
                                    else:
                                        vp_msg = (
                                            f"Manual `ValidProg` decomposition ({len(vps)} steps); "
                                            "consider `valid_prog` from "
                                            "`CslibFrontier.Tactic.ValidProg`."
                                        )
                                    findings.append(Finding(
                                        rule="valid-prog-bypass",
                                        path=rel_path,
                                        line=vp_lines[0],
                                        message=vp_msg,
                                    ))

                    # 27. circuit-bound-bypass
                    if (
                        check_circuit_bound
                        and ("depth_" in tb_body or "depthWith_" in tb_body or "size_" in tb_body)
                        and not _CB_TACTIC_CALL_RE.search(tb_body)
                        and "≤" in sig_syn
                    ):
                        qual_hits = _dedup_line_hits(
                            [
                                (_line_of(starts, body_abs + m.start()), m.start())
                                for m in _CB_CIRCUIT_QUAL_RE.finditer(tb_body)
                            ],
                            max_per_line=1,
                        )
                        if qual_hits:
                            core_hits = _dedup_line_hits(
                                [
                                    (_line_of(starts, body_abs + m.start()), m.start())
                                    for m in _CB_CORE_RE.finditer(tb_body)
                                ],
                                max_per_line=2,
                            )
                            sup_hits = _dedup_line_hits(
                                [
                                    (_line_of(starts, body_abs + m.start()), m.start())
                                    for m in _CB_SUPPORT_RE.finditer(tb_body)
                                ],
                                max_per_line=2,
                            )
                            core_lines = [ln for ln, _ in core_hits]
                            sup_lines = [ln for ln, _ in sup_hits]
                            cb_scope = _get_scope_index()
                            for qln, qoff in qual_hits:
                                c_lo = bisect.bisect_left(core_lines, qln - 8)
                                c_hi = bisect.bisect_right(core_lines, qln + 8)
                                near_core = [
                                    (aln, aoff) for aln, aoff in core_hits[c_lo:c_hi]
                                    if _same_branch_within(
                                        syntax_lines,
                                        qln,
                                        aln,
                                        8,
                                        stop_on_calc=True,
                                        scope_index=cb_scope,
                                    )
                                ]
                                s_lo = bisect.bisect_left(sup_lines, qln - 6)
                                s_hi = bisect.bisect_right(sup_lines, qln + 6)
                                near_sup = [
                                    sln for sln, soff in sup_hits[s_lo:s_hi]
                                    if soff != qoff
                                    and _same_branch_within(
                                        syntax_lines,
                                        qln,
                                        sln,
                                        6,
                                        stop_on_calc=True,
                                        scope_index=cb_scope,
                                    )
                                ]
                                if (
                                    len(near_core) >= 2
                                    and any(aoff != qoff for _, aoff in near_core)
                                    and any(
                                        _line_in_ranges(aln, changed_ranges)
                                        for aln, _ in near_core
                                    )
                                ):
                                    findings.append(Finding(
                                        rule="circuit-bound-bypass",
                                        path=rel_path,
                                        line=qln,
                                        message=(
                                            f"Chained manual circuit/formula depth/size bounds "
                                            f"({len(near_core)} lemmas); consider `circuit_bound` "
                                            "from `CslibFrontier.Tactic.CircuitBound`."
                                        ),
                                    ))
                                    break
                                if near_sup and any(
                                    _line_in_ranges(ln, changed_ranges) for ln in (qln, *near_sup)
                                ):
                                    findings.append(Finding(
                                        rule="circuit-bound-bypass",
                                        path=rel_path,
                                        line=qln,
                                        message=(
                                            "Manual circuit/formula depth/size bound paired with "
                                            "`max_le`/`add_le_add`/wiring plumbing; consider "
                                            "`circuit_bound` from "
                                            "`CslibFrontier.Tactic.CircuitBound`."
                                        ),
                                    ))
                                    break

                    # 28. fin-index-bypass
                    if (
                        check_fin_index
                        and "Fin." in tb_body
                        and "omega" in tb_body
                        and not _cmd_has_tactic_call(
                            decl_syntax, ("fin_index",), _FIN_INDEX_CALL_RE
                        )
                    ):
                        fin_all_hits = [
                            (m.start(), m.group(0)) for m in _FIN_ALL_RE.finditer(tb_body)
                        ]
                        if fin_all_hits or "Fin.val_" in tb_body:
                            fin_all_offs = [off for off, _ in fin_all_hits]
                            n_fin = len(fin_all_hits)
                            next_diff = [n_fin] * n_fin
                            for i_fin in range(n_fin - 2, -1, -1):
                                next_diff[i_fin] = (
                                    i_fin + 1
                                    if fin_all_hits[i_fin][1] != fin_all_hits[i_fin + 1][1]
                                    else next_diff[i_fin + 1]
                                )
                            fin_core_offs = [m.start() for m in _FIN_CORE_RE.finditer(tb_body)]
                            fin_excl_offs = sorted(
                                [m.start() for m in _FIN_EXCL_RE.finditer(tb_body)]
                                + [m.start(1) for m in _FIN_ERASE_RE.finditer(tb_body)]
                            )
                            fin_brackets: dict[int, int] | None = None
                            open_sq_offs: list[int] | None = None
                            tb_len_fi = len(tb_body)
                            n_starts_fi = len(starts)
                            for sm in _SIMP_OR_RW_RE.finditer(tb_body):
                                if fin_brackets is None:
                                    fin_brackets = _square_bracket_matches(tb_body)
                                    open_sq_offs = sorted(fin_brackets)
                                close_idx = fin_brackets.get(sm.end() - 1)
                                if close_idx is None:
                                    continue
                                open_end = sm.end()
                                if _has_offset_in_range(fin_excl_offs, open_end, close_idx):
                                    continue
                                is_bare_simp = (
                                    sm.group(0).startswith("simp")
                                    and "only" not in sm.group(0)
                                )
                                is_multi_fin = False
                                if not is_bare_simp and _has_offset_in_range(
                                    fin_core_offs, open_end, close_idx
                                ):
                                    lo_f = bisect.bisect_left(fin_all_offs, open_end)
                                    if (
                                        lo_f < n_fin
                                        and next_diff[lo_f] < n_fin
                                        and fin_all_offs[next_diff[lo_f]] < close_idx
                                    ):
                                        is_multi_fin = True
                                assert open_sq_offs is not None
                                is_bare_simp_fin_val = (
                                    is_bare_simp
                                    and not _has_offset_in_range(open_sq_offs, open_end, close_idx)
                                    and bool(_FIN_VAL_ONLY_RE.match(tb_body, open_end, close_idx))
                                )
                                if is_multi_fin or is_bare_simp_fin_val:
                                    s_ln = _line_of(starts, body_abs + sm.start())
                                    e_ln = _line_of(starts, body_abs + close_idx)
                                    line_end = (
                                        min(tb_len_fi, starts[e_ln] - 1 - body_abs)
                                        if e_ln < n_starts_fi
                                        else tb_len_fi
                                    )
                                    om_ln = _immediately_followed_by_omega(
                                        body_lines,
                                        body_first_line,
                                        s_ln,
                                        e_ln,
                                        tb_body,
                                        close_idx + 1,
                                        line_end,
                                        allow_at=True,
                                        before_buf=syntax,
                                        before_start=starts[s_ln - 1],
                                        before_end=body_abs + sm.start(),
                                    )
                                    if om_ln is not None and _span_in_ranges(
                                        s_ln, om_ln, changed_ranges
                                    ):
                                        if has_file_fin_index_tactic is None:
                                            has_file_fin_index_tactic = _has_tactic_call(
                                                syntax,
                                                cmd_spans,
                                                ("fin_index",),
                                                _FIN_INDEX_CALL_RE,
                                            )
                                        n_lems = max(
                                            len(set(_FIN_ALL_RE.findall(tb_body[open_end:close_idx]))),
                                            1,
                                        )
                                        lem_desc = (
                                            f"{n_lems} lemmas"
                                            if n_lems >= 2
                                            else "`simp [Fin.val_*]`"
                                        )
                                        if has_fin_index_import and not has_file_fin_index_tactic:
                                            fi_msg = (
                                                f"Manual `Fin` value expansion ({lem_desc}) "
                                                f"immediately before `omega` (line {om_ln}; "
                                                "`CslibFrontier.Tactic.FinIndex` is imported, but "
                                                "`fin_index` is never invoked); consider "
                                                "`fin_index`."
                                            )
                                        elif has_file_fin_index_tactic:
                                            fi_msg = (
                                                f"Manual `Fin` value expansion ({lem_desc}) "
                                                f"immediately before `omega` (line {om_ln}) "
                                                "without invoking `fin_index` in this "
                                                "declaration; consider `fin_index`."
                                            )
                                        else:
                                            fi_msg = (
                                                f"Manual `Fin` value expansion ({lem_desc}) "
                                                f"immediately before `omega` (line {om_ln}); "
                                                "consider `fin_index` from "
                                                "`CslibFrontier.Tactic.FinIndex`."
                                            )
                                        findings.append(Finding(
                                            rule="fin-index-bypass",
                                            path=rel_path,
                                            line=s_ln,
                                            message=fi_msg,
                                        ))
                                        break

                    # 29. ennreal-to-nnreal-bypass
                    if (
                        check_ennreal_to_nnreal
                        and "ENNReal." in tb_body
                        and "toNNReal" in tb_body
                        and not _cmd_has_tactic_call(
                            decl_syntax, ("ennreal_to_nnreal",), _ENN_NN_TACTIC_CALL_RE
                        )
                    ):
                        _scan_ennreal_push_bypass(
                            findings,
                            rule="ennreal-to-nnreal-bypass",
                            push_label="ENNReal.toNNReal",
                            tactic_name="ennreal_to_nnreal",
                            module_name="CslibFrontier.Tactic.ENNRealToNNReal",
                            push_all_re=_ENN_NN_PUSH_ALL_RE,
                            push_side_re=_ENN_NN_PUSH_SIDE_RE,
                            bridge_re=_ENN_NN_BRIDGE_RE,
                            push_nontriv_re=_ENN_NN_PUSH_NONTRIV_RE,
                            rel_path=rel_path,
                            tb_body=tb_body,
                            body_abs=body_abs,
                            starts=starts,
                            syntax_lines=syntax_lines,
                            changed_ranges=changed_ranges,
                            get_scope_index=_get_scope_index,
                        )

                    # 30. total-degree-bypass
                    if (
                        check_total_degree
                        and "totalDegree_" in tb_body
                        and not _cmd_has_tactic_call(
                            decl_syntax, ("total_degree",), _TD_TACTIC_CALL_RE
                        )
                        and ("≤" in sig_syn or "≤" in tb_body or "_le" in tb_body)
                        and not _TD_LT_TARGET_RE.search(sig_syn)
                    ):
                        td_comb_lines = sorted({
                            _line_of(starts, body_abs + m.start())
                            for m in _TD_COMB_RE.finditer(tb_body)
                        })
                        td_all_hits = sorted({
                            (_line_of(starts, body_abs + m.start()), m.group(1))
                            for m in _TD_LEMMA_RE.finditer(tb_body)
                        })
                        if td_comb_lines and len({name for _, name in td_all_hits}) >= 2:
                            td_scope = _get_scope_index()
                            td_all_lines = [ln for ln, _ in td_all_hits]
                            td_lt_lines = {
                                _line_of(starts, body_abs + m.start())
                                for m in _TD_LT_TARGET_RE.finditer(tb_body)
                            }
                            body_last_line = min(
                                len(syntax_lines), body_first_line + len(body_lines) - 1
                            )
                            for cln in td_comb_lines:
                                if cln in td_lt_lines:
                                    continue
                                d_lo = bisect.bisect_left(td_all_lines, cln - 10)
                                d_hi = bisect.bisect_right(td_all_lines, cln + 10)
                                near_td = [
                                    (aln, aname) for aln, aname in td_all_hits[d_lo:d_hi]
                                    if _same_branch_within(
                                        syntax_lines,
                                        cln,
                                        aln,
                                        10,
                                        stop_on_calc=True,
                                        stop_on_have=True,
                                        scope_index=td_scope,
                                    )
                                ]
                                distinct_names = {aname for _, aname in near_td}
                                if len(distinct_names) < 2:
                                    continue
                                near_lns = [aln for aln, _ in near_td]
                                if any(
                                    ln in td_lt_lines
                                    for ln in range(
                                        max(body_first_line, min(near_lns) - 2),
                                        min(body_last_line, max(near_lns) + 1) + 1,
                                    )
                                ):
                                    continue
                                if any(_line_in_ranges(ln, changed_ranges) for ln in near_lns):
                                    findings.append(Finding(
                                        rule="total-degree-bypass",
                                        path=rel_path,
                                        line=cln,
                                        message=(
                                            f"Manual `MvPolynomial.totalDegree` bound "
                                            f"({len(distinct_names)} distinct degree lemmas); "
                                            "consider `total_degree` from "
                                            "`CslibFrontier.Tactic.TotalDegree`."
                                        ),
                                    ))
                                    break

                    # 31. uniform-relabel-bypass
                    if check_uniform_relabel and (
                        "uniformOfFintype_" in tb_body or "PMF.bind_const" in tb_body
                    ):
                        ur_emitted = False
                        if (
                            "uniformOfFintype_" in tb_body
                            and not _cmd_has_tactic_call(
                                decl_syntax, ("relabel_uniform",), _UR_RELABEL_CALL_RE
                            )
                        ):
                            ur_hits = sorted({
                                _line_of(starts, body_abs + m.start())
                                for m in _UR_RELABEL_RE.finditer(tb_body)
                            })
                            if ur_hits:
                                specific_plumb_lines = sorted(
                                    ln for ln in {
                                        _line_of(starts, body_abs + m.start())
                                        for m in _UR_RELABEL_SPECIFIC_PLUMB_RE.finditer(tb_body)
                                    }
                                    if "⊢" in syntax_lines[ln - 1]
                                    or not _UR_AT_HYP_RE.search(syntax_lines[ln - 1])
                                )
                                congr_arg_funext_lines = sorted(
                                    ln for ln in {
                                        _line_of(starts, body_abs + m.start())
                                        for m in _UR_CONGR_ARG_FUNEXT_RE.finditer(tb_body)
                                    }
                                    if "⊢" in syntax_lines[ln - 1]
                                    or not _UR_AT_HYP_RE.search(syntax_lines[ln - 1])
                                )
                                general_plumb_lines = sorted(
                                    ln for ln in {
                                        _line_of(starts, body_abs + m.start())
                                        for m in _UR_RELABEL_GENERAL_PLUMB_RE.finditer(tb_body)
                                    }
                                    if "⊢" in syntax_lines[ln - 1]
                                    or not _UR_AT_HYP_RE.search(syntax_lines[ln - 1])
                                )
                                all_plumb_lines = sorted(
                                    set(specific_plumb_lines)
                                    | set(congr_arg_funext_lines)
                                    | set(general_plumb_lines)
                                )
                                if all_plumb_lines:
                                    ur_scope = _get_scope_index()
                                    nonbij_lines = {
                                        _line_of(starts, body_abs + m.start())
                                        for m in _UR_NONBIJ_EXCL_RE.finditer(tb_body)
                                    }
                                    body_last_line = min(
                                        len(syntax_lines), body_first_line + len(body_lines) - 1
                                    )
                                    for uln in ur_hits:
                                        u_line = syntax_lines[uln - 1]
                                        if "⊢" not in u_line and _UR_AT_HYP_RE.search(u_line):
                                            continue
                                        if any(
                                            ln in nonbij_lines
                                            for ln in range(
                                                max(body_first_line, uln - 2),
                                                min(body_last_line, uln + 2) + 1,
                                            )
                                        ):
                                            continue
                                        near_p: list[int] = []
                                        if _UR_EXACT_LINE_RE.match(u_line):
                                            s_lo = bisect.bisect_left(
                                                specific_plumb_lines, uln - 4
                                            )
                                            s_hi = bisect.bisect_right(
                                                specific_plumb_lines, uln + 4
                                            )
                                            near_p.extend(
                                                pln for pln in specific_plumb_lines[s_lo:s_hi]
                                                if _same_branch_within(
                                                    syntax_lines,
                                                    uln,
                                                    pln,
                                                    4,
                                                    stop_on_have=True,
                                                    scope_index=ur_scope,
                                                )
                                            )
                                            c_lo = bisect.bisect_left(
                                                congr_arg_funext_lines, uln - 2
                                            )
                                            c_hi = bisect.bisect_right(
                                                congr_arg_funext_lines, uln
                                            )
                                            near_p.extend(
                                                pln for pln in congr_arg_funext_lines[c_lo:c_hi]
                                                if _same_branch_within(
                                                    syntax_lines,
                                                    uln,
                                                    pln,
                                                    2,
                                                    stop_on_have=True,
                                                    scope_index=ur_scope,
                                                )
                                            )
                                        else:
                                            p_lo = bisect.bisect_left(all_plumb_lines, uln - 10)
                                            p_hi = bisect.bisect_right(all_plumb_lines, uln + 10)
                                            near_p.extend(
                                                pln for pln in all_plumb_lines[p_lo:p_hi]
                                                if _same_branch_within(
                                                    syntax_lines,
                                                    uln,
                                                    pln,
                                                    10,
                                                    stop_on_have=True,
                                                    scope_index=ur_scope,
                                                )
                                            )
                                        if near_p and any(
                                            _line_in_ranges(ln, changed_ranges)
                                            for ln in (uln, *near_p)
                                        ):
                                            findings.append(Finding(
                                                rule="uniform-relabel-bypass",
                                                path=rel_path,
                                                line=uln,
                                                message=(
                                                    "Manual `uniformOfFintype` relabeling paired "
                                                    "with `PMF`/equiv/bijectivity plumbing; "
                                                    "consider `relabel_uniform` from "
                                                    "`CslibFrontier.Tactic.UniformRelabel`."
                                                ),
                                            ))
                                            ur_emitted = True
                                            break
                        if (
                            not ur_emitted
                            and "PMF.bind_const" in tb_body
                            and not _cmd_has_tactic_call(
                                decl_syntax, ("drop_uniform",), _UR_DROP_CALL_RE
                            )
                        ):
                            bc_lines = sorted({
                                _line_of(starts, body_abs + m.start())
                                for m in _UR_BIND_CONST_RE.finditer(tb_body)
                            })
                            rev_bc_lines = {
                                _line_of(starts, body_abs + m.start())
                                for m in _UR_REV_BIND_CONST_RE.finditer(tb_body)
                            }
                            conv_lines = sorted({
                                _line_of(starts, body_abs + m.start())
                                for m in _UR_CONV_RE.finditer(tb_body)
                            })
                            peel_lines = sorted({
                                _line_of(starts, body_abs + m.start())
                                for m in _UR_DROP_PEEL_RE.finditer(tb_body)
                            })
                            if bc_lines and (conv_lines or peel_lines or "funext" in tb_body):
                                ur_scope = _get_scope_index()
                                for bln in bc_lines:
                                    btxt = syntax_lines[bln - 1]
                                    partner_lns: list[int] = []
                                    if bln in rev_bc_lines:
                                        c_lo = bisect.bisect_left(conv_lines, bln - 6)
                                        c_hi = bisect.bisect_right(conv_lines, bln)
                                        partner_lns.extend(
                                            cln for cln in conv_lines[c_lo:c_hi]
                                            if _same_branch_within(
                                                syntax_lines,
                                                cln,
                                                bln,
                                                6,
                                                stop_on_have=True,
                                                scope_index=ur_scope,
                                            )
                                        )
                                        p_lo = bisect.bisect_left(peel_lines, bln - 4)
                                        p_hi = bisect.bisect_right(peel_lines, bln + 4)
                                        partner_lns.extend(
                                            pln for pln in peel_lines[p_lo:p_hi]
                                            if _same_branch_within(
                                                syntax_lines,
                                                bln,
                                                pln,
                                                4,
                                                stop_on_have=True,
                                                scope_index=ur_scope,
                                            )
                                        )
                                    if not partner_lns and (
                                        _UR_DROP_PEEL_RE.search(btxt)
                                        or (".trans" in btxt and _UR_FUNEXT_RE.search(btxt))
                                    ):
                                        partner_lns.append(bln)
                                    if partner_lns and any(
                                        _line_in_ranges(ln, changed_ranges)
                                        for ln in (bln, *partner_lns)
                                    ):
                                        findings.append(Finding(
                                            rule="uniform-relabel-bypass",
                                            path=rel_path,
                                            line=min(bln, *partner_lns),
                                            message=(
                                                "Manual `PMF.bind_const` unused-sample "
                                                "introduction/elimination plumbing; consider "
                                                "`drop_uniform` from "
                                                "`CslibFrontier.Tactic.UniformRelabel`."
                                            ),
                                        ))
                                        break

                    # 32. wram-framed-bypass
                    wf_emitted = False
                    if check_wram_framed and not _WF_PM_EXCL_RE.search(decl_syntax):
                        if (
                            check_wram_framed_triple
                            and "FramedTriple." in tb_body
                            and not _cmd_has_tactic_call(
                                decl_syntax,
                                ("framed_triple", "framed_walk", "framed_triple_step"),
                                _WF_FT_CALL_RE,
                            )
                        ):
                            ft_lines = [
                                _line_of(starts, body_abs + m.start())
                                for m in _WF_FT_STEP_RE.finditer(tb_body)
                            ]
                            ft_nonpure = len(_WF_FT_NONPURE_RE.findall(tb_body))
                            if (
                                len(ft_lines) >= 3
                                and ft_nonpure >= 2
                                and any(_line_in_ranges(ln, changed_ranges) for ln in ft_lines)
                            ):
                                findings.append(Finding(
                                    rule="wram-framed-bypass",
                                    path=rel_path,
                                    line=ft_lines[0],
                                    message=(
                                        f"Manual `FramedTriple` stepping ({len(ft_lines)} steps); "
                                        "consider `framed_triple` / `framed_walk` from "
                                        "`CslibFrontier.Computability.WordRAM.Realization."
                                        "FramedLoop`."
                                    ),
                                ))
                                wf_emitted = True
                        if (
                            not wf_emitted
                            and check_wram_call
                            and ("WP." in tb_body or "rename_post" in tb_body)
                            and not _cmd_has_tactic_call(
                                decl_syntax, ("wram_call",), _WF_CALL_CALL_RE
                            )
                        ):
                            wc_lines = [
                                _line_of(starts, body_abs + m.start())
                                for m in _WF_WP_CALL_RE.finditer(tb_body)
                            ]
                            if (
                                len(wc_lines) >= 2
                                and _WF_WP_CONSUMER_RE.search(tb_body)
                                and any(_line_in_ranges(ln, changed_ranges) for ln in wc_lines)
                            ):
                                findings.append(Finding(
                                    rule="wram-framed-bypass",
                                    path=rel_path,
                                    line=wc_lines[0],
                                    message=(
                                        "Manual WordRAM `WP`/`ExecWithin` contract composition "
                                        f"({len(wc_lines)} steps); consider `wram_call` from "
                                        "`CslibFrontier.Computability.WordRAM.SymbolicExec.Call`."
                                    ),
                                ))
                                wf_emitted = True
                        if (
                            not wf_emitted
                            and check_wram_fold
                            and "loop_iter" in tb_body
                            and "loop_exit" in tb_body
                            and "WP.loop_list" not in tb_body
                            and not _cmd_has_tactic_call(
                                decl_syntax, ("wram_fold",), _WF_FOLD_CALL_RE
                            )
                        ):
                            m_iter = _WF_LOOP_ITER_RE.search(tb_body)
                            m_exit = _WF_LOOP_EXIT_RE.search(tb_body)
                            if (
                                m_iter is not None
                                and m_exit is not None
                                and _WF_IND_NIL_RE.search(tb_body)
                                and _WF_IND_CONS_RE.search(tb_body)
                            ):
                                iter_ln = _line_of(starts, body_abs + m_iter.start())
                                exit_ln = _line_of(starts, body_abs + m_exit.start())
                                if _line_in_ranges(iter_ln, changed_ranges) or _line_in_ranges(
                                    exit_ln, changed_ranges
                                ):
                                    findings.append(Finding(
                                        rule="wram-framed-bypass",
                                        path=rel_path,
                                        line=min(iter_ln, exit_ln),
                                        message=(
                                            "Manual list induction with `loop_iter`/`loop_exit`; "
                                            "consider `wram_fold` from `CslibFrontier."
                                            "Computability.WordRAM.SymbolicExec.ListLoop`."
                                        ),
                                    ))
                                    wf_emitted = True

                    # 33. framed-triple-unpack-bypass
                    if (
                        check_framed_triple_unpack
                        and not wf_emitted
                        and "framedTriple_iff" in tb_body
                    ):
                        ft_ret = _sig_codomain(_sig_return_type(sig_syn))
                        if _FT_RET_RE.search(ft_ret) and not _is_top_level_iff(ft_ret):
                            unpack_offs, has_repack = _framed_triple_unpack_info(tb_body)
                            if unpack_offs:
                                unpack_lines = [
                                    _line_of(starts, body_abs + off) for off in unpack_offs
                                ]
                                if any(_line_in_ranges(ln, changed_ranges) for ln in unpack_lines):
                                    if has_repack:
                                        ft_msg = (
                                            "Manual unpack+repack of `FramedTriple` via "
                                            "`framedTriple_iff*`; compose via "
                                            "`FramedTriple.{call,seq,weaken}` or "
                                            "`framed_triple`/`framed_walk` from "
                                            "`CslibFrontier.Computability.WordRAM."
                                            "Realization.FramedLoop`."
                                        )
                                    else:
                                        ft_msg = (
                                            "Manual unpack of `FramedTriple` via "
                                            "`framedTriple_iff*.mp`; compose via "
                                            "`FramedTriple.{call,seq,weaken,exists_eq}` or "
                                            "`.post`/`.modifies`/`.validHistory` projections."
                                        )
                                    findings.append(Finding(
                                        rule="framed-triple-unpack-bypass",
                                        path=rel_path,
                                        line=unpack_lines[0],
                                        message=ft_msg,
                                    ))

    findings.sort(key=lambda f: (f.path, f.line, f.rule))
    return findings


# --- Git / source loading -----------------------------------------------------------------------

def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True)


def _comparison_base(root: Path, base_ref: str, head_ref: str | None) -> str:
    resolved = _git(root, "rev-parse", "--verify", "--end-of-options", f"{base_ref}^{{commit}}")
    if resolved.returncode:
        raise RuntimeError(f"cannot resolve comparison base {base_ref}: {resolved.stderr.strip()}")
    base_sha = resolved.stdout.strip()
    target = head_ref or "HEAD"
    mb = _git(root, "merge-base", base_sha, target)
    return mb.stdout.strip() or base_sha


def _unquote_git_path(raw: str) -> str:
    """Decode a Git diff header path (either unquoted or C-quoted with octal UTF-8 escapes)."""
    # Unified diff headers (`---`/`+++`) append `\t` (or `\t<timestamp>`) after paths containing
    # spaces, including after a closing C-quote. Literal tabs inside filenames are C-escaped as
    # `\t`, so stripping from the first literal tab is safe before checking surrounding quotes.
    if "\t" in raw:
        raw = raw.split("\t", 1)[0]
    if len(raw) >= 2 and raw[0] == '"' and raw[-1] == '"':
        inner = raw[1:-1]
        buf = bytearray()
        i = 0
        n = len(inner)
        while i < n:
            ch = inner[i]
            if ch == "\\" and i + 1 < n:
                nxt = inner[i + 1]
                if nxt in _C_UNESCAPE_MAP:
                    buf.append(_C_UNESCAPE_MAP[nxt])
                    i += 2
                    continue
                if i + 3 < n and all(c in "01234567" for c in inner[i + 1:i + 4]):
                    buf.append(int(inner[i + 1:i + 4], 8))
                    i += 4
                    continue
            buf.extend(ch.encode("utf-8"))
            i += 1
        return buf.decode("utf-8", errors="replace")
    return raw


def _strip_diff_prefix(path: str, prefix: str) -> str | None:
    if path.startswith(prefix):
        return path[len(prefix):]
    return None


def _parse_diff_git_b_path(line: str) -> str | None:
    """Extract the decoded `b/` path from a `diff --git <a_tok> <b_tok>` header line."""
    rest = line[len("diff --git "):]
    if not rest:
        return None
    # Tokenize two paths: each token may be C-quoted `"..."` or unquoted.
    if rest.startswith('"'):
        # Scan past the first C-quoted token.
        i = 1
        n = len(rest)
        while i < n:
            if rest[i] == "\\" and i + 1 < n:
                i += 2
            elif rest[i] == '"':
                i += 1
                break
            else:
                i += 1
        if i >= n or rest[i] != " ":
            return None
        b_raw = rest[i + 1:]
        return _strip_diff_prefix(_unquote_git_path(b_raw), "b/")
    # Unquoted `a/<path> b/<path>`: when `--no-renames` is active, both halves match `<path>`.
    if rest.startswith("a/"):
        body = rest[2:]
        if body.endswith('"'):
            # Unquoted `a/...` paired with quoted `"b/..."`.
            sp = body.find(' "b/')
            if sp >= 0:
                return _strip_diff_prefix(_unquote_git_path(body[sp + 1:]), "b/")
        # For identical paths `a/X b/X`, `len(body) = 2*len(X) + 3` with ` b/` in the middle.
        if (len(body) - 3) % 2 == 0:
            half = (len(body) - 3) // 2
            if half > 0 and body[half:half + 3] == " b/" and body[:half] == body[half + 3:]:
                return body[:half]
        sp = body.rfind(" b/")
        if sp >= 0:
            return body[sp + 3:]
    return None


def _parse_diff(diff_text: str) -> ParsedDiff:
    """Parse `git diff -U0` output, handling unquoted and C-quoted paths, binary, and mode diffs."""
    ranges_by_file: dict[str, list[tuple[int, int]]] = {}
    hunk_files: set[str] = set()
    binary_files: set[str] = set()
    mode_changed_files: set[str] = set()

    current: str | None = None
    diff_header_path: str | None = None
    in_header = True
    for line in diff_text.splitlines():
        if line.startswith("diff --git "):
            diff_header_path = _parse_diff_git_b_path(line)
            current = None
            in_header = True
            continue
        if in_header:
            if line.startswith("old mode ") or line.startswith("new mode "):
                if diff_header_path is not None:
                    mode_changed_files.add(diff_header_path)
                continue
            if line.startswith("Binary files ") and line.endswith(" differ"):
                if diff_header_path is not None:
                    binary_files.add(diff_header_path)
                current = None
                continue
            if line.startswith("+++ "):
                raw = line[4:]
                if raw == "/dev/null":
                    current = None
                else:
                    decoded = _unquote_git_path(raw)
                    stripped = _strip_diff_prefix(decoded, "b/")
                    current = stripped if stripped is not None else decoded
                continue
        hm = _HUNK_RE.match(line)
        if hm:
            in_header = False
            if current is None:
                continue
            hunk_files.add(current)
            start = int(hm.group(1))
            count = 1 if hm.group(2) is None else int(hm.group(2))
            if count > 0:
                ranges_by_file.setdefault(current, []).append((start, start + count - 1))

    mode_only = frozenset(mode_changed_files - hunk_files - binary_files)
    return ParsedDiff(
        ranges_by_file=ranges_by_file,
        hunk_files=frozenset(hunk_files),
        binary_files=frozenset(binary_files),
        mode_only_files=mode_only,
    )


def _batch_read_commit_files(root: Path, commit: str, paths: list[str]) -> dict[str, str]:
    """Read multiple files at `commit` in a single `git cat-file --batch` call."""
    if not paths:
        return {}
    stdin_bytes = "".join(f"{commit}:{p}\n" for p in paths).encode("utf-8")
    proc = subprocess.run(
        ["git", "cat-file", "--batch"],
        cwd=root,
        input=stdin_bytes,
        capture_output=True,
        check=True,
    )
    out: dict[str, str] = {}
    buf = proc.stdout
    pos = 0
    for path in paths:
        nl = buf.index(b"\n", pos)
        header = buf[pos:nl].decode("utf-8", errors="replace")
        pos = nl + 1
        if header.endswith(" missing"):
            continue
        parts = header.split()
        size = int(parts[2])
        content = buf[pos:pos + size].decode("utf-8", errors="replace")
        pos += size + 1  # trailing newline after object payload
        out[path] = content
    return out


def load_targets(
    root: Path,
    *,
    base_ref: str,
    head_ref: str | None,
    scan_all: bool,
) -> LoadResult:
    """Return `LoadResult(targets, incomplete, had_changed_files)` for the files to scan."""
    if scan_all:
        if head_ref is not None:
            commit_proc = _git(
                root, "rev-parse", "--verify", "--end-of-options", f"{head_ref}^{{commit}}"
            )
            if commit_proc.returncode:
                raise RuntimeError(f"cannot resolve ref {head_ref}: {commit_proc.stderr.strip()}")
            archive = subprocess.check_output(
                ["git", "archive", commit_proc.stdout.strip(), "--", "CslibFrontier"], cwd=root
            )
            items: list[tuple[str, str, list[tuple[int, int]] | None]] = []
            with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
                for member in sorted(tar.getmembers(), key=lambda m: m.name):
                    if member.isfile() and member.name.endswith(".lean"):
                        extracted = tar.extractfile(member)
                        if extracted is not None:
                            items.append((
                                member.name,
                                extracted.read().decode("utf-8", errors="replace"),
                                None,
                            ))
            return LoadResult(targets=items, incomplete=[], had_changed_files=bool(items))
        lib_dir = root / "CslibFrontier"
        if not lib_dir.is_dir():
            return LoadResult(targets=[], incomplete=[], had_changed_files=False)
        items = [
            (
                str(p.relative_to(root).as_posix()),
                p.read_text(encoding="utf-8", errors="replace"),
                None,
            )
            for p in sorted(lib_dir.rglob("*.lean"))
            if not p.is_symlink()
        ]
        return LoadResult(targets=items, incomplete=[], had_changed_files=bool(items))

    head_commit: str | None = None
    if head_ref is not None:
        resolved_head = _git(
            root, "rev-parse", "--verify", "--end-of-options", f"{head_ref}^{{commit}}"
        )
        if resolved_head.returncode:
            raise RuntimeError(f"cannot resolve ref {head_ref}: {resolved_head.stderr.strip()}")
        head_commit = resolved_head.stdout.strip()
    base = _comparison_base(root, base_ref, head_commit)

    status_args = [
        "-c", "core.quotepath=false",
        "diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base,
    ]
    if head_commit is not None:
        status_args.append(head_commit)
    status_args += ["--", "CslibFrontier/"]
    status_proc = _git(root, *status_args)
    if status_proc.returncode:
        raise RuntimeError(f"git diff --name-status failed: {status_proc.stderr.strip()}")
    tokens = [tok for tok in status_proc.stdout.split("\0") if tok]
    added_files: set[str] = set()
    modified_files: list[str] = []
    for st, path in zip(tokens[0::2], tokens[1::2]):
        if not (path.startswith("CslibFrontier/") and path.endswith(".lean")):
            continue
        if st == "A":
            added_files.add(path)
        elif st != "D":
            modified_files.append(path)

    # Include untracked `.lean` files when scanning the working tree.
    if head_commit is None:
        untracked = _git(
            root, "-c", "core.quotepath=false",
            "ls-files", "--others", "--exclude-standard", "-z", "--", "CslibFrontier/",
        )
        if untracked.returncode == 0:
            for path in untracked.stdout.split("\0"):
                if path.startswith("CslibFrontier/") and path.endswith(".lean"):
                    added_files.add(path)

    had_changed_files = bool(added_files or modified_files)
    incomplete: list[str] = []
    ranges_by_file: dict[str, list[tuple[int, int]]] = {}
    if modified_files:
        diff_args = [
            "-c", "core.quotepath=false",
            "diff", "--no-ext-diff", "--no-renames", "--no-color",
            "--src-prefix=a/", "--dst-prefix=b/", "-U0", base,
        ]
        if head_commit is not None:
            diff_args.append(head_commit)
        diff_args += ["--", *modified_files]
        diff_proc = _git(root, *diff_args)
        if diff_proc.returncode:
            raise RuntimeError(f"git diff -U0 failed: {diff_proc.stderr.strip()}")
        parsed = _parse_diff(diff_proc.stdout)
        for path in modified_files:
            if path in parsed.binary_files:
                incomplete.append(f"{path}: binary diff; changed lines could not be inspected")
            elif path in parsed.hunk_files:
                file_ranges = parsed.ranges_by_file.get(path, [])
                if file_ranges:
                    ranges_by_file[path] = file_ranges
            elif path in parsed.mode_only_files:
                continue
            else:
                incomplete.append(
                    f"{path}: modified in git diff --name-status, but no interpretable patch "
                    "hunks were parsed"
                )

    selected_paths = sorted(added_files | set(ranges_by_file))
    if not selected_paths:
        return LoadResult(targets=[], incomplete=incomplete, had_changed_files=had_changed_files)

    if head_commit is not None:
        contents = _batch_read_commit_files(root, head_commit, selected_paths)
    else:
        contents = {}
        for path in selected_paths:
            full = root / path
            if full.is_file():
                try:
                    contents[path] = full.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    pass

    targets: list[tuple[str, str, list[tuple[int, int]] | None]] = []
    modified_selected: list[str] = []
    for path in selected_paths:
        text = contents.get(path)
        if text is None:
            incomplete.append(f"{path}: file contents could not be read")
            continue
        ranges = None if path in added_files else ranges_by_file.get(path, [])
        if ranges is not None and not ranges:
            continue
        targets.append((path, text, ranges))
        if ranges is not None:
            modified_selected.append(path)
    base_texts = (
        _batch_read_commit_files(root, base, modified_selected) if modified_selected else {}
    )
    return LoadResult(
        targets=targets,
        incomplete=incomplete,
        had_changed_files=had_changed_files,
        base_texts=base_texts,
    )


# --- Reporting ----------------------------------------------------------------------------------

def format_markdown(
    findings: list[Finding],
    files_scanned: int,
    limit: int,
    *,
    report_mode: bool = False,
    incomplete: list[str] = (),
) -> str:
    head = f"### {TITLE} (advisory)\n\n"
    lines: list[str] = []
    if not findings:
        if files_scanned == 0 and incomplete:
            lines.append(head + "No `CslibFrontier/` files were completely scanned.\n")
        else:
            lines.append(
                head
                + f"No tactic-adoption or hygiene findings across {files_scanned} file(s) scanned.\n"
            )
    else:
        counts = Counter(f.rule for f in findings)
        summary_parts = [
            f"`{rule}`: {n}" for rule, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))
        ]
        shown = findings[:limit] if limit > 0 else []
        more = f" Showing first {limit}." if 0 < limit < len(findings) else ""
        lines.append(
            head
            + f"{len(findings)} advisory finding(s) across {files_scanned} file(s) scanned"
            + f" ({', '.join(summary_parts)}).{more}\n"
        )
        if report_mode:
            lines.append("| Rule | Count |")
            lines.append("|---|---|")
            for rule, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])):
                lines.append(f"| `{rule}` | {n} |")
            lines.append("")
        for f in shown:
            lines.append(f"- `{f.rule}` ({f.path}:{f.line}): {f.message}")
    if incomplete:
        lines.append("")
        lines.append(
            f"**Incomplete coverage ({len(incomplete)} file(s) not fully scanned):**"
        )
        shown_inc = incomplete[:limit] if limit > 0 else incomplete
        for msg in shown_inc:
            lines.append(f"- {msg}")
    return "\n".join(lines).rstrip("\n") + "\n"


def format_annotations(
    findings: list[Finding],
    limit: int,
    *,
    incomplete: list[str] = (),
) -> list[str]:
    if limit <= 0:
        return []
    out = [
        f"::notice file={escape_github(f.path, prop=True)},line={f.line},"
        f"title={escape_github(f'Tactic adoption ({f.rule})', prop=True)}::"
        f"{escape_github(f.message)}"
        for f in findings[:limit]
    ]
    for msg in incomplete[:limit]:
        out.append(
            f"::warning title={escape_github('Tactic adoption (incomplete coverage)', prop=True)}::"
            f"{escape_github(msg)}"
        )
    return out


_WORKER_EXEMPTIONS: ClosureExemptions | None = None
_WORKER_BASE_TEXTS: dict[str, str] = {}


def _scan_target_worker(
    item: tuple[str, str, list[tuple[int, int]] | None],
) -> tuple[list[Finding], list[str]]:
    inc: list[str] = []
    found = scan_file(
        item[0],
        item[1],
        item[2],
        exemptions=_WORKER_EXEMPTIONS,
        incomplete=inc,
        base_text=_WORKER_BASE_TEXTS.get(item[0]),
    )
    return found, inc


def _scan_targets(
    targets: list[tuple[str, str, list[tuple[int, int]] | None]],
    *,
    exemptions: ClosureExemptions | None = None,
    base_texts: dict[str, str] | None = None,
) -> tuple[list[Finding], list[str]]:
    global _WORKER_EXEMPTIONS, _WORKER_BASE_TEXTS
    ex = exemptions if exemptions is not None else _default_exemptions()
    btexts = base_texts or {}
    workers = min(8, max(1, os.cpu_count() or 1))
    if workers > 1 and len(targets) >= 256 and sys.platform.startswith("linux"):
        import multiprocessing
        _WORKER_EXEMPTIONS = ex
        _WORKER_BASE_TEXTS = btexts
        try:
            ctx = multiprocessing.get_context("fork")
            findings: list[Finding] = []
            incomplete: list[str] = []
            with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as pool:
                for chunk, inc in pool.map(_scan_target_worker, targets, chunksize=32):
                    findings.extend(chunk)
                    incomplete.extend(inc)
            return findings, incomplete
        except (OSError, PermissionError, RuntimeError):
            pass
    findings = []
    incomplete = []
    for rel_path, text, ranges in targets:
        findings.extend(
            scan_file(
                rel_path,
                text,
                ranges,
                exemptions=ex,
                incomplete=incomplete,
                base_text=btexts.get(rel_path),
            )
        )
    return findings, incomplete


def run(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    scan_all = args.all or args.report
    loaded = load_targets(root, base_ref=args.base, head_ref=args.ref, scan_all=scan_all)
    if not loaded.targets and not loaded.incomplete:
        if loaded.had_changed_files:
            msg = f"### {TITLE} (advisory)\n\nNo added or modified lines in `CslibFrontier/` to scan.\n"
        else:
            msg = f"### {TITLE} (advisory)\n\nNo `CslibFrontier/` file added or modified.\n"
        print(msg, end="")
        if args.github and os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
                summary.write(msg)
        return 0

    if scan_all:
        preloaded = {p: t for p, t, _ in loaded.targets}
        exemptions = _compute_exemptions(root, preloaded=preloaded)
    else:
        head_commit: str | None = None
        if args.ref is not None:
            resolved_head = _git(
                root, "rev-parse", "--verify", "--end-of-options", f"{args.ref}^{{commit}}"
            )
            if resolved_head.returncode == 0:
                head_commit = resolved_head.stdout.strip()
        exemptions = _compute_exemptions(root, head_commit=head_commit)

    findings, scan_incomplete = _scan_targets(
        loaded.targets,
        exemptions=exemptions,
        base_texts=loaded.base_texts,
    )
    incomplete = loaded.incomplete + scan_incomplete
    files_scanned = len(loaded.targets) - len(scan_incomplete)

    report = format_markdown(
        findings,
        files_scanned,
        args.limit,
        report_mode=args.report,
        incomplete=incomplete,
    )
    print(report, end="")
    if args.github:
        for ann in format_annotations(findings, args.limit, incomplete=incomplete):
            print(ann)
        if os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
                summary.write(report)
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--base", default="origin/main",
        help="comparison ref; changes are taken from its merge base with HEAD/--ref (default origin/main)",
    )
    parser.add_argument(
        "--ref", default=None,
        help="inspect a committed revision instead of the working tree",
    )
    parser.add_argument(
        "--all", action="store_true",
        help="scan every Lean file under CslibFrontier/",
    )
    parser.add_argument(
        "--report", action="store_true",
        help="scan the whole library and include a per-rule summary table",
    )
    parser.add_argument(
        "--limit", type=int, default=DEFAULT_LIMIT,
        help=f"maximum findings listed and annotated (default {DEFAULT_LIMIT})",
    )
    parser.add_argument(
        "--github", action="store_true",
        help="write Markdown summary to $GITHUB_STEP_SUMMARY and emit ::notice annotations",
    )
    parser.add_argument(
        "--root", type=Path, default=ROOT,
        help="repository checkout to inspect (default: this repository)",
    )
    args = parser.parse_args(argv)
    try:
        return run(args)
    except (Exception, SystemExit) as error:  # advisory: never fail the caller
        if isinstance(error, SystemExit) and error.code == 0:
            return 0
        msg = f"### {TITLE} (advisory)\n\n{TITLE} skipped: the tool failed ({error}).\n"
        print(msg, end="")
        if args.github and os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
                summary.write(msg)
        return 0


if __name__ == "__main__":
    sys.exit(main())
