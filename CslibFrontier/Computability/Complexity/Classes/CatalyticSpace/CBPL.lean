/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepModel
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CNL
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CoinStep
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized catalytic space (`CBPSPACE`, `CBPL`, `CRL`) and Case 1/2 counting steps

Formalizes randomized catalytic space (`Cslib.Complexity.CBPSPACE`, `Cslib.Complexity.CBPL`,
`Cslib.Complexity.CRSPACE`, `Cslib.Complexity.CRL`) directly on native `(k + 1)`-tape fair-coin
Turing machines `Turing.MultiTapePTM (k + 1) Bool State` in `CatalyticSpace.StepModel`'s
`CleanInWindow` / `IsBinaryCatalytic` catalytic-step model (corresponding to
`Cslib.Complexity.CatalyticStep.CL`, distinct from `CatalyticSpace.lean`'s `ValidRun`-based
`Cslib.Complexity.CL`), and develops the explicit mixed-radix `MultiTapePTM → CatStepSys` bridge
and the Case 1 / Case 2 counting steps adapted from [KouckyMertzPyneSami2025] (locator not checked;
library-specific formulations toward `CBPL = CatalyticStep.CL` and `BPL ⊆ CatalyticStep.CL`,
building on `CatStepSys` and `CatStepSys.preOrderNodes` from
`CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CNL`; wiring Euler-tour block
compression and deterministic compilation to close `CBPL = CatalyticStep.CL` is left to follow-up
work):

1. **Canonical `CBPSPACE` / `CBPL` / `CRSPACE` / `CRL`:** On every input `a` and every binary
   initial catalytic tape `τ` of length `c a`, every coin replay stays inside `CleanInWindow (s a)`
   and `IsBinaryCatalytic (c a)`, every coin sequence of length `≥ T` halts (absolute halting on
   all branches, matching `Cslib.Complexity.BPL`), every halted branch restores the catalytic tape
   identically to `catalyticTape τ`, and the fraction of accepting coin strings satisfies `≥ 2/3` vs
   `≤ 1/3` (`CBPSPACE`, `CBPL`) or `≥ 1/2` vs `0` (`CRSPACE`, `CRL`). Establishes
   `CatalyticStep.CL ⊆ CBPL`, `BPL ⊆ CBPL`, and `RL ⊆ CRL`.
2. **Explicit computable mixed-radix `MultiTapePTM → CatStepSys` bridge (`PtmCleanCfg`,
   `ptmCleanEquivOf`, `ptmCatSys`, `ptmFullStep`):** Models bounded clean configurations of a
   `(k + 1)`-tape `MultiTapePTM` as `PtmCleanCfg`, encodes all input-dependent coordinates via the
   computable mixed-radix bijection `ptmCleanEquivOf` (built from `finProdFinEquiv`,
   `finFunctionFinEquiv`, `finSuccEquiv`, and `optBoolEquivFin3`, reusing `CNL.lean`'s `cleanCount`
   with `Fintype.equivFin State` only on constant-size `State`), bounds the clean-code bit-length
   `q₀ = O(log n + log(c + 2) + s)` (`log2_ptmCleanCard_succ_le`), fixes `δ₀` to the `coin = false`
   transition to instantiate `CatStepSys`, and proves exact coin-replay correspondence
   (`catalyticAcceptCoins_eq_foldl`), tree-reachability (`reachable_inTree`), and pigeonhole
   halting bounds (`halted_of_length_ge_card`).
3. **Case 1 (`case1CountMat_accCount_eq`, `cbpl_case1_matPow_count` — exact `2P` matrix-powering
   acceptance count on `Tree(τ)`):** On `Tree(τ)` of size `S = sys.treeSize τ` (with
   `L = case1PowSteps S = 2 ^ ⌈log₂ S⌉`), the `S × S` count matrix `case1CountMat` (`2 P`, obtained
   by reindexing `Matrix.coinStepMatrix` along `treeNodeEquiv`) satisfies
   `∑_{r ∈ Acc} ((case1CountMat ... ℕ) ^ L)_{rStart, r} = catalyticAcceptCoins M w (List.ofFn τ) L`,
   achieving the `≥ 2/3` vs `≤ 1/3` threshold separation at step count `L`. Neither a case
   dichotomy nor a machine-level space bound is formalized here; deterministic compilation is
   left to follow-up work.
4. **Case 2 (`cbpl_case2_dyadic_iff` — dyadic fixed-point matrix squaring):**
   Defines recursive integer dyadic fixed-point matrix squaring `dyadicMatSq` with precision `b`
   bits, proves the row-sum and subset-sum deficit bound `≤ (2 ^ k - 1) * |V| / 2 ^ b`, and shows
   that at depth `D = c a + q₀ + 1` and precision `b = 3 * D + 10` the rounding error on the
   acceptance probability at `τ = 0^(c a)` lies in `[0, 1 / 12)`, so thresholding the dyadic
   integer sum at `2 ^ (b - 1)` decides `a ∈ A` exactly. This is the generic bounded-error
   simulation on the full `2 ^ (q₀ + c)` configuration space and does not use catalytic
   restoration; Euler-tour block compression and deterministic compilation are left to follow-up
   work.

## Main definitions

* `Cslib.Complexity.catalyticAcceptCoins`, `Cslib.Complexity.CatalyticPTMValid`: accepting coin
  count (via `Turing.MultiTapePTM.stepCoins`) and halting/restoration invariants for
  catalytic `MultiTapePTM` runs.
* `Cslib.Complexity.DecidesCatalyticallyBP`, `Cslib.Complexity.DecidesCatalyticallyR`: native
  two-sided and one-sided randomized catalytic decidability.
* `Cslib.Complexity.CBPSPACE`, `Cslib.Complexity.CBPL`, `Cslib.Complexity.CRSPACE`,
  `Cslib.Complexity.CRL`: randomized catalytic space classes.
* `Cslib.Complexity.PtmCleanCfg`, `Cslib.Complexity.ptmCleanEquivOf`,
  `Cslib.Complexity.ptmCleanEquiv`, `Cslib.Complexity.ptmCatSys`, `Cslib.Complexity.ptmFullStep`:
  native `MultiTapePTM` clean-configuration model, explicit mixed-radix coding, and `coin = false`
  `CatStepSys`.
* `Cslib.Complexity.treeNodeAt`, `Cslib.Complexity.treeNodeEquiv`,
  `Cslib.Complexity.case1CountMat`: pre-order indexing of `Tree(τ)` and scaled `2 P` transition
  count matrix via `Matrix.coinStepMatrix`.
* `Cslib.Complexity.coinStochMat`, `Cslib.Complexity.dyadicMatSq`: rational stochastic transition
  matrix (via `Matrix.coinStepMatrix`) and recursive integer dyadic fixed-point matrix squaring.

## Main results

* `Cslib.Complexity.CatalyticStep.CL_subset_CBPL`, `Cslib.Complexity.BPL_subset_CBPL`,
  `Cslib.Complexity.RL_subset_CRL`: **`CatalyticStep.CL ⊆ CBPL`**, **`BPL ⊆ CBPL`**, and
  **`RL ⊆ CRL`**.
* `Cslib.Complexity.log2_ptmCleanCard_succ_le`: explicit clean-code bit-length upper bound
  `q₀ = O(log n + log(c + 2) + s)` (hence `O(log n)` in the `CBPL` regime).
* `Cslib.Complexity.catalyticAcceptCoins_eq_foldl`, `Cslib.Complexity.reachable_inTree`,
  `Cslib.Complexity.halted_of_length_ge_card`: exact `stepCoins`/`ptmFullStep` correspondence,
  `Tree(τ)` reachability, and pigeonhole halting bounds.
* `Cslib.Complexity.case1CountMat_accCount_eq`, `Cslib.Complexity.cbpl_case1_matPow_count`: exact
  `2P` matrix-powering acceptance-count identity and bounded-error threshold separation on
  `Tree(τ)` (adapted from the small-tree case of [KouckyMertzPyneSami2025], locator not checked).
* `Cslib.Complexity.dyadicMatSq_bounds`: upper bound and row-sum/subset-sum rounding deficit bound
  for `dyadicMatSq`.
* `Cslib.Complexity.cbpl_case2_dyadic_iff`: dyadic fixed-point matrix-squaring rounding-deficit
  and threshold-decision equivalence on the full configuration space (adapted from the large-tree
  case of [KouckyMertzPyneSami2025], locator not checked).

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, FOCS 2025,
  pp. 455–463][KouckyMertzPyneSami2025]
* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Complexity

open Cslib.Complexity.CatalyticStep

open _root_.Turing _root_.Turing.MultiTapeTM
open Finset

/-! ### Canonical randomized catalytic space (`CBPSPACE`, `CBPL`, `CRSPACE`, `CRL`) -/

open scoped Classical in
/-- Number of coin strings of length `t` whose replay from `catalyticInitNTM M.toNTM input τ`
ends halted with output `[true]`. -/
@[expose] noncomputable def catalyticAcceptCoins {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (input τ : List Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin t → Bool =>
    (M.stepCoins (List.ofFn w) (catalyticInitNTM M.toNTM input τ)).Halted ∧
      (M.stepCoins (List.ofFn w) (catalyticInitNTM M.toNTM input τ)).output = [true]).card

private theorem catalyticAcceptCoins_succ {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {input τ : List Bool} {t : ℕ}
    (ht : ∀ coins : List Bool, t ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM input τ)).Halted) :
    catalyticAcceptCoins M input τ (t + 1) = 2 * catalyticAcceptCoins M input τ t := by
  classical
  have hreplay (w : Fin (t + 1) → Bool) :
      M.stepCoins (List.ofFn w) (catalyticInitNTM M.toNTM input τ) =
        M.stepCoins (List.ofFn (Fin.init w)) (catalyticInitNTM M.toNTM input τ) := by
    rw [List.ofFn_succ', List.concat_eq_append, MultiTapePTM.stepCoins_append,
      MultiTapePTM.stepCoins_of_halted M (ht _ (by simp))]
    rfl
  unfold catalyticAcceptCoins
  rw [← Finset.card_map (Fin.snocEquiv fun _ => Bool).symm.toEmbedding]
  have hset : (Finset.univ.filter fun w : Fin (t + 1) → Bool =>
      (M.stepCoins (List.ofFn w) (catalyticInitNTM M.toNTM input τ)).Halted ∧
        (M.stepCoins (List.ofFn w) (catalyticInitNTM M.toNTM input τ)).output = [true]).map
      (Fin.snocEquiv fun _ => Bool).symm.toEmbedding =
      (Finset.univ : Finset Bool) ×ˢ (Finset.univ.filter fun w : Fin t → Bool =>
        (M.stepCoins (List.ofFn w) (catalyticInitNTM M.toNTM input τ)).Halted ∧
          (M.stepCoins (List.ofFn w) (catalyticInitNTM M.toNTM input τ)).output = [true]) := by
    ext ⟨b, w⟩
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product]
    rw [hreplay]
    simp [Fin.snocEquiv, Fin.init_snoc]
  rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_bool]

private theorem catalyticAcceptCoins_add {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {input τ : List Bool} {t : ℕ}
    (ht : ∀ coins : List Bool, t ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM input τ)).Halted) (m : ℕ) :
    catalyticAcceptCoins M input τ (t + m) = 2 ^ m * catalyticAcceptCoins M input τ t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,
      catalyticAcceptCoins_succ M (fun cs h => ht cs (Nat.le_trans (Nat.le_add_right t m) h)),
      ih, pow_succ]
    ring

private theorem catalyticAcceptCoins_mul_two_pow {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {input τ : List Bool} {t t' : ℕ}
    (ht : ∀ coins : List Bool, t ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM input τ)).Halted)
    (ht' : ∀ coins : List Bool, t' ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM input τ)).Halted) :
    catalyticAcceptCoins M input τ t' * 2 ^ t = catalyticAcceptCoins M input τ t * 2 ^ t' := by
  wlog h : t ≤ t' generalizing t t'
  · exact (this ht' ht (le_of_not_ge h)).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [catalyticAcceptCoins_add M ht m, pow_add]
  ring

/-- Catalytic validity of a `(k + 1)`-tape fair-coin machine on `(input, τ)` with clean window
`s`, catalytic length `c`, and halting time `T`: every coin replay stays inside `CleanInWindow s`
and `IsBinaryCatalytic c`, every replay of length `≥ T` halts, and every halted replay restores
tape `Fin.last k` identically to `catalyticTape τ`. -/
@[expose] def CatalyticPTMValid {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (input τ : List Bool) (s c T : ℕ) : Prop :=
  let c0 := catalyticInitNTM M.toNTM input τ
  (∀ coins : List Bool,
    CleanInWindow s (M.stepCoins coins c0) ∧
    IsBinaryCatalytic c ((M.stepCoins coins c0).workTapes (Fin.last k))
      ((M.stepCoins coins c0).workTapePos (Fin.last k))) ∧
  (∀ coins : List Bool, T ≤ coins.length → (M.stepCoins coins c0).Halted) ∧
  (∀ coins : List Bool, (M.stepCoins coins c0).Halted →
    (M.stepCoins coins c0).workTapes (Fin.last k) = catalyticTape τ)

/-- Bounded two-sided-error (`≥ 2/3` vs `≤ 1/3`) randomized catalytic decidability on native
`MultiTapePTM`. -/
@[expose] def DecidesCatalyticallyBP {α : Type} {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    ∃ T : ℕ, CatalyticPTMValid M (enc a) τ (s a) (c a) T ∧
      (a ∈ A → 2 * 2 ^ T ≤ 3 * catalyticAcceptCoins M (enc a) τ T) ∧
      (a ∉ A → 3 * catalyticAcceptCoins M (enc a) τ T ≤ 2 ^ T)

/-- One-sided-error (`≥ 1/2` vs `0`) randomized catalytic decidability on native `MultiTapePTM`. -/
@[expose] def DecidesCatalyticallyR {α : Type} {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    ∃ T : ℕ, CatalyticPTMValid M (enc a) τ (s a) (c a) T ∧
      (a ∈ A → 2 ^ T ≤ 2 * catalyticAcceptCoins M (enc a) τ T) ∧
      (a ∉ A → catalyticAcceptCoins M (enc a) τ T = 0)

/-- Bounded two-sided-error randomized catalytic space `CBPSPACE(s, c)`. -/
@[expose] def CBPSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM (k + 1) Bool State),
    DecidesCatalyticallyBP M enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- **`CBPL`**: bounded-error randomized catalytic logarithmic space,
`CBPSPACE(O(log n), poly(n))` [KouckyMertzPyneSami2025]. Every branch halts within a finite bound
`T` (absolute halting, matching `Cslib.Complexity.BPL`). -/
@[expose] def CBPL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CBPSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

/-- One-sided-error randomized catalytic space `CRSPACE(s, c)`. -/
@[expose] def CRSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM (k + 1) Bool State),
    DecidesCatalyticallyR M enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- **`CRL`**: one-sided-error randomized catalytic logarithmic space,
`CRSPACE(O(log n), poly(n))`. -/
@[expose] def CRL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CRSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

/-! ### `CatalyticStep.CL ⊆ CBPL`, `BPL ⊆ CBPL`, and `RL ⊆ CRL` -/

private theorem stepCoins_ofDeterministic_cfg {k : ℕ} {State : Type}
    (tm : MultiTapeTM (k + 1) Bool State) {w : List Bool}
    (c0 : Cfg (k + 1) Bool State w) (coins : List Bool) :
    (MultiTapePTM.ofDeterministic tm : MultiTapePTM (k + 1) Bool State).stepCoins coins c0 =
      tm.step^[coins.length] c0 := by
  induction coins generalizing c0 with
  | nil => rfl
  | cons bit coins ih =>
    rw [MultiTapePTM.stepCoins_cons, List.length_cons, Function.iterate_succ_apply]
    let tm' := ((MultiTapePTM.ofDeterministic tm :
      MultiTapePTM (k + 1) Bool State).withCoin bit).toTM
    have hstep : tm'.step c0 = tm.step c0 := by
      cases hq : c0.state with
      | none => rw [MultiTapeTM.step_of_halt hq, MultiTapeTM.step_of_halt hq]
      | some q =>
        rw [MultiTapeTM.step_of_state hq, MultiTapeTM.step_of_state hq]
        dsimp only [tm']
        simp [MultiTapePTM.ofDeterministic, MultiTapePTM.withCoin, MultiTapeMachine.toTM]
    rw [hstep, ih]

namespace CatalyticStep

/-- **`CatalyticStep.CL ⊆ CBPL`**: every deterministic catalytic logspace language
(`Cslib.Complexity.CatalyticStep.CL`) is decided by a randomized catalytic logspace machine that
ignores its coins. -/
theorem CL_subset_CBPL {α : Type} {enc : α ↪ List Bool} : CatalyticStep.CL enc ⊆ CBPL enc := by
  classical
  rintro A ⟨d, p, k, State, hFin, tm, hdec⟩
  refine ⟨d, p, k, State, hFin, MultiTapePTM.ofDeterministic tm, fun a τ hlen => ?_⟩
  obtain ⟨hclean, hcat, T, hhalt, hrest, hout⟩ := hdec a τ hlen
  have hinit :
      catalyticInitNTM (MultiTapePTM.ofDeterministic tm : MultiTapePTM (k + 1) Bool State).toNTM
        (enc a) τ = catalyticInit tm (enc a) τ := rfl
  have hstay : ∀ {t1 t2 : ℕ}, t1 ≤ t2 →
      (tm.step^[t1] (catalyticInit tm (enc a) τ)).Halted →
      tm.step^[t2] (catalyticInit tm (enc a) τ) = tm.step^[t1] (catalyticInit tm (enc a) τ) := by
    intro t1 t2 hle hh
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm t1 m, Function.iterate_add_apply,
      Function.iterate_fixed (MultiTapeTM.step_of_halt hh)]
  have hacc : catalyticAcceptCoins (MultiTapePTM.ofDeterministic tm) (enc a) τ T =
      if a ∈ A then 2 ^ T else 0 := by
    unfold catalyticAcceptCoins
    simp only [hinit, stepCoins_ofDeterministic_cfg, List.length_ofFn, hout,
      List.cons.injEq, and_true, decide_eq_true_eq]
    by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte]
      rw [Finset.filter_true_of_mem fun _ _ => ⟨hhalt, trivial⟩]; simp
    · simp only [ha, ↓reduceIte]
      rw [Finset.filter_false_of_mem fun _ _ h => h.2]; simp
  refine ⟨T, ⟨fun coins => ?_, fun coins hle => ?_, fun coins hh => ?_⟩, fun ha => ?_, fun ha => ?_⟩
  · rw [hinit, stepCoins_ofDeterministic_cfg]
    exact ⟨hclean coins.length, hcat coins.length⟩
  · rw [hinit, stepCoins_ofDeterministic_cfg, hstay hle hhalt]
    exact hhalt
  · rw [hinit, stepCoins_ofDeterministic_cfg] at hh ⊢
    rcases le_total coins.length T with hle | hge
    · rw [← hstay hle hh, hrest]
    · rw [hstay hge hhalt, hrest]
  · simp only [ha, ↓reduceIte] at hacc; rw [hacc]; omega
  · simp only [ha, ↓reduceIte] at hacc; rw [hacc]; exact Nat.zero_le _

end CatalyticStep

/-- Appending an unused dummy catalytic tape to a `k`-tape `MultiTapePTM` preserves coin replays
via `MultiTapeTM.embed Fin.castSuccEmb`. -/
private theorem stepCoins_extendTapes_castSucc {k : ℕ} {State : Type}
    (M : MultiTapePTM k Bool State) {w : List Bool}
    (c0 : Cfg k Bool State w) (coins : List Bool) :
    (M.extendTapes Fin.castSuccEmb).stepCoins coins
      (MultiTapeTM.embed Fin.castSuccEmb c0 (fun _ _ => none) (fun _ => 0)) =
      MultiTapeTM.embed Fin.castSuccEmb (M.stepCoins coins c0)
        (fun _ _ => none) (fun _ => 0) := by
  induction coins generalizing c0 with
  | nil => rfl
  | cons bit coins ih =>
    rw [MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_cons]
    have hstep :
        (((M.extendTapes Fin.castSuccEmb).withCoin bit).toTM).step
          (MultiTapeTM.embed Fin.castSuccEmb c0 (fun _ _ => none) (fun _ => 0)) =
        MultiTapeTM.embed Fin.castSuccEmb ((M.withCoin bit).toTM.step c0)
          (fun _ _ => none) (fun _ => 0) := by
      cases hq : c0.state with
      | none =>
        have hq' : (MultiTapeTM.embed Fin.castSuccEmb c0 (fun _ _ => none) (fun _ => 0)).state =
            none := hq
        rw [MultiTapeTM.step_of_halt hq', MultiTapeTM.step_of_halt hq]
      | some q =>
        have hq' : (MultiTapeTM.embed Fin.castSuccEmb c0 (fun _ _ => none) (fun _ => 0)).state =
            some q := hq
        rw [MultiTapeTM.step_of_state hq', MultiTapeTM.step_of_state hq]
        have htr : (((M.extendTapes Fin.castSuccEmb).withCoin bit).toTM).tr q
            (MultiTapeTM.embed Fin.castSuccEmb c0 (fun _ _ => none) (fun _ => 0)).inputSymbol
            (MultiTapeTM.embed Fin.castSuccEmb c0 (fun _ _ => none) (fun _ => 0)).workTapeSymbols =
            MultiTapeMachine.extendAction ((M.withCoin bit).toTM.tr q c0.inputSymbol
              c0.workTapeSymbols) Fin.castSuccEmb := by
          have hws : (fun i : Fin k => (MultiTapeTM.embed Fin.castSuccEmb c0 (fun _ _ => none)
              (fun _ => 0)).workTapeSymbols i.castSucc) = c0.workTapeSymbols := by
            funext i
            exact MultiTapeTM.embed_workTapeSymbols_embed Fin.castSuccEmb c0 _ _ i
          simp only [MultiTapeMachine.toTM, MultiTapePTM.withCoin, MultiTapePTM.extendTapes,
            MultiTapeMachine.extendTapes, MultiTapeMachine.adapt, MultiTapeTM.tr_ofTr]
          change MultiTapeMachine.Action.emptyOracleEquiv
              (MultiTapeMachine.Action.mapStep
                (fun action => MultiTapeMachine.extendAction action Fin.castSuccEmb)
                (M.tr q c0.inputSymbol
                  (fun i => (MultiTapeTM.embed Fin.castSuccEmb c0 (fun _ _ => none)
                    (fun _ => 0)).workTapeSymbols i.castSucc) Empty.elim bit)) = _
          rw [hws]
          cases hact : M.tr q c0.inputSymbol c0.workTapeSymbols Empty.elim bit with
          | step act sym mv => rfl
          | query o _ => exact o.elim
        rw [htr]
        have hcfg := MultiTapeMachine.Config.step_embed
          (cfg := MultiTapeMachine.Config.emptyOracleEquiv.symm c0)
          Fin.castSuccEmb (fun _ _ => none) (fun _ => 0)
          ((M.withCoin bit).toTM.tr q c0.inputSymbol c0.workTapeSymbols)
          (fun _ => none) (fun _ => 0)
        exact congrArg MultiTapeMachine.Config.tapes hcfg
    rw [hstep, ih]

private theorem embed_initCfg_castSucc {k : ℕ} {State : Type}
    (M : MultiTapePTM k Bool State) (w : List Bool) :
    catalyticInitNTM (M.extendTapes Fin.castSuccEmb).toNTM w [] =
      MultiTapeTM.embed Fin.castSuccEmb (M.toNTM.initCfg w)
        (fun _ _ => none) (fun _ => 0) := by
  have h := MultiTapeMachine.initialConfig_extendTapes M Fin.castSuccEmb w
  have ht := congrArg MultiTapeMachine.Config.tapes h
  simpa [catalyticInitNTM, MultiTapePTM.toNTM, MultiTapeMachine.toNTM, MultiTapePTM.branches,
    MultiTapePTM.extendTapes, MultiTapeMachine.extendTapes, MultiTapeMachine.initialConfig,
    MultiTapeMachine.Config.embed, MultiTapeTM.embed, catalyticTape_nil] using ht

private theorem catalyticValid_extendTapes_of_runsInSpace {k : ℕ} {State : Type}
    (M : MultiTapePTM k Bool State) {w : List Bool} {s t : ℕ}
    (hs : M.toNTM.RunsInSpace w s) (ht : M.toNTM.RunsInTime w t) :
    CatalyticPTMValid (M.extendTapes Fin.castSuccEmb) w [] s 0 t ∧
      catalyticAcceptCoins (M.extendTapes Fin.castSuccEmb) w [] t = M.acceptCoins w t := by
  have hinit := embed_initCfg_castSucc M w
  have hrep (coins : List Bool) :
      (M.extendTapes Fin.castSuccEmb).stepCoins coins
        (catalyticInitNTM (M.extendTapes Fin.castSuccEmb).toNTM w []) =
      MultiTapeTM.embed Fin.castSuccEmb (M.stepCoins coins (M.toNTM.initCfg w))
        (fun _ _ => none) (fun _ => 0) := by
    rw [hinit, stepCoins_extendTapes_castSucc]
  have hlast_pos (c : Cfg k Bool State w) :
      (MultiTapeTM.embed Fin.castSuccEmb c (fun _ _ => none) (fun _ => 0)).workTapePos
        (Fin.last k) = 0 := by
    simp [MultiTapeTM.embed]
  have hlast_tape (c : Cfg k Bool State w) :
      (MultiTapeTM.embed Fin.castSuccEmb c (fun _ _ => none) (fun _ => 0)).workTapes
        (Fin.last k) = fun _ => none := by
    simp [MultiTapeTM.embed]
  have hcast_pos (c : Cfg k Bool State w) (i : Fin k) :
      (MultiTapeTM.embed Fin.castSuccEmb c (fun _ _ => none) (fun _ => 0)).workTapePos
        i.castSucc = c.workTapePos i := by
    change (match MultiTapeTM.partialInv Fin.castSuccEmb (Fin.castSuccEmb i) with
      | some j => c.workTapePos j | none => 0) = c.workTapePos i
    rw [MultiTapeTM.partialInv_embed Fin.castSuccEmb i]
  refine ⟨⟨fun coins => ?_, fun coins hle => ?_, fun coins _ => ?_⟩, ?_⟩
  · rw [hrep]
    refine ⟨fun i => ?_, ?_⟩
    · rw [hcast_pos]
      obtain ⟨p, hhead, _, hlast⟩ :=
        (M.exists_runPath_toNTM_iff (c := M.toNTM.initCfg w)).mpr ⟨coins, rfl, rfl⟩
      have hsp : p.spaceUsedByTape i ≤ s :=
        (Finset.single_le_sum (f := fun j => p.spaceUsedByTape j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hs ⟨p, hhead⟩)
      have hhead_lt := (p.natAbs_lt_spaceUsedByTape
        (fun j z => by rw [hhead]; rfl) (fun j => by rw [hhead]; rfl) i).1
      rw [← hlast]
      exact (Nat.le_of_lt hhead_lt).trans hsp
    · rw [hlast_tape, hlast_pos]
      refine ⟨by omega, by omega, fun z => ?_⟩
      simp [show ¬(0 ≤ z ∧ z < (0 : ℤ)) by omega]
  · rw [hrep]
    exact MultiTapePTM.halted_stepCoins M ht hle
  · rw [hrep, hlast_tape, catalyticTape_nil]
  · classical
    unfold catalyticAcceptCoins MultiTapePTM.acceptCoins
    congr 1; ext coinVec
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrep]
    rfl

private theorem lift_logSpace_ptm_to_catalytic {α : Type} {enc : α ↪ List Bool}
    {k d : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    (P : α → ℕ → ℕ → Prop)
    (hM : ∀ a, M.toNTM.RunsInSpace (enc a) (d * (Nat.log2 (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧ P a t (M.acceptCoins (enc a) t)) :
    ∀ (a : α) (τ : List Bool), τ.length = (0 : Polynomial ℕ).eval (enc a).length →
      ∃ T : ℕ, CatalyticPTMValid (M.extendTapes Fin.castSuccEmb) (enc a) τ
          (d * (Nat.log2 (enc a).length + 1)) ((0 : Polynomial ℕ).eval (enc a).length) T ∧
        P a T (catalyticAcceptCoins (M.extendTapes Fin.castSuccEmb) (enc a) τ T) := by
  intro a τ hτ
  have hnil : τ = [] := List.length_eq_zero_iff.mp (by simpa using hτ)
  subst hnil
  obtain ⟨hs, t, ht, hP⟩ := hM a
  obtain ⟨hval, hacc⟩ := catalyticValid_extendTapes_of_runsInSpace M hs ht
  exact ⟨t, by simpa using hval, by rw [hacc]; exact hP⟩

/-- **`BPL ⊆ CBPL`**: every bounded-error randomized logspace language is decided catalytically
with `0` catalytic bits. -/
theorem BPL_subset_CBPL {α : Type} {enc : α ↪ List Bool} : BPL enc ⊆ CBPL enc := by
  rintro A ⟨k, State, hFin, M, d, hM⟩
  exact ⟨d, 0, k, State, hFin, M.extendTapes Fin.castSuccEmb,
    lift_logSpace_ptm_to_catalytic M
      (fun a t c => (a ∈ A → 2 * 2 ^ t ≤ 3 * c) ∧ (a ∉ A → 3 * c ≤ 2 ^ t)) hM⟩

/-- **`RL ⊆ CRL`**: every one-sided-error randomized logspace language is decided catalytically
with `0` catalytic bits. -/
theorem RL_subset_CRL {α : Type} {enc : α ↪ List Bool} : RL enc ⊆ CRL enc := by
  rintro A ⟨k, State, hFin, M, d, hM⟩
  exact ⟨d, 0, k, State, hFin, M.extendTapes Fin.castSuccEmb,
    lift_logSpace_ptm_to_catalytic M
      (fun a t c => (a ∈ A → 2 ^ t ≤ 2 * c) ∧ (a ∉ A → c = 0)) hM⟩

/-! ### Native `MultiTapePTM → CatStepSys` bridge -/

/-- Bounded clean configuration of a `(k + 1)`-tape machine on an input of length `n`, clean window
`[-s, s]`, and `c`-bit catalytic tape (storing the catalytic head shifted by `+1` in `[0, c + 1]`
and the 3-valued output status `0 = []`, `1 = [true]`, `2 = other`). -/
structure PtmCleanCfg (k : ℕ) (State : Type) (n s c : ℕ) : Type where
  /-- Current control state (`none` when halted). -/
  state : Option State
  /-- Input tape head position in `[0, n + 1]`. -/
  inputPos : Fin (n + 2)
  /-- Clean work-tape head positions shifted by `+s` into `[0, 2 * s]`. -/
  cleanPos : Fin k → Fin (2 * s + 1)
  /-- Clean work-tape symbols on window `[-s, s]` indexed by `j ↦ j - s`. -/
  cleanTapes : Fin k → Fin (2 * s + 1) → Option Bool
  /-- Catalytic tape head position shifted by `+1` into `[0, c + 1]`. -/
  catPosP1 : Fin (c + 2)
  /-- Output summary: `0` for `[]`, `1` for `[true]`, `2` for any other word. -/
  outSt : Fin 3
  deriving DecidableEq

/-- Computable bijection `Option Bool ≃ Fin 3` (`none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`),
matching the base-3 clean-tape alphabet coding of `CatalyticSpace.CNL`. -/
@[expose] def optBoolEquivFin3 : Option Bool ≃ Fin 3 where
  toFun
    | none => ⟨0, by decide⟩
    | some false => ⟨1, by decide⟩
    | some true => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some false
    | ⟨2, _⟩ => some true
  left_inv o := by rcases o with _ | _ | _ <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Number of bounded clean configurations of a `(k + 1)`-tape machine on input length `n`, clean
window `s`, and `c` catalytic bits, matching `CNL.lean`'s `cleanCount`. -/
abbrev ptmCleanCard (k : ℕ) (State : Type) [Fintype State] (n s c : ℕ) : ℕ :=
  cleanCount k (Fintype.card State) n (2 * s + 1) (3 ^ (2 * s + 1)) c

/-- Explicit computable mixed-radix equivalence between `PtmCleanCfg k State n s c` and
`Fin (cleanCount k cardState n (2 * s + 1) (3 ^ (2 * s + 1)) c)`, parameterized by a fixed
control-state numbering `eS : State ≃ Fin cardState`.

Every input-length-dependent coordinate (`outSt`, `catPosP1`, `inputPos`, `cleanPos`,
`cleanTapes`) is coded explicitly via `finProdFinEquiv`, `finFunctionFinEquiv`, `finSuccEquiv`,
and `optBoolEquivFin3` with no `Classical.choice`. -/
@[expose] def ptmCleanEquivOf {k cardState : ℕ} {State : Type}
    (eS : State ≃ Fin cardState) (n s c : ℕ) :
    PtmCleanCfg k State n s c ≃
      Fin (cleanCount k cardState n (2 * s + 1) (3 ^ (2 * s + 1)) c) :=
  let eStruct : PtmCleanCfg k State n s c ≃
      Fin 3 × Fin (c + 2) × Fin (n + 2) × Option State ×
        (Fin k → Fin (2 * s + 1)) × (Fin k → Fin (2 * s + 1) → Option Bool) :=
    { toFun := fun x => (x.outSt, x.catPosP1, x.inputPos, x.state, x.cleanPos, x.cleanTapes)
      invFun := fun ⟨os, catp, ip, st, cp, ct⟩ => ⟨st, ip, cp, ct, catp, os⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  let eState : Option State ≃ Fin (cardState + 1) :=
    (Equiv.optionCongr eS).trans (finSuccEquiv cardState).symm
  let ePos : (Fin k → Fin (2 * s + 1)) ≃ Fin ((2 * s + 1) ^ k) :=
    finFunctionFinEquiv
  let eTapes : (Fin k → Fin (2 * s + 1) → Option Bool) ≃ Fin ((3 ^ (2 * s + 1)) ^ k) :=
    (Equiv.piCongrRight fun _ =>
      (Equiv.piCongrRight fun _ => optBoolEquivFin3).trans finFunctionFinEquiv).trans
      finFunctionFinEquiv
  let ePosTapes : ((Fin k → Fin (2 * s + 1)) × (Fin k → Fin (2 * s + 1) → Option Bool)) ≃
      Fin ((2 * s + 1) ^ k * (3 ^ (2 * s + 1)) ^ k) :=
    (Equiv.prodCongr ePos eTapes).trans finProdFinEquiv
  let e4 : (Option State × (Fin k → Fin (2 * s + 1)) ×
        (Fin k → Fin (2 * s + 1) → Option Bool)) ≃
      Fin ((cardState + 1) * ((2 * s + 1) ^ k * (3 ^ (2 * s + 1)) ^ k)) :=
    (Equiv.prodCongr eState ePosTapes).trans finProdFinEquiv
  let e3 : (Fin (n + 2) × Option State × (Fin k → Fin (2 * s + 1)) ×
        (Fin k → Fin (2 * s + 1) → Option Bool)) ≃
      Fin ((n + 2) * ((cardState + 1) * ((2 * s + 1) ^ k * (3 ^ (2 * s + 1)) ^ k))) :=
    (Equiv.prodCongr (Equiv.refl _) e4).trans finProdFinEquiv
  let e2 : (Fin (c + 2) × Fin (n + 2) × Option State × (Fin k → Fin (2 * s + 1)) ×
        (Fin k → Fin (2 * s + 1) → Option Bool)) ≃
      Fin ((c + 2) * ((n + 2) * ((cardState + 1) * ((2 * s + 1) ^ k * (3 ^ (2 * s + 1)) ^ k)))) :=
    (Equiv.prodCongr (Equiv.refl _) e3).trans finProdFinEquiv
  eStruct.trans ((Equiv.prodCongr (Equiv.refl _) e2).trans finProdFinEquiv)

/-- Mixed-radix clean-configuration equivalence `PtmCleanCfg ≃ Fin (ptmCleanCard ...)`,
using `Fintype.equivFin State` only on the fixed constant-size control state type `State`
(matching `CNL.lean`'s `ntmCatSys`). -/
@[expose] noncomputable def ptmCleanEquiv (k : ℕ) (State : Type) [Fintype State]
    (n s c : ℕ) : PtmCleanCfg k State n s c ≃ Fin (ptmCleanCard k State n s c) :=
  ptmCleanEquivOf (Fintype.equivFin State) n s c

/-- Explicit power-of-two upper bound on `ptmCleanCard k State n s c`. -/
theorem ptmCleanCard_lt_two_pow (k : ℕ) (State : Type) [Fintype State] (n s c : ℕ) :
    ptmCleanCard k State n s c <
      2 ^ (5 + Nat.log2 (c + 2) + Nat.log2 (n + 2) +
        Nat.log2 (Fintype.card State + 1) + 3 * k * (2 * s + 1)) := by
  set W := 2 * s + 1
  have h3 : (3 : ℕ) < 2 ^ 2 := by decide
  have hc : c + 2 < 2 ^ (Nat.log2 (c + 2) + 1) := Nat.lt_log2_self
  have hn : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) := Nat.lt_log2_self
  have hq : Fintype.card State + 1 < 2 ^ (Nat.log2 (Fintype.card State + 1) + 1) :=
    Nat.lt_log2_self
  have hW : W ^ k ≤ 2 ^ (k * W) := by
    calc W ^ k ≤ (2 ^ W) ^ k := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := W)).le k
      _ = 2 ^ (W * k) := (pow_mul 2 W k).symm
      _ = 2 ^ (k * W) := by rw [mul_comm]
  have hB3 : (3 ^ W) ^ k ≤ 2 ^ (2 * k * W) := by
    calc (3 ^ W) ^ k ≤ ((2 ^ 2) ^ W) ^ k :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) W) k
      _ = (2 ^ (2 * W)) ^ k := by rw [← pow_mul 2 2 W]
      _ = 2 ^ (2 * W * k) := (pow_mul 2 (2 * W) k).symm
      _ = 2 ^ (2 * k * W) := by congr 1; ring
  have hWT : W ^ k * (3 ^ W) ^ k ≤ 2 ^ (3 * k * W) := by
    calc W ^ k * (3 ^ W) ^ k ≤ 2 ^ (k * W) * 2 ^ (2 * k * W) := Nat.mul_le_mul hW hB3
      _ = 2 ^ (k * W + 2 * k * W) := (pow_add 2 _ _).symm
      _ = 2 ^ (3 * k * W) := by congr 1; ring
  have hpos_WT : 0 < W ^ k * (3 ^ W) ^ k :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have h1 : (Fintype.card State + 1) * (W ^ k * (3 ^ W) ^ k) <
      2 ^ (Nat.log2 (Fintype.card State + 1) + 1 + 3 * k * W) := by
    rw [pow_add 2]
    exact Nat.mul_lt_mul_of_lt_of_le' hq hWT hpos_WT
  have h2 : (n + 2) * ((Fintype.card State + 1) * (W ^ k * (3 ^ W) ^ k)) <
      2 ^ ((Nat.log2 (n + 2) + 1) + (Nat.log2 (Fintype.card State + 1) + 1 + 3 * k * W)) := by
    rw [pow_add 2]
    exact Nat.mul_lt_mul_of_lt_of_lt hn h1
  have h3' : (c + 2) * ((n + 2) * ((Fintype.card State + 1) * (W ^ k * (3 ^ W) ^ k))) <
      2 ^ ((Nat.log2 (c + 2) + 1) + ((Nat.log2 (n + 2) + 1) +
        (Nat.log2 (Fintype.card State + 1) + 1 + 3 * k * W))) := by
    rw [pow_add 2]
    exact Nat.mul_lt_mul_of_lt_of_lt hc h2
  have h4 : 3 * ((c + 2) * ((n + 2) * ((Fintype.card State + 1) * (W ^ k * (3 ^ W) ^ k)))) <
      2 ^ (2 + ((Nat.log2 (c + 2) + 1) + ((Nat.log2 (n + 2) + 1) +
        (Nat.log2 (Fintype.card State + 1) + 1 + 3 * k * W)))) := by
    rw [pow_add 2]
    exact Nat.mul_lt_mul_of_lt_of_lt h3 h3'
  have hexp : 2 + ((Nat.log2 (c + 2) + 1) + ((Nat.log2 (n + 2) + 1) +
      (Nat.log2 (Fintype.card State + 1) + 1 + 3 * k * W))) =
      5 + Nat.log2 (c + 2) + Nat.log2 (n + 2) +
        Nat.log2 (Fintype.card State + 1) + 3 * k * W := by omega
  simpa only [ptmCleanCard, cleanCount, hexp] using h4

/-- Clean-code bit-length upper bound `q₀ = Nat.log2 (ptmCleanCard ...) + 1 = O(log n + log c + s)`,
showing `q₀ = O(log n)` in the `CBPL` regime (`s = O(log n)`, `c = poly(n)`). -/
theorem log2_ptmCleanCard_succ_le (k : ℕ) (State : Type) [Fintype State] (n s c : ℕ) :
    Nat.log2 (ptmCleanCard k State n s c) + 1 ≤
      5 + Nat.log2 (c + 2) + Nat.log2 (n + 2) +
        Nat.log2 (Fintype.card State + 1) + 3 * k * (2 * s + 1) := by
  have hpos : ptmCleanCard k State n s c ≠ 0 := by
    unfold ptmCleanCard cleanCount
    positivity
  have hlt : Nat.log2 (ptmCleanCard k State n s c) <
      5 + Nat.log2 (c + 2) + Nat.log2 (n + 2) +
        Nat.log2 (Fintype.card State + 1) + 3 * k * (2 * s + 1) :=
    (Nat.log2_lt hpos).mpr (ptmCleanCard_lt_two_pow k State n s c)
  omega

/-- One deterministic clean-configuration transition under coin `bit` for a running configuration,
returning `some (cfg', flip)` when clean-window and binary-catalytic bounds are respected. -/
@[expose] noncomputable def ptmCleanStep {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (w : List Bool) (s c : ℕ)
    (u : PtmCleanCfg k State w.length s c) (catSym : Option Bool) (bit : Bool) :
    Option (PtmCleanCfg k State w.length s c × Bool) :=
  let signMove (bound : ℕ) (pos : Fin bound) (d : SignType) : Option (Fin bound) :=
    let next : ℤ := (pos.val : ℤ) + (d : ℤ)
    if h : 0 ≤ next ∧ next < bound then some ⟨next.toNat, by omega⟩ else none
  match u.state with
  | none => none
  | some q =>
    let inSym : Option Bool :=
      if h : 1 ≤ u.inputPos.val ∧ u.inputPos.val ≤ w.length then
        some (w[u.inputPos.val - 1]'(by omega))
      else none
    let workSyms : Fin (k + 1) → Option Bool :=
      Fin.lastCases catSym fun i => u.cleanTapes i (u.cleanPos i)
    let act := (M.withCoin bit).toTM.tr q inSym workSyms
    let okClean : Bool :=
      (List.finRange k).all fun i =>
        (signMove (2 * s + 1) (u.cleanPos i) (act.workTapes i.castSucc).2).isSome
    let catMove := signMove (c + 2) u.catPosP1 (act.workTapes (Fin.last k)).2
    let inCat : Bool := decide (1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c)
    let catW := (act.workTapes (Fin.last k)).1
    let okCat : Bool :=
      catMove.isSome &&
      if inCat then
        match catW with | none => true | some (some _) => true | some none => false
      else
        match catW with | none => true | some none => true | some (some _) => false
    if okClean && okCat then
      let cleanPos' : Fin k → Fin (2 * s + 1) := fun i =>
        (signMove (2 * s + 1) (u.cleanPos i) (act.workTapes i.castSucc).2).getD (u.cleanPos i)
      let cleanTapes' : Fin k → Fin (2 * s + 1) → Option Bool := fun i =>
        match (act.workTapes i.castSucc).1 with
        | none => u.cleanTapes i
        | some sym => Function.update (u.cleanTapes i) (u.cleanPos i) sym
      let catPosP1' : Fin (c + 2) := catMove.getD u.catPosP1
      let fl : Bool :=
        if inCat then
          match catW, catSym with
          | some (some b'), some b0 => b' != b0
          | _, _ => false
        else false
      let outSt' : Fin 3 :=
        match act.output with
        | none => u.outSt
        | some true => if u.outSt.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
        | some false => ⟨2, by decide⟩
      some (⟨act.state, moveInputPos u.inputPos act.inputTape, cleanPos', cleanTapes',
        catPosP1', outSt'⟩, fl)
    else none

/-- Canonical `CatStepSys` induced by the `coin = false` transition `δ₀` of `M` on input `w`,
clean window `s`, and catalytic space `c`, using the explicit mixed-radix `ptmCleanEquiv` coding
and reusing `CatStepSys` from `CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CNL`.
-/
@[expose] noncomputable def ptmCatSys {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (w : List Bool) (s c : ℕ) :
    CatStepSys (ptmCleanCard k State w.length s c) c where
  isHalted u := decide (((ptmCleanEquiv k State w.length s c).symm u).state = none)
  catPos u :=
    let cp := ((ptmCleanEquiv k State w.length s c).symm u).catPosP1.val
    if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c
  nextClean u catSym :=
    match ptmCleanStep M w s c ((ptmCleanEquiv k State w.length s c).symm u) catSym false with
    | none => none
    | some (u', fl) => some (ptmCleanEquiv k State w.length s c u', fl)

/-- Full single-coin transition on `Fin (ptmCleanCard ...) × (Fin c → Bool)`. Halted states
self-loop on both coins; running states apply `ptmCleanStep` and flip the inspected catalytic bit
if needed (self-looping on out-of-bounds fallback, never reached along valid catalytic runs). -/
@[expose] noncomputable def ptmFullStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (w : List Bool) (s c : ℕ)
    (v : Fin (ptmCleanCard k State w.length s c) × (Fin c → Bool)) (bit : Bool) :
    Fin (ptmCleanCard k State w.length s c) × (Fin c → Bool) :=
  let u := (ptmCleanEquiv k State w.length s c).symm v.1
  if u.state = none then v
  else
    let cp := u.catPosP1.val
    let pos := if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c
    let catSym : Option Bool := if h : 1 ≤ cp ∧ cp ≤ c then some (v.2 ⟨cp - 1, by omega⟩) else none
    match ptmCleanStep M w s c u catSym bit with
    | none => v
    | some (u', fl) =>
      (ptmCleanEquiv k State w.length s c u', condFlipAt v.2 pos (fl && decide (pos < c)))

/-- Initial clean-configuration index for `catalyticInitNTM M.toNTM w τ`. -/
@[expose] noncomputable def ptmInitClean {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (n s c : ℕ) :
    Fin (ptmCleanCard k State n s c) :=
  ptmCleanEquiv k State n s c
    ⟨some M.initial, ⟨1, by omega⟩, fun _ => ⟨s, by omega⟩, fun _ _ => none,
      ⟨1, by omega⟩, ⟨0, by decide⟩⟩

/-- Accepting predicate on encoded clean configurations: halted (`state = none`) with output
summary `[true]` (`outSt = 1`). -/
@[expose] noncomputable def isPtmAccepting (k : ℕ) (State : Type) [Fintype State] (n s c : ℕ)
    (u : Fin (ptmCleanCard k State n s c)) : Bool :=
  let cfg := (ptmCleanEquiv k State n s c).symm u
  decide (cfg.state = none ∧ cfg.outSt = ⟨1, by decide⟩)

/-- Encode any `Cfg` satisfying `CleanInWindow s` and `IsBinaryCatalytic c` into
`Fin (ptmCleanCard ...) × (Fin c → Bool)`. -/
private noncomputable def encodePtmCfg {k : ℕ} {State : Type} [Fintype State] {w : List Bool}
    {s c : ℕ} (cfg : Cfg (k + 1) Bool State w)
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) :
    Fin (ptmCleanCard k State w.length s c) × (Fin c → Bool) :=
  (ptmCleanEquiv k State w.length s c
    { state := cfg.state
      inputPos := cfg.inputPos
      cleanPos := fun i => ⟨(cfg.workTapePos i.castSucc + s).toNat, by have := hwin i; omega⟩
      cleanTapes := fun i j => cfg.workTapes i.castSucc ((j.val : ℤ) - s)
      catPosP1 := ⟨(cfg.workTapePos (Fin.last k) + 1).toNat, by
        have := hcat.1; have := hcat.2.1; omega⟩
      outSt := match cfg.output with
        | [] => ⟨0, by decide⟩
        | [true] => ⟨1, by decide⟩
        | _ => ⟨2, by decide⟩ },
   fun j : Fin c => (cfg.workTapes (Fin.last k) (j.val : ℤ)).getD false)

private theorem encodePtmCfg_init {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (w : List Bool) (s c : ℕ) (τ : Fin c → Bool)
    (hwin : CleanInWindow s (catalyticInitNTM M.toNTM w (List.ofFn τ)))
    (hcat : IsBinaryCatalytic c
      ((catalyticInitNTM M.toNTM w (List.ofFn τ)).workTapes (Fin.last k))
      ((catalyticInitNTM M.toNTM w (List.ofFn τ)).workTapePos (Fin.last k))) :
    encodePtmCfg (catalyticInitNTM M.toNTM w (List.ofFn τ)) hwin hcat =
      (ptmInitClean M w.length s c, τ) := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · apply congrArg (ptmCleanEquiv k State w.length s c)
    refine PtmCleanCfg.mk.injEq .. |>.mpr ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩
    · funext i; apply Fin.ext; simp [catalyticInitNTM]
    · funext i j; simp [catalyticInitNTM, Fin.castSucc_ne_last]
    · apply Fin.ext; simp [catalyticInitNTM]
  · simp [encodePtmCfg, catalyticInitNTM, catalyticTape]

private theorem ptmCleanStep_of_step {k : ℕ} {State : Type} [Fintype State] {w : List Bool}
    {s c : ℕ} (M : MultiTapePTM (k + 1) Bool State)
    {cfg : Cfg (k + 1) Bool State w} (bit : Bool)
    (hwin : CleanInWindow s cfg)
    (hwin' : CleanInWindow s ((M.withCoin bit).toTM.step cfg))
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hcat' : IsBinaryCatalytic c (((M.withCoin bit).toTM.step cfg).workTapes (Fin.last k))
      (((M.withCoin bit).toTM.step cfg).workTapePos (Fin.last k)))
    {q : State} (hq : cfg.state = some q) :
    let enc := encodePtmCfg cfg hwin hcat
    let enc' := encodePtmCfg ((M.withCoin bit).toTM.step cfg) hwin' hcat'
    let cp := ((ptmCleanEquiv k State w.length s c).symm enc.1).catPosP1.val
    let pos := if 1 ≤ cp ∧ cp ≤ c then cp - 1 else c
    let catSym : Option Bool :=
      if h : 1 ≤ cp ∧ cp ≤ c then some (enc.2 ⟨cp - 1, by omega⟩) else none
    ∃ fl : Bool,
      ptmCleanStep M w s c ((ptmCleanEquiv k State w.length s c).symm enc.1) catSym bit =
        some ((ptmCleanEquiv k State w.length s c).symm enc'.1, fl) ∧
      condFlipAt enc.2 pos (fl && decide (pos < c)) = enc'.2 := by
  dsimp only
  let signMove (bound : ℕ) (pos : Fin bound) (d : SignType) : Option (Fin bound) :=
    let next : ℤ := (pos.val : ℤ) + (d : ℤ)
    if h : 0 ≤ next ∧ next < bound then some ⟨next.toNat, by omega⟩ else none
  have hsignMove : ∀ {bound : ℕ} {z : ℤ} {off : ℕ} {d : SignType}
      (h1 : 0 ≤ z + off ∧ z + off < bound)
      (h2 : 0 ≤ z + (d : ℤ) + off ∧ z + (d : ℤ) + off < bound),
      signMove bound ⟨(z + off).toNat, by omega⟩ d =
        some ⟨(z + (d : ℤ) + off).toNat, by omega⟩ := by
    intro bound z off d h1 h2
    dsimp only [signMove]
    have hnext : (((z + off).toNat : ℕ) : ℤ) + (d : ℤ) = z + (d : ℤ) + off := by omega
    simp only [hnext, h2, and_self, ↓reduceDIte]
  set u := (ptmCleanEquiv k State w.length s c).symm (encodePtmCfg cfg hwin hcat).1
  have hu_eq : u =
      { state := cfg.state
        inputPos := cfg.inputPos
        cleanPos := fun i => ⟨(cfg.workTapePos i.castSucc + s).toNat, by have := hwin i; omega⟩
        cleanTapes := fun i j => cfg.workTapes i.castSucc ((j.val : ℤ) - s)
        catPosP1 := ⟨(cfg.workTapePos (Fin.last k) + 1).toNat, by
          have := hcat.1
          have := hcat.2.1
          omega⟩
        outSt := match cfg.output with
          | [] => ⟨0, by decide⟩
          | [true] => ⟨1, by decide⟩
          | _ => ⟨2, by decide⟩ } := by
    simp [u, encodePtmCfg]
  set cfg' := (M.withCoin bit).toTM.step cfg
  have hcfg'_eq : cfg' = ((M.withCoin bit).toTM.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg
      := MultiTapeTM.step_of_state hq
  set act := (M.withCoin bit).toTM.tr q cfg.inputSymbol cfg.workTapeSymbols
  have hcp_val : u.catPosP1.val = (cfg.workTapePos (Fin.last k) + 1).toNat := by rw [hu_eq]
  have hinSym : (if h : 1 ≤ u.inputPos.val ∧ u.inputPos.val ≤ w.length then
      some (w[u.inputPos.val - 1]'(by omega)) else none) = cfg.inputSymbol := by
    have hu_ip : u.inputPos = cfg.inputPos := by rw [hu_eq]
    simp only [hu_ip]
    dsimp only [Cfg.inputSymbol]
    by_cases h1 : 1 ≤ cfg.inputPos.val ∧ cfg.inputPos.val ≤ w.length
    · simp only [h1, and_self, ↓reduceDIte]
      have hne0 : cfg.inputPos ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        rw [Fin.val_zero] at this
        omega
      have hneL : cfg.inputPos.val ≠ w.length + 1 := by omega
      simp [hne0, hneL]
    · simp only [h1, ↓reduceDIte]
      have hlt := cfg.inputPos.isLt
      rcases eq_or_ne cfg.inputPos.val 0 with h0 | hnz
      · have hzero : cfg.inputPos = 0 := Fin.ext h0
        simp [hzero]
      · have htop : cfg.inputPos.val = w.length + 1 := by omega
        simp [htop]
  have hcatSym : (if h : 1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c then
      some ((encodePtmCfg cfg hwin hcat).2 ⟨u.catPosP1.val - 1, by omega⟩) else none) =
      cfg.workTapeSymbols (Fin.last k) := by
    dsimp only [Cfg.workTapeSymbols, encodePtmCfg]
    have hpos_ge := hcat.1
    have hpos_le := hcat.2.1
    by_cases h1 : 1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c
    · simp only [h1, and_self, ↓reduceDIte]
      have hz_eq : ((u.catPosP1.val - 1 : ℕ) : ℤ) = cfg.workTapePos (Fin.last k) := by omega
      rw [hz_eq]
      have hsome := hcat.2.2 (cfg.workTapePos (Fin.last k))
      simp only [show 0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c by omega,
        and_self, ↓reduceIte] at hsome
      cases hval : cfg.workTapes (Fin.last k) (cfg.workTapePos (Fin.last k)) with
      | none =>
        rw [hval] at hsome
        cases hsome
      | some b => rfl
    · simp only [h1, ↓reduceDIte]
      have hnone := hcat.2.2 (cfg.workTapePos (Fin.last k))
      simp only [show ¬(0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c) by
        omega, ↓reduceIte] at hnone
      exact hnone.symm
  have hworkSyms : Fin.lastCases
      (if h : 1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c then
        some ((encodePtmCfg cfg hwin hcat).2 ⟨u.catPosP1.val - 1, by omega⟩) else none)
      (fun i => u.cleanTapes i (u.cleanPos i)) = cfg.workTapeSymbols := by
    funext idx
    refine Fin.lastCases ?_ (fun i => ?_) idx
    · simpa only [Fin.lastCases_last] using hcatSym
    · simp only [Fin.lastCases_castSucc, hu_eq, Cfg.workTapeSymbols]
      have hwi := hwin i
      congr 1
      omega
  have hclean_mv : ∀ i : Fin k,
      signMove (2 * s + 1) (u.cleanPos i) (act.workTapes i.castSucc).2 =
        some ⟨(cfg'.workTapePos i.castSucc + s).toNat, by have := hwin' i; omega⟩ := by
    intro i
    have hwi := hwin i
    have hwi' := hwin' i
    have hpos' : cfg'.workTapePos i.castSucc =
        cfg.workTapePos i.castSucc + ((act.workTapes i.castSucc).2 : ℤ) := by
      rw [hcfg'_eq]
      rfl
    have hsm := hsignMove (bound := 2 * s + 1) (z := cfg.workTapePos i.castSucc)
      (off := s) (d := (act.workTapes i.castSucc).2) (by omega) (by omega)
    rw [hu_eq]
    simpa only [hpos'] using hsm
  have hcat_mv : signMove (c + 2) u.catPosP1 (act.workTapes (Fin.last k)).2 =
      some ⟨(cfg'.workTapePos (Fin.last k) + 1).toNat, by
        have := hcat'.1
        have := hcat'.2.1
        omega⟩ := by
    have h1 := hcat.1
    have h2 := hcat.2.1
    have h1' := hcat'.1
    have h2' := hcat'.2.1
    have hpos' : cfg'.workTapePos (Fin.last k) =
        cfg.workTapePos (Fin.last k) + ((act.workTapes (Fin.last k)).2 : ℤ) := by
      rw [hcfg'_eq]
      rfl
    have hsm := hsignMove (bound := c + 2) (z := cfg.workTapePos (Fin.last k))
      (off := 1) (d := (act.workTapes (Fin.last k)).2) (by omega) (by omega)
    rw [hu_eq]
    simpa only [hpos', Nat.cast_one] using hsm
  have hokClean : ((List.finRange k).all fun i =>
      (signMove (2 * s + 1) (u.cleanPos i) (act.workTapes i.castSucc).2).isSome) = true := by
    rw [List.all_eq_true]
    intro i _
    rw [hclean_mv i]
    rfl
  have hokCat : ((signMove (c + 2) u.catPosP1 (act.workTapes (Fin.last k)).2).isSome &&
      if decide (1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c) then
        match (act.workTapes (Fin.last k)).1 with
        | none => true | some (some _) => true | some none => false
      else
        match (act.workTapes (Fin.last k)).1 with
        | none => true | some none => true | some (some _) => false) = true := by
    rw [hcat_mv]
    simp only [Option.isSome_some, Bool.true_and]
    have hcell := hcat'.2.2 (cfg.workTapePos (Fin.last k))
    rw [hcfg'_eq] at hcell
    simp only [Action.apply] at hcell
    have hpos1 := hcat.1
    have hpos2 := hcat.2.1
    by_cases hin : 1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c
    · simp only [hin, and_self, decide_true, ↓reduceIte]
      have hcond : 0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c := by omega
      simp only [hcond, and_self, ↓reduceIte] at hcell
      cases hw : (act.workTapes (Fin.last k)).1 with
      | none => rfl
      | some o =>
        cases o with
        | some _ => rfl
        | none => simp [hw] at hcell
    · simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hcond : ¬(0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c) := by
        omega
      simp only [hcond, ↓reduceIte] at hcell
      cases hw : (act.workTapes (Fin.last k)).1 with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some _ => simp [hw] at hcell
  let fl : Bool :=
    if decide (1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c) then
      match (act.workTapes (Fin.last k)).1,
        (if h : 1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c then
          some ((encodePtmCfg cfg hwin hcat).2 ⟨u.catPosP1.val - 1, by omega⟩) else none) with
      | some (some b'), some b0 => b' != b0
      | _, _ => false
    else false
  refine ⟨fl, ?_, ?_⟩
  · unfold ptmCleanStep
    have hst_u : u.state = some q := by
      rw [hu_eq]
      exact hq
    change (match u.state with | none => none | some q' => _) = _
    rw [hst_u]
    dsimp only
    rw [hinSym, hworkSyms]
    have hokBoth :
        ((List.finRange k).all (fun i =>
            (signMove (2 * s + 1) (u.cleanPos i) (act.workTapes i.castSucc).2).isSome) &&
          ((signMove (c + 2) u.catPosP1 (act.workTapes (Fin.last k)).2).isSome &&
            if decide (1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c) then
              match (act.workTapes (Fin.last k)).1 with
              | none => true | some (some _) => true | some none => false
            else
              match (act.workTapes (Fin.last k)).1 with
              | none => true | some none => true | some (some _) => false)) = true := by
      rw [hokClean, hokCat]
      rfl
    dsimp only [act, signMove] at hokBoth
    rw [hokBoth]
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    simp only [encodePtmCfg, Equiv.symm_apply_apply]
    refine PtmCleanCfg.mk.injEq .. |>.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [MultiTapeTM.step_of_state hq]
      rfl
    · rw [MultiTapeTM.step_of_state hq]
      rfl
    · funext i
      have hi := hclean_mv i
      rw [hu_eq] at hi
      dsimp only [act, cfg', signMove] at hi
      rw [hi]
      rfl
    · funext i j
      rw [MultiTapeTM.step_of_state hq]
      simp only [Action.apply]
      cases hw : (((M.withCoin bit).toTM.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes
        i.castSucc).1 with
      | none => rfl
      | some sym =>
        have hwi := hwin i
        by_cases hj : j = ⟨(cfg.workTapePos i.castSucc + s).toNat, by omega⟩
        · subst hj
          have hzeq : (((cfg.workTapePos i.castSucc + s).toNat : ℕ) : ℤ) - s =
              cfg.workTapePos i.castSucc := by omega
          dsimp only
          rw [Function.update_self, hzeq, Function.update_self]
        · have hzne : (j.val : ℤ) - s ≠ cfg.workTapePos i.castSucc := by
            intro heq
            apply hj
            apply Fin.ext
            dsimp only
            omega
          simp [Function.update_of_ne hj, Function.update_of_ne hzne]
    · have hc := hcat_mv
      rw [hu_eq] at hc
      dsimp only [act, cfg', signMove] at hc
      rw [hc]
      rfl
    · rw [MultiTapeTM.step_of_state hq]
      simp only [Action.apply]
      generalize ((M.withCoin bit).toTM.tr q cfg.inputSymbol cfg.workTapeSymbols).output = o
      cases cfg.output with
      | nil => rcases o with _ | _ | _ <;> rfl
      | cons a tl =>
        cases tl with
        | nil => cases a <;> rcases o with _ | _ | _ <;> rfl
        | cons b tl' => rcases o with _ | _ | _ <;> simp
  · funext j
    change condFlipAt (encodePtmCfg cfg hwin hcat).2
      (if 1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c then u.catPosP1.val - 1 else c)
      (fl && decide
        ((if 1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c then u.catPosP1.val - 1 else c) < c)) j =
      (encodePtmCfg cfg' hwin' hcat').2 j
    have hpos1 := hcat.1
    have hpos2 := hcat.2.1
    by_cases hin : 1 ≤ u.catPosP1.val ∧ u.catPosP1.val ≤ c
    · have hpos_lt : u.catPosP1.val - 1 < c := by omega
      simp only [hin, and_self, ↓reduceIte, hpos_lt, decide_true, Bool.and_true]
      by_cases hj : j = ⟨u.catPosP1.val - 1, hpos_lt⟩
      · subst hj
        rw [condFlipAt_apply_eq _ _ _ hpos_lt]
        have hzeq : ((u.catPosP1.val - 1 : ℕ) : ℤ) = cfg.workTapePos (Fin.last k) := by omega
        dsimp only [fl, encodePtmCfg]
        simp only [hin, and_self, decide_true, ↓reduceIte, ↓reduceDIte, hcfg'_eq, Action.apply,
          hzeq]
        cases hw : (act.workTapes (Fin.last k)).1 with
        | none => simp
        | some o =>
          cases o with
          | none =>
            have hcell := hcat'.2.2 (cfg.workTapePos (Fin.last k))
            rw [hcfg'_eq] at hcell
            simp only [Action.apply, hw, show 0 ≤ cfg.workTapePos (Fin.last k) ∧
              cfg.workTapePos (Fin.last k) < c by omega, and_self, ↓reduceIte,
              Function.update_self, Option.isSome_none, Bool.false_eq_true] at hcell
          | some b' =>
            simp only [Function.update_self, Option.getD_some]
            cases (cfg.workTapes (Fin.last k) (cfg.workTapePos (Fin.last k))).getD false <;>
              cases b' <;> decide
      · have hzne : (j.val : ℤ) ≠ cfg.workTapePos (Fin.last k) := by
          intro heq
          apply hj
          apply Fin.ext
          dsimp only
          omega
        have hcond_eq : condFlipAt (encodePtmCfg cfg hwin hcat).2 (u.catPosP1.val - 1) fl j =
            (encodePtmCfg cfg hwin hcat).2 j := by
          unfold condFlipAt
          split_ifs with h
          · exact flipAt_ne _ hj
          · rfl
        rw [hcond_eq]
        simp only [encodePtmCfg, hcfg'_eq, Action.apply]
        cases (act.workTapes (Fin.last k)).1 with
        | none => rfl
        | some sym => simp [Function.update_of_ne hzne]
    · simp only [hin, ↓reduceIte, Nat.lt_irrefl, decide_false, Bool.and_false, condFlipAt_false]
      have hzne : (j.val : ℤ) ≠ cfg.workTapePos (Fin.last k) := by omega
      simp only [encodePtmCfg, hcfg'_eq, Action.apply]
      cases (act.workTapes (Fin.last k)).1 with
      | none => rfl
      | some sym => simp [Function.update_of_ne hzne]

/-- Exact single-coin commutation between `MultiTapePTM` and `ptmFullStep`. -/
private theorem encodePtmCfg_step {k : ℕ} {State : Type} [Fintype State] {w : List Bool}
    {s c : ℕ} (M : MultiTapePTM (k + 1) Bool State)
    {cfg : Cfg (k + 1) Bool State w} (bit : Bool)
    (hwin : CleanInWindow s cfg)
    (hwin' : CleanInWindow s ((M.withCoin bit).toTM.step cfg))
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hcat' : IsBinaryCatalytic c (((M.withCoin bit).toTM.step cfg).workTapes (Fin.last k))
      (((M.withCoin bit).toTM.step cfg).workTapePos (Fin.last k))) :
    encodePtmCfg ((M.withCoin bit).toTM.step cfg) hwin' hcat' =
      ptmFullStep M w s c (encodePtmCfg cfg hwin hcat) bit := by
  have hcongr : ∀ {c1 c2 : Cfg (k + 1) Bool State w} (_ : c1 = c2)
      (hw1 : CleanInWindow s c1) (hw2 : CleanInWindow s c2)
      (hc1 : IsBinaryCatalytic c (c1.workTapes (Fin.last k)) (c1.workTapePos (Fin.last k)))
      (hc2 : IsBinaryCatalytic c (c2.workTapes (Fin.last k)) (c2.workTapePos (Fin.last k))),
      encodePtmCfg c1 hw1 hc1 = encodePtmCfg c2 hw2 hc2 := by
    rintro c1 _ rfl _ _ _ _; rfl
  cases hq : cfg.state with
  | none =>
    have hst : ((M.withCoin bit).toTM.step cfg) = cfg := MultiTapeTM.step_of_halt hq
    have hhal : ((ptmCleanEquiv k State w.length s c).symm (encodePtmCfg cfg hwin hcat).1).state =
        none := by
      simp [encodePtmCfg, hq]
    unfold ptmFullStep
    simp only [hhal, ↓reduceIte]
    exact hcongr hst hwin' hwin hcat' hcat
  | some q =>
    obtain ⟨fl, hcl, hfl⟩ := ptmCleanStep_of_step M bit hwin hwin' hcat hcat' hq
    have hnh : ((ptmCleanEquiv k State w.length s c).symm (encodePtmCfg cfg hwin hcat).1).state ≠
        none := by
      simp [encodePtmCfg, hq]
    unfold ptmFullStep
    simp only [hnh, ↓reduceIte]
    rw [hcl]
    exact Prod.ext (by simp) hfl.symm

/-- Multi-coin replay commutation between `MultiTapePTM.stepCoins` and `List.foldl ptmFullStep`
along any valid catalytic run. -/
private theorem encodePtmCfg_stepCoins {k : ℕ} {State : Type} [Fintype State]
    {w : List Bool} {s c T : ℕ} (M : MultiTapePTM (k + 1) Bool State) (τ : Fin c → Bool)
    (hval : CatalyticPTMValid M w (List.ofFn τ) s c T) (coins : List Bool) :
    let hinv := hval.1 coins
    encodePtmCfg (M.stepCoins coins (catalyticInitNTM M.toNTM w (List.ofFn τ))) hinv.1 hinv.2 =
      coins.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ) := by
  induction coins using List.reverseRecOn with
  | nil =>
    exact encodePtmCfg_init M w s c τ (hval.1 []).1 (hval.1 []).2
  | append_singleton coins bit ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← ih]
    have hst := encodePtmCfg_step M bit (hval.1 coins).1
      (by simpa [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons] using
        (hval.1 (coins ++ [bit])).1)
      (hval.1 coins).2
      (by simpa [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons] using
        (hval.1 (coins ++ [bit])).2)
    simpa [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons] using hst

/-- Exact equality between `catalyticAcceptCoins` and the number of coin strings whose replay
under `ptmFullStep` ends in an accepting clean configuration. -/
theorem catalyticAcceptCoins_eq_foldl {k : ℕ} {State : Type} [Fintype State]
    {w : List Bool} {s c T : ℕ} (M : MultiTapePTM (k + 1) Bool State) (τ : Fin c → Bool)
    (hval : CatalyticPTMValid M w (List.ofFn τ) s c T) (t : ℕ) :
    catalyticAcceptCoins M w (List.ofFn τ) t =
      (Finset.univ.filter fun coins : Fin t → Bool =>
        isPtmAccepting k State w.length s c
          ((List.ofFn coins).foldl (ptmFullStep M w s c)
            (ptmInitClean M w.length s c, τ)).1 = true).card := by
  classical
  unfold catalyticAcceptCoins
  congr 1; ext coinVec
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have henc := encodePtmCfg_stepCoins M τ hval (List.ofFn coinVec)
  rw [← henc]
  simp only [isPtmAccepting, encodePtmCfg, Equiv.symm_apply_apply, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  cases (M.stepCoins (List.ofFn coinVec) (catalyticInitNTM M.toNTM w (List.ofFn τ))).output with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => cases a <;> simp
    | cons _ _ => simp

/-- Every vertex reachable from `(ptmInitClean, τ)` along any coin list lies in `Tree(τ)`. -/
theorem reachable_inTree {k : ℕ} {State : Type} [Fintype State]
    {w : List Bool} {s c T : ℕ} (M : MultiTapePTM (k + 1) Bool State) (τ : Fin c → Bool)
    (hval : CatalyticPTMValid M w (List.ofFn τ) s c T) (coins : List Bool) :
    let v := coins.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ)
    (ptmCatSys M w s c).inTree τ ⟨some v.1, v.2⟩ := by
  set sys := ptmCatSys M w s c
  have hhal_in : ∀ (cs : List Bool),
      (M.stepCoins cs (catalyticInitNTM M.toNTM w (List.ofFn τ))).Halted →
      let v := cs.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ)
      sys.inTree τ ⟨some v.1, v.2⟩ := by
    intro cs hh
    dsimp only
    rw [← encodePtmCfg_stepCoins M τ hval cs]
    have hrest := hval.2.2 cs hh
    have htp : (encodePtmCfg _ (hval.1 cs).1 (hval.1 cs).2).2 = τ := by
      funext j; simp [encodePtmCfg, hrest, catalyticTape]
    have hhal : sys.isHalted (encodePtmCfg _ (hval.1 cs).1 (hval.1 cs).2).1 = true := by
      simp [sys, ptmCatSys, encodePtmCfg, hh]
    exact ⟨1, by simp [CatStepSys.parentIter, CatStepSys.step, hhal, htp]⟩
  have hgo : ∀ (rem : ℕ) (cs : List Bool), T ≤ cs.length + rem →
      let v := cs.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ)
      sys.inTree τ ⟨some v.1, v.2⟩ := by
    intro rem
    induction rem with
    | zero => intro cs hle; exact hhal_in cs (hval.2.1 cs (by omega))
    | succ rem ih =>
      intro cs hle
      by_cases hh : (M.stepCoins cs (catalyticInitNTM M.toNTM w (List.ofFn τ))).Halted
      · exact hhal_in cs hh
      · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hh
        have hnext_in := ih (cs ++ [false]) (by simp; omega)
        dsimp only at hnext_in ⊢
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hnext_in
        have hstep_sys :
            sys.step (cs.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ)).1
              (cs.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ)).2 =
            some ⟨some (ptmFullStep M w s c
              (cs.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ)) false).1,
              (ptmFullStep M w s c
              (cs.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ)) false).2⟩ := by
          rw [← encodePtmCfg_stepCoins M τ hval cs]
          have hst' := ptmCleanStep_of_step M false (hval.1 cs).1
            (by simpa [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons] using
              (hval.1 (cs ++ [false])).1)
            (hval.1 cs).2
            (by simpa [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons] using
              (hval.1 (cs ++ [false])).2) hq
          obtain ⟨fl, hcl, hfl⟩ := hst'
          set enc := encodePtmCfg (M.stepCoins cs (catalyticInitNTM M.toNTM w (List.ofFn τ)))
            (hval.1 cs).1 (hval.1 cs).2
          have hnh : ((ptmCleanEquiv k State w.length s c).symm enc.1).state ≠ none := by
            simp [enc, encodePtmCfg, hq]
          have hhal_f : sys.isHalted enc.1 = false := by
            simp [sys, ptmCatSys, hnh]
          have hsym_eq : (if h : sys.catPos enc.1 < c then
              some (enc.2 ⟨sys.catPos enc.1, h⟩) else none) =
              (if h : 1 ≤ ((ptmCleanEquiv k State w.length s c).symm enc.1).catPosP1.val ∧
                ((ptmCleanEquiv k State w.length s c).symm enc.1).catPosP1.val ≤ c then
                some (enc.2 ⟨((ptmCleanEquiv k State w.length s c).symm enc.1).catPosP1.val - 1,
                  by omega⟩)
              else none) := by
            dsimp only [sys, ptmCatSys]
            by_cases hcnd : 1 ≤ ((ptmCleanEquiv k State w.length s c).symm enc.1).catPosP1.val ∧
              ((ptmCleanEquiv k State w.length s c).symm enc.1).catPosP1.val ≤ c
            · simp [hcnd,
                show ((ptmCleanEquiv k State w.length s c).symm enc.1).catPosP1.val - 1 < c by
                  omega]
            · simp [hcnd]
          have hstep_l : sys.step enc.1 enc.2 =
              some ⟨some (ptmCleanEquiv k State w.length s c
                ((ptmCleanEquiv k State w.length s c).symm
                  (encodePtmCfg ((M.withCoin false).toTM.step
                    (M.stepCoins cs (catalyticInitNTM M.toNTM w (List.ofFn τ))))
                    (by simpa [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons] using
                      (hval.1 (cs ++ [false])).1)
                    (by simpa [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons] using
                      (hval.1 (cs ++ [false])).2)).1)),
                condFlipAt enc.2 (sys.catPos enc.1) (fl && decide (sys.catPos enc.1 < c))⟩ := by
            unfold CatStepSys.step
            rw [hhal_f]
            simp only [Bool.false_eq_true, ↓reduceIte, hsym_eq]
            dsimp only [sys, ptmCatSys]
            rw [hcl]
          have hfull_r : ptmFullStep M w s c enc false =
              (ptmCleanEquiv k State w.length s c ((ptmCleanEquiv k State w.length s c).symm
                (encodePtmCfg ((M.withCoin false).toTM.step
                  (M.stepCoins cs (catalyticInitNTM M.toNTM w (List.ofFn τ))))
                  (by simpa [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons] using
                    (hval.1 (cs ++ [false])).1)
                  (by simpa [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons] using
                    (hval.1 (cs ++ [false])).2)).1),
                condFlipAt enc.2 (sys.catPos enc.1) (fl && decide (sys.catPos enc.1 < c))) := by
            unfold ptmFullStep
            simp only [hnh, ↓reduceIte]
            dsimp only [sys, ptmCatSys]
            rw [hcl]
            rfl
          rw [hstep_l, hfull_r]
        obtain ⟨d, hd⟩ := hnext_in
        exact ⟨d + 1, by simp [CatStepSys.parentIter, hstep_sys, hd]⟩
  exact hgo T coins (by omega)

/-- Every coin sequence of length `≥ card S` that stays inside a finite set `S` must halt,
since any non-halting path of length `|S|` repeats a vertex and induces an arbitrarily long
non-halting loop. -/
theorem halted_of_length_ge_card {k : ℕ} {State : Type} [Fintype State]
    {w : List Bool} {s c T : ℕ} (M : MultiTapePTM (k + 1) Bool State) (τ : Fin c → Bool)
    (hval : CatalyticPTMValid M w (List.ofFn τ) s c T)
    (S : Finset (Fin (ptmCleanCard k State w.length s c) × (Fin c → Bool)))
    (hmem : ∀ coins : List Bool,
      coins.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ) ∈ S) :
    ∀ coins : List Bool, S.card ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM w (List.ofFn τ))).Halted := by
  intro coins hlen
  by_contra hnh
  have hprefix_nh : ∀ i ≤ coins.length,
      ¬(M.stepCoins (coins.take i) (catalyticInitNTM M.toNTM w (List.ofFn τ))).Halted := by
    intro i hi hh
    have hsplit : coins = coins.take i ++ coins.drop i := (List.take_append_drop i coins).symm
    rw [hsplit, MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_of_halted M hh] at hnh
    exact hnh hh
  let f : Fin (S.card + 1) → S := fun i =>
    ⟨(coins.take i.val).foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ),
      hmem (coins.take i.val)⟩
  have hnotinj : ¬Function.Injective f := fun hinj => by
    have := Fintype.card_le_of_injective f hinj
    simp at this
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (by omega)
  have hv_eq : (coins.take i.val).foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ) =
      (coins.take j.val).foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ) :=
    congrArg Subtype.val hij_eq
  let pref := coins.take i.val
  let loop := (coins.drop i.val).take (j.val - i.val)
  have hloop_len : loop.length = j.val - i.val := by
    dsimp only [loop]; rw [List.length_take, List.length_drop]; omega
  have htake_j : coins.take j.val = pref ++ loop := by
    have h1 : j.val = i.val + (j.val - i.val) := by omega
    conv_lhs => rw [h1, List.take_add]
  have hloop_fix :
      loop.foldl (ptmFullStep M w s c)
        (pref.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ)) =
      pref.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ) := by
    rw [← List.foldl_append, ← htake_j]; exact hv_eq.symm
  have hiter : ∀ r : ℕ,
      (pref ++ (List.replicate r loop).flatten).foldl (ptmFullStep M w s c)
        (ptmInitClean M w.length s c, τ) =
      pref.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc, List.foldl_append,
        List.foldl_append, hloop_fix, ← List.foldl_append, ih]
  let bigCoins := pref ++ (List.replicate T loop).flatten
  have hbig_len : T ≤ bigCoins.length := by
    have hrep : (List.replicate T loop).flatten.length = T * loop.length := by
      simp [List.length_flatten]
    have hloop_pos : 1 ≤ j.val - i.val := by omega
    simp only [bigCoins, List.length_append, hrep, hloop_len]
    nlinarith
  have hbig_halted : (M.stepCoins bigCoins
      (catalyticInitNTM M.toNTM w (List.ofFn τ))).Halted := hval.2.1 bigCoins hbig_len
  have henc_big := encodePtmCfg_stepCoins M τ hval bigCoins
  have henc_pref := encodePtmCfg_stepCoins M τ hval pref
  have hpair_eq : encodePtmCfg (M.stepCoins bigCoins (catalyticInitNTM M.toNTM w (List.ofFn τ)))
      (hval.1 bigCoins).1 (hval.1 bigCoins).2 =
      encodePtmCfg (M.stepCoins pref (catalyticInitNTM M.toNTM w (List.ofFn τ)))
      (hval.1 pref).1 (hval.1 pref).2 := by
    rw [henc_big, henc_pref, hiter T]
  have hst_eq : (M.stepCoins bigCoins (catalyticInitNTM M.toNTM w (List.ofFn τ))).state =
      (M.stepCoins pref (catalyticInitNTM M.toNTM w (List.ofFn τ))).state := by
    have h1 := congrArg (fun p => ((ptmCleanEquiv k State w.length s c).symm p.1).state) hpair_eq
    simpa [encodePtmCfg] using h1
  exact hprefix_nh i.val (by omega) (hst_eq.symm.trans hbig_halted)

/-! ### Case 1: Exact `2P` matrix powering on `Tree(τ)` -/

private theorem reindex_pow {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Semiring R] (e : m ≃ n) (A : Matrix m m R) :
    ∀ t : ℕ, (Matrix.reindex e e A) ^ t = Matrix.reindex e e (A ^ t)
  | 0 => by
    ext i j
    simp [Matrix.one_apply, e.symm.injective.eq_iff]
  | t + 1 => by
    rw [pow_succ, pow_succ, reindex_pow e A t]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp fun k => (A ^ t) (e.symm i) k * A k (e.symm j)

/-- Pre-order indexed enumeration of the non-root nodes of `Tree(τ)` (`Fin (sys.treeSize τ)`),
matching `CatStepSys.preOrderNodes`. -/
@[expose] noncomputable def treeNodeAt {M c : ℕ} (sys : CatStepSys M c) (τ : Fin c → Bool)
    (i : Fin (sys.treeSize τ)) : Fin M × (Fin c → Bool) :=
  (sys.preOrderNodes τ)[i.val]'(by rw [sys.length_preOrderNodes]; exact i.isLt)

/-- `treeNodeAt sys τ` enumerates the non-root nodes of `Tree(τ)` without duplicates. -/
theorem treeNodeAt_injective {M c : ℕ} (sys : CatStepSys M c) (τ : Fin c → Bool) :
    Function.Injective (treeNodeAt sys τ) := by
  intro i j heq
  have hnd := List.nodup_iff_injective_getElem.mp (sys.nodup_preOrderNodes τ)
  have hget : (⟨i.val, by rw [sys.length_preOrderNodes]; exact i.isLt⟩ :
        Fin (sys.preOrderNodes τ).length) =
      ⟨j.val, by rw [sys.length_preOrderNodes]; exact j.isLt⟩ := hnd heq
  exact Fin.ext (congrArg (Fin.val (n := (sys.preOrderNodes τ).length)) hget)

/-- Every non-root node `(u, w)` in `Tree(τ)` appears at some index of `treeNodeAt sys τ`. -/
theorem mem_treeNodeAt_of_inTree {M c : ℕ} (sys : CatStepSys M c) (τ : Fin c → Bool)
    {v : Fin M × (Fin c → Bool)} (hv : sys.inTree τ ⟨some v.1, v.2⟩) :
    ∃ r : Fin (sys.treeSize τ), treeNodeAt sys τ r = v := by
  have hmem : v ∈ sys.preOrderNodes τ := (sys.mem_preOrderNodes_iff τ v).mpr hv
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
  exact ⟨⟨idx, by rwa [sys.length_preOrderNodes] at hidx⟩, hget⟩

/-- Pre-order bijection between `Fin (sys.treeSize τ)` and `(sys.preOrderNodes τ).toFinset`. -/
@[expose] noncomputable def treeNodeEquiv {M c : ℕ} (sys : CatStepSys M c) (τ : Fin c → Bool) :
    Fin (sys.treeSize τ) ≃ (sys.preOrderNodes τ).toFinset :=
  Equiv.ofBijective
    (fun i => ⟨treeNodeAt sys τ i, List.mem_toFinset.mpr (List.getElem_mem _)⟩)
    ⟨fun _ _ h => treeNodeAt_injective sys τ (congrArg Subtype.val h),
     fun ⟨v, hv⟩ =>
       let h := mem_treeNodeAt_of_inTree sys τ
         ((sys.mem_preOrderNodes_iff τ v).mp (List.mem_toFinset.mp hv))
       ⟨h.choose, Subtype.ext h.choose_spec⟩⟩

/-- Induced `2 P` transition count matrix on the `sys.treeSize τ` non-root nodes of `Tree(τ)`
indexed by `treeNodeAt` (`CatStepSys.preOrderNodes`), defined by reindexing
`Matrix.coinStepMatrix`. -/
@[expose] noncomputable def case1CountMat {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (w : List Bool) (s c : ℕ) (τ : Fin c → Bool)
    (R : Type*) [CommSemiring R] :
    Matrix (Fin ((ptmCatSys M w s c).treeSize τ))
      (Fin ((ptmCatSys M w s c).treeSize τ)) R :=
  let sys := ptmCatSys M w s c
  let e := treeNodeEquiv sys τ
  Matrix.reindex e.symm e.symm
    (Matrix.coinStepMatrix (R := R) (ptmFullStep M w s c) (sys.preOrderNodes τ).toFinset)

private theorem coinStepMatrix_mulVec_of_mem {α R : Type*} [DecidableEq α] [CommSemiring R]
    {next : α → Bool → α} {s : Finset α} {x : s} (hx : ∀ b, next x b ∈ s) (g : s → R) :
    ((Matrix.coinStepMatrix next s).mulVec g) x = ∑ b : Bool, g ⟨next x b, hx b⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.coinStepMatrix, Finset.sum_mul, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single ⟨next x b, hx b⟩]
  · simp
  · intro y _ hy
    simp only [show ¬ next x b = y from fun h => hy (Subtype.ext h.symm), ↓reduceIte]
  · simp

private theorem coinStepMatrix_pow_mulVec_of_closed {α R : Type*} [DecidableEq α] [CommSemiring R]
    {next : α → Bool → α} {s : Finset α} {Reach : α → Prop}
    (hsub : ∀ x, Reach x → x ∈ s) (hclosed : ∀ x, Reach x → ∀ b, Reach (next x b))
    (f : α → R) (t : ℕ) (x : s) (hx : Reach x) :
    ((Matrix.coinStepMatrix next s ^ t).mulVec fun y : s => f y) x =
      ∑ w : Fin t → Bool, f ((List.ofFn w).foldl next x) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have hsplit (g : (Fin (t + 1) → Bool) → R) :
        ∑ w : Fin (t + 1) → Bool, g w = ∑ b : Bool, ∑ w : Fin t → Bool, g (Fin.cons b w) := by
      rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ => Bool).sum_comp]
      rfl
    rw [pow_succ', ← Matrix.mulVec_mulVec,
      coinStepMatrix_mulVec_of_mem (fun b => hsub _ (hclosed x hx b)), hsplit]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih ⟨next x b, hsub _ (hclosed x hx b)⟩ (hclosed x hx b)]
    simp [List.ofFn_succ]

private theorem case1CountMat_pow_sum_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (w : List Bool) (s c T : ℕ) (τ : Fin c → Bool)
    (hval : CatalyticPTMValid M w (List.ofFn τ) s c T)
    (rStart : Fin ((ptmCatSys M w s c).treeSize τ))
    (hrStart : treeNodeAt (ptmCatSys M w s c) τ rStart = (ptmInitClean M w.length s c, τ))
    (f : Fin (ptmCleanCard k State w.length s c) × (Fin c → Bool) → ℕ) (t : ℕ) :
    ∑ rAcc : Fin ((ptmCatSys M w s c).treeSize τ),
        (case1CountMat M w s c τ ℕ ^ t) rStart rAcc * f (treeNodeAt (ptmCatSys M w s c) τ rAcc) =
      ∑ cs : Fin t → Bool,
        f ((List.ofFn cs).foldl (ptmFullStep M w s c)
          (treeNodeAt (ptmCatSys M w s c) τ rStart)) := by
  let sys := ptmCatSys M w s c
  let e := treeNodeEquiv sys τ
  let Reach : Fin (ptmCleanCard k State w.length s c) × (Fin c → Bool) → Prop := fun v =>
    ∃ cs : List Bool, cs.foldl (ptmFullStep M w s c) (ptmInitClean M w.length s c, τ) = v
  have hsub : ∀ v, Reach v → v ∈ (sys.preOrderNodes τ).toFinset := by
    rintro v ⟨cs, rfl⟩
    exact List.mem_toFinset.mpr ((sys.mem_preOrderNodes_iff τ _).mpr (reachable_inTree M τ hval cs))
  have hclosed : ∀ v, Reach v → ∀ b, Reach (ptmFullStep M w s c v b) := by
    rintro v ⟨cs, rfl⟩ b
    exact ⟨cs ++ [b], by simp⟩
  have hmv := coinStepMatrix_pow_mulVec_of_closed (R := ℕ) hsub hclosed f t (e rStart)
    ⟨[], hrStart.symm⟩
  calc ∑ rAcc : Fin (sys.treeSize τ),
        (case1CountMat M w s c τ ℕ ^ t) rStart rAcc * f (treeNodeAt sys τ rAcc)
      = ∑ rAcc : Fin (sys.treeSize τ),
          (Matrix.coinStepMatrix (R := ℕ) (ptmFullStep M w s c)
            (sys.preOrderNodes τ).toFinset ^ t) (e rStart) (e rAcc) * f (e rAcc : _) := by
        refine Finset.sum_congr rfl fun rAcc _ => ?_
        dsimp only [case1CountMat]
        rw [reindex_pow]
        rfl
    _ = (Matrix.coinStepMatrix (R := ℕ) (ptmFullStep M w s c)
          (sys.preOrderNodes τ).toFinset ^ t).mulVec (fun y => f y) (e rStart) := by
        simpa [Matrix.mulVec, dotProduct] using
          e.sum_comp fun y =>
            (Matrix.coinStepMatrix (R := ℕ) (ptmFullStep M w s c)
              (sys.preOrderNodes τ).toFinset ^ t) (e rStart) y * f y
    _ = ∑ cs : Fin t → Bool,
          f ((List.ofFn cs).foldl (ptmFullStep M w s c) (treeNodeAt sys τ rStart)) := hmv

/-- For any valid catalytic `MultiTapePTM` run, the `(rStart, rAcc)` entry of
`(case1CountMat M w s c τ ℕ) ^ t` equals the number of length-`t` coin sequences carrying
`treeNodeAt sys τ rStart` to `treeNodeAt sys τ rAcc`. -/
theorem case1CountMat_pow_eq_card {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (w : List Bool) (s c T : ℕ) (τ : Fin c → Bool)
    (hval : CatalyticPTMValid M w (List.ofFn τ) s c T)
    (rStart : Fin ((ptmCatSys M w s c).treeSize τ))
    (hrStart : treeNodeAt (ptmCatSys M w s c) τ rStart = (ptmInitClean M w.length s c, τ))
    (t : ℕ) (rAcc : Fin ((ptmCatSys M w s c).treeSize τ)) :
    (case1CountMat M w s c τ ℕ ^ t) rStart rAcc =
      (Finset.univ.filter fun cs : Fin t → Bool =>
        (List.ofFn cs).foldl (ptmFullStep M w s c) (treeNodeAt (ptmCatSys M w s c) τ rStart) =
          treeNodeAt (ptmCatSys M w s c) τ rAcc).card := by
  have h := case1CountMat_pow_sum_eq M w s c T τ hval rStart hrStart
    (fun v => if v = treeNodeAt (ptmCatSys M w s c) τ rAcc then 1 else 0) t
  rw [Finset.sum_eq_single rAcc] at h
  · simp only [↓reduceIte, mul_one] at h
    rw [Finset.card_filter]
    exact h
  · intro r _ hr
    have hne : treeNodeAt (ptmCatSys M w s c) τ r ≠ treeNodeAt (ptmCatSys M w s c) τ rAcc :=
      fun heq => hr (treeNodeAt_injective (ptmCatSys M w s c) τ heq)
    simp only [hne, ↓reduceIte, mul_zero]
  · intro habs; exact absurd (Finset.mem_univ rAcc) habs

/-- For any valid catalytic `MultiTapePTM` run, summing
`(case1CountMat M w s c τ ℕ ^ L) rStart rAcc` over accepting indices `rAcc` of `Tree(τ)` equals
`catalyticAcceptCoins M w (List.ofFn τ) L`. -/
theorem case1CountMat_accCount_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (w : List Bool) (s c T : ℕ) (τ : Fin c → Bool)
    (hval : CatalyticPTMValid M w (List.ofFn τ) s c T)
    (rStart : Fin ((ptmCatSys M w s c).treeSize τ))
    (hrStart : treeNodeAt (ptmCatSys M w s c) τ rStart = (ptmInitClean M w.length s c, τ))
    (L : ℕ) :
    (∑ rAcc : Fin ((ptmCatSys M w s c).treeSize τ),
      if isPtmAccepting k State w.length s c (treeNodeAt (ptmCatSys M w s c) τ rAcc).1 = true
      then (case1CountMat M w s c τ ℕ ^ L) rStart rAcc else 0) =
    catalyticAcceptCoins M w (List.ofFn τ) L := by
  let sys := ptmCatSys M w s c
  have h := case1CountMat_pow_sum_eq M w s c T τ hval rStart hrStart
    (fun v => if isPtmAccepting k State w.length s c v.1 = true then 1 else 0) L
  rw [catalyticAcceptCoins_eq_foldl M τ hval L, Finset.card_filter, ← hrStart]
  simpa [mul_ite] using h

private theorem clock_transport_bp {T L aT aL : ℕ} (hmul : aL * 2 ^ T = aT * 2 ^ L) :
    (2 * 2 ^ T ≤ 3 * aT → 2 * 2 ^ L ≤ 3 * aL) ∧
    (3 * aT ≤ 2 ^ T → 3 * aL ≤ 2 ^ L) := by
  have hT_pos : 0 < 2 ^ T := Nat.two_pow_pos T
  refine ⟨fun h => Nat.le_of_mul_le_mul_right ?_ hT_pos,
    fun h => Nat.le_of_mul_le_mul_right ?_ hT_pos⟩
  · calc 2 * 2 ^ L * 2 ^ T = 2 * 2 ^ T * 2 ^ L := by ring
      _ ≤ 3 * aT * 2 ^ L := Nat.mul_le_mul_right _ h
      _ = 3 * (aT * 2 ^ L) := by ring
      _ = 3 * (aL * 2 ^ T) := by rw [hmul]
      _ = 3 * aL * 2 ^ T := by ring
  · calc 3 * aL * 2 ^ T = 3 * (aL * 2 ^ T) := by ring
      _ = 3 * (aT * 2 ^ L) := by rw [hmul]
      _ = 3 * aT * 2 ^ L := by ring
      _ ≤ 2 ^ T * 2 ^ L := Nat.mul_le_mul_right _ h
      _ = 2 ^ L * 2 ^ T := by ring

/-- Step count `2 ^ ⌈log₂ S⌉` for Case 1 matrix powering on `Tree(τ)`. -/
@[irreducible] def case1PowSteps (S : ℕ) : ℕ := 2 ^ Nat.clog 2 S

theorem case1PowSteps_eq (S : ℕ) : case1PowSteps S = 2 ^ Nat.clog 2 S := by
  unfold case1PowSteps; rfl

/-- **Case 1 (exact `2P` matrix-powering acceptance count on `Tree(τ)`)**: adapted from the
small-tree case of [KouckyMertzPyneSami2025] (locator not checked; library-specific formulation,
not a verbatim numbered theorem of the paper, and neither a case dichotomy nor a machine-level
space bound is formalized here).

For any native `CBPSPACE` decider `M`, input `a`, and initial catalytic tape `τ`, letting
`S = sys.treeSize τ` and `L = case1PowSteps S = 2 ^ ⌈log₂ S⌉`, the initial configuration
`(ptmInitClean M (enc a).length (s a) (c a), τ)` appears at some pre-order index `rStart : Fin S`
of `treeNodeAt sys τ` such that the accepting row sum
`accCount = ∑_{r ∈ Acc} ((case1CountMat M (enc a) (s a) (c a) τ ℕ) ^ L)_{rStart, r}` equals
`catalyticAcceptCoins M (enc a) (List.ofFn τ) L` and satisfies the bounded-error separation
`2 * 2 ^ L ≤ 3 * accCount` when `a ∈ A` and `3 * accCount ≤ 2 ^ L` when `a ∉ A` (unaffected by
unreachable garden-of-Eden rows of `Tree(τ)`). Auxiliary matrix-powering register restoration
(`Cslib.Catalytic.matPowIterStep_spec`) and deterministic compilation are left to follow-up
work. -/
theorem cbpl_case1_matPow_count {α : Type} {k : ℕ} {State : Type} [Fintype State]
    {enc : α ↪ List Bool} {A : Set α} {s c : α → ℕ}
    {M : MultiTapePTM (k + 1) Bool State} (hdec : DecidesCatalyticallyBP M enc A s c)
    (a : α) (τ : Fin (c a) → Bool) :
    let w := enc a
    let sys := ptmCatSys M w (s a) (c a)
    let S := sys.treeSize τ
    let L := case1PowSteps S
    let A_mat := case1CountMat M w (s a) (c a) τ ℕ
    ∃ rStart : Fin S,
      treeNodeAt sys τ rStart = (ptmInitClean M w.length (s a) (c a), τ) ∧
      let accCount : ℕ :=
        ∑ rAcc : Fin S,
          if isPtmAccepting k State w.length (s a) (c a) (treeNodeAt sys τ rAcc).1
          then (A_mat ^ L) rStart rAcc else 0
      accCount = catalyticAcceptCoins M w (List.ofFn τ) L ∧
      (a ∈ A → 2 * 2 ^ L ≤ 3 * accCount) ∧
      (a ∉ A → 3 * accCount ≤ 2 ^ L) := by
  let w := enc a
  let sys := ptmCatSys M w (s a) (c a)
  let S := sys.treeSize τ
  let L := case1PowSteps S
  obtain ⟨T, hval, hmemA, hnotA⟩ := hdec a (List.ofFn τ) (by simp)
  have hinit_in : sys.inTree τ ⟨some (ptmInitClean M w.length (s a) (c a)), τ⟩ :=
    reachable_inTree M τ hval []
  obtain ⟨rStart, hrStart⟩ := mem_treeNodeAt_of_inTree sys τ
    (v := (ptmInitClean M w.length (s a) (c a), τ)) hinit_in
  have hhalted_L : ∀ cs : List Bool, L ≤ cs.length →
      (M.stepCoins cs (catalyticInitNTM M.toNTM w (List.ofFn τ))).Halted := by
    have hcard_le : (sys.preOrderNodes τ).toFinset.card ≤ L := by
      rw [List.toFinset_card_of_nodup (sys.nodup_preOrderNodes τ), sys.length_preOrderNodes,
        show L = 2 ^ Nat.clog 2 S from case1PowSteps_eq S]
      exact Nat.le_pow_clog (by decide) S
    have hmem_set : ∀ cs : List Bool,
        cs.foldl (ptmFullStep M w (s a) (c a)) (ptmInitClean M w.length (s a) (c a), τ) ∈
          (sys.preOrderNodes τ).toFinset := fun cs =>
      List.mem_toFinset.mpr ((sys.mem_preOrderNodes_iff τ _).mpr (reachable_inTree M τ hval cs))
    intro cs hle
    exact halted_of_length_ge_card M τ hval (sys.preOrderNodes τ).toFinset hmem_set cs
      (hcard_le.trans hle)
  have hacc_eq := case1CountMat_accCount_eq M w (s a) (c a) T τ hval rStart hrStart L
  have htr := clock_transport_bp (catalyticAcceptCoins_mul_two_pow M hval.2.1 hhalted_L)
  exact ⟨rStart, hrStart, hacc_eq, fun ha => hacc_eq.symm ▸ htr.1 (hmemA ha),
    fun ha => hacc_eq.symm ▸ htr.2 (hnotA ha)⟩

/-! ### Case 2: Recursive dyadic fixed-point matrix squaring -/

/-- Recursive integer dyadic fixed-point matrix squaring at precision `b` bits: entry `(x, y)`
approximates `2 ^ b * (P ^ (2 ^ k))_{x, y}` from below via floor division by `2 ^ b` at each
squaring level. -/
@[expose] def dyadicMatSq {V : Type*} [Fintype V] [DecidableEq V]
    (step : V → Bool → V) (b : ℕ) : ℕ → V → V → ℕ
  | 0, x, y =>
    ((if step x false = y then 1 else 0) + (if step x true = y then 1 else 0)) * 2 ^ (b - 1)
  | k + 1, x, y =>
    (∑ z : V, dyadicMatSq step b k x z * dyadicMatSq step b k z y) / 2 ^ b

/-- Exact rational stochastic transition matrix `P` of a fair-coin map `step : V → Bool → V`,
defined by halving and reindexing `Matrix.coinStepMatrix`. -/
@[expose] def coinStochMat {V : Type*} [Fintype V] [DecidableEq V]
    (step : V → Bool → V) : Matrix V V ℚ :=
  let e : (Finset.univ : Finset V) ≃ V := Equiv.subtypeUnivEquiv Finset.mem_univ
  Matrix.reindex e e ((2 : ℚ)⁻¹ • Matrix.coinStepMatrix (R := ℚ) step Finset.univ)

private theorem coinStochMat_pow_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (step : V → Bool → V) (f : V → ℚ) (t : ℕ) (x : V) :
    ∑ y : V, (coinStochMat step ^ t) x y * f y =
      (∑ w : Fin t → Bool, f ((List.ofFn w).foldl step x)) / 2 ^ t := by
  let e : (Finset.univ : Finset V) ≃ V := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hmv := Matrix.coinStepMatrix_pow_mulVec (next := step) (R := ℚ)
    (s := (Finset.univ : Finset V)) (fun _ _ _ => Finset.mem_univ _) f t (e.symm x)
  calc ∑ y : V, (coinStochMat step ^ t) x y * f y
      = ∑ y : (Finset.univ : Finset V),
          (((2 : ℚ)⁻¹ • Matrix.coinStepMatrix (R := ℚ) step Finset.univ) ^ t) (e.symm x) y *
            f y := by
        have hstep : ∀ y : V, (coinStochMat step ^ t) x y * f y =
            (((2 : ℚ)⁻¹ • Matrix.coinStepMatrix (R := ℚ) step Finset.univ) ^ t)
              (e.symm x) (e.symm y) * f y := fun y => by
          dsimp only [coinStochMat]
          rw [reindex_pow]
          rfl
        simp_rw [hstep]
        exact (e.sum_comp fun y : V =>
          (((2 : ℚ)⁻¹ • Matrix.coinStepMatrix (R := ℚ) step Finset.univ) ^ t)
            (e.symm x) (e.symm y) * f y).symm
    _ = ((2 : ℚ)⁻¹ ^ t) *
          (Matrix.coinStepMatrix (R := ℚ) step Finset.univ ^ t).mulVec (fun y => f y)
            (e.symm x) := by
        rw [smul_pow, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    _ = (∑ w : Fin t → Bool, f ((List.ofFn w).foldl step x)) / 2 ^ t := by
        rw [hmv, inv_pow, div_eq_inv_mul]; rfl

private theorem coinStochMat_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (step : V → Bool → V) (t : ℕ) (x y : V) : 0 ≤ (coinStochMat step ^ t) x y := by
  have h := coinStochMat_pow_mulVec step (fun z => if z = y then 1 else 0) t x
  rw [Finset.sum_eq_single y] at h
  · simp only [↓reduceIte, mul_one] at h
    rw [h]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
  · intro z _ hz; simp [hz]
  · intro habs; exact absurd (Finset.mem_univ y) habs

private theorem coinStochMat_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (step : V → Bool → V) (t : ℕ) (x : V) : ∑ y : V, (coinStochMat step ^ t) x y = 1 := by
  have h := coinStochMat_pow_mulVec step (fun _ => 1) t x
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.trans (div_self (by positivity))

private theorem coinStochMat_pow_sum_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (step : V → Bool → V) (P : V → Bool) (t : ℕ) (x : V) :
    ∑ y ∈ Finset.univ.filter (fun v => P v = true), (coinStochMat step ^ t) x y =
      ((Finset.univ.filter fun cs : Fin t → Bool =>
        P ((List.ofFn cs).foldl step x) = true).card : ℚ) / 2 ^ t := by
  have h := coinStochMat_pow_mulVec step (fun v => if P v = true then 1 else 0) t x
  have hL : ∑ y : V, (coinStochMat step ^ t) x y * (if P y = true then (1 : ℚ) else 0) =
      ∑ y ∈ Finset.univ.filter (fun v => P v = true), (coinStochMat step ^ t) x y := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [hL] at h
  simpa only [Finset.sum_boole] using h

/-- **Dyadic fixed-point matrix-squaring error bounds**: for any finite fair-coin transition
`step : V → Bool → V`, precision `b ≥ 1`, and squaring depth `k`:
1. Every entry `(dyadicMatSq step b k x y : ℚ) / 2 ^ b` lower-approximates `(P ^ (2 ^ k)) x y`.
2. Every row-sum deficit is at most `((2 ^ k - 1) * Fintype.card V : ℚ) / 2 ^ b`.
3. For any subset `S : Finset V` (e.g. accepting configurations), the subset-sum rounding deficit
   lies in `[0, ((2 ^ k - 1) * Fintype.card V : ℚ) / 2 ^ b]`. -/
theorem dyadicMatSq_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (step : V → Bool → V) {b : ℕ} (hb : 1 ≤ b) :
    ∀ (k : ℕ),
      (∀ x y : V, (dyadicMatSq step b k x y : ℚ) / 2 ^ b ≤ (coinStochMat step ^ (2 ^ k)) x y) ∧
      (∀ x : V, 1 - ∑ y : V, (dyadicMatSq step b k x y : ℚ) / 2 ^ b ≤
        (((2 ^ k - 1) * Fintype.card V : ℕ) : ℚ) / 2 ^ b) ∧
      (∀ (x : V) (S : Finset V),
        0 ≤ (∑ y ∈ S, (coinStochMat step ^ (2 ^ k)) x y) -
              (∑ y ∈ S, (dyadicMatSq step b k x y : ℚ) / 2 ^ b) ∧
        (∑ y ∈ S, (coinStochMat step ^ (2 ^ k)) x y) -
          (∑ y ∈ S, (dyadicMatSq step b k x y : ℚ) / 2 ^ b) ≤
          (((2 ^ k - 1) * Fintype.card V : ℕ) : ℚ) / 2 ^ b) := by
  have h2b_pos : (0 : ℚ) < (2 : ℚ) ^ b := by positivity
  have hbase : ∀ k : ℕ,
      (∀ x y : V, (dyadicMatSq step b k x y : ℚ) / 2 ^ b ≤ (coinStochMat step ^ (2 ^ k)) x y) ∧
      (∀ x : V, 1 - ∑ y : V, (dyadicMatSq step b k x y : ℚ) / 2 ^ b ≤
        (((2 ^ k - 1) * Fintype.card V : ℕ) : ℚ) / 2 ^ b) := by
    intro k
    induction k with
    | zero =>
      have hpow : (2 : ℚ) ^ b = (2 : ℚ) ^ (b - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ]
      have heq0 : ∀ x y : V, (dyadicMatSq step b 0 x y : ℚ) / 2 ^ b = coinStochMat step x y := by
        intro x y
        simp only [dyadicMatSq, coinStochMat, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.coinStepMatrix, Fintype.sum_bool,
          Equiv.subtypeUnivEquiv_symm_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
          Nat.cast_ofNat, hpow]
        have hpos1 : (0 : ℚ) < (2 : ℚ) ^ (b - 1) := by positivity
        split_ifs <;> field_simp <;> ring
      refine ⟨fun x y => by rw [heq0 x y, pow_zero, pow_one], fun x => ?_⟩
      simp_rw [heq0 x]
      have hrs := coinStochMat_row_sum step 1 x
      simp only [pow_one] at hrs
      rw [hrs]; simp
    | succ k ih =>
      obtain ⟨hup, hdef⟩ := ih
      have hup_succ : ∀ x y : V,
          (dyadicMatSq step b (k + 1) x y : ℚ) / 2 ^ b ≤
            (coinStochMat step ^ (2 ^ (k + 1))) x y := by
        intro x y
        have hfloor : (((∑ z : V, dyadicMatSq step b k x z * dyadicMatSq step b k z y) /
            2 ^ b : ℕ) : ℚ) * (2 : ℚ) ^ b ≤
            ((∑ z : V, dyadicMatSq step b k x z * dyadicMatSq step b k z y : ℕ) : ℚ) := by
          exact_mod_cast Nat.div_mul_le_self _ (2 ^ b)
        have hstep_le : (dyadicMatSq step b (k + 1) x y : ℚ) / 2 ^ b ≤
            ∑ z : V, ((dyadicMatSq step b k x z : ℚ) / 2 ^ b) *
              ((dyadicMatSq step b k z y : ℚ) / 2 ^ b) := by
          rw [dyadicMatSq]
          have hdiv : (((∑ z : V, dyadicMatSq step b k x z * dyadicMatSq step b k z y) /
              2 ^ b : ℕ) : ℚ) / 2 ^ b ≤
              ((∑ z : V, dyadicMatSq step b k x z * dyadicMatSq step b k z y : ℕ) : ℚ) /
                ((2 : ℚ) ^ b * (2 : ℚ) ^ b) := by
            rw [div_le_div_iff₀ h2b_pos (mul_pos h2b_pos h2b_pos)]
            nlinarith
          refine hdiv.trans_eq ?_
          simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun z _ => by ring
        calc (dyadicMatSq step b (k + 1) x y : ℚ) / 2 ^ b
            ≤ ∑ z : V, ((dyadicMatSq step b k x z : ℚ) / 2 ^ b) *
                ((dyadicMatSq step b k z y : ℚ) / 2 ^ b) := hstep_le
          _ ≤ ∑ z : V, (coinStochMat step ^ (2 ^ k)) x z *
                (coinStochMat step ^ (2 ^ k)) z y :=
              Finset.sum_le_sum fun z _ => mul_le_mul (hup x z) (hup z y) (by positivity)
                (coinStochMat_nonneg step (2 ^ k) x z)
          _ = (coinStochMat step ^ (2 ^ k) * coinStochMat step ^ (2 ^ k)) x y :=
              (Matrix.mul_apply ..).symm
          _ = (coinStochMat step ^ (2 ^ (k + 1))) x y := by
              rw [← pow_add, pow_succ, mul_two]
      refine ⟨hup_succ, fun x => ?_⟩
      let q (u v : V) : ℚ := (dyadicMatSq step b k u v : ℚ) / 2 ^ b
      have hq_nn : ∀ u v, 0 ≤ q u v := fun u v => by dsimp only [q]; positivity
      have hq_sum_le : ∀ u, ∑ v : V, q u v ≤ 1 := fun u => by
        calc ∑ v : V, q u v ≤ ∑ v : V, (coinStochMat step ^ (2 ^ k)) u v :=
              Finset.sum_le_sum fun v _ => hup u v
          _ = 1 := coinStochMat_row_sum step (2 ^ k) u
      have hceil : ∀ y : V,
          (∑ z : V, q x z * q z y) - 1 / (2 : ℚ) ^ b ≤
            (dyadicMatSq step b (k + 1) x y : ℚ) / 2 ^ b := by
        intro y
        set num : ℕ := ∑ z : V, dyadicMatSq step b k x z * dyadicMatSq step b k z y
        have hlt : num < (num / 2 ^ b + 1) * 2 ^ b := by
          have := Nat.div_add_mod num (2 ^ b)
          have hmod := Nat.mod_lt num (Nat.two_pow_pos b)
          nlinarith
        have hq_lt : (num : ℚ) ≤ (((num / 2 ^ b : ℕ) : ℚ) + 1) * (2 : ℚ) ^ b := by
          exact_mod_cast hlt.le
        have hnum_eq : ∑ z : V, q x z * q z y = (num : ℚ) / ((2 : ℚ) ^ b * (2 : ℚ) ^ b) := by
          simp only [q, num, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun z _ => by ring
        rw [hnum_eq, dyadicMatSq]
        change (num : ℚ) / ((2 : ℚ) ^ b * (2 : ℚ) ^ b) - 1 / (2 : ℚ) ^ b ≤
          ((num / 2 ^ b : ℕ) : ℚ) / (2 : ℚ) ^ b
        have hmul : (num : ℚ) - (2 : ℚ) ^ b ≤ ((num / 2 ^ b : ℕ) : ℚ) * (2 : ℚ) ^ b := by
          linarith
        rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (mul_pos h2b_pos h2b_pos) h2b_pos]
        nlinarith
      have hsum_ge :
          (∑ z : V, q x z * ∑ y : V, q z y) - (Fintype.card V : ℚ) / (2 : ℚ) ^ b ≤
            ∑ y : V, (dyadicMatSq step b (k + 1) x y : ℚ) / 2 ^ b := by
        have hs := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hceil y
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
        rw [Finset.sum_comm] at hs
        have hfact : ∑ z : V, ∑ y : V, q x z * q z y = ∑ z : V, q x z * ∑ y : V, q z y :=
          Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm
        rw [hfact, mul_one_div] at hs
        exact hs
      set E : ℚ := (((2 ^ k - 1) * Fintype.card V : ℕ) : ℚ) / (2 : ℚ) ^ b
      have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
      have hdef_step : 1 - ∑ z : V, q x z * ∑ y : V, q z y ≤ 2 * E := by
        have hid : 1 - ∑ z : V, q x z * ∑ y : V, q z y =
            (1 - ∑ z : V, q x z) + ∑ z : V, q x z * (1 - ∑ y : V, q z y) := by
          have : ∑ z : V, q x z * (1 - ∑ y : V, q z y) =
              (∑ z : V, q x z) - ∑ z : V, q x z * ∑ y : V, q z y := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
          linarith
        rw [hid]
        have hterm : ∑ z : V, q x z * (1 - ∑ y : V, q z y) ≤ (∑ z : V, q x z) * E := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hdef z) (hq_nn x z)
        have h1 : 1 - ∑ z : V, q x z ≤ E := hdef x
        have h2 : (∑ z : V, q x z) * E ≤ 1 * E := mul_le_mul_of_nonneg_right (hq_sum_le x) hE_nn
        linarith
      have hE_succ : 2 * E + (Fintype.card V : ℚ) / (2 : ℚ) ^ b =
          (((2 ^ (k + 1) - 1) * Fintype.card V : ℕ) : ℚ) / (2 : ℚ) ^ b := by
        dsimp only [E]
        have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have hnat : 2 * ((2 ^ k - 1) * Fintype.card V) + Fintype.card V =
            (2 ^ (k + 1) - 1) * Fintype.card V := by
          rw [pow_succ']
          have h1 : 2 * (2 ^ k - 1) + 1 = 2 * 2 ^ k - 1 := by omega
          calc 2 * ((2 ^ k - 1) * Fintype.card V) + Fintype.card V
              = (2 * (2 ^ k - 1) + 1) * Fintype.card V := by ring
            _ = (2 * 2 ^ k - 1) * Fintype.card V := by rw [h1]
        rw [← mul_div_assoc, ← add_div]
        congr 1
        exact_mod_cast hnat
      linarith
  intro k
  obtain ⟨hup, hdef⟩ := hbase k
  refine ⟨hup, hdef, fun x S => ?_⟩
  rw [← Finset.sum_sub_distrib]
  have hnn : ∀ y : V, 0 ≤ (coinStochMat step ^ (2 ^ k)) x y -
      (dyadicMatSq step b k x y : ℚ) / 2 ^ b := fun y => sub_nonneg.mpr (hup x y)
  refine ⟨Finset.sum_nonneg fun y _ => hnn y, ?_⟩
  calc ∑ y ∈ S, ((coinStochMat step ^ (2 ^ k)) x y - (dyadicMatSq step b k x y : ℚ) / 2 ^ b)
      ≤ ∑ y : V, ((coinStochMat step ^ (2 ^ k)) x y - (dyadicMatSq step b k x y : ℚ) / 2 ^ b) :=
        Finset.sum_le_univ_sum_of_nonneg hnn
    _ = (∑ y : V, (coinStochMat step ^ (2 ^ k)) x y) -
          ∑ y : V, (dyadicMatSq step b k x y : ℚ) / 2 ^ b := Finset.sum_sub_distrib _ _
    _ = 1 - ∑ y : V, (dyadicMatSq step b k x y : ℚ) / 2 ^ b := by
        rw [coinStochMat_row_sum step (2 ^ k) x]
    _ ≤ (((2 ^ k - 1) * Fintype.card V : ℕ) : ℚ) / 2 ^ b := hdef x

/-- **Case 2 (recursive dyadic fixed-point matrix squaring)**: adapted from the large-tree case of
[KouckyMertzPyneSami2025] (locator not checked; library-specific formulation specialized to bounded
error, not a verbatim numbered theorem of the paper, and no machine-level space bound is formalized
here). For any native `CBPSPACE` decider `M`, letting `N_clean = ptmCleanCard`,
`q₀ = Nat.log2 N_clean + 1`, `D = c a + q₀ + 1`, and `b = 3 * D + 10`:
1. The dyadic fixed-point matrix-squaring approximation of the acceptance probability of `M` on
   `(enc a, 0^(c a))` has rounding deficit in `[0, 1 / 12)`.
2. Thresholding the dyadic integer sum at `2 ^ (b - 1)` (corresponding to `1 / 2`) decides
   `a ∈ A` exactly.

This is the generic bounded-error repeated-squaring simulation on the full `2 ^ (q₀ + c a)`-state
configuration space at `τ = 0^(c a)` (the brute-force bound); it does not use the catalytic
restoration clause of `CatalyticPTMValid`. Euler-tour block compression and deterministic
compilation are left to follow-up work. -/
theorem cbpl_case2_dyadic_iff {α : Type} {k : ℕ} {State : Type} [Fintype State]
    {enc : α ↪ List Bool} {A : Set α} {s c : α → ℕ}
    {M : MultiTapePTM (k + 1) Bool State} (hdec : DecidesCatalyticallyBP M enc A s c)
    (a : α) :
    let w := enc a
    let N_clean := ptmCleanCard k State w.length (s a) (c a)
    let q0 := Nat.log2 N_clean + 1
    let D := c a + q0 + 1
    let b := 3 * D + 10
    let step := ptmFullStep M w (s a) (c a)
    let vInit := (ptmInitClean M w.length (s a) (c a), fun _ : Fin (c a) => false)
    let Acc := Finset.univ.filter fun v : Fin N_clean × (Fin (c a) → Bool) =>
      isPtmAccepting k State w.length (s a) (c a) v.1 = true
    let exactProb : ℚ :=
      (catalyticAcceptCoins M w (List.ofFn fun _ : Fin (c a) => false) (2 ^ D) : ℚ) /
        2 ^ (2 ^ D)
    let approxSum : ℕ := ∑ y ∈ Acc, dyadicMatSq step b D vInit y
    (0 ≤ exactProb - (approxSum : ℚ) / 2 ^ b ∧
      exactProb - (approxSum : ℚ) / 2 ^ b < 1 / 12) ∧
    (a ∈ A ↔ 2 ^ (b - 1) ≤ approxSum) := by
  classical
  dsimp only
  set w := enc a
  set N_clean := ptmCleanCard k State w.length (s a) (c a)
  set q0 := Nat.log2 N_clean + 1
  set D := c a + q0 + 1
  set b := 3 * D + 10
  set step := ptmFullStep M w (s a) (c a)
  let z0 : Fin (c a) → Bool := fun _ => false
  let vInit : Fin N_clean × (Fin (c a) → Bool) := (ptmInitClean M w.length (s a) (c a), z0)
  let Acc := Finset.univ.filter fun v : Fin N_clean × (Fin (c a) → Bool) =>
    isPtmAccepting k State w.length (s a) (c a) v.1 = true
  obtain ⟨T, hval, hmemA, hnotA⟩ := hdec a (List.ofFn z0) (by simp)
  have hM_le : N_clean ≤ 2 ^ q0 := (Nat.lt_log2_self (n := N_clean)).le
  have hcardV : Fintype.card (Fin N_clean × (Fin (c a) → Bool)) ≤ 2 ^ (q0 + c a) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, pow_add]
    exact Nat.mul_le_mul_right _ hM_le
  have hcard_le_2D : Fintype.card (Fin N_clean × (Fin (c a) → Bool)) ≤ 2 ^ D :=
    hcardV.trans (Nat.pow_le_pow_right (by decide) (by omega))
  -- Every coin sequence of length `≥ 2 ^ D` halts (by pigeonhole on the full configuration space).
  have hhalted_D : ∀ cs : List Bool, 2 ^ D ≤ cs.length →
      (M.stepCoins cs (catalyticInitNTM M.toNTM w (List.ofFn z0))).Halted := fun cs hle =>
    halted_of_length_ge_card M z0 hval Finset.univ (fun _ => Finset.mem_univ _) cs
      ((Finset.card_univ (α := Fin N_clean × (Fin (c a) → Bool))).symm ▸ hcard_le_2D |>.trans hle)
  -- Exact probability equals the `Acc`-subset sum of `(coinStochMat step) ^ (2 ^ D)`.
  have hexact_eq :
      (catalyticAcceptCoins M w (List.ofFn z0) (2 ^ D) : ℚ) / 2 ^ (2 ^ D) =
        ∑ y ∈ Acc, (coinStochMat step ^ (2 ^ D)) vInit y := by
    rw [catalyticAcceptCoins_eq_foldl M z0 hval (2 ^ D)]
    exact (coinStochMat_pow_sum_eq_card step
      (fun v => isPtmAccepting k State w.length (s a) (c a) v.1) (2 ^ D) vInit).symm
  -- Apply `dyadicMatSq_bounds` at depth `D` and precision `b = 3 * D + 10`.
  obtain ⟨_, _, hsub⟩ := dyadicMatSq_bounds step (b := b) (by omega) D
  obtain ⟨hdiff_nn, hdiff_le⟩ := hsub vInit Acc
  have hsum_cast : (∑ y ∈ Acc, (dyadicMatSq step b D vInit y : ℚ) / 2 ^ b) =
      ((∑ y ∈ Acc, dyadicMatSq step b D vInit y : ℕ) : ℚ) / 2 ^ b := by
    rw [Nat.cast_sum, Finset.sum_div]
  rw [← hexact_eq, hsum_cast] at hdiff_nn hdiff_le
  have herr_lt :
      (((2 ^ D - 1) * Fintype.card (Fin N_clean × (Fin (c a) → Bool)) : ℕ) : ℚ) / 2 ^ b <
        1 / 12 := by
    set Vcard := Fintype.card (Fin N_clean × (Fin (c a) → Bool))
    have h2b_pos : (0 : ℚ) < (2 : ℚ) ^ b := by positivity
    rw [div_lt_div_iff₀ h2b_pos (by norm_num : (0 : ℚ) < 12)]
    have hnat : ((2 ^ D - 1) * Vcard) * 12 < 2 ^ b := by
      have h1 : (2 ^ D - 1) * Vcard ≤ 2 ^ D * 2 ^ D :=
        Nat.mul_le_mul (Nat.sub_le _ 1) hcard_le_2D
      have h2 : 2 ^ D * 2 ^ D = 2 ^ (2 * D) := by rw [← pow_add, two_mul]
      have h3 : 2 ^ (2 * D + 4) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      have h4 : 2 ^ (2 * D + 4) = 16 * 2 ^ (2 * D) := by rw [pow_add]; ring
      have hpos : 0 < 2 ^ (2 * D) := Nat.two_pow_pos (2 * D)
      omega
    have hq : ((((2 ^ D - 1) * Vcard) * 12 : ℕ) : ℚ) < ((2 ^ b : ℕ) : ℚ) := Nat.cast_lt.mpr hnat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at hq
    linarith
  have hdiff_lt :
      (catalyticAcceptCoins M w (List.ofFn z0) (2 ^ D) : ℚ) / 2 ^ (2 ^ D) -
        ((∑ y ∈ Acc, dyadicMatSq step b D vInit y : ℕ) : ℚ) / 2 ^ b < 1 / 12 :=
    lt_of_le_of_lt hdiff_le herr_lt
  -- Transport `≥ 2/3` and `≤ 1/3` from clock `T` to clock `2 ^ D`.
  have hmul_clock := catalyticAcceptCoins_mul_two_pow M hval.2.1 hhalted_D
  have hT_pos : (0 : ℚ) < 2 ^ T := by positivity
  have h2D_pos : (0 : ℚ) < 2 ^ (2 ^ D) := by positivity
  have hclock_q :
      (catalyticAcceptCoins M w (List.ofFn z0) (2 ^ D) : ℚ) / 2 ^ (2 ^ D) =
        (catalyticAcceptCoins M w (List.ofFn z0) T : ℚ) / 2 ^ T := by
    rw [div_eq_div_iff h2D_pos.ne' hT_pos.ne']
    exact_mod_cast hmul_clock
  have h2b_pos : (0 : ℚ) < (2 : ℚ) ^ b := by positivity
  have hhalf : ((2 ^ (b - 1) : ℕ) : ℚ) / (2 : ℚ) ^ b = 1 / 2 := by
    have hb1 : 1 ≤ b := by omega
    have hpow : (2 : ℚ) ^ b = (2 : ℚ) ^ (b - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hb1, pow_succ]
    rw [Nat.cast_pow, Nat.cast_ofNat, hpow]
    have hpos1 : (0 : ℚ) < (2 : ℚ) ^ (b - 1) := by positivity
    field_simp
  refine ⟨⟨hdiff_nn, hdiff_lt⟩, ?_⟩
  constructor
  · intro ha
    have hge_23 : (2 : ℚ) / 3 ≤
        (catalyticAcceptCoins M w (List.ofFn z0) (2 ^ D) : ℚ) / 2 ^ (2 ^ D) := by
      rw [hclock_q, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hT_pos]
      have hq : 2 * (2 : ℚ) ^ T ≤
          3 * (catalyticAcceptCoins M w (List.ofFn z0) T : ℚ) := by
        exact_mod_cast hmemA ha
      linarith
    have hge_half : (1 : ℚ) / 2 ≤
        ((∑ y ∈ Acc, dyadicMatSq step b D vInit y : ℕ) : ℚ) / 2 ^ b := by linarith
    rw [← hhalf, div_le_div_iff_of_pos_right h2b_pos] at hge_half
    exact_mod_cast hge_half
  · intro hge
    by_contra hna
    have hle_13 : (catalyticAcceptCoins M w (List.ofFn z0) (2 ^ D) : ℚ) / 2 ^ (2 ^ D) ≤
        (1 : ℚ) / 3 := by
      rw [hclock_q, div_le_div_iff₀ hT_pos (by norm_num : (0 : ℚ) < 3)]
      have := hnotA hna
      have : (catalyticAcceptCoins M w (List.ofFn z0) T : ℚ) * 3 ≤ 1 * (2 : ℚ) ^ T := by
        have hq : 3 * (catalyticAcceptCoins M w (List.ofFn z0) T : ℚ) ≤ (2 : ℚ) ^ T := by
          exact_mod_cast this
        linarith
      exact this
    have hge_q : (1 : ℚ) / 2 ≤
        ((∑ y ∈ Acc, dyadicMatSq step b D vInit y : ℕ) : ℚ) / 2 ^ b := by
      rw [← hhalf, div_le_div_iff_of_pos_right h2b_pos]
      exact_mod_cast hge
    linarith

end Cslib.Complexity
