/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CBPL
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.PL

/-!
# Unbounded-error randomized catalytic space (`CPrSPACE`, `CPrL`)

Formalizes unbounded-error randomized catalytic space (`Cslib.Complexity.CatalyticStep.CPrSPACE`,
`Cslib.Complexity.CatalyticStep.CPrL`) directly on native `(k + 1)`-tape fair-coin Turing machines
`Turing.MultiTapePTM (k + 1) Bool State` in `CatalyticSpace.StepModel`'s `CleanInWindow` /
`IsBinaryCatalytic` catalytic-step model (`namespace Cslib.Complexity.CatalyticStep`, matching
`CatalyticStep.CNSPACE`, `CatalyticStep.CBPSPACE`, `CatalyticStep.CNL`, and `CatalyticStep.CBPL`),
following [KouckyMertzPyneSami2025] (arXiv:2504.08444v1, §2, Definitions 1–4):

- On every input `a` and every binary initial catalytic tape `τ` of length `c |enc a|`, every coin
  replay stays inside `CleanInWindow (s |enc a|)` and `IsBinaryCatalytic (c |enc a|)`, every coin
  sequence of length `≥ T` halts (absolute halting on all branches, matching `Cslib.Complexity.PL`
  and `CatalyticStep.CBPL`), every halted branch restores tape `Fin.last k` identically to
  `catalyticTape τ`, and membership is decided by strict majority (`2 ^ T < 2 * accept` vs
  `2 * accept ≤ 2 ^ T`).
- `CPrSPACE` enforces the addressability side condition `∀ n, c n ≤ 2 ^ s n` of
  [KouckyMertzPyneSami2025] (arXiv:2504.08444v1, §2, Definition 1).
- Provides `catalyticAcceptCoins` halting-time scaling invariance (`catalyticAcceptCoins_succ`,
  `catalyticAcceptCoins_mul_two_pow`, `catalyticAcceptCoins_strict_majority_iff`), the reusable
  `ntmToPTM` branch-gathering reduction from `MultiTapeNTM` to `MultiTapePTM`, and the foundational
  inclusions `CBPSPACE ⊆ CPrSPACE`, `CSPACE ⊆ CPrSPACE` (for addressable `(s, c)`),
  `CNSPACE ⊆ CPrSPACE`, `CL ⊆ CPrL`, `CNL ⊆ CPrL`, `CBPL ⊆ CPrL`, and `PL ⊆ CPrL`.

## Main definitions

* `Cslib.Complexity.CatalyticStep.DecidesCatalyticallyPr`: native unbounded-error randomized
  catalytic decidability on `MultiTapePTM` (strict majority `> 1/2` vs `≤ 1/2`).
* `Cslib.Complexity.CatalyticStep.CPrSPACE`, `Cslib.Complexity.CatalyticStep.CPrL`: unbounded-error
  randomized catalytic space classes in `CatalyticStep`.
* `Cslib.Complexity.CatalyticStep.ntmToPTM`: fair-coin branch-gathering simulator turning any
  finite-state `MultiTapeNTM` into a `MultiTapePTM` with exact clean-space and catalyst-restoration
  preservation.

## Main results

* `Cslib.Complexity.CatalyticStep.catalyticAcceptCoins_strict_majority_iff`: strict-majority
  acceptance is independent of the chosen halting time `T`.
* `Cslib.Complexity.CatalyticStep.CBPSPACE_subset_CPrSPACE`,
  `Cslib.Complexity.CatalyticStep.CSPACE_subset_CPrSPACE`,
  `Cslib.Complexity.CatalyticStep.CNSPACE_subset_CPrSPACE`: space-level inclusions into `CPrSPACE`.
* `Cslib.Complexity.CatalyticStep.CL_subset_CPrL`, `Cslib.Complexity.CatalyticStep.CNL_subset_CPrL`,
  `Cslib.Complexity.CatalyticStep.CBPL_subset_CPrL`,
  `Cslib.Complexity.CatalyticStep.PL_subset_CPrL`: logspace inclusions into `CPrL`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §2, Definitions 1–4, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Unbounded-error randomized catalytic space (`CPrSPACE`, `CPrL`) -/

/-- Unbounded-error (`> 1/2` vs `≤ 1/2`, strict majority) randomized catalytic decidability on
native `MultiTapePTM` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–2). -/
@[expose] def DecidesCatalyticallyPr {α : Type} {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    ∃ T : ℕ, CatalyticPTMValid M (enc a) τ (s a) (c a) T ∧
      (a ∈ A → 2 ^ T < 2 * catalyticAcceptCoins M (enc a) τ T) ∧
      (a ∉ A → 2 * catalyticAcceptCoins M (enc a) τ T ≤ 2 ^ T)

/-- Unbounded-error randomized catalytic space `CPrSPACE(s, c)` with the `c ≤ 2^s` addressability
bound ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–3). -/
@[expose] def CPrSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | (∀ n, c n ≤ 2 ^ s n) ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM (k + 1) Bool State),
      DecidesCatalyticallyPr M enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- **`CPrL`**: unbounded-error randomized catalytic logarithmic space,
`CPrSPACE(O(log n), poly(n))` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definition 4).
Every branch halts within a finite bound `T` (absolute halting, matching `Cslib.Complexity.PL`
and `CatalyticStep.CBPL`). -/
@[expose] def CPrL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CPrSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

-- Addressability boundary check: violating `c ≤ 2 ^ s` leaves `CPrSPACE` empty.
private example {α : Type} {enc : α ↪ List Bool} :
    CPrSPACE enc (fun _ => 0) (fun _ => 2) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
    have : 2 ≤ 2 ^ 0 := h.1 0
    omega

/-! ### Halting-time invariance of `catalyticAcceptCoins` -/

/-- Once every coin replay of length `≥ t` from `catalyticInitNTM M.toNTM input τ` halts, appending
one more coin doubles `catalyticAcceptCoins`. -/
theorem catalyticAcceptCoins_succ {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {input τ : List Bool} {t : ℕ}
    (ht : ∀ coins : List Bool, t ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM input τ)).Halted) :
    catalyticAcceptCoins M input τ (t + 1) = 2 * catalyticAcceptCoins M input τ t := by
  classical
  let c0 := catalyticInitNTM M.toNTM input τ
  have hreplay (w : Fin (t + 1) → Bool) :
      M.stepCoins (List.ofFn w) c0 = M.stepCoins (List.ofFn (Fin.init w)) c0 := by
    rw [List.ofFn_succ', List.concat_eq_append, M.stepCoins_append,
      M.stepCoins_of_halted (ht _ (by simp))]
    rfl
  unfold catalyticAcceptCoins
  rw [← Finset.card_map (Fin.snocEquiv fun _ => Bool).symm.toEmbedding]
  have hset : (Finset.univ.filter fun w : Fin (t + 1) → Bool =>
      (M.stepCoins (List.ofFn w) c0).Halted ∧
        (M.stepCoins (List.ofFn w) c0).output = [true]).map
      (Fin.snocEquiv fun _ => Bool).symm.toEmbedding =
      (Finset.univ : Finset Bool) ×ˢ (Finset.univ.filter fun w : Fin t → Bool =>
        (M.stepCoins (List.ofFn w) c0).Halted ∧
          (M.stepCoins (List.ofFn w) c0).output = [true]) := by
    ext ⟨b, w⟩
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product]
    rw [hreplay]
    simp [Fin.snocEquiv, Fin.init_snoc]
  rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_bool]

/-- Scaling `catalyticAcceptCoins` across `m` additional coins after halting time `t`. -/
theorem catalyticAcceptCoins_add {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {input τ : List Bool} {t : ℕ}
    (ht : ∀ coins : List Bool, t ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM input τ)).Halted) (m : ℕ) :
    catalyticAcceptCoins M input τ (t + m) = 2 ^ m * catalyticAcceptCoins M input τ t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, catalyticAcceptCoins_succ M fun coins hlen => ht coins (by omega),
      ih, pow_succ]
    ring

/-- Cross-multiplication invariance of `catalyticAcceptCoins` between any two halting times. -/
theorem catalyticAcceptCoins_mul_two_pow {k : ℕ} {State : Type}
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

/-- Strict-majority acceptance (`> 1/2`) is independent of the chosen halting time `t`. -/
theorem catalyticAcceptCoins_strict_majority_iff {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {input τ : List Bool} {t t' : ℕ}
    (ht : ∀ coins : List Bool, t ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM input τ)).Halted)
    (ht' : ∀ coins : List Bool, t' ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM input τ)).Halted) :
    2 ^ t < 2 * catalyticAcceptCoins M input τ t ↔
      2 ^ t' < 2 * catalyticAcceptCoins M input τ t' := by
  have hmul := catalyticAcceptCoins_mul_two_pow M ht ht'
  calc 2 ^ t < 2 * catalyticAcceptCoins M input τ t
      ↔ 2 ^ t' * 2 ^ t < 2 ^ t' * (2 * catalyticAcceptCoins M input τ t) :=
        (mul_lt_mul_iff_right₀ (Nat.two_pow_pos t')).symm
    _ ↔ 2 ^ t * 2 ^ t' < 2 ^ t * (2 * catalyticAcceptCoins M input τ t') := by
        rw [mul_comm (2 ^ t') (2 ^ t),
          show 2 ^ t' * (2 * catalyticAcceptCoins M input τ t) =
            2 ^ t * (2 * catalyticAcceptCoins M input τ t') by linarith]
    _ ↔ 2 ^ t' < 2 * catalyticAcceptCoins M input τ t' :=
        mul_lt_mul_iff_right₀ (Nat.two_pow_pos t)

/-! ### `CBPSPACE ⊆ CPrSPACE` and `CSPACE ⊆ CPrSPACE` -/

/-- **`CatalyticStep.CBPSPACE ⊆ CPrSPACE`**: bounded-error (`≥ 2/3` vs `≤ 1/3`) acceptance
implies unbounded-error (`> 1/2` vs `≤ 1/2`) acceptance on the exact same machine and bounds. -/
theorem CBPSPACE_subset_CPrSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ} :
    CBPSPACE enc s c ⊆ CPrSPACE enc s c := by
  rintro A ⟨haddr, k, State, hFin, M, hdec⟩
  refine ⟨haddr, k, State, hFin, M, fun a τ hlen => ?_⟩
  obtain ⟨T, hval, hyes, hno⟩ := hdec a τ hlen
  have hpos : 0 < 2 ^ T := Nat.two_pow_pos T
  refine ⟨T, hval, fun ha => ?_, fun ha => ?_⟩
  · have := hyes ha; omega
  · have := hno ha; omega

/-- **`CatalyticStep.CSPACE ⊆ CPrSPACE`** for addressable `(s, c)`. -/
theorem CSPACE_subset_CPrSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (haddr : ∀ n, c n ≤ 2 ^ s n) : CSPACE enc s c ⊆ CPrSPACE enc s c :=
  (CSPACE_subset_CBPSPACE haddr).trans CBPSPACE_subset_CPrSPACE

/-! ### Reusable branch-gathering `MultiTapeNTM → MultiTapePTM` and `CNSPACE ⊆ CPrSPACE` -/

/-- Control state for gathering `m` fair coins per step of a `MultiTapeNTM`. -/
structure NTMGatherState (State : Type) (m : ℕ) : Type where
  /-- Current control state of the simulated `MultiTapeNTM`. -/
  q : State
  /-- Number of coins collected so far for the current macro-step (`0 .. m - 1`). -/
  step : Fin m
  /-- Binary accumulator of the coins collected so far. -/
  acc : Fin (2 ^ m)
  deriving DecidableEq

private def ntmGatherStateEquiv (State : Type) (m : ℕ) :
    NTMGatherState State m ≃ State × Fin m × Fin (2 ^ m) where
  toFun s := (s.q, s.step, s.acc)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteNTMGatherState {State : Type} [Finite State] {m : ℕ} :
    Finite (NTMGatherState State m) :=
  Finite.of_equiv _ (ntmGatherStateEquiv State m).symm

/-- Number of fair coins gathered per transition of a `MultiTapeNTM (k + 1) Bool State` (at least
`1`, and large enough that `2 ^ m` exceeds `Nat.card (Action (k + 1) Bool State)`). -/
@[expose] noncomputable def ntmBranchBits (k : ℕ) (State : Type) : ℕ :=
  max 1 (Nat.clog 2 (Nat.card (Action (k + 1) Bool State) + 1))

theorem ntmBranchBits_pos (k : ℕ) (State : Type) : 0 < ntmBranchBits k State :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private theorem card_action_lt_two_pow_ntmBranchBits (k : ℕ) (State : Type) :
    Nat.card (Action (k + 1) Bool State) < 2 ^ ntmBranchBits k State := by
  have h1 : Nat.card (Action (k + 1) Bool State) + 1 ≤
      2 ^ Nat.clog 2 (Nat.card (Action (k + 1) Bool State) + 1) :=
    Nat.le_pow_clog (by decide) _
  have h2 : 2 ^ Nat.clog 2 (Nat.card (Action (k + 1) Bool State) + 1) ≤
      2 ^ ntmBranchBits k State :=
    Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  omega

/-- Finite list of all valid `ntm` actions at `(q, inp, work)`. -/
private noncomputable def validActions {k : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM (k + 1) Bool State)
    (q : State) (inp : Option Bool) (work : Fin (k + 1) → Option Bool) :
    List (Action (k + 1) Bool State) :=
  open scoped Classical in
  let _ : Fintype (Action (k + 1) Bool State) := Fintype.ofFinite _
  (Finset.univ.filter fun act : Action (k + 1) Bool State => ntm.Tr q inp work act).toList

private def stayNoOp {k : ℕ} {S : Type} (next : Option S) : Action (k + 1) Bool S where
  inputTape := 0
  workTapes _ := (none, 0)
  output := none
  state := next

/-- Fair-coin `MultiTapePTM` simulating every branch of `ntm : MultiTapeNTM (k + 1) Bool State`
by gathering `ntmBranchBits k State` fair coins per step of `ntm`, without moving heads or
modifying tapes during coin gathering. -/
noncomputable def ntmToPTM {k : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM (k + 1) Bool State) :
    MultiTapePTM (k + 1) Bool (NTMGatherState State (ntmBranchBits k State)) where
  initial := ⟨ntm.q₀, ⟨0, ntmBranchBits_pos k State⟩, ⟨0, Nat.two_pow_pos _⟩⟩
  tr s inp work _ bit :=
    let m := ntmBranchBits k State
    let nextAcc := 2 * s.acc.val + bit.toNat
    if hlt : s.step.val + 1 < m then
      .step (stayNoOp (some ⟨s.q, ⟨s.step.val + 1, hlt⟩,
        ⟨nextAcc % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩⟩))
        (fun _ => none) (fun _ => 0)
    else
      let acts := validActions ntm s.q inp work
      let chosen := acts.getD nextAcc (acts.getD 0 (stayNoOp none))
      let act' : Action (k + 1) Bool (NTMGatherState State m) :=
        { inputTape := chosen.inputTape
          workTapes := chosen.workTapes
          output := chosen.output
          state := chosen.state.map fun q' =>
            ⟨q', ⟨0, ntmBranchBits_pos k State⟩, ⟨0, Nat.two_pow_pos m⟩⟩ }
      .step act' (fun _ => none) (fun _ => 0)

/-- Lift a configuration of `ntm` to a fresh block-boundary configuration of `ntmToPTM ntm`. -/
private def liftGatherCfg {k : ℕ} {State : Type} {w : List Bool}
    (c : Cfg (k + 1) Bool State w) :
    Cfg (k + 1) Bool (NTMGatherState State (ntmBranchBits k State)) w where
  state := c.state.map fun q =>
    ⟨q, ⟨0, ntmBranchBits_pos k State⟩, ⟨0, Nat.two_pow_pos _⟩⟩
  inputPos := c.inputPos
  workTapes := c.workTapes
  workTapePos := c.workTapePos
  output := c.output

/-- Fold a list of bits in MSB-first binary order into a natural number. -/
private def bitsToNat : List Bool → ℕ :=
  List.foldl (fun acc b => 2 * acc + b.toNat) 0

private theorem bitsToNat_lt_two_pow : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length := by
  suffices ∀ (bs : List Bool) (a : ℕ),
      bs.foldl (fun acc b => 2 * acc + b.toNat) a < (a + 1) * 2 ^ bs.length by
    intro bs; simpa [bitsToNat] using this bs 0
  intro bs
  induction bs with
  | nil => intro a; simp
  | cons b bs ih =>
    intro a
    simp only [List.foldl_cons, List.length_cons, pow_succ']
    refine (ih (2 * a + b.toNat)).trans_le ?_
    cases b <;> simp [Bool.toNat] <;> ring_nf <;> omega

/-- MSB-first `n`-bit encoding of `j < 2 ^ n`. -/
private def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, j => natToBits n (j / 2) ++ [decide (j % 2 = 1)]

private theorem length_natToBits (n j : ℕ) : (natToBits n j).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [natToBits, ih]

private theorem bitsToNat_natToBits (n j : ℕ) (hj : j < 2 ^ n) :
    bitsToNat (natToBits n j) = j := by
  induction n generalizing j with
  | zero => simp [natToBits, bitsToNat]; omega
  | succ n ih =>
    simp only [natToBits, bitsToNat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show List.foldl (fun acc b => 2 * acc + b.toNat) 0 (natToBits n (j / 2)) = j / 2 from
      ih (j / 2) (by rw [pow_succ'] at hj; omega)]
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private theorem withCoin_toTM_tr {k : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    (b : Bool) (q : State) (inp : Option Bool) (work : Fin k → Option Bool) :
    (M.withCoin b).toTM.tr q inp work =
      MultiTapeMachine.Action.emptyOracleEquiv (M.tr q inp work Empty.elim b) := by
  dsimp only [MultiTapeMachine.toTM, MultiTapePTM.withCoin]
  exact MultiTapeTM.tr_ofTr _ _ _ _ _

private theorem apply_stayNoOp {k : ℕ} {S : Type} {w : List Bool}
    (c : Cfg (k + 1) Bool S w) (next : Option S) :
    (stayNoOp next).apply c = { c with state := next } := by
  refine Cfg.ext rfl (by simp [Action.apply, stayNoOp])
    (funext fun i => by simp [Action.apply, stayNoOp])
    (funext fun i => by simp [Action.apply, stayNoOp])
    (by simp [Action.apply, stayNoOp])

/-- Advancing `r < m` coins from a block boundary preserves all tapes, heads, and output while
accumulating `bitsToNat bs`. -/
private theorem ntmToPTM_stepCoins_gather {k : ℕ} {State : Type} [Finite State] {w : List Bool}
    (ntm : MultiTapeNTM (k + 1) Bool State) {c : Cfg (k + 1) Bool State w} {q : State}
    (hq : c.state = some q) :
    ∀ (bs : List Bool) (hlt : bs.length < ntmBranchBits k State),
      (ntmToPTM ntm).stepCoins bs (liftGatherCfg c) =
        { liftGatherCfg c with
          state := some ⟨q, ⟨bs.length, hlt⟩,
            ⟨bitsToNat bs, (bitsToNat_lt_two_pow bs).trans
              (Nat.pow_lt_pow_right (by decide) hlt)⟩⟩ } := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil =>
    intro hlt
    simp [liftGatherCfg, hq, bitsToNat]
  | append_singleton bs b ih =>
    intro hlt
    simp only [List.length_append, List.length_singleton] at hlt
    rw [MultiTapePTM.stepCoins_append, ih (by omega), MultiTapePTM.stepCoins_cons,
      MultiTapePTM.stepCoins_nil]
    have hstep_eq : ((ntmToPTM ntm).withCoin b).toTM.step
        { liftGatherCfg c with
          state := some ⟨q, ⟨bs.length, by omega⟩,
            ⟨bitsToNat bs, (bitsToNat_lt_two_pow bs).trans
              (Nat.pow_lt_pow_right (by decide) (by omega))⟩⟩ } =
        { liftGatherCfg c with
          state := some ⟨q, ⟨bs.length + 1, hlt⟩,
            ⟨(2 * bitsToNat bs + b.toNat) % 2 ^ ntmBranchBits k State,
              Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩ } := by
      rw [MultiTapeTM.step_of_state rfl, withCoin_toTM_tr]
      dsimp only [ntmToPTM]
      simp only [hlt, ↓reduceDIte, MultiTapeMachine.Action.emptyOracleEquiv_step]
      exact apply_stayNoOp _ _
    rw [hstep_eq]
    have hval : bitsToNat (bs ++ [b]) = 2 * bitsToNat bs + b.toNat := by simp [bitsToNat]
    have hlt2 : 2 * bitsToNat bs + b.toNat < 2 ^ ntmBranchBits k State := by
      rw [← hval]
      exact (bitsToNat_lt_two_pow (bs ++ [b])).trans
        (Nat.pow_lt_pow_right (by decide) (by simp; omega))
    refine congrArg (fun s => { liftGatherCfg c with state := some s }) ?_
    exact congrArg₂ (NTMGatherState.mk q) (Fin.ext (by simp))
      (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hlt2, hval]))

/-- One full `m`-coin block executes the `bitsToNat bs`-th valid action of `ntm` (defaulting to
action `0` if out of range), staying valid whenever `ntm` is non-stuck at `c`. -/
private theorem ntmToPTM_stepCoins_block {k : ℕ} {State : Type} [Finite State] {w : List Bool}
    (ntm : MultiTapeNTM (k + 1) Bool State) (c : Cfg (k + 1) Bool State w)
    (hns : ¬c.Halted → ∃ c', ntm.Step c c') (bs : List Bool)
    (hlen : bs.length = ntmBranchBits k State) :
    ∃ c', ntm.Step c c' ∧
      (ntmToPTM ntm).stepCoins bs (liftGatherCfg c) = liftGatherCfg c' ∧
      (∀ (q : State) (_ : c.state = some q) (act : Action (k + 1) Bool State),
        (validActions ntm q c.inputSymbol c.workTapeSymbols)[bitsToNat bs]? = some act →
        c' = act.apply c) := by
  classical
  cases hq : c.state with
  | none =>
    have hh : (liftGatherCfg c).Halted := by simp [Cfg.Halted, liftGatherCfg, hq]
    refine ⟨c, (ntm.step_of_halt hq).mpr rfl, (ntmToPTM ntm).stepCoins_of_halted hh bs,
      fun _ hq' => by simp at hq'⟩
  | some q =>
    have hpos : 0 < bs.length := hlen.symm ▸ ntmBranchBits_pos k State
    obtain ⟨pref, b, rfl⟩ : ∃ pref b, bs = pref ++ [b] :=
      ⟨bs.dropLast, bs.getLast (List.ne_nil_of_length_pos hpos),
        (List.dropLast_append_getLast _).symm⟩
    simp only [List.length_append, List.length_singleton] at hlen
    rw [MultiTapePTM.stepCoins_append, ntmToPTM_stepCoins_gather ntm hq pref (by omega),
      MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_nil]
    obtain ⟨c1, hstep1⟩ := hns (by simp [Cfg.Halted, hq])
    simp only [MultiTapeNTM.Step, hq] at hstep1
    obtain ⟨act1, htr1, _⟩ := hstep1
    let acts := validActions ntm q c.inputSymbol c.workTapeSymbols
    have hmem1 : act1 ∈ acts := by simp [acts, validActions, htr1]
    have hacts_pos : 0 < acts.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hmem1)
    let j := 2 * bitsToNat pref + b.toNat
    have hj_eq : j = bitsToNat (pref ++ [b]) := by simp [j, bitsToNat]
    let chosen := acts.getD j (acts.getD 0 (stayNoOp none))
    have hchosen_mem : chosen ∈ acts := by
      dsimp only [chosen]
      by_cases hlt : j < acts.length
      · rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt),
          List.getD_eq_getElem _ _ hacts_pos]
        exact List.getElem_mem hacts_pos
    have hchosen_tr : ntm.Tr q c.inputSymbol c.workTapeSymbols chosen := by
      simpa [acts, validActions] using hchosen_mem
    refine ⟨chosen.apply c, ?_, ?_, ?_⟩
    · simp only [MultiTapeNTM.Step, hq]; exact ⟨chosen, hchosen_tr, rfl⟩
    · rw [MultiTapeTM.step_of_state rfl, withCoin_toTM_tr]
      have hnotlt : ¬(pref.length + 1 < ntmBranchBits k State) := by omega
      dsimp only [ntmToPTM]
      simp only [hnotlt, ↓reduceDIte, MultiTapeMachine.Action.emptyOracleEquiv_step]
      rfl
    · intro q' hq' act hget
      obtain rfl : q' = q := Option.some.inj hq'.symm
      have hchosen_eq : chosen = act := by
        rw [← hj_eq] at hget
        simp [chosen, acts, List.getD_eq_getElem?_getD, hget]
      rw [hchosen_eq]

/-- Every coin sequence of `ntmToPTM ntm` tracks a genuine `RunPath` of `ntm` with the exact same
tape contents, head positions, and output (at block length `coins.length / m`). -/
theorem ntmToPTM_stepCoins_tracks_runPath {k : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM (k + 1) Bool State) {w τ : List Bool}
    (hns : ∀ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w τ →
      ¬p.last.Halted → ∃ c', ntm.Step p.last c')
    (coins : List Bool) :
    ∃ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w τ ∧
      p.length = coins.length / ntmBranchBits k State ∧
      ((ntmToPTM ntm).stepCoins coins (catalyticInitNTM (ntmToPTM ntm).toNTM w τ)).workTapes =
        p.last.workTapes ∧
      ((ntmToPTM ntm).stepCoins coins (catalyticInitNTM (ntmToPTM ntm).toNTM w τ)).workTapePos =
        p.last.workTapePos ∧
      ((ntmToPTM ntm).stepCoins coins (catalyticInitNTM (ntmToPTM ntm).toNTM w τ)).output =
        p.last.output ∧
      (((ntmToPTM ntm).stepCoins coins (catalyticInitNTM (ntmToPTM ntm).toNTM w τ)).Halted ↔
        p.last.Halted) := by
  let m := ntmBranchBits k State
  have hm : 0 < m := ntmBranchBits_pos k State
  have hinit : catalyticInitNTM (ntmToPTM ntm).toNTM w τ =
      liftGatherCfg (catalyticInitNTM ntm w τ) := rfl
  rw [hinit]
  have hblocks : ∀ n (bs : List Bool), bs.length = n * m →
      ∃ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w τ ∧ p.length = n ∧
        (ntmToPTM ntm).stepCoins bs (liftGatherCfg (catalyticInitNTM ntm w τ)) =
          liftGatherCfg p.last := by
    intro n
    induction n with
    | zero =>
      intro bs hlen
      obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      exact ⟨RelSeries.singleton _ (catalyticInitNTM ntm w τ), rfl, rfl, rfl⟩
    | succ n ih =>
      intro bs hlen
      have htake_len : (bs.take (n * m)).length = n * m := by
        rw [List.length_take, hlen, Nat.min_eq_left (by nlinarith)]
      have hdrop_len : (bs.drop (n * m)).length = m := by
        rw [List.length_drop, hlen, Nat.succ_mul]; omega
      obtain ⟨p, hhead, hplen, hpre⟩ := ih (bs.take (n * m)) htake_len
      obtain ⟨c', hstep, hblk, _⟩ := ntmToPTM_stepCoins_block ntm p.last
        (hns p hhead) (bs.drop (n * m)) hdrop_len
      refine ⟨p.snoc c' hstep, by simpa using hhead, by simp [hplen], ?_⟩
      rw [← List.take_append_drop (n * m) bs, MultiTapePTM.stepCoins_append, hpre, hblk]
      simp
  let q := coins.length / m
  let r := coins.length % m
  have hqr : q * m + r = coins.length := by
    simpa [Nat.mul_comm] using Nat.div_add_mod coins.length m
  have htake_len : (coins.take (q * m)).length = q * m := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hdrop_len : (coins.drop (q * m)).length = r := by
    rw [List.length_drop]; omega
  obtain ⟨p, hhead, hplen, hpre⟩ := hblocks q (coins.take (q * m)) htake_len
  refine ⟨p, hhead, hplen, ?_⟩
  rw [← List.take_append_drop (q * m) coins, MultiTapePTM.stepCoins_append, hpre]
  cases hst : p.last.state with
  | none =>
    have hh : (liftGatherCfg p.last).Halted := by simp [Cfg.Halted, liftGatherCfg, hst]
    rw [(ntmToPTM ntm).stepCoins_of_halted hh]
    exact ⟨rfl, rfl, rfl, by simp [Cfg.Halted, liftGatherCfg, hst]⟩
  | some qst =>
    have hlt : (coins.drop (q * m)).length < m := hdrop_len ▸ Nat.mod_lt _ hm
    rw [ntmToPTM_stepCoins_gather ntm hst _ hlt]
    exact ⟨rfl, rfl, rfl, by simp [Cfg.Halted, hst]⟩

/-- Any run path of `ntm` is realized by a concrete coin sequence of length `m * p.length` in
`ntmToPTM ntm`, preserving halted status and output. -/
theorem ntmToPTM_exists_coins_of_runPath {k : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM (k + 1) Bool State) {w τ : List Bool}
    (hns : ∀ p : ntm.RunPath w, p.head = catalyticInitNTM ntm w τ →
      ¬p.last.Halted → ∃ c', ntm.Step p.last c')
    (p : ntm.RunPath w) (hhead : p.head = catalyticInitNTM ntm w τ) :
    ∃ coins : List Bool, coins.length = ntmBranchBits k State * p.length ∧
      ((ntmToPTM ntm).stepCoins coins (catalyticInitNTM (ntmToPTM ntm).toNTM w τ)).Halted =
        p.last.Halted ∧
      ((ntmToPTM ntm).stepCoins coins (catalyticInitNTM (ntmToPTM ntm).toNTM w τ)).output =
        p.last.output := by
  classical
  let m := ntmBranchBits k State
  suffices ∃ coins : List Bool, coins.length = m * p.length ∧
      (ntmToPTM ntm).stepCoins coins (liftGatherCfg (catalyticInitNTM ntm w τ)) =
        liftGatherCfg p.last by
    obtain ⟨coins, hlen, heq⟩ := this
    refine ⟨coins, hlen, ?_, ?_⟩
    · have hinit : catalyticInitNTM (ntmToPTM ntm).toNTM w τ =
          liftGatherCfg (catalyticInitNTM ntm w τ) := rfl
      rw [hinit, heq]
      simp [Cfg.Halted, liftGatherCfg]
    · have hinit : catalyticInitNTM (ntmToPTM ntm).toNTM w τ =
          liftGatherCfg (catalyticInitNTM ntm w τ) := rfl
      rw [hinit, heq]; rfl
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    have hc : c = catalyticInitNTM ntm w τ := hhead
    subst hc
    exact ⟨[], by simp, rfl⟩
  | snoc p c' hstep ih =>
    have hhead' : p.head = catalyticInitNTM ntm w τ := by simpa using hhead
    obtain ⟨coins, hlen, hpre⟩ := ih hhead'
    cases hst : p.last.state with
    | none =>
      have hc' : c' = p.last := (ntm.step_of_halt hst).mp hstep
      subst hc'
      have hh : (liftGatherCfg p.last).Halted := by simp [Cfg.Halted, liftGatherCfg, hst]
      refine ⟨coins ++ List.replicate m false, by simp [hlen, Nat.mul_succ], ?_⟩
      rw [MultiTapePTM.stepCoins_append, hpre, (ntmToPTM ntm).stepCoins_of_halted hh,
        RelSeries.last_snoc]
    | some qst =>
      change ntm.Step p.last c' at hstep
      simp only [MultiTapeNTM.Step, hst] at hstep
      obtain ⟨act, htr, rfl⟩ := hstep
      let acts := validActions ntm qst p.last.inputSymbol p.last.workTapeSymbols
      have hmem : act ∈ acts := by simp [acts, validActions, htr]
      obtain ⟨j, hjlt, hget⟩ := List.mem_iff_getElem.mp hmem
      have hcard : acts.length ≤ Nat.card (Action (k + 1) Bool State) := by
        let _ : Fintype (Action (k + 1) Bool State) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        simpa [acts, validActions, Finset.length_toList] using
          Finset.card_filter_le (Finset.univ : Finset (Action (k + 1) Bool State)) _
      have hj2m : j < 2 ^ m :=
        (hjlt.trans_le hcard).trans (card_action_lt_two_pow_ntmBranchBits k State)
      let blk := natToBits m j
      obtain ⟨c2, _, hblk, hspec⟩ :=
        ntmToPTM_stepCoins_block ntm p.last (hns p hhead') blk (length_natToBits m j)
      have hc2 : c2 = act.apply p.last :=
        hspec qst hst act
          (by rw [bitsToNat_natToBits m j hj2m, List.getElem?_eq_getElem hjlt, hget])
      refine ⟨coins ++ blk, by simp [hlen, blk, length_natToBits, Nat.mul_succ], ?_⟩
      rw [MultiTapePTM.stepCoins_append, hpre, hblk, hc2, RelSeries.last_snoc]

/-- Prepend one fair coin to a `MultiTapePTM`: on `false`, immediately halt with output `[true]`
without touching any tape; on `true`, run `M` unchanged. -/
private def biasAcceptPTM {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) : MultiTapePTM (k + 1) Bool (Option State) where
  initial := none
  tr s inp work ans bit :=
    match s with
    | none =>
      if bit then
        .step (stayNoOp (some M.initial)) (fun _ => none) (fun _ => 0)
      else
        .step { stayNoOp none with output := some true } (fun _ => none) (fun _ => 0)
    | some q =>
      match M.tr q inp work ans bit with
      | .step act sym mv =>
        .step { act with state := act.state.map some } sym mv
      | .query op _ => op.elim

private theorem biasAcceptPTM_stepCoins_false {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (w τ rest : List Bool) :
    let c0 := catalyticInitNTM (biasAcceptPTM M).toNTM w τ
    (biasAcceptPTM M).stepCoins (false :: rest) c0 =
      { c0 with state := none, output := [true] } := by
  intro c0
  rw [MultiTapePTM.stepCoins_cons]
  have h1 : ((biasAcceptPTM M).withCoin false).toTM.step c0 =
      { c0 with state := none, output := [true] } := by
    rw [MultiTapeTM.step_of_state (q := (none : Option State)) rfl, withCoin_toTM_tr]
    change (MultiTapeMachine.Action.emptyOracleEquiv
      (.step { stayNoOp none with output := some true } (fun _ => none) (fun _ => 0))).apply c0 = _
    rw [MultiTapeMachine.Action.emptyOracleEquiv_step]
    refine Cfg.ext rfl (by simp [Action.apply, stayNoOp])
      (funext fun i => by simp [Action.apply, stayNoOp])
      (funext fun i => by simp [Action.apply, stayNoOp])
      (by simp [Action.apply, c0, catalyticInitNTM])
  rw [h1, (biasAcceptPTM M).stepCoins_of_halted rfl]

private theorem biasAcceptPTM_stepCoins_true {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (w τ rest : List Bool) :
    (biasAcceptPTM M).stepCoins (true :: rest) (catalyticInitNTM (biasAcceptPTM M).toNTM w τ) =
      (M.stepCoins rest (catalyticInitNTM M.toNTM w τ)).mapState (Option.map some) := by
  rw [MultiTapePTM.stepCoins_cons]
  have h1 : ((biasAcceptPTM M).withCoin true).toTM.step
      (catalyticInitNTM (biasAcceptPTM M).toNTM w τ) =
      (catalyticInitNTM M.toNTM w τ).mapState (Option.map some) := by
    rw [MultiTapeTM.step_of_state (q := (none : Option State)) rfl, withCoin_toTM_tr]
    change (MultiTapeMachine.Action.emptyOracleEquiv
      (.step (stayNoOp (some (some M.initial))) (fun _ => none) (fun _ => 0))).apply _ = _
    rw [MultiTapeMachine.Action.emptyOracleEquiv_step, apply_stayNoOp]
    rfl
  rw [h1]
  suffices ∀ (bs : List Bool) (c : Cfg (k + 1) Bool State w),
      (biasAcceptPTM M).stepCoins bs (c.mapState (Option.map some)) =
        (M.stepCoins bs c).mapState (Option.map some) from this rest _
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro c
    rw [MultiTapePTM.stepCoins_cons, MultiTapePTM.stepCoins_cons, ← ih]
    congr 1
    cases hq : c.state with
    | none =>
      rw [MultiTapeTM.step_of_halt hq, MultiTapeTM.step_of_halt (by simp [Cfg.mapState, hq])]
    | some q =>
      rw [MultiTapeTM.step_of_state hq,
        MultiTapeTM.step_of_state
          (by simp [Cfg.mapState, hq] : (c.mapState _).state = some (some q)),
        withCoin_toTM_tr, withCoin_toTM_tr]
      have hin : (c.mapState (Option.map some)).inputSymbol = c.inputSymbol := rfl
      have hwk : (c.mapState (Option.map some)).workTapeSymbols = c.workTapeSymbols := rfl
      dsimp only [biasAcceptPTM]
      rw [hin, hwk]
      cases htr : M.tr q c.inputSymbol c.workTapeSymbols Empty.elim b with
      | step act sym mv =>
        rw [MultiTapeMachine.Action.emptyOracleEquiv_step,
          MultiTapeMachine.Action.emptyOracleEquiv_step]
        rfl
      | query op _ => exact op.elim

private theorem catalyticAcceptCoins_biasAcceptPTM {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (w τ : List Bool) (T : ℕ) :
    catalyticAcceptCoins (biasAcceptPTM M) w τ (T + 1) =
      2 ^ T + catalyticAcceptCoins M w τ T := by
  classical
  unfold catalyticAcceptCoins
  rw [← Finset.card_map (Fin.consEquiv fun _ => Bool).symm.toEmbedding]
  have hpart : (Finset.univ.filter fun p : Bool × (Fin T → Bool) =>
      ((biasAcceptPTM M).stepCoins (List.ofFn (Fin.cons p.1 p.2))
        (catalyticInitNTM (biasAcceptPTM M).toNTM w τ)).Halted ∧
      ((biasAcceptPTM M).stepCoins (List.ofFn (Fin.cons p.1 p.2))
        (catalyticInitNTM (biasAcceptPTM M).toNTM w τ)).output = [true]).card =
      2 ^ T + (Finset.univ.filter fun u : Fin T → Bool =>
        (M.stepCoins (List.ofFn u) (catalyticInitNTM M.toNTM w τ)).Halted ∧
        (M.stepCoins (List.ofFn u) (catalyticInitNTM M.toNTM w τ)).output = [true]).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : ∑ u : Fin T → Bool,
        (if ((biasAcceptPTM M).stepCoins (List.ofFn (Fin.cons false u))
            (catalyticInitNTM (biasAcceptPTM M).toNTM w τ)).Halted ∧
          ((biasAcceptPTM M).stepCoins (List.ofFn (Fin.cons false u))
            (catalyticInitNTM (biasAcceptPTM M).toNTM w τ)).output = [true] then 1 else 0) =
        2 ^ T := by
      simp [List.ofFn_succ, biasAcceptPTM_stepCoins_false, Cfg.Halted]
    have htrue : ∑ u : Fin T → Bool,
        (if ((biasAcceptPTM M).stepCoins (List.ofFn (Fin.cons true u))
            (catalyticInitNTM (biasAcceptPTM M).toNTM w τ)).Halted ∧
          ((biasAcceptPTM M).stepCoins (List.ofFn (Fin.cons true u))
            (catalyticInitNTM (biasAcceptPTM M).toNTM w τ)).output = [true] then 1 else 0) =
        (Finset.univ.filter fun u : Fin T → Bool =>
          (M.stepCoins (List.ofFn u) (catalyticInitNTM M.toNTM w τ)).Halted ∧
          (M.stepCoins (List.ofFn u) (catalyticInitNTM M.toNTM w τ)).output = [true]).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [List.ofFn_succ, biasAcceptPTM_stepCoins_true, Cfg.Halted, Cfg.mapState]
    rw [hfalse, htrue, Nat.add_comm]
  convert hpart using 2
  ext ⟨b, u⟩
  simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem isBinaryCatalytic_catalyticTape {τ : List Bool} {c : ℕ} (h : τ.length = c) :
    IsBinaryCatalytic c (catalyticTape τ) 0 := by
  refine ⟨by omega, by omega, fun z => ?_⟩
  by_cases hz : 0 ≤ z ∧ z < c
  · simp only [hz, and_self, ↓reduceIte, catalyticTape]
    simp [List.getElem?_eq_getElem (show z.toNat < τ.length by omega)]
  · simp only [hz, ↓reduceIte, catalyticTape]
    split_ifs with h0
    · exact List.getElem?_eq_none (by omega)
    · rfl

private theorem valid_biasAcceptPTM {k : ℕ} {State : Type}
    {M : MultiTapePTM (k + 1) Bool State} {w τ : List Bool} {s c T : ℕ}
    (hlen : τ.length = c) (hval : CatalyticPTMValid M w τ s c T) :
    CatalyticPTMValid (biasAcceptPTM M) w τ s c (T + 1) := by
  have hinitBin := isBinaryCatalytic_catalyticTape hlen
  refine ⟨fun coins => ?_, fun coins hge => ?_, fun coins hh => ?_⟩
  · rcases coins with _ | ⟨_ | _, rest⟩
    · exact ⟨fun _ => by simp [catalyticInitNTM], by simpa [catalyticInitNTM] using hinitBin⟩
    · rw [biasAcceptPTM_stepCoins_false]
      exact ⟨fun _ => by simp [catalyticInitNTM], by simpa [catalyticInitNTM] using hinitBin⟩
    · rw [biasAcceptPTM_stepCoins_true]; exact hval.1 rest
  · rcases coins with _ | ⟨_ | _, rest⟩
    · simp at hge
    · rw [biasAcceptPTM_stepCoins_false]
    · rw [biasAcceptPTM_stepCoins_true]
      simpa [Cfg.Halted, Cfg.mapState] using hval.2.1 rest (by simp at hge; omega)
  · rcases coins with _ | ⟨_ | _, rest⟩
    · simp [Cfg.Halted, catalyticInitNTM] at hh
    · rw [biasAcceptPTM_stepCoins_false]; simp [catalyticInitNTM]
    · rw [biasAcceptPTM_stepCoins_true] at hh ⊢
      exact hval.2.2 rest (by simpa [Cfg.Halted, Cfg.mapState] using hh)

/-- **`CatalyticStep.CNSPACE ⊆ CPrSPACE`**: every nondeterministic catalytic decider is
simulated by an unbounded-error randomized catalytic decider with the exact same clean space `s`
and catalyst length `c` (flip one coin: accept immediately on `false`, or simulate `ntm` via
`ntmToPTM` on `true`). -/
theorem CNSPACE_subset_CPrSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ} :
    CNSPACE enc s c ⊆ CPrSPACE enc s c := by
  classical
  rintro A ⟨haddr, k, State, hFin, ntm, hdec⟩
  let m := ntmBranchBits k State
  let M := ntmToPTM ntm
  refine ⟨haddr, k, Option (NTMGatherState State m), inferInstance, biasAcceptPTM M,
    fun a τ hlen => ?_⟩
  obtain ⟨hwin, hns, ⟨T, htime⟩, hrest, hacc⟩ := hdec a τ hlen
  have hvalidM : CatalyticPTMValid M (enc a) τ (s (enc a).length) (c (enc a).length) (m * T) := by
    refine ⟨fun coins => ?_, fun coins hge => ?_, fun coins hh => ?_⟩
    · obtain ⟨p, hp0, _, hwt, hwp, _, _⟩ := ntmToPTM_stepCoins_tracks_runPath ntm hns coins
      have hlast := hwin p hp0 p.last (RelSeries.last_mem p)
      exact ⟨fun i => by rw [hwp]; exact hlast.1 i, by rw [hwt, hwp]; exact hlast.2⟩
    · obtain ⟨p, hp0, hplen, _, _, _, hhalt⟩ := ntmToPTM_stepCoins_tracks_runPath ntm hns coins
      have hTle : T ≤ p.length := by
        rw [hplen]
        exact (Nat.le_div_iff_mul_le (ntmBranchBits_pos k State)).mpr
          (by simpa [Nat.mul_comm] using hge)
      exact hhalt.mpr (htime p hp0 hTle)
    · obtain ⟨p, hp0, _, hwt, _, _, hhalt⟩ := ntmToPTM_stepCoins_tracks_runPath ntm hns coins
      rw [hwt]; exact hrest p hp0 (hhalt.mp hh)
  refine ⟨m * T + 1, valid_biasAcceptPTM hlen hvalidM, fun ha => ?_, fun ha => ?_⟩
  · rw [catalyticAcceptCoins_biasAcceptPTM]
    obtain ⟨p, hp0, hpH, hpOut⟩ := hacc.mp ha
    have hshort : ∃ p' : ntm.RunPath (enc a), p'.head = catalyticInitNTM ntm (enc a) τ ∧
        p'.length ≤ T ∧ p'.last.Halted ∧ p'.last.output = [true] := by
      by_cases hle : p.length ≤ T
      · exact ⟨p, hp0, hle, hpH, hpOut⟩
      · let i : Fin (p.length + 1) := ⟨T, by omega⟩
        have hiH : (p i).Halted :=
          htime (p.take i) ((RelSeries.head_take ..).trans hp0)
            (show T ≤ (p.take i).length by simp [i])
        have hlast_eq : p.last = p i := MultiTapeNTM.RunPath.last_eq_of_halted p i hiH
        exact ⟨p.take i, (RelSeries.head_take ..).trans hp0, by simp [i],
          by simpa [RelSeries.last_take] using hiH,
          by simpa [RelSeries.last_take, ← hlast_eq] using hpOut⟩
    obtain ⟨p', hp'0, hp'len, hp'H, hp'Out⟩ := hshort
    obtain ⟨cs, hcsLen, hcsH, hcsOut⟩ := ntmToPTM_exists_coins_of_runPath ntm hns p' hp'0
    let pad := cs ++ List.replicate (m * T - m * p'.length) false
    have hpadLen : pad.length = m * T := by
      have : m * p'.length ≤ m * T := Nat.mul_le_mul_left m hp'len
      have hcsLen' : cs.length = m * p'.length := hcsLen
      simp [pad, hcsLen']; omega
    let w0 : Fin (m * T) → Bool := fun i => pad[i.val]'(by omega)
    have hofFn : List.ofFn w0 = pad :=
      List.ext_getElem (by simp [hpadLen]) fun i hi _ => by simp [w0]
    have hpos : 0 < catalyticAcceptCoins M (enc a) τ (m * T) := by
      refine Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hofFn, show pad = cs ++ List.replicate (m * T - m * p'.length) false from rfl,
        MultiTapePTM.stepCoins_append, M.stepCoins_of_halted (hcsH ▸ hp'H)]
      exact ⟨hcsH ▸ hp'H, hcsOut ▸ hp'Out⟩
    rw [pow_succ]; omega
  · rw [catalyticAcceptCoins_biasAcceptPTM]
    have hzero : catalyticAcceptCoins M (enc a) τ (m * T) = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u _ ⟨hH, hOut⟩ => ?_)
      obtain ⟨p, hp0, _, _, _, hpOut, hpH⟩ :=
        ntmToPTM_stepCoins_tracks_runPath ntm hns (List.ofFn u)
      exact ha (hacc.mpr ⟨p, hp0, hpH.mp hH, hOut ▸ hpOut.symm⟩)
    rw [hzero, pow_succ]; omega

/-! ### Logspace inclusions into `CPrL` -/

/-- **`CatalyticStep.CBPL ⊆ CPrL`**. -/
theorem CBPL_subset_CPrL {α : Type} {enc : α ↪ List Bool} : CBPL enc ⊆ CPrL enc :=
  fun _ ⟨d, p, h⟩ => ⟨d, p, CBPSPACE_subset_CPrSPACE h⟩

/-- **`CatalyticStep.CNL ⊆ CPrL`**. -/
theorem CNL_subset_CPrL {α : Type} {enc : α ↪ List Bool} : CNL enc ⊆ CPrL enc :=
  fun _ ⟨d, p, h⟩ => ⟨d, p, CNSPACE_subset_CPrSPACE h⟩

/-- **`CatalyticStep.CL ⊆ CPrL`**. -/
theorem CL_subset_CPrL {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ CPrL enc :=
  CL_subset_CBPL.trans CBPL_subset_CPrL

/-- **`PL ⊆ CatalyticStep.CPrL`**. -/
theorem PL_subset_CPrL {α : Type} {enc : α ↪ List Bool} : PL enc ⊆ CPrL enc :=
  PL_subset_CL.trans CL_subset_CPrL

end Cslib.Complexity.CatalyticStep
