/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Facts
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateList
public import CslibFrontier.Computability.StreamArithmetic.NumProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.StreamArithmetic.PrefixProc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exposure tests for correction, auxiliary and detector score ports

A correction precursor has auxiliary score one. The auxiliary class gives all positive
auxiliary scores a port of their own, independently of the incoming cap. The
detector score test covers the score function's smaller support threshold.
All tests read finite approximations of the first signal and default-padded rank
from the same row. An exposed port has a unique ordinal, and the rank excludes
omitted defaults.

## Main definitions

* `RowAccessClass.Admits`: the two strict tests on approximate values.
* `RowAccessClass.position`: the retained positions filtered by an exposure test.
* `RowAccessClass.exposureProc`: the restoring procedure for the finite signed prefixes.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Lemma 5.5 and equation (5.17) (23 September 2026, revision `7ef5c0cc`, not peer reviewed).
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Matrix.FourthRootHierarchyParams Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Finite-margin exposure tests for the three uses of a retained row.
The correction and auxiliary tests implement the precursor and pre-incoming
classes of [OpenAI2026LogSpace, Section 5.5, Lemma 5.5]. The detector score test
uses margins for the concrete score cutoff and row gate. -/
inductive RowAccessClass
  | correction
  | auxiliary
  | score

namespace RowAccessClass

/-- The strict lower threshold for the approximated first signal. -/
@[expose] noncomputable def entryThreshold : RowAccessClass → ℝ → ℝ
  | .correction, θ => 3 * θ / 8
  | .auxiliary, θ => θ / 10
  | .score, θ => θ / 500

/-- The strict upper threshold for the approximated padded rank. -/
@[expose] noncomputable def rankThreshold : RowAccessClass → ℝ → ℝ
  | .correction, θ => θ / 200
  | .auxiliary, θ => θ / 40
  | .score, θ => θ / 1000

/-- The finite-margin test on the approximated first signal and padded rank.
Membership in the source and terminal masks is checked separately. -/
@[expose] def Admits (c : RowAccessClass) (θ entry rank : ℝ) : Prop :=
  c.entryThreshold θ < entry ∧ rank < c.rankThreshold θ

variable {θ v r v' r' : ℝ}

/-- An exposed entry exceeds the true rank, even with both approximations perturbed. -/
theorem rank_lt_entry {c : RowAccessClass} (hθ : 0 < θ)
    (hv : |v - v'| ≤ θ / 10000) (hr : |r - r'| ≤ θ / 10000)
    (h : c.Admits θ v' r') : r < v := by
  have hv := (abs_le.mp hv).1
  have hr := (abs_le.mp hr).2
  obtain ⟨he, hq⟩ := h
  cases c <;> simp only [entryThreshold, rankThreshold] at he hq <;> linarith

/-- Every nonzero narrow row output passes the correction test. -/
theorem correction_of_taskFn_ne_zero {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} (p : EstimatorParams) {τ : RowTask P HP} (hτ : τ.detectors.isSome = true)
    {w : ℝ} (h : taskFn p τ v w r ≠ 0)
    (hv : |v - v'| ≤ HP.θ / 10000) (hr : |r - r'| ≤ HP.θ / 10000) :
    correction.Admits HP.θ v' r' := by
  obtain ⟨he, hq⟩ := narrow_taskFn_support p hτ h
  simp only [Admits, entryThreshold, rankThreshold]
  exact ⟨by linarith [(abs_le.mp hv).2, HP.θ_pos], by linarith [(abs_le.mp hr).1, HP.θ_pos]⟩

/-- Every correction precursor port has auxiliary score one. -/
theorem auxiliary_one_of_correction (hθ : 0 < θ)
    (hv : |v - v'| ≤ θ / 10000) (hr : |r - r'| ≤ θ / 10000)
    (h : correction.Admits θ v' r') : polynomialAuxCutoff4 θ v r = 1 := by
  obtain ⟨he, hq⟩ := h
  simp only [entryThreshold, rankThreshold] at he hq
  exact polynomialAuxCutoff4_eq_one hθ
    (by linarith [(abs_le.mp hv).1]) (by linarith [(abs_le.mp hr).2])

/-- Every nonzero auxiliary score passes the auxiliary test. -/
theorem auxiliary_of_ne_zero (hθ : 0 < θ)
    (hv : |v - v'| ≤ θ / 10000) (hr : |r - r'| ≤ θ / 10000)
    (h : polynomialAuxCutoff4 θ v r ≠ 0) : auxiliary.Admits θ v' r' := by
  have he := lt_of_not_ge fun hle => h (polynomialAuxCutoff4_eq_zero_of_entry_le hθ hle)
  have hq := lt_of_not_ge fun hle => h (polynomialAuxCutoff4_eq_zero_of_rank_ge hθ hle)
  simp only [Admits, entryThreshold, rankThreshold]
  exact ⟨by linarith [(abs_le.mp hv).2], by linarith [(abs_le.mp hr).1]⟩

/-- A nonzero concrete detector score passes the score exposure test at the
same prefix error used for the other exposure tests. -/
theorem score_of_ne_zero
    (hv : |v - v'| ≤ concreteParams.θ / 10000)
    (hr : |r - r'| ≤ concreteParams.θ / 10000)
    (h : concreteParams.ϕ v * concreteParams.ρ r ≠ 0) :
    score.Admits concreteParams.θ v' r' := by
  obtain ⟨entry, rank⟩ := mul_ne_zero_iff.mp h
  have he : concreteParams.δ₀ < v :=
    lt_of_not_ge fun hle => entry (concreteParams.ϕ_zero _ hle)
  have hq : r < concreteParams.η₂ :=
    lt_of_not_ge fun hle => rank (concreteParams.ρ_zero _ hle)
  have cutoff : concreteParams.δ₀ = concreteParams.θ / 400 := by
    rw [concreteParams, concrete_δ₀, concrete_θ]
  have gate : concreteParams.η₂ = concreteParams.δ₀ / 500 := by
    rw [concreteParams, concrete_η₂, concrete_δ₀]
  rw [gate, cutoff] at hq
  rw [cutoff] at he
  simp only [Admits, entryThreshold, rankThreshold]
  exact ⟨by linarith [(abs_le.mp hv).2, concreteParams.θ_pos],
    by linarith [(abs_le.mp hr).1, concreteParams.θ_pos]⟩

/-- The analytical witness is one on the auxiliary class. -/
theorem witness_one_of_auxiliary (hθ : 0 < θ)
    (hv : |v - v'| ≤ θ / 10000) (hr : |r - r'| ≤ θ / 10000)
    (h : auxiliary.Admits θ v' r') : polynomialWitnessCutoff4 θ v r = 1 := by
  obtain ⟨he, hq⟩ := h
  simp only [entryThreshold, rankThreshold] at he hq
  exact polynomialWitnessCutoff4_eq_one hθ
    (by linarith [(abs_le.mp hv).1]) (by linarith [(abs_le.mp hr).2])

open Classical in
/-- The exposure test selects fewer than `K` distinct terminals from the rank's mask. -/
theorem card_lt {ι : Type} (c : RowAccessClass) (hθ : 0 < θ) (s : Finset ι)
    {K : ℕ} (hK : 0 < K) (z : ℝ) (row : ι → Fin 2 → ℝ)
    (entry : ι → ℝ) (rank : ℝ) (he : ∀ y ∈ s, |row y 0 - entry y| ≤ θ / 10000)
    (hr : |firstRank s K z row - rank| ≤ θ / 10000) :
    (s.filter fun y => c.Admits θ (entry y) rank).card < K := by
  let r := firstRank s K z row
  have hsub : (s.filter fun y => c.Admits θ (entry y) rank) ⊆
      (s.filter fun y => r < row y 0) := by
    intro y hy
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hm, rank_lt_entry hθ (he y hm) hr ha⟩
  refine (Finset.card_le_card hsub).trans_lt (lt_of_not_ge fun h => ?_)
  have hrank := (Finset.lt_kthLargest_iff hK firstRank_nonneg).mpr h
  exact (not_lt_of_ge kthLargest_le_firstRank) hrank

open Classical in
/-- Keep a retained position only when its endpoint passes the indicated exposure test.
The first signal and padded rank are supplied as finite approximations. -/
noncomputable def position {ι : Type} (c : RowAccessClass) (θ : ℝ)
    (entry : ι → ℝ) (rank : ℝ) (pos : ℕ → Option ι) (i : ℕ) : Option ι :=
  (pos i).filter fun y => decide (c.Admits θ (entry y) rank)

theorem position_eq_some_iff {ι : Type} {c : RowAccessClass} {θ rank : ℝ} {entry : ι → ℝ}
    {pos : ℕ → Option ι} {i : ℕ} {y : ι} :
    c.position θ entry rank pos i = some y ↔ pos i = some y ∧ c.Admits θ (entry y) rank := by
  classical
  simp [position, Option.filter_eq_some_iff]

/-- An exposed entry has precisely one retained ordinal. A hole cannot provide this
ordinal, and an omitted entry at the default cannot strictly exceed the padded rank. -/
theorem existsUnique_position {ι : Type} {c : RowAccessClass} (hθ : 0 < θ)
    {s : Finset ι} {K count : ℕ} {z : ℝ} {row : ι → Fin 2 → ℝ} {pos : ℕ → Option ι}
    (hlist : PosList s z row count pos) (entry : ι → ℝ) (rank : ℝ) (y : ι)
    (he : |row y 0 - entry y| ≤ θ / 10000) (hr : |firstRank s K z row - rank| ≤ θ / 10000) :
    (∃! i : Fin count, c.position θ entry rank pos i.val = some y) ↔
      c.Admits θ (entry y) rank := by
  classical
  constructor
  · intro ⟨i, hi, _⟩
    exact (position_eq_some_iff.mp hi).2
  intro h
  have hgt := rank_lt_entry hθ he hr h
  obtain ⟨i, hi, huniq⟩ := hlist.existsUnique_of_ne_default (y := y) fun hdefault => by
    rw [hdefault] at hgt
    exact (not_lt_of_ge (default_le_firstRank (s := s) (K := K) (z := z) (w := row))) hgt
  exact ⟨i, position_eq_some_iff.mpr ⟨hi, h⟩, fun j hj => huniq j (position_eq_some_iff.mp hj).1⟩

private theorem somePlace_space :
    ComputableInSpace (some : ℕ → Option ℕ) encNat (encOption encNat) fun j => (encNat j).length :=
  budget_optionSome (budget_id (.refl _))

private def slot (rank : Bool) : Option ℕ → Option (Bool × ℕ) :=
  Option.map fun j => (rank, j)

private theorem slot_inSpace (rank : Bool) :
    ComputableInSpace (slot rank) (encOption encNat) encNumReq
      fun q => (encOption encNat q).length := by
  refine (optionElim (encE := encNumReq) none (budget_optionSome
    (budget_prod (budget_const (encB := encBool) rank) (budget_id (.refl _))))).of_enc_eq ?_
  intro q
  cases q <;> rfl

private noncomputable def operandProc {α : Type} (enc : α ↪ List Bool) (rank : Bool) (t : ℕ) :
    Proc enc encNumReq encDig encNat :=
  ((prefixProc encDig somePlace_space).mapAsk (fun q => slot rank q.2)
    (budget_comp_linear (slot_inSpace rank) (snd encNat (encOption encNat)))).comap
      (fun _ => t) (budget_const t)

private theorem run_operandProc {α S : Type} {enc : α ↪ List Bool} (rank : Bool) (t : ℕ)
    (a : α) (read : Bool → ℕ → Dig) (o : Option (Bool × ℕ) → S → Dig × S) (s : S)
    (hr : ∀ i ≤ t, o (some (rank, i)) s = (read rank i, s)) (hn : (o none s).2 = s) :
    ((operandProc enc rank t).script a).run o s = (shiftPrefix (read rank) (t + 1), s) := by
  change (((prefixProc encDig somePlace_space).script t).mapAsk (slot rank)).run o s = _
  rw [Proc.run_mapAsk (slot rank) _ (oracle := fun q z => o (slot rank q) z) (fun _ _ => rfl)]
  exact run_prefixProc encDig somePlace_space t hr hn

private noncomputable def rankProc (t rankCeil : ℕ) : Proc encUnit encNumReq encDig encBool :=
  (operandProc encUnit true t).map (fun q => decide (q.2 < rankCeil))
    (budget_natLt (snd encUnit encNat) (budget_const rankCeil))

private noncomputable def entryProc (t entryFloor : ℕ) :
    Proc (encPair encUnit encBool) encNumReq encDig encBool :=
  (operandProc (encPair encUnit encBool) false t).map
    (fun q => q.1.2 && decide (entryFloor < q.2))
    (budget_boolAnd (fst (encPair encUnit encBool) encNat).snd'
      (budget_natLt (budget_const entryFloor) (snd (encPair encUnit encBool) encNat)))

/-- Compare the two signed prefixes to the exposure cutoffs. The rank is read first
and only its comparison bit is kept while the entry digits are read. The request tag
`true` denotes the padded rank and `false` the first signal. -/
private noncomputable def proc (t entryFloor rankCeil : ℕ) :
    Proc encUnit encNumReq encDig encBool :=
  (rankProc t rankCeil).seq (entryProc t entryFloor) none

/-- The exposure procedure compares the shifted prefixes and restores the caller's state. -/
private theorem run_proc {S : Type} (t entryFloor rankCeil : ℕ)
    (read : Bool → ℕ → Dig)
    (o : Option (Bool × ℕ) → S → Dig × S) (s : S)
    (hr : ∀ k j, j ≤ t → o (some (k, j)) s = (read k j, s)) (hn : (o none s).2 = s) :
    ((proc t entryFloor rankCeil).script ()).run o s =
      (decide (shiftPrefix (read true) (t + 1) < rankCeil) &&
        decide (entryFloor < shiftPrefix (read false) (t + 1)), s) := by
  let valid := decide (shiftPrefix (read true) (t + 1) < rankCeil)
  have hrank : ((rankProc t rankCeil).script ()).run o s = (valid, s) := by
    rw [rankProc, Proc.script_map, Script.run_bind, run_operandProc true t () read o s (hr true) hn]
    rfl
  rw [proc, Proc.script_seq, Proc.run_seqScript _ _ hrank hn, entryProc, Proc.script_map,
    Script.run_bind, run_operandProc false t ((), valid) read o s (hr false) hn]
  rfl

private theorem operandProc_saves {α : Type} {enc : α ↪ List Bool} (rank : Bool) (t : ℕ)
    {a : α} {z : (operandProc enc rank t).Z} {q : Option (Bool × ℕ)}
    (h : (operandProc enc rank t).Saves a z q) :
    (q = none ∨ ∃ j ≤ t, q = some (rank, j)) ∧
      ((operandProc enc rank t).enc z).length ≤ 6 * t + 40 := by
  obtain ⟨q', hs, rfl⟩ := h
  obtain ⟨i, hi, hq, hz⟩ := prefixProc_saves encDig somePlace_space hs
  change i ≤ t at hi
  change ((operandProc enc rank t).enc z).length ≤ 6 * i + 40 at hz
  refine ⟨?_, hz.trans (by omega)⟩
  rcases hq with rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨i, hi, rfl⟩

private theorem proc_saves {t entryFloor rankCeil : ℕ}
    {z : (proc t entryFloor rankCeil).Z} {q : Option (Bool × ℕ)}
    (h : (proc t entryFloor rankCeil).Saves () z q) :
    (q = none ∨ ∃ k j, j ≤ t ∧ q = some (k, j)) ∧
      ((proc t entryFloor rankCeil).enc z).length ≤ 6 * t + 45 := by
  rcases Proc.saves_seq h with ⟨z', hz', hlen⟩ | ⟨r, _, hrest⟩
  · obtain ⟨hplace, hf⟩ := operandProc_saves (enc := encUnit) true t (a := ()) (z := z') hz'
    change ((proc t entryFloor rankCeil).enc z).length =
      ((operandProc encUnit true t).enc z').length + 1 at hlen
    exact ⟨hplace.imp_right (fun ⟨j, hj, hq⟩ => ⟨true, j, hj, hq⟩), by omega⟩
  · have hb : (encBool r).length = 1 := by cases r <;> rfl
    rcases hrest with ⟨rfl, hlen⟩ | ⟨z', hz', hlen⟩
    · change ((proc t entryFloor rankCeil).enc z).length = 2 * (encBool r).length + 2 at hlen
      exact ⟨.inl rfl, by omega⟩
    · obtain ⟨hplace, hf⟩ := operandProc_saves (enc := encPair encUnit encBool) false t
        (a := ((), r)) (z := z') hz'
      change ((proc t entryFloor rankCeil).enc z).length = 2 * (encBool r).length +
        ((operandProc (encPair encUnit encBool) false t).enc z').length + 3 at hlen
      exact ⟨hplace.imp_right (fun ⟨j, hj, hq⟩ => ⟨false, j, hj, hq⟩), by omega⟩

private noncomputable def shiftedThreshold (b t : ℕ) (v : ℝ) : ℝ :=
  6 * (2 ^ (t + 1) - 1) + v / (2 ^ (b + 3) / 2 ^ t)

private theorem prefix_from_shift (b t : ℕ) (read : ℕ → Dig) :
    (2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (read j).val) t =
      ((shiftPrefix read (t + 1) : ℝ) - 6 * (2 ^ (t + 1) - 1)) * (2 ^ (b + 3) / 2 ^ t) := by
  have he : (shiftPrefix read (t + 1) : ℝ) =
      (intPrefix (fun j => (read j).val) t : ℝ) + 6 * (2 ^ (t + 1) - 1) := by
    exact_mod_cast shiftPrefix_cast read t
  rw [streamPrefix_eq_intPrefix_div, he, add_sub_cancel_right]
  ring

/-- Compile the finite-margin test using the floor of the shifted lower threshold
and the ceiling of the shifted upper threshold. Both are fixed natural constants. -/
noncomputable def exposureProc (c : RowAccessClass) (θ : ℝ) (b t : ℕ) :
    Proc encUnit encNumReq encDig encBool :=
  proc t ⌊shiftedThreshold b t (c.entryThreshold θ)⌋₊
    ⌈shiftedThreshold b t (c.rankThreshold θ)⌉₊

/-- Every suspended exposure check stays within the fixed prefix length, including
the saved comparison bit and the framed digit request. -/
theorem exposureProc_saves {c : RowAccessClass} {θ : ℝ} {b t : ℕ}
    {z : (c.exposureProc θ b t).Z} {q : Option (Bool × ℕ)}
    (h : (c.exposureProc θ b t).Saves () z q) :
    (q = none ∨ ∃ k j, j ≤ t ∧ q = some (k, j)) ∧
      ((c.exposureProc θ b t).enc z).length + (encNumReq q).length ≤ 7 * t + 50 := by
  obtain ⟨hq, hz⟩ := proc_saves h
  change ((c.exposureProc θ b t).enc z).length ≤ 6 * t + 45 at hz
  refine ⟨hq, ?_⟩
  have hr : (encNumReq q).length ≤ t + 5 := by
    rcases hq with rfl | ⟨k, j, hj, rfl⟩
    · simp [encNumReq, encOption_none]
    · rw [encNumReq, encOption_some, List.length_cons, length_encPair]
      dsimp only
      have hk : (encBool k).length = 1 := by cases k <;> rfl
      have hj' := length_encNat_le_self j
      omega
  omega

open Classical in
/-- The exposure procedure uses exactly the strict tests on the common finite prefixes,
including on threshold ties. It restores the caller after both operand reads. -/
theorem run_exposureProc {S : Type} (c : RowAccessClass) {θ : ℝ} (hθ : 0 ≤ θ) (b t : ℕ)
    (read : Bool → ℕ → Dig) (o : Option (Bool × ℕ) → S → Dig × S) (s : S)
    (hr : ∀ k j, j ≤ t → o (some (k, j)) s = (read k j, s)) (hn : (o none s).2 = s) :
    ((c.exposureProc θ b t).script ()).run o s =
      (decide (c.Admits θ
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (read false j).val) t)
        ((2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (read true j).val) t)), s) := by
  have hcoef : (0 : ℝ) < 2 ^ (b + 3) / 2 ^ t := by positivity
  have hthreshold : 0 ≤ shiftedThreshold b t (c.entryThreshold θ) := by
    unfold shiftedThreshold
    have hn : (1 : ℝ) ≤ 2 ^ (t + 1) := one_le_pow₀ (by norm_num)
    have he : 0 ≤ c.entryThreshold θ := by cases c <;> unfold entryThreshold <;> positivity
    positivity
  rw [exposureProc, run_proc t _ _ read o s hr hn]
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [Nat.lt_ceil, Nat.floor_lt hthreshold]
  unfold Admits shiftedThreshold
  rw [prefix_from_shift b t (read false), prefix_from_shift b t (read true)]
  rw [← div_lt_iff₀ hcoef, ← lt_div_iff₀ hcoef]
  constructor
  · intro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

end RowAccessClass

/-- A fixed prefix length suffices for both exposure operands in the last clamp unit.
The same length applies to the first signal and the padded rank, since their streams
use a common scale. -/
theorem exists_rowAccess_precision (b : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ t : ℕ, ∀ (read : ℕ → Dig),
      |(2 : ℝ) ^ (b + 3) * streamVal (fun j => (read j).val) -
        (2 : ℝ) ^ (b + 3) * streamPrefix (fun j => (read j).val) t| ≤ θ / 10000 := by
  let U : ℝ := 2 ^ (b + 3)
  have hU : 0 ≤ U := by unfold U; positivity
  have hδ : 0 < θ / 10000 := by positivity
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (6 * U / (θ / 10000)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨t, fun read => ?_⟩
  change |U * _ - U * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hU]
  refine (mul_le_mul_of_nonneg_left
    (abs_streamVal_sub_streamPrefix_le (isSignedStream_val read) t) hU).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  simpa only [mul_comm] using ((div_le_iff₀ hδ).mp ht.le)

end Matrix.HierarchyParams.H4RankEnvironment
