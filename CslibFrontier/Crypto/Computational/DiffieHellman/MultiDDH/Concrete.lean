/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete tight reductions for Single-Secret and Two-Parameter Multi-DDH

Lifts the uniform single-instance DDH random self-reductions
`Cslib.Crypto.PrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher` and
`Cslib.Crypto.PrimeOrderGroupFamily.multiDDHToDDHDistinguisher` in
`CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH` ([BonehShoup2023], Section 10.11,
Exercises 10.8, 10.9, and 10.11, pp. 425–426) to concrete resource-indexed
`Game.IndistinguishableWithin` security bounds with explicit Turing-machine runtime cost
transformers `Φ`.

Both reductions preserve the DDH error surface with **factor `1`** (zero multiplicative factor in
the number of secrets `secretCount n` or pairs `pairCount n`), incurring only the single additive
expected inverse group order term `(∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal` and the
`sampleExp` approximation loss `(4 * count n) / 2 ^ n` (single secret) or
`(2 * secretCount n * (1 + 2 * pairCount n)) / 2 ^ n` (two parameters).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinTimeOnUpTo`: scalar concrete halting step bound `t`
  for typed encoded inputs up to bit-length `lenBound n` at security parameter `n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinTimeOnSchedule`: input-length-indexed halting step
  schedule `T : ℕ → ℕ` requiring no support length bound.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHTimeUpTo`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinSingleSecretMultiDDHTimeUpTo`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinMultiDDHTimeUpTo`: scalar concrete runtime
  predicates for DDH, single-secret Multi-DDH, and two-parameter Multi-DDH distinguishers.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHTime`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinSingleSecretMultiDDHTime`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinMultiDDHTime`: length-schedule runtime predicates.
* `Cslib.Crypto.PrimeOrderGroupFamily.singleSecretMultiDDHOverheadLen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.singleSecretMultiDDHTimeMap`,
  `Cslib.Crypto.PrimeOrderGroupFamily.multiDDHOverheadLen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.multiDDHTimeMap`: explicit polynomial input-length and
  additive step-budget transformers from Multi-DDH distinguishers to single-instance DDH.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.singleSecretMultiDDH_within`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.multiDDH_within`: concrete `Resource := ℕ` tight
  `Game.IndistinguishableWithin` reductions with factor-`1` DDH loss and explicit additive runtime
  overhead `Φ n t = 2 * overheadLen (ddhLen n) + t + 4`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.singleSecretMultiDDH_within_schedule`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.multiDDH_within_schedule`: length-schedule
  concrete reductions without any group-description length bound on `setup`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.singleSecretMultiDDH_of_within`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.multiDDH_of_within`: recovery of asymptotic
  `SingleSecretMultiDDH` and `MultiDDH` from concrete schedule security via
  `Game.IndistinguishableWithin.indistinguishable`.

## References

* [BonehShoup2023], Section 10.11, Exercises 10.8, 10.9, and 10.11, pp. 425–426.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Game
open scoped ENNReal NNReal

section ConcretePredicates

/-- At security parameter `n`, `program` is realized by a uniform halting fair-coin machine taking
at most `t` steps on every typed input `a` with `secParam a = n` and
`(input a).length ≤ lenBound n`. -/
@[expose]
def WithinTimeOnUpTo {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (secParam : α → ℕ) (lenBound : ℕ → ℕ) (n t : ℕ) (program : α → ProbComp β) : Prop :=
  ∃ T : ℕ → ℕ → ℕ, (∀ m ≤ lenBound n, T n m ≤ t) ∧
    ComputesInTimeOn input output (fun a => T (secParam a) (input a).length) program

/-- At any security parameter, `program` is realized by a uniform halting fair-coin machine whose
step count on `a` is bounded by `T (input a).length`. -/
@[expose]
def WithinTimeOnSchedule {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (_n : ℕ) (T : ℕ → ℕ) (program : α → ProbComp β) : Prop :=
  ComputesInTimeOn input output (fun a => T (input a).length) program

theorem withinTimeOnUpTo_mono {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {secParam : α → ℕ} {lenBound : ℕ → ℕ} {n t₁ t₂ : ℕ} {program : α → ProbComp β}
    (h : WithinTimeOnUpTo input output secParam lenBound n t₁ program) (hle : t₁ ≤ t₂) :
    WithinTimeOnUpTo input output secParam lenBound n t₂ program := by
  obtain ⟨T, hT, hcomp⟩ := h
  exact ⟨T, fun m hm => (hT m hm).trans hle, hcomp⟩

theorem withinTimeOnSchedule_mono {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {n : ℕ} {T₁ T₂ : ℕ → ℕ} {program : α → ProbComp β}
    (h : WithinTimeOnSchedule input output n T₁ program) (hle : ∀ L, T₁ L ≤ T₂ L) :
    WithinTimeOnSchedule input output n T₂ program :=
  h.mono fun a => hle (input a).length

theorem withinTimeOnUpTo_congr {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {secParam : α → ℕ} {lenBound : ℕ → ℕ} {n t : ℕ} {p₁ p₂ : α → ProbComp β}
    (h : WithinTimeOnUpTo input output secParam lenBound n t p₁)
    (heq : ∀ a, ProbComp.eval (p₁ a) = ProbComp.eval (p₂ a)) :
    WithinTimeOnUpTo input output secParam lenBound n t p₂ := by
  obtain ⟨T, hT, hcomp⟩ := h
  exact ⟨T, hT, hcomp.congr heq⟩

theorem withinTimeOnSchedule_congr {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {n : ℕ} {T : ℕ → ℕ} {p₁ p₂ : α → ProbComp β}
    (h : WithinTimeOnSchedule input output n T p₁)
    (heq : ∀ a, ProbComp.eval (p₁ a) = ProbComp.eval (p₂ a)) :
    WithinTimeOnSchedule input output n T p₂ :=
  h.congr heq

end ConcretePredicates

section GenericBind

private theorem isPPTOn_of_encoded {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {program : α → ProbComp β}
    (h : IsPPTOn input encBits (fun a => output <$> program a)) :
    IsPPTOn input output program := by
  simpa only [IsPPTOn, ProbComp.eval_map, encBits_apply, Function.comp_def, PMF.map_comp,
    id_eq] using h

theorem exists_monotone_polyBounded_computesInTimeOn {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {program : α → ProbComp β}
    (h : IsPPTOn input output program) :
    ∃ T : ℕ → ℕ, Monotone T ∧ PolynomiallyBounded T ∧
      ComputesInTimeOn input output (fun a => T (input a).length) program := by
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  let T : ℕ → ℕ := fun L => c * (L + 1) ^ d
  refine ⟨T, ?_, ?_, hcomp.mono hle⟩
  · intro x y hxy
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hxy 1) d)
  · exact (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)

theorem withinTimeOnUpTo_bind_stage {α β γ : Type}
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {secIn : α → ℕ} {secMid : β → ℕ} {inLen : ℕ → ℕ}
    {genTime : ℕ → ℕ} (hmono : Monotone genTime)
    {gen : α → ProbComp β}
    (hgen : ComputesInTimeOn input middle (fun a => genTime (input a).length) gen)
    (hsec : ∀ a b, b ∈ (ProbComp.eval (gen a)).support → secMid b = secIn a)
    {cont : β → ProbComp γ} {n t : ℕ}
    (hcont : WithinTimeOnUpTo middle output secMid (fun k => genTime (inLen k)) n t cont) :
    WithinTimeOnUpTo input output secIn inLen n (2 * genTime (inLen n) + t + 4)
      (fun a => gen a >>= cont) := by
  obtain ⟨T_cont, hT_cont, hcomp_cont⟩ := hcont
  let supT : ℕ → ℕ → ℕ := fun k L => (Finset.range (genTime L + 1)).sup (fun m => T_cont k m)
  refine ⟨fun k L => 2 * genTime L + supT k L + 4, fun L hL => ?_, ?_⟩
  · have hsup : supT n L ≤ t := by
      refine Finset.sup_le fun m hm => hT_cont m ?_
      exact (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (hmono hL)
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left 2 (hmono hL)) hsup) 4
  · refine hgen.bind hcomp_cont fun a b hb => ?_
    rw [hsec a b hb]
    exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hgen.length_le a hb)))

theorem withinTimeOnSchedule_bind_stage {α β γ : Type}
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {genTime : ℕ → ℕ} (hmono : Monotone genTime)
    {gen : α → ProbComp β}
    (hgen : ComputesInTimeOn input middle (fun a => genTime (input a).length) gen)
    {cont : β → ProbComp γ} {n : ℕ} {T_cont : ℕ → ℕ}
    (hcont : WithinTimeOnSchedule middle output n T_cont cont) :
    WithinTimeOnSchedule input output n
      (fun L => 2 * genTime L + (Finset.range (genTime L + 1)).sup T_cont + 4)
      (fun a => gen a >>= cont) := by
  have _ := hmono
  refine hgen.bind hcont fun a b hb => ?_
  exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hgen.length_le a hb)))

theorem polynomiallyBounded_sup_range {g T : ℕ → ℕ}
    (hg : PolynomiallyBounded g) (hT : PolynomiallyBounded T) :
    PolynomiallyBounded (fun L => (Finset.range (g L + 1)).sup T) := by
  obtain ⟨c, d, hc⟩ := polynomiallyBounded_iff_le.mp hT
  have hmon : PolynomiallyBounded (fun L => c * (g L + 1) ^ d) :=
    (PolynomiallyBounded.const c).mul ((hg.add (.const 1)).pow d)
  refine hmon.mono_of_le fun L => Finset.sup_le fun m hm => ?_
  have hm_le : m ≤ g L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact (hc m).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hm_le 1) d))

end GenericBind

section TypedTimePredicates

variable (F : PrimeOrderGroupFamily)

/-- Scalar concrete runtime predicate on `F.DDHDistinguisher` at security parameter `n` for
encoded DDH inputs of bit-length at most `lenBound n`. -/
@[expose]
def WithinDDHTimeUpTo (lenBound : ℕ → ℕ) (n t : ℕ) (D : F.DDHDistinguisher) : Prop :=
  WithinTimeOnUpTo F.encDDHInput encBool (fun x => x.secParam) lenBound n t
    fun x => D x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared

/-- Scalar concrete runtime predicate on `F.SingleSecretMultiDDHDistinguisher` at security
parameter `n` for encoded inputs of bit-length at most `lenBound n`. -/
@[expose]
def WithinSingleSecretMultiDDHTimeUpTo (lenBound : ℕ → ℕ) (n t : ℕ)
    (D : F.SingleSecretMultiDDHDistinguisher) : Prop :=
  WithinTimeOnUpTo F.encSingleSecretMultiDDHInput encBool (fun x => x.secParam)
    lenBound n t fun x => D x.secParam x.groupParameters x.leftPublic x.pairs

/-- Scalar concrete runtime predicate on `F.MultiDDHDistinguisher` at security parameter `n` for
encoded inputs of bit-length at most `lenBound n`. -/
@[expose]
def WithinMultiDDHTimeUpTo (lenBound : ℕ → ℕ) (n t : ℕ) (D : F.MultiDDHDistinguisher) : Prop :=
  WithinTimeOnUpTo F.encMultiDDHInput encBool (fun x => x.secParam) lenBound n t
    fun x => D x.secParam x.groupParameters x.blocks

/-- Length-schedule concrete runtime predicate on `F.DDHDistinguisher`. -/
@[expose]
def WithinDDHTime (n : ℕ) (T : ℕ → ℕ) (D : F.DDHDistinguisher) : Prop :=
  WithinTimeOnSchedule F.encDDHInput encBool n T
    fun x => D x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared

/-- Length-schedule concrete runtime predicate on `F.SingleSecretMultiDDHDistinguisher`. -/
@[expose]
def WithinSingleSecretMultiDDHTime (n : ℕ) (T : ℕ → ℕ)
    (D : F.SingleSecretMultiDDHDistinguisher) : Prop :=
  WithinTimeOnSchedule F.encSingleSecretMultiDDHInput encBool n T
    fun x => D x.secParam x.groupParameters x.leftPublic x.pairs

/-- Length-schedule concrete runtime predicate on `F.MultiDDHDistinguisher`. -/
@[expose]
def WithinMultiDDHTime (n : ℕ) (T : ℕ → ℕ) (D : F.MultiDDHDistinguisher) : Prop :=
  WithinTimeOnSchedule F.encMultiDDHInput encBool n T
    fun x => D x.secParam x.groupParameters x.blocks

end TypedTimePredicates

section SingleSecretConcrete

private noncomputable def singleSecretMultiDDHPairsComp (F : PrimeOrderGroupFamily)
    (count : ℕ → ℕ) (x : F.DDHInput) : ProbComp F.SingleSecretMultiDDHInput := do
  let pairs ← OracleComp.replicate (count x.secParam)
    (F.ddhFixedURerandomizeComp x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared)
  return ⟨x.secParam, x.groupParameters, x.leftPublic, pairs⟩

private theorem isPPTOn_singleSecretMultiDDHPairsComp (F : PrimeOrderGroupFamily)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary) :
    IsPPTOn F.encDDHInput F.encSingleSecretMultiDDHInput
      (singleSecretMultiDDHPairsComp F count) := by
  have hrep : IsPPTOn F.encDDHInput (encList (encProd encBits encBits)) fun x =>
      OracleComp.replicate (count x.secParam)
        ((fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) <$>
          F.ddhFixedURerandomizeComp x.secParam x.groupParameters
            x.leftPublic x.rightPublic x.candidateShared) :=
    (F.isPPTOn_encode_ddhFixedURerandomizeComp (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)).replicate
      (hcount.comp (F.encDDHInput_secParam_polyTime .id'))
  have hmap : ComputableInPolyTime
      (fun q : F.DDHInput × List (List Bool × List Bool) =>
        encProd encUnary (encProd F.encDesc (encProd encBits (encList (encProd encBits encBits))))
          (q.1.secParam, q.1.groupParameters, F.encode q.1.groupParameters q.1.leftPublic, q.2))
      (encProd F.encDDHInput (encList (encProd encBits encBits))) encBits := by
    fun_prop
  refine isPPTOn_of_encoded ((hrep.map_pair hmap).congr fun x => ?_)
  simp [singleSecretMultiDDHPairsComp, OracleComp.replicate_map,
    F.encSingleSecretMultiDDHInput_apply, F.encList_encCarrierPair]

private theorem exists_singleSecretMultiDDHOverhead (F : PrimeOrderGroupFamily) {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    ∃ T : ℕ → ℕ, Monotone T ∧ PolynomiallyBounded T ∧
      ComputesInTimeOn F.encDDHInput F.encSingleSecretMultiDDHInput
        (fun x => T (F.encDDHInput x).length) (singleSecretMultiDDHPairsComp F count) :=
  exists_monotone_polyBounded_computesInTimeOn (isPPTOn_singleSecretMultiDDHPairsComp F hcount)

/-- Explicit polynomial input-length and rerandomization step bound for
`singleSecretMultiDDHToDDHDistinguisher`. -/
noncomputable def singleSecretMultiDDHOverheadLen (F : PrimeOrderGroupFamily) (count : ℕ → ℕ)
    (hcount : ComputableInPolyTime count encUnary encUnary) : ℕ → ℕ :=
  Classical.choose (exists_singleSecretMultiDDHOverhead F hcount)

theorem singleSecretMultiDDHOverheadLen_monotone (F : PrimeOrderGroupFamily) {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    Monotone (F.singleSecretMultiDDHOverheadLen count hcount) :=
  (Classical.choose_spec (exists_singleSecretMultiDDHOverhead F hcount)).1

theorem polynomiallyBounded_singleSecretMultiDDHOverheadLen (F : PrimeOrderGroupFamily)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary) :
    PolynomiallyBounded (F.singleSecretMultiDDHOverheadLen count hcount) :=
  (Classical.choose_spec (exists_singleSecretMultiDDHOverhead F hcount)).2.1

private theorem computesInTimeOn_singleSecretMultiDDHPairsComp (F : PrimeOrderGroupFamily)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary) :
    ComputesInTimeOn F.encDDHInput F.encSingleSecretMultiDDHInput
      (fun x => F.singleSecretMultiDDHOverheadLen count hcount (F.encDDHInput x).length)
      (singleSecretMultiDDHPairsComp F count) :=
  (Classical.choose_spec (exists_singleSecretMultiDDHOverhead F hcount)).2.2

/-- Explicit scalar step-budget transformer mapping a `WithinSingleSecretMultiDDHTimeUpTo` bound
`t` at security parameter `n` to the corresponding DDH step budget `Φ n t`. -/
@[expose]
noncomputable def singleSecretMultiDDHTimeMap (F : PrimeOrderGroupFamily) (count : ℕ → ℕ)
    (hcount : ComputableInPolyTime count encUnary encUnary) (ddhLen : ℕ → ℕ)
    (n t : ℕ) : ℕ :=
  2 * F.singleSecretMultiDDHOverheadLen count hcount (ddhLen n) + t + 4

theorem withinDDHTimeUpTo_singleSecretMultiDDHToDDH (F : PrimeOrderGroupFamily) {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    {ddhLen : ℕ → ℕ} {D : F.SingleSecretMultiDDHDistinguisher} {n t : ℕ}
    (hD : F.WithinSingleSecretMultiDDHTimeUpTo
      (fun k => F.singleSecretMultiDDHOverheadLen count hcount (ddhLen k)) n t D) :
    F.WithinDDHTimeUpTo ddhLen n (F.singleSecretMultiDDHTimeMap count hcount ddhLen n t)
      (F.singleSecretMultiDDHToDDHDistinguisher count D) := by
  refine withinTimeOnUpTo_congr (withinTimeOnUpTo_bind_stage
    (F.singleSecretMultiDDHOverheadLen_monotone hcount)
    (computesInTimeOn_singleSecretMultiDDHPairsComp F hcount)
    (fun x y hy => by
      simp only [singleSecretMultiDDHPairsComp, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
      rcases hy with ⟨_, _, rfl⟩; rfl)
    hD) fun x => ?_
  simp [singleSecretMultiDDHPairsComp, singleSecretMultiDDHToDDHDistinguisher]

theorem withinDDHTime_singleSecretMultiDDHToDDH (F : PrimeOrderGroupFamily) {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    {D : F.SingleSecretMultiDDHDistinguisher} {n : ℕ} {T : ℕ → ℕ}
    (hD : F.WithinSingleSecretMultiDDHTime n T D) :
    F.WithinDDHTime n
      (fun L => 2 * F.singleSecretMultiDDHOverheadLen count hcount L +
        (Finset.range (F.singleSecretMultiDDHOverheadLen count hcount L + 1)).sup T + 4)
      (F.singleSecretMultiDDHToDDHDistinguisher count D) := by
  refine withinTimeOnSchedule_congr (withinTimeOnSchedule_bind_stage
    (F.singleSecretMultiDDHOverheadLen_monotone hcount)
    (computesInTimeOn_singleSecretMultiDDHPairsComp F hcount) hD) fun x => ?_
  simp [singleSecretMultiDDHPairsComp, singleSecretMultiDDHToDDHDistinguisher]

end SingleSecretConcrete

section TwoParamConcrete

private noncomputable def multiDDHBlocksComp (F : PrimeOrderGroupFamily)
    (secretCount pairCount : ℕ → ℕ) (x : F.DDHInput) : ProbComp F.MultiDDHInput := do
  let blocks ← OracleComp.replicate (secretCount x.secParam)
    (F.ddhShiftAndRerandomizeComp (pairCount x.secParam) x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared)
  return ⟨x.secParam, x.groupParameters, blocks⟩

private theorem isPPTOn_encode_ddhShiftAndRerandBlock (F : PrimeOrderGroupFamily)
    {pairCount : ℕ → ℕ} (hpair : ComputableInPolyTime pairCount encUnary encUnary) :
    IsPPTOn F.encDDHInput (encProd encBits (encList (encProd encBits encBits))) fun x =>
      (fun (b : F.Carrier x.groupParameters ×
          List (F.Carrier x.groupParameters × F.Carrier x.groupParameters)) =>
        (F.encode x.groupParameters b.1,
          b.2.map fun p => (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2))) <$>
        F.ddhShiftAndRerandomizeComp (pairCount x.secParam) x.secParam x.groupParameters
          x.leftPublic x.rightPublic x.candidateShared := by
  let E1 := encProd F.encDDHInput encNat
  let E2 := encProd E1 (encList (encProd encBits encBits))
  have hn : ComputableInPolyTime (fun q : F.DDHInput × ℕ => q.1.secParam) E1 encUnary := by
    fun_prop
  have hd : ComputableInPolyTime (fun q : F.DDHInput × ℕ => q.1.groupParameters) E1 F.encDesc := by
    fun_prop
  have hshift : ComputableInPolyTime
      (fun q : F.DDHInput × ℕ =>
        (F.encode q.1.groupParameters
          (F.ddhShift q.1.groupParameters q.1.leftPublic q.1.rightPublic
            q.1.candidateShared q.2).1,
         F.encode q.1.groupParameters
          (F.ddhShift q.1.groupParameters q.1.leftPublic q.1.rightPublic
            q.1.candidateShared q.2).2)) E1 (encProd encBits encBits) :=
    F.computableInPolyTime_encode_ddhShift hd
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hrep := (F.isPPTOn_encode_ddhFixedURerandomizeComp
    (v := fun q : F.DDHInput × ℕ => q.1.rightPublic) hn hd hshift.fst'
    (by fun_prop) hshift.snd').replicate (hpair.comp hn)
  have hpair_out : ComputableInPolyTime
      (fun r : (F.DDHInput × ℕ) × List (List Bool × List Bool) =>
        (F.encode r.1.1.groupParameters
          (F.ddhShift r.1.1.groupParameters r.1.1.leftPublic r.1.1.rightPublic
            r.1.1.candidateShared r.1.2).1, r.2))
      E2 (encProd encBits (encList (encProd encBits encBits))) :=
    (hshift.fst'.comp (by fun_prop)).prod (by fun_prop)
  have hsample := F.isPPTOn_sampleExp
    (F.encDDHInput_secParam_polyTime .id') (F.encDDHInput_groupParameters_polyTime .id')
  refine (hsample.bind_pair (hrep.map_pair hpair_out)).congr fun x => ?_
  simp [ddhShiftAndRerandomizeComp, OracleComp.replicate_map, map_bind]

private theorem isPPTOn_multiDDHBlocksComp (F : PrimeOrderGroupFamily)
    {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary) :
    IsPPTOn F.encDDHInput F.encMultiDDHInput
      (multiDDHBlocksComp F secretCount pairCount) := by
  have hrep := (isPPTOn_encode_ddhShiftAndRerandBlock F hpair).replicate
    (hsecret.comp (F.encDDHInput_secParam_polyTime .id'))
  have hmap : ComputableInPolyTime
      (fun q : F.DDHInput × List (List Bool × List (List Bool × List Bool)) =>
        encProd encUnary
          (encProd F.encDesc (encList (encProd encBits (encList (encProd encBits encBits)))))
          (q.1.secParam, q.1.groupParameters, q.2))
      (encProd F.encDDHInput (encList (encProd encBits (encList (encProd encBits encBits)))))
      encBits := by
    fun_prop
  refine isPPTOn_of_encoded ((hrep.map_pair hmap).congr fun x => ?_)
  simp [multiDDHBlocksComp, OracleComp.replicate_map,
    F.encMultiDDHInput_apply, F.encList_encMultiDDHBlock]

private theorem exists_multiDDHOverhead (F : PrimeOrderGroupFamily) {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary) :
    ∃ T : ℕ → ℕ, Monotone T ∧ PolynomiallyBounded T ∧
      ComputesInTimeOn F.encDDHInput F.encMultiDDHInput
        (fun x => T (F.encDDHInput x).length)
        (multiDDHBlocksComp F secretCount pairCount) :=
  exists_monotone_polyBounded_computesInTimeOn
    (isPPTOn_multiDDHBlocksComp F hsecret hpair)

/-- Explicit polynomial input-length and rerandomization step bound for
`multiDDHToDDHDistinguisher`. -/
noncomputable def multiDDHOverheadLen (F : PrimeOrderGroupFamily) (secretCount pairCount : ℕ → ℕ)
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary) : ℕ → ℕ :=
  Classical.choose (exists_multiDDHOverhead F hsecret hpair)

theorem multiDDHOverheadLen_monotone (F : PrimeOrderGroupFamily) {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary) :
    Monotone (F.multiDDHOverheadLen secretCount pairCount hsecret hpair) :=
  (Classical.choose_spec (exists_multiDDHOverhead F hsecret hpair)).1

theorem polynomiallyBounded_multiDDHOverheadLen (F : PrimeOrderGroupFamily)
    {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary) :
    PolynomiallyBounded (F.multiDDHOverheadLen secretCount pairCount hsecret hpair) :=
  (Classical.choose_spec (exists_multiDDHOverhead F hsecret hpair)).2.1

private theorem computesInTimeOn_multiDDHBlocksComp (F : PrimeOrderGroupFamily)
    {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary) :
    ComputesInTimeOn F.encDDHInput F.encMultiDDHInput
      (fun x =>
        F.multiDDHOverheadLen secretCount pairCount hsecret hpair (F.encDDHInput x).length)
      (multiDDHBlocksComp F secretCount pairCount) :=
  (Classical.choose_spec (exists_multiDDHOverhead F hsecret hpair)).2.2

/-- Explicit scalar step-budget transformer mapping a `WithinMultiDDHTimeUpTo` bound `t` at
security parameter `n` to the corresponding DDH step budget `Φ n t`. -/
@[expose]
noncomputable def multiDDHTimeMap (F : PrimeOrderGroupFamily) (secretCount pairCount : ℕ → ℕ)
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary) (ddhLen : ℕ → ℕ)
    (n t : ℕ) : ℕ :=
  2 * F.multiDDHOverheadLen secretCount pairCount hsecret hpair (ddhLen n) + t + 4

theorem withinDDHTimeUpTo_multiDDHToDDH (F : PrimeOrderGroupFamily)
    {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary)
    {ddhLen : ℕ → ℕ} {D : F.MultiDDHDistinguisher} {n t : ℕ}
    (hD : F.WithinMultiDDHTimeUpTo
      (fun k => F.multiDDHOverheadLen secretCount pairCount hsecret hpair (ddhLen k)) n t D) :
    F.WithinDDHTimeUpTo ddhLen n
      (F.multiDDHTimeMap secretCount pairCount hsecret hpair ddhLen n t)
      (F.multiDDHToDDHDistinguisher secretCount pairCount D) := by
  refine withinTimeOnUpTo_congr (withinTimeOnUpTo_bind_stage
    (F.multiDDHOverheadLen_monotone hsecret hpair)
    (computesInTimeOn_multiDDHBlocksComp F hsecret hpair)
    (fun x y hy => by
      simp only [multiDDHBlocksComp, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
      rcases hy with ⟨_, _, rfl⟩; rfl)
    hD) fun x => ?_
  simp [multiDDHBlocksComp, multiDDHToDDHDistinguisher]

theorem withinDDHTime_multiDDHToDDH (F : PrimeOrderGroupFamily)
    {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary)
    {D : F.MultiDDHDistinguisher} {n : ℕ} {T : ℕ → ℕ}
    (hD : F.WithinMultiDDHTime n T D) :
    F.WithinDDHTime n
      (fun L => 2 * F.multiDDHOverheadLen secretCount pairCount hsecret hpair L +
        (Finset.range
          (F.multiDDHOverheadLen secretCount pairCount hsecret hpair L + 1)).sup T + 4)
      (F.multiDDHToDDHDistinguisher secretCount pairCount D) := by
  refine withinTimeOnSchedule_congr (withinTimeOnSchedule_bind_stage
    (F.multiDDHOverheadLen_monotone hsecret hpair)
    (computesInTimeOn_multiDDHBlocksComp F hsecret hpair) hD) fun x => ?_
  simp [multiDDHBlocksComp, multiDDHToDDHDistinguisher]

end TwoParamConcrete

section ConcreteTheorems

/-- **Concrete scalar Single-Secret Multi-DDH (I) reduction** ([BonehShoup2023], Exercise 10.11,
p. 426): if single-instance DDH is `(WithinDDHTimeUpTo F ddhLen, ε_ddh)`-indistinguishable, then
`singleSecretMultiDDHRealGame` and `singleSecretMultiDDHRandomGame` are indistinguishable within
time `t` on inputs of length up to `singleSecretMultiDDHOverheadLen ... (ddhLen n)` with factor-`1`
DDH loss, additive `1 / |G|`, and sampling loss `(4 * count n) / 2 ^ n`. -/
theorem DDH.singleSecretMultiDDH_within {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    {ddhLen : ℕ → ℕ} {ε_ddh : ℕ → ℕ → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (F.WithinDDHTimeUpTo ddhLen) ε_ddh) :
    IndistinguishableWithin
      (F.singleSecretMultiDDHRealGame setup count)
      (F.singleSecretMultiDDHRandomGame setup count)
      (F.WithinSingleSecretMultiDDHTimeUpTo
        (fun n => F.singleSecretMultiDDHOverheadLen count hcount (ddhLen n)))
      (fun n t =>
        ε_ddh n (F.singleSecretMultiDDHTimeMap count hcount ddhLen n t) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (4 * count n : ℝ≥0) / 2 ^ n) := by
  refine (IndistinguishableWithin.of_reduction hDDH
    (F.singleSecretMultiDDHToDDHDistinguisher count)
    (F.singleSecretMultiDDHTimeMap count hcount ddhLen)
    (fun _ _ => 1)
    (fun n _ =>
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + (4 * count n : ℝ≥0) / 2 ^ n)
    (fun n t D hD => F.withinDDHTimeUpTo_singleSecretMultiDDHToDDH hcount hD)
    (fun n _ D _ => (F.advantage_singleSecretMultiDDHGame_le setup count D n).trans_eq
      (by ring))).mono
    fun _ _ => le_of_eq (by rw [one_mul, add_assoc])

/-- **Concrete length-schedule Single-Secret Multi-DDH (I) reduction** without a description-length
cap on `setup`. -/
theorem DDH.singleSecretMultiDDH_within_schedule {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    {ε_ddh : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHTime ε_ddh) :
    IndistinguishableWithin
      (F.singleSecretMultiDDHRealGame setup count)
      (F.singleSecretMultiDDHRandomGame setup count)
      F.WithinSingleSecretMultiDDHTime
      (fun n T =>
        ε_ddh n (fun L =>
          2 * F.singleSecretMultiDDHOverheadLen count hcount L +
            (Finset.range (F.singleSecretMultiDDHOverheadLen count hcount L + 1)).sup T + 4) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (4 * count n : ℝ≥0) / 2 ^ n) := by
  refine (IndistinguishableWithin.of_reduction hDDH
    (F.singleSecretMultiDDHToDDHDistinguisher count)
    (fun _ T L =>
      2 * F.singleSecretMultiDDHOverheadLen count hcount L +
        (Finset.range (F.singleSecretMultiDDHOverheadLen count hcount L + 1)).sup T + 4)
    (fun _ _ => 1)
    (fun n _ =>
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + (4 * count n : ℝ≥0) / 2 ^ n)
    (fun n T D hD => F.withinDDHTime_singleSecretMultiDDHToDDH hcount hD)
    (fun n _ D _ => (F.advantage_singleSecretMultiDDHGame_le setup count D n).trans_eq
      (by ring))).mono
    fun _ _ => le_of_eq (by rw [one_mul, add_assoc])

/-- **Concrete scalar two-parameter `(u, q)` Multi-DDH (I) reduction** ([BonehShoup2023],
Exercise 10.11, p. 426): factor-`1` tight DDH error with additive expected `1 / |G|` and
sampling error `(2 * secretCount n * (1 + 2 * pairCount n)) / 2 ^ n`, and explicit additive TM
runtime overhead `multiDDHTimeMap`. -/
theorem DDH.multiDDH_within {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary)
    {ddhLen : ℕ → ℕ} {ε_ddh : ℕ → ℕ → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (F.WithinDDHTimeUpTo ddhLen) ε_ddh) :
    IndistinguishableWithin
      (F.multiDDHRealGame setup secretCount pairCount)
      (F.multiDDHRandomGame setup secretCount pairCount)
      (F.WithinMultiDDHTimeUpTo
        (fun n => F.multiDDHOverheadLen secretCount pairCount hsecret hpair (ddhLen n)))
      (fun n t =>
        ε_ddh n (F.multiDDHTimeMap secretCount pairCount hsecret hpair ddhLen n t) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (2 * secretCount n * (1 + 2 * pairCount n) : ℝ≥0) / 2 ^ n) := by
  refine (IndistinguishableWithin.of_reduction hDDH
    (F.multiDDHToDDHDistinguisher secretCount pairCount)
    (F.multiDDHTimeMap secretCount pairCount hsecret hpair ddhLen)
    (fun _ _ => 1)
    (fun n _ =>
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (2 * secretCount n * (1 + 2 * pairCount n) : ℝ≥0) / 2 ^ n)
    (fun n t D hD => F.withinDDHTimeUpTo_multiDDHToDDH hsecret hpair hD)
    (fun n _ D _ => (F.advantage_multiDDHGame_le setup secretCount pairCount D n).trans_eq
      (by ring))).mono
    fun _ _ => le_of_eq (by rw [one_mul, add_assoc])

/-- **Concrete length-schedule two-parameter `(u, q)` Multi-DDH (I) reduction** without a
description-length cap on `setup`. -/
theorem DDH.multiDDH_within_schedule {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary)
    {ε_ddh : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHTime ε_ddh) :
    IndistinguishableWithin
      (F.multiDDHRealGame setup secretCount pairCount)
      (F.multiDDHRandomGame setup secretCount pairCount)
      F.WithinMultiDDHTime
      (fun n T =>
        ε_ddh n (fun L =>
          2 * F.multiDDHOverheadLen secretCount pairCount hsecret hpair L +
            (Finset.range
              (F.multiDDHOverheadLen secretCount pairCount hsecret hpair L + 1)).sup T + 4) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (2 * secretCount n * (1 + 2 * pairCount n) : ℝ≥0) / 2 ^ n) := by
  refine (IndistinguishableWithin.of_reduction hDDH
    (F.multiDDHToDDHDistinguisher secretCount pairCount)
    (fun _ T L =>
      2 * F.multiDDHOverheadLen secretCount pairCount hsecret hpair L +
        (Finset.range
          (F.multiDDHOverheadLen secretCount pairCount hsecret hpair L + 1)).sup T + 4)
    (fun _ _ => 1)
    (fun n _ =>
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (2 * secretCount n * (1 + 2 * pairCount n) : ℝ≥0) / 2 ^ n)
    (fun n T D hD => F.withinDDHTime_multiDDHToDDH hsecret hpair hD)
    (fun n _ D _ => (F.advantage_multiDDHGame_le setup secretCount pairCount D n).trans_eq
      (by ring))).mono
    fun _ _ => le_of_eq (by rw [one_mul, add_assoc])

private theorem polynomiallyBounded_of_unary_polyTime {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) : PolynomiallyBounded f := by
  obtain ⟨c, d, hc⟩ := hf.polyBounded_length.exists_le
  refine ((PolynomiallyBounded.const c).mul
      ((PolynomiallyBounded.id.add (.const 1)).pow d)).mono_of_le
    fun n => by simpa only [encUnary_apply, List.length_replicate] using hc n

private theorem indistinguishable_of_within_schedule
    {DType α : Type} {enc : α ↪ List Bool}
    {realGame randomGame : DType → ℕ → Game}
    {extract : DType → α → ProbComp Bool}
    {ε_ddh : ℕ → (ℕ → ℕ) → ℝ≥0} {overhead : ℕ → ℕ} {extra₁ extra₂ : ℕ → ℝ≥0}
    (hwithin : IndistinguishableWithin realGame randomGame
      (fun n T D => WithinTimeOnSchedule enc encBool n T (extract D))
      (fun n T => ε_ddh n (fun L => 2 * overhead L + (Finset.range (overhead L + 1)).sup T + 4) +
        extra₁ n + extra₂ n))
    {isPPT : DType → Prop} (his : ∀ D, isPPT D ↔ IsPPTOn enc encBool (extract D))
    (hover : PolynomiallyBounded overhead)
    (hneg_ddh : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε_ddh n T))
    (hextra₁ : Negligible extra₁) (hextra₂ : Negligible extra₂) :
    ∀ D, isPPT D → Negligible (fun n => Game.advantage (realGame D n) (randomGame D n)) := by
  intro D hD
  refine hwithin.indistinguishable
    (fun r : ℕ → ℕ → ℕ => ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ n, r n = T)
    (fun D hD => ?_) (fun r hr => ?_) D hD
  · obtain ⟨T, _, hpoly, hcomp⟩ :=
      exists_monotone_polyBounded_computesInTimeOn ((his D).mp hD)
    exact ⟨fun _ => T, ⟨T, hpoly, fun _ => rfl⟩, fun _ => hcomp⟩
  · rcases hr with ⟨T, hT, hreq⟩
    have : r = fun _ => T := funext hreq
    subst this
    have hsup := polynomiallyBounded_sup_range hover hT
    have hpoly : PolynomiallyBounded (fun L =>
        2 * overhead L + (Finset.range (overhead L + 1)).sup T + 4) :=
      (((PolynomiallyBounded.const 2).mul hover).add hsup).add (.const 4)
    have hddh_neg := hneg_ddh _ hpoly
    negligible

/-- **Concrete-to-asymptotic Single-Secret Multi-DDH bridge**: whenever DDH concrete schedule error
is negligible along every polynomial runtime schedule and `(∑' d, setup n d * |G_d|⁻¹)` is
negligible, `SingleSecretMultiDDH` follows via `IndistinguishableWithin.indistinguishable`. -/
theorem DDH.singleSecretMultiDDH_of_within {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    {ε_ddh : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHTime ε_ddh)
    (hneg_ddh : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε_ddh n T))
    (hord : Negligible (fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)) :
    F.SingleSecretMultiDDH setup count := by
  have hcount_poly : PolynomiallyBounded count := polynomiallyBounded_of_unary_polyTime hcount
  exact indistinguishable_of_within_schedule
    (DDH.singleSecretMultiDDH_within_schedule hcount hDDH)
    SingleSecretMultiDDHDistinguisher.isPPT_iff
    (F.polynomiallyBounded_singleSecretMultiDDHOverheadLen hcount) hneg_ddh hord (by negligible)

/-- **Concrete-to-asymptotic two-parameter Multi-DDH bridge**: whenever DDH concrete schedule error
is negligible along every polynomial runtime schedule and `(∑' d, setup n d * |G_d|⁻¹)` is
negligible, full `MultiDDH` follows via `IndistinguishableWithin.indistinguishable`. -/
theorem DDH.multiDDH_of_within {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {secretCount pairCount : ℕ → ℕ}
    (hsecret : ComputableInPolyTime secretCount encUnary encUnary)
    (hpair : ComputableInPolyTime pairCount encUnary encUnary)
    {ε_ddh : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHTime ε_ddh)
    (hneg_ddh : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε_ddh n T))
    (hord : Negligible (fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)) :
    F.MultiDDH setup secretCount pairCount := by
  have hsec_poly : PolynomiallyBounded secretCount :=
    polynomiallyBounded_of_unary_polyTime hsecret
  have hpair_poly : PolynomiallyBounded pairCount :=
    polynomiallyBounded_of_unary_polyTime hpair
  exact indistinguishable_of_within_schedule
    (DDH.multiDDH_within_schedule hsecret hpair hDDH)
    MultiDDHDistinguisher.isPPT_iff
    (F.polynomiallyBounded_multiDDHOverheadLen hsecret hpair) hneg_ddh hord (by negligible)

end ConcreteTheorems

end Cslib.Crypto.PrimeOrderGroupFamily
