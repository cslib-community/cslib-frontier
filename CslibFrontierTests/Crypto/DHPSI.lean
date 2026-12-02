/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.DHPSI
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Diffie–Hellman Private Set Intersection (`DH-PSI`)

Exercises `Cslib.Crypto.Protocols.DHPSI` over `ZMod 11` with `(ZMod 11)ˣ` blinding exponents:

1. Exact 2-message (`clientOutput`) and 3-message (`serverOutput`) correctness via `decide` on
   overlapping, disjoint, empty, and identical finite sets, alongside `blindSet_comm`,
   `blindSet_inv`, cardinality preservation, and party/key symmetry.
2. Concrete single-element uniformity over `(ZMod 11) \ {0}` (`map_units_smul_eq_uniformOfFinset`,
   `map_clientRound1_singleton`), random-oracle cardinality factorization
   (`map_clientRound1_uniform`, `map_clientRound1_embedding`), and semi-honest client unmatched-item
   invariance (`map_clientView_uniform`, `map_clientView_embedding_eq_of_inter_eq_card_eq`,
   `map_idealServerRound2_eq_of_inter_eq_card_eq`).
3. Negative boundary witnesses via `decide` and `PMF.support`: zero scalar blinding (`α = 0` in
   `ZMod 11`) collapsing all items to false positives, zero-divisor blinding (`α = 2` in `ZMod 6`)
   collapsing distinct inputs, cross-set hash collisions producing false positives, and zero hashed
   input (`h = 0`) failing nonzero uniformity.
-/

public section

namespace CslibFrontierTests.Crypto.DHPSI

open Cslib.Probability Cslib.Crypto.Protocols.DHPSI
open scoped ENNReal

/-- Injective nonzero hash map `Fin 6 → ZMod 11` sending `i ↦ i + 1`. -/
@[expose] def injHash11 (i : Fin 6) : ZMod 11 :=
  (i.val + 1 : ZMod 11)

/-- Concrete client blinding key `3 ∈ (ZMod 11)ˣ` with inverse `4`. -/
@[expose] def clientKey11 : (ZMod 11)ˣ :=
  Units.mk (3 : ZMod 11) (4 : ZMod 11) (by decide) (by decide)

/-- Concrete server blinding key `7 ∈ (ZMod 11)ˣ` with inverse `8`. -/
@[expose] def serverKey11 : (ZMod 11)ˣ :=
  Units.mk (7 : ZMod 11) (8 : ZMod 11) (by decide) (by decide)

/-- Naive non-unit scalar PSI helper used to show why invertible keys `(ZMod q)ˣ` are needed. -/
@[expose] def naiveScalarPSI {G : Type} [AddCommGroup G] [DecidableEq G] {q : ℕ}
    [Module (ZMod q) G] {X : Type*} (H : X → G) (α β : ZMod q) (A B : Finset X) : Finset X :=
  A.filter fun x => (α * β) • H x ∈ (B.image H).image fun g => (β * α) • g

/-- Concrete `collHash11 : Fin 4 → ZMod 11` with a collision `collHash11 0 = 1 = collHash11 3`. -/
@[expose] def collHash11 (i : Fin 4) : ZMod 11 :=
  if i = 3 then 1 else (i.val + 1 : ZMod 11)

/-- Concrete injective map `Fin 4 → ZMod 6` used to probe non-unit zero-divisor keys. -/
@[expose] def injHash6 (i : Fin 4) : ZMod 6 :=
  (i.val : ZMod 6)

/-- Concrete injective map `Fin 4 → ZMod 11` witnessing nonemptiness of `Fin 4 ↪ ZMod 11`. -/
@[expose] def injEmb11 : Fin 4 ↪ ZMod 11 :=
  ⟨fun i => injHash11 ⟨i.val, by omega⟩, by decide⟩

instance : Nonempty (Fin 4 ↪ ZMod 11) :=
  ⟨injEmb11⟩

/-- Concrete 2-message and 3-message `DH-PSI` correctness, symmetry, and cardinality over `ZMod 11`
on overlapping, disjoint, empty, and identical finite sets (`decide`). -/
theorem dhpsi_zmod11_correctness_decide :
    let A : Finset (Fin 6) := {0, 2, 4}
    let B : Finset (Fin 6) := {1, 2, 4, 5}
    let D : Finset (Fin 6) := {1, 3}
    clientOutput injHash11 clientKey11 serverKey11 A B = {2, 4} ∧
      serverOutput injHash11 clientKey11 serverKey11 A B = {2, 4} ∧
      clientOutput injHash11 clientKey11 serverKey11 A B =
        clientOutput injHash11 serverKey11 clientKey11 B A ∧
      (clientOutput injHash11 clientKey11 serverKey11 A B).card = 2 ∧
      clientOutput injHash11 clientKey11 serverKey11 A D = ∅ ∧
      serverOutput injHash11 clientKey11 serverKey11 A D = ∅ ∧
      clientOutput injHash11 clientKey11 serverKey11 ∅ B = ∅ ∧
      clientOutput injHash11 clientKey11 serverKey11 A A = A ∧
      blindSet clientKey11 (blindSet serverKey11 ({1, 4, 9} : Finset (ZMod 11))) =
        blindSet serverKey11 (blindSet clientKey11 ({1, 4, 9} : Finset (ZMod 11))) ∧
      blindSet clientKey11⁻¹ (blindSet clientKey11 ({1, 4, 9} : Finset (ZMod 11))) = {1, 4, 9} := by
  decide

/-- Real `serverRound2` matches `idealServerRound2` at `r = H` (`decide`). -/
theorem idealServerRound2_self_decide :
    idealServerRound2 injHash11 injHash11 clientKey11 serverKey11 {0, 2, 4} {1, 2, 4, 5} =
      serverRound2 injHash11 serverKey11 (clientRound1 injHash11 clientKey11 {0, 2, 4})
        {1, 2, 4, 5} := by
  decide

/-- Single-element Round 1 uniformity over `(ZMod 11) \ {0}`: distinct nonzero inputs give the
exact same Round 1 `PMF`, and every nonzero group element carries probability `1 / 10`. -/
theorem singleton_uniformity_zmod11 :
    ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α => clientRound1 injHash11 α {0}) =
        ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α => clientRound1 injHash11 α {3}) ∧
      ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α => α • (3 : ZMod 11)) 5 = (10 : ℝ≥0∞)⁻¹ ∧
      ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α => α • (3 : ZMod 11)) 0 = 0 := by
  have h0 : injHash11 0 ≠ 0 := by decide
  have h3 : injHash11 3 ≠ 0 := by decide
  have h3val : (3 : ZMod 11) ≠ 0 := by decide
  have hcard : Fintype.card (ZMod 11) = 11 := ZMod.card 11
  have hmem : (5 : ZMod 11) ∈ (Finset.univ : Finset (ZMod 11)).erase 0 := by decide
  have hcardErase : ((Finset.univ : Finset (ZMod 11)).erase 0).card = 10 := by decide
  have hnmem : (0 : ZMod 11) ∉ (Finset.univ : Finset (ZMod 11)).erase 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [map_clientRound1_singleton hcard injHash11 h0,
      map_clientRound1_singleton hcard injHash11 h3]
  · rw [map_units_smul_eq_uniformOfFinset hcard h3val]
    erw [PMF.uniformOfFinset_apply]
    simp only [hmem, hcardErase, ↓reduceIte, Nat.cast_ofNat]
  · rw [map_units_smul_eq_uniformOfFinset hcard h3val]
    erw [PMF.uniformOfFinset_apply]
    simp only [hnmem, ↓reduceIte]

/-- Concrete instantiation of the random-oracle and idealized independent-blinding semi-honest
client transcript laws on `Fin 4 → ZMod 11` replacing an unmatched item `{2}` by disjoint `{3}`. -/
theorem idealized_privacy_fin4_zmod11 :
    let A : Finset (Fin 4) := {0, 1}
    let B₁ : Finset (Fin 4) := {1, 2}
    let B₂ : Finset (Fin 4) := {1, 3}
    ((PMF.uniformOfFintype (Fin 4 → ZMod 11)).map fun H => clientRound1 H clientKey11 A) =
        ((PMF.uniformOfFintype (Fin A.card → ZMod 11)).map fun h => Finset.univ.image h) ∧
      ((PMF.uniformOfFintype (Fin 4 ↪ ZMod 11)).map fun H : Fin 4 ↪ ZMod 11 =>
          clientView H clientKey11 serverKey11 A B₁) =
        ((PMF.uniformOfFintype (Fin 4 ↪ ZMod 11)).map fun H : Fin 4 ↪ ZMod 11 =>
          clientView H clientKey11 serverKey11 A B₂) ∧
      ((PMF.uniformOfFintype (Fin 4 → ZMod 11)).map fun r =>
          idealServerRound2 injEmb11 r clientKey11 serverKey11 A B₁) =
        ((PMF.uniformOfFintype (Fin 4 → ZMod 11)).map fun r =>
          idealServerRound2 injEmb11 r clientKey11 serverKey11 A B₂) := by
  intro A B₁ B₂
  have hinter : A ∩ B₁ = A ∩ B₂ := by decide
  have hcard : B₁.card = B₂.card := by decide
  refine ⟨?_, ?_, ?_⟩
  · exact map_clientRound1_uniform (q := 11) (G := ZMod 11) clientKey11 A
  · exact map_clientView_embedding_eq_of_inter_eq_card_eq (G := ZMod 11)
      clientKey11 serverKey11 hinter hcard
  · exact map_idealServerRound2_eq_of_inter_eq_card_eq injEmb11
      clientKey11 serverKey11 hinter hcard

/-- Negative boundary witnesses (`decide`):
1. Zero scalar key `α = 0` in `ZMod 11` collapses all items to `0`, outputting `A ≠ A ∩ B`.
2. Non-unit zero-divisor `α = 2` in `ZMod 6` collapses `0` and `3`, yielding false positives.
3. Cross-set hash collision (`collHash11 0 = collHash11 3`) induces false positives in both
   `clientOutput` and `serverOutput`. -/
theorem negative_boundary_witnesses :
    let A₁₁ : Finset (Fin 6) := {0, 2, 4}
    let B₁₁ : Finset (Fin 6) := {1}
    naiveScalarPSI injHash11 (0 : ZMod 11) 7 A₁₁ B₁₁ = A₁₁ ∧
      naiveScalarPSI injHash11 (0 : ZMod 11) 7 A₁₁ B₁₁ ≠ A₁₁ ∩ B₁₁ ∧
      naiveScalarPSI injHash6 (2 : ZMod 6) 1 {0} {3} = {0} ∧
      naiveScalarPSI injHash6 (2 : ZMod 6) 1 {0} {3} ≠ ({0} : Finset (Fin 4)) ∩ {3} ∧
      clientOutput collHash11 clientKey11 serverKey11 {0, 1} {2, 3} = {0} ∧
      serverOutput collHash11 clientKey11 serverKey11 {0, 1} {2, 3} = {3} ∧
      clientOutput collHash11 clientKey11 serverKey11 {0, 1} {2, 3} ≠
        ({0, 1} : Finset (Fin 4)) ∩ {2, 3} := by
  decide

/-- Nonzero hash hypothesis `h ≠ 0` is necessary for `map_units_smul_eq_uniformOfFinset`: in
`ZMod 11`, blinding `0` always yields `0`, which never appears when blinding `1`. -/
theorem zero_hash_breaks_uniformity :
    ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α => α • (0 : ZMod 11)) ≠
      (PMF.uniformOfFintype (ZMod 11)ˣ).map fun α => α • (1 : ZMod 11) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro heq
  have hmem : (0 : ZMod 11) ∈
      ((PMF.uniformOfFintype (ZMod 11)ˣ).map fun α => α • (0 : ZMod 11)).support := by
    simp only [PMF.mem_support_map_iff]
    exact ⟨1, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply], by simp⟩
  rw [heq] at hmem
  simp only [PMF.mem_support_map_iff, Units.smul_def, smul_eq_mul, mul_one] at hmem
  obtain ⟨α, -, hα⟩ := hmem
  exact Units.ne_zero α hα

end CslibFrontierTests.Crypto.DHPSI
