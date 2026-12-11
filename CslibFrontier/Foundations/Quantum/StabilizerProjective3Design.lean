/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.ClassicalShadows
public import CslibFrontier.Foundations.Quantum.StabilizerCode
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `n`-Qubit Stabilizer States Form a Projective 3-Design (Kueng–Gross 2015)

This module proves ([KuengGross2015]) that for every `n : ℕ`, the uniform ensemble over all
`2^n ∏_{j=1}^n (2^j + 1)` unit `n`-qubit stabilizer states forms an exact projective 3-design
(`Cslib.Quantum.Projective3Design`) on `(ℂ^2)^{⊗ n}`:

1. **Isotropic and Lagrangian subspaces (`IsIsotropic`, `IsLagrangian`, `LagrangianSubspace`,
   `card_lagrangian_containing`):**
   Using symplectic duality (`finrank_sympOrth_add_finrank`), double counting over `(k + 1)`-dim
   isotropic extensions proves that every `k`-dimensional isotropic subspace `I ≤ PauliVec n`
   lies in exactly `∏_{j=0}^{n-k-1} (2^{j+1} + 1)` Lagrangian subspaces (`k ≤ n`). In particular,
   the fractions of Lagrangian subspaces containing a fixed nonzero vector `a` or a fixed
   commuting 2-dimensional plane `span {a, b}` are `1 / (2^n + 1)` and
   `2 / ((2^n + 1) (2^n + 2))`, respectively.
2. **Exact Pauli multiplication phase and compatible sign maps (`pauliMulPhase`,
   `CompatibleSign`, `UnitStabilizerLabel`, `stabilizerStates_card`):**
   Every isotropic subspace `S ≤ PauliVec n` admits `2^{dim S}` sign assignments `χ : S → Bool`
   compatible with Hermitian Pauli multiplication `P_p P_q = β(p, q) P_{p+q}`. Character
   orthogonality over `CompatibleSign S` annihilates every triple `(a, b, c) ∈ S³` except
   `a + b + c = 0`, where the averaged sign equals `β(a, b)`.
3. **Rank-1 stabilizer projectors and unit state vectors (`stabilizerProjector`,
   `stabilizerVec`, `pureState_stabilizerVec`):**
   Each `L : UnitStabilizerLabel n` defines a Hermitian, idempotent, trace-1 projector
   `P_L = 2^{-n} ∑_{p ∈ S} (-1)^{χ(p)} hermPauliOp p`, from which a unit state vector
   `stabilizerVec L` with `pureState (stabilizerVec L) = stabilizerProjector L` is extracted
   elementarily via a positive diagonal column.
4. **Pauli expansion of `∑_{π ∈ S_3} permOperator 3 π` and Kueng–Gross 3rd moment
   (`stabilizerStates_thirdMoment`, `stabilizerStatesProjective3Design`):**
   Expanding the six permutation operators in `Equiv.Perm (Fin 3)` via the Pauli SWAP identity
   cancels all anticommuting pairs between the two 3-cycles and matches the averaged stabilizer
   third moment term-by-term for every `n : ℕ`.

## Main definitions

* `Cslib.Quantum.IsIsotropic`, `Cslib.Quantum.IsLagrangian`, `Cslib.Quantum.LagrangianSubspace`,
  `Cslib.Quantum.lagrangianCount`: isotropic and Lagrangian subspaces of `(PauliVec n, pauliSymp)`.
* `Cslib.Quantum.pauliMulPhase`, `Cslib.Quantum.CompatibleSign`,
  `Cslib.Quantum.UnitStabilizerLabel`: Hermitian Pauli multiplication phase, compatible sign
  assignments, and the canonical label type for all `n`-qubit stabilizer states.
* `Cslib.Quantum.stabilizerCoeff`, `Cslib.Quantum.stabilizerProjector`,
  `Cslib.Quantum.stabilizerVec`: rank-1 stabilizer projectors and extracted unit state vectors.
* `Cslib.Quantum.stabilizerStatesProjective3Design`: exact `Projective3Design` witness on
  `Fin n → Bool` for all `n : ℕ`.

## Main results

* `Cslib.Quantum.card_lagrangian_containing`, `Cslib.Quantum.card_lagrangianSubspace`:
  exact Lagrangian subspace counts above any `k`-dimensional isotropic subspace.
* `Cslib.Quantum.card_compatibleSign`, `Cslib.Quantum.stabilizerStates_card`:
  `2^n` compatible signs per Lagrangian subspace and total count
  `2^n ∏_{j=0}^{n-1} (2^{j+1} + 1)`.
* `Cslib.Quantum.pureState_stabilizerVec`, `Cslib.Quantum.norm_stabilizerVec`:
  `stabilizerVec L` is a unit vector whose outer product equals `stabilizerProjector L`.
* `Cslib.Quantum.stabilizerStates_thirdMoment`: exact third-moment projective 3-design identity
  for all `n : ℕ`.

## References

* [R. Kueng and D. Gross, *Qubit stabilizer states are complex projective
  3-designs*][KuengGross2015].
-/

set_option autoImplicit false

open Matrix Finset Cslib.BitString
open scoped BigOperators ComplexOrder

namespace Cslib.Quantum

public section

/-! ### Section 1: Isotropic and Lagrangian subspaces and exact counting -/

/-- A `ZMod 2`-subspace `S ≤ PauliVec n` is isotropic when `pauliSymp p q = 0` for `p, q ∈ S`. -/
@[expose] def IsIsotropic {n : ℕ} (S : Submodule (ZMod 2) (PauliVec n)) : Prop :=
  S ≤ sympOrth S

/-- Membership form of `IsIsotropic`. -/
theorem isIsotropic_iff {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)} :
    IsIsotropic S ↔ ∀ p ∈ S, ∀ q ∈ S, pauliSymp p q = 0 :=
  Iff.rfl

/-- A `ZMod 2`-subspace `S ≤ PauliVec n` is Lagrangian when it is isotropic of dimension `n`. -/
@[expose] def IsLagrangian {n : ℕ} (S : Submodule (ZMod 2) (PauliVec n)) : Prop :=
  IsIsotropic S ∧ Module.finrank (ZMod 2) S = n

/-- A subspace is Lagrangian if and only if it equals its own symplectic complement. -/
theorem isLagrangian_iff_sympOrth_eq {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)} :
    IsLagrangian S ↔ sympOrth S = S := by
  have hsum := finrank_sympOrth_add_finrank S
  constructor
  · rintro ⟨hiso, hdim⟩
    exact (Submodule.eq_of_le_of_finrank_eq hiso (by omega)).symm
  · intro heq
    refine ⟨heq.symm.le, ?_⟩
    rw [heq] at hsum
    omega

/-- Every isotropic subspace of `PauliVec n` has `ZMod 2`-dimension at most `n`. -/
theorem IsIsotropic.finrank_le {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (hS : IsIsotropic S) : Module.finrank (ZMod 2) S ≤ n := by
  have hle : Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) (sympOrth S) :=
    Submodule.finrank_mono hS
  have hsum := finrank_sympOrth_add_finrank S
  omega

/-- A Lagrangian subspace of `(PauliVec n, pauliSymp)`: an `n`-dimensional isotropic subspace. -/
@[ext]
structure LagrangianSubspace (n : ℕ) where
  /-- The underlying `ZMod 2`-subspace of `PauliVec n`. -/
  carrier : Submodule (ZMod 2) (PauliVec n)
  /-- Proof that `carrier` is Lagrangian. -/
  isLagrangian : IsLagrangian carrier

/-- `LagrangianSubspace n` is finite for every `n : ℕ`. -/
noncomputable instance instFintypeLagrangianSubspace (n : ℕ) : Fintype (LagrangianSubspace n) :=
  have : Finite (LagrangianSubspace n) :=
    Finite.of_injective LagrangianSubspace.carrier fun _ _ h => LagrangianSubspace.ext h
  Fintype.ofFinite _

/-- The exact number `∏_{j=0}^{n-1} (2^{j+1} + 1)` of Lagrangian subspaces of `PauliVec n`. -/
@[expose] def lagrangianCount (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, (2 ^ (j + 1) + 1)

/-- `lagrangianCount n` is strictly positive for all `n : ℕ`. -/
theorem lagrangianCount_pos (n : ℕ) : 0 < lagrangianCount n :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

/-- Recurrence `lagrangianCount (m + 1) = lagrangianCount m * (2^(m + 1) + 1)`. -/
theorem lagrangianCount_succ (m : ℕ) :
    lagrangianCount (m + 1) = lagrangianCount m * (2 ^ (m + 1) + 1) :=
  Finset.prod_range_succ _ m

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

private lemma natCard_eq_two_pow_finrank (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] :
    Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
  let b := Module.finBasis (ZMod 2) V
  have heq : Nat.card V = Nat.card (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    Nat.card_congr b.equivFun.toEquiv
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma finrank_sup_span_singleton {n : ℕ} (I : Submodule (ZMod 2) (PauliVec n))
    {v : PauliVec n} (hv : v ∉ I) :
    Module.finrank (ZMod 2) ↥(I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n))) =
      Module.finrank (ZMod 2) I + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ I.zero_mem)
  have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set (PauliVec n))) = 1 :=
    finrank_span_singleton hv0
  have hinf : I ⊓ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxI, hxS⟩
    rcases Submodule.mem_span_singleton.mp hxS with ⟨c, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · exact (Submodule.mem_bot (ZMod 2)).mpr (zero_smul _ _)
    · rw [one_smul] at hxI; exact absurd hxI hv
  have hmod :=
    Submodule.finrank_sup_add_finrank_inf_eq I (Submodule.span (ZMod 2) ({v} : Set (PauliVec n)))
  rw [hspan, hinf, finrank_bot, add_zero] at hmod
  exact hmod

private lemma sup_span_singleton_eq_of_mem {n : ℕ} {I J : Submodule (ZMod 2) (PauliVec n)}
    (hIJ : I ≤ J) (hdim : Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1)
    {v : PauliVec n} (hvJ : v ∈ J) (hvI : v ∉ I) :
    I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = J := by
  have hle : I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) ≤ J :=
    sup_le hIJ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvJ))
  have hfr : Module.finrank (ZMod 2) ↥(I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n))) =
      Module.finrank (ZMod 2) J := by
    rw [finrank_sup_span_singleton I hvI, hdim]
  exact Submodule.eq_of_le_of_finrank_eq hle hfr

open scoped Classical in
private lemma card_sdiff_submodules {n : ℕ} {I W : Submodule (ZMod 2) (PauliVec n)}
    (hIW : I ≤ W) :
    (Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I).card =
      2 ^ Module.finrank (ZMod 2) W - 2 ^ Module.finrank (ZMod 2) I := by
  have hcard : ∀ U : Submodule (ZMod 2) (PauliVec n),
      (Finset.univ.filter fun v : PauliVec n => v ∈ U).card =
        2 ^ Module.finrank (ZMod 2) U := fun U => by
    have h1 := natCard_eq_two_pow_finrank U
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact h1
  have hsub : (Finset.univ.filter fun v : PauliVec n => v ∈ I) ⊆
      (Finset.univ.filter fun v : PauliVec n => v ∈ W) := fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hIW hv
  have heq : (Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I) =
      (Finset.univ.filter fun v : PauliVec n => v ∈ W) \
        (Finset.univ.filter fun v : PauliVec n => v ∈ I) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  rw [heq, Finset.card_sdiff_of_subset hsub, hcard W, hcard I]

open scoped Classical in
private lemma card_submodules_step_fiber {n : ℕ} {I W : Submodule (ZMod 2) (PauliVec n)}
    {J : Submodule (ZMod 2) (PauliVec n)} (hIJ : I ≤ J) (hJW : J ≤ W)
    (hdim : Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1) :
    ((Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I).filter
        fun v => I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = J).card =
      2 ^ Module.finrank (ZMod 2) I := by
  have hset : ((Finset.univ.filter fun v : PauliVec n => v ∈ W ∧ v ∉ I).filter
        fun v => I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = J) =
      Finset.univ.filter fun v : PauliVec n => v ∈ J ∧ v ∉ I := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hvI⟩, hfv⟩
      exact ⟨hfv ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v), hvI⟩
    · rintro ⟨hvJ, hvI⟩
      exact ⟨⟨hJW hvJ, hvI⟩, sup_span_singleton_eq_of_mem hIJ hdim hvJ hvI⟩
  rw [hset, card_sdiff_submodules hIJ, hdim, pow_succ]
  omega

open scoped Classical in
private lemma card_submodules_step {n : ℕ} {I W : Submodule (ZMod 2) (PauliVec n)}
    (hIW : I ≤ W) :
    Nat.card { J : Submodule (ZMod 2) (PauliVec n) //
      I ≤ J ∧ J ≤ W ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 } =
      2 ^ (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) I) - 1 := by
  let _ : Fintype { J : Submodule (ZMod 2) (PauliVec n) //
    I ≤ J ∧ J ≤ W ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 } :=
    Fintype.ofFinite _
  let V : Finset (PauliVec n) := Finset.univ.filter fun v => v ∈ W ∧ v ∉ I
  let g : { v : PauliVec n // v ∈ V } →
      { J : Submodule (ZMod 2) (PauliVec n) //
        I ≤ J ∧ J ≤ W ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 } :=
    fun v =>
      have hv : v.val ∈ W ∧ v.val ∉ I := by
        simpa only [V, Finset.mem_filter, Finset.mem_univ, true_and] using v.property
      ⟨I ⊔ Submodule.span (ZMod 2) ({v.val} : Set (PauliVec n)), le_sup_left,
        sup_le hIW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.1)),
        finrank_sup_span_singleton I hv.2⟩
  have hsum : V.card = Fintype.card { J : Submodule (ZMod 2) (PauliVec n) //
      I ≤ J ∧ J ≤ W ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 } *
      2 ^ Module.finrank (ZMod 2) I := by
    have hV : V.card = (Finset.univ : Finset { v : PauliVec n // v ∈ V }).card := by
      rw [Finset.card_univ, Fintype.card_coe]
    rw [hV, Finset.card_eq_sum_card_fiberwise (f := g) fun _ _ => Finset.mem_univ _]
    have hterm : ∀ J, (Finset.univ.filter fun v : { v : PauliVec n // v ∈ V } => g v = J).card =
        2 ^ Module.finrank (ZMod 2) I := fun J => by
      rw [← card_submodules_step_fiber J.property.1 J.property.2.1 J.property.2.2]
      refine Finset.card_bij (fun v _ => v.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨by simpa only [V, Finset.mem_filter, Finset.mem_univ, true_and] using v.property,
          congrArg Subtype.val hv⟩
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hv.2⟩, rfl⟩
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hle : Module.finrank (ZMod 2) I ≤ Module.finrank (ZMod 2) W := Submodule.finrank_mono hIW
  have hfact : 2 ^ Module.finrank (ZMod 2) W - 2 ^ Module.finrank (ZMod 2) I =
      (2 ^ (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) I) - 1) *
        2 ^ Module.finrank (ZMod 2) I := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hle]
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right (by positivity)
    (hsum.symm.trans ((card_sdiff_submodules hIW).trans hfact))

private lemma isIsotropic_of_le_sympOrth_of_finrank_succ {n : ℕ}
    {I J : Submodule (ZMod 2) (PauliVec n)} (hI : IsIsotropic I)
    (hIJ : I ≤ J) (hJW : J ≤ sympOrth I)
    (hdim : Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1) :
    IsIsotropic J := by
  have hne : ¬ J ≤ I := fun hJI => by
    have := Submodule.finrank_mono hJI; omega
  obtain ⟨v, hvJ, hvI⟩ : ∃ v ∈ J, v ∉ I := by
    by_contra hall; push Not at hall; exact hne hall
  have hJeq : I ⊔ Submodule.span (ZMod 2) ({v} : Set (PauliVec n)) = J :=
    sup_span_singleton_eq_of_mem hIJ hdim hvJ hvI
  rw [← hJeq, isIsotropic_iff]
  intro p hp q hq
  rcases Submodule.mem_sup.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
  rcases Submodule.mem_sup.mp hq with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hp₂ with ⟨cp, rfl⟩
  rcases Submodule.mem_span_singleton.mp hq₂ with ⟨cq, rfl⟩
  rw [pauliSymp_add_left, pauliSymp_add_right, pauliSymp_add_right,
    pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_smul_right, pauliSymp_smul_left,
    hI hp₁ q₁ hq₁, pauliSymp_comm p₁ v, hJW hvJ p₁ hp₁, hJW hvJ q₁ hq₁, pauliSymp_self]
  ring

open scoped Classical in
private lemma card_lagrangian_step_in_lagrangian {n m : ℕ}
    {I : Submodule (ZMod 2) (PauliVec n)} (hdim : Module.finrank (ZMod 2) I + (m + 1) = n)
    (L : { L : LagrangianSubspace n // I ≤ L.carrier }) :
    Nat.card { J : { J : Submodule (ZMod 2) (PauliVec n) //
        I ≤ J ∧ J ≤ sympOrth I ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 } //
        J.val ≤ L.val.carrier } = 2 ^ (m + 1) - 1 := by
  let A := { J : Submodule (ZMod 2) (PauliVec n) //
    I ≤ J ∧ J ≤ sympOrth I ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 }
  let C := { J : Submodule (ZMod 2) (PauliVec n) //
    I ≤ J ∧ J ≤ L.val.carrier ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 }
  have hC := card_submodules_step L.property
  rw [L.val.isLagrangian.2, show n - Module.finrank (ZMod 2) I = m + 1 by omega] at hC
  rw [← hC]
  refine Nat.card_congr
    { toFun := fun J => ⟨J.val.val, J.val.property.1, J.property, J.val.property.2.2⟩
      invFun := fun J =>
        have hJorth : J.val ≤ sympOrth I :=
          J.property.2.1.trans (L.val.isLagrangian.1.trans (sympOrth_antitone L.property))
        ⟨⟨J.val, J.property.1, hJorth, J.property.2.2⟩, J.property.2.1⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }

open scoped Classical in
private lemma card_isotropic_step_above {n m : ℕ} {I : Submodule (ZMod 2) (PauliVec n)}
    (hI : IsIsotropic I) (hdim : Module.finrank (ZMod 2) I + (m + 1) = n) :
    Nat.card { J : Submodule (ZMod 2) (PauliVec n) //
      I ≤ J ∧ J ≤ sympOrth I ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 } =
      (2 ^ (m + 1) - 1) * (2 ^ (m + 1) + 1) := by
  have h1 := card_submodules_step hI
  have hdimOrth := finrank_sympOrth_add_finrank I
  have hexp : Module.finrank (ZMod 2) (sympOrth I) - Module.finrank (ZMod 2) I = 2 * (m + 1) := by
    omega
  rw [h1, hexp, two_mul, pow_add]
  have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
  zify [hpos, show 1 ≤ 2 ^ (m + 1) * 2 ^ (m + 1) by nlinarith]
  ring

open scoped Classical in
private lemma card_lagrangian_containing_aux {n : ℕ} :
    ∀ d : ℕ, ∀ (I : Submodule (ZMod 2) (PauliVec n)),
      IsIsotropic I → Module.finrank (ZMod 2) I + d = n →
      Nat.card { L : LagrangianSubspace n // I ≤ L.carrier } = lagrangianCount d := by
  intro d
  induction d with
  | zero =>
    intro I hI hdim
    have huniq : Unique { L : LagrangianSubspace n // I ≤ L.carrier } :=
      { default := ⟨⟨I, ⟨hI, by omega⟩⟩, le_refl I⟩
        uniq := fun ⟨L, hIL⟩ => Subtype.ext <| LagrangianSubspace.ext <|
          (Submodule.eq_of_le_of_finrank_eq hIL (by rw [L.isLagrangian.2]; omega)).symm }
    rw [Nat.card_unique, lagrangianCount, Finset.range_zero, Finset.prod_empty]
  | succ m ih =>
    intro I hI hdim
    let A := { J : Submodule (ZMod 2) (PauliVec n) //
      I ≤ J ∧ J ≤ sympOrth I ∧ Module.finrank (ZMod 2) J = Module.finrank (ZMod 2) I + 1 }
    let B := { L : LagrangianSubspace n // I ≤ L.carrier }
    let _ : Fintype A := Fintype.ofFinite _
    let _ : Fintype B := Fintype.ofFinite _
    have hpair1 : (∑ L : B, (Finset.univ.filter fun J : A => J.val ≤ L.val.carrier).card) =
        Fintype.card B * (2 ^ (m + 1) - 1) := by
      have hterm : ∀ L : B,
          (Finset.univ.filter fun J : A => J.val ≤ L.val.carrier).card = 2 ^ (m + 1) - 1 := by
        intro L
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact card_lagrangian_step_in_lagrangian hdim L
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hpair2 : (∑ J : A, (Finset.univ.filter fun L : B => J.val ≤ L.val.carrier).card) =
        Fintype.card A * lagrangianCount m := by
      have hterm : ∀ J : A,
          (Finset.univ.filter fun L : B => J.val ≤ L.val.carrier).card = lagrangianCount m := by
        intro J
        have hJiso := isIsotropic_of_le_sympOrth_of_finrank_succ hI J.property.1 J.property.2.1
          J.property.2.2
        have hih := ih J.val hJiso (by rw [J.property.2.2]; omega)
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hih]
        exact Nat.card_congr
          { toFun := fun L => ⟨L.val.val, L.property⟩
            invFun := fun L => ⟨⟨L.val, J.property.1.trans L.property⟩, L.property⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hdouble : (∑ L : B, (Finset.univ.filter fun J : A => J.val ≤ L.val.carrier).card) =
        ∑ J : A, (Finset.univ.filter fun L : B => J.val ≤ L.val.carrier).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hA : Fintype.card A = (2 ^ (m + 1) - 1) * (2 ^ (m + 1) + 1) := by
      rw [← Nat.card_eq_fintype_card]; exact card_isotropic_step_above hI hdim
    have heq : Fintype.card B * (2 ^ (m + 1) - 1) =
        lagrangianCount (m + 1) * (2 ^ (m + 1) - 1) := by
      rw [← hpair1, hdouble, hpair2, hA, lagrangianCount_succ]; ring
    have hpos : 0 < 2 ^ (m + 1) - 1 := by
      have : 2 ≤ 2 ^ (m + 1) :=
        (by norm_num : 2 = 2 ^ 1).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    rw [Nat.card_eq_fintype_card]
    exact Nat.eq_of_mul_eq_mul_right hpos heq

/-- **Lagrangian Subspace Counting Above an Isotropic Subspace:** every `k`-dimensional isotropic
subspace `I ≤ PauliVec n` is contained in exactly `∏_{j=0}^{n-k-1} (2^{j+1} + 1)` Lagrangian
subspaces of `PauliVec n`. -/
theorem card_lagrangian_containing {n : ℕ} (I : Submodule (ZMod 2) (PauliVec n))
    (hI : IsIsotropic I) :
    Nat.card { L : LagrangianSubspace n // I ≤ L.carrier } =
      lagrangianCount (n - Module.finrank (ZMod 2) I) :=
  card_lagrangian_containing_aux (n - Module.finrank (ZMod 2) I) I hI
    (Nat.add_sub_of_le hI.finrank_le)

/-- Total number of Lagrangian subspaces of `PauliVec n` equals `∏_{j=0}^{n-1} (2^{j+1} + 1)`. -/
theorem card_lagrangianSubspace (n : ℕ) :
    Fintype.card (LagrangianSubspace n) = lagrangianCount n := by
  have hbot : IsIsotropic (⊥ : Submodule (ZMod 2) (PauliVec n)) := bot_le
  have h := card_lagrangian_containing (⊥ : Submodule (ZMod 2) (PauliVec n)) hbot
  rw [finrank_bot, Nat.sub_zero] at h
  let _ : Fintype { L : LagrangianSubspace n //
      (⊥ : Submodule (ZMod 2) (PauliVec n)) ≤ L.carrier } := Fintype.ofFinite _
  have heq : Fintype.card (LagrangianSubspace n) =
      Nat.card { L : LagrangianSubspace n //
        (⊥ : Submodule (ZMod 2) (PauliVec n)) ≤ L.carrier } := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun L => ⟨L, bot_le⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl }
  exact heq.trans h

private lemma isIsotropic_span_pair {n : ℕ} {a b : PauliVec n} (hcomm : pauliSymp a b = 0) :
    IsIsotropic (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) := by
  rw [isIsotropic_iff]
  intro p hp q hq
  rw [Submodule.mem_span_pair] at hp hq
  rcases hp with ⟨ca, cb, rfl⟩
  rcases hq with ⟨da, db, rfl⟩
  rw [pauliSymp_add_left, pauliSymp_add_right, pauliSymp_add_right,
    pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_smul_left, pauliSymp_smul_right,
    pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_smul_left, pauliSymp_smul_right,
    pauliSymp_self, pauliSymp_self, hcomm, pauliSymp_comm b a, hcomm]
  ring

open scoped Classical in
private lemma card_lagrangian_containing_pair {n : ℕ} (a b : PauliVec n)
    (hcomm : pauliSymp a b = 0) :
    (Finset.univ.filter fun L : LagrangianSubspace n => a ∈ L.carrier ∧ b ∈ L.carrier).card =
      lagrangianCount (n - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set _))) := by
  let I : Submodule (ZMod 2) (PauliVec n) := Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))
  have hcard := card_lagrangian_containing I (isIsotropic_span_pair hcomm)
  let _ : Fintype { L : LagrangianSubspace n // I ≤ L.carrier } := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  rw [← hcard]
  congr 1
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, Submodule.span_le,
    Set.pair_subset_iff, SetLike.mem_coe]

private lemma finrank_span_pair_cases {n : ℕ} (a b : PauliVec n) :
    (a = 0 ∧ b = 0 →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) = 0) ∧
    ((a ≠ 0 ∧ b = 0 ∨ a = 0 ∧ b ≠ 0 ∨ a ≠ 0 ∧ b = a) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) = 1) ∧
    (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n))) = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    rw [show ({0, 0} : Set (PauliVec n)) = {0} from Set.pair_eq_singleton 0,
      Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
  · intro h
    rcases h with ⟨ha, rfl⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩
    · rw [Set.pair_comm, Submodule.span_insert_zero, finrank_span_singleton ha]
    · rw [Submodule.span_insert_zero, finrank_span_singleton hb]
    · rw [Set.pair_eq_singleton, finrank_span_singleton ha]
  · rintro ⟨ha, hb, hab⟩
    have hnotmem : b ∉ Submodule.span (ZMod 2) ({a} : Set (PauliVec n)) := by
      intro hmem
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      rcases zmod2_cases c with rfl | rfl
      · rw [zero_smul] at hc; exact hb hc.symm
      · rw [one_smul] at hc; exact hab hc
    have hpair : Submodule.span (ZMod 2) ({a, b} : Set (PauliVec n)) =
        Submodule.span (ZMod 2) ({a} : Set (PauliVec n)) ⊔
          Submodule.span (ZMod 2) ({b} : Set (PauliVec n)) := by
      rw [Set.pair_comm, Submodule.span_insert, sup_comm]
    rw [hpair, finrank_sup_span_singleton _ hnotmem, finrank_span_singleton ha]

/-! ### Section 2: Exact Pauli multiplication phase and compatible sign maps -/

/-- Exact complex phase `β(p, q) ∈ {±1, ±i}` satisfying
`hermPauliOp p * hermPauliOp q = pauliMulPhase p q • hermPauliOp (p + q)`. -/
@[expose] noncomputable def pauliMulPhase {n : ℕ} (p q : PauliVec n) : ℂ :=
  Complex.I ^ yCount p * Complex.I ^ yCount q *
    (signVal ((toZModSpace (Fin n)).symm q.fst ⬝ᵥ (toZModSpace (Fin n)).symm p.snd) : ℂ) *
    (-Complex.I) ^ yCount (p + q)

/-- Exact multiplication law for `hermPauliOp`. -/
theorem hermPauliOp_mul {n : ℕ} (p q : PauliVec n) :
    hermPauliOp p * hermPauliOp q = pauliMulPhase p q • hermPauliOp (p + q) := by
  have hI : (-Complex.I) ^ yCount (p + q) * Complex.I ^ yCount (p + q) = 1 := by
    rw [← mul_pow]; simp only [neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  have hcore : pauliString ((toZModSpace (Fin n)).symm p.fst) ((toZModSpace (Fin n)).symm p.snd) *
      pauliString ((toZModSpace (Fin n)).symm q.fst) ((toZModSpace (Fin n)).symm q.snd) =
      (signVal ((toZModSpace (Fin n)).symm q.fst ⬝ᵥ (toZModSpace (Fin n)).symm p.snd) : ℂ) •
        pauliString ((toZModSpace (Fin n)).symm (p + q).fst)
          ((toZModSpace (Fin n)).symm (p + q).snd) := by
    ext y z
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_eq_single (y + (toZModSpace (Fin n)).symm p.fst)]
    · rw [pauliString_apply, pauliString_apply, pauliString_apply, ite_eq_left rfl,
        Prod.fst_add, Prod.snd_add, map_add, map_add]
      by_cases hz : z = y + ((toZModSpace (Fin n)).symm p.fst + (toZModSpace (Fin n)).symm q.fst)
      · have hz' : z = y + (toZModSpace (Fin n)).symm p.fst + (toZModSpace (Fin n)).symm q.fst := by
          rwa [add_assoc]
        rw [ite_eq_left hz, ite_eq_left hz', hz']
        simp only [add_dotProduct, dotProduct_add,
          dotProduct_comm ((toZModSpace (Fin n)).symm q.fst) ((toZModSpace (Fin n)).symm p.snd)]
        have hxor : ∀ a b : Bool, (signVal (a + b) : ℂ) = (signVal a : ℂ) * (signVal b : ℂ) :=
          fun a b => by exact_mod_cast signVal_xor a b
        have hsq : (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ
              (toZModSpace (Fin n)).symm q.fst) : ℂ) *
            (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ
              (toZModSpace (Fin n)).symm q.fst) : ℂ) = 1 := by
          exact_mod_cast signVal_mul_self _
        simp_rw [hxor]
        linear_combination -(signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ y) : ℂ) *
          (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ (toZModSpace (Fin n)).symm p.fst) : ℂ) *
          ((signVal ((toZModSpace (Fin n)).symm q.snd ⬝ᵥ y) : ℂ) *
            (signVal ((toZModSpace (Fin n)).symm q.snd ⬝ᵥ (toZModSpace (Fin n)).symm p.fst) : ℂ) *
            (signVal ((toZModSpace (Fin n)).symm q.snd ⬝ᵥ
              (toZModSpace (Fin n)).symm q.fst) : ℂ)) * hsq
      · have hz' : z ≠ y + (toZModSpace (Fin n)).symm p.fst + (toZModSpace (Fin n)).symm q.fst :=
          fun h => hz (by rwa [← add_assoc])
        rw [ite_eq_right hz, ite_eq_right hz', mul_zero, mul_zero]
    · intro w _ hw; rw [pauliString_apply, ite_eq_right hw, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hermPauliOp, hermPauliOp, hermPauliOp, pauliMulPhase, ← pauliString, ← pauliString,
    ← pauliString, Matrix.smul_mul, Matrix.mul_smul, hcore, smul_smul, smul_smul, smul_smul]
  congr 1
  linear_combination -(Complex.I ^ yCount p * Complex.I ^ yCount q *
    (signVal ((toZModSpace (Fin n)).symm q.fst ⬝ᵥ (toZModSpace (Fin n)).symm p.snd) : ℂ)) * hI

private lemma smul_hermPauliOp_inj {n : ℕ} {p : PauliVec n} {c d : ℂ}
    (h : c • hermPauliOp p = d • hermPauliOp p) : c = d :=
  sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right
    (hermPauliOp_ne_zero p))

/-- For commuting Paulis, `pauliMulPhase p q ∈ {1, -1}`. -/
theorem pauliMulPhase_eq_one_or_neg_one {n : ℕ} {p q : PauliVec n} (hcomm : pauliSymp p q = 0) :
    pauliMulPhase p q = 1 ∨ pauliMulPhase p q = -1 := by
  obtain ⟨c, _, hc, hmul⟩ := hermPauliOp_mul_exists_phase p q
  rw [smul_hermPauliOp_inj ((hermPauliOp_mul p q).symm.trans hmul)]
  exact hc hcomm

/-- For commuting Paulis, `pauliMulPhase p q ^ 2 = 1`. -/
theorem pauliMulPhase_mul_self {n : ℕ} {p q : PauliVec n} (hcomm : pauliSymp p q = 0) :
    pauliMulPhase p q * pauliMulPhase p q = 1 := by
  rcases pauliMulPhase_eq_one_or_neg_one hcomm with h | h <;> rw [h] <;> norm_num

/-- `pauliMulPhase 0 p = 1`. -/
@[simp] theorem pauliMulPhase_zero_left {n : ℕ} (p : PauliVec n) :
    pauliMulPhase 0 p = 1 := by
  apply smul_hermPauliOp_inj (p := 0 + p)
  rw [← hermPauliOp_mul, hermPauliOp_zero, Matrix.one_mul, zero_add, one_smul]

/-- `pauliMulPhase p 0 = 1`. -/
@[simp] theorem pauliMulPhase_zero_right {n : ℕ} (p : PauliVec n) :
    pauliMulPhase p 0 = 1 := by
  apply smul_hermPauliOp_inj (p := p + 0)
  rw [← hermPauliOp_mul, hermPauliOp_zero, Matrix.mul_one, add_zero, one_smul]

/-- `pauliMulPhase p p = 1`. -/
@[simp] theorem pauliMulPhase_self {n : ℕ} (p : PauliVec n) :
    pauliMulPhase p p = 1 := by
  apply smul_hermPauliOp_inj (p := p + p)
  rw [← hermPauliOp_mul, hermPauliOp_mul_self, pauliVec_add_self, hermPauliOp_zero, one_smul]

/-- Commutativity / anti-commutativity of `pauliMulPhase`. -/
theorem pauliMulPhase_comm {n : ℕ} (p q : PauliVec n) :
    pauliMulPhase p q = (if pauliSymp p q = 0 then (1 : ℂ) else -1) * pauliMulPhase q p := by
  apply smul_hermPauliOp_inj (p := p + q)
  rw [← hermPauliOp_mul, hermPauliOp_mul_comm_iff, hermPauliOp_mul, add_comm q p, smul_smul]

/-- 2-cocycle associativity law for `pauliMulPhase`. -/
theorem pauliMulPhase_cocycle {n : ℕ} (p q r : PauliVec n) :
    pauliMulPhase p q * pauliMulPhase (p + q) r = pauliMulPhase q r * pauliMulPhase p (q + r) := by
  apply smul_hermPauliOp_inj (p := p + q + r)
  have hL : (hermPauliOp p * hermPauliOp q) * hermPauliOp r =
      (pauliMulPhase p q * pauliMulPhase (p + q) r) • hermPauliOp (p + q + r) := by
    rw [hermPauliOp_mul p q, Matrix.smul_mul, hermPauliOp_mul (p + q) r, smul_smul]
  have hR : hermPauliOp p * (hermPauliOp q * hermPauliOp r) =
      (pauliMulPhase q r * pauliMulPhase p (q + r)) • hermPauliOp (p + q + r) := by
    rw [hermPauliOp_mul q r, Matrix.mul_smul, hermPauliOp_mul p (q + r), smul_smul, add_assoc]
  rw [← hL, ← hR, Matrix.mul_assoc]

/-- Compatible sign assignment `χ : S → Bool` (`(-1)^{χ(p)}`) on a subspace `S ≤ PauliVec n`,
satisfying `(-1)^{χ(p)} (-1)^{χ(q)} = pauliMulPhase p q * (-1)^{χ(p + q)}` for all `p, q ∈ S`. -/
@[ext]
structure CompatibleSign {n : ℕ} (S : Submodule (ZMod 2) (PauliVec n)) where
  /-- Sign bit `χ(p)` representing eigenvalue `(-1)^{χ(p)}` of `hermPauliOp p`. -/
  bit : S → Bool
  /-- Compatibility with Hermitian Pauli multiplication on `S`. -/
  mul_compat : ∀ p q : S,
    (signVal (bit p) : ℂ) * (signVal (bit q) : ℂ) =
      pauliMulPhase p.val q.val * (signVal (bit (p + q)) : ℂ)

/-- `CompatibleSign S` is finite for every subspace `S ≤ PauliVec n`. -/
noncomputable instance instFintypeCompatibleSign {n : ℕ} (S : Submodule (ZMod 2) (PauliVec n)) :
    Fintype (CompatibleSign S) :=
  have : Finite (CompatibleSign S) :=
    Finite.of_injective CompatibleSign.bit fun _ _ h => CompatibleSign.ext h
  Fintype.ofFinite _

/-- Every compatible sign map sends `0` to `false` (eigenvalue `+1`). -/
@[simp] theorem CompatibleSign.bit_zero {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (χ : CompatibleSign S) : χ.bit 0 = false := by
  have h := χ.mul_compat 0 0
  rw [ZeroMemClass.coe_zero, pauliMulPhase_zero_left, one_mul, add_zero] at h
  have hsq : (signVal (χ.bit 0) : ℂ) * (signVal (χ.bit 0) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (χ.bit 0)
  rw [hsq] at h
  cases hb : χ.bit 0
  · rfl
  · rw [hb, signVal_true, Complex.ofReal_neg, Complex.ofReal_one] at h
    exact absurd h (by norm_num)

private noncomputable def orderedPauliProd {n k : ℕ} (g : Fin k → PauliVec n)
    (v : Fin k → ZMod 2) : List (Fin k) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | i :: is => (if v i = 1 then hermPauliOp (g i) else 1) * orderedPauliProd g v is

private def orderedVecSum {n k : ℕ} (g : Fin k → PauliVec n)
    (v : Fin k → ZMod 2) : List (Fin k) → PauliVec n
  | [] => 0
  | i :: is => (if v i = 1 then g i else 0) + orderedVecSum g v is

private lemma orderedPauliProd_comm {n k : ℕ} {g : Fin k → PauliVec n}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (v : Fin k → ZMod 2) (l : List (Fin k))
    (hM : ∀ i, M * hermPauliOp (g i) = hermPauliOp (g i) * M) :
    M * orderedPauliProd g v l = orderedPauliProd g v l * M := by
  induction l with
  | nil => simp only [orderedPauliProd, Matrix.mul_one, Matrix.one_mul]
  | cons i is ih =>
    simp only [orderedPauliProd]
    have hi : M * (if v i = 1 then hermPauliOp (g i) else 1) =
        (if v i = 1 then hermPauliOp (g i) else 1) * M := by
      split_ifs
      · exact hM i
      · simp only [Matrix.mul_one, Matrix.one_mul]
    calc M * ((if v i = 1 then hermPauliOp (g i) else 1) * orderedPauliProd g v is)
        = (M * (if v i = 1 then hermPauliOp (g i) else 1)) * orderedPauliProd g v is := by
            rw [Matrix.mul_assoc]
      _ = (if v i = 1 then hermPauliOp (g i) else 1) * (M * orderedPauliProd g v is) := by
            rw [hi, Matrix.mul_assoc]
      _ = _ := by rw [ih, Matrix.mul_assoc]

private lemma orderedPauliProd_mul {n k : ℕ} {g : Fin k → PauliVec n}
    (hcomm : ∀ i j, pauliSymp (g i) (g j) = 0) (v w : Fin k → ZMod 2) (l : List (Fin k)) :
    orderedPauliProd g v l * orderedPauliProd g w l = orderedPauliProd g (v + w) l := by
  have hgcomm : ∀ i j, hermPauliOp (g i) * hermPauliOp (g j) =
      hermPauliOp (g j) * hermPauliOp (g i) := fun i j => by
    rw [hermPauliOp_mul_comm_iff, hcomm i j, ite_eq_left rfl, one_smul]
  induction l with
  | nil => simp only [orderedPauliProd, Matrix.mul_one]
  | cons i is ih =>
    simp only [orderedPauliProd]
    have hsw : orderedPauliProd g v is * (if w i = 1 then hermPauliOp (g i) else 1) =
        (if w i = 1 then hermPauliOp (g i) else 1) * orderedPauliProd g v is :=
      (orderedPauliProd_comm _ v is fun j => by
        split_ifs
        · exact hgcomm i j
        · simp only [Matrix.one_mul, Matrix.mul_one]).symm
    have hstep : (if v i = 1 then hermPauliOp (g i) else 1) *
        (if w i = 1 then hermPauliOp (g i) else 1) =
        if (v + w) i = 1 then hermPauliOp (g i) else 1 := by
      change (if v i = 1 then hermPauliOp (g i) else 1) *
          (if w i = 1 then hermPauliOp (g i) else 1) =
          if v i + w i = 1 then hermPauliOp (g i) else 1
      rcases zmod2_cases (v i) with hv | hv <;> rcases zmod2_cases (w i) with hw | hw <;>
        rw [hv, hw] <;>
        simp only [zero_ne_one, ↓reduceIte, Matrix.one_mul, Matrix.mul_one, hermPauliOp_mul_self,
          add_zero, zero_add, show (1 : ZMod 2) + 1 = 0 by decide]
    calc (if v i = 1 then hermPauliOp (g i) else 1) * orderedPauliProd g v is *
            ((if w i = 1 then hermPauliOp (g i) else 1) * orderedPauliProd g w is)
        = (if v i = 1 then hermPauliOp (g i) else 1) *
            (orderedPauliProd g v is * (if w i = 1 then hermPauliOp (g i) else 1)) *
            orderedPauliProd g w is := by noncomm_ring
      _ = ((if v i = 1 then hermPauliOp (g i) else 1) *
            (if w i = 1 then hermPauliOp (g i) else 1)) *
            (orderedPauliProd g v is * orderedPauliProd g w is) := by rw [hsw]; noncomm_ring
      _ = _ := by rw [hstep, ih]

private lemma orderedPauliProd_eq_sign_smul {n k : ℕ} {g : Fin k → PauliVec n}
    (hcomm : ∀ i j, pauliSymp (g i) (g j) = 0) (v : Fin k → ZMod 2) (l : List (Fin k)) :
    ∃ s : Bool, orderedPauliProd g v l = (signVal s : ℂ) • hermPauliOp (orderedVecSum g v l) := by
  have horth : ∀ i, ∀ l' : List (Fin k), pauliSymp (g i) (orderedVecSum g v l') = 0 := by
    intro i l'
    induction l' with
    | nil =>
      change pauliSymp (g i) 0 = 0
      simpa only [zero_smul, zero_mul] using pauliSymp_smul_right (0 : ZMod 2) (g i) (g i)
    | cons j js ih =>
      simp only [orderedVecSum, pauliSymp_add_right, ih, add_zero]
      split_ifs
      · exact hcomm i j
      · simpa only [zero_smul, zero_mul] using pauliSymp_smul_right (0 : ZMod 2) (g i) (g i)
  induction l with
  | nil =>
    exact ⟨false, by
      simp only [orderedPauliProd, orderedVecSum, signVal_false, Complex.ofReal_one, one_smul,
        hermPauliOp_zero]⟩
  | cons i is ih =>
    rcases ih with ⟨s, hs⟩
    simp only [orderedPauliProd, orderedVecSum]
    split_ifs with hvi
    · rw [hs, Matrix.mul_smul, hermPauliOp_mul, smul_smul]
      rcases pauliMulPhase_eq_one_or_neg_one (horth i is) with hβ | hβ
      · exact ⟨s, by rw [hβ, mul_one]⟩
      · exact ⟨!s, by rw [hβ, signVal_not, Complex.ofReal_neg, mul_neg, mul_one]⟩
    · exact ⟨s, by rw [Matrix.one_mul, zero_add, hs]⟩

private lemma orderedVecSum_finRange {n k : ℕ} (g : Fin k → PauliVec n) (v : Fin k → ZMod 2) :
    orderedVecSum g v (List.finRange k) = ∑ i : Fin k, v i • g i := by
  have haux : ∀ l : List (Fin k), orderedVecSum g v l = (l.map fun i => v i • g i).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [orderedVecSum, List.map_cons, List.sum_cons, ih]
      congr 1
      rcases zmod2_cases (v i) with h | h <;> rw [h]
      · simp only [zero_ne_one, ↓reduceIte, zero_smul]
      · simp only [↓reduceIte, one_smul]
  rw [haux, Fin.sum_univ_def]

/-- Every isotropic subspace `S ≤ PauliVec n` admits at least one compatible sign assignment. -/
theorem exists_compatibleSign {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (hS : IsIsotropic S) : Nonempty (CompatibleSign S) := by
  let k := Module.finrank (ZMod 2) S
  let b : Module.Basis (Fin k) (ZMod 2) S := Module.finBasis (ZMod 2) S
  let g : Fin k → PauliVec n := fun i => (b i).val
  have hcomm : ∀ i j, pauliSymp (g i) (g j) = 0 :=
    fun i j => hS (b i).property (b j).val (b j).property
  have hsum : ∀ p : S, orderedVecSum g (b.repr p) (List.finRange k) = p.val := fun p => by
    rw [orderedVecSum_finRange]
    have hval := congrArg Subtype.val (b.sum_repr p)
    simpa only [Submodule.coe_sum, SetLike.val_smul, g] using hval
  let s : S → Bool := fun p =>
    Classical.choose (orderedPauliProd_eq_sign_smul hcomm (b.repr p) (List.finRange k))
  have hs : ∀ p : S, orderedPauliProd g (b.repr p) (List.finRange k) =
      (signVal (s p) : ℂ) • hermPauliOp p.val := fun p => by
    have h : orderedPauliProd g (b.repr p) (List.finRange k) =
        (signVal (s p) : ℂ) • hermPauliOp (orderedVecSum g (b.repr p) (List.finRange k)) :=
      Classical.choose_spec (orderedPauliProd_eq_sign_smul hcomm (b.repr p) (List.finRange k))
    rwa [hsum p] at h
  refine ⟨⟨s, fun p q => ?_⟩⟩
  have hprod := orderedPauliProd_mul hcomm (b.repr p) (b.repr q) (List.finRange k)
  have hrepr : (fun i => b.repr p i) + (fun i => b.repr q i) = fun i => b.repr (p + q) i := by
    funext i; simp only [Pi.add_apply, map_add, Finsupp.add_apply]
  rw [hrepr, hs p, hs q, hs (p + q), Matrix.smul_mul, Matrix.mul_smul, hermPauliOp_mul,
    smul_smul, smul_smul] at hprod
  have hsc := smul_hermPauliOp_inj hprod
  have hβ2 := pauliMulPhase_mul_self (hS p.property q.val q.property)
  linear_combination (signVal (s p) : ℂ) * (signVal (s q) : ℂ) * (-hβ2) +
    pauliMulPhase p.val q.val * hsc

/-- Twisting a compatible sign map by a `ZMod 2`-linear functional `φ : S →ₗ[ZMod 2] ZMod 2`. -/
@[expose] def CompatibleSign.twist {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (φ : Module.Dual (ZMod 2) S) (χ : CompatibleSign S) : CompatibleSign S where
  bit p := xor (decide (φ p ≠ 0)) (χ.bit p)
  mul_compat p q := by
    have hadd : decide (φ (p + q) ≠ 0) = xor (decide (φ p ≠ 0)) (decide (φ q ≠ 0)) := by
      rw [map_add]
      rcases zmod2_cases (φ p) with ha | ha <;> rcases zmod2_cases (φ q) with hb | hb <;>
        rw [ha, hb] <;> decide
    have hmul := χ.mul_compat p q
    push_cast [signVal_xor, hadd]
    linear_combination (signVal (decide (φ p ≠ 0)) : ℂ) * (signVal (decide (φ q ≠ 0)) : ℂ) * hmul

private lemma compatibleSign_ratio_add {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (χ χ₀ : CompatibleSign S) (p q : S) :
    (if xor (χ.bit (p + q)) (χ₀.bit (p + q)) then (1 : ZMod 2) else 0) =
      (if xor (χ.bit p) (χ₀.bit p) then 1 else 0) +
        (if xor (χ.bit q) (χ₀.bit q) then 1 else 0) := by
  have h1 := χ.mul_compat p q
  have h0 := χ₀.mul_compat p q
  have hβne : pauliMulPhase p.val q.val ≠ 0 := by
    intro h0'
    have hne : (signVal (χ₀.bit p) : ℂ) * (signVal (χ₀.bit q) : ℂ) ≠ 0 := by
      cases χ₀.bit p <;> cases χ₀.bit q <;> norm_num
    rw [h0', zero_mul] at h0; exact hne h0
  have hsq : ∀ b : Bool, (signVal b : ℂ) * (signVal b : ℂ) = 1 := fun b => by
    exact_mod_cast signVal_mul_self b
  have hratio : ((signVal (χ.bit p) : ℂ) * (signVal (χ₀.bit p) : ℂ)) *
      ((signVal (χ.bit q) : ℂ) * (signVal (χ₀.bit q) : ℂ)) =
      (signVal (χ.bit (p + q)) : ℂ) * (signVal (χ₀.bit (p + q)) : ℂ) := by
    apply mul_left_cancel₀ hβne
    have hp0 := hsq (χ₀.bit p); have hq0 := hsq (χ₀.bit q); have hpq0 := hsq (χ₀.bit (p + q))
    linear_combination
      (signVal (χ₀.bit p) : ℂ) * (signVal (χ₀.bit q) : ℂ) * (signVal (χ₀.bit (p + q)) : ℂ) *
        (pauliMulPhase p.val q.val * (signVal (χ₀.bit (p + q)) : ℂ) * h1 -
         pauliMulPhase p.val q.val * (signVal (χ.bit (p + q)) : ℂ) * h0) -
      pauliMulPhase p.val q.val * (signVal (χ.bit p) : ℂ) * (signVal (χ.bit q) : ℂ) *
        (signVal (χ₀.bit p) : ℂ) * (signVal (χ₀.bit q) : ℂ) * hpq0 +
      pauliMulPhase p.val q.val * (signVal (χ.bit (p + q)) : ℂ) *
        (signVal (χ₀.bit (p + q)) : ℂ) * ((signVal (χ₀.bit p) : ℂ) ^ 2 * hq0 + hp0)
  revert hratio
  cases χ.bit p <;> cases χ₀.bit p <;> cases χ.bit q <;> cases χ₀.bit q <;>
    cases χ.bit (p + q) <;> cases χ₀.bit (p + q) <;>
    intro h <;> first | decide | (exfalso; norm_num at h)

private noncomputable def dual_equiv_compatibleSign {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (χ₀ : CompatibleSign S) :
    Module.Dual (ZMod 2) S ≃ CompatibleSign S where
  toFun φ := χ₀.twist φ
  invFun χ :=
    { toFun := fun p => if xor (χ.bit p) (χ₀.bit p) then 1 else 0
      map_add' := compatibleSign_ratio_add χ χ₀
      map_smul' := fun c p => by
        rcases zmod2_cases c with rfl | rfl
        · simp only [zero_smul, CompatibleSign.bit_zero, Bool.xor_self, Bool.false_eq_true,
            ↓reduceIte, RingHom.id_apply, smul_eq_mul, zero_mul]
        · simp only [one_smul, RingHom.id_apply, smul_eq_mul, one_mul] }
  left_inv φ := by
    apply LinearMap.ext; intro p
    change (if xor (xor (decide (φ p ≠ 0)) (χ₀.bit p)) (χ₀.bit p) then (1 : ZMod 2) else 0) = φ p
    rcases zmod2_cases (φ p) with ha | ha <;> rw [ha] <;> cases χ₀.bit p <;> decide
  right_inv χ := by
    apply CompatibleSign.ext; funext p
    change xor (decide ((if xor (χ.bit p) (χ₀.bit p) then (1 : ZMod 2) else 0) ≠ 0))
      (χ₀.bit p) = χ.bit p
    cases χ.bit p <;> cases χ₀.bit p <;> decide

/-- Every isotropic subspace `S ≤ PauliVec n` has exactly `2^(finrank S)` compatible sign maps. -/
theorem card_compatibleSign {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)} (hS : IsIsotropic S) :
    Fintype.card (CompatibleSign S) = 2 ^ Module.finrank (ZMod 2) S := by
  obtain ⟨χ₀⟩ := exists_compatibleSign hS
  have : Finite (Module.Dual (ZMod 2) S) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual (ZMod 2) S) := Fintype.ofFinite _
  rw [← Fintype.card_congr (dual_equiv_compatibleSign χ₀), ← Nat.card_eq_fintype_card,
    natCard_eq_two_pow_finrank, Subspace.dual_finrank_eq]

/-- **Character Orthogonality on Compatible Signs:** averaging `(-1)^{χ(p)}` over all compatible
sign maps on an isotropic subspace `S` gives `2^(dim S)` for `p = 0` and `0` for `p ≠ 0`. -/
theorem sum_compatibleSign_single {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (hS : IsIsotropic S) (p : S) :
    (∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ)) =
      if p = 0 then (2 ^ Module.finrank (ZMod 2) S : ℂ) else 0 := by
  obtain ⟨χ₀⟩ := exists_compatibleSign hS
  by_cases hp : p = 0
  · subst hp
    simp only [CompatibleSign.bit_zero, signVal_false, Complex.ofReal_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, card_compatibleSign hS, ↓reduceIte, Nat.cast_pow,
      Nat.cast_ofNat]
  · rw [ite_eq_right hp]
    let b : Module.Basis (Fin (Module.finrank (ZMod 2) S)) (ZMod 2) S := Module.finBasis (ZMod 2) S
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, b.repr p i₀ = 1 := by
      by_contra hall; push Not at hall
      have h0 : b.repr p = 0 := Finsupp.ext fun i => by
        rcases zmod2_cases (b.repr p i) with hc | hc
        · exact hc
        · exact absurd hc (hall i)
      exact hp (b.repr.injective (h0.trans (map_zero b.repr).symm))
    let φ₁ : Module.Dual (ZMod 2) S := b.coord i₀
    let e : CompatibleSign S ≃ CompatibleSign S :=
      (dual_equiv_compatibleSign χ₀).symm.trans
        ((Equiv.addLeft φ₁).trans (dual_equiv_compatibleSign χ₀))
    have hflip : ∀ χ : CompatibleSign S,
        (signVal ((e χ).bit p) : ℂ) = -(signVal (χ.bit p) : ℂ) := by
      intro χ
      obtain ⟨φ, rfl⟩ := (dual_equiv_compatibleSign χ₀).surjective χ
      have he : e (dual_equiv_compatibleSign χ₀ φ) = dual_equiv_compatibleSign χ₀ (φ₁ + φ) := by
        simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
      rw [he]
      change (signVal (xor (decide ((φ₁ + φ) p ≠ 0)) (χ₀.bit p)) : ℂ) =
        -(signVal (xor (decide (φ p ≠ 0)) (χ₀.bit p)) : ℂ)
      rw [LinearMap.add_apply]
      have hφ₁ : φ₁ p = 1 := hi₀
      rw [hφ₁]
      rcases zmod2_cases (φ p) with ha | ha <;> rw [ha]
      · cases χ₀.bit p <;> norm_num
      · rw [show (1 : ZMod 2) + 1 = 0 by decide]; cases χ₀.bit p <;> norm_num
    have hneg : (∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ)) =
        -(∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ)) := by
      calc (∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ))
          = ∑ χ : CompatibleSign S, (signVal ((e χ).bit p) : ℂ) :=
              (Fintype.sum_equiv e _ _ fun _ => rfl).symm
        _ = ∑ χ : CompatibleSign S, -(signVal (χ.bit p) : ℂ) :=
              Finset.sum_congr rfl fun χ _ => hflip χ
        _ = -(∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ)) := by rw [Finset.sum_neg_distrib]
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * (∑ χ : CompatibleSign S, (signVal (χ.bit p) : ℂ)) = 0)).resolve_left (by norm_num)

/-- **Third-Order Character Orthogonality on Compatible Signs:** summing
`(-1)^{χ(a) + χ(b) + χ(c)}` over all `χ : CompatibleSign S` keeps only `c = a + b`, with exact
weight `2^(dim S) * pauliMulPhase a b`. -/
theorem sum_compatibleSign_triple {n : ℕ} {S : Submodule (ZMod 2) (PauliVec n)}
    (hS : IsIsotropic S) (a b c : S) :
    (∑ χ : CompatibleSign S,
        (signVal (χ.bit a) : ℂ) * (signVal (χ.bit b) : ℂ) * (signVal (χ.bit c) : ℂ)) =
      if c = a + b then (2 ^ Module.finrank (ZMod 2) S : ℂ) * pauliMulPhase a.val b.val else 0 := by
  have hterm : ∀ χ : CompatibleSign S,
      (signVal (χ.bit a) : ℂ) * (signVal (χ.bit b) : ℂ) * (signVal (χ.bit c) : ℂ) =
        (pauliMulPhase a.val b.val * pauliMulPhase (a + b).val c.val) *
          (signVal (χ.bit (a + b + c)) : ℂ) := fun χ => by
    rw [χ.mul_compat a b, mul_assoc, χ.mul_compat (a + b) c]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_compatibleSign_single hS (a + b + c)]
  have hiff : a + b + c = 0 ↔ c = a + b := by
    constructor <;> intro h
    · apply Subtype.ext
      have := congrArg (· + (a + b).val) (congrArg Subtype.val h)
      change (a + b).val + c.val + (a + b).val = 0 + (a + b).val at this
      rwa [zero_add, add_comm (a + b).val c.val, pauliVec_add_cancel_right] at this
    · subst h; exact Subtype.ext (pauliVec_add_self (a + b).val)
  by_cases hcab : c = a + b
  · rw [ite_eq_left hcab, ite_eq_left (hiff.mpr hcab), hcab, pauliMulPhase_self, mul_one, mul_comm]
  · rw [ite_eq_right hcab, ite_eq_right (mt hiff.mp hcab), mul_zero]

/-- Label indexing all `n`-qubit stabilizer states up to global phase: a Lagrangian subspace
together with a compatible sign assignment. -/
@[ext]
structure UnitStabilizerLabel (n : ℕ) where
  /-- The Lagrangian stabilizer subspace `S ≤ PauliVec n`. -/
  lagrangian : LagrangianSubspace n
  /-- The compatible sign assignment on `lagrangian.carrier`. -/
  sign : CompatibleSign lagrangian.carrier

private def unitStabilizerLabelEquivSigma (n : ℕ) :
    UnitStabilizerLabel n ≃ Σ L : LagrangianSubspace n, CompatibleSign L.carrier where
  toFun s := ⟨s.lagrangian, s.sign⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `UnitStabilizerLabel n` is finite for every `n : ℕ`. -/
noncomputable instance instFintypeUnitStabilizerLabel (n : ℕ) :
    Fintype (UnitStabilizerLabel n) :=
  have : Finite (UnitStabilizerLabel n) :=
    Finite.of_injective
      (fun s : UnitStabilizerLabel n =>
        (⟨s.lagrangian, s.sign⟩ : Σ L : LagrangianSubspace n, CompatibleSign L.carrier))
      (fun a b h => by cases a; cases b; cases h; rfl)
  Fintype.ofFinite _

/-- **Exact Stabilizer State Count:** there are `2^n ∏_{j=0}^{n-1} (2^{j+1} + 1)` distinct
`n`-qubit stabilizer states up to global phase (`1, 6, 60, 1080, ...` for `n = 0, 1, 2, 3, ...`). -/
theorem stabilizerStates_card (n : ℕ) :
    Fintype.card (UnitStabilizerLabel n) = 2 ^ n * ∏ j ∈ Finset.range n, (2 ^ (j + 1) + 1) := by
  rw [Fintype.card_congr (unitStabilizerLabelEquivSigma n), Fintype.card_sigma]
  have hterm : ∀ L : LagrangianSubspace n, Fintype.card (CompatibleSign L.carrier) = 2 ^ n :=
    fun L => by rw [card_compatibleSign L.isLagrangian.1, L.isLagrangian.2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_lagrangianSubspace,
    lagrangianCount, mul_comm]

/-- `UnitStabilizerLabel n` has strictly positive cardinality for all `n : ℕ`. -/
theorem stabilizerStates_card_pos (n : ℕ) : 0 < Fintype.card (UnitStabilizerLabel n) := by
  rw [stabilizerStates_card]
  exact Nat.mul_pos (by positivity) (lagrangianCount_pos n)

/-! ### Section 3: Stabilizer projectors and unit state vector extraction -/

/-- Signed indicator `(-1)^{χ(p)}` if `p ∈ L.lagrangian.carrier`, else `0`. -/
@[expose] noncomputable def stabilizerCoeff {n : ℕ} (L : UnitStabilizerLabel n)
    (p : PauliVec n) : ℂ :=
  @dite _ (p ∈ L.lagrangian.carrier) (Classical.dec _)
    (fun hp => (signVal (L.sign.bit ⟨p, hp⟩) : ℂ))
    (fun _ => 0)

/-- Value of `stabilizerCoeff L p` when `p ∈ L.lagrangian.carrier`. -/
theorem stabilizerCoeff_of_mem {n : ℕ} (L : UnitStabilizerLabel n) {p : PauliVec n}
    (hp : p ∈ L.lagrangian.carrier) :
    stabilizerCoeff L p = (signVal (L.sign.bit ⟨p, hp⟩) : ℂ) :=
  dite_eq_left hp

/-- Value of `stabilizerCoeff L p` when `p ∉ L.lagrangian.carrier`. -/
theorem stabilizerCoeff_of_notMem {n : ℕ} (L : UnitStabilizerLabel n) {p : PauliVec n}
    (hp : p ∉ L.lagrangian.carrier) :
    stabilizerCoeff L p = 0 :=
  dite_eq_right hp

/-- The rank-1 stabilizer projector `P_L = 2^{-n} ∑_{p ∈ S} (-1)^{χ(p)} hermPauliOp p`. -/
@[expose] noncomputable def stabilizerProjector {n : ℕ} (L : UnitStabilizerLabel n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n, stabilizerCoeff L p • hermPauliOp p

/-- Trace of `hermPauliOp p`: equals `2^n` for `p = 0` and `0` for `p ≠ 0`. -/
theorem trace_hermPauliOp {n : ℕ} (p : PauliVec n) :
    (hermPauliOp p).trace = if p = 0 then (2 ^ n : ℂ) else 0 := by
  by_cases hp : p = 0
  · subst hp
    rw [ite_eq_left rfl, hermPauliOp_zero, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hp]
    obtain ⟨q, hq⟩ : ∃ q : PauliVec n, pauliSymp p q ≠ 0 := by
      by_contra hall; push Not at hall; exact hp (pauliSymp_nondeg hall)
    have hanti := hermPauliOp_mul_comm_iff p q
    rw [ite_eq_right hq] at hanti
    have hneg : (hermPauliOp p).trace = -(hermPauliOp p).trace := by
      calc (hermPauliOp p).trace
          = ((hermPauliOp p * hermPauliOp q) * hermPauliOp q).trace := by
              rw [Matrix.mul_assoc, hermPauliOp_mul_self, Matrix.mul_one]
        _ = ((-1 : ℂ) • (hermPauliOp q * hermPauliOp p * hermPauliOp q)).trace := by
              rw [hanti, Matrix.smul_mul]
        _ = -(hermPauliOp q * hermPauliOp q * hermPauliOp p).trace := by
              rw [Matrix.trace_smul, smul_eq_mul, neg_one_mul, Matrix.trace_mul_cycle,
                Matrix.mul_assoc]
        _ = -(hermPauliOp p).trace := by rw [hermPauliOp_mul_self, Matrix.one_mul]
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * (hermPauliOp p).trace = 0)).resolve_left (by norm_num)

/-- Every `stabilizerProjector L` is Hermitian. -/
theorem stabilizerProjector_isHermitian {n : ℕ} (L : UnitStabilizerLabel n) :
    (stabilizerProjector L).IsHermitian := by
  rw [Matrix.IsHermitian, stabilizerProjector, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  have h2 : star ((2 ^ n : ℂ)⁻¹) = (2 ^ n : ℂ)⁻¹ := by
    rw [star_inv₀, star_pow, Complex.star_def, map_ofNat]
  rw [h2]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_smul, (hermPauliOp_isHermitian p).eq]
  congr 1
  by_cases hp : p ∈ L.lagrangian.carrier
  · rw [stabilizerCoeff_of_mem L hp, Complex.star_def, Complex.conj_ofReal]
  · rw [stabilizerCoeff_of_notMem L hp, star_zero]

/-- Every `stabilizerProjector L` has trace `1`. -/
theorem trace_stabilizerProjector {n : ℕ} (L : UnitStabilizerLabel n) :
    (stabilizerProjector L).trace = 1 := by
  rw [stabilizerProjector, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have hsum : (∑ p : PauliVec n, (stabilizerCoeff L p • hermPauliOp p).trace) = (2 ^ n : ℂ) := by
    rw [Finset.sum_eq_single (0 : PauliVec n)]
    · rw [Matrix.trace_smul, trace_hermPauliOp, ite_eq_left rfl,
        stabilizerCoeff_of_mem L L.lagrangian.carrier.zero_mem]
      change (signVal (L.sign.bit 0) : ℂ) * (2 ^ n : ℂ) = (2 ^ n : ℂ)
      rw [CompatibleSign.bit_zero, signVal_false, Complex.ofReal_one, one_mul]
    · intro p _ hp; rw [Matrix.trace_smul, trace_hermPauliOp, ite_eq_right hp, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, inv_mul_cancel₀ (by positivity)]

open scoped Classical in
private lemma stabilizerCoeff_mul_phase {n : ℕ} (L : UnitStabilizerLabel n) (p q : PauliVec n) :
    stabilizerCoeff L p * (stabilizerCoeff L q * pauliMulPhase p q) =
      if p ∈ L.lagrangian.carrier then stabilizerCoeff L (p + q) else 0 := by
  by_cases hp : p ∈ L.lagrangian.carrier
  · rw [ite_eq_left hp]
    by_cases hq : q ∈ L.lagrangian.carrier
    · have hpq : p + q ∈ L.lagrangian.carrier := L.lagrangian.carrier.add_mem hp hq
      rw [stabilizerCoeff_of_mem L hp, stabilizerCoeff_of_mem L hq, stabilizerCoeff_of_mem L hpq]
      have hc := L.sign.mul_compat ⟨p, hp⟩ ⟨q, hq⟩
      have hβ2 := pauliMulPhase_mul_self (L.lagrangian.isLagrangian.1 hp q hq)
      linear_combination pauliMulPhase p q * hc +
        (signVal (L.sign.bit ⟨p + q, hpq⟩) : ℂ) * hβ2
    · have hpq : p + q ∉ L.lagrangian.carrier := fun h => hq (by
        have := L.lagrangian.carrier.add_mem hp h
        rwa [← add_assoc, pauliVec_add_self, zero_add] at this)
      rw [stabilizerCoeff_of_notMem L hq, stabilizerCoeff_of_notMem L hpq, zero_mul, mul_zero]
  · rw [ite_eq_right hp, stabilizerCoeff_of_notMem L hp, zero_mul]

open scoped Classical in
/-- Every `stabilizerProjector L` is idempotent: `P_L * P_L = P_L`. -/
theorem stabilizerProjector_mul_self {n : ℕ} (L : UnitStabilizerLabel n) :
    stabilizerProjector L * stabilizerProjector L = stabilizerProjector L := by
  let S := L.lagrangian.carrier
  have hcardS : ((Finset.univ.filter fun p : PauliVec n => p ∈ S).card : ℂ) = (2 ^ n : ℂ) := by
    have h1 := natCard_eq_two_pow_finrank S
    rw [L.lagrangian.isLagrangian.2, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact_mod_cast h1
  rw [stabilizerProjector, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
  have hmul : (∑ p : PauliVec n, (stabilizerCoeff L p • hermPauliOp p) *
        ∑ q : PauliVec n, stabilizerCoeff L q • hermPauliOp q) =
      (2 ^ n : ℂ) • ∑ r : PauliVec n, stabilizerCoeff L r • hermPauliOp r := by
    simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hermPauliOp_mul, smul_smul,
      stabilizerCoeff_mul_phase]
    have hreidx : ∀ p : PauliVec n,
        (∑ q : PauliVec n,
          (if p ∈ L.lagrangian.carrier then stabilizerCoeff L (p + q) else 0) •
            hermPauliOp (p + q)) =
          ∑ r : PauliVec n,
            (if p ∈ L.lagrangian.carrier then stabilizerCoeff L r else 0) • hermPauliOp r :=
      fun p => Fintype.sum_equiv (Equiv.addLeft p) _ _ fun _ => rfl
    simp_rw [hreidx]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_smul, smul_smul]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcardS]
  rw [hmul, smul_smul]
  have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
  congr 1
  field_simp [h2ne]

private lemma diag_re_eq_sum_norm_sq {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hH : P.IsHermitian) (hidem : P * P = P) (x : ι) :
    (P x x).re = ∑ y : ι, ‖P y x‖ ^ 2 := by
  have hxx : P x x = ∑ y : ι, (‖P y x‖ ^ 2 : ℂ) := by
    calc P x x = (P * P) x x := by rw [hidem]
      _ = ∑ y : ι, P x y * P y x := Matrix.mul_apply
      _ = ∑ y : ι, star (P y x) * P y x := Finset.sum_congr rfl fun y _ => by
            have := congrFun (congrFun hH.eq x) y
            rw [Matrix.conjTranspose_apply] at this; rw [← this]
      _ = ∑ y : ι, (‖P y x‖ ^ 2 : ℂ) := Finset.sum_congr rfl fun y _ => by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; rfl
  rw [hxx, Complex.re_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Every `stabilizerProjector L` has a strictly positive diagonal entry. -/
theorem exists_stabilizerProjector_diag_pos {n : ℕ} (L : UnitStabilizerLabel n) :
    ∃ x : Fin n → Bool, 0 < (stabilizerProjector L x x).re := by
  have hsum : (∑ x : Fin n → Bool, (stabilizerProjector L x x).re) = 1 := by
    rw [← Complex.re_sum]
    have htr := congrArg Complex.re (trace_stabilizerProjector L)
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.one_re] using htr
  by_contra hall
  push Not at hall
  have hle : (∑ x : Fin n → Bool, (stabilizerProjector L x x).re) ≤ 0 :=
    Finset.sum_nonpos fun x _ => hall x
  linarith

/-- Unit stabilizer state vector `|ψ_L⟩ ∈ Qubits n` extracted from the rank-1 projector
`stabilizerProjector L` via a positive diagonal column. -/
@[expose] noncomputable def stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n) :
    EuclideanSpace ℂ (Fin n → Bool) :=
  let x₀ := Classical.choose (exists_stabilizerProjector_diag_pos L)
  WithLp.toLp 2 fun y =>
    stabilizerProjector L y x₀ / ((Real.sqrt (stabilizerProjector L x₀ x₀).re : ℝ) : ℂ)

/-- Every extracted stabilizer vector `stabilizerVec L` has unit Euclidean norm. -/
theorem norm_stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n) :
    ‖stabilizerVec L‖ = 1 := by
  set x₀ := Classical.choose (exists_stabilizerProjector_diag_pos L)
  have hpos : 0 < (stabilizerProjector L x₀ x₀).re :=
    Classical.choose_spec (exists_stabilizerProjector_diag_pos L)
  have hsq : ‖stabilizerVec L‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ y : Fin n → Bool,
        ‖(stabilizerVec L).ofLp y‖ ^ 2 =
          ‖stabilizerProjector L y x₀‖ ^ 2 / (stabilizerProjector L x₀ x₀).re := fun y => by
      change ‖stabilizerProjector L y x₀ /
          ((Real.sqrt (stabilizerProjector L x₀ x₀).re : ℝ) : ℂ)‖ ^ 2 = _
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt (le_of_lt hpos)]
    simp_rw [hterm, ← Finset.sum_div,
      ← diag_re_eq_sum_norm_sq (stabilizerProjector_isHermitian L)
        (stabilizerProjector_mul_self L) x₀]
    exact div_self (ne_of_gt hpos)
  nlinarith [norm_nonneg (stabilizerVec L)]

private lemma pureState_eq_of_rankOne_projector {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hidem : P * P = P) (htr : P.trace = 1)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (habs : P * pureState ψ = pureState ψ) :
    pureState ψ = P := by
  let Q : Matrix ι ι ℂ := P - pureState ψ
  have hψH : (pureState ψ).IsHermitian := (posSemidef_pureState ψ).isHermitian
  have hQH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hH.eq, hψH.eq]
  have habsR : pureState ψ * P = pureState ψ := by
    have h := congrArg Matrix.conjTranspose habs
    rwa [Matrix.conjTranspose_mul, hH.eq, hψH.eq] at h
  have hQidem : Q * Q = Q := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hidem, habs, habsR,
      pureState_mul_self_of_norm_eq_one ψ hψ]
    abel
  have hQtr : Q.trace = 0 := by
    rw [Matrix.trace_sub, htr, (isDensityMatrix_pureState hψ).trace_eq_one, sub_self]
  have hsum0 : (∑ x : ι, ∑ y : ι, ‖Q y x‖ ^ 2) = 0 := by
    have hdiag := fun x => diag_re_eq_sum_norm_sq hQH hQidem x
    simp_rw [← hdiag, ← Complex.re_sum]
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.zero_re] using congrArg Complex.re hQtr
  have hQzero : Q = 0 := by
    ext y x
    have hx0 : (∑ y' : ι, ‖Q y' x‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum0 x (Finset.mem_univ x)
    have hy0 : ‖Q y x‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hx0 y (Finset.mem_univ y)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
  exact (sub_eq_zero.mp hQzero).symm

/-- The outer product `pureState (stabilizerVec L)` equals `stabilizerProjector L`. -/
theorem pureState_stabilizerVec {n : ℕ} (L : UnitStabilizerLabel n) :
    pureState (stabilizerVec L) = stabilizerProjector L := by
  set x₀ := Classical.choose (exists_stabilizerProjector_diag_pos L)
  refine pureState_eq_of_rankOne_projector (stabilizerProjector_isHermitian L)
    (stabilizerProjector_mul_self L) (trace_stabilizerProjector L) (norm_stabilizerVec L) ?_
  ext y z
  simp only [Matrix.mul_apply, pureState_apply]
  let r : ℂ := ((Real.sqrt (stabilizerProjector L x₀ x₀).re : ℝ) : ℂ)
  change (∑ w : Fin n → Bool,
      stabilizerProjector L y w *
        ((stabilizerProjector L w x₀ / r) * star (stabilizerProjector L z x₀ / r))) =
    (stabilizerProjector L y x₀ / r) * star (stabilizerProjector L z x₀ / r)
  have hfact :
      (∑ w : Fin n → Bool,
        stabilizerProjector L y w *
          ((stabilizerProjector L w x₀ / r) * star (stabilizerProjector L z x₀ / r))) =
      (∑ w : Fin n → Bool, stabilizerProjector L y w * stabilizerProjector L w x₀) *
        (r⁻¹ * star (stabilizerProjector L z x₀ / r)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hfact, ← Matrix.mul_apply, stabilizerProjector_mul_self L]
  ring

/-! ### Section 4: Pauli expansion of `∑_{π ∈ S_3} permOperator 3 π` and Kueng–Gross 3-design -/

private def tensor3 {ι : Type*} (A B C : Matrix ι ι ℂ) :
    Matrix (Fin 3 → ι) (Fin 3 → ι) ℂ :=
  Matrix.of fun i j => A (i 0) (j 0) * B (i 1) (j 1) * C (i 2) (j 2)

private lemma matrixTensorPow_three_eq_tensor3 {ι : Type*} (A : Matrix ι ι ℂ) :
    matrixTensorPow 3 A = tensor3 A A A := by
  ext i j
  simp only [matrixTensorPow_apply, tensor3, Matrix.of_apply, Fin.prod_univ_three]

private lemma forall_fin3 {P : Fin 3 → Prop} :
    (∀ r : Fin 3, P r) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ r =>
    match r with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2⟩

private lemma I_pow_yCount_mul_self {n : ℕ} (p : PauliVec n) :
    Complex.I ^ yCount p * Complex.I ^ yCount p =
      (signVal ((toZModSpace (Fin n)).symm p.fst ⬝ᵥ (toZModSpace (Fin n)).symm p.snd) : ℂ) := by
  have h1 := pauliMulPhase_self p
  rw [pauliMulPhase, pauliVec_add_self] at h1
  have hy0 : yCount (0 : PauliVec n) = 0 := by
    unfold yCount
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ => by simp)
  rw [hy0, pow_zero, mul_one] at h1
  have hsq : (signVal ((toZModSpace (Fin n)).symm p.fst ⬝ᵥ
        (toZModSpace (Fin n)).symm p.snd) : ℂ) *
      (signVal ((toZModSpace (Fin n)).symm p.fst ⬝ᵥ
        (toZModSpace (Fin n)).symm p.snd) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self _
  linear_combination (signVal ((toZModSpace (Fin n)).symm p.fst ⬝ᵥ
      (toZModSpace (Fin n)).symm p.snd) : ℂ) * h1 -
    (Complex.I ^ yCount p * Complex.I ^ yCount p) * hsq

private lemma hermPauliOp_mul_entry_eq {n : ℕ} (p : PauliVec n) (x y u v : Fin n → Bool) :
    hermPauliOp p x y * hermPauliOp p u v =
      if y = x + (toZModSpace (Fin n)).symm p.fst ∧ v = u + (toZModSpace (Fin n)).symm p.fst then
        (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ x) : ℂ) *
          (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ v) : ℂ)
      else 0 := by
  rw [hermPauliOp, ← pauliString, Matrix.smul_apply, Matrix.smul_apply, pauliString_apply,
    pauliString_apply, smul_eq_mul, smul_eq_mul]
  by_cases hy : y = x + (toZModSpace (Fin n)).symm p.fst
  · by_cases hv : v = u + (toZModSpace (Fin n)).symm p.fst
    · rw [ite_eq_left hy, ite_eq_left hv, ite_eq_left ⟨hy, hv⟩]
      have hdot : (toZModSpace (Fin n)).symm p.fst ⬝ᵥ (toZModSpace (Fin n)).symm p.snd =
          xor ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ x)
            ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ y) := by
        have ha : (toZModSpace (Fin n)).symm p.fst = x + y := by
          rw [hy, ← add_assoc, BitString.add_self, zero_add]
        rw [ha, dotProduct_comm, dotProduct_add]; rfl
      have hsq : (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ y) : ℂ) *
          (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ y) : ℂ) = 1 := by
        exact_mod_cast signVal_mul_self ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ y)
      calc Complex.I ^ yCount p * (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ y) : ℂ) *
              (Complex.I ^ yCount p * (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ v) : ℂ))
          = (Complex.I ^ yCount p * Complex.I ^ yCount p) *
              ((signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ y) : ℂ) *
                (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ v) : ℂ)) := by
              ring
        _ = (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ x) : ℂ) *
              (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ v) : ℂ) *
              ((signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ y) : ℂ) *
                (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ y) : ℂ)) := by
              rw [I_pow_yCount_mul_self, hdot]; push_cast [signVal_xor]; ring
        _ = _ := by rw [hsq, mul_one]
    · rw [ite_eq_right hv, mul_zero, mul_zero,
        ite_eq_right (fun h : y = x + (toZModSpace (Fin n)).symm p.fst ∧
          v = u + (toZModSpace (Fin n)).symm p.fst => hv h.2)]
  · rw [ite_eq_right hy, mul_zero, zero_mul,
      ite_eq_right (fun h : y = x + (toZModSpace (Fin n)).symm p.fst ∧
        v = u + (toZModSpace (Fin n)).symm p.fst => hy h.1)]

private lemma sum_hermPauliOp_mul_entry {n : ℕ} (x y u v : Fin n → Bool) :
    (∑ p : PauliVec n, hermPauliOp p x y * hermPauliOp p u v) =
      if x = v ∧ y = u then (2 ^ n : ℂ) else 0 := by
  let e : PauliVec n ≃ (Fin n → Bool) × (Fin n → Bool) :=
    { toFun := fun p => ((toZModSpace (Fin n)).symm p.fst, (toZModSpace (Fin n)).symm p.snd)
      invFun := fun q => (toZModSpace (Fin n) q.fst, toZModSpace (Fin n) q.snd)
      left_inv := fun p => Prod.ext ((toZModSpace (Fin n)).apply_symm_apply p.fst)
        ((toZModSpace (Fin n)).apply_symm_apply p.snd)
      right_inv := fun q => Prod.ext ((toZModSpace (Fin n)).symm_apply_apply q.fst)
        ((toZModSpace (Fin n)).symm_apply_apply q.snd) }
  simp_rw [hermPauliOp_mul_entry_eq]
  rw [Fintype.sum_equiv e
      (fun p : PauliVec n =>
        if y = x + (toZModSpace (Fin n)).symm p.fst ∧ v = u + (toZModSpace (Fin n)).symm p.fst then
          (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ x) : ℂ) *
            (signVal ((toZModSpace (Fin n)).symm p.snd ⬝ᵥ v) : ℂ) else 0)
      (fun q : (Fin n → Bool) × (Fin n → Bool) =>
        if y = x + q.fst ∧ v = u + q.fst then
          (signVal (q.snd ⬝ᵥ x) : ℂ) * (signVal (q.snd ⬝ᵥ v) : ℂ) else 0)
      (fun _ => rfl),
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (x + y)]
  · by_cases hvu : v = u + (x + y)
    · have hcond : y = x + (x + y) ∧ v = u + (x + y) :=
        ⟨by rw [← add_assoc, BitString.add_self, zero_add], hvu⟩
      simp_rw [ite_eq_left hcond]
      have horth : (∑ b : Fin n → Bool, (signVal (b ⬝ᵥ x) : ℂ) * (signVal (b ⬝ᵥ v) : ℂ)) =
          if x = v then (2 ^ n : ℂ) else 0 := by
        have h := sum_signVal_dotProduct_mul_signVal_dotProduct x v
        simp only [dotProduct_comm x, dotProduct_comm v, Fintype.card_fin] at h
        have hC : ((∑ b : Fin n → Bool, signVal (b ⬝ᵥ x) * signVal (b ⬝ᵥ v) : ℝ) : ℂ) =
            if x = v then (2 ^ n : ℂ) else 0 := by rw [h]; split_ifs <;> simp
        simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hC
      rw [horth]
      by_cases hxv : x = v
      · have hyu : y = u := by
          have := congrArg (· + (x + y)) hvu
          rw [add_assoc, BitString.add_self, add_zero, ← hxv, add_comm x y,
            add_comm y x, ← add_assoc, BitString.add_self, zero_add] at this
          exact this
        rw [ite_eq_left hxv, ite_eq_left ⟨hxv, hyu⟩]
      · rw [ite_eq_right hxv, ite_eq_right (fun h => hxv h.1)]
    · simp_rw [ite_eq_right (fun h : y = x + (x + y) ∧ v = u + (x + y) => hvu h.2),
        Finset.sum_const_zero]
      rw [ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hvu (by rw [add_comm x y, ← add_assoc, BitString.add_self, zero_add])
  · intro a _ hne
    refine Finset.sum_eq_zero fun b _ => ite_eq_right fun h => hne ?_
    rw [h.1, ← add_assoc, BitString.add_self, zero_add]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma univ_perm_fin3 :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
       Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2} := by
  decide

private lemma sum_perm_fin3' {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    ∑ π : Equiv.Perm (Fin 3), f π =
      f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2) +
        f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 0 2 * Equiv.swap 1 2) := by
  rw [univ_perm_fin3]
  have h1 : (1 : Equiv.Perm (Fin 3)) ∉ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2} : Finset _) := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 1) ∉ ({Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2} : Finset _) := by decide
  have h3 : (Equiv.swap (0 : Fin 3) 2) ∉ ({Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2} : Finset _) := by decide
  have h4 : (Equiv.swap (1 : Fin 3) 2) ∉
      ({Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2} : Finset _) := by decide
  have h5 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠
      Equiv.swap 0 2 * Equiv.swap 1 2 := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_pair h5]
  abel

private lemma permOperator_one_eq_tensor3 (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 1 =
      tensor3 (hermPauliOp 0) (hermPauliOp 0) (hermPauliOp 0) := by
  ext i j
  simp only [permOperator_apply, Equiv.Perm.coe_one, id_eq, tensor3, Matrix.of_apply,
    hermPauliOp_zero, Matrix.one_apply, forall_fin3]
  by_cases h0 : i 0 = j 0 <;> by_cases h1 : i 1 = j 1 <;> by_cases h2 : i 2 = j 2 <;>
    simp only [h0, h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]

private lemma permOperator_swaps_eq_pauli (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 1) =
        ((2 ^ n : ℂ)⁻¹) •
          ∑ p : PauliVec n, tensor3 (hermPauliOp p) (hermPauliOp p) (hermPauliOp 0) ∧
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 2) =
        ((2 ^ n : ℂ)⁻¹) •
          ∑ p : PauliVec n, tensor3 (hermPauliOp p) (hermPauliOp 0) (hermPauliOp p) ∧
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 1 2) =
        ((2 ^ n : ℂ)⁻¹) •
          ∑ p : PauliVec n, tensor3 (hermPauliOp 0) (hermPauliOp p) (hermPauliOp p) := by
  have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [permOperator_apply, Matrix.smul_apply, Matrix.sum_apply, tensor3, Matrix.of_apply,
      hermPauliOp_zero, Matrix.one_apply, smul_eq_mul, forall_fin3,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
    rw [← Finset.sum_mul, sum_hermPauliOp_mul_entry]
    by_cases h0 : i 0 = j 1 <;> by_cases h1 : i 1 = j 0 <;> by_cases h2 : i 2 = j 2 <;>
      simp only [h0, h1, h2, eq_comm (a := j 0) (b := i 1), and_self, and_false, false_and,
        ↓reduceIte, mul_one, mul_zero, inv_mul_cancel₀ h2ne]
  · ext i j
    simp only [permOperator_apply, Matrix.smul_apply, Matrix.sum_apply, tensor3, Matrix.of_apply,
      hermPauliOp_zero, Matrix.one_apply, smul_eq_mul, forall_fin3,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]
    simp_rw [show ∀ p : PauliVec n,
        hermPauliOp p (i 0) (j 0) * (if i 1 = j 1 then (1 : ℂ) else 0) * hermPauliOp p (i 2) (j 2) =
          (hermPauliOp p (i 0) (j 0) * hermPauliOp p (i 2) (j 2)) *
            (if i 1 = j 1 then (1 : ℂ) else 0) from fun _ => by ring]
    rw [← Finset.sum_mul, sum_hermPauliOp_mul_entry]
    by_cases h0 : i 0 = j 2 <;> by_cases h1 : i 1 = j 1 <;> by_cases h2 : i 2 = j 0 <;>
      simp only [h0, h1, h2, eq_comm (a := j 0) (b := i 2), and_self, and_false, false_and,
        ↓reduceIte, mul_one, mul_zero, inv_mul_cancel₀ h2ne]
  · ext i j
    simp only [permOperator_apply, Matrix.smul_apply, Matrix.sum_apply, tensor3, Matrix.of_apply,
      hermPauliOp_zero, Matrix.one_apply, smul_eq_mul, forall_fin3,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_hermPauliOp_mul_entry]
    by_cases h0 : i 0 = j 0 <;> by_cases h1 : i 1 = j 2 <;> by_cases h2 : i 2 = j 1 <;>
      simp only [h0, h1, h2, eq_comm (a := j 1) (b := i 2), and_self, and_false, false_and,
        ↓reduceIte, one_mul, zero_mul, mul_zero, inv_mul_cancel₀ h2ne]

private lemma sum_pauli_tensor3_mul_entry {n : ℕ} (x₀ y₀ x₁ y₁ x₂ y₂ : Fin n → Bool) :
    (∑ a : PauliVec n, ∑ b : PauliVec n,
        hermPauliOp a x₀ y₀ * hermPauliOp b x₁ y₁ * (hermPauliOp a * hermPauliOp b) x₂ y₂) =
      if x₀ = y₁ ∧ x₁ = y₂ ∧ x₂ = y₀ then (2 ^ (2 * n) : ℂ) else 0 := by
  have hsum : (∑ a : PauliVec n, ∑ b : PauliVec n,
      hermPauliOp a x₀ y₀ * hermPauliOp b x₁ y₁ *
        ∑ k : Fin n → Bool, hermPauliOp a x₂ k * hermPauliOp b k y₂) =
      ∑ k : Fin n → Bool,
        (∑ a : PauliVec n, hermPauliOp a x₀ y₀ * hermPauliOp a x₂ k) *
        (∑ b : PauliVec n, hermPauliOp b x₁ y₁ * hermPauliOp b k y₂) := by
    calc (∑ a : PauliVec n, ∑ b : PauliVec n,
            hermPauliOp a x₀ y₀ * hermPauliOp b x₁ y₁ *
              ∑ k : Fin n → Bool, hermPauliOp a x₂ k * hermPauliOp b k y₂)
        = ∑ a : PauliVec n, ∑ k : Fin n → Bool, ∑ b : PauliVec n,
            (hermPauliOp a x₀ y₀ * hermPauliOp a x₂ k) *
              (hermPauliOp b x₁ y₁ * hermPauliOp b k y₂) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k : Fin n → Bool, ∑ a : PauliVec n, ∑ b : PauliVec n,
            (hermPauliOp a x₀ y₀ * hermPauliOp a x₂ k) *
              (hermPauliOp b x₁ y₁ * hermPauliOp b k y₂) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.sum_mul_sum ..).symm
  simp only [Matrix.mul_apply]
  rw [hsum]
  simp_rw [sum_hermPauliOp_mul_entry]
  rw [Finset.sum_eq_single x₀]
  · rw [two_mul, pow_add]
    by_cases h0 : x₀ = y₁ <;> by_cases h1 : x₁ = y₂ <;> by_cases h2 : x₂ = y₀ <;>
      simp only [h0, h1, h2, eq_comm (a := y₀) (b := x₂), eq_comm (a := y₁) (b := x₀),
        and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
  · intro k _ hk; simp only [hk.symm, false_and, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permOperator_cycle012_eq_pauli (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 1 * Equiv.swap 1 2) =
      ((2 ^ (2 * n) : ℂ)⁻¹) • ∑ a : PauliVec n, ∑ b : PauliVec n,
        tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp a * hermPauliOp b) := by
  have h2ne : (2 ^ (2 * n) : ℂ) ≠ 0 := by positivity
  ext i j
  simp only [permOperator_apply, Matrix.smul_apply, Matrix.sum_apply, tensor3, Matrix.of_apply,
    smul_eq_mul, forall_fin3,
    show ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0) = 1 by decide,
    show ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1) = 2 by decide,
    show ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2) = 0 by decide]
  rw [sum_pauli_tensor3_mul_entry]
  by_cases h : i 0 = j 1 ∧ i 1 = j 2 ∧ i 2 = j 0
  · rw [ite_eq_left h, ite_eq_left h, inv_mul_cancel₀ h2ne]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private lemma permOperator_cycle021_eq_pauli (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 2 * Equiv.swap 1 2) =
      ((2 ^ (2 * n) : ℂ)⁻¹) • ∑ a : PauliVec n, ∑ b : PauliVec n,
        tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp b * hermPauliOp a) := by
  have h2ne : (2 ^ (2 * n) : ℂ) ≠ 0 := by positivity
  ext i j
  simp only [permOperator_apply, Matrix.smul_apply, Matrix.sum_apply, tensor3, Matrix.of_apply,
    smul_eq_mul, forall_fin3,
    show ((Equiv.swap 0 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0) = 2 by decide,
    show ((Equiv.swap 0 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1) = 0 by decide,
    show ((Equiv.swap 0 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2) = 1 by decide]
  have hsw : (∑ a : PauliVec n, ∑ b : PauliVec n,
      hermPauliOp a (i 0) (j 0) * hermPauliOp b (i 1) (j 1) *
        (hermPauliOp b * hermPauliOp a) (i 2) (j 2)) =
      ∑ b : PauliVec n, ∑ a : PauliVec n,
        hermPauliOp b (i 1) (j 1) * hermPauliOp a (i 0) (j 0) *
          (hermPauliOp b * hermPauliOp a) (i 2) (j 2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hsw, sum_pauli_tensor3_mul_entry]
  have hiff : (i 0 = j 2 ∧ i 1 = j 0 ∧ i 2 = j 1) ↔ (i 1 = j 0 ∧ i 0 = j 2 ∧ i 2 = j 1) := by
    tauto
  by_cases h : i 1 = j 0 ∧ i 0 = j 2 ∧ i 2 = j 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, inv_mul_cancel₀ h2ne]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]

private lemma permOperator_cycles_sum_eq_pauli (n : ℕ) :
    permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 1 * Equiv.swap 1 2) +
        permOperator (ι := Fin n → Bool) 3 (Equiv.swap 0 2 * Equiv.swap 1 2) =
      ∑ a : PauliVec n, ∑ b : PauliVec n,
        (if pauliSymp a b = 0 then (2 * ((2 ^ (2 * n) : ℂ)⁻¹)) * pauliMulPhase a b else 0) •
          tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b)) := by
  rw [permOperator_cycle012_eq_pauli, permOperator_cycle021_eq_pauli, ← smul_add,
    ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, tensor3, Matrix.of_apply, smul_eq_mul]
  rw [hermPauliOp_mul a b, hermPauliOp_mul b a, add_comm b a, pauliMulPhase_comm b a,
    pauliSymp_comm b a]
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hc : pauliSymp a b = 0 <;> simp only [hc, ↓reduceIte] <;> ring

private lemma permOperator_one_and_swaps_doubleSum (n : ℕ) :
    tensor3 (hermPauliOp (0 : PauliVec n)) (hermPauliOp 0) (hermPauliOp 0) +
      ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n, tensor3 (hermPauliOp p) (hermPauliOp p) (hermPauliOp 0) +
      ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n, tensor3 (hermPauliOp p) (hermPauliOp 0) (hermPauliOp p) +
      ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n, tensor3 (hermPauliOp 0) (hermPauliOp p) (hermPauliOp p) =
    ∑ a : PauliVec n, ∑ b : PauliVec n,
      ((if a = 0 ∧ b = 0 then (1 : ℂ) else 0) +
       (if a = b then ((2 ^ n : ℂ)⁻¹) else 0) +
       (if b = 0 then ((2 ^ n : ℂ)⁻¹) else 0) +
       (if a = 0 then ((2 ^ n : ℂ)⁻¹) else 0)) •
        tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b)) := by
  simp_rw [add_smul, Finset.sum_add_distrib]
  have h1 : (∑ a : PauliVec n, ∑ b : PauliVec n, (if a = 0 ∧ b = 0 then (1 : ℂ) else 0) •
      tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b))) =
      tensor3 (hermPauliOp (0 : PauliVec n)) (hermPauliOp 0) (hermPauliOp 0) := by
    simp only [ite_smul, one_smul, zero_smul, ite_and, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero]
  have hs01 : (∑ a : PauliVec n, ∑ b : PauliVec n, (if a = b then ((2 ^ n : ℂ)⁻¹) else 0) •
      tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b))) =
      ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n,
        tensor3 (hermPauliOp p) (hermPauliOp p) (hermPauliOp 0) := by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      pauliVec_add_self, Finset.smul_sum]
  have hs02 : (∑ a : PauliVec n, ∑ b : PauliVec n, (if b = 0 then ((2 ^ n : ℂ)⁻¹) else 0) •
      tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b))) =
      ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n,
        tensor3 (hermPauliOp p) (hermPauliOp 0) (hermPauliOp p) := by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero,
      Finset.smul_sum]
  have hs12 : (∑ a : PauliVec n, ∑ b : PauliVec n, (if a = 0 then ((2 ^ n : ℂ)⁻¹) else 0) •
      tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b))) =
      ((2 ^ n : ℂ)⁻¹) • ∑ p : PauliVec n,
        tensor3 (hermPauliOp 0) (hermPauliOp p) (hermPauliOp p) := by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add,
      Finset.smul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [h1, hs01, hs02, hs12]

private lemma sum_permOperator_three_eq_pauli (n : ℕ) :
    (∑ π : Equiv.Perm (Fin 3), permOperator (ι := Fin n → Bool) 3 π) =
      ∑ a : PauliVec n, ∑ b : PauliVec n,
        (if pauliSymp a b = 0 then
          ((if a = 0 ∧ b = 0 then (1 : ℂ) else 0) +
           (if a = b then ((2 ^ n : ℂ)⁻¹) else 0) +
           (if b = 0 then ((2 ^ n : ℂ)⁻¹) else 0) +
           (if a = 0 then ((2 ^ n : ℂ)⁻¹) else 0) +
           2 * ((2 ^ (2 * n) : ℂ)⁻¹)) * pauliMulPhase a b
        else 0) • tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b)) := by
  have hswaps := permOperator_swaps_eq_pauli n
  rw [sum_perm_fin3', add_assoc _ (permOperator 3 (Equiv.swap 0 1 * Equiv.swap 1 2)),
    permOperator_one_eq_tensor3, hswaps.1, hswaps.2.1, hswaps.2.2,
    permOperator_one_and_swaps_doubleSum, permOperator_cycles_sum_eq_pauli]
  simp_rw [← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  by_cases hc : pauliSymp a b = 0
  · rw [ite_eq_left hc, ite_eq_left hc]
    have h00 : (if a = 0 ∧ b = 0 then (1 : ℂ) else 0) * pauliMulPhase a b =
        if a = 0 ∧ b = 0 then 1 else 0 := by
      by_cases h : a = 0 ∧ b = 0
      · simp only [h.1, h.2, and_self, ↓reduceIte, pauliMulPhase_zero_left, mul_one]
      · simp only [h, ↓reduceIte, zero_mul]
    have hab : (if a = b then ((2 ^ n : ℂ)⁻¹) else 0) * pauliMulPhase a b =
        if a = b then ((2 ^ n : ℂ)⁻¹) else 0 := by
      by_cases h : a = b
      · simp only [h, ↓reduceIte, pauliMulPhase_self, mul_one]
      · simp only [h, ↓reduceIte, zero_mul]
    have hb0 : (if b = 0 then ((2 ^ n : ℂ)⁻¹) else 0) * pauliMulPhase a b =
        if b = 0 then ((2 ^ n : ℂ)⁻¹) else 0 := by
      by_cases h : b = 0
      · simp only [h, ↓reduceIte, pauliMulPhase_zero_right, mul_one]
      · simp only [h, ↓reduceIte, zero_mul]
    have ha0 : (if a = 0 then ((2 ^ n : ℂ)⁻¹) else 0) * pauliMulPhase a b =
        if a = 0 then ((2 ^ n : ℂ)⁻¹) else 0 := by
      by_cases h : a = 0
      · simp only [h, ↓reduceIte, pauliMulPhase_zero_left, mul_one]
      · simp only [h, ↓reduceIte, zero_mul]
    linear_combination -(h00 + hab + hb0 + ha0)
  · rw [ite_eq_right hc, ite_eq_right hc]
    have ha0 : a ≠ 0 := fun h => hc (by
      rw [h]; simpa only [zero_smul, zero_mul] using pauliSymp_smul_left (0 : ZMod 2) b b)
    have hb0 : b ≠ 0 := fun h => hc (by
      rw [h]; simpa only [zero_smul, zero_mul] using pauliSymp_smul_right (0 : ZMod 2) a a)
    have hab : a ≠ b := fun h => hc (by rw [h, pauliSymp_self])
    simp only [ha0, hb0, hab, false_and, ↓reduceIte, add_zero]

private lemma stabilizerProjector_tensorPow_three {n : ℕ} (L : UnitStabilizerLabel n) :
    matrixTensorPow 3 (stabilizerProjector L) =
      ((2 ^ (3 * n) : ℂ)⁻¹) • ∑ a : PauliVec n, ∑ b : PauliVec n, ∑ c : PauliVec n,
        (stabilizerCoeff L a * stabilizerCoeff L b * stabilizerCoeff L c) •
          tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp c) := by
  rw [matrixTensorPow_three_eq_tensor3]
  ext i j
  simp only [tensor3, Matrix.of_apply, stabilizerProjector, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  have h23 : ((2 ^ n : ℂ)⁻¹) * ((2 ^ n : ℂ)⁻¹) * ((2 ^ n : ℂ)⁻¹) = ((2 ^ (3 * n) : ℂ)⁻¹) := by
    rw [show 3 * n = n + n + n by omega, pow_add, pow_add, mul_inv, mul_inv]
  have hprod :
      ((∑ a, stabilizerCoeff L a * hermPauliOp a (i 0) (j 0)) *
       (∑ b, stabilizerCoeff L b * hermPauliOp b (i 1) (j 1)) *
       (∑ c, stabilizerCoeff L c * hermPauliOp c (i 2) (j 2))) =
      ∑ a, ∑ b, ∑ c, (stabilizerCoeff L a * stabilizerCoeff L b * stabilizerCoeff L c) *
        (hermPauliOp a (i 0) (j 0) * hermPauliOp b (i 1) (j 1) *
          hermPauliOp c (i 2) (j 2)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← hprod, ← h23]
  ring

open scoped Classical in
private lemma sum_sign_stabilizerCoeff_triple {n : ℕ} (S : LagrangianSubspace n) :
    (∑ χ : CompatibleSign S.carrier, ∑ a : PauliVec n, ∑ b : PauliVec n, ∑ c : PauliVec n,
      (stabilizerCoeff ⟨S, χ⟩ a * stabilizerCoeff ⟨S, χ⟩ b * stabilizerCoeff ⟨S, χ⟩ c) •
        tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp c)) =
    ∑ a : PauliVec n, ∑ b : PauliVec n,
      (if a ∈ S.carrier ∧ b ∈ S.carrier then (2 ^ n : ℂ) * pauliMulPhase a b else 0) •
        tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  by_cases hab : a ∈ S.carrier ∧ b ∈ S.carrier
  · rw [ite_eq_left hab, Finset.sum_eq_single (a + b)]
    · rw [← Finset.sum_smul]
      congr 1
      have hpq : a + b ∈ S.carrier := S.carrier.add_mem hab.1 hab.2
      have hsum := sum_compatibleSign_triple S.isLagrangian.1 ⟨a, hab.1⟩ ⟨b, hab.2⟩ ⟨a + b, hpq⟩
      have heqSub : (⟨a + b, hpq⟩ : S.carrier) = ⟨a, hab.1⟩ + ⟨b, hab.2⟩ := Subtype.ext rfl
      rw [S.isLagrangian.2, ite_eq_left heqSub] at hsum
      rw [← hsum]
      exact Finset.sum_congr rfl fun χ _ => by
        rw [stabilizerCoeff_of_mem ⟨S, χ⟩ hab.1, stabilizerCoeff_of_mem ⟨S, χ⟩ hab.2,
          stabilizerCoeff_of_mem ⟨S, χ⟩ hpq]
    · intro c _ hc
      rw [← Finset.sum_smul]
      by_cases hcS : c ∈ S.carrier
      · have hne : (⟨c, hcS⟩ : S.carrier) ≠ ⟨a, hab.1⟩ + ⟨b, hab.2⟩ := fun h =>
          hc (congrArg Subtype.val h)
        have hsum := sum_compatibleSign_triple S.isLagrangian.1 ⟨a, hab.1⟩ ⟨b, hab.2⟩ ⟨c, hcS⟩
        rw [ite_eq_right hne] at hsum
        have h0 : (∑ χ : CompatibleSign S.carrier,
            stabilizerCoeff ⟨S, χ⟩ a * stabilizerCoeff ⟨S, χ⟩ b *
              stabilizerCoeff ⟨S, χ⟩ c) = 0 := by
          rw [← hsum]
          exact Finset.sum_congr rfl fun χ _ => by
            rw [stabilizerCoeff_of_mem ⟨S, χ⟩ hab.1, stabilizerCoeff_of_mem ⟨S, χ⟩ hab.2,
              stabilizerCoeff_of_mem ⟨S, χ⟩ hcS]
        rw [h0, zero_smul]
      · rw [Finset.sum_eq_zero fun χ _ => by rw [stabilizerCoeff_of_notMem ⟨S, χ⟩ hcS, mul_zero],
          zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hab, zero_smul]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun χ _ => ?_
    by_cases ha : a ∈ S.carrier
    · rw [stabilizerCoeff_of_notMem ⟨S, χ⟩ (fun hb => hab ⟨ha, hb⟩), mul_zero, zero_mul, zero_smul]
    · rw [stabilizerCoeff_of_notMem ⟨S, χ⟩ ha, zero_mul, zero_mul, zero_smul]

open scoped Classical in
private lemma stabilizer_thirdMoment_pauli_expansion (n : ℕ) :
    (∑ L : UnitStabilizerLabel n,
        (((Fintype.card (UnitStabilizerLabel n) : ℝ)⁻¹ : ℝ) : ℂ) •
          matrixTensorPow 3 (stabilizerProjector L)) =
      ∑ a : PauliVec n, ∑ b : PauliVec n,
        (((2 ^ (3 * n) : ℂ)⁻¹) *
          (((Finset.univ.filter fun S : LagrangianSubspace n =>
              a ∈ S.carrier ∧ b ∈ S.carrier).card : ℂ) /
            (lagrangianCount n : ℂ)) * pauliMulPhase a b) •
          tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp (a + b)) := by
  have hcardU : (((Fintype.card (UnitStabilizerLabel n) : ℝ)⁻¹ : ℝ) : ℂ) =
      ((2 ^ n : ℂ)⁻¹) * ((lagrangianCount n : ℂ)⁻¹) := by
    rw [stabilizerStates_card, ← lagrangianCount]; push_cast; rw [mul_inv]
  simp_rw [stabilizerProjector_tensorPow_three, smul_smul, ← Finset.smul_sum]
  rw [Fintype.sum_equiv (unitStabilizerLabelEquivSigma n)
      (fun L : UnitStabilizerLabel n =>
        ∑ a : PauliVec n, ∑ b : PauliVec n, ∑ c : PauliVec n,
          (stabilizerCoeff L a * stabilizerCoeff L b * stabilizerCoeff L c) •
            tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp c))
      (fun p : Σ S : LagrangianSubspace n, CompatibleSign S.carrier =>
        ∑ a : PauliVec n, ∑ b : PauliVec n, ∑ c : PauliVec n,
          (stabilizerCoeff ⟨p.1, p.2⟩ a * stabilizerCoeff ⟨p.1, p.2⟩ b *
            stabilizerCoeff ⟨p.1, p.2⟩ c) •
            tensor3 (hermPauliOp a) (hermPauliOp b) (hermPauliOp c))
      (fun _ => rfl),
    Fintype.sum_sigma]
  simp_rw [sum_sign_stabilizerCoeff_triple]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  have hcount : (∑ S : LagrangianSubspace n,
      if a ∈ S.carrier ∧ b ∈ S.carrier then (2 ^ n : ℂ) * pauliMulPhase a b else 0) =
      ((Finset.univ.filter fun S : LagrangianSubspace n =>
        a ∈ S.carrier ∧ b ∈ S.carrier).card : ℂ) * ((2 ^ n : ℂ) * pauliMulPhase a b) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hcount, hcardU]
  have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
  field_simp [h2ne]

private lemma lagrangianCount_ratio_one {n : ℕ} (hn : 1 ≤ n) :
    (lagrangianCount (n - 1) : ℂ) / (lagrangianCount n : ℂ) = ((2 ^ n : ℂ) + 1)⁻¹ := by
  have hrec : (lagrangianCount n : ℂ) = (lagrangianCount (n - 1) : ℂ) * ((2 ^ n : ℂ) + 1) := by
    have h := lagrangianCount_succ (n - 1)
    rw [Nat.sub_add_cancel hn] at h
    exact_mod_cast h
  have hlag1 : (lagrangianCount (n - 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (lagrangianCount_pos (n - 1)))
  have h21 : (2 ^ n : ℂ) + 1 ≠ 0 := by positivity
  rw [hrec]; field_simp [hlag1, h21]

private lemma lagrangianCount_ratio_two {n : ℕ} (hn : 2 ≤ n) :
    (lagrangianCount (n - 2) : ℂ) / (lagrangianCount n : ℂ) =
      2 / (((2 ^ n : ℂ) + 1) * ((2 ^ n : ℂ) + 2)) := by
  have hrec : (lagrangianCount n : ℂ) =
      (lagrangianCount (n - 2) : ℂ) * ((2 ^ (n - 1) : ℂ) + 1) * ((2 ^ n : ℂ) + 1) := by
    have h1 := lagrangianCount_succ (n - 1)
    have h2 := lagrangianCount_succ (n - 2)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h1
    rw [show n - 2 + 1 = n - 1 by omega] at h2
    rw [h2] at h1
    exact_mod_cast h1
  have h2pow : (2 : ℂ) * (2 ^ (n - 1) : ℂ) = (2 ^ n : ℂ) := by
    have h : n = (n - 1) + 1 := by omega
    conv_rhs => rw [h, pow_succ]
    ring
  have hlag2 : (lagrangianCount (n - 2) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (lagrangianCount_pos (n - 2)))
  have h21 : (2 ^ n : ℂ) + 1 ≠ 0 := by positivity
  have h22 : (2 ^ n : ℂ) + 2 ≠ 0 := by positivity
  have h21' : (2 ^ (n - 1) : ℂ) + 1 ≠ 0 := by positivity
  rw [hrec]; field_simp [hlag2, h21, h22, h21']; rw [← h2pow]; ring

private lemma pos_of_pauliVec_ne_zero {n : ℕ} {v : PauliVec n} (hv : v ≠ 0) : 1 ≤ n := by
  by_contra hlt
  have hn0 : n = 0 := by omega
  subst hn0
  exact hv (Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0))

open scoped Classical in
private lemma lagrangian_coeff_eq_perm_coeff (n : ℕ) (a b : PauliVec n) :
    (((2 ^ (3 * n) : ℂ)⁻¹) *
      (((Finset.univ.filter fun S : LagrangianSubspace n =>
          a ∈ S.carrier ∧ b ∈ S.carrier).card : ℂ) /
        (lagrangianCount n : ℂ)) * pauliMulPhase a b) =
      (((Nat.ascFactorial (Fintype.card (Fin n → Bool)) 3 : ℕ) : ℂ))⁻¹ *
        (if pauliSymp a b = 0 then
          ((if a = 0 ∧ b = 0 then (1 : ℂ) else 0) +
           (if a = b then ((2 ^ n : ℂ)⁻¹) else 0) +
           (if b = 0 then ((2 ^ n : ℂ)⁻¹) else 0) +
           (if a = 0 then ((2 ^ n : ℂ)⁻¹) else 0) +
           2 * ((2 ^ (2 * n) : ℂ)⁻¹)) * pauliMulPhase a b
        else 0) := by
  have hasc : ((Nat.ascFactorial (Fintype.card (Fin n → Bool)) 3 : ℕ) : ℂ) =
      (2 ^ n : ℂ) * ((2 ^ n : ℂ) + 1) * ((2 ^ n : ℂ) + 2) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, mul_one, Nat.cast_mul, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [hasc]
  by_cases hc : pauliSymp a b = 0
  · rw [ite_eq_left hc, card_lagrangian_containing_pair a b hc]
    have hcases := finrank_span_pair_cases a b
    have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
    have h21 : (2 ^ n : ℂ) + 1 ≠ 0 := by positivity
    have h22 : (2 ^ n : ℂ) + 2 ≠ 0 := by positivity
    have h22n : (2 ^ (2 * n) : ℂ) = (2 ^ n : ℂ) ^ 2 := by rw [two_mul, pow_add, sq]
    have h23n : (2 ^ (3 * n) : ℂ) = (2 ^ n : ℂ) ^ 3 := by
      rw [show 3 * n = n + n + n by omega, pow_add, pow_add]
      ring
    have hlag_ne : (lagrangianCount n : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (lagrangianCount_pos n))
    have hdim1 : ∀ p : ℂ,
        ((2 ^ (3 * n) : ℂ)⁻¹) * ((2 ^ n : ℂ) + 1)⁻¹ * p =
          ((2 ^ n : ℂ) * ((2 ^ n : ℂ) + 1) * ((2 ^ n : ℂ) + 2))⁻¹ *
            ((((2 ^ n : ℂ)⁻¹) + 2 * ((2 ^ (2 * n) : ℂ)⁻¹)) * p) := fun p => by
      rw [h22n, h23n]
      field_simp [h2ne, h21, h22]
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [hcases.1 ⟨ha, hb⟩, Nat.sub_zero, div_self hlag_ne, mul_one]
        simp only [ha, hb, and_self, ↓reduceIte, h22n, h23n]
        field_simp [h2ne, h21, h22]
        ring
      · rw [hcases.2.1 (Or.inr (Or.inl ⟨ha, hb⟩)),
          lagrangianCount_ratio_one (pos_of_pauliVec_ne_zero hb)]
        simp only [ha, hb, Ne.symm hb, and_false, ↓reduceIte, zero_add, add_zero]
        exact hdim1 _
    · by_cases hb : b = 0
      · rw [hcases.2.1 (Or.inl ⟨ha, hb⟩), lagrangianCount_ratio_one (pos_of_pauliVec_ne_zero ha)]
        simp only [ha, hb, false_and, ↓reduceIte, zero_add, add_zero]
        exact hdim1 _
      · by_cases hab : a = b
        · rw [hcases.2.1 (Or.inr (Or.inr ⟨ha, hab.symm⟩)),
            lagrangianCount_ratio_one (pos_of_pauliVec_ne_zero ha)]
          simp only [hb, hab, false_and, ↓reduceIte, zero_add, add_zero]
          exact hdim1 _
        · have hn2 : 2 ≤ n := by
            have := (isIsotropic_span_pair hc).finrank_le
            rw [hcases.2.2 ⟨ha, hb, hab⟩] at this
            exact this
          rw [hcases.2.2 ⟨ha, hb, hab⟩, lagrangianCount_ratio_two hn2]
          simp only [ha, hb, hab, false_and, ↓reduceIte, zero_add, h22n, h23n]
          field_simp [h2ne, h21, h22]
  · rw [ite_eq_right hc, mul_zero]
    have hempty : (Finset.univ.filter fun S : LagrangianSubspace n =>
        a ∈ S.carrier ∧ b ∈ S.carrier) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S _ ⟨haS, hbS⟩
      exact hc (S.isLagrangian.1 haS b hbS)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, zero_mul]

/-- **Kueng–Gross Exact Third-Moment Identity** ([KuengGross2015]): the uniform average of
`(|ψ_L⟩⟨ψ_L|)^{⊗ 3}` over all `n`-qubit stabilizer states equals
`(Nat.ascFactorial (2^n) 3)⁻¹ • ∑_{π ∈ S_3} W_π` for every `n : ℕ`. -/
theorem stabilizerStates_thirdMoment (n : ℕ) :
    (∑ L : UnitStabilizerLabel n,
        (((Fintype.card (UnitStabilizerLabel n) : ℝ)⁻¹ : ℝ) : ℂ) •
          matrixTensorPow 3 (pureState (stabilizerVec L))) =
      (((Nat.ascFactorial (Fintype.card (Fin n → Bool)) 3 : ℕ) : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 3), permOperator (ι := Fin n → Bool) 3 π := by
  simp_rw [pureState_stabilizerVec]
  rw [stabilizer_thirdMoment_pauli_expansion, sum_permOperator_three_eq_pauli, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, lagrangian_coeff_eq_perm_coeff n a b]

/-- **Kueng–Gross (2015) `n`-Qubit Stabilizer Projective 3-Design:** the uniform ensemble over all
`2^n ∏_{j=0}^{n-1} (2^{j+1} + 1)` unit `n`-qubit stabilizer states forms an exact projective
3-design on `(ℂ^2)^{⊗ n}` for every `n : ℕ`. -/
@[expose] noncomputable def stabilizerStatesProjective3Design (n : ℕ) :
    Projective3Design (Fin n → Bool) (UnitStabilizerLabel n) where
  weight _ := (Fintype.card (UnitStabilizerLabel n) : ℝ)⁻¹
  state := stabilizerVec
  weight_nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_weight := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (stabilizerStates_card_pos n)))]
  norm_state := norm_stabilizerVec
  thirdMoment := stabilizerStates_thirdMoment n

/-- Uniform weight formula for `stabilizerStatesProjective3Design`. -/
@[simp] theorem stabilizerStatesProjective3Design_weight (n : ℕ) (L : UnitStabilizerLabel n) :
    (stabilizerStatesProjective3Design n).weight L =
      (Fintype.card (UnitStabilizerLabel n) : ℝ)⁻¹ :=
  rfl

/-- State-vector formula for `stabilizerStatesProjective3Design`. -/
@[simp] theorem stabilizerStatesProjective3Design_state (n : ℕ) (L : UnitStabilizerLabel n) :
    (stabilizerStatesProjective3Design n).state L = stabilizerVec L :=
  rfl

end

end Cslib.Quantum
