/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# Section 2: Substitution Factorization & Unipotent Telescoping (`Lemma 2.1`, `Thm 34.1`)

Proves unconditionally over any commutative ring `K` (including every field `F` of char `p ≥ 0`
and `ℤ`):
1. Exact algebra-automorphism semantics (`FreeAut`, `progAut`) matching `evalProgFree`.
2. `Lemma 2.1` (`lemma_2_1_unipotent_call_factorization` and its `mod 𝔪^{k+1}` generalization for
   `Corollary 34.4`): constant elimination and `GL(V_τ)` absorption into `U_1 ∘ ⋯ ∘ U_C`.
3. `Theorem 34.1(1)–(3)` (`thm_34_1_single_call_identity`, `thm_34_1_linear_cancel`,
   `thm_34_1_midpoint_identity`, `thm_34_1_unipotent_telescoping`): active-to-passive reduction
   `(♠_C)` mod `𝔪^{k+1}`.
-/

public section

noncomputable section
open scoped BigOperators
universe u

namespace Cslib.Catalytic.NoncommPowering

section FreeAlgBasics
variable {K : Type*} [CommRing K] {m : ℕ}

@[simp] lemma wordLen_one : wordLen (1 : Word m) = 0 := rfl
@[simp] lemma wordLen_of (s : Sym m) : wordLen (FreeMonoid.of s) = 1 := rfl
@[simp] lemma wordLen_mul (u v : Word m) : wordLen (u * v) = wordLen u + wordLen v :=
  by simp [wordLen]

lemma wordLen_eq_zero_iff {w : Word m} : wordLen w = 0 ↔ w = 1 := by
  cases w using FreeMonoid.mulCasesOn with
  | one => simp
  | of_mul s ws =>
    rw [wordLen_mul, wordLen_of]
    refine ⟨fun h => by omega, fun h => ?_⟩
    have hlen := congrArg wordLen h
    rw [wordLen_mul, wordLen_of, wordLen_one] at hlen
    omega

private lemma inAugPow_zero (P : FreeAlg K m) : InAugPow 0 P :=
  fun _ h => (Nat.not_lt_zero _ h).elim

lemma inAugPow_zero_elem (q : ℕ) : InAugPow q (0 : FreeAlg K m) := fun _ _ => rfl

lemma inAugPow_mono {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {P : FreeAlg K m} (hP : InAugPow q₂ P) :
    InAugPow q₁ P :=
  fun w hw => hP w (lt_of_lt_of_le hw hq)

lemma inAugPow_add {q : ℕ} {A B : FreeAlg K m} (hA : InAugPow q A) (hB : InAugPow q B) :
    InAugPow q (A + B) := by
  intro w hw
  simp [hA w hw, hB w hw]

lemma inAugPow_neg {q : ℕ} {A : FreeAlg K m} (hA : InAugPow q A) : InAugPow q (-A) := by
  intro w hw
  simp [hA w hw]

private lemma inAugPow_sub {q : ℕ} {A B : FreeAlg K m} (hA : InAugPow q A) (hB : InAugPow q B) :
    InAugPow q (A - B) := by
  rw [sub_eq_add_neg]
  exact inAugPow_add hA (inAugPow_neg hB)

lemma inAugPow_smul {q : ℕ} (c : K) {A : FreeAlg K m} (hA : InAugPow q A) :
    InAugPow q (c • A) := by
  intro w hw
  change c * A.coeff w = 0
  rw [hA w hw, mul_zero]

lemma inAugPow_sum {ι : Type*} (s : Finset ι) {q : ℕ} {f : ι → FreeAlg K m}
    (hf : ∀ i ∈ s, InAugPow q (f i)) : InAugPow q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inAugPow_zero_elem q
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inAugPow_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma inAugPow_single {q : ℕ} {w : Word m} {c : K} (hw : q ≤ wordLen w) :
    InAugPow q (MonoidAlgebra.single w c) := by
  classical
  intro u hu
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h; omega
  · rfl

lemma inAugPow_mul {q₁ q₂ : ℕ} {A B : FreeAlg K m}
    (hA : InAugPow q₁ A) (hB : InAugPow q₂ B) : InAugPow (q₁ + q₂) (A * B) := by
  classical
  intro w hw
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_eq_zero fun w₁ _ => ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun w₂ _ => ?_
  split_ifs with heq
  · subst heq
    rw [wordLen_mul] at hw
    by_cases h1 : wordLen w₁ < q₁
    · rw [hA w₁ h1, zero_mul]
    · have h2 : wordLen w₂ < q₂ := by omega
      rw [hB w₂ h2, mul_zero]
  · rfl

private lemma inAugPow_one_iff_coeff_one {P : FreeAlg K m} : InAugPow 1 P ↔ P.coeff 1 = 0 := by
  refine ⟨fun h => h 1 (by simp), fun h0 w hw => ?_⟩
  have hw0 : wordLen w = 0 := by omega
  rw [wordLen_eq_zero_iff.mp hw0]
  exact h0

lemma inAugPow_genX : InAugPow 1 (genX K m) :=
  inAugPow_single (by simp [wordLen_of])

private lemma inAugPow_genTau (j : Fin (m + 1)) : InAugPow 1 (genTau K j) :=
  inAugPow_single (by simp [wordLen_of])

lemma modAugEq_refl (q : ℕ) (A : FreeAlg K m) : ModAugEq q A A := by
  simpa [ModAugEq] using inAugPow_zero_elem q

private lemma modAugEq_symm {q : ℕ} {A B : FreeAlg K m} (h : ModAugEq q A B) : ModAugEq q B A := by
  unfold ModAugEq at h ⊢
  rw [← neg_sub]
  exact inAugPow_neg h

private lemma modAugEq_trans {q : ℕ} {A B C : FreeAlg K m}
    (h1 : ModAugEq q A B) (h2 : ModAugEq q B C) : ModAugEq q A C := by
  unfold ModAugEq at *
  have heq : A - C = (A - B) + (B - C) := by abel
  rw [heq]
  exact inAugPow_add h1 h2

private lemma modAugEq_add {q : ℕ} {A₁ B₁ A₂ B₂ : FreeAlg K m}
    (h1 : ModAugEq q A₁ B₁) (h2 : ModAugEq q A₂ B₂) : ModAugEq q (A₁ + A₂) (B₁ + B₂) := by
  unfold ModAugEq at *
  have heq : (A₁ + A₂) - (B₁ + B₂) = (A₁ - B₁) + (A₂ - B₂) := by abel
  rw [heq]
  exact inAugPow_add h1 h2

private lemma modAugEq_sub {q : ℕ} {A₁ B₁ A₂ B₂ : FreeAlg K m}
    (h1 : ModAugEq q A₁ B₁) (h2 : ModAugEq q A₂ B₂) : ModAugEq q (A₁ - A₂) (B₁ - B₂) := by
  unfold ModAugEq at *
  have heq : (A₁ - A₂) - (B₁ - B₂) = (A₁ - B₁) - (A₂ - B₂) := by abel
  rw [heq]
  exact inAugPow_sub h1 h2

/-- Unique `K`-algebra endomorphism of `FreeAlg K m` sending `X ↦ xImg` and `τ_j ↦ r j`. -/
@[expose] def mkGenEndo (xImg : FreeAlg K m) (r : Fin (m + 1) → FreeAlg K m) :
    FreeAlg K m →ₐ[K] FreeAlg K m :=
  MonoidAlgebra.lift K (FreeAlg K m) (Word m)
    (FreeMonoid.lift fun s => match s with | none => xImg | some j => r j)

@[simp] lemma mkGenEndo_genX (xImg : FreeAlg K m) (r : Fin (m + 1) → FreeAlg K m) :
    mkGenEndo xImg r (genX K m) = xImg := by
  simp [mkGenEndo, genX]

@[simp] lemma mkGenEndo_genTau (xImg : FreeAlg K m) (r : Fin (m + 1) → FreeAlg K m)
    (j : Fin (m + 1)) : mkGenEndo xImg r (genTau K j) = r j := by
  simp [mkGenEndo, genTau]

/-- Unique `X`-fixing `K`-algebra endomorphism sending `τ_j ↦ r j`. -/
@[expose] def mkEndo (r : Fin (m + 1) → FreeAlg K m) : FreeAlg K m →ₐ[K] FreeAlg K m :=
  mkGenEndo (genX K m) r

@[simp] lemma mkEndo_genX (r : Fin (m + 1) → FreeAlg K m) : mkEndo r (genX K m) = genX K m :=
  mkGenEndo_genX _ _

@[simp] lemma mkEndo_genTau (r : Fin (m + 1) → FreeAlg K m) (j : Fin (m + 1)) :
    mkEndo r (genTau K j) = r j :=
  mkGenEndo_genTau _ _ j

private lemma freeAlg_algHom_ext {A : Type*} [Ring A] [Algebra K A]
    {Φ₁ Φ₂ : FreeAlg K m →ₐ[K] A}
    (hX : Φ₁ (genX K m) = Φ₂ (genX K m))
    (hTau : ∀ j : Fin (m + 1), Φ₁ (genTau K j) = Φ₂ (genTau K j)) : Φ₁ = Φ₂ := by
  have hmon : (Φ₁ : FreeAlg K m →* A).comp (MonoidAlgebra.of K (Word m)) =
      (Φ₂ : FreeAlg K m →* A).comp (MonoidAlgebra.of K (Word m)) := by
    refine FreeMonoid.hom_eq fun s => ?_
    cases s with
    | none => exact hX
    | some j => exact hTau j
  refine MonoidAlgebra.algHom_ext' hmon ?_
  ext

lemma algHom_word_inAugPow {Φ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hX : InAugPow 1 (Φ (genX K m))) (hTau : ∀ j, InAugPow 1 (Φ (genTau K j)))
    (w : Word m) : InAugPow (wordLen w) (Φ (MonoidAlgebra.of K (Word m) w)) := by
  induction w using FreeMonoid.mulRecOn with
  | one => simpa using inAugPow_zero _
  | of_mul s ws ih =>
    rw [map_mul, map_mul, wordLen_mul, wordLen_of]
    have hs : InAugPow 1 (Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s))) := by
      cases s with
      | none => exact hX
      | some j => exact hTau j
    exact inAugPow_mul hs ih

lemma algHom_preserves_inAugPow {Φ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hX : InAugPow 1 (Φ (genX K m))) (hTau : ∀ j, InAugPow 1 (Φ (genTau K j)))
    {q : ℕ} {P : FreeAlg K m} (hP : InAugPow q P) : InAugPow q (Φ P) := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single P, map_finsuppSum]
  rw [Finsupp.sum]
  refine inAugPow_sum _ fun w hw => ?_
  have hcw : P.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have hq : q ≤ wordLen w := by
    by_contra hlt
    exact hcw (hP w (Nat.lt_of_not_le hlt))
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_mul, AlgHom.commutes, ← Algebra.smul_def]
  exact inAugPow_smul _ (inAugPow_mono hq (algHom_word_inAugPow hX hTau w))

lemma modAugEq_algHom {Φ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hX : InAugPow 1 (Φ (genX K m))) (hTau : ∀ j, InAugPow 1 (Φ (genTau K j)))
    {q : ℕ} {A B : FreeAlg K m} (h : ModAugEq q A B) : ModAugEq q (Φ A) (Φ B) := by
  unfold ModAugEq at *
  rw [← map_sub]
  exact algHom_preserves_inAugPow hX hTau h

/-! ### Pure-`τ` Subalgebra Properties -/

private lemma isPureTau_zero : IsPureTau (0 : FreeAlg K m) := by simp [IsPureTau]

private lemma isPureTau_single {w : Word m} {c : K} (hw : (none : Sym m) ∉ FreeMonoid.toList w) :
    IsPureTau (MonoidAlgebra.single w c) := by
  classical
  intro u hu
  have heq : u = w := by
    by_contra hne
    rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hu
    exact hu rfl
  subst heq
  exact hw

private lemma isPureTau_algebraMap (c : K) : IsPureTau (algebraMap K (FreeAlg K m) c) :=
  isPureTau_single (by simp)

private lemma isPureTau_one : IsPureTau (1 : FreeAlg K m) := by
  rw [MonoidAlgebra.one_def]
  exact isPureTau_single (by simp)

lemma isPureTau_genTau (j : Fin (m + 1)) : IsPureTau (genTau K j) :=
  isPureTau_single (by simp)

private lemma isPureTau_add {A B : FreeAlg K m} (hA : IsPureTau A) (hB : IsPureTau B) :
    IsPureTau (A + B) := by
  classical
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  · exact hA w h
  · exact hB w h

private lemma isPureTau_neg {A : FreeAlg K m} (hA : IsPureTau A) : IsPureTau (-A) := by
  intro w hw
  exact hA w (by simpa using hw)

lemma isPureTau_sub {A B : FreeAlg K m} (hA : IsPureTau A) (hB : IsPureTau B) :
    IsPureTau (A - B) := by
  rw [sub_eq_add_neg]
  exact isPureTau_add hA (isPureTau_neg hB)

private lemma isPureTau_smul (c : K) {A : FreeAlg K m} (hA : IsPureTau A) : IsPureTau (c • A) := by
  intro w hw
  have hw' : A.coeff w ≠ 0 := by
    intro h0
    rw [Finsupp.mem_support_iff] at hw
    apply hw
    change c * A.coeff w = 0
    rw [h0, mul_zero]
  exact hA w (Finsupp.mem_support_iff.mpr hw')

private lemma isPureTau_sum {ι : Type*} (s : Finset ι) {f : ι → FreeAlg K m}
    (hf : ∀ i ∈ s, IsPureTau (f i)) : IsPureTau (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPureTau_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPureTau_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isPureTau_mul {A B : FreeAlg K m} (hA : IsPureTau A) (hB : IsPureTau B) :
    IsPureTau (A * B) := by
  classical
  rw [MonoidAlgebra.mul_def, Finsupp.sum]
  refine isPureTau_sum _ fun w₁ hw₁ => ?_
  rw [Finsupp.sum]
  refine isPureTau_sum _ fun w₂ hw₂ => isPureTau_single ?_
  rw [FreeMonoid.toList_mul, List.mem_append, not_or]
  exact ⟨hA w₁ hw₁, hB w₂ hw₂⟩

private lemma algHom_eq_on_isPureTau {A : Type*} [Ring A] [Algebra K A]
    {Φ₁ Φ₂ : FreeAlg K m →ₐ[K] A}
    (hTau : ∀ j : Fin (m + 1), Φ₁ (genTau K j) = Φ₂ (genTau K j))
    {P : FreeAlg K m} (hP : IsPureTau P) : Φ₁ P = Φ₂ P := by
  classical
  have hword : ∀ w : Word m, (none : Sym m) ∉ FreeMonoid.toList w →
      Φ₁ (MonoidAlgebra.of K (Word m) w) = Φ₂ (MonoidAlgebra.of K (Word m) w) := by
    intro w
    induction w using FreeMonoid.mulRecOn with
    | one =>
      intro _
      rw [map_one, map_one, map_one]
    | of_mul s ws ih =>
      intro hnw
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.mem_cons, not_or] at hnw
      cases s with
      | none => exact (hnw.1 rfl).elim
      | some j =>
        rw [map_mul, map_mul, map_mul]
        exact congrArg₂ (· * ·) (hTau j) (ih hnw.2)
  rw [← MonoidAlgebra.sum_coeff_single P, map_finsuppSum, map_finsuppSum, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
  exact congrArg _ (hword w (hP w hw))

lemma algHom_preserves_isPureTau {Φ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hTau : ∀ j : Fin (m + 1), IsPureTau (Φ (genTau K j)))
    {P : FreeAlg K m} (hP : IsPureTau P) : IsPureTau (Φ P) := by
  classical
  have hword : ∀ w : Word m, (none : Sym m) ∉ FreeMonoid.toList w →
      IsPureTau (Φ (MonoidAlgebra.of K (Word m) w)) := by
    intro w
    induction w using FreeMonoid.mulRecOn with
    | one =>
      intro _
      rw [map_one, map_one]
      exact isPureTau_one
    | of_mul s ws ih =>
      intro hnw
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.mem_cons, not_or] at hnw
      cases s with
      | none => exact (hnw.1 rfl).elim
      | some j =>
        rw [map_mul, map_mul]
        exact isPureTau_mul (hTau j) (ih hnw.2)
  rw [← MonoidAlgebra.sum_coeff_single P, map_finsuppSum, Finsupp.sum]
  refine isPureTau_sum _ fun w hw => ?_
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_mul, AlgHom.commutes, ← Algebra.smul_def]
  exact isPureTau_smul _ (hword w (hP w hw))

/-- Quotient homomorphism `π_{X=0}` sending `X ↦ 0` and `τ_j ↦ τ_j`. -/
private def killXHom : FreeAlg K m →ₐ[K] FreeAlg K m :=
  mkGenEndo 0 (genTau K)

@[simp] private lemma killXHom_genX : killXHom (genX K m) = 0 := mkGenEndo_genX _ _
@[simp] private lemma killXHom_genTau (j : Fin (m + 1)) : killXHom (genTau K j) = genTau K j :=
  mkGenEndo_genTau _ _ j

private lemma killXHom_eq_self_of_isPureTau {P : FreeAlg K m} (hP : IsPureTau P) : killXHom P = P :=
  algHom_eq_on_isPureTau (Φ₂ := AlgHom.id K (FreeAlg K m)) (fun j => by simp) hP

end FreeAlgBasics

section AutomorphismsAndFactorization
variable {K : Type*} [CommRing K] {m : ℕ}

/-- Universal evaluation homomorphism from `FreeAlg K m` into any `K`-algebra `A`. -/
@[expose] def evalFreeInAlg {A : Type*} [Ring A] [Algebra K A]
    (x : A) (tau : Fin (m + 1) → A) : FreeAlg K m →ₐ[K] A :=
  MonoidAlgebra.lift K A (Word m)
    (FreeMonoid.lift fun s => match s with | none => x | some j => tau j)

@[simp] lemma evalFreeInAlg_genX {A : Type*} [Ring A] [Algebra K A]
    (x : A) (tau : Fin (m + 1) → A) : evalFreeInAlg x tau (genX K m) = x := by
  simp [evalFreeInAlg, genX]

@[simp] lemma evalFreeInAlg_genTau {A : Type*} [Ring A] [Algebra K A]
    (x : A) (tau : Fin (m + 1) → A) (j : Fin (m + 1)) :
    evalFreeInAlg x tau (genTau K j) = tau j := by
  simp [evalFreeInAlg, genTau]

private lemma evalShearInAlg_map {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (Φ : A →ₐ[K] B) {dst : Fin (m + 1)} (p : ShearPoly K m dst) (regs : Fin (m + 1) → A) :
    Φ (evalShearInAlg p regs) = evalShearInAlg p (fun j => Φ (regs j)) := by
  unfold evalShearInAlg
  have hcomp : Φ.comp (MonoidAlgebra.lift K A (FreeMonoid (OtherReg m dst))
      (FreeMonoid.lift fun u => regs u.val)) =
      MonoidAlgebra.lift K B (FreeMonoid (OtherReg m dst))
      (FreeMonoid.lift fun u => Φ (regs u.val)) := by
    refine MonoidAlgebra.algHom_ext' ?_ ?_
    · refine FreeMonoid.hom_eq fun u => ?_
      simp
    · ext
  exact DFunLike.congr_fun hcomp p

/-- `X`-fixing `K`-algebra automorphism of `FreeAlg K m`, with left-to-right composition `comp`. -/
structure FreeAut (K : Type*) [CommRing K] (m : ℕ) where
  /-- Forward `K`-algebra endomorphism. -/
  hom : FreeAlg K m →ₐ[K] FreeAlg K m
  /-- Inverse `K`-algebra endomorphism. -/
  inv : FreeAlg K m →ₐ[K] FreeAlg K m
  hom_inv : hom.comp inv = AlgHom.id K (FreeAlg K m)
  inv_hom : inv.comp hom = AlgHom.id K (FreeAlg K m)
  hom_X : hom (genX K m) = genX K m

namespace FreeAut

@[ext] lemma ext {U V : FreeAut K m} (h : U.hom = V.hom) : U = V := by
  have hinv : U.inv = V.inv := by
    calc U.inv = (AlgHom.id K _).comp U.inv := rfl
      _ = (V.inv.comp V.hom).comp U.inv := by rw [V.inv_hom]
      _ = V.inv.comp (U.hom.comp U.inv) := by rw [← h]; rfl
      _ = V.inv.comp (AlgHom.id K _) := by rw [U.hom_inv]
      _ = V.inv := rfl
  cases U; cases V; simp_all

@[simp] lemma hom_inv_apply (U : FreeAut K m) (z : FreeAlg K m) : U.hom (U.inv z) = z :=
  DFunLike.congr_fun U.hom_inv z

@[simp] lemma inv_hom_apply (U : FreeAut K m) (z : FreeAlg K m) : U.inv (U.hom z) = z :=
  DFunLike.congr_fun U.inv_hom z

@[simp] lemma apply_hom_X (U : FreeAut K m) : U.hom (genX K m) = genX K m := U.hom_X

@[simp] lemma inv_X (U : FreeAut K m) : U.inv (genX K m) = genX K m := by
  calc U.inv (genX K m) = U.inv (U.hom (genX K m)) := by rw [U.hom_X]
    _ = genX K m := U.inv_hom_apply _

/-- Identity automorphism on `FreeAlg K m`. -/
@[expose] def id : FreeAut K m where
  hom := AlgHom.id K (FreeAlg K m)
  inv := AlgHom.id K (FreeAlg K m)
  hom_inv := rfl
  inv_hom := rfl
  hom_X := rfl

@[simp] lemma id_hom_apply (z : FreeAlg K m) : (FreeAut.id : FreeAut K m).hom z = z := rfl
@[simp] lemma id_inv_apply (z : FreeAlg K m) : (FreeAut.id : FreeAut K m).inv z = z := rfl

/-- Inverse automorphism `U⁻¹`. -/
@[expose] def symm (U : FreeAut K m) : FreeAut K m where
  hom := U.inv
  inv := U.hom
  hom_inv := U.inv_hom
  inv_hom := U.hom_inv
  hom_X := U.inv_X

@[simp] lemma symm_hom (U : FreeAut K m) : U.symm.hom = U.inv := rfl
@[simp] lemma symm_inv (U : FreeAut K m) : U.symm.inv = U.hom := rfl
@[simp] lemma symm_id : (FreeAut.id : FreeAut K m).symm = FreeAut.id := rfl
@[simp] lemma symm_symm (U : FreeAut K m) : U.symm.symm = U := rfl

/-- Composition `(U.comp V).hom = U.hom.comp V.hom` (`U ∘ V`). -/
@[expose] def comp (U V : FreeAut K m) : FreeAut K m where
  hom := U.hom.comp V.hom
  inv := V.inv.comp U.inv
  hom_inv := by
    calc (U.hom.comp V.hom).comp (V.inv.comp U.inv)
        = U.hom.comp ((V.hom.comp V.inv).comp U.inv) := rfl
      _ = U.hom.comp U.inv := by rw [V.hom_inv]; rfl
      _ = AlgHom.id K _ := U.hom_inv
  inv_hom := by
    calc (V.inv.comp U.inv).comp (U.hom.comp V.hom)
        = V.inv.comp ((U.inv.comp U.hom).comp V.hom) := rfl
      _ = V.inv.comp V.hom := by rw [U.inv_hom]; rfl
      _ = AlgHom.id K _ := V.inv_hom
  hom_X := by simp [V.hom_X, U.hom_X]

@[simp] lemma comp_assoc (A B C : FreeAut K m) : (A.comp B).comp C = A.comp (B.comp C) := rfl
@[simp] lemma id_comp (A : FreeAut K m) : (FreeAut.id (K := K) (m := m)).comp A = A := by
  apply FreeAut.ext; rfl
@[simp] lemma comp_id (A : FreeAut K m) : A.comp (FreeAut.id (K := K) (m := m)) = A := by
  apply FreeAut.ext; rfl
@[simp] lemma comp_symm (A : FreeAut K m) : A.comp A.symm = FreeAut.id := by
  apply FreeAut.ext; exact A.hom_inv
@[simp] lemma symm_comp (A : FreeAut K m) : A.symm.comp A = FreeAut.id := by
  apply FreeAut.ext; exact A.inv_hom
@[simp] lemma symm_comp_distrib (A B : FreeAut K m) : (A.comp B).symm = B.symm.comp A.symm := rfl

/-- Conjugation `S ∘ U ∘ S⁻¹`. -/
@[expose] def conj (S U : FreeAut K m) : FreeAut K m := (S.comp U).comp S.symm

private lemma conj_comp (A B U : FreeAut K m) :
    FreeAut.conj (A.comp B) U = FreeAut.conj A (FreeAut.conj B U) := by
  apply FreeAut.ext; rfl

private lemma conj_comp_self (S U : FreeAut K m) :
    (FreeAut.conj S U).comp S = S.comp U := by
  rw [FreeAut.conj, FreeAut.comp_assoc, FreeAut.symm_comp, FreeAut.comp_id]

/-- Left-to-right composition of a list of automorphisms. -/
@[expose] def listProd : List (FreeAut K m) → FreeAut K m
  | [] => FreeAut.id
  | U :: rest => U.comp (listProd rest)

@[simp] lemma listProd_nil : listProd ([] : List (FreeAut K m)) = FreeAut.id := rfl
@[simp] lemma listProd_cons (U : FreeAut K m) (rest : List (FreeAut K m)) :
    listProd (U :: rest) = U.comp (listProd rest) := rfl
@[simp] lemma listProd_append (xs ys : List (FreeAut K m)) :
    listProd (xs ++ ys) = (listProd xs).comp (listProd ys) := by
  induction xs with
  | nil => simp
  | cons U rest ih => simp [ih]

end FreeAut

/-- Linear substitution automorphism `Σ_φ` (`Definition 2.0`): `X ↦ X`, `τ_j ↦ τ_j + φ(j) X`. -/
@[expose] def sigmaAut (φ : Fin (m + 1) → K) : FreeAut K m where
  hom := mkEndo fun j => genTau K j + φ j • genX K m
  inv := mkEndo fun j => genTau K j + (-φ j) • genX K m
  hom_inv := by
    refine freeAlg_algHom_ext (by simp) fun j => ?_
    simp [add_assoc]
  inv_hom := by
    refine freeAlg_algHom_ext (by simp) fun j => ?_
    simp [add_assoc]
  hom_X := by simp

@[simp] lemma sigmaAut_zero : sigmaAut (0 : Fin (m + 1) → K) = FreeAut.id := by
  apply FreeAut.ext
  refine freeAlg_algHom_ext (by simp [sigmaAut]) fun j => by simp [sigmaAut]

@[simp] lemma sigmaAut_comp (φ ψ : Fin (m + 1) → K) :
    (sigmaAut φ).comp (sigmaAut ψ) = sigmaAut (φ + ψ) := by
  apply FreeAut.ext
  refine freeAlg_algHom_ext (by simp [FreeAut.comp, sigmaAut]) fun j => ?_
  simp [FreeAut.comp, sigmaAut, add_smul, add_assoc]

@[simp] lemma sigmaAut_symm (φ : Fin (m + 1) → K) : (sigmaAut φ).symm = sigmaAut (-φ) := by
  apply FreeAut.ext
  refine freeAlg_algHom_ext (by simp [FreeAut.symm, sigmaAut]) fun j => ?_
  simp [FreeAut.symm, sigmaAut]

lemma sigmaAut_inAugPow_one (φ : Fin (m + 1) → K) (j : Fin (m + 1)) :
    InAugPow 1 ((sigmaAut φ).hom (genTau K j)) := by
  simp only [sigmaAut, mkEndo_genTau]
  exact inAugPow_add (inAugPow_genTau j) (inAugPow_smul (φ j) inAugPow_genX)

private lemma killXHom_comp_sigmaAut (φ : Fin (m + 1) → K) :
    (killXHom (K := K) (m := m)).comp (sigmaAut φ).hom = killXHom :=
  freeAlg_algHom_ext (by simp [sigmaAut]) (fun j => by simp [sigmaAut])

/-- Clean-output automorphism `Σ_out` (`X ↦ X`, `τ_0 ↦ τ_0 + X^k`, `τ_{j+1} ↦ τ_{j+1}`). -/
@[expose] def outAut (k : ℕ) : FreeAut K m where
  hom := mkEndo (Function.update (genTau K) 0 (genTau K 0 + (genX K m) ^ k))
  inv := mkEndo (Function.update (genTau K) 0 (genTau K 0 - (genX K m) ^ k))
  hom_inv := by
    refine freeAlg_algHom_ext (by simp) fun j => ?_
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  inv_hom := by
    refine freeAlg_algHom_ext (by simp) fun j => ?_
    by_cases hj : j = 0
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  hom_X := by simp

private lemma pow_genX_inAugPow : ∀ k : ℕ, InAugPow k ((genX K m) ^ k)
  | 0 => by simpa using inAugPow_zero (1 : FreeAlg K m)
  | k + 1 => by
    rw [pow_succ, add_comm k 1]
    exact inAugPow_mul (pow_genX_inAugPow k) inAugPow_genX |> fun h => by simpa [add_comm] using h

private lemma outAut_inAugPow_one {k : ℕ} (hk : 1 ≤ k) (j : Fin (m + 1)) :
    InAugPow 1 ((outAut (K := K) (m := m) k).hom (genTau K j)) := by
  simp only [outAut, mkEndo_genTau]
  by_cases hj : j = 0
  · subst hj
    simp only [Function.update_self]
    exact inAugPow_add (inAugPow_genTau 0) (inAugPow_mono hk (pow_genX_inAugPow k))
  · simp only [Function.update_of_ne hj]
    exact inAugPow_genTau j

private lemma killXHom_comp_outAut {k : ℕ} (hk : 1 ≤ k) :
    (killXHom (K := K) (m := m)).comp (outAut (K := K) (m := m) k).hom = killXHom := by
  refine freeAlg_algHom_ext (by simp [outAut]) fun j => ?_
  simp only [AlgHom.comp_apply, outAut, mkEndo_genTau]
  by_cases hj : j = 0
  · subst hj
    have hk0 : k ≠ 0 := by omega
    simp [zero_pow hk0]
  · simp [Function.update_of_ne hj]

private lemma outAut_word_sub_inAugPow {k : ℕ} (hk : 1 ≤ k) (w : Word m) :
    InAugPow (wordLen w + k - 1)
      ((outAut (K := K) (m := m) k).hom (MonoidAlgebra.of K (Word m) w) -
        MonoidAlgebra.of K (Word m) w) := by
  induction w using FreeMonoid.mulRecOn with
  | one =>
    rw [map_one, map_one, sub_self]
    exact inAugPow_zero_elem _
  | of_mul s ws ih =>
    set Φ := (outAut (K := K) (m := m) k).hom
    set os := MonoidAlgebra.of K (Word m) (FreeMonoid.of s)
    set ows := MonoidAlgebra.of K (Word m) ws
    have hsplit : Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) -
        MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws) =
        (Φ os - os) * Φ ows + os * (Φ ows - ows) := by
      rw [map_mul, map_mul, sub_mul, mul_sub]
      abel
    rw [hsplit, wordLen_mul, wordLen_of]
    have hA : InAugPow k (Φ os - os) := by
      cases s with
      | none =>
        change InAugPow k ((outAut k).hom (genX K m) - genX K m)
        rw [(outAut k).hom_X, sub_self]
        exact inAugPow_zero_elem k
      | some j =>
        change InAugPow k ((outAut k).hom (genTau K j) - genTau K j)
        simp only [outAut, mkEndo_genTau]
        by_cases hj : j = 0
        · subst hj; simp [pow_genX_inAugPow]
        · simp [Function.update_of_ne hj, inAugPow_zero_elem]
    have hB : InAugPow (wordLen ws) (Φ ows) :=
      algHom_word_inAugPow (by simpa using inAugPow_genX)
        (outAut_inAugPow_one hk) ws
    have h1 : InAugPow (1 + wordLen ws + k - 1) ((Φ os - os) * Φ ows) := by
      have hm := inAugPow_mul hA hB
      have heq : k + wordLen ws = 1 + wordLen ws + k - 1 := by omega
      rwa [← heq]
    have h2 : InAugPow (1 + wordLen ws + k - 1) (os * (Φ ows - ows)) := by
      have hos : InAugPow 1 os := inAugPow_single (by simp [wordLen_of])
      have hm := inAugPow_mul hos ih
      by_cases hws : wordLen ws = 0
      · have hws1 : ws = 1 := wordLen_eq_zero_iff.mp hws
        have hows : Φ ows - ows = 0 := by
          simp only [ows, hws1, map_one, sub_self]
        rw [hows, mul_zero]
        exact inAugPow_zero_elem _
      · have heq : 1 + (wordLen ws + k - 1) = 1 + wordLen ws + k - 1 := by omega
        rwa [← heq]
    exact inAugPow_add h1 h2

/-- Key identity in `Theorem 34.1(2)–(3)`: `Σ_out(u) ≡ u (mod 𝔪^{k+1})` for `u ∈ 𝔪^2`, `k ≥ 2`. -/
private lemma outAut_modAugEq_self {k : ℕ} (hk : 2 ≤ k) {u : FreeAlg K m} (hu : InAugPow 2 u) :
    ModAugEq (k + 1) ((outAut (K := K) (m := m) k).hom u) u := by
  classical
  unfold ModAugEq
  have hsum : (outAut (K := K) (m := m) k).hom u - u =
      ∑ w ∈ u.coeff.support,
        ((outAut (K := K) (m := m) k).hom (MonoidAlgebra.single w (u.coeff w)) -
          MonoidAlgebra.single w (u.coeff w)) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single u]
    rw [map_finsuppSum, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  rw [hsum]
  refine inAugPow_sum _ fun w hw => ?_
  have hcw : u.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
  have hw2 : 2 ≤ wordLen w := by
    by_contra hlt
    exact hcw (hu w (Nat.lt_of_not_le hlt))
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_mul, AlgHom.commutes, ← mul_sub,
    ← Algebra.smul_def]
  refine inAugPow_smul _ (inAugPow_mono (by omega) (outAut_word_sub_inAugPow (by omega) w))

/-! ### Instruction & Program Automorphisms and Bridge to `evalProgInAlg` -/

private lemma evalShearInAlg_isPureTau {dst : Fin (m + 1)} (poly : ShearPoly K m dst) :
    IsPureTau (evalShearInAlg poly (initRegsFree K m)) := by
  classical
  have hword : ∀ w : FreeMonoid (OtherReg m dst),
      IsPureTau (FreeMonoid.lift (fun u => initRegsFree K m u.val) w) := by
    intro w
    induction w using FreeMonoid.mulRecOn with
    | one =>
      rw [map_one]
      exact isPureTau_one
    | of_mul u ws ih =>
      rw [map_mul]
      exact isPureTau_mul (isPureTau_genTau u.val) ih
  unfold evalShearInAlg
  rw [MonoidAlgebra.lift_apply, Finsupp.sum]
  exact isPureTau_sum _ fun w _ => isPureTau_smul _ (hword w)

private lemma evalShearInAlg_congr {A : Type*} [Ring A] [Algebra K A] {dst : Fin (m + 1)}
    (poly : ShearPoly K m dst) {r₁ r₂ : Fin (m + 1) → A}
    (h : ∀ j, j ≠ dst → r₁ j = r₂ j) :
    evalShearInAlg poly r₁ = evalShearInAlg poly r₂ := by
  unfold evalShearInAlg
  congr 2
  ext u : 1
  exact h u.val u.property

/-- Elementary shear automorphism `E_{dst, poly}`. -/
private def shearAut (dst : Fin (m + 1)) (poly : ShearPoly K m dst) : FreeAut K m where
  hom := mkEndo (Function.update (genTau K) dst
    (genTau K dst + evalShearInAlg poly (initRegsFree K m)))
  inv := mkEndo (Function.update (genTau K) dst
    (genTau K dst - evalShearInAlg poly (initRegsFree K m)))
  hom_inv := by
    refine freeAlg_algHom_ext (by simp) fun j => ?_
    by_cases hj : j = dst
    · subst hj
      simp only [AlgHom.comp_apply, mkEndo_genTau, Function.update_self, map_sub, AlgHom.id_apply]
      rw [evalShearInAlg_map]
      have hsame : evalShearInAlg poly (fun i =>
          mkEndo (Function.update (genTau K) j
            (genTau K j + evalShearInAlg poly (initRegsFree K m)))
            (initRegsFree K m i)) = evalShearInAlg poly (initRegsFree K m) :=
        evalShearInAlg_congr poly fun i hi => by simp [initRegsFree, Function.update_of_ne hi]
      rw [hsame]
      abel
    · simp [Function.update_of_ne hj]
  inv_hom := by
    refine freeAlg_algHom_ext (by simp) fun j => ?_
    by_cases hj : j = dst
    · subst hj
      simp only [AlgHom.comp_apply, mkEndo_genTau, Function.update_self, map_add, AlgHom.id_apply]
      rw [evalShearInAlg_map]
      have hsame : evalShearInAlg poly (fun i =>
          mkEndo (Function.update (genTau K) j
            (genTau K j - evalShearInAlg poly (initRegsFree K m)))
            (initRegsFree K m i)) = evalShearInAlg poly (initRegsFree K m) :=
        evalShearInAlg_congr poly fun i hi => by simp [initRegsFree, Function.update_of_ne hi]
      rw [hsame]
      abel
    · simp [Function.update_of_ne hj]
  hom_X := by simp

/-- Automorphism induced by a single instruction `I`. -/
private def instrAut : RegInstr K m → FreeAut K m
  | .shear dst poly => shearAut dst poly
  | .call dst lam   => sigmaAut (Pi.single dst lam)

/-- Automorphism `B_0 ∘ K_1 ∘ B_1 ∘ ⋯ ∘ K_C ∘ B_C` induced by program `P`. -/
def progAut : RegProg K m → FreeAut K m
  | [] => FreeAut.id
  | I :: rest => (instrAut I).comp (progAut rest)

private lemma evalInstrInAlg_eq_comp {A : Type*} [Ring A] [Algebra K A]
    (x : A) (I : RegInstr K m) (regs : Fin (m + 1) → A) :
    evalFreeInAlg x regs ∘ (fun j => (instrAut I).hom (genTau K j)) =
      evalInstrInAlg x I regs := by
  funext j
  cases I with
  | shear dst poly =>
    simp only [Function.comp_apply, instrAut, shearAut, mkEndo_genTau, evalInstrInAlg]
    by_cases hj : j = dst
    · subst hj
      simp only [Function.update_self, map_add, evalFreeInAlg_genTau]
      rw [evalShearInAlg_map]
      congr 1
      exact evalShearInAlg_congr poly fun i _ => evalFreeInAlg_genTau x regs i
    · simp [Function.update_of_ne hj]
  | call dst lam =>
    simp only [Function.comp_apply, instrAut, sigmaAut, mkEndo_genTau, evalInstrInAlg,
      map_add, map_smul, evalFreeInAlg_genTau, evalFreeInAlg_genX]
    by_cases hj : j = dst
    · subst hj; simp
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

private lemma evalFreeInAlg_comp_instrAut {A : Type*} [Ring A] [Algebra K A]
    (x : A) (I : RegInstr K m) (regs : Fin (m + 1) → A) :
    (evalFreeInAlg x regs).comp (instrAut I).hom = evalFreeInAlg x (evalInstrInAlg x I regs) := by
  refine freeAlg_algHom_ext (by simp [(instrAut I).hom_X]) fun j => ?_
  simpa using congrFun (evalInstrInAlg_eq_comp x I regs) j

/-- Universal evaluation theorem: executing `P` in any `K`-algebra `A` equals evaluating the
    symbolic output `(progAut P).hom (genTau K j)` via `evalFreeInAlg x tau`. -/
private theorem evalProgInAlg_eq_evalFreeInAlg {A : Type*} [Ring A] [Algebra K A]
    (x : A) (P : RegProg K m) (tau : Fin (m + 1) → A) :
    (evalFreeInAlg x tau).comp (progAut P).hom = evalFreeInAlg x (evalProgInAlg x P tau) := by
  induction P generalizing tau with
  | nil => rfl
  | cons I rest ih =>
    simp only [progAut, FreeAut.comp, evalProgInAlg, List.foldl_cons]
    calc (evalFreeInAlg x tau).comp ((instrAut I).hom.comp (progAut rest).hom)
        = ((evalFreeInAlg x tau).comp (instrAut I).hom).comp (progAut rest).hom := rfl
      _ = (evalFreeInAlg x (evalInstrInAlg x I tau)).comp (progAut rest).hom := by
          rw [evalFreeInAlg_comp_instrAut]
      _ = evalFreeInAlg x (List.foldl (fun st J => evalInstrInAlg x J st)
            (evalInstrInAlg x I tau) rest) := ih _

theorem evalProgInAlg_apply_eq {A : Type*} [Ring A] [Algebra K A]
    (x : A) (P : RegProg K m) (tau : Fin (m + 1) → A) (j : Fin (m + 1)) :
    evalProgInAlg x P tau j = evalFreeInAlg x tau ((progAut P).hom (genTau K j)) := by
  have h := DFunLike.congr_fun (evalProgInAlg_eq_evalFreeInAlg x P tau) (genTau K j)
  simpa using h.symm

theorem evalProgFree_eq_progAut (P : RegProg K m) (j : Fin (m + 1)) :
    evalProgFree P j = (progAut P).hom (genTau K j) := by
  rw [evalProgFree, evalProgInAlg_apply_eq]
  have hid : evalFreeInAlg (genX K m) (initRegsFree K m) = AlgHom.id K (FreeAlg K m) :=
    freeAlg_algHom_ext (by simp) (fun i => by simp [initRegsFree])
  rw [hid, AlgHom.id_apply]

theorem cleanlyComputesPowFree_to_inAlg {P : RegProg K m} {k : ℕ}
    (h : CleanlyComputesPowFree P k) (A : Type*) [Ring A] [Algebra K A] :
    CleanlyComputesPowInAlg A P k := by
  intro x tau
  rcases h with ⟨h0, hj⟩
  refine ⟨?_, fun j => ?_⟩
  · rw [evalProgInAlg_apply_eq, ← evalProgFree_eq_progAut, h0, map_add, map_pow,
      evalFreeInAlg_genTau, evalFreeInAlg_genX]
  · rw [evalProgInAlg_apply_eq, ← evalProgFree_eq_progAut, hj j, evalFreeInAlg_genTau]

theorem cleanlyComputesPowFree_iff_inAlg {K : Type u} [CommRing K] {m : ℕ}
    (P : RegProg K m) (k : ℕ) :
    CleanlyComputesPowFree P k ↔
      ∀ (A : Type u) [Ring A] [Algebra K A], CleanlyComputesPowInAlg A P k := by
  refine ⟨fun h A _ _ => cleanlyComputesPowFree_to_inAlg h A, fun h => ?_⟩
  exact h (FreeAlg K m) (genX K m) (initRegsFree K m)

/-! ### Constant Elimination, Linear `GL(V_τ)` Absorption, and `Lemma 2.1` -/

/-- Pure-`τ` automorphism (`B_e`, `S_r`, `G_r'`, `L_r`, `G̃_r`). -/
@[expose] def IsPureTauAut (S : FreeAut K m) : Prop :=
  (∀ j, IsPureTau (S.hom (genTau K j))) ∧ (∀ j, IsPureTau (S.inv (genTau K j)))

/-- Unipotent pure-`τ` automorphism (`Definition 2.0`): `G̃(X) = X`, `G̃(𝒜) = 𝒜`,
    and `G̃(τ_j) - τ_j ∈ 𝔪_τ^2`. -/
@[expose] def IsUnipotentAut (G : FreeAut K m) : Prop :=
  IsPureTauAut G ∧ (∀ j : Fin (m + 1), InAugPow 2 (G.hom (genTau K j) - genTau K j))

lemma isPureTauAut_id : IsPureTauAut (FreeAut.id (K := K) (m := m)) :=
  ⟨isPureTau_genTau, isPureTau_genTau⟩

lemma isPureTauAut_comp {A B : FreeAut K m} (hA : IsPureTauAut A) (hB : IsPureTauAut B) :
    IsPureTauAut (A.comp B) :=
  ⟨fun j => algHom_preserves_isPureTau hA.1 (hB.1 j),
   fun j => algHom_preserves_isPureTau hB.2 (hA.2 j)⟩

lemma isPureTauAut_symm {A : FreeAut K m} (hA : IsPureTauAut A) : IsPureTauAut A.symm :=
  ⟨hA.2, hA.1⟩

private lemma isPureTauAut_shear (dst : Fin (m + 1)) (poly : ShearPoly K m dst) :
    IsPureTauAut (shearAut dst poly) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only [shearAut, mkEndo_genTau]
    by_cases hj : j = dst
    · subst hj; simp only [Function.update_self]
      exact isPureTau_add (isPureTau_genTau j) (evalShearInAlg_isPureTau poly)
    · simp [Function.update_of_ne hj, isPureTau_genTau]
  · simp only [shearAut, mkEndo_genTau]
    by_cases hj : j = dst
    · subst hj; simp only [Function.update_self]
      exact isPureTau_sub (isPureTau_genTau j) (evalShearInAlg_isPureTau poly)
    · simp [Function.update_of_ne hj, isPureTau_genTau]

/-- Pure scalar translation `T_c` (`τ_j ↦ τ_j + c_j`). -/
private def transAut (c : Fin (m + 1) → K) : FreeAut K m where
  hom := mkEndo fun j => genTau K j + algebraMap K (FreeAlg K m) (c j)
  inv := mkEndo fun j => genTau K j - algebraMap K (FreeAlg K m) (c j)
  hom_inv := freeAlg_algHom_ext (by simp) fun j => by
    simp only [AlgHom.comp_apply, mkEndo_genTau, map_sub, AlgHom.commutes, AlgHom.id_apply]
    abel
  inv_hom := freeAlg_algHom_ext (by simp) fun j => by
    simp only [AlgHom.comp_apply, mkEndo_genTau, map_add, AlgHom.commutes, AlgHom.id_apply]
    abel
  hom_X := by simp

private lemma isPureTauAut_trans (c : Fin (m + 1) → K) : IsPureTauAut (transAut c) :=
  ⟨fun j => by
    simp only [transAut, mkEndo_genTau]
    exact isPureTau_add (isPureTau_genTau j) (isPureTau_algebraMap (c j)),
   fun j => by
    simp only [transAut, mkEndo_genTau]
    exact isPureTau_sub (isPureTau_genTau j) (isPureTau_algebraMap (c j))⟩

private lemma conj_transAut_sigmaAut (c ψ : Fin (m + 1) → K) :
    FreeAut.conj (transAut c) (sigmaAut ψ) = sigmaAut ψ := by
  apply FreeAut.ext
  refine freeAlg_algHom_ext (by simp) fun j => ?_
  simp only [FreeAut.conj, FreeAut.comp, FreeAut.symm, AlgHom.comp_apply,
    transAut, sigmaAut, mkEndo_genTau, mkEndo_genX, map_sub, map_add, map_smul, AlgHom.commutes]
  abel

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → FreeAlg K m) (w : Word m) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

private lemma coeff_genTau_of_some (i r : Fin (m + 1)) :
    (genTau K i).coeff (FreeMonoid.of (some r)) = if i = r then 1 else 0 := by
  classical
  rw [genTau, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hir : i = r
  · subst hir; simp
  · have hne : (FreeMonoid.of (some i) : Word m) ≠ FreeMonoid.of (some r) :=
      fun h => hir (Option.some.inj (FreeMonoid.of_injective h))
    simp [hir, hne]

private lemma coeff_genTau_of_none (i : Fin (m + 1)) :
    (genTau K i).coeff (FreeMonoid.of none) = 0 := by
  classical
  rw [genTau, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hne : (FreeMonoid.of (some i) : Word m) ≠ FreeMonoid.of none :=
    fun h => by cases FreeMonoid.of_injective h
  simp [hne]

private lemma coeff_genX_of_none : (genX K m).coeff (FreeMonoid.of none) = 1 := by
  classical
  simp [genX, MonoidAlgebra.coeff_single]

lemma coeff_genX_of_some (r : Fin (m + 1)) :
    (genX K m).coeff (FreeMonoid.of (some r)) = 0 := by
  classical
  rw [genX, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hne : (FreeMonoid.of none : Word m) ≠ FreeMonoid.of (some r) :=
    fun h => by cases FreeMonoid.of_injective h
  simp [hne]

/-- Homogeneous length-`1` `τ`-part of an endomorphism `Φ`. -/
private def linHom (Φ : FreeAlg K m →ₐ[K] FreeAlg K m) : FreeAlg K m →ₐ[K] FreeAlg K m :=
  mkEndo fun j => ∑ i : Fin (m + 1),
    ((Φ (genTau K j)).coeff (FreeMonoid.of (some i))) • genTau K i

private lemma inAugPow_two_sub_linPart {P : FreeAlg K m}
    (hPure : IsPureTau P) (hP1 : InAugPow 1 P) :
    InAugPow 2 (P - ∑ i : Fin (m + 1), (P.coeff (FreeMonoid.of (some i))) • genTau K i) := by
  intro w hw
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_finset_sum]
  cases w using FreeMonoid.mulCasesOn with
  | one =>
    have h0 : P.coeff 1 = 0 := hP1 1 (by simp)
    have hsum : ∑ i : Fin (m + 1),
        ((P.coeff (FreeMonoid.of (some i))) • genTau K i).coeff 1 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, inAugPow_genTau i 1 (by simp), mul_zero]
    rw [h0, hsum, sub_self]
  | of_mul s ws =>
    rw [wordLen_mul, wordLen_of] at hw
    have hws : ws = 1 := wordLen_eq_zero_iff.mp (by omega)
    subst hws
    rw [mul_one]
    cases s with
    | none =>
      have hp0 : P.coeff (FreeMonoid.of none) = 0 := by
        by_contra hc
        have hmem := hPure (FreeMonoid.of none) (Finsupp.mem_support_iff.mpr hc)
        simp at hmem
      have hsum : ∑ i : Fin (m + 1),
          ((P.coeff (FreeMonoid.of (some i))) • genTau K i).coeff (FreeMonoid.of none) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_genTau_of_none, mul_zero]
      rw [hp0, hsum, sub_self]
    | some r =>
      have hsum : ∑ i : Fin (m + 1),
          ((P.coeff (FreeMonoid.of (some i))) • genTau K i).coeff (FreeMonoid.of (some r)) =
          P.coeff (FreeMonoid.of (some r)) := by
        simp_rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_genTau_of_some]
        simp
      rw [hsum, sub_self]

private lemma coeff_of_some_apply_pureTau_augOne {Φ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hX : InAugPow 1 (Φ (genX K m))) (hAug : ∀ r, InAugPow 1 (Φ (genTau K r)))
    {P : FreeAlg K m} (hPure : IsPureTau P) (hP1 : InAugPow 1 P) (i : Fin (m + 1)) :
    (Φ P).coeff (FreeMonoid.of (some i)) =
      ∑ r : Fin (m + 1), P.coeff (FreeMonoid.of (some r)) *
        (Φ (genTau K r)).coeff (FreeMonoid.of (some i)) := by
  set L : FreeAlg K m := ∑ r : Fin (m + 1), (P.coeff (FreeMonoid.of (some r))) • genTau K r
  have hrem : InAugPow 2 (Φ (P - L)) :=
    algHom_preserves_inAugPow hX hAug (inAugPow_two_sub_linPart hPure hP1)
  have h0 : (Φ (P - L)).coeff (FreeMonoid.of (some i)) = 0 :=
    hrem (FreeMonoid.of (some i)) (by simp [wordLen_of])
  rw [map_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at h0
  rw [h0]
  simp only [L, map_sum, map_smul, coeff_finset_sum, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]

private lemma linHom_id : linHom (AlgHom.id K (FreeAlg K m)) = AlgHom.id K (FreeAlg K m) := by
  refine freeAlg_algHom_ext (by simp [linHom]) fun j => ?_
  simp only [linHom, mkEndo_genTau, AlgHom.id_apply, coeff_genTau_of_some]
  simp

private lemma linHom_idem (Φ : FreeAlg K m →ₐ[K] FreeAlg K m) : linHom (linHom Φ) = linHom Φ := by
  refine freeAlg_algHom_ext (by simp [linHom]) fun j => ?_
  simp only [linHom, mkEndo_genTau]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [coeff_finset_sum]
  simp_rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_genTau_of_some]
  simp

private lemma linHom_comp {Φ Ψ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hΦX : InAugPow 1 (Φ (genX K m))) (hΦAug : ∀ r, InAugPow 1 (Φ (genTau K r)))
    (hΨPure : ∀ j, IsPureTau (Ψ (genTau K j))) (hΨAug : ∀ j, InAugPow 1 (Ψ (genTau K j))) :
    (linHom Φ).comp (linHom Ψ) = linHom (Φ.comp Ψ) := by
  refine freeAlg_algHom_ext (by simp [linHom]) fun j => ?_
  simp only [AlgHom.comp_apply, linHom, mkEndo_genTau, map_sum, map_smul]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, coeff_of_some_apply_pureTau_augOne hΦX hΦAug (hΨPure j) (hΨAug j) i]

lemma inv_inAugPow_one_of_hom {G : FreeAut K m}
    (hHom : ∀ j, InAugPow 1 (G.hom (genTau K j))) (j : Fin (m + 1)) :
    InAugPow 1 (G.inv (genTau K j)) := by
  rw [inAugPow_one_iff_coeff_one]
  set c : K := (G.inv (genTau K j)).coeff 1
  set Q : FreeAlg K m := G.inv (genTau K j) - algebraMap K (FreeAlg K m) c
  have hQ1 : InAugPow 1 Q := by
    rw [inAugPow_one_iff_coeff_one, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have hac : (algebraMap K (FreeAlg K m) c).coeff 1 = c := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hac, sub_self]
  have hGQ : InAugPow 1 (G.hom Q) :=
    algHom_preserves_inAugPow (by simpa [G.hom_X] using inAugPow_genX) hHom hQ1
  have happ : G.hom (G.inv (genTau K j)) = algebraMap K (FreeAlg K m) c + G.hom Q := by
    have : G.inv (genTau K j) = algebraMap K (FreeAlg K m) c + Q := by simp [Q]
    rw [this, map_add, AlgHom.commutes]
  rw [G.hom_inv_apply] at happ
  have h1 := congrArg (fun P => P.coeff 1) happ
  rw [inAugPow_genTau j 1 (by simp), MonoidAlgebra.coeff_add, Finsupp.add_apply,
    hGQ 1 (by simp), add_zero] at h1
  have hac : (algebraMap K (FreeAlg K m) c).coeff 1 = c := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hac] at h1
  exact h1.symm

/-- Invertible linear part `L ∈ GL(V_τ)` extended to `FreeAut K m`. -/
private def linAut (G : FreeAut K m) (hPure : IsPureTauAut G)
    (hAug : ∀ j, InAugPow 1 (G.hom (genTau K j))) : FreeAut K m where
  hom := linHom G.hom
  inv := linHom G.inv
  hom_inv := by
    rw [linHom_comp (by simpa [G.hom_X] using inAugPow_genX) hAug hPure.2
      (inv_inAugPow_one_of_hom hAug), G.hom_inv, linHom_id]
  inv_hom := by
    rw [linHom_comp (by simpa [G.inv_X] using inAugPow_genX) (inv_inAugPow_one_of_hom hAug)
      hPure.1 hAug, G.inv_hom, linHom_id]
  hom_X := by simp [linHom]

private lemma conj_linAut_sigmaAut (G : FreeAut K m) (hPure : IsPureTauAut G)
    (hAug : ∀ j, InAugPow 1 (G.hom (genTau K j))) (ψ : Fin (m + 1) → K) :
    ∃ φ : Fin (m + 1) → K, FreeAut.conj (linAut G hPure hAug) (sigmaAut ψ) = sigmaAut φ := by
  obtain ⟨L, hL_def⟩ : ∃ L, L = linAut G hPure hAug := ⟨_, rfl⟩
  rw [← hL_def]
  refine ⟨fun j => ∑ i : Fin (m + 1),
      ((G.inv (genTau K j)).coeff (FreeMonoid.of (some i))) * ψ i, ?_⟩
  apply FreeAut.ext
  refine freeAlg_algHom_ext (by simp) fun j => ?_
  have hexp : (sigmaAut ψ).hom (L.inv (genTau K j)) =
      L.inv (genTau K j) +
      (∑ i : Fin (m + 1), ((G.inv (genTau K j)).coeff (FreeMonoid.of (some i))) * ψ i) •
        genX K m := by
    have hLinv : L.inv (genTau K j) = linHom G.inv (genTau K j) := by rw [hL_def]; rfl
    rw [hLinv]
    simp only [linHom, mkEndo_genTau, map_sum, map_smul, sigmaAut, smul_add, smul_smul,
      Finset.sum_add_distrib, ← Finset.sum_smul]
  dsimp only [FreeAut.conj, FreeAut.comp, FreeAut.symm, AlgHom.comp_apply]
  change L.hom ((sigmaAut ψ).hom (L.inv (genTau K j))) = _
  rw [hexp, map_add, map_smul, L.hom_inv_apply, L.hom_X]
  simp [sigmaAut]

private lemma exists_augOne_pureTau_conj {S : FreeAut K m} (hS : IsPureTauAut S)
    (ψ : Fin (m + 1) → K) :
    ∃ G' : FreeAut K m,
      IsPureTauAut G' ∧
      (∀ j, InAugPow 1 (G'.hom (genTau K j))) ∧
      FreeAut.conj S (sigmaAut ψ) = FreeAut.conj G' (sigmaAut ψ) := by
  obtain ⟨c, hc_def⟩ : ∃ c : Fin (m + 1) → K, c = fun j => (S.hom (genTau K j)).coeff 1 := ⟨_, rfl⟩
  obtain ⟨G', hG'_def⟩ : ∃ G' : FreeAut K m, G' = S.comp (transAut (-c)) := ⟨_, rfl⟩
  have hG'Pure : IsPureTauAut G' := by
    rw [hG'_def]
    exact isPureTauAut_comp hS (isPureTauAut_trans (-c))
  have hG'Aug : ∀ j, InAugPow 1 (G'.hom (genTau K j)) := by
    intro j
    rw [inAugPow_one_iff_coeff_one]
    have hGj : G'.hom (genTau K j) = S.hom (genTau K j) - algebraMap K (FreeAlg K m) (c j) := by
      rw [hG'_def]
      dsimp only [FreeAut.comp, transAut]
      rw [AlgHom.comp_apply, mkEndo_genTau, Pi.neg_apply, map_add, AlgHom.commutes, map_neg]
      abel
    rw [hGj, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have hac : (algebraMap K (FreeAlg K m) (c j)).coeff 1 = c j := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hac, hc_def]
    exact sub_self _
  have hS_eq : S = G'.comp (transAut c) := by
    apply FreeAut.ext
    refine freeAlg_algHom_ext (by simp) fun j => ?_
    rw [hG'_def]
    simp only [FreeAut.comp, transAut, AlgHom.comp_apply, mkEndo_genTau, Pi.neg_apply,
      map_add, AlgHom.commutes, map_neg]
    abel
  refine ⟨G', hG'Pure, hG'Aug, ?_⟩
  calc FreeAut.conj S (sigmaAut ψ)
      = FreeAut.conj (G'.comp (transAut c)) (sigmaAut ψ) := by rw [hS_eq]
    _ = FreeAut.conj G' (FreeAut.conj (transAut c) (sigmaAut ψ)) := FreeAut.conj_comp _ _ _
    _ = FreeAut.conj G' (sigmaAut ψ) := by rw [conj_transAut_sigmaAut]

private lemma exists_unipotent_of_augOne_conj {G' : FreeAut K m}
    (hG'Pure : IsPureTauAut G') (hG'Aug : ∀ j, InAugPow 1 (G'.hom (genTau K j)))
    (ψ : Fin (m + 1) → K) :
    ∃ (G : FreeAut K m) (φ : Fin (m + 1) → K),
      IsUnipotentAut G ∧ FreeAut.conj G' (sigmaAut ψ) = FreeAut.conj G (sigmaAut φ) := by
  obtain ⟨L, hL_def⟩ : ∃ L, L = linAut G' hG'Pure hG'Aug := ⟨_, rfl⟩
  obtain ⟨Gtilde, hGt_def⟩ : ∃ Gtilde, Gtilde = G'.comp L.symm := ⟨_, rfl⟩
  have hL_hom : L.hom = linHom G'.hom := by rw [hL_def]; rfl
  have hL_inv : L.inv = linHom G'.inv := by rw [hL_def]; rfl
  have hGt_hom : Gtilde.hom = G'.hom.comp L.inv := by rw [hGt_def]; rfl
  have hLPure : IsPureTauAut L := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [hL_hom]
      simp only [linHom, mkEndo_genTau]
      exact isPureTau_sum _ fun i _ => isPureTau_smul _ (isPureTau_genTau i)
    · rw [hL_inv]
      simp only [linHom, mkEndo_genTau]
      exact isPureTau_sum _ fun i _ => isPureTau_smul _ (isPureTau_genTau i)
  have hGtPure : IsPureTauAut Gtilde := by
    rw [hGt_def]
    exact isPureTauAut_comp hG'Pure (isPureTauAut_symm hLPure)
  have hLAugInv : ∀ j, InAugPow 1 (L.inv (genTau K j)) := by
    intro j
    rw [hL_inv]
    simp only [linHom, mkEndo_genTau]
    exact inAugPow_sum _ fun i _ => inAugPow_smul _ (inAugPow_genTau i)
  have hGtAug : ∀ j, InAugPow 1 (Gtilde.hom (genTau K j)) := by
    intro j
    rw [hGt_hom, AlgHom.comp_apply]
    exact algHom_preserves_inAugPow (by simpa using inAugPow_genX) hG'Aug (hLAugInv j)
  have hGtLin : linHom Gtilde.hom = AlgHom.id K (FreeAlg K m) := by
    have hcomp : linHom (G'.hom.comp L.inv) = (linHom G'.hom).comp (linHom L.inv) :=
      (linHom_comp (by simpa using inAugPow_genX) hG'Aug hLPure.2 hLAugInv).symm
    rw [hGt_hom, hcomp, ← hL_hom, hL_inv, linHom_idem, ← hL_inv]
    exact L.hom_inv
  have hGtUni : IsUnipotentAut Gtilde := by
    refine ⟨hGtPure, fun j => ?_⟩
    have hsub := inAugPow_two_sub_linPart (hGtPure.1 j) (hGtAug j)
    have hlinj : (∑ i : Fin (m + 1),
        ((Gtilde.hom (genTau K j)).coeff (FreeMonoid.of (some i))) • genTau K i) = genTau K j := by
      have hlin_app : linHom Gtilde.hom (genTau K j) =
          ∑ i : Fin (m + 1),
            ((Gtilde.hom (genTau K j)).coeff (FreeMonoid.of (some i))) • genTau K i := by
        simp [linHom]
      rw [← hlin_app, hGtLin, AlgHom.id_apply]
    rwa [hlinj] at hsub
  obtain ⟨φ, hφ⟩ := conj_linAut_sigmaAut G' hG'Pure hG'Aug ψ
  rw [← hL_def] at hφ
  have hG'_eq : G' = Gtilde.comp L := by
    rw [hGt_def, FreeAut.comp_assoc, FreeAut.symm_comp, FreeAut.comp_id]
  refine ⟨Gtilde, φ, hGtUni, ?_⟩
  calc FreeAut.conj G' (sigmaAut ψ)
      = FreeAut.conj (Gtilde.comp L) (sigmaAut ψ) := by rw [hG'_eq]
    _ = FreeAut.conj Gtilde (FreeAut.conj L (sigmaAut ψ)) := FreeAut.conj_comp _ _ _
    _ = FreeAut.conj Gtilde (sigmaAut φ) := by rw [hφ]

/-- Single-call unipotent conjugation (`core step of Lemma 2.1`): for any pure-`τ` automorphism
    `S` and covector `ψ`, `S ∘ Σ_ψ ∘ S⁻¹ = G̃ ∘ Σ_φ ∘ G̃⁻¹` for a unipotent `G̃`. -/
private lemma single_call_unipotent_conj {S : FreeAut K m}
    (hS : IsPureTauAut S) (ψ : Fin (m + 1) → K) :
    ∃ (G : FreeAut K m) (φ : Fin (m + 1) → K),
      IsUnipotentAut G ∧ FreeAut.conj S (sigmaAut ψ) = FreeAut.conj G (sigmaAut φ) := by
  obtain ⟨G', hG'Pure, hG'Aug, hconj₁⟩ := exists_augOne_pureTau_conj hS ψ
  obtain ⟨G, φ, hGUni, hconj₂⟩ := exists_unipotent_of_augOne_conj hG'Pure hG'Aug ψ
  exact ⟨G, φ, hGUni, hconj₁.trans hconj₂⟩

@[simp] private lemma numCalls_nil : RegProg.numCalls ([] : RegProg K m) = 0 := rfl

@[simp] private lemma numCalls_shear (dst : Fin (m + 1)) (poly : ShearPoly K m dst)
    (rest : RegProg K m) :
    RegProg.numCalls (RegInstr.shear dst poly :: rest) = RegProg.numCalls rest := rfl

private lemma numCalls_call (dst : Fin (m + 1)) (lam : K) (rest : RegProg K m) :
    RegProg.numCalls (RegInstr.call dst lam :: rest) = RegProg.numCalls rest + 1 := by
  simp [RegProg.numCalls, RegInstr.isCall, Nat.add_comm]

lemma progAut_factor_general (P : RegProg K m) :
    ∀ (S : FreeAut K m), IsPureTauAut S →
      ∃ (Us : List (FreeAut K m)) (S_end : FreeAut K m),
        Us.length = P.numCalls ∧
        IsPureTauAut S_end ∧
        (∀ U ∈ Us, ∃ (G : FreeAut K m) (φ : Fin (m + 1) → K),
          IsUnipotentAut G ∧ U = FreeAut.conj G (sigmaAut φ)) ∧
        S.comp (progAut P) = (FreeAut.listProd Us).comp S_end := by
  induction P with
  | nil =>
    intro S hS
    refine ⟨[], S, rfl, hS, fun _ h => (List.not_mem_nil h).elim, ?_⟩
    rw [progAut, FreeAut.comp_id, FreeAut.listProd_nil, FreeAut.id_comp]
  | cons I rest ih =>
    intro S hS
    cases I with
    | shear dst poly =>
      have hS' : IsPureTauAut (S.comp (shearAut dst poly)) :=
        isPureTauAut_comp hS (isPureTauAut_shear dst poly)
      obtain ⟨Us, S_end, hlen, hSend, hUs, heq⟩ := ih (S.comp (shearAut dst poly)) hS'
      refine ⟨Us, S_end, by rw [numCalls_shear, hlen], hSend, hUs, ?_⟩
      rw [progAut, instrAut, ← FreeAut.comp_assoc]
      exact heq
    | call dst lam =>
      obtain ⟨G, φ, hG, hconj⟩ := single_call_unipotent_conj hS (Pi.single dst lam)
      obtain ⟨Us_rest, S_end, hlen, hSend, hUs, heq⟩ := ih S hS
      obtain ⟨U0, hU0_def⟩ : ∃ U0, U0 = FreeAut.conj G (sigmaAut φ) := ⟨_, rfl⟩
      refine ⟨U0 :: Us_rest, S_end, by rw [numCalls_call, List.length_cons, hlen], hSend, ?_, ?_⟩
      · intro U hU
        rcases List.mem_cons.mp hU with rfl | hmem
        · exact ⟨G, φ, hG, hU0_def⟩
        · exact hUs U hmem
      · calc S.comp (progAut (RegInstr.call dst lam :: rest))
            = (S.comp (sigmaAut (Pi.single dst lam))).comp (progAut rest) := by
                rw [progAut, instrAut, FreeAut.comp_assoc]
          _ = ((FreeAut.conj S (sigmaAut (Pi.single dst lam))).comp S).comp (progAut rest) := by
                rw [FreeAut.conj_comp_self]
          _ = (U0.comp S).comp (progAut rest) := by rw [hconj, ← hU0_def]
          _ = U0.comp (S.comp (progAut rest)) := by rw [FreeAut.comp_assoc]
          _ = U0.comp ((FreeAut.listProd Us_rest).comp S_end) := by rw [heq]
          _ = (FreeAut.listProd (U0 :: Us_rest)).comp S_end := by
                rw [FreeAut.listProd_cons, FreeAut.comp_assoc]

private lemma killXHom_comp_pureTauAut {G : FreeAut K m} (hG : IsPureTauAut G) :
    (killXHom (K := K) (m := m)).comp G.hom = G.hom.comp killXHom := by
  refine freeAlg_algHom_ext (by simp [G.hom_X]) fun j => ?_
  simp only [AlgHom.comp_apply, killXHom_genTau]
  exact killXHom_eq_self_of_isPureTau (hG.1 j)

private lemma killXHom_comp_unipotentCall {G : FreeAut K m}
    (hG : IsUnipotentAut G) (φ : Fin (m + 1) → K) :
    (killXHom (K := K) (m := m)).comp (FreeAut.conj G (sigmaAut φ)).hom = killXHom := by
  have h1 := killXHom_comp_pureTauAut hG.1
  have h2 := killXHom_comp_pureTauAut (isPureTauAut_symm hG.1)
  refine freeAlg_algHom_ext (by simp) fun j => ?_
  simp only [FreeAut.conj, FreeAut.comp, FreeAut.symm, AlgHom.comp_apply, killXHom_genTau]
  have step1 := DFunLike.congr_fun h1 ((sigmaAut φ).hom (G.inv (genTau K j)))
  simp only [AlgHom.comp_apply] at step1
  have step2 := DFunLike.congr_fun (killXHom_comp_sigmaAut φ) (G.inv (genTau K j))
  simp only [AlgHom.comp_apply] at step2
  have step3 := DFunLike.congr_fun h2 (genTau K j)
  simp only [AlgHom.comp_apply, killXHom_genTau, FreeAut.symm_hom] at step3
  rw [step1, step2, step3, G.hom_inv_apply]

private lemma killXHom_comp_listProd {Us : List (FreeAut K m)}
    (hUs : ∀ U ∈ Us, ∃ (G : FreeAut K m) (φ : Fin (m + 1) → K),
      IsUnipotentAut G ∧ U = FreeAut.conj G (sigmaAut φ)) :
    (killXHom (K := K) (m := m)).comp (FreeAut.listProd Us).hom = killXHom := by
  induction Us with
  | nil => rfl
  | cons U rest ih =>
    obtain ⟨G, φ, hG, rfl⟩ := hUs U List.mem_cons_self
    calc killXHom.comp ((FreeAut.conj G (sigmaAut φ)).hom.comp (FreeAut.listProd rest).hom)
        = (killXHom.comp (FreeAut.conj G (sigmaAut φ)).hom).comp (FreeAut.listProd rest).hom := rfl
      _ = killXHom.comp (FreeAut.listProd rest).hom := by rw [killXHom_comp_unipotentCall hG φ]
      _ = killXHom := ih fun V hV => hUs V (List.mem_cons_of_mem _ hV)

lemma unipotentAut_inAugPow_one {G : FreeAut K m} (hG : IsUnipotentAut G) (j : Fin (m + 1)) :
    InAugPow 1 (G.hom (genTau K j)) := by
  have h2 : InAugPow 1 (G.hom (genTau K j) - genTau K j) := inAugPow_mono (by omega) (hG.2 j)
  have heq : G.hom (genTau K j) = (G.hom (genTau K j) - genTau K j) + genTau K j := by abel
  rw [heq]
  exact inAugPow_add h2 (inAugPow_genTau j)

private lemma unipotentCall_inAugPow_one {G : FreeAut K m} (hG : IsUnipotentAut G)
    (φ : Fin (m + 1) → K) (j : Fin (m + 1)) :
    InAugPow 1 ((FreeAut.conj G (sigmaAut φ)).hom (genTau K j)) := by
  have hG1 := unipotentAut_inAugPow_one hG
  have hGi1 := inv_inAugPow_one_of_hom hG1
  change InAugPow 1 (G.hom ((sigmaAut φ).hom (G.inv (genTau K j))))
  refine algHom_preserves_inAugPow (by simpa [G.hom_X] using inAugPow_genX) hG1 ?_
  exact algHom_preserves_inAugPow (by simp [sigmaAut, inAugPow_genX]) (sigmaAut_inAugPow_one φ)
    (hGi1 j)

lemma unipotentCall_symm {G : FreeAut K m} {φ : Fin (m + 1) → K} :
    (FreeAut.conj G (sigmaAut φ)).symm = FreeAut.conj G (sigmaAut (-φ)) := by
  rw [FreeAut.conj, FreeAut.symm_comp_distrib, FreeAut.symm_comp_distrib, FreeAut.symm_symm,
    sigmaAut_symm, ← FreeAut.comp_assoc]
  rfl

private lemma algHom_modAugEq_of_gen {q : ℕ} {Φ₁ Φ₂ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hX : ModAugEq q (Φ₁ (genX K m)) (Φ₂ (genX K m)))
    (hTau : ∀ j : Fin (m + 1), ModAugEq q (Φ₁ (genTau K j)) (Φ₂ (genTau K j)))
    (u : FreeAlg K m) : ModAugEq q (Φ₁ u) (Φ₂ u) := by
  classical
  unfold ModAugEq at *
  have hword : ∀ w : Word m,
      InAugPow q (Φ₁ (MonoidAlgebra.of K (Word m) w) - Φ₂ (MonoidAlgebra.of K (Word m) w)) := by
    intro w
    induction w using FreeMonoid.mulRecOn with
    | one =>
      rw [map_one, map_one, map_one, sub_self]
      exact inAugPow_zero_elem q
    | of_mul s ws ih =>
      set os := MonoidAlgebra.of K (Word m) (FreeMonoid.of s)
      set ows := MonoidAlgebra.of K (Word m) ws
      have hsplit : Φ₁ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) -
          Φ₂ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) =
          (Φ₁ os - Φ₂ os) * Φ₁ ows + Φ₂ os * (Φ₁ ows - Φ₂ ows) := by
        simp only [map_mul, os, ows]
        rw [sub_mul, mul_sub]
        abel
      rw [hsplit]
      have hs : InAugPow q (Φ₁ os - Φ₂ os) := by
        cases s with
        | none => exact hX
        | some j => exact hTau j
      have h1 : InAugPow q ((Φ₁ os - Φ₂ os) * Φ₁ ows) := by
        simpa using inAugPow_mul hs (inAugPow_zero (Φ₁ ows))
      have h2 : InAugPow q (Φ₂ os * (Φ₁ ows - Φ₂ ows)) := by
        simpa using inAugPow_mul (inAugPow_zero (Φ₂ os)) ih
      exact inAugPow_add h1 h2
  have hsum : Φ₁ u - Φ₂ u =
      ∑ w ∈ u.coeff.support,
        (Φ₁ (MonoidAlgebra.single w (u.coeff w)) - Φ₂ (MonoidAlgebra.single w (u.coeff w))) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single u]
    rw [map_finsuppSum, map_finsuppSum, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  rw [hsum]
  refine inAugPow_sum _ fun w _ => ?_
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
    ← mul_sub, ← Algebra.smul_def]
  exact inAugPow_smul _ (hword w)

/-- **`Lemma 2.1` (Division-Free Constant Elimination & Unipotent Call Factorization):**
    For any `C`-call clean register program `P` computing `X^k` (`k ≥ 1`) over any `CommRing K`,
    `P` factors identically in `FreeAut K m` as `U_0 ∘ ⋯ ∘ U_{C-1} = Σ_out`
    with `U_r = G̃_r ∘ Σ_{φ_r} ∘ G̃_r⁻¹`. -/
theorem lemma_2_1_unipotent_call_factorization {P : RegProg K m} {k : ℕ} (hk : 1 ≤ k)
    (hClean : CleanlyComputesPowFree P k) :
    ∃ (G : Fin P.numCalls → FreeAut K m) (φ : Fin P.numCalls → (Fin (m + 1) → K)),
      (∀ r, IsUnipotentAut (G r)) ∧
      FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r))) = outAut k := by
  obtain ⟨Us, S_end, hlen, hSend, hUs, heq⟩ := progAut_factor_general P FreeAut.id isPureTauAut_id
  rw [FreeAut.id_comp] at heq
  have hprog_out : progAut P = outAut k := by
    apply FreeAut.ext
    refine freeAlg_algHom_ext (by simp [(progAut P).hom_X, outAut]) fun j => ?_
    rw [← evalProgFree_eq_progAut]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simp [hClean.1, outAut]
    · simp [hClean.2 i, outAut]
  rw [hprog_out] at heq
  have hkill_lhs : (killXHom (K := K) (m := m)).comp (outAut (K := K) (m := m) k).hom = killXHom :=
    killXHom_comp_outAut hk
  have hkill_rhs : (killXHom (K := K) (m := m)).comp ((FreeAut.listProd Us).comp S_end).hom =
      killXHom.comp S_end.hom := by
    calc killXHom.comp ((FreeAut.listProd Us).hom.comp S_end.hom)
        = (killXHom.comp (FreeAut.listProd Us).hom).comp S_end.hom := rfl
      _ = killXHom.comp S_end.hom := by rw [killXHom_comp_listProd hUs]
  have hSend_id : S_end = FreeAut.id := by
    apply FreeAut.ext
    refine freeAlg_algHom_ext (by simp [S_end.hom_X]) fun j => ?_
    have hj : killXHom (S_end.hom (genTau K j)) = killXHom (genTau K j) := by
      have := congrArg (fun f : FreeAlg K m →ₐ[K] FreeAlg K m => f (genTau K j))
        (hkill_rhs.symm.trans (congrArg (fun x : FreeAut K m => killXHom.comp x.hom) heq.symm
          |>.trans hkill_lhs))
      exact this
    rw [killXHom_eq_self_of_isPureTau (hSend.1 j), killXHom_genTau] at hj
    exact hj
  rw [hSend_id, FreeAut.comp_id] at heq
  let idxEquiv : Fin P.numCalls ≃ Fin Us.length := finCongr hlen.symm
  have hchoose : ∀ r : Fin P.numCalls, ∃ (Gr : FreeAut K m) (φr : Fin (m + 1) → K),
      IsUnipotentAut Gr ∧ Us.get (idxEquiv r) = FreeAut.conj Gr (sigmaAut φr) :=
    fun r => hUs _ (List.get_mem Us (idxEquiv r))
  choose G φ hG hUeq using hchoose
  refine ⟨G, φ, hG, ?_⟩
  have hlist : List.ofFn (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) = Us := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      have := hUeq ⟨i, by simpa [hlen] using hi2⟩
      simpa [idxEquiv] using this.symm
  rw [hlist]
  exact heq.symm

private lemma listProd_unipotentCalls_inAugPow_one {L : List (FreeAut K m)}
    (hL : ∀ U ∈ L, ∃ (G : FreeAut K m) (φ : Fin (m + 1) → K),
      IsUnipotentAut G ∧ U = FreeAut.conj G (sigmaAut φ)) (j : Fin (m + 1)) :
    InAugPow 1 ((FreeAut.listProd L).hom (genTau K j)) := by
  induction L generalizing j with
  | nil => exact inAugPow_genTau j
  | cons U rest ih =>
    obtain ⟨G, φ, hG, rfl⟩ := hL U List.mem_cons_self
    exact algHom_preserves_inAugPow
      (by simpa using inAugPow_genX)
      (unipotentCall_inAugPow_one hG φ)
      (ih (fun V hV => hL V (List.mem_cons_of_mem _ hV)) j)

/-- Modulo-`𝔪^{k+1}` generalization of `Lemma 2.1` (`used directly by Corollary 34.4`):
    whenever `(progAut P)(τ_j) ≡ Σ_out(τ_j) (mod 𝔪^{k+1})` for all `j`, `P` factors into `C`
    unipotent calls `U_r` satisfying `(U_0 ∘ ⋯ ∘ U_{C-1})(τ_j) ≡ Σ_out(τ_j) (mod 𝔪^{k+1})`. -/
theorem lemma_2_1_modAug_factorization {P : RegProg K m} {k : ℕ} (hk : 1 ≤ k)
    (hMod : ∀ j : Fin (m + 1), ModAugEq (k + 1) ((progAut P).hom (genTau K j))
      ((outAut k).hom (genTau K j))) :
    ∃ (G : Fin P.numCalls → FreeAut K m) (φ : Fin P.numCalls → (Fin (m + 1) → K)),
      (∀ r, IsUnipotentAut (G r)) ∧
      (∀ j : Fin (m + 1), ModAugEq (k + 1)
        ((FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r)))).hom
          (genTau K j))
        ((outAut k).hom (genTau K j))) := by
  obtain ⟨Us, S_end, hlen, hSend, hUs, heq⟩ := progAut_factor_general P FreeAut.id isPureTauAut_id
  rw [FreeAut.id_comp] at heq
  have hkill_pres : ∀ {A B : FreeAlg K m}, ModAugEq (k + 1) A B →
      ModAugEq (k + 1) (killXHom A) (killXHom B) := by
    intro A B hAB
    unfold ModAugEq at *
    rw [← map_sub]
    exact algHom_preserves_inAugPow (by simpa using inAugPow_zero_elem 1)
      (fun i => by simpa using inAugPow_genTau i) hAB
  have hSend_mod : ∀ j : Fin (m + 1), ModAugEq (k + 1) (S_end.hom (genTau K j)) (genTau K j) := by
    intro j
    have h1 := hkill_pres (hMod j)
    have hlhs : killXHom ((progAut P).hom (genTau K j)) = S_end.hom (genTau K j) := by
      have hf : killXHom.comp (progAut P).hom = killXHom.comp S_end.hom := by
        rw [heq]
        calc killXHom.comp ((FreeAut.listProd Us).hom.comp S_end.hom)
            = (killXHom.comp (FreeAut.listProd Us).hom).comp S_end.hom := rfl
          _ = killXHom.comp S_end.hom := by rw [killXHom_comp_listProd hUs]
      have hfj := DFunLike.congr_fun hf (genTau K j)
      simpa [killXHom_eq_self_of_isPureTau (hSend.1 j)] using hfj
    have hrhs : killXHom ((outAut (K := K) (m := m) k).hom (genTau K j)) = genTau K j := by
      have hfj := DFunLike.congr_fun (killXHom_comp_outAut (K := K) (m := m) hk) (genTau K j)
      simpa using hfj
    rwa [hlhs, hrhs] at h1
  have hSend_aug1 : ∀ j, InAugPow 1 (S_end.hom (genTau K j)) := by
    intro j
    have hsub : InAugPow 1 (S_end.hom (genTau K j) - genTau K j) :=
      inAugPow_mono (by omega) (hSend_mod j)
    have hsplit : S_end.hom (genTau K j) =
        (S_end.hom (genTau K j) - genTau K j) + genTau K j := by abel
    rw [hsplit]
    exact inAugPow_add hsub (inAugPow_genTau j)
  have hSendInv_aug1 := inv_inAugPow_one_of_hom hSend_aug1
  have hSendInv_mod : ∀ j, ModAugEq (k + 1) (S_end.inv (genTau K j)) (genTau K j) := by
    intro j
    have h := modAugEq_algHom (by simpa [S_end.inv_X] using inAugPow_genX) hSendInv_aug1
      (modAugEq_symm (hSend_mod j))
    simpa using h
  have hUs_aug1 : ∀ j, InAugPow 1 ((FreeAut.listProd Us).hom (genTau K j)) :=
    listProd_unipotentCalls_inAugPow_one hUs
  have hprog_aug1 : ∀ j, InAugPow 1 ((progAut P).hom (genTau K j)) := by
    intro j
    rw [heq]
    exact algHom_preserves_inAugPow (by simpa [(FreeAut.listProd Us).hom_X] using inAugPow_genX)
      hUs_aug1 (hSend_aug1 j)
  have hUs_mod : ∀ j, ModAugEq (k + 1) ((FreeAut.listProd Us).hom (genTau K j))
      ((outAut k).hom (genTau K j)) := by
    intro j
    have hstep1 : (FreeAut.listProd Us).hom (genTau K j) =
        (progAut P).hom (S_end.inv (genTau K j)) := by
      rw [heq]; simp [FreeAut.comp]
    rw [hstep1]
    exact modAugEq_trans
      (modAugEq_algHom (by simpa [(progAut P).hom_X] using inAugPow_genX) hprog_aug1
        (hSendInv_mod j))
      (hMod j)
  let idxEquiv : Fin P.numCalls ≃ Fin Us.length := finCongr hlen.symm
  have hchoose : ∀ r : Fin P.numCalls, ∃ (Gr : FreeAut K m) (φr : Fin (m + 1) → K),
      IsUnipotentAut Gr ∧ Us.get (idxEquiv r) = FreeAut.conj Gr (sigmaAut φr) :=
    fun r => hUs _ (List.get_mem Us (idxEquiv r))
  choose G φ hG hUeq using hchoose
  refine ⟨G, φ, hG, ?_⟩
  have hlist : List.ofFn (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) = Us := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      have := hUeq ⟨i, by simpa [hlen] using hi2⟩
      simpa [idxEquiv] using this.symm
  rwa [hlist]

end AutomorphismsAndFactorization

/-! ### `Theorem 34.1(1)–(3)`: Single-Call Identity, Midpoint Split, & Telescoping `(♠_C)` -/

section UnipotentTelescoping
variable {K : Type*} [CommRing K] {m : ℕ}

/-- Prefix product `U_0 ∘ ⋯ ∘ U_{q-1}` of a `C`-tuple of automorphisms. -/
@[expose] def prefixAut {C : ℕ} (U : Fin C → FreeAut K m) (q : ℕ) : FreeAut K m :=
  FreeAut.listProd ((List.ofFn U).take q)

/-- Inverse suffix product `U_{C-1}⁻¹ ∘ ⋯ ∘ U_q⁻¹` of a `C`-tuple of automorphisms. -/
@[expose] def suffixInvAut {C : ℕ} (U : Fin C → FreeAut K m) (q : ℕ) : FreeAut K m :=
  (FreeAut.listProd ((List.ofFn U).drop q)).symm

@[simp] lemma prefixAut_zero {C : ℕ} (U : Fin C → FreeAut K m) :
    prefixAut U 0 = FreeAut.id := by rfl

private lemma prefixAut_full {C : ℕ} (U : Fin C → FreeAut K m) :
    prefixAut U C = FreeAut.listProd (List.ofFn U) := by
  simp [prefixAut, List.take_of_length_le]

private lemma prefixAut_eq_full_comp_suffixInv {C : ℕ} (U : Fin C → FreeAut K m) (q : ℕ) :
    prefixAut U q = (FreeAut.listProd (List.ofFn U)).comp (suffixInvAut U q) := by
  have happ : (prefixAut U q).comp (FreeAut.listProd ((List.ofFn U).drop q)) =
      FreeAut.listProd (List.ofFn U) := by
    rw [prefixAut, ← FreeAut.listProd_append, List.take_append_drop]
  calc prefixAut U q
      = ((prefixAut U q).comp (FreeAut.listProd ((List.ofFn U).drop q))).comp
          (suffixInvAut U q) := by
          simp [suffixInvAut, FreeAut.comp_assoc]
    _ = (FreeAut.listProd (List.ofFn U)).comp (suffixInvAut U q) := by rw [happ]

lemma prefixAut_succ {C : ℕ} (U : Fin C → FreeAut K m) (r : Fin C) :
    prefixAut U (r.val + 1) = (prefixAut U r.val).comp (U r) := by
  have hr : r.val < (List.ofFn U).length := by simp
  rw [prefixAut, ← List.take_append_getElem hr, FreeAut.listProd_append]
  simp [prefixAut]

lemma suffixInvAut_step {C : ℕ} (U : Fin C → FreeAut K m) (r : Fin C) :
    suffixInvAut U r.val = (suffixInvAut U (r.val + 1)).comp (U r).symm := by
  have hr : r.val < (List.ofFn U).length := by simp
  rw [suffixInvAut, List.drop_eq_getElem_cons hr, FreeAut.listProd_cons,
    FreeAut.symm_comp_distrib]
  simp [suffixInvAut]

private lemma listProd_unipotent_inAugPow {Us : List (FreeAut K m)}
    (hUs : ∀ U ∈ Us, ∀ j, InAugPow 1 (U.hom (genTau K j))) {q : ℕ} {P : FreeAlg K m}
    (hP : InAugPow q P) : InAugPow q ((FreeAut.listProd Us).hom P) := by
  induction Us generalizing P with
  | nil => exact hP
  | cons U rest ih =>
    exact algHom_preserves_inAugPow (by simpa [U.hom_X] using inAugPow_genX)
      (hUs U List.mem_cons_self)
      (ih (fun V hV => hUs V (List.mem_cons_of_mem _ hV)) hP)

private lemma prefixAut_preserves_inAugPow {C : ℕ} {G : Fin C → FreeAut K m}
    (hG : ∀ r, IsUnipotentAut (G r)) (φ : Fin C → (Fin (m + 1) → K))
    (n q : ℕ) {P : FreeAlg K m} (hP : InAugPow q P) :
    InAugPow q ((prefixAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) n).hom P) := by
  refine listProd_unipotent_inAugPow ?_ hP
  intro U hU
  have hmem := List.mem_of_mem_take hU
  rw [List.mem_ofFn] at hmem
  rcases hmem with ⟨r, rfl⟩
  exact unipotentCall_inAugPow_one (hG r) (φ r)

private lemma suffixInvAut_preserves_inAugPow {C : ℕ} {G : Fin C → FreeAut K m}
    (hG : ∀ r, IsUnipotentAut (G r)) (φ : Fin C → (Fin (m + 1) → K))
    (n q : ℕ) {P : FreeAlg K m} (hP : InAugPow q P) :
    InAugPow q ((suffixInvAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) n).hom P) := by
  have hdrop : ∀ j, InAugPow 1
      ((FreeAut.listProd ((List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r))).drop n)).hom
        (genTau K j)) := fun j => by
    refine listProd_unipotent_inAugPow ?_ (inAugPow_genTau j)
    intro U hU
    have hmem := List.mem_of_mem_drop hU
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨r, rfl⟩
    exact unipotentCall_inAugPow_one (hG r) (φ r)
  have hinv := inv_inAugPow_one_of_hom hdrop
  exact algHom_preserves_inAugPow
    (by simpa [(FreeAut.listProd _).inv_X] using inAugPow_genX) hinv hP

/-- **`Theorem 34.1(1)` (Exact Single-Call Unipotent Identity):**
    `U_r(τ_0) = τ_0 + φ_r(τ_0) X + f̂_r - U_r(f̂_r)` where `f̂_r = G̃_r(τ_0) - τ_0 ∈ 𝔪_τ^2`. -/
theorem thm_34_1_single_call_identity {G : FreeAut K m} (φ : Fin (m + 1) → K) :
    let U := FreeAut.conj G (sigmaAut φ)
    let fhat := G.hom (genTau K 0) - genTau K 0
    U.hom (genTau K 0) = genTau K 0 + (φ 0) • genX K m + fhat - U.hom fhat := by
  intro U fhat
  have hGinv : G.inv (genTau K 0) = genTau K 0 - G.inv fhat := by
    have : G.hom (genTau K 0) = genTau K 0 + fhat := by simp [fhat]
    have := congrArg G.inv this
    rw [G.inv_hom_apply, map_add] at this
    exact eq_sub_of_add_eq this.symm
  have hU : U.hom (genTau K 0) = G.hom ((sigmaAut φ).hom (G.inv (genTau K 0))) := rfl
  rw [hU, hGinv, map_sub, map_sub]
  have hsig : G.hom ((sigmaAut φ).hom (genTau K 0)) = genTau K 0 + (φ 0) • genX K m + fhat := by
    simp only [sigmaAut, mkEndo_genTau, map_add, map_smul, G.hom_X, fhat]
    abel
  have hUf : G.hom ((sigmaAut φ).hom (G.inv fhat)) = U.hom fhat := rfl
  rw [hsig, hUf]

private lemma prefixAut_tau0_expansion {C : ℕ} (G : Fin C → FreeAut K m)
    (φ : Fin C → (Fin (m + 1) → K)) :
    ∀ (n : ℕ) (hn : n ≤ C),
      (prefixAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) n).hom (genTau K 0) =
        genTau K 0 +
        (∑ i : Fin n, φ ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ 0) • genX K m +
        ∑ i : Fin n,
          ((prefixAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) i.val).hom
            ((G ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).hom (genTau K 0) - genTau K 0) -
          (prefixAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) (i.val + 1)).hom
            ((G ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).hom (genTau K 0) - genTau K 0)) := by
  set U : Fin C → FreeAut K m := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
  set fhat : Fin C → FreeAlg K m := fun r => (G r).hom (genTau K 0) - genTau K 0
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hn
    let r : Fin C := ⟨n, hn⟩
    have hp_succ : prefixAut U (n + 1) = (prefixAut U n).comp (U r) := prefixAut_succ U r
    have hstep1 : (prefixAut U (n + 1)).hom (genTau K 0) =
        (prefixAut U n).hom ((U r).hom (genTau K 0)) := by
      rw [hp_succ]; rfl
    have hstep2 : (prefixAut U n).hom ((U r).hom (fhat r)) =
        (prefixAut U (n + 1)).hom (fhat r) := by
      rw [hp_succ]; rfl
    have hsingle : (U r).hom (genTau K 0) =
        genTau K 0 + (φ r 0) • genX K m + (fhat r - (U r).hom (fhat r)) := by
      have h := thm_34_1_single_call_identity (G := G r) (φ r)
      change (U r).hom (genTau K 0) =
        genTau K 0 + (φ r 0) • genX K m + fhat r - (U r).hom (fhat r) at h
      rw [h]; abel
    rw [hstep1, hsingle, map_add, map_add, map_smul, (prefixAut U n).hom_X, map_sub,
      ih (Nat.le_of_succ_le hn), hstep2, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_smul]
    simp only [Fin.val_castSucc, Fin.val_last, fhat, r]
    abel

/-- **`Theorem 34.1(1)` (Linear Cancellation `∑_{r=0}^{C-1} φ_r(τ_0) = 0` for `k ≥ 2`):** -/
theorem thm_34_1_linear_cancel {C k : ℕ} (hk : 2 ≤ k)
    (G : Fin C → FreeAut K m) (hG : ∀ r, IsUnipotentAut (G r))
    (φ : Fin C → (Fin (m + 1) → K))
    (hMod0 : ModAugEq (k + 1)
      ((FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r)))).hom (genTau K 0))
      (genTau K 0 + (genX K m) ^ k)) :
    ∑ r : Fin C, φ r 0 = 0 := by
  let U := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
  let fhat := fun r => (G r).hom (genTau K 0) - genTau K 0
  have hexp := prefixAut_tau0_expansion G φ C le_rfl
  rw [prefixAut_full] at hexp
  have hrem2 : InAugPow 2 (∑ r : Fin C, ((prefixAut U r.val).hom (fhat r) -
      (prefixAut U (r.val + 1)).hom (fhat r))) := by
    refine inAugPow_sum _ fun r _ => inAugPow_sub ?_ ?_
    · exact prefixAut_preserves_inAugPow hG φ r.val 2 ((hG r).2 0)
    · exact prefixAut_preserves_inAugPow hG φ (r.val + 1) 2 ((hG r).2 0)
  have hdiff0 : ((FreeAut.listProd (List.ofFn U)).hom (genTau K 0) -
      (genTau K 0 + (genX K m) ^ k)).coeff (FreeMonoid.of none) = 0 :=
    hMod0 (FreeMonoid.of none) (by simp [wordLen_of]; omega)
  rw [hexp] at hdiff0
  simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_add, Finsupp.sub_apply,
    Finsupp.add_apply, MonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hdiff0
  have hrem0 : (∑ r : Fin C, ((prefixAut U r.val).hom (fhat r) -
      (prefixAut U (r.val + 1)).hom (fhat r))).coeff (FreeMonoid.of none) = 0 :=
    hrem2 (FreeMonoid.of none) (by simp [wordLen_of])
  have hxk0 : ((genX K m) ^ k).coeff (FreeMonoid.of none) = 0 :=
    pow_genX_inAugPow k (FreeMonoid.of none) (by simp [wordLen_of]; omega)
  rw [coeff_genTau_of_none, hrem0, hxk0, coeff_genX_of_none, mul_one, zero_add, add_zero,
    add_zero, sub_zero] at hdiff0
  exact hdiff0

private lemma suffixInvAut_tau0_decomp {C : ℕ} (G : Fin C → FreeAut K m)
    (hG : ∀ r, IsUnipotentAut (G r))
    (φ : Fin C → (Fin (m + 1) → K)) :
    ∀ q : ℕ, ∃ (α : K) (u : FreeAlg K m),
      InAugPow 2 u ∧
      (suffixInvAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) q).hom (genTau K 0) =
        genTau K 0 + α • genX K m + u := by
  set U := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
  intro q
  by_cases hq : C ≤ q
  · refine ⟨0, 0, inAugPow_zero_elem 2, ?_⟩
    have hdrop : (List.ofFn U).drop q = [] := List.drop_eq_nil_of_le (by simp [hq])
    simp [suffixInvAut, hdrop]
  · obtain ⟨d, hd⟩ : ∃ d, C - q = d := ⟨C - q, rfl⟩
    induction d generalizing q with
    | zero => omega
    | succ d ih =>
      have hlt : q < C := by omega
      let r : Fin C := ⟨q, hlt⟩
      let Uinv := FreeAut.conj (G r) (sigmaAut (-φ r))
      let fhat := (G r).hom (genTau K 0) - genTau K 0
      have h1 : InAugPow 2 (fhat - Uinv.hom fhat) :=
        inAugPow_sub ((hG r).2 0) (algHom_preserves_inAugPow
          (by simpa using inAugPow_genX)
          (unipotentCall_inAugPow_one (hG r) (-φ r)) ((hG r).2 0))
      by_cases hnext : C ≤ q + 1
      · refine ⟨-φ r 0, fhat - Uinv.hom fhat, h1, ?_⟩
        rw [show q = r.val from rfl, suffixInvAut_step U r]
        have hdrop : (List.ofFn U).drop (r.val + 1) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        have hnil : suffixInvAut U (r.val + 1) = FreeAut.id := by simp [suffixInvAut, hdrop]
        rw [hnil, FreeAut.id_comp]
        change (U r).symm.hom (genTau K 0) = _
        rw [unipotentCall_symm]
        change Uinv.hom (genTau K 0) = _
        rw [thm_34_1_single_call_identity (G := G r) (-φ r), Pi.neg_apply, neg_smul]
        dsimp only [Uinv, fhat]
        abel
      · obtain ⟨α', u', hu', heq'⟩ := ih (q + 1) hnext (by omega)
        refine ⟨α' - φ r 0, (suffixInvAut U (q + 1)).hom (fhat - Uinv.hom fhat) + u',
          inAugPow_add (suffixInvAut_preserves_inAugPow hG φ (q + 1) 2 h1) hu', ?_⟩
        rw [show q = r.val from rfl, suffixInvAut_step U r]
        change (suffixInvAut U (r.val + 1)).hom ((U r).symm.hom (genTau K 0)) = _
        rw [unipotentCall_symm]
        change (suffixInvAut U (r.val + 1)).hom (Uinv.hom (genTau K 0)) = _
        rw [thm_34_1_single_call_identity (G := G r) (-φ r), Pi.neg_apply]
        have hadd_sub : genTau K 0 + (-φ r 0) • genX K m + fhat - Uinv.hom fhat =
            genTau K 0 + (-φ r 0) • genX K m + (fhat - Uinv.hom fhat) := by abel
        dsimp only [Uinv, fhat, r] at hadd_sub ⊢
        rw [hadd_sub, map_add, map_add, map_smul, (suffixInvAut U (q + 1)).hom_X, heq',
          sub_smul, neg_smul]
        abel

/-- **`Theorem 34.1(2)` (Normalized Midpoint Identity):**
    `(U_0 ∘ ⋯ ∘ U_{q-1})(τ_0) - (U_{C-1}⁻¹ ∘ ⋯ ∘ U_q⁻¹)(τ_0) ≡ X^k (mod 𝔪^{k+1})`. -/
theorem thm_34_1_midpoint_identity {C k : ℕ} (hk : 2 ≤ k)
    (G : Fin C → FreeAut K m) (hG : ∀ r, IsUnipotentAut (G r))
    (φ : Fin C → (Fin (m + 1) → K))
    (hMod : ∀ j : Fin (m + 1), ModAugEq (k + 1)
      ((FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r)))).hom (genTau K j))
      ((outAut k).hom (genTau K j)))
    (q : ℕ) :
    let U := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
    ModAugEq (k + 1)
      ((prefixAut U q).hom (genTau K 0) - (suffixInvAut U q).hom (genTau K 0))
      ((genX K m) ^ k) := by
  intro U
  let W := FreeAut.listProd (List.ofFn U)
  obtain ⟨α, u, hu2, hy⟩ := suffixInvAut_tau0_decomp G hG φ q
  rw [prefixAut_eq_full_comp_suffixInv U q]
  change ModAugEq (k + 1) (W.hom ((suffixInvAut U q).hom (genTau K 0)) -
    (suffixInvAut U q).hom (genTau K 0)) ((genX K m) ^ k)
  have hW_out : ModAugEq (k + 1)
      (W.hom ((suffixInvAut U q).hom (genTau K 0)))
      ((outAut k).hom ((suffixInvAut U q).hom (genTau K 0))) :=
    algHom_modAugEq_of_gen (by simpa using modAugEq_refl (k + 1) (genX K m)) hMod _
  refine modAugEq_trans (modAugEq_sub hW_out (modAugEq_refl _ _)) ?_
  rw [hy, map_add, map_add, map_smul, (outAut k).hom_X]
  have hout0 : (outAut (K := K) (m := m) k).hom (genTau K 0) = genTau K 0 + (genX K m) ^ k := by
    simp [outAut]
  rw [hout0]
  have hgoal : (genTau K 0 + (genX K m) ^ k + α • genX K m + (outAut k).hom u) -
      (genTau K 0 + α • genX K m + u) - (genX K m) ^ k = (outAut k).hom u - u := by abel
  unfold ModAugEq
  rw [hgoal]
  exact outAut_modAugEq_self hk hu2

private lemma fin_succ_telescoping {M : Type*} [AddCommGroup M] :
    ∀ (c : ℕ) (a b : Fin (c + 1) → M),
      ∑ r : Fin (c + 1), (a r - b r) =
        (a ⟨0, Nat.succ_pos c⟩ - b ⟨c, Nat.lt_succ_self c⟩) +
        ∑ e : Fin c, (a ⟨e.val + 1, Nat.succ_lt_succ e.isLt⟩ - b ⟨e.val, Nat.lt_succ_of_lt e.isLt⟩)
  | 0, a, b => by
    simp
  | c + 1, a, b => by
    rw [Fin.sum_univ_castSucc,
      fin_succ_telescoping c (fun i => a (Fin.castSucc i)) (fun i => b (Fin.castSucc i)),
      Fin.sum_univ_castSucc]
    have hcast0 : (Fin.castSucc (⟨0, Nat.succ_pos c⟩ : Fin (c + 1))) =
        ⟨0, Nat.succ_pos (c + 1)⟩ := rfl
    have hcastc : (Fin.castSucc (⟨c, Nat.lt_succ_self c⟩ : Fin (c + 1))) =
        ⟨c, Nat.lt_succ_of_lt (Nat.lt_succ_self c)⟩ := rfl
    have hlast : (Fin.last (c + 1)) = ⟨c + 1, Nat.lt_succ_self (c + 1)⟩ := rfl
    have hlast_e : (Fin.last c : Fin (c + 1)).val = c := rfl
    have hsum_eq : (∑ e : Fin c,
        (a (Fin.castSucc ⟨e.val + 1, Nat.succ_lt_succ e.isLt⟩) -
          b (Fin.castSucc ⟨e.val, Nat.lt_succ_of_lt e.isLt⟩))) =
        ∑ e : Fin c,
          (a ⟨(Fin.castSucc e).val + 1, Nat.succ_lt_succ (Fin.castSucc e).isLt⟩ -
            b ⟨(Fin.castSucc e).val, Nat.lt_succ_of_lt (Fin.castSucc e).isLt⟩) :=
      Finset.sum_congr rfl fun e _ => rfl
    have hlast_term :
        (a ⟨(Fin.last c).val + 1, Nat.succ_lt_succ (Fin.last c).isLt⟩ -
          b ⟨(Fin.last c).val, Nat.lt_succ_of_lt (Fin.last c).isLt⟩) =
        (a ⟨c + 1, Nat.lt_succ_self (c + 1)⟩ -
          b ⟨c, Nat.lt_succ_of_lt (Nat.lt_succ_self c)⟩) := rfl
    rw [hcast0, hcastc, hlast, hsum_eq, hlast_term]
    abel

private lemma fin_telescoping_sum {C : ℕ} (hC : 0 < C) {M : Type*} [AddCommGroup M]
    (a b : Fin C → M) :
    ∑ r : Fin C, (a r - b r) =
      (a ⟨0, hC⟩ - b ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩) +
      ∑ e : Fin (C - 1), (a ⟨e.val + 1, by omega⟩ - b ⟨e.val, by omega⟩) := by
  obtain ⟨c, rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, (Nat.sub_add_cancel hC).symm⟩
  exact fin_succ_telescoping c a b

/-- **`Theorem 34.1(3)` (Universal Active-to-Passive Unipotent Telescoping `(♠_C)`):**
    For `C ≥ 1`, `k ≥ 2`, and split index `q ≤ C - 1`, setting `h_0 := f̂_0 - f̂_{C-1} ∈ 𝔪_τ^2`
    and `h_e := f̂_{e+1} - f̂_e ∈ 𝔪_τ^2` (`e : Fin (C - 1)`), we have:
    `h_0 + ∑_{e < q} (U_0 ∘ ⋯ ∘ U_e)(h_e) + ∑_{e ≥ q} (U_{C-1}⁻¹ ∘ ⋯ ∘ U_{e+1}⁻¹)(h_e)`
    `≡ X^k (mod 𝔪^{k+1})`. -/
theorem thm_34_1_unipotent_telescoping {C k : ℕ} (hC : 0 < C) (hk : 2 ≤ k)
    (G : Fin C → FreeAut K m) (hG : ∀ r, IsUnipotentAut (G r))
    (φ : Fin C → (Fin (m + 1) → K))
    (hMod : ∀ j : Fin (m + 1), ModAugEq (k + 1)
      ((FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r)))).hom (genTau K j))
      ((outAut k).hom (genTau K j)))
    (q : ℕ) :
    let U := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
    let fhat := fun r => (G r).hom (genTau K 0) - genTau K 0
    let h0 := fhat ⟨0, hC⟩ - fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩
    let he : Fin (C - 1) → FreeAlg K m :=
      fun e => fhat ⟨e.val + 1, by omega⟩ - fhat ⟨e.val, by omega⟩
    IsPureTau h0 ∧ InAugPow 2 h0 ∧
    (∀ e : Fin (C - 1), IsPureTau (he e) ∧ InAugPow 2 (he e)) ∧
    ModAugEq (k + 1)
      (h0 + ∑ e : Fin (C - 1),
        if e.val < q then (prefixAut U (e.val + 1)).hom (he e)
        else (suffixInvAut U (e.val + 1)).hom (he e))
      ((genX K m) ^ k) := by
  intro U fhat h0 he
  have hfPure : ∀ r : Fin C, IsPureTau (fhat r) := fun r =>
    isPureTau_sub ((hG r).1.1 0) (isPureTau_genTau 0)
  have hfAug2 : ∀ r : Fin C, InAugPow 2 (fhat r) := fun r => (hG r).2 0
  refine ⟨isPureTau_sub (hfPure _) (hfPure _), inAugPow_sub (hfAug2 _) (hfAug2 _),
    fun e => ⟨isPureTau_sub (hfPure _) (hfPure _), inAugPow_sub (hfAug2 _) (hfAug2 _)⟩, ?_⟩
  let W := FreeAut.listProd (List.ofFn U)
  have hW_id_on_aug2 : ∀ {z : FreeAlg K m}, InAugPow 2 z → ModAugEq (k + 1) (W.hom z) z := by
    intro z hz
    exact modAugEq_trans
      (algHom_modAugEq_of_gen (by simpa using modAugEq_refl (k + 1) (genX K m))
        hMod z)
      (outAut_modAugEq_self hk hz)
  have hout0 : (outAut (K := K) (m := m) k).hom (genTau K 0) = genTau K 0 + (genX K m) ^ k := by
    simp [outAut]
  have hW0 := hMod 0
  rw [hout0] at hW0
  have hlin0 : ∑ r : Fin C, φ r 0 = 0 := thm_34_1_linear_cancel hk G hG φ hW0
  have hexp := prefixAut_tau0_expansion G φ C le_rfl
  rw [prefixAut_full] at hexp
  have hcast_sum : (∑ i : Fin C, φ ⟨i.val, lt_of_lt_of_le i.isLt le_rfl⟩ 0) = ∑ r : Fin C, φ r 0 :=
    rfl
  rw [hcast_sum, hlin0, zero_smul, add_zero] at hexp
  have htele := fin_telescoping_sum hC
    (fun r => (prefixAut U r.val).hom (fhat r))
    (fun r => (prefixAut U (r.val + 1)).hom (fhat r))
  change W.hom (genTau K 0) = genTau K 0 +
    ∑ r : Fin C, ((prefixAut U r.val).hom (fhat r) - (prefixAut U (r.val + 1)).hom (fhat r)) at hexp
  rw [htele] at hexp
  simp only [prefixAut_zero, FreeAut.id_hom_apply, Nat.sub_add_cancel hC, prefixAut_full,
    ← map_sub] at hexp
  change W.hom (genTau K 0) = genTau K 0 +
    ((fhat ⟨0, hC⟩ - W.hom (fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩)) +
      ∑ e : Fin (C - 1), (prefixAut U (e.val + 1)).hom (he e)) at hexp
  rw [hexp] at hW0
  have hcancel_tau : ModAugEq (k + 1)
      ((fhat ⟨0, hC⟩ - W.hom (fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩)) +
        ∑ e : Fin (C - 1), (prefixAut U (e.val + 1)).hom (he e))
      ((genX K m) ^ k) := by
    unfold ModAugEq at hW0 ⊢
    have heq : (fhat ⟨0, hC⟩ - W.hom (fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩) +
        ∑ e : Fin (C - 1), (prefixAut U (e.val + 1)).hom (he e)) - (genX K m) ^ k =
        (genTau K 0 + (fhat ⟨0, hC⟩ - W.hom (fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩) +
        ∑ e : Fin (C - 1), (prefixAut U (e.val + 1)).hom (he e))) -
        (genTau K 0 + (genX K m) ^ k) := by abel
    rwa [heq]
  have hh0_mod : ModAugEq (k + 1) h0
      (fhat ⟨0, hC⟩ - W.hom (fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩)) :=
    modAugEq_sub (modAugEq_refl _ _) (modAugEq_symm (hW_id_on_aug2 (hfAug2 _)))
  have hsum_mod : ModAugEq (k + 1)
      (∑ e : Fin (C - 1), if e.val < q then (prefixAut U (e.val + 1)).hom (he e)
        else (suffixInvAut U (e.val + 1)).hom (he e))
      (∑ e : Fin (C - 1), (prefixAut U (e.val + 1)).hom (he e)) := by
    unfold ModAugEq
    rw [← Finset.sum_sub_distrib]
    refine inAugPow_sum _ fun e _ => ?_
    split_ifs with hlt
    · simpa using inAugPow_zero_elem (k + 1)
    · rw [prefixAut_eq_full_comp_suffixInv U (e.val + 1)]
      change InAugPow (k + 1) ((suffixInvAut U (e.val + 1)).hom (he e) -
        W.hom ((suffixInvAut U (e.val + 1)).hom (he e)))
      exact modAugEq_symm (hW_id_on_aug2 (suffixInvAut_preserves_inAugPow hG φ (e.val + 1) 2
        (inAugPow_sub (hfAug2 _) (hfAug2 _))))
  exact modAugEq_trans (modAugEq_add hh0_mod hsum_mod) hcancel_tau

end UnipotentTelescoping
end Cslib.Catalytic.NoncommPowering

end
