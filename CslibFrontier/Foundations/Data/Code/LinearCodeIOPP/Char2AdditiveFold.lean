/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Characteristic-2 Additive-Subspace Reed–Solomon Folding Chains

Constructs arbitrary-depth `2`-to-`1` additive-subspace folding chains over fields of
characteristic `2` (`Char2FoldChain`, `exists_char2FoldChain`) using the additive linearized
quadratic map `q_γ(x) = x (x + γ)` and canonical `Cslib.Code.reedSolomon` codes, together with
probability-`1` honest-prover completeness (`honestProver_accepts_of_forwardFold`) for any
foldable code family whose codes are closed under forward folding.

Each folding step maps an `𝔽₂`-subspace `V ≤ F` of dimension `d + 1` onto `V' = q_γ(V)` of
dimension `d` with explicit `2`-to-`1` fiber bijection `V ≃ V' × Fin 2` and invertible `2 × 2`
butterfly preserving `Cslib.Code.reedSolomon` degree bounds under both unfolding (`D ↦ 2 * D`) and
forward folding (`2 * D ↦ D`).

## Main definitions

* `Cslib.Code.LinearCodeIOPP.Char2FoldChain`: an `r`-round characteristic-2 additive-subspace
  folding chain preserving `Cslib.Code.reedSolomon` codes of rate `1 / 8`.

## Main results

* `Cslib.Code.LinearCodeIOPP.honestProver_accepts_of_forwardFold`: forward folding completeness
  implies probability-`1` honest-prover IOPP acceptance for every codeword in `fam.code 0`.
* `Cslib.Code.LinearCodeIOPP.exists_char2FoldChain`: every `(r + 5)`-dimensional `𝔽₂`-subspace
  of a finite field of characteristic `2` initiates an `r`-round `Char2FoldChain`.

## References

* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code

/-- Every polynomial `P` of degree `< 2 * D` decomposes over the monic quadratic
`q(X) = X * (X + γ)` as `p₀(q(X)) + X * p₁(q(X))` with `deg p₀, deg p₁ < D`. -/
private lemma poly_decomp_quadratic {F : Type*} [Field F] (γ : F) :
    ∀ (D : ℕ) (P : Polynomial F), P.degree < ((2 * D : ℕ) : WithBot ℕ) →
      ∃ p₀ p₁ : Polynomial F,
        p₀.degree < (D : WithBot ℕ) ∧ p₁.degree < (D : WithBot ℕ) ∧
        P = p₀.comp (Polynomial.X * (Polynomial.X + Polynomial.C γ)) +
            Polynomial.X * p₁.comp (Polynomial.X * (Polynomial.X + Polynomial.C γ)) := by
  let q : Polynomial F := Polynomial.X * (Polynomial.X + Polynomial.C γ)
  have hq_monic : q.Monic := Polynomial.monic_X.mul (Polynomial.monic_X_add_C γ)
  have hq_deg : q.degree = ((2 : ℕ) : WithBot ℕ) := by
    dsimp only [q]
    rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_X_add_C]
    rfl
  intro D
  induction D with
  | zero =>
    intro P hP
    have hP0 : P = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne] at hP
      have : P.natDegree < 2 * 0 := WithBot.coe_lt_coe.mp hP
      omega
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · simp only [hP0, Polynomial.zero_comp, mul_zero, add_zero]
  | succ D ih =>
    intro P hP
    let Q : Polynomial F := P /ₘ q
    let R : Polynomial F := P %ₘ q
    have hdiv : R + q * Q = P := Polynomial.modByMonic_add_div P q
    have hR_deg : R.degree < ((2 : ℕ) : WithBot ℕ) := by
      rw [← hq_deg]
      exact Polynomial.degree_modByMonic_lt P hq_monic
    have hR_eq : R = Polynomial.C (R.coeff 0) + Polynomial.X * Polynomial.C (R.coeff 1) := by
      ext n
      rcases n with _ | _ | n
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          add_zero]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
      · have h0 : R.coeff (n + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hR_deg (by exact_mod_cast (show 2 ≤ n + 2 by omega)))
        simp only [h0, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
          Polynomial.coeff_X_mul]
    have hQ_deg : Q.degree < ((2 * D : ℕ) : WithBot ℕ) := by
      by_cases hQ0 : Q = 0
      · rw [hQ0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hqQ_eq : q * Q = P - R := eq_sub_of_add_eq' hdiv
        have hR_lt : R.degree < ((2 * (D + 1) : ℕ) : WithBot ℕ) :=
          lt_of_lt_of_le hR_deg (by exact_mod_cast (show 2 ≤ 2 * (D + 1) by omega))
        have hqQ_lt : (q * Q).degree < ((2 * (D + 1) : ℕ) : WithBot ℕ) := by
          rw [hqQ_eq]
          exact lt_of_le_of_lt (Polynomial.degree_sub_le P R) (max_lt hP hR_lt)
        rw [Polynomial.degree_mul, hq_deg, Polynomial.degree_eq_natDegree hQ0] at hqQ_lt
        have hnat : 2 + Q.natDegree < 2 * (D + 1) := by exact_mod_cast hqQ_lt
        rw [Polynomial.degree_eq_natDegree hQ0]
        exact_mod_cast (show Q.natDegree < 2 * D by omega)
    rcases ih Q hQ_deg with ⟨q₀, q₁, hq₀, hq₁, hQeq⟩
    have hdeg_step : ∀ (a : F) (p : Polynomial F), p.degree < (D : WithBot ℕ) →
        (Polynomial.C a + Polynomial.X * p).degree < ((D + 1 : ℕ) : WithBot ℕ) := by
      intro a p hp
      have hC : (Polynomial.C a).degree < ((D + 1 : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (Nat.zero_lt_succ D))
      have hXp : (Polynomial.X * p).degree < ((D + 1 : ℕ) : WithBot ℕ) := by
        by_cases h0 : p = 0
        · rw [h0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree h0]
          rw [Polynomial.degree_eq_natDegree h0] at hp
          have hnat : p.natDegree < D := WithBot.coe_lt_coe.mp hp
          exact_mod_cast (show 1 + p.natDegree < D + 1 by omega)
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hC hXp)
    refine ⟨Polynomial.C (R.coeff 0) + Polynomial.X * q₀,
            Polynomial.C (R.coeff 1) + Polynomial.X * q₁,
            hdeg_step _ _ hq₀, hdeg_step _ _ hq₁, ?_⟩
    have hQeq' : Q = q₀.comp q + Polynomial.X * q₁.comp q := hQeq
    change P = (Polynomial.C (R.coeff 0) + Polynomial.X * q₀).comp q +
        Polynomial.X * (Polynomial.C (R.coeff 1) + Polynomial.X * q₁).comp q
    rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
        Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
    rw [← hdiv, hQeq']
    conv_lhs => rw [hR_eq]
    ring

/-- Recursively folded honest-prover oracle at level `r ≤ k` for initial word `c₀`. -/
private def honestFoldOracle {F : Type*} [Field F] {s k : ℕ} (fam : FoldableCodeFamily F s k)
    (c₀ : fam.Dom 0 → F) :
    ∀ (r : ℕ) (hr : r ≤ k), (Fin r → F) → (fam.Dom ⟨r, Nat.lt_succ_of_le hr⟩ → F)
  | 0, _, _ => c₀
  | r + 1, hr, α =>
    foldWord fam ⟨r, hr⟩
      (honestFoldOracle fam c₀ r (Nat.le_of_succ_le hr)
        (fun j => α ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (α ⟨r, Nat.lt_succ_self r⟩)

/-- Forward folding completeness implies probability-`1` honest-prover IOPP acceptance for every
codeword `c₀ ∈ fam.code 0`. -/
theorem honestProver_accepts_of_forwardFold {F : Type*} [Field F] {s k : ℕ}
    (fam : FoldableCodeFamily F s k)
    (hfold : ∀ (r : Fin k) (c : fam.Dom r.castSucc → F), c ∈ fam.code r.castSucc →
      ∀ β : F, foldWord fam r c β ∈ fam.code r.succ)
    {c₀ : fam.Dom 0 → F} (hc₀ : c₀ ∈ fam.code 0) :
    ∃ prover : AdaptiveFoldProver fam,
      ∀ (t : ℕ) (α : Fin k → F) (q : Fin t → fam.Dom 0),
        foldableVerifierAccepts fam c₀ prover α q := by
  let prover : AdaptiveFoldProver fam :=
    fun r α => honestFoldOracle fam c₀ (r.val + 1) r.isLt α
  have hmem : ∀ (r : ℕ) (hr : r ≤ k) (α : Fin r → F),
      honestFoldOracle fam c₀ r hr α ∈ fam.code ⟨r, Nat.lt_succ_of_le hr⟩ := by
    intro r
    induction r with
    | zero =>
      intro _ _
      exact hc₀
    | succ r ih =>
      intro hr α
      exact hfold ⟨r, hr⟩ _ (ih (Nat.le_of_succ_le hr) _) _
  have horacle : ∀ (α : Fin k → F) (r : Fin (k + 1)),
      foldOracleAt fam c₀ prover α r =
        honestFoldOracle fam c₀ r.val (Nat.le_of_lt_succ r.isLt)
          (fun j => α ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ r.isLt)⟩) := by
    intro α r
    rcases r with ⟨_ | r, hr⟩ <;> rfl
  refine ⟨prover, fun t α q => ⟨?_, fun ℓ r => ?_⟩⟩
  · rw [horacle α ⟨k, Nat.lt_succ_self k⟩]
    exact hmem k le_rfl _
  · rw [horacle α r.succ, horacle α r.castSucc]
    rfl

/-- Characteristic-2 additive folding step: given an `𝔽₂`-subspace `V ≤ F` of `finrank = d + 1`
over a finite field `F` of characteristic `2`, constructs the image subspace `V' = q_γ(V)` of
`finrank = d`, an explicit `2`-to-`1` fiber bijection `V ≃ V' × Fin 2`, and an invertible `2 × 2`
butterfly preserving `Cslib.Code.reedSolomon` degree `< D` under both unfolding and forward
folding. -/
private lemma char2_additive_fold_step {F : Type} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [CharP F 2]
    {d : ℕ} (V : Submodule (ZMod 2) F) (hfin : Module.finrank (ZMod 2) V = d + 1) :
    ∃ (V' : Submodule (ZMod 2) F)
      (feq : V ≃ V' × Fin 2)
      (bfly : V' → (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)),
      Module.finrank (ZMod 2) V' = d ∧
      (∀ (D : ℕ) (v : Fin 2 → V' → F),
        (∀ a : Fin 2, v a ∈ reedSolomon (fun y : V' => y.val) D) →
        (fun x : V => (bfly (feq x).fst).symm (fun a => v a (feq x).fst) (feq x).snd) ∈
          reedSolomon (fun x : V => x.val) (2 * D)) ∧
      (∀ (D : ℕ) (c : V → F),
        c ∈ reedSolomon (fun x : V => x.val) (2 * D) →
        ∀ a : Fin 2, (fun y : V' => bfly y (fun b => c (feq.symm (y, b))) a) ∈
          reedSolomon (fun y : V' => y.val) D) := by
  classical
  have hzmod2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hV_nt : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank (ZMod 2) V)
  obtain ⟨γ_sub, hγ_sub_ne⟩ := exists_ne (0 : V)
  let γ : F := γ_sub.val
  have hγ_ne : γ ≠ 0 := fun h0 => hγ_sub_ne (Subtype.ext h0)
  have h2zero : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hadd2 : γ + γ = 0 := by
    have h : γ + γ = (2 : F) * γ := by ring
    rw [h, h2zero, zero_mul]
  have hadd_q : ∀ x y : F, (x + y) * (x + y + γ) = x * (x + γ) + y * (y + γ) := by
    intro x y
    have h1 : (x + y) * (x + y + γ) - (x * (x + γ) + y * (y + γ)) = (2 : F) * (x * y) := by ring
    rw [h2zero, zero_mul] at h1
    exact sub_eq_zero.mp h1
  let q_map : F →ₗ[ZMod 2] F :=
    { toFun := fun x => x * (x + γ)
      map_add' := hadd_q
      map_smul' := fun a x => by
        rcases hzmod2 a with rfl | rfl
        · simp only [zero_smul, zero_mul, RingHom.id_apply]
        · simp only [one_smul, RingHom.id_apply] }
  let V' : Submodule (ZMod 2) F := V.map q_map
  let qV : V →ₗ[ZMod 2] V' :=
    { toFun := fun x => ⟨q_map x.val, Submodule.mem_map_of_mem x.property⟩
      map_add' := fun x y => Subtype.ext (q_map.map_add x.val y.val)
      map_smul' := fun a x => Subtype.ext (q_map.map_smul a x.val) }
  have hqV_surj : Function.Surjective qV := by
    rintro ⟨y, hy⟩
    rcases Submodule.mem_map.mp hy with ⟨x, hxV, rfl⟩
    exact ⟨⟨x, hxV⟩, rfl⟩
  have hker_eq : LinearMap.ker qV = Submodule.span (ZMod 2) {γ_sub} := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      have h0 : x.val * (x.val + γ) = 0 := congr_arg Subtype.val hx
      rcases mul_eq_zero.mp h0 with hx0 | hxg
      · exact ⟨0, by ext; simp only [zero_smul, Submodule.coe_zero, hx0]⟩
      · refine ⟨1, ?_⟩
        ext
        simp only [one_smul]
        linear_combination hadd2 - hxg
    · rintro ⟨a, rfl⟩
      rcases hzmod2 a with rfl | rfl
      · simp only [zero_smul, map_zero]
      · apply Subtype.ext
        simp only [one_smul, qV, q_map, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero]
        change γ * (γ + γ) = 0
        rw [hadd2, mul_zero]
  have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker qV) = 1 := by
    rw [hker_eq]
    exact finrank_span_singleton hγ_sub_ne
  have hfin_V' : Module.finrank (ZMod 2) V' = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker qV
    rw [LinearMap.range_eq_top.mpr hqV_surj, finrank_top, hfin_ker, hfin] at hrn
    omega
  choose rep hrep using hqV_surj
  let toV : V' × Fin 2 → V := fun p => if p.snd = 0 then rep p.fst else rep p.fst + γ_sub
  have hqV_toV : ∀ p : V' × Fin 2, qV (toV p) = p.fst := by
    rintro ⟨y, a⟩
    rcases hfin2 a with rfl | rfl
    · simp only [toV, ↓reduceIte, hrep y]
    · simp only [toV, one_ne_zero, ↓reduceIte, map_add, hrep y]
      have hγ0 : qV γ_sub = 0 := by
        rw [← LinearMap.mem_ker, hker_eq]
        exact Submodule.subset_span (Set.mem_singleton γ_sub)
      rw [hγ0, add_zero]
  have htoV_bij : Function.Bijective toV := by
    constructor
    · rintro ⟨y₁, a₁⟩ ⟨y₂, a₂⟩ heq
      have hy : y₁ = y₂ := by
        have hq := congr_arg qV heq
        rwa [hqV_toV, hqV_toV] at hq
      subst hy
      rcases hfin2 a₁ with rfl | rfl <;> rcases hfin2 a₂ with rfl | rfl
      · rfl
      · exfalso
        simp only [toV, ↓reduceIte, one_ne_zero] at heq
        exact hγ_sub_ne (add_left_cancel (heq.symm.trans (add_zero (rep y₁)).symm))
      · exfalso
        simp only [toV, ↓reduceIte, one_ne_zero] at heq
        exact hγ_sub_ne (add_left_cancel (heq.trans (add_zero (rep y₁)).symm))
      · rfl
    · intro x
      set y := qV x
      have hdiff : x - rep y ∈ LinearMap.ker qV := by
        rw [LinearMap.mem_ker, map_sub, hrep y, sub_self]
      rw [hker_eq, Submodule.mem_span_singleton] at hdiff
      rcases hdiff with ⟨a, ha⟩
      rcases hzmod2 a with rfl | rfl
      · refine ⟨(y, 0), ?_⟩
        simp only [toV, ↓reduceIte]
        rw [zero_smul] at ha
        exact (sub_eq_zero.mp ha.symm).symm
      · refine ⟨(y, 1), ?_⟩
        simp only [toV, one_ne_zero, ↓reduceIte]
        rw [one_smul] at ha
        exact (sub_eq_iff_eq_add'.mp ha.symm).symm
  let feq : V ≃ V' × Fin 2 := (Equiv.ofBijective toV htoV_bij).symm
  let bfly : V' → (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) := fun y =>
    let x0 : F := (rep y).val
    { toFun := fun a j =>
        if j = 0 then a 0 - x0 * γ⁻¹ * (a 1 - a 0) else γ⁻¹ * (a 1 - a 0)
      map_add' := fun a b => by
        ext j
        rcases hfin2 j with rfl | rfl
        · simp only [Pi.add_apply, ↓reduceIte]; ring
        · simp only [Pi.add_apply, one_ne_zero, ↓reduceIte]; ring
      map_smul' := fun c a => by
        ext j
        rcases hfin2 j with rfl | rfl
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ↓reduceIte]; ring
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, one_ne_zero, ↓reduceIte]; ring
      invFun := fun b j =>
        if j = 0 then b 0 + x0 * b 1 else b 0 + (x0 + γ) * b 1
      left_inv := fun a => by
        ext j
        rcases hfin2 j with rfl | rfl <;>
          (simp only [↓reduceIte, one_ne_zero]; field_simp [hγ_ne]; ring)
      right_inv := fun b => by
        ext j
        rcases hfin2 j with rfl | rfl <;>
          (simp only [↓reduceIte, one_ne_zero]; field_simp [hγ_ne]; ring) }
  refine ⟨V', feq, bfly, hfin_V', ?_, ?_⟩
  · intro D v hv
    rcases mem_reedSolomon.mp (hv 0) with ⟨p₀, hp₀deg, hp₀eq⟩
    rcases mem_reedSolomon.mp (hv 1) with ⟨p₁, hp₁deg, hp₁eq⟩
    let qPoly : Polynomial F := Polynomial.X * (Polynomial.X + Polynomial.C γ)
    have hqPoly_deg : qPoly.natDegree = 2 := by
      have hq_eq : qPoly = Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X := by
        simp only [qPoly]; ring
      rw [hq_eq]
      have h1 : (Polynomial.X ^ 2 : Polynomial F).natDegree = 2 := Polynomial.natDegree_X_pow 2
      have h2 : (Polynomial.C γ * Polynomial.X : Polynomial F).natDegree < 2 := by
        refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le γ Polynomial.X) ?_
        rw [Polynomial.natDegree_X]; omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
    have hqPoly_eval : ∀ x : F, qPoly.eval x = q_map x := fun x => by
      simp only [qPoly, q_map, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C]
    let P : Polynomial F := p₀.comp qPoly + Polynomial.X * p₁.comp qPoly
    have hP_deg : P.degree < ((2 * D : ℕ) : WithBot ℕ) := by
      have hdeg_comp : ∀ p : Polynomial F, p.degree < D →
          (p.comp qPoly).degree < ((2 * D : ℕ) : WithBot ℕ) := by
        intro p hp
        by_cases hpc : p.comp qPoly = 0
        · rw [hpc, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hp0 : p ≠ 0 := by intro h0; apply hpc; rw [h0, Polynomial.zero_comp]
          rw [Polynomial.degree_eq_natDegree hp0] at hp
          have hpn : p.natDegree < D := WithBot.coe_lt_coe.mp hp
          rw [Polynomial.degree_eq_natDegree hpc, Polynomial.natDegree_comp, hqPoly_deg]
          have hlt : p.natDegree * 2 < 2 * D := by omega
          exact_mod_cast hlt
      have hdeg_term2 : (Polynomial.X * p₁.comp qPoly).degree < ((2 * D : ℕ) : WithBot ℕ) := by
        by_cases hpc : p₁.comp qPoly = 0
        · rw [hpc, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hp10 : p₁ ≠ 0 := by intro h0; apply hpc; rw [h0, Polynomial.zero_comp]
          rw [Polynomial.degree_eq_natDegree hp10] at hp₁deg
          have hpn : p₁.natDegree < D := WithBot.coe_lt_coe.mp hp₁deg
          refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
          rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hpc, Polynomial.natDegree_comp,
            hqPoly_deg]
          have hlt : 1 + p₁.natDegree * 2 < 2 * D := by omega
          exact_mod_cast hlt
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (hdeg_comp p₀ hp₀deg) hdeg_term2)
    refine mem_reedSolomon.mpr ⟨P, hP_deg, funext fun x => ?_⟩
    generalize hp : feq x = p
    have hx_eq : x = toV p := by
      rw [← hp]
      exact ((Equiv.ofBijective toV htoV_bij).apply_symm_apply x).symm
    have hqx : q_map x.val = p.fst.val := by
      have hq := hqV_toV p
      rw [← hx_eq] at hq
      exact congr_arg Subtype.val hq
    have hP_eval : P.eval x.val = v 0 p.fst + x.val * v 1 p.fst := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_comp, hqPoly_eval, hqx, congr_fun hp₀eq p.fst, congr_fun hp₁eq p.fst]
    rw [hP_eval]
    rcases p with ⟨y, a⟩
    rcases hfin2 a with rfl | rfl
    · have hxval : x.val = (rep y).val := by
        simpa only [toV, ↓reduceIte] using congr_arg Subtype.val hx_eq
      simp only [bfly, LinearEquiv.coe_symm_mk, ↓reduceIte, hxval]
    · have hxval : x.val = (rep y).val + γ := by
        rw [hx_eq]; simp only [toV, one_ne_zero, ↓reduceIte]; rfl
      simp only [bfly, LinearEquiv.coe_symm_mk, one_ne_zero, ↓reduceIte, hxval]
  · intro D c hc a
    rcases mem_reedSolomon.mp hc with ⟨P, hPdeg, hPc⟩
    rcases poly_decomp_quadratic γ D P hPdeg with ⟨p₀, p₁, hp₀deg, hp₁deg, hPeq⟩
    have hbfly_eq : ∀ y : V',
        bfly y (fun b => c (feq.symm (y, b))) =
          fun j => if j = 0 then p₀.eval y.val else p₁.eval y.val := by
      intro y
      have hsymm : (fun b : Fin 2 => c (feq.symm (y, b))) =
          (bfly y).symm (fun j => if j = 0 then p₀.eval y.val else p₁.eval y.val) := by
        ext b
        have hx_toV : feq.symm (y, b) = toV (y, b) := rfl
        have hqx : (feq.symm (y, b)).val * ((feq.symm (y, b)).val + γ) = y.val := by
          rw [hx_toV]
          exact congr_arg Subtype.val (hqV_toV (y, b))
        have hcb : c (feq.symm (y, b)) = p₀.eval y.val + (feq.symm (y, b)).val * p₁.eval y.val := by
          rw [← congr_fun hPc (feq.symm (y, b)), hPeq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_comp, Polynomial.eval_C, hqx]
        rw [hcb]
        rcases hfin2 b with rfl | rfl
        · have hxval : (feq.symm (y, 0)).val = (rep y).val := by
            rw [hx_toV]; simp only [toV, ↓reduceIte]
          simp only [bfly, LinearEquiv.coe_symm_mk, ↓reduceIte, one_ne_zero, hxval]
        · have hxval : (feq.symm (y, 1)).val = (rep y).val + γ := by
            rw [hx_toV]; simp only [toV, one_ne_zero, ↓reduceIte]; rfl
          simp only [bfly, LinearEquiv.coe_symm_mk, one_ne_zero, ↓reduceIte, hxval]
      rw [hsymm, LinearEquiv.apply_symm_apply]
    rcases hfin2 a with rfl | rfl
    · refine mem_reedSolomon.mpr ⟨p₀, hp₀deg, funext fun y => ?_⟩
      rw [congr_fun (hbfly_eq y) 0]
      simp only [↓reduceIte]
    · refine mem_reedSolomon.mpr ⟨p₁, hp₁deg, funext fun y => ?_⟩
      rw [congr_fun (hbfly_eq y) 1]
      simp only [one_ne_zero, ↓reduceIte]

/-- An `r`-round characteristic-2 additive-subspace folding chain of `𝔽₂`-subspaces `V i ≤ F` of
dimension `(r - i) + 5`, equipped with `2`-to-`1` fiber bijections and invertible `2 × 2`
butterflies preserving `Cslib.Code.reedSolomon` codes of dimension `4 * 2 ^ (r - i)` under both
unfolding and forward folding. -/
structure Char2FoldChain (F : Type) [Field F] [Algebra (ZMod 2) F] (r : ℕ) where
  /-- `𝔽₂`-subspace evaluation domain at folding level `i ∈ {0, …, r}`. -/
  V : Fin (r + 1) → Submodule (ZMod 2) F
  /-- Dimension `(r - i) + 5` of `V i` over `𝔽₂`. -/
  hfin : ∀ i : Fin (r + 1), Module.finrank (ZMod 2) (V i) = (r - i.val) + 5
  /-- `2`-to-`1` additive fiber bijection from level `i` to level `i + 1`. -/
  feq : ∀ i : Fin r, V i.castSucc ≃ V i.succ × Fin 2
  /-- Per-fiber invertible `2 × 2` butterfly over `F`. -/
  bfly : ∀ i : Fin r, V i.succ → (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)
  /-- Unfolding a pair of level-`(i + 1)` Reed–Solomon codewords yields a level-`i` codeword. -/
  hunfold : ∀ (i : Fin r) (v : Fin 2 → V i.succ → F),
    (∀ a : Fin 2, v a ∈ reedSolomon (fun y : V i.succ => y.val) (4 * 2 ^ (r - (i.val + 1)))) →
    (fun x : V i.castSucc =>
      (bfly i (feq i x).fst).symm (fun a => v a (feq i x).fst) (feq i x).snd) ∈
      reedSolomon (fun x : V i.castSucc => x.val) (4 * 2 ^ (r - i.val))
  /-- Each butterfly fiber component of a level-`i` Reed–Solomon codeword lies in the
  level-`(i + 1)` Reed–Solomon code. -/
  hfold : ∀ (i : Fin r) (c : V i.castSucc → F),
    c ∈ reedSolomon (fun x : V i.castSucc => x.val) (4 * 2 ^ (r - i.val)) →
    ∀ a : Fin 2, (fun y : V i.succ => bfly i y (fun b => c ((feq i).symm (y, b))) a) ∈
      reedSolomon (fun y : V i.succ => y.val) (4 * 2 ^ (r - (i.val + 1)))

/-- Every `(r + 5)`-dimensional `𝔽₂`-subspace `V₀` of a finite field `F` of characteristic `2`
initiates an `r`-round characteristic-2 additive-subspace folding chain. -/
theorem exists_char2FoldChain {F : Type} [Field F] [Finite F]
    [Algebra (ZMod 2) F] [CharP F 2] :
    ∀ (r : ℕ) (V₀ : Submodule (ZMod 2) F), Module.finrank (ZMod 2) V₀ = r + 5 →
      ∃ ch : Char2FoldChain F r, ch.V 0 = V₀ := by
  intro r
  induction r with
  | zero =>
    intro V₀ hfin
    refine ⟨{
      V := fun _ => V₀
      hfin := fun i => by
        rcases i with ⟨i, hi⟩
        have hi0 : i = 0 := by omega
        subst hi0
        exact hfin
      feq := fun i => Fin.elim0 i
      bfly := fun i => Fin.elim0 i
      hunfold := fun i => Fin.elim0 i
      hfold := fun i => Fin.elim0 i
    }, rfl⟩
  | succ r ih =>
    intro V₀ hfin
    obtain ⟨V₁, feq0, bfly0, hfin1, hunfold0, hfold0⟩ :=
      char2_additive_fold_step V₀ (by omega : Module.finrank (ZMod 2) V₀ = (r + 5) + 1)
    obtain ⟨ch_tail, hV0_tail⟩ := ih V₁ hfin1
    let e0 : V₁ ≃ ch_tail.V 0 := Equiv.subtypeEquivRight (fun x => by rw [hV0_tail])
    let feq_step0 : V₀ ≃ ch_tail.V 0 × Fin 2 :=
      feq0.trans (Equiv.prodCongr e0 (Equiv.refl (Fin 2)))
    let bfly_step0 : ch_tail.V 0 → (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) := fun y => bfly0 (e0.symm y)
    let V' : Fin (r + 2) → Submodule (ZMod 2) F := fun i =>
      match i with
      | ⟨0, _⟩ => V₀
      | ⟨j + 1, hj⟩ => ch_tail.V ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    refine ⟨{
      V := V'
      hfin := fun i => by
        rcases i with ⟨_ | j, hj⟩
        · exact hfin
        · have hsub : r + 1 - (j + 1) = r - j := by omega
          simpa only [V', hsub] using ch_tail.hfin ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      feq := fun i =>
        match i with
        | ⟨0, _⟩ => feq_step0
        | ⟨j + 1, hj⟩ => ch_tail.feq ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      bfly := fun i =>
        match i with
        | ⟨0, _⟩ => bfly_step0
        | ⟨j + 1, hj⟩ => ch_tail.bfly ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      hunfold := fun i => by
        rcases i with ⟨_ | j, hj⟩
        · intro v hv
          have hsub0 : r + 1 - (0 + 1) = r := by omega
          have hpow_eq : 4 * 2 ^ (r + 1 - 0) = 2 * (4 * 2 ^ r) := by
            simp only [Nat.sub_zero, pow_succ]; ring
          have hv1 : ∀ a : Fin 2, (fun y : V₁ => v a (e0 y)) ∈
              reedSolomon (fun y : V₁ => y.val) (4 * 2 ^ r) := by
            intro a
            rcases mem_reedSolomon.mp (hv a) with ⟨p, hpdeg, hpeq⟩
            refine mem_reedSolomon.mpr ⟨p, ?_, funext fun y => congr_fun hpeq (e0 y)⟩
            simpa only [hsub0] using hpdeg
          have hu := hunfold0 (4 * 2 ^ r) (fun a y => v a (e0 y)) hv1
          rw [← hpow_eq] at hu
          exact hu
        · intro v hv
          have hsub1 : r + 1 - (j + 1 + 1) = r - (j + 1) := by omega
          have hsub2 : r + 1 - (j + 1) = r - j := by omega
          have htail := ch_tail.hunfold (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin r) v
            (fun a => by
              have hva := hv a
              dsimp only [V', Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hva ⊢
              simpa only [hsub1] using hva)
          dsimp only [V', Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at htail ⊢
          simpa only [hsub2] using htail
      hfold := fun i => by
        rcases i with ⟨_ | j, hj⟩
        · intro c hc a
          have hsub0 : r + 1 - (0 + 1) = r := by omega
          have hpow_eq : 4 * 2 ^ (r + 1 - 0) = 2 * (4 * 2 ^ r) := by
            simp only [Nat.sub_zero, pow_succ]; ring
          have hc' : c ∈ reedSolomon (fun x : V₀ => x.val) (2 * (4 * 2 ^ r)) := by
            dsimp only [V', Fin.castSucc, Fin.castAdd, Fin.castLE] at hc
            rwa [← hpow_eq]
          rcases mem_reedSolomon.mp (hfold0 (4 * 2 ^ r) c hc' a) with ⟨p, hpdeg, hpeq⟩
          refine mem_reedSolomon.mpr ⟨p, ?_, funext fun y => congr_fun hpeq (e0.symm y)⟩
          simpa only [hsub0] using hpdeg
        · intro c hc a
          have hsub1 : r + 1 - (j + 1 + 1) = r - (j + 1) := by omega
          have hsub2 : r + 1 - (j + 1) = r - j := by omega
          have htail := ch_tail.hfold (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin r) c
            (by
              have hc' := hc
              dsimp only [V', Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hc' ⊢
              simpa only [hsub2] using hc') a
          dsimp only [V', Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at htail ⊢
          simpa only [hsub1] using htail
    }, rfl⟩

end Cslib.Code.LinearCodeIOPP
