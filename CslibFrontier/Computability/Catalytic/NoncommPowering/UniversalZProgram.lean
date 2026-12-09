/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
public import CslibFrontier.Computability.Catalytic.NoncommPowering.LowerBound
import CslibFrontier.Computability.Catalytic.NoncommPowering.SylvesterCRT
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 5b & Theorem 1.1: Universal `(k + 1)`-Call `ℤ`-Program & Complete Main Theorem

Proves from first principles (`0` custom axioms):
1. `thm_34_5_universal_z_program` (`Theorem 34.5`): For every `k ≥ 2`, constructs an explicit
   passive-output, `(k + 1)`-unit-call register program over `ℤ` on `d + 1 = ⌈log_2(k + 1)⌉ + 1`
   total registers computing `x^k` cleanly in `FreeAlg ℤ d` and in **every** associative ring `R`
   with `1` (and via `mapProgInt` over every commutative ring `K` / field `F`).
2. `bckls14_commutative_four_call_z_program` (`Buhrman et al., STOC 2014, §3 / Mertz 2023, Sol. 5`):
   For every `k : ℕ`, constructs an explicit passive-output, `4`-unit-call register program over
   `ℤ` computing `x^k` cleanly in **every** commutative ring `R`.
3. `thm_1_1_exact_noncomm_powering_complexity` (`Theorem 1.1`): Complete synthesis resolving
   Mertz (*Bull. EATCS* 141, 2023, Open Problem 15) in the algebraic non-commutative clean
   register-program model (`RegProg`).

## Model Boundaries
- The `⌈log_2(k + 1)⌉ + 1` register count in `thm_34_5_universal_z_program` is in the
  arbitrary-degree `X`-free polynomial-shear model (`grayEpochShear` has degree `k`); Ben-Or–Cleve
  compilation to elementary degree-2 instructions and coefficient bit-length bounds are not
  formalized here.
- The `k + 1` lower bound rules out straight-line algebraic non-commutative register programs
  (`RegProg`: polynomial shears interleaved with scalar-weighted additive oracle calls), not
  entrywise commutative decompositions of matrices over a field.
-/

public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace Cslib.Catalytic.NoncommPowering

/-! ### 1. Ring-Generic Program Execution Helpers & Scalar Transport `mapProgInt` -/

section ProgExecutionHelpers

@[simp] private lemma evalProgInAlg_nil {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    (x : A) (regs : Fin (m + 1) → A) :
    evalProgInAlg x ([] : RegProg K m) regs = regs := rfl

@[simp] private lemma evalProgInAlg_cons {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    (x : A) (I : RegInstr K m) (P : RegProg K m) (regs : Fin (m + 1) → A) :
    evalProgInAlg x (I :: P) regs = evalProgInAlg x P (evalInstrInAlg x I regs) := rfl

@[simp] private lemma evalProgInAlg_append {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    (x : A) (P₁ P₂ : RegProg K m) (regs : Fin (m + 1) → A) :
    evalProgInAlg x (P₁ ++ P₂) regs = evalProgInAlg x P₂ (evalProgInAlg x P₁ regs) := by
  simp [evalProgInAlg, List.foldl_append]

@[simp] private lemma numCalls_nil {K : Type*} [CommRing K] {m : ℕ} :
    RegProg.numCalls ([] : RegProg K m) = 0 := rfl

@[simp] private lemma numCalls_cons {K : Type*} [CommRing K] {m : ℕ} (I : RegInstr K m)
    (P : RegProg K m) :
    RegProg.numCalls (I :: P) = (if I.isCall then 1 else 0) + RegProg.numCalls P := by
  unfold RegProg.numCalls
  cases h : I.isCall <;> simp [h, Nat.add_comm]

@[simp] private lemma numCalls_append {K : Type*} [CommRing K] {m : ℕ} (P₁ P₂ : RegProg K m) :
    RegProg.numCalls (P₁ ++ P₂) = RegProg.numCalls P₁ + RegProg.numCalls P₂ := by
  simp [RegProg.numCalls, List.filter_append]

private lemma monoidAlg_coeff_finset_sum {K G ι : Type*} [Semiring K] (s : Finset ι)
    (f : ι → MonoidAlgebra K G) (w : G) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finset.sum_insert ha, ih]

private lemma isPassive_append {K : Type*} [CommRing K] {m : ℕ} {P₁ P₂ : RegProg K m}
    (h₁ : P₁.IsPassive) (h₂ : P₂.IsPassive) : (P₁ ++ P₂).IsPassive := by
  intro I hI
  rcases List.mem_append.mp hI with h | h
  · exact h₁ I h
  · exact h₂ I h

private lemma isUnitCall_append {K : Type*} [CommRing K] {m : ℕ} {P₁ P₂ : RegProg K m}
    (h₁ : P₁.IsUnitCall) (h₂ : P₂.IsUnitCall) : (P₁ ++ P₂).IsUnitCall := by
  intro I hI
  rcases List.mem_append.mp hI with h | h
  · exact h₁ I h
  · exact h₂ I h

/-- Embed work register `j : Fin d` into `OtherReg d 0 = {r : Fin (d + 1) // r ≠ 0}`. -/
private def workOtherReg {d : ℕ} (j : Fin d) : OtherReg d 0 :=
  ⟨j.succ, Fin.succ_ne_zero j⟩

/-- Single-variable linear shear `R_{dst} ← R_{dst} + c • R_{src}` (`src ≠ dst`). -/
private def linRegShear {K : Type*} [CommRing K] {m : ℕ} (dst src : Fin (m + 1)) (hne : src ≠ dst)
    (c : K) : RegInstr K m :=
  RegInstr.shear dst (MonoidAlgebra.single (FreeMonoid.of ⟨src, hne⟩) c)

private lemma eval_linRegShear {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {m : ℕ}
    (x : A) (dst src : Fin (m + 1)) (hne : src ≠ dst) (c : K) (regs : Fin (m + 1) → A) :
    evalInstrInAlg x (linRegShear dst src hne c) regs =
      Function.update regs dst (regs dst + c • regs src) := by
  simp [linRegShear, evalInstrInAlg, evalShearInAlg]

private lemma algebra_int_eq {A : Type*} [Ring A] (inst1 inst2 : Algebra ℤ A) :
    inst1 = inst2 :=
  Algebra.algebra_ext inst1 inst2 fun r => by
    let f1 : ℤ →+* A := @algebraMap ℤ A _ _ inst1
    let f2 : ℤ →+* A := @algebraMap ℤ A _ _ inst2
    exact DFunLike.congr_fun (RingHom.ext_int f1 f2) r

private lemma cleanlyComputesPowInAlg_int_inst {A : Type*} [Ring A] (inst : Algebra ℤ A)
    {m : ℕ} {P : RegProg ℤ m} {k : ℕ}
    (h : @CleanlyComputesPowInAlg ℤ _ A _ (Ring.toIntAlgebra A) m P k) :
    @CleanlyComputesPowInAlg ℤ _ A _ inst m P k :=
  algebra_int_eq (Ring.toIntAlgebra A) inst ▸ h

private lemma linRegShear_isPassive {K : Type*} [CommRing K] {m : ℕ}
    (dst src : Fin (m + 1)) (hne : src ≠ dst) (hsrc0 : src ≠ 0) (c : K) :
    RegProg.IsPassive ([linRegShear dst src hne c] : RegProg K m) := by
  classical
  intro I hI
  rcases List.mem_singleton.mp hI with rfl
  intro w hw u hu
  have hw_eq : w = FreeMonoid.of ⟨src, hne⟩ := by
    by_contra hne_w
    rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
      Finsupp.single_eq_of_ne hne_w] at hw
    exact hw rfl
  subst hw_eq
  rw [FreeMonoid.toList_of, List.mem_singleton] at hu
  subst hu
  exact hsrc0

/-- Transport a register program `P : RegProg ℤ m` to `RegProg K m` along `ℤ →+* K`. -/
private def mapShearPolyInt (K : Type*) [CommRing K] {m : ℕ} {dst : Fin (m + 1)}
    (p : ShearPoly ℤ m dst) : ShearPoly K m dst :=
  MonoidAlgebra.lift ℤ (ShearPoly K m dst) (FreeMonoid (OtherReg m dst))
    (MonoidAlgebra.of K (FreeMonoid (OtherReg m dst))) p

/-- Scalar transport of a `ℤ`-instruction to a `K`-instruction along `ℤ →+* K`. -/
private def mapInstrInt (K : Type*) [CommRing K] {m : ℕ} : RegInstr ℤ m → RegInstr K m
  | .shear dst poly => .shear dst (mapShearPolyInt K poly)
  | .call dst lam   => .call dst (lam : K)

/-- Scalar transport of a `ℤ`-register program to a `K`-register program along `ℤ →+* K`. -/
private def mapProgInt (K : Type*) [CommRing K] {m : ℕ} (P : RegProg ℤ m) : RegProg K m :=
  P.map (mapInstrInt K)

private lemma evalShearInAlg_mapShearPolyInt (K A : Type*) [CommRing K] [Ring A] [Algebra K A]
    {m : ℕ} {dst : Fin (m + 1)} (p : ShearPoly ℤ m dst) (regs : Fin (m + 1) → A) :
    evalShearInAlg (mapShearPolyInt K p) regs = evalShearInAlg p regs := by
  unfold evalShearInAlg mapShearPolyInt
  have hcomp : (MonoidAlgebra.lift K A (FreeMonoid (OtherReg m dst))
      (FreeMonoid.lift fun u => regs u.val)).toRingHom.comp
      (MonoidAlgebra.lift ℤ (ShearPoly K m dst) (FreeMonoid (OtherReg m dst))
        (MonoidAlgebra.of K (FreeMonoid (OtherReg m dst)))).toRingHom =
      (MonoidAlgebra.lift ℤ A (FreeMonoid (OtherReg m dst))
        (FreeMonoid.lift fun u => regs u.val)).toRingHom := by
    refine MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) ?_
    refine FreeMonoid.hom_eq fun u => ?_
    simp
  exact DFunLike.congr_fun hcomp p

private lemma evalProgInAlg_mapProgInt (K A : Type*) [CommRing K] [Ring A] [Algebra K A]
    {m : ℕ} (x : A) (P : RegProg ℤ m) (regs : Fin (m + 1) → A) :
    evalProgInAlg x (mapProgInt K P) regs = evalProgInAlg x P regs := by
  induction P generalizing regs with
  | nil => rfl
  | cons I rest ih =>
    change evalProgInAlg x (mapInstrInt K I :: mapProgInt K rest) regs = _
    rw [evalProgInAlg_cons, evalProgInAlg_cons]
    have hstep : evalInstrInAlg x (mapInstrInt K I) regs = evalInstrInAlg x I regs := by
      cases I with
      | shear dst poly =>
        simp [mapInstrInt, evalInstrInAlg, evalShearInAlg_mapShearPolyInt]
      | call dst lam =>
        dsimp only [mapInstrInt, evalInstrInAlg]
        congr 2
        rw [Algebra.smul_def, Algebra.smul_def, map_intCast, eq_intCast]
    rw [hstep, ih]

private lemma mapProgInt_numCalls (K : Type*) [CommRing K] {m : ℕ} (P : RegProg ℤ m) :
    RegProg.numCalls (mapProgInt K P) = RegProg.numCalls P := by
  induction P with
  | nil => rfl
  | cons I rest ih =>
    change RegProg.numCalls (mapInstrInt K I :: mapProgInt K rest) = _
    cases I <;> simp [RegInstr.isCall, mapInstrInt, ih]

private lemma mapProgInt_isUnitCall (K : Type*) [CommRing K] {m : ℕ} {P : RegProg ℤ m}
    (hU : P.IsUnitCall) : (mapProgInt K P).IsUnitCall := by
  intro I hI
  rw [mapProgInt, List.mem_map] at hI
  rcases hI with ⟨J, hJ, rfl⟩
  have hJU := hU J hJ
  cases J with
  | shear _ _ => trivial
  | call dst lam =>
    rcases hJU with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

private lemma mapProgInt_isPassive (K : Type*) [CommRing K] {m : ℕ} {P : RegProg ℤ m}
    (hP : P.IsPassive) : (mapProgInt K P).IsPassive := by
  classical
  intro I hI
  rw [mapProgInt, List.mem_map] at hI
  rcases hI with ⟨J, hJ, rfl⟩
  have hJP := hP J hJ
  cases J with
  | call _ _ => trivial
  | shear dst poly =>
    intro w hw u hu
    have hw_mem : w ∈ poly.coeff.support := by
      by_contra hnot
      have hc0 : poly.coeff w = 0 := Finsupp.notMem_support_iff.mp hnot
      have hmap_eq : mapShearPolyInt K poly =
          ∑ v ∈ poly.coeff.support, MonoidAlgebra.single v (poly.coeff v : K) := by
        unfold mapShearPolyInt
        rw [MonoidAlgebra.lift_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, zsmul_one]
      have hcw : (mapShearPolyInt K poly).coeff w = 0 := by
        rw [hmap_eq, monoidAlg_coeff_finset_sum]
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with hvw
        · subst hvw; exact (hnot hv).elim
        · rfl
      exact (Finsupp.mem_support_iff.mp hw) hcw
    exact hJP w hw_mem u hu

end ProgExecutionHelpers

/-! ### 2. Non-Commutative Binomial Expansion & `Theorem 34.5` (`Universal Z-Program`) -/

section UniversalZProgram

private lemma list_prod_ofFn_succ {R : Type*} [Ring R] {n : ℕ} (f : Fin (n + 1) → R) :
    (List.ofFn f).prod = f 0 * (List.ofFn fun i : Fin n => f i.succ).prod := by
  rw [List.ofFn_succ, List.prod_cons]

private lemma list_prod_ofFn_const {R : Type*} [Ring R] (x : R) :
    ∀ n : ℕ, (List.ofFn fun _ : Fin n => x).prod = x ^ n
  | 0 => by simp
  | n + 1 => by
    rw [list_prod_ofFn_succ, list_prod_ofFn_const x n, pow_succ']

/-- Non-commutative expansion of `(a_0 + b_0) * ⋯ * (a_{n-1} + b_{n-1})` in any `[Ring R]`. -/
private lemma noncomm_prod_add {R : Type*} [Ring R] :
    ∀ {n : ℕ} (a b : Fin n → R),
      (List.ofFn fun i => a i + b i).prod =
        ∑ mask : Fin n → Bool, (List.ofFn fun i => if mask i then b i else a i).prod
  | 0, _, _ => by
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact Fin.elim0 i
    simp only [huniq, Finset.sum_singleton, List.ofFn_zero, List.prod_nil]
  | n + 1, a, b => by
    rw [list_prod_ofFn_succ, noncomm_prod_add (fun i => a i.succ) (fun i => b i.succ),
      add_mul, Finset.mul_sum, Finset.mul_sum]
    let eqv : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun f => by ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp }
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;>
    · refine Finset.sum_congr rfl fun m' _ => ?_
      rw [list_prod_ofFn_succ]
      simp [eqv]

private lemma noncomm_prod_zsmul {R : Type*} [Ring R] (x : R) :
    ∀ {n : ℕ} (a : Fin n → R) (c : Fin n → ℤ) (mask : Fin n → Bool),
      (List.ofFn fun i => if mask i then c i • x else a i).prod =
        (∏ i : Fin n, if mask i then c i else 1) •
          (List.ofFn fun i => if mask i then x else a i).prod
  | 0, _, _, _ => by simp
  | n + 1, a, c, mask => by
    rw [list_prod_ofFn_succ, list_prod_ofFn_succ, Fin.prod_univ_succ,
      noncomm_prod_zsmul x (fun i => a i.succ) (fun i => c i.succ) (fun i => mask i.succ)]
    cases mask 0
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [mul_smul_comm]
    · simp only [↓reduceIte]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Monomial word in `FreeMonoid (OtherReg d 0)` associated to a `k`-tuple `idx : Fin k → Fin d`. -/
private def tupleOtherWord {k d : ℕ} (idx : Fin k → Fin d) : FreeMonoid (OtherReg d 0) :=
  FreeMonoid.ofList (List.ofFn fun i => workOtherReg (idx i))

private lemma evalShear_single_tupleOtherWord {R : Type*} [Ring R] {k d : ℕ}
    (idx : Fin k → Fin d) (w : ℤ) (regs : Fin (d + 1) → R) :
    evalShearInAlg (MonoidAlgebra.single (tupleOtherWord idx) w) regs =
      w • (List.ofFn fun i : Fin k => regs (idx i).succ).prod := by
  unfold evalShearInAlg tupleOtherWord
  rw [MonoidAlgebra.lift_single, zsmul_eq_mul, zsmul_eq_mul]
  congr 1
  have hlift : ∀ l : List (OtherReg d 0),
      FreeMonoid.lift (fun u : OtherReg d 0 => regs u.val) (FreeMonoid.ofList l) =
        (l.map fun u => regs u.val).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons u rest ih =>
      rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, List.map_cons,
        List.prod_cons, ih]
  simp only [hlift, List.map_ofFn, Function.comp_def, workOtherReg]

/-- Epoch `u` shear instruction on passive output `R_0` (`Section 5`). -/
private def grayEpochShear {k d : ℕ} (weight : ℕ → ℤ) : RegInstr ℤ d :=
  RegInstr.shear 0
    (∑ idx : Fin k → Fin d,
      MonoidAlgebra.single (tupleOtherWord idx) (weight (∑ i : Fin k, (idx i).val)))

private lemma grayEpochShear_isPassive {k d : ℕ} (weight : ℕ → ℤ) :
    RegProg.IsPassive ([grayEpochShear (k := k) (d := d) weight] : RegProg ℤ d) := by
  classical
  intro I hI
  rcases List.mem_singleton.mp hI with rfl
  intro w hw u hu
  rw [MonoidAlgebra.coeff_sum] at hw
  obtain ⟨idx, _, hmem⟩ := Finset.mem_biUnion.mp (Finset.mem_of_subset Finsupp.support_finsetSum hw)
  have hw_eq : w = tupleOtherWord idx := by
    by_contra hne
    rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
      Finsupp.single_eq_of_ne hne] at hmem
    exact hmem rfl
  subst hw_eq
  unfold tupleOtherWord at hu
  rw [FreeMonoid.toList_ofList, List.mem_ofFn] at hu
  rcases hu with ⟨i, rfl⟩
  exact Fin.succ_ne_zero (idx i)

private lemma eval_grayEpochShear {R : Type*} [Ring R] {k d : ℕ} (x : R)
    (weight : ℕ → ℤ) (regs : Fin (d + 1) → R) :
    evalInstrInAlg x (grayEpochShear (k := k) (d := d) weight) regs =
      Function.update regs 0
        (regs 0 + ∑ idx : Fin k → Fin d,
          (weight (∑ i : Fin k, (idx i).val)) •
            (List.ofFn fun i : Fin k => regs (idx i).succ).prod) := by
  simp only [grayEpochShear, evalInstrInAlg]
  congr 2
  unfold evalShearInAlg
  rw [map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  exact evalShear_single_tupleOtherWord idx _ regs

/-- Sequential Gray-code prefix walk (`Epochs 0 .. m_steps`, `m_steps` unit calls). -/
private def grayWalkProg {k d : ℕ} (hk_lt : k + 1 ≤ (grayCode d).length)
    (wFn : Fin (k + 1) → ℕ → ℤ) : (m_steps : ℕ) → (hm : m_steps ≤ k) → RegProg ℤ d
  | 0, _ => [grayEpochShear (k := k) (d := d) (wFn ⟨0, Nat.succ_pos k⟩)]
  | u + 1, hm =>
      let prev := grayWalkProg hk_lt wFn u (Nat.le_of_succ_le hm)
      let stepSpec := grayCode_step_diff d u (by omega)
      let j₀ := stepSpec.choose
      let σ := stepSpec.choose_spec.choose
      prev ++ [RegInstr.call j₀.succ σ,
        grayEpochShear (k := k) (d := d) (wFn ⟨u + 1, Nat.lt_succ_of_le hm⟩)]

private lemma grayWalkProg_props {k d : ℕ} (hk_lt : k + 1 ≤ (grayCode d).length)
    (wFn : Fin (k + 1) → ℕ → ℤ) :
    ∀ (u : ℕ) (hu : u ≤ k),
      let P := grayWalkProg hk_lt wFn u hu
      P.IsPassive ∧ P.IsUnitCall ∧ P.numCalls = u ∧
      ∀ {R : Type*} [Ring R] (x : R) (tau : Fin (d + 1) → R),
        (∀ j : Fin d,
          evalProgInAlg x P tau j.succ =
            tau j.succ + ((Bool.toNat (((grayCode d)[u]'(by omega)) j) : ℕ) : ℤ) • x) ∧
        evalProgInAlg x P tau 0 =
          tau 0 + ∑ v : Fin (u + 1), ∑ idx : Fin k → Fin d,
            (wFn ⟨v.val, by omega⟩ (∑ i : Fin k, (idx i).val)) •
              (List.ofFn fun i : Fin k =>
                tau (idx i).succ +
                  ((Bool.toNat (((grayCode d)[v.val]'(by omega)) (idx i)) : ℕ) : ℤ) • x).prod
  | 0, hu => by
    refine ⟨grayEpochShear_isPassive _, ?_, rfl, ?_⟩
    · intro I hI
      rcases List.mem_singleton.mp hI with rfl
      trivial
    · intro R _ x tau
      simp only [grayWalkProg, evalProgInAlg_cons, evalProgInAlg_nil, eval_grayEpochShear]
      refine ⟨fun j => ?_, ?_⟩
      · rw [Function.update_of_ne (Fin.succ_ne_zero j), grayCode_zero]
        simp
      · rw [Function.update_self, Fin.sum_univ_one]
        congr 1
        refine Finset.sum_congr rfl fun idx _ => ?_
        congr 2
        ext1
        simp [grayCode_zero]
  | u + 1, hu => by
    obtain ⟨hP_prev, hU_prev, hC_prev, hEval_prev⟩ :=
      grayWalkProg_props hk_lt wFn u (Nat.le_of_succ_le hu)
    let stepSpec := grayCode_step_diff d u (by omega)
    let j₀ : Fin d := stepSpec.choose
    let σ : ℤ := stepSpec.choose_spec.choose
    obtain ⟨hσ, hj_diff⟩ := stepSpec.choose_spec.choose_spec
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine isPassive_append hP_prev ?_
      intro I hI
      rcases List.mem_cons.mp hI with rfl | hmem
      · trivial
      · exact grayEpochShear_isPassive _ I hmem
    · refine isUnitCall_append hU_prev ?_
      intro I hI
      rcases List.mem_cons.mp hI with rfl | hmem
      · exact hσ
      · rcases List.mem_singleton.mp hmem with rfl
        trivial
    · simp [grayWalkProg, grayEpochShear, RegInstr.isCall, hC_prev]
    · intro R _ x tau
      rcases hEval_prev x tau with ⟨hWork_prev, hOut_prev⟩
      simp only [grayWalkProg, evalProgInAlg_append, evalProgInAlg_cons, evalProgInAlg_nil]
      set st₁ := evalProgInAlg x (grayWalkProg hk_lt wFn u (Nat.le_of_succ_le hu)) tau
      set st₂ := evalInstrInAlg x (RegInstr.call j₀.succ σ) st₁
      have hst₂_work : ∀ j : Fin d, st₂ j.succ =
          tau j.succ + ((Bool.toNat (((grayCode d)[u + 1]'(by omega)) j) : ℕ) : ℤ) • x := by
        intro j
        simp only [st₂, evalInstrInAlg]
        by_cases hj : j = j₀
        · subst hj
          rw [Function.update_self, hWork_prev j₀, add_assoc, ← add_smul, hj_diff j₀,
            ite_eq_left_iff.mpr fun h => (h rfl).elim]
        · have hne : j.succ ≠ j₀.succ := fun h => hj (Fin.succ_inj.mp h)
          rw [Function.update_of_ne hne, hWork_prev j, hj_diff j,
            ite_eq_right_iff.mpr fun h => (hj h).elim, add_zero]
      have hst₂_out : st₂ 0 = st₁ 0 := by
        simp only [st₂, evalInstrInAlg, Function.update_of_ne (Fin.succ_ne_zero j₀).symm]
      rw [eval_grayEpochShear]
      refine ⟨fun j => ?_, ?_⟩
      · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
        exact hst₂_work j
      · rw [Function.update_self, hst₂_out, hOut_prev, add_assoc]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        congr 2
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp only [Fin.val_last, hst₂_work]

/-- `SL_d(ℤ)` shear sweep over a list `js : List (Fin d)` (`all ≠ j₁`), adding `c • R_{j₁.succ}`
    to each `R_{j.succ}` (`0` oracle calls). -/
private def sweepWorkList {d : ℕ} (j₁ : Fin d) (c : ℤ) :
    (js : List (Fin d)) → (∀ j ∈ js, j ≠ j₁) → RegProg ℤ d
  | [], _ => []
  | j :: rest, hne_all =>
      have hj_ne : j₁.succ ≠ j.succ := fun h =>
        (hne_all j List.mem_cons_self) (Fin.succ_inj.mp h).symm
      linRegShear j.succ j₁.succ hj_ne c ::
        sweepWorkList j₁ c rest (fun i hi => hne_all i (List.mem_cons_of_mem _ hi))

private lemma sweepWorkList_props {d : ℕ} (j₁ : Fin d) (c : ℤ) :
    ∀ (js : List (Fin d)), js.Nodup → ∀ (hne_all : ∀ j ∈ js, j ≠ j₁),
      let P := sweepWorkList j₁ c js hne_all
      P.IsPassive ∧ P.IsUnitCall ∧ P.numCalls = 0 ∧
      ∀ {R : Type*} [Ring R] (x : R) (regs : Fin (d + 1) → R),
        evalProgInAlg x P regs 0 = regs 0 ∧
        (∀ j : Fin d, evalProgInAlg x P regs j.succ =
          if j ∈ js then regs j.succ + c • regs j₁.succ else regs j.succ)
  | [], _, _ => ⟨fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | j :: rest, hnodup, hne_all => by
    rw [List.nodup_cons] at hnodup
    have hj_ne1 : j ≠ j₁ := hne_all j List.mem_cons_self
    have hj_ne : j₁.succ ≠ j.succ := fun h => hj_ne1 (Fin.succ_inj.mp h).symm
    obtain ⟨hP_r, hU_r, hC_r, hEval_r⟩ :=
      sweepWorkList_props j₁ c rest hnodup.2 (fun i hi => hne_all i (List.mem_cons_of_mem _ hi))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro I hI
      rcases List.mem_cons.mp hI with rfl | hmem
      · exact linRegShear_isPassive j.succ j₁.succ hj_ne (Fin.succ_ne_zero j₁) c _
          (List.mem_singleton.mpr rfl)
      · exact hP_r I hmem
    · intro I hI
      rcases List.mem_cons.mp hI with rfl | hmem
      · trivial
      · exact hU_r I hmem
    · simp [sweepWorkList, linRegShear, RegInstr.isCall, hC_r]
    · intro R _ x regs
      simp only [sweepWorkList, evalProgInAlg_cons, eval_linRegShear]
      set regs' := Function.update regs j.succ (regs j.succ + c • regs j₁.succ)
      rcases hEval_r x regs' with ⟨h0, hwork⟩
      have hregs'_j1 : regs' j₁.succ = regs j₁.succ := by
        simp [regs', Function.update_of_ne hj_ne]
      refine ⟨by rw [h0]; simp [regs', Function.update_of_ne (Fin.succ_ne_zero j).symm],
        fun i => ?_⟩
      rw [hwork i, hregs'_j1]
      by_cases hij : i = j
      · subst hij
        have hnot : i ∉ rest := hnodup.1
        simp [regs', hnot]
      · have hne_succ : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
        dsimp only [regs']
        rw [Function.update_of_ne hne_succ]
        simp [hij]

/-- `1`-call `SL_d(ℤ)` shear-reset cleaning all active bit registers after Epoch `k`. -/
private def grayResetProg {d k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k + 1 ≤ (grayCode d).length) :
    RegProg ℤ d :=
  let gk := (grayCode d)[k]'(by omega)
  let j₁ := (grayCode_nonzero_at_pos (d := d) hk1 (by omega)).choose
  let others : List (Fin d) := (List.finRange d).filter fun j => decide (gk j = true ∧ j ≠ j₁)
  have hne_all : ∀ j ∈ others, j ≠ j₁ := fun j hj =>
    (of_decide_eq_true (List.mem_filter.mp hj).2).2
  sweepWorkList j₁ (-1) others hne_all ++
    [RegInstr.call j₁.succ (-1)] ++
    sweepWorkList j₁ 1 others hne_all

private lemma grayResetProg_props {d k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k + 1 ≤ (grayCode d).length) :
    let P_rst := grayResetProg hk1 hk_lt
    P_rst.IsPassive ∧ P_rst.IsUnitCall ∧ P_rst.numCalls = 1 ∧
    ∀ {R : Type*} [Ring R] (x : R) (regs : Fin (d + 1) → R) (tau : Fin (d + 1) → R),
      (∀ j : Fin d, regs j.succ =
        tau j.succ + ((Bool.toNat (((grayCode d)[k]'(by omega)) j) : ℕ) : ℤ) • x) →
      evalProgInAlg x P_rst regs 0 = regs 0 ∧
      (∀ j : Fin d, evalProgInAlg x P_rst regs j.succ = tau j.succ) := by
  set gk := (grayCode d)[k]'(by omega)
  let hspec_j₁ := grayCode_nonzero_at_pos (d := d) hk1 (by omega)
  set j₁ := hspec_j₁.choose
  have hj₁_true : gk j₁ = true := hspec_j₁.choose_spec
  set others : List (Fin d) := (List.finRange d).filter fun j => decide (gk j = true ∧ j ≠ j₁)
  have hothers_nodup : others.Nodup := (List.nodup_finRange d).filter _
  have hne_all : ∀ j ∈ others, j ≠ j₁ := fun j hj =>
    (of_decide_eq_true (List.mem_filter.mp hj).2).2
  have hmem_others : ∀ j : Fin d, j ∈ others ↔ (gk j = true ∧ j ≠ j₁) := fun j => by
    simp [others]
  obtain ⟨hP1, hU1, hC1, hEv1⟩ := sweepWorkList_props j₁ (-1) others hothers_nodup hne_all
  obtain ⟨hP2, hU2, hC2, hEv2⟩ := sweepWorkList_props j₁ 1 others hothers_nodup hne_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isPassive_append (isPassive_append hP1 ?_) hP2
    intro I hI; rcases List.mem_singleton.mp hI with rfl; trivial
  · refine isUnitCall_append (isUnitCall_append hU1 ?_) hU2
    intro I hI; rcases List.mem_singleton.mp hI with rfl; exact Or.inr rfl
  · dsimp only [grayResetProg]
    rw [numCalls_append, numCalls_append, hC1, hC2]
    simp [RegInstr.isCall]
  · intro R _ x regs tau hregs
    simp only [grayResetProg, evalProgInAlg_append, evalProgInAlg_cons, evalProgInAlg_nil]
    set st₁ := evalProgInAlg x (sweepWorkList j₁ (-1) others hne_all) regs
    set st₂ := evalInstrInAlg x (RegInstr.call j₁.succ (-1)) st₁
    rcases hEv1 x regs with ⟨h0_1, hw_1⟩
    have hst₁_j₁ : st₁ j₁.succ = tau j₁.succ + x := by
      have := hw_1 j₁
      rw [ite_eq_right_iff.mpr fun hm => ((hne_all j₁ hm) rfl).elim, hregs j₁, hj₁_true] at this
      simpa using this
    have hst₂_0 : st₂ 0 = regs 0 := by
      simp only [st₂, evalInstrInAlg]
      rw [Function.update_of_ne (Fin.succ_ne_zero j₁).symm]
      exact h0_1
    have hst₂_j₁ : st₂ j₁.succ = tau j₁.succ := by
      simp only [st₂, evalInstrInAlg, Function.update_self, hst₁_j₁,
        neg_one_smul, add_neg_cancel_right]
    rcases hEv2 x st₂ with ⟨h0_2, hw_2⟩
    refine ⟨h0_2.trans hst₂_0, fun j => ?_⟩
    rw [hw_2 j, hst₂_j₁]
    by_cases hj1 : j = j₁
    · subst hj1
      rw [ite_eq_right_iff.mpr fun hm => ((hne_all j₁ hm) rfl).elim]
      exact hst₂_j₁
    · have hne_s : j.succ ≠ j₁.succ := fun h => hj1 (Fin.succ_inj.mp h)
      have hst₂_j : st₂ j.succ = st₁ j.succ := by
        dsimp only [st₂, evalInstrInAlg]
        rw [Function.update_of_ne hne_s]
      have hst₁_j : st₁ j.succ =
          if j ∈ others then regs j.succ + (-1 : ℤ) • regs j₁.succ else regs j.succ := hw_1 j
      rw [hst₂_j, hst₁_j]
      by_cases hgk : gk j = true
      · have hm : j ∈ others := (hmem_others j).mpr ⟨hgk, hj1⟩
        rw [ite_eq_left_iff.mpr fun h => (h hm).elim,
          ite_eq_left_iff.mpr fun h => (h hm).elim, hregs j, hregs j₁, hgk, hj₁_true]
        simp only [Bool.toNat_true, Nat.cast_one, one_smul, neg_one_smul]
        abel
      · have hm : j ∉ others := fun h => hgk ((hmem_others j).mp h).1
        have hgk_f : gk j = false := Bool.eq_false_iff.mpr hgk
        rw [ite_eq_right_iff.mpr fun h => (hm h).elim,
          ite_eq_right_iff.mpr fun h => (hm h).elim, hregs j, hgk_f]
        simp

/-- Equivalence splitting a `Fin k → Fin d` index assignment along a Boolean mask. -/
private def splitIdxEquiv {k d : ℕ} (mask : Fin k → Bool) :
    (({ i : Fin k // mask i = false } → Fin d) × ({ i : Fin k // mask i = true } → Fin d)) ≃
      (Fin k → Fin d) where
  toFun p i := if h : mask i = true then p.2 ⟨i, h⟩ else p.1 ⟨i, Bool.eq_false_iff.mpr h⟩
  invFun idx := (fun i => idx i.val, fun i => idx i.val)
  left_inv := fun ⟨f₀, f₁⟩ => by
    ext ⟨i, hi⟩
    · simp [hi]
    · simp [hi]
  right_inv idx := by
    ext i
    by_cases h : mask i = true <;> simp [h]

@[simp] private lemma splitIdxEquiv_apply_false {k d : ℕ} (mask : Fin k → Bool)
    (f₀ : { i : Fin k // mask i = false } → Fin d)
    (f₁ : { i : Fin k // mask i = true } → Fin d)
    (i : Fin k) (hi : mask i = false) :
    splitIdxEquiv mask (f₀, f₁) i = f₀ ⟨i, hi⟩ := by
  simp [splitIdxEquiv, hi]

@[simp] private lemma splitIdxEquiv_apply_true {k d : ℕ} (mask : Fin k → Bool)
    (f₀ : { i : Fin k // mask i = false } → Fin d)
    (f₁ : { i : Fin k // mask i = true } → Fin d)
    (i : Fin k) (hi : mask i = true) :
    splitIdxEquiv mask (f₀, f₁) i = f₁ ⟨i, hi⟩ := by
  simp [splitIdxEquiv, hi]

private lemma sum_fin_split_mask {k : ℕ} (mask : Fin k → Bool) (f : Fin k → ℕ) :
    ∑ i : Fin k, f i =
      (∑ i : { i : Fin k // mask i = false }, f i.val) +
      (∑ i : { i : Fin k // mask i = true }, f i.val) := by
  have hpart : (Finset.univ : Finset (Fin k)) =
      (Finset.univ.filter fun i => mask i = false) ∪
      (Finset.univ.filter fun i => mask i = true) := by
    ext i; cases mask i <;> simp
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin k => mask i = false)
      (Finset.univ.filter fun i : Fin k => mask i = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1; rw [h0] at h1; cases h1
  conv_lhs => rw [hpart, Finset.sum_union hdisj]
  rw [Finset.sum_subtype (p := fun i => mask i = false) _ (fun _ => by simp),
    Finset.sum_subtype (p := fun i => mask i = true) _ (fun _ => by simp)]

private lemma prod_fin_true_mask {k : ℕ} (mask : Fin k → Bool) (f : Fin k → ℤ) :
    (∏ i : Fin k, if mask i then f i else 1) =
      ∏ i : { i : Fin k // mask i = true }, f i.val := by
  have hpart : (Finset.univ : Finset (Fin k)) =
      (Finset.univ.filter fun i => mask i = false) ∪
      (Finset.univ.filter fun i => mask i = true) := by
    ext i; cases mask i <;> simp
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin k => mask i = false)
      (Finset.univ.filter fun i : Fin k => mask i = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1; rw [h0] at h1; cases h1
  conv_lhs => rw [hpart, Finset.prod_union hdisj]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i => mask i = false),
      if mask i then f i else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    rw [Finset.mem_filter] at hi
    simp [hi.2]
  rw [h1, one_mul, Finset.prod_subtype (p := fun i => mask i = true) _ (fun _ => by simp)]
  refine Finset.prod_congr rfl fun i _ => by simp [i.property]

private lemma single_branch_mask_sum {k d : ℕ} (hd : 0 < d) (hk_lt : k + 1 ≤ (grayCode d).length)
    {Φ : ℤ[X]} (hΦ_mon : Φ.Monic) (hΦ_deg : Φ.natDegree = d)
    {M : ℤ} {lamPoly : Fin (k + 1) → ℤ[X]}
    (hLag : ∀ q ≤ k,
      (∑ u : Fin (k + 1), lamPoly u *
        (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ =
        if q = k then C M else 0)
    (mask : Fin k → Bool)
    (tauChoice : { i : Fin k // mask i = false } → Fin d) :
    (∑ u : Fin (k + 1), ∑ xChoice : { i : Fin k // mask i = true } → Fin d,
      (∏ i : { i : Fin k // mask i = true },
        ((Bool.toNat (((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
            (xChoice i)) : ℕ) : ℤ)) *
      ((lamPoly u * X ^ ((∑ i : { i : Fin k // mask i = false }, (tauChoice i).val) +
        (∑ i : { i : Fin k // mask i = true }, (xChoice i).val))) %ₘ Φ).coeff 0) =
      if ∀ i : Fin k, mask i = true then M else 0 := by
  set S_tau := ∑ i : { i : Fin k // mask i = false }, (tauChoice i).val
  set q := Fintype.card { i : Fin k // mask i = true }
  have hqk : q ≤ k := by
    have := Fintype.card_subtype_le (fun i : Fin k => mask i = true)
    simpa [q] using this
  have hpoly_eq : ∀ u : Fin (k + 1),
      (∑ xChoice : { i : Fin k // mask i = true } → Fin d,
        (∏ i : { i : Fin k // mask i = true },
          ((Bool.toNat (((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
            (xChoice i)) : ℕ) : ℤ)) *
        ((lamPoly u * X ^ (S_tau +
          ∑ i : { i : Fin k // mask i = true }, (xChoice i).val)) %ₘ Φ).coeff 0) =
      ((X ^ S_tau * (lamPoly u *
        (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q)) %ₘ Φ).coeff 0 := by
    intro u
    set gu := (grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt)
    have hexp_pow : (bitPoly gu) ^ q =
        ∑ xChoice : { i : Fin k // mask i = true } → Fin d,
          C (∏ i : { i : Fin k // mask i = true }, ((Bool.toNat (gu (xChoice i)) : ℕ) : ℤ)) *
            X ^ (∑ i : { i : Fin k // mask i = true }, (xChoice i).val) := by
      have hcard_prod : (bitPoly gu) ^ q =
          ∏ _i : { i : Fin k // mask i = true }, bitPoly gu := by
        simp [q]
      rw [hcard_prod]
      dsimp [bitPoly]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun xChoice _ => ?_
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hexp_pow, Finset.mul_sum, Finset.mul_sum,
      ← AdjoinRoot.modByMonicHom_mk hΦ_mon, map_sum, map_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun xChoice _ => ?_
    set c_x : ℤ := ∏ i : { i : Fin k // mask i = true }, ((Bool.toNat (gu (xChoice i)) : ℕ) : ℤ)
    set S_x : ℕ := ∑ i : { i : Fin k // mask i = true }, (xChoice i).val
    have hterm : X ^ S_tau * (lamPoly u * (C c_x * X ^ S_x)) =
        C c_x * (lamPoly u * X ^ (S_tau + S_x)) := by
      rw [pow_add]; ring
    have hmk_C : AdjoinRoot.mk Φ (C c_x) = (c_x : AdjoinRoot Φ) := by simp
    rw [hterm, map_mul, hmk_C, ← zsmul_eq_mul, LinearMap.map_smul,
      AdjoinRoot.modByMonicHom_mk hΦ_mon, Polynomial.smul_eq_C_mul, coeff_C_mul]
  simp_rw [hpoly_eq]
  have hsum_mod : (∑ u : Fin (k + 1),
      ((X ^ S_tau * (lamPoly u *
        (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q)) %ₘ Φ).coeff 0) =
      ((X ^ S_tau * ((∑ u : Fin (k + 1), lamPoly u *
        (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q)
          %ₘ Φ)) %ₘ Φ).coeff 0 := by
    rw [← finsetSum_coeff]
    refine congrArg (fun P : ℤ[X] => P.coeff 0) ?_
    have hlhs : (∑ u : Fin (k + 1),
        (X ^ S_tau * (lamPoly u *
          (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q)) %ₘ Φ) =
        (X ^ S_tau * ∑ u : Fin (k + 1), lamPoly u *
          (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ := by
      simp_rw [← AdjoinRoot.modByMonicHom_mk hΦ_mon]
      rw [← map_sum, ← map_sum, ← Finset.mul_sum]
    rw [hlhs, modByMonic_eq_iff_mk_eq hΦ_mon, map_mul, map_mul,
      ← AdjoinRoot.modByMonicHom_mk hΦ_mon, AdjoinRoot.mk_leftInverse hΦ_mon]
  rw [hsum_mod, hLag q hqk]
  by_cases hall : ∀ i : Fin k, mask i = true
  · have hq_eq : q = k := by
      dsimp [q]
      rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun i _ => hall i)]
      simp
    have hStau0 : S_tau = 0 := by
      dsimp [S_tau]
      refine Finset.sum_eq_zero fun i _ =>
        (Bool.false_ne_true (i.property.symm.trans (hall i.val))).elim
    rw [ite_eq_left_iff.mpr fun h => (h hall).elim,
      ite_eq_left_iff.mpr fun h => (h hq_eq).elim, hStau0, pow_zero, one_mul]
    have hCM : (C M : ℤ[X]) %ₘ Φ = C M := by
      rw [modByMonic_eq_self_iff hΦ_mon, degree_eq_natDegree hΦ_mon.ne_zero, hΦ_deg]
      exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hd)
    rw [hCM, coeff_C_zero]
  · have hq_lt : q ≠ k := by
      intro heq
      dsimp [q] at heq
      rw [Fintype.card_subtype] at heq
      have hcard_univ : (Finset.univ : Finset (Fin k)).card = k := by simp
      have hsub_eq := Finset.eq_of_subset_of_card_le
        (Finset.filter_subset (fun j : Fin k => mask j = true) Finset.univ)
        (by rw [heq, hcard_univ])
      apply hall
      intro i
      have hi : i ∈ Finset.univ.filter (fun j : Fin k => mask j = true) := by
        rw [hsub_eq]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    rw [ite_eq_right_iff.mpr fun h => (hall h).elim,
      ite_eq_right_iff.mpr fun h => (hq_lt h).elim, mul_zero, zero_modByMonic, coeff_zero]

private lemma graySylvesterProg_cleanlyComputesPowInAlg {k d : ℕ}
    (hd : 0 < d) (hk_lt : k + 1 ≤ (grayCode d).length) (hk1 : 1 ≤ k)
    {Φ₁ Φ₂ : ℤ[X]} (hΦ₁_mon : Φ₁.Monic) (hΦ₁_deg : Φ₁.natDegree = d)
    (hΦ₂_mon : Φ₂.Monic) (hΦ₂_deg : Φ₂.natDegree = d)
    {M₁ M₂ a₁ a₂ : ℤ} (hbez : a₁ * M₁ + a₂ * M₂ = 1)
    {lamPoly1 lamPoly2 : Fin (k + 1) → ℤ[X]}
    (hLag₁ : ∀ q ≤ k,
      (∑ u : Fin (k + 1), lamPoly1 u *
        (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ₁ =
        if q = k then C M₁ else 0)
    (hLag₂ : ∀ q ≤ k,
      (∑ u : Fin (k + 1), lamPoly2 u *
        (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ₂ =
        if q = k then C M₂ else 0)
    (R : Type*) [Ring R] :
    let wFn : Fin (k + 1) → ℕ → ℤ := fun u S =>
      a₁ * ((lamPoly1 u * X ^ S) %ₘ Φ₁).coeff 0 + a₂ * ((lamPoly2 u * X ^ S) %ₘ Φ₂).coeff 0
    CleanlyComputesPowInAlg R (grayWalkProg hk_lt wFn k le_rfl ++ grayResetProg hk1 hk_lt) k := by
  intro wFn x tau
  let P_walk := grayWalkProg hk_lt wFn k le_rfl
  let P_rst := grayResetProg hk1 hk_lt
  obtain ⟨_, _, _, hPw_ev⟩ := grayWalkProg_props hk_lt wFn k le_rfl
  obtain ⟨_, _, _, hPr_ev⟩ := grayResetProg_props hk1 hk_lt
  rcases hPw_ev x tau with ⟨hWork_w, hOut_w⟩
  rcases hPr_ev x (evalProgInAlg x P_walk tau) tau hWork_w with ⟨hOut_r, hWork_r⟩
  simp only [evalProgInAlg_append]
  refine ⟨?_, hWork_r⟩
  rw [hOut_r, hOut_w]
  congr 1
  have hexp : (∑ v : Fin (k + 1), ∑ idx : Fin k → Fin d,
      (wFn v (∑ i : Fin k, (idx i).val)) •
        (List.ofFn fun i : Fin k =>
          tau (idx i).succ +
            ((Bool.toNat (((grayCode d)[v.val]'(by omega)) (idx i)) : ℕ) : ℤ) • x).prod) =
      ∑ mask : Fin k → Bool,
        ∑ tauChoice : { i : Fin k // mask i = false } → Fin d,
          (∑ u : Fin (k + 1), ∑ xChoice : { i : Fin k // mask i = true } → Fin d,
            (∏ i : { i : Fin k // mask i = true },
              ((Bool.toNat (((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
            (xChoice i)) : ℕ) : ℤ)) *
            wFn u ((∑ i : { i : Fin k // mask i = false }, (tauChoice i).val) +
              (∑ i : { i : Fin k // mask i = true }, (xChoice i).val))) •
            (List.ofFn fun i : Fin k =>
              if h : mask i = true then x
              else tau (tauChoice ⟨i, Bool.eq_false_iff.mpr h⟩).succ).prod := by
    simp_rw [noncomm_prod_add, Finset.smul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, idx]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mask _ => ?_
    conv_lhs =>
      rw [← Equiv.sum_comp (splitIdxEquiv mask), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun tauChoice _ => ?_
    rw [Finset.sum_comm, Finset.sum_smul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun xChoice _ => ?_
    set idx := splitIdxEquiv mask (tauChoice, xChoice)
    rw [noncomm_prod_zsmul, smul_smul, mul_comm (wFn _ _),
      prod_fin_true_mask mask, sum_fin_split_mask mask]
    have hS1 : (∑ i : { i : Fin k // mask i = false }, (idx i.val).val) =
        ∑ i : { i : Fin k // mask i = false }, (tauChoice i).val := by
      refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
      simp [idx, hi]
    have hS2 : (∑ i : { i : Fin k // mask i = true }, (idx i.val).val) =
        ∑ i : { i : Fin k // mask i = true }, (xChoice i).val := by
      refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
      simp [idx, hi]
    have hP1 : (∏ i : { i : Fin k // mask i = true },
        ((Bool.toNat (((grayCode d)[u.val]'(by omega)) (idx i.val)) : ℕ) : ℤ)) =
        ∏ i : { i : Fin k // mask i = true },
          ((Bool.toNat (((grayCode d)[u.val]'(by omega)) (xChoice i)) : ℕ) : ℤ) := by
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      simp [idx, hi]
    have hWord : (List.ofFn fun i : Fin k => if mask i then x else tau (idx i).succ) =
        (List.ofFn fun i : Fin k =>
          if h : mask i = true then x
          else tau (tauChoice ⟨i, Bool.eq_false_iff.mpr h⟩).succ) := by
      congr 1; ext i
      by_cases h : mask i = true
      · simp [h]
      · have hf : mask i = false := Bool.eq_false_iff.mpr h
        dsimp only [idx]
        rw [splitIdxEquiv_apply_false mask tauChoice xChoice i hf]
        simp [h]
    rw [hS1, hS2, hP1, hWord]
  rw [hexp]
  have hmask_eval : ∀ (mask : Fin k → Bool)
      (tauChoice : { i : Fin k // mask i = false } → Fin d),
      (∑ u : Fin (k + 1), ∑ xChoice : { i : Fin k // mask i = true } → Fin d,
        (∏ i : { i : Fin k // mask i = true },
          ((Bool.toNat (((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
            (xChoice i)) : ℕ) : ℤ)) *
        wFn u ((∑ i : { i : Fin k // mask i = false }, (tauChoice i).val) +
          (∑ i : { i : Fin k // mask i = true }, (xChoice i).val))) =
      if ∀ i : Fin k, mask i = true then 1 else 0 := by
    intro mask tauChoice
    have hlin : (∑ u : Fin (k + 1), ∑ xChoice : { i : Fin k // mask i = true } → Fin d,
        (∏ i : { i : Fin k // mask i = true },
          ((Bool.toNat (((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
            (xChoice i)) : ℕ) : ℤ)) *
        wFn u ((∑ i : { i : Fin k // mask i = false }, (tauChoice i).val) +
          (∑ i : { i : Fin k // mask i = true }, (xChoice i).val))) =
        a₁ * (∑ u : Fin (k + 1), ∑ xChoice : { i : Fin k // mask i = true } → Fin d,
          (∏ i, ((Bool.toNat (((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
            (xChoice i)) : ℕ) : ℤ)) *
          ((lamPoly1 u * X ^ ((∑ i, (tauChoice i).val) + (∑ i, (xChoice i).val))) %ₘ Φ₁).coeff 0) +
        a₂ * (∑ u : Fin (k + 1), ∑ xChoice : { i : Fin k // mask i = true } → Fin d,
          (∏ i, ((Bool.toNat (((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
            (xChoice i)) : ℕ) : ℤ)) *
          ((lamPoly2 u * X ^ ((∑ i, (tauChoice i).val) +
            (∑ i, (xChoice i).val))) %ₘ Φ₂).coeff 0) := by
      simp only [wFn, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xChoice _ => by ring
    rw [hlin,
      single_branch_mask_sum hd hk_lt hΦ₁_mon hΦ₁_deg hLag₁ mask tauChoice,
      single_branch_mask_sum hd hk_lt hΦ₂_mon hΦ₂_deg hLag₂ mask tauChoice]
    split_ifs
    · exact hbez
    · ring
  simp_rw [hmask_eval]
  let maskAllTrue : Fin k → Bool := fun _ => true
  rw [Finset.sum_eq_single maskAllTrue]
  · have hall : ∀ i : Fin k, maskAllTrue i = true := fun _ => rfl
    let emptyChoice : { i : Fin k // maskAllTrue i = false } → Fin d :=
      fun ⟨_, hi⟩ => nomatch hi
    have huniq : (Finset.univ : Finset ({ i : Fin k // maskAllTrue i = false } → Fin d)) =
        {emptyChoice} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext ⟨_, hi⟩; nomatch hi
    rw [huniq, Finset.sum_singleton,
      ite_eq_left_iff.mpr fun h => (h hall).elim, one_smul]
    have hconst : (fun i : Fin k =>
        if h : maskAllTrue i = true then x
        else tau (emptyChoice ⟨i, Bool.eq_false_iff.mpr h⟩).succ) = fun _ => x := by
      ext i; rfl
    rw [hconst, list_prod_ofFn_const]
  · intro mask _ hne
    have hnot_all : ¬ (∀ i : Fin k, mask i = true) := fun h => hne (funext h)
    simp [hnot_all]
  · intro hnot; exact (hnot (Finset.mem_univ maskAllTrue)).elim

/-- **`Theorem 34.5` (Universal `(k + 1)`-Call Clean Powering Over `ℤ`):**
    For every integer `k ≥ 2`, there exists an explicit passive-output, unit-call clean register
    program `P : RegProg ℤ (Nat.clog 2 (k + 1))` using `⌈log_2(k + 1)⌉ + 1` total registers and
    **exactly `k + 1` unit oracle calls** (`λ_r ∈ {+1, -1}`) that computes `x^k` cleanly in
    `FreeAlg ℤ (Nat.clog 2 (k + 1))` and in **every** associative ring `R` with `1`. -/
theorem thm_34_5_universal_z_program {k : ℕ} (hk : 2 ≤ k) :
    ∃ P : RegProg ℤ (Nat.clog 2 (k + 1)),
      P.IsPassive ∧ P.IsUnitCall ∧ P.numCalls = k + 1 ∧
      CleanlyComputesPowFree P k ∧
      ∀ (R : Type*) [Ring R] [Algebra ℤ R], CleanlyComputesPowInAlg R P k := by
  set d := Nat.clog 2 (k + 1)
  obtain ⟨hd, hk_lt, Φ₁, Φ₂, M₁, M₂, a₁, a₂, lamPoly1, lamPoly2,
    hΦ₁_mon, hΦ₁_deg, hΦ₂_mon, hΦ₂_deg, hbez, hLag₁, hLag₂⟩ :=
    exists_two_modulus_sylvester_crt hk
  let wFn : Fin (k + 1) → ℕ → ℤ := fun u S =>
    a₁ * ((lamPoly1 u * X ^ S) %ₘ Φ₁).coeff 0 + a₂ * ((lamPoly2 u * X ^ S) %ₘ Φ₂).coeff 0
  let P_walk := grayWalkProg hk_lt wFn k le_rfl
  let P_rst := grayResetProg (by omega : 1 ≤ k) hk_lt
  let P := P_walk ++ P_rst
  obtain ⟨hPw_P, hPw_U, hPw_C, -⟩ := grayWalkProg_props.{0} hk_lt wFn k le_rfl
  obtain ⟨hPr_P, hPr_U, hPr_C, -⟩ := grayResetProg_props.{0} (by omega : 1 ≤ k) hk_lt
  refine ⟨P, isPassive_append hPw_P hPr_P, isUnitCall_append hPw_U hPr_U, ?_, ?_, ?_⟩
  · dsimp only [P]
    rw [numCalls_append, hPw_C, hPr_C]
  · have hFree := graySylvesterProg_cleanlyComputesPowInAlg hd hk_lt (by omega)
      hΦ₁_mon hΦ₁_deg hΦ₂_mon hΦ₂_deg hbez hLag₁ hLag₂ (FreeAlg ℤ d)
    exact cleanlyComputesPowInAlg_int_inst inferInstance hFree (genX ℤ d) (initRegsFree ℤ d)
  · intro R _ inst
    exact cleanlyComputesPowInAlg_int_inst inst
      (graySylvesterProg_cleanlyComputesPowInAlg hd hk_lt (by omega)
        hΦ₁_mon hΦ₁_deg hΦ₂_mon hΦ₂_deg hbez hLag₁ hLag₂ R)

end UniversalZProgram

/-! ### 3. `BCKLS14` `4`-Call Commutative `ℤ`-Program & Complete `Theorem 1.1` -/

section CommutativeComparisonAndMainTheorem

private lemma fin_k2_one_ne_add_two (k m : ℕ) (hm : m + 2 < k + 2) :
    (1 : Fin (k + 2)) ≠ ⟨m + 2, hm⟩ := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_one] at hv
  dsimp only at hv
  omega

private lemma fin_k2_zero_ne_add_two (k m : ℕ) (hm : m + 2 < k + 2) :
    (0 : Fin (k + 2)) ≠ ⟨m + 2, hm⟩ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [Fin.val_zero] at hv
  omega

/-- `BCKLS14` (`STOC 2014, §3`; Mertz 2023, Solution 5) `4`-unit-call commutative `ℤ`-program on
    `m = k + 1` work registers `(R_0, R_1 = τ_v, R_2 = τ'_1, …, R_{k+1} = τ'_k)`:
    Call 1 (`R_1 -= X`), cache `R_{j+1} += R_1^j` (`1 ≤ j ≤ k`), Call 2 (`R_1 += X`),
    accumulate `R_0 += R_1^k + ∑_{j=1}^k (-1)^j C(k,j) R_1^{k-j} R_{j+1}`,
    Call 3 (`R_1 -= X`), uncache `R_{j+1} -= R_1^j`, Call 4 (`R_1 += X`),
    cancel pure-`τ` remainder `R_0 -= ∑_{j=1}^k (-1)^j C(k,j) R_1^{k-j} R_{j+1}`. -/
private def bckls14CacheProg (k : ℕ) (sgn : ℤ) : (n : ℕ) → (hn : n ≤ k) → RegProg ℤ (k + 1)
  | 0, _ => []
  | j + 1, hn =>
      let dst : Fin (k + 2) := ⟨j + 2, by omega⟩
      let src_other : OtherReg (k + 1) dst := ⟨1, fin_k2_one_ne_add_two k j (by omega)⟩
      let w := FreeMonoid.ofList (List.replicate (j + 1) src_other)
      bckls14CacheProg k sgn j (Nat.le_of_succ_le hn) ++
        [RegInstr.shear dst (MonoidAlgebra.single w sgn)]

private lemma bckls14CacheProg_props (k : ℕ) (sgn : ℤ) :
    ∀ (n : ℕ) (hn : n ≤ k),
      let P := bckls14CacheProg k sgn n hn
      P.IsPassive ∧ P.IsUnitCall ∧ P.numCalls = 0 ∧
      ∀ {R : Type*} [Ring R] (x : R) (regs : Fin (k + 2) → R),
        evalProgInAlg x P regs 0 = regs 0 ∧
        evalProgInAlg x P regs 1 = regs 1 ∧
        (∀ j : Fin k, evalProgInAlg x P regs ⟨j.val + 2, by omega⟩ =
          if j.val < n then regs ⟨j.val + 2, by omega⟩ + sgn • (regs 1) ^ (j.val + 1)
          else regs ⟨j.val + 2, by omega⟩)
  | 0, _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
  | n + 1, hn => by
    obtain ⟨hP, hU, hC, hEv⟩ := bckls14CacheProg_props k sgn n (Nat.le_of_succ_le hn)
    let dst : Fin (k + 2) := ⟨n + 2, by omega⟩
    let src_other : OtherReg (k + 1) dst := ⟨1, fin_k2_one_ne_add_two k n (by omega)⟩
    let w := FreeMonoid.ofList (List.replicate (n + 1) src_other)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine isPassive_append hP ?_
      classical
      intro I hI; rcases List.mem_singleton.mp hI with rfl
      intro u hu v hv
      have hu_eq : u = w := by
        by_contra hne
        rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
          Finsupp.single_eq_of_ne hne] at hu
        exact hu rfl
      subst hu_eq
      rw [FreeMonoid.toList_ofList] at hv
      have hv_eq := List.eq_of_mem_replicate hv
      subst hv_eq
      exact (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1).symm
    · refine isUnitCall_append hU ?_
      intro I hI; rcases List.mem_singleton.mp hI with rfl; trivial
    · simp [bckls14CacheProg, RegInstr.isCall, hC]
    · intro R _ x regs
      rcases hEv x regs with ⟨h0, h1, hcache⟩
      simp only [bckls14CacheProg, evalProgInAlg_append, evalProgInAlg_cons, evalProgInAlg_nil,
        evalInstrInAlg]
      set st := evalProgInAlg x (bckls14CacheProg k sgn n (Nat.le_of_succ_le hn)) regs
      have hev_shear :
          evalShearInAlg (MonoidAlgebra.single w sgn) st = sgn • (regs 1) ^ (n + 1) := by
        unfold evalShearInAlg
        rw [MonoidAlgebra.lift_single, zsmul_eq_mul, zsmul_eq_mul]
        congr 1
        have hpow : ∀ m : ℕ, FreeMonoid.lift (fun u : OtherReg (k + 1) dst => st u.val)
            (FreeMonoid.ofList (List.replicate m src_other)) = (st 1) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.replicate_succ, FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of,
              ihm, pow_succ']
        rw [hpow (n + 1), h1]
      rw [hev_shear]
      refine ⟨?_, ?_, fun j => ?_⟩
      · rw [Function.update_of_ne (fin_k2_zero_ne_add_two k n (by omega)), h0]
      · rw [Function.update_of_ne (fin_k2_one_ne_add_two k n (by omega)), h1]
      · by_cases hjn : j.val = n
        · have hfin : (⟨j.val + 2, by omega⟩ : Fin (k + 2)) = dst := by ext; simp [dst, hjn]
          have hst_dst : st dst = regs ⟨j.val + 2, by omega⟩ := by
            rw [← hfin, hcache j,
              ite_eq_right_iff.mpr fun h => (by omega : ¬ j.val < n) h |>.elim]
          rw [hfin, Function.update_self, hst_dst,
            ite_eq_left_iff.mpr fun h => (h (by omega : j.val < n + 1)).elim]
          rw [hfin, ← hjn]
        · have hne : (⟨j.val + 2, by omega⟩ : Fin (k + 2)) ≠ dst := by
            intro h; exact hjn (by have := Fin.mk.inj h; omega)
          rw [Function.update_of_ne hne, hcache j]
          have hiff : (j.val < n) ↔ (j.val < n + 1) := by omega
          simp [hiff]

/-- Output accumulation/cancellation shear polynomial for the `BCKLS14` `4`-call program. -/
private def bckls14OutPoly (k : ℕ) (includeZeroTerm : Bool) (sgn : ℤ) : ShearPoly ℤ (k + 1) 0 :=
  let r1 : OtherReg (k + 1) 0 := ⟨1, (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1).symm⟩
  let baseTerm : ShearPoly ℤ (k + 1) 0 :=
    if includeZeroTerm then
      MonoidAlgebra.single (FreeMonoid.ofList (List.replicate k r1)) sgn
    else 0
  let sumTerms : ShearPoly ℤ (k + 1) 0 :=
    ∑ j : Fin k,
      let rCache : OtherReg (k + 1) 0 :=
        ⟨⟨j.val + 2, by omega⟩, (fin_k2_zero_ne_add_two k j.val (by omega)).symm⟩
      let w := FreeMonoid.ofList (List.replicate (k - (j.val + 1)) r1 ++ [rCache])
      let coeff_j : ℤ := sgn * (-1) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)
      MonoidAlgebra.single w coeff_j
  baseTerm + sumTerms

/-- Output shear instruction `R_0 ← R_0 + bckls14OutPoly k includeZeroTerm sgn`. -/
private def bckls14OutShear (k : ℕ) (includeZeroTerm : Bool) (sgn : ℤ) : RegInstr ℤ (k + 1) :=
  RegInstr.shear 0 (bckls14OutPoly k includeZeroTerm sgn)

private lemma bckls14Prog_cleanlyComputesPowInAlg (k : ℕ) (R : Type*) [CommRing R] :
    let P_c1 := bckls14CacheProg k 1 k le_rfl
    let P_c2 := bckls14CacheProg k (-1) k le_rfl
    let P_comm : RegProg ℤ (k + 1) :=
      [RegInstr.call 1 (-1)] ++ P_c1 ++
      [RegInstr.call 1 1, bckls14OutShear k true 1, RegInstr.call 1 (-1)] ++ P_c2 ++
      [RegInstr.call 1 1, bckls14OutShear k false (-1)]
    CleanlyComputesPowInAlg R P_comm k := by
  intro P_c1 P_c2 P_comm x tau
  obtain ⟨-, -, -, hEv1⟩ := bckls14CacheProg_props k 1 k le_rfl
  obtain ⟨-, -, -, hEv2⟩ := bckls14CacheProg_props k (-1) k le_rfl
  have heval_out : ∀ (b : Bool) (s : ℤ) (regs : Fin (k + 2) → R),
      evalShearInAlg (bckls14OutPoly k b s) regs =
        (if b then s • (regs 1) ^ k else 0) +
        ∑ j : Fin k, (s * (-1) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) •
          ((regs 1) ^ (k - (j.val + 1)) * regs ⟨j.val + 2, by omega⟩) := by
    intro b s regs
    have hpow_lift : ∀ m : ℕ, FreeMonoid.lift (fun u : OtherReg (k + 1) 0 => regs u.val)
        (FreeMonoid.ofList (List.replicate m
          ⟨1, (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1).symm⟩)) = (regs 1) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.replicate_succ, FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of,
          ihm, pow_succ']
    unfold bckls14OutPoly evalShearInAlg
    rw [map_add, map_sum]
    congr 1
    · cases b
      · simp
      · simp only [↓reduceIte, MonoidAlgebra.lift_single, hpow_lift, zsmul_eq_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [MonoidAlgebra.lift_single, FreeMonoid.ofList_append, map_mul, hpow_lift,
        FreeMonoid.ofList_singleton, FreeMonoid.lift_eval_of, zsmul_eq_mul]
  set st1 := evalInstrInAlg x (RegInstr.call 1 (-1 : ℤ)) tau
  have hst1_0 : st1 0 = tau 0 := by
    dsimp only [st1, evalInstrInAlg]
    rw [Function.update_of_ne (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1)]
  have hst1_1 : st1 1 = tau 1 - x := by
    dsimp only [st1, evalInstrInAlg]
    rw [Function.update_self, neg_one_smul, sub_eq_add_neg]
  have hst1_c : ∀ j : Fin k, st1 ⟨j.val + 2, by omega⟩ = tau ⟨j.val + 2, by omega⟩ := fun j => by
    dsimp only [st1, evalInstrInAlg]
    rw [Function.update_of_ne (fin_k2_one_ne_add_two k j.val (by omega)).symm]
  set st2 := evalProgInAlg x P_c1 st1
  rcases hEv1 x st1 with ⟨hst2_0_raw, hst2_1_raw, hst2_c_raw⟩
  have hst2_0 : st2 0 = st1 0 := hst2_0_raw
  have hst2_1 : st2 1 = st1 1 := hst2_1_raw
  have hst2_c : ∀ j : Fin k, st2 ⟨j.val + 2, by omega⟩ =
      if j.val < k then st1 ⟨j.val + 2, by omega⟩ + (1 : ℤ) • (st1 1) ^ (j.val + 1)
      else st1 ⟨j.val + 2, by omega⟩ := hst2_c_raw
  set st3 := evalInstrInAlg x (RegInstr.call 1 (1 : ℤ)) st2
  have hst3_0 : st3 0 = tau 0 := by
    dsimp only [st3, evalInstrInAlg]
    rw [Function.update_of_ne (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1), hst2_0, hst1_0]
  have hst3_1 : st3 1 = tau 1 := by
    dsimp only [st3, evalInstrInAlg]
    rw [Function.update_self, hst2_1, hst1_1, one_smul, sub_add_cancel]
  have hst3_c : ∀ j : Fin k, st3 ⟨j.val + 2, by omega⟩ =
      tau ⟨j.val + 2, by omega⟩ + (tau 1 - x) ^ (j.val + 1) := fun j => by
    dsimp only [st3, evalInstrInAlg]
    rw [Function.update_of_ne (fin_k2_one_ne_add_two k j.val (by omega)).symm,
      hst2_c j, ite_eq_left_iff.mpr fun h => (h j.isLt).elim, hst1_c j, hst1_1, one_smul]
  set st4 := evalInstrInAlg x (bckls14OutShear k true 1) st3
  have hst4_0 : st4 0 = tau 0 + ((tau 1) ^ k +
      ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) •
        ((tau 1) ^ (k - (j.val + 1)) *
          (tau ⟨j.val + 2, by omega⟩ + (tau 1 - x) ^ (j.val + 1)))) := by
    have hev := heval_out true 1 st3
    dsimp only [st4, bckls14OutShear, evalInstrInAlg]
    rw [Function.update_self, hst3_0, hev]
    simp only [↓reduceIte, hst3_1, hst3_c, one_mul, one_smul]
  have hst4_rest : ∀ i : Fin (k + 1), st4 i.succ = st3 i.succ := fun i => by
    dsimp only [st4, bckls14OutShear, evalInstrInAlg]
    rw [Function.update_of_ne (Fin.succ_ne_zero i)]
  set st5 := evalInstrInAlg x (RegInstr.call 1 (-1 : ℤ)) st4
  have hst5_0 : st5 0 = st4 0 := by
    dsimp only [st5, evalInstrInAlg]
    rw [Function.update_of_ne (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1)]
  have hst5_1 : st5 1 = tau 1 - x := by
    have h41 : st4 1 = tau 1 := by
      have hs0 : (1 : Fin (k + 2)) = (0 : Fin (k + 1)).succ := by
        ext; rw [Fin.val_one]; rfl
      rw [hs0, hst4_rest 0, ← hs0, hst3_1]
    dsimp only [st5, evalInstrInAlg]
    rw [Function.update_self, h41, neg_one_smul, sub_eq_add_neg]
  have hst5_c : ∀ j : Fin k, st5 ⟨j.val + 2, by omega⟩ =
      tau ⟨j.val + 2, by omega⟩ + (tau 1 - x) ^ (j.val + 1) := fun j => by
    have hne : (⟨j.val + 2, by omega⟩ : Fin (k + 2)) ≠ 1 :=
      (fin_k2_one_ne_add_two k j.val (by omega)).symm
    have hsucc : (⟨j.val + 2, by omega⟩ : Fin (k + 2)) =
        (⟨j.val + 1, by omega⟩ : Fin (k + 1)).succ := rfl
    dsimp only [st5, evalInstrInAlg]
    rw [Function.update_of_ne hne, hsucc, hst4_rest, ← hsucc, hst3_c j]
  set st6 := evalProgInAlg x P_c2 st5
  rcases hEv2 x st5 with ⟨hst6_0_raw, hst6_1_raw, hst6_c_raw⟩
  have hst6_0 : st6 0 = st5 0 := hst6_0_raw
  have hst6_1 : st6 1 = st5 1 := hst6_1_raw
  have hst6_c : ∀ j : Fin k, st6 ⟨j.val + 2, by omega⟩ =
      if j.val < k then st5 ⟨j.val + 2, by omega⟩ + (-1 : ℤ) • (st5 1) ^ (j.val + 1)
      else st5 ⟨j.val + 2, by omega⟩ := hst6_c_raw
  set st7 := evalInstrInAlg x (RegInstr.call 1 (1 : ℤ)) st6
  have hst7_0 : st7 0 = st4 0 := by
    dsimp only [st7, evalInstrInAlg]
    rw [Function.update_of_ne (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1), hst6_0, hst5_0]
  have hst7_1 : st7 1 = tau 1 := by
    dsimp only [st7, evalInstrInAlg]
    rw [Function.update_self, hst6_1, hst5_1, one_smul, sub_add_cancel]
  have hst7_c : ∀ j : Fin k, st7 ⟨j.val + 2, by omega⟩ = tau ⟨j.val + 2, by omega⟩ := fun j => by
    dsimp only [st7, evalInstrInAlg]
    rw [Function.update_of_ne (fin_k2_one_ne_add_two k j.val (by omega)).symm,
      hst6_c j, ite_eq_left_iff.mpr fun h => (h j.isLt).elim,
      hst5_c j, hst5_1, neg_one_smul, add_neg_cancel_right]
  set st8 := evalInstrInAlg x (bckls14OutShear k false (-1)) st7
  have htotal : evalProgInAlg x P_comm tau = st8 := by
    simp [P_comm, evalProgInAlg_append, st1, st2, st3, st4, st5, st6, st7, st8]
  rw [htotal]
  refine ⟨?_, fun i => ?_⟩
  · have hev8 := heval_out false (-1) st7
    dsimp only [st8, bckls14OutShear, evalInstrInAlg]
    rw [Function.update_self, hst7_0, hst4_0, hev8]
    simp_rw [hst7_1, hst7_c]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    have hbinom : (tau 1) ^ k +
        ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) •
          ((tau 1) ^ (k - (j.val + 1)) * (tau 1 - x) ^ (j.val + 1)) = x ^ k := by
      have hsub : x = (-(tau 1 - x)) + tau 1 := by ring
      conv_rhs => rw [hsub, add_pow]
      rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right,
        Nat.cast_one, mul_one, add_comm]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_pow (tau 1 - x), zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast]
      ring
    have hcancel : (tau 0 + ((tau 1) ^ k +
        ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) •
          ((tau 1) ^ (k - (j.val + 1)) *
            (tau ⟨j.val + 2, by omega⟩ + (tau 1 - x) ^ (j.val + 1))))) +
        ∑ j : Fin k, ((-1 : ℤ) * (-1) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) •
          ((tau 1) ^ (k - (j.val + 1)) * tau ⟨j.val + 2, by omega⟩) =
        tau 0 + ((tau 1) ^ k +
          ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) •
            ((tau 1) ^ (k - (j.val + 1)) * (tau 1 - x) ^ (j.val + 1))) := by
      simp_rw [mul_add, smul_add, Finset.sum_add_distrib]
      have hsum_neg : (∑ j : Fin k,
          ((-1 : ℤ) * (-1) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) •
          ((tau 1) ^ (k - (j.val + 1)) * tau ⟨j.val + 2, by omega⟩)) =
          -(∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) •
            ((tau 1) ^ (k - (j.val + 1)) * tau ⟨j.val + 2, by omega⟩)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hneg : (-1 : ℤ) * (-1) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ) =
            -((-1 : ℤ) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) := by ring
        rw [hneg, neg_smul]
      rw [hsum_neg]
      abel
    rw [hcancel, hbinom]
  · have hst8_succ : st8 i.succ = st7 i.succ := by
      dsimp only [st8, bckls14OutShear, evalInstrInAlg]
      rw [Function.update_of_ne (Fin.succ_ne_zero i)]
    rw [hst8_succ]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · have hs0 : ((0 : Fin (k + 1)).succ : Fin (k + 2)) = 1 := by
        ext; rw [Fin.val_one]; rfl
      rw [hs0]; exact hst7_1
    · exact hst7_c j

/-- **`BCKLS14` (`STOC 2014, §3` / Mertz 2023, Solution 5 — `4`-Call Commutative `ℤ`-Program):**
    For every `k : ℕ`, there exists an explicit passive-output, `4`-unit-call register program
    `P_comm : RegProg ℤ (k + 1)` computing `x^k` cleanly in **every** commutative ring `R`. -/
theorem bckls14_commutative_four_call_z_program (k : ℕ) :
    ∃ P_comm : RegProg ℤ (k + 1),
      P_comm.IsPassive ∧ P_comm.IsUnitCall ∧ P_comm.numCalls = 4 ∧
      ∀ (R : Type*) [CommRing R] [Algebra ℤ R], CleanlyComputesPowInAlg R P_comm k := by
  let P_c1 := bckls14CacheProg k 1 k le_rfl
  let P_c2 := bckls14CacheProg k (-1) k le_rfl
  let P_comm : RegProg ℤ (k + 1) :=
    [RegInstr.call 1 (-1)] ++ P_c1 ++
    [RegInstr.call 1 1, bckls14OutShear k true 1, RegInstr.call 1 (-1)] ++ P_c2 ++
    [RegInstr.call 1 1, bckls14OutShear k false (-1)]
  obtain ⟨hP1, hU1, hC1, -⟩ := bckls14CacheProg_props.{0} k 1 k le_rfl
  obtain ⟨hP2, hU2, hC2, -⟩ := bckls14CacheProg_props.{0} k (-1) k le_rfl
  have hout_passive : ∀ (b : Bool) (s : ℤ),
      RegProg.IsPassive ([bckls14OutShear k b s] : RegProg ℤ (k + 1)) := by
    classical
    intro b s I hI
    rcases List.mem_singleton.mp hI with rfl
    intro w hw u hu
    by_contra hu0
    have hcw : (bckls14OutPoly k b s).coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
    apply hcw
    dsimp +zeta only [bckls14OutPoly]
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, monoidAlg_coeff_finset_sum]
    have h1 : (if b then MonoidAlgebra.single
        (FreeMonoid.ofList
          (List.replicate k
            (⟨1, (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1).symm⟩ : OtherReg (k + 1) 0))) s
        else 0).coeff w = 0 := by
      cases b
      · simp
      · simp only [↓reduceIte, MonoidAlgebra.coeff_single]
        refine Finsupp.single_eq_of_ne fun heq => ?_
        subst heq
        rw [FreeMonoid.toList_ofList] at hu
        have := List.eq_of_mem_replicate hu
        subst this
        exact (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1).symm hu0
    have h2 : (∑ j : Fin k, (MonoidAlgebra.single
        (FreeMonoid.ofList (List.replicate (k - (j.val + 1))
          (⟨1, (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1).symm⟩ : OtherReg (k + 1) 0) ++
          [⟨⟨j.val + 2, by omega⟩, (fin_k2_zero_ne_add_two k j.val (by omega)).symm⟩]))
        (s * (-1) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ))).coeff w) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MonoidAlgebra.coeff_single]
      refine Finsupp.single_eq_of_ne fun heq => ?_
      rw [heq, FreeMonoid.toList_ofList, List.mem_append, List.mem_singleton] at hu
      rcases hu with hrep | hu_eq
      · have h1u := List.eq_of_mem_replicate hrep
        rw [h1u] at hu0
        exact (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1).symm hu0
      · have hval : u.val.val = j.val + 2 := by rw [hu_eq]
        have h0 : u.val.val = 0 := congrArg Fin.val hu0
        omega
    rw [h1, h2, add_zero]
  refine ⟨P_comm, ?_, ?_, ?_, fun R _ inst =>
    cleanlyComputesPowInAlg_int_inst inst (bckls14Prog_cleanlyComputesPowInAlg k R)⟩
  · refine isPassive_append
      (isPassive_append (isPassive_append (isPassive_append ?_ hP1) ?_) hP2) ?_
    · intro I hI; rcases List.mem_singleton.mp hI with rfl; trivial
    · intro I hI
      rcases List.mem_cons.mp hI with rfl | h1
      · trivial
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hout_passive true 1 _ (List.mem_singleton.mpr rfl)
        · rcases List.mem_singleton.mp h2 with rfl; trivial
    · intro I hI
      rcases List.mem_cons.mp hI with rfl | h1
      · trivial
      · exact hout_passive false (-1) _ h1
  · refine isUnitCall_append
      (isUnitCall_append (isUnitCall_append (isUnitCall_append ?_ hU1) ?_) hU2) ?_
    · intro I hI; rcases List.mem_singleton.mp hI with rfl; exact Or.inr rfl
    · intro I hI
      rcases List.mem_cons.mp hI with rfl | h1
      · exact Or.inl rfl
      · rcases List.mem_cons.mp h1 with rfl | h2
        · trivial
        · rcases List.mem_singleton.mp h2 with rfl; exact Or.inr rfl
    · intro I hI
      rcases List.mem_cons.mp hI with rfl | h1
      · exact Or.inl rfl
      · rcases List.mem_singleton.mp h1 with rfl; trivial
  · dsimp only [P_comm, P_c1, P_c2]
    simp [bckls14OutShear, RegInstr.isCall, hC1, hC2]

/-- **`Theorem 1.1` (Main Theorem: Exact Non-Commutative Clean Powering Call Complexity):**
    Complete machine-checked resolution of Mertz (*Bull. EATCS* 141, 2023, Open Problem 15) in the
    algebraic non-commutative register-program model (`RegProg`):
    1. Base case `k = 1`: `0` calls impossible over every nontrivial `CommRing K`; `1` unit call
       suffices over `ℤ` (and every associative ring `R`).
    2. All-ring, unbounded-space lower bound (`k ≥ 2`): over **every** nontrivial commutative ring
       `K` (in particular every field of characteristic `p ≥ 0`) and every `m ≥ 0`, no `C`-call
       clean register program (`C ≤ k`, active or passive, any finite polynomial degree) computes
       `X^k` (not even on upper-triangular matrices in `Matrix (Fin (k + 1)) (Fin (k + 1)) K`).
       This rules out straight-line algebraic non-commutative register programs (`RegProg`), not
       entrywise commutative decompositions of matrices over a field.
    3. Universal division-free `(k + 1)`-call upper bound (`k ≥ 2`) & commutative separation:
       an explicit passive-output, `(k + 1)`-unit-call `ℤ`-program on `⌈log_2(k + 1)⌉ + 1` registers
       (in the arbitrary-degree `X`-free polynomial-shear model, without formalizing Ben-Or–Cleve
       degree-2 compilation or coefficient bit-length bounds) computes `x^k` cleanly over **every**
       associative ring `R` with `1` (and over `FreeAlg K _`), whereas `4` unit calls over `ℤ`
       suffice over every commutative ring `R` for all `k : ℕ`. -/
theorem thm_1_1_exact_noncomm_powering_complexity :
    ((∀ (K : Type*) [CommRing K] [Nontrivial K] (m : ℕ) (P : RegProg K m),
        P.numCalls = 0 → ¬ CleanlyComputesPowFree P 1) ∧
      ∃ P₁ : RegProg ℤ 0, P₁.IsPassive ∧ P₁.IsUnitCall ∧ P₁.numCalls = 1 ∧
        CleanlyComputesPowFree P₁ 1 ∧
        ∀ (R : Type*) [Ring R] [Algebra ℤ R], CleanlyComputesPowInAlg R P₁ 1) ∧
    (∀ (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ}, 2 ≤ k →
      (∀ (m : ℕ) (P : RegProg K m), P.numCalls ≤ k →
        ¬ CleanlyComputesPowFree P k ∧ ¬ CleanlyComputesPowUpperTri P (k + 1) k) ∧
      (∃ P_K : RegProg K (Nat.clog 2 (k + 1)),
        P_K.IsPassive ∧ P_K.IsUnitCall ∧ P_K.numCalls = k + 1 ∧
        CleanlyComputesPowFree P_K k)) ∧
    (∀ {k : ℕ}, 2 ≤ k →
      ∃ P_Z : RegProg ℤ (Nat.clog 2 (k + 1)),
        P_Z.IsPassive ∧ P_Z.IsUnitCall ∧ P_Z.numCalls = k + 1 ∧
        CleanlyComputesPowFree P_Z k ∧
        ∀ (R : Type*) [Ring R] [Algebra ℤ R], CleanlyComputesPowInAlg R P_Z k) ∧
    (∀ k : ℕ,
      ∃ P_comm : RegProg ℤ (k + 1),
        P_comm.IsPassive ∧ P_comm.IsUnitCall ∧ P_comm.numCalls = 4 ∧
        ∀ (R : Type*) [CommRing R] [Algebra ℤ R], CleanlyComputesPowInAlg R P_comm k) := by
  refine ⟨⟨fun K _ _ m P h0 => thm_1_1_1_base_case_k1.{_, 0}.1 K m P h0,
    thm_1_1_1_base_case_k1.{0, _}.2⟩,
    ?_, fun hk => thm_34_5_universal_z_program hk,
    fun k => bckls14_commutative_four_call_z_program k⟩
  intro K _ _ k hk
  refine ⟨fun m P hCk => ⟨thm_34_3_allC_lower_bound hk hCk,
    cor_34_4_upper_tri_matrix_obstruction hk hCk⟩, ?_⟩
  obtain ⟨P_Z, hP, hU, hC, -, hAllR⟩ := thm_34_5_universal_z_program hk
  refine ⟨mapProgInt K P_Z, mapProgInt_isPassive K hP, mapProgInt_isUnitCall K hU,
    (mapProgInt_numCalls K P_Z).trans hC, ?_⟩
  have hFreeK := hAllR (FreeAlg K (Nat.clog 2 (k + 1))) (genX K _) (initRegsFree K _)
  unfold CleanlyComputesPowFree evalProgFree
  rwa [evalProgInAlg_mapProgInt]

end CommutativeComparisonAndMainTheorem
end Cslib.Catalytic.NoncommPowering

end
