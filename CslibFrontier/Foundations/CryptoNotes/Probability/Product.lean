/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
public import Mathlib.Basic.Finite.Sum
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Independent samples

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



namespace Law

variable {α β γ δ ι κ : Type*}

/-! ## Pairs -/

theorem ex_prod (μ : Law α) (ν : Law β) (φ : α × β → ℝ) :
    (μ.prod ν).ex φ = μ.ex fun a => ν.ex fun b => φ (a, b) := rfl
theorem ex_prod' (μ : Law α) (ν : Law β) (φ : α × β → ℝ) :
    (μ.prod ν).ex φ = ν.ex fun b => μ.ex fun a => φ (a, b) := μ.ex_comm ν fun a b => φ (a, b)
theorem pr_prod (μ : Law α) (ν : Law β) (E : α × β → Prop) :
    (μ.prod ν).pr E = μ.ex fun a => ν.pr fun b => E (a, b) := rfl
theorem pr_prod' (μ : Law α) (ν : Law β) (E : α × β → Prop) :
    (μ.prod ν).pr E = ν.ex fun b => μ.pr fun a => E (a, b) := μ.ex_prod' ν _
theorem ex_prod_mul (μ : Law α) (ν : Law β) (f : α → ℝ) (g : β → ℝ) :
    ((μ.prod ν).ex fun w => f w.1 * g w.2) = μ.ex f * ν.ex g := by
  simp only [ex_prod, ex_const_mul, ex_mul_const]
theorem pr_prod_and (μ : Law α) (ν : Law β) (E : α → Prop) (F : β → Prop) :
    ((μ.prod ν).pr fun w => E w.1 ∧ F w.2) = μ.pr E * ν.pr F := by
  simp only [pr, ← ex_prod_mul]
  exact ex_congr _ fun w => by by_cases h : E w.1 <;> by_cases h' : F w.2 <;> simp [h, h']
theorem mass_prod (μ : Law α) (ν : Law β) (w : α × β) : (μ.prod ν).mass w = μ.mass w.1
    * ν.mass w.2 :=
  (pr_congr _ fun _ => Prod.ext_iff).trans (μ.pr_prod_and ν (· = w.1) (· = w.2))
@[simp] theorem mem_support_prod {μ : Law α} {ν : Law β} {w : α × β} :
    w ∈ (μ.prod ν).support ↔ w.1 ∈ μ.support ∧ w.2 ∈ ν.support := by
  simp only [mem_support, mass_prod, mul_ne_zero_iff]
@[simp] theorem prod_map_fst (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.fst = μ :=
  ext' fun φ => by simp only [ex_map, ex_prod, ex_const]
@[simp] theorem prod_map_snd (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.snd = ν :=
  ext' fun φ => by simp only [ex_map, ex_prod, ex_const]
theorem prod_map_swap (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.swap = ν.prod μ := ext' fun _ =>
    μ.ex_prod' ν _
theorem map_prod_map (μ : Law α) (ν : Law β) (f : α → γ) (g : β → δ) :
    (μ.map f).prod (ν.map g) = (μ.prod ν).map fun w => (f w.1, g w.2) := rfl
theorem prod_bind (μ : Law α) (ν : Law β) (f : α × β → Law γ) :
    (μ.prod ν).bind f = μ.bind fun a => ν.bind fun b => f (a, b) := rfl
theorem bind_prod_left (ρ : Law γ) (μ : γ → Law α) (ν : Law β) :
    (ρ.bind fun ξ => (μ ξ).prod ν) = (ρ.bind μ).prod ν := rfl
theorem bind_prod_right (ρ : Law γ) (μ : Law α) (ν : γ → Law β) :
    (ρ.bind fun ξ => μ.prod (ν ξ)) = μ.prod (ρ.bind ν) := ρ.bind_comm μ _

/-! ## Families -/

variable {A B : ι → Type*}

theorem mass_pi [Fintype ι] (μ : ∀ i, Law (A i)) (x : ∀ i, A i) : (pi μ).mass x = ∏ i,
    (μ i).mass (x i) := by
  classical
  have e : Fintype.ofFinite ι = ‹Fintype ι› := Subsingleton.elim _ _
  rw [pi, mass_ofFinset, e]
  split_ifs with h
  · rfl
  · obtain ⟨i, hi⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 h)
    exact (Finset.prod_eq_zero (f := fun i =>
        (μ i).mass (x i)) (Finset.mem_univ i) (mass_eq_zero hi)).symm
@[simp] theorem mem_support_pi [Finite ι] {μ : ∀ i, Law (A i)} {x : ∀ i, A i} :
    x ∈ (pi μ).support ↔ ∀ i, x i ∈ (μ i).support := by
  have := Fintype.ofFinite ι
  simp only [mem_support, mass_pi, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
/-- For functions of different coordinates, the mean of the product is the product of the means. -/
theorem ex_pi_prod [Fintype ι] (μ : ∀ i, Law (A i)) (φ : ∀ i, A i → ℝ) :
    ((pi μ).ex fun x => ∏ i, φ i (x i)) = ∏ i, (μ i).ex (φ i) := by
  classical
  rw [ex_eq_sum_of_subset _ (s := Fintype.piFinset fun i => (μ i).support)
    fun x hx => Fintype.mem_piFinset.2 (mem_support_pi.1 hx)]
  simp only [ex_eq_sum_support, Finset.prod_univ_sum, mass_pi, Finset.prod_mul_distrib]
theorem ex_pi_prod_finset [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (φ : ∀ i, A i → ℝ) :
    ((pi μ).ex fun x => ∏ i ∈ S, φ i (x i)) = ∏ i ∈ S, (μ i).ex (φ i) := by
  classical
  have := Fintype.ofFinite ι
  have all (f : ι → ℝ) : ∏ i ∈ S, f i = ∏ i, if i ∈ S then f i else 1 := by simp
  simp only [all]
  rw [ex_pi_prod μ fun i a => if i ∈ S then φ i a else 1]
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [h]
theorem pr_pi_forall_mem [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (E : ∀ i, A i → Prop) :
    ((pi μ).pr fun x => ∀ i ∈ S, E i (x i)) = ∏ i ∈ S, (μ i).pr (E i) := by
  classical
  simp only [pr_eq, ← ex_pi_prod_finset, Finset.prod_boole]
theorem pr_pi_forall [Fintype ι] (μ : ∀ i, Law (A i)) (E : ∀ i, A i → Prop) :
    ((pi μ).pr fun x => ∀ i, E i (x i)) = ∏ i, (μ i).pr (E i) := by
  simpa using pr_pi_forall_mem μ Finset.univ E
theorem pr_iid_forall [Fintype ι] (μ : Law α) (E : α → Prop) :
    ((μ.iid ι).pr fun x => ∀ i, E (x i)) = μ.pr E ^ Fintype.card ι := by
  simpa using pr_pi_forall (fun _ : ι => μ) fun _ => E
theorem ex_pi_apply [Finite ι] (μ : ∀ i, Law (A i)) (i : ι) (φ : A i → ℝ) :
    ((pi μ).ex fun x => φ (x i)) = (μ i).ex φ := by
  classical
  simpa using ex_pi_prod_finset μ {i} (Function.update (fun _ _ => 0) i φ)
theorem pr_pi_apply [Finite ι] (μ : ∀ i, Law (A i)) (i : ι) (E : A i → Prop) :
    ((pi μ).pr fun x =>
        E (x i)) = (μ i).pr E := open Classical in ex_pi_apply μ i fun a => if E a then 1 else 0
@[simp] theorem pi_map_apply [Finite ι] (μ : ∀ i, Law (A i)) (i : ι) : ((pi μ).map fun x =>
    x i) = μ i :=
  ext' (ex_pi_apply μ i)
theorem ex_pi_sum [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (φ : ∀ i, A i → ℝ) :
    ((pi μ).ex fun x => ∑ i ∈ S, φ i (x i)) = ∑ i ∈ S, (μ i).ex (φ i) :=
  (ex_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ex_pi_apply μ i (φ i))
/-- Independent two-step experiments may be run one step at a time. -/
theorem pi_bind [Finite ι] (μ : ∀ i, Law (A i)) (f : ∀ i, A i → Law (B i)) :
    (pi fun i => (μ i).bind (f i)) = (pi μ).bind fun x => pi fun i => f i (x i) := by
  have := Fintype.ofFinite ι
  refine ext_mass fun y => ?_
  simp only [mass_pi, mass_bind]
  exact (ex_pi_prod μ fun i a => (f i a).mass (y i)).symm
@[simp] theorem pi_pure [Finite ι] (x : ∀ i, A i) : (pi fun i => Law.pure (x i)) = Law.pure x :=
  ext' fun φ =>
      (ex_congr_support _ fun y hy =>
      congrArg φ (funext (by simpa using hy))).trans (ex_const _ (φ x))
theorem pi_map [Finite ι] (μ : ∀ i, Law (A i)) (f : ∀ i, A i → B i) :
    (pi fun i => (μ i).map (f i)) = (pi μ).map fun x i => f i (x i) := by
  simp only [map, pi_bind, pi_pure]
/-- Distinct coordinates of an independent family are independent. -/
theorem pi_map_comp [Finite ι] [Finite κ] (μ : ∀ i,
    Law (A i)) {e : κ → ι} (he : Function.Injective e) :
    ((pi μ).map fun x k => x (e k)) = pi fun k => μ (e k) := by
  classical
  have := Fintype.ofFinite κ
  refine ext_mass fun y => ?_
  have one (k : κ) (a : A (e k)) : (∀ j, e j = e k → HEq a (y j)) ↔ a = y k := by simp [he.eq_iff]
  have h := pr_pi_forall_mem μ (Finset.univ.map ⟨e, he⟩) fun i a => ∀ j, e j = i → HEq a (y j)
  rw [Finset.prod_map] at h
  rw [mass_pi, mass_map]
  refine ((pr_congr _ fun x =>
      ?_).trans h).trans (Finset.prod_congr rfl fun k _ => pr_congr _ (one k))
  refine ⟨fun hx i hi => ?_, fun hx => funext fun k => (one k _).1 (hx (e k) (by simp))⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
  exact (one k _).2 (congrFun hx k)
/-- A family of independent pairs is a pair of independent families. -/
theorem pi_prod [Finite ι] (μ : ∀ i, Law (A i)) (ν : ∀ i, Law (B i)) :
    (pi fun i => (μ i).prod (ν i)) = ((pi μ).prod (pi ν)).map fun w i => (w.1 i, w.2 i) := by
  simp only [prod, pi_bind, pi_map, bind_map, map_map]
/-- Drawing some of the coordinates afresh leaves the law unchanged. -/
theorem pi_resample [Finite ι] (μ : ∀ i, Law (A i)) (P : ι → Prop) [DecidablePred P] :
    ((pi μ).bind fun x => (pi μ).map fun y i => if P i then y i else x i) = pi μ := by
  have h := pi_bind μ fun i a => (μ i).map fun b => if P i then b else a
  simp only [pi_map] at h
  exact h.symm.trans (congrArg pi (funext fun i => by by_cases hi : P i <;> simp [hi]))
theorem pi_update [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) (ν : Law (A i)) :
    pi (Function.update μ i ν) = (pi μ).bind fun x => ν.map (Function.update x i) := by
  have step (x : ∀ j, A j) : ν.map (Function.update x i) =
      pi fun j => (Function.update μ i ν j).map fun b => if j = i then b else x j := by
    rw [pi_map]
    conv_lhs => rw [← Function.update_self i ν μ, ← pi_map_apply (Function.update μ i ν) i, map_map]
    exact Law.map_congr _ fun y =>
        funext fun j => by by_cases h : j = i <;> [(subst h; simp); simp [h]]
  simp only [step]
  rw [← pi_bind μ fun j a => (Function.update μ i ν j).map fun b => if j = i then b else a]
  exact congrArg pi (funext fun j => by by_cases h : j = i <;> simp [h])
theorem pi_resample_one [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) :
    ((pi μ).bind fun x =>
        (μ i).map (Function.update x i)) = pi μ := by rw [← pi_update, Function.update_eq_self]
theorem ex_pi_update [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) (φ : (∀ i, A i) → ℝ) :
    (pi μ).ex φ = (pi μ).ex fun x => (μ i).ex fun a => φ (Function.update x i a) :=
  congrArg (·.ex φ) (pi_resample_one μ i).symm
theorem pr_pi_update [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) (E : (∀ i,
    A i) → Prop) :
    (pi μ).pr E = (pi μ).ex fun x =>
        (μ i).pr fun a => E (Function.update x i a) := ex_pi_update μ i _
theorem pi_of_isEmpty [Finite ι] [IsEmpty ι] (μ : ∀ i, Law (A i)) (x : ∀ i,
    A i) : pi μ = Law.pure x :=
  Subsingleton.elim _ _
/-- Two laws correspond under a bijection if their masses do. -/
theorem eq_map_of_mass_equiv (e : α ≃ β) {μ : Law α} {ν : Law β} (h : ∀ a,
    ν.mass (e a) = μ.mass a) : ν = μ.map e :=
  ext_mass fun b => by
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [mass_map_of_injective _ e.injective, h]
/-- Draw the first coordinate, and then the others. -/
theorem pi_finCons {n : ℕ} {A : Fin (n + 1) → Type*} (μ : ∀ i, Law (A i)) :
    pi μ = (μ 0).bind fun a => (pi fun i : Fin n => μ i.succ).map (Fin.cons a) :=
  eq_map_of_mass_equiv (Fin.consEquiv A) (μ := (μ 0).prod (pi fun i : Fin n =>
      μ i.succ)) fun w => by
    rw [mass_prod, mass_pi, mass_pi, Fin.prod_univ_succ]
    rfl
/-- Draw the last coordinate after the others. -/
theorem pi_finSnoc {n : ℕ} {A : Fin (n + 1) → Type*} (μ : ∀ i, Law (A i)) :
    pi μ = (pi fun i : Fin n => μ i.castSucc).bind fun x => (μ (Fin.last n)).map (Fin.snoc x) :=
  (eq_map_of_mass_equiv (Fin.snocEquiv A) (μ := (μ (Fin.last n)).prod (pi fun i : Fin n =>
      μ i.castSucc)) fun w => by
    rw [mass_prod, mass_pi, mass_pi, Fin.prod_univ_castSucc, mul_comm]
    simp [Fin.snocEquiv]).trans (bind_comm (μ (Fin.last n)) _ fun a x => Law.pure (Fin.snoc x a))
theorem pi_sumElim [Finite ι] [Finite κ] (μ : ι ⊕ κ → Law α) :
    pi μ = (pi fun i => μ (.inl i)).bind fun x => (pi fun k => μ (.inr k)).map (Sum.elim x) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine eq_map_of_mass_equiv (Equiv.sumArrowEquivProdArrow ι κ α).symm
    (μ := (pi fun i => μ (.inl i)).prod (pi fun k => μ (.inr k))) fun w => ?_
  rw [mass_prod, mass_pi, mass_pi, mass_pi, Fintype.prod_sum_type]
  rfl
/-- A table of independent entries may be drawn row by row. -/
theorem pi_uncurry [Finite ι] [Finite κ] (μ : ι × κ → Law α) :
    pi μ = (pi fun i => pi fun k => μ (i, k)).map fun x p => x p.1 p.2 := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine eq_map_of_mass_equiv (Equiv.curry ι κ α).symm fun x => ?_
  simp only [mass_pi, Fintype.prod_prod_type]
  rfl

end Law

end Cslib.CryptoNotes
