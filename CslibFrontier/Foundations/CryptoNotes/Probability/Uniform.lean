/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Conditioning
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Uniform laws: counting, changing the coins, products and additive maps

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes



variable {α β γ Ω Ω' Ξ ι : Type*}

/-! ## Counting -/

theorem ex_unifOn (s : Finset α) (h : s.Nonempty) (φ : α → ℝ) : (unifOn s h).ex φ = (∑ a ∈ s,
    φ a) / s.card := by
  rw [unifOn, Law.ex_ofFinset, ← Finset.mul_sum, inv_mul_eq_div]
theorem pr_unifOn (s : Finset α) (h : s.Nonempty) (E : α → Prop) [DecidablePred E] :
    (unifOn s h).pr E = (s.filter E).card / s.card := by rw [Law.pr_eq, ex_unifOn, Finset.sum_boole]
theorem mass_unifOn [DecidableEq α] (s : Finset α) (h : s.Nonempty) (a : α) :
    (unifOn s h).mass a = if a ∈ s then 1 / (s.card : ℝ) else 0 := by
        rw [unifOn, Law.mass_ofFinset, one_div]
@[simp] theorem support_unifOn (s : Finset α) (h : s.Nonempty) : (unifOn s h).support = s := by
  classical
  ext a
  simp [Law.mem_support, mass_unifOn, h.ne_empty]
theorem unif_eq_unifOn (Ω : Type*) [Fintype Ω] [Nonempty Ω] : unif Ω
    = unifOn Finset.univ Finset.univ_nonempty := by
  rw [unif]
  exact congrArg (fun i : Fintype Ω => unifOn (@Finset.univ Ω i) (@Finset.univ_nonempty Ω i _))
    (Subsingleton.elim (Fintype.ofFinite Ω) _)

theorem ex_unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] (φ : Ω → ℝ) : (unif Ω).ex φ = (∑ ω,
    φ ω) / Fintype.card Ω := by
  rw [unif_eq_unifOn, ex_unifOn, Finset.card_univ]
theorem sum_eq_card_mul_ex_unif [Fintype Ω] [Nonempty Ω] (φ : Ω → ℝ) : ∑ ω,
    φ ω = Fintype.card Ω * (unif Ω).ex φ := by
  rw [ex_unif, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
theorem pr_unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] :
    (unif Ω).pr E = (Finset.univ.filter E).card / Fintype.card Ω := by
        rw [unif_eq_unifOn, pr_unifOn, Finset.card_univ]
theorem pr_unif_mem [Fintype Ω] [Nonempty Ω] (s : Finset Ω) : (unif Ω).pr (· ∈ s)
    = s.card / Fintype.card Ω := by
  classical
  rw [pr_unif, show Finset.univ.filter (· ∈ s) = s by ext; simp]
theorem mass_unif [Fintype Ω] [Nonempty Ω] (a : Ω) : (unif Ω).mass a = 1 / Fintype.card Ω := by
  classical
  rw [unif_eq_unifOn, mass_unifOn, ite_eq_left (Finset.mem_univ a), Finset.card_univ]
theorem pr_unif_eq [Fintype Ω] [Nonempty Ω] (a : Ω) : (unif Ω).pr (· = a) = 1 / Fintype.card Ω :=
    mass_unif a
theorem unifOn_cond (s : Finset α) (hs : s.Nonempty) (E : α
    → Prop) [DecidablePred E] (h : (s.filter E).Nonempty) :
    (unifOn s hs).cond E = unifOn (s.filter E) h := by
  classical
  have pos : 0 < (unifOn s hs).pr E := Law.pr_pos_iff.2 (h.imp fun a ha => by simpa using ha)
  refine Law.ext' fun φ => ?_
  rw [Law.ex_cond pos, pr_unifOn, ex_unifOn, ex_unifOn, Finset.sum_filter,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 (Finset.card_pos.2 hs).ne')]
theorem unif_cond [Fintype Ω] [Nonempty Ω] (E : Ω
    → Prop) [DecidablePred E] (h : (Finset.univ.filter E).Nonempty) :
    (unif Ω).cond E = unifOn (Finset.univ.filter E) h := by rw [unif_eq_unifOn, unifOn_cond _ _ _ h]
theorem law_eq_unifOn_of_injective [Finite Ω] [Nonempty Ω] {X : Ω
    → α} (inj : Function.Injective X) {s : Finset α}
    (h : s.Nonempty) (range : ∀ a, a ∈ s ↔ ∃ ω, X ω = a) : law X = unifOn s h := by
  have := Fintype.ofFinite Ω
  obtain rfl : s = Finset.univ.map ⟨X, inj⟩ := by ext; simp [range]
  exact Law.ext' fun φ =>
      by rw [law, Law.ex_map, ex_unif, ex_unifOn, Finset.sum_map, Finset.card_map]; rfl

section Uniform
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]

theorem mass_unif' (a : Ω) : (unif Ω).mass a = 1 / Nat.card Ω := by
  have := Fintype.ofFinite Ω
  rw [mass_unif, Nat.card_eq_fintype_card]
theorem pr_unif' (E : Ω → Prop) : (unif Ω).pr E = Nat.card {ω // E ω} / Nat.card Ω := by
  classical
  have := Fintype.ofFinite Ω
  rw [pr_unif, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
@[simp] theorem mem_support_unif (a : Ω) : a ∈ (unif Ω).support := by
  have := Fintype.ofFinite Ω
  simp [unif_eq_unifOn]
theorem pr_unif_pos {E : Ω → Prop} (h : ∃ ω, E ω) : 0 < (unif Ω).pr E :=
    by simpa [Law.pr_pos_iff] using h
/-- A law with equal masses is uniform. -/
theorem Law.eq_unif_of_mass_eq {μ : Law Ω} (h : ∀ a b, μ.mass a = μ.mass b) : μ = unif Ω := by
  have := Fintype.ofFinite Ω
  refine Law.ext_mass fun a => ?_
  rw [mass_unif, ← μ.sum_mass, ← ex_unif, Law.ex_congr _ fun b => h b a, Law.ex_const]
/-- Conditioning a uniform law on an event gives a uniform point of the event. -/
theorem unif_cond_eq_law (E : Ω → Prop) [Nonempty {ω // E ω}] : (unif Ω).cond E
    = law (Subtype.val : {ω // E ω} → Ω) := by
  classical
  have := Fintype.ofFinite Ω
  have h : (Finset.univ.filter E).Nonempty := ‹Nonempty {ω // E ω}›.elim fun ω =>
      ⟨ω, by simp [ω.property]⟩
  rw [unif_cond E h, law_eq_unifOn_of_injective Subtype.val_injective h (by simp)]

/-! ## Functions of uniform coins -/

@[simp] theorem ex_law (X : Ω → α) (φ : α → ℝ) : (law X).ex φ = (unif Ω).ex fun ω => φ (X ω) := rfl
@[simp] theorem mem_support_law {X : Ω → α} {a : α} : a ∈ (law X).support ↔ ∃ ω, X ω = a := by
  simp only [law, Law.mem_support_map, mem_support_unif, true_and]
@[simp] theorem pr_law (X : Ω → α) (E : α → Prop) : (law X).pr E = (unif Ω).pr fun ω => E (X ω) :=
  rfl
@[simp] theorem law_id : (law fun ω : Ω => ω) = unif Ω := rfl
@[simp] theorem unif_map (X : Ω → α) : (unif Ω).map X = law X := rfl
@[simp] theorem law_map (X : Ω → α) (f : α → β) : (law X).map f = law fun ω => f (X ω) := rfl
@[simp] theorem law_bind (X : Ω → α) (f : α → Law β) : (law X).bind f = (unif Ω).bind fun ω =>
    f (X ω) := rfl
@[simp] theorem law_const (a : α) : (law fun _ : Ω => a) = Law.pure a :=
  (unif Ω).map_const a
theorem law_congr {X Y : Ω → α} (h : ∀ ω, X ω = Y ω) : law X = law Y :=
  congrArg law (funext h)

/-- A uniform value equals a fixed guess with probability one over the number of values. -/
theorem pr_eq_of_unif {A : Type*} [Fintype A] [Nonempty A] {Y : Ω → A} (h : law Y
    = unif A) (a : A) :
    ((unif Ω).pr fun ω => Y ω = a) = 1 / Fintype.card A :=
  (congrArg (·.pr (· = a)) h).trans (pr_unif_eq a)

/-- Changing the coins: a bijection sends uniform coins to uniform coins. -/
theorem law_bijective {e : Ω → Ω'} (h : Function.Bijective e) : law e = unif Ω' := by
  refine (Law.eq_map_of_mass_equiv (Equiv.ofBijective e h) fun ω => ?_).symm
  rw [mass_unif', mass_unif', Nat.card_congr (Equiv.ofBijective e h)]
theorem law_equiv (e : Ω' ≃ Ω) (X : Ω → α) : (law fun ω => X (e ω)) = law X :=
  congrArg (·.map X) (law_bijective e.bijective)
theorem law_comp {e : Ω' → Ω} (h : law e = unif Ω) (X : Ω → α) : (law fun ω => X (e ω)) = law X :=
  congrArg (·.map X) h
/-- Applying the same function to two variables with equal laws gives equal laws. -/
theorem law_comp_congr {X : Ω → α} {Y : Ω' → α} (h : law X = law Y) (f : α → β) :
    (law fun ω => f (X ω)) = law fun ω => f (Y ω) :=
  congrArg (·.map f) h
theorem unif_prod_unif : (unif Ξ).prod (unif Ω) = unif (Ξ × Ω) :=
  Law.ext_mass fun w =>
      by simp only [Law.mass_prod, mass_unif', Nat.card_prod, Nat.cast_mul, one_div, mul_inv]
theorem law_prod (X : Ξ × Ω → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ξ, ω) :=
  congrArg (·.map X) unif_prod_unif.symm
theorem law_prod' (X : Ω × Ξ → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ω, ξ) :=
  (law_equiv (Equiv.prodComm Ξ Ω) X).symm.trans (law_prod _)

theorem unif_prod : unif (Ξ × Ω) = (unif Ξ).bind fun ξ =>
    (unif Ω).map fun ω => (ξ, ω) := law_prod fun p => p
theorem law_pair (X : Ω → α) (Y : Ω' → β) : (law fun p : Ω × Ω' =>
    (X p.1, Y p.2)) = (law X).prod (law Y) :=
  law_prod _
/-- With `n + 1` coins, one may draw the first coin and then the remaining `n`. -/
theorem law_finCons {n : ℕ} (X : (Fin (n + 1) → Ω) → α) :
    law X = (unif Ω).bind fun a => law fun ρ => X (Fin.cons a ρ) :=
  (law_equiv (Fin.consEquiv fun _ => Ω) X).symm.trans (law_prod _)

/-- The mean over a pair of independent coins is an iterated mean. -/
theorem ex_unif_pair (φ : Ξ × Ω → ℝ) :
    (unif (Ξ × Ω)).ex φ = (unif Ξ).ex fun ξ => (unif Ω).ex fun ω => φ (ξ, ω) := by
  rw [unif_prod]
  rfl

theorem pr_unif_prod (E : Ξ × Ω → Prop) :
    (unif (Ξ × Ω)).pr E = (unif Ξ).ex fun ξ => (unif Ω).pr fun ω => E (ξ, ω) :=
  ex_unif_pair _
theorem law_prod_congr {X : Ξ × Ω → α} {Y : Ξ × Ω' → α} (h : ∀ ξ, (law fun ω =>
    X (ξ, ω)) = law fun ω => Y (ξ, ω)) :
    law X = law Y := by
  rw [law_prod X, law_prod Y, funext h]

/-- If the law of `X` is `μ` for every fixed first part of the coins, then the law of `X` is `μ`. -/
theorem law_prod_const {X : Ξ × Ω → α} {μ : Law α} (h : ∀ ξ, (law fun ω =>
    X (ξ, ω)) = μ) : law X = μ := by
  simp only [law_prod X, h, Law.bind_const]

theorem law_comp_fst {e : Ξ → Ω' → Ω} (h : ∀ ξ, law (e ξ) = unif Ω) (X : Ω × Ξ → α) :
    (law fun p : Ω' × Ξ => X (e p.2 p.1, p.2)) = law X := by
  rw [law_prod', law_prod' X]
  exact Law.bind_congr _ fun ξ => law_comp (h ξ) fun ω => X (ω, ξ)

theorem law_comp_snd {e : Ξ → Ω' → Ω} (h : ∀ ξ, law (e ξ) = unif Ω) (X : Ξ × Ω → α) :
    (law fun p : Ξ × Ω' => X (p.1, e p.1 p.2)) = law X :=
  law_prod_congr (Y := X) fun ξ => law_comp (h ξ) fun ω => X (ξ, ω)
@[simp] theorem law_fst (X : Ω → α) : (law fun p : Ω × Ξ => X p.1) = law X :=
  (law_prod' fun p : Ω × Ξ => X p.1).trans ((unif Ξ).bind_const (law X))
@[simp] theorem law_snd (X : Ω → α) : (law fun p : Ξ × Ω => X p.2) = law X :=
  (law_prod fun p : Ξ × Ω => X p.2).trans ((unif Ξ).bind_const (law X))
theorem pr_unif_fst (E : Ω → Prop) : ((unif (Ω × Ξ)).pr fun p => E p.1) = (unif Ω).pr E :=
  congrArg (·.pr E) (law_fst fun ω => ω)
theorem pr_unif_snd (E : Ω → Prop) : ((unif (Ξ × Ω)).pr fun p => E p.2) = (unif Ω).pr E :=
  congrArg (·.pr E) (law_snd fun ω => ω)
/-- For a bijection onto a product, the first component is uniformly distributed. -/
theorem law_fst_of_bijective {e : Ξ → Ω × Ω'} (h : Function.Bijective e) : (law fun ξ =>
    (e ξ).1) = unif Ω :=
  (law_comp (law_bijective h) Prod.fst).trans (law_fst fun ω => ω)
/-- The pair `(X, Y)` is uniform when `X` is uniform and `Y` is uniform for each fixing of the coins
of `X`. -/
theorem law_pair_unif [Finite α] [Nonempty α] [Finite β] [Nonempty β] {X : Ξ → α} {Y : Ξ → Ω → β}
    (hX : law X = unif α) (hY : ∀ ξ, law (Y ξ) = unif β) : (law fun p : Ξ × Ω =>
        (X p.1, Y p.1 p.2)) = unif (α × β) :=
  calc (law fun p : Ξ × Ω => (X p.1, Y p.1 p.2))
      = law fun p : Ξ × β =>
          (X p.1, p.2) := law_prod_congr fun ξ => law_comp (hY ξ) fun b => (X ξ, b)
    _ = (unif β).bind fun b => law fun a : α => (a, b) :=
      (law_prod' _).trans (congrArg _ (funext fun b => law_comp hX fun a => (a, b)))
    _ = unif (α × β) := (law_prod' fun p : α × β => p).symm
/-- One-time pad: a constant plus a uniform group element is uniform. -/
theorem law_add_left [AddGroup Ω] (c : Ω) : (law fun ω : Ω => c + ω) = unif Ω :=
  law_bijective (Equiv.addLeft c).bijective
theorem law_add_right [AddGroup Ω] (c : Ω) : (law fun ω : Ω => ω + c) = unif Ω :=
  law_bijective (Equiv.addRight c).bijective
theorem law_of_surjective [AddGroup Ω] [AddGroup Ω'] (f : Ω →+ Ω') (h : Function.Surjective f) : law
    f = unif Ω' := by
  have shift : ∀ y, (law fun ω => f ω + y) = law f := fun y => by
    obtain ⟨c, rfl⟩ := h y
    exact (law_congr fun ω => (map_add f ω c).symm).trans (law_comp (law_add_right c) f)
  calc law f = (unif Ω').bind fun y => law fun ω => f ω + y := by simp only [shift, Law.bind_const]
    _ = law fun p : Ω × Ω' => f p.1 + p.2 := (law_prod' fun p : Ω × Ω' => f p.1 + p.2).symm
    _ = unif Ω' := by
        simp only [law_prod fun p : Ω × Ω' => f p.1 + p.2, law_add_left, Law.bind_const]
/-- Two additive maps whose ranges agree have equal laws. -/
theorem law_eq_of_range_eq [AddGroup Ω] [AddGroup Ω'] [AddGroup α] (f : Ω →+ α) (g : Ω' →+ α) (h :
    f.range = g.range) :
    law f = law g := by
  have : Finite g.range := Finite.of_surjective _ g.rangeRestrict_surjective
  have hf : Function.Surjective (f.codRestrict g.range fun ω => h ▸ ⟨ω, rfl⟩) := fun ⟨y, hy⟩ => by
    obtain ⟨ω, rfl⟩ : y ∈ f.range := h ▸ hy
    exact ⟨ω, rfl⟩
  exact law_comp_congr ((law_of_surjective _ hf).trans (law_of_surjective _
      g.rangeRestrict_surjective).symm)
    Subtype.val
/-- If `X` and `Y` on the same coins have the same law, they differ by a permutation of the coins.
-/
theorem exists_perm_of_law_eq {X Y : Ω → β} (h : law X = law Y) : ∃ e : Equiv.Perm Ω, ∀ ω,
    Y (e ω) = X ω := by
  classical
  have := Fintype.ofFinite Ω
  have card (b : β) : Fintype.card {ω // X ω = b} = Fintype.card {ω // Y ω = b} := by
    have e := congrArg (Law.pr · (· = b)) h
    simp only [pr_law, pr_unif] at e
    rw [div_left_inj₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at e
    simpa only [Fintype.card_subtype] using e
  exact ⟨Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (card b), Equiv.ofFiberEquiv_map _⟩
theorem ex_unif_comp {e : Ω' → Ω} (h : law e = unif Ω) (φ : Ω → ℝ) : ((unif Ω').ex fun ω =>
    φ (e ω)) = (unif Ω).ex φ :=
  congrArg (·.ex φ) h
theorem pr_unif_comp {e : Ω' → Ω} (h : law e = unif Ω) (E : Ω → Prop) : ((unif Ω').pr fun ω =>
    E (e ω)) = (unif Ω).pr E :=
  congrArg (·.pr E) h
theorem ex_unif_equiv (e : Ω' ≃ Ω) (φ : Ω → ℝ) : ((unif Ω').ex fun ω => φ (e ω)) = (unif Ω).ex φ :=
  ex_unif_comp (law_bijective e.bijective) φ
theorem pr_unif_equiv (e : Ω' ≃ Ω) (E : Ω → Prop) : ((unif Ω').pr fun ω =>
    E (e ω)) = (unif Ω).pr E :=
  pr_unif_comp (law_bijective e.bijective) E
theorem law_mul_left [Group Ω] (c : Ω) : (law fun ω : Ω =>
    c * ω) = unif Ω := law_bijective (Equiv.mulLeft c).bijective
theorem law_mul_right [Group Ω] (c : Ω) : (law fun ω : Ω =>
    ω * c) = unif Ω := law_bijective (Equiv.mulRight c).bijective
theorem law_inv [Group Ω] : (law fun ω : Ω =>
    ω⁻¹) = unif Ω := law_bijective inv_involutive.bijective
/-- A variable is uniform if, for any two values, some permutation of the coins turns one into the
other. -/
theorem law_eq_unif_of_symm {X : Ω → Ω'} (h : ∀ a b, ∃ e : Ω ≃ Ω, ∀ ω,
    X (e ω) = a ↔ X ω = b) : law X = unif Ω' :=
  Law.eq_unif_of_mass_eq fun a b =>
      (h a b).elim fun e he => (pr_unif_equiv e (X · = a)).symm.trans (Law.pr_congr _ he)
end Uniform

/-! ## Uniform families -/

/-- A uniform family has independent uniform coordinates. -/
theorem unif_pi [Finite ι] (Ω : ι → Type*) [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] :
    unif (∀ i, Ω i) = Law.pi fun i => unif (Ω i) := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (Ω i)
  exact Law.ext_mass fun x => by
    simp only [Law.mass_pi, mass_unif, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib,
        Finset.prod_const_one]
theorem unif_fun (ι Ω : Type*) [Finite ι] [Finite Ω] [Nonempty Ω] : unif (ι → Ω) = (unif Ω).iid ι :=
    unif_pi _
theorem law_pi_eq_pi [Finite ι] {Ω A : ι → Type*} [∀ i, Finite (Ω i)] [∀ i,
    Nonempty (Ω i)] (X : ∀ i, Ω i → A i) :
    (law fun (ω : ∀ i, Ω i) i => X i (ω i)) = Law.pi fun i => law (X i) := by
  simp only [law, Law.pi_map, unif_pi Ω]
theorem ex_unif_prod [Fintype ι] {Ω : ι → Type*} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] (φ : ∀ i,
    Ω i → ℝ) :
    ((unif (∀ i, Ω i)).ex fun ω =>
        ∏ i, φ i (ω i)) = ∏ i, (unif (Ω i)).ex (φ i) := by rw [unif_pi, Law.ex_pi_prod]
theorem pr_unif_forall [Fintype ι] [Finite Ω] [Nonempty Ω] (E : Ω → Prop) :
    ((unif (ι → Ω)).pr fun ω =>
        ∀ i, E (ω i)) = (unif Ω).pr E ^ Fintype.card ι := by rw [unif_fun, Law.pr_iid_forall]
theorem ex_unif_bool (φ : Bool → ℝ) : (unif Bool).ex φ = (φ false + φ true) / 2 := by
    simp [ex_unif, add_comm]
theorem ex_unif_F2 (φ : ZMod 2 → ℝ) : (unif (ZMod 2)).ex φ = (φ 0 + φ 1) / 2 := by
  rw [ex_unif, ZMod.card, show ∑ b, φ b = φ 0 + φ 1 from Fin.sum_univ_two φ, Nat.cast_ofNat]

end Cslib.CryptoNotes
