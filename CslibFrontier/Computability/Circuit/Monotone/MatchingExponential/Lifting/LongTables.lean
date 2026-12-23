/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Averaging
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Density
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Tables
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Fourier.EfronStein
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Foundations.CryptoNotes.Probability.Uniform
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Finite.Prod

/-!
# Long tables hide their true entries

A function of a table cannot be strongly correlated with many of its entries. So if the position of
the true entry is random, then
that entry makes almost no difference. These are the estimates at one node in Lemmas 4.6 and 4.7.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Function

/-- The variance of `f` that is explained by the entry `l` alone, when the entries are independent
with the laws `μ`. -/
def explained {L Λ : Type} [Finite L] [DecidableEq L] (μ : L → Law Λ) (f : (L → Λ)
    → ℝ) (l : L) : ℝ :=
  (μ l).variance fun a => (Law.pi μ).ex fun x => f (update x l a)

/-- Inequality (3.2), for any independent entries. It is Parseval's identity, of which only the
first level is kept. -/
theorem sum_explained_le {L Λ : Type} [Fintype L] [DecidableEq L] (μ : L → Law Λ) (f : (L → Λ)
    → ℝ) :
    ∑ l, explained μ f l ≤ (Law.pi μ).ex fun x => f x ^ 2 := by
  refine le_trans (le_of_eq (sum_congr rfl fun l _ =>
      ?_)) ((EfronStein.sum_variance_condEx_le μ f).trans ?_)
  · have : EfronStein.condEx μ f {l} = fun x => (Law.pi μ).ex fun y => f (update y l (x l)) :=
      funext fun x =>
          Law.ex_congr _ fun y =>
          congrArg f (funext fun l' => by by_cases h : l' = l <;> simp [piecewise, h])
    rw [explained, this, ← Law.pi_map_apply μ l]
    rfl
  · rw [Law.variance_eq]
    exact sub_le_self _ (sq_nonneg _)

/-- To hide the true entry, it is enough that the table has bounded density, and that the mean of
every function is close to a
number that does not depend on the true entry. -/
theorem Hides.of_center {Ω I X : Type} {ω : Law Ω} {τ : Ω → I → Law X} {ν : Law X} {K δ : ℝ}
    (density : ∀ i (f : X → ℝ), (∀ x, 0 ≤ f x) → (ω.ex fun r => (τ r i).ex f) ≤ K * ν.ex f)
    (center : ∀ f : X → ℝ, ∃ m : Ω → ℝ, ∀ i, (ω.ex fun r =>
        ((τ r i).ex f - m r) ^ 2) ≤ K * (δ / 4) * ν.ex fun x => f x ^ 2) :
    Hides ω τ ν K δ where
  bounded f i := (ω.ex_mono fun _ => Law.ex_sq_le _ f).trans (density i _ fun _ => sq_nonneg _)
  close f i i' := by
    obtain ⟨m, near⟩ := center f
    refine (ω.ex_mono (ψ := fun r =>
        2 * ((τ r i).ex f - m r) ^ 2 + 2 * ((τ r i').ex f - m r) ^ 2) fun r => ?_).trans ?_
    · linarith [sq_nonneg ((τ r i).ex f + (τ r i').ex f - 2 * m r)]
    · rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul]
      linarith [near i, near i']

/-! ## Tables with uniform decoys -/

section Decoys
variable {J Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ] [Nonempty Λ]

omit [Fintype J] [Fintype Λ] in
theorem ex_tableWith [Finite J] [Finite Λ] (j : J) (f : (J → Λ) → ℝ) : ((unif Λ).ex fun a =>
    (tableWith (j, a)).ex f) = (unif (J → Λ)).ex f := by
  have := Fintype.ofFinite J
  have := Fintype.ofFinite Λ
  simp only [tableWith, ex_law, unif_fun J Λ]
  rw [Law.ex_comm]
  exact (Law.ex_pi_update (fun _ => unif Λ) j f).symm

omit [Fintype Λ] in
/-- If the position and the true entry have bounded density, then a table of length `J` hides the
true entry up to `4 / J`. -/
theorem hides_tableWith [Finite Λ] [Nonempty J] {Ω I : Type} {ω : Law Ω} {y : Ω → I
    → J × Λ} {K : ℝ} (hK : 0
    ≤ K)
    (density : ∀ i, DensityAtMost K (ω.map (y · i)) (unif (J × Λ))) :
    Hides ω (fun r i => tableWith (y r i)) (unif (J → Λ)) K (4 / Fintype.card J) := by
  have := Fintype.ofFinite Λ
  refine .of_center (fun i f hf => ?_) fun f => ⟨fun _ => (unif (J → Λ)).ex f, fun i => ?_⟩
  · refine ((density i).ex_le fun y => (tableWith y).ex_nonneg f hf).trans_eq ?_
    simp only [ex_unif_pair, ex_tableWith, Law.ex_const]
  · have entry (j : J) :
        ((unif Λ).ex fun a =>
            ((tableWith (j, a)).ex f - (unif (J → Λ)).ex f) ^ 2) = explained (fun _ =>
            unif Λ) f j := by
      rw [← ex_tableWith j f]
      simp only [tableWith, ex_law, unif_fun J Λ]
      rfl
    calc _ ≤ K * (unif (J × Λ)).ex fun y => ((tableWith y).ex f - (unif (J → Λ)).ex f) ^ 2 :=
          (density i).ex_le fun _ => sq_nonneg _
      _ = K * ((∑ j, explained (fun _ =>
          unif Λ) f j) / Fintype.card J) := by simp only [ex_unif_pair, entry, ex_unif J]
      _ ≤ K * (((unif (J → Λ)).ex fun x => f x ^ 2) / Fintype.card J) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (unif_fun J Λ ▸ sum_explained_le _
              f) (Nat.cast_nonneg _)) hK
      _ = _ := by ring

end Decoys

/-! ## Tables of allowed values -/

/-- The parameter `κ` at one node: which `J` of the `L` blocks are external, and the values that are
allowed at the internal
ones. -/
structure Layout (J L W : Type) where
  /-- The blocks that are external. -/
  external : J ↪ L
  /-- The values that are allowed at each block. -/
  allowed : L → Allowed W

section AllowedValues
variable {J L W : Type} [DecidableEq L]

open Classical in
/-- The paper's sets `Y`. The external block `j` is active and has the allowed values `a`, and the
other external blocks are
empty. -/
def Layout.showing (κ : Layout J L W) (j : J) (a : Allowed W) : L → Allowed W :=
  update (fun l => if l ∈ Set.range κ.external then .empty else κ.allowed l) (κ.external j) a

variable [Fintype L]

omit [Fintype L] in
theorem ex_tableIn_update [Finite L] (y : L → Allowed W) (l : L) (a : Allowed W) (f : (L → Option W)
    → ℝ) :
    (tableIn (update y l a)).ex f = a.sample.ex fun b =>
        (tableIn y).ex fun x => f (update x l b) := by
  have := Fintype.ofFinite L
  have : (fun l' => (update y l a l').sample) = update (fun l' => (y l').sample) l a.sample :=
    funext fun l' => by by_cases h : l' = l <;> simp [h]
  rw [tableIn, this, Law.pi_update, Law.ex_comm]
  rfl

omit [Fintype L] in
/-- The difference that an entry `w` makes is measured by the variance that it explains when it may
be either `⊥` or `w`. -/
theorem sq_sub_eq_explained [Finite L] (y : L → Allowed W) (l : L) (w : W) (f : (L → Option W)
    → ℝ) :
    ((tableIn (update y l (.only w))).ex f - (tableIn (update y l .empty)).ex f) ^ 2 =
      4 * explained (fun l' => (update y l (.either w) l').sample) f l := by
  have := Fintype.ofFinite L
  have others (b) :
      ((tableIn (update y l (.either w))).ex fun x =>
          f (update x l b)) = (tableIn y).ex fun x => f (update x l b) := by
    simp only [ex_tableIn_update, update_idem, Law.ex_const]
  rw [explained, ← tableIn, funext others, update_self, ex_tableIn_update, ex_tableIn_update]
  simp only [Allowed.sample, Law.variance, Law.ex_pure, ex_law, ex_unif_bool, Bool.false_eq_true,
      ite_true, ite_false]
  ring

variable [Fintype J] [Fintype W] [Nonempty W]

theorem one_le_mass_allowedLaw (a : Allowed W) : 1 ≤ 4 * Fintype.card W * (allowedLaw W).mass a :=
    by
  obtain ⟨p, hp⟩ : ∃ p : W × Fin 4, ![.empty, .only p.1, .either p.1, .either p.1] p.2 = a := by
    cases a with
    | empty => exact ⟨(Classical.arbitrary W, 0), rfl⟩
    | only w => exact ⟨(w, 1), rfl⟩
    | either w => exact ⟨(w, 2), rfl⟩
  have := (unif (W × Fin 4)).mass_le_pr (E := fun p =>
      ![.empty, .only p.1, .either p.1, .either p.1] p.2 = a) hp
  rw [mass_unif, pr_unif_prod, div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos)] at this
  exact this.trans_eq (congrArg₂ _ (by simp [mul_comm]) rfl)

omit [Fintype L] in
/-- Fixing the allowed values at the external blocks costs a factor that does not depend on `L`. -/
theorem density_showing [Finite L] (ι : J ↪ L) (j : J) (a : Allowed W) :
    DensityAtMost ((4 * Fintype.card W) ^ Fintype.card J) (((allowedLaw W).iid L).map fun y =>
        Layout.showing ⟨ι, y⟩ j a)
      ((allowedLaw W).iid L) := by
  have := Fintype.ofFinite L
  classical
  have fixed (b : Allowed W) : DensityAtMost (4 * Fintype.card W) (.pure b) (allowedLaw W) :=
      fun c =>
    (Law.mass_le_one _ _).trans (one_le_mass_allowedLaw c)
  have entry (l : L) : DensityAtMost (if l ∈ univ.map ι then 4 * Fintype.card W else 1)
      ((allowedLaw W).map fun b => Layout.showing ⟨ι, fun _ => b⟩ j a l) (allowedLaw W) := by
    by_cases external : ∃ j', ι j' = l
    · by_cases active : l = ι j <;> simpa [Layout.showing, active, external] using fixed _
    · simpa [Layout.showing, external,
        Ne.symm (not_exists.1 external j)] using DensityAtMost.of_eq rfl
  have := DensityAtMost.pi entry
  rw [prod_ite_mem, univ_inter, prod_const, card_map, card_univ, Law.pi_map] at this
  exact this

/-- The external blocks are uniform, and the allowed values are independent. -/
def layoutLaw (J L W : Type) [Fintype L] [Nonempty (J ↪ L)] [Fintype W] [Nonempty W] : Law (Layout J
    L W) :=
  (unif (J ↪ L)).bind fun ι => ((allowedLaw W).iid L).map fun y => ⟨ι, y⟩

variable [Nonempty (J ↪ L)]

theorem density_layoutLaw (j : J) (a : Allowed W) :
    DensityAtMost ((4
        * Fintype.card W) ^ Fintype.card J) ((layoutLaw J L W).map (·.showing j a)) ((allowedLaw
        W).iid L) :=
  fun y => (unif (J ↪ L)).ex_le_const fun ι => density_showing ι j a y

/-- A table of `L` allowed values hides the entry of its active block up to `16 / L`. -/
theorem hides_tableIn {I : Type} (j : J) (w : I → W) {K : ℝ} (hK : (4
    * Fintype.card W) ^ Fintype.card J ≤ K) :
    Hides (layoutLaw J L W) (fun κ i =>
        tableIn (κ.showing j (.only (w i)))) (((allowedLaw W).iid L).bind tableIn) K
      (16 / Fintype.card L) := by
  have K₀ : 0 ≤ K := (pow_nonneg (mul_nonneg zero_le_four (Nat.cast_nonneg _)) _).trans hK
  have : Nonempty L := ⟨Classical.arbitrary (J ↪ L) j⟩
  have active : (law fun ι : J ↪ L => ι j) = unif L := law_eq_unif_of_symm fun l l' =>
    ⟨Involutive.toPerm (·.trans (Equiv.swap l l').toEmbedding) fun ι => by ext; simp,
      fun ι => show Equiv.swap l l' (ι j) = l ↔ _ by simp [Equiv.swap_apply_eq_iff]⟩
  refine .of_center (fun i f hf =>
      ((density_layoutLaw j _).mono hK).ex_le fun y => (tableIn y).ex_nonneg f hf) fun f =>
    ⟨fun κ => (tableIn (κ.showing j .empty)).ex f, fun i => ?_⟩
  let D (l : L) (y : L → Allowed W) := 4 * explained (fun l' => (y l').sample) f l
  calc _ = (unif (J ↪ L)).ex fun ι =>
      ((allowedLaw W).iid L).ex fun y => D (ι j) (Layout.showing ⟨ι, y⟩ j (.either (w i))) :=
        Law.ex_congr (layoutLaw J L W) fun κ => sq_sub_eq_explained _ _ _ _
    _ ≤ (unif (J ↪ L)).ex fun ι => K * ((allowedLaw W).iid L).ex (D (ι j)) := Law.ex_mono _ fun ι =>
        ((density_showing ι j _).mono hK).ex_le (f := D (ι j)) fun _ =>
            mul_nonneg zero_le_four (Law.variance_nonneg _ _)
    _ = K * ((((allowedLaw W).iid L).ex fun y => ∑ l, D l y) / Fintype.card L) := by
        rw [Law.ex_const_mul, ex_unif_comp active fun l =>
            ((allowedLaw W).iid L).ex (D l), ex_unif, Law.ex_sum]
    _ ≤ K * ((((allowedLaw W).iid L).ex fun y =>
        4 * (tableIn y).ex fun x => f x ^ 2) / Fintype.card L) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Law.ex_mono _ fun y =>
            ?_) (Nat.cast_nonneg _)) K₀
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_explained_le _ f) zero_le_four
    _ = _ := by rw [Law.ex_const_mul, Law.ex_bind]; ring

end AllowedValues

end MonotoneMatching

end Cslib.CryptoNotes
