/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WirePrice
public import CslibFrontier.Foundations.Combinatorics.Expander.MetricPoincare
import CslibFrontier.Foundations.Combinatorics.Expander.RegularQuotient
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Routing shifts on a rectangle

Different choices of local tables on one trivalent bit network route row and column shifts on
selected input lanes. Add the terminals to the graph as leaves and distribute its interior
vertices among the sites. Averaging the wire inequality over each family of shifts bounds the
mean squared distance of two uniform sites by the mean squared edge length of a regular graph
on the rectangle, in every space whose metric is a price. This supplies the geometric input
to the logarithmic graph obstruction in the approach to element distinctness in issue #8448.

## Main definitions

* `Cslib.Circuits.Frontier.OpenBitNetwork.ShiftRoutings`: a single underlying open bit
  network whose local table choices realize a family of terminal shifts on selected lanes.

## Main results

* `Cslib.Circuits.Frontier.OpenBitNetwork.exists_regular_of_dense_terminal_shifts`: a
  strict majority of shifts on each axis suffices. If the missing fractions are `ε` and
  `η`, the first-moment factor becomes `2 + ε + η`. This refinement is original to this
  library.
* `Cslib.Circuits.Frontier.OpenBitNetwork.exists_regular_of_terminal_shifts`: the case of
  complete shift families.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Circuits.Frontier.OpenBitNetwork

universe u

variable {K V E L S T : Type} [Fintype V] [Fintype E] [DecidableEq E] [Fintype L] [Fintype S]

/-- Different choices of local tables on one graph route matchings on a common set of
terminals. On a named selection of lanes the matchings realize the prescribed shifts. -/
structure ShiftRoutings [CommSemiring K] (N : OpenBitNetwork K (L ⊕ L) V E)
    (terminal : L ⊕ L → S) (h : ℕ) (shift : T → S → S) where
  /-- Input labels of the selected lanes. -/
  active : (S × Fin h) ↪ L
  /-- Permutation realized on all input labels for each shift. -/
  perm : T → Equiv.Perm L
  /-- Local tables for the chosen permutation. -/
  tables : T → OpenBitNetwork K (L ⊕ L) V E
  /-- All choices use the same internal wires. -/
  graph_eq : ∀ t, (tables t).toMultigraph = N.toMultigraph
  /-- All choices use the same physical attachment for each input and output. -/
  sites_eq : ∀ t, (tables t).site = N.site
  /-- The exterior tensor checks equality along the whole matching. -/
  contraction_eq : ∀ t x, (tables t).contraction x =
    ∏ l, if x (.inl l) = x (.inr (perm t l)) then 1 else 0
  /-- Every selected input starts at its own site. -/
  input_site : ∀ p, terminal (.inl (active p)) = p.1
  /-- The selected outputs end at the sites prescribed by the shift. -/
  output_site : ∀ t p, terminal (.inr (perm t (active p))) = shift t p.1

private theorem ShiftRoutings.expect_le [Field K] [Nonempty S]
    {N : OpenBitNetwork K (L ⊕ L) V E} (place : V ⊕ (L ⊕ L) → S)
    {h : ℕ} [NeZero h] {shift : T → S → S}
    (cert : N.ShiftRoutings (fun l => place (.inr l)) h shift) (t : T)
    {D : Type*} [Fintype D] (R : RotationMap S D)
    (hR : ∀ w : S → S → ℝ, (∀ s s', 0 ≤ w s s') →
      (∑ e, w (place ((N.toMultigraph.withTerminalSpokes N.site).src e))
        (place ((N.toMultigraph.withTerminalSpokes N.site).tgt e))) ≤
        ∑ p : S × D, w p.1 (R.rot p).1)
    {X : Type*} [PseudoMetricSpace X] (hX : PartyTensor.IsPrice K (dist : X → X → ℝ))
    (f : S → X) :
    (𝔼 s, dist (f s) (f (shift t s))) ≤
      (Fintype.card D : ℝ) / h * 𝔼 p : S × D, dist (f p.1) (f (R.rot p).1) := by
  let G := N.toMultigraph.withTerminalSpokes N.site
  have hp := (cert.tables t).sum_price_le_edges_add_spokes (cert.perm t) (cert.contraction_eq t)
    cert.active hX (fun v => f (place (.inl v))) (fun l => f (place (.inr l)))
  have hs : (h : ℝ) * (∑ s, dist (f s) (f (shift t s))) ≤
      ∑ e, dist (f (place (G.src e))) (f (place (G.tgt e))) := by
    simpa only [cert.input_site, cert.output_site, cert.sites_eq,
      congrArg Multigraph.src (cert.graph_eq t), congrArg Multigraph.tgt (cert.graph_eq t),
      Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum,
      G, Multigraph.withTerminalSpokes, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply] using hp
  have bound := hs.trans (hR (fun s s' => dist (f s) (f s')) fun _ _ => dist_nonneg)
  rw [← Fintype.card_mul_expect, ← Fintype.card_mul_expect, Fintype.card_prod, Nat.cast_mul]
    at bound
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast NeZero.pos h)]
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card S : ℝ))).mp
  nlinarith only [bound]

private theorem exists_shift_pair {T : Type*} [Fintype T] [AddGroup T]
    (D : Finset T) (hD : Fintype.card T < 2 * D.card) (δ : T) :
    ∃ a b : D, a.val + b.val = δ := by
  classical
  let f (a : T) := -a + δ
  have hinj : Function.Injective f := fun _ _ h => neg_injective (add_right_cancel h)
  by_contra hn
  have hd : Disjoint D (D.image f) := disjoint_left.mpr fun b hb hb' => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb'
    exact hn ⟨⟨a, ha⟩, ⟨f a, hb⟩, add_neg_cancel_left a δ⟩
  have hc := card_le_univ (D ∪ D.image f)
  rw [card_union_of_disjoint hd, card_image_of_injective _ hinj] at hc
  omega

-- A missing shift uses two good shifts. The intermediate translation is a permutation,
-- so each leg sees uniform starting sites and incurs one copy of the wire budget.
private theorem expect_translate_le_of_majority {S T X : Type*} [Fintype S] [Fintype T]
    [AddGroup T] [PseudoMetricSpace X] (D : Finset T) (hD : Fintype.card T < 2 * D.card)
    (origin : S → T) (move : T → Equiv.Perm S) (step : S → T → S)
    (hmove : ∀ s a b, move (a + b) s = move b (move a s))
    (hstep : ∀ s δ, step s (origin s + δ) = move δ s)
    (f : S → X) {C : ℝ} (h : ∀ δ : D, (𝔼 s, dist (f s) (f (move δ.val s))) ≤ C) :
    (𝔼 s, 𝔼 t, dist (f s) (f (step s t))) ≤
      (1 + ((Fintype.card T - D.card : ℕ) : ℝ) / Fintype.card T) * C := by
  classical
  calc
    _ = 𝔼 s, 𝔼 δ, dist (f s) (f (step s (origin s + δ))) :=
      expect_congr rfl fun s _ => (Fintype.expect_add_left _ _).symm
    _ = 𝔼 δ, 𝔼 s, dist (f s) (f (move δ s)) := by
      simp only [hstep]
      exact expect_comm _ _ _
    _ ≤ 𝔼 δ : T, (C + (if δ ∉ D then (1 : ℝ) else 0) * C) := by
      refine expect_le_expect fun δ _ => ?_
      by_cases hδ : δ ∈ D
      · simp only [hδ, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
        exact h ⟨δ, hδ⟩
      obtain ⟨a, b, hab⟩ := exists_shift_pair D hD δ
      simp only [hδ, not_false_eq_true, ↓reduceIte, one_mul]
      rw [← hab]
      simp only [hmove]
      have htri : (𝔼 s, dist (f s) (f (move b.val (move a.val s)))) ≤
          𝔼 s, (dist (f s) (f (move a.val s)) +
            dist (f (move a.val s)) (f (move b.val (move a.val s)))) :=
        expect_le_expect fun _ _ => dist_triangle _ _ _
      rw [expect_add_distrib] at htri
      refine htri.trans (add_le_add (h a) ?_)
      rw [Fintype.expect_equiv (move a.val) _ (fun s => dist (f s) (f (move b.val s)))
        fun _ => rfl]
      exact h b
    _ = _ := by
      have hmiss : univ.filter (fun δ => δ ∉ D) = Dᶜ := by
        ext δ
        simp only [mem_filter, mem_univ, true_and, mem_compl]
      rw [expect_add_distrib, Fintype.expect_const, ← expect_mul,
        Fintype.expect_eq_sum_div_card, sum_boole, hmiss, card_compl, add_mul, one_mul]

/-- A strict majority of row shifts and a strict majority of column shifts suffice on
arbitrary finite additive groups. Each missing fraction adds its value to the first-moment
factor of two. The same wire and terminal-spoke budget is used on each leg. -/
theorem exists_regular_of_dense_terminal_shifts [Field K] {A B : Type} [Fintype A] [Fintype B]
    [AddGroup A] [AddGroup B] (N : OpenBitNetwork K (L ⊕ L) V E) (hN : N.Trivalent)
    (terminal : L ⊕ L → A × B) (h k : ℕ) [NeZero h]
    (hload : ∀ s, Nat.card {l // terminal l = s} ≤ k)
    (D : Finset B) (U : Finset A)
    (hD : Fintype.card B < 2 * D.card) (hU : Fintype.card A < 2 * U.card)
    (rows : N.ShiftRoutings terminal h fun δ : D => fun s => (s.1, s.2 + δ.val))
    (cols : N.ShiftRoutings terminal h fun δ : U => fun s => (s.1 + δ.val, s.2)) :
    let q := Fintype.card V / Fintype.card (A × B) + 1 + k
    let cost := 2 + ((Fintype.card B - D.card : ℕ) : ℝ) / Fintype.card B +
      ((Fintype.card A - U.card : ℕ) : ℝ) / Fintype.card A
    ∃ R : RotationMap (A × B) (Fin q × Fin 3), ∀ (X : Type u) [PseudoMetricSpace X],
      PartyTensor.IsPrice K (dist : X → X → ℝ) → ∀ f : A × B → X,
      (𝔼 s, 𝔼 t, dist (f s) (f t) ^ 2) ≤
        12 * (cost * ((q : ℝ) * 3 / h)) ^ 2 *
          𝔼 p : (A × B) × (Fin q × Fin 3), dist (f p.1) (f (R.rot p).1) ^ 2 := by
  let q := Fintype.card V / Fintype.card (A × B) + 1 + k
  let : NeZero q := ⟨by positivity⟩
  obtain ⟨place, hfixed, hsite⟩ := exists_balanced_sum_placement (V := V) terminal hload
  have hsites : (fun l => place (.inr l)) = terminal := funext hfixed
  rw [← hsites] at rows cols
  let G := N.toMultigraph.withTerminalSpokes N.site
  obtain ⟨R, hR⟩ := RotationMap.exists_regular_of_fiber_bounds G.src G.tgt place
    hN.withTerminalSpokes hsite
  refine ⟨R, fun X inst hX f => ?_⟩
  apply R.expect_dist_sq_le_of_forall_expect_dist_le (by positivity) _ f
  intro g
  let C := (Fintype.card (Fin q × Fin 3) : ℝ) / h *
    𝔼 p : (A × B) × (Fin q × Fin 3), dist (g p.1) (g (R.rot p).1)
  have hr : (𝔼 s : A × B, 𝔼 v : B, dist (g s) (g (s.1, v))) ≤
      (1 + ((Fintype.card B - D.card : ℕ) : ℝ) / Fintype.card B) * C :=
    expect_translate_le_of_majority D hD Prod.snd
      (fun b => Equiv.prodCongr (Equiv.refl A) (Equiv.addRight b)) (fun s b => (s.1, b))
      (fun ⟨_, _⟩ _ _ => Prod.ext rfl (add_assoc _ _ _).symm) (fun _ _ => rfl) g
      (fun δ => rows.expect_le place δ R hR hX g)
  have hc : (𝔼 s : A × B, 𝔼 u : A, dist (g s) (g (u, s.2))) ≤
      (1 + ((Fintype.card A - U.card : ℕ) : ℝ) / Fintype.card A) * C :=
    expect_translate_le_of_majority U hU Prod.fst
      (fun a => Equiv.prodCongr (Equiv.addRight a) (Equiv.refl B)) (fun s a => (a, s.2))
      (fun ⟨_, _⟩ _ _ => Prod.ext (add_assoc _ _ _).symm rfl) (fun _ _ => rfl) g
      (fun δ => cols.expect_le place δ R hR hX g)
  rw [Fintype.expect_prod_type] at hr hc
  rw [expect_comm (ι := A) (κ := B) univ univ] at hc
  have both := (expect_dist_le_row_add_column fun a b => g (a, b)).trans (add_le_add hr hc)
  have hcost : (1 + ((Fintype.card B - D.card : ℕ) : ℝ) / Fintype.card B) * C +
      (1 + ((Fintype.card A - U.card : ℕ) : ℝ) / Fintype.card A) * C =
      (2 + ((Fintype.card B - D.card : ℕ) : ℝ) / Fintype.card B +
        ((Fintype.card A - U.card : ℕ) : ℝ) / Fintype.card A) * C := by ring
  rw [hcost] at both
  simpa only [C, q, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
    mul_assoc] using both

private def ShiftRoutings.restrict [CommSemiring K] {N : OpenBitNetwork K (L ⊕ L) V E}
    {terminal : L ⊕ L → S} {h : ℕ} {shift : T → S → S}
    (cert : N.ShiftRoutings terminal h shift) (D : Finset T) :
    N.ShiftRoutings terminal h (fun t : D => shift t.val) where
  active := cert.active
  perm t := cert.perm t.val
  tables t := cert.tables t.val
  graph_eq t := cert.graph_eq t.val
  sites_eq t := cert.sites_eq t.val
  contraction_eq t := cert.contraction_eq t.val
  input_site := cert.input_site
  output_site t := cert.output_site t.val

/-- A trivalent network that routes all row and column shifts on selected lanes gives a
regular graph on the rectangle. Its squared-distance inequality holds in every spectral
target. Only exterior terminals have prescribed sites. The interior vertices fit in at
most `|V| / |A × B| + 1` additional slots per site. -/
theorem exists_regular_of_terminal_shifts [Field K] {A B : Type} [Fintype A] [Fintype B]
    [AddGroup A] [AddGroup B] (N : OpenBitNetwork K (L ⊕ L) V E) (hN : N.Trivalent)
    (terminal : L ⊕ L → A × B) (h k : ℕ) [NeZero h]
    (hload : ∀ s, Nat.card {l // terminal l = s} ≤ k)
    (rows : N.ShiftRoutings terminal h fun δ : B => fun s => (s.1, s.2 + δ))
    (cols : N.ShiftRoutings terminal h fun δ : A => fun s => (s.1 + δ, s.2)) :
    let q := Fintype.card V / Fintype.card (A × B) + 1 + k
    ∃ R : RotationMap (A × B) (Fin q × Fin 3), ∀ (X : Type u) [PseudoMetricSpace X],
      PartyTensor.IsPrice K (dist : X → X → ℝ) → ∀ f : A × B → X,
      (𝔼 s, 𝔼 t, dist (f s) (f t) ^ 2) ≤
        12 * (2 * ((q : ℝ) * 3 / h)) ^ 2 *
          𝔼 p : (A × B) × (Fin q × Fin 3), dist (f p.1) (f (R.rot p).1) ^ 2 := by
  have hB : Fintype.card B < 2 * (univ : Finset B).card :=
    card_univ (α := B) ▸ lt_mul_of_one_lt_left Fintype.card_pos one_lt_two
  have hA : Fintype.card A < 2 * (univ : Finset A).card :=
    card_univ (α := A) ▸ lt_mul_of_one_lt_left Fintype.card_pos one_lt_two
  simpa only [card_univ, Nat.sub_self, Nat.cast_zero, zero_div, add_zero]
    using N.exists_regular_of_dense_terminal_shifts hN terminal h k hload univ univ hB hA
      (rows.restrict univ) (cols.restrict univ)

-- Concrete strict-majority regime (`D = {0, 1} ⊂ Fin 3`, missing shift `2`, factor `4 / 3`)
-- and half-density sharpness boundary (`D = {0, 2} ⊂ Fin 4`, where `1 ∉ D + D`).
private example :
    let D : Finset (Fin 3) := {0, 1}
    let f : Fin 3 → ℝ := fun i => if i = 0 then 0 else 1
    D ≠ univ ∧ (𝔼 s : Fin 3, 𝔼 t : Fin 3, dist (f s) (f t)) ≤ (4 / 3 : ℝ) * (2 / 3) := by
  refine ⟨by decide, ?_⟩
  have h := expect_translate_le_of_majority ({0, 1} : Finset (Fin 3)) (by decide) id Equiv.addRight
    (fun _ t => t) (fun _ _ _ => (add_assoc _ _ _).symm) (fun _ _ => rfl)
    (fun i : Fin 3 => if i = 0 then (0 : ℝ) else 1) (C := 2 / 3) (fun ⟨δ, hδ⟩ => by
      fin_cases hδ <;> norm_num [Fintype.expect_eq_sum_div_card, Fin.sum_univ_three])
  refine h.trans_eq ?_
  norm_num [Fintype.card_fin]

private example :
    let D : Finset (Fin 4) := {0, 2}
    2 * D.card = Fintype.card (Fin 4) ∧ ∀ a ∈ D, ∀ b ∈ D, a + b ≠ 1 := by
  decide

end Cslib.Circuits.Frontier.OpenBitNetwork
