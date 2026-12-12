/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.Rectangle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Correlation of one circuit with a quadratic form

Two partitions of the inputs of a circuit with one output into rectangle classes bound its
correlation with a quadratic form `S` over `𝔽₂`
(`Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le`):

* **unread inputs** (`sq_correlation_quadForm_mul_le_of_unread`): if the circuit does not read the
  inputs in `D`, the inputs it accepts and those it rejects are rectangles for the cut `D`, so
  `correlation² · 2^{ρ(D)} ≤ 2`;
* **the frontier of a layout** (`sq_correlation_quadForm_mul_le_of_layout`): the inputs that the
  circuit accepts are the accepted inputs of an unambiguous read-once branching program, that of
  its constraint network along a layout (`Cslib.Circuits.Frontier.Network.branchingProgram`). The
  inputs whose accepting paths share a state at layer `t` form a rectangle for the cut of the inputs
  read by the first `t` vertices (`ReadOnceNBP.Unambiguous.peers_eq_rectangle`), and the states are
  values on the frontier, at most `2 ^ |frontier|` of them (`Network.ncard_image_path_le`). With
  the rejected inputs likewise, `correlation² · 2^{ρ(X)} ≤ 2 · 2^{|frontier|}`.

Here `ρ` is the cut rank of the polar matrix `Q + Qᵀ`. If every set of `⌊n/2⌋` coordinates has cut
rank at least `⌊n/2⌋ - e`, then smaller sets `D` have cut rank at least `|D| - e`
(`ncard_le_cutRank_add_of_bisection`), and since a circuit of fan-in two reads its inputs one at a
time along a layout (`Network.exists_ncard_readIn_initial_eq`), some layer has read exactly
`⌊n/2⌋` of them. This gives the finite bounds `correlation² ≤ 2^{1 + e - k}` for a circuit leaving
`k ≤ ⌊n/2⌋` inputs unread (`sq_correlation_quadForm_le_of_unread`) and
`correlation² ≤ 2^{1 + w + e - ⌊n/2⌋}` for a layout of width `w`
(`sq_correlation_quadForm_le_of_layout`).

## Main results

* `Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le_of_unread`,
  `Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le_of_layout`: rectangle classes of a
  circuit.
* `Cslib.Circuits.Frontier.sq_correlation_quadForm_le_of_unread`,
  `Cslib.Circuits.Frontier.sq_correlation_quadForm_le_of_layout`: the finite bounds under a
  bisection hypothesis on the cut ranks.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix

/-! ### Rectangle classes of a circuit -/

section Circuit

variable {σ : Signature} {n : ℕ} (I : Interpretation σ Bool) (Acc : Set Bool)
  (c : Circuit σ n 1)

/-- A target depending only on the coordinates outside `D` and its complement give two
rectangles across `D`, independently of how the target is computed. -/
theorem sq_correlation_quadForm_mul_le_of_dependsOn (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (T : Set (Fin n → Bool)) {D : Set (Fin n)} (hdep : DependsOn (· ∈ T) Dᶜ) :
    correlation {x | BitString.quadForm Q x} T ^ 2 * 2 ^ (Q + Qᵀ).cutRank D ≤ 2 := by
  classical
  have hdep' : DependsOn (· ∈ Tᶜ) Dᶜ := fun x y hxy => congrArg Not (hdep hxy)
  refine (sq_correlation_quadForm_mul_le Q T (fun x => decide (x ∈ T)) D
    (fun x y h => by simpa using h) fun x => ?_).trans ?_
  · by_cases hx : x ∈ T
    · exact ⟨univ, Dᶜ.domRestrict '' T, (Set.ext fun y => by
        by_cases hy : y ∈ T <;> simp [hx, hy]).trans (eq_rectangle_of_dependsOn hdep)⟩
    · exact ⟨univ, Dᶜ.domRestrict '' Tᶜ, (Set.ext fun y => by
        by_cases hy : y ∈ T <;> simp [hx, hy]).trans (eq_rectangle_of_dependsOn hdep')⟩
  · have := ncard_le_card (range fun x => decide (x ∈ T))
    rw [Nat.card_eq_fintype_card, Fintype.card_bool] at this
    exact_mod_cast this

/-- **Unread inputs.** If a circuit does not read the inputs in `D`, the inputs it accepts and those
it rejects are rectangles for the cut `D`, so its correlation with the quadratic form of `Q`
satisfies `correlation² · 2^{ρ(D)} ≤ 2`, where `ρ` is the cut rank of `Q + Qᵀ`. -/
theorem sq_correlation_quadForm_mul_le_of_unread (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    {D : Set (Fin n)} (hD : D ⊆ (Compiler.network c I fun _ => Acc).readᶜ) :
    correlation {x | BitString.quadForm Q x} {x | c.eval I x 0 ∈ Acc} ^ 2 *
      2 ^ (Q + Qᵀ).cutRank D ≤ 2 := by
  apply sq_correlation_quadForm_mul_le_of_dependsOn
  have h := (Compiler.network c I fun _ => Acc).dependsOn_read
  rw [accepted_network_eq_eval] at h
  exact h.mono (subset_compl_comm.mp hD)

/-- A rectangle for a cut is a rectangle for any equal cut. -/
private theorem exists_rectangle_eq {Y X : Set (Fin n)} (h : Y = X) (A : Set (Y → Bool))
    (B : Set (↥Yᶜ → Bool)) :
    ∃ (A' : Set (X → Bool)) (B' : Set (↥Xᶜ → Bool)), rectangle Y A B = rectangle X A' B' := by
  subst h
  exact ⟨A, B, rfl⟩

/-- **Pair of unambiguous branching programs.** If unambiguous read-once branching programs `P₁`
and `P₀` accept `T` and `Tᶜ` with the same revealed set `X` at layer `t`, then pairing the
membership bit with the layer-`t` state partitions the inputs into rectangles for `X`, so
`correlation² · 2^{ρ(X)} ≤ |path₁(T)| + |path₀(Tᶜ)|`. -/
theorem sq_correlation_quadForm_mul_le_of_branchingPrograms {M : Type*}
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (T : Set (Fin n → Bool))
    (P₁ P₀ : ReadOnceNBP (Fin n) Bool M) (hP₁ : P₁.Unambiguous) (hP₀ : P₀.Unambiguous)
    (hT₁ : P₁.accepted = T) (hT₀ : P₀.accepted = Tᶜ) {t : ℕ}
    (ht₁ : t ≤ P₁.length) (ht₀ : t ≤ P₀.length) {X : Set (Fin n)}
    (hX₁ : P₁.revealed t = X) (hX₀ : P₀.revealed t = X) :
    correlation {x | BitString.quadForm Q x} T ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
      (((fun x => P₁.path x t) '' P₁.accepted).ncard +
        ((fun x => P₀.path x t) '' P₀.accepted).ncard : ℕ) := by
  classical
  let msg : (Fin n → Bool) → Bool × M := fun x =>
    if x ∈ T then (true, P₁.path x t) else (false, P₀.path x t)
  have hclass₁ {x : Fin n → Bool} (hx : x ∈ T) : {y | msg y = msg x} = P₁.sweep.peers t x := by
    ext y
    rw [mem_ofPred_eq, ReadOnceNBP.mem_peers_sweep, hT₁]
    by_cases hy : y ∈ T <;> simp [msg, hx, hy]
  have hclass₀ {x : Fin n → Bool} (hx : x ∉ T) : {y | msg y = msg x} = P₀.sweep.peers t x := by
    ext y
    rw [mem_ofPred_eq, ReadOnceNBP.mem_peers_sweep, hT₀]
    by_cases hy : y ∈ T <;> simp [msg, hx, hy]
  refine (sq_correlation_quadForm_mul_le Q T msg X
    (fun x y h => by by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp_all [msg])
    fun x => ?_).trans ?_
  · by_cases hx : x ∈ T
    · rw [hclass₁ hx, hP₁.peers_eq_rectangle ht₁ x]
      exact exists_rectangle_eq hX₁ _ _
    · rw [hclass₀ hx, hP₀.peers_eq_rectangle ht₀ x]
      exact exists_rectangle_eq hX₀ _ _
  · have hrange : range msg ⊆ Prod.mk true '' ((fun x => P₁.path x t) '' P₁.accepted) ∪
        Prod.mk false '' ((fun x => P₀.path x t) '' P₀.accepted) := by
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ T
      · exact Or.inl ⟨_, ⟨x, hT₁.symm ▸ hx, rfl⟩, by simp [msg, hx]⟩
      · exact Or.inr ⟨_, ⟨x, hT₀.symm ▸ hx, rfl⟩, by simp [msg, hx]⟩
    have hfin₁ : ((fun x => P₁.path x t) '' P₁.accepted).Finite := toFinite _
    have hfin₀ : ((fun x => P₀.path x t) '' P₀.accepted).Finite := toFinite _
    have hcount : (range msg).ncard ≤ ((fun x => P₁.path x t) '' P₁.accepted).ncard +
        ((fun x => P₀.path x t) '' P₀.accepted).ncard :=
      ((ncard_le_ncard hrange ((hfin₁.image _).union (hfin₀.image _))).trans
        (ncard_union_le _ _)).trans
        (Nat.add_le_add (ncard_image_le hfin₁) (ncard_image_le hfin₀))
    exact_mod_cast hcount

/-- **Frontier classes.** Along a layout of the graph of a circuit, the inputs with a given output
and a given state at layer `t ≤ |V|` of the branching program form a rectangle for the cut `X` of
the inputs read by the first `t` vertices. So the correlation of the circuit with the quadratic
form of `Q` satisfies `correlation² · 2^{ρ(X)} ≤ 2 · 2^{|frontier t|}`, where `ρ` is the cut rank
of `Q + Qᵀ`. -/
theorem sq_correlation_quadForm_mul_le_of_layout (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (π : Layout (Compiler.Vertex c)) {t : ℕ} (ht : t ≤ Nat.card (Compiler.Vertex c)) :
    correlation {x | BitString.quadForm Q x} {x | c.eval I x 0 ∈ Acc} ^ 2 *
        2 ^ (Q + Qᵀ).cutRank ((Compiler.network c I fun _ => Acc).readIn (π.initial t)) ≤
      2 * 2 ^ ((Compiler.graph c).frontier π t).ncard := by
  set N₁ := Compiler.network c I fun _ => Acc
  set N₀ := Compiler.network c I fun _ => Accᶜ
  set P₁ := N₁.branchingProgram π
  set P₀ := N₀.branchingProgram π
  have h1 := sq_correlation_quadForm_mul_le_of_branchingPrograms Q {x | c.eval I x 0 ∈ Acc} P₁ P₀
    (Compiler.unambiguous_branchingProgram π) (Compiler.unambiguous_branchingProgram π)
    (by rw [Network.accepted_branchingProgram, accepted_network_eq_eval])
    (by rw [Network.accepted_branchingProgram, accepted_network_eq_eval]; rfl)
    (Nat.le_succ_of_le ht) (Nat.le_succ_of_le ht) (ite_eq_left ht) (ite_eq_left ht)
  have hc (A : Set Bool) :
      ((fun x => ((Compiler.network c I fun _ => A).branchingProgram π).path x t) ''
          ((Compiler.network c I fun _ => A).branchingProgram π).accepted).ncard ≤
        2 ^ ((Compiler.graph c).frontier π t).ncard := by
    rw [Network.accepted_branchingProgram]
    have := (Compiler.network c I fun _ => A).ncard_image_path_le π ht
    rwa [Nat.card_eq_fintype_card, Fintype.card_bool] at this
  refine h1.trans ?_
  exact_mod_cast (Nat.add_le_add (hc Acc) (hc Accᶜ)).trans_eq (two_mul _).symm

/-! ### Finite bounds under a bisection hypothesis -/

/-- **Small sets have large cut rank.** If every set of `⌊n/2⌋` coordinates has cut rank at least
`⌊n/2⌋ - e`, every set `D` of at most `⌊n/2⌋` coordinates has cut rank at least `|D| - e`. -/
theorem ncard_le_cutRank_add_of_bisection {M : Matrix (Fin n) (Fin n) (ZMod 2)} {e : ℝ}
    (hM : ∀ U : Set (Fin n), U.ncard = n / 2 → ((n / 2 : ℕ) : ℝ) ≤ M.cutRank U + e)
    {D : Set (Fin n)} (hD : D.ncard ≤ n / 2) : (D.ncard : ℝ) ≤ M.cutRank D + e := by
  obtain ⟨U, hDU, -, hU⟩ := exists_subsuperset_card_eq (subset_univ D) hD
    (by rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
  have h₁ := M.ncard_add_cutRank_le_of_subset hDU
  rw [hU] at h₁
  cast_linarith [h₁, hM U hU]

/-- A bound `y · 2^ρ ≤ 2 · 2^m` with `ρ ≥ r` gives `y ≤ 2^{1 + m - r}` in real exponents. -/
theorem le_rpow_of_mul_two_pow_le {y : ℝ} {ρ m : ℕ} {r : ℝ} (hy : y * 2 ^ ρ ≤ 2 * 2 ^ m)
    (hr : r ≤ ρ) : y ≤ (2 : ℝ) ^ (1 + m - r) := by
  rcases le_or_gt y 0 with hy0 | hy0
  · exact hy0.trans (by positivity)
  · real_log [hy, hr]

/-- **Unread inputs, finite form.** If every set of `⌊n/2⌋` coordinates has cut rank at least
`⌊n/2⌋ - e` in `Q + Qᵀ`, a circuit that leaves at least `k ≤ ⌊n/2⌋` inputs unread has
`correlation² ≤ 2^{1 + e - k}` with the quadratic form of `Q`. -/
theorem sq_correlation_quadForm_le_of_unread (Q : Matrix (Fin n) (Fin n) (ZMod 2)) {e : ℝ}
    (hQ : ∀ U : Set (Fin n), U.ncard = n / 2 → ((n / 2 : ℕ) : ℝ) ≤ (Q + Qᵀ).cutRank U + e)
    {k : ℕ} (hk : k ≤ n / 2) (hkd : k ≤ (Compiler.network c I fun _ => Acc).readᶜ.ncard) :
    correlation {x | BitString.quadForm Q x} {x | c.eval I x 0 ∈ Acc} ^ 2 ≤
      (2 : ℝ) ^ (1 + e - k) := by
  obtain ⟨D, hD, hDk⟩ := exists_subset_card_eq hkd
  have hρ := ncard_le_cutRank_add_of_bisection hQ (D := D) (by omega)
  have H := sq_correlation_quadForm_mul_le_of_unread I Acc c Q hD
  have H' : correlation {x | BitString.quadForm Q x} {x | c.eval I x 0 ∈ Acc} ^ 2 *
      2 ^ (Q + Qᵀ).cutRank D ≤ 2 * 2 ^ (0 : ℕ) := by simpa using H
  have := le_rpow_of_mul_two_pow_le H' (r := k - e) (by rw [hDk] at hρ; linarith)
  convert this using 2
  push_cast
  ring

/-- **The frontier bound, finite form.** If every set of `⌊n/2⌋` coordinates has cut rank at least
`⌊n/2⌋ - e` in `Q + Qᵀ`, a circuit that reads at least `⌊n/2⌋` inputs, whose graph has a layout of
width at most `w`, has `correlation² ≤ 2^{1 + w + e - ⌊n/2⌋}` with the quadratic form of `Q`. -/
theorem sq_correlation_quadForm_le_of_layout (Q : Matrix (Fin n) (Fin n) (ZMod 2)) {e : ℝ}
    (hQ : ∀ U : Set (Fin n), U.ncard = n / 2 → ((n / 2 : ℕ) : ℝ) ≤ (Q + Qᵀ).cutRank U + e)
    (π : Layout (Compiler.Vertex c)) {w : ℕ} (hw : (Compiler.graph c).width π ≤ w)
    (hread : n / 2 ≤ (Compiler.network c I fun _ => Acc).read.ncard) :
    correlation {x | BitString.quadForm Q x} {x | c.eval I x 0 ∈ Acc} ^ 2 ≤
      (2 : ℝ) ^ (1 + w + e - (n / 2 : ℕ)) := by
  obtain ⟨t, ht, hX⟩ := (Compiler.network c I fun _ => Acc).exists_ncard_readIn_initial_eq π
    (Compiler.ncard_readAt_le I _) hread
  have H := sq_correlation_quadForm_mul_le_of_layout I Acc c Q π ht
  have H' : correlation {x | BitString.quadForm Q x} {x | c.eval I x 0 ∈ Acc} ^ 2 *
      2 ^ (Q + Qᵀ).cutRank ((Compiler.network c I fun _ => Acc).readIn (π.initial t)) ≤
        2 * 2 ^ w :=
    H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (((Compiler.graph c).ncard_frontier_le_width π t).trans hw)) (by norm_num))
  have := le_rpow_of_mul_two_pow_le H' (r := (n / 2 : ℕ) - e) (by linarith [hQ _ hX])
  convert this using 2
  ring

end Circuit

end Cslib.Circuits.Frontier
