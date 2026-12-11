/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.Tseitin
import CslibFrontier.Foundations.BooleanAnalysis.EdgeIsoperimetry
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Exponential Resolution Lower Bound for Hypercube Tseitin Formulas

Constructs the explicit `d`-dimensional Boolean hypercube multigraph `hypercubeEnds d` on
`Fin d → Bool` with `d * 2 ^ (d - 1)` edges and single-charged Tseitin CNF `hypercubeTseitin d`
(`Cslib.Logic.PL.CNF.tseitinFormula`), deriving unconditional exponential Resolution width and size
lower bounds by combining the Hamming-cube edge-isoperimetric inequality
(`Cslib.BitString.sum_card_filter_update_mem_le`) with Ben-Sasson–Wigderson's Tseitin framework
(`Cslib.Logic.PL.Tseitin.exp_le_of_refutableInSize`) [BenSassonWigderson2001] [Tseitin1983]:

1. **Hypercube cut isoperimetry (`card_edgeCut_hypercubeEnds_ge`):** every subset `S` of `Q_d` with
   `1 ≤ #S ≤ 2 ^ (d - 1)` has `#(edgeCut (hypercubeEnds d) S) ≥ #S`.
2. **Connectivity and balanced expansion (`connected_hypercubeEnds`,
   `two_pow_le_three_mul_minBalancedCut_hypercubeEnds`):** `Q_d` is connected for all `d ≥ 1` and
   satisfies `2 ^ d ≤ 3 * minBalancedCut (hypercubeEnds d)`.
3. **Constructive exponential Resolution lower bound (`hypercubeTseitin_not_satisfiable`,
   `hypercubeTseitin_width_ge`, `hypercubeTseitin_size_ge`):** for every `d ≥ 6`,
   `hypercubeTseitin d` is unsatisfiable on `d * 2 ^ (d - 1)` variables with at most `2 ^ (2 * d)`
   clauses of width `≤ d`, requires Resolution width `≥ 2 ^ d / 3`, and requires Resolution size
   `≥ exp (2 ^ d / (183 * d))`.

## Main definitions

* `Cslib.Logic.PL.HypercubeTseitin.HypercubeEdge`: undirected edges of the `d`-cube `Q_d`.
* `Cslib.Logic.PL.HypercubeTseitin.hypercubeEnds`: endpoint map
  `HypercubeEdge d → Sym2 (Fin d → Bool)`.
* `Cslib.Logic.PL.HypercubeTseitin.hypercubeCharge`: single odd charge at `0^d`.
* `Cslib.Logic.PL.HypercubeTseitin.hypercubeTseitin`: explicit hypercube Tseitin CNF `H_d`.

## Main results

* `Cslib.Logic.PL.HypercubeTseitin.card_hypercubeEdge`: `|HypercubeEdge d| = d * 2 ^ (d - 1)`.
* `Cslib.Logic.PL.HypercubeTseitin.connected_hypercubeEnds`: connectivity of `Q_d`.
* `Cslib.Logic.PL.HypercubeTseitin.two_pow_le_three_mul_minBalancedCut_hypercubeEnds`: balanced cut
  lower bound `2 ^ d ≤ 3 * e(Q_d)`.
* `Cslib.Logic.PL.HypercubeTseitin.hypercubeTseitin_not_satisfiable`: unsatisfiability of `H_d`.
* `Cslib.Logic.PL.HypercubeTseitin.hypercubeTseitin_width_ge`,
  `Cslib.Logic.PL.HypercubeTseitin.hypercubeTseitin_size_ge`: explicit exponential Resolution width
  and size lower bounds for `H_d` (`d ≥ 6`).

## References

* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

public section

namespace Cslib.Logic.PL.HypercubeTseitin

open Cslib Cslib.BitString Cslib.Logic.PL Finset Function

/-- Undirected edges of the `d`-dimensional Boolean hypercube `Q_d`, represented canonically by
pairs `(x, i)` where `x i = false` (linking `x` and `update x i true`). -/
abbrev HypercubeEdge (d : ℕ) : Type :=
  {p : (Fin d → Bool) × Fin d // p.1 p.2 = false}

/-- Endpoint map of the `d`-dimensional hypercube multigraph. -/
@[expose] def hypercubeEnds (d : ℕ) (e : HypercubeEdge d) : Sym2 (Fin d → Bool) :=
  s(e.val.1, update e.val.1 e.val.2 true)

/-- Single odd vertex charge on `Q_d`: `true` at `0^d`, `false` elsewhere. -/
@[expose] def hypercubeCharge (d : ℕ) (v : Fin d → Bool) : Bool :=
  decide (v = fun _ => false)

/-- Explicit hypercube Tseitin CNF `H_d`. -/
@[expose] noncomputable def hypercubeTseitin (d : ℕ) : CNF (HypercubeEdge d) :=
  CNF.tseitinFormula (hypercubeEnds d) (hypercubeCharge d)

/-- `Q_d` has `d * 2 ^ (d - 1)` edges (`2 * |E(Q_d)| = d * 2 ^ d`). -/
theorem two_mul_card_hypercubeEdge (d : ℕ) :
    2 * Fintype.card (HypercubeEdge d) = d * 2 ^ d := by
  let flip : {p : (Fin d → Bool) × Fin d // p.1 p.2 = false} ≃
      {p : (Fin d → Bool) × Fin d // p.1 p.2 = true} :=
    { toFun := fun e => ⟨(update e.val.1 e.val.2 true, e.val.2), by simp⟩
      invFun := fun e => ⟨(update e.val.1 e.val.2 false, e.val.2), by simp⟩
      left_inv := fun ⟨⟨x, i⟩, hx⟩ => Subtype.ext <| Prod.ext (funext fun j => by
        dsimp only at hx ⊢; by_cases h : j = i
        · rw [h]; simpa using hx.symm
        · simp [h]) rfl
      right_inv := fun ⟨⟨x, i⟩, hx⟩ => Subtype.ext <| Prod.ext (funext fun j => by
        dsimp only at hx ⊢; by_cases h : j = i
        · rw [h]; simpa using hx.symm
        · simp [h]) rfl }
  have hpart : Fintype.card (HypercubeEdge d) +
      Fintype.card {p : (Fin d → Bool) × Fin d // p.1 p.2 = true} =
      Fintype.card ((Fin d → Bool) × Fin d) := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hneg : (univ.filter fun p : (Fin d → Bool) × Fin d => p.1 p.2 = true) =
        univ.filter fun p : (Fin d → Bool) × Fin d => ¬ p.1 p.2 = false := by ext p; simp
    rw [hneg, card_filter_add_card_filter_not, card_univ]
  have htot : Fintype.card ((Fin d → Bool) × Fin d) = d * 2 ^ d := by
    simp [Fintype.card_prod, mul_comm]
  have heq : Fintype.card (HypercubeEdge d) =
      Fintype.card {p : (Fin d → Bool) × Fin d // p.1 p.2 = true} := Fintype.card_congr flip
  omega

/-- Exact edge count `|HypercubeEdge d| = d * 2 ^ (d - 1)` for `d ≥ 1`. -/
theorem card_hypercubeEdge {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (HypercubeEdge d) = d * 2 ^ (d - 1) := by
  have h := two_mul_card_hypercubeEdge d
  have hpow : d * 2 ^ d = 2 * (d * 2 ^ (d - 1)) := by
    cases d with | zero => omega | succ d => simp only [Nat.add_sub_cancel, pow_succ]; ring
  omega

/-- Every vertex of `Q_d` has exactly `d` incident edges. -/
theorem card_incidence_hypercubeEnds (d : ℕ) (v : Fin d → Bool) :
    #(Multigraph.incidence (hypercubeEnds d) v) = d := by
  refine (Finset.card_bij
    (fun (e : HypercubeEdge d) _ => e.val.2)
    (fun _ _ => mem_univ _)
    (fun e₁ h₁ e₂ h₂ hij => ?_)
    (fun i _ => ?_)).trans (by simp)
  · have hv1 : v = e₁.val.1 ∨ v = update e₁.val.1 e₁.val.2 true := by
      simpa [hypercubeEnds] using (Multigraph.mem_incidence.1 h₁).1
    have hv2 : v = e₂.val.1 ∨ v = update e₂.val.1 e₂.val.2 true := by
      simpa [hypercubeEnds] using (Multigraph.mem_incidence.1 h₂).1
    apply Subtype.ext; apply Prod.ext _ hij
    funext j
    by_cases hj : j = e₁.val.2
    · subst hj; rw [e₁.property, hij, e₂.property]
    · have h1j : v j = e₁.val.1 j := by rcases hv1 with rfl | rfl <;> simp [hj]
      have h2j : v j = e₂.val.1 j := by rcases hv2 with rfl | rfl <;> simp [← hij, hj]
      exact h1j.symm.trans h2j
  · refine ⟨⟨(update v i false, i), by simp⟩, Multigraph.mem_incidence.2 ⟨?_, ?_⟩, rfl⟩
    · simp only [hypercubeEnds, Sym2.mem_iff]
      cases hv : v i
      · left; exact funext fun j => by by_cases h : j = i <;> simp [h, hv]
      · right; exact funext fun j => by by_cases h : j = i <;> simp [h, hv]
    · simp only [hypercubeEnds, Sym2.mk_isDiag_iff]
      intro h; have := congrFun h i; simp at this

private lemma card_edgeCut_hypercubeEnds_eq (d : ℕ) (S : Finset (Fin d → Bool)) :
    #(Multigraph.edgeCut (hypercubeEnds d) S) =
      ∑ x ∈ S, #{i : Fin d | update x i (!x i) ∉ S} := by
  classical
  let T : Finset ((_ : Fin d → Bool) × Fin d) :=
    S.sigma fun x => univ.filter fun i : Fin d => update x i (!x i) ∉ S
  rw [show ∑ x ∈ S, #{i : Fin d | update x i (!x i) ∉ S} = #T from (Finset.card_sigma _ _).symm]
  refine Finset.card_bij
    (fun (e : HypercubeEdge d) _ =>
      if e.val.1 ∈ S then ⟨e.val.1, e.val.2⟩ else ⟨update e.val.1 e.val.2 true, e.val.2⟩)
    (fun e he => ?_) (fun e₁ _ e₂ _ heq => ?_) (fun p hp => ?_)
  · obtain ⟨v, hv, w, hw, hvw⟩ := Multigraph.mem_edgeCut.1 he
    rw [mem_compl] at hw
    simp only [hypercubeEnds, Sym2.eq_iff] at hvw
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [hv, ↓reduceIte, T, mem_sigma, mem_filter, mem_univ, true_and]
      simpa [e.property] using hw
    · have hnot : e.val.1 ∉ S := hw
      simp only [hnot, ↓reduceIte, T, mem_sigma, mem_filter, mem_univ, true_and]
      refine ⟨hv, ?_⟩
      have hupd : update (update e.val.1 e.val.2 true) e.val.2
          (!(update e.val.1 e.val.2 true) e.val.2) = e.val.1 := funext fun j => by
        by_cases h : j = e.val.2 <;> simp [h, e.property]
      rwa [hupd]
  · have hi : e₁.val.2 = e₂.val.2 := by
      have := congrArg Sigma.snd heq; split_ifs at this <;> exact this
    have hx : e₁.val.1 = e₂.val.1 := by
      have := congrArg Sigma.fst heq
      split_ifs at this with h1 h2
      · exact this
      · exfalso
        have h := congrFun this e₁.val.2
        simp only [hi, Function.update_self] at h
        rw [← hi, e₁.property] at h; exact Bool.false_ne_true h
      · exfalso
        have h := congrFun this e₂.val.2
        simp only [← hi, Function.update_self] at h
        rw [hi, e₂.property] at h; cases h
      · funext j; by_cases hj : j = e₁.val.2
        · subst hj; rw [e₁.property, hi, e₂.property]
        · have h := congrFun this j
          simpa [hj, ← hi] using h
    exact Subtype.ext (Prod.ext hx hi)
  · rcases p with ⟨x, i⟩
    simp only [T, mem_sigma, mem_filter, mem_univ, true_and] at hp
    obtain ⟨hxS, hnotS⟩ := hp
    refine ⟨⟨(update x i false, i), by simp⟩, ?_⟩
    cases hxi : x i
    · have h1 : update x i false = x := funext fun j => by by_cases h : j = i <;> simp [h, hxi]
      exact ⟨Multigraph.mem_edgeCut.2 ⟨x, hxS, update x i (!x i), mem_compl.2 hnotS,
        by simp [hypercubeEnds, h1, hxi]⟩, by simp [h1, hxS]⟩
    · have h2 : update (update x i false) i true = x :=
        funext fun j => by by_cases h : j = i <;> simp [h, hxi]
      have hnot : update x i false ∉ S := by
        rwa [show update x i false = update x i (!x i) by simp [hxi]]
      refine ⟨Multigraph.mem_edgeCut.2 ⟨x, hxS, update x i (!x i), mem_compl.2 hnotS, ?_⟩,
        by simp [hnot, h2]⟩
      simp only [hypercubeEnds, h2, hxi, Bool.not_true, Sym2.eq_swap]

/-- **Hypercube edge-isoperimetric cut bound:** every subset `S ⊆ Q_d` with `1 ≤ #S ≤ 2 ^ (d - 1)`
has at least `#S` boundary edges. -/
theorem card_edgeCut_hypercubeEnds_ge {d : ℕ} (hd : 1 ≤ d) {S : Finset (Fin d → Bool)}
    (hne : 1 ≤ #S) (hle : #S ≤ 2 ^ (d - 1)) :
    #S ≤ #(Multigraph.edgeCut (hypercubeEnds d) S) := by
  have hisop := Cslib.BitString.sum_card_filter_update_mem_le S
  have hsum_add : ∑ x ∈ S, ((#{i : Fin d | update x i (!x i) ∈ S} : ℝ) +
      (#{i : Fin d | update x i (!x i) ∉ S} : ℝ)) = (#S : ℝ) * (d : ℝ) := by
    have hpt : ∀ x ∈ S, (#{i : Fin d | update x i (!x i) ∈ S} : ℝ) +
        (#{i : Fin d | update x i (!x i) ∉ S} : ℝ) = (d : ℝ) := fun x _ => by
      exact_mod_cast (by
        rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin] :
        #{i : Fin d | update x i (!x i) ∈ S} + #{i : Fin d | update x i (!x i) ∉ S} = d)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  have hcutR : (#(Multigraph.edgeCut (hypercubeEnds d) S) : ℝ) =
      ∑ x ∈ S, (#{i : Fin d | update x i (!x i) ∉ S} : ℝ) := by
    rw [card_edgeCut_hypercubeEnds_eq, Nat.cast_sum]
  have hlog : Real.logb 2 (#S : ℝ) ≤ (d - 1 : ℕ) := by
    have hSpos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hne
    have hSle : (#S : ℝ) ≤ (2 : ℝ) ^ (d - 1 : ℕ) := by exact_mod_cast hle
    calc Real.logb 2 (#S : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (d - 1 : ℕ)) :=
          Real.logb_le_logb_of_le one_lt_two hSpos hSle
      _ = (d - 1 : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hsub : (#S : ℝ) * (d : ℝ) - (#S : ℝ) * Real.logb 2 (#S : ℝ) ≤
      (#(Multigraph.edgeCut (hypercubeEnds d) S) : ℝ) := by
    rw [Finset.sum_add_distrib] at hsum_add; linarith
  have hreal : (#S : ℝ) ≤ (#(Multigraph.edgeCut (hypercubeEnds d) S) : ℝ) := by
    cast_nlinarith [Nat.sub_add_cancel hd]
  exact_mod_cast hreal

/-- The `d`-dimensional hypercube `Q_d` is connected for every `d ≥ 1`. -/
theorem connected_hypercubeEnds {d : ℕ} (hd : 1 ≤ d) :
    (Multigraph.toSimpleGraph (hypercubeEnds d)).Connected := by
  rw [Multigraph.connected_toSimpleGraph_iff]
  refine ⟨⟨fun _ => false⟩, fun S hSne hSuniv => ?_⟩
  have htot : #S + #Sᶜ = 2 ^ d := by
    have := card_add_card_compl S
    simp [Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    cases d with | zero => omega | succ d => rw [pow_succ']; rfl
  have hcne : 1 ≤ #Sᶜ := by
    have : #S < 2 ^ d := by
      have hlt : #S < #(univ : Finset (Fin d → Bool)) :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ S, hSuniv⟩)
      simpa using hlt
    omega
  by_cases hle : #S ≤ 2 ^ (d - 1)
  · exact card_pos.1
      ((card_pos.2 hSne).trans_le (card_edgeCut_hypercubeEnds_ge hd (card_pos.2 hSne) hle))
  · have hcle : #Sᶜ ≤ 2 ^ (d - 1) := by omega
    rw [← Multigraph.edgeCut_compl]
    exact card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (hcne.trans (card_edgeCut_hypercubeEnds_ge hd hcne hcle)))

/-- Balanced edge expansion of `Q_d`: `2 ^ d ≤ 3 * minBalancedCut (hypercubeEnds d)` for `d ≥ 1`. -/
theorem two_pow_le_three_mul_minBalancedCut_hypercubeEnds {d : ℕ} (hd : 1 ≤ d) :
    (2 ^ d : ℕ∞) ≤ 3 * Multigraph.minBalancedCut (hypercubeEnds d) := by
  have hV : 2 ≤ Fintype.card (Fin d → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_self_pow (by omega) 2
  obtain ⟨S, h₁, h₂, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut (hypercubeEnds d) hV
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h₁ h₂
  have htot : #S + #Sᶜ = 2 ^ d := by simp
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    cases d with | zero => omega | succ d => rw [pow_succ']; rfl
  have h2pos : 0 < 2 ^ d := by positivity
  rw [← hS]
  have hnat : 2 ^ d ≤ 3 * #(Multigraph.edgeCut (hypercubeEnds d) S) := by
    by_cases hle : #S ≤ 2 ^ (d - 1)
    · have hge := card_edgeCut_hypercubeEnds_ge hd (by omega) hle; omega
    · have hcle : #Sᶜ ≤ 2 ^ (d - 1) := by omega
      have hge := card_edgeCut_hypercubeEnds_ge hd (by omega) hcle
      rw [Multigraph.edgeCut_compl] at hge; omega
  exact_mod_cast hnat

/-- `H_d` is unsatisfiable for every `d : ℕ`. -/
theorem hypercubeTseitin_not_satisfiable (d : ℕ) : ¬ (hypercubeTseitin d).Satisfiable := by
  refine CNF.not_satisfiable_tseitinFormula (ends := hypercubeEnds d) (χ := hypercubeCharge d) ?_
  have hfilt : (univ.filter fun v : Fin d → Bool => hypercubeCharge d v = true) =
      {fun _ => false} := by ext v; simp [hypercubeCharge]
  simp only [parityOn, hfilt, card_singleton]; decide

/-- `H_d` has at most `2 ^ (2 * d)` clauses, each of length at most `d`. -/
theorem hypercubeTseitin_length_le (d : ℕ) :
    (hypercubeTseitin d).length ≤ 2 ^ (2 * d) ∧
    ∀ c ∈ hypercubeTseitin d, c.length ≤ d := by
  refine ⟨?_, fun c hc =>
    CNF.length_le_of_mem_tseitinFormula (fun v => (card_incidence_hypercubeEnds d v).le) hc⟩
  have h := CNF.length_tseitinFormula_le (ends := hypercubeEnds d) (χ := hypercubeCharge d)
    (k := d) fun v => (card_incidence_hypercubeEnds d v).le
  simpa [hypercubeTseitin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, two_mul,
    pow_add] using h

/-- Resolution width lower bound for `H_d`: `2 ^ d ≤ 3 * w` for every `d ≥ 1`. -/
theorem hypercubeTseitin_width_ge {d w : ℕ} (hd : 1 ≤ d)
    (hw : (hypercubeTseitin d).RefutableInWidth w) : 2 ^ d ≤ 3 * w := by
  have hV : 2 ≤ Fintype.card (Fin d → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_self_pow (by omega) 2
  have h1 := two_pow_le_three_mul_minBalancedCut_hypercubeEnds hd
  have h2 := Tseitin.minBalancedCut_le_of_refutableInWidth (connected_hypercubeEnds hd) hV hw
  have h3 := h1.trans (mul_le_mul_right h2 3)
  exact_mod_cast h3

private lemma eight_mul_add_two_le_two_pow {d : ℕ} (hd : 6 ≤ d) : 8 * (d + 2) ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h8 : 8 ≤ 2 ^ m := by
      have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [pow_succ]; omega

/-- **Constructive exponential Resolution size lower bound for `H_d` (`d ≥ 6`):**
every DAG-like Resolution refutation of `hypercubeTseitin d` has at least
`Real.exp (2 ^ d / (183 * d))` lines. -/
theorem hypercubeTseitin_size_ge {d s : ℕ} (hd : 6 ≤ d)
    (hs : (hypercubeTseitin d).RefutableInSize s) :
    Real.exp ((2 ^ d : ℝ) / (183 * d)) ≤ s := by
  have hV : 2 ≤ Fintype.card (Fin d → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_self_pow (by omega) 2
  obtain ⟨S, -, -, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut (hypercubeEnds d) hV
  have hcut : 2 ^ d ≤ 3 * #(Multigraph.edgeCut (hypercubeEnds d) S) := by
    have := two_pow_le_three_mul_minBalancedCut_hypercubeEnds (by omega : 1 ≤ d)
    rw [← hS] at this
    exact_mod_cast this
  have h8 := eight_mul_add_two_le_two_pow hd
  have hke : d + 2 ≤ #(Multigraph.edgeCut (hypercubeEnds d) S) := by omega
  have hN : Fintype.card (HypercubeEdge d) ≤ d * 2 ^ (d - 1) := (card_hypercubeEdge (by omega)).le
  have hexp := Tseitin.exp_le_of_refutableInSize (connected_hypercubeEnds (by omega)) hV
    (fun v => (card_incidence_hypercubeEnds d v).le) hN hS.le hke hs
  refine le_trans (Real.exp_le_exp.2 ?_) hexp
  have hdiff : (5 / 24 : ℝ) * (2 ^ d : ℝ) ≤
      (#(Multigraph.edgeCut (hypercubeEnds d) S) : ℝ) - d - 2 := by
    cast_linarith
  have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    cases d with | zero => omega | succ d => rw [pow_succ']; rfl
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hden : 8 * ((d * 2 ^ (d - 1) : ℕ) : ℝ) = 4 * (d : ℝ) * (2 : ℝ) ^ d := by
    push_cast; rw [hpow]; ring
  rw [hden]
  have hsq : ((5 / 24 : ℝ) * (2 ^ d : ℝ)) ^ 2 ≤
      ((#(Multigraph.edgeCut (hypercubeEnds d) S) : ℝ) - d - 2) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (5 / 24 : ℝ) * (2 ^ d : ℝ) by positivity]
  have h1 : (2 ^ d : ℝ) / (183 * (d : ℝ)) ≤
      ((5 / 24 : ℝ) * (2 ^ d : ℝ)) ^ 2 / (4 * (d : ℝ) * (2 ^ d : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2pos : (0 : ℝ) < (2 ^ d : ℝ) ^ 2 := by positivity
    nlinarith
  exact h1.trans (div_le_div_of_nonneg_right hsq (by positivity))

end Cslib.Logic.PL.HypercubeTseitin
