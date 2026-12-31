/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.GGMOneMore.GapDH.Defs
import CslibFrontier.Crypto.Models.GGMOneMore.Core
import CslibFrontier.Crypto.Models.GGMOneMore.GapDH.Relabel
import CslibFrontier.Crypto.Models.GGMOneMore.GapDH.Basic
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Adaptive One-More Gap Diffie-Hellman (OMGapDH) Lower Bounds in the Generic Group Model

This module proves the adaptive One-More Gap Diffie-Hellman (`OMGapDH`) lower bound in the Generic
Group Model (`ggmOmGapDhGame` from `GGMOneMore.GapDH.Defs`), its Gap-CDH (`k = 1, qD = 0`)
specialization with a full 3-element DDH oracle, and a closed non-vacuous witness
`omGapDhHelperGuessAdv` for every `qD < k`.

## Proof summary

1. By relabeling, claim truncation, coin-fixing, lazy-permutation coupling, and the
   identical-until-bad lemma, the real game success probability is bounded by the symbolic winning
   probability plus the symbolic bad-event probability (a table collision or DDH false positive).
2. Two structural invariants are maintained across the `z`-independent symbolic run:
   * every polynomial in the handle table and every DDH-check triple has total degree at most
     `1 + d <= qD + 1` where `d` is the number of `.dhEval` queries made so far;
   * every `Y * X_i` coefficient vector in the handle table lies in the linear span of the
     vectors added by `.dhEval` queries.
3. Averaging over uniform `z = (sk, x)`:
   * pairwise table collisions contribute at most `C(N, 2) * (qD + 1) / q` where
     `N = 3 * qG + 3 * qDDH + 3 * qD + k + 3`;
   * DDH false positives contribute at most `2 * qDDH * (qD + 1) / q`;
   * the `Y * X_i` rank obstruction guarantees at least one output polynomial differs from
     `Y * X_{idx r}`, contributing at most `(qD + 2) / q` via Schwartz-Zippel.
4. `omGapDhHelperGuessAdv` makes `0` group queries, `0` DDH queries, and `qD` adaptive `.dhEval`
   queries and wins `ggmOmGapDhGame k qD` with exact probability `(2 * q - 1) / q ^ 2`.

## Main definitions

* `Cslib.Crypto.Models.GGMOneMore.omGapDhHelperGuessAdv`: non-vacuous witness adversary making
  `qD` adaptive `.dhEval` queries and outputting `qD + 1` distinct claims.

## Main results

* `Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmGapDhGame_le_choose`: sharp adaptive
  One-More Gap-DH bound `(C(N, 2) * (qD + 1) + 2 * qDDH * (qD + 1) + (qD + 2)) / q` with
  `N = 3 * qG + 3 * qDDH + 3 * qD + k + 3`.
* `Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmGapDhGame_le`: quadratic form.
* `Cslib.Crypto.Models.GGMOneMore.succProbability_ggmGapCdh_le_choose`: Gap-CDH (`k = 1, qD = 0`)
  specialization with full 3-element DDH oracle.
* `Cslib.Crypto.Models.GGMOneMore.isOmGapDhBounded_omGapDhHelperGuessAdv`,
  `Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmGapDhGame_omGapDhHelperGuessAdv`: closed
  non-vacuous witness achieving exact success probability `(2 * q - 1) / q ^ 2` for every `qD < k`.

## References

* Original formalization in this library's `GenericGroup` setting, extending the lazy-sampling
  symbolic-table framework of [D. Boneh, V. Shoup, *A Graduate Course in Applied
  Cryptography*][BonehShoup2023], Section 16.3, pp. 693-695, with adaptive DDH and DH-evaluation
  helper oracle channels.
-/

namespace Cslib.Crypto.Models.GGMOneMore

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup Cslib.Probability OracleComp RandomOracle
open Cslib.Crypto.Models.GGMOneMore.Internal
open scoped BigOperators ENNReal NNReal

/-! ### Symbolic degree, span, and query-size invariants -/

namespace Internal

section GapDhInvariants

variable {k q : ℕ}

/-- Structural invariant of a symbolic One-More Gap-DH state: polynomial degrees stay at most
`1 + st.dhVecs.length` and `gapCoeffYX` vectors stay inside `Submodule.span (ZMod q) st.dhVecs`. -/
def GapSymInv (st : GapSt k q) : Prop :=
  (∀ e ∈ st.tab, e.1.totalDegree ≤ 1 + st.dhVecs.length ∧
      gapCoeffYX e.1 ∈ Submodule.span (ZMod q) (st.dhVecs.toFinset : Set (Fin k → ZMod q))) ∧
    (∀ t ∈ st.ddhChecks, t.prod ≠ t.lhs * t.rhs ∧
      t.lhs.totalDegree ≤ 1 + st.dhVecs.length ∧
      t.rhs.totalDegree ≤ 1 + st.dhVecs.length ∧
      t.prod.totalDegree ≤ 1 + st.dhVecs.length)

theorem gapSymInv_fwd [NeZero q] {st st' : GapSt k q} {P : GapPoly k q} {ℓ : ZMod q}
    (hst : GapSymInv st) (hdeg : P.totalDegree ≤ 1 + st.dhVecs.length)
    (hspan : gapCoeffYX P ∈ Submodule.span (ZMod q) (st.dhVecs.toFinset : Set (Fin k → ZMod q)))
    (hmem : (ℓ, st') ∈ (gapSymOracle (.fwd P) st).support) : GapSymInv st' := by
  classical
  cases hlu : st.tab.lookup P with
  | some m => supp_cases hmem [gapSymOracle, hlu]; exact hst
  | none =>
    supp_cases hmem [gapSymOracle, hlu] with ⟨ℓ', -, h1, rfl⟩
    refine ⟨fun e he => ?_, hst.2⟩
    rcases List.mem_cons.mp he with rfl | ht
    · exact ⟨hdeg, hspan⟩
    · exact hst.1 e ht

theorem gapSymInv_inv [NeZero q] {st st' : GapSt k q} {ℓ : ZMod q} {P : GapPoly k q}
    (hst : GapSymInv st) (hmem : (P, st') ∈ (gapSymOracle (.inv ℓ) st).support) :
    GapSymInv st' ∧ P.totalDegree ≤ 1 + st'.dhVecs.length ∧
      gapCoeffYX P ∈ Submodule.span (ZMod q) (st'.dhVecs.toFinset : Set (Fin k → ZMod q)) := by
  classical
  cases hlu : gapKeyOf st.tab ℓ with
  | some P₀ =>
    have hlu' : (st.tab.map Prod.swap).lookup ℓ = some P₀ := hlu
    have hmem_tab : (P₀, ℓ) ∈ st.tab := by
      have hm := List.mem_of_lookup_eq_some hlu'
      rw [List.mem_map] at hm
      obtain ⟨⟨a, b⟩, hab, heq⟩ := hm
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hab
    supp_cases hmem [gapSymOracle, hlu]
    exact ⟨hst, hst.1 (P, ℓ) hmem_tab⟩
  | none =>
    supp_cases hmem [gapSymOracle, hlu] with ⟨b, -, rfl, rfl⟩
    have hC : (MvPolynomial.C b : GapPoly k q).totalDegree ≤ 1 + st.dhVecs.length ∧
        gapCoeffYX (k := k) (MvPolynomial.C b) ∈
          Submodule.span (ZMod q) (st.dhVecs.toFinset : Set (Fin k → ZMod q)) := by
      simp
    refine ⟨⟨fun e he => ?_, hst.2⟩, hC⟩
    rcases List.mem_cons.mp he with rfl | ht
    · exact hC
    · exact hst.1 e ht

theorem gapSymInv_ddhCheck [NeZero q] {st st' : GapSt k q} {P₁ P₂ P₃ : GapPoly k q}
    {b : Bool} (hst : GapSymInv st)
    (hd₁ : P₁.totalDegree ≤ 1 + st.dhVecs.length)
    (hd₂ : P₂.totalDegree ≤ 1 + st.dhVecs.length)
    (hd₃ : P₃.totalDegree ≤ 1 + st.dhVecs.length)
    (hmem : (b, st') ∈ (gapSymOracle (.ddhCheck P₁ P₂ P₃) st).support) : GapSymInv st' := by
  classical
  supp_cases hmem [gapSymOracle]
  refine ⟨hst.1, fun t ht => ?_⟩
  by_cases hpeq : P₃ = P₁ * P₂
  · simp only [hpeq, ↓reduceIte] at ht; exact hst.2 t ht
  · simp only [hpeq, ↓reduceIte, List.mem_cons] at ht
    rcases ht with rfl | htail
    · exact ⟨hpeq, hd₁, hd₂, hd₃⟩
    · exact hst.2 t htail

theorem gapSymInv_dhMul [NeZero q] {st st' : GapSt k q} {P : GapPoly k q} {ℓ : ZMod q}
    (hst : GapSymInv st) (hd : P.totalDegree ≤ 1 + st.dhVecs.length)
    (hmem : (ℓ, st') ∈ (gapSymOracle (.dhMul P) st).support) : GapSymInv st' := by
  classical
  have hQdeg : (gapVarY * P).totalDegree ≤ 1 + (st.dhVecs.length + 1) := by
    refine (MvPolynomial.totalDegree_mul gapVarY P).trans ?_
    have hY : (gapVarY : GapPoly k q).totalDegree ≤ 1 := MvPolynomial.totalDegree_X_le none
    omega
  have hmono : Submodule.span (ZMod q) (st.dhVecs.toFinset : Set (Fin k → ZMod q)) ≤
      Submodule.span (ZMod q) ((gapCoeffYX (gapVarY * P) :: st.dhVecs).toFinset : Set _) :=
    Submodule.span_mono fun v hv => by simpa using Or.inr hv
  have hQspan : gapCoeffYX (gapVarY * P) ∈
      Submodule.span (ZMod q) ((gapCoeffYX (gapVarY * P) :: st.dhVecs).toFinset : Set _) :=
    Submodule.subset_span (by simp)
  have htail_tab : ∀ e ∈ st.tab, e.1.totalDegree ≤ 1 + (st.dhVecs.length + 1) ∧
      gapCoeffYX e.1 ∈ Submodule.span (ZMod q)
        ((gapCoeffYX (gapVarY * P) :: st.dhVecs).toFinset : Set _) := fun e he =>
    ⟨(hst.1 e he).1.trans (by omega), hmono (hst.1 e he).2⟩
  have htail_ddh : ∀ t ∈ st.ddhChecks, t.prod ≠ t.lhs * t.rhs ∧
      t.lhs.totalDegree ≤ 1 + (st.dhVecs.length + 1) ∧
      t.rhs.totalDegree ≤ 1 + (st.dhVecs.length + 1) ∧
      t.prod.totalDegree ≤ 1 + (st.dhVecs.length + 1) := fun t ht =>
    let ⟨hne, h1, h2, h3⟩ := hst.2 t ht
    ⟨hne, h1.trans (by omega), h2.trans (by omega), h3.trans (by omega)⟩
  cases hlu : st.tab.lookup (gapVarY * P) with
  | some m => supp_cases hmem [gapSymOracle, hlu]; exact ⟨htail_tab, htail_ddh⟩
  | none =>
    supp_cases hmem [gapSymOracle, hlu] with ⟨ℓ', -, -, rfl⟩
    refine ⟨fun e he => ?_, htail_ddh⟩
    rcases List.mem_cons.mp he with rfl | ht
    · exact ⟨hQdeg, hQspan⟩
    · exact htail_tab e ht

theorem dhVecs_eq_of_inv [NeZero q] {st st' : GapSt k q} {ℓ : ZMod q} {P : GapPoly k q}
    (h : (P, st') ∈ (gapSymOracle (.inv ℓ) st).support) : st.dhVecs = st'.dhVecs := by
  classical
  cases hlu : gapKeyOf st.tab ℓ with
  | some P₀ => supp_cases h [gapSymOracle, hlu]; rfl
  | none => supp_cases h [gapSymOracle, hlu] with ⟨b, -, -, rfl⟩; rfl

theorem gapSymInv_toPrim [NeZero q] (query : OmGapDhQuery q (ZMod q)) (st : GapSt k q)
    (hst : GapSymInv st) (a : OmGapDhOracleSpec q (ZMod q) query) (st' : GapSt k q)
    (hmem : (a, st') ∈ ((OracleComp.interpret gapSymOracle (gapToPrim query)).run st).support) :
    GapSymInv st' := by
  cases query with
  | group gq =>
    cases gq with
    | label β =>
      simp only [gapToPrim, interp_norm] at hmem
      exact gapSymInv_fwd hst (by simp) (by simp) hmem
    | op ℓ₁ ℓ₂ c₁ c₂ =>
      simp only [gapToPrim, interp_norm, Probability.PMF.monad_bind_eq_bind,
        Probability.PMF.monad_pure_eq_pure] at hmem
      supp_cases hmem with ⟨⟨P₁, s₁⟩, h₁, ⟨P₂, s₂⟩, h₂, ⟨ℓ, s₃⟩, h₃, -, rfl⟩
      obtain ⟨hs₁, hd₁, hsp₁⟩ := gapSymInv_inv hst h₁
      obtain ⟨hs₂, hd₂, hsp₂⟩ := gapSymInv_inv hs₁ h₂
      have hlen : s₁.dhVecs = s₂.dhVecs := dhVecs_eq_of_inv h₂
      have hd₁' : P₁.totalDegree ≤ 1 + s₂.dhVecs.length := hlen ▸ hd₁
      have hdeg_comb : (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂).totalDegree ≤
          1 + s₂.dhVecs.length := by total_degree
      have hspan_comb : gapCoeffYX (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂) ∈
          Submodule.span (ZMod q) (s₂.dhVecs.toFinset : Set (Fin k → ZMod q)) := by
        rw [gapCoeffYX_add, gapCoeffYX_C_mul, gapCoeffYX_C_mul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ c₁ (hlen ▸ hsp₁))
          (Submodule.smul_mem _ c₂ hsp₂)
      exact gapSymInv_fwd hs₂ hdeg_comb hspan_comb h₃
  | ddh ℓ₁ ℓ₂ ℓ₃ =>
    simp only [gapToPrim, interp_norm, Probability.PMF.monad_bind_eq_bind] at hmem
    supp_cases hmem with ⟨⟨P₁, s₁⟩, h₁, ⟨P₂, s₂⟩, h₂, ⟨P₃, s₃⟩, h₃, h₄⟩
    obtain ⟨hs₁, hd₁, -⟩ := gapSymInv_inv hst h₁
    obtain ⟨hs₂, hd₂, -⟩ := gapSymInv_inv hs₁ h₂
    obtain ⟨hs₃, hd₃, -⟩ := gapSymInv_inv hs₂ h₃
    have hl₁₂ : s₁.dhVecs = s₂.dhVecs := dhVecs_eq_of_inv h₂
    have hl₂₃ : s₂.dhVecs = s₃.dhVecs := dhVecs_eq_of_inv h₃
    exact gapSymInv_ddhCheck hs₃ (by rw [← hl₂₃, ← hl₁₂]; exact hd₁)
      (by rw [← hl₂₃]; exact hd₂) hd₃ h₄
  | dhEval ℓ =>
    simp only [gapToPrim, interp_norm, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure] at hmem
    supp_cases hmem with ⟨⟨P, s₁⟩, h₁, ⟨ℓ', s₂⟩, h₂, -, rfl⟩
    obtain ⟨hs₁, hd₁, -⟩ := gapSymInv_inv hst h₁
    exact gapSymInv_dhMul hs₁ hd₁ h₂

theorem gapSymInv_tabulateM_inv [NeZero q] {α : Type} [DecidableEq α]
    (f : α → ZMod q) : ∀ (l : List α) (st : GapSt k q), GapSymInv st →
      ∀ (t : α → GapPoly k q) (st' : GapSt k q),
        (t, st') ∈ ((OracleComp.interpret gapSymOracle
          (tabulateM (R := GapPoly k q)
            (fun a => OracleComp.query (spec := GapPrimSpec k q) (.inv (f a))) l)).run
            st).support →
          GapSymInv st' ∧ st.dhVecs = st'.dhVecs ∧
            ∀ a ∈ l, (t a).totalDegree ≤ 1 + st'.dhVecs.length ∧
              gapCoeffYX (t a) ∈
                Submodule.span (ZMod q) (st'.dhVecs.toFinset : Set (Fin k → ZMod q))
  | [], st, hst, t, st', hmem => by
      simp only [tabulateM, interp_norm, pmf_norm] at hmem
      supp_cases hmem
      exact ⟨hst, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, st, hst, t, st', hmem => by
      simp only [tabulateM, interp_norm, Probability.PMF.monad_bind_eq_bind,
        Probability.PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hmem
      obtain ⟨⟨P, s₁⟩, h₁, ⟨t₁, s₂⟩, h₂, h3⟩ := hmem
      rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      obtain ⟨hs₁, hd₁, hsp₁⟩ := gapSymInv_inv hst h₁
      obtain ⟨hs₂, hdh₂, htail⟩ := gapSymInv_tabulateM_inv f l s₁ hs₁ t₁ st' h₂
      refine ⟨hs₂, (dhVecs_eq_of_inv h₁).trans hdh₂, fun x hx => ?_⟩
      by_cases hxa : x = a
      · subst hxa; rw [Function.update_self, ← hdh₂]; exact ⟨hd₁, hsp₁⟩
      · rw [Function.update_of_ne hxa]
        exact htail x ((List.mem_cons.mp hx).resolve_left hxa)

theorem gapSymInv_tabulateM_start [NeZero q] :
    ∀ (l : List (Option (Option (Fin k)))) (s₀ : GapSt k q), GapSymInv s₀ →
      ∀ (u : Option (Option (Fin k)) → ZMod q) (s₁ : GapSt k q),
        (u, s₁) ∈ ((OracleComp.interpret gapSymOracle
          (tabulateM (R := ZMod q)
            (fun o => OracleComp.query (spec := GapPrimSpec k q) (.fwd (gapStartKey o))) l)).run
            s₀).support → GapSymInv s₁
  | [], s₀, hs₀, _, _, h => by
      simp only [tabulateM, interp_norm, pmf_norm] at h; supp_cases h; exact hs₀
  | o :: os, s₀, hs₀, _, s₁, h => by
      simp only [tabulateM, interp_norm, Probability.PMF.monad_bind_eq_bind,
        Probability.PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at h
      obtain ⟨⟨_, u₁⟩, hu₁, ⟨_, u₂⟩, hu₂, h3⟩ := h
      rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      have hstart : (gapStartKey (k := k) (q := q) o).totalDegree ≤ 1 + s₀.dhVecs.length ∧
          gapCoeffYX (gapStartKey (k := k) (q := q) o) ∈
            Submodule.span (ZMod q) (s₀.dhVecs.toFinset : Set (Fin k → ZMod q)) := by
        cases o with
        | none =>
          exact ⟨by simp [gapStartKey], by
            rw [gapStartKey, gapCoeffYX_C]; exact Submodule.zero_mem _⟩
        | some o' =>
          cases o' with
          | none =>
            exact ⟨(MvPolynomial.totalDegree_X_le none).trans (by omega), by simp [gapStartKey]⟩
          | some i =>
            exact ⟨(MvPolynomial.totalDegree_X_le (some i)).trans (by omega), by simp [gapStartKey]⟩
      exact gapSymInv_tabulateM_start os u₁ (gapSymInv_fwd hs₀ hstart.1 hstart.2 hu₁) _ s₁ hu₂

theorem gapSymInv_gapPrimGame [NeZero q] {qD : ℕ}
    (D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q)))
    {out : Option (Fin (qD + 1) → Fin k × GapPoly k q)} {st : GapSt k q}
    (hmem : (out, st) ∈ ((OracleComp.interpret gapSymOracle (gapPrimGame D)).run
      ⟨[], [], []⟩).support) :
    GapSymInv st ∧
      (∀ f, out = some f → ∀ r : Fin (qD + 1), (f r).2.totalDegree ≤ 1 + st.dhVecs.length ∧
        gapCoeffYX (f r).2 ∈
          Submodule.span (ZMod q) (st.dhVecs.toFinset : Set (Fin k → ZMod q))) := by
  have hinit : GapSymInv (k := k) (q := q) ⟨[], [], []⟩ := ⟨by simp, by simp⟩
  simp only [gapPrimGame, interp_norm, Probability.PMF.monad_bind_eq_bind] at hmem
  supp_cases hmem with ⟨⟨u, s₁⟩, h₁, ⟨rawOut, s₂⟩, h₂, h₃⟩
  have hs₁ : GapSymInv s₁ := gapSymInv_tabulateM_start _ _ hinit u s₁ h₁
  rw [OracleComp.interpret_interpret] at h₂
  have hs₂ : GapSymInv s₂ :=
    OracleComp.run_interpret_invariant _ GapSymInv gapSymInv_toPrim _ s₁ hs₁ rawOut s₂ h₂
  cases rawOut with
  | none =>
    simp only [interp_norm, pmf_norm] at h₃
    supp_cases h₃
    exact ⟨hs₂, fun _ h => absurd h (by simp)⟩
  | some f =>
    simp only [interp_norm, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at h₃
    obtain ⟨⟨Q, s₃⟩, hQ, h4⟩ := h₃
    rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
    obtain ⟨hs₃, -, hQinv⟩ := gapSymInv_tabulateM_inv (fun r => (f r).2) _ s₂ hs₂ Q st hQ
    refine ⟨hs₃, fun g hg r => ?_⟩
    cases hg
    exact hQinv r (by simp)

/-! #### Cost bounds and measure bounds for symbolic One-More Gap-DH -/

theorem gapPrimGame_costBounded {qD b cInit cOut : ℕ}
    {primCost : GapPrim k q → ℕ} {advCost : OmGapDhQuery q (ZMod q) → ℕ}
    {D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q))}
    (hinit : ∀ o, primCost (.fwd (gapStartKey o)) ≤ cInit)
    (hout : ∀ ℓ, primCost (.inv ℓ) ≤ cOut)
    (hstep : ∀ query : OmGapDhQuery q (ZMod q),
      OracleComp.IsCostBounded primCost (gapToPrim (k := k) query) (advCost query))
    (hD : ∀ g pk u, OracleComp.IsCostBounded advCost (D g pk u) b) :
    OracleComp.IsCostBounded primCost (gapPrimGame D)
      ((k + 2) * cInit + b + (qD + 1) * cOut) := by
  have hinit' := isCostBounded_tabulateM (cost := primCost) (c := cInit) (R := ZMod q)
    (act := fun o => OracleComp.query (spec := GapPrimSpec k q) (.fwd (gapStartKey o)))
    (fun o => (OracleComp.IsCostBounded.query (GapPrim.fwd (gapStartKey o))).mono (hinit o))
    (Finset.univ : Finset (Option (Option (Fin k)))).toList
  unfold gapPrimGame
  refine (hinit'.bind fun u =>
    (OracleComp.IsCostBounded.interpret hstep (hD _ _ _)).bind (m := (qD + 1) * cOut) fun out => by
      cases out with
      | none => exact (OracleComp.IsCostBounded.pure none 0).mono (Nat.zero_le _)
      | some f =>
        exact ((isCostBounded_tabulateM (cost := primCost) (c := cOut) (R := GapPoly k q)
          (act := fun r => OracleComp.query (spec := GapPrimSpec k q) (.inv (f r).2))
          (fun r => (OracleComp.IsCostBounded.query (GapPrim.inv (f r).2)).mono (hout _))
          (Finset.univ : Finset (Fin (qD + 1))).toList).bind_pure
            (f := fun Q => some fun r => ((f r).1, Q r))).mono (m := (qD + 1) * cOut)
          (by simp [Finset.length_toList])).mono ?_
  simp only [Finset.length_toList, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  exact le_of_eq (by ring)

theorem gapPrimGame_step_cost (primCost : GapPrim k q → ℕ)
    (advCost : OmGapDhQuery q (ZMod q) → ℕ) {cFwd cInv cDdh cDh : ℕ}
    (hFwd : ∀ P, primCost (.fwd P) ≤ cFwd) (hInv : ∀ ℓ, primCost (.inv ℓ) ≤ cInv)
    (hDdh : ∀ P₁ P₂ P₃, primCost (.ddhCheck P₁ P₂ P₃) ≤ cDdh)
    (hDh : ∀ P, primCost (.dhMul P) ≤ cDh)
    (hlabel : ∀ β, cFwd ≤ advCost (.group (.label β)))
    (hop : ∀ ℓ₁ ℓ₂ c₁ c₂, cInv + cInv + cFwd ≤ advCost (.group (.op ℓ₁ ℓ₂ c₁ c₂)))
    (hddh : ∀ ℓ₁ ℓ₂ ℓ₃, cInv + cInv + cInv + cDdh ≤ advCost (.ddh ℓ₁ ℓ₂ ℓ₃))
    (hdh : ∀ ℓ, cInv + cDh ≤ advCost (.dhEval ℓ))
    (query : OmGapDhQuery q (ZMod q)) :
    OracleComp.IsCostBounded primCost (gapToPrim (k := k) query) (advCost query) := by
  have hq (p : GapPrim k q) :
      OracleComp.IsCostBounded primCost (OracleComp.query (spec := GapPrimSpec k q) p)
        (primCost p) := OracleComp.IsCostBounded.query p
  cases query with
  | group gq => cases gq with
    | label β => exact (hq _).mono ((hFwd _).trans (hlabel β))
    | op ℓ₁ ℓ₂ c₁ c₂ =>
      exact (((hq (.inv ℓ₁)).mono (hInv _)).bind fun P₁ =>
        ((hq (.inv ℓ₂)).mono (hInv _)).bind fun P₂ =>
        ((hq (.fwd (MvPolynomial.C c₁ * P₁ + MvPolynomial.C c₂ * P₂))).mono
          (hFwd _)).bind_pure).mono (by have := hop ℓ₁ ℓ₂ c₁ c₂; omega)
  | ddh ℓ₁ ℓ₂ ℓ₃ =>
    exact (((hq (.inv ℓ₁)).mono (hInv _)).bind fun P₁ =>
      ((hq (.inv ℓ₂)).mono (hInv _)).bind fun P₂ =>
      ((hq (.inv ℓ₃)).mono (hInv _)).bind fun P₃ =>
      (hq (.ddhCheck P₁ P₂ P₃)).mono (hDdh _ _ _)).mono (by have := hddh ℓ₁ ℓ₂ ℓ₃; omega)
  | dhEval ℓ =>
    exact (((hq (.inv ℓ)).mono (hInv _)).bind fun P =>
      ((hq (.dhMul P)).mono (hDh _)).bind_pure).mono (by have := hdh ℓ; omega)

theorem gapPrimGame_tabCost {qG qDDH qD : ℕ}
    {D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q))}
    (hG : ∀ g pk u, OracleComp.IsCostBounded omGapDhGroupCost (D g pk u) qG)
    (hDDH : ∀ g pk u, OracleComp.IsCostBounded omGapDhDdhCost (D g pk u) qDDH)
    (hD : ∀ g pk u, OracleComp.IsCostBounded omGapDhEvalCost (D g pk u) qD) :
    OracleComp.IsCostBounded gapPrimTabCost (gapPrimGame D)
      (3 * qG + 3 * qDDH + 3 * qD + k + 3) := by
  have hD_comb (g pk : ZMod q) (u : Fin k → ZMod q) :
      OracleComp.IsCostBounded
        (fun query => 3 * omGapDhGroupCost query + 3 * omGapDhDdhCost query +
          2 * omGapDhEvalCost query) (D g pk u) (qG * 3 + qDDH * 3 + qD * 2) :=
    (((hG g pk u).mul_of_le (cost' := fun q => 3 * omGapDhGroupCost q) (c := 3)
        (fun _ => by omega)).add
      ((hDDH g pk u).mul_of_le (cost' := fun q => 3 * omGapDhDdhCost q) (c := 3)
        (fun _ => by omega))).add
      ((hD g pk u).mul_of_le (cost' := fun q => 2 * omGapDhEvalCost q) (c := 2)
        (fun _ => by omega))
  exact (gapPrimGame_costBounded (cInit := 1) (cOut := 1)
    (fun _ => le_rfl) (fun _ => le_rfl)
    (gapPrimGame_step_cost gapPrimTabCost _ (cFwd := 1) (cInv := 1) (cDdh := 0) (cDh := 1)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => by simp [omGapDhGroupCost, omGapDhDdhCost, omGapDhEvalCost])
      (fun _ _ _ _ => by simp [omGapDhGroupCost, omGapDhDdhCost, omGapDhEvalCost])
      (fun _ _ _ => by simp [omGapDhGroupCost, omGapDhDdhCost, omGapDhEvalCost])
      (fun _ => by simp [omGapDhGroupCost, omGapDhDdhCost, omGapDhEvalCost]))
    hD_comb).mono (by omega)

theorem gapPrimGame_ddhCost {qDDH qD : ℕ}
    {D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q))}
    (hDDH : ∀ g pk u, OracleComp.IsCostBounded omGapDhDdhCost (D g pk u) qDDH) :
    OracleComp.IsCostBounded gapPrimDdhCost (gapPrimGame D) qDDH :=
  (gapPrimGame_costBounded (cInit := 0) (cOut := 0)
    (fun _ => le_rfl) (fun _ => le_rfl)
    (gapPrimGame_step_cost gapPrimDdhCost omGapDhDdhCost
      (cFwd := 0) (cInv := 0) (cDdh := 1) (cDh := 0)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => by simp [omGapDhDdhCost])
      (fun _ _ _ _ => by simp [omGapDhDdhCost])
      (fun _ _ _ => by simp [omGapDhDdhCost])
      (fun _ => by simp [omGapDhDdhCost]))
    hDDH).mono (by simp)

theorem gapPrimGame_dhCost {qD : ℕ}
    {D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q))}
    (hD : ∀ g pk u, OracleComp.IsCostBounded omGapDhEvalCost (D g pk u) qD) :
    OracleComp.IsCostBounded gapPrimDhCost (gapPrimGame D) qD :=
  (gapPrimGame_costBounded (cInit := 0) (cOut := 0)
    (fun _ => le_rfl) (fun _ => le_rfl)
    (gapPrimGame_step_cost gapPrimDhCost omGapDhEvalCost
      (cFwd := 0) (cInv := 0) (cDdh := 0) (cDh := 1)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
      (fun _ => by simp [omGapDhEvalCost])
      (fun _ _ _ _ => by simp [omGapDhEvalCost])
      (fun _ _ _ => by simp [omGapDhEvalCost])
      (fun _ => by simp [omGapDhEvalCost]))
    hD).mono (by simp)

theorem gapSymOracle_lengths [NeZero q] {α : Type} {nT nDDH nD : ℕ}
    {prog : OracleComp (GapPrimSpec k q) α}
    (hT : OracleComp.IsCostBounded gapPrimTabCost prog nT)
    (hDDH : OracleComp.IsCostBounded gapPrimDdhCost prog nDDH)
    (hD : OracleComp.IsCostBounded gapPrimDhCost prog nD)
    {out : α} {st : GapSt k q}
    (hmem : (out, st) ∈ ((OracleComp.interpret gapSymOracle prog).run ⟨[], [], []⟩).support) :
    st.tab.length ≤ nT ∧ st.ddhChecks.length ≤ nDDH ∧ st.dhVecs.length ≤ nD := by
  have hstep : ∀ (p : GapPrim k q) (s : GapSt k q) (a : GapPrimSpec k q p) (s' : GapSt k q),
      (a, s') ∈ (gapSymOracle p s).support →
        s'.tab.length ≤ s.tab.length + gapPrimTabCost p ∧
        s'.ddhChecks.length ≤ s.ddhChecks.length + gapPrimDdhCost p ∧
        s'.dhVecs.length ≤ s.dhVecs.length + gapPrimDhCost p := by
    classical
    intro p s a s' h; cases p with
    | fwd P =>
      cases hlu : s.tab.lookup P <;> supp_cases h [gapSymOracle, hlu] <;>
        simp [gapPrimTabCost, gapPrimDdhCost, gapPrimDhCost]
    | inv ℓ =>
      cases hlu : gapKeyOf s.tab ℓ <;> supp_cases h [gapSymOracle, hlu] <;>
        simp [gapPrimTabCost, gapPrimDdhCost, gapPrimDhCost]
    | ddhCheck _ _ _ =>
      supp_cases h [gapSymOracle]
      split_ifs <;> simp [gapPrimTabCost, gapPrimDdhCost, gapPrimDhCost]
    | dhMul P =>
      cases hlu : s.tab.lookup (gapVarY * P) <;> supp_cases h [gapSymOracle, hlu] <;>
        simp [gapPrimTabCost, gapPrimDdhCost, gapPrimDhCost]
  have h1 := hT.measure_le gapSymOracle (fun s => s.tab.length)
    (fun p s a s' h => (hstep p s a s' h).1) (s := ⟨[], [], []⟩) hmem
  have h2 := hDDH.measure_le gapSymOracle (fun s => s.ddhChecks.length)
    (fun p s a s' h => (hstep p s a s' h).2.1) (s := ⟨[], [], []⟩) hmem
  have h3 := hD.measure_le gapSymOracle (fun s => s.dhVecs.length)
    (fun p s a s' h => (hstep p s a s' h).2.2) (s := ⟨[], [], []⟩) hmem
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

theorem toOuterMeasure_gapDdhChecks_le [NeZero q] (hq : q.Prime) {D : ℕ}
    (checks : List (GapDdhTriple k q))
    (hchecks : ∀ t ∈ checks, t.prod ≠ t.lhs * t.rhs ∧
      t.lhs.totalDegree ≤ D ∧ t.rhs.totalDegree ≤ D ∧ t.prod.totalDegree ≤ D) :
    (PMF.uniformOfFintype (Option (Fin k) → ZMod q)).toOuterMeasure
      {z | ∃ t ∈ checks, t.prod ≠ t.lhs * t.rhs ∧
        MvPolynomial.eval z t.prod = MvPolynomial.eval z t.lhs * MvPolynomial.eval z t.rhs} ≤
      ((checks.length * (2 * D) : ℕ) : ℝ≥0∞) / q := by
  induction checks with
  | nil => simp
  | cons t ts ih =>
    have ht := hchecks t (.head _)
    have hts : ∀ t' ∈ ts, t'.prod ≠ t'.lhs * t'.rhs ∧
        t'.lhs.totalDegree ≤ D ∧ t'.rhs.totalDegree ≤ D ∧ t'.prod.totalDegree ≤ D :=
      fun t' ht' => hchecks t' (.tail _ ht')
    have hmono : {z : Option (Fin k) → ZMod q |
        ∃ u ∈ t :: ts, u.prod ≠ u.lhs * u.rhs ∧
          MvPolynomial.eval z u.prod = MvPolynomial.eval z u.lhs * MvPolynomial.eval z u.rhs} ⊆
        {z | MvPolynomial.eval z (t.prod - t.lhs * t.rhs) = 0} ∪
          {z | ∃ u ∈ ts, u.prod ≠ u.lhs * u.rhs ∧
            MvPolynomial.eval z u.prod =
              MvPolynomial.eval z u.lhs * MvPolynomial.eval z u.rhs} := by
      rintro z ⟨u, hu, hne, hev⟩
      rcases List.mem_cons.mp hu with rfl | htail
      · exact Or.inl (by simp [hev])
      · exact Or.inr ⟨u, htail, hne, hev⟩
    refine (MeasureTheory.measure_mono hmono).trans ((MeasureTheory.measure_union_le _ _).trans ?_)
    have hdeg_diff : (t.prod - t.lhs * t.rhs).totalDegree ≤ 2 * D := by
      have h1 := ht.2.1; have h2 := ht.2.2.1; have h3 := ht.2.2.2
      total_degree
    have hhead := toOuterMeasure_uniform_mvPoly_eq_zero_le hq (sub_ne_zero.mpr ht.1) hdeg_diff
    refine (add_le_add hhead (ih hts)).trans_eq ?_
    rw [List.length_cons, ← ENNReal.add_div, ← Nat.cast_add]
    congr 2; ring

theorem toOuterMeasure_gapBad_le [NeZero q] (hq : q.Prime) {nT nDDH qD : ℕ}
    {st : GapSt k q} (hst : GapSymInv st) (hT : st.tab.length ≤ nT)
    (hDDH : st.ddhChecks.length ≤ nDDH) (hD : st.dhVecs.length ≤ qD) :
    (PMF.uniformOfFintype (Option (Fin k) → ZMod q)).toOuterMeasure {z | GapBadEvent z st} ≤
      ((nT.choose 2 * (qD + 1) + 2 * nDDH * (qD + 1) : ℕ) : ℝ≥0∞) / q := by
  classical
  have hcol : (PMF.uniformOfFintype (Option (Fin k) → ZMod q)).toOuterMeasure
      {z | HasImageCollision (MvPolynomial.eval z) st.tab} ≤
      ((nT.choose 2 * (qD + 1) : ℕ) : ℝ≥0∞) / q := by
    refine (MeasureTheory.measure_mono
      (t := {z | ∃ P ∈ (st.tab.map Prod.fst).toFinset, ∃ Q ∈ (st.tab.map Prod.fst).toFinset,
        P ≠ Q ∧ MvPolynomial.eval z P = MvPolynomial.eval z Q})
      fun z hz => ?_).trans ?_
    · obtain ⟨m, hm, m', hm', hne, heq⟩ :=
        (hasImageCollision_iff (MvPolynomial.eval z) st.tab).mp hz
      exact ⟨m, List.mem_toFinset.mpr hm, m', List.mem_toFinset.mpr hm', hne, heq⟩
    · refine (toOuterMeasure_uniform_mvPoly_pairs_le (D := qD + 1) hq (st.tab.map Prod.fst).toFinset
        (fun P hP => by
          rw [List.mem_toFinset, List.mem_map] at hP
          obtain ⟨e, he, rfl⟩ := hP
          exact (hst.1 e he).1.trans (by omega))).trans ?_
      have hcard : (st.tab.map Prod.fst).toFinset.card ≤ nT :=
        ((List.toFinset_card_le _).trans_eq (List.length_map _)).trans hT
      have hle : (st.tab.map Prod.fst).toFinset.card.choose 2 * (qD + 1) ≤
          nT.choose 2 * (qD + 1) := Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hcard)
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr hle) _
  have hddh : (PMF.uniformOfFintype (Option (Fin k) → ZMod q)).toOuterMeasure
      {z | ∃ t ∈ st.ddhChecks, t.prod ≠ t.lhs * t.rhs ∧
        MvPolynomial.eval z t.prod = MvPolynomial.eval z t.lhs * MvPolynomial.eval z t.rhs} ≤
      ((2 * nDDH * (qD + 1) : ℕ) : ℝ≥0∞) / q := by
    have hdeg_le : 1 + st.dhVecs.length ≤ qD + 1 := by omega
    refine (toOuterMeasure_gapDdhChecks_le hq st.ddhChecks (fun t ht => by
      obtain ⟨hne, h1, h2, h3⟩ := hst.2 t ht
      exact ⟨hne, h1.trans hdeg_le, h2.trans hdeg_le, h3.trans hdeg_le⟩)).trans ?_
    have hle : st.ddhChecks.length * (2 * (qD + 1)) ≤ 2 * nDDH * (qD + 1) := by
      calc st.ddhChecks.length * (2 * (qD + 1))
          ≤ nDDH * (2 * (qD + 1)) := Nat.mul_le_mul_right _ hDDH
        _ = 2 * nDDH * (qD + 1) := by ring
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr hle) _
  refine (MeasureTheory.measure_union_le _ _).trans ((add_le_add hcol hddh).trans_eq ?_)
  rw [← ENNReal.add_div, ← Nat.cast_add]

theorem toOuterMeasure_gapSymWin_le [NeZero q] (hq : q.Prime) {qD : ℕ}
    {out : Option (Fin (qD + 1) → Fin k × GapPoly k q)} {st : GapSt k q}
    (hD : st.dhVecs.length ≤ qD)
    (hout : ∀ f, out = some f → ∀ r : Fin (qD + 1), (f r).2.totalDegree ≤ 1 + st.dhVecs.length ∧
      gapCoeffYX (f r).2 ∈ Submodule.span (ZMod q) (st.dhVecs.toFinset : Set (Fin k → ZMod q))) :
    ((PMF.uniformOfFintype (Option (Fin k) → ZMod q)).bind fun z =>
      PMF.pure (truncWin z (out.map fun f r => ((f r).1, MvPolynomial.eval z (f r).2)))) true ≤
      ((qD + 2 : ℕ) : ℝ≥0∞) / q := by
  cases out with
  | none => simp [truncWin]
  | some f =>
    by_cases hinj : Function.Injective (fun r : Fin (qD + 1) => (f r).1)
    · obtain ⟨r₀, hr₀⟩ := exists_ne_Y_mul_X_of_span_le hq hD hinj
        (Q := fun r => (f r).2) (fun r => (hout f rfl r).2)
      simp only [Option.map_some]
      have hdec := PMF.bind_pure_decide_apply_true
        (PMF.uniformOfFintype (Option (Fin k) → ZMod q))
        (fun z => truncWin z (some fun r => ((f r).1, MvPolynomial.eval z (f r).2)) = true)
      simp only [Bool.decide_eq_true] at hdec
      rw [hdec]
      refine (MeasureTheory.measure_mono (t := {z |
        MvPolynomial.eval z ((f r₀).2 - gapVarY * gapVarX (f r₀).1) = 0}) fun z hz => ?_).trans ?_
      · simp only [Set.mem_ofPred_eq, truncWin, decide_eq_true_eq] at hz ⊢
        rw [map_sub, sub_eq_zero, map_mul]
        simpa [gapVarY, gapVarX] using hz.2 r₀
      · have hdeg : ((f r₀).2 - gapVarY * gapVarX (f r₀).1).totalDegree ≤ qD + 2 := by
          have h0 : (f r₀).2.totalDegree ≤ qD + 1 := (hout f rfl r₀).1.trans (by omega)
          have h1 : (gapVarY : GapPoly k q).totalDegree ≤ 1 := MvPolynomial.totalDegree_X_le none
          have h2 : (gapVarX (q := q) (f r₀).1).totalDegree ≤ 1 :=
            MvPolynomial.totalDegree_X_le (some (f r₀).1)
          total_degree
        exact toOuterMeasure_uniform_mvPoly_eq_zero_le hq (sub_ne_zero.mpr hr₀) hdeg
    · simp [truncWin, hinj]

theorem detGapGame_pointwise_le [NeZero q] {qD : ℕ}
    (D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q)))
    (z : Option (Fin k) → ZMod q) [∀ st, Decidable (GapBadEvent z st)] :
    (((OracleComp.interpret (withBadFlag (gapRealStep z)) (gapPrimGame D)).run
      (⟨[], [], []⟩, false)).bind fun r =>
        PMF.pure (truncWin z (r.1.map fun f i => ((f i).1, MvPolynomial.eval z (f i).2)))) true ≤
    (((OracleComp.interpret gapSymOracle (gapPrimGame D)).run ⟨[], [], []⟩).bind fun y =>
        PMF.pure (truncWin z (y.1.map fun f i => ((f i).1, MvPolynomial.eval z (f i).2)))) true +
    (((OracleComp.interpret gapSymOracle (gapPrimGame D)).run ⟨[], [], []⟩).bind fun y =>
        PMF.pure (decide (GapBadEvent z y.2))) true := by
  classical
  have hiub := OracleComp.identicalUntilBad_withBadFlag (gapRealStep z) (gapSymStep z)
    (gapRealStep_agree z)
  have hfst := OracleComp.run_interpret_withBadFlag_map_fst (gapSymStep z) gapSymOracle
    (gapSymStep_map_fst z) (gapPrimGame D) ⟨[], [], []⟩ false
  have hle := hiub.bind_apply_le (gapPrimGame D) (⟨[], [], []⟩, false)
    (fun r => PMF.pure (truncWin z (r.1.map fun f i => ((f i).1, MvPolynomial.eval z (f i).2))))
    true
  rw [hiub.bad_eq] at hle
  have hsym : ((OracleComp.interpret (withBadFlag (gapSymStep z)) (gapPrimGame D)).run
      (⟨[], [], []⟩, false)).bind (fun r =>
        PMF.pure (truncWin z (r.1.map fun f i => ((f i).1, MvPolynomial.eval z (f i).2)))) =
      ((OracleComp.interpret gapSymOracle (gapPrimGame D)).run ⟨[], [], []⟩).bind fun y =>
        PMF.pure (truncWin z (y.1.map fun f i => ((f i).1, MvPolynomial.eval z (f i).2))) := by
    rw [← hfst, PMF.bind_map]; rfl
  have hbad_eq : ((OracleComp.interpret (withBadFlag (gapSymStep z)) (gapPrimGame D)).run
      (⟨[], [], []⟩, false)).bind (fun y => PMF.pure (decide (GapBadEvent z y.2.1))) =
      ((OracleComp.interpret gapSymOracle (gapPrimGame D)).run ⟨[], [], []⟩).bind fun y =>
        PMF.pure (decide (GapBadEvent z y.2)) := by
    rw [← hfst, PMF.bind_map]; rfl
  rw [hsym] at hle
  have hbad := (PMF.toOuterMeasure_mono
    ((OracleComp.interpret (withBadFlag (gapSymStep z)) (gapPrimGame D)).run
      (⟨[], [], []⟩, false))
    (s := {y | FlagBad y.2}) (t := {y | GapBadEvent z y.2.1})
    fun y hy => OracleComp.run_interpret_invariant (withBadFlag (gapSymStep z))
      (fun s => s.2 = true → GapBadEvent z s.1) (gapSymFlag_preserve z)
      (gapPrimGame D) (⟨[], [], []⟩, false) (by simp) y.1 y.2 hy.2 hy.1).trans_eq
    ((PMF.bind_pure_decide_apply_true _ _).symm.trans
      (congrFun (congrArg DFunLike.coe hbad_eq) true))
  exact hle.trans (add_le_add le_rfl hbad)

theorem detGapGame_apply_le [NeZero q] (hq : q.Prime) {qG qDDH qD : ℕ}
    {D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q))}
    (hG : ∀ g pk u, OracleComp.IsCostBounded omGapDhGroupCost (D g pk u) qG)
    (hDDH : ∀ g pk u, OracleComp.IsCostBounded omGapDhDdhCost (D g pk u) qDDH)
    (hD : ∀ g pk u, OracleComp.IsCostBounded omGapDhEvalCost (D g pk u) qD) :
    detGapGame k qD D true ≤
      (((3 * qG + 3 * qDDH + 3 * qD + k + 3).choose 2 * (qD + 1) +
        2 * qDDH * (qD + 1) + (qD + 2) : ℕ) : ℝ≥0∞) / q := by
  classical
  rw [detGapGame_eq_real]
  refine (PMF.bind_apply_le_add_on_support _ true fun z _ => detGapGame_pointwise_le D z).trans ?_
  have hcT := gapPrimGame_tabCost hG hDDH hD
  have hcDDH := gapPrimGame_ddhCost hDDH
  have hcD := gapPrimGame_dhCost hD
  have hwin : ((PMF.uniformOfFintype (Option (Fin k) → ZMod q)).bind fun z =>
      ((OracleComp.interpret gapSymOracle (gapPrimGame D)).run ⟨[], [], []⟩).bind fun y =>
        PMF.pure (truncWin z (y.1.map fun f i => ((f i).1, MvPolynomial.eval z (f i).2)))) true ≤
      ((qD + 2 : ℕ) : ℝ≥0∞) / q := by
    rw [PMF.bind_comm]
    refine PMF.bind_apply_le_on_support _ fun y hy => ?_
    obtain ⟨_, hout⟩ := gapSymInv_gapPrimGame D hy
    obtain ⟨_, _, hDlen⟩ := gapSymOracle_lengths hcT hcDDH hcD hy
    exact toOuterMeasure_gapSymWin_le hq hDlen hout
  have hbad : ((PMF.uniformOfFintype (Option (Fin k) → ZMod q)).bind fun z =>
      ((OracleComp.interpret gapSymOracle (gapPrimGame D)).run ⟨[], [], []⟩).bind fun y =>
        PMF.pure (decide (GapBadEvent z y.2))) true ≤
      (((3 * qG + 3 * qDDH + 3 * qD + k + 3).choose 2 * (qD + 1) +
        2 * qDDH * (qD + 1) : ℕ) : ℝ≥0∞) / q := by
    rw [PMF.bind_comm]
    refine PMF.bind_apply_le_on_support _ fun y hy => ?_
    rw [PMF.bind_pure_decide_apply_true]
    obtain ⟨hst, _⟩ := gapSymInv_gapPrimGame D hy
    obtain ⟨hTlen, hDDHlen, hDlen⟩ := gapSymOracle_lengths hcT hcDDH hcD hy
    exact toOuterMeasure_gapBad_le hq hst hTlen hDDHlen hDlen
  refine (add_le_add hwin hbad).trans_eq ?_
  rw [← ENNReal.add_div, ← Nat.cast_add, add_comm]

end GapDhInvariants

end Internal

/-! ### Public adaptive One-More Gap-DH lower bounds, Gap-CDH specialization, and witness -/

section GapDhBounds

variable {q : ℕ} {S : Type}

public section

/-- **Adaptive One-More Gap-DH lower bound in the Generic Group Model, sharp binomial form.**
For prime `q`, `k` challenge handles, and any randomized adversary `A` making at most `qG`
generic-group queries, `qDDH` full 3-element DDH queries, and `qD` adaptive DH-evaluation helper
queries on every path, with `N = 3 * qG + 3 * qDDH + 3 * qD + k + 3`,
`(ggmOmGapDhGame k qD A).succProbability <=
  (C(N, 2) * (qD + 1) + 2 * qDDH * (qD + 1) + (qD + 2)) / q`. -/
theorem succProbability_ggmOmGapDhGame_le_choose [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] (hq : q.Prime) {k qG qDDH qD : ℕ}
    {A : S → S → (Fin k → S) → ProbOracleComp (OmGapDhOracleSpec q S) (List (Fin k × S))}
    (hA : ∀ g pk u, IsOmGapDhBounded qG qDDH qD (A g pk u)) :
    (ggmOmGapDhGame k qD A).succProbability ≤
      (((3 * qG + 3 * qDDH + 3 * qD + k + 3).choose 2 * (qD + 1) +
        2 * qDDH * (qD + 1) + (qD + 2) : ℕ) : ℝ≥0) / q := by
  ennreal_to_nnreal [Game.succProbability] using
    (ggmOmGapDhGame_le_bind_detGapGame k qD A).trans
      (PMF.bind_apply_le_on_support _ fun j _ =>
        PMF.bind_apply_le_on_support _ fun Ω _ =>
          detGapGame_apply_le hq
            (fun g pk u => ProbOracleComp.isCostBounded_fixCoins
              (isOmGapDhBounded_relabelGapOut j hA g pk u).1 _)
            (fun g pk u => ProbOracleComp.isCostBounded_fixCoins
              (isOmGapDhBounded_relabelGapOut j hA g pk u).2.1 _)
            (fun g pk u => ProbOracleComp.isCostBounded_fixCoins
              (isOmGapDhBounded_relabelGapOut j hA g pk u).2.2 _))

/-- **Adaptive One-More Gap-DH lower bound in the Generic Group Model, quadratic form.** -/
theorem succProbability_ggmOmGapDhGame_le [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] (hq : q.Prime) {k qG qDDH qD : ℕ}
    {A : S → S → (Fin k → S) → ProbOracleComp (OmGapDhOracleSpec q S) (List (Fin k × S))}
    (hA : ∀ g pk u, IsOmGapDhBounded qG qDDH qD (A g pk u)) :
    (ggmOmGapDhGame k qD A).succProbability ≤
      (((3 * qG + 3 * qDDH + 3 * qD + k + 3 : ℝ≥0) ^ 2 / 2 + 2 * qDDH) * (qD + 1) +
        (qD + 2)) / q := by
  refine (succProbability_ggmOmGapDhGame_le_choose hq hA).trans ?_
  have hch := Nat.choose_le_pow_div (α := ℝ≥0) 2 (3 * qG + 3 * qDDH + 3 * qD + k + 3)
  rw [Nat.factorial_two] at hch
  push_cast at hch ⊢
  calc (((3 * qG + 3 * qDDH + 3 * qD + k + 3).choose 2 : ℝ≥0) * ((qD : ℝ≥0) + 1) +
          2 * (qDDH : ℝ≥0) * ((qD : ℝ≥0) + 1) + ((qD : ℝ≥0) + 2)) / (q : ℝ≥0)
      ≤ (((3 * qG + 3 * qDDH + 3 * qD + k + 3 : ℝ≥0) ^ 2 / 2) * ((qD : ℝ≥0) + 1) +
          2 * (qDDH : ℝ≥0) * ((qD : ℝ≥0) + 1) + ((qD : ℝ≥0) + 2)) / (q : ℝ≥0) := by gcongr
    _ = (((3 * qG + 3 * qDDH + 3 * qD + k + 3 : ℝ≥0) ^ 2 / 2 + 2 * (qDDH : ℝ≥0)) *
          ((qD : ℝ≥0) + 1) + ((qD : ℝ≥0) + 2)) / (q : ℝ≥0) := by ring

/-- **Generic-group Gap-CDH lower bound (`k = 1, qD = 0`) with full 3-element DDH oracle:**
an adversary making `qG` group queries, `qDDH` DDH queries, and `0` DH-evaluation queries solves
CDH with probability at most `(C(3 * qG + 3 * qDDH + 4, 2) + 2 * qDDH + 2) / q`. -/
theorem succProbability_ggmGapCdh_le_choose [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] (hq : q.Prime) {qG qDDH : ℕ}
    {A : S → S → (Fin 1 → S) → ProbOracleComp (OmGapDhOracleSpec q S) (List (Fin 1 × S))}
    (hA : ∀ g pk u, IsOmGapDhBounded qG qDDH 0 (A g pk u)) :
    (ggmOmGapDhGame 1 0 A).succProbability ≤
      (((3 * qG + 3 * qDDH + 4).choose 2 + 2 * qDDH + 2 : ℕ) : ℝ≥0) / q := by
  simpa using succProbability_ggmOmGapDhGame_le_choose hq hA

/-! #### Closed non-vacuous witness: `qD` adaptive `.dhEval` queries plus one `pk` guess -/

end

/-- Query `.dhEval` on the first `n` challenge handles and collect the resulting `(index, handle)`
claims. -/
private def gapQueryPrefix (k : ℕ) (u : Fin k → S) :
    ℕ → ProbOracleComp (OmGapDhOracleSpec q S) (List (Fin k × S))
  | 0 => pure []
  | n + 1 => do
    let rest ← gapQueryPrefix k u n
    if h : n < k then
      let r ← ProbOracleComp.query (spec := OmGapDhOracleSpec q S) (.dhEval (u ⟨n, h⟩))
      return (⟨n, h⟩, r.getD (u ⟨n, h⟩)) :: rest
    else
      return rest

private theorem isOmGapDhBounded_gapQueryPrefix (k : ℕ) (u : Fin k → S) :
    ∀ n : ℕ, IsOmGapDhBounded 0 0 n (gapQueryPrefix (q := q) k u n)
  | 0 => ⟨.pure _ 0, .pure _ 0, .pure _ 0⟩
  | n + 1 => by
    have ih := isOmGapDhBounded_gapQueryPrefix k u n
    refine ⟨(ih.1.bind (m := 0) fun _ => ?_).mono (by omega),
      (ih.2.1.bind (m := 0) fun _ => ?_).mono (by omega),
      (ih.2.2.bind (m := 1) fun _ => ?_).mono (by omega)⟩
    · split_ifs with h
      · exact ((OracleComp.IsCostBounded.query (Sum.inr (OmGapDhQuery.dhEval _))).bind_pure).mono
          (by simp [omGapDhGroupCost])
      · exact .pure _ 0
    · split_ifs with h
      · exact ((OracleComp.IsCostBounded.query (Sum.inr (OmGapDhQuery.dhEval _))).bind_pure).mono
          (by simp [omGapDhDdhCost])
      · exact .pure _ 0
    · split_ifs with h
      · exact ((OracleComp.IsCostBounded.query (Sum.inr (OmGapDhQuery.dhEval _))).bind_pure).mono
          (by simp [omGapDhEvalCost])
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem runOmGapDhLabeled_gapQueryPrefix (L : ZMod q ↪ S) (sk : ZMod q) {k : ℕ}
    (x : Fin k → ZMod q) :
    ∀ (n : ℕ) (hn : n ≤ k),
      runOmGapDhLabeled L sk (gapQueryPrefix k (fun i => L (x i)) n) =
        PMF.pure ((List.finRange n).reverse.map fun j =>
          (⟨j.val, lt_of_lt_of_le j.isLt hn⟩, L (sk * x ⟨j.val, lt_of_lt_of_le j.isLt hn⟩)))
  | 0, _ => by simp [gapQueryPrefix, runOmGapDhLabeled, interp_norm]
  | n + 1, hn => by
    have hlt : n < k := Nat.lt_of_succ_le hn
    simp only [gapQueryPrefix, runOmGapDhLabeled, interp_norm, pmf_norm]
    rw [← runOmGapDhLabeled, runOmGapDhLabeled_gapQueryPrefix L sk x n (Nat.le_of_succ_le hn),
      PMF.pure_bind]
    simp only [hlt, ↓reduceDIte, interp_norm, pmf_norm, omGapDhAnswer,
      Function.partialInv_left L.injective, Option.map_some, Option.getD_some]
    congr 1
    rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, ← List.map_reverse, List.map_map]
    rfl

private theorem prob_sk_eq_zero_or_x_eq_one [NeZero q] {k : ℕ} (idx : Fin k) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun sk =>
      (PMF.uniformOfFintype (Fin k → ZMod q)).bind fun x =>
        PMF.pure (decide (sk = 0 ∨ x idx = 1))) true =
      ((2 * q - 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2 := by
  have hproj (sk : ZMod q) :
      ((PMF.uniformOfFintype (Fin k → ZMod q)).bind fun x =>
        PMF.pure (decide (sk = 0 ∨ x idx = 1))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun y => PMF.pure (decide (sk = 0 ∨ y = 1)) := by
    rw [← PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin k => ZMod q) idx, PMF.bind_map]
    rfl
  simp_rw [hproj]
  rw [PMF.uniformOfFintype_bind_decide_or_eq_apply_true (0 : ZMod q) (1 : ZMod q), ZMod.card]
  congr 1
  refine (ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top ?_).symm
  norm_cast
  have := NeZero.pos q
  omega

public section

/-- Non-vacuous witness adversary for adaptive One-More Gap-DH: makes `0` `.group` queries, `0`
`.ddh` queries, and `qD` adaptive `.dhEval` queries on the first `qD` challenge handles, then
appends the `(qD)`-th challenge paired with `pk` (guessing `x qD = 1` or `sk = 0`). -/
def omGapDhHelperGuessAdv (k qD : ℕ) (hqD : qD < k) (_g pk : S) (u : Fin k → S) :
    ProbOracleComp (OmGapDhOracleSpec q S) (List (Fin k × S)) := do
  let prefixClaims ← gapQueryPrefix k u qD
  return (⟨qD, hqD⟩, pk) :: prefixClaims

/-- `omGapDhHelperGuessAdv` uses `0` `.group` queries, `0` `.ddh` queries, and at most `qD`
`.dhEval` helper queries. -/
theorem isOmGapDhBounded_omGapDhHelperGuessAdv (k qD : ℕ) (hqD : qD < k) (g pk : S)
    (u : Fin k → S) :
    IsOmGapDhBounded 0 0 qD (omGapDhHelperGuessAdv (q := q) k qD hqD g pk u) := by
  unfold omGapDhHelperGuessAdv
  have h := isOmGapDhBounded_gapQueryPrefix (q := q) k u qD
  exact ⟨h.1.bind_pure, h.2.1.bind_pure, h.2.2.bind_pure⟩

/-- **Non-vacuous witness for adaptive One-More Gap-DH:** for prime `q` and every `qD < k`,
`omGapDhHelperGuessAdv k qD hqD` wins `ggmOmGapDhGame k qD` with exact probability
`(2 * q - 1) / q ^ 2` (using `0` group queries, `0` DDH queries, and `qD` adaptive `.dhEval`
queries). -/
theorem succProbability_ggmOmGapDhGame_omGapDhHelperGuessAdv [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] (hq : q.Prime) (k qD : ℕ) (hqD : qD < k) :
    (ggmOmGapDhGame k qD (omGapDhHelperGuessAdv (q := q) (S := S) k qD hqD)).succProbability =
      ((2 * q - 1 : ℕ) : ℝ≥0) / (q : ℝ≥0) ^ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hmass : ggmOmGapDhGame k qD (omGapDhHelperGuessAdv (q := q) (S := S) k qD hqD) true =
      ((2 * q - 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2 := by
    unfold ggmOmGapDhGame omGapDhHelperGuessAdv
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    have hinner (L : ZMod q ↪ S) :
        ((PMF.uniformOfFintype (ZMod q)).bind fun sk =>
          (PMF.uniformOfFintype (Fin k → ZMod q)).bind fun x =>
            (runOmGapDhLabeled L sk (gapQueryPrefix k (fun i => L (x i)) qD >>= fun c =>
              pure ((⟨qD, hqD⟩, L sk) :: c))).bind fun claims =>
                PMF.pure (decide (qD < claims.length ∧ (claims.map Prod.fst).Nodup ∧
                  ∀ p ∈ claims, p.2 = L (sk * x p.1)))) true =
        ((2 * q - 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2 := by
      have hrun (sk : ZMod q) (x : Fin k → ZMod q) :
          (runOmGapDhLabeled L sk (gapQueryPrefix k (fun i => L (x i)) qD >>= fun c =>
            pure ((⟨qD, hqD⟩, L sk) :: c))).bind (fun claims =>
              PMF.pure (decide (qD < claims.length ∧ (claims.map Prod.fst).Nodup ∧
                ∀ p ∈ claims, p.2 = L (sk * x p.1)))) =
            PMF.pure (decide (sk = 0 ∨ x ⟨qD, hqD⟩ = 1)) := by
        simp only [runOmGapDhLabeled, interp_norm, pmf_norm]
        rw [← runOmGapDhLabeled, runOmGapDhLabeled_gapQueryPrefix L sk x qD hqD.le, PMF.pure_bind]
        refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
        have hnodup : ((⟨qD, hqD⟩ : Fin k) :: ((List.finRange qD).reverse.map fun j =>
            (⟨j.val, lt_of_lt_of_le j.isLt hqD.le⟩ : Fin k))).Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun hm => ?_, ?_⟩
          · obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
            exact Nat.ne_of_lt j.isLt (congrArg Fin.val hj)
          · exact (List.nodup_reverse.mpr (List.nodup_finRange qD)).map fun a b h =>
              Fin.ext (congrArg (Fin.val (n := k)) h)
        constructor
        · rintro ⟨-, -, hall⟩
          have heq : sk = sk * x ⟨qD, hqD⟩ := L.injective (hall _ (.head _))
          have hmul : sk * (x ⟨qD, hqD⟩ - 1) = 0 := by linear_combination -heq
          exact (mul_eq_zero.mp hmul).imp_right sub_eq_zero.mp
        · rintro (rfl | hx1)
          · refine ⟨by simp, by simpa [List.map_map, Function.comp_def] using hnodup,
              fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | htail
            · simp
            · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htail; simp
          · refine ⟨by simp, by simpa [List.map_map, Function.comp_def] using hnodup,
              fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | htail
            · simp [hx1]
            · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htail; rfl
      simp_rw [hrun]
      exact prob_sk_eq_zero_or_x_eq_one ⟨qD, hqD⟩
    rw [PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine le_antisymm ?_ ?_
  · ennreal_to_nnreal [Game.succProbability] using hmass.le
  · ennreal_to_nnreal [Game.succProbability] using hmass.ge

end

end GapDhBounds

end Cslib.Crypto.Models.GGMOneMore
