/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Derandomization
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Problems.SAT

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Complexity.Classes.BPP.PHCollapse
import CslibFrontier.Computability.Complexity.Classes.NP.SelfReduction
import CslibFrontier.Computability.Complexity.Classes.PH.SipserLautemann
import CslibFrontier.Computability.Complexity.Classes.RP.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.Units
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Positivity

/-!
# Self-reducibility collapses of `BPP`, `PH`, and `MA`

This module formalizes three classical structural results on bounded-error probabilistic polynomial
time and Merlin–Arthur derandomization:

1. **Ko (1982) self-reducibility collapse (`SAT ∈ BPP ⇒ SAT ∈ RP ⇒ NP = RP`)** [Ko1982],
   [AroraBarak09]: given a `BPP` decider for `SAT`, amplify its error to `2 ^ (-(|ψ| + 2))` via
   `Cslib.Complexity.mem_BPP_iff_forall_decidesWithErrorExponent` and plug the amplified decider
   (evaluated on prefixes of a shared random tape of length `p(SAT.queryBound |φ|)`) into
   `Cslib.Complexity.SAT.search`. Because `SAT.verifier` never accepts an unsatisfiable formula,
   false positives are zero; on any satisfiable formula `φ`, every canonical query `ψ` made by the
   exact self-reduction has `|φ| ≤ |ψ| ≤ SAT.queryBound |φ|`, so a union bound over the at most
   `|φ|` canonical queries leaves error at most `|φ| · 2 ^ (-(|φ| + 2)) ≤ 1 / 4 < 1 / 2`.
   `NP = RP` and `coNP = coRP` follow via `Cslib.Complexity.CookLevin.SAT_npComplete` and
   `Cslib.Complexity.PolyTimeReducible.mem_RP`.
2. **Zachos (1988) `NP encCNF ⊆ BPP encCNF ⇒ PH = Σ₂ = BPP = MA = AM`** [Zachos1988],
   [AroraBarak09]: combining `Cslib.Complexity.NP_eq_RP_of_NP_subset_BPP` with `RP ⊆ BPP` upgrades
   the single-encoding hypothesis `NP encCNF ⊆ BPP encCNF` to `NP encBits ⊆ BPP encBits`, whereupon
   `Cslib.Complexity.PH_eq_BPP_of_NP_encBits_subset_BPP`
   (`CslibFrontier/Computability/Complexity/Classes/BPP/PHCollapse.lean`) collapses `PH = BPP` for
   every encoding. Sandwiching `Σ₂`, `AM`, and `MA` between `BPP` and `PH` yields
   `PH = Σ₂ = BPP = MA = AM` alongside `NP = RP` and `coNP = coRP`.
3. **Impagliazzo–Wigderson (1997) worst-case `E` hardness ⇒ `MA = NP`**
   [ImpagliazzoWigderson1997], [SudanTrevisanVadhan2001], [AroraBarak07]: combines the
   Reed–Muller–Hadamard worst-case-to-average-case hardness amplification in
   `CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime` with
   `Cslib.Complexity.MA_eq_NP_of_isAverageCaseHard`.

## Main results

* `Cslib.Complexity.SAT_mem_RP_of_mem_BPP`: Ko (1982), `SAT ∈ BPP ⇒ SAT ∈ RP`.
* `Cslib.Complexity.NP_eq_RP_of_SAT_mem_BPP`, `Cslib.Complexity.NP_eq_RP_of_NP_subset_BPP`,
  `Cslib.Complexity.coNP_eq_coRP_of_NP_subset_BPP`: `NP = RP` and `coNP = coRP` from `SAT ∈ BPP`
  or `NP ⊆ BPP`.
* `Cslib.Complexity.PH_eq_BPP_of_NP_subset_BPP`: Zachos (1988), `NP encCNF ⊆ BPP encCNF ⇒ PH = BPP`.
* `Cslib.Complexity.collapse_lattice_of_NP_subset_BPP`: full collapse lattice
  `PH = Σ₂ = BPP = MA = AM`, `NP = RP`, `coNP = coRP` under `NP encCNF ⊆ BPP encCNF`.
* `Cslib.Complexity.MA_eq_NP_of_eventually_two_pow_le_complexity`: worst-case `2 ^ (γ n)` circuit
  hardness in `E` collapses `MA = NP`.

## References

* [K.-I. Ko, *Some Observations on the Probabilistic Algorithms and NP-Hard Problems*][Ko1982]
* [S. Zachos, *Probabilistic Quantifiers and Games*][Zachos1988]
* [R. Impagliazzo, A. Wigderson, *P = BPP if E requires exponential circuits: Derandomizing the
  XOR lemma*][ImpagliazzoWigderson1997]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07]
-/

public section

namespace Cslib.Complexity

open Finset Cslib.Logic.PL _root_.Turing.MultiTapeTM

variable {α : Type}

/-! ### Part 1: Ko (1982) self-reducibility collapse (`SAT ∈ BPP ⇒ SAT ∈ RP ⇒ NP = RP`) -/

private noncomputable def satQueryBoundPoly : Polynomial ℕ :=
  Polynomial.X + (Polynomial.X + 1) * (8 * Polynomial.X + 11)

private theorem eval_satQueryBoundPoly (L : ℕ) :
    satQueryBoundPoly.eval L = SAT.queryBound L := by
  simp only [satQueryBoundPoly, SAT.queryBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]

private def satSelfReduceQueries (D : CNF ℕ → Bool) (φ : CNF ℕ) :
    List ℕ → List (Literal ℕ) → List (CNF ℕ)
  | [], _ => []
  | v :: vs, answers =>
    (φ ++ SAT.units answers ++ [[(v, true)]]) ::
      satSelfReduceQueries D φ vs (SAT.selfReduceStep D φ answers v)

private theorem length_satSelfReduceQueries (D : CNF ℕ → Bool) (φ : CNF ℕ)
    (vs : List ℕ) (answers : List (Literal ℕ)) :
    (satSelfReduceQueries D φ vs answers).length = vs.length := by
  induction vs generalizing answers with
  | nil => rfl
  | cons v vs ih => simp only [satSelfReduceQueries, List.length_cons, ih]

private theorem length_mem_satSelfReduceQueries {D : CNF ℕ → Bool} {φ : CNF ℕ}
    (vs : List ℕ) (hvs : ∀ v ∈ vs, v ∈ φ.vars) (answers : List (Literal ℕ))
    (hanswers : ∀ a ∈ answers, a.1 ∈ φ.vars) (hlen : answers.length + vs.length ≤ φ.vars.length)
    {ψ : CNF ℕ} (hψ : ψ ∈ satSelfReduceQueries D φ vs answers) :
    (encCNF φ).length ≤ (encCNF ψ).length ∧
      (encCNF ψ).length ≤ SAT.queryBound (encCNF φ).length := by
  induction vs generalizing answers with
  | nil => simp [satSelfReduceQueries] at hψ
  | cons v vs ih =>
    rw [List.length_cons] at hlen
    rcases List.mem_cons.mp hψ with rfl | hmem
    · refine ⟨?_, SAT.length_query_le hanswers (by omega) (hvs v List.mem_cons_self)⟩
      rw [SAT.length_encCNF_append, SAT.length_encCNF_append]
      omega
    · refine ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        (SAT.selfReduceStep D φ answers v)
        (List.forall_mem_append.2
          ⟨hanswers, List.forall_mem_singleton.2 (hvs v List.mem_cons_self)⟩)
        (by simp only [SAT.selfReduceStep, List.length_append, List.length_singleton]; omega)
        hmem

private theorem foldl_selfReduceStep_eq_of_forall_mem {D Dstar : CNF ℕ → Bool} {φ : CNF ℕ}
    (vs : List ℕ) (answers : List (Literal ℕ))
    (hagree : ∀ ψ ∈ satSelfReduceQueries Dstar φ vs answers, D ψ = Dstar ψ) :
    vs.foldl (SAT.selfReduceStep D φ) answers = vs.foldl (SAT.selfReduceStep Dstar φ) answers := by
  induction vs generalizing answers with
  | nil => rfl
  | cons v vs ih =>
    have hhead : D (φ ++ SAT.units answers ++ [[(v, true)]]) =
        Dstar (φ ++ SAT.units answers ++ [[(v, true)]]) :=
      hagree _ List.mem_cons_self
    have hstep : SAT.selfReduceStep D φ answers v = SAT.selfReduceStep Dstar φ answers v := by
      simp only [SAT.selfReduceStep, hhead]
    rw [List.foldl_cons, List.foldl_cons, hstep]
    exact ih _ fun ψ hψ => hagree ψ (List.mem_cons_of_mem _ hψ)

private theorem satSearch_polyTime (p : Polynomial ℕ) {V : CNF ℕ × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encCNF encBits) encBool) :
    ComputableInPolyTime
      (fun x : CNF ℕ × List Bool =>
        SAT.verifier (x.1, SAT.search (fun ψ => V (ψ, x.2.take (p.eval (encCNF ψ).length))) x.1))
      (encProd encCNF encBits) encBool := by
  have hD : ComputableInPolyTime
      (fun z : (CNF ℕ × List Bool) × CNF ℕ => V (z.2, z.1.2.take (p.eval (encCNF z.2).length)))
      (encProd (encProd encCNF encBits) encCNF) encBool := by
    have hlen : ComputableInPolyTime
        (fun z : (CNF ℕ × List Bool) × CNF ℕ => p.eval (encCNF z.2).length)
        (encProd (encProd encCNF encBits) encCNF) encUnary :=
      (ComputableInPolyTime.unary_eval p).comp
        ((ComputableInPolyTime.encoding_length encCNF).comp (by polytime))
    exact hV.comp ((by polytime : ComputableInPolyTime
      (fun z : (CNF ℕ × List Bool) × CNF ℕ => z.2) _ encCNF).prod
      (ComputableInPolyTime.bitsTakeWithInput (by polytime) hlen))
  exact SAT.computableInPolyTime_verifier.comp
    ((by polytime : ComputableInPolyTime (fun x : CNF ℕ × List Bool => x.1) _ encCNF).prod
      (SAT.computableInPolyTime_search hD (by polytime)))

private theorem satSearch_completeness (p : Polynomial ℕ) {V : CNF ℕ × List Bool → Bool}
    (hVerr : DecidesWithErrorExponent encCNF (Polynomial.X + 2) p V SAT)
    {φ : CNF ℕ} (hφ : φ ∈ SAT) :
    let P : Polynomial ℕ := p.comp satQueryBoundPoly
    let W : CNF ℕ × List Bool → Bool := fun x =>
      SAT.verifier (x.1, SAT.search (fun ψ => V (ψ, x.2.take (p.eval (encCNF ψ).length))) x.1)
    2 ^ P.eval (encCNF φ).length ≤
      2 * (univ.filter fun r : Fin (P.eval (encCNF φ).length) → Bool =>
        W (φ, List.ofFn r) = true).card := by
  classical
  dsimp only
  let P : Polynomial ℕ := p.comp satQueryBoundPoly
  let D : (CNF ℕ × List Bool) → CNF ℕ → Bool :=
    fun x ψ => V (ψ, x.2.take (p.eval (encCNF ψ).length))
  let W : CNF ℕ × List Bool → Bool := fun x => SAT.verifier (x.1, SAT.search (D x) x.1)
  let Dstar : CNF ℕ → Bool := fun ψ => decide (ψ ∈ SAT)
  let Qs : List (CNF ℕ) := satSelfReduceQueries Dstar φ φ.vars []
  set K := P.eval (encCNF φ).length
  set L := (encCNF φ).length
  have hQs_len : Qs.length ≤ L := by
    simpa only [Qs, length_satSelfReduceQueries] using SAT.length_vars_le φ
  have hQs_bounds : ∀ ψ ∈ Qs, L ≤ (encCNF ψ).length ∧ (encCNF ψ).length ≤ SAT.queryBound L :=
    fun ψ hψ => length_mem_satSelfReduceQueries φ.vars (fun _ hv => hv) [] (by simp) (by simp) hψ
  have hbad_sub :
      (univ.filter fun r : Fin K → Bool => W (φ, List.ofFn r) = false) ⊆
        univ.biUnion fun i : Fin Qs.length =>
          univ.filter fun r : Fin K → Bool =>
            V (Qs[i], (List.ofFn r).take (p.eval (encCNF Qs[i]).length)) = !Dstar Qs[i] := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    by_contra hall
    simp only [mem_biUnion, mem_univ, mem_filter, true_and, not_exists] at hall
    have hagree : ∀ ψ ∈ Qs, D (φ, List.ofFn r) ψ = Dstar ψ := by
      intro ψ hψ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hψ
      have hi' := hall ⟨i, hi⟩
      cases hb : Dstar Qs[i] <;> cases hv : V (Qs[i], (List.ofFn r).take
        (p.eval (encCNF Qs[i]).length)) <;> simp_all [D]
    have hself : SAT.selfReduce (D (φ, List.ofFn r)) φ = SAT.selfReduce Dstar φ :=
      foldl_selfReduceStep_eq_of_forall_mem φ.vars [] hagree
    have htrue : W (φ, List.ofFn r) = true := by
      change SAT.verifier (φ, (SAT.selfReduce (D (φ, List.ofFn r)) φ).map Prod.snd) = true
      rw [hself]
      exact SAT.verifier_search (D := Dstar) (fun ψ _ => decide_eq_true_iff) hφ
    exact Bool.false_ne_true (hr.symm.trans htrue)
  have hquery_err (i : Fin Qs.length) :
      2 ^ (L + 2) *
        (univ.filter fun r : Fin K → Bool =>
          V (Qs[i], (List.ofFn r).take (p.eval (encCNF Qs[i]).length)) = !Dstar Qs[i]).card ≤
        2 ^ K := by
    obtain ⟨hL_le, hle_Q⟩ := hQs_bounds Qs[i] (List.getElem_mem i.isLt)
    set k := p.eval (encCNF Qs[i]).length
    have hkK : k ≤ K := by
      change p.eval (encCNF Qs[i]).length ≤ (p.comp satQueryBoundPoly).eval L
      rw [Polynomial.eval_comp, eval_satQueryBoundPoly]
      exact Polynomial.monotone_eval p hle_Q
    have herr : ErrorExponentAt encCNF (Polynomial.X + 2) p V Qs[i] (Dstar Qs[i]) := by
      by_cases hsat : Qs[i] ∈ SAT
      · simpa only [Dstar, decide_eq_true hsat] using (hVerr Qs[i]).1 hsat
      · simpa only [Dstar, decide_eq_false hsat] using (hVerr Qs[i]).2 hsat
    unfold ErrorExponentAt at herr
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] at herr
    have hpow_le : 2 ^ (L + 2) ≤ 2 ^ ((encCNF Qs[i]).length + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [BitString.card_filter_take hkK (fun u => V (Qs[i], u) = !Dstar Qs[i])]
    calc 2 ^ (L + 2) *
            (2 ^ (K - k) *
              (univ.filter fun u : Fin k → Bool => V (Qs[i], List.ofFn u) = !Dstar Qs[i]).card)
        = 2 ^ (K - k) * (2 ^ (L + 2) *
            (univ.filter fun u : Fin k → Bool => V (Qs[i], List.ofFn u) = !Dstar Qs[i]).card) := by
          ring
      _ ≤ 2 ^ (K - k) * (2 ^ ((encCNF Qs[i]).length + 2) *
            (univ.filter fun u : Fin k → Bool => V (Qs[i], List.ofFn u) = !Dstar Qs[i]).card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
      _ ≤ 2 ^ (K - k) * 2 ^ k := Nat.mul_le_mul_left _ herr
      _ = 2 ^ K := by rw [← pow_add, Nat.sub_add_cancel hkK]
  have hunion :
      2 ^ (L + 2) * (univ.filter fun r : Fin K → Bool => W (φ, List.ofFn r) = false).card ≤
        2 ^ L * 2 ^ K := by
    calc 2 ^ (L + 2) * (univ.filter fun r : Fin K → Bool => W (φ, List.ofFn r) = false).card
        ≤ 2 ^ (L + 2) * ∑ i : Fin Qs.length,
            (univ.filter fun r : Fin K → Bool =>
              V (Qs[i], (List.ofFn r).take (p.eval (encCNF Qs[i]).length)) = !Dstar Qs[i]).card :=
          Nat.mul_le_mul_left _ ((card_le_card hbad_sub).trans card_biUnion_le)
      _ = ∑ i : Fin Qs.length, 2 ^ (L + 2) *
            (univ.filter fun r : Fin K → Bool =>
              V (Qs[i], (List.ofFn r).take (p.eval (encCNF Qs[i]).length)) = !Dstar Qs[i]).card :=
          mul_sum ..
      _ ≤ ∑ _i : Fin Qs.length, 2 ^ K := sum_le_sum fun i _ => hquery_err i
      _ = Qs.length * 2 ^ K := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ L * 2 ^ K := Nat.mul_le_mul_right _ hQs_len
      _ ≤ 2 ^ L * 2 ^ K := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have h4 :
      4 * (univ.filter fun r : Fin K → Bool => W (φ, List.ofFn r) = false).card ≤ 2 ^ K := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos L)
    calc 2 ^ L * (4 * (univ.filter fun r : Fin K → Bool => W (φ, List.ofFn r) = false).card)
        = 2 ^ (L + 2) * (univ.filter fun r : Fin K → Bool => W (φ, List.ofFn r) = false).card := by
          rw [pow_add]; ring
      _ ≤ 2 ^ L * 2 ^ K := hunion
  have hsum := acceptCount_add_card_filter_eq_false (V := W) (a := φ) (n := K)
  dsimp only [acceptCount, W, D] at hsum h4 ⊢
  omega

/-- **Ko's theorem (1982), `SAT` version** [Ko1982], [AroraBarak09]: if `SAT ∈ BPP`, then
randomized self-reduction places `SAT ∈ RP` (zero false positives, one-sided error ≤ 1/2). -/
theorem SAT_mem_RP_of_mem_BPP (h : SAT ∈ BPP encCNF) : SAT ∈ RP encCNF := by
  classical
  obtain ⟨p, V, hV, hVerr⟩ :=
    mem_BPP_iff_forall_decidesWithErrorExponent.mp h (Polynomial.X + 2)
  let W : CNF ℕ × List Bool → Bool := fun x =>
    SAT.verifier (x.1, SAT.search (fun ψ => V (ψ, x.2.take (p.eval (encCNF ψ).length))) x.1)
  refine ⟨p.comp satQueryBoundPoly, W, satSearch_polyTime p hV,
    fun φ => ⟨fun hφ => satSearch_completeness p hVerr hφ, fun hφ r => ?_⟩⟩
  cases hval : W (φ, List.ofFn r)
  · rfl
  · exact absurd ⟨SAT.assignment φ (SAT.search _ φ), hval⟩ hφ

/-- **Ko's theorem (1982)** [Ko1982], [AroraBarak09]: if `SAT ∈ BPP`, then `NP = RP` for every
instance encoding. -/
theorem NP_eq_RP_of_SAT_mem_BPP (h : SAT ∈ BPP encCNF) (enc : α ↪ List Bool) :
    NP enc = RP enc :=
  Set.Subset.antisymm
    (fun _ hA => (CookLevin.SAT_npComplete.2 enc _ hA).mem_RP (SAT_mem_RP_of_mem_BPP h))
    RP_subset_NP

/-- **Ko's theorem (1982), class form** [Ko1982], [AroraBarak09]: if `NP ⊆ BPP` on CNF formulas,
then `NP = RP` for every instance encoding. -/
theorem NP_eq_RP_of_NP_subset_BPP (h : NP encCNF ⊆ BPP encCNF) (enc : α ↪ List Bool) :
    NP enc = RP enc :=
  NP_eq_RP_of_SAT_mem_BPP (h SAT.mem_NP) enc

/-- **Ko's theorem (1982), complement form** [Ko1982], [AroraBarak09]: if `NP ⊆ BPP` on CNF
formulas, then `coNP = coRP` for every instance encoding. -/
theorem coNP_eq_coRP_of_NP_subset_BPP (h : NP encCNF ⊆ BPP encCNF) (enc : α ↪ List Bool) :
    coNP enc = coRP enc := by
  ext A
  rw [mem_coNP, mem_coRP, NP_eq_RP_of_NP_subset_BPP h enc]

/-! ### Part 2: Zachos (1988) `NP ⊆ BPP ⇒ PH = Σ₂ = BPP = MA = AM` -/

/-- **Zachos's theorem (1988): `NP ⊆ BPP ⇒ PH = BPP`** [Zachos1988], [AroraBarak09]: if `NP ⊆ BPP`
on CNF formulas, then the entire polynomial hierarchy collapses to `BPP` for every instance
encoding. -/
theorem PH_eq_BPP_of_NP_subset_BPP (h : NP encCNF ⊆ BPP encCNF) (enc : α ↪ List Bool) :
    PH enc = BPP enc :=
  PH_eq_BPP_of_NP_encBits_subset_BPP
    ((NP_eq_RP_of_NP_subset_BPP h encBits).symm ▸ RP_subset_BPP)

/-- **Full collapse lattice under `NP ⊆ BPP`** [Ko1982], [Zachos1988], [AroraBarak09]: if
`NP ⊆ BPP` on CNF formulas, then `PH = Σ₂ = BPP = MA = AM`, `NP = RP`, and `coNP = coRP` for
every instance encoding. -/
theorem collapse_lattice_of_NP_subset_BPP (h : NP encCNF ⊆ BPP encCNF) (enc : α ↪ List Bool) :
    PH enc = SigmaP 2 enc ∧ PH enc = BPP enc ∧ NP enc = RP enc ∧
      coNP enc = coRP enc ∧ MA enc = BPP enc ∧ AM enc = BPP enc := by
  have hPH_BPP : PH enc = BPP enc := PH_eq_BPP_of_NP_subset_BPP h enc
  have hPH_Sigma2 : PH enc = SigmaP 2 enc :=
    Set.Subset.antisymm (hPH_BPP ▸ BPP_subset_SigmaP_two) (SigmaP_subset_PH 2)
  have hAM_BPP : AM enc = BPP enc :=
    Set.Subset.antisymm (AM_subset_PH.trans hPH_BPP.subset) BPP_subset_AM
  have hMA_BPP : MA enc = BPP enc :=
    Set.Subset.antisymm (MA_subset_AM.trans hAM_BPP.subset) BPP_subset_MA
  exact ⟨hPH_Sigma2,
    hPH_BPP,
    NP_eq_RP_of_NP_subset_BPP h enc,
    coNP_eq_coRP_of_NP_subset_BPP h enc,
    hMA_BPP,
    hAM_BPP⟩

/-! ### Part 3: Impagliazzo–Wigderson (1997) worst-case `E` hardness ⇒ `MA = NP` -/

/-- **Impagliazzo–Wigderson (1997) + Babai `MA = NP` from worst-case `E` hardness**
[ImpagliazzoWigderson1997], [SudanTrevisanVadhan2001], [AroraBarak07]: if some language `L ∈ E`
requires De Morgan circuits of size `2 ^ (γ n)` at all sufficiently large input lengths `n` for
some `γ > 0`, then `MA enc = NP enc` for every instance encoding `enc`. -/
theorem MA_eq_NP_of_eventually_two_pow_le_complexity {L : Language Bool}
    (hL : (L : Set (List Bool)) ∈ E encBits) {γ : ℝ} (hγ : 0 < γ)
    (hard : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (γ * n) ≤ Circuits.complexity Circuits.Boolean.interpretation
        (Circuits.single (L.slice n)))
    (enc : α ↪ List Bool) : MA enc = NP enc :=
  MA_eq_NP_of_isAverageCaseHard
    (HardnessEncoding.encodedLanguage_mem_E hL (HardnessEncoding.blockFactor γ))
    (c := HardnessEncoding.hardnessDivisor γ)
    (by unfold HardnessEncoding.hardnessDivisor; positivity)
    (by simpa only [HardnessEncoding.slice_encodedLanguage] using
      HardnessEncoding.eventually_isAverageCaseHard_encodedSlice hγ hard)
    enc

end Cslib.Complexity
