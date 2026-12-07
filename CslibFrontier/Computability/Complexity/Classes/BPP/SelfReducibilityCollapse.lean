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
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Classical
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Collapse
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Complexity.Classes.BPP.KarpLipton
import CslibFrontier.Computability.Complexity.Classes.NP.SelfReduction
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Classes.PH.SipserLautemann
import CslibFrontier.Computability.Complexity.Classes.RP.Reduction
import CslibFrontier.Computability.Complexity.Classes.RelaxedError
import CslibFrontier.Computability.Complexity.Classes.RepeatedTrials
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.Units
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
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
2. **Zachos (1988) oracle lowness (`BPP^BPP = BPP`) and `NP ⊆ BPP ⇒ PH = BPP = MA = AM`**
   [Zachos1988], [AroraBarak09]: for any `A ∈ BPP encBits` and `L ∈ BPPWithOracle A enc`, extract
   the deterministic finite oracle machine behind the `BPP^A` verifier via
   `Cslib.Probability.IsOraclePPTOn.exists_fin_run_pure_false` (clock `N = Tpoly(|enc a|)`), and
   replace each oracle query `q` (which has length `≤ N`) by a fresh majority vote of `12 (N + 4)`
   runs of `A`'s `BPP` decider on independent blocks of the second random string `s`. By a union
   bound over the `N` clock steps, for every fixed `(a, r)` the simulated run matches the true
   `A`-oracle run on at least `15 / 16` of the strings `s`, yielding overall accuracy at least
   `(2 / 3) · (15 / 16) = 5 / 8 = 1 / 2 + 1 / 8`, which amplifies back to `BPP` via
   `Cslib.Complexity.boundedErrorAt_repeatMajority_sq`. Under `NP ⊆ BPP`, every `AM` language lies
   in `BPP^NP ⊆ BPP^BPP = BPP`, and `coNP ⊆ BPP ⊆ AM` invokes Boppana–Håstad–Zachos
   (`Cslib.Complexity.PH_eq_SigmaP_two_of_coNP_subset_AM`,
   `Cslib.Complexity.SigmaP_two_eq_AM_of_coNP_subset_AM`) to collapse the entire lattice
   `PH = Σ₂ = BPP = MA = AM`, alongside `NP = RP` and `coNP = coRP`.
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
* `Cslib.Complexity.BPP_subset_BPPWithOracle`: `BPP enc ⊆ BPPWithOracle A enc` for every oracle `A`.
* `Cslib.Complexity.BPPWithOracle_eq_BPP`: Zachos (1988), `BPP^A = BPP` for every `A ∈ BPP`.
* `Cslib.Complexity.PH_eq_BPP_of_NP_subset_BPP`: Zachos (1988), `NP ⊆ BPP ⇒ PH = BPP`.
* `Cslib.Complexity.collapse_lattice_of_NP_subset_BPP`: full collapse lattice
  `PH = Σ₂ = BPP = MA = AM`, `NP = RP`, `coNP = coRP` under `NP ⊆ BPP`.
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

open Finset Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapePTM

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

/-- **Ko's theorem (1982), `SAT` version** [Ko1982], [AroraBarak09]: if `SAT ∈ BPP`, then
randomized self-reduction places `SAT ∈ RP` (zero false positives, one-sided error ≤ 1/2). -/
theorem SAT_mem_RP_of_mem_BPP (h : SAT ∈ BPP encCNF) : SAT ∈ RP encCNF := by
  classical
  obtain ⟨p, V, hV, hVerr⟩ :=
    mem_BPP_iff_forall_decidesWithErrorExponent.mp h (Polynomial.X + 2)
  let P : Polynomial ℕ := p.comp satQueryBoundPoly
  let D : (CNF ℕ × List Bool) → CNF ℕ → Bool :=
    fun x ψ => V (ψ, x.2.take (p.eval (encCNF ψ).length))
  let W : CNF ℕ × List Bool → Bool :=
    fun x => SAT.verifier (x.1, SAT.search (D x) x.1)
  have hD : ComputableInPolyTime (fun z : (CNF ℕ × List Bool) × CNF ℕ => D z.1 z.2)
      (encProd (encProd encCNF encBits) encCNF) encBool := by
    have hlen : ComputableInPolyTime
        (fun z : (CNF ℕ × List Bool) × CNF ℕ => p.eval (encCNF z.2).length)
        (encProd (encProd encCNF encBits) encCNF) encUnary :=
      (ComputableInPolyTime.unary_eval p).comp
        ((ComputableInPolyTime.encoding_length encCNF).comp (.snd _ _))
    exact hV.comp ((ComputableInPolyTime.snd _ _).prod
      (ComputableInPolyTime.bitsTakeWithInput
        ((ComputableInPolyTime.snd encCNF encBits).comp (.fst _ _)) hlen))
  have hW : ComputableInPolyTime W (encProd encCNF encBits) encBool :=
    SAT.computableInPolyTime_verifier.comp
      ((ComputableInPolyTime.fst encCNF encBits).prod
        (SAT.computableInPolyTime_search hD (.fst encCNF encBits)))
  refine ⟨P, W, hW, fun φ => ⟨fun hφ => ?_, fun hφ r => ?_⟩⟩
  · -- Completeness: union bound over the at most `|encCNF φ|` canonical self-reduction queries
    let Dstar : CNF ℕ → Bool := fun ψ => decide (ψ ∈ SAT)
    let Qs : List (CNF ℕ) := satSelfReduceQueries Dstar φ φ.vars []
    set K := P.eval (encCNF φ).length
    set L := (encCNF φ).length
    have hQs_len : Qs.length ≤ L := by
      simpa only [Qs, length_satSelfReduceQueries] using SAT.length_vars_le φ
    have hQs_bounds : ∀ ψ ∈ Qs, L ≤ (encCNF ψ).length ∧ (encCNF ψ).length ≤ SAT.queryBound L :=
      fun ψ hψ => length_mem_satSelfReduceQueries φ.vars (fun _ hv => hv) [] (by simp)
        (by simp) hψ
    -- Every `r` on which `W` rejects must err on some canonical query `ψ ∈ Qs`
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
    -- Per-query error bound: at most a `2 ^ (-(L + 2))` fraction of `K`-bit strings err
    have hquery_err (i : Fin Qs.length) :
        2 ^ (L + 2) *
          (univ.filter fun r : Fin K → Bool =>
            V (Qs[i], (List.ofFn r).take (p.eval (encCNF Qs[i]).length)) = !Dstar Qs[i]).card ≤
          2 ^ K := by
      have hmem : Qs[i] ∈ Qs := List.getElem_mem i.isLt
      obtain ⟨hL_le, hle_Q⟩ := hQs_bounds Qs[i] hmem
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
      have htake := BitString.card_filter_take hkK
        (fun u => V (Qs[i], u) = !Dstar Qs[i])
      rw [htake]
      calc 2 ^ (L + 2) *
              (2 ^ (K - k) *
                (univ.filter fun u : Fin k → Bool => V (Qs[i], List.ofFn u) = !Dstar Qs[i]).card)
          = 2 ^ (K - k) *
              (2 ^ (L + 2) *
                (univ.filter fun u : Fin k → Bool =>
                  V (Qs[i], List.ofFn u) = !Dstar Qs[i]).card) := by ring
        _ ≤ 2 ^ (K - k) *
              (2 ^ ((encCNF Qs[i]).length + 2) *
                (univ.filter fun u : Fin k → Bool =>
                  V (Qs[i], List.ofFn u) = !Dstar Qs[i]).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
        _ ≤ 2 ^ (K - k) * 2 ^ k := Nat.mul_le_mul_left _ herr
        _ = 2 ^ K := by rw [← pow_add, Nat.sub_add_cancel hkK]
    -- Union bound across all `Qs.length ≤ L ≤ 2 ^ L` queries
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
          = 2 ^ (L + 2) *
              (univ.filter fun r : Fin K → Bool => W (φ, List.ofFn r) = false).card := by
            rw [pow_add]; ring
        _ ≤ 2 ^ L * 2 ^ K := hunion
    have hsum := acceptCount_add_card_filter_eq_false (V := W) (a := φ) (n := K)
    omega
  · -- Zero false positives: any accepting witness proves `φ ∈ SAT`
    cases hval : W (φ, List.ofFn r)
    · rfl
    · exact absurd ⟨SAT.assignment φ (SAT.search (D (φ, List.ofFn r)) φ), hval⟩ hφ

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

/-! ### Part 2: Zachos (1988) `BPP^BPP = BPP` and `NP ⊆ BPP ⇒ PH = BPP = MA = AM` -/

/-- Every problem in `BPP` is in `BPP` relative to any oracle `A`. -/
theorem BPP_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    BPP enc ⊆ BPPWithOracle A enc :=
  fun _ ⟨p, V, hV, hL⟩ => ⟨p, V, hV.computableInPolyTimeWithOracle A, hL⟩

/-- If two Boolean oracles agree on every pending request encountered during the first `N` steps
of `machine`'s coin-fixed run, then both oracles yield identical configurations after `N` steps. -/
theorem iterate_answerStep_eq_of_forall_lt {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (g₁ g₂ : List Bool → Bool) (init : FiniteConfig k Bool Control Operation) (N : ℕ)
    (hagree : ∀ i < N,
      g₂ (machine.pendingRequest ((machine.answerStep (fun q => [g₁ q.2]))^[i] init)) =
        g₁ (machine.pendingRequest ((machine.answerStep (fun q => [g₁ q.2]))^[i] init))) :
    (machine.answerStep (fun q => [g₂ q.2]))^[N] init =
      (machine.answerStep (fun q => [g₁ q.2]))^[N] init := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hprev := ih fun i hi => hagree i (Nat.lt_succ_of_lt hi)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev,
      machine.answerStep_bit g₂, machine.answerStep_bit g₁, hagree N (Nat.lt_succ_self N)]

/-- Iterated `answerStep` against a one-bit oracle satisfies `FiniteConfig.SpaceBound`. -/
private theorem spaceBound_iterate_answerStep {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) (input : List Bool) (i : ℕ) :
    FiniteConfig.SpaceBound input.length i 1
      ((machine.answerStep fun q => [g q.2])^[i] (FiniteConfig.init machine.initial input)) := by
  induction i with
  | zero => exact FiniteConfig.spaceBound_init _ _ _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact machine.spaceBound_answerStep g ih

/-- Second random-tape length polynomial for simulating an oracle `A ∈ BPP` over `Tpoly n` steps:
`12 * (Tpoly n + 4) * pA (Tpoly n)`. -/
private noncomputable def simSpoly (Tpoly pA : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 12 * (Tpoly + Polynomial.C 4) * pA.comp Tpoly

/-- Amplified oracle simulation using `2 * 6 * (Tpoly n + 4)` majority rows of width
`pA (Tpoly n)` drawn from the second random string `par.2`. -/
private def simOracle (Tpoly pA : Polynomial ℕ) (VA : List Bool × List Bool → Bool)
    (par : ℕ × List Bool) (q : List Bool) : Bool :=
  let N := Tpoly.eval par.1
  let M := pA.eval N
  let R := 6 * (N + 4)
  decide (R < (List.range (2 * R)).countP fun j =>
    VA (q, (BitString.listRow M j par.2).take (pA.eval q.length)))

private theorem computableInPolyTime_simOracle (Tpoly pA : Polynomial ℕ)
    {VA : List Bool × List Bool → Bool}
    (hVA : ComputableInPolyTime VA (encProd encBits encBits) encBool) :
    ComputableInPolyTime (fun z : (ℕ × List Bool) × List Bool => simOracle Tpoly pA VA z.1 z.2)
      (encProd (encProd encUnary encBits) encBits) encBool := by
  have hn : ComputableInPolyTime (fun z : (ℕ × List Bool) × List Bool => z.1.1)
      (encProd (encProd encUnary encBits) encBits) encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _)
  have hN : ComputableInPolyTime (fun z : (ℕ × List Bool) × List Bool => Tpoly.eval z.1.1)
      (encProd (encProd encUnary encBits) encBits) encUnary :=
    (ComputableInPolyTime.unary_eval Tpoly).comp hn
  have hM : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => pA.eval (Tpoly.eval z.1.1))
      (encProd (encProd encUnary encBits) encBits) encUnary :=
    (ComputableInPolyTime.unary_eval pA).comp hN
  have hR : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => 6 * (Tpoly.eval z.1.1 + 4))
      (encProd (encProd encUnary encBits) encBits) encUnary := by
    have hRpoly : ComputableInPolyTime
        (fun z : (ℕ × List Bool) × List Bool =>
          (Polynomial.C 6 * (Tpoly + Polynomial.C 4)).eval z.1.1)
        (encProd (encProd encUnary encBits) encBits) encUnary :=
      (ComputableInPolyTime.unary_eval _).comp hn
    exact hRpoly.of_enc_eq fun z => by
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
  have h2R : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => 2 * (6 * (Tpoly.eval z.1.1 + 4)))
      (encProd (encProd encUnary encBits) encBits) encUnary := by
    have h2Rpoly : ComputableInPolyTime
        (fun z : (ℕ × List Bool) × List Bool =>
          (Polynomial.C 2 * (Polynomial.C 6 * (Tpoly + Polynomial.C 4))).eval z.1.1)
        (encProd (encProd encUnary encBits) encBits) encUnary :=
      (ComputableInPolyTime.unary_eval _).comp hn
    exact h2Rpoly.of_enc_eq fun z => by
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
  have hrange : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => List.range (2 * (6 * (Tpoly.eval z.1.1 + 4))))
      (encProd (encProd encUnary encBits) encBits) (encList encUnary) := by
    fun_prop
  have htest : ComputableInPolyTime
      (fun u : ((ℕ × List Bool) × List Bool) × ℕ =>
        VA (u.1.2,
          (BitString.listRow (pA.eval (Tpoly.eval u.1.1.1)) u.2 u.1.1.2).take
            (pA.eval u.1.2.length)))
      (encProd (encProd (encProd encUnary encBits) encBits) encUnary) encBool := by
    have hq : ComputableInPolyTime
        (fun u : ((ℕ × List Bool) × List Bool) × ℕ => u.1.2)
        (encProd (encProd (encProd encUnary encBits) encBits) encUnary) encBits :=
      (ComputableInPolyTime.snd (encProd encUnary encBits) encBits).comp (.fst _ _)
    have hs : ComputableInPolyTime
        (fun u : ((ℕ × List Bool) × List Bool) × ℕ => u.1.1.2)
        (encProd (encProd (encProd encUnary encBits) encBits) encUnary) encBits :=
      ((ComputableInPolyTime.snd encUnary encBits).comp (.fst _ _)).comp (.fst _ _)
    have hrow : ComputableInPolyTime
        (fun u : ((ℕ × List Bool) × List Bool) × ℕ =>
          BitString.listRow (pA.eval (Tpoly.eval u.1.1.1)) u.2 u.1.1.2)
        (encProd (encProd (encProd encUnary encBits) encBits) encUnary) encBits :=
      ComputableInPolyTime.bitsRowWithInput (hM.comp (.fst _ _)) (.snd _ _) hs
    have hqlen : ComputableInPolyTime
        (fun u : ((ℕ × List Bool) × List Bool) × ℕ => pA.eval u.1.2.length)
        (encProd (encProd (encProd encUnary encBits) encBits) encUnary) encUnary :=
      (ComputableInPolyTime.unary_eval pA).comp
        ((ComputableInPolyTime.encoding_length encBits).comp hq)
    exact hVA.comp (hq.prod (ComputableInPolyTime.bitsTakeWithInput hrow hqlen))
  exact ComputableInPolyTime.unary_lt' hR
    (ComputableInPolyTime.countPWithInput (encA := encUnary) hrange htest)

open Classical in
/-- Single-query amplification bound: `simOracle` errs with probability at most
`2 ^ (-(Tpoly.eval n + 4))` on every query `q` of length at most `Tpoly.eval n`. -/
private theorem simOracle_error_bound {A : Set (List Bool)} {Tpoly pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVA_dec : DecidesWithBoundedError encBits pA VA A)
    (n : ℕ) (q : List Bool) (hq : q.length ≤ Tpoly.eval n) :
    2 ^ (Tpoly.eval n + 4) *
      (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
        simOracle Tpoly pA VA (n, List.ofFn s) q = !decide (q ∈ A)).card ≤
      2 ^ (simSpoly Tpoly pA).eval n := by
  set N := Tpoly.eval n
  set M := pA.eval N
  set R := 6 * (N + 4)
  set gq := decide (q ∈ A)
  have hS : (simSpoly Tpoly pA).eval n = 2 * R * M := by
    simp only [simSpoly, R, M, N, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_comp]
    ring
  have hq_le_M : pA.eval q.length ≤ M := Polynomial.monotone_eval pA hq
  have hgood_single : 2 * 2 ^ M ≤
      3 * (univ.filter fun u : BitString M =>
        VA (q, (List.ofFn u).take (pA.eval q.length)) = gq).card := by
    have hdec : BoundedErrorAt encBits pA VA q gq := by
      by_cases hqA : q ∈ A
      · simpa only [gq, decide_eq_true hqA] using (hVA_dec q).1 hqA
      · simpa only [gq, decide_eq_false hqA] using (hVA_dec q).2 hqA
    exact BitString.mul_two_pow_le_mul_card_filter_take hq_le_M
      (fun w => VA (q, w) = gq) hdec
  have hmaj := BitString.two_pow_mul_card_filter_card_filter_block_le (m := M) (e := N + 4)
    (R := R) rfl (fun u : BitString M => VA (q, (List.ofFn u).take (pA.eval q.length)) = gq)
    hgood_single
  rw [hS]
  refine (Nat.mul_le_mul_left _ (card_le_card fun s hs => ?_)).trans hmaj
  simp only [mem_filter, mem_univ, true_and] at hs ⊢
  have hcount :
      (List.range (2 * R)).countP
          (fun j => VA (q, (BitString.listRow M j (List.ofFn s)).take (pA.eval q.length))) =
        (univ.filter fun j : Fin (2 * R) =>
          VA (q, (List.ofFn (BitString.block s j)).take (pA.eval q.length)) = true).card := by
    rw [List.countP_range_eq_card_filter]
    refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
    rw [BitString.listRow_eq_ofFn (count := 2 * R) M j (List.ofFn s), BitString.ofList_ofFn]
  have hsim_eq : simOracle Tpoly pA VA (n, List.ofFn s) q =
      decide (R < (univ.filter fun j : Fin (2 * R) =>
        VA (q, (List.ofFn (BitString.block s j)).take (pA.eval q.length)) = true).card) := by
    simpa only [simOracle, N, M, R] using congrArg (fun t => decide (R < t)) hcount
  rw [hsim_eq] at hs
  cases hb : gq
  · rw [hb, Bool.not_false, decide_eq_true_iff] at hs
    have hpart := card_filter_add_card_filter_not
      (s := (univ : Finset (Fin (2 * R))))
      (fun j => VA (q, (List.ofFn (BitString.block s j)).take (pA.eval q.length)) = true)
    have hflip :
        (univ.filter fun j : Fin (2 * R) =>
          ¬VA (q, (List.ofFn (BitString.block s j)).take (pA.eval q.length)) = true) =
        (univ.filter fun j : Fin (2 * R) =>
          VA (q, (List.ofFn (BitString.block s j)).take (pA.eval q.length)) = false) := by
      ext j; simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true]
    rw [hflip, card_univ, Fintype.card_fin] at hpart
    omega
  · rw [hb, Bool.not_true, decide_eq_false_iff_not, not_lt] at hs
    exact hs

/-- Simulated `BPP` verifier obtained by running `machine` for `Tpoly(|enc x.1|)` steps on
`(x.1, x.2.take (p(|enc x.1|)))`, answering every oracle query via `simOracle` using
`x.2.drop (p(|enc x.1|))`. -/
private def simVerifier {k m : ℕ} (enc : α ↪ List Bool)
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p Tpoly pA : Polynomial ℕ)
    (VA : List Bool × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let r := x.2.take (p.eval n)
  let s := x.2.drop (p.eval n)
  let step := machine.answerStep fun q => [simOracle Tpoly pA VA (n, s) q.2]
  let init := FiniteConfig.init machine.initial (encProd enc encBits (x.1, r))
  (step^[Tpoly.eval n] init).tapes.output.headD false

private theorem computableInPolyTime_simVerifier {k m : ℕ} (enc : α ↪ List Bool)
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p Tpoly pA : Polynomial ℕ)
    {VA : List Bool × List Bool → Bool}
    (hVA : ComputableInPolyTime VA (encProd encBits encBits) encBool) :
    ComputableInPolyTime (simVerifier enc machine p Tpoly pA VA) (encProd enc encBits) encBool := by
  have hgSim := computableInPolyTime_simOracle Tpoly pA hVA
  let stepSim : (ℕ × List Bool) → FiniteConfig k Bool (Fin m) Unit →
      FiniteConfig k Bool (Fin m) Unit :=
    fun par cfg => machine.answerStep (fun q => [simOracle Tpoly pA VA par q.2]) cfg
  have hstepSim : ComputableInPolyTime
      (fun u : (ℕ × List Bool) × FiniteConfig k Bool (Fin m) Unit => stepSim u.1 u.2)
      (encProd (encProd encUnary encBits) encFiniteConfig) encFiniteConfig := by
    refine (ComputableInPolyTime.ite (encC := encBool)
      ((ComputableInPolyTime.of_finite Option.isSome).comp
        (machine.pendingQuery_pt.comp (.snd _ _)))
      (machine.receiveBit_pt.comp ((ComputableInPolyTime.snd _ _).prod
        (hgSim.comp ((ComputableInPolyTime.fst _ _).prod
          (machine.pendingRequest_pt.comp (.snd _ _))))))
      (machine.localStep_pt.comp (.snd _ _))).of_enc_eq fun u => ?_
    exact congrArg encFiniteConfig
      (machine.answerStep_bit (fun q => simOracle Tpoly pA VA u.1 q) u.2)
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have halen : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
      (encProd enc encBits) encUnary :=
    (ComputableInPolyTime.encoding_length enc).comp (.fst _ _)
  have hplen : ComputableInPolyTime (fun x : α × List Bool => p.eval (enc x.1).length)
      (encProd enc encBits) encUnary :=
    (ComputableInPolyTime.unary_eval p).comp halen
  have hpar : ComputableInPolyTime
      (fun x : α × List Bool => ((enc x.1).length, x.2.drop (p.eval (enc x.1).length)))
      (encProd enc encBits) (encProd encUnary encBits) :=
    halen.prod (ComputableInPolyTime.bitsDropWithInput (.snd _ _) hplen)
  have hcount : ComputableInPolyTime (fun x : α × List Bool => Tpoly.eval (enc x.1).length)
      (encProd enc encBits) encUnary :=
    (ComputableInPolyTime.unary_eval Tpoly).comp halen
  let inputWord : α × List Bool → List Bool :=
    fun x => encProd enc encBits (x.1, x.2.take (p.eval (enc x.1).length))
  have hword : ComputableInPolyTime inputWord (encProd enc encBits) encBits :=
    ((ComputableInPolyTime.fst enc encBits).prod
      (ComputableInPolyTime.bitsTakeWithInput (.snd _ _) hplen)).of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime
      (fun x : α × List Bool =>
        FiniteConfig.init (k := k) (Oracle := Unit) machine.initial (inputWord x))
      (encProd enc encBits) encFiniteConfig :=
    ComputableInPolyTime.finiteConfig_init hword machine.initial
  let Bpoly : Polynomial ℕ :=
    Polynomial.C cf * (2 * Polynomial.X + 1 + p + Tpoly + 2)
  have hB : PolyBounded (fun x : α × List Bool => (encProd enc encBits x).length)
      (fun x : α × List Bool => Bpoly.eval (encProd enc encBits x).length) := by
    have hBpt : ComputableInPolyTime
        (fun x : α × List Bool => Bpoly.eval (encProd enc encBits x).length)
        (encProd enc encBits) encUnary :=
      (ComputableInPolyTime.unary_eval Bpoly).comp
        (ComputableInPolyTime.encoding_length (encProd enc encBits))
    exact hBpt.polyBounded
  have hiter := ComputableInPolyTime.iterateWith hpar hcount hinit hstepSim hB
    fun x i hi => by
      have hsb := spaceBound_iterate_answerStep machine
        (fun q => simOracle Tpoly pA VA ((enc x.1).length, x.2.drop (p.eval (enc x.1).length)) q)
        (inputWord x) i
      have hlen_le : (enc x.1).length ≤ (encProd enc encBits x).length := by
        simp only [length_encProd]; omega
      have hword_le : (inputWord x).length ≤
          2 * (enc x.1).length + 1 + p.eval (enc x.1).length := by
        simp only [inputWord, length_encProd, encBits_apply, List.length_take]
        exact Nat.add_le_add_left (Nat.min_le_left _ _) _
      have hp_le : p.eval (enc x.1).length ≤ p.eval (encProd enc encBits x).length :=
        Polynomial.monotone_eval p hlen_le
      have hT_le : Tpoly.eval (enc x.1).length ≤ Tpoly.eval (encProd enc encBits x).length :=
        Polynomial.monotone_eval Tpoly hlen_le
      refine (hcf _ _ _ _ hsb).trans ?_
      simp only [Bpoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      exact Nat.mul_le_mul_left cf (by omega)
  have hout : ComputableInPolyTime
      (fun cfg : FiniteConfig k Bool (Fin m) Unit => cfg.tapes.output.headD false)
      encFiniteConfig encBool := by fun_prop
  exact hout.comp hiter

open Classical in
/-- Per-`(a, r)` simulation accuracy: `simVerifier` agrees with the true `A`-oracle output on at
least `15 / 16` of the second random strings `s`. -/
private theorem simVerifier_match_bound {A : Set (List Bool)} {k m : ℕ} {enc : α ↪ List Bool}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {p Tpoly pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVA_dec : DecidesWithBoundedError encBits pA VA A)
    {a : α} (r : BitString (p.eval (enc a).length)) {v : Bool}
    (htrue_out :
      ((machine.answerStep fun q => [decide (q.2 ∈ A)])^[Tpoly.eval (enc a).length]
        (FiniteConfig.init machine.initial
          (encProd enc encBits (a, List.ofFn r)))).tapes.output.headD false = v) :
    15 * 2 ^ (simSpoly Tpoly pA).eval (enc a).length ≤
      16 * (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval (enc a).length) =>
        simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card := by
  let n := (enc a).length
  let N := Tpoly.eval n
  let gA : List Bool → Bool := fun w => decide (w ∈ A)
  let init := FiniteConfig.init (k := k) (Oracle := Unit) machine.initial
    (encProd enc encBits (a, List.ofFn r))
  have hWsim_app (s : BitString ((simSpoly Tpoly pA).eval n)) :
      simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) =
        ((machine.answerStep (fun q => [simOracle Tpoly pA VA (n, List.ofFn s) q.2]))^[N]
          init).tapes.output.headD false := by
    simp only [simVerifier, n, N, init,
      List.take_left' (List.length_ofFn (f := r)),
      List.drop_left' (List.length_ofFn (f := r))]
  let qAt (i : Fin N) : List Bool :=
    machine.pendingRequest ((machine.answerStep (fun q => [gA q.2]))^[i.val] init)
  have hqAt_len (i : Fin N) : (qAt i).length ≤ N :=
    (machine.length_pendingRequest_le (spaceBound_iterate_answerStep machine gA _ i.val)).trans
      i.isLt.le
  have hbad_sub :
      (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
          ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v) ⊆
        univ.biUnion fun i : Fin N =>
          univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
            simOracle Tpoly pA VA (n, List.ofFn s) (qAt i) = !gA (qAt i) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    by_contra hall
    simp only [mem_biUnion, mem_univ, mem_filter, true_and, not_exists] at hall
    have hagree : ∀ i < N,
        simOracle Tpoly pA VA (n, List.ofFn s)
          (machine.pendingRequest ((machine.answerStep (fun q => [gA q.2]))^[i] init)) =
        gA (machine.pendingRequest ((machine.answerStep (fun q => [gA q.2]))^[i] init)) := by
      intro i hi
      have hi' := hall ⟨i, hi⟩
      cases hb : gA (qAt ⟨i, hi⟩) <;>
        cases hv : simOracle Tpoly pA VA (n, List.ofFn s) (qAt ⟨i, hi⟩) <;>
        simp_all [qAt]
    have hcfg := iterate_answerStep_eq_of_forall_lt machine gA
      (fun q => simOracle Tpoly pA VA (n, List.ofFn s) q) init N hagree
    exact hs <| by
      rw [hWsim_app s]
      exact (congrArg (fun c => c.tapes.output.headD false) hcfg).trans htrue_out
  have hunion :
      2 ^ (N + 4) *
        (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
          ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card ≤
        2 ^ N * 2 ^ (simSpoly Tpoly pA).eval n := by
    calc 2 ^ (N + 4) *
            (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
              ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card
        ≤ 2 ^ (N + 4) * ∑ i : Fin N,
            (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
              simOracle Tpoly pA VA (n, List.ofFn s) (qAt i) = !gA (qAt i)).card :=
          Nat.mul_le_mul_left _ ((card_le_card hbad_sub).trans card_biUnion_le)
      _ = ∑ i : Fin N, 2 ^ (N + 4) *
            (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
              simOracle Tpoly pA VA (n, List.ofFn s) (qAt i) = !gA (qAt i)).card := mul_sum ..
      _ ≤ ∑ _i : Fin N, 2 ^ (simSpoly Tpoly pA).eval n :=
          sum_le_sum fun i _ => simOracle_error_bound hVA_dec n (qAt i) (hqAt_len i)
      _ = N * 2 ^ (simSpoly Tpoly pA).eval n := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ 2 ^ N * 2 ^ (simSpoly Tpoly pA).eval n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have h16 :
      16 * (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
        ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card ≤
        2 ^ (simSpoly Tpoly pA).eval n := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos N)
    calc 2 ^ N * (16 * (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
            ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card)
        = 2 ^ (N + 4) * (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
            ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card := by
          rw [pow_add]; ring
      _ ≤ 2 ^ N * 2 ^ (simSpoly Tpoly pA).eval n := hunion
  have hsum := card_filter_add_card_filter_not
    (s := (univ : Finset (BitString ((simSpoly Tpoly pA).eval n))))
    (fun s => simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v)
  rw [card_univ, BitString.card] at hsum
  dsimp only [n] at hsum h16
  omega

/-- **`BPP^{BPP} = BPP`** [Zachos1988], [AroraBarak09]: any oracle in `BPP` adds zero power to
`BPP`, for every instance encoding. -/
theorem BPPWithOracle_eq_BPP {A : Set (List Bool)} (hA : A ∈ BPP encBits) (enc : α ↪ List Bool) :
    BPPWithOracle A enc = BPP enc := by
  classical
  refine Set.Subset.antisymm ?_ (BPP_subset_BPPWithOracle A enc)
  rintro L ⟨p, V, hV, hL⟩
  obtain ⟨pA, VA, hVA, hVA_dec⟩ := hA
  obtain ⟨program, hcert, hprogram⟩ := hV
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let Tpoly : Polynomial ℕ := Polynomial.C c * (2 * Polynomial.X + 1 + p + 1) ^ d
  let Spoly : Polynomial ℕ := simSpoly Tpoly pA
  let Wsim : α × List Bool → Bool := simVerifier enc machine p Tpoly pA VA
  have hWsim : ComputableInPolyTime Wsim (encProd enc encBits) encBool :=
    computableInPolyTime_simVerifier enc machine p Tpoly pA hVA
  have hsim_match (a : α) (r : BitString (p.eval (enc a).length)) :
      15 * 2 ^ Spoly.eval (enc a).length ≤
        16 * (univ.filter fun s : BitString (Spoly.eval (enc a).length) =>
          Wsim (a, List.ofFn r ++ List.ofFn s) = V (a, List.ofFn r)).card := by
    have hclock : c * ((encProd enc encBits (a, List.ofFn r)).length + 1) ^ d =
        Tpoly.eval (enc a).length := by
      simp only [Tpoly, length_encProd, encBits_apply, List.length_ofFn,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have htrue_out :
        ((machine.answerStep (fun q => [decide (q.2 ∈ A)]))^[Tpoly.eval (enc a).length]
          (FiniteConfig.init machine.initial
            (encProd enc encBits (a, List.ofFn r)))).tapes.output.headD false =
          V (a, List.ofFn r) := by
      have hr := hrun (a, List.ofFn r) (languageOracle A)
      rw [hprogram (a, List.ofFn r), machine.interpret_run_pure_false, hclock] at hr
      have hlo : languageOracle A = (fun q : Unit × List Bool => [decide (q.2 ∈ A)]) :=
        funext fun _ => rfl
      rw [hlo] at hr
      have hr' := congrArg (fun w => w.headD false) hr
      simpa only [encBool_apply, List.headD_cons] using hr'
    exact simVerifier_match_bound machine hVA_dec r htrue_out
  -- Combine outer accuracy `≥ 2 / 3` and simulation accuracy `≥ 15 / 16` → `≥ 5 / 8 = 1/2 + 1/8`
  have hweak (a : α) (b : Bool) (hb : BoundedErrorAt enc p V a b) :
      2 * 2 ^ (p + Spoly).eval (enc a).length ≤
        (Polynomial.C 8 : Polynomial ℕ).eval (enc a).length *
          (2 * (univ.filter fun x : Fin ((p + Spoly).eval (enc a).length) → Bool =>
            Wsim (a, List.ofFn x) = b).card - 2 ^ (p + Spoly).eval (enc a).length) := by
    set mr := p.eval (enc a).length
    set ms := Spoly.eval (enc a).length
    have hlen : (p + Spoly).eval (enc a).length = mr + ms := Polynomial.eval_add
    rw [hlen, Polynomial.eval_C]
    have hsplit :
        (univ.filter fun x : Fin (mr + ms) → Bool => Wsim (a, List.ofFn x) = b).card =
          ∑ r : Fin mr → Bool,
            (univ.filter fun s : Fin ms → Bool =>
              Wsim (a, List.ofFn r ++ List.ofFn s) = b).card := by
      have h := BitString.card_filter_ofFn_add mr ms (fun u v => Wsim (a, u ++ v) = b)
      convert h using 2
      ext x
      simp only [mem_filter, mem_univ, true_and, List.take_append_drop]
    have hsum_ge :
        15 * 2 ^ ms * (univ.filter fun r : Fin mr → Bool => V (a, List.ofFn r) = b).card ≤
          16 * (univ.filter fun x : Fin (mr + ms) → Bool => Wsim (a, List.ofFn x) = b).card := by
      rw [hsplit, mul_sum]
      calc 15 * 2 ^ ms * (univ.filter fun r : Fin mr → Bool => V (a, List.ofFn r) = b).card
          = ∑ _r ∈ univ.filter (fun r : Fin mr → Bool => V (a, List.ofFn r) = b),
              15 * 2 ^ ms := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ r ∈ univ.filter (fun r : Fin mr → Bool => V (a, List.ofFn r) = b),
              16 * (univ.filter fun s : Fin ms → Bool =>
                Wsim (a, List.ofFn r ++ List.ofFn s) = b).card := by
            refine sum_le_sum fun r hr => ?_
            have hVr : V (a, List.ofFn r) = b := (mem_filter.mp hr).2
            simpa only [hVr] using hsim_match a r
        _ ≤ ∑ r : Fin mr → Bool,
              16 * (univ.filter fun s : Fin ms → Bool =>
                Wsim (a, List.ofFn r ++ List.ofFn s) = b).card :=
            sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h30 : 30 * 2 ^ (mr + ms) ≤
        48 * (univ.filter fun x : Fin (mr + ms) → Bool => Wsim (a, List.ofFn x) = b).card := by
      rw [pow_add]
      calc 30 * (2 ^ mr * 2 ^ ms)
          = 15 * 2 ^ ms * (2 * 2 ^ mr) := by ring
        _ ≤ 15 * 2 ^ ms *
              (3 * (univ.filter fun r : Fin mr → Bool => V (a, List.ofFn r) = b).card) :=
            Nat.mul_le_mul_left _ hb
        _ = 3 * (15 * 2 ^ ms *
              (univ.filter fun r : Fin mr → Bool => V (a, List.ofFn r) = b).card) := by ring
        _ ≤ 3 * (16 * (univ.filter fun x : Fin (mr + ms) → Bool =>
              Wsim (a, List.ofFn x) = b).card) := Nat.mul_le_mul_left 3 hsum_ge
        _ = 48 * (univ.filter fun x : Fin (mr + ms) → Bool =>
              Wsim (a, List.ofFn x) = b).card := by ring
    omega
  -- Amplify `5 / 8` accuracy to `≥ 4 / 5 ≥ 2 / 3` via `boundedErrorAt_repeatMajority_sq`
  refine ⟨2 * (Polynomial.C 8) ^ 2 * (p + Spoly),
    repeatMajority enc ((Polynomial.C 8) ^ 2) (p + Spoly) Wsim,
    computableInPolyTime_repeatMajority hWsim _ _, fun a => ?_⟩
  exact ⟨fun ha => boundedErrorAt_repeatMajority_sq (hweak a true ((hL a).1 ha)),
    fun ha => boundedErrorAt_repeatMajority_sq (hweak a false ((hL a).2 ha))⟩

/-- Under `NP ⊆ BPP`, every `AM` problem lies in `BPP` (via `AM ⊆ BPP^NP ⊆ BPP^BPP = BPP`). -/
private theorem AM_subset_BPP_of_NP_subset_BPP
    (h : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ BPP encB) (enc : α ↪ List Bool) :
    AM enc ⊆ BPP enc := by
  classical
  rintro L ⟨p, q, V, hV, hAM⟩
  -- The NP slice predicate `S = {(a, r) | ∃ y, |y| = q(|a|) ∧ V(a, r ++ y) = true}`
  let S : Set (α × List Bool) :=
    {x | ∃ y : List Bool, y.length = q.eval (enc x.1).length ∧ V (x.1, x.2 ++ y) = true}
  have hS_NP : S ∈ NP (encProd enc encBits) := by
    let V' : (α × List Bool) × List Bool → Bool :=
      fun z => V (z.1.1, z.1.2 ++ z.2.take (q.eval (enc z.1.1).length))
    have hV' : ComputableInPolyTime V' (encProd (encProd enc encBits) encBits) encBool :=
      hV.comp (ComputableInPolyTime.prod (by fun_prop)
        (ComputableInPolyTime.bitsAppend (by fun_prop)
          (ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop))))
    refine ⟨q, V', hV', fun x => ?_⟩
    have hle : q.eval (enc x.1).length ≤ q.eval (encProd enc encBits x).length :=
      Polynomial.monotone_eval q (by simp only [length_encProd]; omega)
    exact (List.exists_length_eq_take_iff
      (P := fun w => V (x.1, x.2 ++ w) = true) hle).symm
  -- Lift `S` to a raw-word oracle `O ∈ NP encBits ⊆ BPP encBits`
  obtain ⟨O, hO_sig, hO_pre⟩ := exists_mem_SigmaP_encBits_preimage (SigmaP_one.symm ▸ hS_NP)
  have hO_BPP : O ∈ BPP encBits := h encBits (SigmaP_one ▸ hO_sig)
  -- `L ∈ BPP^O` since `arthurMerlinSlice enc q V x = decide (encProd enc encBits x ∈ O)`
  have hL_oracle : L ∈ BPPWithOracle O enc := by
    refine ⟨p, fun x => decide (encProd enc encBits x ∈ O),
      (computableInPolyTimeWithOracle_mem O).preprocess (ComputableInPolyTime.of_eq fun _ => rfl),
      ?_⟩
    have heq : (fun x : α × List Bool => decide (encProd enc encBits x ∈ O)) =
        arthurMerlinSlice enc q V := by
      funext x
      apply Bool.eq_iff_iff.mpr
      have hmem : encProd enc encBits x ∈ O ↔ x ∈ S := Set.ext_iff.mp hO_pre x
      simp only [decide_eq_true_iff, hmem, S, Set.mem_ofPred_eq, arthurMerlinSlice]
      constructor
      · rintro ⟨y, hy, hVy⟩
        refine ⟨BitString.ofList _ y, ?_⟩
        rwa [BitString.ofFn_ofList hy]
      · rintro ⟨y, hVy⟩
        exact ⟨List.ofFn y, List.length_ofFn, hVy⟩
    rw [heq]
    exact isArthurMerlinVerifier_iff_decidesWithBoundedError.mp hAM
  exact (BPPWithOracle_eq_BPP hO_BPP enc) ▸ hL_oracle

/-- **Zachos's theorem (1988): `NP ⊆ BPP ⇒ PH = BPP`** [Zachos1988], [AroraBarak09]: if `NP ⊆ BPP`
for every instance encoding, then the entire polynomial hierarchy collapses to `BPP`. -/
theorem PH_eq_BPP_of_NP_subset_BPP
    (h : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ BPP encB) (enc : α ↪ List Bool) :
    PH enc = BPP enc := by
  have hcoNP : ∀ {β : Type} (encB : β ↪ List Bool), coNP encB ⊆ AM encB := fun encB A hA =>
    BPP_subset_AM (compl_compl A ▸ compl_mem_BPP (h encB hA))
  have hAM_eq : AM enc = BPP enc :=
    (AM_subset_BPP_of_NP_subset_BPP h enc).antisymm BPP_subset_AM
  exact (PH_eq_SigmaP_two_of_coNP_subset_AM hcoNP).trans
    ((SigmaP_two_eq_AM_of_coNP_subset_AM hcoNP).trans hAM_eq)

/-- **Full collapse lattice under `NP ⊆ BPP`** [Ko1982], [Zachos1988], [AroraBarak09]: if
`NP ⊆ BPP` for every instance encoding, then `PH = Σ₂ = BPP = MA = AM`, `NP = RP`, and
`coNP = coRP` for every instance encoding. -/
theorem collapse_lattice_of_NP_subset_BPP
    (h : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ BPP encB) (enc : α ↪ List Bool) :
    PH enc = SigmaP 2 enc ∧ PH enc = BPP enc ∧ NP enc = RP enc ∧
      coNP enc = coRP enc ∧ MA enc = BPP enc ∧ AM enc = BPP enc := by
  have hPH_BPP : PH enc = BPP enc := PH_eq_BPP_of_NP_subset_BPP h enc
  have hAM_BPP : AM enc = BPP enc :=
    (AM_subset_BPP_of_NP_subset_BPP h enc).antisymm BPP_subset_AM
  have hMA_BPP : MA enc = BPP enc :=
    (MA_subset_AM.trans (AM_subset_BPP_of_NP_subset_BPP h enc)).antisymm BPP_subset_MA
  exact ⟨PH_eq_SigmaP_two_of_NP_subset_BPP h,
    hPH_BPP,
    NP_eq_RP_of_NP_subset_BPP (h encCNF) enc,
    coNP_eq_coRP_of_NP_subset_BPP (h encCNF) enc,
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
