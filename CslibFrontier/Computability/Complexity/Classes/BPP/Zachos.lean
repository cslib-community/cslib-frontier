/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.BPP.KarpLipton
public import CslibFrontier.Computability.Complexity.Classes.BPP.Reduction
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.PH.Closure
public import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
public import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
public import CslibFrontier.Computability.Complexity.Classes.PH.SipserLautemann

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Collapse of the Polynomial Hierarchy to BPP under `NP ⊆ BPP`

If every language in nondeterministic polynomial time (`NP`) can be decided in bounded-error
probabilistic polynomial time (`BPP`), then the entire polynomial hierarchy (`PH`) collapses to
`BPP` at every instance encoding.

The proof combines two ingredients:
1. By Adleman's theorem and the Karp-Lipton theorem, `NP ⊆ BPP` implies `PH = Σ₂`.
2. Any problem `A ∈ Σ₂` has the form `∃ w (|w| = p(|a|)), (a, w) ∈ B` for some `B ∈ Π₁ = coNP`.
   Since `NP ⊆ BPP` and `BPP` is closed under complement, `B ∈ BPP`. Amplifying the `BPP` verifier
   for `B` so its per-witness error is at most `2 ^ (-(p(|a|) + 4))` and taking a union bound over
   all `2 ^ p(|a|)` candidate witnesses shows that at least `15 / 16` of first-stage coin strings
   make the amplified verifier exact across all witnesses simultaneously. Fixing such a coin string
   reduces membership in `A` to an `NP` predicate, which lies in `BPP` and can be amplified to
   error at most `1 / 8`, giving overall bounded-error success probability at least
   `(15 / 16) * (7 / 8) = 105 / 128 ≥ 2 / 3`.

This module also provides polynomial-hierarchy closure rules under bounded existential and
universal quantification with polynomial-time computable unary witness lengths.

## Main results

* `Cslib.Complexity.NP_encBits_subset_BPP_iff`: `NP ⊆ BPP` on raw bit strings transfers to
  every instance encoding.
* `Cslib.Complexity.SigmaP_two_subset_BPP_of_NP_subset_BPP`: if `NP ⊆ BPP` at every
  encoding, then `Σ₂ ⊆ BPP`.
* `Cslib.Complexity.PH_eq_BPP_of_NP_encBits_subset_BPP`: if `NP encBits ⊆ BPP encBits`,
  then `PH enc = BPP enc` for every instance encoding `enc`.
* `Cslib.Complexity.PH_exists_of_computableInPolyTime_length`,
  `Cslib.Complexity.PH_forall_of_computableInPolyTime_length`: bounded existential and
  universal quantifier closure for `PH`.
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

private lemma polynomial_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- **`NP ⊆ BPP` on bit strings transfers to every instance encoding.** -/
theorem NP_encBits_subset_BPP_iff :
    NP encBits ⊆ BPP encBits ↔
      ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ BPP encB := by
  refine ⟨fun h β encB A hA => ?_, fun h => h encBits⟩
  rw [← SigmaP_one] at hA
  obtain ⟨B, hB, hBA⟩ := exists_mem_SigmaP_encBits_preimage hA
  rw [SigmaP_one] at hB
  refine PolyTimeReducible.mem_BPP ⟨encB, .of_eq fun _ => rfl, fun a => ?_⟩ (h hB)
  rw [← hBA]
  rfl

/-- **If `NP ⊆ BPP` at every encoding, then `Σ₂ ⊆ BPP` at every encoding.** -/
theorem SigmaP_two_subset_BPP_of_NP_subset_BPP {α : Type} {enc : α ↪ List Bool}
    (hNP : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ BPP encB) :
    SigmaP 2 enc ⊆ BPP enc := by
  intro A hA
  obtain ⟨p, B, hB_pi1, rfl⟩ := mem_SigmaP_succ_iff.mp hA
  have hB_coNP : B ∈ coNP (encPair enc encBits) := by
    rwa [← PiP_one_eq_coNP]
  have hBc_NP : Bᶜ ∈ NP (encPair enc encBits) := hB_coNP
  have hB_BPP : B ∈ BPP (encPair enc encBits) := by
    simpa only [compl_compl] using compl_mem_BPP (hNP (encPair enc encBits) hBc_NP)
  obtain ⟨p_B, V_B, hVB, hDecB⟩ := hB_BPP
  let q : Polynomial ℕ := Polynomial.X + 4
  let V_amp := Complexity.repeatMajority (encPair enc encBits) (6 * q) p_B V_B
  let p_amp : Polynomial ℕ := 12 * q * p_B
  have hV_amp_pt : ComputableInPolyTime V_amp
      (encPair (encPair enc encBits) encBits) encBool :=
    computableInPolyTime_repeatMajority hVB (6 * q) p_B
  let L₁ : Polynomial ℕ := 2 * Polynomial.X + 1 + p
  let P₁ : Polynomial ℕ := p_amp.comp L₁
  have hlen_aw (a : α) (w : List Bool) (hw : w.length = p.eval (enc a).length) :
      (encPair enc encBits (a, w)).length = L₁.eval (enc a).length := by
    simp [hw, L₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  let C_set : Set (α × List Bool) :=
    {x | ∃ w : List Bool, w.length = p.eval (enc x.1).length ∧ V_amp ((x.1, w), x.2) = true}
  have hC_NP : C_set ∈ NP (encPair enc encBits) := by
    let encX := encPair enc encBits
    let W_ver (z : (α × List Bool) × List Bool) : Bool :=
      V_amp ((z.1.1, z.2.take (p.eval (enc z.1.1).length)), z.1.2)
    have hp_len : ComputableInPolyTime
        (fun z : (α × List Bool) × List Bool => p.eval (enc z.1.1).length)
        (encPair encX encBits) encUnary :=
      ((ComputableInPolyTime.unary_eval p).comp
        (ComputableInPolyTime.encoding_length enc)).comp
        ((ComputableInPolyTime.fst enc encBits).comp (ComputableInPolyTime.fst encX encBits))
    have hW_pt : ComputableInPolyTime W_ver (encPair encX encBits) encBool := by
      have hx11 := (ComputableInPolyTime.fst enc encBits).comp
        (ComputableInPolyTime.fst encX encBits)
      have hx12 := (ComputableInPolyTime.snd enc encBits).comp
        (ComputableInPolyTime.fst encX encBits)
      have hw_take := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd encX encBits) hp_len
      exact hV_amp_pt.comp ((hx11.prod hw_take).prod hx12)
    refine ⟨p, W_ver, hW_pt, fun x => ?_⟩
    have hle_p : p.eval (enc x.1).length ≤ p.eval (encPair enc encBits x).length :=
      polynomial_eval_mono p (length_le_encPair_left enc encBits x)
    simp only [C_set, Set.mem_ofPred_eq, W_ver]
    constructor
    · rintro ⟨w, hw, hv⟩
      refine ⟨w ++ List.replicate (p.eval (encPair enc encBits x).length -
        p.eval (enc x.1).length) false, ?_, ?_⟩
      · rw [List.length_append, List.length_replicate, hw]; omega
      · rwa [List.take_left' hw]
    · rintro ⟨w', hw', hv⟩
      exact ⟨w'.take (p.eval (enc x.1).length), by rw [List.length_take, hw']; omega, hv⟩
  obtain ⟨p_C, V_C0, hVC0, hDecC0⟩ := hNP (encPair enc encBits) hC_NP
  let q_C : Polynomial ℕ := 3
  let V_C := Complexity.repeatMajority (encPair enc encBits) (6 * q_C) p_C V_C0
  let p_C_amp : Polynomial ℕ := 12 * q_C * p_C
  have hVC_pt : ComputableInPolyTime V_C
      (encPair (encPair enc encBits) encBits) encBool :=
    computableInPolyTime_repeatMajority hVC0 (6 * q_C) p_C
  let L₂ : Polynomial ℕ := 2 * Polynomial.X + 1 + P₁
  let P₂ : Polynomial ℕ := p_C_amp.comp L₂
  let V_tot (x : α × List Bool) : Bool :=
    V_C ((x.1, x.2.take (P₁.eval (enc x.1).length)), x.2.drop (P₁.eval (enc x.1).length))
  have hV_tot_pt : ComputableInPolyTime V_tot (encPair enc encBits) encBool := by
    have hn1 : ComputableInPolyTime (fun x : α × List Bool => P₁.eval (enc x.1).length)
        (encPair enc encBits) encUnary :=
      ((ComputableInPolyTime.unary_eval P₁).comp
        (ComputableInPolyTime.encoding_length enc)).comp (ComputableInPolyTime.fst enc encBits)
    have hr1 := ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) hn1
    have hr2 := ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd enc encBits) hn1
    exact hVC_pt.comp (((ComputableInPolyTime.fst enc encBits).prod hr1).prod hr2)
  refine ⟨P₁ + P₂, V_tot, hV_tot_pt, fun a => ?_⟩
  classical
  let n := (enc a).length
  let m_w := p.eval n
  let n₁ := P₁.eval n
  let n₂ := P₂.eval n
  let b_ans : Bool := decide (∃ w : List Bool, w.length = m_w ∧ (a, w) ∈ B)
  have hmain : BoundedErrorAt enc (P₁ + P₂) V_tot a b_ans := by
    let Bad₁ : Finset (Fin n₁ → Bool) :=
      Finset.univ.filter fun r₁ =>
        ∃ wf : Fin m_w → Bool,
          V_amp ((a, List.ofFn wf), List.ofFn r₁) = !decide ((a, List.ofFn wf) ∈ B)
    have hBad₁_sub : Bad₁ ⊆ Finset.univ.biUnion fun wf : Fin m_w → Bool =>
        Finset.univ.filter fun r₁ : Fin n₁ → Bool =>
          V_amp ((a, List.ofFn wf), List.ofFn r₁) = !decide ((a, List.ofFn wf) ∈ B) := by
      intro r₁ hr₁
      simp only [Bad₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hr₁ ⊢
      exact hr₁
    have hper_wf : ∀ wf : Fin m_w → Bool,
        16 * 2 ^ m_w *
          (Finset.univ.filter fun r₁ : Fin n₁ → Bool =>
            V_amp ((a, List.ofFn wf), List.ofFn r₁) = !decide ((a, List.ofFn wf) ∈ B)).card ≤
          2 ^ n₁ := by
      intro wf
      have hb_wf : BoundedErrorAt (encPair enc encBits) p_B V_B
          (a, List.ofFn wf) (decide ((a, List.ofFn wf) ∈ B)) := by
        by_cases hmem : (a, List.ofFn wf) ∈ B
        · simpa [hmem] using (hDecB (a, List.ofFn wf)).1 hmem
        · simpa [hmem] using (hDecB (a, List.ofFn wf)).2 hmem
      have hexp := BoundedErrorAt.repeatMajority hb_wf q
      unfold ErrorExponentAt at hexp
      have hlen_wf : (encPair enc encBits (a, List.ofFn wf)).length = L₁.eval n :=
        hlen_aw a (List.ofFn wf) List.length_ofFn
      have hp_eq : p_amp.eval (encPair enc encBits (a, List.ofFn wf)).length = n₁ := by
        rw [hlen_wf]; simp [n₁, P₁, Polynomial.eval_comp]
      have hq_ge : m_w + 4 ≤ q.eval (encPair enc encBits (a, List.ofFn wf)).length := by
        rw [hlen_wf]
        simp only [q, L₁, m_w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_ofNat]
        omega
      have hpow_ge : 16 * 2 ^ m_w ≤ 2 ^ q.eval (encPair enc encBits (a, List.ofFn wf)).length := by
        calc 16 * 2 ^ m_w = 2 ^ (m_w + 4) := by rw [Nat.pow_add]; ring
          _ ≤ 2 ^ q.eval (encPair enc encBits (a, List.ofFn wf)).length :=
            Nat.pow_le_pow_right (by omega) hq_ge
      -- transport along `hp_eq`
      have hexp' : 2 ^ q.eval (encPair enc encBits (a, List.ofFn wf)).length *
          (Finset.univ.filter fun r₁ : Fin n₁ → Bool =>
            V_amp ((a, List.ofFn wf), List.ofFn r₁) = !decide ((a, List.ofFn wf) ∈ B)).card ≤
          2 ^ n₁ := by
        change 2 ^ q.eval (encPair enc encBits (a, List.ofFn wf)).length *
            (Finset.univ.filter fun r₁ : Fin (p_amp.eval _) → Bool =>
              V_amp ((a, List.ofFn wf), List.ofFn r₁) = !decide ((a, List.ofFn wf) ∈ B)).card ≤
            2 ^ p_amp.eval _ at hexp
        rw [hp_eq] at hexp
        exact hexp
      exact (Nat.mul_le_mul_right _ hpow_ge).trans hexp'
    have hBad₁_bound : 16 * Bad₁.card ≤ 2 ^ n₁ := by
      have hcard_le := (Finset.card_le_card hBad₁_sub).trans Finset.card_biUnion_le
      have hmul := Nat.mul_le_mul_left (16 * 2 ^ m_w) hcard_le
      rw [Finset.mul_sum] at hmul
      have hsum_le : ∑ wf : Fin m_w → Bool, 16 * 2 ^ m_w *
          (Finset.univ.filter fun r₁ : Fin n₁ → Bool =>
            V_amp ((a, List.ofFn wf), List.ofFn r₁) = !decide ((a, List.ofFn wf) ∈ B)).card ≤
          ∑ _wf : Fin m_w → Bool, 2 ^ n₁ :=
        Finset.sum_le_sum fun wf _ => hper_wf wf
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, smul_eq_mul] at hsum_le
      have htot := hmul.trans hsum_le
      have hpos : 0 < 2 ^ m_w := by positivity
      refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc 2 ^ m_w * (16 * Bad₁.card) = 16 * 2 ^ m_w * Bad₁.card := by ring
        _ ≤ 2 ^ m_w * 2 ^ n₁ := htot
    let Good₁ : Finset (Fin n₁ → Bool) := Finset.univ.filter fun r₁ => r₁ ∉ Bad₁
    have hGood₁_part : Good₁.card + Bad₁.card = 2 ^ n₁ := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n₁ → Bool)))
        (p := fun r₁ => r₁ ∉ Bad₁)
      simpa only [Good₁, not_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
    have hGood₁_card : 15 * 2 ^ n₁ ≤ 16 * Good₁.card := by omega
    have hGood₁_exact : ∀ r₁ ∈ Good₁, decide ((a, List.ofFn r₁) ∈ C_set) = b_ans := by
      intro r₁ hr₁
      simp only [Good₁, Bad₁, Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hr₁
      have hall : ∀ wf : Fin m_w → Bool,
          V_amp ((a, List.ofFn wf), List.ofFn r₁) = decide ((a, List.ofFn wf) ∈ B) := by
        intro wf
        have hne := hr₁ wf
        cases h1 : V_amp ((a, List.ofFn wf), List.ofFn r₁) <;>
          cases h2 : decide ((a, List.ofFn wf) ∈ B) <;> simp_all
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, C_set, Set.mem_ofPred_eq, b_ans]
      constructor
      · rintro ⟨w, hw, hv⟩
        refine ⟨w, hw, ?_⟩
        have hwf := hall (BitString.ofList m_w w)
        rw [BitString.ofFn_ofList hw] at hwf
        exact of_decide_eq_true (hwf.symm.trans hv)
      · rintro ⟨w, hw, hmem⟩
        refine ⟨w, hw, ?_⟩
        have hwf := hall (BitString.ofList m_w w)
        rw [BitString.ofFn_ofList hw] at hwf
        exact hwf.trans (decide_eq_true hmem)
    let Good₂ (r₁ : Fin n₁ → Bool) : Finset (Fin n₂ → Bool) :=
      Finset.univ.filter fun r₂ => V_C ((a, List.ofFn r₁), List.ofFn r₂) = b_ans
    have hGood₂_card : ∀ r₁ ∈ Good₁, 7 * 2 ^ n₂ ≤ 8 * (Good₂ r₁).card := by
      intro r₁ hr₁
      have hb_C : BoundedErrorAt (encPair enc encBits) p_C V_C0 (a, List.ofFn r₁) b_ans := by
        rw [← hGood₁_exact r₁ hr₁]
        by_cases hmem : (a, List.ofFn r₁) ∈ C_set
        · simpa [hmem] using (hDecC0 (a, List.ofFn r₁)).1 hmem
        · simpa [hmem] using (hDecC0 (a, List.ofFn r₁)).2 hmem
      have hexp := BoundedErrorAt.repeatMajority hb_C q_C
      unfold ErrorExponentAt at hexp
      have hlen_r1 : (encPair enc encBits (a, List.ofFn r₁)).length = L₂.eval n := by
        simp [L₂, n, n₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      have hp2_eq : p_C_amp.eval (encPair enc encBits (a, List.ofFn r₁)).length = n₂ := by
        rw [hlen_r1]; simp [n₂, P₂, Polynomial.eval_comp]
      have hq3 : q_C.eval (encPair enc encBits (a, List.ofFn r₁)).length = 3 := by
        simp [q_C]
      have hexp' : 8 * (Finset.univ.filter fun r₂ : Fin n₂ → Bool =>
          V_C ((a, List.ofFn r₁), List.ofFn r₂) = !b_ans).card ≤ 2 ^ n₂ := by
        change 2 ^ q_C.eval _ * (Finset.univ.filter fun r₂ : Fin (p_C_amp.eval _) → Bool =>
            V_C ((a, List.ofFn r₁), List.ofFn r₂) = !b_ans).card ≤ 2 ^ p_C_amp.eval _ at hexp
        rw [hq3, hp2_eq] at hexp
        simpa using hexp
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n₂ → Bool)))
        (p := fun r₂ => V_C ((a, List.ofFn r₁), List.ofFn r₂) = b_ans)
      have hnot_eq : (Finset.univ.filter fun r₂ : Fin n₂ → Bool =>
          ¬V_C ((a, List.ofFn r₁), List.ofFn r₂) = b_ans) =
          (Finset.univ.filter fun r₂ : Fin n₂ → Bool =>
          V_C ((a, List.ofFn r₁), List.ofFn r₂) = !b_ans) := by
        ext r₂; cases V_C ((a, List.ofFn r₁), List.ofFn r₂) <;> cases b_ans <;> simp
      rw [hnot_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpart
      change 7 * 2 ^ n₂ ≤ 8 * (Finset.univ.filter fun r₂ =>
        V_C ((a, List.ofFn r₁), List.ofFn r₂) = b_ans).card
      omega
    unfold BoundedErrorAt
    have hsum_eval : (P₁ + P₂).eval n = n₁ + n₂ := by simp [n₁, n₂, Polynomial.eval_add]
    change 2 * 2 ^ (P₁ + P₂).eval n ≤
      3 * (Finset.univ.filter fun r : Fin ((P₁ + P₂).eval n) → Bool =>
        V_tot (a, List.ofFn r) = b_ans).card
    rw [hsum_eval]
    let emb : ((Fin n₁ → Bool) × (Fin n₂ → Bool)) ↪ (Fin (n₁ + n₂) → Bool) :=
      ⟨fun p => Fin.append p.1 p.2, fun p₁ p₂ h => by
        have h1 : List.ofFn (Fin.append p₁.1 p₁.2) = List.ofFn (Fin.append p₂.1 p₂.2) :=
          congrArg List.ofFn h
        rw [List.ofFn_fin_append, List.ofFn_fin_append] at h1
        obtain ⟨hl, hr⟩ := List.append_inj h1 (by simp)
        exact Prod.ext (List.ofFn_injective hl) (List.ofFn_injective hr)⟩
    let S_prod : Finset ((Fin n₁ → Bool) × (Fin n₂ → Bool)) :=
      Good₁.biUnion fun r₁ => (Good₂ r₁).map ⟨fun r₂ => (r₁, r₂), fun _ _ h => (Prod.mk.inj h).2⟩
    have hmap_sub : S_prod.map emb ⊆ Finset.univ.filter fun r : Fin (n₁ + n₂) → Bool =>
        V_tot (a, List.ofFn r) = b_ans := by
      intro r hr
      simp only [S_prod, Finset.mem_map, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      obtain ⟨⟨r₁, r₂⟩, ⟨r₁', -, r₂', hr₂, hpair⟩, rfl⟩ := hr
      change (r₁', r₂') = (r₁, r₂) at hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      simp only [Good₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr₂
      change V_C ((a, List.take (P₁.eval (enc a).length) (List.ofFn (Fin.append r₁' r₂'))),
        List.drop (P₁.eval (enc a).length) (List.ofFn (Fin.append r₁' r₂'))) = b_ans
      rw [List.ofFn_fin_append]
      have hn1_eq : P₁.eval (enc a).length = (List.ofFn r₁').length := by simp [n₁, n]
      rw [hn1_eq, List.take_left, List.drop_left]
      exact hr₂
    have hcard_prod : S_prod.card = ∑ r₁ ∈ Good₁, (Good₂ r₁).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun r₁ _ => Finset.card_map _
      · intro x _ y _ hxy
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hxy ?_
        simp only [Finset.mem_map] at hp₁ hp₂
        obtain ⟨_, -, hp₁_eq⟩ := hp₁
        obtain ⟨_, -, hp₂_eq⟩ := hp₂
        change (x, _) = p at hp₁_eq
        change (y, _) = p at hp₂_eq
        exact (Prod.mk.inj (hp₁_eq.trans hp₂_eq.symm)).1
    have hcard_ge : S_prod.card ≤
        (Finset.univ.filter fun r : Fin (n₁ + n₂) → Bool =>
          V_tot (a, List.ofFn r) = b_ans).card := by
      rw [← Finset.card_map emb]
      exact Finset.card_le_card hmap_sub
    have h8 : Good₁.card * (7 * 2 ^ n₂) ≤ 8 * S_prod.card := by
      rw [hcard_prod, Finset.mul_sum]
      calc Good₁.card * (7 * 2 ^ n₂)
          = ∑ _r₁ ∈ Good₁, 7 * 2 ^ n₂ := by simp [smul_eq_mul]
        _ ≤ ∑ r₁ ∈ Good₁, 8 * (Good₂ r₁).card := Finset.sum_le_sum hGood₂_card
    have h128 : 105 * 2 ^ (n₁ + n₂) ≤ 128 * S_prod.card := by
      rw [Nat.pow_add]
      calc 105 * (2 ^ n₁ * 2 ^ n₂)
          = 7 * (15 * 2 ^ n₁) * 2 ^ n₂ := by ring
        _ ≤ 7 * (16 * Good₁.card) * 2 ^ n₂ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hGood₁_card)
        _ = 16 * (Good₁.card * (7 * 2 ^ n₂)) := by ring
        _ ≤ 16 * (8 * S_prod.card) := Nat.mul_le_mul_left 16 h8
        _ = 128 * S_prod.card := by ring
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 128 by decide)
    have htot_le := Nat.mul_le_mul_left 128 hcard_ge
    nlinarith
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hb : b_ans = true := decide_eq_true ha
    rwa [hb] at hmain
  · have hb : b_ans = false := decide_eq_false ha
    rwa [hb] at hmain

/-- **Collapse of `PH` to `BPP` under `NP ⊆ BPP`:** if `NP encBits ⊆ BPP encBits`, then
`PH enc = BPP enc` for every instance encoding `enc`. -/
theorem PH_eq_BPP_of_NP_encBits_subset_BPP {α : Type} {enc : α ↪ List Bool}
    (hNP : NP encBits ⊆ BPP encBits) :
    PH enc = BPP enc := by
  have hall : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ BPP encB :=
    NP_encBits_subset_BPP_iff.mp hNP
  rw [PH_eq_SigmaP_two_of_NP_subset_BPP hall]
  exact Set.Subset.antisymm (SigmaP_two_subset_BPP_of_NP_subset_BPP hall) BPP_subset_SigmaP_two

/-- **Bounded existential quantification in `PH`:** if `B ∈ PH (encPair enc encBits)` and `L` is
computable in polynomial time in unary, then `{a | ∃ w, w.length = L a ∧ (a, w) ∈ B} ∈ PH enc`. -/
theorem PH_exists_of_computableInPolyTime_length {α : Type} {enc : α ↪ List Bool}
    {L : α → ℕ} {B : Set (α × List Bool)}
    (hL : ComputableInPolyTime L enc encUnary)
    (hB : B ∈ PH (encPair enc encBits)) :
    {a | ∃ w : List Bool, w.length = L a ∧ (a, w) ∈ B} ∈ PH enc := by
  obtain ⟨c, d, hL_le⟩ := hL.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate] at hL_le
  let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hp_ge (a : α) : L a ≤ p.eval (enc a).length := by
    simpa [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] using hL_le a
  let B' : Set (α × List Bool) :=
    {q | L q.1 ≤ q.2.length ∧ (q.1, q.2.take (L q.1)) ∈ B}
  have hlen_ok : {q : α × List Bool | L q.1 ≤ q.2.length} ∈ PH (encPair enc encBits) := by
    have hpt : ComputableInPolyTime (fun q : α × List Bool => decide (L q.1 ≤ q.2.length))
        (encPair enc encBits) encBool :=
      ComputableInPolyTime.unary_le' (hL.comp (.fst enc encBits))
        (ComputableInPolyTime.length_bits.comp (.snd enc encBits))
    exact P_subset_PH ⟨_, hpt, fun _ => decide_eq_true_iff.symm⟩
  have htake_B : {q : α × List Bool | (q.1, q.2.take (L q.1)) ∈ B} ∈ PH (encPair enc encBits) := by
    refine PolyTimeReducible.mem_PH ⟨fun q => (q.1, q.2.take (L q.1)), ?_, fun _ => Iff.rfl⟩ hB
    exact (ComputableInPolyTime.fst enc encBits).prod
      (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits)
        (hL.comp (ComputableInPolyTime.fst enc encBits)))
  have hB'_PH : B' ∈ PH (encPair enc encBits) := inter_mem_PH hlen_ok htake_B
  obtain ⟨k, hk⟩ := mem_PH.mp hB'_PH
  have hk1 : B' ∈ SigmaP (k + 1) (encPair enc encBits) := SigmaP_subset_SigmaP_succ k hk
  have hex : {a | ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (a, w) ∈ B'} ∈
      PH enc :=
    SigmaP_subset_PH (k + 1) (mem_SigmaP_of_exists (Nat.le_add_left 1 k) hk1 p)
  convert hex using 1
  ext a
  simp only [Set.mem_ofPred_eq, B']
  constructor
  · rintro ⟨w, hw, hBw⟩
    refine ⟨w ++ List.replicate (p.eval (enc a).length - L a) false,
      by simp [hw, hp_ge a], by simp [hw], ?_⟩
    rwa [List.take_left' hw]
  · rintro ⟨w', _, hle, hBw'⟩
    exact ⟨w'.take (L a), by simp [hle], hBw'⟩

/-- **Bounded universal quantification in `PH`:** if `B ∈ PH (encPair enc encBits)` and `L` is
computable in polynomial time in unary, then `{a | ∀ w, w.length = L a → (a, w) ∈ B} ∈ PH enc`. -/
theorem PH_forall_of_computableInPolyTime_length {α : Type} {enc : α ↪ List Bool}
    {L : α → ℕ} {B : Set (α × List Bool)}
    (hL : ComputableInPolyTime L enc encUnary)
    (hB : B ∈ PH (encPair enc encBits)) :
    {a | ∀ w : List Bool, w.length = L a → (a, w) ∈ B} ∈ PH enc := by
  have hex := PH_exists_of_computableInPolyTime_length hL (compl_mem_PH hB)
  have hcompl := compl_mem_PH hex
  convert hcompl using 1
  ext a
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_not]

end Cslib.Complexity
