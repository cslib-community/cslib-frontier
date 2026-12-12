/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracle
public import CslibFrontier.Crypto.Quantum.QROM.FiatShamirQromAugment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Channel Multi-Round Fiat–Shamir QROM Soundness

This module proves adaptive Quantum Random Oracle Model (QROM) soundness of the transcript-chained
Fiat–Shamir transform for message-carrying `r`-round public-coin interactive proofs (`PublicCoinIP`)
satisfying round-by-round (RBR) soundness ([CanettiCHLRRW2019]; [CMS2019]; [Zhandry2019]).

The proof works directly on a single-channel `QuantumOracleAlg ι_FS Chal W` via
`CslibFrontier.Crypto.Quantum.QROM.CompressedOracle` and
`CslibFrontier.Crypto.Quantum.QROM.FiatShamirQromAugment`: the adversary is coherently augmented
with `r` sequential Fiat–Shamir verifier queries (`ipFsAugment`), the unordered escape event
`ipFsBadDB` is bounded by `norm_projDB_compJointRun_le` with budget `ε * |Chal|`, and recording
mismatches across the `r` verifier slots are bounded by Zhandry's Recording Lemma
(`norm_mismatch_decompAll_le`). No `register_result` entry is added pending verification of the
exact paper theorem locators.

## Main definitions

* `Cslib.Crypto.QROM.ipFsBadAt`, `Cslib.Crypto.QROM.ipFsBadDB`: compressed-database RBR escape
  events.

## Main results

* `Cslib.Crypto.QROM.ipFsBadDB_stable`, `Cslib.Crypto.QROM.norm_projDB_ipFsBadDB_le`: single-slot
  stability (with `pref.length < r` guard) and compressed-oracle norm bound for `ipFsBadDB`.
* `Cslib.Crypto.QROM.ip_decide_false_of_not_ipFsBadDB`: round-by-round persistence and rejection
  on recorded transcripts outside `ipFsBadDB`.
* `Cslib.Crypto.QROM.fiat_shamir_rbr_qrom_soundness`: adaptive QROM soundness bound
  `6 * (q + r)² * ε + 2 * r / |Chal|` for any `A` with `‖A.init‖ ≤ 1` and `A.queries ≤ q`.

## References

* [R. Canetti, Y. Chen, J. Holmgren, A. Lombardi, G. N. Rothblum, R. D. Rothblum, D. Wichs,
  *Fiat–Shamir: From Practice to Theory*][CanettiCHLRRW2019], STOC 2019 (locator not verified).
* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (`ePrint 2019/834`, locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (`ePrint 2018/276`, locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

/-! ### Compressed-database RBR bad event, stability, and persistence -/

section BadDB

variable {Stmt Msg Chal ι_FS : Type*}

/-- Single-slot round-by-round escape predicate for a recorded Fiat–Shamir entry `(z, c)`. -/
@[expose] def ipFsBadAt (r : ℕ) (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop) (z : ι_FS) (c : Chal) : Prop :=
  let (x, ms, cs) := fsDecode z
  ∃ hpos : 0 < ms.length, ms.length ≤ r ∧ cs.length + 1 = ms.length ∧
    doomed x (ms.dropLast.zip cs) ∧
    ¬ goodStep x (ms.dropLast.zip cs) (ms.getLast (List.ne_nil_of_length_pos hpos)) c

/-- Unordered compressed-database bad event: some recorded entry `(z, c)` in `D` escapes a doomed
proper transcript prefix of length `< r`. -/
@[expose] def ipFsBadDB (r : ℕ) (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop) (D : OracleDB ι_FS Chal) : Prop :=
  ∃ z : ι_FS, ∃ c : Chal, D z = some c ∧ ipFsBadAt r fsDecode doomed goodStep z c

/-- The empty compressed database does not satisfy `ipFsBadDB`. -/
theorem not_ipFsBadDB_empty (r : ℕ) (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop) :
    ¬ ipFsBadDB r fsDecode doomed goodStep (fun _ => none) := by
  rintro ⟨_, _, hD, _⟩; cases hD

open Classical in
/-- Single-slot stability of `ipFsBadDB` with budget `ε * |Chal|`, requiring `hε` only on proper
doomed prefixes (`pref.length < r`). -/
theorem ipFsBadDB_stable [DecidableEq ι_FS] [Fintype Chal] (r : ℕ)
    (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (Msg × Chal)) (m : Msg), pref.length < r → doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref m c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (z₀ : ι_FS) (D : OracleDB ι_FS Chal) :
    ∃ F : Finset Chal, (F.card : ℝ) ≤ ε * (Fintype.card Chal : ℝ) ∧
      ((∀ d : Option Chal, (∀ c ∈ F, d ≠ some c) →
          ¬ ipFsBadDB r fsDecode doomed goodStep (Function.update D z₀ d)) ∨
       (∀ d : Option Chal, (∀ c ∈ F, d ≠ some c) →
          ipFsBadDB r fsDecode doomed goodStep (Function.update D z₀ d))) := by
  let D₀ := Function.update D z₀ none
  by_cases hbase : ipFsBadDB r fsDecode doomed goodStep D₀
  · refine ⟨∅, by simp only [card_empty, Nat.cast_zero]; positivity, Or.inr fun d _ => ?_⟩
    obtain ⟨z, c, hDz, hat⟩ := hbase
    have hne : z ≠ z₀ := fun h => by
      subst h
      simp only [D₀, Function.update_self] at hDz
      cases hDz
    simp only [D₀, Function.update_of_ne hne] at hDz
    exact ⟨z, c, by rwa [Function.update_of_ne hne], hat⟩
  · rcases hdec : fsDecode z₀ with ⟨x, ms, cs⟩
    by_cases hcond : 0 < ms.length ∧ ms.length ≤ r ∧ cs.length + 1 = ms.length ∧
        doomed x (ms.dropLast.zip cs)
    · obtain ⟨hpos, hle, hcs, hdom⟩ := hcond
      let pref := ms.dropLast.zip cs
      let m := ms.getLast (List.ne_nil_of_length_pos hpos)
      have hplen : pref.length < r := by
        simp only [pref, List.length_zip, List.length_dropLast]
        omega
      let F : Finset Chal := univ.filter fun c : Chal => ¬ goodStep x pref m c
      refine ⟨F, hε x pref m hplen hdom, Or.inl fun d hav ⟨z, c, hDz, hat⟩ => ?_⟩
      by_cases hzz : z = z₀
      · subst hzz
        rw [Function.update_self] at hDz
        have hgood : goodStep x pref m c := by
          simpa only [F, mem_filter, mem_univ, true_and, not_not] using
            (show c ∉ F from fun hc => hav c hc hDz)
        unfold ipFsBadAt at hat
        rw [hdec] at hat
        obtain ⟨_, _, _, _, hng⟩ := hat
        exact hng hgood
      · rw [Function.update_of_ne hzz] at hDz
        exact hbase ⟨z, c, by simp only [D₀, Function.update_of_ne hzz, hDz], hat⟩
    · refine ⟨∅, by simp only [card_empty, Nat.cast_zero]; positivity,
        Or.inl fun d _ ⟨z, c, hDz, hat⟩ => ?_⟩
      by_cases hzz : z = z₀
      · subst hzz
        unfold ipFsBadAt at hat
        rw [hdec] at hat
        obtain ⟨hpos, hle, hcs, hdom, _⟩ := hat
        exact hcond ⟨hpos, hle, hcs, hdom⟩
      · rw [Function.update_of_ne hzz] at hDz
        exact hbase ⟨z, c, by simp only [D₀, Function.update_of_ne hzz, hDz], hat⟩

open Classical in
/-- Compressed-oracle amplitude bound on `ipFsBadDB` after `t` queries:
`‖projDB (ipFsBadDB ...) (compJointRun A t)‖ ≤ t * √(6 * ε) * ‖A.init‖`. -/
theorem norm_projDB_ipFsBadDB_le {W : Type*} [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype Chal] [DecidableEq Chal] [AddCommGroup Chal] [Fintype W]
    (R_FS : QromRange Chal) (r : ℕ) (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (Msg × Chal)) (m : Msg), pref.length < r → doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref m c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (A : QuantumOracleAlg ι_FS Chal W) (t : ℕ) :
    ‖projDB (ipFsBadDB r fsDecode doomed goodStep) (compJointRun A t)‖ ≤
      (t : ℝ) * Real.sqrt (6 * ε) * ‖A.init‖ := by
  have hcard_ne : (Fintype.card Chal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hle := norm_projDB_compJointRun_le R_FS (ipFsBadDB r fsDecode doomed goodStep)
    (not_ipFsBadDB_empty r fsDecode doomed goodStep)
    (fun _ => ε * (Fintype.card Chal : ℝ))
    (fun _ z D _ => ipFsBadDB_stable r fsDecode doomed goodStep hε0 hε z D) A t
  have hterm : 6 * (ε * (Fintype.card Chal : ℝ)) / (Fintype.card Chal : ℝ) = 6 * ε := by
    rw [← mul_assoc, mul_div_cancel_right₀ _ hcard_ne]
  simpa only [hterm, sum_const, card_range, nsmul_eq_mul] using hle

/-- If `¬ ipFsBadDB` holds and all `r` round Fiat–Shamir queries are recorded in `D`, then
`ip.decide` rejects any false statement `x ∉ lang`. -/
theorem ip_decide_false_of_not_ipFsBadDB {r : ℕ}
    {ip : PublicCoinIP r Stmt Msg Chal} {lang : Set Stmt}
    {doomed : Stmt → List (Msg × Chal) → Prop}
    {goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop}
    (hrbr : IPRoundByRoundSoundness ip lang doomed goodStep)
    {fsDecode : ι_FS → IPFSQuery Stmt Msg Chal} {D : OracleDB ι_FS Chal}
    {x : Stmt} (hx : x ∉ lang) (ms : Fin r → Msg) (cs : Fin r → Chal) (slot : Fin r → ι_FS)
    (hdec : ∀ j : Fin r, fsDecode (slot j) = (x, msgPrefix ms j, prevChals cs j))
    (hnoBad : ¬ ipFsBadDB r fsDecode doomed goodStep D)
    (hrec : ∀ j : Fin r, D (slot j) = some (cs j)) :
    ip.decide x ms cs = false := by
  let fullTr := List.ofFn fun i : Fin r => (ms i, cs i)
  have hdom : ∀ k ≤ r, doomed x (fullTr.take k) := by
    intro k hk
    induction k with
    | zero => simpa only [List.take_zero] using hrbr.init_doomed x hx
    | succ k ih =>
      let j : Fin r := ⟨k, hk⟩
      have hd := ih (Nat.le_of_lt hk)
      have hgood : goodStep x (fullTr.take k) (ms j) (cs j) := by
        by_contra hng
        refine hnoBad ⟨slot j, cs j, hrec j, ?_⟩
        unfold ipFsBadAt
        rw [hdec j]
        dsimp only
        have hpos : 0 < (msgPrefix ms j).length := by rw [length_msgPrefix]; omega
        have hzip : (msgPrefix ms j).dropLast.zip (prevChals cs j) = fullTr.take k := by
          rw [dropLast_msgPrefix, prevChals]
          refine List.ext_getElem ?_ fun i _ _ => by
            simp only [fullTr, List.getElem_zip, List.getElem_take, List.getElem_ofFn]
          simp only [fullTr, j, List.length_zip, List.length_take, List.length_ofFn, min_self]
        have hlast : (msgPrefix ms j).getLast (List.ne_nil_of_length_pos hpos) = ms j := by
          simp only [msgPrefix_eq_take_append, List.getLast_concat]
        exact ⟨hpos, (length_msgPrefix ms j).symm ▸ hk,
          by rw [length_prevChals, length_msgPrefix], by rwa [hzip], by rwa [hzip, hlast]⟩
      have hlt : k < fullTr.length := by rw [List.length_ofFn]; exact hk
      have hplen : (fullTr.take k).length < r := by
        simp only [List.length_take, fullTr, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt hk)]
        exact hk
      rw [List.take_succ_eq_append_getElem hlt,
        show fullTr[k]'hlt = (ms j, cs j) by simp only [fullTr, List.getElem_ofFn, j]]
      exact hrbr.step_doomed x (fullTr.take k) (ms j) (cs j) hplen hd hgood
  have hfull := hdom r le_rfl
  rw [List.take_of_length_le (by simp only [fullTr, List.length_ofFn, le_rfl])] at hfull
  exact hrbr.reject_of_doomed x ms cs hfull

end BadDB

/-! ### Single-channel compressed-oracle readout and headline soundness theorem -/

private theorem decompAll_comm_projAdv {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype W] [Nonempty Y]
    (P : ι × Y × W → Prop) [DecidablePred P] (ψ : JointState ι Y W) :
    projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => P p.1) (decompAll ψ) =
      decompAll (projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => P p.1) ψ) := by
  ext ⟨a, D⟩
  rw [projOutcomes_apply]
  by_cases hP : P a
  · simp only [hP, ↓reduceIte]
    exact decompAll_eq_of_eq_on_adv (fun _ => by simp only [projOutcomes_apply, hP, ↓reduceIte]) D
  · simp only [hP, ↓reduceIte]
    rw [show (decompAll (projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => P p.1) ψ)).ofLp
        (a, D) = (decompAll (0 : JointState ι Y W)).ofLp (a, D) from
      decompAll_eq_of_eq_on_adv (fun _ => by
        simp only [projOutcomes_apply, hP, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]) D,
      map_zero]
    rfl

open Classical in
private theorem stdJointRun_eq_zero_of_not_support {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [Fintype W] [AddCommGroup Y]
    (A : QuantumOracleAlg ι Y W) (t : ℕ)
    (E : (ι × Y × W) → (ι → Y) → Prop)
    (hsupp : ∀ H a, (A.runAt addStep H t).ofLp a ≠ 0 → E a H)
    (a : ι × Y × W) (D : OracleDB ι Y)
    (hnot : ¬ ∃ H : ι → Y, D = Option.some ∘ H ∧ E a H) :
    (stdJointRun A t).ofLp (a, D) = 0 := by
  let Q : (ι × Y × W) × OracleDB ι Y → Prop :=
    fun p => ∃ H : ι → Y, p.2 = Option.some ∘ H ∧ E p.1 H
  have hgood : measureProb (stdJointRun A t) (univ.filter Q) = ‖A.init‖ ^ 2 := by
    rw [measureProb_stdJointRun_eq_expect A t E]
    have hH (H : ι → Y) :
        measureProb (A.runAt addStep H t) (univ.filter fun a' => E a' H) = ‖A.init‖ ^ 2 := by
      have hbad : ∑ a' ∈ univ.filter (fun a' => ¬ E a' H),
          ‖(A.runAt addStep H t).ofLp a'‖ ^ 2 = 0 := sum_eq_zero fun a' ha' => by
        have hz : (A.runAt addStep H t).ofLp a' = 0 := by
          by_contra hnz; exact (mem_filter.mp ha').2 (hsupp H a' hnz)
        rw [hz, norm_zero, zero_pow two_ne_zero]
      have ht := sum_filter_add_sum_filter_not univ (fun a' => E a' H)
        (fun a' => ‖(A.runAt addStep H t).ofLp a'‖ ^ 2)
      rwa [hbad, add_zero, ← EuclideanSpace.norm_sq_eq, A.norm_runAt] at ht
    simp_rw [hH]
    exact Fintype.expect_const (‖A.init‖ ^ 2)
  have htot : measureProb (stdJointRun A t) (univ.filter Q) +
      ∑ p ∈ univ.filter (fun p => ¬ Q p), ‖(stdJointRun A t).ofLp p‖ ^ 2 = ‖A.init‖ ^ 2 := by
    rw [measureProb, sum_filter_add_sum_filter_not, ← EuclideanSpace.norm_sq_eq,
      stdJointRun_eq_decompAll_compJointRun, decompAll.norm_map, norm_compJointRun]
  have hrem : ∑ p ∈ univ.filter (fun p => ¬ Q p), ‖(stdJointRun A t).ofLp p‖ ^ 2 = 0 := by
    linarith
  have hsq : ‖(stdJointRun A t).ofLp (a, D)‖ ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hrem (a, D)
      (mem_filter.mpr ⟨mem_univ _, hnot⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private theorem measureProb_le_add_sum_cover {κ : Type*} [Fintype κ] {r : ℕ}
    (ψ : EuclideanSpace ℂ κ) (Win P0 : κ → Prop) [DecidablePred Win] [DecidablePred P0]
    (P1 : Fin r → κ → Prop) [∀ j, DecidablePred (P1 j)]
    (hcover : ∀ p : κ, Win p → P0 p ∨ ∃ j : Fin r, P1 j p) :
    measureProb ψ (univ.filter Win) ≤
      measureProb ψ (univ.filter P0) + ∑ j : Fin r, measureProb ψ (univ.filter (P1 j)) := by
  simp_rw [measureProb, sum_filter]
  rw [sum_comm (s := (univ : Finset (Fin r))), ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have h0nn : 0 ≤ if P0 p then ‖ψ.ofLp p‖ ^ 2 else 0 := by split_ifs <;> positivity
  have h1nn : 0 ≤ ∑ j : Fin r, if P1 j p then ‖ψ.ofLp p‖ ^ 2 else 0 :=
    sum_nonneg fun _ _ => by split_ifs <;> positivity
  by_cases hw : Win p
  · rcases hcover p hw with h0 | ⟨j₀, hj₀⟩
    · simp only [hw, h0, ↓reduceIte]; linarith
    · simp only [hw, ↓reduceIte]
      linarith [(show ‖ψ.ofLp p‖ ^ 2 ≤ if P1 j₀ p then ‖ψ.ofLp p‖ ^ 2 else 0 by
        simp only [hj₀, ↓reduceIte, le_rfl]).trans
        (single_le_sum (f := fun j => if P1 j p then ‖ψ.ofLp p‖ ^ 2 else 0)
          (fun _ _ => by split_ifs <;> positivity) (mem_univ j₀))]
  · simp only [hw, ↓reduceIte]; linarith

private theorem expect_adv_le_compJointRun {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype W] [AddCommGroup Y]
    (A : QuantumOracleAlg ι Y W) (t : ℕ) (P : ι × Y × W → Prop) [DecidablePred P] :
    (𝔼 H : ι → Y, measureProb (A.runAt addStep H t) (univ.filter P)) ≤
      measureProb (compJointRun A t) (univ.filter fun p => P p.1) := by
  classical
  have hstd := measureProb_stdJointRun_eq_expect A t (fun e _ => P e)
  refine ((expect_congr rfl fun _ _ =>
      congrArg (measureProb _) (by ext; simp only [mem_filter])).trans hstd.symm).le.trans ?_
  refine (measureProb_mono (stdJointRun A t) (T := univ.filter fun p => P p.1) (fun p hp => by
    simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.choose_spec.2⟩)).trans_eq ?_
  rw [← norm_projOutcomes_sq, ← norm_projOutcomes_sq, stdJointRun_eq_decompAll_compJointRun,
    decompAll_comm_projAdv P, decompAll.norm_map]

section Soundness

variable {r : ℕ} {Stmt Msg Chal ι_FS W : Type*}
  [Fintype ι_FS] [DecidableEq ι_FS] [Fintype Chal] [AddCommGroup Chal] [Fintype W]

open Classical in
private theorem ipFsAugment_mismatch_sum_le (x₀ : ι_FS) (w₀ : W)
    (stmt : ι_FS × Chal × W → Stmt) (msgs : ι_FS × Chal × W → Fin r → Msg)
    (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS) (A : QuantumOracleAlg ι_FS Chal W)
    (hinit : ‖A.init‖ ≤ 1) :
    let A_aug := ipFsAugment x₀ w₀ stmt msgs fsEnc A
    ∑ j : Fin r, measureProb (compJointRun A_aug (A.queries + r))
        (univ.filter fun p =>
          p.2 (ipFsQuerySlot stmt msgs fsEnc (ipFsAugOrig p.1) (ipFsAugChals p.1) j) ≠
            some (ipFsAugChals p.1 j)) ≤
      2 * (r : ℝ) / (Fintype.card Chal : ℝ) := by
  let A_aug := ipFsAugment x₀ w₀ stmt msgs fsEnc A
  have hinit_aug : ‖A_aug.init‖ ≤ 1 :=
    (norm_ipFsAugment_init x₀ w₀ stmt msgs fsEnc A).le.trans hinit
  let slotOf (j : Fin r) (e : IPFsAugReg r ι_FS Chal W) : ι_FS :=
    ipFsQuerySlot stmt msgs fsEnc (ipFsAugOrig e) (ipFsAugChals e) j
  have hcomp : compJointRun A_aug (A.queries + r) =
      decompAll (stdJointRun A_aug (A.queries + r)) := by
    rw [stdJointRun_eq_decompAll_compJointRun, decompAll_involutive]
  have hsn : ‖stdJointRun A_aug (A.queries + r)‖ ≤ 1 := by
    rw [stdJointRun_eq_decompAll_compJointRun, decompAll.norm_map, norm_compJointRun]
    exact hinit_aug
  calc ∑ j : Fin r, measureProb (compJointRun A_aug (A.queries + r))
          (univ.filter fun p => p.2 (slotOf j p.1) ≠ some (ipFsAugChals p.1 j))
      ≤ ∑ _j : Fin r, (2 / (Fintype.card Chal : ℝ)) := sum_le_sum fun j _ => by
        have hrec := (norm_mismatch_decompAll_le (slotOf j) (fun e => ipFsAugChals e j)
          (stdJointRun A_aug (A.queries + r)) fun e D hne =>
            stdJointRun_eq_zero_of_not_support A_aug (A.queries + r)
              (fun e' H => ∀ i : Fin r, H (slotOf i e') = ipFsAugChals e' i)
              (fun H _ hnz i => ipFsAugment_run_support x₀ w₀ stmt msgs fsEnc A H hnz i) e D
              (fun ⟨H, hD, hH⟩ => hne (by rw [hD, Function.comp_apply, hH j]))).trans
          (mul_le_of_le_one_right (Real.sqrt_nonneg _) hsn)
        rw [← hcomp] at hrec
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hrec 2
        rw [norm_projOutcomes_sq, Real.sq_sqrt (by positivity)] at hsq
        exact (le_of_eq (congrArg (measureProb _) (by ext; simp only [mem_filter]))).trans hsq
    _ = 2 * (r : ℝ) / (Fintype.card Chal : ℝ) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

open Classical in
/-- **Adaptive Multi-Round Fiat–Shamir QROM Soundness (from Round-by-Round Soundness)**:
for any `r`-round message-carrying `PublicCoinIP` with RBR escape probability at most `ε` on proper
doomed prefixes and any single-channel quantum adversary `A` with `‖A.init‖ ≤ 1` and
`A.queries ≤ q`, the expected probability over a uniform `H : ι_FS → Chal` that `A` outputs a false
statement `stmt a ∉ lang` and accepting messages `msgs a` is at most
`6 * (q + r)² * ε + 2 * r / |Chal|`. -/
theorem fiat_shamir_rbr_qrom_soundness
    (R_FS : QromRange Chal)
    {ip : PublicCoinIP r Stmt Msg Chal} {lang : Set Stmt}
    {doomed : Stmt → List (Msg × Chal) → Prop}
    {goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop}
    (hrbr : IPRoundByRoundSoundness ip lang doomed goodStep)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (Msg × Chal)) (m : Msg), pref.length < r → doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref m c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (stmt : ι_FS × Chal × W → Stmt) (msgs : ι_FS × Chal × W → Fin r → Msg)
    (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal) (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS)
    (hfs_inv : ∀ a (j : Fin r) (chals : Fin r → Chal),
      fsDecode (fsEnc (stmt a, msgPrefix (msgs a) j, prevChals chals j)) =
        (stmt a, msgPrefix (msgs a) j, prevChals chals j))
    (A : QuantumOracleAlg ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (q : ℕ) (hq : A.queries ≤ q) :
    (𝔼 H : ι_FS → Chal, measureProb (A.run addStep H)
        (univ.filter fun a => stmt a ∉ lang ∧
          ipFSVerify ip (H ∘ fsEnc) (stmt a) (msgs a) = true)) ≤
      6 * ((q + r : ℕ) : ℝ) ^ 2 * ε + 2 * (r : ℝ) / (Fintype.card Chal : ℝ) := by
  by_cases hne : Nonempty (ι_FS × Chal × W)
  · obtain ⟨⟨x₀, _, w₀⟩⟩ := hne
    let A_aug := ipFsAugment x₀ w₀ stmt msgs fsEnc A
    let Win (e : IPFsAugReg r ι_FS Chal W) : Prop :=
      stmt (ipFsAugOrig e) ∉ lang ∧
        ip.decide (stmt (ipFsAugOrig e)) (msgs (ipFsAugOrig e)) (ipFsAugChals e) = true
    have haug : (𝔼 H : ι_FS → Chal, measureProb (A.run addStep H)
          (univ.filter fun a => stmt a ∉ lang ∧
            ipFSVerify ip (H ∘ fsEnc) (stmt a) (msgs a) = true)) =
        𝔼 H : ι_FS → Chal,
          measureProb (A_aug.runAt addStep H (A.queries + r)) (univ.filter Win) :=
      expect_congr rfl fun H _ =>
        (measureProb_ipFsAugment_run_eq x₀ w₀ stmt msgs fsEnc A H
          (fun a c => stmt a ∉ lang ∧ ip.decide (stmt a) (msgs a) c = true)).symm
    let Bad := ipFsBadDB r fsDecode doomed goodStep
    let Mis (j : Fin r) (p : IPFsAugReg r ι_FS Chal W × OracleDB ι_FS Chal) : Prop :=
      p.2 (ipFsQuerySlot stmt msgs fsEnc (ipFsAugOrig p.1) (ipFsAugChals p.1) j) ≠
        some (ipFsAugChals p.1 j)
    have hcov := measureProb_le_add_sum_cover (compJointRun A_aug (A.queries + r))
      (fun p => Win p.1) (fun p => Bad p.2) Mis fun ⟨e, D⟩ ⟨hnl, hacc⟩ => by
        by_contra hnone; push Not at hnone
        have hf := ip_decide_false_of_not_ipFsBadDB hrbr hnl (msgs (ipFsAugOrig e))
          (ipFsAugChals e) (ipFsQuerySlot stmt msgs fsEnc (ipFsAugOrig e) (ipFsAugChals e))
          (hfs_inv (ipFsAugOrig e) · (ipFsAugChals e)) hnone.1
          (fun j => by simpa only [Mis, not_not] using hnone.2 j)
        rw [hf] at hacc; cases hacc
    have hbad : measureProb (compJointRun A_aug (A.queries + r)) (univ.filter fun p => Bad p.2) ≤
        6 * ((q + r : ℕ) : ℝ) ^ 2 * ε := by
      have hnb := (norm_projDB_ipFsBadDB_le R_FS r fsDecode doomed goodStep hε0 hε A_aug
        (A.queries + r)).trans (mul_le_of_le_one_right (by positivity)
          ((norm_ipFsAugment_init x₀ w₀ stmt msgs fsEnc A).le.trans hinit))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnb 2
      rw [projDB, norm_projOutcomes_sq, mul_pow, Real.sq_sqrt (by linarith)] at hsq
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (show ((A.queries + r : ℕ) : ℝ) ≤ ((q + r : ℕ) : ℝ) by
          exact_mod_cast Nat.add_le_add_right hq r) 2
      nlinarith
    linarith [haug.le.trans (expect_adv_le_compJointRun A_aug (A.queries + r) Win), hcov, hbad,
      ipFsAugment_mismatch_sum_le x₀ w₀ stmt msgs fsEnc A hinit]
  · rw [not_nonempty_iff] at hne
    have h0 (H : ι_FS → Chal) : measureProb (A.run addStep H)
        (univ.filter fun a => stmt a ∉ lang ∧
          ipFSVerify ip (H ∘ fsEnc) (stmt a) (msgs a) = true) = 0 := by
      simp [measureProb, Finset.univ_eq_empty]
    simp_rw [h0, Fintype.expect_const]
    positivity

end Soundness

end Cslib.Crypto.QROM
