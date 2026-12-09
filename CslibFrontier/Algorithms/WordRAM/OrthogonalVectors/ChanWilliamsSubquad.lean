/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsCore
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsFastOV
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsPrimitives
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Deterministic Subquadratic Orthogonal Vectors (`#OV` & `OV`) and Batch Partial Match
Width-blind deterministic standard-basis word-RAM algorithms [ChanWilliams2016] via `fastOVProg`
(adapting the algebraic band/mask layout of the unrefereed 2026 preprint [AlmanWilliams2026]):
per-query `#OV` (`cLogN`, `polylog`, `superpolylog`), `Cslib.Complexity.OV` decision + witness,
and All-Queries Batch Partial Match. -/
namespace Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
open Cslib.BitString Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.Algorithms.MatrixMultiplication.Schonhage Finset
public section
private structure OVMemArgs where (leftBase rightBase outHeader n d workBase : ℕ)
private word_enc_structure encOVMemArgs : OVMemArgs where
  leftBase : wordWords, rightBase : wordWords, outHeader : wordWords,
  n : wordWords, d : wordWords, workBase : wordWords
private instance : WordEncoding OVMemArgs := ⟨6, encOVMemArgs⟩
private def ovCountMemProg (a : OVMemArgs) : Memory.Prog Unit := do
  let L_n ← natLog2Prog a.n
  if 65535 < a.n then
    let lgR ← natLog2Prog (a.d / L_n + 2)
    let B := lgR + 1
    if 500000 * (B * B) < L_n + 1 then
      fastOVProg ⟨a.leftBase, a.rightBase, a.outHeader, a.n, a.d, L_n / (1800 * B), a.workBase⟩
    else
      bruteForceOVProg ⟨a.leftBase, a.rightBase, a.outHeader, a.n, a.d⟩
  else
    bruteForceOVProg ⟨a.leftBase, a.rightBase, a.outHeader, a.n, a.d⟩
private def OVCountMemSafe (w : ℕ) (a : OVMemArgs) (s : Memory.State) : Prop :=
  let L_n := (Nat.log
    2 a.n)
  let B := (Nat.log 2 (a.d / L_n + 2) + 1)
  let k1 := (L_n / (1800 * B))
  Fits w 500000 ∧
  Fits w (L_n + 1) ∧ (65535 < a.n → Fits w (a.d / L_n + 2) ∧ Fits w (1800 * B) ∧ Fits w (500000 * (B
  * B)) ∧ (500000 * (B * B) < L_n + 1 → FastOVSafe w ⟨a.leftBase, a.rightBase, a.outHeader, a.n,
  a.d, k1, a.workBase⟩ s) ∧ (¬(500000 * (B * B) < L_n + 1) → BruteForceOVSafe w ⟨a.leftBase,
  a.rightBase, a.outHeader, a.n, a.d⟩ s)) ∧ (¬(65535 < a.n) → BruteForceOVSafe w ⟨a.leftBase,
  a.rightBase, a.outHeader, a.n, a.d⟩ s)
private def ovCountMemWork (a : OVMemArgs) (s : Memory.State) : ℕ :=
  let L_n := (Nat.log 2 a.n)
  let
  B := (Nat.log 2 (a.d / L_n + 2) + 1)
  let k1 := (L_n / (1800 * B))
  2 * L_n + 2 * Nat.log 2 (a.d /
  L_n + 2) + 16 + if 65535 < a.n ∧ 500000 * (B * B) < L_n + 1 then fastOVWork ⟨a.leftBase,
  a.rightBase, a.outHeader, a.n, a.d, k1, a.workBase⟩ s else a.n * (a.n + 2)
private theorem ovCountMemProg_realizes : Realizes .exact ovCountMemProg WordEncoding.encode
  WordEncoding.encode OVCountMemSafe ovCountMemWork := by
  unfold ovCountMemProg
  realize [realizes_natLog2Prog, fastOVProg_realizes,
   bruteForceOVProg_realizes]
  all_goals
    have hlg1 := natLog2Prog_spec 0 d.n s
    obtain ⟨_, _, _, hst1, hres1⟩ := framedTriple_iff_realization.mp hlg1
    have hlg2 :=
     natLog2Prog_spec 0 (d.d / Nat.log 2 d.n + 2) s
    obtain ⟨_, _, _, hst2, hres2⟩ := framedTriple_iff_realization.mp hlg2
    revert h
    simp only [hst1, hres1, hst2, hres2] at *
    intro ⟨h500k, hLn1, hbig, hsmall⟩
    by_cases hn_gt : 65535 < d.n
    · have hLn_pos : 1 ≤ Nat.log 2 d.n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr
       (by omega)
      obtain ⟨hdR, h18B, h5B, hfast, hbf1⟩ := hbig hn_gt
      by_cases hfg : 500000 * ((Nat.log 2 (d.d / Nat.log 2 d.n + 2) + 1) *
          (Nat.log 2 (d.d / Nat.log 2 d.n + 2) + 1)) < Nat.log 2 d.n + 1
      · have hf := hfast hfg
        first
        | contradiction
        | assumption
        | fits
        | omega
        | (unfold ovCountMemWork; dsimp only; simp only [hn_gt, hfg, and_self, ↓reduceIte]; omega)
      · have hb := hbf1 hfg
        first
        | contradiction
        | assumption
        | fits
        | omega
        | (unfold ovCountMemWork; dsimp only; simp only [hn_gt, hfg, and_false, ↓reduceIte]; omega)
    · have hb := hsmall hn_gt
      first
      | contradiction
      | assumption
      | fits
      | omega
      | (unfold ovCountMemWork; dsimp only; simp only [hn_gt, false_and, ↓reduceIte]; omega)
private theorem ovCountMem_B_fits {w : ℕ} (I : ChanOVInstance) (s : Memory.State)
    (hfit : Fits w ((I.n + I.d + 2) ^ 180 + 2 * s.frontier)) :
    let L_n := Nat.log 2 I.n
    let B := Nat.log 2 (I.d / L_n + 2) + 1
    Fits w (I.d / L_n + 2) ∧ Fits w (1800 * B) ∧ Fits w (500000 * (B * B)) := by
  intro L_n B
  have hM_ge2 : 2 ≤ I.n + I.d + 2 := by omega
  have hdiv_le : I.d / L_n ≤ I.d := Nat.div_le_self _ _
  have hB_le : B ≤ I.d + 4 := by
    have : Nat.log 2 (I.d / L_n + 2) ≤ I.d / L_n + 2 := Nat.log_le_self 2 _
    dsimp only [B]
    omega
  have hB2_fit : Fits w (500000 * (B * B)) := by
    have h1 : B ≤ 3 * (I.n + I.d + 2) := by omega
    have h2 : 500000 * (B * B) ≤ 500000 * (9 * (I.n + I.d + 2) ^ 2) := calc
      500000 * (B * B) ≤ 500000 * ((3 * (I.n + I.d + 2)) * (3 * (I.n + I.d + 2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h1)
      _ = 500000 * (9 * (I.n + I.d + 2) ^ 2) := by ring
    have h3 : 4500000 * (I.n + I.d + 2) ^ 2 ≤ (I.n + I.d + 2) ^ 180 := by
      have hp1 : 4500000 ≤ (I.n + I.d + 2) ^ 30 :=
        (by decide : 4500000 ≤ 2 ^ 30).trans (Nat.pow_le_pow_left hM_ge2 30)
      calc 4500000 * (I.n + I.d + 2) ^ 2 ≤ (I.n + I.d + 2) ^ 30 * (I.n + I.d + 2) ^ 2 :=
            Nat.mul_le_mul_right _ hp1
        _ = (I.n + I.d + 2) ^ 32 := (pow_add _ 30 2).symm
        _ ≤ (I.n + I.d + 2) ^ 180 := Nat.pow_le_pow_right (by omega) (by decide)
    exact hfit.of_le (by omega)
  have h18B_fit : Fits w (1800 * B) := hB2_fit.of_le (by
    have : 1 ≤ B := by dsimp only [B]; omega
    nlinarith only [this])
  have hM_lin : 10 * (I.n + I.d + 2) ≤ (I.n + I.d + 2) ^ 180 := by
    have h1 : 10 ≤ (I.n + I.d + 2) ^ 179 :=
      (by decide : 10 ≤ 2 ^ 179).trans (Nat.pow_le_pow_left hM_ge2 179)
    calc 10 * (I.n + I.d + 2) ≤ (I.n + I.d + 2) ^ 179 * (I.n + I.d + 2) :=
          Nat.mul_le_mul_right _ h1
      _ = (I.n + I.d + 2) ^ 180 := (pow_succ _ 179).symm
  exact ⟨hfit.of_le (by omega), h18B_fit, hB2_fit⟩

private theorem ovCountMem_head_le_fastBudget {n d : ℕ} (hn64 : 65536 ≤ n)
    (hgate : 500000 * ((Nat.log 2 (d / Nat.log 2 n + 2) + 1) *
      (Nat.log 2 (d / Nat.log 2 n + 2) + 1)) ≤ Nat.log 2 n) :
    let L_n := Nat.log 2 n
    let B := Nat.log 2 (d / L_n + 2) + 1
    let k1 := L_n / (1800 * B)
    let s1 := 2 ^ k1
    let N := (n + s1 - 1) / s1
    2 * L_n + 2 * Nat.log 2 (d / L_n + 2) + 16 ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) := by
  intro L_n B k1 s1 N
  have hlgR_le : Nat.log 2 (d / L_n + 2) ≤ B := by dsimp only [B]; omega
  have hB_Ln : B ≤ L_n := by
    dsimp only [B, L_n]
    have hB1 : 1 ≤ Nat.log 2 (d / Nat.log 2 n + 2) + 1 := Nat.succ_pos _
    nlinarith only [hgate, hB1]
  have hs1p : 0 < s1 := Nat.two_pow_pos k1
  have hNp : 1 ≤ N := by
    have hs1_le : s1 ≤ n :=
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans
        (Nat.pow_log_le_self 2 (by omega))
    change 1 ≤ (n + s1 - 1) / s1
    exact (Nat.le_div_iff_mul_le hs1p).mpr (by omega)
  have hsN_pos : 1 ≤ s1 * (N * N) := Nat.mul_pos hs1p (Nat.mul_pos hNp hNp)
  have h1 : 2 * L_n + 2 * B + 16 ≤ 4 * (L_n + 16) ^ 2 := by nlinarith only [hB_Ln]
  have h2 : 4 * (L_n + 16) ^ 2 ≤ 10 ^ 15 * (L_n + 16) ^ 2 := Nat.mul_le_mul_right _ (by decide)
  have h3 : 10 ^ 15 * (L_n + 16) ^ 2 ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) :=
    Nat.le_mul_of_pos_right _ hsN_pos
  linarith only [hlgR_le, h1, h2, h3]

private theorem ovCountMemProg_spec {w : ℕ} (a : OVMemArgs) (I : ChanOVInstance) (s : Memory.State)
  (hn : a.n = I.n) (hd : a.d = I.d) (hdisjL : a.leftBase + I.n * I.d ≤ a.outHeader) (hdisjR :
  a.rightBase + I.n * I.d ≤ a.outHeader) (hout_wb : a.outHeader + 1 + I.n ≤ a.workBase) (hfr :
  a.workBase + 10 ^ 13 * (I.n + 2) ^ 4 + 2 * I.d + 128 ≤ s.frontier) (hmemL : ∀ (i : Fin I.n) (coord
  : Fin I.d), s.mem (a.leftBase + (i.val * I.d + coord.val)) = (I.left[i.val] coord).toNat) (hmemR :
  ∀ (j : Fin I.n) (coord : Fin I.d), s.mem (a.rightBase + (j.val * I.d + coord.val)) =
  (I.right[j.val] coord).toNat) (hfit : Fits w ((I.n + I.d + 2) ^ 180 + 2 * s.frontier)) :
    let L_n := Nat.log 2 I.n
    let B := Nat.log 2 (I.d / L_n + 2) + 1
    let k1 := L_n / (1800 * B)
    let s1 := 2 ^ k1
    let N := (I.n + s1 - 1) / s1
    let fastBudget := 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N))
    let memBudget := if 65536 ≤ I.n ∧ 500000 * (B * B) ≤ L_n then fastBudget else 2 * I.n * I.n *
     I.d + I.n + 1
    OVCountMemSafe w a s ∧
    (65536 ≤ I.n → 500000 * (B * B) ≤ L_n → ovCountMemWork a s ≤ 2 * fastBudget) ∧
    Memory.FramedTriple w s (ovCountMemProg a) memBudget (Set.Ico a.outHeader s.frontier)
      fun _ t => t.frontier = s.frontier ∧ outputList t.mem a.outHeader = I.perQueryCounts := by
  intro L_n B k1 s1 N fastBudget memBudget
  rcases a with ⟨leftBase, rightBase, outHeader, an, ad, workBase⟩
  dsimp only at hn hd hdisjL hdisjR hout_wb hfr hmemL hmemR ⊢
  subst an ad
  have h2_180 : 2 ^ 180 ≤ (I.n + I.d + 2) ^ 180 := Nat.pow_le_pow_left (by omega) 180
  have h10_40 : 10 ^ 40 ≤ 2 ^ 180 := by decide
  have h65_fit : Fits w 500000 := hfit.of_le (by omega)
  have hLn_le : Nat.log 2 I.n ≤ I.n := Nat.log_le_self 2 I.n
  have hLn1_fit : Fits w (Nat.log 2 I.n + 1) := hfit.of_le (by
    have h1 : 10 ≤ (I.n + I.d + 2) ^ 179 :=
      (by decide : 10 ≤ 2 ^ 179).trans (Nat.pow_le_pow_left (by omega) 179)
    have h2 : 10 * (I.n + I.d + 2) ≤ (I.n + I.d + 2) ^ 180 :=
      (Nat.mul_le_mul_right _ h1).trans_eq (pow_succ _ 179).symm
    omega)
  have hlg1_tr := (natLog2Prog_spec w I.n s).mono le_rfl fun r t ⟨ht, hr⟩ => And.intro hr ht
  let S_out : Set ℕ := Set.Ico outHeader s.frontier
  have hsub_bf : Set.Ico outHeader (outHeader + 1 + I.n) ⊆ S_out :=
    Set.Ico_subset_Ico le_rfl (by omega)
  obtain ⟨hbf_s, hbf_tr⟩ := bruteForceOVProg_spec ⟨leftBase, rightBase, outHeader, I.n, I.d⟩ I s rfl
    rfl hdisjL hdisjR (by dsimp only; omega) hmemL hmemR (hfit.of_le (by omega))
  by_cases hn_gt : 65535 < I.n
  · have hn64 : 65536 ≤ I.n := by omega
    obtain ⟨hdR_fit, h18B_fit, hB2_fit⟩ := ovCountMem_B_fits I s hfit
    have hlg2_tr : Memory.FramedTriple w s (natLog2Prog (I.d / L_n + 2)) 0 ∅
        fun r t => r = B - 1 ∧ t = s :=
      (natLog2Prog_spec w (I.d / L_n + 2) s).mono le_rfl fun r t ⟨ht, hr⟩ =>
        ⟨by rw [hr]; dsimp only [B]; omega, ht⟩
    have hB1 : B - 1 + 1 = B := by dsimp only [B]; omega
    by_cases hfg : 500000 * (B * B) < L_n + 1
    · have hgate : 500000 * (B * B) ≤ L_n := by omega
      obtain ⟨hf_s, hf_w, hf_tr⟩ := fastOVProg_spec ⟨leftBase, rightBase, outHeader, I.n, I.d, k1,
        workBase⟩ I s rfl rfl hn64 rfl hgate hdisjL hdisjR hout_wb hfr hmemL hmemR hfit
      refine ⟨⟨h65_fit, hLn1_fit, fun _ => ⟨hdR_fit, h18B_fit, hB2_fit, fun _ => hf_s,
        fun h => absurd hfg h⟩, fun h => absurd hn_gt h⟩, fun _ _ => ?_, ?_⟩
      · unfold ovCountMemWork; dsimp only; rw [ite_eq_left ⟨hn_gt, hfg⟩]
        have hhead := ovCountMem_head_le_fastBudget (d := I.d) hn64 hgate
        change fastOVWork _ s ≤ fastBudget at hf_w
        dsimp only [fastBudget, L_n, B, k1, s1, N] at hhead hf_w ⊢
        linarith only [hhead, hf_w]
      · dsimp only [memBudget]; rw [ite_eq_left ⟨hn64, hgate⟩]; unfold ovCountMemProg; dsimp only
        refine (Memory.FramedTriple.call_eq hlg1_tr (Set.empty_subset S_out) (c₂ := fastBudget)
          ?_).mono (by omega) fun _ _ => id
        rw [ite_eq_left hn_gt]
        refine (Memory.FramedTriple.call_eq hlg2_tr (Set.empty_subset S_out) (c₂ := fastBudget)
          ?_).mono (by omega) fun _ _ => id
        rw [hB1, ite_eq_left hfg]
        exact hf_tr
    · have hnot_gate : ¬(65536 ≤ I.n ∧ 500000 * (B * B) ≤ L_n) := by omega
      refine ⟨⟨h65_fit, hLn1_fit, fun _ => ⟨hdR_fit, h18B_fit, hB2_fit, fun h => absurd h hfg,
        fun _ => hbf_s⟩, fun h => absurd hn_gt h⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hnot_gate, ?_⟩
      dsimp only [memBudget]; rw [ite_eq_right hnot_gate]; unfold ovCountMemProg; dsimp only
      refine (Memory.FramedTriple.call_eq hlg1_tr (Set.empty_subset S_out)
        (c₂ := 2 * I.n * I.n * I.d + I.n + 1) ?_).mono (by omega) fun _ _ => id
      rw [ite_eq_left hn_gt]
      refine (Memory.FramedTriple.call_eq hlg2_tr (Set.empty_subset S_out)
        (c₂ := 2 * I.n * I.n * I.d + I.n + 1) ?_).mono (by omega) fun _ _ => id
      rw [hB1, ite_eq_right hfg]
      exact hbf_tr.frame_mono hsub_bf
  · have hnot_gate : ¬(65536 ≤ I.n ∧ 500000 * (B * B) ≤ L_n) := by omega
    refine ⟨⟨h65_fit, hLn1_fit, fun h => absurd h hn_gt, fun _ => hbf_s⟩,
      fun h1 h2 => absurd ⟨h1, h2⟩ hnot_gate, ?_⟩
    dsimp only [memBudget]; rw [ite_eq_right hnot_gate]; unfold ovCountMemProg; dsimp only
    refine (Memory.FramedTriple.call_eq hlg1_tr (Set.empty_subset S_out)
      (c₂ := 2 * I.n * I.n * I.d + I.n + 1) ?_).mono (by omega) fun _ _ => id
    rw [ite_eq_right hn_gt]
    exact hbf_tr.frame_mono hsub_bf
private theorem div_le_of_le_mul {a b c : ℕ} (h : a ≤ c * b) : a / b ≤ c := by
  by_cases hb : b = 0
  · simp [hb]
  · exact (Nat.div_le_iff_le_mul_add_pred (Nat.pos_of_ne_zero hb)).mpr
     (by rw [Nat.mul_comm] at h; omega)
private theorem list_getElem_idx_eq {α : Type} {xs : List α} {i j : ℕ} {hi : i < xs.length} {hj : j
  < xs.length} (h : i = j) : xs[i]'hi = xs[j]'hj := by
  cases h
  rfl
private theorem getElem_flatten_ofFn {m n : ℕ} (f : Fin m → Fin n → ℕ) (i : Fin m) (j : Fin n) :
    ((List.ofFn fun a : Fin m => List.ofFn fun b : Fin n => f a b).flatten)[i.val * n + j.val]'(by
      simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
       List.length_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * n := (Nat.add_one_mul _ _).symm
        _ ≤ m * n := Nat.mul_le_mul_right n i.isLt) = f i j := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rcases i with ⟨iv, hi⟩
    cases iv with
    | zero =>
      simp only [List.ofFn_succ, List.flatten_cons, zero_mul, zero_add]
      rw
       [List.getElem_append_left (by simp only [List.length_ofFn]; exact j.isLt)]
      simp only
       [List.getElem_ofFn, Fin.zero_eta]
    | succ i' =>
      simp only [List.ofFn_succ, List.flatten_cons]
      have hge : (List.ofFn fun b : Fin n => f 0
       b).length ≤ (i' + 1) * n + j.val :=
       (by simp only [List.length_ofFn]; rw [Nat.add_one_mul]; omega)
      rw [List.getElem_append_right
       hge]
      have hidx : (i' + 1) * n + j.val - (List.ofFn fun b : Fin n => f 0 b).length = i' * n +
       j.val := (by simp only [List.length_ofFn]; rw [Nat.add_one_mul]; omega)
      have hrec := ih (fun
       a b => f a.succ b) ⟨i', Nat.lt_of_succ_lt_succ hi⟩
      dsimp only at hrec
      exact
       (list_getElem_idx_eq hidx).trans hrec
private theorem init_mem_eq_getElem {words : List ℕ} {k : ℕ} (hk : k < words.length) :
  (Memory.State.init words).mem (k + 1) = words[k] := by
  change (if k + 1 = 0 then words.length else words.getD (k + 1 - 1) 0) = words[k]
  simp only
   [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
   List.getElem?_eq_getElem hk, Option.getD_some]
private theorem init_mem_two_grid_blocks {n d : ℕ} (f g : Fin n → Fin d → ℕ) :
    let words := [n, d] ++ (List.ofFn fun i : Fin n => List.ofFn fun c : Fin d => f i c).flatten ++
      (List.ofFn fun j : Fin n => List.ofFn fun c : Fin d => g j c).flatten
    words.getD 0 0 = n ∧ words.getD 1 0 = d ∧
    (∀ (i : Fin n) (c : Fin d), (Memory.State.init words).mem (3 + (i.val * d + c.val)) = f i c) ∧
    (∀ (j : Fin n) (c : Fin d),
      (Memory.State.init words).mem (3 + n * d + (j.val * d + c.val)) = g j c) := by
  intro words
  have hlen : ∀ h : Fin n → Fin d → ℕ,
      ((List.ofFn fun i : Fin n => List.ofFn fun c : Fin d => h i c).flatten).length = n * d :=
    fun h => by
      simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
        List.length_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlenW : words.length = 2 + 2 * (n * d) := by
    simp only [words, List.length_append, List.length_cons, List.length_nil, hlen]
    omega
  have hidx : ∀ (i : Fin n) (c : Fin d), i.val * d + c.val < n * d := fun i c =>
    calc i.val * d + c.val < i.val * d + d := Nat.add_lt_add_left c.isLt _
      _ = (i.val + 1) * d := (Nat.add_one_mul _ _).symm
      _ ≤ n * d := Nat.mul_le_mul_right _ i.isLt
  refine ⟨rfl, rfl, fun i c => ?_, fun j c => ?_⟩
  · have hlt := hidx i c
    rw [show 3 + (i.val * d + c.val) = ((i.val * d + c.val) + 1 + 1) + 1 by omega,
      init_mem_eq_getElem (by omega)]
    simp only [words, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ]
    rw [List.getElem_append_left (by rw [hlen]; exact hlt)]
    exact getElem_flatten_ofFn f i c
  · have hlt := hidx j c
    rw [show 3 + n * d + (j.val * d + c.val) = ((n * d + (j.val * d + c.val)) + 1 + 1) + 1 by omega,
      init_mem_eq_getElem (by omega)]
    simp only [words, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [hlen]; omega)]
    exact (list_getElem_idx_eq (by rw [hlen]; omega)).trans (getElem_flatten_ofFn g j c)
private theorem ov_encode_mem (I : ChanOVInstance) : I.encode.getD 0 0 = I.n ∧ I.encode.getD 1 0 =
  I.d ∧ (∀ (i : Fin I.n) (c : Fin I.d), (Memory.State.init I.encode).mem (3 + (i.val * I.d + c.val))
  = (I.left[i.val] c).toNat) ∧ (∀ (j : Fin I.n) (c : Fin I.d), (Memory.State.init I.encode).mem (3 +
  I.n * I.d + (j.val * I.d + c.val)) = (I.right[j.val] c).toNat) :=
  init_mem_two_grid_blocks (fun i c => (I.left[i.val] c).toNat)
    (fun j c => (I.right[j.val] c).toNat)
private theorem pm_encode_mem (P : BatchPartialMatchInstance) : P.encode.getD 0 0 = P.n ∧
  P.encode.getD 1 0 = P.d ∧ (∀ (j : Fin P.n) (c : Fin P.d), (Memory.State.init P.encode).mem (3 +
  (j.val * P.d + c.val)) = (P.db[j.val] c).toNat) ∧ (∀ (i : Fin P.n) (c : Fin P.d),
  (Memory.State.init P.encode).mem (3 + P.n * P.d + (i.val * P.d + c.val)) = querySymCode
  (P.queries[i.val] c)) :=
  init_mem_two_grid_blocks (fun j c => (P.db[j.val] c).toNat)
    (fun i c => querySymCode (P.queries[i.val] c))
private theorem pow200_lt_of_logWidth {M w : ℕ} (hw : Cslib.WordRAM.logWidth 200 M ≤ w) : M ^ 200 <
  2 ^ w := by
  have hlog : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hp : M ^ 200
   < 2 ^ (200 * (Nat.log 2 M + 1)) :=
   (by rw [Nat.mul_comm 200, pow_mul]; exact Nat.pow_lt_pow_left hlog (by decide : 200 ≠ 0))
  have
   hle : 200 * (Nat.log 2 M + 1) ≤ w := (by
   have : 200 * (Nat.log 2 M + 1) ≤ Cslib.WordRAM.logWidth 200 M :=
    (by unfold Cslib.WordRAM.logWidth; omega); omega)
  exact lt_of_lt_of_le hp (Nat.pow_le_pow_right
   (by decide) hle)
private theorem fits_sq_of_logWidth {M v w : ℕ} (hM : 2 ≤ M) (hw : Cslib.WordRAM.logWidth 200 M ≤ w)
  (hv : v ≤ M * M) : Fits w v := by
  have hw200 := pow200_lt_of_logWidth hw
  have hsq : M * M ≤ M ^ 200 :=
   (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide))
  exact Fits.of_le hw200
   (hv.trans hsq)
private def ovAllocSize (n d : ℕ) : ℕ := n + 2 + 10000000000000 * ((n + 2) * (n + 2) * ((n + 2) * (n
  + 2))) + 2 * d + 128
private theorem allocSize_fits_triple {w n d extra : ℕ}
    (hw : Cslib.WordRAM.logWidth 200 (n + d + 2) ≤ w) (hextra : extra ≤ 6 * (n * d)) :
    let fr := 3 + extra + ovAllocSize n d
    Fits w ((n + d + 2) ^ 180 + 2 * fr) ∧ Fits w 10000000000000 ∧ Fits w (fr + n + d + 16) := by
  intro fr
  generalize hM_def : n + d + 2 = M_in at hw ⊢
  have hM_ge2 : 2 ≤ M_in := by omega
  have hM_pos : 1 ≤ M_in := by omega
  have hM200_fit : Fits w (M_in ^ 200) := pow200_lt_of_logWidth hw
  have hsz_bound : fr + n + d + 16 ≤ M_in ^ 60 := by
    dsimp only [fr]
    unfold ovAllocSize
    have h1 : (n + 2) * (n + 2) * ((n + 2) * (n + 2)) ≤ M_in ^ 4 := by
      have hnM : n + 2 ≤ M_in := by omega
      calc _ ≤ M_in * M_in * (M_in * M_in) :=
            Nat.mul_le_mul (Nat.mul_le_mul hnM hnM) (Nat.mul_le_mul hnM hnM)
        _ = M_in ^ 4 := by ring
    have h10_13 : (10000000000000 : ℕ) ≤ M_in ^ 45 :=
      (by decide : 10000000000000 ≤ 2 ^ 45).trans (Nat.pow_le_pow_left hM_ge2 45)
    have hterm : 10000000000000 * ((n + 2) * (n + 2) * ((n + 2) * (n + 2))) ≤ M_in ^ 49 :=
      calc _ ≤ M_in ^ 45 * M_in ^ 4 := Nat.mul_le_mul h10_13 h1
        _ = M_in ^ 49 := (pow_add M_in 45 4).symm
    have hM49 : M_in ^ 49 ≤ M_in ^ 50 := Nat.pow_le_pow_right hM_pos (by decide)
    have hnd : 6 * (n * d) ≤ 2 * M_in ^ 2 := by
      have hsum : n + d ≤ M_in := by omega
      zify at hsum ⊢
      nlinarith [sq_nonneg ((n : ℤ) - d)]
    have hM2 : M_in ^ 2 ≤ M_in ^ 50 := Nat.pow_le_pow_right hM_pos (by decide)
    have hM1 : M_in ≤ M_in ^ 50 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hM_pos (by decide : 1 ≤ 50)
    have h1_50 : 1 ≤ M_in ^ 50 := Nat.one_le_pow 50 M_in hM_pos
    have h256_60 : 256 * M_in ^ 50 ≤ M_in ^ 60 := by
      have h256 : 256 ≤ M_in ^ 10 :=
        (by decide : 256 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left hM_ge2 10)
      calc 256 * M_in ^ 50 ≤ M_in ^ 10 * M_in ^ 50 := Nat.mul_le_mul_right _ h256
        _ = M_in ^ 60 := (pow_add M_in 10 50).symm
    have hin_d : 2 * n + 3 * d ≤ 3 * M_in := by omega
    linarith only [hextra, hterm, hM49, hnd, hM2, hin_d, hM1, h1_50, h256_60]
  have h60_180 : M_in ^ 60 ≤ M_in ^ 180 := Nat.pow_le_pow_right hM_pos (by decide)
  have h3_200 : 3 * M_in ^ 180 ≤ M_in ^ 200 := by
    have : 3 ≤ M_in ^ 20 := (by decide : 3 ≤ 2 ^ 20).trans (Nat.pow_le_pow_left hM_ge2 20)
    calc 3 * M_in ^ 180 ≤ M_in ^ 20 * M_in ^ 180 := Nat.mul_le_mul_right _ this
      _ = M_in ^ 200 := (pow_add M_in 20 180).symm
  have h10_200 : 10000000000000 ≤ M_in ^ 200 :=
    (by decide : 10000000000000 ≤ 2 ^ 200).trans (Nat.pow_le_pow_left hM_ge2 200)
  exact ⟨hM200_fit.of_le (by linarith only [hsz_bound, h60_180, h3_200]),
    hM200_fit.of_le h10_200, hM200_fit.of_le (by linarith only [hsz_bound, h60_180, h3_200])⟩
private def ovTopProg (nd : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := Prod.fst nd
  let d := Prod.snd nd
  let np2 := n + 2
  let sq := np2 * np2
  let outHeader ← Memory.allocDirty (np2 + 10000000000000 * (sq * sq) + 2 * d + 128)
  ovCountMemProg ⟨3, 3 + n * d, outHeader, n, d, outHeader + 1 + n⟩
  pure outHeader
private def OVTopSafe (w : ℕ) (nd : ℕ × ℕ) (s : Memory.State) : Prop :=
  let n := (Prod.fst nd)
  let
  d := (Prod.snd nd)
  let sz := (ovAllocSize n d)
  let s1 : Memory.State := (⟨s.mem, s.frontier +
  sz⟩)
  Fits w 10000000000000 ∧ Fits w (s.frontier + sz) ∧ Fits w (s.frontier + 1 + n) ∧ Fits w (3 +
  n * d) ∧ OVCountMemSafe w ⟨3, 3 + n * d, s.frontier, n, d, s.frontier + 1 + n⟩ s1
private def ovTopWork (nd : ℕ × ℕ) (s : Memory.State) : ℕ :=
  let n := (Prod.fst nd)
  let d :=
  (Prod.snd nd); let s1 : Memory.State := (⟨s.mem, s.frontier + ovAllocSize n d⟩); ovCountMemWork
  ⟨3, 3 + n * d, s.frontier, n, d, s.frontier + 1 + n⟩ s1 + 4
private theorem ovTopProg_realizes : Realizes .exact ovTopProg WordEncoding.encode
  WordEncoding.encode OVTopSafe ovTopWork := by
  unfold ovTopProg; realize [ovCountMemProg_realizes]; all_goals
    rcases d with ⟨n, d0⟩
    rcases h with ⟨h10_13, hfr, hfn, h3nd, hov⟩
    have hsz : n + 2 +
     10000000000000 * ((n + 2) * (n + 2) * ((n + 2) * (n + 2))) + 2 * d0 + 128 = ovAllocSize n d0 :=
     rfl
    dsimp only at *
    first
    | exact hov | (rw [hsz] at *; fits) | fits
    | exact hfr.of_le (by unfold ovAllocSize; nlinarith only [])
    | (unfold ovTopWork ovAllocSize; dsimp only; omega)
private theorem ovTopProg_spec {w : ℕ} (I : ChanOVInstance) (hw : I.admittedWidth ≤ w) :
    let s0 := Memory.State.init I.encode
    let L_n := Nat.log 2 I.n
    let B := Nat.log 2 (I.d / L_n + 2) + 1
    let k1 := L_n / (1800 * B)
    let s1 := 2 ^ k1
    let N := (I.n + s1 - 1) / s1
    let fastBudget := 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N))
    let memBudget := if 65536 ≤ I.n ∧ 500000 * (B * B) ≤ L_n then fastBudget + 1 else 2 * I.n * I.n
     * I.d + I.n + 2
    OVTopSafe w (I.n, I.d) s0 ∧
    (65536 ≤ I.n → 500000 * (B * B) ≤ L_n → ovTopWork (I.n, I.d) s0 ≤ 2 * fastBudget + 4) ∧
    Memory.Triple w s0 (ovTopProg (I.n, I.d)) memBudget
      fun outHdr t => outHdr = 3 + 2 * I.n * I.d ∧
        t.frontier = 3 + 2 * I.n * I.d + ovAllocSize I.n I.d ∧ Fits w (outHdr + I.n) ∧
        (∀ a < 3 + 2 * I.n * I.d, t.mem a = s0.mem a) ∧
        outputList t.mem outHdr = I.perQueryCounts := by
  intro s0 L_n B k1 s1 N fastBudget memBudget
  have hs0_fr : s0.frontier = 3 + 2 * I.n * I.d :=
   (by change I.encode.length + 1 = _; rw [I.length_encode]; omega)
  let sAlloc : Memory.State := ⟨s0.mem, s0.frontier + ovAllocSize I.n I.d⟩
  have hfit_pair : Fits w ((I.n + I.d + 2) ^ 180 + 2 * sAlloc.frontier) ∧
      Fits w 10000000000000 ∧ Fits w (sAlloc.frontier + I.n + 16) := by
    have hfr_eq : sAlloc.frontier = 3 + 2 * (I.n * I.d) + ovAllocSize I.n I.d := by
      dsimp only [sAlloc]
      rw [hs0_fr, Nat.mul_assoc]
    obtain ⟨h1, h2, h3⟩ := allocSize_fits_triple (extra := 2 * (I.n * I.d)) hw (by omega)
    rw [hfr_eq]
    exact ⟨h1, h2, h3.of_le (by omega)⟩
  obtain ⟨hfit_ov, h10_13_fit, hfit_sAlloc⟩ := hfit_pair
  obtain ⟨_, _, hmemL, hmemR⟩ := ov_encode_mem I
  have hfr_ov : (s0.frontier + 1 + I.n) + 10 ^ 13 *
   (I.n + 2) ^ 4 + 2 * I.d + 128 ≤ sAlloc.frontier := (by
   change (s0.frontier + 1 + I.n) + 10 ^ 13 * (I.n + 2) ^ 4 + 2 * I.d + 128 ≤ s0.frontier +
    ovAllocSize I.n I.d; unfold ovAllocSize; have hpow4 : (I.n + 2) ^ 4 = (I.n + 2) * (I.n + 2) *
    ((I.n + 2) * (I.n + 2)) := (by ring); rw [hpow4]; norm_num; omega)
  obtain ⟨hov_s, hov_w, hov_tr⟩ := ovCountMemProg_spec ⟨3, 3 + I.n * I.d, s0.frontier, I.n, I.d,
   s0.frontier + 1 + I.n⟩ I sAlloc rfl rfl (by dsimp only; rw [hs0_fr, Nat.mul_assoc]; omega)
   (by dsimp only; rw [hs0_fr, Nat.mul_assoc]; omega) (by dsimp only; omega) hfr_ov hmemL hmemR
   hfit_ov
  clear hfit_ov
  have hsafe : OVTopSafe w (I.n, I.d) s0 := ⟨h10_13_fit, hfit_sAlloc.of_le
   (by dsimp only [sAlloc]; omega), hfit_sAlloc.of_le
   (by dsimp only [sAlloc]; unfold ovAllocSize; omega), hfit_sAlloc.of_le
   (by dsimp only [sAlloc]; rw [hs0_fr, Nat.mul_assoc]; omega), hov_s⟩
  refine ⟨hsafe, fun h1 h2 =>
   ?_, ?_⟩
  · unfold ovTopWork
    dsimp only
    have hw := hov_w h1 h2
    change ovCountMemWork _ _ ≤ 2 * fastBudget
     at hw
    linarith only [hw]
  · unfold ovTopProg
    dsimp only
    have hsz_eq : I.n + 2 + 10000000000000 * ((I.n + 2) * (I.n + 2) *
     ((I.n + 2) * (I.n + 2))) + 2 * I.d + 128 = ovAllocSize I.n I.d := rfl
    rw [hsz_eq]
    let ovB := if 65536 ≤ I.n ∧ 500000 * (B * B) ≤ L_n then fastBudget else 2 * I.n * I.n * I.d +
     I.n + 1
    refine (Memory.Triple.allocDirty_bind (c := ovB + 0) (hfit_sAlloc.of_le
     (by dsimp only [sAlloc]; omega)) ?_).mono ?_ fun _ _ => id
    · refine Memory.Triple.bind (c₂ := 0) (Memory.Triple.mono hov_tr le_rfl fun _ t ⟨hm, ht_fr,
       hout⟩ => ?_)
      refine Memory.Triple.pure ⟨hs0_fr, ?_, ?_, ?_, hout⟩
      · rw [ht_fr]
        dsimp only [sAlloc]
        rw [hs0_fr]
      · exact hfit_sAlloc.of_le (by dsimp only [sAlloc]; unfold ovAllocSize; omega)
      · intro a ha
        exact hm.2 a (by dsimp only [sAlloc]; rw [hs0_fr]; omega)
         (by simp only [Set.mem_Ico]; rw [hs0_fr]; omega)
    · dsimp only [memBudget, ovB]
      split_ifs <;> omega
private def scanPosStep (p : ℕ × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let base := Prod.fst p
  let idx := Prod.fst (Prod.snd p)
  let found := Prod.fst (Prod.snd (Prod.snd p))
  let firstIdx := Prod.snd (Prod.snd (Prod.snd p))
  do
    let cnt ← Memory.read (base + idx)
    if found = 0 then
      if 0 < cnt then pure (idx + 1, (1, idx))
      else pure (idx + 1, (0, 0))
    else
      pure (idx + 1, (found, firstIdx))
private abbrev ScanPosSafe (w : ℕ) (p : ℕ × (ℕ × (ℕ × ℕ))) (_ : Memory.State) : Prop := Fits w 1 ∧
  Fits w (Prod.fst p + Prod.fst (Prod.snd p)) ∧ Fits w (Prod.fst (Prod.snd p) + 1)
private theorem scanPosStep_realizes : Realizes .exact scanPosStep WordEncoding.encode
  WordEncoding.encode ScanPosSafe (fun _ _ => 2) := by
  unfold scanPosStep
  realize
  all_goals
    rcases d with ⟨base, ⟨idx, ⟨found, firstIdx⟩⟩⟩
    rcases h with ⟨h1, haddr, hidx1⟩
    dsimp only
     at *
    fits
private theorem perQueryCounts_pos_iff (I : ChanOVInstance) (i : Fin I.n) : 0 <
  I.perQueryCounts[i.val]'(by simp [ChanOVInstance.perQueryCounts]) ↔ ∃ j : Fin I.n, isOrthogonal
  I.left[i.val] I.right[j.val] = true := by
  simp only [ChanOVInstance.perQueryCounts, List.getElem_ofFn]
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have h0 : (∑ j : Fin I.n, if isOrthogonal I.left[i.val] I.right[j.val] then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hall j]
    omega
  · rintro ⟨j0, hj0⟩
    have hle : (if isOrthogonal I.left[i.val] I.right[j0.val] then 1 else 0) ≤ ∑ j
     : Fin I.n, if isOrthogonal I.left[i.val] I.right[j.val] then 1 else 0 := Finset.single_le_sum
     (f := fun j : Fin I.n => if isOrthogonal I.left[i.val] I.right[j.val] then 1 else 0) (fun _ _
     => Nat.zero_le _) (Finset.mem_univ j0)
    simp only [hj0, ↓reduceIte] at hle
    omega
private theorem scanPos_spec {w : ℕ} (outHdr : ℕ) (I : ChanOVInstance) (s : Memory.State) (hfr :
  outHdr + 1 + I.n ≤ s.frontier) (hout : outputList s.mem outHdr = I.perQueryCounts) (hfit : Fits w
  (outHdr + 1 + I.n)) : iterationSafe scanPosStep ScanPosSafe w (outHdr + 1) I.n (0, (0, 0)) s ∧
  Memory.FramedTriple w s (iterate scanPosStep (outHdr + 1) I.n (0, (0, 0))) I.n ∅ fun res t => t =
  s ∧
        let found := Prod.fst (Prod.snd res)
        let i0 := Prod.snd (Prod.snd res)
        (found = 1 ∨ found = 0) ∧ (found = 1 ↔ I.hasOrthogonalPair) ∧ (found = 1 → ∃ hi0 : i0 < I.n,
          ∃ j : Fin I.n, isOrthogonal I.left[i0] I.right[j.val] = true) := by
  have hout_eq := outputList_eq_iff.mp hout
  have hlen_pqc : I.perQueryCounts.length = I.n :=
   (by simp [ChanOVInstance.perQueryCounts])
  have hcell : ∀ k (hk : k < I.n), s.mem (outHdr + 1 +
   k) = I.perQueryCounts[k]'(hlen_pqc ▸ hk) := fun k hk => hout_eq.2 ⟨k, hlen_pqc ▸ hk⟩
  have hloop := Memory.FramedTriple.iterate (body := scanPosStep) (safe := ScanPosSafe) (w := w)
    (d := outHdr + 1) (c := 1) (n := I.n) (a₀ := (0, (0, 0))) (s := s) (S := ∅)
    (Q := fun res t => t = s ∧
      let found := Prod.fst (Prod.snd res); let i0 := Prod.snd (Prod.snd res)
      (found = 1 ∨ found = 0) ∧ (found = 1 ↔ I.hasOrthogonalPair) ∧ (found = 1 → ∃ hi0 : i0 < I.n,
        ∃ j : Fin I.n, isOrthogonal I.left[i0] I.right[j.val] = true))
    (fun k acc t => t = s ∧ acc.1 = k ∧ ((acc.2.1 = 0 ∧ ∀ i : Fin I.n, i.val < k →
          ∀ j : Fin I.n, isOrthogonal I.left[i.val] I.right[j.val] = false) ∨
       (acc.2.1 = 1 ∧ ∃ hi0 : acc.2.2 < I.n,
          ∃ j : Fin I.n, isOrthogonal I.left[acc.2.2] I.right[j.val] = true)))
    ⟨rfl, rfl, Or.inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
    (fun k hk acc t ⟨ht, hacc1, hinv⟩ _ => by
      subst t
      rcases acc with ⟨curI, found, firstI⟩
      dsimp only at hacc1 hinv
      subst curI
      refine
       ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega), hfit.of_le
       (by dsimp only; omega)⟩, ?_⟩
      unfold scanPosStep
      dsimp only
      refine
       Memory.FramedTriple.read_bind (by omega) ?_
      rw [hcell k hk]
      rcases hinv with ⟨hf0, hnone⟩ |
       ⟨hf1, hwit⟩
      · rw [hf0, ite_eq_left rfl]
        by_cases hpos : 0 < I.perQueryCounts[k]'(hlen_pqc ▸ hk)
        · rw [ite_eq_left hpos]
          obtain ⟨j, hj⟩ := (perQueryCounts_pos_iff I ⟨k, hk⟩).mp hpos
          exact
           Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl, Or.inr ⟨rfl, hk, j, hj⟩⟩
        · rw [ite_eq_right hpos]
          refine Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl, Or.inl ⟨rfl,
           fun i hi j => ?_⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact hnone i hlt j
          · by_contra htrue
            have htr : isOrthogonal I.left[k] I.right[j.val] = true := by
              cases hbool : isOrthogonal I.left[i.val] I.right[j.val]
              · exact absurd hbool htrue
              · simpa only [heq] using hbool
            exact hpos ((perQueryCounts_pos_iff I ⟨k, hk⟩).mpr ⟨j, htr⟩)
      · rw [hf1, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
        exact Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl, Or.inr ⟨rfl, hwit⟩⟩)
    (fun res t ⟨ht, _, hinv⟩ _ => by
      refine ⟨ht, ?_⟩
      rcases hinv with ⟨hf0, hnone⟩ | ⟨hf1, hi0, j, hj⟩
      · dsimp only
        refine ⟨Or.inr hf0, ?_, fun h => by omega⟩
        rw [hf0]
        refine
         ⟨fun h => by omega, ?_⟩
        rintro ⟨i, j, hij⟩
        rw [hnone i i.isLt j] at hij
        exact
         (Bool.false_ne_true hij).elim
      · refine ⟨Or.inl hf1, ?_, fun _ => ⟨hi0, j, hj⟩⟩
        rw [hf1]
        exact ⟨fun _ => ⟨⟨_, hi0⟩, j, hj⟩, fun _ => rfl⟩)
  simpa only [one_mul] using hloop
private def ovDecTopProg (nd : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := Prod.fst nd
  let outHdr ← ovTopProg nd
  let scan ← iterate scanPosStep (outHdr + 1) n (0, (0, 0))
  pure (Prod.fst (Prod.snd scan))
private def OVDecTopSafe (w : ℕ) (nd : ℕ × ℕ) (s : Memory.State) : Prop :=
  let n := (Prod.fst nd)
  let outHdr := ((Memory.spec 0).clientResult s (ovTopProg nd))
  let s1 := ((Memory.spec
  0).clientState s (ovTopProg nd))
  Fits w 1 ∧ Fits w (outHdr + 1) ∧ OVTopSafe w nd s ∧
  iterationSafe scanPosStep ScanPosSafe w (outHdr + 1) n (0, (0, 0)) s1
private def ovDecTopWork (nd : ℕ × ℕ) (s : Memory.State) : ℕ := ovTopWork nd s + 3 * Prod.fst nd + 4
private theorem ovDecTopProg_realizes : Realizes .exact ovDecTopProg WordEncoding.encode
  WordEncoding.encode OVDecTopSafe ovDecTopWork := by
  unfold ovDecTopProg
  realize [ovTopProg_realizes, scanPosStep_realizes]
  all_goals
    rcases d with ⟨n, d0⟩
    rcases h with ⟨h1, hout1, htop, hscan⟩
    dsimp only at *
    first
    | assumption
    | fits
    | exact iterationSafe_imp hscan (fun _ => rfl) (fun _ _ hs => by
        dsimp only; repeat' (first | exact hs | fits | omega | apply And.intro))
    | (simp only [iterationWork_const]; unfold ovDecTopWork; dsimp only; omega)
private def ovWitTopProg (nd : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := Prod.fst nd
  let d := Prod.snd nd
  let outHdr ← ovTopProg nd
  let scan ← iterate scanPosStep (outHdr + 1) n (0, (0, 0))
  let found := Prod.fst (Prod.snd scan)
  let i0 := Prod.snd (Prod.snd scan)
  if found = 1 then
    let pr ← findOrthPartnerProg ⟨3 + i0 * d, 3 + n * d, n, d⟩
    let wHdr ← Memory.allocDirty 4
    Memory.write wHdr 3
    Memory.write (wHdr + 1) 1
    Memory.write (wHdr + 2) i0
    Memory.write (wHdr + 3) (Prod.snd pr)
    pure wHdr
  else
    let wHdr ← Memory.allocDirty 2
    Memory.write wHdr 1
    Memory.write (wHdr + 1) 0
    pure wHdr
private def OVWitTopSafe (w : ℕ) (nd : ℕ × ℕ) (s : Memory.State) : Prop :=
  let n := (Prod.fst nd)
  let d := (Prod.snd nd)
  let outHdr := ((Memory.spec 0).clientResult s (ovTopProg nd))
  let s1 :=
  ((Memory.spec 0).clientState s (ovTopProg nd)); let scan := ((Memory.spec 0).clientResult s1
  (iterate scanPosStep (outHdr + 1) n (0, (0, 0)))); let s2 := ((Memory.spec 0).clientState s1
  (iterate scanPosStep (outHdr + 1) n (0, (0, 0)))); let found := (Prod.fst (Prod.snd scan)); let i0
  := (Prod.snd (Prod.snd scan))
  Fits w 4 ∧ Fits w (outHdr + 1) ∧ OVTopSafe w nd s ∧ iterationSafe
  scanPosStep ScanPosSafe w (outHdr + 1) n (0, (0, 0)) s1 ∧ s2 = s1 ∧ (found = 1 → Fits w (3 + i0 *
  d) ∧ Fits w (3 + n * d) ∧ Fits w (s1.frontier + 4) ∧ FindOrthPartnerSafe w ⟨3 + i0 * d, 3 + n * d,
  n, d⟩ s1 ∧ (Memory.spec 0).clientState s1 (findOrthPartnerProg ⟨3 + i0 * d, 3 + n * d, n, d⟩) =
  s1) ∧ (found ≠ 1 → Fits w (s1.frontier + 2))
private def ovWitTopWork (nd : ℕ × ℕ) (s : Memory.State) : ℕ := ovTopWork nd s + 4 * Prod.fst nd +
  12
private theorem ovWitTopProg_realizes : Realizes .exact ovWitTopProg WordEncoding.encode
  WordEncoding.encode OVWitTopSafe ovWitTopWork := by
  unfold ovWitTopProg
  realize [ovTopProg_realizes, scanPosStep_realizes,
   findOrthPartnerProg_realizes]
  all_goals
    rcases d with ⟨n, d0⟩
    rcases h with ⟨h4, hout1, htop, hscan, hs2_eq, hyes, hno⟩
    dsimp only
     at *
    first
    | assumption
    | fits
    | exact iterationSafe_imp hscan (fun _ => rfl) (fun _ _ hs => by
        dsimp only; repeat' (first | exact hs | fits | omega | apply And.intro))
    | (by_cases hf : ((Memory.spec 0).clientResult
          ((Memory.spec 0).clientState s (ovTopProg (n, d0)))
          (iterate scanPosStep ((Memory.spec 0).clientResult s (ovTopProg (n, d0)) + 1)
            n (0, 0, 0))).2.1 = 1
       · obtain ⟨hi0d, hnd, hfr4, hfop, hst_fop⟩ := hyes hf
         first
         | contradiction
         | ((repeat' (first | rw [hs2_eq] | rw [hst_fop])); first | assumption | fits)
         | (simp only [iterationWork_const, ite_eq_left hf]; unfold ovWitTopWork; dsimp only; omega)
       · have hfr2 := hno hf
         first
         | contradiction
         | (rw [hs2_eq]; fits)
         | (simp only [iterationWork_const, ite_eq_right hf]
            unfold ovWitTopWork; dsimp only; omega))
private theorem ovDecTopProg_spec {w : ℕ} (I : ChanOVInstance) (hw : I.admittedWidth ≤ w) :
    let s0 := Memory.State.init I.encode
    let L_n := Nat.log 2 I.n
    let B := Nat.log 2 (I.d / L_n + 2) + 1
    let k1 := L_n / (1800 * B)
    let s1 := 2 ^ k1
    let N := (I.n + s1 - 1) / s1
    let fastBudget := 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N))
    65536 ≤ I.n → 500000 * (B * B) ≤ L_n → OVDecTopSafe w (I.n, I.d) s0 ∧ ovDecTopWork (I.n, I.d) s0
    ≤ 3 * fastBudget ∧
    Memory.Triple w s0 (ovDecTopProg (I.n, I.d)) (2 * fastBudget)
      fun res _ => res = if I.toComplexityOV ∈ Cslib.Complexity.OV then 1 else 0 := by
  intro s0 L_n B k1 s1 N fastBudget hn64 hgate
  obtain ⟨htop_s, htop_w_fn, htop_tr⟩ := ovTopProg_spec I hw
  have htop_w := htop_w_fn hn64 hgate
  obtain ⟨hv_top, hmc_top, houtHdr_eq, ht1_fr, hfit_outn, _, hout_list⟩ := triple_iff_realization.mp
   htop_tr
  generalize houtHdr_def : (Memory.spec 0).clientResult s0 (ovTopProg (I.n, I.d)) = outHdr
   at houtHdr_eq hfit_outn hout_list
  generalize hs1_def : (Memory.spec 0).clientState s0 (ovTopProg
   (I.n, I.d)) = st1 at ht1_fr hout_list
  have hfit_scan : Fits w (outHdr + 1 + I.n) :=
   fits_sq_of_logWidth (by omega : 2 ≤ I.n + I.d + 2) hw (by rw [houtHdr_eq]; nlinarith only [])
  have hfit1 : Fits w 1 := hfit_scan.of_le (by omega)
  obtain ⟨hscan_s, hscan_tr⟩ := scanPos_spec outHdr I st1
   (by rw [ht1_fr, houtHdr_eq]; unfold ovAllocSize; omega) hout_list hfit_scan
  have hs1N_ge_n : I.n ≤ s1 * (N * N) := by
    have hs1_pos : 0 < s1 := Nat.two_pow_pos k1
    have hs1_le : s1 ≤ I.n := (Nat.pow_le_pow_right
     (by decide) (Nat.div_le_self _ _)).trans (Nat.pow_log_le_self 2 (by omega))
    have hn_cov : I.n
     ≤ s1 * N := (by
     have hdm := Nat.div_add_mod (I.n + s1 - 1) s1; have hrem := Nat.mod_lt (I.n + s1 - 1) hs1_pos
     have hN_eq : N = (I.n + s1 - 1) / s1 := rfl; rw [← hN_eq] at hdm; omega)
    have hNp : 1 ≤ N :=
     (Nat.le_div_iff_mul_le hs1_pos).mpr (by omega)
    calc I.n ≤ s1 * N := hn_cov
      _ = (s1 * N) * 1 := (Nat.mul_one _).symm
      _ ≤ (s1 * N) * N := Nat.mul_le_mul_left _ hNp
      _ = s1 * (N * N) := by ring
  have hfb_ge : 10 ^ 15 * I.n + 16 ≤ fastBudget := (by
   dsimp only [fastBudget]; have h1 : 256 ≤ (L_n + 16) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_left
    16 L_n) 2; have h2 : 256 * (10 ^ 15 * I.n) ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) := (calc
      256 * (10 ^ 15 * I.n) = 10 ^ 15 * 256 * I.n := (by ring)
      _ ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hs1N_ge_n); have hI_pos : 1 ≤ I.n := (by omega);
    nlinarith only [h2, hI_pos])
  refine ⟨?_, ?_, ?_⟩
  · unfold OVDecTopSafe
    rw [houtHdr_def, hs1_def]
    dsimp only
    exact ⟨hfit1, hfit_scan.of_le
     (by omega), htop_s, hscan_s⟩
  · unfold ovDecTopWork
    dsimp only
    change ovTopWork (I.n, I.d) s0 ≤ 2 * fastBudget + 4 at htop_w
    have h3n : 3 * I.n ≤ 10 ^ 15 * I.n := Nat.mul_le_mul_right _ (by decide)
    linarith only [htop_w,
     hfb_ge, h3n]
  · unfold ovDecTopProg
    dsimp only
    have htop_tr' : Memory.Triple w s0 (ovTopProg (I.n, I.d))
     (fastBudget + 1) fun r t => r = outHdr ∧ t = st1 := (by
     refine triple_iff_realization.mpr ⟨hv_top, ?_, houtHdr_def, hs1_def⟩; rw [ite_eq_left ⟨hn64,
      hgate⟩] at hmc_top; exact hmc_top)
    refine (Memory.Triple.bind (c₂ := I.n + 0) (htop_tr'.mono
     le_rfl fun r t ⟨hr, ht⟩ => ?_)).mono (by omega) fun _ _ => id
    rw [hr, ht]
    refine
     Memory.Triple.bind (c₂ := 0) (Memory.Triple.mono hscan_tr le_rfl fun res t' ⟨_, _, hf_or,
     hf_iff, _⟩ => ?_)
    refine Memory.Triple.pure ?_
    by_cases hmem : I.toComplexityOV ∈ Cslib.Complexity.OV
    · rw [ite_eq_left hmem]
      exact hf_or.resolve_right (by
        have := hf_iff.mpr (I.hasOrthogonalPair_iff_mem_OV.mpr hmem); omega)
    · rw [ite_eq_right hmem]
      exact hf_or.resolve_left fun hf1 => hmem
       (I.hasOrthogonalPair_iff_mem_OV.mp (hf_iff.mp hf1))
private theorem fastGate_nd_le_s1N2 {n d : ℕ} (hn64 : 65536 ≤ n)
    (hgate : 500000 * ((Nat.log 2 (d / Nat.log 2 n + 2) + 1) *
      (Nat.log 2 (d / Nat.log 2 n + 2) + 1)) ≤ Nat.log 2 n) : let L_n := Nat.log 2 n
    let B := Nat.log 2 (d / L_n + 2) + 1
    let k1 := L_n / (1800 * B)
    let s1 := 2 ^ k1
    let N := (n + s1 - 1) / s1; 1 ≤ N ∧ n ≤ s1 * N ∧ n * (d + 1) ≤ s1 * (N * N) := by
  intro L_n B k1 s1 N
  change 500000 * (B * B) ≤ L_n at hgate
  have hB_ge2 : 2 ≤ B := (by
   have : 1 ≤ Nat.log 2 (d / L_n + 2) := (Nat.le_log_iff_pow_le (by decide) (Nat.succ_ne_zero
    _)).mpr (Nat.le_add_left 2 _); dsimp only [B]; omega)
  have hLn_ge : 2000000 ≤ L_n :=
   (by nlinarith only [hgate, hB_ge2])
  have hB_le : B ≤ L_n / 1000 := (by
   have : 1000 * B ≤ 500000 * (B * B) := (by nlinarith only [hB_ge2]); exact (Nat.le_div_iff_mul_le
    (by decide)).mpr (by rw [Nat.mul_comm]; omega))
  have hk1_le : k1 ≤ L_n / 3600 := (by
   have hdm := Nat.div_mul_le_self L_n (1800 * B); have hk_eq : L_n / (1800 * B) = k1 := rfl; rw
    [hk_eq] at hdm; have : 3600 * k1 ≤ k1 * (1800 * B) := (by nlinarith only [hB_ge2]); exact
    (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; omega))
  have hs1_pos : 0 < s1 :=
   Nat.two_pow_pos k1
  have hpow_Ln : 2 ^ L_n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hs1_le_n
   : s1 ≤ n := (Nat.pow_le_pow_right (by decide) (by omega : k1 ≤ L_n)).trans hpow_Ln
  have hn_cov :
   n ≤ s1 * N := (by
   have hdm := Nat.div_add_mod (n + s1 - 1) s1; have hrem := Nat.mod_lt (n + s1 - 1) hs1_pos; have
    hN_eq : N = (n + s1 - 1) / s1 := rfl; rw [← hN_eq] at hdm; omega)
  have hmul : s1 * 2 ^ (L_n -
   k1) ≤ s1 * N := (calc
    s1 * 2 ^ (L_n - k1) = 2 ^ L_n := (by dsimp only [s1]; rw [← pow_add]; congr 1; omega)
    _ ≤ n := hpow_Ln
    _ ≤ s1 * N := hn_cov)
  have hN_pow : 2 ^ (L_n - k1) ≤ N := Nat.le_of_mul_le_mul_left hmul
   hs1_pos
  have hd_lt : d / L_n + 2 < 2 ^ B := Nat.lt_pow_succ_log_self (by decide) _
  have hd1_le
   : d + 1 ≤ 2 ^ B * L_n := (by
   have hdm := Nat.div_add_mod d L_n; have hrem : d % L_n < L_n := Nat.mod_lt d (by omega); have h1
    : d + 1 ≤ (d / L_n + 2) * L_n := (by
     have hcomm : L_n * (d / L_n) = (d / L_n) * L_n := Nat.mul_comm _ _; nlinarith only [hdm, hrem,
      hcomm]); exact h1.trans (Nat.mul_le_mul_right L_n hd_lt.le))
  have hLn_pow : L_n ≤ 2 ^ (L_n /
   4) := (by
   have hsq := sq_linear_lt_two_pow (q := L_n / 4) (by omega); have : L_n ≤ (10 * (L_n / 4) + 11) ^
    2 := (by have h1 : L_n ≤ 4 * (L_n / 4) + 3 := (by omega); nlinarith only [h1]); exact
    this.trans hsq.le)
  have hd1_N : d + 1 ≤ N := (calc
    d + 1 ≤ 2 ^ B * L_n := hd1_le
    _ ≤ 2 ^ B * 2 ^ (L_n / 4) := Nat.mul_le_mul_left _ hLn_pow
    _ = 2 ^ (B + L_n / 4) := (pow_add 2 B _).symm
    _ ≤ 2 ^ (L_n - k1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ N := hN_pow)
  refine ⟨le_trans Nat.one_le_two_pow hN_pow, hn_cov, ?_⟩
  calc n * (d + 1) ≤ (s1 * N) * N := Nat.mul_le_mul hn_cov hd1_N
    _ = s1 * (N * N) := by ring
private theorem ovWitTop_yes_branch {w : ℕ} (I : ChanOVInstance) (st1 : Memory.State)
    (ht1_fr : st1.frontier = 3 + 2 * I.n * I.d + ovAllocSize I.n I.d)
    (ht1_in : ∀ a < 3 + 2 * I.n * I.d, st1.mem a = (Memory.State.init I.encode).mem a)
    (hfit_env : Fits w (st1.frontier + I.n + I.d + 16))
    (i0 : ℕ) (hi0 : i0 < I.n) (jw : Fin I.n)
    (hjw : isOrthogonal I.left[i0] I.right[jw.val] = true) :
    Fits w (3 + i0 * I.d) ∧ Fits w (3 + I.n * I.d) ∧ Fits w (st1.frontier + 4) ∧
    FindOrthPartnerSafe w ⟨3 + i0 * I.d, 3 + I.n * I.d, I.n, I.d⟩ st1 ∧
    (Memory.spec 0).clientState st1 (findOrthPartnerProg ⟨3 + i0 * I.d, 3 + I.n * I.d, I.n, I.d⟩) =
      st1 ∧
    Memory.FramedTriple w st1 (findOrthPartnerProg ⟨3 + i0 * I.d, 3 + I.n * I.d, I.n, I.d⟩)
      (2 * I.n * I.d) ∅ fun pr t =>
      t = st1 ∧ ∃ j : Fin I.n, pr.2 = j.val ∧ isOrthogonal I.left[i0] I.right[j.val] = true := by
  obtain ⟨_, _, hmemL0, hmemR0⟩ := ov_encode_mem I
  have hi0_mul : (i0 + 1) * I.d ≤ I.n * I.d := Nat.mul_le_mul_right I.d hi0
  have hmemA_st1 : ∀ coord : Fin I.d,
      st1.mem (3 + i0 * I.d + coord.val) = (I.left[i0] coord).toNat := fun coord => by
    have hlt : i0 * I.d + coord.val < I.n * I.d := by
      have := coord.isLt
      rw [Nat.add_one_mul] at hi0_mul
      omega
    rw [Nat.add_assoc, ht1_in _ (by rw [Nat.mul_assoc]; omega)]
    exact hmemL0 ⟨i0, hi0⟩ coord
  have hmemR_st1 : ∀ (j : Fin I.n) (coord : Fin I.d),
      st1.mem (3 + I.n * I.d + (j.val * I.d + coord.val)) = (I.right[j.val] coord).toNat :=
    fun j coord => by
      have hlt : j.val * I.d + coord.val < I.n * I.d :=
        calc j.val * I.d + coord.val < j.val * I.d + I.d := Nat.add_lt_add_left coord.isLt _
          _ = (j.val + 1) * I.d := (Nat.add_one_mul _ _).symm
          _ ≤ I.n * I.d := Nat.mul_le_mul_right _ j.isLt
      rw [ht1_in _ (by rw [Nat.mul_assoc]; omega)]
      exact hmemR0 j coord
  obtain ⟨hfop_s, hfop_tr⟩ := findOrthPartnerProg_spec ⟨3 + i0 * I.d, 3 + I.n * I.d, I.n, I.d⟩
    I.left[i0] I.right st1
    (by dsimp only; rw [ht1_fr, Nat.add_assoc 3, ← Nat.add_one_mul, Nat.mul_assoc]; omega)
    (by dsimp only; rw [ht1_fr, Nat.mul_assoc]; omega) hmemA_st1 hmemR_st1
    (hfit_env.of_le (by dsimp only; omega))
  obtain ⟨_, _, _, hst_fop, _⟩ := framedTriple_iff_realization.mp hfop_tr
  refine ⟨hfit_env.of_le (by rw [ht1_fr, Nat.mul_assoc]; nlinarith only [hi0_mul]),
    hfit_env.of_le (by rw [ht1_fr, Nat.mul_assoc]; omega), hfit_env.of_le (by omega), hfop_s,
    hst_fop, hfop_tr.mono le_rfl fun pr t ⟨ht, h1, h2⟩ => ⟨ht, h1 (h2 ⟨jw, hjw⟩)⟩⟩
private theorem ovWitTop_write_yes_triple {w : ℕ} (I : ChanOVInstance) (st1 : Memory.State)
    (iVal jVal : ℕ) (hi0 : iVal < I.n) (j : Fin I.n) (hj_eq : jVal = j.val)
    (hj_orth : isOrthogonal I.left[iVal] I.right[j.val] = true)
    (hfit_env : Fits w (st1.frontier + I.n + I.d + 16)) (hfr4 : Fits w (st1.frontier + 4)) :
    Memory.Triple w st1 (do
        let hdr ← Memory.allocDirty 4
        Memory.write hdr 3
        Memory.write (hdr + 1) 1
        Memory.write (hdr + 2) iVal
        Memory.write (hdr + 3) jVal
        pure hdr) 5 fun wHdr t =>
      ∃ out : List ℕ, outputList t.mem wHdr = out ∧ Fits w (wHdr + out.length) ∧
        (I.hasOrthogonalPair → ∃ i j : Fin I.n, out = [1, i.val, j.val] ∧
          isOrthogonal I.left[i.val] I.right[j.val] = true) ∧
        (¬I.hasOrthogonalPair → out = [0]) := by
  have hhas : I.hasOrthogonalPair := ⟨⟨iVal, hi0⟩, j, hj_orth⟩
  refine Memory.Triple.allocDirty_bind (c := 4) hfr4 ?_
  refine Memory.Triple.write_bind (by dsimp only; omega) (hfit_env.of_le (by omega)) ?_
  refine Memory.Triple.write_bind (by dsimp only; omega) (hfit_env.of_le (by omega)) ?_
  refine Memory.Triple.write_bind (by dsimp only; omega) (hfit_env.of_le (by omega)) ?_
  refine Memory.Triple.write_bind (by dsimp only; omega)
    (by rw [hj_eq]; exact hfit_env.of_le (by have := j.isLt; omega)) ?_
  refine Memory.Triple.pure ⟨[1, iVal, jVal], ?_,
    hfr4.of_le (by simp only [List.length_cons, List.length_nil]; omega),
    fun _ => ⟨⟨iVal, hi0⟩, j, by rw [hj_eq], hj_orth⟩, fun hno => absurd hhas hno⟩
  rw [outputList_eq_iff]
  refine ⟨?_, fun idx => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
    rfl
  · fin_cases idx
    · simp only [Cslib.WordRAM.Block.read]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      rfl
    · simp only [Cslib.WordRAM.Block.read, List.length_cons, List.length_nil]
      rw [show st1.frontier + 1 + 1 = st1.frontier + 2 by omega,
        Function.update_of_ne (by omega), Function.update_self]
      rfl
    · simp only [Cslib.WordRAM.Block.read, List.length_cons, List.length_nil]
      rw [show st1.frontier + 1 + 2 = st1.frontier + 3 by omega, Function.update_self]
      rfl

private theorem ovWitTop_write_no_triple {w : ℕ} (I : ChanOVInstance) (st1 : Memory.State)
    (hnot : ¬I.hasOrthogonalPair) (hfit_env : Fits w (st1.frontier + I.n + I.d + 16)) :
    Memory.Triple w st1 (do
        let hdr ← Memory.allocDirty 2
        Memory.write hdr 1
        Memory.write (hdr + 1) 0
        pure hdr) 3 fun wHdr t =>
      ∃ out : List ℕ, outputList t.mem wHdr = out ∧ Fits w (wHdr + out.length) ∧
        (I.hasOrthogonalPair → ∃ i j : Fin I.n, out = [1, i.val, j.val] ∧
          isOrthogonal I.left[i.val] I.right[j.val] = true) ∧
        (¬I.hasOrthogonalPair → out = [0]) := by
  refine Memory.Triple.allocDirty_bind (c := 2) (hfit_env.of_le (by omega)) ?_
  refine Memory.Triple.write_bind (by dsimp only; omega) (hfit_env.of_le (by omega)) ?_
  refine Memory.Triple.write_bind (by dsimp only; omega) (hfit_env.of_le (by omega)) ?_
  refine Memory.Triple.pure ⟨[0], ?_,
    hfit_env.of_le (by simp only [List.length_cons, List.length_nil]; omega),
    fun h => absurd h hnot, fun _ => rfl⟩
  rw [outputList_eq_iff]
  refine ⟨?_, fun idx => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega), Function.update_self]
    rfl
  · fin_cases idx
    simp only [Cslib.WordRAM.Block.read]
    rw [Function.update_self]
    rfl

private theorem ovWitTopProg_spec {w : ℕ} (I : ChanOVInstance) (hw : I.admittedWidth ≤ w) :
    let s0 := Memory.State.init I.encode
    let L_n := Nat.log 2 I.n
    let B := Nat.log 2 (I.d / L_n + 2) + 1
    let k1 := L_n / (1800 * B)
    let s1 := 2 ^ k1
    let N := (I.n + s1 - 1) / s1
    let fastBudget := 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N))
    65536 ≤ I.n → 500000 * (B * B) ≤ L_n → OVWitTopSafe w (I.n, I.d) s0 ∧ ovWitTopWork (I.n, I.d) s0
    ≤ 3 * fastBudget ∧
    Memory.Triple w s0 (ovWitTopProg (I.n, I.d)) (2 * fastBudget) fun wHdr t =>
        ∃ out : List ℕ, outputList t.mem wHdr = out ∧ Fits w (wHdr + out.length) ∧
          (I.hasOrthogonalPair → ∃ i j : Fin I.n, out = [1, i.val, j.val] ∧
            isOrthogonal I.left[i.val] I.right[j.val] = true) ∧
          (¬I.hasOrthogonalPair → out = [0]) := by
  intro s0 L_n B k1 s1 N fastBudget hn64 hgate
  obtain ⟨htop_s, htop_w_fn, htop_tr⟩ := ovTopProg_spec I hw
  have htop_w := htop_w_fn hn64 hgate
  obtain ⟨hv_top, hmc_top, houtHdr_eq, ht1_fr, _, ht1_in, hout_list⟩ :=
    triple_iff_realization.mp htop_tr
  generalize houtHdr_def : (Memory.spec 0).clientResult s0 (ovTopProg (I.n, I.d)) = outHdr
    at houtHdr_eq hout_list
  generalize hs1_def : (Memory.spec 0).clientState s0 (ovTopProg (I.n, I.d)) = st1
    at ht1_fr ht1_in hout_list
  have hfit_env : Fits w (st1.frontier + I.n + I.d + 16) := by
    have hfr_eq : st1.frontier = 3 + 2 * (I.n * I.d) + ovAllocSize I.n I.d := by
      rw [ht1_fr, Nat.mul_assoc]
    rw [hfr_eq]
    exact (allocSize_fits_triple (extra := 2 * (I.n * I.d)) hw (by omega)).2.2
  have hfit_scan : Fits w (outHdr + 1 + I.n) := hfit_env.of_le
    (by rw [ht1_fr, houtHdr_eq]; unfold ovAllocSize; omega)
  obtain ⟨hscan_s, hscan_tr⟩ := scanPos_spec outHdr I st1
    (by rw [ht1_fr, houtHdr_eq]; unfold ovAllocSize; omega) hout_list hfit_scan
  obtain ⟨hv_sc, hmc_sc, _, hs2_eq, hf_or, hf_iff, hf_wit⟩ :=
    framedTriple_iff_realization.mp hscan_tr
  generalize hscan_res : (Memory.spec 0).clientResult st1 (iterate scanPosStep (outHdr +
    1) I.n (0, (0, 0))) = scanRes at hf_or hf_iff hf_wit
  obtain ⟨hNp, hn_cov, hnd_le⟩ := fastGate_nd_le_s1N2 hn64 hgate
  have hfb_ge : 10 ^ 15 * (I.n * (I.d + 1)) + 16 ≤ fastBudget := by
    dsimp only [fastBudget]
    have h1 : 256 ≤ (L_n + 16) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_left 16 L_n) 2
    have h2 : 256 * (10 ^ 15 * (I.n * (I.d + 1))) ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) :=
      calc 256 * (10 ^ 15 * (I.n * (I.d + 1))) = 10 ^ 15 * 256 * (I.n * (I.d + 1)) := by ring
        _ ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hnd_le
    have hpos : 1 ≤ I.n * (I.d + 1) := Nat.mul_pos (by omega) (by omega)
    nlinarith only [h2, hpos]
  have hyes_all : ∀ hf1 : scanRes.2.1 = 1, Fits w (3 + scanRes.2.2 * I.d) ∧ Fits w (3 + I.n * I.d) ∧
    Fits w (st1.frontier + 4) ∧ FindOrthPartnerSafe w ⟨3 + scanRes.2.2 * I.d, 3 + I.n * I.d, I.n,
    I.d⟩ st1 ∧ (Memory.spec 0).clientState st1 (findOrthPartnerProg ⟨3 + scanRes.2.2 * I.d,
    3 + I.n * I.d, I.n, I.d⟩) = st1 ∧ Memory.FramedTriple w st1 (findOrthPartnerProg
    ⟨3 + scanRes.2.2 * I.d, 3 + I.n * I.d, I.n, I.d⟩) (2 * I.n * I.d) ∅ fun pr t =>
    t = st1 ∧ ∃ j : Fin I.n, pr.2 = j.val ∧
    isOrthogonal (I.left[scanRes.2.2]'((hf_wit hf1).choose)) I.right[j.val] = true := fun hf1 => by
    obtain ⟨hi0, jw, hjw⟩ := hf_wit hf1
    exact ovWitTop_yes_branch I st1 ht1_fr ht1_in hfit_env scanRes.2.2 hi0 jw hjw
  refine ⟨?_, ?_, ?_⟩
  · unfold OVWitTopSafe; dsimp only; rw [houtHdr_def, hs1_def, hscan_res]
    exact ⟨hfit_env.of_le (by omega), hfit_scan.of_le (by omega), htop_s, hscan_s, hs2_eq,
      fun hf1 => let ⟨a, b, c, d, e, _⟩ := hyes_all hf1; ⟨a, b, c, d, e⟩,
      fun _ => hfit_env.of_le (by omega)⟩
  · unfold ovWitTopWork; dsimp only
    change ovTopWork (I.n, I.d) s0 ≤ 2 * fastBudget + 4 at htop_w
    have hn_le_nd : I.n ≤ I.n * (I.d + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h4n : 4 * (I.n * (I.d + 1)) ≤ 10 ^ 15 * (I.n * (I.d + 1)) :=
      Nat.mul_le_mul_right _ (by decide)
    linarith only [htop_w, hfb_ge, hn_le_nd, h4n]
  · unfold ovWitTopProg; dsimp only
    have htop_tr' : Memory.Triple w s0 (ovTopProg (I.n, I.d)) (fastBudget + 1)
        fun r t => r = outHdr ∧ t = st1 := by
      refine triple_iff_realization.mpr ⟨hv_top, ?_, houtHdr_def, hs1_def⟩
      rw [ite_eq_left ⟨hn64, hgate⟩] at hmc_top
      exact hmc_top
    have hscan_tr' : Memory.Triple w st1 (iterate scanPosStep (outHdr + 1) I.n (0, (0, 0))) I.n
        fun r t => r = scanRes ∧ t = st1 :=
      triple_iff_realization.mpr ⟨hv_sc, hmc_sc, hscan_res, hs2_eq⟩
    refine (Memory.Triple.bind (c₂ := I.n + (2 * I.n * I.d + 6))
      (htop_tr'.mono le_rfl fun r t ⟨hr, ht⟩ => ?_)).mono
      (by have : I.n + I.n * I.d ≤ 2 * (I.n * (I.d + 1)) := by nlinarith only []
          linarith only [hfb_ge, this]) fun _ _ => id
    rw [hr, ht]
    refine Memory.Triple.bind (c₂ := 2 * I.n * I.d + 6)
      (hscan_tr'.mono le_rfl fun r t ⟨hr', ht'⟩ => ?_)
    rw [hr', ht']
    by_cases hf1 : scanRes.2.1 = 1
    · rw [ite_eq_left hf1]
      obtain ⟨_, _, hfr4, _, _, hfop_tr⟩ := hyes_all hf1
      obtain ⟨hi0, _⟩ := hf_wit hf1
      refine (Memory.Triple.bind (c₂ := 5) (hfop_tr.triple.mono le_rfl
        fun pr t1 ⟨ht1_eq, j, hj_eq, hj_orth⟩ => ?_)).mono (by omega) fun _ _ => id
      rw [ht1_eq]
      exact ovWitTop_write_yes_triple I st1 scanRes.2.2 pr.2 hi0 j hj_eq hj_orth hfit_env hfr4
    · rw [ite_eq_right hf1]
      have hnot : ¬I.hasOrthogonalPair := fun h => hf1 (hf_iff.mpr h)
      exact (ovWitTop_write_no_triple I st1 hnot hfit_env).mono (by omega) fun _ _ => id
private def pmExpandStep (p : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  let tot := Prod.fst (Prod.fst p)
  let base := Prod.snd (Prod.fst p)
  let idx := Prod.snd p
  do
    let bit ← Memory.read (3 + idx)
    let trit ← Memory.read (3 + tot + idx)
    let q0 := if trit = 1 then 1 else 0
    let q1 := if trit = 2 then 1 else 0
    let r1 := if bit = 0 then 1 else 0
    Memory.write (base + 2 * idx) q0
    Memory.write (base + 2 * idx + 1) q1
    Memory.write (base + 2 * tot + 2 * idx) bit
    Memory.write (base + 2 * tot + 2 * idx + 1) r1
    pure (idx + 1)
private abbrev PMExpandSafe (w : ℕ) (p : (ℕ × ℕ) × ℕ) (_ : Memory.State) : Prop := let tot :=
  (Prod.fst (Prod.fst p)); let base := (Prod.snd (Prod.fst p)); let idx := (Prod.snd p); Fits w 3 ∧
  Fits w (3 + tot + idx) ∧ Fits w (base + 2 * tot + 2 * idx + 1) ∧ Fits w (idx + 1)
private theorem pmExpandStep_realizes : Realizes .exact pmExpandStep WordEncoding.encode
  WordEncoding.encode PMExpandSafe (fun _ _ => 6) := by
  unfold pmExpandStep
  realize
  all_goals
    rcases d with ⟨⟨tot, base⟩, idx⟩
    rcases h with ⟨h3, hsrc, hdst, hidx1⟩
    dsimp only at *
    fits
private def pmAllocSize (n d : ℕ) : ℕ := 4 * (n * d) + ovAllocSize n (2 * d)
private def pmTopProg (nd : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := (Prod.fst nd)
  let d := (Prod.snd nd)
  let tot := (n * d)
  let d2 := (2 * d)
  let np2 :=
    (n + 2)
  let sq := (np2 * np2)
  let base ← (Memory.allocDirty (4 * tot + (np2 + 10000000000000 *
    (sq * sq) + 2 * d2 + 128)))
  let _ ← (iterate pmExpandStep (tot, base) tot 0)
  let outHdr :=
    (base + 4 * tot)
  ovCountMemProg ⟨base, base + 2 * tot, outHdr, n, d2, outHdr + 1 + n⟩
  pure
    outHdr
private def PMTopSafe (w : ℕ) (nd : ℕ × ℕ) (s : Memory.State) : Prop :=
  let n := (Prod.fst nd)
  let
  d := (Prod.snd nd)
  let tot := (n * d)
  let sz := (pmAllocSize n d)
  let base := (s.frontier)
  let
  s1 : Memory.State := (⟨s.mem, base + sz⟩)
  let s2 := ((Memory.spec 0).clientState s1 (iterate
  pmExpandStep (tot, base) tot 0))
  let outHdr := (base + 4 * tot)
  Fits w 10000000000000 ∧ Fits w
  (base + sz) ∧ Fits w (outHdr + 1 + n) ∧ iterationSafe pmExpandStep PMExpandSafe w (tot, base) tot
  0 s1 ∧ OVCountMemSafe w ⟨base, base + 2 * tot, outHdr, n, 2 * d, outHdr + 1 + n⟩ s2
private def pmTopWork (nd : ℕ × ℕ) (s : Memory.State) : ℕ :=
  let n := (Prod.fst nd)
  let d :=
  (Prod.snd nd); let tot := (n * d); let base := (s.frontier); let s1 : Memory.State := (⟨s.mem,
  base + pmAllocSize n d⟩)
  let s2 := ((Memory.spec 0).clientState s1 (iterate pmExpandStep (tot,
  base) tot 0))
  let outHdr := (base + 4 * tot)
  7 * tot + ovCountMemWork ⟨base, base + 2 * tot,
  outHdr, n, 2 * d, outHdr + 1 + n⟩ s2 + 8
private theorem pmTopProg_realizes : Realizes .exact pmTopProg WordEncoding.encode
  WordEncoding.encode PMTopSafe pmTopWork := by
  unfold pmTopProg
  realize [pmExpandStep_realizes, ovCountMemProg_realizes]
  all_goals
    rcases d with ⟨n, d0⟩
    rcases h with ⟨h10_13, hsz_fit, hout_fit, hexp, hov⟩
    have hsz : 4 * (n *
     d0) + (n + 2 + 10000000000000 * ((n + 2) * (n + 2) * ((n + 2) * (n + 2))) + 2 * (2 * d0) + 128)
     = pmAllocSize n d0 := rfl
    dsimp only at *
    first
    | exact hov
    | exact hsz_fit.of_le (by unfold pmAllocSize ovAllocSize; omega)
    | exact hsz_fit.of_le (by
        unfold pmAllocSize ovAllocSize; have : (n + 2) * (n + 2) ≤ (n + 2) * (n + 2) * ((n + 2) * (n
         + 2)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
        omega)
    | fits
    | (rw [hsz] at *; first
       | fits
       | exact iterationSafe_imp hexp (fun _ => rfl) (fun _ _ hs => by
           repeat' (first | exact hs | fits | omega | apply And.intro))
       | (simp only [iterationWork_const]; unfold pmTopWork pmAllocSize; dsimp only; omega))
private theorem pmExpand_post_maps (P : BatchPartialMatchInstance) (base : ℕ) (s t : Memory.State)
    (hdb : ∀ (j : Fin P.n) (c : Fin P.d), s.mem (3 + (j.val * P.d + c.val)) = (P.db[j.val] c).toNat)
    (hq : ∀ (i : Fin P.n) (c : Fin P.d),
      s.mem (3 + P.n * P.d + (i.val * P.d + c.val)) = querySymCode (P.queries[i.val] c))
    (hq_all : ∀ idx < P.n * P.d,
      let trit := s.mem (3 + P.n * P.d + idx)
      t.mem (base + 2 * idx) = (if trit = 1 then 1 else 0) ∧
      t.mem (base + 2 * idx + 1) = (if trit = 2 then 1 else 0))
    (hr_all : ∀ idx < P.n * P.d,
      let bit := s.mem (3 + idx)
      t.mem (base + 2 * (P.n * P.d) + 2 * idx) = bit ∧
      t.mem (base + 2 * (P.n * P.d) + 2 * idx + 1) = (if bit = 0 then 1 else 0)) :
    (∀ (i : Fin P.toOV.n) (k : Fin P.toOV.d),
      t.mem (base + (i.val * P.toOV.d + k.val)) = (P.toOV.left[i.val] k).toNat) ∧
    (∀ (j : Fin P.toOV.n) (k : Fin P.toOV.d),
      t.mem (base + 2 * (P.n * P.d) + (j.val * P.toOV.d + k.val)) =
        (P.toOV.right[j.val] k).toNat) := by
  have hgrid : ∀ (i : Fin P.n) (k : Fin (2 * P.d)), i.val * P.d + k.val / 2 < P.n * P.d :=
    fun i k => calc i.val * P.d + k.val / 2 < i.val * P.d + P.d := Nat.add_lt_add_left (by omega) _
      _ = (i.val + 1) * P.d := (Nat.add_one_mul _ _).symm
      _ ≤ P.n * P.d := Nat.mul_le_mul_right _ i.isLt
  have hpair : ∀ {off i d k : ℕ} (hk : k < 2 * d) {f : ℕ → ℕ} {b0 b1 : Bool},
      f (off + 2 * (i * d + k / 2)) = b0.toNat →
      f (off + 2 * (i * d + k / 2) + 1) = b1.toNat →
      f (off + (i * (2 * d) + k)) = (if k % 2 = 0 then b0 else b1).toNat := by
    intro off i d k _ f b0 b1 h0 h1
    have hmul2 : i * (2 * d) = 2 * (i * d) := by ring
    by_cases hmod : k % 2 = 0
    · rw [show off + (i * (2 * d) + k) = off + 2 * (i * d + k / 2) by omega, h0, ite_eq_left hmod]
    · rw [show off + (i * (2 * d) + k) = off + 2 * (i * d + k / 2) + 1 by omega, h1,
        ite_eq_right hmod]
  constructor
  · intro i k
    let c : Fin P.d := ⟨k.val / 2, by have hlt : k.val < 2 * P.d := k.isLt; omega⟩
    obtain ⟨hq0, hq1⟩ := hq_all (i.val * P.d + c.val) (hgrid ⟨i.val, i.isLt⟩ ⟨k.val, k.isLt⟩)
    rw [hq ⟨i.val, i.isLt⟩ c] at hq0 hq1
    have h0 : t.mem (base + 2 * (i.val * P.d + k.val / 2)) =
        (P.queries[i.val] c == some false).toNat := by
      rw [hq0]; cases P.queries[i.val] c with | none => decide | some b => cases b <;> decide
    have h1 : t.mem (base + 2 * (i.val * P.d + k.val / 2) + 1) =
        (P.queries[i.val] c == some true).toNat := by
      rw [hq1]; cases P.queries[i.val] c with | none => decide | some b => cases b <;> decide
    have hleft : P.toOV.left[i.val] k = (if k.val % 2 = 0 then
        P.queries[i.val] c == some false else P.queries[i.val] c == some true) :=
      congrFun (Vector.getElem_ofFn i.isLt) k
    exact (hpair k.isLt h0 h1).trans (congrArg Bool.toNat hleft.symm)
  · intro j k
    have ⟨hr0, hr1⟩ := hr_all (j.val * P.d + k.val / 2) (hgrid ⟨j.val, j.isLt⟩ ⟨k.val, k.isLt⟩)
    let c : Fin P.d := ⟨k.val / 2, by have hlt : k.val < 2 * P.d := k.isLt; omega⟩
    have hdbj := hdb ⟨j.val, j.isLt⟩ c
    have h1 : t.mem (base + 2 * (P.n * P.d) + 2 * (j.val * P.d + k.val / 2) + 1) =
        (!(P.db[j.val] c)).toNat := by
      rw [hr1, hdbj]
      cases P.db[j.val] c <;> decide
    have hright : P.toOV.right[j.val] k =
        (if k.val % 2 = 0 then P.db[j.val] c else !(P.db[j.val] c)) :=
      congrFun (Vector.getElem_ofFn j.isLt) k
    exact (hpair k.isLt (hr0.trans hdbj) h1).trans (congrArg Bool.toNat hright.symm)
private theorem pmExpand_spec {w : ℕ} (P : BatchPartialMatchInstance) (base : ℕ) (s : Memory.State)
  (hbase : 3 + 2 * P.n * P.d ≤ base) (hfr : base + 4 * (P.n * P.d) ≤ s.frontier) (hdb : ∀ (j : Fin
  P.n) (c : Fin P.d), s.mem (3 + (j.val * P.d + c.val)) = (P.db[j.val] c).toNat) (hq : ∀ (i : Fin
  P.n) (c : Fin P.d), s.mem (3 + P.n * P.d + (i.val * P.d + c.val)) = querySymCode (P.queries[i.val]
  c))
    (hfit : Fits w (base + 4 * (P.n * P.d) + 8)) : let tot := P.n * P.d
    iterationSafe pmExpandStep PMExpandSafe w (tot, base) tot 0 s ∧
    Memory.FramedTriple w s (iterate pmExpandStep (tot, base) tot 0) (6 * tot)
      (Set.Ico base (base + 4 * tot)) fun _ t => t.frontier = s.frontier ∧
        (∀ (i : Fin P.toOV.n) (k : Fin P.toOV.d),
          t.mem (base + (i.val * P.toOV.d + k.val)) = (P.toOV.left[i.val] k).toNat) ∧
        (∀ (j : Fin P.toOV.n) (k : Fin P.toOV.d),
          t.mem (base + 2 * tot + (j.val * P.toOV.d + k.val)) = (P.toOV.right[j.val] k).toNat) := by
  intro tot
  rw [Nat.mul_assoc] at hbase
  let S : Set ℕ := Set.Ico base (base + 4 * tot)
  have hloop := Memory.FramedTriple.iterate (body := pmExpandStep) (safe := PMExpandSafe) (w := w)
    (d := (tot, base)) (c := 6) (n := tot) (a₀ := 0) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧ (∀ idx < tot,
        let trit := s.mem (3 + tot + idx)
        t.mem (base + 2 * idx) = (if trit = 1 then 1 else 0) ∧
        t.mem (base + 2 * idx + 1) = (if trit = 2 then 1 else 0)) ∧
      (∀ idx < tot,
        let bit := s.mem (3 + idx)
        t.mem (base + 2 * tot + 2 * idx) = bit ∧
        t.mem (base + 2 * tot + 2 * idx + 1) = (if bit = 0 then 1 else 0)))
    (fun cnt cur t => t.frontier = s.frontier ∧ cur = cnt ∧ (∀ idx < cnt, idx < tot →
        let trit := s.mem (3 + tot + idx)
        t.mem (base + 2 * idx) = (if trit = 1 then 1 else 0) ∧
        t.mem (base + 2 * idx + 1) = (if trit = 2 then 1 else 0)) ∧
      (∀ idx < cnt, idx < tot →
        let bit := s.mem (3 + idx)
        t.mem (base + 2 * tot + 2 * idx) = bit ∧
        t.mem (base + 2 * tot + 2 * idx + 1) = (if bit = 0 then 1 else 0)))
    ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun cnt hcnt cur t ⟨htfr, hcur, hq_done, hr_done⟩ ⟨_, hframe⟩ => by
      subst cur
      have hsrc1 : t.mem (3 + cnt) = s.mem (3 + cnt) := hframe _
       (by dsimp only [tot] at hcnt; omega)
       (by dsimp only [S, tot] at *; simp only [Set.mem_Ico]; omega)
      have hsrc2 : t.mem (3 + tot +
       cnt) = s.mem (3 + tot + cnt) := hframe _ (by dsimp only [tot] at *; omega)
       (by dsimp only [S, tot] at *; simp only [Set.mem_Ico]; omega)
      have hbit_le1 : s.mem (3 + cnt) ≤ 1 := by
        have hd_pos : 0 < P.d := (by
         by_contra h0; have hd0 : P.d = 0 := (by omega); dsimp only [tot] at hcnt; rw [hd0,
          Nat.mul_zero] at hcnt; omega)
        have hj : cnt / P.d < P.n := Nat.div_lt_of_lt_mul
         (by rwa [Nat.mul_comm])
        have hc : cnt % P.d < P.d := Nat.mod_lt _ hd_pos
        have hdm : (cnt
         / P.d) * P.d + cnt % P.d = cnt := (by rw [Nat.mul_comm]; exact Nat.div_add_mod cnt P.d)
        rw
         [← hdm, hdb ⟨cnt / P.d, hj⟩ ⟨cnt % P.d, hc⟩]
        cases P.db[cnt / P.d] ⟨cnt % P.d, hc⟩ <;> decide
      refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [tot] at *; omega), hfit.of_le
       (by dsimp only; omega), hfit.of_le (by dsimp only; omega)⟩, ?_⟩
      unfold pmExpandStep
      dsimp
       only
      refine Memory.FramedTriple.read_bind (by rw [htfr]; dsimp only [tot] at *; omega) ?_
      refine Memory.FramedTriple.read_bind (by rw [htfr]; dsimp only [tot] at *; omega) ?_
      rw
       [hsrc1, hsrc2]
      refine Memory.FramedTriple.write_bind_of_mem (by rw [htfr]; omega)
       (by split_ifs <;> exact hfit.of_le (by omega)) (show base + 2 * cnt ∈ S from ⟨(by omega),
       (by omega)⟩) ?_
      refine Memory.FramedTriple.write_bind_of_mem
       (by dsimp only; rw [htfr]; omega) (by split_ifs <;> exact hfit.of_le (by omega)) (show base +
       2 * cnt + 1 ∈ S from ⟨(by omega), (by omega)⟩) ?_
      refine
       Memory.FramedTriple.write_bind_of_mem (by dsimp only; rw [htfr]; omega) (hfit.of_le
       (by omega)) (show base + 2 * tot + 2 * cnt ∈ S from ⟨(by omega), (by omega)⟩) ?_
      refine
       Memory.FramedTriple.write_bind_of_mem (by dsimp only; rw [htfr]; omega)
       (by split_ifs <;> exact hfit.of_le (by omega)) (show base + 2 * tot + 2 * cnt + 1 ∈ S from
       ⟨(by omega), (by omega)⟩) ?_
      refine Memory.FramedTriple.pure (c := 0) ⟨htfr, rfl, fun idx
       hlt htot => ?_, fun idx hlt htot => ?_⟩
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hprev | rfl
        · obtain ⟨h0, h1⟩ := hq_done idx hprev htot
          refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact h0
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact h1
        · refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_of_ne (by omega), Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_self]
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hprev | rfl
        · obtain ⟨h0, h1⟩ := hr_done idx hprev htot
          refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact h0
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact h1
        · exact ⟨(by rw [Function.update_of_ne (by omega), Function.update_self]),
           (by rw [Function.update_self])⟩)
    (fun _ t ⟨htfr, _, hq_done, hr_done⟩ _ =>
      ⟨htfr, fun idx h => hq_done idx h h, fun idx h => hr_done idx h h⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨hsafe, htr.mono le_rfl fun _ t ⟨htfr, hq_all, hr_all⟩ =>
    ⟨htfr, pmExpand_post_maps P base s t hdb hq hq_all hr_all⟩⟩
private theorem pmTop_tot_le_fastBudget {n d : ℕ} (hn64 : 65536 ≤ n)
    (hgate : 500000 * ((Nat.log 2 (2 * d / Nat.log 2 n + 2) + 1) *
      (Nat.log 2 (2 * d / Nat.log 2 n + 2) + 1)) ≤ Nat.log 2 n) :
    let L_n := Nat.log 2 n
    let B := Nat.log 2 (2 * d / L_n + 2) + 1
    let k1 := L_n / (1800 * B)
    let s1 := 2 ^ k1
    let N := (n + s1 - 1) / s1
    7 * (n * d) + 8 ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) := by
  intro L_n B k1 s1 N
  obtain ⟨hNp, _, hnd_le⟩ := fastGate_nd_le_s1N2 (d := 2 * d) hn64 hgate
  have htot_le : n * d ≤ s1 * (N * N) :=
    (Nat.mul_le_mul_left n (by omega : d ≤ 2 * d + 1)).trans hnd_le
  have h1 : 256 ≤ (L_n + 16) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_left 16 L_n) 2
  have h2 : 256 * (10 ^ 15 * (n * d)) ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) := calc
    256 * (10 ^ 15 * (n * d)) = 10 ^ 15 * 256 * (n * d) := by ring
    _ ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) htot_le
  have hsN_pos : 1 ≤ s1 * (N * N) := Nat.mul_pos (Nat.two_pow_pos k1) (Nat.mul_pos hNp hNp)
  have hfb_pos : 10 ^ 15 ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) := calc
    10 ^ 15 = 10 ^ 15 * 1 * 1 := by ring
    _ ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow 2 _ (by omega))) hsN_pos
  linarith only [h2, hfb_pos]

private theorem pmTopProg_spec {w : ℕ} (P : BatchPartialMatchInstance) (hw : P.admittedWidth ≤ w) :
    let I := P.toOV
    let s0 := Memory.State.init P.encode
    let L_n := Nat.log 2 I.n
    let B := Nat.log 2 (I.d / L_n + 2) + 1
    let k1 := L_n / (1800 * B)
    let s1 := 2 ^ k1
    let N := (I.n + s1 - 1) / s1
    let fastBudget := 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N))
    let memBudget := if 65536 ≤ I.n ∧ 500000 * (B * B) ≤ L_n then 2 * fastBudget else 6 * (P.n *
     P.d) + (2 * I.n * I.n * I.d + I.n + 2)
    PMTopSafe w (P.n, P.d) s0 ∧
    (65536 ≤ I.n → 500000 * (B * B) ≤ L_n → pmTopWork (P.n, P.d) s0 ≤ 3 * fastBudget) ∧
    Memory.Triple w s0 (pmTopProg (P.n, P.d)) memBudget
      fun outHdr t => Fits w (outHdr + P.perQueryCounts.length) ∧
        outputList t.mem outHdr = P.perQueryCounts := by
  intro I s0 L_n B k1 s1 N fastBudget memBudget
  have hs0_fr : s0.frontier = 3 + 2 * P.n * P.d := by
    change P.encode.length + 1 = _; rw [P.length_encode]; omega
  let tot := P.n * P.d
  let base := s0.frontier
  let sAlloc : Memory.State := ⟨s0.mem, base + pmAllocSize P.n P.d⟩
  have hfit_pair : Fits w ((I.n + I.d + 2) ^ 180 + 2 * sAlloc.frontier) ∧
      Fits w 10000000000000 ∧ Fits w (sAlloc.frontier + P.n + 16) := by
    have hfr_eq : sAlloc.frontier = 3 + 6 * (P.n * P.d) + ovAllocSize P.n (2 * P.d) := by
      dsimp only [sAlloc, base]; rw [hs0_fr, Nat.mul_assoc]; unfold pmAllocSize; omega
    have hle : 6 * (P.n * P.d) ≤ 6 * (P.n * (2 * P.d)) :=
      Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left P.n (by omega))
    obtain ⟨h1, h2, h3⟩ := allocSize_fits_triple (n := P.n) (d := 2 * P.d)
      (extra := 6 * (P.n * P.d)) hw hle
    rw [hfr_eq]
    exact ⟨h1, h2, h3.of_le (by omega)⟩
  obtain ⟨hfit_ov, h10_13_fit, hfit_sAlloc⟩ := hfit_pair
  obtain ⟨_, _, hdb0, hq0⟩ := pm_encode_mem P
  obtain ⟨hexp_s, hexp_tr⟩ := pmExpand_spec P base sAlloc (by dsimp only [base]; rw [hs0_fr])
    (by dsimp only [sAlloc, pmAllocSize, ovAllocSize]; omega) hdb0 hq0 (hfit_sAlloc.of_le
    (by dsimp only [sAlloc, pmAllocSize, ovAllocSize]; omega))
  obtain ⟨hv_exp, hmc_exp, _, hs2_fr, hs2_L, hs2_R⟩ := framedTriple_iff_realization.mp hexp_tr
  generalize hs2_def : (Memory.spec 0).clientState sAlloc (iterate pmExpandStep (tot, base) tot 0) =
    st2 at hs2_fr hs2_L hs2_R
  let outHdr := base + 4 * tot
  have hfr_ov : (outHdr + 1 + I.n) + 10 ^ 13 * (I.n + 2) ^ 4 + 2 * I.d + 128 ≤ st2.frontier := by
    rw [hs2_fr]
    change (base + 4 * tot + 1 + P.n) + 10 ^ 13 * (P.n + 2) ^ 4 + 2 * (2 * P.d) + 128 ≤
      base + (4 * tot + ovAllocSize P.n (2 * P.d))
    unfold ovAllocSize
    have hpow4 : (P.n + 2) ^ 4 = (P.n + 2) * (P.n + 2) * ((P.n + 2) * (P.n + 2)) := by ring
    rw [hpow4]; norm_num; omega
  obtain ⟨hov_s, hov_w, hov_tr⟩ := ovCountMemProg_spec
    ⟨base, base + 2 * tot, outHdr, P.n, 2 * P.d, outHdr + 1 + P.n⟩ I st2 rfl rfl
    (by dsimp only [outHdr, tot, I, BatchPartialMatchInstance.toOV]
        have : P.n * (2 * P.d) = 2 * (P.n * P.d) := by ring
        omega)
    (by dsimp only [outHdr, tot, I, BatchPartialMatchInstance.toOV]
        have : P.n * (2 * P.d) = 2 * (P.n * P.d) := by ring
        omega)
    (by dsimp only [I, BatchPartialMatchInstance.toOV]; omega) hfr_ov hs2_L hs2_R
    (by rw [hs2_fr]; exact hfit_ov)
  clear hfit_ov
  refine ⟨?_, fun hn64 hgate => ?_, ?_⟩
  · unfold PMTopSafe; dsimp only; rw [hs2_def]
    exact ⟨h10_13_fit, hfit_sAlloc.of_le (by dsimp only [sAlloc]; omega),
      hfit_sAlloc.of_le (by dsimp only [sAlloc, pmAllocSize, ovAllocSize]; omega), hexp_s, hov_s⟩
  · unfold pmTopWork; dsimp only; rw [hs2_def]
    have hw_ov := hov_w hn64 hgate
    change ovCountMemWork _ _ ≤ 2 * fastBudget at hw_ov
    have hfb_tot : 7 * tot + 8 ≤ fastBudget := pmTop_tot_le_fastBudget hn64 hgate
    dsimp only [outHdr, base, tot] at hw_ov hfb_tot
    linarith only [hw_ov, hfb_tot]
  · unfold pmTopProg; dsimp only
    have hsz_eq : 4 * (P.n * P.d) + (P.n + 2 + 10000000000000 * ((P.n
      + 2) * (P.n + 2) * ((P.n + 2) * (P.n + 2))) + 2 * (2 * P.d) + 128) =
        pmAllocSize P.n P.d := rfl
    rw [hsz_eq]
    have hexp_tr' : Memory.Triple w sAlloc (iterate pmExpandStep (tot, base) tot 0) (6 * tot)
        fun _ t => t = st2 := triple_iff_realization.mpr ⟨hv_exp, hmc_exp, hs2_def⟩
    let ovB := if 65536 ≤ I.n ∧ 500000 * (B * B) ≤ L_n then fastBudget else
      2 * I.n * I.n * I.d + I.n + 1
    refine (Memory.Triple.allocDirty_bind (c := 6 * tot + (ovB + 0))
      (hfit_sAlloc.of_le (by dsimp only [sAlloc]; omega)) ?_).mono ?_ fun _ _ => id
    · refine Memory.Triple.bind (c₂ := ovB + 0) (hexp_tr'.mono le_rfl fun _ t ht_eq => ?_)
      rw [ht_eq]
      refine Memory.Triple.bind (c₂ := 0) (Memory.Triple.mono hov_tr le_rfl
        fun _ t' ⟨_, _, hout⟩ => ?_)
      refine Memory.Triple.pure ⟨?_, ?_⟩
      · have hlen : P.perQueryCounts.length = P.n := by
          simp [BatchPartialMatchInstance.perQueryCounts]
        rw [hlen]
        exact hfit_sAlloc.of_le (by dsimp only [sAlloc, outHdr, pmAllocSize, ovAllocSize]; omega)
      · rw [hout, P.toOV_perQueryCounts]
    · dsimp only [memBudget, ovB]
      split_ifs with hg
      · have hfb_tot : 7 * tot + 8 ≤ fastBudget := pmTop_tot_le_fastBudget hg.1 hg.2
        omega
      · omega
private theorem realizes_to_standard_list {p : ℕ × ℕ → Memory.Prog ℕ} {safe : ℕ → ℕ × ℕ →
  Memory.State → Prop} {work : ℕ × ℕ → Memory.State → ℕ} (hp : Realizes .exact p WordEncoding.encode
  WordEncoding.encode safe work) : ∃ r C : ℕ, ∃ prog : Cslib.WordRAM.Program .standard r,
  ¬prog.ReadsWidth ∧ prog.IsRandFree ∧ ∀ (w : ℕ) (nd : ℕ × ℕ) (words : List ℕ) (l : List ℕ) (memC :
  ℕ), words.getD 0 0 = nd.1 → words.getD 1 0 = nd.2 → 2 ≤ words.length → Fits w (words.length + 1) →
  InputFits w words → safe w nd (Memory.State.init words) → Memory.Triple w (Memory.State.init
  words) (p nd) memC (fun outHdr t => Fits w (outHdr + l.length) ∧ outputList t.mem outHdr = l) → ∃
  steps, Cslib.WordRAM.ExecutesList w prog (Cslib.WordRAM.State.init words) l steps ∧ steps ≤ C *
  (memC + work nd (Memory.State.init words) + 1) + 1 := by
  obtain ⟨r, C, pc, prog0, hnw, frontier, _, he⟩ :=
   hp.exists_standard_basis_init_program_state_from_words 0
  refine ⟨r, C, stripRand prog0,
   not_readsWidth_stripRand hnw, isRandFree_stripRand prog0, ?_⟩
  intro w nd words l memC h0 h1 hlen
   hw_len hin hsafe htr
  obtain ⟨hv, hmc, hfit_out, hout⟩ := triple_iff_realization.mp htr
  have
   hlayout : ∀ j : Fin 2, words.getD j.val 0 = WordEncoding.encode nd j :=
   (by intro j; fin_cases j <;> [exact h0; exact h1])
  obtain ⟨y, m, hrun, hstep, hmem, _, hbound⟩ := he w nd words hlayout hlen hw_len hin hsafe hv
  have hymem : y.mem = ((Memory.spec 0).clientState (Memory.State.init words) (p nd)).mem := (by
   have hm := congrArg Memory.State.mem hmem; simpa [memoryState, clientState_width w] using hm)
  have hyres : WordEncoding.encode ((Memory.spec w).clientResult (Memory.State.init words) (p nd)) 0
   = (Memory.spec 0).clientResult (Memory.State.init words) (p nd) :=
   (by rw [clientResult_width w]; rfl)
  rw [hyres] at hstep
  refine ⟨m + 1, ⟨⟨pc, y⟩, m, _,
   runs_stripRand hrun, step_stripRand_of_halt hstep, ?_, hfit_out, rfl⟩, ?_⟩
  · change outputList y.mem _ = l
    rw [hymem]
    exact hout
  · have := Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.add_le_add_right hmc (work nd
     (Memory.State.init words))) 1)
    omega
private theorem realizes_to_standard_scalar {p : ℕ × ℕ → Memory.Prog ℕ} {safe : ℕ → ℕ × ℕ →
  Memory.State → Prop} {work : ℕ × ℕ → Memory.State → ℕ} (hp : Realizes .exact p WordEncoding.encode
  WordEncoding.encode safe work) : ∃ r C : ℕ, ∃ prog : Cslib.WordRAM.Program .standard r,
  ¬prog.ReadsWidth ∧ prog.IsRandFree ∧ ∀ (w : ℕ) (nd : ℕ × ℕ) (words : List ℕ) (ans memC : ℕ),
  words.getD 0 0 = nd.1 → words.getD 1 0 = nd.2 → 2 ≤ words.length → Fits w (words.length + 1) →
  InputFits w words → safe w nd (Memory.State.init words) → Memory.Triple w (Memory.State.init
  words) (p nd) memC (fun res _ => res = ans) → ∃ steps, Cslib.WordRAM.Executes w prog
  (Cslib.WordRAM.State.init words) ans steps ∧ steps ≤ C * (memC + work nd (Memory.State.init words)
  + 1) + 1 := by
  obtain ⟨r, C, pc, prog0, hnw, _, _, he⟩ := hp.exists_standard_basis_init_program_state_from_words
   0
  refine ⟨r, C, stripRand prog0, not_readsWidth_stripRand hnw, isRandFree_stripRand prog0, ?_⟩
  intro w nd words ans memC h0 h1 hlen hw_len hin hsafe htr
  obtain ⟨hv, hmc, hres⟩ := triple_iff_realization.mp htr
  have hlayout : ∀ j : Fin 2, words.getD
   j.val 0 = WordEncoding.encode nd j := (by intro j; fin_cases j <;> [exact h0; exact h1])
  obtain ⟨y, m, hrun, hstep, _, _, hbound⟩ := he w nd words hlayout hlen hw_len hin hsafe hv
  have
   hyres : WordEncoding.encode ((Memory.spec w).clientResult (Memory.State.init words) (p nd)) 0 =
   ans := (by rw [clientResult_width w]; exact hres)
  rw [hyres] at hstep
  refine ⟨m + 1, ⟨⟨pc, y⟩,
   m, runs_stripRand hrun, step_stripRand_of_halt hstep, rfl⟩, ?_⟩
  have := Nat.mul_le_mul_left C
   (Nat.add_le_add_right (Nat.add_le_add_right hmc (work nd (Memory.State.init words))) 1)
  omega
private theorem sq_le_two_pow_of_le_16_sq {M Δ : ℕ} (hΔ : 32 ≤ Δ) (hM : M ≤ 16 * Δ ^ 2) : M ^ 2 ≤ 2
  ^ Δ := by
  let q := Δ / 2
  have hq : 15 ≤ q := (by dsimp only [q]; omega)
  have hlin : 4 * Δ ≤ 10 * q + 11 :=
   (by dsimp only [q]; omega)
  have h1 : M ≤ 2 ^ q := (calc
    M ≤ 16 * Δ ^ 2 := hM
    _ = (4 * Δ) ^ 2 := (by ring)
    _ ≤ (10 * q + 11) ^ 2 := Nat.pow_le_pow_left hlin 2
    _ ≤ 2 ^ q := (sq_linear_lt_two_pow (q := q) hq).le)
  calc M ^ 2 ≤ (2 ^ q) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (q * 2) := (pow_mul 2 q 2).symm
    _ ≤ 2 ^ Δ := Nat.pow_le_pow_right (by decide) (by dsimp only [q]; omega)
private theorem steps_real_le_div_two_rpow {n k1 K Δ steps M_c : ℕ} {E : ℝ} (hn : 65536 ≤ n) (hk1 :
  k1 ≤ Nat.log 2 n) (hΔ : 32 ≤ Δ) (hKΔ : K + Δ ≤ k1) (hLn_sq : Nat.log 2 n + 16 ≤ 16 * Δ ^ 2)
  (hsteps : steps ≤ M_c * (10 ^ 15 * (Nat.log 2 n + 16) ^ 2 * (2 ^ k1 * (((n + 2 ^ k1 - 1) / 2 ^ k1)
  * ((n + 2 ^ k1 - 1) / 2 ^ k1)))) + M_c) (hE : E ≤ (K : ℝ)) : (steps : ℝ) ≤ (8 * 10 ^ 15 * (M_c + 1
  : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ E) := by
  set s1 := 2 ^ k1
  set N := (n + s1 - 1) / s1
  set fb := 10 ^ 15 * (Nat.log 2 n + 16) ^ 2 * (s1 * (N * N))
  have hs1_pos : 0 < s1 :=
   Nat.two_pow_pos k1
  have hs1_le_n : s1 ≤ n := (Nat.pow_le_pow_right (by decide) hk1).trans
   (Nat.pow_log_le_self 2 (by omega))
  have hs1N_le : s1 * N ≤ 2 * n :=
   (by have h1 : s1 * N ≤ n + s1 - 1 := Nat.mul_div_le _ _; omega)
  have hs1_N2 : s1 * (s1 * (N *
   N)) ≤ 4 * (n * n) := (calc
    s1 * (s1 * (N * N)) = (s1 * N) * (s1 * N) := (by ring)
    _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hs1N_le hs1N_le
    _ = 4 * (n * n) := (by ring))
  have hNp : 1 ≤ N := (Nat.le_div_iff_mul_le hs1_pos).mpr
   (by omega)
  have hfb_pos : 1 ≤ fb := Nat.mul_pos (Nat.mul_pos (by decide) (by positivity))
   (Nat.mul_pos hs1_pos (Nat.mul_pos hNp hNp))
  have hsteps_fb : steps ≤ 2 * (M_c + 1) * fb := (by
   have : M_c * fb + M_c ≤ (M_c + 1) * fb + (M_c + 1) * fb := (by
     have h1 : M_c ≤ (M_c + 1) * fb := (Nat.le_succ M_c).trans (Nat.le_mul_of_pos_right _ hfb_pos)
     have h2 : M_c * fb ≤ (M_c + 1) * fb := Nat.mul_le_mul_right fb (Nat.le_succ M_c); omega)
   linarith only [hsteps, this])
  have hsq_Δ : (Nat.log 2 n + 16) ^ 2 ≤ 2 ^ Δ :=
   sq_le_two_pow_of_le_16_sq hΔ hLn_sq
  have h2K_fb : 2 ^ K * fb ≤ 4 * 10 ^ 15 * (n * n) := by
    dsimp only [fb]
    have h1 : 2 ^ K * (Nat.log 2 n + 16) ^ 2 ≤ s1 := (calc
      2 ^ K * (Nat.log 2 n + 16) ^ 2 ≤ 2 ^ K * 2 ^ Δ := Nat.mul_le_mul_left _ hsq_Δ
      _ = 2 ^ (K + Δ) := (pow_add 2 K Δ).symm
      _ ≤ s1 := Nat.pow_le_pow_right (by decide) hKΔ)
    calc 2 ^ K * (10 ^ 15 * (Nat.log 2 n + 16) ^ 2 * (s1 * (N * N)))
        = 10 ^ 15 * ((2 ^ K * (Nat.log 2 n + 16) ^ 2) * (s1 * (N * N))) := (by ring)
      _ ≤ 10 ^ 15 * (s1 * (s1 * (N * N))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      _ ≤ 10 ^ 15 * (4 * (n * n)) := Nat.mul_le_mul_left _ hs1_N2
      _ = 4 * 10 ^ 15 * (n * n) := by ring
  have hnat_tot : 2 ^ K * steps ≤ 8 * 10 ^ 15 * (M_c + 1) * (n * n) := (calc
    2 ^ K * steps ≤ 2 ^ K * (2 * (M_c + 1) * fb) := Nat.mul_le_mul_left _ hsteps_fb
    _ = 2 * (M_c + 1) * (2 ^ K * fb) := (by ring)
    _ ≤ 2 * (M_c + 1) * (4 * 10 ^ 15 * (n * n)) := Nat.mul_le_mul_left _ h2K_fb
    _ = 8 * 10 ^ 15 * (M_c + 1) * (n * n) := (by ring))
  have hreal_cast : ((2 : ℝ) ^ K) * (steps : ℝ) ≤
      (8 * 10 ^ 15 * (M_c + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
    have hr := (Nat.cast_le (α := ℝ)).mpr hnat_tot
    push_cast at hr ⊢
    have hsq : (n : ℝ) * (n : ℝ)
     = (n : ℝ) ^ 2 := (sq _).symm
    rw [hsq] at hr
    linarith only [hr]
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := (by positivity)
  have h2E_pos : (0 : ℝ) < (2 : ℝ) ^ E :=
   Real.rpow_pos_of_pos (by norm_num) E
  have h2E_le : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ K :=
   (by rw [← Real.rpow_natCast 2 K]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hE)
  have
   hstep1 : (steps : ℝ) ≤ (8 * 10 ^ 15 * (M_c + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ K) :=
   (by rw [← mul_div_assoc, le_div_iff₀' h2K_pos]; exact hreal_cast)
  refine hstep1.trans
   (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact div_le_div_of_nonneg_left (by positivity)
   h2E_pos h2E_le
private theorem subquad_of_B_bound {n B D_bd : ℕ} (hB_pos : 1 ≤ B) (hD_pos : 1 ≤ D_bd)
    (hB : B ≤ D_bd) (hLn_big : 400000000 * (D_bd * D_bd) ≤ Nat.log 2 n) : let L_n := Nat.log 2 n
    let K := L_n / (2000 * D_bd) + 1
    let Δ := L_n / (20000 * D_bd)
    65536 ≤ n ∧ 500000 * (B * B) ≤ L_n ∧ L_n / (1800 * B) ≤ L_n ∧ 32 ≤ Δ ∧ K + Δ ≤ L_n / (1800 * B)
    ∧ L_n + 16 ≤ 16 * Δ ^ 2 ∧
    (L_n : ℝ) / (2000 * (D_bd : ℝ)) ≤ (K : ℝ) := by
  intro L_n K Δ
  have hDD_pos : 1 ≤ D_bd * D_bd := Nat.mul_pos hD_pos hD_pos
  have hLn_ge :
   400000000 ≤ L_n := (by nlinarith only [hLn_big, hDD_pos])
  have hn64 : 65536 ≤ n := (by
   by_contra hlt; have : Nat.log 2 n ≤ Nat.log 2 65536 := Nat.log_mono_right (by omega); have h16 :
    Nat.log 2 65536 = 16 := (by decide); change L_n ≤ _ at this; omega)
  have hBB : B * B ≤ D_bd *
   D_bd := Nat.mul_le_mul hB hB
  have hgate : 500000 * (B * B) ≤ L_n :=
   (by nlinarith only [hLn_big, hBB])
  have hk1_ge : L_n / (1800 * D_bd) ≤ L_n / (1800 * B) :=
   Nat.div_le_div_left (Nat.mul_le_mul_left 1800 hB) (by omega)
  have hΔ_ge : 20000 * D_bd ≤ Δ :=
   (by dsimp only [Δ]; refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_; nlinarith only [hLn_big])
  have hΔ32 : 32 ≤ Δ := (by omega)
  have hKΔ : K + Δ ≤ L_n / (1800 * B) := by
    suffices h1 : K + Δ ≤ L_n / (1800 * D_bd) from h1.trans hk1_ge
    set q := L_n / (1800 * D_bd)
    have hq_rem : L_n < 1800 * D_bd * (q + 1) := (by
     have hdm := Nat.div_add_mod L_n (1800 * D_bd); have hrm := Nat.mod_lt L_n
      (by omega : 0 < 1800 * D_bd); change 1800 * D_bd * q + L_n % (1800 * D_bd) = L_n at hdm;
      nlinarith only [hdm, hrm])
    have hq_ge : 200000 * D_bd ≤ q := (by
     dsimp only [q]; refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_; nlinarith only [hLn_big])
    have hK_mul : 2000 * D_bd * (K - 1) ≤ L_n := (by
     have : K - 1 = L_n / (2000 * D_bd) := Nat.add_sub_cancel _ 1; rw [this]; exact Nat.mul_div_le
      L_n (2000 * D_bd))
    have hΔ_mul : 20000 * D_bd * Δ ≤ L_n := Nat.mul_div_le L_n (20000 * D_bd)
    have hsum_mul : 20000 * D_bd * (K + Δ) ≤ 11 * L_n + 20000 * D_bd := by
      have hK1 : 1 ≤ K := Nat.le_add_left 1 _
      have h10 : 20000 * D_bd * K = 10 * (2000 * D_bd * (K - 1)) + 20000 * D_bd := by
        have hk_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK1).symm
        conv_lhs => rw [hk_eq]
        ring
      linarith only [h10, hK_mul, hΔ_mul]
    have hq_big : 11 * L_n + 20000 * D_bd < 20000 * D_bd * (q + 1) :=
     (by nlinarith only [hq_rem, hq_ge, hD_pos])
    by_contra hgt
    have : 20000 * D_bd * (q + 1) ≤
     20000 * D_bd * (K + Δ) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hLn_sq : L_n + 16 ≤ 16 * Δ ^ 2 := (by
   have hrem : L_n < 20000 * D_bd * (Δ + 1) := (by
     have hdm := Nat.div_add_mod L_n (20000 * D_bd); have hrm := Nat.mod_lt L_n
      (by omega : 0 < 20000 * D_bd); change 20000 * D_bd * Δ + L_n % (20000 * D_bd) = L_n at hdm;
      nlinarith only [hdm, hrm]); have hmul : 20000 * D_bd * (Δ + 1) ≤ Δ * (Δ + 1) :=
    Nat.mul_le_mul_right _ hΔ_ge; nlinarith only [hrem, hmul, hΔ32])
  have hreal : (L_n : ℝ) / (2000
   * (D_bd : ℝ)) ≤ (K : ℝ) := (by
   have hlt_nat : L_n ≤ 2000 * D_bd * K := (by
     dsimp only [K]; have hdm := Nat.div_add_mod L_n (2000 * D_bd); have hrm := Nat.mod_lt L_n
      (by omega : 0 < 2000 * D_bd); nlinarith only [hdm, hrm]); have hpos : (0 : ℝ) < 2000 * (D_bd
    : ℝ) := (by positivity); rw [div_le_iff₀ hpos]; have hr := (Nat.cast_le (α := ℝ)).mpr hlt_nat;
    push_cast at hr; linarith only [hr])
  exact ⟨hn64, hgate, Nat.div_le_self _ _, hΔ32, hKΔ,
   hLn_sq, hreal⟩
private theorem cLogN_steps_bound {n d c steps M_c : ℕ} (hLn_big : 400000000 *
  ((Nat.log 2 (c + 2) + 1) * (Nat.log 2 (c + 2) + 1)) ≤ Nat.log 2 n)
    (hd : d ≤ c * Nat.log 2 n) (hsteps : let L_n := Nat.log 2 n
      let B := Nat.log 2 (d / L_n + 2) + 1; let k1 := L_n / (1800 * B)
      steps ≤ M_c * (10 ^ 15 * (L_n + 16) ^ 2 *
        (2 ^ k1 * (((n + 2 ^ k1 - 1) / 2 ^ k1) * ((n + 2 ^ k1 - 1) / 2 ^ k1)))) + M_c) :
    (steps : ℝ) ≤ (16 * 10 ^ 15 * (M_c + 1 : ℕ) : ℝ) *
      (n : ℝ) ^ (2 - 1 / (2000 * (Nat.log 2 (c + 2) + 1) : ℝ)) := by
  set L_n := Nat.log 2 n
  set B_c := Nat.log 2 (c + 2) + 1
  set B := Nat.log 2 (d / L_n + 2) + 1
  have hBc_pos : 1 ≤ B_c := (by dsimp only [B_c]; omega)
  have hLn_pos : 1 ≤ L_n :=
   (by have : 1 ≤ B_c * B_c := Nat.mul_pos hBc_pos hBc_pos; nlinarith only [hLn_big, this])
  have
   hd_div : d / L_n ≤ c := div_le_of_le_mul hd
  have hB_le : B ≤ B_c := Nat.succ_le_succ
   (Nat.log_mono_right (by omega))
  obtain ⟨hn64, _, hk1_Ln, hΔ, hKΔ, hLn_sq, hE⟩ := subquad_of_B_bound (by dsimp only [B]; omega)
   hBc_pos hB_le hLn_big
  set E := (L_n : ℝ) / (2000 * (B_c : ℝ))
  have hdiv2 :=
   steps_real_le_div_two_rpow hn64 hk1_Ln hΔ hKΔ hLn_sq hsteps hE
  set α := (1 : ℝ) / (2000 * (Nat.log 2 (c + 2) + 1 : ℝ))
  have hBc_cast : (B_c : ℝ) = (Nat.log 2 (c
   + 2) + 1 : ℝ) := (by dsimp only [B_c]; push_cast; ring)
  have hα_nonneg : 0 ≤ α :=
   (by dsimp only [α]; positivity)
  have hα_le1 : α ≤ 1 := (by
   dsimp only [α]; rw [div_le_iff₀ (by positivity)]; linarith only [Nat.cast_nonneg (α := ℝ)
    (Nat.log 2 (c + 2))])
  have hn_lt : (n : ℝ) ≤ (2 : ℝ) ^ (L_n + 1 : ℕ) :=
   (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) n).le)
  have hn_pos : (0 : ℝ) < (n : ℝ)
   := (by positivity)
  have hn_rpow_α : (n : ℝ) ^ α ≤ 2 * (2 : ℝ) ^ E := by
    have h1 : (n : ℝ) ^ α ≤ ((2 : ℝ) ^ (L_n + 1 : ℕ)) ^ α := Real.rpow_le_rpow (by positivity) hn_lt
     hα_nonneg
    rw [← Real.rpow_natCast 2 (L_n + 1), ← Real.rpow_mul (by norm_num)] at h1
    have hexp
     : ((L_n + 1 : ℕ) : ℝ) * α = E + α := (by dsimp only [E, α]; rw [hBc_cast]; push_cast; ring)
    rw
     [hexp, Real.rpow_add (by norm_num)] at h1
    have h2α : (2 : ℝ) ^ α ≤ 2 := (calc
      (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le1
      _ = 2 := Real.rpow_one 2)
    have h2E_pos : (0 : ℝ) ≤ (2 : ℝ) ^ E := (Real.rpow_pos_of_pos
     (by norm_num) E).le
    calc (n : ℝ) ^ α ≤ (2 : ℝ) ^ E * (2 : ℝ) ^ α := h1
      _ ≤ (2 : ℝ) ^ E * 2 := mul_le_mul_of_nonneg_left h2α h2E_pos
      _ = 2 * (2 : ℝ) ^ E := mul_comm _ _
  have hrpow_sub : (n : ℝ) ^ (2 - α) = (n : ℝ) ^ 2 / (n : ℝ) ^ α :=
   (by rw [Real.rpow_sub hn_pos 2 α, Real.rpow_two])
  have hnα_pos : (0 : ℝ) < (n : ℝ) ^ α :=
   Real.rpow_pos_of_pos hn_pos α
  have hdiv_cmp : (n : ℝ) ^ 2 / (2 : ℝ) ^ E ≤ 2 * (n : ℝ) ^ (2 - α)
   := (by
   rw [hrpow_sub, ← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) E) hnα_pos]
   have hnn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _; nlinarith only [hn_rpow_α, hnn])
  calc (steps : ℝ) ≤ (8 * 10 ^ 15 * (M_c + 1 : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (2 : ℝ) ^ E) := hdiv2
    _ ≤ (8 * 10 ^ 15 * (M_c + 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ (2 - α)) :=
        mul_le_mul_of_nonneg_left hdiv_cmp (by positivity)
    _ = (16 * 10 ^ 15 * (M_c + 1 : ℕ) : ℝ) * (n : ℝ) ^ (2 - α) := by ring
private theorem polylog_B_bound {n d e : ℕ} (he : 1 ≤ e) (hLn_big : 2 ^ (40 * e + 4000) ≤ Nat.log 2
  n) (hd : d ≤ (Nat.log 2 (n + 2)) ^ e) :
    let L_n := Nat.log 2 n
    let B := Nat.log 2 (d / L_n + 2) + 1
    let L_X := Nat.log 2 (Nat.log 2 (n + 4) + 2) + 1
    let D_e := e * L_X
    1 ≤ D_e ∧ B ≤ D_e ∧ 400000000 * (D_e * D_e) ≤ L_n := by
  intro L_n B L_X D_e
  have h2_80 : 2 ^ 80 ≤ L_n := (Nat.pow_le_pow_right (by decide)
   (by omega : 80 ≤ 40 * e + 4000)).trans hLn_big
  have hn64 : 65536 ≤ n := (by
   by_contra hlt; have : Nat.log 2 n ≤ Nat.log 2 65536 := Nat.log_mono_right (by omega); have h16 :
    Nat.log 2 65536 = 16 := (by decide); change L_n ≤ _ at this; have : 65536 < 2 ^ 80 :=
    (by decide); omega)
  set X := Nat.log 2 (n + 4) + 2
  have hX_ge : L_n + 2 ≤ X :=
   Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2
  have hX_le : X ≤ L_n + 3 := (by
   have : n + 4 ≤ 2 * n := (by omega); have hlg : Nat.log 2 (n + 4) ≤ L_n + 1 := (calc
      Nat.log 2 (n + 4) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right this
      _ = L_n + 1 := (by rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)])); dsimp only
    [X]; omega)
  have hlg_n2 : Nat.log 2 (n + 2) ≤ L_n + 1 := by
    have : n + 2 ≤ 2 * n := (by omega)
    calc Nat.log 2 (n + 2) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right this
      _ = L_n + 1 := by rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
  have hd_div_lt : d / L_n + 2 ≤ X ^ e := by
    rcases Nat.eq_or_lt_of_le he with rfl | he2
    · rw [pow_one] at hd ⊢
      have hd1 : d ≤ L_n + 1 := hd.trans hlg_n2
      have hdiv1 : d / L_n ≤ 1 :=
       (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, (by omega)⟩
      have hd_le : d ≤ (L_n + 1) ^ (k + 2)
       := hd.trans (Nat.pow_le_pow_left hlg_n2 _)
      have hdiv : d / L_n ≤ 2 * (L_n + 1) ^ (k + 1) := by
        refine div_le_of_le_mul ?_
        have hp : (L_n + 1) ^ (k + 2) = (L_n + 1) * (L_n + 1) ^ (k + 1)
         := pow_succ' _ _
        have h1 : L_n + 1 ≤ 2 * L_n := (by omega)
        calc d ≤ (L_n + 1) * (L_n + 1) ^ (k + 1) := hp ▸ hd_le
          _ ≤ (2 * L_n) * (L_n + 1) ^ (k + 1) := Nat.mul_le_mul_right _ h1
          _ = 2 * (L_n + 1) ^ (k + 1) * L_n := by ring
      have hX_pow : 2 * (L_n + 1) ^ (k + 1) + 2 ≤ X ^ (k + 2) := (by
       have h1 : 4 * (L_n + 1) ^ (k + 1) ≤ (L_n + 2) * (L_n + 1) ^ (k + 1) := Nat.mul_le_mul_right
        _ (by omega); have h2 : (L_n + 1) ^ (k + 1) ≤ X ^ (k + 1) := Nat.pow_le_pow_left (by omega)
        _; have h3 : 1 ≤ (L_n + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega); have h4 : (L_n + 2)
        * (L_n + 1) ^ (k + 1) ≤ X * X ^ (k + 1) := Nat.mul_le_mul hX_ge h2; rw [pow_succ' X (k +
        1)]; linarith only [h1, h3, h4])
      omega
  have hX_lt_2 : X < 2 ^ L_X := Nat.lt_pow_succ_log_self (by decide) X
  have hdiv_lt_2 : d / L_n + 2
   < 2 ^ D_e := (calc
    d / L_n + 2 ≤ X ^ e := hd_div_lt
    _ < (2 ^ L_X) ^ e := Nat.pow_lt_pow_left hX_lt_2 (by omega)
    _ = 2 ^ D_e := (by rw [← pow_mul, Nat.mul_comm]))
  have hB_le : B ≤ D_e := (by
   by_contra hgt; have : 2 ^ D_e ≤ d / L_n + 2 := (by
     have h1 : D_e ≤ Nat.log 2 (d / L_n + 2) := (by dsimp only [B] at hgt; omega); exact
      (Nat.pow_le_pow_right (by decide) h1).trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)))
   omega)
  have hDe_pos : 1 ≤ D_e := Nat.mul_pos he (by dsimp only [L_X]; omega)
  have hLX_le : L_X ≤ Nat.log 2 L_n + 3 := by
    have h1 : X ≤ 2 * L_n := (by omega)
    calc L_X = Nat.log 2 X + 1 := rfl
      _ ≤ Nat.log 2 (2 * L_n) + 1 := Nat.add_le_add_right (Nat.log_mono_right h1) 1
      _ = Nat.log 2 L_n + 2 := by rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
      _ ≤ Nat.log 2 L_n + 3 := by omega
  set m := Nat.log 2 L_n
  have hm_ge : 40 * e + 4000 ≤ m := (calc
    40 * e + 4000 = Nat.log 2 (2 ^ (40 * e + 4000)) := (Nat.log_pow (by decide) _).symm
    _ ≤ m := Nat.log_mono_right hLn_big)
  have hpow_m : 2 ^ m ≤ L_n := Nat.pow_log_le_self 2
   (by omega)
  have he_pow : e ≤ 2 ^ (m / 4) := (by
   have : e < 2 ^ e := Nat.lt_two_pow_self; exact this.le.trans (Nat.pow_le_pow_right (by decide)
    (by omega)))
  have hLX_pow : 20000 * L_X ≤ 2 ^ (m / 4) := (by
   have hsq := sq_linear_lt_two_pow (q := m / 4) (by omega); have hlin : 20000 * L_X ≤ (10 * (m /
    4) + 11) ^ 2 := (by
     have hm_div : m ≤ 4 * (m / 4) + 3 := (by omega); have hq1000 : 1000 ≤ m / 4 := (by omega)
     nlinarith only [hLX_le, hm_div, hq1000]); exact hlin.trans hsq.le)
  have h20k_De : 20000 * D_e
   ≤ 2 ^ (m / 2) := (calc
    20000 * D_e = e * (20000 * L_X) := (by dsimp only [D_e]; ring)
    _ ≤ 2 ^ (m / 4) * 2 ^ (m / 4) := Nat.mul_le_mul he_pow hLX_pow
    _ = 2 ^ (m / 4 + m / 4) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by decide) (by omega))
  have hsq_De : 400000000 * (D_e
   * D_e) ≤ L_n := (calc
    400000000 * (D_e * D_e) = (20000 * D_e) * (20000 * D_e) := (by ring)
    _ ≤ 2 ^ (m / 2) * 2 ^ (m / 2) := Nat.mul_le_mul h20k_De h20k_De
    _ = 2 ^ (m / 2 + m / 2) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ L_n := hpow_m)
  exact ⟨hDe_pos, hB_le, hsq_De⟩
private theorem superpolylog_params {n d : ℕ} (hLn_big : 10 ^ 10 ≤ Nat.log 2 n)
    (hd : d ≤ 2 ^ (Nat.sqrt (Nat.log 2 n) / 1000) * Nat.log 2 n) : let L_n := Nat.log 2 n
    let S := Nat.sqrt L_n
    let B := Nat.log 2 (d / L_n + 2) + 1
    let K := S / 400 + 1
    let Δ := S / 3
    65536 ≤ n ∧ 500000 * (B * B) ≤ L_n ∧ L_n / (1800 * B) ≤ L_n ∧
    32 ≤ Δ ∧ K + Δ ≤ L_n / (1800 * B) ∧ L_n + 16 ≤ 16 * Δ ^ 2 ∧ (S : ℝ) / 400 ≤ (K : ℝ) := by
  intro L_n S B K Δ
  have hn64 : 65536 ≤ n := (by
   by_contra hlt; have : Nat.log 2 n ≤ Nat.log 2 65536 := Nat.log_mono_right (by omega); have h16 :
    Nat.log 2 65536 = 16 := (by decide); change L_n ≤ _ at this; omega)
  have hS_ge : 10 ^ 5 ≤ S :=
   (by
   have h1 : (10 ^ 5) * (10 ^ 5) ≤ L_n := (by linarith only [hLn_big]); exact Nat.le_sqrt.mpr h1)
  have hS_sq_le : S * S ≤ L_n := Nat.sqrt_le L_n
  have hLn_lt_S1 : L_n < (S + 1) * (S + 1) :=
   Nat.lt_succ_sqrt L_n
  have hd_div : d / L_n ≤ 2 ^ (S / 1000) := div_le_of_le_mul hd
  have hdiv_lt
   : d / L_n + 2 < 2 ^ (S / 1000 + 2) := (by
   have h1 : 2 < 2 ^ (S / 1000) := (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right
    (by decide) (by omega)); have h2 : 2 ^ (S / 1000 + 2) = 4 * 2 ^ (S / 1000) :=
    (by rw [pow_add]; ring); linarith only [hd_div, h1, h2])
  have hB_le : B ≤ S / 900 := (by
   have h1 : B ≤ S / 1000 + 2 := (by
     by_contra hgt; have hle : S / 1000 + 2 ≤ Nat.log 2 (d / L_n + 2) :=
      (by dsimp only [B] at hgt; omega); have hp := (Nat.pow_le_pow_right (by decide) hle).trans
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)); linarith only [hdiv_lt, hp]); omega)
  have hgate
   : 500000 * (B * B) ≤ L_n := (by
   have hB9 : 900 * B ≤ S := (by omega); have hsq : (900 * B) * (900 * B) ≤ S * S := Nat.mul_le_mul
    hB9 hB9; nlinarith only [hsq, hS_sq_le])
  have hk1_ge : S / 2 ≤ L_n / (1800 * B) := (by
   have hB_pos : 0 < 1800 * B := (by dsimp only [B]; omega); refine (Nat.le_div_iff_mul_le
    hB_pos).mpr ?_; have h1 : (S / 2) * (1800 * B) ≤ S * (900 * B) := (by
     have hS2 : 2 * (S / 2) ≤ S := Nat.mul_div_le S 2; have hm := Nat.mul_le_mul_right (900 * B)
      hS2; nlinarith only [hm]); have h2 : S * (900 * B) ≤ S * S := Nat.mul_le_mul_left S
    (by omega); exact h1.trans (h2.trans hS_sq_le))
  have hΔ32 : 32 ≤ Δ :=
   (by dsimp only [Δ]; omega)
  have hKΔ : K + Δ ≤ L_n / (1800 * B) :=
   (by have : K + Δ ≤ S / 2 := (by dsimp only [K, Δ]; omega); exact this.trans hk1_ge)
  have hLn_sq
   : L_n + 16 ≤ 16 * Δ ^ 2 := (by
   have hS_Δ : S + 1 ≤ 3 * Δ + 3 := (by dsimp only [Δ]; omega); have hmul : (S + 1) * (S + 1) ≤ (3
    * Δ + 3) * (3 * Δ + 3) := Nat.mul_le_mul hS_Δ hS_Δ; nlinarith only [hLn_lt_S1, hmul, hΔ32])
  have hreal : (S : ℝ) / 400 ≤ (K : ℝ) := (by
   have hnat : S ≤ 400 * K := (by dsimp only [K]; omega); rw [div_le_iff₀ (by norm_num)]; have hr
    := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast at hr; linarith only [hr])
  exact ⟨hn64, hgate,
   Nat.div_le_self _ _, hΔ32, hKΔ, hLn_sq, hreal⟩
@[irreducible] private def twoPowN0 (k : ℕ) : ℕ := 2 ^ k
private theorem le_log_of_twoPowN0_le {k n : ℕ} (h : twoPowN0 k ≤ n) : k ≤ Nat.log 2 n := by
  unfold twoPowN0 at h
  calc k = Nat.log 2 (2 ^ k) := (Nat.log_pow (by decide) k).symm
    _ ≤ Nat.log 2 n := Nat.log_mono_right h
private theorem four_le_twoPowN0 {k : ℕ} (hk : 2 ≤ k) : 4 ≤ twoPowN0 k :=
  (by unfold twoPowN0; exact (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) hk)
/-- Uniform width-blind deterministic `#OV` in `d ≤ c * log₂ n` [ChanWilliams2016, Theorem 1.1]. -/
theorem exists_deterministic_perQueryCountOV_cLogN : ∃ r : ℕ, ∃ prog : Cslib.WordRAM.Program
  .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧ (∀ (I : ChanOVInstance) (w : ℕ), I.admittedWidth
  ≤ w → ∃ steps, Cslib.WordRAM.ExecutesList w prog (Cslib.WordRAM.State.init I.encode)
  I.perQueryCounts steps) ∧ ∀ c : ℕ, 2 ≤ c → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (I : ChanOVInstance) (w :
  ℕ), N₀ ≤ I.n → I.d ≤ c * Nat.log 2 I.n → I.admittedWidth ≤ w → ∃ steps, Cslib.WordRAM.ExecutesList
  w prog (Cslib.WordRAM.State.init I.encode) I.perQueryCounts steps ∧ (steps : ℝ) ≤ C * (I.n : ℝ) ^
  (2 - 1 / (2000 * (Nat.log 2 (c + 2) + 1) : ℝ)) := by
  obtain ⟨r, C0, prog, hnw, hrf, hrun⟩ := realizes_to_standard_list ovTopProg_realizes
  have hexec : ∀ (I : ChanOVInstance) (w : ℕ), I.admittedWidth ≤ w →
      let L_n := Nat.log 2 I.n
      let B := Nat.log 2 (I.d / L_n + 2) + 1
      let k1 := L_n / (1800 * B)
      let fb := 10 ^ 15 * (L_n + 16) ^ 2 * (2 ^ k1 * (((I.n + 2 ^ k1 - 1) / 2 ^ k1) * ((I.n + 2 ^ k1
       - 1) / 2 ^ k1)))
      ∃ steps, Cslib.WordRAM.ExecutesList w prog
        (Cslib.WordRAM.State.init I.encode) I.perQueryCounts steps ∧
        (65536 ≤ I.n → 500000 * (B * B) ≤ L_n →
          steps ≤ (3 * C0 + 6 * C0 + 1) * fb + (6 * C0 + 1)) := by
    intro I w hw L_n B k1 fb
    have hin := I.inputFits hw
    have hw_len : Fits w (I.encode.length + 1)
     := fits_sq_of_logWidth (by omega : 2 ≤ I.n + I.d + 2) hw
     (by rw [I.length_encode]; nlinarith only [])
    obtain ⟨h0, h1, _, _⟩ := ov_encode_mem I
    obtain ⟨hsafe, hw_fn, htr⟩ := ovTopProg_spec I hw
    have hlen_pqc : I.n = I.perQueryCounts.length := (by simp [ChanOVInstance.perQueryCounts])
    have
     htr' : Memory.Triple w (Memory.State.init I.encode) (ovTopProg (I.n, I.d)) _ (fun outHdr t =>
     Fits w (outHdr + I.perQueryCounts.length) ∧ outputList t.mem outHdr = I.perQueryCounts) :=
     htr.mono le_rfl fun _ _ ⟨_, _, hfit_n, _, hout⟩ => ⟨hlen_pqc ▸ hfit_n, hout⟩
    obtain ⟨steps, hex, hst_le⟩ := hrun w (I.n, I.d) I.encode I.perQueryCounts _ h0 h1
     (by rw [I.length_encode]; omega) hw_len hin hsafe htr'
    refine ⟨steps, hex, fun hn64 hgate =>
     ?_⟩
    have hw_b := hw_fn hn64 hgate
    rw [ite_eq_left ⟨hn64, hgate⟩] at hst_le
    change ovTopWork
     (I.n, I.d) (Memory.State.init I.encode) ≤ 2 * fb + 4 at hw_b
    change steps ≤ C0 * ((fb + 1) +
     ovTopWork (I.n, I.d) (Memory.State.init I.encode) + 1) + 1 at hst_le
    nlinarith only [hst_le,
     hw_b]
  refine ⟨r, prog, hnw, hrf, fun I w hw => let ⟨s, h, _⟩ := hexec I w hw; ⟨s, h⟩, ?_⟩
  intro c _
  let B_c := Nat.log 2 (c + 2) + 1
  let M_c := 9 * C0 + 1
  refine ⟨(16 * 10 ^ 15 * (M_c + 1 : ℕ) :
   ℝ), (by positivity), twoPowN0 (400000000 * (B_c * B_c)), fun I w hN0 hd hw => ?_⟩
  obtain ⟨steps, hex, hfast⟩ := hexec I w hw
  have hLn_big : 400000000 * (B_c * B_c) ≤ Nat.log 2 I.n
   := le_log_of_twoPowN0_le hN0
  have hBc_pos : 1 ≤ B_c := (by dsimp only [B_c]; omega)
  have hd_div
   : I.d / Nat.log 2 I.n ≤ c := div_le_of_le_mul hd
  have hB_le : Nat.log 2 (I.d / Nat.log 2 I.n +
   2) + 1 ≤ B_c := Nat.succ_le_succ (Nat.log_mono_right (by omega))
  obtain ⟨hn64, hgate, _, _, _, _, _⟩ := subquad_of_B_bound (by omega) hBc_pos hB_le hLn_big
  have
   hst_M : steps ≤ M_c * (10 ^ 15 * (Nat.log 2 I.n + 16) ^ 2 * (2 ^ (Nat.log 2 I.n / (1800 *
   (Nat.log 2 (I.d / Nat.log 2 I.n + 2) + 1))) * (((I.n + 2 ^ (Nat.log 2 I.n / (1800 * (Nat.log 2
   (I.d / Nat.log 2 I.n + 2) + 1))) - 1) / 2 ^ (Nat.log 2 I.n / (1800 * (Nat.log 2 (I.d / Nat.log 2
   I.n + 2) + 1)))) * ((I.n + 2 ^ (Nat.log 2 I.n / (1800 * (Nat.log 2 (I.d / Nat.log 2 I.n + 2) +
   1))) - 1) / 2 ^ (Nat.log 2 I.n / (1800 * (Nat.log 2 (I.d / Nat.log 2 I.n + 2) + 1))))))) + M_c :=
   (by have hb := hfast hn64 hgate; dsimp only [M_c]; linarith only [hb])
  exact ⟨steps, hex,
   cLogN_steps_bound hLn_big hd hst_M⟩
private theorem ovTopProg_exec_steps {r C0 : ℕ} {prog : Cslib.WordRAM.Program .standard r}
    (hrun : ∀ (w : ℕ) (nd : ℕ × ℕ) (words out : List ℕ) (budget : ℕ),
      words.getD 0 0 = nd.1 → words.getD 1 0 = nd.2 → 2 ≤ words.length →
      Fits w (words.length + 1) → InputFits w words →
      OVTopSafe w nd (Memory.State.init words) →
      Memory.Triple w (Memory.State.init words) (ovTopProg nd) budget
        (fun outHdr t => Fits w (outHdr + out.length) ∧ outputList t.mem outHdr = out) →
      ∃ steps, Cslib.WordRAM.ExecutesList w prog (Cslib.WordRAM.State.init words) out steps ∧
        steps ≤ C0 * (budget + ovTopWork nd (Memory.State.init words) + 1) + 1)
    {w : ℕ} (I : ChanOVInstance) (hw : I.admittedWidth ≤ w)
    (hn64 : 65536 ≤ I.n)
    (hgate : 500000 * ((Nat.log 2 (I.d / Nat.log 2 I.n + 2) + 1) *
      (Nat.log 2 (I.d / Nat.log 2 I.n + 2) + 1)) ≤ Nat.log 2 I.n) :
    let L_n := Nat.log 2 I.n
    let B := Nat.log 2 (I.d / L_n + 2) + 1
    let k1 := L_n / (1800 * B)
    let fb := 10 ^ 15 * (L_n + 16) ^ 2 *
      (2 ^ k1 * (((I.n + 2 ^ k1 - 1) / 2 ^ k1) * ((I.n + 2 ^ k1 - 1) / 2 ^ k1)))
    ∃ steps, Cslib.WordRAM.ExecutesList w prog (Cslib.WordRAM.State.init I.encode)
      I.perQueryCounts steps ∧ steps ≤ (9 * C0 + 1) * fb + (9 * C0 + 1) := by
  intro L_n B k1 fb
  have hin := I.inputFits hw
  have hw_len : Fits w (I.encode.length + 1) := fits_sq_of_logWidth
    (by omega : 2 ≤ I.n + I.d + 2) hw (by rw [I.length_encode]; nlinarith only [])
  obtain ⟨h0, h1, _, _⟩ := ov_encode_mem I
  obtain ⟨hsafe, hw_fn, htr⟩ := ovTopProg_spec I hw
  have hlen_pqc : I.n = I.perQueryCounts.length := by simp [ChanOVInstance.perQueryCounts]
  have htr' : Memory.Triple w (Memory.State.init I.encode) (ovTopProg (I.n, I.d)) _
      (fun outHdr t => Fits w (outHdr + I.perQueryCounts.length) ∧
        outputList t.mem outHdr = I.perQueryCounts) :=
    htr.mono le_rfl fun _ _ ⟨_, _, hfit_n, _, hout⟩ => ⟨hlen_pqc ▸ hfit_n, hout⟩
  obtain ⟨steps, hex, hst_le⟩ := hrun w (I.n, I.d) I.encode I.perQueryCounts _ h0 h1
    (by rw [I.length_encode]; omega) hw_len hin hsafe htr'
  have hw_b := hw_fn hn64 hgate
  rw [ite_eq_left ⟨hn64, hgate⟩] at hst_le
  refine ⟨steps, hex, ?_⟩
  change ovTopWork (I.n, I.d) (Memory.State.init I.encode) ≤ 2 * fb + 4 at hw_b
  change steps ≤ C0 * ((fb + 1) + ovTopWork (I.n, I.d) (Memory.State.init I.encode) + 1) + 1
    at hst_le
  nlinarith only [hst_le, hw_b]
/-- Uniform deterministic `#OV` for polylogarithmic dimensions `d ≤ (log₂(n + 2))^e`. -/
theorem exists_deterministic_perQueryCountOV_polylog : ∃ r : ℕ, ∃ prog : Cslib.WordRAM.Program
  .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧ ∀ e : ℕ, 1 ≤ e → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (I
  : ChanOVInstance) (w : ℕ), N₀ ≤ I.n → I.d ≤ (Nat.log 2 (I.n + 2)) ^ e → I.admittedWidth ≤ w → ∃
  steps, Cslib.WordRAM.ExecutesList w prog (Cslib.WordRAM.State.init I.encode) I.perQueryCounts
  steps ∧ (steps : ℝ) ≤ C * ((I.n : ℝ) ^ 2 / (2 : ℝ) ^ ((Nat.log 2 I.n : ℝ) / (2000 * (e : ℝ) *
  (Nat.log 2 (Nat.log 2 (I.n + 4) + 2) + 1 : ℝ)))) := by
  obtain ⟨r, C0, prog, hnw, hrf, hrun⟩ := realizes_to_standard_list ovTopProg_realizes
  refine ⟨r, prog, hnw, hrf, fun e he => ?_⟩
  let M_c := 9 * C0 + 1
  refine ⟨(8 * 10 ^ 15 * (M_c + 1 : ℕ) : ℝ), by positivity,
    twoPowN0 (twoPowN0 (40 * e + 4000)), fun I w hN0 hd hw => ?_⟩
  have hLn_big : 2 ^ (40 * e + 4000) ≤ Nat.log 2 I.n := by
    have h1 := le_log_of_twoPowN0_le hN0
    unfold twoPowN0 at h1
    exact h1
  obtain ⟨hDe_pos, hB_le, hsq_De⟩ := polylog_B_bound he hLn_big hd
  obtain ⟨hn64, hgate, hk1_Ln, hΔ, hKΔ, hLn_sq, hE⟩ :=
    subquad_of_B_bound (by omega) hDe_pos hB_le hsq_De
  obtain ⟨steps, hex, hst_fb⟩ := ovTopProg_exec_steps hrun I hw hn64 hgate
  have hE' : (Nat.log 2 I.n : ℝ) /
      (2000 * (e : ℝ) * (Nat.log 2 (Nat.log 2 (I.n + 4) + 2) + 1 : ℝ)) ≤
      ((Nat.log 2 I.n / (2000 * (e * (Nat.log 2 (Nat.log 2 (I.n + 4) + 2) + 1))) + 1 : ℕ) : ℝ) := by
    have heq : 2000 * (e : ℝ) * (Nat.log 2 (Nat.log 2 (I.n + 4) + 2) + 1 : ℝ) =
        2000 * ((e * (Nat.log 2 (Nat.log 2 (I.n + 4) + 2) + 1) : ℕ) : ℝ) := by
          push_cast
          ring
    rw [heq]
    exact hE
  exact ⟨steps, hex, steps_real_le_div_two_rpow hn64 hk1_Ln hΔ hKΔ hLn_sq hst_fb hE'⟩
/-- Uniform deterministic `#OV` up to `2^(√(log₂ n)/1000) * log₂ n` [ChanWilliams2016]. -/
theorem exists_deterministic_perQueryCountOV_superpolylog : ∃ r : ℕ, ∃ prog : Cslib.WordRAM.Program
  .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (I :
  ChanOVInstance) (w : ℕ), N₀ ≤ I.n → I.d ≤ 2 ^ (Nat.sqrt (Nat.log 2 I.n) / 1000) * Nat.log 2 I.n →
  I.admittedWidth ≤ w → ∃ steps, Cslib.WordRAM.ExecutesList w prog (Cslib.WordRAM.State.init
  I.encode) I.perQueryCounts steps ∧ (steps : ℝ) ≤ C * ((I.n : ℝ) ^ 2 / (2 : ℝ) ^ ((Nat.sqrt
  (Nat.log 2 I.n) : ℝ) / 400)) := by
  obtain ⟨r, C0, prog, hnw, hrf, hrun⟩ := realizes_to_standard_list ovTopProg_realizes
  let M_c := 9 * C0 + 1
  refine ⟨r, prog, hnw, hrf, (8 * 10 ^ 15 * (M_c + 1 : ℕ) : ℝ), by positivity,
    twoPowN0 (10 ^ 10), fun I w hN0 hd hw => ?_⟩
  have hLn_big : 10 ^ 10 ≤ Nat.log 2 I.n := le_log_of_twoPowN0_le hN0
  obtain ⟨hn64, hgate, hk1_Ln, hΔ, hKΔ, hLn_sq, hE⟩ := superpolylog_params hLn_big hd
  obtain ⟨steps, hex, hst_fb⟩ := ovTopProg_exec_steps hrun I hw hn64 hgate
  exact ⟨steps, hex, steps_real_le_div_two_rpow hn64 hk1_Ln hΔ hKΔ hLn_sq hst_fb hE⟩
/-- Uniform width-blind deterministic `Cslib.Complexity.OV` decision and `[1, i, j]` witness. -/
theorem exists_deterministic_OV_decision_and_witness : ∃ rDec rWit : ℕ, ∃ progDec :
  Cslib.WordRAM.Program .standard rDec, ∃ progWit : Cslib.WordRAM.Program .standard rWit,
  ¬progDec.ReadsWidth ∧ progDec.IsRandFree ∧ ¬progWit.ReadsWidth ∧ progWit.IsRandFree ∧ ∀ c : ℕ, 2 ≤
  c → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (I : ChanOVInstance) (w : ℕ), N₀ ≤ I.n → I.d ≤ c * Nat.log 2 I.n
  → I.admittedWidth ≤ w → (∃ steps, Cslib.WordRAM.Executes w progDec (Cslib.WordRAM.State.init
  I.encode) (if I.toComplexityOV ∈ Cslib.Complexity.OV then 1 else 0) steps ∧ (steps : ℝ) ≤ C * (I.n
  : ℝ) ^ (2 - 1 / (2000 * (Nat.log 2 (c + 2) + 1) : ℝ))) ∧ (∃ out steps, Cslib.WordRAM.ExecutesList
  w progWit (Cslib.WordRAM.State.init I.encode) out steps ∧ (steps : ℝ) ≤ C * (I.n : ℝ) ^ (2 - 1 /
  (2000 * (Nat.log 2 (c + 2) + 1) : ℝ)) ∧ (I.hasOrthogonalPair → ∃ i j : Fin I.n, out = [1, i.val,
  j.val] ∧ isOrthogonal I.left[i.val] I.right[j.val] = true) ∧ (¬I.hasOrthogonalPair → out = [0]))
  := by
  obtain ⟨rDec, CDec, progDec, hnwD, hrfD, hrunD⟩ := realizes_to_standard_scalar
   ovDecTopProg_realizes
  obtain ⟨rWit, CWit, progWit, hnwW, hrfW, hrunW⟩ := realizes_to_standard_list ovWitTopProg_realizes
  refine ⟨rDec, rWit, progDec, progWit, hnwD, hrfD, hnwW, hrfW, fun c _ => ?_⟩
  let B_c := Nat.log 2 (c + 2) + 1
  let M_c := 6 * (CDec + CWit) + 2
  refine ⟨(16 * 10 ^ 15 * (M_c +
   1 : ℕ) : ℝ), (by positivity), twoPowN0 (400000000 * (B_c * B_c)), fun I w hN0 hd hw => ?_⟩
  have
   hLn_big : 400000000 * (B_c * B_c) ≤ Nat.log 2 I.n := le_log_of_twoPowN0_le hN0
  have hBc_pos : 1
   ≤ B_c := (by dsimp only [B_c]; omega)
  have hd_div : I.d / Nat.log 2 I.n ≤ c := div_le_of_le_mul
   hd
  have hB_le : Nat.log 2 (I.d / Nat.log 2 I.n + 2) + 1 ≤ B_c := Nat.succ_le_succ
   (Nat.log_mono_right (by omega))
  obtain ⟨hn64, hgate, _, _, _, _, _⟩ := subquad_of_B_bound (by omega) hBc_pos hB_le hLn_big
  have
   hin := I.inputFits hw
  have hw_len : Fits w (I.encode.length + 1) := fits_sq_of_logWidth
   (by omega : 2 ≤ I.n + I.d + 2) hw (by rw [I.length_encode]; nlinarith only [])
  obtain ⟨h0, h1, _, _⟩ := ov_encode_mem I
  set L_n := Nat.log 2 I.n
  set B := Nat.log 2 (I.d / L_n + 2) + 1
  set k1 := L_n / (1800 * B)
  set fb := 10 ^ 15 * (L_n + 16) ^ 2 * (2 ^ k1 * (((I.n + 2 ^ k1 - 1) / 2 ^ k1) * ((I.n + 2 ^ k1 -
   1) / 2 ^ k1)))
  constructor
  · obtain ⟨hd_s, hd_w, hd_tr⟩ := ovDecTopProg_spec I hw hn64 hgate
    obtain ⟨steps, hex, hst_le⟩ := hrunD w (I.n, I.d) I.encode _ (2 * fb) h0 h1
     (by rw [I.length_encode]; omega) hw_len hin hd_s hd_tr
    have hst_fb : steps ≤ M_c * fb + M_c :=
     (by
     change ovDecTopWork (I.n, I.d) (Memory.State.init I.encode) ≤ 3 * fb at hd_w; dsimp only
      [M_c]; nlinarith only [hst_le, hd_w])
    exact ⟨steps, hex, cLogN_steps_bound hLn_big hd
     hst_fb⟩
  · obtain ⟨hw_s, hw_w, hw_tr⟩ := ovWitTopProg_spec I hw hn64 hgate
    obtain ⟨hv_w, hmc_w, out, hout_eq, hfit_out, hyes_out, hno_out⟩ := triple_iff_realization.mp
     hw_tr
    have hw_tr' : Memory.Triple w (Memory.State.init I.encode) (ovWitTopProg (I.n, I.d)) (2
     * fb) fun outHdr t => Fits w (outHdr + out.length) ∧ outputList t.mem outHdr = out :=
     triple_iff_realization.mpr ⟨hv_w, hmc_w, hfit_out, hout_eq⟩
    obtain ⟨steps, hex, hst_le⟩ := hrunW w (I.n, I.d) I.encode out (2 * fb) h0 h1
     (by rw [I.length_encode]; omega) hw_len hin hw_s hw_tr'
    have hst_fb : steps ≤ M_c * fb + M_c
     := (by
     change ovWitTopWork (I.n, I.d) (Memory.State.init I.encode) ≤ 3 * fb at hw_w; dsimp only
      [M_c]; nlinarith only [hst_le, hw_w])
    exact ⟨out, steps, hex, cLogN_steps_bound hLn_big hd
     hst_fb, hyes_out, hno_out⟩
/-- Uniform deterministic subquadratic All-Queries Batch Partial Match on `WordRAM`. -/
theorem exists_deterministic_batchPartialMatch_subquad : ∃ r : ℕ, ∃ prog : Cslib.WordRAM.Program
  .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧ (∀ (P : BatchPartialMatchInstance) (w : ℕ),
  P.admittedWidth ≤ w → ∃ steps, Cslib.WordRAM.ExecutesList w prog (Cslib.WordRAM.State.init
  P.encode) P.perQueryCounts steps) ∧ (∀ c : ℕ, 2 ≤ c → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (P :
  BatchPartialMatchInstance) (w : ℕ), N₀ ≤ P.n → P.d ≤ c * Nat.log 2 P.n → P.admittedWidth ≤ w → ∃
  steps, Cslib.WordRAM.ExecutesList w prog (Cslib.WordRAM.State.init P.encode) P.perQueryCounts
  steps ∧ (steps : ℝ) ≤ C * (P.n : ℝ) ^ (2 - 1 / (2000 * (Nat.log 2 (2 * c + 2) + 1) : ℝ))) ∧ (∀ e :
  ℕ, 1 ≤ e → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (P : BatchPartialMatchInstance) (w : ℕ), N₀ ≤ P.n → P.d ≤
  (Nat.log 2 (P.n + 2)) ^ e → P.admittedWidth ≤ w → ∃ steps, Cslib.WordRAM.ExecutesList w prog
  (Cslib.WordRAM.State.init P.encode) P.perQueryCounts steps ∧ (steps : ℝ) ≤ C * ((P.n : ℝ) ^ 2 / (2
  : ℝ) ^ ((Nat.log 2 P.n : ℝ) / (2000 * ((e + 1 : ℕ) : ℝ) * (Nat.log 2 (Nat.log 2 (P.n + 4) + 2) + 1
  : ℝ))))) := by
  obtain ⟨r, C0, prog, hnw, hrf, hrun⟩ := realizes_to_standard_list pmTopProg_realizes
  have hexec : ∀ (P : BatchPartialMatchInstance) (w : ℕ), P.admittedWidth ≤ w →
      let L_n := Nat.log 2 P.n
      let B := Nat.log 2 ((2 * P.d) / L_n + 2) + 1
      let k1 := L_n / (1800 * B)
      let fb := 10 ^ 15 * (L_n + 16) ^ 2 * (2 ^ k1 * (((P.n + 2 ^ k1 - 1) / 2 ^ k1) * ((P.n + 2 ^ k1
       - 1) / 2 ^ k1)))
      ∃ steps, Cslib.WordRAM.ExecutesList w prog
        (Cslib.WordRAM.State.init P.encode) P.perQueryCounts steps ∧
        (65536 ≤ P.n → 500000 * (B * B) ≤ L_n → steps ≤ (6 * C0 + 1) * fb + (6 * C0 + 1)) := by
    intro P w hw L_n B k1 fb
    have hin := P.inputFits hw
    have hw_len : Fits w (P.encode.length + 1)
     := fits_sq_of_logWidth (by omega : 2 ≤ P.n + 2 * P.d + 2) hw
     (by rw [P.length_encode]; nlinarith only [])
    obtain ⟨h0, h1, _, _⟩ := pm_encode_mem P
    obtain ⟨hsafe, hw_fn, htr⟩ := pmTopProg_spec P hw
    obtain ⟨steps, hex, hst_le⟩ := hrun w (P.n, P.d) P.encode P.perQueryCounts _ h0 h1
     (by rw [P.length_encode]; omega) hw_len hin hsafe htr
    refine ⟨steps, hex, fun hn64 hgate =>
     ?_⟩
    have hw_b := hw_fn hn64 hgate
    change pmTopWork (P.n, P.d) (Memory.State.init P.encode) ≤
     3 * fb at hw_b
    rw [ite_eq_left ⟨hn64, hgate⟩] at hst_le
    change steps ≤ C0 * (2 * fb +
     pmTopWork (P.n, P.d) (Memory.State.init P.encode) + 1) + 1 at hst_le
    nlinarith only [hst_le,
     hw_b]
  refine ⟨r, prog, hnw, hrf, fun P w hw => let ⟨s, h, _⟩ := hexec P w hw; ⟨s, h⟩, ?_, ?_⟩
  · intro c _
    let B_c := Nat.log 2 (2 * c + 2) + 1
    let M_c := 6 * C0 + 1
    refine ⟨(16 * 10 ^ 15 *
     (M_c + 1 : ℕ) : ℝ), (by positivity), twoPowN0 (400000000 * (B_c * B_c)), fun P w hN0 hd hw =>
     ?_⟩
    obtain ⟨steps, hex, hfast⟩ := hexec P w hw
    have hLn_big : 400000000 * (B_c * B_c) ≤
     Nat.log 2 P.n := le_log_of_twoPowN0_le hN0
    have hBc_pos : 1 ≤ B_c :=
     (by dsimp only [B_c]; omega)
    have hd2 : 2 * P.d ≤ (2 * c) * Nat.log 2 P.n :=
     (by linarith only [hd])
    have hd_div : (2 * P.d) / Nat.log 2 P.n ≤ 2 * c := div_le_of_le_mul
     hd2
    have hB_le : Nat.log 2 ((2 * P.d) / Nat.log 2 P.n + 2) + 1 ≤ B_c := Nat.succ_le_succ
     (Nat.log_mono_right (by omega))
    obtain ⟨hn64, hgate, _, _, _, _, _⟩ := subquad_of_B_bound (by omega) hBc_pos hB_le hLn_big
    exact ⟨steps, hex, cLogN_steps_bound hLn_big hd2 (hfast hn64 hgate)⟩
  · intro e he
    let M_c := 6 * C0 + 1
    refine ⟨(8 * 10 ^ 15 * (M_c + 1 : ℕ) : ℝ), (by positivity),
     twoPowN0 (twoPowN0 (40 * (e + 1) + 4000)), fun P w hN0 hd hw => ?_⟩
    obtain ⟨steps, hex, hfast⟩ := hexec P w hw
    have hLn_big : 2 ^ (40 * (e + 1) + 4000) ≤ Nat.log 2
     P.n := (by have h1 := le_log_of_twoPowN0_le hN0; unfold twoPowN0 at h1; exact h1)
    have
     hlg2_ge2 : 2 ≤ Nat.log 2 (P.n + 2) := (by
     have h4 : 4 ≤ P.n + 2 := (by
       have : 4 ≤ twoPowN0 (twoPowN0 (40 * (e + 1) + 4000)) := four_le_twoPowN0 (le_trans
        (by decide) (four_le_twoPowN0 (by omega))); omega); exact (Nat.le_log_iff_pow_le
      (by decide) (by omega)).mpr h4)
    have hd2 : 2 * P.d ≤ (Nat.log 2 (P.n + 2)) ^ (e + 1) :=
     (by rw [pow_succ']; exact (Nat.mul_le_mul_left 2 hd).trans (Nat.mul_le_mul_right _ hlg2_ge2))
    obtain ⟨hDe_pos, hB_le, hsq_De⟩ := polylog_B_bound (by omega : 1 ≤ e + 1) hLn_big hd2
    obtain ⟨hn64, hgate, hk1_Ln, hΔ, hKΔ, hLn_sq, hE⟩ := subquad_of_B_bound (by omega) hDe_pos hB_le
     hsq_De
    have hE' : (Nat.log 2 P.n : ℝ) / (2000 * ((e + 1 : ℕ) : ℝ) * (Nat.log 2 (Nat.log 2 (P.n
     + 4) + 2) + 1 : ℝ)) ≤ ((Nat.log 2 P.n / (2000 * ((e + 1) * (Nat.log 2 (Nat.log 2 (P.n + 4) + 2)
     + 1))) + 1 : ℕ) : ℝ) := (by
     have heq : 2000 * ((e + 1 : ℕ) : ℝ) * (Nat.log 2 (Nat.log 2 (P.n + 4) + 2) + 1 : ℝ) = 2000 *
      (((e + 1) * (Nat.log 2 (Nat.log 2 (P.n + 4) + 2) + 1) : ℕ) : ℝ) := (by push_cast; ring); rw
      [heq]; exact hE)
    exact ⟨steps, hex, steps_real_le_div_two_rpow hn64 hk1_Ln hΔ hKΔ hLn_sq
     (hfast hn64 hgate) hE'⟩
end
end Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
