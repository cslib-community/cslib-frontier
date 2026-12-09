/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsCore
public import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
public import CslibFrontier.Computability.WordRAM.Realization.NatLog
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # `Memory.Prog` arithmetic, brute-force `#OV`, partner-scan, and zero-fill primitives
Verified `Memory.Prog` subroutines (`powProg`, `computeK0Prog`, `chooseBlockLevelProg`,
`findThreePowProg`, `bruteForceOVProg`, `findOrthPartnerProg`, `zeroFillProg`) for
[ChanWilliams2016]. -/
namespace Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
open Cslib.BitString Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.Algorithms.MatrixMultiplication.Schonhage Finset
public section
/-- Discard the return value of a `Memory.FramedTriple` computation. -/
theorem framedTriple_discard_unit {w c : ℕ} {α : Type} {s : Memory.State}
    {p : Memory.Prog α} {S : Set ℕ} {Q : Memory.State → Prop}
    (h : Memory.FramedTriple w s p c S fun _ t => Q t) :
    Memory.FramedTriple w s (do let _ ← p; pure ()) c S fun _ t => Q t :=
  (Memory.FramedTriple.call h subset_rfl fun _ _ ht _ => Memory.FramedTriple.pure (c := 0) ht).mono
    (by omega) fun _ _ => id
/-- Exact `iterationWork` reduction for constant per-step work `C`. -/
theorem iterationWork_const {δ α : Type} (body : δ × α → Memory.Prog α) (C : ℕ) (d : δ) (n : ℕ) (a :
  α) (s : Memory.State) : iterationWork body (fun _ _ => C) d n a s = n * (C + 1) := by
  induction n generalizing a s with
  | zero => simp [iterationWork]
  | succ n ih =>
      simp only [iterationWork, ih]
      rw [Nat.succ_mul]
      omega
/-- Exact `iterationWork` reduction when step work depends only on the fixed parameter. -/
theorem iterationWork_fst {δ α : Type} (body : δ × α → Memory.Prog α) (f : δ → ℕ) (d : δ) (n
  : ℕ) (a : α) (s : Memory.State) : iterationWork body (fun p _ => f (Prod.fst p)) d n a s = n * (f
  d + 1) := by
  induction n generalizing a s with
  | zero => simp [iterationWork]
  | succ n ih =>
      simp only [iterationWork, ih]
      rw [Nat.succ_mul]
      omega
private def powStep (q : ℕ × ℕ) : Memory.Prog ℕ := pure (Prod.snd q * Prod.fst q)
private abbrev PowStepSafe (w : ℕ) (q : ℕ × ℕ) (_ : Memory.State) : Prop := Fits w (Prod.snd q *
  Prod.fst q)
private theorem powStep_realizes : Realizes .exact powStep WordEncoding.encode WordEncoding.encode
  PowStepSafe (fun _ _ => 0) := (by unfold powStep; realize; exact h)
/-- Pure-register `b ^ e` in `Memory.Prog`. -/
def powProg (d : ℕ × ℕ) : Memory.Prog ℕ := iterate powStep (Prod.fst d) (Prod.snd d) 1
/-- Realization safety for `powProg`. -/
def PowProgSafe (w : ℕ) (d : ℕ × ℕ) (s : Memory.State) : Prop := Fits w 1 ∧ iterationSafe powStep
  PowStepSafe w (Prod.fst d) (Prod.snd d) 1 s
/-- Uniform `Realizes .exact` certificate for `powProg`. -/
theorem powProg_realizes : Realizes .exact powProg WordEncoding.encode WordEncoding.encode
  PowProgSafe (fun d _ => Prod.snd d + 1) := by
  unfold powProg
  realize [powStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
  · simp only [iterationWork_zero]
    exact Nat.le_succ _
/-- Exact specification for `powProg`: computes `b ^ e` with `memoryCost = 0`. -/
theorem powProg_spec {w : ℕ} (b e : ℕ) (s : Memory.State) (hfit : Fits w (b ^ e + b + 2)) :
  PowProgSafe w (b, e) s ∧ Memory.FramedTriple w s (powProg (b, e)) 0 ∅ fun r t => r = b ^ e ∧ t = s
  := by
  have hloop := Memory.FramedTriple.iterate (body := powStep) (safe := PowStepSafe) (w := w)
    (d := b) (c := 0) (n := e) (a₀ := 1) (s := s) (S := ∅) (Q := fun r t => r = b ^ e ∧ t = s)
    (fun j acc t => acc = b ^ j ∧ t = s) ⟨(by simp), rfl⟩
    (fun j hj acc t ⟨hacc, ht⟩ _ => by
      subst ht hacc
      have hprod_le : b ^ j * b ≤ b ^ e + b := by
        rcases Nat.eq_zero_or_pos b with rfl | hb_pos
        · simp
        · have hle : b ^ (j + 1) ≤ b ^ e := Nat.pow_le_pow_right hb_pos hj
          rw [pow_succ] at hle
          omega
      refine ⟨hfit.of_le (by dsimp only; omega), Memory.FramedTriple.pure ⟨by rw [pow_succ], rfl⟩⟩)
    (fun acc t ⟨hacc, ht⟩ _ => ⟨hacc, ht⟩)
  refine ⟨⟨hfit.of_le (by omega), hloop.1⟩, ?_⟩
  unfold powProg
  exact hloop.2.mono (by omega) fun _
   _ => id
private def chooseTenStep (q : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let n := (Prod.fst q)
  let t :=
  (Prod.fst (Prod.snd q)); let acc := (Prod.snd (Prod.snd q)); pure (t + 1, (acc * (n - t)) / (t +
  1))
private abbrev ChooseTenStepSafe (w : ℕ) (q : ℕ × (ℕ × ℕ)) (_ : Memory.State) : Prop := let n :=
  (Prod.fst q); let t := (Prod.fst (Prod.snd q)); let acc := (Prod.snd (Prod.snd q)); t ≤ n ∧ Fits w
  (t + 1) ∧ Fits w (acc * (n - t))
private theorem chooseTenStep_realizes : Realizes .exact chooseTenStep WordEncoding.encode
  WordEncoding.encode ChooseTenStepSafe (fun _ _ => 0) := by
  unfold chooseTenStep; realize; all_goals first | exact h.1 | exact h.2.1 | exact h.2.2 | omega
private def chooseTenProg (k : ℕ) : Memory.Prog ℕ := do
  let res ← iterate chooseTenStep (10 * k) k (0, 1)
  pure (Prod.snd res)
private def ChooseTenProgSafe (w : ℕ) (k : ℕ) (s : Memory.State) : Prop := Fits w 10 ∧ Fits w (10 *
  k) ∧ iterationSafe chooseTenStep ChooseTenStepSafe w (10 * k) k (0, 1) s
private theorem chooseTenProg_realizes : Realizes .exact chooseTenProg WordEncoding.encode
  WordEncoding.encode ChooseTenProgSafe (fun k _ => k + 1) := by
  unfold chooseTenProg; realize [chooseTenStep_realizes]; all_goals
    rcases h with ⟨h10, h10k, hit⟩
    first
    | fits | exact iterationSafe_imp hit (fun _ => rfl) (fun _ _ hs => by
        dsimp only; repeat' (first | exact hs | fits | omega | apply And.intro))
    | (simp only [iterationWork_zero]; omega)
private theorem chooseTenProg_spec {w : ℕ} (k : ℕ) (s : Memory.State) (hfit : Fits w ((10 * k + 1) *
  2 ^ (10 * k) + 16)) : ChooseTenProgSafe w k s ∧ Memory.FramedTriple w s (chooseTenProg k) 0 ∅ fun
  r t => r = (10 * k).choose k ∧ t = s := by
  have h1p : 1 ≤ 2 ^ (10 * k) := Nat.one_le_two_pow
  have hloop := Memory.FramedTriple.iterate (body := chooseTenStep) (safe := ChooseTenStepSafe)
    (w := w) (d := 10 * k) (c := 0) (n := k) (a₀ := (0, 1)) (s := s) (S := ∅)
    (Q := fun res t => Prod.snd res = (10 * k).choose k ∧ t = s)
    (fun j st t => Prod.fst st = j ∧ Prod.snd st = (10 * k).choose j ∧ t = s) ⟨rfl, (by simp), rfl⟩
    (fun j hj st t ⟨hf, hs_eq, ht⟩ _ => by
      subst ht
      have hch_le : (10 * k).choose j ≤ 2 ^ (10 * k) := Nat.choose_le_two_pow _ _
      have
        hmul_le : (10 * k).choose j * (10 * k - j) ≤ (10 * k) * 2 ^ (10 * k) := (calc
        (10 * k).choose j * (10 * k - j)
          ≤ 2 ^ (10 * k) * (10 * k) := Nat.mul_le_mul hch_le (by omega)
        _ = (10 * k) * 2 ^ (10 * k) := Nat.mul_comm _ _)
      have hstep_eq := Nat.choose_succ_right_eq
        (10 * k) j
      have hdiv_eq : ((10 * k).choose j * (10 * k - j)) / (j + 1) = (10 * k).choose
        (j + 1) := (by rw [← hstep_eq, Nat.mul_div_cancel _ (by omega)])
      refine
        ⟨⟨(by dsimp only; rw [hf]; omega), hfit.of_le (by dsimp only; rw [hf]; nlinarith),
        hfit.of_le (by dsimp only; rw [hf, hs_eq]; nlinarith)⟩, Memory.FramedTriple.pure
        ⟨(by dsimp only; rw [hf]), (by dsimp only; rw [hf, hs_eq, hdiv_eq]), rfl⟩⟩)
    (fun st t ⟨_, hs_eq, ht⟩ _ => ⟨hs_eq, ht⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by nlinarith), hsafe⟩,
   ?_⟩
  unfold chooseTenProg
  refine (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ =>
   Memory.FramedTriple.pure (c := 0) h).mono (by simp) fun _ _ => id
private def sqrtStep (q : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let x := Prod.fst q
  let lo := Prod.fst (Prod.snd q)
  let hi := Prod.snd (Prod.snd q)
  if lo < hi then
    let mid := (lo + hi + 1) / 2
    if mid ≤ x / mid then pure (mid, hi) else pure (lo, mid - 1)
  else pure (lo, hi)
private abbrev SqrtStepSafe (w : ℕ) (q : ℕ × (ℕ × ℕ)) (_ : Memory.State) : Prop := let lo :=
  (Prod.fst (Prod.snd q)); let hi := (Prod.snd (Prod.snd q)); Fits w 2 ∧ Fits w (lo + hi + 1)
private theorem sqrtStep_realizes : Realizes .exact sqrtStep WordEncoding.encode WordEncoding.encode
  SqrtStepSafe (fun _ _ => 0) := by
  unfold sqrtStep; realize; all_goals
    rcases d with ⟨x, ⟨lo, hi⟩⟩
    rcases h with ⟨h2, hsum⟩
    dsimp only at *
    omega
private def natSqrtProg (x : ℕ) : Memory.Prog ℕ := do
  let lg ← natLog2Prog x
  let res ← iterate sqrtStep x (lg + 2) (0, x)
  pure (Prod.fst res)
private def NatSqrtProgSafe (w : ℕ) (x : ℕ) (s : Memory.State) : Prop := Fits w 2 ∧ Fits w (Nat.log
  2 x + 2) ∧ iterationSafe sqrtStep SqrtStepSafe w x (Nat.log 2 x + 2) (0, x) s
private theorem natLog2_client_eq (x : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (natLog2Prog x) = s ∧
    (Memory.spec 0).clientResult s (natLog2Prog x) = Nat.log 2 x := by
  obtain ⟨_, _, _, hst, hres⟩ := Memory.framedTriple_iff.mp (natLog2Prog_spec 0 x s)
  exact ⟨hst, hres⟩

private theorem natSqrtProg_realizes : Realizes .exact natSqrtProg WordEncoding.encode
  WordEncoding.encode NatSqrtProgSafe (fun x _ => 2 * Nat.log 2 x + 6) := by
  unfold natSqrtProg; realize [realizes_natLog2Prog, sqrtStep_realizes]; all_goals
    rcases h with ⟨h2, hlg, hit⟩
    obtain ⟨hst, hres⟩ := natLog2_client_eq d s
    simp only [hst, hres] at *
    first
    | fits | exact iterationSafe_imp hit (fun _ => rfl) (fun _ _ hs => hs)
    | (simp only [iterationWork_zero]; omega)
private theorem natSqrtProg_spec {w : ℕ} (x : ℕ) (s : Memory.State) (hfit : Fits w (2 * x + 6)) :
  NatSqrtProgSafe w x s ∧ Memory.FramedTriple w s (natSqrtProg x) 0 ∅ fun r t => r = Nat.sqrt x ∧ t
  = s := by
  have hlog_le : Nat.log 2 x ≤ x := Nat.log_le_self 2 x
  have hlg_tr := natLog2Prog_spec w x s
  have hloop := Memory.FramedTriple.iterate (body := sqrtStep) (safe := SqrtStepSafe) (w := w)
    (d := x) (c := 0) (n := Nat.log 2 x + 2) (a₀ := (0, x)) (s := s) (S := ∅)
    (Q := fun res t => Prod.fst res = Nat.sqrt x ∧ t = s)
    (fun j st t => t = s ∧ Prod.fst st ≤ Prod.snd st ∧ Prod.snd st ≤ x ∧
      Prod.fst st * Prod.fst st ≤ x ∧ x < (Prod.snd st + 1) * (Prod.snd st + 1) ∧
      (Prod.snd st - Prod.fst st) * 2 ^ j ≤ x)
    ⟨rfl, Nat.zero_le x, le_rfl, by simp, by nlinarith, by simp⟩
    (fun j hj st t ⟨ht, hle, hhi_x, hlo_sq, hhi_sq, hgap⟩ _ => by
      subst t
      obtain ⟨lo, hi⟩ := st
      dsimp only at hle hhi_x hlo_sq hhi_sq hgap ⊢
      refine
       ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega)⟩, ?_⟩
      unfold sqrtStep
      dsimp only
      by_cases hlt : lo < hi
      · rw [ite_eq_left hlt]
        set mid := (lo + hi + 1) / 2
        have hmid_pos : 0 < mid :=
         (by dsimp only [mid]; omega)
        have hmid_bounds : lo < mid ∧ mid ≤ hi :=
         (by dsimp only [mid]; omega)
        have hiff_sq : mid ≤ x / mid ↔ mid * mid ≤ x :=
         Nat.le_div_iff_mul_le hmid_pos
        by_cases hcond : mid ≤ x / mid
        · rw [ite_eq_left hcond]
          have hgap' : (hi - mid) * 2 ^ (j + 1) ≤ x := by
            have hhalf : 2 * (hi - mid) ≤ hi - lo := (by dsimp only [mid]; omega)
            calc (hi - mid) * 2 ^ (j + 1) = (2 * (hi - mid)) * 2 ^ j := by rw [pow_succ]; ring
              _ ≤ (hi - lo) * 2 ^ j := Nat.mul_le_mul_right _ hhalf
              _ ≤ x := hgap
          exact Memory.FramedTriple.pure ⟨rfl, hmid_bounds.2, hhi_x, hiff_sq.mp hcond, hhi_sq,
           hgap'⟩
        · rw [ite_eq_right hcond]
          have hgt_sq : x < mid * mid := not_le.mp (mt hiff_sq.mpr hcond)
          have hgap' : (mid - 1 - lo) * 2 ^ (j + 1) ≤ x := by
            have hhalf : 2 * (mid - 1 - lo) ≤ hi - lo := (by dsimp only [mid]; omega)
            calc (mid - 1 - lo) * 2 ^ (j + 1)
                = (2 * (mid - 1 - lo)) * 2 ^ j := (by rw [pow_succ]; ring)
              _ ≤ (hi - lo) * 2 ^ j := Nat.mul_le_mul_right _ hhalf
              _ ≤ x := hgap
          exact Memory.FramedTriple.pure ⟨rfl, (by omega), (by omega), hlo_sq,
           (by rw [show mid - 1 + 1 = mid by omega]; exact hgt_sq), hgap'⟩
      · rw [ite_eq_right hlt]
        have heq : hi = lo := (by omega)
        subst heq
        exact Memory.FramedTriple.pure ⟨rfl, le_rfl, hhi_x, hlo_sq, hhi_sq, by simp⟩)
    (fun st t ⟨ht, hle, _, hlo_sq, hhi_sq, hgap⟩ _ => by
      have hpow_gt : x < 2 ^ (Nat.log 2 x + 2) := lt_trans (Nat.lt_pow_succ_log_self (by decide) x)
        (Nat.pow_lt_pow_right (by decide) (by omega))
      have hdiff0 : Prod.snd st - Prod.fst st = 0 := by
        by_contra hne
        have hge1 : 1 * 2 ^ (Nat.log 2 x + 2) ≤ (Prod.snd st - Prod.fst st) * 2 ^
            (Nat.log 2 x + 2) := Nat.mul_le_mul_right _ (by omega)
        omega
      have heq : Prod.snd st = Prod.fst st := by omega
      rw [heq] at hhi_sq
      exact ⟨Nat.eq_sqrt.mpr ⟨hlo_sq, hhi_sq⟩, ht⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega), hsafe⟩, ?_⟩
  unfold natSqrtProg
  have htr0 := htr.mono (c' := 0) (by simp) fun _ _ => id
  refine
   (Memory.FramedTriple.call_eq (hlg_tr.mono le_rfl fun r t' ⟨ht', hr⟩ => ⟨hr, ht'⟩)
   (Set.empty_subset _) (c₂ := 0) (Memory.FramedTriple.call htr0 subset_rfl fun _ _ h _ =>
   Memory.FramedTriple.pure (c := 0) h)).mono (by simp) fun _ _ => id
/-- Pure-register `K0 (10 * k) k = Nat.sqrt ((10 * k).choose k)` in `Memory.Prog`. -/
def computeK0Prog (k : ℕ) : Memory.Prog ℕ := do
  let c ← chooseTenProg k
  natSqrtProg c
/-- Realization safety for `computeK0Prog`. -/
def ComputeK0Safe (w : ℕ) (k : ℕ) (s : Memory.State) : Prop :=
  let c := ((10 * k).choose k)
  ChooseTenProgSafe w k s ∧ NatSqrtProgSafe w c s ∧ (Memory.spec 0).clientResult s (chooseTenProg k)
  = c ∧ (Memory.spec 0).clientState s (chooseTenProg k) = s
/-- Uniform `Realizes .exact` certificate for `computeK0Prog`. -/
theorem computeK0Prog_realizes : Realizes .exact computeK0Prog WordEncoding.encode
  WordEncoding.encode ComputeK0Safe (fun k _ => k + 2 * Nat.log 2 ((10 * k).choose k) + 8) := by
  unfold computeK0Prog; realize [chooseTenProg_realizes, natSqrtProg_realizes]; all_goals
    rcases h with ⟨hch, hsq, hr, hs⟩
    simp only [hr, hs] at *
    first
    | assumption | omega
/-- Exact specification for `computeK0Prog`: computes `K0 (10 * k) k` with `memoryCost = 0`. -/
theorem computeK0Prog_spec {w : ℕ} (k : ℕ) (s : Memory.State) (hfit : Fits w ((10 * k + 2) * 2 ^ (10
  * k) + 16)) : ComputeK0Safe w k s ∧ Memory.FramedTriple w s (computeK0Prog k) 0 ∅ fun r t => r =
  K0 (10 * k) k ∧ t = s := by
  have hch_le : (10 * k).choose k ≤ 2 ^ (10 * k) := Nat.choose_le_two_pow _ _
  have h1p : 1 ≤ 2 ^
   (10 * k) := Nat.one_le_two_pow
  obtain ⟨hch_s, hch_tr⟩ := chooseTenProg_spec k s (hfit.of_le (by nlinarith))
  obtain ⟨hsq_s, hsq_tr⟩ := natSqrtProg_spec ((10 * k).choose k) s (hfit.of_le (by nlinarith))
  obtain ⟨_, _, _, hr, hs⟩ := framedTriple_iff_realization.mp hch_tr
  refine ⟨⟨hch_s, hsq_s, hr,
   hs⟩, ?_⟩
  unfold computeK0Prog
  exact (Memory.FramedTriple.call_eq hch_tr (Set.empty_subset _)
   (c₂ := 0) hsq_tr).mono (by simp) fun _ _ ⟨h1, h2⟩ => ⟨h1, h2⟩
private structure BlockLvlState where (j found ans : ℕ)
private word_enc_structure encBlockLvlState : BlockLvlState where
  j : wordWords, found : wordWords, ans : wordWords
private instance : WordEncoding BlockLvlState := ⟨3, encBlockLvlState⟩
private def blockLvlStep (q : ℕ × BlockLvlState) : Memory.Prog BlockLvlState := do
  let N := Prod.fst q
  let st := Prod.snd q
  if st.found = 1 then
    pure ⟨st.j + 1, 1, st.ans⟩
  else
    let c ← chooseTenProg st.j
    let k0 ← natSqrtProg c
    let n0 ← powProg (3, 9 * st.j)
    if N ≤ k0 * n0 then pure ⟨st.j + 1, 1, st.j⟩
    else pure ⟨st.j + 1, 0, st.ans⟩
private abbrev BlockLvlStepSafe (w : ℕ) (q : ℕ × BlockLvlState) (s : Memory.State) : Prop :=
  let st := Prod.snd q
  Fits w 9 ∧ Fits w (st.j + 1) ∧ (st.found ≠ 1 →
    let c := (10 * st.j).choose st.j; let k0 := Nat.sqrt c; let n0 := 3 ^ (9 * st.j)
    Fits w (9 * st.j) ∧ ChooseTenProgSafe w st.j s ∧ NatSqrtProgSafe w c s ∧ PowProgSafe w
    (3, 9 * st.j) s ∧ Fits w (k0 * n0) ∧ (Memory.spec 0).clientResult s (chooseTenProg st.j) = c ∧
    (Memory.spec 0).clientState s (chooseTenProg st.j) = s ∧ (Memory.spec 0).clientResult s
    (natSqrtProg c) = k0 ∧ (Memory.spec 0).clientState s (natSqrtProg c) = s ∧
    (Memory.spec 0).clientResult s (powProg (3, 9 * st.j)) = n0 ∧
    (Memory.spec 0).clientState s (powProg (3, 9 * st.j)) = s)
private theorem blockLvlStep_realizes : Realizes .exact blockLvlStep WordEncoding.encode
  WordEncoding.encode BlockLvlStepSafe (fun q _ => 12 * (Prod.snd q).j + 2 * Nat.log 2 ((10 *
  (Prod.snd q).j).choose (Prod.snd q).j) + 20) := by
  unfold blockLvlStep
  realize [chooseTenProg_realizes, natSqrtProg_realizes, powProg_realizes]
  all_goals
    rcases d with ⟨N, st⟩
    rcases h with ⟨h9, hj1, hbr⟩
    dsimp only at *
    by_cases hf : st.found = 1
    · first | contradiction | (simp only [hf, ↓reduceIte] at *; first | fits | omega)
    · obtain ⟨h9j, hch, hsq, hpw, hmul, hr1, hs1, hr2, hs2, hr3, hs3⟩ := hbr hf
      simp only
       [ite_eq_right hf, hr1, hs1, hr2, hs2, hr3, hs3] at *
      first | assumption | fits | omega
/-- Pure-register `chooseBlockLevel N` in `Memory.Prog`. -/
def chooseBlockLevelProg (N : ℕ) : Memory.Prog ℕ := do
  let lg ← natLog2Prog N
  let st ← iterate blockLvlStep N (lg + 2) ⟨0, 0, 1⟩
  pure st.ans
/-- Realization safety for `chooseBlockLevelProg`. -/
def ChooseBlockLevelSafe (w : ℕ) (N : ℕ) (s : Memory.State) : Prop := Fits w 2 ∧ Fits w (Nat.log 2 N
  + 2) ∧ iterationSafe blockLvlStep BlockLvlStepSafe w N (Nat.log 2 N + 2) ⟨0, 0, 1⟩ s
/-- Uniform `Realizes .exact` certificate for `chooseBlockLevelProg`. -/
theorem chooseBlockLevelProg_realizes : Realizes .exact chooseBlockLevelProg WordEncoding.encode
  WordEncoding.encode ChooseBlockLevelSafe (fun N _ => (Nat.log 2 N + 2) * (35 * (Nat.log 2 N + 2) +
  28) + Nat.log 2 N + 4) := by
  have hraw : Realizes .exact chooseBlockLevelProg WordEncoding.encode WordEncoding.encode
      ChooseBlockLevelSafe (fun N s => Nat.log 2 N + 2 + iterationWork blockLvlStep (fun q _ =>
            12 * (Prod.snd q).j + 2 * Nat.log 2 ((10 * (Prod.snd q).j).choose (Prod.snd q).j) + 20)
          N (Nat.log 2 N + 2) ⟨0, 0, 1⟩ s + 2) := by
    unfold chooseBlockLevelProg; realize [realizes_natLog2Prog, blockLvlStep_realizes]; all_goals
      rcases h with ⟨h2, hlg, hit⟩
      have hspec := natLog2Prog_spec 0 d s
      obtain ⟨_, _, _, hst, hres⟩ := Memory.framedTriple_iff.mp hspec
      simp only [hst, hres] at *
      first
      | fits | exact iterationSafe_imp hit (fun _ => rfl) (fun _ _ hs => hs) | omega
  refine hraw.consequence_work (fun _ _ _ _ _ _ h => h) fun _ N s _ _ _ _ => ?_
  have hstep_j : ∀ (m : ℕ) (st : BlockLvlState) (t : Memory.State), st.j + m ≤ Nat.log 2 N + 2 →
      iterationWork blockLvlStep (fun q _ => 12 * (Prod.snd q).j +
            2 * Nat.log 2 ((10 * (Prod.snd q).j).choose (Prod.snd q).j) + 20)
        N m st t ≤ m * (35 * (Nat.log 2 N + 2) + 28) := by
    intro m
    induction m with
    | zero => intro _ _ _; simp [iterationWork]
    | succ m ih =>
      intro st t hle
      simp only [iterationWork]
      have hj_le : st.j ≤ Nat.log 2 N + 2 := (by omega)
      have hlog_ch : Nat.log 2 ((10 * st.j).choose st.j) ≤ 10 * st.j := by
        have hch : (10 * st.j).choose st.j ≤ 2 ^ (10 * st.j) := Nat.choose_le_two_pow _ _
        calc Nat.log 2 ((10 * st.j).choose st.j)
            ≤ Nat.log 2 (2 ^ (10 * st.j)) := Nat.log_mono_right hch
          _ = 10 * st.j := Nat.log_pow (by decide) _
      have hj_nxt : ((Memory.spec 0).clientResult t (blockLvlStep (N, st))).j = st.j + 1 := by
        unfold blockLvlStep
        dsimp only
        split_ifs
        · rfl
        · simp only [StateTransitionSpec.clientResult_bind]
          split_ifs <;> rfl
      have hih := ih ((Memory.spec 0).clientResult t (blockLvlStep (N, st))) ((Memory.spec
       0).clientState t (blockLvlStep (N, st))) (by rw [hj_nxt]; omega)
      rw [Nat.succ_mul]
      nlinarith
  have hb := hstep_j (Nat.log 2 N + 2) ⟨0, 0, 1⟩ s (by simp)
  linarith
private theorem blockLvlStep_bounds {N idx : ℕ} (hN : 2 ≤ N)
    (hle : idx ≤ chooseBlockLevel N) :
    2 ^ (10 * idx) ≤ 1024 * N ∧
    3 ^ (9 * idx) ≤ 4 * 10 ^ 10 * (Nat.log 2 N + 12) * N ^ 2 := by
  obtain ⟨_, h10k, _, _, h10pow⟩ := chooseBlockLevel_spec hN
  constructor
  · have hlog_pow : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ (10 * idx) ≤ 2 ^ (10 + Nat.log 2 N) :=
          Nat.pow_le_pow_right (by decide) (by omega)
      _ = 1024 * 2 ^ (Nat.log 2 N) := by rw [pow_add]; rfl
      _ ≤ 1024 * N := Nat.mul_le_mul_left _ hlog_pow
  · have h3_9 : 3 ^ (9 * idx) ≤ 3 ^ (9 * chooseBlockLevel N) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3_10 : 3 ^ (9 * chooseBlockLevel N) ≤ 10 ^ (10 * chooseBlockLevel N) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide : 3 ^ 9 ≤ 10 ^ 10) _
    calc 3 ^ (9 * idx) ≤ 10 ^ (10 * chooseBlockLevel N) := h3_9.trans h3_10
      _ ≤ 4 * 10 ^ 10 * (10 * chooseBlockLevel N + 1) * N ^ 2 := h10pow
      _ ≤ 4 * 10 ^ 10 * (Nat.log 2 N + 12) * N ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

/-- Exact specification for `chooseBlockLevelProg`: returns `chooseBlockLevel N` for `2 ≤ N`. -/
theorem chooseBlockLevelProg_spec {w : ℕ} {N : ℕ} (hN : 2 ≤ N) (s : Memory.State) (hfit : Fits w (10
  ^ 15 * (Nat.log 2 N + 12) * N ^ 3 + 64)) : ChooseBlockLevelSafe w N s ∧ Memory.FramedTriple w s
  (chooseBlockLevelProg N) 0 ∅ fun r t => r = chooseBlockLevel N ∧ t = s := by
  set kTarget := chooseBlockLevel N
  obtain ⟨hk_pos, h10k, hk_sat, _, _⟩ := chooseBlockLevel_spec hN
  have hlog_le : Nat.log 2 N ≤ N := Nat.log_le_self 2 N
  have hN3_ge : 8 ≤ N ^ 3 := by nlinarith
  have hlin_N : Nat.log 2 N + 12 ≤ 10 ^ 15 * (Nat.log 2 N + 12) * N ^ 3 := by nlinarith
  have hloop := Memory.FramedTriple.iterate (body := blockLvlStep) (safe := BlockLvlStepSafe)
    (w := w) (d := N) (c := 0) (n := Nat.log 2 N + 2) (a₀ := ⟨0, 0, 1⟩) (s := s) (S := ∅)
    (Q := fun st t => st.ans = kTarget ∧ t = s)
    (fun idx st t => t = s ∧ st.j = idx ∧ (if idx ≤ kTarget then st.found = 0 ∧ st.ans = 1
       else st.found = 1 ∧ st.ans = kTarget))
    ⟨rfl, rfl, by simp [Nat.zero_le kTarget]⟩
    (fun idx hidx st t ⟨ht, hj, hinv⟩ _ => by
      subst t
      by_cases hle : idx ≤ kTarget
      · rw [ite_eq_left hle] at hinv
        obtain ⟨hf0, hans1⟩ := hinv
        obtain ⟨h2_direct, h3_direct⟩ := blockLvlStep_bounds hN hle
        obtain ⟨hch_s, hch_tr⟩ := chooseTenProg_spec idx s (hfit.of_le (by
          have h1 : 10 * idx + 1 ≤ Nat.log 2 N + 12 := by omega
          have h2 : (10 * idx + 1) * 2 ^ (10 * idx) ≤ (Nat.log 2 N + 12) * (1024 * N) :=
            Nat.mul_le_mul h1 h2_direct
          nlinarith))
        have hch_le : (10 * idx).choose idx ≤ 1024 * N := (Nat.choose_le_two_pow _ _).trans
          h2_direct
        obtain ⟨hsq_s, hsq_tr⟩ := natSqrtProg_spec ((10 * idx).choose idx) s (hfit.of_le
          (by nlinarith))
        obtain ⟨hpw_s, hpw_tr⟩ := powProg_spec 3 (9 * idx) s (hfit.of_le (by nlinarith))
        have hk0n0_eq : Nat.sqrt ((10 * idx).choose idx) * 3 ^ (9 * idx) =
            bandSize (10 * idx) idx := by
          dsimp only [bandSize, K0, K, N0]; rw [show 10 * idx - idx = 9 * idx by omega]
        have hk0n0_le : Nat.sqrt ((10 * idx).choose idx) * 3 ^ (9 * idx) ≤
            1024 * N * (4 * 10 ^ 10 * (Nat.log 2 N + 12) * N ^ 2) :=
          Nat.mul_le_mul ((Nat.sqrt_le_self _).trans hch_le) h3_direct
        obtain ⟨_, _, _, hch_res, hch_st⟩ := framedTriple_iff_realization.mp hch_tr
        obtain ⟨_, _, _, hsq_res, hsq_st⟩ := framedTriple_iff_realization.mp hsq_tr
        obtain ⟨_, _, _, hpw_res, hpw_st⟩ := framedTriple_iff_realization.mp hpw_tr
        refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; rw [hj]; omega), fun _ => by
          dsimp only; rw [hj]
          exact ⟨hfit.of_le (by nlinarith), hch_s, hsq_s, hpw_s, hfit.of_le (by nlinarith),
            hch_res, hch_st, hsq_res, hsq_st, hpw_res, hpw_st⟩⟩, ?_⟩
        unfold blockLvlStep; dsimp only
        rw [hj, ite_eq_right (by omega : ¬st.found = 1)]
        refine (Memory.FramedTriple.call_eq hch_tr (Set.empty_subset _) (c₂ := 0)
          (Memory.FramedTriple.call_eq hsq_tr (Set.empty_subset _) (c₂ := 0)
          (Memory.FramedTriple.call_eq hpw_tr (Set.empty_subset _) (c₂ := 0) ?_))).mono
          (by simp) fun _ _ => id
        rw [hk0n0_eq]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [ite_eq_left hk_sat]
          exact Memory.FramedTriple.pure ⟨rfl, rfl, by simp⟩
        · rw [ite_eq_right (not_le.mpr (chooseBlockLevel_minimal hN hlt))]
          exact Memory.FramedTriple.pure ⟨rfl, rfl,
            by rw [ite_eq_left (Nat.succ_le_of_lt hlt)]; exact ⟨rfl, hans1⟩⟩
      · rw [ite_eq_right hle] at hinv
        obtain ⟨hf1, hans⟩ := hinv
        refine ⟨⟨hfit.of_le (by omega),
          hfit.of_le (by dsimp only; rw [hj]; omega), fun hne => absurd hf1 hne⟩, ?_⟩
        unfold blockLvlStep; dsimp only
        rw [ite_eq_left hf1, hj]
        exact Memory.FramedTriple.pure ⟨rfl, rfl, by
          rw [ite_eq_right (by omega : ¬idx + 1 ≤ kTarget)]
          exact ⟨rfl, hans⟩⟩)
    (fun st t ⟨ht, _, hinv⟩ _ => by
      rw [ite_eq_right (by omega : ¬Nat.log 2 N + 2 ≤ kTarget)] at hinv
      exact ⟨hinv.2, ht⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega), hsafe⟩, ?_⟩
  unfold chooseBlockLevelProg
  have htr0 := htr.mono (c' := 0) (by simp) fun _ _ => id
  refine (Memory.FramedTriple.call_eq ((natLog2Prog_spec w N s).mono le_rfl fun r t' ⟨ht', hr⟩ =>
    ⟨hr, ht'⟩) (Set.empty_subset _) (c₂ := 0) (Memory.FramedTriple.call htr0 subset_rfl
    fun _ _ h _ => Memory.FramedTriple.pure (c := 0) h)).mono (by simp) fun _ _ => id
private def threePowStep (q : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let target := (Prod.fst q)
  let
  t := (Prod.fst (Prod.snd q))
  let p3 := (Prod.snd (Prod.snd q))
  if 2 * p3 < target then pure (t +
  1, 3 * p3) else pure (t, p3)
private abbrev ThreePowStepSafe (w : ℕ) (q : ℕ × (ℕ × ℕ)) (_ : Memory.State) : Prop := let t :=
  (Prod.fst (Prod.snd q)); let p3 := (Prod.snd (Prod.snd q)); Fits w 3 ∧ Fits w (t + 1) ∧ Fits w (3
  * p3)
private theorem threePowStep_realizes : Realizes .exact threePowStep WordEncoding.encode
  WordEncoding.encode ThreePowStepSafe (fun _ _ => 0) := by
  unfold threePowStep
  realize
  all_goals
    rcases d with ⟨target, ⟨t, p3⟩⟩
    rcases h with ⟨h3, ht1, h3p⟩
    dsimp only at *
    fits
/-- Pure-register search returning `(t, 3 ^ t)` with `target ≤ 2 * 3 ^ t ≤ 3 * target`. -/
def findThreePowProg (target : ℕ) : Memory.Prog (ℕ × ℕ) := do
  let lg ← natLog2Prog target
  iterate threePowStep target (lg + 2) (0, 1)
/-- Realization safety for `findThreePowProg`. -/
def FindThreePowSafe (w : ℕ) (target : ℕ) (s : Memory.State) : Prop := Fits w 3 ∧ Fits w (Nat.log 2
  target + 2) ∧ iterationSafe threePowStep ThreePowStepSafe w target (Nat.log 2 target + 2) (0, 1) s
/-- Uniform `Realizes .exact` certificate for `findThreePowProg`. -/
theorem findThreePowProg_realizes : Realizes .exact findThreePowProg WordEncoding.encode
  WordEncoding.encode FindThreePowSafe (fun target _ => 2 * Nat.log 2 target + 10) := by
  unfold findThreePowProg; realize [realizes_natLog2Prog, threePowStep_realizes]; all_goals
    rcases h with ⟨h3, hlg, hit⟩
    obtain ⟨hst, hres⟩ := natLog2_client_eq d s
    simp only [hst, hres] at *
    first
    | fits | exact iterationSafe_imp hit (fun _ => rfl) (fun _ _ hs => hs)
    | (simp only [iterationWork_zero]; omega)
/-- Exact specification for `findThreePowProg`: `target ≤ 2 * 3 ^ t ≤ 3 * target`. -/
theorem findThreePowProg_spec {w : ℕ} {target : ℕ} (htgt : 1 ≤ target) (s : Memory.State) (hfit :
  Fits w (9 * target + 16)) : FindThreePowSafe w target s ∧ Memory.FramedTriple w s
  (findThreePowProg target) 0 ∅ fun res t' => t' = s ∧ Prod.snd res = 3 ^ Prod.fst res ∧ target ≤ 2
  * Prod.snd res ∧ 2 * Prod.snd res ≤ 3 * target := by
  have hlog_le : Nat.log 2 target ≤ target := Nat.log_le_self 2 target
  have hloop := Memory.FramedTriple.iterate (body := threePowStep) (safe := ThreePowStepSafe)
    (w := w) (d := target) (c := 0) (n := Nat.log 2 target + 2) (a₀ := (0, 1)) (s := s) (S := ∅)
    (Q := fun res t' => t' = s ∧ Prod.snd res = 3 ^ Prod.fst res ∧
      target ≤ 2 * Prod.snd res ∧ 2 * Prod.snd res ≤ 3 * target)
    (fun j st t' => t' = s ∧ Prod.fst st ≤ j ∧ Prod.snd st = 3 ^ Prod.fst st ∧
      2 * Prod.snd st ≤ 3 * target ∧ (2 * Prod.snd st < target → Prod.fst st = j))
    ⟨rfl, le_rfl, by simp, by omega, fun _ => rfl⟩
    (fun j hj st t' ⟨ht', hle_j, hp3, hbound, hprog⟩ _ => by
      subst t'
      obtain ⟨t, p3⟩ := st
      dsimp only at hle_j hp3 hbound hprog ⊢
      refine ⟨⟨hfit.of_le
       (by omega), hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega)⟩, ?_⟩
      unfold threePowStep
      dsimp only
      by_cases hlt : 2 * p3 < target
      · rw [ite_eq_left hlt]
        have htj : t = j := hprog hlt
        exact Memory.FramedTriple.pure
         ⟨rfl, (by omega), (by rw [hp3, pow_succ]; ring), (by omega), fun _ => by omega⟩
      · rw [ite_eq_right hlt]
        exact Memory.FramedTriple.pure ⟨rfl, by omega, hp3, hbound, fun h => absurd h hlt⟩)
    (fun st t' ⟨ht', _, hp3, hbound, hprog⟩ _ => by
      refine ⟨ht', hp3, ?_, hbound⟩
      by_contra hlt
      have hlt' : 2 * Prod.snd st < target :=
        not_le.mp hlt
      have heq := hprog hlt'
      have hpow2 : target < 2 ^ (Nat.log 2 target + 2) :=
        lt_trans (Nat.lt_pow_succ_log_self (by decide) target) (Nat.pow_lt_pow_right (by decide)
        (by omega))
      have h2le3 : 2 ^ (Nat.log 2 target + 2) ≤ 3 ^ (Nat.log 2 target + 2) :=
        Nat.pow_le_pow_left (by decide) _
      rw [hp3, heq] at hlt'
      omega)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega), hsafe⟩, ?_⟩
  unfold findThreePowProg
  have htr0 := htr.mono (c' := 0) (by simp) fun _ _ => id
  refine
   (Memory.FramedTriple.call_eq ((natLog2Prog_spec w target s).mono le_rfl fun r t' ⟨ht', hr⟩ =>
   ⟨hr, ht'⟩) (Set.empty_subset _) (c₂ := 0) htr0).mono (by simp) fun _ _ => id
private structure PairOrthArgs where
  aBase : ℕ
  bBase : ℕ
  d : ℕ
private word_enc_structure encPairOrthArgs : PairOrthArgs where
  aBase : wordWords, bBase : wordWords, d : wordWords
private instance : WordEncoding PairOrthArgs := ⟨3, encPairOrthArgs⟩
private def pairOrthStep (q : PairOrthArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := Prod.fst q
  let j := Prod.fst (Prod.snd q)
  let ok := Prod.snd (Prod.snd q)
  let u ← Memory.read (p.aBase + j)
  let v ← Memory.read (p.bBase + j)
  if u * v = 0 then pure (j + 1, ok) else pure (j + 1, 0)
private abbrev PairOrthStepSafe (w : ℕ) (q : PairOrthArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let p := (Prod.fst q)
  let j := (Prod.fst (Prod.snd q))
  Fits w (p.aBase + j) ∧ Fits w (p.bBase +
  j) ∧ Fits w (j + 1) ∧ Fits w (s.mem (p.aBase + j) * s.mem (p.bBase + j))
private theorem pairOrthStep_realizes : Realizes .exact pairOrthStep WordEncoding.encode
  WordEncoding.encode PairOrthStepSafe (fun _ _ => 0) := by
  unfold pairOrthStep; realize; all_goals
    rcases d with ⟨p, ⟨j, ok⟩⟩
    rcases h with ⟨ha, hb, hj1, hmul⟩
    dsimp only at *
    first
    | exact ha | exact hb | exact hj1 | exact hmul
private def pairOrthProg (p : PairOrthArgs) : Memory.Prog ℕ := do
  let res ← iterate pairOrthStep p p.d (0, 1)
  pure (Prod.snd res)
private def PairOrthSafe (w : ℕ) (p : PairOrthArgs) (s : Memory.State) : Prop := Fits w 1 ∧
  iterationSafe pairOrthStep PairOrthStepSafe w p p.d (0, 1) s
private theorem pairOrthProg_realizes : Realizes .exact pairOrthProg WordEncoding.encode
  WordEncoding.encode PairOrthSafe (fun _ _ => 0) := by
  unfold pairOrthProg
  realize [pairOrthStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
private theorem pairOrthProg_spec {w : ℕ} (p : PairOrthArgs) (vecA vecB : Cslib.BitString p.d) (s :
  Memory.State) (hfrA : p.aBase + p.d ≤ s.frontier) (hfrB : p.bBase + p.d ≤ s.frontier) (hmemA : ∀ j
  : Fin p.d, s.mem (p.aBase + j.val) = (vecA j).toNat) (hmemB : ∀ j : Fin p.d, s.mem (p.bBase +
  j.val) = (vecB j).toNat) (hfit : Fits w (s.frontier + p.d + 4)) : PairOrthSafe w p s ∧
  Memory.FramedTriple w s (pairOrthProg p) (2 * p.d) ∅ fun r t => r = (if isOrthogonal vecA vecB
  then 1 else 0) ∧ t = s := by
  have hloop := Memory.FramedTriple.iterate (body := pairOrthStep) (safe := PairOrthStepSafe)
    (w := w) (d := p) (c := 2) (n := p.d) (a₀ := (0, 1)) (s := s) (S := ∅)
    (Q := fun res t => Prod.snd res = (if isOrthogonal vecA vecB then 1 else 0) ∧ t = s)
    (fun k st t => t = s ∧ Prod.fst st = k ∧
      Prod.snd st = (if ∀ j : Fin p.d, j.val < k → !(vecA j && vecB j) = true then 1 else 0))
    ⟨rfl, rfl, by simp⟩
    (fun k hk st t ⟨ht, hfk, hsk⟩ _ => by
      subst t
      let jFin : Fin p.d := ⟨k, hk⟩
      have hu : s.mem (p.aBase + k) = (vecA jFin).toNat :=
       hmemA jFin
      have hv : s.mem (p.bBase + k) = (vecB jFin).toNat := hmemB jFin
      have hmul_le :
       s.mem (p.aBase + k) * s.mem (p.bBase + k) ≤ 1 :=
       (by rw [hu, hv]; cases vecA jFin <;> cases vecB jFin <;> decide)
      refine ⟨⟨hfit.of_le
       (by dsimp only; rw [hfk]; omega), hfit.of_le (by dsimp only; rw [hfk]; omega), hfit.of_le
       (by dsimp only; rw [hfk]; omega), hfit.of_le (by dsimp only; rw [hfk]; omega)⟩, ?_⟩
      unfold
       pairOrthStep
      dsimp only
      rw [hfk]
      refine (Memory.FramedTriple.read_bind (by omega) (c := 1)
       (Memory.FramedTriple.read_bind (by omega) (c := 0) ?_)).mono (by omega) fun _ _ => id
      rw
       [hu, hv]
      have hmul0_iff : ((vecA jFin).toNat * (vecB jFin).toNat = 0) ↔
          !(vecA jFin && vecB jFin) = true := by
        cases vecA jFin <;> cases vecB jFin <;> decide
      by_cases h0 : (vecA jFin).toNat * (vecB jFin).toNat = 0
      · rw [ite_eq_left h0]
        refine Memory.FramedTriple.pure ⟨rfl, rfl, ?_⟩
        rw [hsk]
        have hiff : (∀ j : Fin p.d, j.val < k → !(vecA j && vecB j) = true) ↔
            (∀ j : Fin p.d, j.val < k + 1 → !(vecA j && vecB j) = true) := by
          constructor
          · intro h j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact h j hlt
            · have hjeq : j = jFin := Fin.ext heq
              rw [hjeq]
              exact hmul0_iff.mp h0
          · intro h j hj
            exact h j (by omega)
        simp only [hiff]
      · rw [ite_eq_right h0]
        refine Memory.FramedTriple.pure ⟨rfl, rfl, ?_⟩
        have hnot : ¬(∀ j :
         Fin p.d, j.val < k + 1 → !(vecA j && vecB j) = true) :=
         (by intro hall; exact h0 (hmul0_iff.mpr (hall jFin (Nat.lt_succ_self k))))
        rw [ite_eq_right hnot])
    (fun st t ⟨ht, _, hsk⟩ _ => by
      refine ⟨?_, ht⟩
      rw [hsk]
      have hiff : (∀ j : Fin p.d, j.val < p.d → !(vecA j && vecB j) =
       true) ↔ isOrthogonal vecA vecB = true := (by
       simp only [isOrthogonal, decide_eq_true_eq]; exact ⟨fun h j => h j j.isLt, fun h j _ => h j⟩)
      by_cases ho : isOrthogonal vecA vecB = true
      · rw [ite_eq_left ho, ite_eq_left (hiff.mpr ho)]
      · rw [ite_eq_right ho, ite_eq_right (mt hiff.mp ho)])
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨⟨hfit.of_le (by omega), hsafe⟩, ?_⟩
  unfold pairOrthProg
  refine (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ => Memory.FramedTriple.pure (c := 0)
   h).mono (by omega) fun _ _ => id
/-- Arguments for scanning one query vector against `n` database vectors of dimension `d`. -/
structure RowScanArgs where
  /-- Base address of query `d`-bit vector. -/
  aBase : ℕ
  /-- Base address of `n × d` row-major database bits. -/
  rightBase : ℕ
  /-- Number of database vectors `n`. -/
  n : ℕ
  /-- Dimension `d`. -/
  d : ℕ
/-- Word-level encoding of `RowScanArgs`. -/
word_enc_structure encRowScanArgs : RowScanArgs where
  aBase : wordWords, rightBase : wordWords, n : wordWords, d : wordWords
instance : WordEncoding RowScanArgs := ⟨4, encRowScanArgs⟩
private def rowCountStep (q : RowScanArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let r := Prod.fst q
  let j := Prod.fst (Prod.snd q)
  let cnt := Prod.snd (Prod.snd q)
  let hit ← pairOrthProg ⟨r.aBase, r.rightBase + j * r.d, r.d⟩
  pure (j + 1, cnt + hit)
private abbrev RowCountStepSafe (w : ℕ) (q : RowScanArgs × (ℕ × ℕ)) (s : Memory.State) : Prop := let
  r := (Prod.fst q)
  let j := (Prod.fst (Prod.snd q))
  let cnt := (Prod.snd (Prod.snd q))
  let sub :
  PairOrthArgs := (⟨r.aBase, r.rightBase + j * r.d, r.d⟩)
  Fits w (r.rightBase + j * r.d) ∧
  PairOrthSafe w sub s ∧ Fits w (j + 1) ∧ Fits w (cnt + (Memory.spec 0).clientResult s (pairOrthProg
  sub))
private theorem rowCountStep_realizes : Realizes .exact rowCountStep WordEncoding.encode
  WordEncoding.encode RowCountStepSafe (fun _ _ => 0) := by
  unfold rowCountStep; realize [pairOrthProg_realizes]; all_goals
    rcases d with ⟨r, ⟨j, cnt⟩⟩
    rcases h with ⟨hb, hpo, hj1, hcnt⟩
    dsimp only at *
    first
    | exact hb | exact hpo | exact hj1 | exact hcnt
private def rowCountProg (r : RowScanArgs) : Memory.Prog ℕ := do
  let res ← iterate rowCountStep r r.n (0, 0)
  pure (Prod.snd res)
private def RowCountSafe (w : ℕ) (r : RowScanArgs) (s : Memory.State) : Prop := iterationSafe
  rowCountStep RowCountStepSafe w r r.n (0, 0) s
private theorem rowCountProg_realizes : Realizes .exact rowCountProg WordEncoding.encode
  WordEncoding.encode RowCountSafe (fun r _ => r.n + 1) := by
  unfold rowCountProg
  realize [rowCountStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · simp only [iterationWork_zero]
    omega
private theorem rowCountProg_spec {w : ℕ} (r : RowScanArgs) (vecA : Cslib.BitString r.d) (rightVecs
  : Vector (Cslib.BitString r.d) r.n) (s : Memory.State) (hfrA : r.aBase + r.d ≤ s.frontier) (hfrR :
  r.rightBase + r.n * r.d ≤ s.frontier) (hmemA : ∀ coord : Fin r.d, s.mem (r.aBase + coord.val) =
  (vecA coord).toNat) (hmemR : ∀ (j : Fin r.n) (coord : Fin r.d), s.mem (r.rightBase + (j.val * r.d
  + coord.val)) = (rightVecs[j.val] coord).toNat) (hfit : Fits w (s.frontier + r.n + r.d + 8)) :
  RowCountSafe w r s ∧ Memory.FramedTriple w s (rowCountProg r) (2 * r.n * r.d) ∅ fun cnt t => cnt =
  (∑ j : Fin r.n, if isOrthogonal vecA rightVecs[j.val] then 1 else 0) ∧ t = s := by
  have hloop := Memory.FramedTriple.iterate (body := rowCountStep) (safe := RowCountStepSafe)
    (w := w) (d := r) (c := 2 * r.d) (n := r.n) (a₀ := (0, 0)) (s := s) (S := ∅)
    (Q := fun res t =>
      Prod.snd res = (∑ j : Fin r.n, if isOrthogonal vecA rightVecs[j.val] then 1 else 0) ∧ t = s)
    (fun k st t => t = s ∧ Prod.fst st = k ∧ Prod.snd st = ∑ j ∈ Finset.range k,
        if hj : j < r.n then (if isOrthogonal vecA rightVecs[j] then 1 else 0) else 0)
    ⟨rfl, rfl, by simp⟩
    (fun k hk st t ⟨ht, hfk, hsk⟩ _ => by
      subst t
      let sub : PairOrthArgs := ⟨r.aBase, r.rightBase + k * r.d, r.d⟩
      have hk1 : (k + 1) *
       r.d ≤ r.n * r.d := Nat.mul_le_mul_right r.d hk
      obtain ⟨hpo_s, hpo_tr⟩ := pairOrthProg_spec sub vecA rightVecs[k] s hfrA
       (by dsimp only [sub]; nlinarith) hmemA (fun coord=>
       (by dsimp only [sub]; rw [Nat.add_assoc]; exact hmemR ⟨k, hk⟩ coord)) (hfit.of_le
       (by dsimp only [sub]; omega))
      obtain ⟨_, _, _, hpo_res, _⟩ := framedTriple_iff_realization.mp hpo_tr
      have hcnt_le : Prod.snd st ≤ k := by
        rw [hsk]
        calc _ ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ => by
                split_ifs <;> omega
          _ = k := by simp
      have hhit_le : (if isOrthogonal vecA rightVecs[k] then 1 else 0) ≤ 1 :=
       (by split_ifs <;> decide)
      refine ⟨⟨hfit.of_le (by dsimp only; rw [hfk]; nlinarith),
       (by dsimp only; rw [hfk]; exact hpo_s), hfit.of_le (by dsimp only; rw [hfk]; omega),
       (by dsimp only; rw [hfk, hpo_res]; exact hfit.of_le (by omega))⟩, ?_⟩
      unfold rowCountStep
      dsimp only
      rw [hfk]
      refine (Memory.FramedTriple.call_eq hpo_tr (Set.empty_subset _) (c₂ :=
       0) ?_).mono (by dsimp only [sub]; omega) fun _ _ => id
      refine Memory.FramedTriple.pure ⟨rfl,
       rfl, ?_⟩
      rw [hsk, Finset.sum_range_succ, dite_eq_left hk])
    (fun st t ⟨ht, _, hsk⟩ _ => by
      refine ⟨?_, ht⟩
      rw [hsk]
      symm
      refine Finset.sum_bij (fun (j : Fin r.n) _ => j.val) (fun j
        _ => Finset.mem_range.mpr j.isLt) (fun _ _ _ _ h => Fin.ext h) (fun b hb => ⟨⟨b,
        Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩) (fun j _ => by rw [dite_eq_left j.isLt]))
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨hsafe, ?_⟩
  unfold rowCountProg
  refine
   (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ => Memory.FramedTriple.pure (c := 0) h).mono
   (by ring_nf; omega) fun _ _ => id
/-- Arguments for `bruteForceOVProg`. -/
structure BruteOVArgs where
  /-- Base address of `n × d` row-major query bits. -/
  leftBase : ℕ
  /-- Base address of `n × d` row-major database bits. -/
  rightBase : ℕ
  /-- Header address for length-prefixed output list (`n + 1` cells). -/
  outHeader : ℕ
  /-- Vector count `n`. -/
  n : ℕ
  /-- Dimension `d`. -/
  d : ℕ
/-- Word-level encoding of `BruteOVArgs`. -/
word_enc_structure encBruteOVArgs : BruteOVArgs where
  leftBase : wordWords, rightBase : wordWords, outHeader : wordWords, n : wordWords, d : wordWords
instance : WordEncoding BruteOVArgs := ⟨5, encBruteOVArgs⟩
private def bruteOVStep (q : BruteOVArgs × ℕ) : Memory.Prog ℕ := do
  let b := (Prod.fst q)
  let i := (Prod.snd q)
  let cnt ← (rowCountProg ⟨b.leftBase + i * b.d,
   b.rightBase, b.n, b.d⟩)
  Memory.write (b.outHeader + 1 + i) cnt
  pure (i + 1)
private abbrev BruteOVStepSafe (w : ℕ) (q : BruteOVArgs × ℕ) (s : Memory.State) : Prop := let b :=
  (Prod.fst q); let i := (Prod.snd q); let sub : RowScanArgs := (⟨b.leftBase + i * b.d, b.rightBase,
  b.n, b.d⟩)
  Fits w 1 ∧ Fits w (b.leftBase + i * b.d) ∧ RowCountSafe w sub s ∧ Fits w (b.outHeader
  + 1 + i) ∧ Fits w (i + 1) ∧ (Memory.spec 0).clientState s (rowCountProg sub) = s
private theorem bruteOVStep_realizes : Realizes .exact bruteOVStep WordEncoding.encode
  WordEncoding.encode BruteOVStepSafe (fun q _ => (Prod.fst q).n + 1) := by
  unfold bruteOVStep; realize [rowCountProg_realizes]; all_goals
    rcases d with ⟨b, i⟩
    rcases h with ⟨h1, hlb, hrc, hout, hi1, hst⟩
    dsimp only at *
    simp only
     [hst] at *
    first
    | fits | omega
/-- Brute-force `#OV` writing length-prefixed `I.perQueryCounts` at `outHeader`. -/
def bruteForceOVProg (b : BruteOVArgs) : Memory.Prog Unit := do
  Memory.write b.outHeader b.n
  let _ ← iterate bruteOVStep b b.n 0
  pure ()
/-- Realization safety for `bruteForceOVProg`. -/
def BruteForceOVSafe (w : ℕ) (b : BruteOVArgs) (s : Memory.State) : Prop := iterationSafe
  bruteOVStep BruteOVStepSafe w b b.n 0 ⟨Function.update s.mem b.outHeader b.n, s.frontier⟩
/-- Uniform `Realizes .exact` certificate for `bruteForceOVProg`. -/
theorem bruteForceOVProg_realizes : Realizes .exact bruteForceOVProg WordEncoding.encode
  WordEncoding.encode BruteForceOVSafe (fun b _ => b.n * (b.n + 2)) := by
  unfold bruteForceOVProg
  realize [bruteOVStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · rw [iterationWork_fst (f := fun b : BruteOVArgs => b.n + 1)]
private theorem bruteOV_update_grid_ne {n d base out val : ℕ} {mem : ℕ → ℕ}
    (hdisj : base + n * d ≤ out) (i : Fin n) (coord : Fin d) :
    Function.update mem out val (base + (i.val * d + coord.val)) =
      mem (base + (i.val * d + coord.val)) := by
  have hlt : i.val * d + coord.val < n * d :=
    calc i.val * d + coord.val < (i.val + 1) * d := by nlinarith [coord.isLt]
      _ ≤ n * d := Nat.mul_le_mul_right _ i.isLt
  rw [Function.update_of_ne (by omega)]

private theorem bruteOV_row_sum_eq (I : ChanOVInstance) {n' d' k : ℕ} (hn : n' = I.n)
    (hd : d' = I.d) (hk' : k < I.n) :
    (∑ j : Fin n', if isOrthogonal (fun c : Fin d' => I.left[k] (c.cast hd))
        ((Vector.ofFn fun j' : Fin n' => fun c : Fin d' =>
          I.right[(j'.cast hn).val] (c.cast hd))[j.val]) then 1 else 0) =
      ∑ j : Fin I.n, if isOrthogonal I.left[k] I.right[j.val] then 1 else 0 := by
  rw [← Equiv.sum_comp (finCongr hn)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Vector.getElem_ofFn, finCongr_apply]
  have horth : isOrthogonal (fun c : Fin d' => I.left[k] (c.cast hd))
      (fun c : Fin d' => I.right[(j.cast hn).val] (c.cast hd)) =
      isOrthogonal I.left[k] I.right[(j.cast hn).val] := by
    rw [Bool.eq_iff_iff, isOrthogonal_eq_true_iff, isOrthogonal_eq_true_iff]
    exact ⟨fun h c => h (c.cast hd.symm), fun h c => h (c.cast hd)⟩
  rw [horth]

/-- Exact specification for `bruteForceOVProg`: writes `I.perQueryCounts` to `b.outHeader`. -/
theorem bruteForceOVProg_spec {w : ℕ} (b : BruteOVArgs) (I : ChanOVInstance) (s : Memory.State) (hn
  : b.n = I.n) (hd : b.d = I.d) (hdisjL : b.leftBase + I.n * I.d ≤ b.outHeader) (hdisjR :
  b.rightBase + I.n * I.d ≤ b.outHeader) (hfr : b.outHeader + 1 + I.n ≤ s.frontier) (hmemL : ∀ (i :
  Fin I.n) (coord : Fin I.d), s.mem (b.leftBase + (i.val * I.d + coord.val)) = (I.left[i.val]
  coord).toNat) (hmemR : ∀ (j : Fin I.n) (coord : Fin I.d), s.mem (b.rightBase + (j.val * I.d +
  coord.val)) = (I.right[j.val] coord).toNat) (hfit : Fits w (s.frontier + I.n + I.d + 8)) :
  BruteForceOVSafe w b s ∧ Memory.FramedTriple w s (bruteForceOVProg b) (2 * I.n * I.n * I.d + I.n +
  1) (Set.Ico b.outHeader (b.outHeader + 1 + I.n)) fun _ t => t.frontier = s.frontier ∧ outputList
  t.mem b.outHeader = I.perQueryCounts := by
  let S : Set ℕ := Set.Ico b.outHeader (b.outHeader + 1 + I.n)
  let s0 : Memory.State := ⟨Function.update s.mem b.outHeader b.n, s.frontier⟩
  have hs0_L : ∀ (i : Fin I.n) (c : Fin I.d),
      s0.mem (b.leftBase + (i.val * I.d + c.val)) = (I.left[i.val] c).toNat := fun i c =>
    (bruteOV_update_grid_ne hdisjL i c).trans (hmemL i c)
  have hs0_R : ∀ (j : Fin I.n) (c : Fin I.d),
      s0.mem (b.rightBase + (j.val * I.d + c.val)) = (I.right[j.val] c).toNat := fun j c =>
    (bruteOV_update_grid_ne hdisjR j c).trans (hmemR j c)
  have hloop := Memory.FramedTriple.iterate (body := bruteOVStep) (safe := BruteOVStepSafe)
    (w := w) (d := b) (c := 2 * I.n * I.d + 1) (n := b.n) (a₀ := 0) (s := s0) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧ t.mem b.outHeader = I.n ∧
      ∀ i : Fin I.n, t.mem (b.outHeader + 1 + i.val) =
        ∑ j : Fin I.n, if isOrthogonal I.left[i.val] I.right[j.val] then 1 else 0)
    (fun k idx t => t.frontier = s.frontier ∧ idx = k ∧ t.mem b.outHeader = I.n ∧
      ∀ i : Fin I.n, i.val < k → t.mem (b.outHeader + 1 + i.val) =
        ∑ j : Fin I.n, if isOrthogonal I.left[i.val] I.right[j.val] then 1 else 0)
    ⟨rfl, rfl, by change Function.update s.mem b.outHeader b.n b.outHeader = I.n; simp [hn],
      fun _ h => by omega⟩
    (fun k hk idx t ⟨htfr, hidx, hhdr, hdone⟩ ⟨_, hframe⟩ => by
      subst idx
      have hk' : k < I.n := hn ▸ hk
      let sub : RowScanArgs := ⟨b.leftBase + k * b.d, b.rightBase, b.n, b.d⟩
      have hk1 : (k + 1) * I.d ≤ I.n * I.d := Nat.mul_le_mul_right I.d hk'
      have ht_L : ∀ coord : Fin sub.d, t.mem (sub.aBase + coord.val) =
          (I.left[k] (coord.cast hd)).toNat := fun coord => by
        set cv := coord.val
        have hc : cv < I.d := by have := coord.isLt; dsimp only [sub] at this; omega
        have hlt : k * I.d + cv < I.n * I.d := by nlinarith
        have haddr : sub.aBase + cv = b.leftBase + (k * I.d + cv) := by
          dsimp only [sub]; rw [hd, Nat.add_assoc]
        rw [haddr, hframe _ (by dsimp only [s0]; omega) (by simp [S]; omega)]
        exact hs0_L ⟨k, hk'⟩ (coord.cast hd)
      have ht_R : ∀ (j : Fin sub.n) (coord : Fin sub.d),
          t.mem (sub.rightBase + (j.val * sub.d + coord.val)) =
            ((Vector.ofFn fun j' : Fin sub.n => fun c : Fin sub.d =>
              I.right[(j'.cast hn).val] (c.cast hd))[j.val] coord).toNat := fun j coord => by
        set jv := j.val; set cv := coord.val
        have hj' : jv < I.n := by have := j.isLt; dsimp only [sub] at this; omega
        have hc' : cv < I.d := by have := coord.isLt; dsimp only [sub] at this; omega
        have hlt : jv * I.d + cv < I.n * I.d :=
          calc jv * I.d + cv < (jv + 1) * I.d := by nlinarith
            _ ≤ I.n * I.d := Nat.mul_le_mul_right _ hj'
        have haddr : sub.rightBase + (jv * sub.d + cv) =
            b.rightBase + (jv * I.d + cv) := by dsimp only [sub]; rw [hd]
        rw [haddr, hframe _ (by dsimp only [s0]; omega) (by simp [S]; omega), Vector.getElem_ofFn]
        exact hs0_R ⟨jv, hj'⟩ (coord.cast hd)
      obtain ⟨hrc_s, hrc_tr⟩ := rowCountProg_spec sub (fun c => I.left[k] (c.cast hd)) (Vector.ofFn
        fun j' : Fin sub.n => fun c : Fin sub.d => I.right[(j'.cast hn).val] (c.cast hd)) t
        (by dsimp only [sub]; rw [hd, htfr]; nlinarith)
        (by dsimp only [sub]; rw [hn, hd, htfr]; omega) ht_L ht_R (hfit.of_le
        (by dsimp only [sub]; rw [hn, hd, htfr]))
      obtain ⟨_, _, _, _, hrc_st⟩ := framedTriple_iff_realization.mp hrc_tr
      have hcnt_le_n : (∑ j : Fin I.n,
          if isOrthogonal I.left[k] I.right[j.val] then 1 else 0) ≤ I.n := by
        calc _ ≤ ∑ _j : Fin I.n, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> decide
          _ = I.n := by simp
      refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; rw [hd]; nlinarith), hrc_s,
        hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega), hrc_st⟩, ?_⟩
      unfold bruteOVStep; dsimp only
      refine (Memory.FramedTriple.call_eq hrc_tr (Set.empty_subset S) (c₂ := 1) ?_).mono
        (by dsimp only [sub]; rw [hn, hd]) fun _ _ => id
      rw [bruteOV_row_sum_eq I hn hd hk']
      refine (Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (k + 1)) (by omega)
        (hfit.of_le (by omega)) (show b.outHeader + 1 + k ∈ S from ⟨by omega, by omega⟩)
        (Memory.FramedTriple.pure (c := 0) ?_)).mono (by omega) fun _ _ => id
      refine ⟨htfr, rfl, ?_, fun i hi => ?_⟩
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hhdr
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [Function.update_of_ne (by omega)]; exact hdone i hlt
        · rw [Function.update_self])
    (fun _ t ⟨htfr, _, hhdr, hdone⟩ _ =>
      ⟨htfr, hhdr, fun i => hdone i (by rw [hn]; exact i.isLt)⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨hsafe, ?_⟩
  unfold bruteForceOVProg
  refine (Memory.FramedTriple.write_bind_of_mem (k := fun _ => do
      let _ ← iterate bruteOVStep b b.n 0
      pure ())
    (by omega) (hfit.of_le (by omega)) (show b.outHeader ∈ S from ⟨by omega, by omega⟩)
    (Memory.FramedTriple.call htr subset_rfl fun _ t ⟨htfr, hhdr, hvals⟩ _ =>
      Memory.FramedTriple.pure (c := 0) ⟨htfr,
        outputList_eq_perQueryCounts I t.mem b.outHeader hhdr hvals⟩)).mono
    (by rw [hn]; ring_nf; omega) fun _ _ => id
private def findPartnerStep (q : RowScanArgs × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let r := Prod.fst q
  let j := Prod.fst (Prod.snd q)
  let found := Prod.fst (Prod.snd (Prod.snd q))
  let best := Prod.snd (Prod.snd (Prod.snd q))
  if found = 1 then pure (j + 1, (1, best))
  else
    let hit ← pairOrthProg ⟨r.aBase, r.rightBase + j * r.d, r.d⟩
    if hit = 1 then pure (j + 1, (1, j)) else pure (j + 1, (0, best))
private abbrev FindPartnerStepSafe (w : ℕ) (q : RowScanArgs × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
  Prop := let r := (Prod.fst q)
  let j := (Prod.fst (Prod.snd q))
  let found := (Prod.fst (Prod.snd
  (Prod.snd q))); let sub : PairOrthArgs := (⟨r.aBase, r.rightBase + j * r.d, r.d⟩); Fits w 1 ∧ Fits
  w (j + 1) ∧ (found ≠ 1 → Fits w (r.rightBase + j * r.d) ∧ PairOrthSafe w sub s)
private theorem findPartnerStep_realizes : Realizes .exact findPartnerStep WordEncoding.encode
  WordEncoding.encode FindPartnerStepSafe (fun _ _ => 0) := by
  unfold findPartnerStep
  realize [pairOrthProg_realizes]
  all_goals
    rcases d with ⟨r, ⟨j, ⟨found, best⟩⟩⟩
    rcases h with ⟨h1, hj1, hbr⟩
    dsimp only at *
    by_cases hf : found = 1
    · first | contradiction | assumption
    · obtain ⟨hrb, hpo⟩ := hbr hf
      assumption
/-- Scan database vectors at `rightBase` to find an orthogonal partner `j < n` for `aBase`. -/
def findOrthPartnerProg (r : RowScanArgs) : Memory.Prog (ℕ × ℕ) := do
  let res ← iterate findPartnerStep r r.n (0, (0, 0))
  pure (Prod.snd res)
/-- Realization safety for `findOrthPartnerProg`. -/
def FindOrthPartnerSafe (w : ℕ) (r : RowScanArgs) (s : Memory.State) : Prop := iterationSafe
  findPartnerStep FindPartnerStepSafe w r r.n (0, (0, 0)) s
/-- Uniform `Realizes .exact` certificate for `findOrthPartnerProg`. -/
theorem findOrthPartnerProg_realizes : Realizes .exact findOrthPartnerProg WordEncoding.encode
  WordEncoding.encode FindOrthPartnerSafe (fun r _ => r.n + 1) := by
  unfold findOrthPartnerProg
  realize [findPartnerStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · simp only [iterationWork_zero]
    omega
/-- Specification for `findOrthPartnerProg`: returns `(1, j₀)` with `vecA ⊥ rightVecs[j₀]`. -/
theorem findOrthPartnerProg_spec {w : ℕ} (r : RowScanArgs) (vecA : Cslib.BitString r.d) (rightVecs :
  Vector (Cslib.BitString r.d) r.n) (s : Memory.State) (hfrA : r.aBase + r.d ≤ s.frontier) (hfrR :
  r.rightBase + r.n * r.d ≤ s.frontier) (hmemA : ∀ coord : Fin r.d, s.mem (r.aBase + coord.val) =
  (vecA coord).toNat) (hmemR : ∀ (j : Fin r.n) (coord : Fin r.d), s.mem (r.rightBase + (j.val * r.d
  + coord.val)) = (rightVecs[j.val] coord).toNat) (hfit : Fits w (s.frontier + r.n + r.d + 8)) :
  FindOrthPartnerSafe w r s ∧ Memory.FramedTriple w s (findOrthPartnerProg r) (2 * r.n * r.d) ∅ fun
  res t => t = s ∧ (Prod.fst res = 1 → ∃ j : Fin r.n, Prod.snd res = j.val ∧ isOrthogonal vecA
  rightVecs[j.val] = true) ∧ ((∃ j : Fin r.n, isOrthogonal vecA rightVecs[j.val] = true) → Prod.fst
  res = 1) := by
  have hloop := Memory.FramedTriple.iterate (body := findPartnerStep) (safe := FindPartnerStepSafe)
    (w := w) (d := r) (c := 2 * r.d) (n := r.n) (a₀ := (0, (0, 0))) (s := s) (S := ∅)
    (Q := fun res t => t = s ∧
      (Prod.fst (Prod.snd res) = 1 → ∃ j : Fin r.n, Prod.snd (Prod.snd res) = j.val ∧
        isOrthogonal vecA rightVecs[j.val] = true) ∧
      ((∃ j : Fin r.n, isOrthogonal vecA rightVecs[j.val] = true) → Prod.fst (Prod.snd res) = 1))
    (fun k st t => t = s ∧ Prod.fst st = k ∧
      (Prod.fst (Prod.snd st) = 0 ∨ Prod.fst (Prod.snd st) = 1) ∧
      (Prod.fst (Prod.snd st) = 1 → ∃ j : Fin r.n, Prod.snd (Prod.snd st) = j.val ∧
        isOrthogonal vecA rightVecs[j.val] = true) ∧
      (Prod.fst (Prod.snd st) = 0 → ∀ j : Fin r.n, j.val < k →
        isOrthogonal vecA rightVecs[j.val] = false))
    ⟨rfl, rfl, Or.inl rfl, fun h => by simp at h, fun _ _ hj => by omega⟩
    (fun k hk st t ⟨ht, hfk, h01, hsound, hcomp⟩ _ => by
      subst t
      obtain ⟨j0, ⟨found, best⟩⟩ := st
      dsimp only at hfk h01 hsound hcomp ⊢
      subst j0
      by_cases hf1 : found = 1
      · refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega), fun h => absurd hf1 h⟩,
         ?_⟩
        unfold findPartnerStep
        dsimp only
        rw [ite_eq_left hf1]
        exact
         (Memory.FramedTriple.pure (c := 0)
         ⟨rfl, rfl, Or.inr rfl, fun _ => hsound hf1, fun h => by simp at h⟩).mono (by omega) fun _ _
         => id
      · have hf0 : found = 0 := h01.resolve_right hf1
        let sub : PairOrthArgs := ⟨r.aBase, r.rightBase + k * r.d, r.d⟩
        have hk1 : (k + 1) * r.d ≤
         r.n * r.d := Nat.mul_le_mul_right r.d hk
        obtain ⟨hpo_s, hpo_tr⟩ := pairOrthProg_spec sub vecA rightVecs[k] s hfrA
         (by dsimp only [sub]; nlinarith) hmemA
         (fun coord => by dsimp only [sub]; rw [Nat.add_assoc]; exact hmemR ⟨k, hk⟩ coord)
         (hfit.of_le (by dsimp only [sub]; omega))
        refine ⟨⟨hfit.of_le (by omega), hfit.of_le
         (by dsimp only; omega), fun _ => ⟨hfit.of_le (by nlinarith), hpo_s⟩⟩, ?_⟩
        unfold
         findPartnerStep
        dsimp only
        rw [ite_eq_right hf1]
        refine (Memory.FramedTriple.call_eq
         hpo_tr (Set.empty_subset _) (c₂ := 0) ?_).mono (by dsimp only [sub]; omega) fun _ _ => id
        by_cases horth : isOrthogonal vecA rightVecs[k] = true
        · rw [ite_eq_left horth, ite_eq_left rfl]
          exact Memory.FramedTriple.pure
           ⟨rfl, rfl, Or.inr rfl, fun _ => ⟨⟨k, hk⟩, rfl, horth⟩, fun h => by simp at h⟩
        · have horth_f : isOrthogonal vecA rightVecs[k] = false := Bool.eq_false_iff.mpr horth
          rw
           [ite_eq_right horth, ite_eq_right (by decide : ¬0 = 1)]
          refine Memory.FramedTriple.pure
           ⟨rfl, rfl, Or.inl rfl, fun h => by simp at h, fun _ j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hcomp hf0 j hlt
          · simp only [heq, horth_f])
    (fun st t ⟨ht, _, h01, hsound, hcomp⟩ _ => by
      refine ⟨ht, hsound, fun ⟨j, hj⟩ => ?_⟩
      rcases h01 with hf0 | hf1
      · exfalso
        have hf := hcomp hf0 j j.isLt
        rw [hj] at hf
        exact Bool.noConfusion hf
      · exact hf1)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨hsafe, ?_⟩
  unfold findOrthPartnerProg
  refine
   (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ => Memory.FramedTriple.pure (c := 0) h).mono
   (by ring_nf; omega) fun _ _ => id
private def zeroFillStep (q : ℕ × ℕ) : Memory.Prog ℕ := do
  Memory.write (Prod.fst q + Prod.snd q) 0
  pure (Prod.snd q + 1)
private abbrev ZeroFillStepSafe (w : ℕ) (q : ℕ × ℕ) (_ : Memory.State) : Prop := Fits w (Prod.fst q
  + Prod.snd q) ∧ Fits w (Prod.snd q + 1)
private theorem zeroFillStep_realizes : Realizes .exact zeroFillStep WordEncoding.encode
  WordEncoding.encode ZeroFillStepSafe (fun _ _ => 0) :=
  (by unfold zeroFillStep; realize; all_goals first | exact h.1 | exact h.2)
/-- Fill `len` words starting at `base` with `0`. -/
def zeroFillProg (d : ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate zeroFillStep (Prod.fst d) (Prod.snd d) 0
  pure ()
/-- Realization safety for `zeroFillProg`. -/
def ZeroFillSafe (w : ℕ) (d : ℕ × ℕ) (s : Memory.State) : Prop := iterationSafe zeroFillStep
  ZeroFillStepSafe w (Prod.fst d) (Prod.snd d) 0 s
/-- Uniform `Realizes .exact` certificate for `zeroFillProg`. -/
theorem zeroFillProg_realizes : Realizes .exact zeroFillProg WordEncoding.encode WordEncoding.encode
  ZeroFillSafe (fun _ _ => 0) := by
    unfold zeroFillProg
    realize [zeroFillStep_realizes]
    exact
                                      iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
/-- Exact specification for `zeroFillProg`. -/
theorem zeroFillProg_spec {w : ℕ} (base len : ℕ) (s : Memory.State) (hfr : base + len ≤ s.frontier)
  (hfit : Fits w (base + len + 2)) : ZeroFillSafe w (base, len) s ∧ Memory.FramedTriple w s
  (zeroFillProg (base, len)) len (Set.Ico base (base + len)) fun _ t => t.frontier = s.frontier ∧ ∀
  i < len, t.mem (base + i) = 0 := by
  let S : Set ℕ := Set.Ico base (base + len)
  have hloop := Memory.FramedTriple.iterate (body := zeroFillStep) (safe := ZeroFillStepSafe)
    (w := w) (d := base) (c := 1) (n := len) (a₀ := 0) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧ ∀ i < len, t.mem (base + i) = 0)
    (fun k cur t => t.frontier = s.frontier ∧ cur = k ∧ ∀ i < k, t.mem (base + i) = 0)
    ⟨rfl, rfl, fun _ h => by omega⟩
    (fun k hk cur t ⟨htfr, hcur, hdone⟩ _ => by
      subst cur
      refine ⟨⟨hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega)⟩, ?_⟩
      unfold zeroFillStep
      dsimp only
      refine (Memory.FramedTriple.write_bind_of_mem (k := fun _ =>
       pure (k + 1)) (by omega) (hfit.of_le (by omega)) (show base + k ∈ S from ⟨(by omega),
       (by omega)⟩) (Memory.FramedTriple.pure (c := 0) ?_)).mono (by omega) fun _ _ => id
      refine
       ⟨htfr, rfl, fun i hi => ?_⟩
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rw [Function.update_of_ne (by omega)]
        exact hdone i hlt
      · rw [Function.update_self])
    (fun _ t ⟨htfr, _, hdone⟩ _ => ⟨htfr, hdone⟩)
  exact ⟨hloop.1, by
    unfold zeroFillProg
    exact (framedTriple_discard_unit hloop.2).mono (by omega) fun _ _ => id⟩
end
end Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
