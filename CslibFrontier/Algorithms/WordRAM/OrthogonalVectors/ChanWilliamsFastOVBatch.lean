/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsCore
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsFullRect
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsPrimitives
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Fast batch `#OV` parameter gate, right-accumulation, and batch-loop engine
Parameter-gate inequalities (`sq_linear_lt_two_pow`, `fastGate_log_bounds`, `fastGate_params`) and
verified `Memory.Prog` loop bodies (`accumRightStep`, `batchStep`) for [ChanWilliams2016]. -/
namespace Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
open Cslib.BitString Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.Algorithms.MatrixMultiplication.Schonhage Finset
public section
private theorem row_major_inj {N u1 J1 u2 J2 : ℕ} (hJ1 : J1 < N) (hJ2 : J2 < N) (heq : u1 * N + J1 =
  u2 * N + J2) : u1 = u2 ∧ J1 = J2 := by
  have hN : 0 < N := (by omega)
  have hu : u1 = u2 := (by
   have hd : (u1 * N + J1) / N = (u2 * N + J2) / N := congrArg (· / N) heq; rw [Nat.mul_comm u1 N,
    Nat.mul_add_div hN, Nat.div_eq_of_lt hJ1, Nat.add_zero, Nat.mul_comm u2 N, Nat.mul_add_div hN,
    Nat.div_eq_of_lt hJ2, Nat.add_zero] at hd; exact hd)
  subst hu
  exact ⟨rfl, (by omega)⟩
private theorem nat_modEq_of_eq {m a b : ℕ} (h : a = b) : a ≡ b [MOD m] := h ▸ rfl
private theorem monomialCount_zero_left (k : ℕ) : monomialCount 0 k = 1 := by
  unfold monomialCount
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)]
  simp only
   [Nat.choose_zero_right]
  have h0 : ∑ q ∈ Finset.Ico 1 (k + 1), Nat.choose 0 q = 0 :=
    Finset.sum_eq_zero fun q hq => by
      have := (Finset.mem_Ico.mp hq).1
      cases q <;> [omega; rfl]
  rw [h0]
private theorem monomialCount_succ_succ (d k : ℕ) : monomialCount (d + 1) (k + 1) = monomialCount d
  (k + 1) + monomialCount d k := by
  unfold monomialCount
  rw [Finset.sum_range_succ' _ (k + 1), Nat.choose_zero_right]
  have hsplit :
   ∑ i ∈ Finset.range (k + 1), (d + 1).choose (i + 1) = ∑ i ∈ Finset.range (k + 1), d.choose i + ∑ i
   ∈ Finset.range (k + 1), d.choose (i + 1) := (by
   rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => Nat.choose_succ_succ d i)
  have h1 : ∑ i ∈ Finset.range (k + 1), d.choose (i + 1) + 1 = ∑ q ∈ Finset.range (k + 2), d.choose
   q := (by rw [Finset.sum_range_succ' _ (k + 1), Nat.choose_zero_right])
  rw [hsplit, ← h1]
  ring
private theorem monomialCount_le_choose_add (d k : ℕ) : monomialCount d k ≤ (d + k).choose k := by
  induction d generalizing k with
  | zero => simp [monomialCount_zero_left]
  | succ d ih =>
    cases k with
    | zero => simp [monomialCount]
    | succ k =>
      rw [monomialCount_succ_succ]
      have h1 := ih (k + 1)
      have h2 : monomialCount d k ≤ (d + k +
       1).choose k := (ih k).trans (Nat.choose_le_choose k (by omega))
      have h3 : (d + 1 + (k +
       1)).choose (k + 1) = (d + k + 1).choose k + (d + k + 1).choose (k + 1) := (by
       rw [show d + 1 + (k + 1) = (d + k + 1) + 1 by omega]; exact Nat.choose_succ_succ (d + k + 1)
        k)
      rw [show d + (k + 1) = d + k + 1 by omega] at h1
      omega
private theorem monomialCount_le_pow {d k : ℕ} (hk : 1 ≤ k) : monomialCount d k ≤ (3 * d / k + 4) ^
  k := by
  have hkk_pos : 0 < k ^ k := (by positivity)
  have hdiv : 3 * (d + k) ≤ k * (3 * d / k + 4) := (by
   have hdm := Nat.div_add_mod (3 * d) k; have hmod : (3 * d) % k < k := Nat.mod_lt _ hk; have hmul
    : k * (3 * d / k + 4) = k * (3 * d / k) + 4 * k := (by ring); omega)
  have hprod : k ^ k * (d +
   k).choose k ≤ k ^ k * (3 * d / k + 4) ^ k := (calc
    k ^ k * (d + k).choose k ≤ (3 ^ k * k.factorial) * (d + k).choose k :=
      Nat.mul_le_mul_right _ (Nat.pow_self_le_three_pow_mul_factorial k)
    _ = 3 ^ k * (k.factorial * (d + k).choose k) := (by ring)
    _ = 3 ^ k * (d + k).descFactorial k := (by rw [Nat.descFactorial_eq_factorial_mul_choose])
    _ ≤ 3 ^ k * (d + k) ^ k := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = (3 * (d + k)) ^ k := (Nat.mul_pow 3 (d + k) k).symm
    _ ≤ (k * (3 * d / k + 4)) ^ k := Nat.pow_le_pow_left hdiv k
    _ = k ^ k * (3 * d / k + 4) ^ k := Nat.mul_pow k _ k)
  exact (monomialCount_le_choose_add d
   k).trans (Nat.le_of_mul_le_mul_left hprod hkk_pos)
/-- Quadratic-vs-exponential domination `(10 * q + 11) ^ 2 < 2 ^ q` for `15 ≤ q`. -/
theorem sq_linear_lt_two_pow {q : ℕ} (hq : 15 ≤ q) : (10 * q + 11) ^ 2 < 2 ^ q := by
  induction hdiff : q - 15 generalizing q with
  | zero =>
      have hq15 : q = 15 := (by omega)
      subst hq15
      decide
  | succ m ih =>
    set p := q - 1
    have hp : 15 ≤ p := (by omega)
    have hprev := ih (q := p) hp (by omega)
    have
     hq_eq : q = p + 1 := (by omega)
    rw [hq_eq, pow_succ' 2 p]
    have hstep : (10 * (p + 1) + 11) ^
     2 < 2 * (10 * p + 11) ^ 2 := (by nlinarith only [hp])
    have h2 : 2 * (10 * p + 11) ^ 2 < 2 * 2
     ^ p := (by linarith only [hprev])
    exact lt_trans hstep h2
private theorem fastGate_monomialCount_le {n d k1 k B : ℕ} (hB_ge2 : 2 ≤ B) (hk_pos : 1 ≤ k)
    (hk1 : k1 = Nat.log 2 n / (1800 * B)) (hk1_le_k : k1 < k) (hkB_le : k * B ≤ Nat.log 2 n / 180)
    (hd_lt_LnB : d + 1 ≤ Nat.log 2 n * 2 ^ B) : monomialCount d k ≤ 2 ^ (Nat.log 2 n / 20) := by
  set L_n := Nat.log 2 n
  have hLn_lt_Bk : L_n < 3600 * B * k := by
    have hdiv := Nat.lt_mul_div_succ L_n (by omega : 0 < 1800 * B)
    have h1 : L_n / (1800 * B) + 1 ≤ 2 * k := by rw [← hk1]; omega
    calc L_n < 1800 * B * (L_n / (1800 * B) + 1) := hdiv
      _ ≤ 1800 * B * (2 * k) := Nat.mul_le_mul_left _ h1
      _ = 3600 * B * k := by ring
  have hbase_le : 3 * d / k + 4 ≤ 2 ^ (2 * B + 14) := by
    have h3d : 3 * d < k * (10800 * B * 2 ^ B) :=
      calc 3 * d < 3 * (L_n * 2 ^ B) := by omega
        _ < 3 * ((3600 * B * k) * 2 ^ B) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hLn_lt_Bk (Nat.two_pow_pos B))
            (by decide)
        _ = k * (10800 * B * 2 ^ B) := by ring
    have hdiv_lt : 3 * d / k < 10800 * B * 2 ^ B := Nat.div_lt_of_lt_mul h3d
    have hB_pow : B < 2 ^ B := Nat.lt_two_pow_self
    have hpB_pos : 1 ≤ 2 ^ B * 2 ^ B := Nat.mul_pos (Nat.two_pow_pos B) (Nat.two_pow_pos B)
    have hmul_pow : 10800 * B * 2 ^ B + 4 ≤ 16384 * (2 ^ B * 2 ^ B) := by
      have h1 : 10800 * B ≤ 16380 * 2 ^ B := by omega
      have h2 : 10800 * B * 2 ^ B ≤ 16380 * 2 ^ B * 2 ^ B := Nat.mul_le_mul_right _ h1
      have h3 : 16380 * 2 ^ B * 2 ^ B = 16380 * (2 ^ B * 2 ^ B) := by ring
      omega
    calc 3 * d / k + 4 ≤ 10800 * B * 2 ^ B + 4 := by omega
      _ ≤ 16384 * (2 ^ B * 2 ^ B) := hmul_pow
      _ = 2 ^ 14 * (2 ^ B * 2 ^ B) := by rw [show (16384 : ℕ) = 2 ^ 14 by decide]
      _ = 2 ^ (14 + (B + B)) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (2 * B + 14) := by congr 1; omega
  have h9B : (2 * B + 14) * k ≤ 9 * (k * B) := by nlinarith only [hB_ge2]
  calc monomialCount d k ≤ (3 * d / k + 4) ^ k := monomialCount_le_pow hk_pos
    _ ≤ (2 ^ (2 * B + 14)) ^ k := Nat.pow_le_pow_left hbase_le k
    _ = 2 ^ ((2 * B + 14) * k) := (pow_mul 2 _ k).symm
    _ ≤ 2 ^ (L_n / 20) := Nat.pow_le_pow_right (by decide) (by omega)
/-- Logarithmic parameter bounds implied by the fast-OV dimension gate. -/
theorem fastGate_log_bounds {n d : ℕ} (hn : 65536 ≤ n)
    (hgate : let L_n := Nat.log 2 n
      let B := Nat.log 2 (d / L_n + 2) + 1; 500000 * (B * B) ≤ L_n) :
    let L_n := Nat.log 2 n
    let B := Nat.log 2 (d / L_n + 2) + 1
    let k1 := L_n / (1800 * B)
    let s1 := 2 ^ k1
    let N := (n + s1 - 1) / s1
    2 ≤ B ∧ 2000000 ≤ L_n ∧ 1 ≤ k1 ∧ 1800 * (k1 * B) ≤ L_n ∧ k1 ≤ L_n / 3600 ∧
    2 ^ (L_n - k1) ≤ N ∧ 16 ≤ N ∧ n ≤ s1 * N ∧ s1 * N ≤ 2 * n ∧
    d + 1 ≤ L_n * 2 ^ B ∧ d + 1 ≤ 2 ^ (L_n / 100) ∧
    (k1 + Nat.log 2 (d + 1) + 2) * B ≤ L_n / 1400 := by
  intro L_n B k1 s1 N
  change 500000 * (B * B) ≤ L_n at hgate
  have hB_ge2 : 2 ≤ B := by
    have : 1 ≤ Nat.log 2 (d / L_n + 2) :=
      (Nat.le_log_iff_pow_le (by decide) (Nat.succ_ne_zero _)).mpr (Nat.le_add_left 2 (d / L_n))
    dsimp only [B]; omega
  have hLn_ge : 2000000 ≤ L_n := by nlinarith only [hgate, hB_ge2]
  have hk1_pos : 1 ≤ k1 :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [hgate, hB_ge2])
  have hk1B_le : 1800 * (k1 * B) ≤ L_n := by
    have hdm := Nat.div_mul_le_self L_n (1800 * B)
    have hk1_eq : k1 = L_n / (1800 * B) := rfl
    rw [← hk1_eq] at hdm; nlinarith only [hdm]
  have hk1_le : k1 ≤ L_n / 3600 := by
    have : 3600 * k1 ≤ 1800 * (k1 * B) := by nlinarith only [hB_ge2]
    omega
  have hs1_pos : 0 < s1 := Nat.two_pow_pos k1
  have hpow_Ln : 2 ^ L_n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hs1_le_n : s1 ≤ n :=
    (Nat.pow_le_pow_right (by decide) (by omega : k1 ≤ L_n)).trans hpow_Ln
  have hn_le_Ns1 : n ≤ s1 * N := by
    have hdm := Nat.div_add_mod (n + s1 - 1) s1
    have hmod : (n + s1 - 1) % s1 < s1 := Nat.mod_lt _ hs1_pos
    have hN_eq : N = (n + s1 - 1) / s1 := rfl
    rw [← hN_eq] at hdm; omega
  have hNs1_le : s1 * N ≤ 2 * n := by
    have hle : s1 * N ≤ n + s1 - 1 := Nat.mul_div_le (n + s1 - 1) s1; omega
  have hN_pow : 2 ^ (L_n - k1) ≤ N := by
    have hmul : s1 * 2 ^ (L_n - k1) ≤ s1 * N := calc
      s1 * 2 ^ (L_n - k1) = 2 ^ (k1 + (L_n - k1)) := (pow_add 2 k1 _).symm
      _ = 2 ^ L_n := by congr 1; omega
      _ ≤ n := hpow_Ln
      _ ≤ s1 * N := hn_le_Ns1
    exact Nat.le_of_mul_le_mul_left hmul hs1_pos
  have hN_ge16 : 16 ≤ N := calc
    (16 : ℕ) = 2 ^ 4 := by decide
    _ ≤ 2 ^ (L_n - k1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ N := hN_pow
  set s := Nat.sqrt L_n
  have hs_sq : s * s ≤ L_n := Nat.sqrt_le L_n
  have hLn_lt_s1 : L_n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt L_n
  have hs_ge : 1400 ≤ s := Nat.le_sqrt.mpr (by omega)
  have h700B_le_s : 700 * B ≤ s := Nat.le_sqrt.mpr (by nlinarith only [hgate])
  have hLn_lt_pow : L_n < 2 ^ (s / 10) := by
    have h1 : (s + 1) * (s + 1) ≤ (10 * (s / 10) + 11) ^ 2 := by
      have : s + 1 ≤ 10 * (s / 10) + 11 := by omega
      rw [sq]; exact Nat.mul_le_mul this this
    exact lt_of_le_of_lt (hLn_lt_s1.le.trans h1) (sq_linear_lt_two_pow (by omega))
  have hd_lt_LnB : d + 1 ≤ L_n * 2 ^ B := by
    have hR_lt : d / L_n + 2 < 2 ^ B := Nat.lt_pow_succ_log_self (by decide) _
    have hdm := Nat.div_add_mod d L_n
    have hmod : d % L_n < L_n := Nat.mod_lt d (by omega)
    have hmul : L_n * (d / L_n + 1) ≤ L_n * 2 ^ B := Nat.mul_le_mul_left L_n (by omega)
    have hdist : L_n * (d / L_n + 1) = L_n * (d / L_n) + L_n := by ring
    omega
  have hd1_lt_pow : d + 1 < 2 ^ (B + s / 10) := calc
    d + 1 ≤ L_n * 2 ^ B := hd_lt_LnB
    _ < 2 ^ (s / 10) * 2 ^ B := Nat.mul_lt_mul_of_pos_right hLn_lt_pow (Nat.two_pow_pos B)
    _ = 2 ^ (B + s / 10) := by rw [pow_add 2 B (s / 10), Nat.mul_comm]
  have hlgd_lt : Nat.log 2 (d + 1) < B + s / 10 := by
    by_contra hge
    have hp := (Nat.le_log_iff_pow_le (by decide) (by omega)).mp (not_lt.mp hge)
    omega
  have hs_le_Ln : s ≤ L_n / 1400 := by
    have : 1400 * s ≤ L_n := by nlinarith only [hs_sq, hs_ge]
    omega
  have hBs_prod : (s / 10) * B ≤ L_n / 7000 := by
    have h1 : 10 * (s / 10) ≤ s := Nat.mul_div_le s 10
    have h2 : (10 * (s / 10)) * (700 * B) ≤ s * s := Nat.mul_le_mul h1 h700B_le_s
    have h3 : 7000 * ((s / 10) * B) ≤ L_n := by nlinarith only [h2, hs_sq]
    omega
  have hd1_pow100 : d + 1 ≤ 2 ^ (L_n / 100) := by
    have hB_le : B ≤ L_n / 500000 := by
      have : 500000 * B ≤ 500000 * (B * B) := by nlinarith only [hB_ge2]
      omega
    exact hd1_lt_pow.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have htgtB_le : (k1 + Nat.log 2 (d + 1) + 2) * B ≤ L_n / 1400 := by
    have hdist : (k1 + Nat.log 2 (d + 1) + 2) * B = k1 * B + Nat.log 2 (d + 1) * B + 2 * B := by
      ring
    have hlgB : Nat.log 2 (d + 1) * B ≤ B * B + (s / 10) * B := calc
      Nat.log 2 (d + 1) * B ≤ (B + s / 10) * B := Nat.mul_le_mul_right B hlgd_lt.le
      _ = B * B + (s / 10) * B := by ring
    omega
  exact ⟨hB_ge2, hLn_ge, hk1_pos, hk1B_le, hk1_le, hN_pow, hN_ge16, hn_le_Ns1, hNs1_le,
    hd_lt_LnB, hd1_pow100, htgtB_le⟩

/-- Combined parameter inequalities for the fast batch `#OV` regime. -/
theorem fastGate_params {n d t : ℕ} (hn : 65536 ≤ n) (hgate : let L_n := Nat.log 2 n
      let B := Nat.log 2 (d / L_n + 2) + 1; 500000 * (B * B) ≤ L_n) (ht_lo : let L_n := Nat.log 2 n
      let B := Nat.log 2 (d / L_n + 2) + 1; let k1 := L_n / (1800 * B)
      k1 + Nat.log 2 (d + 1) + 2 ≤ 2 * 3 ^ t) (ht_hi : let L_n := Nat.log 2 n
      let B := Nat.log 2 (d / L_n + 2) + 1; let k1 := L_n / (1800 * B)
      2 * 3 ^ t ≤ 3 * (k1 + Nat.log 2 (d + 1) + 2)) : let L_n := Nat.log 2 n
    let B := Nat.log 2 (d / L_n + 2) + 1
    let k1 := L_n / (1800 * B)
    let s1 := 2 ^ k1
    let N := (n + s1 - 1) / s1
    let m := 2 * 3 ^ t
    let k := k1 + 2 * m + 1
    let kBlk := chooseBlockLevel N
    1 ≤ k1 ∧ 16 ≤ N ∧ 2 ≤ m ∧ 1 ≤ k ∧ k ≤ L_n ∧ 2 * m ≤ L_n / 400 ∧
      d + 1 ≤ 2 ^ (L_n / 100) ∧ 2 * s1 * ((d - 1) * 2 ^ m) < 2 ^ (2 * m) ∧ monomialCount d k ≤ 2 ^
      (L_n / 20) ∧ monomialCount d k ≤ D kBlk ∧ D kBlk ≤ 4 * N ∧
      s1 * (s1 * (N * N)) ≤ 4 * (n * n) := by
  intro L_n B k1 s1 N m k kBlk
  obtain ⟨hB_ge2, hLn_ge, hk1_pos, hk1B_le, hk1_le, hN_pow, hN_ge16, _, hNs1_le, hd_lt_LnB,
    hd1_pow100, htgtB_le⟩ :
      2 ≤ B ∧ 2000000 ≤ L_n ∧ 1 ≤ k1 ∧ 1800 * (k1 * B) ≤ L_n ∧ k1 ≤ L_n / 3600 ∧
      2 ^ (L_n - k1) ≤ N ∧ 16 ≤ N ∧ n ≤ s1 * N ∧ s1 * N ≤ 2 * n ∧ d + 1 ≤ L_n * 2 ^ B ∧
      d + 1 ≤ 2 ^ (L_n / 100) ∧ (k1 + Nat.log 2 (d + 1) + 2) * B ≤ L_n / 1400 :=
    fastGate_log_bounds hn hgate
  change k1 + Nat.log 2 (d + 1) + 2 ≤ m at ht_lo
  change m ≤ 3 * (k1 + Nat.log 2 (d + 1) + 2) at ht_hi
  set tgt := k1 + Nat.log 2 (d + 1) + 2
  have hm_ge2 : 2 ≤ m := by
    have : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide); dsimp only [m]; omega
  have h2m_le : 2 * m ≤ L_n / 400 := by
    have htgt_le : 2 * tgt ≤ tgt * B := calc
      2 * tgt = tgt * 2 := Nat.mul_comm _ _
      _ ≤ tgt * B := Nat.mul_le_mul_left tgt hB_ge2
    omega
  have hkB_le : k * B ≤ L_n / 180 := by
    have : k * B = k1 * B + 2 * (m * B) + B := by dsimp only [k]; ring
    have hB_tgt : B ≤ tgt * B := Nat.le_mul_of_pos_left B (by omega)
    have hmB : m * B ≤ 3 * (tgt * B) := calc
      m * B ≤ (3 * tgt) * B := Nat.mul_le_mul_right B ht_hi
      _ = 3 * (tgt * B) := by ring
    omega
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hk_le_Ln : k ≤ L_n := by
    have : 2 * k ≤ k * B := calc
      2 * k = k * 2 := Nat.mul_comm _ _
      _ ≤ k * B := Nat.mul_le_mul_left k hB_ge2
    omega
  have hbias : 2 * s1 * ((d - 1) * 2 ^ m) < 2 ^ (2 * m) := by
    have hd_lt_lg : d - 1 < 2 ^ (Nat.log 2 (d + 1) + 1) :=
      lt_of_le_of_lt (by omega : d - 1 ≤ d + 1) (Nat.lt_pow_succ_log_self (by decide) (d + 1))
    have h1 : 2 * s1 * (d - 1) < 2 ^ m := calc
      2 * s1 * (d - 1) < 2 * 2 ^ k1 * 2 ^ (Nat.log 2 (d + 1) + 1) := by
            dsimp only [s1]; exact Nat.mul_lt_mul_of_pos_left hd_lt_lg (by positivity)
      _ = 2 ^ (k1 + Nat.log 2 (d + 1) + 2) := by
            rw [show 2 * 2 ^ k1 = 2 ^ (k1 + 1) by rw [pow_succ'], ← pow_add]; ring_nf
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) ht_lo
    calc 2 * s1 * ((d - 1) * 2 ^ m) = (2 * s1 * (d - 1)) * 2 ^ m := by ring
      _ < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos m)
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hM_le20 : monomialCount d k ≤ 2 ^ (L_n / 20) :=
    fastGate_monomialCount_le hB_ge2 hk_pos rfl (by dsimp only [k, k1, L_n]; omega) hkB_le hd_lt_LnB
  obtain ⟨_, h10kBlk, _, hnth_D, _⟩ := chooseBlockLevel_spec (by omega : 2 ≤ N)
  have hM_le_D : monomialCount d k ≤ D kBlk := by
    have hpow9 : (2 ^ (L_n / 20)) ^ 9 ≤ N := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (by omega : L_n / 20 * 9 ≤ L_n - k1)).trans hN_pow
    have hnth : 2 ^ (L_n / 20) ≤ Nat.nthRoot 9 N :=
      (Nat.le_nthRoot_iff (by decide : 9 ≠ 0)).mpr hpow9
    exact hM_le20.trans (hnth.trans (by dsimp only [kBlk] at hnth_D ⊢; omega))
  have hD_le_4N : D kBlk ≤ 4 * N := by
    have hk_le : kBlk ≤ 1 + Nat.log 2 N / 10 := by dsimp only [kBlk] at h10kBlk ⊢; omega
    have hlogN : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
    dsimp only [D]
    calc 4 ^ kBlk = 2 ^ (2 * kBlk) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      _ ≤ 2 ^ (2 + Nat.log 2 N) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4 * 2 ^ (Nat.log 2 N) := by rw [pow_add]; rfl
      _ ≤ 4 * N := Nat.mul_le_mul_left 4 hlogN
  have hs1N_sq : s1 * (s1 * (N * N)) ≤ 4 * (n * n) := (calc
    s1 * (s1 * (N * N)) = (s1 * N) * (s1 * N) := (by ring)
    _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hNs1_le hNs1_le
    _ = 4 * (n * n) := (by ring))
  exact ⟨hk1_pos, hN_ge16, hm_ge2, hk_pos, hk_le_Ln, h2m_le,
   hd1_pow100, hbias, hM_le20, hM_le_D, hD_le_4N, hs1N_sq⟩
private structure AccumColArgs where (muBase srcBase matRBase N J mod2k : ℕ)
private word_enc_structure encAccumColArgs : AccumColArgs where
  muBase : wordWords, srcBase : wordWords, matRBase : wordWords,
  N : wordWords, J : wordWords, mod2k : wordWords
private instance : WordEncoding AccumColArgs := ⟨6, encAccumColArgs⟩
private def accumColInnerStep (p : AccumColArgs × ℕ) : Memory.Prog ℕ := do
  let c := (Prod.fst p)
  let u := (Prod.snd p)
  let mu ← (Memory.read (c.muBase + u))
  let mv ←
    (Memory.read (c.srcBase + u))
  let addr := (c.matRBase + (u * c.N + c.J))
  let cur ←
    (Memory.read addr)
  Memory.write addr ((cur + (mu * mv) % c.mod2k) % c.mod2k)
  pure (u + 1)
private abbrev AccumColInnerSafe (w : ℕ) (p : AccumColArgs × ℕ) (s : Memory.State) : Prop := let c
  := (Prod.fst p)
  let u := (Prod.snd p)
  let addr := (c.matRBase + (u * c.N + c.J))
  0 < c.mod2k ∧
  Fits w (c.muBase + u) ∧ Fits w (c.srcBase + u) ∧ Fits w addr ∧ Fits w (u + 1) ∧ Fits w (s.mem
  (c.muBase + u) * s.mem (c.srcBase + u)) ∧ Fits w (s.mem addr + (s.mem (c.muBase + u) * s.mem
  (c.srcBase + u)) % c.mod2k)
private theorem accumColInnerStep_realizes : Realizes .exact accumColInnerStep WordEncoding.encode
  WordEncoding.encode AccumColInnerSafe (fun _ _ => 0) := by
  unfold accumColInnerStep; realize; all_goals
    rcases d with ⟨c, u⟩
    rcases h with ⟨hpos, hmu, hsrc, haddr, hu1, hmul, hsum⟩
    dsimp only at *
    first
    | fits | omega
private theorem accumColInner_spec {w : ℕ} (c : AccumColArgs) (M dThin : ℕ) (s : Memory.State) (hpos
  : 0 < c.mod2k) (hJ : c.J < c.N) (hM_le : M ≤ dThin) (hdisj_mu : c.muBase + M ≤ c.matRBase)
  (hdisj_src : c.srcBase + M ≤ c.matRBase) (hfr : c.matRBase + dThin * c.N ≤ s.frontier) (hmu_lt : ∀
  u < M, s.mem (c.muBase + u) < c.mod2k) (hsrc_le1 : ∀ u < M, s.mem (c.srcBase + u) ≤ 1) (hcur_lt :
  ∀ u < dThin, ∀ J' < c.N, s.mem (c.matRBase + (u * c.N + J')) < c.mod2k) (hfit : Fits w (2 *
  c.mod2k + s.frontier + M + 8)) : iterationSafe accumColInnerStep AccumColInnerSafe w c M 0 s ∧
  Memory.FramedTriple w s (iterate accumColInnerStep c M 0) (4 * M) (Set.Ico c.matRBase (c.matRBase
  + dThin * c.N)) fun _ t => t.frontier = s.frontier ∧ (∀ u < dThin, ∀ J' < c.N, t.mem (c.matRBase +
  (u * c.N + J')) < c.mod2k) ∧ (∀ u < M, t.mem (c.matRBase + (u * c.N + c.J)) ≡ s.mem (c.matRBase +
  (u * c.N + c.J)) + s.mem (c.muBase + u) * s.mem (c.srcBase + u) [MOD c.mod2k]) ∧ (∀ u < dThin, ∀
  J' < c.N, (J' ≠ c.J ∨ M ≤ u) → t.mem (c.matRBase + (u * c.N + J')) = s.mem (c.matRBase + (u * c.N
  + J'))) := by
  let S : Set ℕ := Set.Ico c.matRBase (c.matRBase + dThin * c.N)
  have hloop := Memory.FramedTriple.iterate (body := accumColInnerStep) (safe := AccumColInnerSafe)
    (w := w) (d := c) (c := 4) (n := M) (a₀ := 0) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧
      (∀ u < dThin, ∀ J' < c.N, t.mem (c.matRBase + (u * c.N + J')) < c.mod2k) ∧ (∀ u < M,
        t.mem (c.matRBase + (u * c.N + c.J)) ≡
          s.mem (c.matRBase + (u * c.N + c.J)) +
            s.mem (c.muBase + u) * s.mem (c.srcBase + u) [MOD c.mod2k]) ∧
      (∀ u < dThin, ∀ J' < c.N, (J' ≠ c.J ∨ M ≤ u) →
        t.mem (c.matRBase + (u * c.N + J')) = s.mem (c.matRBase + (u * c.N + J'))))
    (fun k curU t => t.frontier = s.frontier ∧ curU = k ∧
      (∀ u < dThin, ∀ J' < c.N, t.mem (c.matRBase + (u * c.N + J')) < c.mod2k) ∧ (∀ u < k, u < M →
        t.mem (c.matRBase + (u * c.N + c.J)) ≡
          s.mem (c.matRBase + (u * c.N + c.J)) +
            s.mem (c.muBase + u) * s.mem (c.srcBase + u) [MOD c.mod2k]) ∧
      (∀ u < dThin, ∀ J' < c.N, (J' ≠ c.J ∨ k ≤ u) →
        t.mem (c.matRBase + (u * c.N + J')) = s.mem (c.matRBase + (u * c.N + J'))))
    ⟨rfl, rfl, hcur_lt, fun _ h _ => by omega, fun _ _ _ _ _ => rfl⟩
    (fun k hk curU t ⟨htfr, hcurU, ht_lt, ht_done, ht_rest⟩ ⟨_, hframe⟩ => by
      subst curU
      have hk_d : k < dThin := lt_of_lt_of_le hk hM_le
      have hoff_lt : k * c.N + c.J <
       dThin * c.N := (calc
        k * c.N + c.J < k * c.N + c.N := Nat.add_lt_add_left hJ _
        _ = (k + 1) * c.N := (Nat.add_one_mul k c.N).symm
        _ ≤ dThin * c.N := Nat.mul_le_mul_right c.N hk_d)
      have hmu_eq : t.mem (c.muBase + k) =
       s.mem (c.muBase + k) := hframe _ (by omega)
       (by dsimp only [S]; simp only [Set.mem_Ico]; omega)
      have hsrc_eq : t.mem (c.srcBase + k) =
       s.mem (c.srcBase + k) := hframe _ (by omega)
       (by dsimp only [S]; simp only [Set.mem_Ico]; omega)
      have hcur_eq : t.mem (c.matRBase + (k *
       c.N + c.J)) = s.mem (c.matRBase + (k * c.N + c.J)) := ht_rest k hk_d c.J hJ (Or.inr le_rfl)
      have hprod_lt : s.mem (c.muBase + k) * s.mem (c.srcBase + k) < c.mod2k := (calc
        s.mem (c.muBase + k) * s.mem (c.srcBase + k)
          ≤ s.mem (c.muBase + k) * 1 := Nat.mul_le_mul_left _ (hsrc_le1 k hk)
        _ = s.mem (c.muBase + k) := Nat.mul_one _
        _ < c.mod2k := hmu_lt k hk)
      have hcur_bound : s.mem (c.matRBase + (k * c.N + c.J)) <
       c.mod2k := hcur_lt k hk_d c.J hJ
      have hrem_lt : (s.mem (c.muBase + k) * s.mem (c.srcBase +
       k)) % c.mod2k < c.mod2k := Nat.mod_lt _ hpos
      have hnew_lt : (s.mem (c.matRBase + (k * c.N +
       c.J)) + (s.mem (c.muBase + k) * s.mem (c.srcBase + k)) % c.mod2k) % c.mod2k < c.mod2k :=
       Nat.mod_lt _ hpos
      refine ⟨⟨hpos, hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
        hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
        by dsimp only; rw [hmu_eq, hsrc_eq]; exact hfit.of_le (by omega),
        by dsimp only; rw [hcur_eq, hmu_eq, hsrc_eq]; exact hfit.of_le (by omega)⟩, ?_⟩
      unfold accumColInnerStep
      dsimp only
      refine (Memory.FramedTriple.read_bind
       (by rw [htfr]; omega) (c := 3) (Memory.FramedTriple.read_bind (by rw [htfr]; omega) (c := 2)
       (Memory.FramedTriple.read_bind (by rw [htfr]; omega) (c := 1) ?_))).mono (by omega) fun _ _
       => id
      rw [hmu_eq, hsrc_eq, hcur_eq]
      refine Memory.FramedTriple.write_bind_of_mem (k := fun
       _ => pure (k + 1)) (by rw [htfr]; omega) (hfit.of_le (by omega)) (show c.matRBase + (k * c.N
       + c.J) ∈ S from ⟨(by omega), (by omega)⟩) (Memory.FramedTriple.pure (c := 0) ?_)
      refine
       ⟨htfr, rfl, fun u hu J' hJ' => ?_, fun u hu huM => ?_, fun u hu J' hJ' hcond => ?_⟩
      · dsimp only
        by_cases heq : c.matRBase + (u * c.N + J') = c.matRBase + (k * c.N + c.J)
        · rw [heq, Function.update_self]
          exact hnew_lt
        · rw [Function.update_of_ne heq]
          exact ht_lt u hu J' hJ'
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
        · have hne : c.matRBase + (u * c.N + c.J) ≠ c.matRBase + (k * c.N + c.J) :=
           (by intro h; have := (row_major_inj hJ hJ (Nat.add_left_cancel h)).1; omega)
          rw
           [Function.update_of_ne hne]
          exact ht_done u hlt huM
        · rw [Function.update_self]
          exact (Nat.mod_modEq _ _).trans (Nat.ModEq.add_left _
           (Nat.mod_modEq _ _))
      · dsimp only
        have hne : c.matRBase + (u * c.N + J') ≠ c.matRBase + (k * c.N + c.J) := (by
         intro h; obtain ⟨hu_eq, hJ_eq⟩ := row_major_inj hJ' hJ (Nat.add_left_cancel h)
         rcases hcond with h1 | h2 <;> omega)
        rw [Function.update_of_ne hne]
        exact ht_rest u hu J' hJ' (hcond.imp id fun h => by omega))
    (fun _ t ⟨htfr, _, ht_lt, ht_done, ht_rest⟩ _ =>
      ⟨htfr, ht_lt, fun u hu => ht_done u hu hu, ht_rest⟩); exact hloop
/-- Arguments for accumulating the right-hand monomial matrix `matR`. -/
structure AccumRightArgs where
  /-- Base address of right-hand `n × d` bit vectors. -/
  rightBase : ℕ
  /-- Vector dimension `d`. -/
  d : ℕ
  /-- Polynomial degree `k`. -/
  k : ℕ
  /-- Block size `s1 = 2^k1`. -/
  s1 : ℕ
  /-- Number of right-hand blocks `N`. -/
  N : ℕ
  /-- Modulus `2^k`. -/
  mod2k : ℕ
  /-- Number of monomials `M`. -/
  M : ℕ
  /-- Thin matrix dimension `dThin = D kBlk`. -/
  dThin : ℕ
  /-- Base address of the AGHP `muCoeff` table. -/
  muBase : ℕ
  /-- Base address of the monomial-vector scratch buffer. -/
  mvScratch : ℕ
/-- Word-level encoding of `AccumRightArgs`. -/
word_enc_structure encAccumRightArgs : AccumRightArgs where
  rightBase : wordWords, d : wordWords, k : wordWords, s1 : wordWords,
  N : wordWords, mod2k : wordWords, M : wordWords, dThin : wordWords,
  muBase : wordWords, mvScratch : wordWords
instance : WordEncoding AccumRightArgs := ⟨10, encAccumRightArgs⟩
/-- Single outer iteration step accumulating one right-hand vector into `matR`. -/
def accumRightStep (p : AccumRightArgs × ℕ) : Memory.Prog ℕ :=
  let a := Prod.fst p
  let bIdx := Prod.snd p
  let srcBase := a.mvScratch
  let dstBase := srcBase + a.dThin
  let lenBase := dstBase + a.dThin
  let nextLenBase := lenBase + (a.k + 1)
  let matRBase := nextLenBase + (a.k + 1) + a.N * a.dThin
  do
    let _ ← monomialVecProg ⟨a.rightBase + bIdx * a.d, a.d, a.k, srcBase, dstBase, lenBase,
     nextLenBase⟩
    let _ ← iterate accumColInnerStep ⟨a.muBase, srcBase, matRBase, a.N, bIdx / a.s1, a.mod2k⟩ a.M 0
    pure (bIdx + 1)
/-- Realization safety predicate for `accumRightStep`. -/
def AccumRightStepSafe (w : ℕ) (p : AccumRightArgs × ℕ) (s : Memory.State) : Prop := let a
  := (Prod.fst p)
  let bIdx := (Prod.snd p)
  let srcBase := (a.mvScratch)
  let dstBase := (srcBase +
  a.dThin)
  let lenBase := (dstBase + a.dThin)
  let nextLenBase := (lenBase + (a.k + 1))
  let
  matRBase := (nextLenBase + (a.k + 1) + a.N * a.dThin)
  let mv : MonomialVecArgs := (⟨a.rightBase +
  bIdx * a.d, a.d, a.k, srcBase, dstBase, lenBase, nextLenBase⟩)
  let s1 := ((Memory.spec
  0).clientState s (monomialVecProg mv))
  let col : AccumColArgs := (⟨a.muBase, srcBase, matRBase,
  a.N, bIdx / a.s1, a.mod2k⟩)
  0 < a.s1 ∧ Fits w (a.rightBase + bIdx * a.d) ∧ Fits w matRBase ∧ Fits
  w (bIdx + 1) ∧ MonomialVecSafe w mv s ∧ iterationSafe accumColInnerStep AccumColInnerSafe w col
  a.M 0 s1
/-- Uniform `Realizes .exact` certificate for `accumRightStep`. -/
theorem accumRightStep_realizes :
    Realizes .exact accumRightStep WordEncoding.encode WordEncoding.encode AccumRightStepSafe
      (fun p _ =>
        let a := Prod.fst p; a.d * (a.k + 2) + a.M + 4) := by
  unfold accumRightStep
  realize [monomialVecProg_realizes, accumColInnerStep_realizes]
  all_goals
    rcases d with ⟨a, bIdx⟩
    rcases h with ⟨hs1, hrb, hmat, hb1, hmv, hit⟩
    dsimp only at *
    first
    | assumption
    | omega
    | fits
    | exact iterationSafe_imp hit (fun _ => rfl) (fun _ _ hs => by
        repeat' (first | exact hs | fits | omega | apply And.intro))
/-- Equal lists have equal elements at valid indices. -/
theorem list_getElem_eq_of_eq {l1 l2 : List ℕ} (h : l1 = l2) {i : ℕ} {h1 : i < l1.length}
  {h2 : i < l2.length} : l1[i]'h1 = l2[i]'h2 := (by subst h; rfl)
private theorem monomialVec_cast {d1 d2 : ℕ} (hd : d1 = d2) (k : ℕ) (x : Fin d2 → Bool) :
  monomialVec d1 k (fun c => x (c.cast hd)) = monomialVec d2 k x := (by subst hd; rfl)
private theorem mem_monomialVec_le_one {d k v : ℕ} {x : Fin d → Bool} (hv : v ∈ monomialVec d k x) :
  v ≤ 1 := by unfold monomialVec at hv; obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hv
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hl
              exact mem_monomialLayer_le_one d x q hxl
private theorem mem_muCoeff_lt {t d k v : ℕ} (hv : v ∈ muCoeff t d k) : v < 2 ^ k := by
  unfold muCoeff at hv
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hv
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hl
  unfold muLayer at hxl
  obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hxl
  exact Nat.mod_lt _ (Nat.two_pow_pos k)
/-- Row-major index `u * N + J` lies strictly below `dThin * N`. -/
theorem grid_idx_lt {u dThin J N : ℕ} (hu : u < dThin) (hJ : J < N) :
    u * N + J < dThin * N := calc
  u * N + J < u * N + N := Nat.add_lt_add_left hJ _
  _ = (u + 1) * N := (Nat.add_one_mul u N).symm
  _ ≤ dThin * N := Nat.mul_le_mul_right N hu

private theorem accumRight_step_mod_post {tParam bCnt : ℕ} (a : AccumRightArgs) (I : ChanOVInstance)
    (s t t1 t2 : Memory.State) (hd : a.d = I.d) (hmod2k : a.mod2k = 2 ^ a.k)
    (hM : a.M = monomialCount I.d a.k) (hM_le : a.M ≤ a.dThin) (hbCnt : bCnt < I.n)
    (hJ_lt : bCnt / a.s1 < a.N)
    (hmu_mem : ∀ u (hu : u < a.M), s.mem (a.muBase + u) =
      (muCoeff tParam I.d a.k)[u]'(by rw [length_muCoeff, ← hM]; exact hu))
    (ht_mod : ∀ u (hu : u < a.M), ∀ J < a.N,
      t.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + a.N * a.dThin +
        (u * a.N + J)) ≡
        ∑ b : Fin I.n, (if b.val < bCnt ∧ b.val / a.s1 = J then
          (muCoeff tParam I.d a.k)[u]'(by rw [length_muCoeff, ← hM]; exact hu) *
            (monomialVec I.d a.k I.right[b.val])[u]'(by rw [length_monomialVec, ← hM]; exact hu)
        else 0) [MOD 2 ^ a.k])
    (ht1_mu : ∀ u < a.M, t1.mem (a.muBase + u) = s.mem (a.muBase + u))
    (ht1_vec : ∀ u (hu : u < monomialCount a.d a.k), t1.mem (a.mvScratch + u) =
      (monomialVec a.d a.k (fun c => I.right[bCnt] (c.cast hd)))[u]'(by
        rw [length_monomialVec]; exact hu))
    (ht1_matR : ∀ idx < a.dThin * a.N,
      t1.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + a.N * a.dThin + idx) =
      t.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + a.N * a.dThin + idx))
    (ht2_mod : ∀ u < a.M,
      t2.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + a.N * a.dThin +
        (u * a.N + bCnt / a.s1)) ≡
      t1.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + a.N * a.dThin +
        (u * a.N + bCnt / a.s1)) + t1.mem (a.muBase + u) * t1.mem (a.mvScratch + u) [MOD a.mod2k])
    (ht2_rest : ∀ u < a.dThin, ∀ J' < a.N, (J' ≠ bCnt / a.s1 ∨ a.M ≤ u) →
      t2.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + a.N * a.dThin +
        (u * a.N + J')) =
      t1.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + a.N * a.dThin +
        (u * a.N + J'))) :
    let matRBase := a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + a.N * a.dThin
    ∀ u (hu : u < a.M), ∀ J < a.N, t2.mem (matRBase + (u * a.N + J)) ≡
      ∑ b : Fin I.n, (if b.val < bCnt + 1 ∧ b.val / a.s1 = J then
        (muCoeff tParam I.d a.k)[u]'(by rw [length_muCoeff, ← hM]; exact hu) *
          (monomialVec I.d a.k I.right[b.val])[u]'(by rw [length_monomialVec, ← hM]; exact hu)
      else 0) [MOD 2 ^ a.k] := by
  intro matRBase u hu J hJ
  have hlt_idx : u * a.N + J < a.dThin * a.N := grid_idx_lt (lt_of_lt_of_le hu hM_le) hJ
  have hmvec_eq : monomialVec a.d a.k (fun c => I.right[bCnt] (c.cast hd)) =
      monomialVec I.d a.k I.right[bCnt] := monomialVec_cast hd a.k I.right[bCnt]
  by_cases hJ_eq : J = bCnt / a.s1
  · subst J
    have hcong := ht2_mod u hu
    have hget_cast : (monomialVec a.d a.k (fun c => I.right[bCnt] (c.cast hd)))[u]'(by
          rw [length_monomialVec, hd, ← hM]; exact hu) =
        (monomialVec I.d a.k I.right[bCnt])[u]'(by rw [length_monomialVec, ← hM]; exact hu) :=
      list_getElem_eq_of_eq hmvec_eq
    rw [hmod2k, ht1_matR _ hlt_idx, ht1_mu u hu, hmu_mem u hu,
      ht1_vec u (by rw [hd, ← hM]; exact hu), hget_cast] at hcong
    refine hcong.trans (((ht_mod u hu (bCnt / a.s1) hJ_lt).add_right _).trans (nat_modEq_of_eq ?_))
    let bCur : Fin I.n := ⟨bCnt, hbCnt⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ bCur),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ bCur)]
    have hcur0 : (if bCur.val < bCnt ∧ bCur.val / a.s1 = bCnt / a.s1 then
        (muCoeff tParam I.d a.k)[u]'(by rw [length_muCoeff, ← hM]; exact hu) *
          (monomialVec I.d a.k I.right[bCur.val])[u]'(by rw [length_monomialVec, ← hM]; exact hu)
      else 0) = 0 := by dsimp only [bCur]; simp
    rw [hcur0, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hne : b.val ≠ bCnt := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
      have hlt_iff : (b.val < bCnt) ↔ (b.val < bCnt + 1) := by omega
      simp only [hlt_iff]
    · dsimp only [bCur]; simp
  · rw [ht2_rest u (lt_of_lt_of_le hu hM_le) J hJ (Or.inl hJ_eq), ht1_matR _ hlt_idx]
    refine (ht_mod u hu J hJ).trans (nat_modEq_of_eq ?_)
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hbe : b.val = bCnt
    · subst hbe; simp [Ne.symm hJ_eq]
    · have hlt_iff : (b.val < bCnt) ↔ (b.val < bCnt + 1) := by omega
      simp only [hlt_iff]

/-- Exact specification for the right-hand matrix accumulation loop. -/
theorem accumRight_spec {w : ℕ} (tParam : ℕ) (a : AccumRightArgs) (I : ChanOVInstance) (s :
  Memory.State) (hd : a.d = I.d) (hs1_pos : 0 < a.s1) (hn_cov : I.n ≤ a.s1 * a.N) (hmod2k : a.mod2k
  = 2 ^ a.k) (hM : a.M = monomialCount I.d a.k) (hM_le : a.M ≤ a.dThin) (hrb : a.rightBase + I.n *
  I.d ≤ a.muBase) (hmu_mv : a.muBase + a.dThin ≤ a.mvScratch) (hfr : a.mvScratch + 2 * a.dThin + 2 *
  (a.k + 1) + a.N * a.dThin + a.dThin * a.N ≤ s.frontier) (hmemR : ∀ (j : Fin I.n) (coord : Fin
  I.d), s.mem (a.rightBase + (j.val * I.d + coord.val)) = (I.right[j.val] coord).toNat) (hmu_mem : ∀
  u (hu : u < a.M), s.mem (a.muBase + u) = (muCoeff tParam I.d
  a.k)[u]'(by rw [length_muCoeff, ← hM]; exact hu)) (hmatR0 : ∀ idx < a.dThin * a.N, s.mem
  (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + a.N * a.dThin + idx) = 0) (hfit : Fits
  w (2 * 2 ^ a.k + s.frontier + 2 * a.dThin + I.n + I.d + a.k + 16)) :
    let matRBase := a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + a.N * a.dThin
    iterationSafe accumRightStep AccumRightStepSafe w a I.n 0 s ∧
    Memory.FramedTriple w s (iterate accumRightStep a I.n 0)
      (((I.d + 1) * ((4 * a.k + 2) * a.M + 5 * a.k + 8) + 4 * a.M) * I.n)
      (Set.Ico a.mvScratch (matRBase + a.dThin * a.N)) fun _ t => t.frontier = s.frontier ∧
        (∀ u < a.dThin, ∀ J < a.N, t.mem (matRBase + (u * a.N + J)) < 2 ^ a.k) ∧
        (∀ u (hu : u < a.M), ∀ J < a.N, t.mem (matRBase + (u * a.N + J)) ≡ ∑ b : Fin I.n,
              (if b.val / a.s1 = J then
                (muCoeff tParam I.d a.k)[u]'(by rw [length_muCoeff, ← hM]; exact hu) *
                  (monomialVec I.d a.k I.right[b.val])[u]'(by
                    rw [length_monomialVec, ← hM]; exact hu)
               else 0) [MOD 2 ^ a.k]) ∧
        (∀ u, a.M ≤ u → u < a.dThin → ∀ J < a.N, t.mem (matRBase + (u * a.N + J)) = 0) := by
  intro matRBase
  let srcBase := a.mvScratch
  let dstBase := srcBase + a.dThin
  let lenBase := dstBase + a.dThin
  let nextLenBase := lenBase + (a.k + 1)
  let S : Set ℕ := Set.Ico a.mvScratch (matRBase + a.dThin * a.N)
  have h2k_pos : 0 < a.mod2k := hmod2k ▸ Nat.two_pow_pos a.k
  have hmu_lt_init : ∀ u < a.M, s.mem (a.muBase + u) < 2 ^ a.k := fun u hu => by
    rw [hmu_mem u hu]; exact mem_muCoeff_lt (List.getElem_mem _)
  let cStep := (I.d + 1) * ((4 * a.k + 2) * a.M + 5 * a.k + 8) + 4 * a.M
  let term (u : ℕ) (hu : u < a.M) (b : Fin I.n) : ℕ :=
    (muCoeff tParam I.d a.k)[u]'(by rw [length_muCoeff, ← hM]; exact hu) *
      (monomialVec I.d a.k I.right[b.val])[u]'(by rw [length_monomialVec, ← hM]; exact hu)
  exact Memory.FramedTriple.iterate (body := accumRightStep) (safe := AccumRightStepSafe)
    (w := w) (d := a) (c := cStep) (n := I.n) (a₀ := 0) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧
      (∀ u < a.dThin, ∀ J < a.N, t.mem (matRBase + (u * a.N + J)) < 2 ^ a.k) ∧
      (∀ u (hu : u < a.M), ∀ J < a.N, t.mem (matRBase + (u * a.N + J)) ≡
          ∑ b : Fin I.n, (if b.val / a.s1 = J then term u hu b else 0) [MOD 2 ^ a.k]) ∧
      (∀ u, a.M ≤ u → u < a.dThin → ∀ J < a.N, t.mem (matRBase + (u * a.N + J)) = 0))
    (fun bCnt curB t => t.frontier = s.frontier ∧ curB = bCnt ∧
      (∀ u < a.dThin, ∀ J < a.N, t.mem (matRBase + (u * a.N + J)) < 2 ^ a.k) ∧
      (∀ u (hu : u < a.M), ∀ J < a.N, t.mem (matRBase + (u * a.N + J)) ≡
          ∑ b : Fin I.n, (if b.val < bCnt ∧ b.val / a.s1 = J then term u hu b else 0)
            [MOD 2 ^ a.k]) ∧
      (∀ u, a.M ≤ u → u < a.dThin → ∀ J < a.N, t.mem (matRBase + (u * a.N + J)) = 0))
    ⟨rfl, rfl,
      fun u hu J hJ => by rw [hmatR0 _ (grid_idx_lt hu hJ)]; exact Nat.two_pow_pos a.k,
      fun u hu J hJ => by
        rw [hmatR0 _ (grid_idx_lt (lt_of_lt_of_le hu hM_le) hJ)]; simp [Nat.ModEq],
      fun u _ hu J hJ => hmatR0 _ (grid_idx_lt hu hJ)⟩
    (fun bCnt hbCnt curB t ⟨htfr, hcurB, ht_lt, ht_mod, ht_zero⟩ ⟨_, hframe⟩ => by
      subst curB
      have hb_mul : (bCnt + 1) * I.d ≤ I.n * I.d := Nat.mul_le_mul_right I.d hbCnt
      have hJ_lt : bCnt / a.s1 < a.N :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le hbCnt (Nat.mul_comm a.s1 a.N ▸ hn_cov))
      let mv : MonomialVecArgs := ⟨a.rightBase + bCnt * a.d, a.d, a.k, srcBase, dstBase, lenBase,
        nextLenBase⟩
      have ht_rb : ∀ coord : Fin mv.d, t.mem (mv.vecBase + coord.val) =
          (I.right[bCnt] (coord.cast hd)).toNat := fun coord => by
        have hcv : coord.val < I.d := by have := coord.isLt; dsimp only [mv] at this; omega
        have hlt : bCnt * I.d + coord.val < I.n * I.d := by nlinarith only [hb_mul, hcv]
        have haddr : mv.vecBase + coord.val = a.rightBase + (bCnt * I.d + coord.val) := by
          have hbd : bCnt * a.d = bCnt * I.d := by rw [hd]
          dsimp only [mv]; omega
        rw [haddr, hframe _ (by omega) (by dsimp only [S]; simp only [Set.mem_Ico]; omega)]
        exact hmemR ⟨bCnt, hbCnt⟩ (coord.cast hd)
      obtain ⟨hmv_s, hmv_tr⟩ := monomialVecProg_spec mv (fun c => I.right[bCnt] (c.cast hd)) t
        (by dsimp only [mv, srcBase]; rw [hd]; nlinarith only [hb_mul, hrb, hmu_mv])
        (by dsimp only [mv, srcBase, dstBase]; rw [hd, ← hM]; omega)
        (by dsimp only [mv, dstBase, lenBase]; rw [hd, ← hM]; omega)
        (by dsimp only [mv, lenBase, nextLenBase]; omega)
        (by dsimp only [mv, nextLenBase, lenBase, dstBase, srcBase]; rw [htfr]; omega) ht_rb
        (hfit.of_le (by dsimp only [mv]; rw [htfr, hd, ← hM]; omega))
      obtain ⟨_, _, hmod_mv, ht1_fr, _, _, ht1_vec⟩ := framedTriple_iff_realization.mp hmv_tr
      generalize ht1_def : (Memory.spec 0).clientState t (monomialVecProg mv) = t1
        at hmod_mv ht1_fr ht1_vec
      have ht1_fr_eq : t1.frontier = s.frontier := ht1_fr.trans htfr
      have ht1_mu : ∀ u < a.M, t1.mem (a.muBase + u) = s.mem (a.muBase + u) := fun u hu => by
        rw [hmod_mv.2 _ (by rw [htfr]; omega)
          (by dsimp only [mv, srcBase, nextLenBase]; simp only [Set.mem_Ico]; omega),
          hframe _ (by omega) (by dsimp only [S]; simp only [Set.mem_Ico]; omega)]
      have ht1_matR : ∀ idx < a.dThin * a.N, t1.mem (matRBase + idx) = t.mem (matRBase + idx) :=
        fun idx hidx => hmod_mv.2 _ (by rw [htfr]; omega)
          (by dsimp only [mv, srcBase, nextLenBase, matRBase]; simp only [Set.mem_Ico]; omega)
      let col : AccumColArgs := ⟨a.muBase, srcBase, matRBase, a.N, bCnt / a.s1, a.mod2k⟩
      obtain ⟨hcol_s, hcol_tr⟩ := accumColInner_spec col a.M a.dThin t1 h2k_pos hJ_lt hM_le
        (by dsimp only [col, matRBase, nextLenBase, lenBase, dstBase, srcBase]; omega)
        (by dsimp only [col, matRBase, nextLenBase, lenBase, dstBase, srcBase]; omega)
        (by dsimp only [col]; rw [ht1_fr_eq]; omega)
        (fun u hu => by dsimp only [col]; rw [ht1_mu u hu, hmod2k]; exact hmu_lt_init u hu)
        (fun u hu => by
          dsimp only [col]; rw [ht1_vec u (by dsimp only [mv]; rw [hd, ← hM]; exact hu)]
          exact mem_monomialVec_le_one (List.getElem_mem _))
        (fun u hu J' hJ' => by
          dsimp only [col]; rw [ht1_matR _ (grid_idx_lt hu hJ'), hmod2k]; exact ht_lt u hu J' hJ')
        (hfit.of_le (by dsimp only [col]; rw [ht1_fr_eq, hmod2k]; omega))
      refine ⟨⟨hs1_pos, hfit.of_le (by
          dsimp only; rw [hd]; have := Nat.mul_le_mul_right I.d hbCnt.le; omega),
        hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
        hmv_s, by rw [ht1_def]; exact hcol_s⟩, ?_⟩
      unfold accumRightStep; dsimp only
      refine (Memory.FramedTriple.seq (c₂ := 4 * a.M + 0) hmv_tr
        (Set.Ico_subset_Ico le_rfl (by
          dsimp only [mv, srcBase, dstBase, lenBase, nextLenBase, matRBase]; omega)) ?_).mono
        (by dsimp only [mv, cStep]; rw [hd, ← hM]; omega) fun _ _ => id
      rw [ht1_def]
      refine Memory.FramedTriple.call hcol_tr
        (Set.Ico_subset_Ico (by
          dsimp only [col, mv, matRBase, nextLenBase, lenBase, dstBase, srcBase]; omega) le_rfl)
        fun _ t2 ⟨ht2_fr, ht2_lt, ht2_mod, ht2_rest⟩ _ =>
          Memory.FramedTriple.pure (c := 0) ⟨ht2_fr.trans ht1_fr_eq, rfl,
            fun u hu J hJ => by rw [← hmod2k]; exact ht2_lt u hu J hJ,
            accumRight_step_mod_post a I s t t1 t2 hd hmod2k hM hM_le hbCnt hJ_lt hmu_mem ht_mod
              ht1_mu ht1_vec ht1_matR ht2_mod ht2_rest,
            fun u hMu hu J hJ => by
              rw [ht2_rest u hu J hJ (Or.inr hMu), ht1_matR _ (grid_idx_lt hu hJ)]
              exact ht_zero u hMu hu J hJ⟩)
    (fun _ t ⟨htfr, _, ht_lt, ht_mod, ht_zero⟩ _ => ⟨htfr, ht_lt, fun u hu J hJ => by
      simpa only [Fin.is_lt, true_and] using ht_mod u hu J hJ, ht_zero⟩)
private theorem recover_block_card_and_mod {tParam k1 s1 k m S_aghp J raw : ℕ}
    (I : ChanOVInstance) (aVec : Cslib.BitString I.d) (hm : m = 2 * 3 ^ tParam) (hs1 : s1 = 2 ^ k1)
    (hS : S_aghp = 2 ^ (2 * m)) (hk : k = k1 + 2 * m + 1)
    (hraw : raw ≡ ∑ b : Fin I.n, (if b.val / s1 = J then ∑ u : Fin (monomialCount I.d k),
          (muCoeff tParam I.d k)[u.val]'(by rw [length_muCoeff]; exact u.isLt) *
          (monomialVec I.d k aVec)[u.val]'(by rw [length_monomialVec]; exact u.isLt) *
          (monomialVec I.d k I.right[b.val])[u.val]'(by rw [length_monomialVec]; exact u.isLt)
       else 0) [MOD 2 ^ k]) :
    let lo := if I.n ≤ J * s1 then I.n else J * s1
    let hi := if I.n ≤ (J + 1) * s1 then I.n else (J + 1) * s1
    let bsz := hi - lo
    let blk : Finset (Fin I.n) := Finset.univ.filter fun b => b.val / s1 = J
    let zFn : Fin I.n → Cslib.BitString I.d := fun b c => aVec c && I.right[b.val] c
    blk.card = bsz ∧ bsz ≤ s1 ∧
    raw % 2 ^ k = ∑ b ∈ blk, aghpEvenCount tParam I.d (zFn b) := by
  intro lo hi bsz blk zFn
  have hs1_pos : 0 < s1 := hs1 ▸ Nat.two_pow_pos k1
  have hk_pos : 1 ≤ k := by omega
  have hdiv_iff : ∀ v : ℕ, v / s1 = J ↔ J * s1 ≤ v ∧ v < (J + 1) * s1 := fun v => by
    have hdm : (v / s1) * s1 + v % s1 = v := by rw [Nat.mul_comm]; exact Nat.div_add_mod v s1
    have hrem := Nat.mod_lt v hs1_pos
    constructor
    · intro heq; rw [heq] at hdm; rw [Nat.add_one_mul]; omega
    · rintro ⟨h1, h2⟩
      have hlt1 := Nat.lt_of_mul_lt_mul_right (by omega : (v / s1) * s1 < (J + 1) * s1)
      have hlt2 := Nat.lt_of_mul_lt_mul_right
        (by rw [Nat.add_one_mul]; omega : J * s1 < (v / s1 + 1) * s1)
      omega
  have hblk_card : blk.card = bsz := by
    have hbij : blk.card = (Finset.Ico lo hi).card :=
      Finset.card_bij (fun (b : Fin I.n) _ => b.val)
        (fun b hb => by
          have hbJ := (hdiv_iff b.val).mp (Finset.mem_filter.mp hb).2
          have hbn := b.isLt
          rw [Finset.mem_Ico]; dsimp only [lo, hi]; split_ifs <;> omega)
        (fun _ _ _ _ h => Fin.ext h)
        (fun v hv => by
          rw [Finset.mem_Ico] at hv
          have hv_b : J * s1 ≤ v ∧ v < (J + 1) * s1 ∧ v < I.n := by
            dsimp only [lo, hi] at hv
            have hstep : (J + 1) * s1 = J * s1 + s1 := Nat.add_one_mul J s1
            split_ifs at hv <;> omega
          exact ⟨⟨v, hv_b.2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hdiv_iff v).mpr ⟨hv_b.1, hv_b.2.1⟩⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  have hbsz_le : bsz ≤ s1 := by
    dsimp only [bsz, lo, hi]
    have : (J + 1) * s1 = J * s1 + s1 := Nat.add_one_mul J s1
    split_ifs <;> omega
  let Y := ∑ b ∈ blk, aghpEvenCount tParam I.d (zFn b)
  have heven_le : ∀ z : Cslib.BitString I.d, aghpEvenCount tParam I.d z ≤ S_aghp := fun z => by
    unfold aghpEvenCount; rw [← hm, hS, two_mul, pow_add]
    calc _ ≤ ∑ _x ∈ Finset.range (2 ^ m), ∑ _y ∈ Finset.range (2 ^ m), 1 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> decide
      _ = 2 ^ m * 2 ^ m := by simp
  have hY_lt : Y < 2 ^ k := by
    have hle : Y ≤ bsz * S_aghp := by
      rw [← hblk_card]
      calc Y ≤ ∑ _b ∈ blk, S_aghp := Finset.sum_le_sum fun b _ => heven_le (zFn b)
        _ = blk.card * S_aghp := by simp
    have hprod : bsz * S_aghp ≤ 2 ^ (k1 + 2 * m) := calc
      bsz * S_aghp ≤ s1 * S_aghp := Nat.mul_le_mul_right _ hbsz_le
      _ = 2 ^ (k1 + 2 * m) := by rw [hs1, hS, ← pow_add]
    exact lt_of_le_of_lt (hle.trans hprod) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hmod_Y : raw % 2 ^ k ≡ Y [MOD 2 ^ k] := by
    refine (Nat.mod_modEq raw (2 ^ k)).trans (hraw.trans ?_)
    rw [← Finset.sum_filter]
    have hsum_mod : ∀ (T : Finset (Fin I.n)), (∑ b ∈ T, ∑ u : Fin (monomialCount I.d k),
          (muCoeff tParam I.d k)[u.val]'(by rw [length_muCoeff]; exact u.isLt) *
          (monomialVec I.d k aVec)[u.val]'(by rw [length_monomialVec]; exact u.isLt) *
          (monomialVec I.d k I.right[b.val])[u.val]'(by rw [length_monomialVec]; exact u.isLt)) ≡
        ∑ b ∈ T, aghpEvenCount tParam I.d (zFn b) [MOD 2 ^ k] := by
      intro T; classical
      induction T using Finset.induction_on with
      | empty => rfl
      | insert b T hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb]
        exact (sum_muCoeff_mul_monomialVec_modEq hk_pos aVec I.right[b.val]).add ih
    exact hsum_mod blk
  exact ⟨hblk_card, hbsz_le, hmod_Y.eq_of_lt_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k)) hY_lt⟩

private theorem recover_block_orth_eq {tParam k1 s1 k m S_aghp J raw : ℕ}
    (I : ChanOVInstance) (aVec : Cslib.BitString I.d) (hm : m = 2 * 3 ^ tParam) (hs1 : s1 = 2 ^ k1)
    (hS : S_aghp = 2 ^ (2 * m)) (hk : k = k1 + 2 * m + 1)
    (hbias : 2 * s1 * ((I.d - 1) * 2 ^ m) < S_aghp)
    (hraw : raw ≡ ∑ b : Fin I.n, (if b.val / s1 = J then ∑ u : Fin (monomialCount I.d k),
          (muCoeff tParam I.d k)[u.val]'(by rw [length_muCoeff]; exact u.isLt) *
          (monomialVec I.d k aVec)[u.val]'(by rw [length_monomialVec]; exact u.isLt) *
          (monomialVec I.d k I.right[b.val])[u.val]'(by rw [length_monomialVec]; exact u.isLt)
       else 0) [MOD 2 ^ k]) : let lo := if I.n ≤ J * s1 then I.n else J * s1
    let hi := if I.n ≤ (J + 1) * s1 then I.n else (J + 1) * s1
    let bsz := hi - lo
    bsz * S_aghp ≤ 2 * (raw % 2 ^ k) + S_aghp / 2 ∧ (2 * (raw % 2 ^ k) + S_aghp / 2) / S_aghp - bsz
    =
      ∑ b : Fin I.n, if b.val / s1 = J ∧ isOrthogonal aVec I.right[b.val] then 1 else 0 := by
  intro lo hi bsz
  have hm_ge2 : 2 ≤ m := by
    have : 1 ≤ 3 ^ tParam := Nat.one_le_pow tParam 3 (by decide); omega
  let blk : Finset (Fin I.n) := Finset.univ.filter fun b => b.val / s1 = J
  let zFn : Fin I.n → Cslib.BitString I.d := fun b c => aVec c && I.right[b.val] c
  let Y := ∑ b ∈ blk, aghpEvenCount tParam I.d (zFn b)
  obtain ⟨hblk_card, hbsz_le, hraw_eq_Y⟩ := recover_block_card_and_mod I aVec hm hs1 hS hk hraw
  rw [hraw_eq_Y]
  let blkO := blk.filter fun b => isOrthogonal aVec I.right[b.val] = true
  let blkN := blk.filter fun b => ¬(isOrthogonal aVec I.right[b.val] = true)
  have hcard_split : blkO.card + blkN.card = bsz := by
    dsimp only [bsz]; rw [← hblk_card]
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      Finset.sum_filter_add_sum_filter_not blk (fun b => isOrthogonal aVec I.right[b.val] = true)
        (fun _ => (1 : ℕ))
  have hc_le : blkO.card ≤ bsz := by omega
  have hY_split : Y = ∑ b ∈ blkO, aghpEvenCount tParam I.d (zFn b) +
      ∑ b ∈ blkN, aghpEvenCount tParam I.d (zFn b) :=
    (Finset.sum_filter_add_sum_filter_not blk (fun b => isOrthogonal aVec I.right[b.val] = true)
      (fun b => aghpEvenCount tParam I.d (zFn b))).symm
  have h2m_split : 2 * 2 ^ (2 * m - 1) = S_aghp := by
    rw [hS, ← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
  have hm_split : 2 * ((I.d - 1) * 2 ^ (m - 1)) = (I.d - 1) * 2 ^ m := calc
    2 * ((I.d - 1) * 2 ^ (m - 1)) = (I.d - 1) * (2 * 2 ^ (m - 1)) := by ring
    _ = (I.d - 1) * 2 ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hsumO : ∑ b ∈ blkO, 2 * aghpEvenCount tParam I.d (zFn b) = blkO.card * (2 * S_aghp) := by
    calc _ = ∑ _b ∈ blkO, 2 * S_aghp := Finset.sum_congr rfl fun b hb => by
          have ho : ∀ j : Fin I.d, !(aVec j && I.right[b.val] j) = true := by
            have := (Finset.mem_filter.mp hb).2; unfold isOrthogonal at this
            exact of_decide_eq_true this
          have hz_false : ∀ j : Fin I.d, zFn b j = false := fun j => by
            have hj := ho j; dsimp only [zFn]
            cases hb1 : aVec j <;> cases hb2 : I.right[b.val] j <;> simp [hb1, hb2] at hj ⊢
          have hag := (aghp_evenCount_exact_and_biased tParam I.d (zFn b)).1 hz_false
          dsimp only at hag; unfold aghpEvenCount aghpVec; rw [hag, ← hm, hS]
      _ = blkO.card * (2 * S_aghp) := by simp
  have hno_bounds : ∀ b ∈ blkN,
      S_aghp ≤ 2 * aghpEvenCount tParam I.d (zFn b) ∧
        2 * aghpEvenCount tParam I.d (zFn b) ≤ S_aghp + (I.d - 1) * 2 ^ m := fun b hb => by
    have hno := (Finset.mem_filter.mp hb).2
    have hz_true : ∃ j : Fin I.d, zFn b j = true := by
      by_contra hall; push Not at hall; refine hno ?_
      unfold isOrthogonal; rw [decide_eq_true_eq]; intro j; have hj := hall j
      dsimp only [zFn] at hj
      cases hb1 : aVec j <;> cases hb2 : I.right[b.val] j <;> simp [hb1, hb2] at hj ⊢
    obtain ⟨hlo, hhi⟩ := (aghp_evenCount_exact_and_biased tParam I.d (zFn b)).2 hz_true
    unfold aghpEvenCount aghpVec; dsimp only at hlo hhi; simp_rw [← hm]
    refine ⟨?_, ?_⟩
    · have hmul2 := Nat.mul_le_mul_left 2 hlo; rwa [← hm, h2m_split] at hmul2
    · have hmul2 := Nat.mul_le_mul_left 2 hhi; rwa [Nat.mul_add, ← hm, h2m_split, hm_split] at hmul2
  have hsumN_lo : blkN.card * S_aghp ≤ ∑ b ∈ blkN, 2 * aghpEvenCount tParam I.d (zFn b) := by
    calc blkN.card * S_aghp = ∑ _b ∈ blkN, S_aghp := by simp
      _ ≤ ∑ b ∈ blkN, 2 * aghpEvenCount tParam I.d (zFn b) :=
          Finset.sum_le_sum fun b hb => (hno_bounds b hb).1
  have hsumN_hi : ∑ b ∈ blkN, 2 * aghpEvenCount tParam I.d (zFn b) ≤
      blkN.card * (S_aghp + (I.d - 1) * 2 ^ m) := by
    calc _ ≤ ∑ _b ∈ blkN, (S_aghp + (I.d - 1) * 2 ^ m) :=
          Finset.sum_le_sum fun b hb => (hno_bounds b hb).2
      _ = blkN.card * (S_aghp + (I.d - 1) * 2 ^ m) := by simp
  have h2Y_eq : 2 * Y = ∑ b ∈ blkO, 2 * aghpEvenCount tParam I.d (zFn b) + ∑ b ∈ blkN, 2 *
      aghpEvenCount tParam I.d (zFn b) := by
    rw [hY_split, Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
  have h2Y_lo : (bsz + blkO.card) * S_aghp ≤ 2 * Y := by
    have hid : blkO.card * (2 * S_aghp) + blkN.card * S_aghp = (bsz + blkO.card) * S_aghp := by
      rw [← hcard_split]; ring
    linarith only [h2Y_eq, hsumO, hsumN_lo, hid]
  have h2Y_hi : 2 * Y ≤ (bsz + blkO.card) * S_aghp + (bsz - blkO.card) * ((I.d - 1) * 2 ^ m) := by
    have hid1 : blkO.card * (2 * S_aghp) + blkN.card * (S_aghp + (I.d - 1) * 2 ^ m) = (blkO.card +
      blkN.card + blkO.card) * S_aghp + blkN.card * ((I.d - 1) * 2 ^ m) := by ring
    have hid2 : blkN.card = bsz - blkO.card := by omega
    conv_rhs at hid1 => rw [hcard_split, hid2]
    linarith only [h2Y_eq, hsumO, hsumN_hi, hid1]
  have hrec := exact_block_count_recovery (Y := Y) ⟨2 ^ (2 * m - 1), h2m_split.symm⟩
    (hS ▸ Nat.two_pow_pos (2 * m)) hbsz_le hc_le hbias (by
    rw [abs_le]; constructor
    · have hle : (((bsz + blkO.card) * S_aghp : ℕ) : ℤ) ≤ 2 * (Y : ℤ) := by exact_mod_cast h2Y_lo
      have hnn : (0 : ℤ) ≤ (((bsz - blkO.card) * ((I.d - 1) * 2 ^ m) : ℕ) : ℤ) := Nat.cast_nonneg _
      linarith
    · have hhi : 2 * (Y : ℤ) ≤ (((bsz + blkO.card) * S_aghp : ℕ) : ℤ) + (((bsz - blkO.card) * ((I.d
        - 1) * 2 ^ m) : ℕ) : ℤ) := by exact_mod_cast h2Y_hi
      linarith)
  have hcard_eq_sum : blkO.card = ∑ b : Fin I.n, if b.val / s1 = J ∧ isOrthogonal aVec
      I.right[b.val] then 1 else 0 := by
    dsimp only [blkO, blk]; rw [Finset.filter_filter, Finset.card_filter]
  rw [hcard_eq_sum] at hrec
  exact hrec
private structure FillLeftArgs where (leftBase n d k N M dThin qBatch mvScratch : ℕ)
private word_enc_structure encFillLeftArgs : FillLeftArgs where
  leftBase : wordWords, n : wordWords, d : wordWords, k : wordWords,
  N : wordWords, M : wordWords, dThin : wordWords, qBatch : wordWords, mvScratch : wordWords
private instance : WordEncoding FillLeftArgs := ⟨9, encFillLeftArgs⟩
private def fillLeftRowStep (p : FillLeftArgs × ℕ) : Memory.Prog ℕ :=
  let a := Prod.fst p
  let rowI := Prod.snd p
  let aIdx := a.qBatch * a.N + rowI
  let srcBase := a.mvScratch
  let dstBase := srcBase + a.dThin
  let lenBase := dstBase + a.dThin
  let nextLenBase := lenBase + (a.k + 1)
  let matLBase := nextLenBase + (a.k + 1)
  if aIdx < a.n then do
    let _ ← monomialVecProg ⟨a.leftBase + aIdx * a.d, a.d, a.k, srcBase, dstBase, lenBase,
     nextLenBase⟩
    addSliceProg ((srcBase, matLBase + rowI * a.dThin), a.M)
    pure (rowI + 1)
  else
    pure (rowI + 1)
private def FillLeftRowSafe (w : ℕ) (p : FillLeftArgs × ℕ) (s : Memory.State) : Prop := let a :=
  (Prod.fst p); let rowI := (Prod.snd p); let aIdx := (a.qBatch * a.N + rowI); let srcBase :=
  (a.mvScratch); let dstBase := (srcBase + a.dThin); let lenBase := (dstBase + a.dThin); let
  nextLenBase := (lenBase + (a.k + 1))
  let matLBase := (nextLenBase + (a.k + 1))
  let mv :
  MonomialVecArgs := (⟨a.leftBase + aIdx * a.d, a.d, a.k, srcBase, dstBase, lenBase, nextLenBase⟩)
  let s1 := ((Memory.spec 0).clientState s (monomialVecProg mv))
  Fits w aIdx ∧ Fits w (rowI + 1) ∧
  (aIdx < a.n → Fits w (a.leftBase + aIdx * a.d) ∧ Fits w (matLBase + rowI * a.dThin) ∧
  MonomialVecSafe w mv s ∧ AddSliceSafe w ((srcBase, matLBase + rowI * a.dThin), a.M) s1)
private theorem fillLeftRowStep_realizes : Realizes .exact fillLeftRowStep WordEncoding.encode
  WordEncoding.encode FillLeftRowSafe (fun p _ => (Prod.fst p).d * ((Prod.fst p).k + 2) + 4) := by
  unfold fillLeftRowStep
  realize [monomialVecProg_realizes, addSliceProg_realizes]
  all_goals
    rcases d with ⟨a, rowI⟩
    rcases h with ⟨haIdx, hr1, hbr⟩
    dsimp only at *
    by_cases hlt : a.qBatch * a.N + rowI < a.n
    · obtain ⟨hlb, hml, hmv, hadd⟩ := hbr hlt
      simp only [ite_eq_left hlt] at *
      first | contradiction | assumption | fits | omega
    · first | contradiction | (simp only [ite_eq_right hlt] at *; first | fits | omega)
private theorem fillLeft_step_hit_post {cnt : ℕ} (a : FillLeftArgs) (I : ChanOVInstance)
    (s t t1 t2 : Memory.State) (hd : a.d = I.d) (hM : a.M = monomialCount I.d a.k)
    (hM_le : a.M ≤ a.dThin)
    (hfr : a.mvScratch + 2 * a.dThin + 2 * (a.k + 1) + a.N * a.dThin ≤ s.frontier)
    (hcnt : cnt < a.N) (ht1_fr_eq : t1.frontier = s.frontier)
    (ht_le1 : ∀ idx < a.N * a.dThin,
      t.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + idx) ≤ 1)
    (ht_done : ∀ (rowI : Fin a.N) (u : Fin a.dThin) (haIdx : a.qBatch * a.N + rowI.val < I.n),
      rowI.val < cnt →
      t.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) +
        (rowI.val * a.dThin + u.val)) =
        if hu : u.val < a.M then
          (monomialVec I.d a.k I.left[a.qBatch * a.N + rowI.val])[u.val]'(by
            rw [length_monomialVec, ← hM]; exact hu)
        else 0)
    (ht_rest : ∀ rowI, cnt ≤ rowI → rowI < a.N → ∀ u < a.dThin,
      t.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + (rowI * a.dThin + u)) = 0)
    (ht1_matL : ∀ idx < a.N * a.dThin,
      t1.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + idx) =
      t.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + idx))
    (hlt' : a.qBatch * a.N + cnt < I.n)
    (ht1_vec : ∀ u (hu : u < monomialCount a.d a.k), t1.mem (a.mvScratch + u) =
      (monomialVec a.d a.k (fun c => I.left[a.qBatch * a.N + cnt] (c.cast hd)))[u]'(by
        rw [length_monomialVec]; exact hu))
    (ht1_sum_le1 : ∀ u < a.M,
      t1.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + cnt * a.dThin + u) +
        t1.mem (a.mvScratch + u) ≤ 1)
    (ht2_add : ∀ u < a.M,
      t2.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + cnt * a.dThin + u) =
      t1.mem (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + cnt * a.dThin + u) +
        t1.mem (a.mvScratch + u))
    (hmod_add : Memory.Modifies
      (Set.Ico (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + cnt * a.dThin)
        (a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + cnt * a.dThin + a.M)) t1 t2) :
    let matLBase := a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1)
    (∀ idx < a.N * a.dThin, t2.mem (matLBase + idx) ≤ 1) ∧
    (∀ (rowI : Fin a.N) (u : Fin a.dThin) (haIdx : a.qBatch * a.N + rowI.val < I.n),
      rowI.val < cnt + 1 → t2.mem (matLBase + (rowI.val * a.dThin + u.val)) =
        if hu : u.val < a.M then
          (monomialVec I.d a.k I.left[a.qBatch * a.N + rowI.val])[u.val]'(by
            rw [length_monomialVec, ← hM]; exact hu)
        else 0) ∧
    (∀ rowI, cnt + 1 ≤ rowI → rowI < a.N → ∀ u < a.dThin,
      t2.mem (matLBase + (rowI * a.dThin + u)) = 0) := by
  intro matLBase
  refine ⟨fun idx hidx => ?_, fun rowI u haI hr_lt => ?_, fun rowI hr_ge hr_lt u hu => ?_⟩
  · by_cases hmem_in : matLBase + idx ∈
        Set.Ico (matLBase + cnt * a.dThin) (matLBase + cnt * a.dThin + a.M)
    · simp only [Set.mem_Ico] at hmem_in
      set u := idx - cnt * a.dThin
      have hu : u < a.M := by omega
      have haddr : matLBase + idx = matLBase + cnt * a.dThin + u := by omega
      rw [haddr, ht2_add u hu]
      exact ht1_sum_le1 u hu
    · rw [hmod_add.2 _ (by rw [ht1_fr_eq]; omega) hmem_in, ht1_matL idx hidx]
      exact ht_le1 idx hidx
  · have hidx_lt : rowI.val * a.dThin + u.val < a.N * a.dThin := grid_idx_lt rowI.isLt u.isLt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr_lt with hprev | heq
    · have hnot : matLBase + (rowI.val * a.dThin + u.val) ∉
          Set.Ico (matLBase + cnt * a.dThin) (matLBase + cnt * a.dThin + a.M) := by
        have h1 : (rowI.val + 1) * a.dThin ≤ cnt * a.dThin := Nat.mul_le_mul_right _ hprev
        have h2 : rowI.val * a.dThin + u.val < cnt * a.dThin := by
          rw [Nat.add_one_mul] at h1; have := u.isLt; omega
        simp only [Set.mem_Ico]; omega
      rw [hmod_add.2 _ (by rw [ht1_fr_eq]; omega) hnot, ht1_matL _ hidx_lt]
      exact ht_done rowI u haI hprev
    · by_cases huM : u.val < a.M
      · rw [dite_eq_left huM]
        have haddr : matLBase + (rowI.val * a.dThin + u.val) =
            matLBase + cnt * a.dThin + u.val := by rw [heq]; omega
        have haddr2 : matLBase + cnt * a.dThin + u.val =
            matLBase + (cnt * a.dThin + u.val) := Nat.add_assoc _ _ _
        have hmvec_eq : monomialVec a.d a.k (fun c => I.left[a.qBatch * a.N + cnt] (c.cast hd)) =
            monomialVec I.d a.k I.left[a.qBatch * a.N + rowI.val] := by
          simp only [heq]; exact monomialVec_cast hd a.k _
        rw [haddr, ht2_add u.val huM, haddr2, ht1_matL _ (by rw [← heq]; exact hidx_lt),
          ht_rest cnt le_rfl hcnt u.val u.isLt, zero_add,
          ht1_vec u.val (by rw [hd, ← hM]; exact huM)]
        exact list_getElem_eq_of_eq hmvec_eq
      · rw [dite_eq_right huM]
        have hnot : matLBase + (rowI.val * a.dThin + u.val) ∉
            Set.Ico (matLBase + cnt * a.dThin) (matLBase + cnt * a.dThin + a.M) := by
          rw [heq]; simp only [Set.mem_Ico]; omega
        rw [hmod_add.2 _ (by rw [ht1_fr_eq]; omega) hnot, ht1_matL _ hidx_lt, heq]
        exact ht_rest cnt le_rfl hcnt u.val u.isLt
  · have hidx_lt : rowI * a.dThin + u < a.N * a.dThin := grid_idx_lt hr_lt hu
    have hnot : matLBase + (rowI * a.dThin + u) ∉
        Set.Ico (matLBase + cnt * a.dThin) (matLBase + cnt * a.dThin + a.M) := by
      have h1 : (cnt + 1) * a.dThin ≤ rowI * a.dThin := Nat.mul_le_mul_right _ hr_ge
      have h2 : cnt * a.dThin + a.M ≤ rowI * a.dThin := by rw [Nat.add_one_mul] at h1; omega
      simp only [Set.mem_Ico]; omega
    rw [hmod_add.2 _ (by rw [ht1_fr_eq]; omega) hnot, ht1_matL _ hidx_lt]
    exact ht_rest rowI (by omega) hr_lt u hu

private theorem fillLeft_spec {w : ℕ} (a : FillLeftArgs) (I : ChanOVInstance) (s : Memory.State) (hn
  : a.n = I.n) (hd : a.d = I.d) (hM : a.M = monomialCount I.d a.k) (hM_le : a.M ≤ a.dThin) (hlb :
  a.leftBase + I.n * I.d ≤ a.mvScratch) (hfr : a.mvScratch + 2 * a.dThin + 2 * (a.k + 1) + a.N *
  a.dThin ≤ s.frontier) (hmemL : ∀ (i : Fin I.n) (coord : Fin I.d), s.mem (a.leftBase + (i.val * I.d
  + coord.val)) = (I.left[i.val] coord).toNat) (hmatL0 : ∀ idx < a.N * a.dThin, s.mem (a.mvScratch +
  a.dThin + a.dThin + (a.k + 1) + (a.k + 1) + idx) = 0) (hfit : Fits w (s.frontier + a.qBatch * a.N
  + a.N + 2 * a.dThin + I.d + a.k + 16)) :
    let matLBase := a.mvScratch + a.dThin + a.dThin + (a.k + 1) + (a.k + 1)
    iterationSafe fillLeftRowStep FillLeftRowSafe w a a.N 0 s ∧
    Memory.FramedTriple w s (iterate fillLeftRowStep a a.N 0)
      (((I.d + 1) * ((4 * a.k + 2) * a.M + 5 * a.k + 8) + 3 * a.M) * a.N)
      (Set.Ico a.mvScratch (matLBase + a.N * a.dThin)) fun _ t => t.frontier = s.frontier ∧
        (∀ idx < a.N * a.dThin, t.mem (matLBase + idx) ≤ 1) ∧
        (∀ (rowI : Fin a.N) (u : Fin a.dThin) (haIdx : a.qBatch * a.N + rowI.val < I.n),
          t.mem (matLBase + (rowI.val * a.dThin + u.val)) = if hu : u.val < a.M then
              (monomialVec I.d a.k I.left[a.qBatch * a.N + rowI.val])[u.val]'(by
                rw [length_monomialVec, ← hM]; exact hu)
            else 0) := by
  intro matLBase
  let srcBase := a.mvScratch
  let dstBase := srcBase + a.dThin
  let lenBase := dstBase + a.dThin
  let nextLenBase := lenBase + (a.k + 1)
  let S : Set ℕ := Set.Ico a.mvScratch (matLBase + a.N * a.dThin)
  let cStep := (I.d + 1) * ((4 * a.k + 2) * a.M + 5 * a.k + 8) + 3 * a.M
  let cellVal (rowI : Fin a.N) (u : Fin a.dThin) (haIdx : a.qBatch * a.N + rowI.val < I.n) : ℕ :=
    if hu : u.val < a.M then
      (monomialVec I.d a.k I.left[a.qBatch * a.N + rowI.val])[u.val]'(by
        rw [length_monomialVec, ← hM]; exact hu)
    else 0
  have hloop := Memory.FramedTriple.iterate (body := fillLeftRowStep) (safe := FillLeftRowSafe)
    (w := w) (d := a) (c := cStep) (n := a.N) (a₀ := 0) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧ (∀ idx < a.N * a.dThin, t.mem (matLBase + idx) ≤ 1) ∧
      (∀ (rowI : Fin a.N) (u : Fin a.dThin) (haIdx : a.qBatch * a.N + rowI.val < I.n),
        t.mem (matLBase + (rowI.val * a.dThin + u.val)) = cellVal rowI u haIdx))
    (fun cnt curI t => t.frontier = s.frontier ∧ curI = cnt ∧
      (∀ idx < a.N * a.dThin, t.mem (matLBase + idx) ≤ 1) ∧
      (∀ (rowI : Fin a.N) (u : Fin a.dThin) (haIdx : a.qBatch * a.N + rowI.val < I.n),
        rowI.val < cnt → t.mem (matLBase + (rowI.val * a.dThin + u.val)) = cellVal rowI u haIdx) ∧
      (∀ rowI, cnt ≤ rowI → rowI < a.N → ∀ u < a.dThin,
        t.mem (matLBase + (rowI * a.dThin + u)) = 0))
    ⟨rfl, rfl, fun idx hidx => by rw [hmatL0 idx hidx]; decide, fun _ _ _ h => by omega,
      fun rowI _ hrow u hu => hmatL0 _ (grid_idx_lt hrow hu)⟩
    (fun cnt hcnt curI t ⟨htfr, hcurI, ht_le1, ht_done, ht_rest⟩ ⟨_, hframe⟩ => by
      subst curI
      set aIdx := a.qBatch * a.N + cnt
      by_cases hlt : aIdx < a.n
      · have hlt' : aIdx < I.n := hn ▸ hlt
        have ha_mul : (aIdx + 1) * I.d ≤ I.n * I.d := Nat.mul_le_mul_right I.d hlt'
        have hcnt_mul : (cnt + 1) * a.dThin ≤ a.N * a.dThin := Nat.mul_le_mul_right a.dThin hcnt
        let mv : MonomialVecArgs := ⟨a.leftBase + aIdx * a.d, a.d, a.k, srcBase, dstBase, lenBase,
          nextLenBase⟩
        have ht_lb : ∀ coord : Fin mv.d, t.mem (mv.vecBase + coord.val) =
            (I.left[aIdx] (coord.cast hd)).toNat := fun coord => by
          have hcv : coord.val < I.d := by have := coord.isLt; dsimp only [mv] at this; omega
          have hpos_lt : aIdx * I.d + coord.val < I.n * I.d := by nlinarith only [ha_mul, hcv]
          have haddr : mv.vecBase + coord.val = a.leftBase + (aIdx * I.d + coord.val) := by
            have had : aIdx * a.d = aIdx * I.d := by rw [hd]
            dsimp only [mv]; omega
          rw [haddr, hframe _ (by omega) (by dsimp only [S]; simp only [Set.mem_Ico]; omega)]
          exact hmemL ⟨aIdx, hlt'⟩ (coord.cast hd)
        obtain ⟨hmv_s, hmv_tr⟩ := monomialVecProg_spec mv (fun c => I.left[aIdx] (c.cast hd)) t
          (by dsimp only [mv, srcBase]; rw [hd]; nlinarith only [ha_mul, hlb])
          (by dsimp only [mv, srcBase, dstBase]; rw [hd, ← hM]; omega)
          (by dsimp only [mv, dstBase, lenBase]; rw [hd, ← hM]; omega)
          (by dsimp only [mv, lenBase, nextLenBase]; omega)
          (by dsimp only [mv, nextLenBase, lenBase, dstBase, srcBase]; rw [htfr]; omega) ht_lb
          (hfit.of_le (by dsimp only [mv]; rw [htfr, hd, ← hM]; omega))
        obtain ⟨_, _, hmod_mv, ht1_fr, _, _, ht1_vec⟩ := framedTriple_iff_realization.mp hmv_tr
        generalize ht1_def : (Memory.spec 0).clientState t (monomialVecProg mv) = t1
          at hmod_mv ht1_fr ht1_vec
        have ht1_fr_eq : t1.frontier = s.frontier := ht1_fr.trans htfr
        have ht1_matL : ∀ idx < a.N * a.dThin, t1.mem (matLBase + idx) = t.mem (matLBase + idx) :=
          fun idx hidx => hmod_mv.2 _ (by rw [htfr]; omega)
            (by dsimp only [mv, srcBase, nextLenBase, matLBase]; simp only [Set.mem_Ico]; omega)
        have ht1_sum_le1 : ∀ u < a.M, t1.mem (matLBase + cnt * a.dThin + u) + t1.mem (srcBase + u)
            ≤ 1 := fun u hu => by
          have hu_d : u < a.dThin := lt_of_lt_of_le hu hM_le
          rw [Nat.add_assoc, ht1_matL _ (grid_idx_lt hcnt hu_d), ht_rest cnt le_rfl hcnt u hu_d,
            zero_add, ht1_vec u (by dsimp only [mv]; rw [hd, ← hM]; exact hu)]
          exact mem_monomialVec_le_one (List.getElem_mem _)
        obtain ⟨hadd_s, hadd_tr⟩ := addSliceProg_spec srcBase (matLBase + cnt * a.dThin) a.M 1 t1
          (Or.inl (by dsimp only [srcBase, dstBase, lenBase, nextLenBase, matLBase]; omega))
          (by dsimp only [srcBase, dstBase, lenBase, nextLenBase, matLBase] at hfr ⊢
              rw [ht1_fr_eq]; omega)
          (by have h1 : cnt * a.dThin + a.M ≤ (cnt + 1) * a.dThin := by rw [Nat.add_one_mul]; omega
              dsimp only [srcBase, dstBase, lenBase, nextLenBase, matLBase] at hfr ⊢
              rw [ht1_fr_eq]; omega)
          ht1_sum_le1 (hfit.of_le (by rw [ht1_fr_eq]; omega))
        have hsub_mv : Set.Ico srcBase (nextLenBase + (a.k + 1)) ⊆ S :=
          Set.Ico_subset_Ico le_rfl (by dsimp only [srcBase, nextLenBase, matLBase]; omega)
        have hsub_add : Set.Ico (matLBase + cnt * a.dThin) (matLBase + cnt * a.dThin + a.M) ⊆ S :=
          Set.Ico_subset_Ico (by omega) (by rw [Nat.add_one_mul] at hcnt_mul; omega)
        refine ⟨⟨hfit.of_le (by dsimp only [aIdx]; omega), hfit.of_le (by dsimp only; omega),
          fun _ => ⟨show Fits w (a.leftBase + aIdx * a.d) from hfit.of_le (by
              rw [hd]; have : aIdx * I.d ≤ I.n * I.d := Nat.mul_le_mul_right _ hlt'.le; omega),
            hfit.of_le (by
              dsimp only; have : cnt * a.dThin ≤ a.N * a.dThin := Nat.mul_le_mul_right _ hcnt.le
              omega), hmv_s, by rw [ht1_def]; exact hadd_s⟩⟩, ?_⟩
        unfold fillLeftRowStep; dsimp only; rw [ite_eq_left hlt]
        refine (Memory.FramedTriple.seq (c₂ := 3 * a.M + 0) hmv_tr hsub_mv (by
          rw [ht1_def]
          exact Memory.FramedTriple.call hadd_tr hsub_add fun _ t2 ⟨ht2_fr, ht2_add⟩ hmod_add =>
            Memory.FramedTriple.pure (c := 0) ⟨ht2_fr.trans ht1_fr_eq, rfl,
              fillLeft_step_hit_post a I s t t1 t2 hd hM hM_le hfr hcnt ht1_fr_eq ht_le1 ht_done
                ht_rest ht1_matL hlt' ht1_vec ht1_sum_le1 ht2_add hmod_add⟩)).mono
          (by dsimp only [mv, cStep]; rw [hd, ← hM]; omega) fun _ _ => id
      · refine ⟨⟨hfit.of_le (by dsimp only [aIdx]; omega), hfit.of_le (by dsimp only; omega),
          fun h => absurd h hlt⟩, ?_⟩
        unfold fillLeftRowStep; dsimp only; rw [ite_eq_right hlt]
        refine (Memory.FramedTriple.pure (c := 0) ⟨htfr, rfl, ht_le1, fun rowI u haI hr_lt => ?_,
          fun rowI hr_ge hr_lt u hu => ht_rest rowI (by omega) hr_lt u hu⟩).mono (by omega)
          fun _ _ => id
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr_lt with hprev | heq
        · exact ht_done rowI u haI hprev
        · exact absurd (by rw [← hn, heq] at haI; exact haI) hlt)
    (fun _ t ⟨htfr, _, ht_le1, ht_done, _⟩ _ =>
      ⟨htfr, ht_le1, fun rowI u haI => ht_done rowI u haI rowI.isLt⟩); exact hloop
private structure RecoverArgs where (prodBase outHeader n s1 N mod2k S_aghp qBatch : ℕ)
private word_enc_structure encRecoverArgs : RecoverArgs where
  prodBase : wordWords, outHeader : wordWords, n : wordWords, s1 : wordWords,
  N : wordWords, mod2k : wordWords, S_aghp : wordWords, qBatch : wordWords
private instance : WordEncoding RecoverArgs := ⟨8, encRecoverArgs⟩
private def recoverInnerStep (p : (RecoverArgs × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let a := Prod.fst (Prod.fst p)
  let rowI := Prod.snd (Prod.fst p)
  let J := Prod.fst (Prod.snd p)
  let acc := Prod.snd (Prod.snd p)
  do
    let raw ← Memory.read (a.prodBase + (rowI * a.N + J))
    let yMod := raw % a.mod2k
    let lo := if a.n ≤ J * a.s1 then a.n else J * a.s1
    let hi := if a.n ≤ (J + 1) * a.s1 then a.n else (J + 1) * a.s1
    let bsz := hi - lo
    let cOrth := (2 * yMod + a.S_aghp / 2) / a.S_aghp - bsz
    pure (J + 1, acc + cOrth)
private abbrev RecoverInnerSafe (w : ℕ) (p : (RecoverArgs × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop
  := let a := (Prod.fst (Prod.fst p))
  let rowI := (Prod.snd (Prod.fst p))
  let J := (Prod.fst
  (Prod.snd p)); let acc := (Prod.snd (Prod.snd p)); let addr := (a.prodBase + (rowI * a.N + J));
  let yMod := (s.mem addr % a.mod2k)
  let lo := (if a.n ≤ J * a.s1 then a.n else J * a.s1)
  let hi
  := (if a.n ≤ (J + 1) * a.s1 then a.n else (J + 1) * a.s1)
  let bsz := (hi - lo)
  0 < a.mod2k ∧ 0 <
  a.S_aghp ∧ Fits w 2 ∧ Fits w addr ∧ Fits w (J + 1) ∧ Fits w ((J + 1) * a.s1) ∧ Fits w (2 * yMod +
  a.S_aghp / 2) ∧ bsz ≤ (2 * yMod + a.S_aghp / 2) / a.S_aghp ∧ Fits w (acc + ((2 * yMod + a.S_aghp /
  2) / a.S_aghp - bsz))
private theorem recoverInnerStep_realizes : Realizes .exact recoverInnerStep WordEncoding.encode
  WordEncoding.encode RecoverInnerSafe (fun _ _ => 0) := by
  unfold recoverInnerStep
  realize
  all_goals
    rcases d with ⟨⟨a, rowI⟩, ⟨J, acc⟩⟩
    rcases h with ⟨hmod, hS, h2, haddr, hj1, hJs, hy, hbsz, hacc⟩
    have hJs_add : (J + 1) * a.s1 = J
     * a.s1 + a.s1 := Nat.add_one_mul J a.s1
    dsimp only at *
    first | assumption | omega | (split_ifs at hbsz hacc <;> first | fits | omega)
private def recoverRowStep (p : RecoverArgs × ℕ) : Memory.Prog ℕ :=
  let a := Prod.fst p
  let rowI := Prod.snd p
  let aIdx := a.qBatch * a.N + rowI
  if aIdx < a.n then do
    let res ← iterate recoverInnerStep (a, rowI) a.N (0, 0)
    Memory.write (a.outHeader + 1 + aIdx) (Prod.snd res)
    pure (rowI + 1)
  else
    pure (rowI + 1)
private def RecoverRowSafe (w : ℕ) (p : RecoverArgs × ℕ) (s : Memory.State) : Prop := let a :=
  (Prod.fst p); let rowI := (Prod.snd p); let aIdx := (a.qBatch * a.N + rowI); Fits w 1 ∧ Fits w
  aIdx ∧ Fits w (rowI + 1) ∧ (aIdx < a.n → Fits w (a.outHeader + 1 + aIdx) ∧ iterationSafe
  recoverInnerStep RecoverInnerSafe w (a, rowI) a.N (0, 0) s ∧ (Memory.spec 0).clientState s
  (iterate recoverInnerStep (a, rowI) a.N (0, 0)) = s)
private theorem recoverRowStep_realizes : Realizes .exact recoverRowStep WordEncoding.encode
  WordEncoding.encode RecoverRowSafe (fun p _ => (Prod.fst p).N + 2) := by
  unfold recoverRowStep
  realize [recoverInnerStep_realizes]
  all_goals
    rcases d with ⟨a, rowI⟩
    rcases h with ⟨h1, haIdx, hr1, hbr⟩
    dsimp only at *
    by_cases hlt : a.qBatch * a.N + rowI < a.n
    · obtain ⟨hout, hit, hst⟩ := hbr hlt
      first
      | contradiction
      | assumption
    · first | contradiction | fits
private theorem recoverBatch_inner_loop_spec {w : ℕ} (tParam k1 k m cnt : ℕ) (a : RecoverArgs)
    (I : ChanOVInstance) (s t : Memory.State) (hn : a.n = I.n) (hm : m = 2 * 3 ^ tParam)
    (hs1 : a.s1 = 2 ^ k1) (hS : a.S_aghp = 2 ^ (2 * m)) (hk : k = k1 + 2 * m + 1)
    (hmod2k : a.mod2k = 2 ^ k) (hn_cov : I.n ≤ a.s1 * a.N)
    (hbias : 2 * a.s1 * ((I.d - 1) * 2 ^ m) < a.S_aghp)
    (hdisj : a.outHeader + 1 + I.n ≤ a.prodBase) (hfr : a.prodBase + a.N * a.N ≤ s.frontier)
    (hprod_cong : ∀ (rowI : Fin a.N) (J : Fin a.N) (haI : a.qBatch * a.N + rowI.val < I.n),
      s.mem (a.prodBase + (rowI.val * a.N + J.val)) ≡ ∑ b : Fin I.n,
        (if b.val / a.s1 = J.val then ∑ u : Fin (monomialCount I.d k),
          (muCoeff tParam I.d k)[u.val]'(by rw [length_muCoeff]; exact u.isLt) *
          (monomialVec I.d k I.left[a.qBatch * a.N + rowI.val])[u.val]'(by
            rw [length_monomialVec]; exact u.isLt) *
          (monomialVec I.d k I.right[b.val])[u.val]'(by rw [length_monomialVec]; exact u.isLt)
        else 0) [MOD 2 ^ k])
    (hfit : Fits w (3 * 2 ^ k + a.S_aghp + (a.N + 1) * a.s1 + a.qBatch * a.N + s.frontier +
      I.n + a.N + 16))
    (hcnt : cnt < a.N) (hlt' : a.qBatch * a.N + cnt < I.n) (htfr : t.frontier = s.frontier)
    (hframe : ∀ x < s.frontier, x ∉ Set.Ico (a.outHeader + 1) (a.outHeader + 1 + I.n) →
      t.mem x = s.mem x) :
    let aIdx := a.qBatch * a.N + cnt
    iterationSafe recoverInnerStep RecoverInnerSafe w (a, cnt) a.N (0, 0) t ∧
    Memory.FramedTriple w t (iterate recoverInnerStep (a, cnt) a.N (0, 0)) a.N ∅
      fun res u => u = t ∧ Prod.snd res =
        ∑ b : Fin I.n, if isOrthogonal I.left[aIdx] I.right[b.val] then 1 else 0 := by
  intro aIdx
  have h2k_pos : 0 < a.mod2k := hmod2k ▸ Nat.two_pow_pos k
  have hS_pos : 0 < a.S_aghp := hS ▸ Nat.two_pow_pos (2 * m)
  have hS_le_2k : a.S_aghp ≤ 2 ^ k := by
    rw [hS, hk]; exact Nat.pow_le_pow_right (by decide) (by omega)
  let rowFin : Fin a.N := ⟨cnt, hcnt⟩
  simpa only [one_mul] using Memory.FramedTriple.iterate (body := recoverInnerStep)
    (safe := RecoverInnerSafe) (w := w) (d := (a, cnt)) (c := 1) (n := a.N) (a₀ := (0, 0))
    (s := t) (S := ∅)
    (Q := fun res u => u = t ∧ Prod.snd res =
      ∑ b : Fin I.n, if isOrthogonal I.left[aIdx] I.right[b.val] then 1 else 0)
    (fun j st u => u = t ∧ Prod.fst st = j ∧ Prod.snd st =
      ∑ b : Fin I.n,
        if b.val / a.s1 < j ∧ isOrthogonal I.left[aIdx] I.right[b.val] then 1 else 0)
    ⟨rfl, rfl, by simp⟩
    (fun j hj st u ⟨hu_eq, hfj, hsj⟩ _ => by
      subst u
      obtain ⟨j0, acc⟩ := st
      dsimp only at hfj hsj
      subst j0
      have hidx_p : cnt * a.N + j < a.N * a.N := grid_idx_lt hcnt hj
      have ht_prod : t.mem (a.prodBase + (cnt * a.N + j)) =
          s.mem (a.prodBase + (cnt * a.N + j)) :=
        hframe _ (by omega) (by simp only [Set.mem_Ico]; omega)
      obtain ⟨hbsz_mul, hcOrth_eq⟩ := recover_block_orth_eq (J := j) I I.left[aIdx] hm hs1 hS
        hk hbias (ht_prod ▸ hprod_cong rowFin ⟨j, hj⟩ hlt')
      have hbsz_eq : (if a.n ≤ (j + 1) * a.s1 then a.n else (j + 1) * a.s1) -
          (if a.n ≤ j * a.s1 then a.n else j * a.s1) =
          (if I.n ≤ (j + 1) * a.s1 then I.n else (j + 1) * a.s1) -
          (if I.n ≤ j * a.s1 then I.n else j * a.s1) := by rw [hn]
      have hbsz_div : (if a.n ≤ (j + 1) * a.s1 then a.n else (j + 1) * a.s1) -
          (if a.n ≤ j * a.s1 then a.n else j * a.s1) ≤
          (2 * (t.mem (a.prodBase + (cnt * a.N + j)) % a.mod2k) + a.S_aghp / 2) / a.S_aghp := by
        rw [hbsz_eq, hmod2k]; exact (Nat.le_div_iff_mul_le hS_pos).mpr hbsz_mul
      have hymod_lt : t.mem (a.prodBase + (cnt * a.N + j)) % a.mod2k < 2 ^ k := by
        rw [← hmod2k]; exact Nat.mod_lt _ h2k_pos
      have hacc_sum_eq : acc + ((2 * (t.mem (a.prodBase + (cnt * a.N + j)) % a.mod2k) +
          a.S_aghp / 2) / a.S_aghp - ((if a.n ≤ (j + 1) * a.s1 then a.n else (j + 1) * a.s1) -
          (if a.n ≤ j * a.s1 then a.n else j * a.s1))) = ∑ b : Fin I.n,
            if b.val / a.s1 < j + 1 ∧ isOrthogonal I.left[aIdx] I.right[b.val]
            then 1 else 0 := by
        rw [hsj, hbsz_eq, hmod2k, hcOrth_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rcases lt_trichotomy (b.val / a.s1) j with h1 | h2 | h3
        · have h1' : b.val / a.s1 < j + 1 := by omega
          have hne : b.val / a.s1 ≠ j := by omega
          simp only [h1, h1', hne, true_and, false_and, ↓reduceIte, add_zero]
        · rw [h2]; simp
        · have hnl1 : ¬(b.val / a.s1 < j) := by omega
          have hnl2 : ¬(b.val / a.s1 = j) := by omega
          have hnl3 : ¬(b.val / a.s1 < j + 1) := by omega
          simp only [hnl1, hnl2, hnl3, false_and, ↓reduceIte]
      have hsum_le_n : (∑ b : Fin I.n,
          if b.val / a.s1 < j + 1 ∧ isOrthogonal I.left[aIdx] I.right[b.val]
          then 1 else 0) ≤ I.n := by
        calc _ ≤ ∑ _b : Fin I.n, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> decide
          _ = I.n := by simp
      have hjs_le : (j + 1) * a.s1 ≤ (a.N + 1) * a.s1 := Nat.mul_le_mul_right _ (by omega)
      refine ⟨⟨h2k_pos, hS_pos, hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
        hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
        hfit.of_le (by dsimp only; omega), hbsz_div,
        by dsimp only; rw [hacc_sum_eq]; exact hfit.of_le (by omega)⟩, ?_⟩
      unfold recoverInnerStep; dsimp only
      refine (Memory.FramedTriple.read_bind (by rw [htfr]; omega) (c := 0) ?_).mono
        (by omega) fun _ _ => id
      exact Memory.FramedTriple.pure ⟨rfl, rfl, hacc_sum_eq⟩)
    (fun st u ⟨hu_eq, _, hsj⟩ _ => ⟨hu_eq, by
      rw [hsj]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hbJ : b.val / a.s1 < a.N :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le b.isLt (Nat.mul_comm a.s1 a.N ▸ hn_cov))
      simp only [hbJ, true_and]⟩)

private theorem recoverBatch_spec {w : ℕ} (tParam k1 k m : ℕ) (a : RecoverArgs) (I : ChanOVInstance)
  (s : Memory.State) (hn : a.n = I.n) (hm : m = 2 * 3 ^ tParam) (hs1 : a.s1 = 2 ^ k1) (hS : a.S_aghp
  = 2 ^ (2 * m)) (hk : k = k1 + 2 * m + 1) (hmod2k : a.mod2k = 2 ^ k) (hn_cov : I.n ≤ a.s1 * a.N)
  (hbias : 2 * a.s1 * ((I.d - 1) * 2 ^ m) < a.S_aghp) (hdisj : a.outHeader + 1 + I.n ≤ a.prodBase)
  (hfr : a.prodBase + a.N * a.N ≤ s.frontier) (hprod_cong : ∀ (rowI : Fin a.N) (J : Fin a.N) (haI :
  a.qBatch * a.N + rowI.val < I.n), s.mem (a.prodBase + (rowI.val * a.N + J.val)) ≡ ∑ b : Fin I.n,
  (if b.val / a.s1 = J.val then ∑ u : Fin (monomialCount I.d k), (muCoeff tParam I.d
  k)[u.val]'(by rw [length_muCoeff]; exact u.isLt) * (monomialVec I.d k I.left[a.qBatch * a.N +
  rowI.val])[u.val]'(by rw [length_monomialVec]; exact u.isLt) * (monomialVec I.d k
  I.right[b.val])[u.val]'(by rw [length_monomialVec]; exact u.isLt) else 0) [MOD 2 ^ k]) (hfit :
  Fits w (3 * 2 ^ k + a.S_aghp + (a.N + 1) * a.s1 + a.qBatch * a.N + s.frontier + I.n + a.N + 16)) :
  iterationSafe recoverRowStep RecoverRowSafe w a a.N 0 s ∧ Memory.FramedTriple w s (iterate
  recoverRowStep a a.N 0) ((a.N + 1) * a.N) (Set.Ico (a.outHeader + 1) (a.outHeader + 1 + I.n)) fun
  _ t => t.frontier = s.frontier ∧ (∀ (rowI : Fin a.N) (haI : a.qBatch * a.N + rowI.val < I.n),
  t.mem (a.outHeader + 1 + (a.qBatch * a.N + rowI.val)) = ∑ b : Fin I.n, if isOrthogonal
  I.left[a.qBatch * a.N + rowI.val] I.right[b.val] then 1 else 0) ∧ (∀ idx < I.n, idx / a.N ≠
  a.qBatch → t.mem (a.outHeader + 1 + idx) = s.mem (a.outHeader + 1 + idx)) := by
  let S : Set ℕ := Set.Ico (a.outHeader + 1) (a.outHeader + 1 + I.n)
  have hloop := Memory.FramedTriple.iterate (body := recoverRowStep) (safe := RecoverRowSafe)
    (w := w) (d := a) (c := a.N + 1) (n := a.N) (a₀ := 0) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧
      (∀ (rowI : Fin a.N) (haI : a.qBatch * a.N + rowI.val < I.n),
        t.mem (a.outHeader + 1 + (a.qBatch * a.N + rowI.val)) =
          ∑ b : Fin I.n,
            if isOrthogonal I.left[a.qBatch * a.N + rowI.val] I.right[b.val] then 1 else 0) ∧
      (∀ idx < I.n, idx / a.N ≠ a.qBatch →
        t.mem (a.outHeader + 1 + idx) = s.mem (a.outHeader + 1 + idx)))
    (fun cnt curI t => t.frontier = s.frontier ∧ curI = cnt ∧
      (∀ (rowI : Fin a.N) (haI : a.qBatch * a.N + rowI.val < I.n), rowI.val < cnt →
        t.mem (a.outHeader + 1 + (a.qBatch * a.N + rowI.val)) =
          ∑ b : Fin I.n,
            if isOrthogonal I.left[a.qBatch * a.N + rowI.val] I.right[b.val] then 1 else 0) ∧
      (∀ idx < I.n, (idx / a.N ≠ a.qBatch ∨ cnt ≤ idx % a.N) →
        t.mem (a.outHeader + 1 + idx) = s.mem (a.outHeader + 1 + idx)))
    ⟨rfl, rfl, fun _ _ h => by omega, fun _ _ _ => rfl⟩
    (fun cnt hcnt curI t ⟨htfr, hcurI, ht_done, ht_rest⟩ ⟨_, hframe⟩ => by
      subst curI
      have hN_pos : 0 < a.N := by omega
      set aIdx := a.qBatch * a.N + cnt
      by_cases hlt : aIdx < a.n
      · have hlt' : aIdx < I.n := hn ▸ hlt
        obtain ⟨hinner_s, hinner_tr⟩ := recoverBatch_inner_loop_spec tParam k1 k m cnt a I s t hn
          hm hs1 hS hk hmod2k hn_cov hbias hdisj hfr hprod_cong hfit hcnt hlt' htfr hframe
        obtain ⟨_, _, _, hin_st, _⟩ := framedTriple_iff_realization.mp hinner_tr
        have htot_le_n : (∑ b : Fin I.n,
            if isOrthogonal I.left[aIdx] I.right[b.val] then 1 else 0) ≤ I.n := by
          calc _ ≤ ∑ _b : Fin I.n, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> decide
            _ = I.n := by simp
        refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [aIdx]; omega),
          hfit.of_le (by dsimp only; omega), fun _ => ⟨show Fits w (a.outHeader + 1 + aIdx) from
            hfit.of_le (by omega), hinner_s, hin_st⟩⟩, ?_⟩
        unfold recoverRowStep; dsimp only; rw [ite_eq_left hlt]
        refine (Memory.FramedTriple.call hinner_tr (Set.empty_subset S) (c₂ := 0 + 1) fun res
          u ⟨hu_eq, hres_eq⟩ _ => ?_).mono (by omega) fun _ _ => id
        subst u
        refine Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (cnt + 1))
          (by rw [htfr]; omega)
          (by rw [hres_eq]; dsimp only [aIdx] at htot_le_n; exact hfit.of_le (by omega))
          (show a.outHeader + 1 + aIdx ∈ S from ⟨by omega, by omega⟩)
          (Memory.FramedTriple.pure (c := 0) ⟨htfr, rfl, fun rowI haI hr_lt => ?_,
            fun idx hidx hcond => ?_⟩)
        · dsimp only
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr_lt with hprev | heq
          · rw [Function.update_of_ne (by omega)]; exact ht_done rowI haI hprev
          · have haddr : a.outHeader + 1 + (a.qBatch * a.N + rowI.val) = a.outHeader + 1 + aIdx :=
              by omega
            rw [haddr, Function.update_self, hres_eq]; simp only [aIdx, heq]
        · dsimp only
          have hne : a.outHeader + 1 + idx ≠ a.outHeader + 1 + aIdx := by
            intro h
            have heq_idx : idx = a.qBatch * a.N + cnt := by omega
            have hq_eq : idx / a.N = a.qBatch := by
              rw [heq_idx, Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hcnt,
                Nat.add_zero]
            have hr_eq : idx % a.N = cnt := by
              rw [heq_idx, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcnt]
            rcases hcond with h1 | h2 <;> omega
          rw [Function.update_of_ne (by dsimp only [aIdx] at hne; exact hne)]
          exact ht_rest idx hidx (hcond.imp id fun h => by omega)
      · refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [aIdx]; omega),
          hfit.of_le (by dsimp only; omega), fun h => absurd h hlt⟩, ?_⟩
        unfold recoverRowStep; dsimp only; rw [ite_eq_right hlt]
        refine (Memory.FramedTriple.pure (c := 0) ?_).mono (by omega) fun _ _ => id
        refine ⟨htfr, rfl, fun rowI haI hr_lt => ?_,
          fun idx hidx hcond => ht_rest idx hidx (hcond.imp id fun h => by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr_lt with hprev | heq
        · exact ht_done rowI haI hprev
        · exfalso; rw [← hn, heq] at haI; exact hlt haI)
    (fun _ t ⟨htfr, _, ht_done, ht_rest⟩ _ =>
      ⟨htfr, fun rowI haI => ht_done rowI haI rowI.isLt,
        fun idx hidx hne => ht_rest idx hidx (Or.inl hne)⟩)
  exact hloop
/-- Metadata arguments for each `s1`-batch iteration of the fast `#OV` loop. -/
structure BatchMeta where
  /-- Base address of left-hand `n × d` bit vectors. -/
  leftBase : ℕ
  /-- Output list header address. -/
  outHeader : ℕ
  /-- Number of vectors `n`. -/
  n : ℕ
  /-- Vector dimension `d`. -/
  d : ℕ
  /-- Polynomial degree `k`. -/
  k : ℕ
  /-- Batch count `s1 = 2^k1`. -/
  s1 : ℕ
  /-- Modulus `2^k`. -/
  mod2k : ℕ
  /-- AGHP space size `sAghp = 2^(2m)`. -/
  sAghp : ℕ
  /-- Number of monomials `M`. -/
  M : ℕ
  /-- Base address of monomial-vector scratch buffer. -/
  mvScratch : ℕ
/-- Word-level encoding of `BatchMeta`. -/
word_enc_structure encBatchMeta : BatchMeta where
  leftBase : wordWords, outHeader : wordWords, n : wordWords, d : wordWords,
  k : wordWords, s1 : wordWords, mod2k : wordWords, sAghp : wordWords,
  M : wordWords, mvScratch : wordWords
instance : WordEncoding BatchMeta := ⟨10, encBatchMeta⟩
private def batchStepImpl (p : (BatchMeta × FullRectArgs) × ℕ) : Memory.Prog ℕ :=
  let bm := Prod.fst (Prod.fst p)
  let fr := Prod.snd (Prod.fst p)
  let qBatch := Prod.snd p
  do
    zeroFillProg (fr.matLBase, fr.N * fr.dThin)
    let _ ← iterate fillLeftRowStep ⟨bm.leftBase, bm.n, bm.d, bm.k, fr.N, bm.M, fr.dThin, qBatch,
     bm.mvScratch⟩ fr.N 0
    fullRectProg fr
    let _ ← iterate recoverRowStep ⟨fr.outBase, bm.outHeader, bm.n, bm.s1, fr.N, bm.mod2k,
     bm.sAghp, qBatch⟩ fr.N 0
    pure (qBatch + 1)
/-- Single batch-loop step executing left-fill, `fullRectProg`, and count recovery. -/
def batchStep (p : (BatchMeta × FullRectArgs) × ℕ) : Memory.Prog ℕ := batchStepImpl p
private def BatchStepSafeImpl (w : ℕ) (p : (BatchMeta × FullRectArgs) × ℕ) (s : Memory.State) :
    Prop :=
  let bm := Prod.fst (Prod.fst p)
  let fr := Prod.snd (Prod.fst p)
  let qBatch := Prod.snd p
  let fl : FillLeftArgs := ⟨bm.leftBase, bm.n, bm.d, bm.k, fr.N, bm.M, fr.dThin, qBatch,
    bm.mvScratch⟩
  let rc : RecoverArgs := ⟨fr.outBase, bm.outHeader, bm.n, bm.s1, fr.N, bm.mod2k,
    bm.sAghp, qBatch⟩
  let s1 := (Memory.spec 0).clientState s (zeroFillProg (fr.matLBase, fr.N * fr.dThin))
  let s2 := (Memory.spec 0).clientState s1 (iterate fillLeftRowStep fl fr.N 0)
  let s3 := (Memory.spec 0).clientState s2 (fullRectProg fr)
  Fits w 1 ∧ Fits w (fr.N * fr.dThin) ∧ Fits w (qBatch + 1) ∧
    ZeroFillSafe w (fr.matLBase, fr.N * fr.dThin) s ∧
    iterationSafe fillLeftRowStep FillLeftRowSafe w fl fr.N 0 s1 ∧ FullRectSafe w fr s2 ∧
    iterationSafe recoverRowStep RecoverRowSafe w rc fr.N 0 s3
/-- Realization safety predicate for `batchStep`. -/
def BatchStepSafe (w : ℕ) (p : (BatchMeta × FullRectArgs) × ℕ) (s : Memory.State) : Prop :=
  BatchStepSafeImpl w p s
/-- Uniform `Realizes .exact` certificate for `batchStep`. -/
theorem batchStep_realizes :
    Realizes .exact batchStep WordEncoding.encode WordEncoding.encode BatchStepSafe
      (fun ⟨⟨bm, fr⟩, _⟩ s =>
        fr.N * (bm.d * (bm.k + 2) + 5) + fullRectWork fr s + fr.N * (fr.N + 3) + 6) := by
  unfold batchStep batchStepImpl
  realize [zeroFillProg_realizes, fillLeftRowStep_realizes, fullRectProg_realizes,
   recoverRowStep_realizes]
  all_goals
    rcases d with ⟨⟨bm, fr⟩, qBatch⟩
    rcases h with ⟨h1, hNd, hq1, hzf, hfl, hfr_s, hrc⟩
    dsimp only
     at *
    first
    | assumption
    | omega
    | (simp only [iterationWork_const]; unfold fullRectWork
       nlinarith only [Nat.zero_le (10 ^ (10 * fr.k))])
private theorem sum_modEq_fin {n M : ℕ} {f g : Fin n → ℕ} (h : ∀ i, f i ≡ g i [MOD M]) : (∑ i : Fin
  n, f i) ≡ (∑ i : Fin n, g i) [MOD M] := by
  have hgen : ∀ (T : Finset (Fin n)), (∑ i ∈ T, f i) ≡ (∑ i ∈ T, g i) [MOD M] := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => rfl
    | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (h a).add ih
  exact hgen Finset.univ
private theorem batchLoop_prod_cong {tParam qCnt : ℕ} (bm : BatchMeta) (fr : FullRectArgs)
    (I : ChanOVInstance) (s t2 t3 : Memory.State) (hM : bm.M = monomialCount I.d bm.k)
    (hM_le : bm.M ≤ fr.dThin) (hdThin : fr.dThin = D fr.k)
    (hmatR_mod : ∀ u (hu : u < bm.M), ∀ J < fr.N,
      s.mem (fr.matRBase + (u * fr.N + J)) ≡ ∑ b : Fin I.n,
        (if b.val / bm.s1 = J then
          (muCoeff tParam I.d bm.k)[u]'(by rw [length_muCoeff, ← hM]; exact hu) *
          (monomialVec I.d bm.k I.right[b.val])[u]'(by rw [length_monomialVec, ← hM]; exact hu)
        else 0) [MOD 2 ^ bm.k])
    (ht2_val : ∀ (rowI : Fin fr.N) (u : Fin fr.dThin) (haIdx : qCnt * fr.N + rowI.val < I.n),
      t2.mem (fr.matLBase + (rowI.val * fr.dThin + u.val)) =
        if hu : u.val < bm.M then
          (monomialVec I.d bm.k I.left[qCnt * fr.N + rowI.val])[u.val]'(by
            rw [length_monomialVec, ← hM]; exact hu)
        else 0)
    (ht2_matR : ∀ idx < fr.dThin * fr.N, t2.mem (fr.matRBase + idx) = s.mem (fr.matRBase + idx))
    (ht3_prod : ∀ rowI J : Fin fr.N, t3.mem (fr.outBase + (rowI.val * fr.N + J.val)) =
      ∑ u : Fin (D fr.k), t2.mem (fr.matLBase + (rowI.val * fr.dThin + u.val)) *
        t2.mem (fr.matRBase + (u.val * fr.N + J.val)))
    (rowI J : Fin fr.N) (haI : qCnt * fr.N + rowI.val < I.n) :
    t3.mem (fr.outBase + (rowI.val * fr.N + J.val)) ≡ ∑ b : Fin I.n,
      (if b.val / bm.s1 = J.val then ∑ u : Fin (monomialCount I.d bm.k),
        (muCoeff tParam I.d bm.k)[u.val]'(by rw [length_muCoeff]; exact u.isLt) *
        (monomialVec I.d bm.k I.left[qCnt * fr.N + rowI.val])[u.val]'(by
          rw [length_monomialVec]; exact u.isLt) *
        (monomialVec I.d bm.k I.right[b.val])[u.val]'(by
          rw [length_monomialVec]; exact u.isLt)
      else 0) [MOD 2 ^ bm.k] := by
  rw [ht3_prod rowI J]
  have htrunc : (∑ u : Fin (D fr.k), t2.mem (fr.matLBase + (rowI.val * fr.dThin + u.val)) *
      t2.mem (fr.matRBase + (u.val * fr.N + J.val))) =
      ∑ u : Fin (monomialCount I.d bm.k),
        (monomialVec I.d bm.k I.left[qCnt * fr.N + rowI.val])[u.val]'(by
          rw [length_monomialVec]; exact u.isLt) *
          s.mem (fr.matRBase + (u.val * fr.N + J.val)) := by
    have hsplit : D fr.k = monomialCount I.d bm.k + (D fr.k - monomialCount I.d bm.k) := by
      rw [← hdThin, ← hM]; omega
    rw [← Equiv.sum_comp (finCongr hsplit.symm), Fin.sum_univ_add]
    have htail : ∑ i : Fin (D fr.k - monomialCount I.d bm.k),
        t2.mem (fr.matLBase + (rowI.val * fr.dThin + (finCongr hsplit.symm (Fin.natAdd _ i)).val)) *
        t2.mem (fr.matRBase + ((finCongr hsplit.symm (Fin.natAdd _ i)).val * fr.N + J.val))
          = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      set uv := (finCongr hsplit.symm (Fin.natAdd (monomialCount I.d bm.k) i)).val
      have huv_d : uv < fr.dThin := by rw [hdThin]; exact (finCongr _ _).isLt
      have huv_ge : ¬(uv < bm.M) := by
        have hval : uv = monomialCount I.d bm.k + i.val := rfl; rw [hval, hM]; omega
      rw [ht2_val rowI ⟨uv, huv_d⟩ haI, dite_eq_right huv_ge, zero_mul]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    have hu_M : u.val < bm.M := by rw [hM]; exact u.isLt
    have hu_d : u.val < fr.dThin := lt_of_lt_of_le hu_M hM_le
    rw [ht2_val rowI ⟨u.val, hu_d⟩ haI, dite_eq_left hu_M, ht2_matR _ (grid_idx_lt hu_d J.isLt)]
  rw [htrunc]
  refine (sum_modEq_fin fun u =>
    (hmatR_mod u.val (by rw [hM]; exact u.isLt) J.val J.isLt).mul_left _).trans
    (nat_modEq_of_eq ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hbJ : b.val / bm.s1 = J.val
  · simp only [hbJ, ↓reduceIte]; exact Finset.sum_congr rfl fun u _ => by ring
  · simp only [hbJ, ↓reduceIte, mul_zero, Finset.sum_const_zero]

private theorem batchLoop_step_post {qCnt : ℕ} (bm : BatchMeta) (fr : FullRectArgs)
    (I : ChanOVInstance) (s t t1 t2 t3 t4 : Memory.State) (hN_pos : 0 < fr.N)
    (hout_mv : bm.outHeader + 1 + I.n ≤ bm.mvScratch)
    (hmatL_eq : fr.matLBase = bm.mvScratch + fr.dThin + fr.dThin + (bm.k + 1) + (bm.k + 1))
    (hmatR_eq : fr.matRBase = fr.matLBase + fr.N * fr.dThin)
    (hscr_eq : fr.scratchBase = fr.matRBase + fr.dThin * fr.N)
    (hout_eq : fr.outBase = fr.scratchBase + 5 * 10 ^ (10 * fr.k))
    (hfr : fr.outBase + fr.N * fr.N ≤ s.frontier)
    (htfr : t.frontier = s.frontier) (ht1_fr_eq : t1.frontier = s.frontier)
    (ht2_fr_eq : t2.frontier = s.frontier) (ht3_fr_eq : t3.frontier = s.frontier)
    (ht_hdr : t.mem bm.outHeader = I.n)
    (ht2_matR : ∀ idx < fr.dThin * fr.N, t2.mem (fr.matRBase + idx) = s.mem (fr.matRBase + idx))
    (ht_done : ∀ idx : Fin I.n, idx.val / fr.N < qCnt →
      t.mem (bm.outHeader + 1 + idx.val) =
        ∑ b : Fin I.n, if isOrthogonal I.left[idx.val] I.right[b.val] then 1 else 0)
    (hmod_zf : Memory.Modifies (Set.Ico fr.matLBase (fr.matLBase + fr.N * fr.dThin)) t t1)
    (hmod_fl : Memory.Modifies (Set.Ico bm.mvScratch (fr.matLBase + fr.N * fr.dThin)) t1 t2)
    (hmod_rect : Memory.Modifies (Set.Ico fr.scratchBase (fr.outBase + fr.N * fr.N)) t2 t3)
    (hmod_rc : Memory.Modifies (Set.Ico (bm.outHeader + 1) (bm.outHeader + 1 + I.n)) t3 t4)
    (ht4_done : ∀ (rowI : Fin fr.N) (h : qCnt * fr.N + rowI.val < I.n),
      t4.mem (bm.outHeader + 1 + (qCnt * fr.N + rowI.val)) =
        ∑ b : Fin I.n,
          if isOrthogonal (I.left[qCnt * fr.N + rowI.val]'h) I.right[b.val] then 1 else 0)
    (ht4_rest : ∀ idx < I.n, idx / fr.N ≠ qCnt →
      t4.mem (bm.outHeader + 1 + idx) = t3.mem (bm.outHeader + 1 + idx)) :
    t4.mem bm.outHeader = I.n ∧
    (∀ idx < fr.dThin * fr.N, t4.mem (fr.matRBase + idx) = s.mem (fr.matRBase + idx)) ∧
    (∀ idx : Fin I.n, idx.val / fr.N < qCnt + 1 →
      t4.mem (bm.outHeader + 1 + idx.val) =
        ∑ b : Fin I.n, if isOrthogonal I.left[idx.val] I.right[b.val] then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hmod_rc.2 _ (by rw [ht3_fr_eq]; omega) (by simp),
      hmod_rect.2 _ (by rw [ht2_fr_eq]; omega) (by simp; omega),
      hmod_fl.2 _ (by rw [ht1_fr_eq]; omega) (by simp; omega),
      hmod_zf.2 _ (by rw [htfr]; omega) (by simp; omega)]
    exact ht_hdr
  · intro idx hidx
    rw [hmod_rc.2 _ (by rw [ht3_fr_eq]; omega) (by simp; omega),
      hmod_rect.2 _ (by rw [ht2_fr_eq]; omega) (by simp; omega)]
    exact ht2_matR idx hidx
  · intro idx hdiv_lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hdiv_lt with hprev | heq
    · rw [ht4_rest idx.val idx.isLt (by omega),
        hmod_rect.2 _ (by rw [ht2_fr_eq]; omega) (by simp; omega),
        hmod_fl.2 _ (by rw [ht1_fr_eq]; omega) (by simp; omega),
        hmod_zf.2 _ (by rw [htfr]; omega) (by simp; omega)]
      exact ht_done idx hprev
    · let rFin : Fin fr.N := ⟨idx.val % fr.N, Nat.mod_lt _ hN_pos⟩
      have hidx_eq : qCnt * fr.N + rFin.val = idx.val := by
        dsimp only [rFin]; rw [← heq, Nat.mul_comm]; exact Nat.div_add_mod idx.val fr.N
      have hd_i := ht4_done rFin (by rw [hidx_eq]; exact idx.isLt)
      simpa only [hidx_eq] using hd_i

/-- Exact specification for the `s1`-batch loop computing per-query `#OV` counts. -/
theorem batchLoop_spec {w : ℕ} (tParam k1 m : ℕ) (bm : BatchMeta) (fr : FullRectArgs) (I :
  ChanOVInstance) (s : Memory.State) (hn : bm.n = I.n) (hd : bm.d = I.d) (hm : m = 2 * 3 ^ tParam)
  (hs1 : bm.s1 = 2 ^ k1) (hS : bm.sAghp = 2 ^ (2 * m)) (hk : bm.k = k1 + 2 * m + 1) (hmod2k :
  bm.mod2k = 2 ^ bm.k) (hM : bm.M = monomialCount I.d bm.k) (hM_le : bm.M ≤ fr.dThin) (hkBlk_pos : 1
  ≤ fr.k) (hN_pos : 0 < fr.N) (hN_le : fr.N ≤ bandSize (10 * fr.k) fr.k) (hdThin : fr.dThin = D
  fr.k) (hk0 : fr.k0 = K0 (10 * fr.k) fr.k) (hn0 : fr.n0 = N0 (10 * fr.k) fr.k) (hpow2 : fr.pow2L =
  2 ^ (10 * fr.k)) (hpow7 : fr.pow7L = 7 ^ (10 * fr.k)) (hpow10Prev : fr.pow10Prev = 10 ^ (10 * fr.k
  - 1)) (hn_cov : I.n ≤ bm.s1 * fr.N) (hbias : 2 * bm.s1 * ((I.d - 1) * 2 ^ m) < bm.sAghp) (hlb_out
  : bm.leftBase + I.n * I.d ≤ bm.outHeader) (hout_mv : bm.outHeader + 1 + I.n ≤ bm.mvScratch)
  (hmatL_eq : fr.matLBase = bm.mvScratch + fr.dThin + fr.dThin + (bm.k + 1) + (bm.k + 1)) (hmatR_eq
  : fr.matRBase = fr.matLBase + fr.N * fr.dThin) (hscr_eq : fr.scratchBase = fr.matRBase + fr.dThin
  * fr.N) (hout_eq : fr.outBase = fr.scratchBase + 5 * 10 ^ (10 * fr.k)) (hfr : fr.outBase + fr.N *
  fr.N ≤ s.frontier) (hhdr : s.mem bm.outHeader = I.n) (hmemL : ∀ (i : Fin I.n) (coord : Fin I.d),
  s.mem (bm.leftBase + (i.val * I.d + coord.val)) = (I.left[i.val] coord).toNat) (hmatR_lt : ∀ u <
  fr.dThin, ∀ J < fr.N, s.mem (fr.matRBase + (u * fr.N + J)) < 2 ^ bm.k) (hmatR_mod : ∀ u (hu : u <
  bm.M), ∀ J < fr.N, s.mem (fr.matRBase + (u * fr.N + J)) ≡ ∑ b : Fin I.n, (if b.val / bm.s1 = J
  then (muCoeff tParam I.d bm.k)[u]'(by rw [length_muCoeff, ← hM]; exact hu) * (monomialVec I.d bm.k
  I.right[b.val])[u]'(by rw [length_monomialVec, ← hM]; exact hu) else 0) [MOD 2 ^ bm.k])
  (hfit : Fits w (32 * (10 ^ (10 * fr.k) * ((7 ^ (10 * fr.k) * 2 ^ bm.k) * (7 ^ (10 * fr.k) * 2 ^
  bm.k))) + 32 * 10 ^ (10 * fr.k) + s.frontier + fr.dThin * (2 ^ bm.k * 2 ^ bm.k) + fr.k0 * fr.n0 +
  3 * 2 ^ bm.k + bm.sAghp + 2 * ((fr.N + 1) * bm.s1) + 2 * fr.dThin + I.n + fr.N + I.d + bm.k +
  64)) :
    let cBatch := fr.N * fr.dThin + ((I.d + 1) * ((4 * bm.k + 2) * bm.M + 5 * bm.k + 8) + 3 * bm.M)
     * fr.N + ((100 * fr.k + 12) * 10 ^ (10 * fr.k) + 3 * (fr.N * fr.N)) + (fr.N + 1) * fr.N
    iterationSafe batchStep BatchStepSafe w (bm, fr) bm.s1 0 s ∧
    Memory.FramedTriple w s (iterate batchStep (bm, fr) bm.s1 0) (cBatch * bm.s1)
      (Set.Ico (bm.outHeader + 1) (fr.outBase + fr.N * fr.N))
      fun _ t => t.frontier = s.frontier ∧ outputList t.mem bm.outHeader = I.perQueryCounts := by
  intro cBatch
  let S : Set ℕ := Set.Ico (bm.outHeader + 1) (fr.outBase + fr.N * fr.N)
  have h1k : 1 ≤ 2 ^ bm.k := Nat.one_le_two_pow
  have hNd_comm : fr.dThin * fr.N = fr.N * fr.dThin := Nat.mul_comm _ _
  let orthSum (idx : Fin I.n) : ℕ :=
    ∑ b : Fin I.n, if isOrthogonal I.left[idx.val] I.right[b.val] then 1 else 0
  obtain ⟨hsafe, htr⟩ := Memory.FramedTriple.iterate (body := batchStep) (safe := BatchStepSafe)
    (w := w) (d := (bm, fr)) (c := cBatch) (n := bm.s1) (a₀ := 0) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧ t.mem bm.outHeader = I.n ∧
      ∀ idx : Fin I.n, t.mem (bm.outHeader + 1 + idx.val) = orthSum idx)
    (fun qCnt curQ t => t.frontier = s.frontier ∧ curQ = qCnt ∧ t.mem bm.outHeader = I.n ∧
      (∀ idx < fr.dThin * fr.N, t.mem (fr.matRBase + idx) = s.mem (fr.matRBase + idx)) ∧
      (∀ idx : Fin I.n, idx.val / fr.N < qCnt →
        t.mem (bm.outHeader + 1 + idx.val) = orthSum idx))
    ⟨rfl, rfl, hhdr, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun qCnt hqCnt curQ t ⟨htfr, hcurQ, ht_hdr, ht_matR, ht_done⟩ ⟨_, hframe⟩ => by
      subst curQ
      have hqN_le : qCnt * fr.N ≤ (fr.N + 1) * bm.s1 := by nlinarith only [hqCnt]
      have hq_le_Ns1 : qCnt < (fr.N + 1) * bm.s1 :=
        lt_of_lt_of_le hqCnt (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      obtain ⟨hzf_s, hzf_tr⟩ := zeroFillProg_spec fr.matLBase (fr.N * fr.dThin) t
        (by rw [htfr]; omega) (hfit.of_le (by omega))
      obtain ⟨_, _, hmod_zf, ht1_fr, ht1_zero⟩ := framedTriple_iff_realization.mp hzf_tr
      generalize ht1_def : (Memory.spec 0).clientState t (zeroFillProg (fr.matLBase, fr.N *
        fr.dThin)) = t1 at hmod_zf ht1_fr ht1_zero
      have ht1_fr_eq : t1.frontier = s.frontier := ht1_fr.trans htfr
      let fl : FillLeftArgs := ⟨bm.leftBase, bm.n, bm.d, bm.k, fr.N, bm.M, fr.dThin, qCnt,
        bm.mvScratch⟩
      have ht1_memL : ∀ (i : Fin I.n) (coord : Fin I.d), t1.mem (bm.leftBase +
          (i.val * I.d + coord.val)) = (I.left[i.val] coord).toNat := fun i coord => by
        have hlt := grid_idx_lt i.isLt coord.isLt
        rw [hmod_zf.2 _ (by rw [htfr]; omega) (by simp; omega),
          hframe _ (by omega) (by dsimp only [S]; simp; omega)]
        exact hmemL i coord
      obtain ⟨hfl_s, hfl_tr⟩ := fillLeft_spec fl I t1 hn hd hM hM_le (by dsimp only [fl]; omega)
        (by dsimp only [fl]; rw [ht1_fr_eq]; omega) ht1_memL
        (fun idx hidx => by rw [← hmatL_eq]; exact ht1_zero idx hidx)
        (hfit.of_le (by dsimp only [fl]; rw [ht1_fr_eq]; omega))
      obtain ⟨_, _, hmod_fl, ht2_fr, ht2_le1, ht2_val⟩ := framedTriple_iff_realization.mp hfl_tr
      generalize ht2_def : (Memory.spec 0).clientState t1 (iterate fillLeftRowStep fl fr.N 0) = t2
        at hmod_fl ht2_fr ht2_le1 ht2_val
      have ht2_fr_eq : t2.frontier = s.frontier := ht2_fr.trans ht1_fr_eq
      dsimp only [fl] at ht2_le1 ht2_val hmod_fl; rw [← hmatL_eq] at hmod_fl
      have ht2_matR : ∀ idx < fr.dThin * fr.N, t2.mem (fr.matRBase + idx) = s.mem (fr.matRBase +
          idx) := fun idx hidx => by
        rw [hmod_fl.2 _ (by rw [ht1_fr_eq]; omega) (by simp; omega),
          hmod_zf.2 _ (by rw [htfr]; omega) (by simp; omega)]
        exact ht_matR idx hidx
      obtain ⟨hfr_s, hfr_tr⟩ := fullRectProg_spec fr (2 ^ bm.k) t2 hkBlk_pos hN_pos hN_le hdThin hk0
        hn0 hpow2 hpow7 hpow10Prev (by omega) (by omega) (by omega) (by rw [ht2_fr_eq]; exact hfr)
        (fun idx hidx => by rw [hmatL_eq]; exact (ht2_le1 idx hidx).trans h1k)
        (fun idx hidx => by
          rw [ht2_matR idx hidx, ← Nat.div_add_mod' idx fr.N]
          exact (hmatR_lt _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) _
            (Nat.mod_lt _ hN_pos)).le)
        (hfit.of_le (by rw [ht2_fr_eq]; omega))
      obtain ⟨_, _, hmod_rect, ht3_fr, ht3_prod⟩ := framedTriple_iff_realization.mp hfr_tr
      generalize ht3_def : (Memory.spec 0).clientState t2 (fullRectProg fr) = t3
        at hmod_rect ht3_fr ht3_prod
      have ht3_fr_eq : t3.frontier = s.frontier := ht3_fr.trans ht2_fr_eq
      let rc : RecoverArgs := ⟨fr.outBase, bm.outHeader, bm.n, bm.s1, fr.N, bm.mod2k, bm.sAghp,
        qCnt⟩
      obtain ⟨hrc_s, hrc_tr⟩ := recoverBatch_spec tParam k1 bm.k m rc I t3 hn hm hs1 hS hk hmod2k
        hn_cov hbias (by dsimp only [rc]; omega) (by dsimp only [rc]; rw [ht3_fr_eq]; exact hfr)
        (fun rowI J haI => batchLoop_prod_cong bm fr I s t2 t3 hM hM_le hdThin hmatR_mod
          (by rw [hmatL_eq]; exact ht2_val) ht2_matR ht3_prod rowI J haI)
        (hfit.of_le (by dsimp only [rc]; rw [ht3_fr_eq]; omega))
      refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
        hfit.of_le (by dsimp only; omega), hzf_s, by rw [ht1_def]; exact hfl_s,
        by rw [ht1_def, ht2_def]; exact hfr_s,
        by rw [ht1_def, ht2_def, ht3_def]; exact hrc_s⟩, ?_⟩
      unfold batchStep batchStepImpl; dsimp only
      let c2 := ((I.d + 1) * ((4 * bm.k + 2) * bm.M + 5 * bm.k + 8) + 3 * bm.M) * fr.N
      let c3 := (100 * fr.k + 12) * 10 ^ (10 * fr.k) + 3 * (fr.N * fr.N)
      let c4 := (fr.N + 1) * fr.N
      refine (Memory.FramedTriple.seq (c₂ := c2 + (c3 + (c4 + 0))) hzf_tr
        (Set.Ico_subset_Ico (by omega) (by omega)) ?_).mono
        (by dsimp only [cBatch, c2, c3, c4]; omega) fun _ _ => id
      rw [ht1_def]
      refine Memory.FramedTriple.seq (c₂ := c3 + (c4 + 0)) (by rw [← hmatL_eq] at hfl_tr; exact
        hfl_tr) (Set.Ico_subset_Ico (by dsimp only [fl]; omega) (by dsimp only [fl]; omega)) ?_
      rw [ht2_def]
      refine Memory.FramedTriple.seq (c₂ := c4 + 0) hfr_tr
        (Set.Ico_subset_Ico (by omega) le_rfl) ?_
      rw [ht3_def]
      exact Memory.FramedTriple.call hrc_tr
        (Set.Ico_subset_Ico le_rfl (by dsimp only [rc]; omega))
        fun _ t4 ⟨ht4_fr, ht4_done, ht4_rest⟩ hmod_rc =>
          Memory.FramedTriple.pure (c := 0) ⟨ht4_fr.trans ht3_fr_eq, rfl,
            batchLoop_step_post bm fr I s t t1 t2 t3 t4 hN_pos hout_mv hmatL_eq hmatR_eq hscr_eq
              hout_eq hfr htfr ht1_fr_eq ht2_fr_eq ht3_fr_eq ht_hdr ht2_matR ht_done hmod_zf
              hmod_fl hmod_rect hmod_rc ht4_done ht4_rest⟩)
    (fun _ t ⟨htfr, _, ht_hdr, _, ht_done⟩ _ => ⟨htfr, ht_hdr, fun idx =>
      ht_done idx
        (Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt (Nat.mul_comm bm.s1 fr.N ▸ hn_cov)))⟩)
  exact ⟨hsafe, htr.mono le_rfl fun _ t ⟨htfr, ht_hdr, ht_all⟩ =>
    ⟨htfr, outputList_eq_perQueryCounts I t.mem bm.outHeader ht_hdr ht_all⟩⟩
end
end Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
