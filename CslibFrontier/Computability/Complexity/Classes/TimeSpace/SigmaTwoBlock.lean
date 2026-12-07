/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WindowedSpeedup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.LookupRun
public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TakeDropUnary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedBlockCost
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedHonest
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedStepCost
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guarded block-transition language and `Σ₂TIME` amplification step

Provides the shared single-block verification primitive for iterated `Σ₂TIME` time–space lower
bounds and alternation-trading speedups:

1. **Guarded block runner (`BlockQuery` / `BlockLang` / `blockLang_compl_mem_TISP`):** Given a
   fixed machine description `d` and an input oracle `look` (either plain `inputSymbol` or a
   virtual-padding oracle), checks explicit resource guards (`|eP param| ≤ cap`, `|startCfg| ≤ cap`,
   `tapes ≤ descLen d`, `inputPos ≤ capP param`, `output.length ≤ 1`,
   `(encNat (capP param)).length ≤ K_log * (cap.size + 1)`, and
   `(ofBits stepBits) ^ A_pow ≤ (N + 1) ^ B_pow`) so that on **every** input `q : BlockQuery π` of
   length `N` (honest or dishonest), `BlockLangᶜ` lies in `TISP` with time
   `O(N · (log N)² · N^{B_pow / A_pow})` and space `O(N · (log N)²)`. The starting configuration
   `startCfg` is typed (`SCfg × List ℕ`) while the target configuration `nextBits` is an arbitrary
   raw bitstring (`List Bool`), eliminating any need to decode `SCfg` from raw bits while preserving
   full soundness by induction along the chain.
2. **One-step `Σ₂TIME` amplification (`mem_SigmaTwoTIME_of_blockLang`):** Given a `Σ₂TIME`
   simulation of `BlockLangᶜ` and `hS2 : Σ₂TIME(n) ⊆ TISP(t, s)`, folds the universal block
   quantifier over all `m` blocks into a single `Σ₂TIME(n)` problem `Innerᶜ`, collapses `Inner` to
   `TISP(t, s)` via `hS2` + `compl_mem_TISP`, applies the textbook windowed speedup
   (`TISP_subset_SigmaTwoTIME_windowed`), and merges the two existential blocks into a single
   `Σ₂TIME` witness without introducing `Σ₃TIME`.

This module provides shared block-simulation infrastructure and intermediate amplification steps
supporting downstream alternation-trading and time–space lower-bound formalizations rather than
standalone cited headline theorems.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal

/-! ### Pure-`ℕ` rational power floor and binary power-comparison guard -/

private lemma exists_pow_gt (b a n : ℕ) (ha : 0 < a) : ∃ x, n ^ b < x ^ a :=
  ⟨n ^ b + 1, (Nat.lt_succ_self _).trans_le (Nat.le_self_pow ha.ne' _)⟩

/-- Integer `a`-th root floor `⌊n ^ (b / a)⌋` in pure `ℕ`: largest `x` with `x ^ a ≤ n ^ b`. -/
def powRootFloor (b a n : ℕ) : ℕ :=
  if ha : 0 < a then Nat.find (exists_pow_gt b a n ha) - 1 else 0

lemma powRootFloor_pow_le {b a n : ℕ} (ha : 0 < a) : (powRootFloor b a n) ^ a ≤ n ^ b := by
  unfold powRootFloor
  rw [dite_eq_left ha]
  set k := Nat.find (exists_pow_gt b a n ha) with hk_def
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp [hk0, Nat.zero_pow ha]
  · have hprev : ¬ n ^ b < (k - 1) ^ a := Nat.find_min (exists_pow_gt b a n ha) (by omega)
    omega

lemma le_powRootFloor_of_pow_le {b a n x : ℕ} (ha : 0 < a) (hx : x ^ a ≤ n ^ b) :
    x ≤ powRootFloor b a n := by
  unfold powRootFloor
  rw [dite_eq_left ha]
  have hk_spec : n ^ b < (Nat.find (exists_pow_gt b a n ha)) ^ a :=
    Nat.find_spec (exists_pow_gt b a n ha)
  have hlt : x < Nat.find (exists_pow_gt b a n ha) := by
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_left hge a
    omega
  omega

lemma lt_powRootFloor_succ_pow {b a n : ℕ} (ha : 0 < a) :
    n ^ b < (powRootFloor b a n + 1) ^ a := by
  unfold powRootFloor
  rw [dite_eq_left ha]
  have hk_spec : n ^ b < (Nat.find (exists_pow_gt b a n ha)) ^ a :=
    Nat.find_spec (exists_pow_gt b a n ha)
  exact hk_spec.trans_le (Nat.pow_le_pow_left (by omega) a)

/-- For any fixed exponent `d`, `(n.size + 1) ^ d = O(n + 1)`. -/
theorem size_pow_le_const_mul (d : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, (n.size + 1) ^ d ≤ C * (n + 1) := by
  have hpow2 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, fun n => by simp⟩
  · refine ⟨2 * d ^ d, fun n => ?_⟩
    have hq : n.size + 1 ≤ d * (n.size / d + 1) := by
      have := Nat.lt_mul_div_succ n.size hd
      omega
    have h1 : (n.size + 1) ^ d ≤ d ^ d * 2 ^ n.size := by
      calc (n.size + 1) ^ d ≤ (d * (n.size / d + 1)) ^ d := Nat.pow_le_pow_left hq d
        _ = d ^ d * (n.size / d + 1) ^ d := mul_pow _ _ _
        _ ≤ d ^ d * (2 ^ (n.size / d)) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hpow2 _) d)
        _ = d ^ d * 2 ^ (d * (n.size / d)) := by rw [Nat.mul_comm d (n.size / d), ← pow_mul]
        _ ≤ d ^ d * 2 ^ n.size :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.mul_div_le n.size d))
    have h2 : 2 ^ n.size ≤ 2 * (n + 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · decide
      · exact (two_pow_size_le_two_mul hn).trans (by omega)
    calc (n.size + 1) ^ d ≤ d ^ d * 2 ^ n.size := h1
      _ ≤ d ^ d * (2 * (n + 1)) := Nat.mul_le_mul_left _ h2
      _ = 2 * d ^ d * (n + 1) := by ring

private lemma size_le_of_pow_le_mul_pow {A_pow B_pow C_mul u v : ℕ} (hA : 0 < A_pow)
    (h : u ^ A_pow ≤ C_mul * (v + 1) ^ B_pow) :
    u.size ≤ C_mul + B_pow * (v + 1).size + 2 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · have h1 : 2 ^ (u.size - 1) ≤ u := Nat.lt_size.mp (by have := Nat.size_pos.mpr hu; omega)
    have h2 : 2 ^ ((u.size - 1) * A_pow) ≤ u ^ A_pow := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left h1 A_pow
    have hvB : (v + 1) ^ B_pow ≤ 2 ^ (B_pow * (v + 1).size) := by
      rw [Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_size_self (v + 1)).le B_pow
    have h3 : C_mul * (v + 1) ^ B_pow < 2 ^ (C_mul + B_pow * (v + 1).size) := by
      rw [pow_add]
      calc C_mul * (v + 1) ^ B_pow ≤ C_mul * 2 ^ (B_pow * (v + 1).size) :=
            Nat.mul_le_mul_left C_mul hvB
        _ < 2 ^ C_mul * 2 ^ (B_pow * (v + 1).size) :=
            Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    have hexp : (u.size - 1) * A_pow < C_mul + B_pow * (v + 1).size :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp ((h2.trans h).trans_lt h3)
    have hle : u.size - 1 ≤ (u.size - 1) * A_pow := Nat.le_mul_of_pos_right _ hA
    omega

private lemma size_le_of_pow_le_pow {A_pow B_pow u N : ℕ} (hA : 0 < A_pow)
    (h : u ^ A_pow ≤ (N + 1) ^ B_pow) :
    u.size ≤ B_pow * (N.size + 1) + 1 := by
  rcases Nat.eq_zero_or_pos u with rfl | hpos
  · simp
  · have h2 : 2 ^ (u.size - 1) ≤ u := Nat.lt_size.mp (by have := Nat.size_pos.mpr hpos; omega)
    have h3 : 2 ^ ((u.size - 1) * A_pow) ≤ (N + 1) ^ B_pow :=
      (pow_mul 2 _ _ ▸ Nat.pow_le_pow_left h2 A_pow).trans h
    rcases Nat.eq_zero_or_pos B_pow with rfl | hB
    · simp only [pow_zero] at h3
      have h0 : (u.size - 1) * A_pow = 0 := by
        by_contra hne
        have hge : 2 ≤ 2 ^ ((u.size - 1) * A_pow) :=
          (show 2 = 2 ^ 1 by rfl).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      rcases Nat.mul_eq_zero.mp h0 with h' | h' <;> omega
    · have h4 : N + 1 < 2 ^ (N.size + 1) := by
        rw [pow_succ]
        have := Nat.lt_size_self N
        omega
      have h5 : (N + 1) ^ B_pow < 2 ^ (B_pow * (N.size + 1)) := by
        rw [Nat.mul_comm, pow_mul]
        exact Nat.pow_lt_pow_left h4 hB.ne'
      have hexp : (u.size - 1) * A_pow < B_pow * (N.size + 1) :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (h3.trans_lt h5)
      have hle : u.size - 1 ≤ (u.size - 1) * A_pow := Nat.le_mul_of_pos_right _ hA
      omega

private lemma powMulLe_screen_inO (B_pow C_mul : ℕ) :
    ComputableInO (fun p : ℕ × ℕ => decide (p.1.size ≤ C_mul + B_pow * (p.2 + 1).size + 2))
      (encProd encNat encNat) encBool
      (fun p => (encProd encNat encNat p).length + (p.2 + 1))
      (fun p => (encProd encNat encNat p).length + (p.2 + 1)) := by
  have husz : ComputableInO (fun p : ℕ × ℕ => p.1.size) (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length) := by
    have h := ComputableInO.lengthNat.comp_linear
      ((ComputableInO.of_eq (encIn := encNat) (encMid := encBits) fun _ => rfl).comp_linear
        (ComputableInO.fst encNat encNat))
    exact (h.of_enc_eq (g := fun p : ℕ × ℕ => p.1.size) fun p =>
      congrArg encNat (Nat.size_eq_bits_len p.1).symm).mono 4
      (fun p => by simp only [length_encProd]; omega)
      (fun p => by simp only [length_encProd]; omega)
  have hvsz : ComputableInO (fun p : ℕ × ℕ => (p.2 + 1).size) (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length) := by
    have hsucc := (ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear
      (ComputableInO.snd encNat encNat)
    have h := ComputableInO.lengthNat.comp_linear
      ((ComputableInO.of_eq (encIn := encNat) (encMid := encBits) fun _ => rfl).comp_linear hsucc)
    refine (h.of_enc_eq (g := fun p : ℕ × ℕ => (p.2 + 1).size) fun p =>
      congrArg encNat (Nat.size_eq_bits_len (p.2 + 1)).symm).mono 4 (fun p => ?_) (fun p => ?_) <;>
      · have := length_encNat_add_le p.2 1
        simp only [length_encProd]
        omega
  have hle_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encProd encNat encNat) encBool :=
    (ComputableInO.of_linear ComputableInDegree.natLe).computableInPolyTime .self .self
  have hcmp_sz_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ C_mul + B_pow * p.2 + 2))
      (encProd encNat encNat) encBool :=
    hle_pt.comp ((ComputableInPolyTime.fst encNat encNat).prod
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' (.const C_mul)
          (ComputableInPolyTime.binary_mul' (.const B_pow)
            (ComputableInPolyTime.snd encNat encNat))) (.const 2)))
  obtain ⟨Tsz, Ssz, hTsz, hSsz, hcmp_sz⟩ := hcmp_sz_pt.exists_computableInO
  obtain ⟨csz, dsz, hTsz_le⟩ := hTsz.exists_le
  obtain ⟨csz', dsz', hSsz_le⟩ := hSsz.exists_le
  let d := max dsz dsz'
  let c := max csz csz'
  obtain ⟨Csz_log, hCsz_log⟩ := size_pow_le_const_mul d
  let K := (c + 1) * (4 ^ d) * Csz_log + 16
  have hbound (p : ℕ × ℕ) (M : ℕ)
      (hM : M ≤ c * ((encProd encNat encNat (p.1.size, (p.2 + 1).size)).length + 1) ^ d) :
      (encProd encNat encNat p).length + (encProd encNat encNat p).length + M ≤
        K * ((encProd encNat encNat p).length + (p.2 + 1) + 1) := by
    have hv1 : (p.2 + 1).size ≤ p.2.size + 1 := by
      rw [Nat.size_le, pow_succ]
      have := Nat.lt_size_self p.2
      omega
    have hlen_sz : (encProd encNat encNat (p.1.size, (p.2 + 1).size)).length + 1 ≤
        4 * ((encProd encNat encNat p).length.size + 1) := by
      have h1 : (encNat p.1.size).length ≤ (encProd encNat encNat p).length.size := by
        rw [length_encNat_eq_size]
        exact Nat.size_le_size (by rw [length_encProd, length_encNat_eq_size]; omega)
      have h2 : (encNat (p.2 + 1).size).length ≤ (encProd encNat encNat p).length.size + 1 := by
        rw [length_encNat_eq_size]
        have hle : (p.2 + 1).size ≤ (encProd encNat encNat p).length + 1 := by
          simp only [length_encProd, length_encNat_eq_size]
          omega
        have h3 : ((encProd encNat encNat p).length + 1).size ≤
            (encProd encNat encNat p).length.size + 1 := by
          rw [Nat.size_le, pow_succ]
          have := Nat.lt_size_self (encProd encNat encNat p).length
          omega
        exact (Nat.size_le_size hle).trans h3
      have hp_len := length_encProd (enc₁ := encNat) (enc₂ := encNat) (p.1.size, (p.2 + 1).size)
      dsimp only at hp_len
      omega
    have hpow : ((encProd encNat encNat (p.1.size, (p.2 + 1).size)).length + 1) ^ d ≤
        4 ^ d * Csz_log * ((encProd encNat encNat p).length + 1) := calc
      _ ≤ (4 * ((encProd encNat encNat p).length.size + 1)) ^ d := Nat.pow_le_pow_left hlen_sz _
      _ = 4 ^ d * ((encProd encNat encNat p).length.size + 1) ^ d := mul_pow _ _ _
      _ ≤ 4 ^ d * (Csz_log * ((encProd encNat encNat p).length + 1)) :=
          Nat.mul_le_mul_left _ (hCsz_log _)
      _ = _ := by ring
    have hM2 : M ≤ c * (4 ^ d * Csz_log) * ((encProd encNat encNat p).length + 1) :=
      (hM.trans (Nat.mul_le_mul_left c hpow)).trans_eq (by ring)
    have hKc : c * (4 ^ d * Csz_log) + 2 ≤ K := by
      have := Nat.mul_le_mul_right (4 ^ d * Csz_log) (show c ≤ c + 1 by omega)
      dsimp only [K]
      nlinarith
    have heq : (c * (4 ^ d * Csz_log) + 2) * ((encProd encNat encNat p).length + 1) =
        c * (4 ^ d * Csz_log) * ((encProd encNat encNat p).length + 1) +
          2 * ((encProd encNat encNat p).length + 1) := by ring
    have hadd : (encProd encNat encNat p).length + (encProd encNat encNat p).length + M ≤
        (c * (4 ^ d * Csz_log) + 2) * ((encProd encNat encNat p).length + 1) := by omega
    exact hadd.trans ((Nat.mul_le_mul_right _ hKc).trans (Nat.mul_le_mul_left K (by omega)))
  refine (hcmp_sz.comp (husz.prod hvsz)).mono K (fun p => hbound p _ ?_) (fun p => hbound p _ ?_)
  · exact (hTsz_le _).trans (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
  · exact (hSsz_le _).trans (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

/-- Checking `u ^ A_pow ≤ C_mul * (v + 1) ^ B_pow` on binary numbers takes time and space
`O(|encProd (u, v)| + (v + 1))` by screening `u.size` before computing the binary powers. -/
private lemma powMulLeGuard_inO (A_pow B_pow C_mul : ℕ) (hA : 0 < A_pow) :
    ComputableInO (fun p : ℕ × ℕ => decide (p.1 ^ A_pow ≤ C_mul * (p.2 + 1) ^ B_pow))
      (encProd encNat encNat) encBool
      (fun p => (encProd encNat encNat p).length + (p.2 + 1))
      (fun p => (encProd encNat encNat p).length + (p.2 + 1)) := by
  let S_cap (v : ℕ) : ℕ := C_mul + B_pow * (v + 1).size + 2
  have hscreen := powMulLe_screen_inO B_pow C_mul
  have hle_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encProd encNat encNat) encBool :=
    (ComputableInO.of_linear ComputableInDegree.natLe).computableInPolyTime .self .self
  have hexact_pt : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (p.1 ^ A_pow ≤ C_mul * (p.2 + 1) ^ B_pow))
      (encProd encNat encNat) encBool :=
    hle_pt.comp ((ComputableInPolyTime.binary_pow' (.fst encNat encNat) (.const A_pow)).prod
      (ComputableInPolyTime.binary_mul' (.const C_mul)
        (ComputableInPolyTime.binary_pow'
          (ComputableInPolyTime.binary_add' (.snd encNat encNat) (.const 1)) (.const B_pow))))
  obtain ⟨Tex, Sex, hTex, hSex, hexact⟩ := hexact_pt.exists_computableInO
  obtain ⟨cex, dex, hTex_le⟩ := hTex.exists_le
  obtain ⟨cex', dex', hSex_le⟩ := hSex.exists_le
  let d := max dex dex'
  let c := max cex cex'
  obtain ⟨Cex_log, hCex_log⟩ := size_pow_le_const_mul d
  have hite := hscreen.ite hexact
    (ComputableInO.const (encIn := encProd encNat encNat) (encMid := encBool) false)
  let M_cap := 2 * C_mul + 4 * B_pow + 10
  let K2 := (c + 1) * M_cap ^ d * Cex_log + 16
  have hbound (p : ℕ × ℕ) (M : ℕ)
      (hM : M ≤ c * ((encProd encNat encNat p).length + 1) ^ d) :
      (encProd encNat encNat p).length + (p.2 + 1) +
          (if decide (p.1.size ≤ S_cap p.2) = true then M else (encProd encNat encNat p).length) ≤
        K2 * ((encProd encNat encNat p).length + (p.2 + 1) + 1) := by
    by_cases hs : p.1.size ≤ S_cap p.2
    · simp only [hs, decide_true, ↓reduceIte]
      have hv1 : (p.2 + 1).size ≤ p.2.size + 1 := by
        rw [Nat.size_le, pow_succ]
        have := Nat.lt_size_self p.2
        omega
      have hlen : (encProd encNat encNat p).length + 1 ≤ M_cap * (p.2.size + 1) := by
        simp only [length_encProd, length_encNat_eq_size]
        dsimp only [S_cap, M_cap] at hs ⊢
        nlinarith
      have hpow : ((encProd encNat encNat p).length + 1) ^ d ≤
          M_cap ^ d * Cex_log * (p.2 + 1) := calc
        _ ≤ (M_cap * (p.2.size + 1)) ^ d := Nat.pow_le_pow_left hlen _
        _ = M_cap ^ d * (p.2.size + 1) ^ d := mul_pow _ _ _
        _ ≤ M_cap ^ d * (Cex_log * (p.2 + 1)) := Nat.mul_le_mul_left _ (hCex_log p.2)
        _ = _ := by ring
      have hM2 : M ≤ c * (M_cap ^ d * Cex_log) * (p.2 + 1) :=
        (hM.trans (Nat.mul_le_mul_left c hpow)).trans_eq (by ring)
      have hK2c : c * (M_cap ^ d * Cex_log) + 2 ≤ K2 := by
        have := Nat.mul_le_mul_right (M_cap ^ d * Cex_log) (show c ≤ c + 1 by omega)
        dsimp only [K2]
        nlinarith
      have hP_le : p.2 + 1 ≤ (encProd encNat encNat p).length + (p.2 + 1) + 1 := by omega
      have heq : (c * (M_cap ^ d * Cex_log) + 2) *
          ((encProd encNat encNat p).length + (p.2 + 1) + 1) =
          c * (M_cap ^ d * Cex_log) * ((encProd encNat encNat p).length + (p.2 + 1) + 1) +
            2 * ((encProd encNat encNat p).length + (p.2 + 1) + 1) := by ring
      exact (Nat.add_le_add_left hM2 _).trans ((Nat.add_le_add_left
        (Nat.mul_le_mul_left _ hP_le) _).trans ((show _ ≤ _ by omega).trans
        (Nat.mul_le_mul_right _ hK2c)))
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hK2 : 2 ≤ K2 := by dsimp only [K2]; omega
      exact (show _ ≤ 2 * ((encProd encNat encNat p).length + (p.2 + 1) + 1) by omega).trans
        (Nat.mul_le_mul_right _ hK2)
  refine (hite.of_enc_eq fun p => ?_).mono K2 (fun p => hbound p _ ?_) (fun p => hbound p _ ?_)
  · by_cases hs : p.1.size ≤ S_cap p.2
    · simp only [S_cap] at hs
      simp [hs]
    · simp only [S_cap] at hs
      simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ p.1 ^ A_pow ≤ C_mul * (p.2 + 1) ^ B_pow :=
        fun h => hs (size_le_of_pow_le_mul_pow hA h)
      simp [hnot]
  · exact (hTex_le p).trans (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
  · exact (hSex_le p).trans (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))

/-! ### Typed block-transition input and guarded step -/

/-- Canonical encoding of a simulation configuration paired with its emitted output list. -/
abbrev eCfgOut : SCfg × List ℕ ↪ List Bool := encProd eCfg (encList encUnary)

/-- Input of the single-block transition language `BlockLang`, bundling the oracle parameter
`param`, typed starting configuration and output `startCfg`, raw encoded next configuration
`nextBits`, binary step count `stepBits`, and length-controlling padding word `pad`. -/
structure BlockQuery (π : Type) where
  /-- Parameter passed to the input oracle `look` and bound `capP`. -/
  param : π
  /-- Typed starting configuration and emitted output at the start of the block. -/
  startCfg : SCfg × List ℕ
  /-- Raw bitstring purporting to encode the ending configuration and output. -/
  nextBits : List Bool
  /-- Binary step count (`ofBits stepBits` steps). -/
  stepBits : List Bool
  /-- Auxiliary padding word controlling the encoded query length `N`. -/
  pad : List Bool
  deriving Inhabited

/-- Canonical right-nested framed tuple encoding of `BlockQuery π` in declaration order
`(param, (startCfg, (nextBits, (stepBits, pad))))` under `eP`, `eCfgOut`, `encBits`, `encBits`,
and `encBits` (encoded words identical to the former 5-tuple encoding). -/
abbrev encBlk {π : Type} (eP : π ↪ List Bool) : BlockQuery π ↪ List Bool where
  toFun q := encProd eP (encProd eCfgOut (encProd encBits (encProd encBits encBits)))
    (q.param, (q.startCfg, (q.nextBits, (q.stepBits, q.pad))))
  inj'
    | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, h => by
      have h' :=
        (encProd eP (encProd eCfgOut (encProd encBits (encProd encBits encBits)))).injective h
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl

@[simp] theorem encBlk_apply {π : Type} (eP : π ↪ List Bool) (q : BlockQuery π) :
    encBlk eP q = encProd eP (encProd eCfgOut (encProd encBits (encProd encBits encBits)))
      (q.param, (q.startCfg, (q.nextBits, (q.stepBits, q.pad)))) :=
  rfl

section BlockEncHelpers

variable {π : Type}

private enc_structure encBlkInt (eP : π ↪ List Bool) : BlockQuery π where
  param : eP,
  startCfg : eCfgOut,
  nextBits : encBits,
  stepBits : encBits,
  pad : encBits

/-- Internal state of `guardedStep`: parameter, space cap, and optional configuration/output. -/
private structure GuardedState (π : Type) where
  param : π
  cap : ℕ
  cfg : Option (SCfg × List ℕ)

private instance [Inhabited π] : Inhabited (GuardedState π) := ⟨⟨default, 0, none⟩⟩

private enc_structure eGuardedState (eP : π ↪ List Bool) : GuardedState π where
  param : eP,
  cap : encNat,
  cfg : (encOption eCfgOut)

end BlockEncHelpers

/-- One guarded step of `lookStep d look`: returns `none` if the configuration or parameter
violates the space/size/position bounds before or after the step. -/
private def guardedStep {π : Type} (eP : π ↪ List Bool) (d : Desc) (look : π × ℕ → Option ℕ)
    (capP : π → ℕ) (K_log : ℕ) (st : GuardedState π) : GuardedState π :=
  match st.cfg with
  | none => ⟨st.param, st.cap, none⟩
  | some c =>
    if (eP st.param).length ≤ st.cap ∧ (eCfgOut c).length ≤ st.cap ∧
        c.1.workTapes.length ≤ descLen d ∧ c.1.inputPos ≤ capP st.param ∧ c.2.length ≤ 1 ∧
        (encNat (capP st.param)).length ≤ K_log * (st.cap.size + 1) then
      let c' := lookStep d look st.param c
      if (eCfgOut c').length ≤ st.cap then ⟨st.param, st.cap, some c'⟩
      else ⟨st.param, st.cap, none⟩
    else ⟨st.param, st.cap, none⟩

private lemma guardedStep_iterate_fst_eq {π : Type} (eP : π ↪ List Bool) (d : Desc)
    (look : π × ℕ → Option ℕ) (capP : π → ℕ) (K_log : ℕ) (p : π) (cap : ℕ)
    (oc : Option (SCfg × List ℕ)) (k : ℕ) :
    ((guardedStep eP d look capP K_log)^[k] ⟨p, cap, oc⟩).param = p ∧
    ((guardedStep eP d look capP K_log)^[k] ⟨p, cap, oc⟩).cap = cap := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, h2⟩
    rcases hprev : (guardedStep eP d look capP K_log)^[k] ⟨p, cap, oc⟩ with ⟨p', cap', oc'⟩
    rw [hprev] at h1 h2
    dsimp only at h1 h2
    subst h1; subst h2
    cases oc' with
    | none => exact ⟨rfl, rfl⟩
    | some c =>
      unfold guardedStep; dsimp only
      split_ifs <;> exact ⟨rfl, rfl⟩

private lemma guardedStep_iterate_len_le {π : Type} (eP : π ↪ List Bool) (d : Desc)
    (look : π × ℕ → Option ℕ) (capP : π → ℕ) (K_log : ℕ) (p : π) (cap : ℕ) (c₀ : SCfg × List ℕ)
    (hc₀ : (eCfgOut c₀).length ≤ cap) (k : ℕ) :
    (encOption eCfgOut ((guardedStep eP d look capP K_log)^[k] ⟨p, cap, some c₀⟩).cfg).length ≤
      cap + 1 := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply, encOption_some, List.length_cons]; omega
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := guardedStep_iterate_fst_eq eP d look capP K_log p cap (some c₀) k
    rcases hprev : (guardedStep eP d look capP K_log)^[k] ⟨p, cap, some c₀⟩ with ⟨p', cap', oc'⟩
    rw [hprev] at h1 h2
    dsimp only at h1 h2
    subst h1; subst h2
    cases oc' with
    | none => simp [guardedStep, encOption_none]
    | some c =>
      unfold guardedStep; dsimp only
      split_ifs with hg hcap
      · simp only [encOption_some, List.length_cons]; omega
      · simp [encOption_none]
      · simp [encOption_none]

/-- Soundness of `guardedStep`: if `k` guarded steps end in `some c'`, then `c'` is the exact
`k`-th iterate of `lookStep d look p` from `c`. -/
private lemma guardedStep_iterate_eq_some {π : Type} {eP : π ↪ List Bool} {d : Desc}
    {look : π × ℕ → Option ℕ} {capP : π → ℕ} {K_log : ℕ} {p : π} {cap k : ℕ}
    {c c' : SCfg × List ℕ}
    (h : ((guardedStep eP d look capP K_log)^[k] ⟨p, cap, some c⟩).cfg = some c') :
    c' = (lookStep d look p)^[k] c := by
  induction k generalizing c' with
  | zero => simpa using h.symm
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    obtain ⟨h1, h2⟩ := guardedStep_iterate_fst_eq eP d look capP K_log p cap (some c) k
    rcases hprev : (guardedStep eP d look capP K_log)^[k] ⟨p, cap, some c⟩ with ⟨p', cap', oc'⟩
    rw [hprev] at h h1 h2
    dsimp only at h1 h2
    subst h1; subst h2
    cases oc' with
    | none => simp [guardedStep] at h
    | some c_mid =>
      simp only [guardedStep] at h
      split_ifs at h with hg hcap
      · simp only [Option.some.injEq] at h
        have hmid :
            ((guardedStep eP d look capP K_log)^[k] ⟨p', cap', some c⟩).cfg = some c_mid := by
          rw [hprev]
        rw [← h, ih hmid]

/-- Completeness of `guardedStep`: if every intermediate configuration `j ≤ k` satisfies the
bounds, then `k` guarded steps agree identically with `(lookStep d look p)^[k]`. -/
private lemma guardedStep_iterate_of_honest {π : Type} {eP : π ↪ List Bool} {d : Desc}
    {look : π × ℕ → Option ℕ} {capP : π → ℕ} {K_log : ℕ} {p : π} {cap k : ℕ} {c : SCfg × List ℕ}
    (hplen : (eP p).length ≤ cap)
    (hcap_log : (encNat (capP p)).length ≤ K_log * (cap.size + 1))
    (hhon : ∀ j ≤ k,
      let cj := (lookStep d look p)^[j] c
      (eCfgOut cj).length ≤ cap ∧ cj.1.workTapes.length ≤ descLen d ∧
      cj.1.inputPos ≤ capP p ∧ cj.2.length ≤ 1) :
    (guardedStep eP d look capP K_log)^[k] ⟨p, cap, some c⟩ =
      ⟨p, cap, some ((lookStep d look p)^[k] c)⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj => hhon j (by omega)),
      Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3, h4⟩ := hhon k (Nat.le_succ k)
    obtain ⟨h5, -, -, -⟩ := hhon (k + 1) le_rfl
    rw [Function.iterate_succ_apply'] at h5
    simp only [guardedStep, hplen, h1, h2, h3, h4, hcap_log, h5, and_self, ↓reduceIte]

/-- Final guarded state after `k` steps, returning `none` if any guard fails. -/
private def guardedEnd {π : Type} (eP : π ↪ List Bool) (d : Desc) (look : π × ℕ → Option ℕ)
    (capP : π → ℕ) (K_log : ℕ) (k : ℕ) (p : π) (cap : ℕ) (c : SCfg × List ℕ) :
    Option (SCfg × List ℕ) :=
  ((guardedStep eP d look capP K_log)^[k] ⟨p, cap, some c⟩).cfg

/-- The single-block transition language `BlockLang eP d look capP A_pow B_pow K_log`:
`q : BlockQuery π` belongs to `BlockLang` iff the step count satisfies
`(ofBits q.stepBits) ^ A_pow ≤ (N + 1) ^ B_pow` (with `N = (encBlk eP q).length`), and
`ofBits q.stepBits` guarded steps from `q.startCfg` reach `some c'` with
`eCfgOut c' = q.nextBits`. -/
def BlockLang {π : Type} (eP : π ↪ List Bool) (d : Desc) (look : π × ℕ → Option ℕ)
    (capP : π → ℕ) (A_pow B_pow K_log : ℕ) : Set (BlockQuery π) :=
  {q |
    let N := (encBlk eP q).length
    (ofBits q.stepBits) ^ A_pow ≤ (N + 1) ^ B_pow ∧
    ∃ c', guardedEnd eP d look capP K_log (ofBits q.stepBits) q.param N q.startCfg = some c' ∧
      eCfgOut c' = q.nextBits}

/-- Soundness of `BlockLang`: membership forces
`q.nextBits = eCfgOut ((lookStep d look q.param)^[ofBits q.stepBits] q.startCfg)`. -/
theorem eq_of_mem_blockLang {π : Type} {eP : π ↪ List Bool} {d : Desc}
    {look : π × ℕ → Option ℕ} {capP : π → ℕ} {A_pow B_pow K_log : ℕ} {q : BlockQuery π}
    (hq : q ∈ BlockLang eP d look capP A_pow B_pow K_log) :
    q.nextBits = eCfgOut ((lookStep d look q.param)^[ofBits q.stepBits] q.startCfg) := by
  obtain ⟨_, c', hc', heq⟩ := hq
  exact heq.symm.trans (congrArg eCfgOut (guardedStep_iterate_eq_some hc'))

/-- Completeness of `BlockLang`: an honest block satisfying the step and space bounds belongs to
`BlockLang`. -/
theorem mem_blockLang_of_honest {π : Type} {eP : π ↪ List Bool} {d : Desc}
    {look : π × ℕ → Option ℕ} {capP : π → ℕ} {A_pow B_pow K_log : ℕ} {q : BlockQuery π}
    (hstep : (ofBits q.stepBits) ^ A_pow ≤ ((encBlk eP q).length + 1) ^ B_pow)
    (hcap_log : (encNat (capP q.param)).length ≤ K_log * ((encBlk eP q).length.size + 1))
    (hhon : ∀ j ≤ ofBits q.stepBits,
      let cj := (lookStep d look q.param)^[j] q.startCfg
      (eCfgOut cj).length ≤ (encBlk eP q).length ∧
      cj.1.workTapes.length ≤ descLen d ∧ cj.1.inputPos ≤ capP q.param ∧ cj.2.length ≤ 1)
    (hnext : q.nextBits = eCfgOut ((lookStep d look q.param)^[ofBits q.stepBits] q.startCfg)) :
    q ∈ BlockLang eP d look capP A_pow B_pow K_log := by
  have hplen : (eP q.param).length ≤ (encBlk eP q).length := by
    simp only [encBlk_apply, length_encProd]; omega
  refine ⟨hstep, (lookStep d look q.param)^[ofBits q.stepBits] q.startCfg, ?_, hnext.symm⟩
  dsimp only [guardedEnd]
  rw [guardedStep_iterate_of_honest hplen hcap_log hhon]

/-- Output length of a `ComputableInO` function is linearly bounded by `T a + 1`. -/
theorem length_output_le_of_inO {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f : α → β} {T S : α → ℕ} (hf : ComputableInO f eA eB T S) :
    ∃ C : ℕ, ∀ a, (eB (f a)).length ≤ C * (T a + 1) := by
  obtain ⟨c, ⟨k, Q, _, M, hM⟩, -⟩ := hf
  exact ⟨c, fun a => (hM a).length_output_le⟩

private def bitsEqZip : ZipTransducer Bool where
  q₀ := true
  step c x := (c && (x.1 == x.2), [])
  final c := [c]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma run_bitsEqZip (c : Bool) (u v : List Bool) :
    bitsEqZip.run c u v = [decide (c = true ∧ u = v)] := by
  have hfalseR : ∀ w, bitsEqZip.run false [] w = [false] := by
    intro w; induction w with
    | nil => simp [bitsEqZip]
    | cons _ _ ih => rw [ZipTransducer.run_nil_cons]; simpa [bitsEqZip] using ih
  have hfalseL : ∀ w, bitsEqZip.run false w [] = [false] := by
    intro w; induction w with
    | nil => simp [bitsEqZip]
    | cons _ _ ih => rw [ZipTransducer.run_cons_nil]; simpa [bitsEqZip] using ih
  induction u generalizing v c with
  | nil =>
    cases v with
    | nil => cases c <;> simp [bitsEqZip]
    | cons b v =>
      rw [ZipTransducer.run_nil_cons]
      simpa [bitsEqZip] using hfalseR v
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil]
      simpa [bitsEqZip] using hfalseL u
    | cons b v =>
      rw [ZipTransducer.run_cons_cons, ih]
      cases a <;> cases b <;> cases c <;> simp [bitsEqZip]

/-- Linear-time bitstring equality test via a 1-bit `ZipTransducer`. -/
theorem bitsEq_inO :
    ComputableInO (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
  (bitsEqZip.computableInDegree fun p => by
    rw [encBool_apply, encBits_apply, encBits_apply, show bitsEqZip.q₀ = true from rfl,
      run_bitsEqZip]
    simp).inO_one

private lemma guardedState_defCfg_inO {π : Type} (eP : π ↪ List Bool) (d : Desc) :
    ComputableInO (fun st : GuardedState π => st.cfg.getD (init d, [])) (eGuardedState eP) eCfgOut
      (fun st => (eGuardedState eP st).length) (fun st => (eGuardedState eP st).length) := by
  have h := (ComputableInDegree.optionElim_one (encA := encOption eCfgOut) (encB := eCfgOut)
    (encC := eCfgOut) (body := fun _ c => c) ComputableInDegree.id'
    (ComputableInDegree.const (encIn := encOption eCfgOut) (encMid := eCfgOut) (init d, [])).mono
    (ComputableInDegree.snd (encOption eCfgOut) eCfgOut)).inO_one
  have h2 := h.of_enc_eq (g := fun o : Option (SCfg × List ℕ) => o.getD (init d, []))
    fun o => by cases o <;> rfl
  refine (h2.comp_linear (eGuardedState_cfg_inO eP)).mono ((eCfgOut (init d, [])).length + 8)
    (fun st => ?_) (fun st => ?_) <;>
    · have h1 := eGuardedState_cfg_length_le eP st
      nlinarith

private lemma guardedState_defCfg_len_le {π : Type} (eP : π ↪ List Bool) (d : Desc)
    (st : GuardedState π) :
    (eCfgOut (st.cfg.getD (init d, []))).length ≤
      (eGuardedState eP st).length + (eCfgOut (init d, [])).length := by
  rcases st with ⟨p, cap, _ | c⟩
  · simp only [Option.getD_none]
    omega
  · have hcfg := eGuardedState_cfg_length_le eP ⟨p, cap, some c⟩
    simp only [Option.getD_some, encOption_some, List.length_cons] at hcfg ⊢
    exact (Nat.le_of_succ_le hcfg).trans (Nat.le_add_right _ _)

private lemma listLen_le_const_inO {α β : Type} {eA : α ↪ List Bool} (eB : β ↪ List Bool)
    {f : α → List β} (k c0 : ℕ)
    (hf : ComputableInO f eA (encList eB) (fun a => (eA a).length) (fun a => (eA a).length))
    (hflen : ∀ a, (encList eB (f a)).length ≤ (eA a).length + c0) :
    ComputableInO (fun a => decide ((f a).length ≤ k)) eA encBool
      (fun a => (eA a).length) (fun a => (eA a).length) := by
  have hd := (ComputableInDegree.dropUnary eB).inO_one.comp
    (hf.prod (ComputableInO.const (encIn := eA) (encMid := encUnary) k))
  refine ((ComputableInO.isEmpty' hd).of_enc_eq (g := fun a => decide ((f a).length ≤ k))
    fun a => congrArg encBool (by
      by_cases h : (f a).length ≤ k <;> simp [List.drop_eq_nil_iff, h])).mono
    (4 * k + 8 * c0 + 16) (fun a => ?_) (fun a => ?_)
  all_goals
    have := hflen a
    have := length_encList_sublist eB (List.drop_sublist k (f a))
    simp only [Function.comp_apply, length_encProd, encUnary_apply, List.length_replicate] at this ⊢
    nlinarith

private lemma guardedStepCond_inO {π : Type} {eP : π ↪ List Bool} (d : Desc)
    {capP : π → ℕ}
    (hcapP_inO : ComputableInO capP eP encNat (fun p => (eP p).length) (fun p => (eP p).length))
    (K_log : ℕ) :
    ComputableInO (fun st : GuardedState π =>
        st.cfg.isSome && (decide ((eP st.param).length ≤ st.cap) &&
        (decide ((eCfgOut (st.cfg.getD (init d, []))).length ≤ st.cap) &&
        (decide ((st.cfg.getD (init d, [])).1.workTapes.length ≤ descLen d) &&
        (decide ((st.cfg.getD (init d, [])).1.inputPos ≤ capP st.param) &&
        (decide ((st.cfg.getD (init d, [])).2.length ≤ 1) &&
        decide ((encNat (capP st.param)).length ≤ K_log * (st.cap.size + 1))))))))
      (eGuardedState eP) encBool
      (fun st => (eGuardedState eP st).length) (fun st => (eGuardedState eP st).length) := by
  obtain ⟨C_cap, hC_cap⟩ := length_output_le_of_inO hcapP_inO
  let eSt := eGuardedState eP
  let D := descLen d
  let c0Len := (eCfgOut (init d, [])).length
  have hp := eGuardedState_param_inO eP
  have hcap := eGuardedState_cap_inO eP
  have hdef := guardedState_defCfg_inO eP d
  have hcapP := hcapP_inO.comp_linear hp
  have hcapP_le (st : GuardedState π) :
      (encNat (capP st.param)).length ≤ C_cap * ((eSt st).length + 1) :=
    (hC_cap st.param).trans (Nat.mul_le_mul_left C_cap
      (Nat.add_le_add_right (eGuardedState_param_length_le eP st) 1))
  have hlenNat {β : Type} {eB : β ↪ List Bool} {f : GuardedState π → β}
      (hf : ComputableInO f eSt eB (fun st => (eSt st).length) (fun st => (eSt st).length)) :
      ComputableInO (fun st => (eB (f st)).length) eSt encNat
        (fun st => (eSt st).length) (fun st => (eSt st).length) :=
    (ComputableInO.lengthNat.comp_linear
      ((ComputableInO.of_eq (encIn := eB) (encMid := encBits) fun _ => rfl).comp_linear hf)).mono
      4 (fun _ => by omega) (fun _ => by omega)
  have hle_lin {f g : GuardedState π → ℕ} {M : ℕ}
      (hf : ComputableInO f eSt encNat (fun st => (eSt st).length) (fun st => (eSt st).length))
      (hg : ComputableInO g eSt encNat (fun st => (eSt st).length) (fun st => (eSt st).length))
      (hfg : ∀ st, (encNat (f st)).length + (encNat (g st)).length ≤ M * ((eSt st).length + 1)) :
      ComputableInO (fun st => decide (f st ≤ g st)) eSt encBool
        (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    refine ((ComputableInO.of_linear ComputableInDegree.natLe).comp_linear (hf.prod hg)).mono
      (4 * M + 16) (fun st => ?_) (fun st => ?_)
    all_goals
      have := hfg st
      have := length_encProd (enc₁ := encNat) (enc₂ := encNat) (f st, g st)
      nlinarith
  have hisSome := (ComputableInDegree.isSome eCfgOut).inO_one.comp_linear (eGuardedState_cfg_inO eP)
  have hg0 := hle_lin (M := 2) (hlenNat hp) hcap fun st => by
    have := eGuardedState_param_length_le eP st
    have := eGuardedState_cap_length_le eP st
    have := Nat.size_le_self (eP st.param).length
    rw [length_encNat_eq_size]
    dsimp only [eSt] at *
    omega
  have hg1 := hle_lin (M := c0Len + 2) (hlenNat hdef) hcap fun st => by
    have := guardedState_defCfg_len_le eP d st
    have := eGuardedState_cap_length_le eP st
    have := Nat.size_le_self (eCfgOut (st.cfg.getD (init d, []))).length
    rw [length_encNat_eq_size]
    nlinarith
  have hcf := hdef.fst'.of_enc_eq (encC := eCfgFields)
    (g := fun st : GuardedState π => ((st.cfg.getD (init d, [])).1.state,
      (st.cfg.getD (init d, [])).1.inputPos, (st.cfg.getD (init d, [])).1.workTapes)) fun _ => rfl
  have hg2 := listLen_le_const_inO eTape D c0Len hcf.snd'.snd' fun st => by
    have hdl := guardedState_defCfg_len_le eP d st
    dsimp only [eSt, c0Len] at *
    simp only [eCfgOut, eCfg_apply, length_encProd] at hdl ⊢
    omega
  have hg3 := hle_lin (M := c0Len + C_cap + 2) hcf.snd'.fst' hcapP fun st => by
    have hdl := guardedState_defCfg_len_le eP d st
    have := hcapP_le st
    dsimp only [eSt, c0Len, Function.comp_apply] at *
    simp only [eCfgOut, eCfg_apply, length_encProd] at hdl ⊢
    nlinarith
  have hg4 := listLen_le_const_inO encUnary 1 c0Len hdef.snd' fun st => by
    have hdl := guardedState_defCfg_len_le eP d st
    dsimp only [eSt, c0Len] at *
    simp only [eCfgOut, length_encProd] at hdl ⊢
    omega
  have hcap_sz : ComputableInO (fun st : GuardedState π => st.cap.size) eSt encNat
      (fun st => (eSt st).length) (fun st => (eSt st).length) :=
    (hlenNat hcap).of_enc_eq fun st => congrArg encNat (length_encNat_eq_size st.cap).symm
  have hg5 : ComputableInO (fun st : GuardedState π =>
      decide ((encNat (capP st.param)).length ≤ K_log * (st.cap.size + 1))) eSt encBool
      (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    have h := (powMulLeGuard_inO 1 1 K_log Nat.one_pos).comp ((hlenNat hcapP).prod hcap_sz)
    refine (h.of_enc_eq fun st => by simp only [Function.comp_apply, pow_one]).mono
      (8 * C_cap + 16) (fun st => ?_) (fun st => ?_)
    all_goals
      have h1 : (encNat (encNat (capP st.param)).length).length ≤
          C_cap * ((eSt st).length + 1) :=
        (length_encNat_eq_size _ ▸ Nat.size_le_self _).trans (hcapP_le st)
      have h2 : st.cap.size ≤ (eSt st).length :=
        length_encNat_eq_size st.cap ▸ eGuardedState_cap_length_le eP st
      have h3 : (encNat st.cap.size).length ≤ st.cap.size :=
        length_encNat_eq_size st.cap.size ▸ Nat.size_le_self st.cap.size
      have hpair := length_encProd (enc₁ := encNat) (enc₂ := encNat)
        ((encNat (capP st.param)).length, st.cap.size)
      dsimp only [Function.comp_apply, eSt] at h1 h2 hpair ⊢
      nlinarith
  exact (hisSome.and' (hg0.and' (hg1.and' (hg2.and' (hg3.and' (hg4.and' hg5)))))).mono 16
    (fun _ => by dsimp only [eSt]; omega) (fun _ => by dsimp only [eSt]; omega)

private lemma lookStepTime_le_of_guarded {π : Type} {eP : π ↪ List Bool} (d : Desc)
    {look : π × ℕ → Option ℕ} {TL SL : π × ℕ → ℕ} {capP : π → ℕ} {L_cap K_log : ℕ}
    (hsym_le : ∀ p q, q ≤ capP p → (eSym (look (p, q))).length ≤ 2)
    (hTL_le : ∀ p q, q ≤ capP p →
      TL (p, q) + SL (p, q) ≤ L_cap * ((eP p).length + 1) * ((encNat (capP p)).length + 1) ^ 2)
    {p : π} {cap : ℕ} {c : SCfg × List ℕ}
    (g0 : (eP p).length ≤ cap) (g1 : (eCfgOut c).length ≤ cap)
    (g2 : c.1.workTapes.length ≤ descLen d) (g3 : c.1.inputPos ≤ capP p) (g4 : c.2.length ≤ 1)
    (g5 : (encNat (capP p)).length ≤ K_log * (cap.size + 1)) :
    let D := descLen d
    lookStepTime d look TL SL (p, c) ≤
      (L_cap + 1) * (K_log + 2) ^ 2 * ((2 * D + 1) * (D + 1) * (4 * D + 20) + 10) *
        ((cap + 1) * (cap.size + 1) ^ 2) := by
  intro D
  set M_D := (2 * D + 1) * (D + 1) * (4 * D + 20)
  set K_L := (K_log + 2) ^ 2
  set M_lt := (L_cap + 1) * K_L * (M_D + 10)
  set W := (cap + 1) * (cap.size + 1) ^ 2
  have h1 : 1 ≤ (cap.size + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2 : 1 ≤ K_L := Nat.one_le_pow _ _ (by omega)
  have h3 : cap + 1 ≤ W := Nat.le_mul_of_pos_right _ h1
  have h4 : (cap.size + 1) ^ 2 ≤ W := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hw := wTime_le d c.1 _ (hsym_le p c.1.inputPos g3) g2
  have htl := hTL_le p c.1.inputPos g3
  have hpos_le : (encNat c.1.inputPos).length ≤ (encNat (capP p)).length := length_encNat_mono g3
  have hcfg_le : (eCfg c.1).length ≤ cap := by
    simp only [eCfgOut, length_encProd] at g1
    omega
  have hlog_sq : ((encNat (capP p)).length + 1) ^ 2 ≤ K_L * (cap.size + 1) ^ 2 := calc
    ((encNat (capP p)).length + 1) ^ 2
        ≤ ((K_log + 2) * (cap.size + 1)) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
    _ = K_L * (cap.size + 1) ^ 2 := mul_pow _ _ _
  have hpos_sq : ((encNat c.1.inputPos).length + 1) ^ 2 ≤ K_L * W :=
    ((Nat.pow_le_pow_left (by omega) 2).trans hlog_sq).trans (Nat.mul_le_mul_left K_L h4)
  have htl2 : TL (p, c.1.inputPos) + SL (p, c.1.inputPos) ≤ L_cap * K_L * W := calc
    TL (p, c.1.inputPos) + SL (p, c.1.inputPos)
        ≤ L_cap * ((eP p).length + 1) * ((encNat (capP p)).length + 1) ^ 2 := htl
    _ ≤ L_cap * (cap + 1) * (K_L * (cap.size + 1) ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left L_cap (by omega)) hlog_sq
    _ = L_cap * K_L * W := by dsimp only [W]; ring
  have hw2 : (2 * D + 1) * (D + 1) * (4 * D + 2 * (eCfg c.1).length + 12) ≤ M_D * W := by
    have ha : 4 * D + 2 * (eCfg c.1).length + 12 ≤ (4 * D + 20) * W := by
      have : 4 * D ≤ 4 * D * W := Nat.le_mul_of_pos_right _ (by omega)
      have : (4 * D + 20) * W = 4 * D * W + 20 * W := Nat.add_mul _ _ _
      omega
    exact (Nat.mul_le_mul_left _ ha).trans_eq (by dsimp only [M_D]; ring)
  have hsum : L_cap * K_L + M_D + K_L + 2 ≤ M_lt := by
    have ha : (L_cap + 1) * K_L * (M_D + 10) =
        (L_cap + 1) * K_L * M_D + 10 * ((L_cap + 1) * K_L) := by ring
    have hb : L_cap * K_L + K_L = (L_cap + 1) * K_L := by ring
    have hc : M_D ≤ (L_cap + 1) * K_L * M_D :=
      Nat.le_mul_of_pos_left M_D (Nat.mul_pos (Nat.succ_pos _) h2)
    dsimp only [M_lt]
    omega
  have hL_Mlt : L_cap * K_L * W + M_D * W + K_L * W + 2 * W ≤ M_lt * W :=
    (by ring : _ = (L_cap * K_L + M_D + K_L + 2) * W).trans_le (Nat.mul_le_mul_right W hsum)
  dsimp only [D] at hw2
  dsimp only [lookStepTime]
  omega

private lemma guardedStep_inO {π : Type} {eP : π ↪ List Bool} (d : Desc)
    {look : π × ℕ → Option ℕ} {TL SL : π × ℕ → ℕ} {capP : π → ℕ} {L_cap : ℕ}
    (hlook : ComputableInO look (encProd eP encNat) eSym TL SL)
    (hcapP_inO : ComputableInO capP eP encNat (fun p => (eP p).length) (fun p => (eP p).length))
    (hsym_le : ∀ p q, q ≤ capP p → (eSym (look (p, q))).length ≤ 2)
    (hTL_le : ∀ p q, q ≤ capP p →
      TL (p, q) + SL (p, q) ≤ L_cap * ((eP p).length + 1) * ((encNat (capP p)).length + 1) ^ 2)
    (K_log : ℕ) :
    ComputableInO (guardedStep eP d look capP K_log)
      (eGuardedState eP) (eGuardedState eP)
      (fun st => (eGuardedState eP st).length + (st.cap + 1) * (st.cap.size + 1) ^ 2)
      (fun st => (eGuardedState eP st).length + (st.cap + 1) * (st.cap.size + 1) ^ 2) := by
  let eSt := eGuardedState eP
  let D := descLen d
  have hp := eGuardedState_param_inO eP
  have hcap := eGuardedState_cap_inO eP
  have hdef := guardedState_defCfg_inO eP d
  have hguard := guardedStepCond_inO (eP := eP) d hcapP_inO K_log
  have hstep_c := (lookStep_inO d look hlook).comp (hp.prod hdef)
  have hlen_c' : ComputableInO (fun st : GuardedState π =>
      (eCfgOut (lookStep d look st.param (st.cfg.getD (init d, [])))).length) eSt encNat _ _ :=
    ComputableInO.lengthNat.comp
      ((ComputableInO.of_eq (encIn := eCfgOut) (encMid := encBits) fun _ => rfl).comp hstep_c)
  have hchk_c' := (ComputableInO.of_linear ComputableInDegree.natLe).comp (hlen_c'.prod hcap)
  have hsome_c' := (ComputableInDegree.optionSome (enc₁ := eCfgOut)
    (enc := encOption eCfgOut)).inO_one.comp hstep_c
  have hnone_st := ComputableInO.const (encIn := eSt) (encMid := encOption eCfgOut)
    (none : Option (SCfg × List ℕ))
  have hall := (eGuardedState_mk_inO eP hp hcap
    (hguard.ite (hchk_c'.ite hsome_c' hnone_st) hnone_st)).of_enc_eq
    (g := guardedStep eP d look capP K_log) fun st => by
    apply congrArg eSt
    rcases st with ⟨p, cap, _ | c⟩
    · simp [guardedStep]
    · dsimp only [guardedStep, D, Function.comp_apply]
      simp only [Option.isSome_some, Option.getD_some, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      split_ifs <;> simp_all
  obtain ⟨C_step, hC_step⟩ := length_output_le_of_inO (lookStep_inO d look hlook)
  set M_lt := (L_cap + 1) * (K_log + 2) ^ 2 * ((2 * D + 1) * (D + 1) * (4 * D + 20) + 10)
  set K_all := 100 * (C_step + 1) * (M_lt + 10) + 1000
  refine (fun hbound => hall.mono K_all hbound hbound) fun st => ?_
  clear hp hcap hdef hguard hstep_c hlen_c' hchk_c' hsome_c' hnone_st hall
  dsimp only [Function.comp_apply]
  set c := st.cfg.getD (init d, [])
  set W := (st.cap + 1) * (st.cap.size + 1) ^ 2
  set gcond : Bool := st.cfg.isSome && (decide ((eP st.param).length ≤ st.cap) &&
      (decide ((eCfgOut c).length ≤ st.cap) && (decide (c.1.workTapes.length ≤ D) &&
      (decide (c.1.inputPos ≤ capP st.param) && (decide (c.2.length ≤ 1) &&
      decide ((encNat (capP st.param)).length ≤ K_log * (st.cap.size + 1)))))))
  have hK_E : 1000 * ((eSt st).length + W + 1) ≤ K_all * ((eSt st).length + W + 1) :=
    Nat.mul_le_mul_right _ (by dsimp only [K_all]; omega)
  cases hg : gcond
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [eSt] at hK_E ⊢
    omega
  · have hg' := hg
    simp only [gcond, Bool.and_eq_true, decide_eq_true_eq] at hg'
    rcases hg' with ⟨-, g0, g1, g2, g3, g4, g5⟩
    have hlt_w : lookStepTime d look TL SL (st.param, c) ≤ M_lt * W :=
      lookStepTime_le_of_guarded d hsym_le hTL_le g0 g1 g2 g3 g4 g5
    have h3 : st.cap + 1 ≤ W := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hpair_pc : (encProd eP (encProd eCfg (encList encUnary)) (st.param, c)).length ≤
        3 * st.cap + 1 := by
      have hp := length_encProd (enc₁ := eP) (enc₂ := encProd eCfg (encList encUnary)) (st.param, c)
      dsimp only [eCfgOut] at g1 hp
      omega
    have hc'_len2 : (eCfgOut (lookStep d look st.param c)).length ≤ C_step * ((M_lt + 4) * W) := by
      have h1 : (eCfgOut (lookStep d look st.param c)).length ≤
          C_step * (3 * st.cap + 1 + M_lt * W + 1) :=
        (hC_step (st.param, c)).trans (Nat.mul_le_mul_left C_step (by omega))
      refine h1.trans (Nat.mul_le_mul_left C_step ?_)
      have : (M_lt + 4) * W = M_lt * W + 4 * W := Nat.add_mul _ _ _
      omega
    have hpair_chk : (encProd encNat encNat
        ((eCfgOut (lookStep d look st.param c)).length, st.cap)).length ≤
        2 * (eCfgOut (lookStep d look st.param c)).length + 1 + (eSt st).length := by
      have hcap_enc := eGuardedState_cap_length_le eP st
      have hp := length_encProd (enc₁ := encNat) (enc₂ := encNat)
        ((eCfgOut (lookStep d look st.param c)).length, st.cap)
      have hsz := length_encNat_eq_size (eCfgOut (lookStep d look st.param c)).length ▸
        Nat.size_le_self _
      dsimp only at hp
      dsimp only [eSt] at hcap_enc ⊢
      omega
    have hK_W : 100 * ((C_step + 1) * ((M_lt + 10) * W)) ≤ K_all * ((eSt st).length + W + 1) :=
      (by ring : _ = (100 * (C_step + 1) * (M_lt + 10)) * W).trans_le
        ((Nat.mul_le_mul_right W (by dsimp only [K_all]; omega)).trans
          (Nat.mul_le_mul_left K_all (by omega)))
    have hCW_le : C_step * ((M_lt + 4) * W) ≤ (C_step + 1) * ((M_lt + 10) * W) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right W (by omega))
    have hMW_le : M_lt * W ≤ (C_step + 1) * ((M_lt + 10) * W) :=
      (Nat.mul_le_mul_right W (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hW_le' : W ≤ (C_step + 1) * ((M_lt + 10) * W) :=
      (Nat.le_mul_of_pos_left W (Nat.mul_pos (Nat.succ_pos _) (by omega))).trans_eq
        (Nat.mul_assoc _ _ _)
    simp only [↓reduceIte]
    split_ifs <;>
      (dsimp only [eSt, c] at hpair_pc hlt_w hc'_len2 hpair_chk hK_W hK_E ⊢; omega)

private lemma blockLang_compl_eval_eq {π : Type} {eP : π ↪ List Bool} (d : Desc)
    (look : π × ℕ → Option ℕ) (capP : π → ℕ) (A_pow B_pow K_log : ℕ) (q : BlockQuery π) :
    let N := (encBlk eP q).length
    let n_s := if (ofBits q.stepBits) ^ A_pow ≤ (N + 1) ^ B_pow then ofBits q.stepBits else 0
    let fin := ((guardedStep eP d look capP K_log)^[n_s] ⟨q.param, N, some q.startCfg⟩).cfg
    (!(decide ((ofBits q.stepBits) ^ A_pow ≤ (N + 1) ^ B_pow) &&
      (fin.isSome && decide (fin.elim [] eCfgOut = q.nextBits)))) =
      indicator (BlockLang eP d look capP A_pow B_pow K_log)ᶜ q := by
  intro N n_s fin
  unfold indicator
  by_cases hmem : q ∈ (BlockLang eP d look capP A_pow B_pow K_log)ᶜ
  · rw [ite_eq_left hmem]
    simp only [Set.mem_compl_iff, BlockLang, guardedEnd, Set.mem_ofPred_eq, not_and,
      not_exists] at hmem
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hp : (ofBits q.stepBits) ^ A_pow ≤ (N + 1) ^ B_pow
    · right
      have hfin_eq : fin = ((guardedStep eP d look capP K_log)^[ofBits q.stepBits]
          ⟨q.param, N, some q.startCfg⟩).cfg := by simp only [fin, n_s, hp, ↓reduceIte]
      rw [hfin_eq]
      cases hres : ((guardedStep eP d look capP K_log)^[ofBits q.stepBits]
          ⟨q.param, N, some q.startCfg⟩).cfg with
      | none => exact Or.inl rfl
      | some c' => exact Or.inr (hmem hp c' hres)
    · exact Or.inl hp
  · rw [ite_eq_right hmem]
    simp only [Set.mem_compl_iff, not_not, BlockLang, guardedEnd, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨hp, c', hres, heq⟩
    have hfin_eq : fin = some c' := by simp only [fin, n_s, N, hp, ↓reduceIte, hres]
    simp only [hp, N, decide_true, hfin_eq, Option.isSome_some, Option.elim_some, heq,
      Bool.and_self, Bool.not_true]

private lemma blockLang_compl_iter_bounds {π : Type} {eP : π ↪ List Bool} (d : Desc)
    (look : π × ℕ → Option ℕ) (capP : π → ℕ) {A_pow B_pow K_log : ℕ} (hA : 0 < A_pow)
    (q : BlockQuery π) :
    let N := (encBlkInt eP q).length
    let n_s := if (ofBits q.stepBits) ^ A_pow ≤ (N + 1) ^ B_pow then ofBits q.stepBits else 0
    let fin := ((guardedStep eP d look capP K_log)^[n_s] ⟨q.param, N, some q.startCfg⟩).cfg
    let S_w := (N + 1) * (N.size + 1) ^ 2
    let T_w := S_w * (powRootFloor B_pow A_pow (N + 1) + 1)
    let B2 := (B_pow + 2) ^ 2
    (n_s + 1) * (10 * S_w + 8 * (N + 1) + ((encNat n_s).length + 1) ^ 2) ≤ 20 * B2 * T_w ∧
      (encNat n_s).length ≤ B2 * S_w ∧
      (encOption eCfgOut fin).length ≤ N + 1 ∧
      (encProd encBits encBits (fin.elim [] eCfgOut, q.nextBits)).length ≤ 3 * (N + 1) := by
  intro N n_s fin S_w T_w B2
  have hn_le : n_s ≤ powRootFloor B_pow A_pow (N + 1) := by
    dsimp only [n_s]
    split_ifs with hp
    · exact le_powRootFloor_of_pow_le hA hp
    · exact Nat.zero_le _
  have hn_pow : n_s ^ A_pow ≤ (N + 1) ^ B_pow := by
    dsimp only [n_s]
    split_ifs with hp
    · exact hp
    · rw [Nat.zero_pow hA]
      exact Nat.zero_le _
  have hn_sz : (encNat n_s).length ≤ B_pow * (N.size + 1) + 1 :=
    length_encNat_eq_size n_s ▸ size_le_of_pow_le_pow hA hn_pow
  have hnsz_sq : ((encNat n_s).length + 1) ^ 2 ≤ B2 * (N.size + 1) ^ 2 :=
    (Nat.pow_le_pow_left (by nlinarith) 2).trans_eq (mul_pow _ _ _)
  have hlen_fin : (encOption eCfgOut fin).length ≤ N + 1 :=
    guardedStep_iterate_len_le eP d look capP K_log q.param N q.startCfg
      (encBlkInt_startCfg_length_le eP q) n_s
  have hbits_len : (fin.elim [] eCfgOut).length ≤ N + 1 := by
    cases h : fin with
    | none => simp
    | some c' =>
      rw [h] at hlen_fin
      simp only [encOption_some, List.length_cons] at hlen_fin
      simp only [Option.elim_some]
      omega
  have hwn_len : q.nextBits.length ≤ N := encBlkInt_nextBits_length_le eP q
  have hpair_eq : (encProd encBits encBits (fin.elim [] eCfgOut, q.nextBits)).length ≤
      3 * (N + 1) := by
    have hp := length_encProd (enc₁ := encBits) (enc₂ := encBits) (fin.elim [] eCfgOut, q.nextBits)
    dsimp only [encBits_apply] at hp
    omega
  have hb : 1 ≤ B2 := Nat.one_le_pow _ _ (by omega)
  have hN_le : N + 1 ≤ S_w := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hc : (N.size + 1) ^ 2 ≤ S_w := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have ha : 10 * S_w + 8 * (N + 1) + ((encNat n_s).length + 1) ^ 2 ≤ 20 * B2 * S_w := by
    nlinarith
  have h1_mul : (n_s + 1) * (10 * S_w + 8 * (N + 1) + ((encNat n_s).length + 1) ^ 2) ≤
      20 * B2 * T_w :=
    (Nat.mul_le_mul (Nat.add_le_add_right hn_le 1) ha).trans_eq (by dsimp only [T_w]; ring)
  have hn_sz_le : (encNat n_s).length ≤ B2 * S_w := by
    have : (encNat n_s).length ≤ ((encNat n_s).length + 1) ^ 2 :=
      (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)
    nlinarith
  exact ⟨h1_mul, hn_sz_le, hlen_fin, hpair_eq⟩

/-- **Complexity of `BlockLangᶜ`:** On every input `q : BlockQuery π` of length
`N = (encBlk eP q).length`, `BlockLangᶜ` is decided in `TISP` with time
`O((N + 1) · (N.size + 1)² · (⌊(N+1)^{B/A}⌋ + 1))` and space `O((N + 1) · (N.size + 1)²)`. -/
theorem blockLang_compl_mem_TISP {π : Type} [Inhabited π] {eP : π ↪ List Bool} (d : Desc)
    {look : π × ℕ → Option ℕ} {TL SL : π × ℕ → ℕ} {capP : π → ℕ} {L_cap : ℕ}
    (hlook : ComputableInO look (encProd eP encNat) eSym TL SL)
    (hcapP_inO : ComputableInO capP eP encNat (fun p => (eP p).length) (fun p => (eP p).length))
    (hsym_le : ∀ p q, q ≤ capP p → (eSym (look (p, q))).length ≤ 2)
    (hTL_le : ∀ p q, q ≤ capP p →
      TL (p, q) + SL (p, q) ≤ L_cap * ((eP p).length + 1) * ((encNat (capP p)).length + 1) ^ 2)
    {A_pow B_pow K_log : ℕ} (hA : 0 < A_pow) :
    (BlockLang eP d look capP A_pow B_pow K_log)ᶜ ∈
      TISP (encBlk eP)
        (fun N => (N + 1) * (N.size + 1) ^ 2 * (powRootFloor B_pow A_pow (N + 1) + 1))
        (fun N => (N + 1) * (N.size + 1) ^ 2) := by
  let eQ := encBlkInt eP
  let eSt := eGuardedState eP
  let N_fn (q : BlockQuery π) := (eQ q).length
  have hst_inO := guardedStep_inO d hlook hcapP_inO hsym_le hTL_le K_log
  have hN_inO : ComputableInO N_fn eQ encNat N_fn N_fn :=
    (ComputableInO.lengthNat.comp_linear (ComputableInO.of_eq (encIn := eQ)
      (encMid := encBits) fun _ => rfl)).mono 4
      (fun _ => by dsimp only [N_fn, eQ]; omega) (fun _ => by dsimp only [N_fn, eQ]; omega)
  have hbw_nat : ComputableInO (fun q : BlockQuery π => ofBits q.stepBits) eQ encNat N_fn N_fn :=
    ComputableInO.bitsToNat.comp_linear (encBlkInt_stepBits_inO eP)
  have hpow_ok : ComputableInO (fun q : BlockQuery π =>
      decide ((ofBits q.stepBits) ^ A_pow ≤ (N_fn q + 1) ^ B_pow)) eQ encBool N_fn N_fn := by
    have h := (powMulLeGuard_inO A_pow B_pow 1 hA).comp (hbw_nat.prod hN_inO)
    refine (h.of_enc_eq fun q => by simp only [Function.comp_apply, Nat.one_mul]).mono 32
      (fun q => ?_) (fun q => ?_) <;>
      · have h1 : (encNat (ofBits q.stepBits)).length ≤ N_fn q :=
          (length_encNat_ofBits_le q.stepBits).trans (encBlkInt_stepBits_length_le eP q)
        have h2 : (encNat (N_fn q)).length ≤ N_fn q :=
          length_encNat_eq_size _ ▸ Nat.size_le_self _
        have hpair := length_encProd (enc₁ := encNat) (enc₂ := encNat) (ofBits q.stepBits, N_fn q)
        dsimp only at hpair
        omega
  have hn_steps : ComputableInO (fun q : BlockQuery π =>
      if (ofBits q.stepBits) ^ A_pow ≤ (N_fn q + 1) ^ B_pow then ofBits q.stepBits else 0)
      eQ encNat N_fn N_fn :=
    ((hpow_ok.ite hbw_nat (ComputableInO.const (encIn := eQ) (encMid := encNat) 0)).of_enc_eq
      fun q => by
        by_cases hp : (ofBits q.stepBits) ^ A_pow ≤ (N_fn q + 1) ^ B_pow <;>
          simp only [hp, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]).mono 8
      (fun q => by split_ifs <;> (dsimp only [N_fn, eQ]; omega))
      (fun q => by split_ifs <;> (dsimp only [N_fn, eQ]; omega))
  have hinit_st : ComputableInO (fun q : BlockQuery π =>
      GuardedState.mk q.param (N_fn q) (some q.startCfg)) eQ eSt N_fn N_fn :=
    (eGuardedState_mk_inO eP (encBlkInt_param_inO eP) hN_inO
      ((ComputableInDegree.optionSome (enc₁ := eCfgOut)
        (enc := encOption eCfgOut)).inO_one.comp_linear (encBlkInt_startCfg_inO eP))).mono 8
      (fun _ => by dsimp only [N_fn, eQ]; omega) (fun _ => by dsimp only [N_fn, eQ]; omega)
  have hst_len (q : BlockQuery π) (k : ℕ) :
      (eSt ((guardedStep eP d look capP K_log)^[k] ⟨q.param, N_fn q, some q.startCfg⟩)).length ≤
        6 * (N_fn q + 1) := by
    obtain ⟨h1, h2⟩ := guardedStep_iterate_fst_eq eP d look capP K_log q.param (N_fn q)
      (some q.startCfg) k
    have hlen := guardedStep_iterate_len_le eP d look capP K_log q.param (N_fn q) q.startCfg
      (encBlkInt_startCfg_length_le eP q) k
    have hp_le := encBlkInt_param_length_le eP q
    have hN_enc : (encNat (N_fn q)).length ≤ N_fn q := length_encNat_eq_size _ ▸ Nat.size_le_self _
    simp only [eSt, eGuardedState_apply, eGuardedStateFields, length_encProd, h1, h2]
    dsimp only [N_fn, eQ] at hlen hp_le hN_enc ⊢
    omega
  have hiter_bd (q : BlockQuery π) (k : ℕ) :
      let st := (guardedStep eP d look capP K_log)^[k] ⟨q.param, N_fn q, some q.startCfg⟩
      (eSt st).length + (st.cap + 1) * (st.cap.size + 1) ^ 2 ≤
        10 * (N_fn q + 1) * ((N_fn q).size + 1) ^ 2 := by
    have h2 := (guardedStep_iterate_fst_eq eP d look capP K_log q.param (N_fn q)
      (some q.startCfg) k).2
    have hst := hst_len q k
    have hW : N_fn q + 1 ≤ (N_fn q + 1) * ((N_fn q).size + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    dsimp only
    rw [h2]
    nlinarith
  have hit := ComputableInO.iterate
    (R := fun q => 10 * (N_fn q + 1) * ((N_fn q).size + 1) ^ 2)
    (Q := fun q => 10 * (N_fn q + 1) * ((N_fn q).size + 1) ^ 2)
    (B := fun q => 8 * (N_fn q + 1)) hn_steps hinit_st hst_inO
    (fun q k _ => hiter_bd q k) (fun q k _ => hiter_bd q k)
    (fun q k _ => (hst_len q k).trans (by omega))
  have hoc_fin := (eGuardedState_cfg_inO eP).comp_linear hit
  have hbits_fin := ((ComputableInDegree.optionElim_one (encA := encOption eCfgOut)
    (encB := eCfgOut) (encC := encBits) (body := fun _ c => eCfgOut c) ComputableInDegree.id'
    (ComputableInDegree.const (encIn := encOption eCfgOut) (encMid := encBits) []).mono
    ((ComputableInDegree.of_eq (encIn := eCfgOut) (encMid := encBits) fun _ => rfl).comp
      (ComputableInDegree.snd (encOption eCfgOut) eCfgOut))).inO_one).comp hoc_fin
  have hdec := (hpow_ok.and' (((ComputableInDegree.isSome eCfgOut).inO_one.comp hoc_fin).and'
    (bitsEq_inO.comp (hbits_fin.prod (encBlkInt_nextBits_inO eP))))).not'
  rw [show encBlk eP = eQ from Function.Embedding.ext fun _ => rfl, mem_TISP_iff_computableInO]
  refine (hdec.of_enc_eq (g := indicator (BlockLang eP d look capP A_pow B_pow K_log)ᶜ) fun q =>
    congrArg encBool (blockLang_compl_eval_eq (eP := eP) d look capP A_pow B_pow K_log q).symm).mono
    (400 * (B_pow + 2) ^ 2) (fun q => ?_) (fun q => ?_)
  all_goals
    obtain ⟨h1_mul, hn_sz_le, hlen_fin, hpair_eq⟩ := blockLang_compl_iter_bounds d look capP hA q
    set N := N_fn q
    set S_w := (N + 1) * (N.size + 1) ^ 2
    set T_w := S_w * (powRootFloor B_pow A_pow (N + 1) + 1)
    set B2 := (B_pow + 2) ^ 2
    have hb : 1 ≤ B2 := Nat.one_le_pow _ _ (by omega)
    have hN_le : N + 1 ≤ S_w := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    have hW_le : S_w ≤ T_w := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hSw_B2 : S_w ≤ B2 * S_w := Nat.le_mul_of_pos_left S_w hb
    have hTw_B2 : T_w ≤ B2 * T_w := Nat.le_mul_of_pos_left T_w hb
    have h10_Sw : 10 * (N + 1) * (N.size + 1) ^ 2 = 10 * S_w := Nat.mul_assoc 10 _ _
    dsimp only [Function.comp_apply, N_fn] at h1_mul hn_sz_le hlen_fin hpair_eq ⊢
    nlinarith

/-! ### Part 2: Amplifying block-language `Σ₂TIME` verifiers to full runs -/

/-- Repeated bitstring doubling: `repeatPow2 k w` has length `2 ^ k * w.length`. -/
@[expose] def repeatPow2 : ℕ → List Bool → List Bool
  | 0, w => w
  | k + 1, w => let u := repeatPow2 k w; u ++ u

theorem length_repeatPow2 (k : ℕ) (w : List Bool) :
    (repeatPow2 k w).length = 2 ^ k * w.length := by
  induction k with
  | zero => simp [repeatPow2]
  | succ k ih =>
    simp only [repeatPow2, List.length_append, ih, pow_succ]
    ring

theorem repeatPow2_inO (k : ℕ) :
    ComputableInO (repeatPow2 k) encBits encBits (fun w => w.length) (fun w => w.length) := by
  induction k with
  | zero =>
    exact (ComputableInO.of_eq (encIn := encBits) (encMid := encBits) fun _ => rfl).mono 1
      (fun _ => by simp only [encBits_apply]; omega)
      (fun _ => by simp only [encBits_apply]; omega)
  | succ k ih =>
    exact (ih.bitsAppend' ih).mono 4 (fun _ => by omega) (fun _ => by omega)

/-- Counting leading `true`s of a bitstring. -/
@[expose] def leadTrues : List Bool → ℕ
  | true :: v => leadTrues v + 1
  | _ => 0

private def leadTruesT : Transducer Bool Bool where
  q₀ := true
  step q b := if q && b then (true, [true]) else (false, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem leadTruesT_run_false (v : List Bool) : leadTruesT.run false v = [] := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simpa [Transducer.run_cons, leadTruesT] using ih

private theorem leadTruesT_run (v : List Bool) :
    leadTruesT.run true v = List.replicate (leadTrues v) true := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · simpa [Transducer.run_cons, leadTruesT, leadTrues] using leadTruesT_run_false v
    · simpa [Transducer.run_cons, leadTruesT, leadTrues, List.replicate_succ] using ih

/-- Linear-time computability of `leadTrues`. -/
theorem leadTrues_inO :
    ComputableInO leadTrues encBits encUnary (fun v => (encBits v).length)
      (fun v => (encBits v).length) :=
  (ComputableInDegree.of_transducer leadTruesT fun v => (leadTruesT_run v).symm).inO_one

/-- `leadTrues` on `L` copies of `true` equals `L`. -/
theorem leadTrues_replicate_true (L : ℕ) : leadTrues (List.replicate L true) = L := by
  induction L with
  | zero => rfl
  | succ L ih => simpa [List.replicate_succ, leadTrues] using ih

/-- `leadTrues` on `i` copies of `true` followed by `false :: v` equals `i`. -/
theorem leadTrues_replicate_append (i : ℕ) (v : List Bool) :
    leadTrues (List.replicate i true ++ false :: v) = i := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [List.replicate_succ, leadTrues] using ih

/-- Unary affine length `z ↦ m * (z.length + 1) + a` in linear time and space. -/
theorem unaryAffineLen_inO (m a : ℕ) :
    ComputableInO (fun z : List Bool => m * (z.length + 1) + a) encBits encUnary
      (fun z => z.length) (fun z => z.length) := by
  induction m with
  | zero =>
    exact (ComputableInO.const (encIn := encBits) (encMid := encUnary) a).of_enc_eq
      (g := fun z : List Bool => 0 * (z.length + 1) + a) fun _ => by simp
  | succ m ih =>
    have h1 : ComputableInO (fun z : List Bool => z.length + 1) encBits encUnary
        (fun z => z.length) (fun z => z.length) :=
      ComputableInO.unarySucc'.comp_linear ComputableInO.lengthUnary
    have hadd := h1.append ih (encOut := encUnary)
      (g := fun z : List Bool => (m + 1) * (z.length + 1) + a) fun z => by
        simp only [encUnary_apply, ← List.replicate_add]
        congr 1; ring
    exact hadd.mono 4 (fun _ => by omega) (fun _ => by omega)

private lemma length_mem_frames_le (E w : List Bool) (hw : w ∈ frames E) : w.length ≤ E.length := by
  induction hn : E.length using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    by_cases hE : E = []
    · subst hE; simp at hw
    · rw [frames_of_ne_nil hE, List.mem_cons] at hw
      rcases hw with rfl | hw
      · have := length_undelimit_add_dropDelimited_le E; omega
      · have hlt := length_dropDelimited_lt hE
        exact (ih (dropDelimited E).length (hn ▸ hlt) (dropDelimited E) hw rfl).trans (by omega)

private lemma powRootFloor_le_of_pow_le {D_Z F_Z C_Z N Z : ℕ} (hFZ : 0 < F_Z)
    (h : N ^ D_Z ≤ C_Z * (Z + 1) ^ F_Z) :
    powRootFloor D_Z F_Z (N + 1) + 1 ≤ (2 ^ D_Z * (C_Z + 1) + 1) * (Z + 1) := by
  set r := powRootFloor D_Z F_Z (N + 1)
  have hr : r ^ F_Z ≤ (N + 1) ^ D_Z := powRootFloor_pow_le hFZ
  have hN1 : (N + 1) ^ D_Z ≤ 2 ^ D_Z * (N ^ D_Z + 1) := by
    rcases le_total N 1 with hN | hN
    · calc (N + 1) ^ D_Z ≤ 2 ^ D_Z := Nat.pow_le_pow_left (by omega) D_Z
        _ ≤ 2 ^ D_Z * (N ^ D_Z + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    · calc (N + 1) ^ D_Z ≤ (2 * N) ^ D_Z := Nat.pow_le_pow_left (by omega) D_Z
        _ = 2 ^ D_Z * N ^ D_Z := mul_pow 2 N D_Z
        _ ≤ 2 ^ D_Z * (N ^ D_Z + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h1 : 1 ≤ (Z + 1) ^ F_Z := Nat.one_le_pow _ _ (Nat.succ_pos Z)
  have hpow : r ^ F_Z ≤ (2 ^ D_Z * (C_Z + 1)) ^ F_Z * (Z + 1) ^ F_Z := by
    have hK : 2 ^ D_Z * (C_Z + 1) ≤ (2 ^ D_Z * (C_Z + 1)) ^ F_Z :=
      Nat.le_self_pow hFZ.ne' _
    calc r ^ F_Z ≤ (N + 1) ^ D_Z := hr
      _ ≤ 2 ^ D_Z * (N ^ D_Z + 1) := hN1
      _ ≤ 2 ^ D_Z * (C_Z * (Z + 1) ^ F_Z + (Z + 1) ^ F_Z) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add h h1)
      _ = (2 ^ D_Z * (C_Z + 1)) * (Z + 1) ^ F_Z := by ring
      _ ≤ (2 ^ D_Z * (C_Z + 1)) ^ F_Z * (Z + 1) ^ F_Z := Nat.mul_le_mul_right _ hK
  rw [← mul_pow] at hpow
  have hr_le : r ≤ (2 ^ D_Z * (C_Z + 1)) * (Z + 1) :=
    (Nat.pow_le_pow_iff_left hFZ.ne').mp hpow
  have : (2 ^ D_Z * (C_Z + 1) + 1) * (Z + 1) = (2 ^ D_Z * (C_Z + 1)) * (Z + 1) + (Z + 1) := by
    ring
  omega

/-- Witness unpacking helpers for `z = frame pb ++ u` where `u` frames `(bw, pad, ws)`. -/
private def zRest (w₀ z : List Bool) (i : ℕ) : List (List Bool) :=
  (w₀ :: frames (undelimit (dropDelimited (dropDelimited (dropDelimited z))))).drop i

private def zBlkWord (w₀ z : List Bool) (i : ℕ) : List Bool :=
  let u := dropDelimited z
  let R := zRest w₀ z i
  delimit (undelimit z) ++
    (delimit (R.headD []) ++
      (delimit (R.tail.headD []) ++
        (delimit (undelimit u) ++ undelimit (dropDelimited u))))

private lemma length_zBlkWord_le (w₀ z : List Bool) (i : ℕ) :
    (zBlkWord w₀ z i).length ≤ 10 * z.length + 4 * w₀.length + 10 := by
  set u := dropDelimited z
  set E := undelimit (dropDelimited (dropDelimited u))
  have hu : u.length ≤ z.length := length_dropDelimited_le z
  have hpb : (undelimit z).length ≤ z.length := by
    have := length_undelimit_add_dropDelimited_le z; omega
  have hbw : (undelimit u).length ≤ z.length := by
    have := length_undelimit_add_dropDelimited_le u; omega
  have hdu : (dropDelimited u).length ≤ z.length := (length_dropDelimited_le u).trans hu
  have hpad : (undelimit (dropDelimited u)).length ≤ z.length := by
    have := length_undelimit_add_dropDelimited_le (dropDelimited u); omega
  have hE : E.length ≤ z.length := by
    have := length_undelimit_add_dropDelimited_le (dropDelimited (dropDelimited u))
    have := length_dropDelimited_le (dropDelimited u)
    dsimp only [E]; omega
  have hmem_le : ∀ w ∈ zRest w₀ z i, w.length ≤ w₀.length + z.length := by
    intro w hw
    have h1 : w ∈ w₀ :: frames E := List.mem_of_mem_drop hw
    rw [List.mem_cons] at h1
    rcases h1 with rfl | h1
    · omega
    · exact (length_mem_frames_le E w h1).trans (by omega)
  have hh1 : ((zRest w₀ z i).headD []).length ≤ w₀.length + z.length := by
    cases h : zRest w₀ z i with
    | nil => simp
    | cons a l =>
      simp only [List.headD_cons]
      exact hmem_le a (by rw [h]; exact List.mem_cons_self)
  have hh2 : ((zRest w₀ z i).tail.headD []).length ≤ w₀.length + z.length := by
    cases h : zRest w₀ z i with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp
      | cons b r =>
        simp only [List.tail_cons, List.headD_cons]
        exact hmem_le b (by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self)
  simp only [zBlkWord, List.length_append, length_delimit]
  dsimp only [u] at hbw hpad
  omega

/-- Single-index violation predicate used by `InnerCompl`. -/
private def icCore (w₀ : List Bool) (acceptOut : List ℕ) (D_Z F_Z C_Z k_clk : ℕ)
    (rBlk : List Bool × List Bool → List Bool) (z : List Bool) (i : ℕ)
    (u' v' : List Bool) : Bool :=
  let R := zRest w₀ z i
  if R.isEmpty then false
  else if R.tail.isEmpty then
    !decide (dropDelimited (R.headD []) = encList encUnary acceptOut)
  else
    let blk := zBlkWord w₀ z i
    let clk := repeatPow2 k_clk (true :: (z ++ (u' ++ v')))
    !decide (blk.length ^ D_Z ≤ C_Z * (z.length + 1) ^ F_Z) ||
      decide (rBlk (clk, delimit blk ++ (delimit u' ++ v')) = [true])

/-- Linear-time composition of a linear-time binary function with two linear-time projections. -/
theorem linPair {α β₁ β₂ γ : Type} {eX : α ↪ List Bool} {e₁ : β₁ ↪ List Bool}
    {e₂ : β₂ ↪ List Bool} {eγ : γ ↪ List Bool} {f : β₁ × β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : ComputableInO f (encProd e₁ e₂) eγ
      (fun p => (encProd e₁ e₂ p).length) (fun p => (encProd e₁ e₂ p).length))
    (h₁ : ComputableInO g₁ eX e₁ (fun x => (eX x).length) (fun x => (eX x).length))
    (h₂ : ComputableInO g₂ eX e₂ (fun x => (eX x).length) (fun x => (eX x).length)) :
    ComputableInO (fun x => f (g₁ x, g₂ x)) eX eγ
      (fun x => (eX x).length) (fun x => (eX x).length) :=
  hf.comp_linear ((h₁.prod h₂).mono (T' := fun x => (eX x).length)
    (S' := fun x => (eX x).length) 2 (fun _ => by omega) (fun _ => by omega))

/-- Linear-time concatenation of two linear-time bitstring maps. -/
theorem linAppend {α : Type} {eX : α ↪ List Bool} {g₁ g₂ : α → List Bool}
    (h₁ : ComputableInO g₁ eX encBits (fun x => (eX x).length) (fun x => (eX x).length))
    (h₂ : ComputableInO g₂ eX encBits (fun x => (eX x).length) (fun x => (eX x).length)) :
    ComputableInO (fun x => g₁ x ++ g₂ x) eX encBits
      (fun x => (eX x).length) (fun x => (eX x).length) :=
  (h₁.bitsAppend' h₂).mono (T' := fun x => (eX x).length)
    (S' := fun x => (eX x).length) 2 (fun _ => by omega) (fun _ => by omega)

/-- Linear-time verifier for `InnerCompl` (truncating certificates to `L_fixed z`). -/
private lemma icVerifier_inO (w₀ : List Bool) (acceptOut : List ℕ) (D_Z F_Z C_Z k_clk K_m K_a : ℕ)
    (hDZ : 0 < D_Z) (rBlk : List Bool × List Bool → List Bool)
    (hrBlk : ComputableInO rBlk (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length)) :
    ComputableInO
      (fun x : List Bool × (List Bool × List Bool) =>
        let Lf := K_m * (x.1.length + 1) + K_a
        icCore w₀ acceptOut D_Z F_Z C_Z k_clk rBlk x.1 (leadTrues x.2.1)
          ((x.2.1.drop (x.1.length + 1)).take Lf)
          ((x.2.2.drop (x.1.length + 1)).take Lf))
      (encProd encBits (encProd encBits encBits)) encBool
      (fun x => (encProd encBits (encProd encBits encBits) x).length)
      (fun x => (encProd encBits (encProd encBits encBits) x).length) := by
  let eX := encProd encBits (encProd encBits encBits)
  have hz := ComputableInO.fst encBits (encProd encBits encBits)
  have hU := (ComputableInO.fst encBits encBits).comp_linear (ComputableInO.snd encBits _)
  have hV := (ComputableInO.snd encBits encBits).comp_linear (ComputableInO.snd encBits _)
  have hi := leadTrues_inO.comp_linear hU
  have hz1 := (ComputableInO.unarySucc'.comp_linear ComputableInO.lengthUnary).comp_linear hz
  have hLf := (unaryAffineLen_inO K_m K_a).comp_linear hz
  have hu' := linPair ComputableInDegree.bitsTake.inO_one
    (linPair ComputableInDegree.bitsDrop.inO_one hU hz1) hLf
  have hv' := linPair ComputableInDegree.bitsTake.inO_one
    (linPair ComputableInDegree.bitsDrop.inO_one hV hz1) hLf
  have hchain := linPair (ComputableInO.cons' (enc := encBits))
    (ComputableInO.const (encIn := eX) (encMid := encBits) w₀)
    (computableInDegree_frames.inO_one.comp_linear
      hz.dropDelimited'.dropDelimited'.dropDelimited'.undelimit')
  have hR : ComputableInO (fun x => zRest w₀ x.1 (leadTrues x.2.1)) eX (encList encBits)
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    linPair (ComputableInDegree.dropUnary encBits).inO_one hchain hi
  have hR_tail := (ComputableInO.tail' (enc := encBits)).comp_linear hR
  have hR_empty := (ComputableInDegree.listIsEmpty encBits).inO_one.comp_linear hR
  have hRt_empty := (ComputableInDegree.listIsEmpty encBits).inO_one.comp_linear hR_tail
  have hw := (ComputableInO.headD' (enc := encBits) []).comp_linear hR
  have hw' := (ComputableInO.headD' (enc := encBits) []).comp_linear hR_tail
  have hlast_chk := (linPair bitsEq_inO hw.dropDelimited'
    (ComputableInO.const (encIn := eX) (encMid := encBits) (encList encUnary acceptOut))).not'
  have hblk : ComputableInO (fun x => zBlkWord w₀ x.1 (leadTrues x.2.1)) eX encBits
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    linAppend hz.undelimit'.delimit'
      (linAppend hw.delimit' (linAppend hw'.delimit'
        (linAppend hz.dropDelimited'.undelimit'.delimit'
          hz.dropDelimited'.dropDelimited'.undelimit')))
  have hguard_bad : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
      !decide ((zBlkWord w₀ x.1 (leadTrues x.2.1)).length ^ D_Z ≤
        C_Z * (x.1.length + 1) ^ F_Z)) eX encBool
      (fun x => (eX x).length) (fun x => (eX x).length) := by
    have h := (powMulLeGuard_inO D_Z F_Z C_Z hDZ).comp
      ((ComputableInO.lengthNat.comp_linear hblk).prod (ComputableInO.lengthNat.comp_linear hz))
    refine h.not'.mono (40 + 8 * w₀.length) (fun x => ?_) (fun x => ?_) <;>
      · have h1 : (encNat (zBlkWord w₀ x.1 (leadTrues x.2.1)).length).length ≤
            10 * x.1.length + 4 * w₀.length + 10 :=
          (length_encNat_eq_size _ ▸ Nat.size_le_self _).trans (length_zBlkWord_le w₀ x.1 _)
        have h2 : (encNat x.1.length).length ≤ x.1.length :=
          length_encNat_eq_size _ ▸ Nat.size_le_self _
        have h3 : x.1.length ≤ (eX x).length := by
          simp only [eX, length_encProd, encBits_apply]
          omega
        have hp := length_encProd (enc₁ := encNat) (enc₂ := encNat)
          ((zBlkWord w₀ x.1 (leadTrues x.2.1)).length, x.1.length)
        dsimp only [Function.comp_apply] at hp ⊢
        nlinarith
  have hclk := (repeatPow2_inO k_clk).comp_linear
    (linAppend (ComputableInO.const (encIn := eX) (encMid := encBits) [true])
      (linAppend hz (linAppend hu' hv')))
  have hin := linAppend hblk.delimit' (linAppend hu'.delimit' hv')
  have hrep := linPair bitsEq_inO (linPair hrBlk hclk hin)
    (ComputableInO.const (encIn := eX) (encMid := encBits) [true])
  have hstep_bad := (hguard_bad.or' hrep).mono (T' := fun x => (eX x).length)
    (S' := fun x => (eX x).length) 2 (fun _ => by omega) (fun _ => by omega)
  have hbranch2 := (hRt_empty.ite hlast_chk hstep_bad).mono
    (T' := fun x => (eX x).length) (S' := fun x => (eX x).length) 4
    (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)
  have hall := (hR_empty.ite (ComputableInO.const (encIn := eX) (encMid := encBool) false)
    hbranch2).mono (T' := fun x => (eX x).length) (S' := fun x => (eX x).length) 4
    (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)
  exact hall.of_enc_eq fun _ => rfl

/-- Linear-time outer verifier merging `∃ u` with an inner `Σ₂TIME` verifier `V_in`. -/
private lemma outVerifier_inO {α π : Type} {enc : α ↪ List Bool} {eP : π ↪ List Bool}
    {P : α → π} {I_num I_den C_I : ℕ} {V_in : List Bool × (List Bool × List Bool) → Bool}
    (hP : ComputableInO P enc eP (fun a => (enc a).length) (fun a => (enc a).length))
    (hIden : 0 < I_den)
    (hV_in : ComputableInO V_in (encProd encBits (encProd encBits encBits)) encBool
      (fun x => (encProd encBits (encProd encBits encBits) x).length)
      (fun x => (encProd encBits (encProd encBits encBits) x).length)) :
    ComputableInO
      (fun x : α × (List Bool × List Bool) =>
        let u := undelimit x.2.1
        let w₁ := dropDelimited x.2.1
        decide (u.length ^ I_den ≤ C_I * ((enc x.1).length + 1) ^ I_num) &&
          (x.2.1.drop (w₁.length + w₁.length)).isEmpty &&
          (w₁.drop x.2.2.length).isEmpty &&
          V_in (delimit (eP (P x.1)) ++ u, (w₁, x.2.2.take w₁.length)))
      (encProd enc (encProd encBits encBits)) encBool
      (fun x => (encProd enc (encProd encBits encBits) x).length)
      (fun x => (encProd enc (encProd encBits encBits) x).length) := by
  let eOut := encProd enc (encProd encBits encBits)
  have ha := ComputableInO.fst enc (encProd encBits encBits)
  have hU := (ComputableInO.fst encBits encBits).comp_linear (ComputableInO.snd enc _)
  have hV := (ComputableInO.snd encBits encBits).comp_linear (ComputableInO.snd enc _)
  have hu := hU.undelimit'
  have hw₁ := hU.dropDelimited'
  have hP_bits : ComputableInO (fun x : α × (List Bool × List Bool) => eP (P x.1)) eOut encBits
      (fun x => (eOut x).length) (fun x => (eOut x).length) :=
    (hP.of_enc_eq fun _ => rfl).comp_linear ha
  have ha_len : ComputableInO (fun x : α × (List Bool × List Bool) => (enc x.1).length)
      eOut encNat (fun x => (eOut x).length) (fun x => (eOut x).length) :=
    ComputableInO.lengthNat.comp_linear
      ((ComputableInO.of_eq (encIn := enc) (encMid := encBits) fun _ => rfl).comp_linear ha)
  have hu_len := ComputableInO.lengthNat.comp_linear hu
  have hg1 : ComputableInO (fun x : α × (List Bool × List Bool) =>
      decide ((undelimit x.2.1).length ^ I_den ≤ C_I * ((enc x.1).length + 1) ^ I_num))
      eOut encBool (fun x => (eOut x).length) (fun x => (eOut x).length) := by
    have h := (powMulLeGuard_inO I_den I_num C_I hIden).comp (hu_len.prod ha_len)
    refine h.mono 16 (fun x => ?_) (fun x => ?_) <;>
      · have h1 : (encNat (undelimit x.2.1).length).length ≤ (eOut x).length := by
          rw [length_encNat_eq_size]
          have hsz := Nat.size_le.mpr (Nat.lt_two_pow_self (n := (undelimit x.2.1).length))
          have hle := length_undelimit_add_dropDelimited_le x.2.1
          simp only [eOut, length_encProd, encBits_apply]; omega
        have h2 : (encNat (enc x.1).length).length ≤ (eOut x).length := by
          rw [length_encNat_eq_size]
          have hsz := Nat.size_le.mpr (Nat.lt_two_pow_self (n := (enc x.1).length))
          simp only [eOut, length_encProd, encBits_apply]; omega
        have h3 : (enc x.1).length ≤ (eOut x).length := by
          simp only [eOut, length_encProd, encBits_apply]; omega
        have hp := length_encProd (enc₁ := encNat) (enc₂ := encNat)
          ((undelimit x.2.1).length, (enc x.1).length)
        dsimp only [Function.comp_apply, eOut] at hp h1 h2 h3 ⊢
        omega
  have hw₁_u := ComputableInO.lengthUnary.comp_linear hw₁
  have hV_u := ComputableInO.lengthUnary.comp_linear hV
  have h2w₁ : ComputableInO (fun x : α × (List Bool × List Bool) =>
      (dropDelimited x.2.1).length + (dropDelimited x.2.1).length) eOut encUnary
      (fun x => (eOut x).length) (fun x => (eOut x).length) :=
    (hw₁_u.append hw₁_u (encOut := encUnary)
      (g := fun x => (dropDelimited x.2.1).length + (dropDelimited x.2.1).length) fun x => by
        dsimp only [Function.comp_apply]
        simp only [encUnary_apply, ← List.replicate_add]).mono 4
      (fun _ => by dsimp only [eOut]; omega) (fun _ => by dsimp only [eOut]; omega)
  have hg2 : ComputableInO (fun x : α × (List Bool × List Bool) =>
      (x.2.1.drop ((dropDelimited x.2.1).length + (dropDelimited x.2.1).length)).isEmpty)
      eOut encBool
      (fun x => (eOut x).length) (fun x => (eOut x).length) :=
    (linPair bitsEq_inO (linPair ComputableInDegree.bitsDrop.inO_one hU h2w₁)
      (ComputableInO.const (encIn := eOut) (encMid := encBits) [])).of_enc_eq fun x =>
      congrArg encBool (by
        dsimp only [Function.comp_apply]
        rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq])
  have hg3 : ComputableInO (fun x : α × (List Bool × List Bool) =>
      ((dropDelimited x.2.1).drop x.2.2.length).isEmpty) eOut encBool
      (fun x => (eOut x).length) (fun x => (eOut x).length) :=
    (linPair bitsEq_inO (linPair ComputableInDegree.bitsDrop.inO_one hw₁ hV_u)
      (ComputableInO.const (encIn := eOut) (encMid := encBits) [])).of_enc_eq fun x =>
      congrArg encBool (by
        dsimp only [Function.comp_apply]
        rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq])
  have hz_in := linAppend hP_bits.delimit' hu
  have hw₂ := linPair ComputableInDegree.bitsTake.inO_one hV hw₁_u
  have hvin : ComputableInO (fun x : α × (List Bool × List Bool) =>
      V_in (delimit (eP (P x.1)) ++ undelimit x.2.1,
        (dropDelimited x.2.1, x.2.2.take (dropDelimited x.2.1).length))) eOut encBool
      (fun x => (eOut x).length) (fun x => (eOut x).length) :=
    linPair hV_in hz_in
      ((hw₁.prod hw₂).mono (T' := fun x => (eOut x).length)
        (S' := fun x => (eOut x).length) 2
        (fun _ => by dsimp only [eOut]; omega) (fun _ => by dsimp only [eOut]; omega))
  exact (((hg1.and' hg2).and' hg3).and' hvin).mono 8
    (fun _ => by dsimp only [eOut]; omega) (fun _ => by dsimp only [eOut]; omega)

/-! ### Sublinear-space windowed speedup (`TISP(t, s) ⊆ Σ₂TIME(n + s + √(t (s + log n)) log t)`)

Instead of carrying the full input tape in every guessed windowed state (which forces `W = n + s`),
each chain state stores a compact `SCfg × List ℕ` whose `inputPos` is in binary (`O(log n)` bits)
and whose work tapes are trimmed to radius `r = O(s + log n)`. Before simulating a block of `b`
steps with `Windowed.block`, the verifier slices the radius-`b` input window around `inputPos` in
`O(n + b)` time (using linear-time binary-to-unary conversion `ComputableInO.natToUnary` guarded
by `inputPos ≤ n + 1`), reads the head displacement from the resulting input window's left length
via `Windowed.Tr.left`, and trims only the work tapes. -/

section SublinearWindowedSpeedup

private def toInSyms (w : List Bool) : List (Option ℕ) :=
  w.map fun b => some (eBit b + 1)

private def toInSymsTd1 : Transducer Bool Unit where
  q₀ := ()
  step _ b := ((), if b then [true, false] else [false])
  final _ := []
  length_step_le _ b := by cases b <;> simp
  length_final_le _ := by simp

private def toInSymsTd2 : Transducer Bool Unit where
  q₀ := ()
  step _ b := ((), if b then [true, true] else [true, false])
  final _ := []
  length_step_le _ b := by cases b <;> simp
  length_final_le _ := by simp

private def toInSymsTd3 : Transducer Bool Unit where
  q₀ := ()
  step _ b := ((), if b then [true] else [true, false])
  final _ := []
  length_step_le _ b := by cases b <;> simp
  length_final_le _ := by simp

private lemma unit_td_append (τ : Transducer Bool Unit) (hfin : τ.final () = [])
    (u v : List Bool) : τ.run () (u ++ v) = τ.run () u ++ τ.run () v := by
  induction u with
  | nil => simp [Transducer.run, hfin]
  | cons a u ih =>
    simp only [List.cons_append, Transducer.run_cons, List.append_assoc]
    exact congrArg _ ih

private lemma toInSyms_enc (w : List Bool) :
    encList eSym (toInSyms w) =
      toInSymsTd3.run () (toInSymsTd3.run () (toInSymsTd3.run ()
        (toInSymsTd2.run () (toInSymsTd1.run () w)))) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Transducer.run_cons, unit_td_append toInSymsTd2 rfl, unit_td_append toInSymsTd3 rfl,
      unit_td_append toInSymsTd3 rfl, unit_td_append toInSymsTd3 rfl, ← ih]
    cases b <;> rfl

private theorem toInSyms_inO :
    ComputableInO toInSyms encBits (encList eSym) (fun w => (encBits w).length)
      (fun w => (encBits w).length) := by
  have h1 : ComputableInO (toInSymsTd1.run ()) encBits encBits
      (fun w => (encBits w).length) (fun w => (encBits w).length) :=
    (ComputableInDegree.of_transducer toInSymsTd1 fun _ => rfl).inO_one
  have h2 : ComputableInO (toInSymsTd2.run ()) encBits encBits
      (fun w => (encBits w).length) (fun w => (encBits w).length) :=
    (ComputableInDegree.of_transducer toInSymsTd2 fun _ => rfl).inO_one
  have h3 : ComputableInO (toInSymsTd3.run ()) encBits encBits
      (fun w => (encBits w).length) (fun w => (encBits w).length) :=
    (ComputableInDegree.of_transducer toInSymsTd3 fun _ => rfl).inO_one
  have hc := h3.comp_linear (h3.comp_linear (h3.comp_linear (h2.comp_linear h1)))
  exact hc.of_enc_eq (g := toInSyms) fun w => toInSyms_enc w

private def nonesTd : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma nonesTd_run (k : ℕ) :
    nonesTd.run () (encUnary k) = encList eSym (List.replicate k (none : Option ℕ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [encUnary_apply, List.replicate_succ, Transducer.run_cons, nonesTd,
      encList_cons, encSilentOption_none, delimit_nil, List.cons_append, List.nil_append]
    exact congrArg (false :: ·) ih

private theorem nones_inO :
    ComputableInO (fun k : ℕ => List.replicate k (none : Option ℕ)) encUnary (encList eSym)
      (fun k => (encUnary k).length) (fun k => (encUnary k).length) :=
  (ComputableInDegree.of_transducer nonesTd fun k => (nonesTd_run k).symm).inO_one

private def listLenTd : Transducer Bool Bool where
  q₀ := false
  step q b :=
    if q then (false, [])
    else if b then (true, [])
    else (false, [true])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma listLenTd_delimit (w rest : List Bool) :
    listLenTd.run false (delimit w ++ rest) = true :: listLenTd.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [delimit_cons, List.cons_append, List.cons_append, Transducer.run_cons, Transducer.run_cons]
    exact ih

private lemma listLenTd_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    listLenTd.run false (encList enc l) = encUnary l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [encList_cons, listLenTd_delimit, ih]
    simp [encUnary_apply, List.replicate_succ]

private theorem listLen_inO {α : Type} (enc : α ↪ List Bool) :
    ComputableInO (fun l : List α => l.length) (encList enc) encUnary
      (fun l => (encList enc l).length) (fun l => (encList enc l).length) :=
  (ComputableInDegree.of_transducer listLenTd fun l => (listLenTd_encList enc l).symm).inO_one

private def mkInputWin (y : List Bool) (p b : ℕ) : Tape :=
  if p = 0 then
    ⟨0, List.replicate b none, some 0 :: toInSyms (y.take b)⟩
  else
    ⟨0,
      (toInSyms ((y.take (p - 1)).reverse.take b) ++ [some 0]).take b ++
        List.replicate (b - p) none,
      toInSyms ((y.drop (p - 1)).take (b + 1))⟩

private lemma mkInputWin_head (y : List Bool) (p b : ℕ) : (mkInputWin y p b).head = 0 := by
  unfold mkInputWin; split_ifs <;> rfl

private lemma mkInputWin_left_length {y : List Bool} {p b : ℕ} (hp : p ≤ y.length + 1) :
    (mkInputWin y p b).left.length = b := by
  unfold mkInputWin
  split_ifs with hp0
  · simp
  · simp only [List.length_append, List.length_take, List.length_singleton, List.length_reverse,
      toInSyms, List.length_map, List.length_replicate]
    omega

private lemma mkInputWin_right_length_le (y : List Bool) (p b : ℕ) :
    (mkInputWin y p b).right.length ≤ b + 1 := by
  unfold mkInputWin
  split_ifs with hp0
  · simp only [List.length_cons, toInSyms, List.length_map, List.length_take]; omega
  · simp only [toInSyms, List.length_map, List.length_take, List.length_drop]; omega

private lemma mkInputWin_cells_le {y : List Bool} {p b : ℕ} (hp : p ≤ y.length + 1) :
    Windowed.cells (mkInputWin y p b) ≤ 2 * b + 1 := by
  have hl := mkInputWin_left_length (b := b) hp
  have hr := mkInputWin_right_length_le y p b
  simp only [Windowed.cells]
  omega

private lemma mkInputWin_val_le (y : List Bool) (p b : ℕ) :
    ∀ o ∈ (mkInputWin y p b).left ++ (mkInputWin y p b).right, o.getD 0 ≤ 2 := by
  have hmem_toIn : ∀ (w : List Bool) (o : Option ℕ), o ∈ toInSyms w → o.getD 0 ≤ 2 := by
    intro w o ho
    obtain ⟨bit, -, rfl⟩ := List.mem_map.mp ho
    cases bit <;> decide
  unfold mkInputWin
  split_ifs with hp0
  · intro o ho
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at ho
    rcases ho with ⟨-, rfl⟩ | rfl | ho
    · simp
    · simp
    · exact hmem_toIn _ _ ho
  · intro o ho
    simp only [List.mem_append, List.mem_replicate] at ho
    rcases ho with (ho | ⟨-, rfl⟩) | ho
    · have ho' := List.mem_of_mem_take ho
      simp only [List.mem_append, List.mem_singleton] at ho'
      rcases ho' with ho' | rfl
      · exact hmem_toIn _ _ ho'
      · simp
    · simp
    · exact hmem_toIn _ _ ho

private lemma mkInputWin_agr {y : List Bool} {p b : ℕ} (hp : p ≤ y.length + 1) :
    Windowed.Agr b (mkInputWin y p b) (Windowed.inCell (y.map eBit), (p : ℤ)) := by
  intro z hlo hhi
  dsimp only at hlo hhi ⊢
  unfold mkInputWin
  split_ifs with hp0
  · subst hp0
    simp only [Nat.cast_zero, sub_zero]
    rcases lt_or_ge z 0 with hz | hz
    · rw [Windowed.cellAt_of_neg _ hz, Windowed.inCell, ite_eq_right (by omega),
        ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    · rw [Windowed.cellAt_of_nonneg _ hz]
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [Windowed.inCell]
      · have hzpos : 0 < z := by omega
        obtain ⟨k, hk⟩ : ∃ k : ℕ, z.toNat = k + 1 := ⟨z.toNat - 1, by omega⟩
        rw [hk, List.getD_cons_succ, Windowed.inCell, ite_eq_right hz0, ite_eq_left hzpos]
        have hkm : (z - 1).toNat = k := by omega
        have hkb : k < b := by omega
        rw [hkm, List.getD_eq_getElem?_getD, toInSyms, List.getElem?_map,
          List.getElem?_take_of_lt hkb, List.getElem?_map]
        cases hy : y[k]? <;> simp
  · rcases lt_or_ge (z - (p : ℤ)) 0 with hneg | hnn
    · rw [Windowed.cellAt_of_neg _ hneg]
      set j : ℕ := (-(z - (p : ℤ)) - 1).toNat with hj_def
      have hj_lt : j < b := by omega
      have hzp : z = (p : ℤ) - 1 - (j : ℤ) := by omega
      let L0 : List (Option ℕ) := toInSyms ((y.take (p - 1)).reverse.take b) ++ [some 0]
      have htake_len : (y.take (p - 1)).length = p - 1 := by simp; omega
      have hL0_len : L0.length = min (p - 1) b + 1 := by
        simp only [L0, List.length_append, toInSyms, List.length_map, List.length_take,
          List.length_reverse, List.length_singleton]
        omega
      have hL0t_len : (L0.take b).length = min p b := by
        rw [List.length_take, hL0_len]; omega
      rw [List.getD_eq_getElem?_getD]
      by_cases hjp : j < p
      · have hj_lt_L : j < (L0.take b).length := by rw [hL0t_len]; omega
        rw [List.getElem?_append_left hj_lt_L, List.getElem?_take_of_lt hj_lt]
        by_cases hjp1 : j < p - 1
        · have hj_in : j < (toInSyms ((y.take (p - 1)).reverse.take b)).length := by
            simp only [toInSyms, List.length_map, List.length_take, List.length_reverse]
            omega
          rw [List.getElem?_append_left hj_in, toInSyms, List.getElem?_map,
            List.getElem?_take_of_lt hj_lt, List.getElem?_reverse (by rw [htake_len]; omega),
            htake_len, List.getElem?_take_of_lt (by omega)]
          have hyidx : p - 1 - 1 - j < y.length := by omega
          rw [List.getElem?_eq_getElem hyidx]
          have hzpos : 0 < z := by omega
          rw [Windowed.inCell, ite_eq_right (by omega), ite_eq_left hzpos, List.getElem?_map]
          have heq_idx : (z - 1).toNat = p - 1 - 1 - j := by omega
          rw [heq_idx, List.getElem?_eq_getElem hyidx]
          simp
        · have hjeq : j = p - 1 := by omega
          have hlen1 : (toInSyms ((y.take (p - 1)).reverse.take b)).length = p - 1 := by
            simp only [toInSyms, List.length_map, List.length_take, List.length_reverse]
            omega
          rw [List.getElem?_append_right (by omega), hlen1, hjeq, Nat.sub_self]
          have hz0 : z = 0 := by omega
          simp [hz0, Windowed.inCell]
      · rw [List.getElem?_append_right (by rw [hL0t_len]; omega)]
        have hlt_rep : j - (L0.take b).length < b - p := by rw [hL0t_len]; omega
        rw [List.getElem?_replicate, ite_eq_left hlt_rep]
        rw [Windowed.inCell, ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl
    · rw [Windowed.cellAt_of_nonneg _ hnn]
      set j : ℕ := (z - (p : ℤ)).toNat with hj_def
      have hj_le : j < b + 1 := by omega
      have hzpos : 0 < z := by omega
      dsimp only
      rw [Windowed.inCell, ite_eq_right (by omega), ite_eq_left hzpos,
        List.getD_eq_getElem?_getD, toInSyms, List.getElem?_map,
        List.getElem?_take_of_lt hj_le, List.getElem?_drop, List.getElem?_map]
      have hidx : (z - 1).toNat = p - 1 + j := by omega
      rw [hidx]
      cases y[p - 1 + j]? <;> simp

private theorem mkInputWin_inO :
    ComputableInO (fun q : List Bool × (ℕ × ℕ) => mkInputWin q.1 q.2.1 q.2.2)
      (encProd encBits (encProd encUnary encUnary)) eTape
      (fun q => (encProd encBits (encProd encUnary encUnary) q).length)
      (fun q => (encProd encBits (encProd encUnary encUnary) q).length) := by
  let eIn := encProd encBits (encProd encUnary encUnary)
  have hy : ComputableInO (fun q : List Bool × (ℕ × ℕ) => q.1) eIn encBits
      (fun q => (eIn q).length) (fun q => (eIn q).length) :=
    ComputableInO.fst encBits (encProd encUnary encUnary)
  have hp : ComputableInO (fun q : List Bool × (ℕ × ℕ) => q.2.1) eIn encUnary
      (fun q => (eIn q).length) (fun q => (eIn q).length) :=
    (ComputableInO.snd encBits (encProd encUnary encUnary)).fst'
  have hb : ComputableInO (fun q : List Bool × (ℕ × ℕ) => q.2.2) eIn encUnary
      (fun q => (eIn q).length) (fun q => (eIn q).length) :=
    (ComputableInO.snd encBits (encProd encUnary encUnary)).snd'
  have hp0 : ComputableInO (fun q : List Bool × (ℕ × ℕ) => decide (q.2.1 = 0)) eIn encBool
      (fun q => (eIn q).length) (fun q => (eIn q).length) :=
    (linPair bitsEq_inO
      (hp.of_enc_eq (encC := encBits) (g := fun q => encUnary q.2.1) fun _ => rfl)
      (ComputableInO.const (encIn := eIn) (encMid := encBits) [])).of_enc_eq fun q =>
      congrArg encBool (by simp only [encUnary_apply, List.replicate_eq_nil_iff])
  have hzero : ComputableInO (fun _ : List Bool × (ℕ × ℕ) => (0 : ℤ)) eIn encIntUnary
      (fun q => (eIn q).length) (fun q => (eIn q).length) := ComputableInO.const 0
  have hsome0 : ComputableInO (fun _ : List Bool × (ℕ × ℕ) => (some 0 : Option ℕ)) eIn eSym
      (fun q => (eIn q).length) (fun q => (eIn q).length) := ComputableInO.const (some 0)
  -- Branch `p = 0`
  have hL0 : ComputableInO (fun q : List Bool × (ℕ × ℕ) => List.replicate q.2.2 (none : Option ℕ))
      eIn (encList eSym) (fun q => (eIn q).length) (fun q => (eIn q).length) :=
    nones_inO.comp_linear hb
  have hR0 : ComputableInO (fun q : List Bool × (ℕ × ℕ) => some 0 :: toInSyms (q.1.take q.2.2))
      eIn (encList eSym) (fun q => (eIn q).length) (fun q => (eIn q).length) :=
    linPair ComputableInO.cons' hsome0
      (toInSyms_inO.comp_linear (linPair ComputableInDegree.bitsTake.inO_one hy hb))
  have hT0 : ComputableInO (fun q : List Bool × (ℕ × ℕ) =>
      (⟨0, List.replicate q.2.2 none, some 0 :: toInSyms (q.1.take q.2.2)⟩ : Tape))
      eIn eTape (fun q => (eIn q).length) (fun q => (eIn q).length) :=
    ((hzero.prod (hL0.prod hR0)).mono 4 (fun _ => by omega) (fun _ => by omega)).of_enc_eq
      fun q => by simp [eTape_apply]
  -- Branch `p ≠ 0`
  have hp1 := ComputableInO.unaryPred'.comp_linear hp
  have hb1 := ComputableInO.unarySucc'.comp_linear hb
  have hpref := linPair ComputableInDegree.bitsTake.inO_one
    (ComputableInDegree.bitsReverse.inO_one.comp_linear
      (linPair ComputableInDegree.bitsTake.inO_one hy hp1)) hb
  have hL1a := linPair (ComputableInDegree.takeUnary eSym).inO_one
    (linPair ComputableInO.snoc' (toInSyms_inO.comp_linear hpref) hsome0) hb
  have hbsubp : ComputableInO (fun q : List Bool × (ℕ × ℕ) => q.2.2 - q.2.1) eIn encUnary
      (fun q => (eIn q).length) (fun q => (eIn q).length) :=
    (linPair ComputableInDegree.bitsDrop.inO_one
      (hb.of_enc_eq (encC := encBits) (g := fun q => encUnary q.2.2) fun _ => rfl) hp).of_enc_eq
      fun q => by simp [encUnary_apply, encBits_apply]
  have hL1 : ComputableInO (fun q : List Bool × (ℕ × ℕ) =>
      (toInSyms ((q.1.take (q.2.1 - 1)).reverse.take q.2.2) ++ [some 0]).take q.2.2 ++
        List.replicate (q.2.2 - q.2.1) none)
      eIn (encList eSym) (fun q => (eIn q).length) (fun q => (eIn q).length) :=
    (ComputableInO.listAppend' hL1a (nones_inO.comp_linear hbsubp)).mono 2
      (fun _ => by omega) (fun _ => by omega)
  have hR1 : ComputableInO (fun q : List Bool × (ℕ × ℕ) =>
      toInSyms ((q.1.drop (q.2.1 - 1)).take (q.2.2 + 1)))
      eIn (encList eSym) (fun q => (eIn q).length) (fun q => (eIn q).length) :=
    toInSyms_inO.comp_linear
      (linPair ComputableInDegree.bitsTake.inO_one
        (linPair ComputableInDegree.bitsDrop.inO_one hy hp1) hb1)
  have hT1 : ComputableInO (fun q : List Bool × (ℕ × ℕ) =>
      (⟨0, (toInSyms ((q.1.take (q.2.1 - 1)).reverse.take q.2.2) ++ [some 0]).take q.2.2 ++
          List.replicate (q.2.2 - q.2.1) none,
        toInSyms ((q.1.drop (q.2.1 - 1)).take (q.2.2 + 1))⟩ : Tape))
      eIn eTape (fun q => (eIn q).length) (fun q => (eIn q).length) :=
    ((hzero.prod (hL1.prod hR1)).mono 4 (fun _ => by omega) (fun _ => by omega)).of_enc_eq
      fun q => by simp [eTape_apply]
  exact ((ComputableInO.iteDecide hp0 hT0 hT1).mono
    (T' := fun q => (eIn q).length) (S' := fun q => (eIn q).length) 4
    (fun q => by split_ifs <;> omega) (fun q => by split_ifs <;> omega)).of_enc_eq
    (g := fun q => mkInputWin q.1 q.2.1 q.2.2) fun q => by unfold mkInputWin; rfl

private def SubRep (sc c : SCfg) : Prop :=
  sc.state = c.state ∧
  sc.inputPos = c.inputPos ∧
  sc.workTapes.length = c.workTapes.length ∧
  ∀ (k : ℕ) W T, sc.workTapes[k]? = some W → c.workTapes[k]? = some T →
    ∀ z : ℤ, Windowed.cellAt W (z - T.head) = Windowed.cellAt T (z - T.head)

private def subStepInner (d : Desc) (y : List Bool) (sc : SCfg) (out : List ℕ) (b r : ℕ) :
    SCfg × List ℕ :=
  let w : Windowed.Win := (sc.state, mkInputWin y sc.inputPos b :: sc.workTapes)
  let res := Windowed.block d b w
  let p' := sc.inputPos + (res.1.2.headD Tape.blank).left.length - b
  let wt := Windowed.trimWin r (res.1.1, res.1.2.tail)
  (⟨wt.1, p', wt.2⟩, out ++ res.2)

private def subStep (d : Desc) (q : List Bool × ((SCfg × List ℕ) × List Bool)) :
    SCfg × List ℕ :=
  if q.2.1.1.inputPos ≤ q.1.length + 1 then
    subStepInner d q.1 q.2.1.1 q.2.1.2 (leadTrues q.2.2) (leadTrues q.2.2.reverse)
  else
    q.2.1

private lemma subRep_trimWin {r : ℕ} {st : Option ℕ} {pos : ℕ} {ws : List Tape} {c : SCfg}
    (h : SubRep ⟨st, pos, ws⟩ c) :
    SubRep ⟨(Windowed.trimWin r (st, ws)).1, pos, (Windowed.trimWin r (st, ws)).2⟩ c := by
  obtain ⟨hst, hpos, hlen, hcells⟩ := h
  refine ⟨?_, hpos, ?_, ?_⟩
  · dsimp only [Windowed.trimWin]
    split_ifs <;> exact hst
  · dsimp only [Windowed.trimWin]
    split_ifs <;> simp only [Windowed.extract, List.length_map, hlen]
  · intro k W T hW hT z
    dsimp only [Windowed.trimWin] at hW
    split_ifs at hW with hall
    · simp only [Windowed.extract, List.getElem?_map] at hW
      rcases hW0 : ws[k]? with _ | W0
      · simp [hW0] at hW
      · simp only [hW0, Option.map_some, Option.some.injEq] at hW
        subst hW
        have hbl : Windowed.blankBeyond r W0 = true :=
          List.all_eq_true.mp hall W0 (List.mem_of_getElem? hW0)
        rw [Windowed.cellAt_cut]
        split_ifs with hrange
        · exact hcells k W0 T hW0 hT z
        · rw [(Windowed.blankBeyond_iff.mp hbl (z - T.head) (by omega)).symm]
          exact hcells k W0 T hW0 hT z
    · exact hcells k W T hW hT z

private lemma subStepInner_spec (d : Desc) (y : List Bool) (b r : ℕ) {sc c : SCfg} {out : List ℕ}
    (hrep : SubRep sc c) (hp : c.inputPos ≤ y.length + 1) :
    SubRep (subStepInner d y sc out b r).1 (Windowed.run d (y.map eBit) b c).1 ∧
      (subStepInner d y sc out b r).2 = out ++ (Windowed.run d (y.map eBit) b c).2 := by
  obtain ⟨hst, hpos, hlen, hcells⟩ := hrep
  have hp_sc : sc.inputPos ≤ y.length + 1 := hpos ▸ hp
  let x := y.map eBit
  let winIn := mkInputWin y sc.inputPos b
  let w : Windowed.Win := (sc.state, winIn :: sc.workTapes)
  let w_ext := Windowed.extract b w
  have hagr : ∀ (k : ℕ) W F, w_ext.2[k]? = some W → (Windowed.view x c)[k]? = some F →
      Windowed.Agr b W F := by
    intro k W F hW hF
    simp only [w_ext, Windowed.extract, List.getElem?_map] at hW
    rcases k with _ | k
    · simp only [w, Windowed.view, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq] at hW hF
      subst hW
      subst hF
      exact Windowed.Agr.cut (by simpa only [winIn, x, hpos] using mkInputWin_agr (b := b) hp_sc)
    · simp only [w, Windowed.view, List.getElem?_cons_succ, List.getElem?_map] at hW hF
      rcases hW0 : sc.workTapes[k]? with _ | W0
      · simp [hW0] at hW
      · rcases hT0 : c.workTapes[k]? with _ | T0
        · simp [hT0] at hF
        · simp only [hW0, hT0, Option.map_some, Option.some.injEq] at hW hF
          subst hW
          subst hF
          exact Windowed.Agr.cut fun z _ _ => hcells k W0 T0 hW0 hT0 z
  have hlen_w : w_ext.2.length = (Windowed.view x c).length := by
    simp [w_ext, Windowed.extract, w, Windowed.view, hlen]
  obtain ⟨hout, hst', hlen_sim, htr⟩ := Windowed.sim_spec d x b c w_ext hst hlen_w hagr
  let simRes := Windowed.sim d b w_ext
  let c' := (Windowed.run d x b c).1
  have hsim_len_pos : 0 < simRes.1.2.length := by
    change 0 < (Windowed.sim d b w_ext).1.tapes.length
    rw [hlen_sim]
    simp [w_ext, Windowed.extract, w]
  obtain ⟨I0, Is, hsim_cons⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hsim_len_pos)
  have htr0 := htr 0 (Windowed.cut b winIn) (Windowed.inCell x, (c.inputPos : ℤ)) I0
    (Windowed.inCell x, (c'.inputPos : ℤ))
    (by simp [w_ext, Windowed.extract, w]) (by simp [Windowed.view])
    (by change simRes.1.2[0]? = some I0; rw [hsim_cons]; rfl) (by simp [Windowed.view, c'])
  have hcut_left : (Windowed.cut b winIn).left.length = b := by
    simp [Windowed.cut, winIn, mkInputWin_left_length hp_sc]
  have hI0_left : (I0.left.length : ℤ) + (c.inputPos : ℤ) = (b : ℤ) + (c'.inputPos : ℤ) := by
    have h := htr0.left (by rw [hcut_left])
    rwa [hcut_left] at h
  have hres_tapes : (Windowed.block d b w).1.2 =
      Windowed.paste b winIn I0 :: List.zipWith (Windowed.paste b) sc.workTapes Is := by
    change (Windowed.restore b w simRes.1).2 = _
    simp [Windowed.restore, w, hsim_cons]
  have hp'_eq : sc.inputPos + ((Windowed.block d b w).1.2.headD Tape.blank).left.length - b =
      c'.inputPos := by
    have hhead : ((Windowed.block d b w).1.2.headD Tape.blank).left.length = I0.left.length := by
      rw [hres_tapes, List.headD_cons]
      simp [Windowed.paste, winIn, mkInputWin_left_length hp_sc]
    rw [hhead, hpos]
    omega
  have hwork_len : (Windowed.block d b w).1.2.tail.length = c'.workTapes.length := by
    have hlen_c' : c'.workTapes.length = c.workTapes.length := by
      have hv := Windowed.length_view_run d x b c
      simp only [Windowed.view, List.length_cons, List.length_map] at hv
      dsimp only [c']
      omega
    have hIs_len : Is.length = sc.workTapes.length := by
      have : (I0 :: Is).length = w_ext.2.length := hsim_cons ▸ hlen_sim
      simp only [List.length_cons, w_ext, Windowed.extract, w, List.length_map] at this
      exact Nat.succ.inj this
    simp [hres_tapes, hlen_c', hIs_len, hlen]
  have hwork_cells : ∀ (k : ℕ) W T, (Windowed.block d b w).1.2.tail[k]? = some W →
      c'.workTapes[k]? = some T →
      ∀ z : ℤ, Windowed.cellAt W (z - T.head) = Windowed.cellAt T (z - T.head) := by
    intro k W T hW hT z
    rw [hres_tapes, List.tail_cons, List.getElem?_zipWith] at hW
    rcases hW0 : sc.workTapes[k]? with _ | W0 <;>
      rcases hIk : Is[k]? with _ | Ik <;>
      simp only [hW0, hIk, reduceCtorEq, Option.some.injEq] at hW
    subst hW
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hW0
    obtain ⟨T0, hT0⟩ : ∃ T0, c.workTapes[k]? = some T0 :=
      ⟨_, List.getElem?_eq_getElem (hlen ▸ hk)⟩
    have htrk := htr (k + 1) (Windowed.cut b W0) (Windowed.realView T0) Ik (Windowed.realView T)
      (by simp [w_ext, Windowed.extract, w, hW0]) (by simp [Windowed.view, hT0])
      (by change simRes.1.2[k + 1]? = some Ik; rw [hsim_cons]; exact hIk)
      (by simp [Windowed.view, c', hT])
    exact (Windowed.tr_paste htrk (lo := z) (hi := z)
      fun z' _ _ => hcells k W0 T0 hW0 hT0 z').1 z le_rfl le_rfl
  exact ⟨subRep_trimWin ⟨hst', hp'_eq, hwork_len, hwork_cells⟩, congrArg (out ++ ·) hout⟩

private lemma subStep_iterate (d : Desc) (y bw : List Bool)
    (hpos : ∀ J, (Windowed.run d (y.map eBit) J (init d)).1.inputPos ≤ y.length + 1) (m : ℕ) :
    SubRep ((fun s => subStep d (y, (s, bw)))^[m] (init d, [])).1
        (Windowed.run d (y.map eBit) (m * leadTrues bw) (init d)).1 ∧
      ((fun s => subStep d (y, (s, bw)))^[m] (init d, [])).2 =
        (Windowed.run d (y.map eBit) (m * leadTrues bw) (init d)).2 := by
  induction m with
  | zero =>
    rw [zero_mul]
    exact ⟨⟨rfl, rfl, rfl, fun _ _ _ h1 h2 _ => by
      dsimp only [Function.iterate_zero_apply, Windowed.run] at h1 h2
      rw [h1] at h2; cases h2; rfl⟩, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hsplit : (m + 1) * leadTrues bw = m * leadTrues bw + leadTrues bw := by ring
    rw [hsplit, Windowed.run_add]
    have hsc_pos : ((fun s => subStep d (y, (s, bw)))^[m] (init d, [])).1.inputPos ≤
        y.length + 1 := by
      rw [ih.1.2.1]; exact hpos (m * leadTrues bw)
    have hstep : subStep d (y, ((fun s => subStep d (y, (s, bw)))^[m] (init d, []), bw)) =
        subStepInner d y ((fun s => subStep d (y, (s, bw)))^[m] (init d, [])).1
          ((fun s => subStep d (y, (s, bw)))^[m] (init d, [])).2
          (leadTrues bw) (leadTrues bw.reverse) := by
      unfold subStep
      exact ite_eq_left hsc_pos
    rw [hstep]
    obtain ⟨h1, h2⟩ := subStepInner_spec d y (leadTrues bw) (leadTrues bw.reverse)
      ih.1 (hpos (m * leadTrues bw))
    exact ⟨h1, by rw [h2, ih.2]⟩

private lemma winv_mkInputWin_cons {d : Desc} {y : List Bool} (b : ℕ) {r : ℕ} {sc : SCfg}
    (hpos : sc.inputPos ≤ y.length + 1)
    (hw : Windowed.WInv (descLen d) (descLen d + 2) 0 (2 * r + 1) (sc.state, sc.workTapes))
    (hlen : sc.workTapes.length = d.tapes) :
    Windowed.WInv (descLen d) (descLen d + 2) 0 (2 * (r + b) + 1)
      (sc.state, mkInputWin y sc.inputPos b :: sc.workTapes) := by
  refine ⟨hw.state, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons, hlen]
    have := Universal.tapes_le d
    omega
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [mkInputWin_head]
    · exact hw.head t ht
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (mkInputWin_cells_le hpos).trans (by omega)
    · exact (hw.cells t ht).trans (by omega)
  · intro t ht o ho
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (mkInputWin_val_le y sc.inputPos b o ho).trans (by omega)
    · exact hw.val t ht o ho

private lemma winv_tail {D B K L : ℕ} {w : Windowed.Win} (hw : Windowed.WInv D B K L w) :
    Windowed.WInv D B K L (w.1, w.2.tail) :=
  ⟨hw.state, (by rw [List.length_tail]; exact Nat.sub_le _ _ : w.2.tail.length ≤ w.2.length).trans
    hw.tapes,
    fun t ht => hw.head t (List.mem_of_mem_tail ht),
    fun t ht => hw.cells t (List.mem_of_mem_tail ht),
    fun t ht o ho => hw.val t (List.mem_of_mem_tail ht) o ho⟩

private lemma subStep_honest_winv (d : Desc) (y : List Bool) (b r E : ℕ)
    (hcfg : ∀ J, (eCfg (Windowed.run d (y.map eBit) J (init d)).1).length ≤ E ∧
      (Windowed.run d (y.map eBit) J (init d)).1.inputPos ≤ y.length + 1)
    (hr : E ≤ r) (j : ℕ) :
    let bw := List.replicate b true ++ false :: List.replicate r true
    let sc := ((fun s => subStep d (y, (s, bw)))^[j] (init d, [])).1
    Windowed.WInv (descLen d) (descLen d + 2) 0 (2 * r + 1) (sc.state, sc.workTapes) ∧
      sc.workTapes.length = d.tapes := by
  intro bw
  have hbw_b : leadTrues bw = b := leadTrues_replicate_append b _
  have hbw_r : leadTrues bw.reverse = r := by
    have hrev : bw.reverse = List.replicate r true ++ false :: List.replicate b true := by simp [bw]
    rw [hrev, leadTrues_replicate_append]
  have hDB : descLen d ≤ descLen d + 2 := by omega
  induction j with
  | zero =>
    refine ⟨⟨by simpa [init] using Universal.q₀_le d,
      by simp only [Function.iterate_zero_apply, init, List.length_replicate]
         exact (Universal.tapes_le d).trans (Nat.le_succ _),
      fun t ht => by rcases List.mem_replicate.mp ht with ⟨-, rfl⟩; simp,
      fun t ht => by rcases List.mem_replicate.mp ht with ⟨-, rfl⟩; simp [Windowed.cells],
      fun t ht o ho => by rcases List.mem_replicate.mp ht with ⟨-, rfl⟩; simp at ho⟩,
      by simp [init]⟩
  | succ j ih =>
    obtain ⟨ih_inv, ih_len⟩ := ih
    let s_j := (fun s => subStep d (y, (s, bw)))^[j] (init d, [])
    have hrep_j := (subStep_iterate d y bw (fun J => (hcfg J).2) j).1
    have hrep_j1 := (subStep_iterate d y bw (fun J => (hcfg J).2) (j + 1)).1
    have hpos_j : s_j.1.inputPos ≤ y.length + 1 := by
      rw [hrep_j.2.1]
      exact (hcfg _).2
    let w : Windowed.Win := (s_j.1.state, mkInputWin y s_j.1.inputPos b :: s_j.1.workTapes)
    let res := Windowed.block d b w
    have htail_inv := winv_tail ((winv_mkInputWin_cons b hpos_j ih_inv ih_len).restore_sim hDB b b)
    have hstep_eq : (fun s => subStep d (y, (s, bw)))^[j + 1] (init d, []) =
        subStepInner d y s_j.1 s_j.2 b r := by
      rw [Function.iterate_succ_apply']
      change subStep d (y, (s_j, bw)) = _
      unfold subStep
      rw [ite_eq_left hpos_j, hbw_b, hbw_r]
    let c' := (Windowed.run d (y.map eBit) ((j + 1) * b) (init d)).1
    have hrep_j1' : SubRep (subStepInner d y s_j.1 s_j.2 b r).1 c' := by
      rw [← hstep_eq]
      simpa only [c', hbw_b] using hrep_j1
    have hblank : ∀ W ∈ res.1.2.tail, Windowed.blankBeyond r W = true := by
      intro W hW
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hW
      have hlen_tail : res.1.2.tail.length = c'.workTapes.length := by
        have hlen1 := hrep_j1'.2.2.1
        dsimp only [subStepInner, Windowed.trimWin] at hlen1
        split_ifs at hlen1 <;> simpa [Windowed.extract] using hlen1
      obtain ⟨T, hT⟩ : ∃ T, c'.workTapes[k]? = some T :=
        ⟨_, List.getElem?_eq_getElem (hlen_tail ▸ (List.getElem?_eq_some_iff.mp hk).1)⟩
      have hcell (i : ℤ) : Windowed.cellAt W i = Windowed.cellAt T i := by
        have htr_cell := hrep_j1'.2.2.2 k
        dsimp only [subStepInner, Windowed.trimWin] at htr_cell
        split_ifs at htr_cell with hall
        · have hbl_W := List.all_eq_true.mp hall W (List.mem_of_getElem? hk)
          have hWcut :
              (Windowed.extract r (res.1.1, res.1.2.tail)).2[k]? = some (Windowed.cut r W) := by
            simp only [Windowed.extract, List.getElem?_map, hk, Option.map_some]
          have h1 := htr_cell (Windowed.cut r W) T hWcut hT (i + T.head)
          rw [add_sub_cancel_right, Windowed.cellAt_cut] at h1
          split_ifs at h1 with hir
          · exact h1
          · rw [Windowed.blankBeyond_iff.mp hbl_W i (by omega), ← h1]
        · simpa only [add_sub_cancel_right] using htr_cell W T hk hT (i + T.head)
      refine Windowed.blankBeyond_iff.mpr fun i hi => ?_
      rw [hcell i]
      have hTlen : T.left.length + T.right.length ≤ r :=
        (Windowed.length_tape_le_eCfg (List.mem_of_getElem? hT)).trans
          ((hcfg ((j + 1) * b)).1.trans hr)
      rcases lt_or_ge i 0 with hneg | hnn
      · rw [Windowed.cellAt_of_neg _ hneg, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]
        rfl
      · rw [Windowed.cellAt_of_nonneg _ hnn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]
        rfl
    have hnext_inv : Windowed.WInv (descLen d) (descLen d + 2) 0 (2 * r + 1)
        (Windowed.trimWin r (res.1.1, res.1.2.tail)) := by
      rw [Windowed.trimWin_eq_extract hblank]
      exact (htail_inv.extract r).mono le_rfl (min_le_right _ _)
    have hnext_len : (Windowed.trimWin r (res.1.1, res.1.2.tail)).2.length = d.tapes := by
      have hv := Windowed.length_view_run d (y.map eBit) ((j + 1) * b) (init d)
      simp only [Windowed.view, List.length_cons, List.length_map] at hv
      have hinit : (init d).workTapes.length = d.tapes := List.length_replicate
      have h1 : (Windowed.trimWin r (res.1.1, res.1.2.tail)).2.length = c'.workTapes.length :=
        hrep_j1'.2.2.1
      dsimp only [c'] at h1
      omega
    change Windowed.WInv (descLen d) (descLen d + 2) 0 (2 * r + 1)
        (((fun s => subStep d (y, (s, bw)))^[j + 1] (init d, [])).1.state,
          ((fun s => subStep d (y, (s, bw)))^[j + 1] (init d, [])).1.workTapes) ∧
      ((fun s => subStep d (y, (s, bw)))^[j + 1] (init d, [])).1.workTapes.length = d.tapes
    rw [hstep_eq]
    exact ⟨hnext_inv, hnext_len⟩

private noncomputable def Tsub (d : Desc) (q : List Bool × ((SCfg × List ℕ) × List Bool)) : ℕ :=
  let w : Windowed.Win :=
    (q.2.1.1.state, mkInputWin q.1 q.2.1.1.inputPos (leadTrues q.2.2) :: q.2.1.1.workTapes)
  let res := Windowed.block d (leadTrues q.2.2) w
  (encProd encBits (encProd eCfgOut encBits) q).length +
    if q.2.1.1.inputPos ≤ q.1.length + 1 then
      q.2.1.1.inputPos + Windowed.Tblk (d, leadTrues q.2.2, w) +
        Windowed.Ttr (leadTrues q.2.2.reverse, (res.1.1, res.1.2.tail))
    else 0

private lemma tapeLeftLen_inO :
    ComputableInO (fun t : Tape => t.left.length) eTape encUnary
      (fun t => (eTape t).length) (fun t => (eTape t).length) :=
  (listLen_inO eSym).comp_linear
    ((ComputableInO.of_eq (encIn := eTape)
      (encMid := encProd encIntUnary (encProd (encList eSym) (encList eSym)))
      (f := fun t : Tape => (t.head, (t.left, t.right)))
      fun t => by simp [eTape_apply]).snd'.fst')

private lemma subStepBlock_inO (d : Desc) :
    let Q := List Bool × ((SCfg × List ℕ) × List Bool)
    let eQ : Q ↪ List Bool := encProd encBits (encProd eCfgOut encBits)
    let mkW (q : Q) : Windowed.Win :=
      (q.2.1.1.state, mkInputWin q.1 q.2.1.1.inputPos (leadTrues q.2.2) :: q.2.1.1.workTapes)
    let T1 (q : Q) : ℕ :=
      (eQ q).length + q.2.1.1.inputPos + Windowed.Tblk (d, leadTrues q.2.2, mkW q)
    ComputableInO (fun q : Q => Windowed.block d (leadTrues q.2.2) (mkW q))
      eQ Windowed.eSol T1 T1 := by
  intro Q eQ mkW T1
  have hy := ComputableInO.fst encBits (encProd eCfgOut encBits)
  have hbw := (ComputableInO.snd encBits (encProd eCfgOut encBits)).snd'
  have hscF : ComputableInO (fun q : Q => (q.2.1.1.state, (q.2.1.1.inputPos, q.2.1.1.workTapes)))
      eQ (encProd eSym (encProd encNat (encList eTape)))
      (fun q => (eQ q).length) (fun q => (eQ q).length) :=
    (ComputableInO.snd encBits (encProd eCfgOut encBits)).fst'.fst'.of_enc_eq fun q => by
      simp [eCfg_apply]
  have hb := leadTrues_inO.comp_linear hbw
  have hpos_u := ComputableInO.natToUnary.comp hscF.snd'.fst'
  have hwinIn : ComputableInO (fun q : Q => mkInputWin q.1 q.2.1.1.inputPos (leadTrues q.2.2))
      eQ eTape (fun q => (eQ q).length + q.2.1.1.inputPos)
      (fun q => (eQ q).length + q.2.1.1.inputPos) :=
    (mkInputWin_inO.comp_linear (hy.prod (hpos_u.prod hb))).mono 4
      (fun _ => by dsimp only [eQ]; omega) (fun _ => by dsimp only [eQ]; omega)
  have hw : ComputableInO mkW eQ Windowed.eWin
      (fun q => (eQ q).length + q.2.1.1.inputPos) (fun q => (eQ q).length + q.2.1.1.inputPos) :=
    (hscF.fst'.prod (ComputableInO.cons'.comp_linear (hwinIn.prod hscF.snd'.snd'))).mono 4
      (fun _ => by dsimp only [eQ]; omega) (fun _ => by dsimp only [eQ]; omega)
  have hprob : ComputableInO (fun q : Q => ((d, leadTrues q.2.2, mkW q) : Windowed.Prob))
      eQ Windowed.eProb
      (fun q => (eQ q).length + q.2.1.1.inputPos) (fun q => (eQ q).length + q.2.1.1.inputPos) :=
    ((ComputableInO.const d).prod (hb.prod hw)).mono 4
      (fun _ => by dsimp only [eQ]; omega) (fun _ => by dsimp only [eQ]; omega)
  exact (Windowed.block_inO.comp' hprob).mono 2
    (fun q => by dsimp only [T1, eQ]; omega) (fun q => by dsimp only [T1, eQ]; omega)

private theorem subStep_inO (d : Desc) :
    ComputableInO (fun q => (subStep d q, true))
      (encProd encBits (encProd eCfgOut encBits)) (encProd eCfgOut encBool)
      (Tsub d) (Tsub d) := by
  let Q := List Bool × ((SCfg × List ℕ) × List Bool)
  let eQ : Q ↪ List Bool := encProd encBits (encProd eCfgOut encBits)
  let mkW (q : Q) : Windowed.Win :=
    (q.2.1.1.state, mkInputWin q.1 q.2.1.1.inputPos (leadTrues q.2.2) :: q.2.1.1.workTapes)
  let T1 (q : Q) : ℕ :=
    (eQ q).length + q.2.1.1.inputPos + Windowed.Tblk (d, leadTrues q.2.2, mkW q)
  have hy := ComputableInO.fst encBits (encProd eCfgOut encBits)
  have hco := (ComputableInO.snd encBits (encProd eCfgOut encBits)).fst'
  have hbw := (ComputableInO.snd encBits (encProd eCfgOut encBits)).snd'
  have hpos_nat : ComputableInO (fun q : Q => q.2.1.1.inputPos) eQ encNat
      (fun q => (eQ q).length) (fun q => (eQ q).length) :=
    (hco.fst'.of_enc_eq (encC := encProd eSym (encProd encNat (encList eTape)))
      (g := fun q : Q => (q.2.1.1.state, (q.2.1.1.inputPos, q.2.1.1.workTapes)))
      fun q => by simp [eCfg_apply]).snd'.fst'
  have hylen1 : ComputableInO (fun q : Q => q.1.length + 1) eQ encNat
      (fun q => (eQ q).length) (fun q => (eQ q).length) :=
    (ComputableInO.lengthNat.comp_linear
      (linAppend (ComputableInO.const (encIn := eQ) (encMid := encBits) [true]) hy)).of_enc_eq
      fun q => congrArg encNat (by simp)
  have hcond := linPair ComputableInDegree.natLe.inO_one hpos_nat hylen1
  have hb := leadTrues_inO.comp_linear hbw
  have hr := leadTrues_inO.comp_linear (ComputableInDegree.bitsReverse.inO_one.comp_linear hbw)
  have hres := subStepBlock_inO d
  have hL_in := tapeLeftLen_inO.comp_linear
    ((ComputableInO.headD' Tape.blank).comp_linear hres.fst'.snd')
  have hpos_add : ComputableInO (fun q : Q =>
      q.2.1.1.inputPos +
        ((Windowed.block d (leadTrues q.2.2) (mkW q)).1.2.headD Tape.blank).left.length)
      eQ encUnary T1 T1 :=
    ((ComputableInO.natToUnary.comp hpos_nat).append hL_in (encOut := encUnary)
      fun q => by simp only [Function.comp_apply, encUnary_apply, List.replicate_add, mkW]).mono 4
      (fun q => by dsimp only [T1, eQ, mkW, Function.comp_apply]; omega)
      (fun q => by dsimp only [T1, eQ, mkW, Function.comp_apply]; omega)
  have hp'_u : ComputableInO (fun q : Q =>
      q.2.1.1.inputPos +
        ((Windowed.block d (leadTrues q.2.2) (mkW q)).1.2.headD Tape.blank).left.length -
        leadTrues q.2.2)
      eQ encUnary T1 T1 :=
    ((ComputableInDegree.bitsDrop.inO_one.comp_linear
      ((hpos_add.of_enc_eq (encC := encBits)
        (g := fun q => encUnary (q.2.1.1.inputPos +
          ((Windowed.block d (leadTrues q.2.2) (mkW q)).1.2.headD Tape.blank).left.length))
        fun _ => rfl).prod hb)).of_enc_eq
      (g := fun q => q.2.1.1.inputPos +
        ((Windowed.block d (leadTrues q.2.2) (mkW q)).1.2.headD Tape.blank).left.length -
        leadTrues q.2.2)
      fun q => by simp [encUnary_apply, encBits_apply]).mono 4
      (fun q => by dsimp only [T1, eQ, mkW, Function.comp_apply]; omega)
      (fun q => by dsimp only [T1, eQ, mkW, Function.comp_apply]; omega)
  have hp' := (ComputableInO.unaryToNat.mono (T' := fun n => (encUnary n).length)
    (S' := fun n => (encUnary n).length) 1 (fun n => by simp [encUnary_apply])
    (fun n => by simp [encUnary_apply])).comp_linear hp'_u
  have hres_tail : ComputableInO (fun q : Q =>
      (((Windowed.block d (leadTrues q.2.2) (mkW q)).1.1,
        (Windowed.block d (leadTrues q.2.2) (mkW q)).1.2.tail) : Windowed.Win))
      eQ Windowed.eWin T1 T1 :=
    (hres.fst'.fst'.prod (ComputableInO.tail'.comp_linear hres.fst'.snd')).mono 2
      (fun _ => by dsimp only [T1, eQ, mkW, Function.comp_apply]; omega)
      (fun _ => by dsimp only [T1, eQ, mkW, Function.comp_apply]; omega)
  let T2 (q : Q) : ℕ :=
    T1 q + Windowed.Ttr (leadTrues q.2.2.reverse,
      ((Windowed.block d (leadTrues q.2.2) (mkW q)).1.1,
        (Windowed.block d (leadTrues q.2.2) (mkW q)).1.2.tail))
  have hwt := (Windowed.trim_inO.comp' (hr.prod hres_tail)).mono (T' := T2) (S' := T2) 4
    (fun q => by dsimp only [T2, T1, eQ, mkW, Function.comp_apply]; omega)
    (fun q => by dsimp only [T2, T1, eQ, mkW, Function.comp_apply]; omega)
  have hcfg' : ComputableInO (fun q : Q =>
      let res := Windowed.block d (leadTrues q.2.2) (mkW q)
      let p' := q.2.1.1.inputPos + (res.1.2.headD Tape.blank).left.length - leadTrues q.2.2
      let wt := Windowed.trimWin (leadTrues q.2.2.reverse) (res.1.1, res.1.2.tail)
      (⟨wt.1, p', wt.2⟩ : SCfg)) eQ eCfg T2 T2 :=
    ((hwt.fst'.prod (hp'.prod hwt.snd')).mono 4
      (fun q => by dsimp only [T2, T1, eQ, mkW, Function.comp_apply]; omega)
      (fun q => by dsimp only [T2, T1, eQ, mkW, Function.comp_apply]; omega)).of_enc_eq
      fun q => by simp [eCfg_apply]
  have hout' := (ComputableInO.listAppend' hco.snd' hres.snd').mono (T' := T2) (S' := T2) 4
    (fun q => by dsimp only [T2, T1, eQ, mkW, Function.comp_apply]; omega)
    (fun q => by dsimp only [T2, T1, eQ, mkW, Function.comp_apply]; omega)
  have hinner : ComputableInO (fun q : Q =>
      subStepInner d q.1 q.2.1.1 q.2.1.2 (leadTrues q.2.2) (leadTrues q.2.2.reverse))
      eQ eCfgOut T2 T2 :=
    (hcfg'.prod hout').mono 2 (fun _ => by omega) (fun _ => by omega)
  have hstep : ComputableInO (subStep d) eQ eCfgOut (Tsub d) (Tsub d) :=
    ((ComputableInO.iteDecide hcond hinner hco).mono (T' := Tsub d) (S' := Tsub d) 4
      (fun q => by
        dsimp only [Tsub, T2, T1, mkW, eQ]
        by_cases hP : q.2.1.1.inputPos ≤ q.1.length + 1 <;>
          simp only [decide_eq_true_eq, hP, ↓reduceIte] <;> omega)
      (fun q => by
        dsimp only [Tsub, T2, T1, mkW, eQ]
        by_cases hP : q.2.1.1.inputPos ≤ q.1.length + 1 <;>
          simp only [decide_eq_true_eq, hP, ↓reduceIte] <;> omega)).of_enc_eq
      (g := subStep d) fun q => by unfold subStep; rfl
  exact (hstep.prod (ComputableInO.const true)).mono 2
    (fun q => by dsimp only [Tsub, eQ]; omega) (fun q => by dsimp only [Tsub, eQ]; omega)

private lemma length_eCfgOut_of_winv {D r : ℕ} {sc : SCfg} {o : List ℕ}
    (hw : Windowed.WInv D (D + 2) 0 (2 * r + 1) (sc.state, sc.workTapes))
    (hpos : (encNat sc.inputPos).length ≤ r + 1)
    (ho : (encList encUnary o).length ≤ 3) :
    (eCfgOut (sc, o)).length ≤ 204 * (D + 1) ^ 2 * (r + 1) := by
  set M := (D + 1) ^ 2 * (r + 1) with hM
  have hwin : (Windowed.eWin (sc.state, sc.workTapes)).length ≤ 96 * M := by
    have h := (Windowed.length_eWin_le hw).trans (Windowed.winBound_le D r)
    rwa [mul_assoc] at h
  have hcfg : (eCfg sc).length =
      (Windowed.eWin (sc.state, sc.workTapes)).length + 2 * (encNat sc.inputPos).length + 1 := by
    simp only [eCfg_apply, Windowed.eWin, length_encProd]
    omega
  have h1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : r + 1 ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have hlen : (eCfgOut (sc, o)).length = 2 * (eCfg sc).length + 1 + (encList encUnary o).length :=
    length_encProd (enc₁ := eCfg) (enc₂ := encList encUnary) (sc, o)
  rw [mul_assoc, ← hM, hlen, hcfg]
  omega

private def subStepK (D : ℕ) : ℕ :=
  (4 + 408 * (D + 1) ^ 2 + 16) +
    (D + 2) ^ 2 * (2 * D + 96 * (D + 1) ^ 2 + 4 * Windowed.costA D (D + 2) + 8) +
    (D + 2) * (198 * (D + 1) ^ 2 + 6)

private lemma honest_Tsub_le (d : Desc) {y : List Bool} {b r : ℕ} {sc : SCfg} {o : List ℕ}
    (hb : 1 ≤ b) (hpos : sc.inputPos ≤ y.length + 1)
    (hpos_len : (encNat sc.inputPos).length ≤ r + 1)
    (hw : Windowed.WInv (descLen d) (descLen d + 2) 0 (2 * r + 1) (sc.state, sc.workTapes))
    (hlen : sc.workTapes.length = d.tapes)
    (ho : (encList encUnary o).length ≤ 3) :
    Tsub d (y, ((sc, o), List.replicate b true ++ false :: List.replicate r true)) ≤
      subStepK (descLen d) * (y.length + r + b * (Nat.log 2 b + 2) + 1) := by
  let bw := List.replicate b true ++ false :: List.replicate r true
  have hbw_b : leadTrues bw = b := leadTrues_replicate_append b _
  have hbw_r : leadTrues bw.reverse = r := by
    have hrev : bw.reverse = List.replicate r true ++ false :: List.replicate b true := by simp [bw]
    rw [hrev, leadTrues_replicate_append]
  have hbw_len : bw.length = b + 1 + r := by
    simp only [bw, List.length_append, List.length_cons, List.length_replicate]
    omega
  set D := descLen d
  set X := y.length + r + b * (Nat.log 2 b + 2) + 1 with hX
  have hbl : b ≤ b * (Nat.log 2 b + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hX1 : 1 ≤ X := by omega
  have hrbX : r + b + 1 ≤ X := by omega
  have hDX : D ≤ D * X := Nat.le_mul_of_pos_right _ hX1
  have hX_D : X ≤ (D + 1) ^ 2 * X := Nat.le_mul_of_pos_left _ (by positivity)
  have hDB : D ≤ D + 2 := by omega
  let w : Windowed.Win := (sc.state, mkInputWin y sc.inputPos b :: sc.workTapes)
  have hw_full := winv_mkInputWin_cons b hpos hw hlen
  have hLw : (Windowed.eWin w).length ≤ 96 * (D + 1) ^ 2 * X :=
    ((Windowed.length_eWin_le hw_full).trans (Windowed.winBound_le D (r + b))).trans
      (Nat.mul_le_mul_left _ hrbX)
  have htail_inv := winv_tail (hw_full.restore_sim hDB b b)
  have htail_len : (Windowed.block d b w).1.2.tail.length ≤ D + 1 := htail_inv.tapes
  have hLw' : (Windowed.eWin ((Windowed.block d b w).1.1, (Windowed.block d b w).1.2.tail)).length ≤
      192 * (D + 1) ^ 2 * X := by
    rw [show 2 * (r + b) + 1 + 2 * b = 2 * (r + 2 * b) + 1 by ring] at htail_inv
    calc _ ≤ 96 * (D + 1) ^ 2 * (r + 2 * b + 1) :=
          (Windowed.length_eWin_le htail_inv).trans (Windowed.winBound_le D (r + 2 * b))
      _ ≤ 96 * (D + 1) ^ 2 * (2 * X) := Nat.mul_le_mul_left _ (by omega)
      _ = 192 * (D + 1) ^ 2 * X := by ring
  have hBC : Windowed.blockCost (d, b, w) ≤ 4 * Windowed.costA D (D + 2) * X := by
    have hcost := Windowed.blockCost_le (a := (d, b, w)) hDB
      ((hw_full.extract b).mono le_rfl (min_le_right _ _))
    have hpow : 2 ^ (Nat.log 2 b + 1 + 1) ≤ 4 * b := by
      have := Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
      rw [pow_succ, pow_succ]
      omega
    calc Windowed.blockCost (d, b, w)
        ≤ 2 ^ (Nat.log 2 b + 1 + 1) * (Nat.log 2 b + 1 + 1) * Windowed.costA D (D + 2) := hcost
      _ ≤ 4 * b * (Nat.log 2 b + 1 + 1) * Windowed.costA D (D + 2) := by gcongr
      _ = 4 * Windowed.costA D (D + 2) * (b * (Nat.log 2 b + 2)) := by ring
      _ ≤ 4 * Windowed.costA D (D + 2) * X := Nat.mul_le_mul_left _ (by omega)
  have hcfgO :=
    (length_eCfgOut_of_winv hw hpos_len ho).trans (Nat.mul_le_mul_left _ (by omega : r + 1 ≤ X))
  have hp1 : (encProd encBits (encProd eCfgOut encBits) (y, ((sc, o), bw))).length + sc.inputPos ≤
      (4 + 408 * (D + 1) ^ 2 + 16) * X := by
    have hlen : (encProd encBits (encProd eCfgOut encBits) (y, ((sc, o), bw))).length =
        2 * y.length + 1 + (2 * (eCfgOut (sc, o)).length + 1 + bw.length) := by
      rw [length_encProd, length_encProd]
      rfl
    have hmul : 2 * (204 * (D + 1) ^ 2 * X) = 408 * (D + 1) ^ 2 * X := by ring
    have hrhs : (4 + 408 * (D + 1) ^ 2 + 16) * X = 408 * (D + 1) ^ 2 * X + 20 * X := by ring
    rw [hlen, hbw_len]
    omega
  have hp2 : Windowed.Tblk (d, b, w) ≤
      (D + 2) ^ 2 * ((2 * D + 96 * (D + 1) ^ 2 + 4 * Windowed.costA D (D + 2) + 8) * X) := by
    simp only [Windowed.Tblk, Windowed.length_eProb, Windowed.Prob.desc, Windowed.Prob.steps,
      Windowed.Prob.win]
    have ht : w.2.length ≤ D + 1 := hw_full.tapes
    have hrhs : (2 * D + 96 * (D + 1) ^ 2 + 4 * Windowed.costA D (D + 2) + 8) * X =
        2 * (D * X) + 96 * (D + 1) ^ 2 * X + 4 * Windowed.costA D (D + 2) * X + 8 * X := by ring
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
  have hp3 : Windowed.Ttr (r, ((Windowed.block d b w).1.1, (Windowed.block d b w).1.2.tail)) ≤
      (D + 2) * ((198 * (D + 1) ^ 2 + 6) * X) := by
    have htr : Windowed.Ttr (r, ((Windowed.block d b w).1.1, (Windowed.block d b w).1.2.tail)) =
        ((Windowed.block d b w).1.2.tail.length + 1) *
          (2 * r + 1 +
            (Windowed.eWin ((Windowed.block d b w).1.1, (Windowed.block d b w).1.2.tail)).length +
            1) := by
      unfold Windowed.Ttr
      rw [length_encProd]
      simp only [encUnary_apply, List.length_replicate, Windowed.Win.tapes]
    have hrhs : (198 * (D + 1) ^ 2 + 6) * X =
        192 * (D + 1) ^ 2 * X + 6 * ((D + 1) ^ 2 * X) + 6 * X := by ring
    rw [htr]
    exact Nat.mul_le_mul (by omega) (by omega)
  dsimp only [Tsub]
  rw [hbw_b, hbw_r, ite_eq_left hpos]
  unfold subStepK
  linarith

private lemma sub_block_tradeoff {T W K r b m : ℕ}
    (hb : b = min (T + 1) (Nat.sqrt (T * W) + 1)) (hm : m = T / b + 1) (hr : r + 1 ≤ K * W) :
    T ≤ m * b ∧ (m + 1) * (r + 1) ≤ K * b + 2 * K * W := by
  have hb_pos : 0 < b := by rw [hb]; exact lt_min (Nat.succ_pos T) (Nat.succ_pos _)
  refine ⟨?_, ?_⟩
  · have h₁ := Nat.div_add_mod T b
    have h₂ := Nat.mod_lt T hb_pos
    rw [hm]; nlinarith
  · have hqW : T / b * W ≤ b := by
      rcases le_total (T + 1) (Nat.sqrt (T * W) + 1) with hle | hle
      · have hbe : b = T + 1 := by rw [hb, min_eq_left hle]
        have hdiv : T / b = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      · have hbe : b = Nat.sqrt (T * W) + 1 := by rw [hb, min_eq_right hle]
        have hsq : T * W < b * b := by rw [hbe]; exact Nat.lt_succ_sqrt (T * W)
        refine (Nat.lt_of_mul_lt_mul_right (a := b) ?_).le
        calc T / b * W * b = T / b * b * W := by ring
          _ ≤ T * W := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
          _ < b * b := hsq
    have hq : T / b * (r + 1) ≤ K * b :=
      calc T / b * (r + 1) ≤ T / b * (K * W) := Nat.mul_le_mul_left _ hr
        _ = K * (T / b * W) := by ring
        _ ≤ K * b := Nat.mul_le_mul_left _ hqW
    have h₁ : (m + 1) * (r + 1) = T / b * (r + 1) + 2 * (r + 1) := by rw [hm]; ring
    linarith

private lemma sub_chain_param_bounds (D c n tn sn : ℕ) :
    let T := c * (tn + 1)
    let W := c * (sn + 1) + (encNat n).length + 2
    let r := (12 * D + 40) * W
    let b := min (T + 1) (Nat.sqrt (T * W) + 1)
    let m := T / b + 1
    let Φ := n + sn + (Nat.sqrt ((tn + 1) * (sn + n.size + 2)) + 1) * (tn.size + 1) + 1
    let K_r := 12 * D + 42
    let K_W := c + 3
    let K_b := (c + 2) * (c + 6)
    1 ≤ b ∧ T ≤ m * b ∧ W ≤ K_W * Φ ∧ r + 1 ≤ K_r * K_W * Φ ∧
      b * (Nat.log 2 b + 2) ≤ K_b * Φ ∧ b ≤ K_b * Φ ∧
      (m + 1) * (r + 1) ≤ K_r * (K_b + 2 * K_W) * Φ := by
  intro T W r b m Φ K_r K_W K_b
  have hb1 : 1 ≤ b := le_min (Nat.succ_pos T) (Nat.succ_pos _)
  have hrW : r + 1 ≤ K_r * W := by
    dsimp only [r, K_r, W]
    nlinarith
  obtain ⟨hTmb, hmr⟩ := sub_block_tradeoff (b := b) (m := m) rfl rfl hrW
  have hW_le : W ≤ K_W * Φ := by
    have hsz : (encNat n).length ≤ n := length_encNat_eq_size n ▸ Nat.size_le_self n
    have hnsΦ : n + sn + 1 ≤ Φ := by omega
    have hW1' : W ≤ K_W * (n + sn + 1) := by
      have h0 := Nat.zero_le (c * n)
      dsimp only [W, K_W]
      nlinarith only [hsz, h0]
    exact hW1'.trans (Nat.mul_le_mul_left K_W hnsΦ)
  have hr_le : r + 1 ≤ K_r * K_W * Φ :=
    hrW.trans ((Nat.mul_le_mul_left K_r hW_le).trans_eq (by ring))
  have hb_sqrt : b ≤ (c + 2) * (Nat.sqrt ((tn + 1) * (sn + n.size + 2)) + 1) := by
    have hW_sz : W ≤ (c + 2) * (sn + n.size + 2) := by
      have hsz := length_encNat_eq_size n
      have h0 := Nat.zero_le (c * n.size)
      dsimp only [W]
      nlinarith only [hsz, h0]
    have hTW : T * W ≤ (c + 2) ^ 2 * ((tn + 1) * (sn + n.size + 2)) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega : c ≤ c + 2)) hW_sz).trans_eq (by ring)
    exact (min_le_right _ _).trans
      ((Nat.add_le_add_right (Nat.sqrt_le_sqrt hTW) 1).trans
        (sqrt_mul_sq_add_one_le (c + 2) _ (by omega)))
  have hlog_b : Nat.log 2 b + 2 ≤ (c + 6) * (tn.size + 1) := by
    have hlog1 : Nat.log 2 b ≤ (T + 1).size :=
      (Nat.log_mono_right (min_le_left _ _)).trans (by
        rw [Nat.size_eq_log_two_add_one (Nat.add_one_ne_zero T)]
        exact Nat.le_succ _)
    have hT1 : T + 1 ≤ (c + 2) * (tn + 2) := by
      have h1 : T ≤ (c + 2) * (tn + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (c + 2) * (tn + 2) = (c + 2) * (tn + 1) + (c + 2) := by ring
      omega
    have hsz1 : (T + 1).size ≤ (c + 2).size + (tn + 2).size :=
      (Nat.size_le_size hT1).trans (Nat.size_mul_le _ _)
    have hsz_t2 : (tn + 2).size ≤ tn.size + 2 := by
      refine Nat.size_le.mpr ?_
      have hlt := Nat.lt_size_self tn
      have hpos := Nat.one_le_two_pow (n := tn.size)
      rw [pow_add, pow_two]
      omega
    have hsz_c : (c + 2).size ≤ c + 2 := Nat.size_le_self _
    have h0 := Nat.zero_le (c * tn.size)
    nlinarith only [hlog1, hsz1, hsz_t2, hsz_c, h0]
  have hblog : b * (Nat.log 2 b + 2) ≤ K_b * Φ :=
    ((Nat.mul_le_mul hb_sqrt hlog_b).trans_eq (by dsimp only [K_b]; ring)).trans
      (Nat.mul_le_mul_left K_b
        (by omega : (Nat.sqrt ((tn + 1) * (sn + n.size + 2)) + 1) * (tn.size + 1) ≤ Φ))
  have hb_le : b ≤ K_b * Φ :=
    (Nat.le_mul_of_pos_right b (by omega : 0 < Nat.log 2 b + 2)).trans hblog
  have hmr_Φ : (m + 1) * (r + 1) ≤ K_r * (K_b + 2 * K_W) * Φ := by
    have h1 := Nat.mul_le_mul_left K_r hb_le
    have h2 := Nat.mul_le_mul_left (2 * K_r) hW_le
    have h3 : K_r * (K_b * Φ) + 2 * K_r * (K_W * Φ) = K_r * (K_b + 2 * K_W) * Φ := by ring
    omega
  exact ⟨hb1, hTmb, hW_le, hr_le, hblog, hb_le, hmr_Φ⟩

/-- Honest-chain completeness helper for `TISP_subset_SigmaTwoTIME_windowed_sublinear`. -/
private lemma sub_chain_complete (d : Desc) (y : List Bool) {c C tn sn τn : ℕ}
    (hcfg : ∀ j, (eCfg (Windowed.run d (y.map eBit) j (init d)).1).length ≤
        (12 * descLen d + 40) * (c * (sn + 1) + (encNat y.length).length + 2) ∧
      (Windowed.run d (y.map eBit) j (init d)).1.inputPos ≤ y.length + 1)
    (hfin : ∀ j, c * (tn + 1) ≤ j → (Windowed.run d (y.map eBit) j (init d)).2 = [eBit true])
    (hsm_run : ∀ j, (encList encUnary (Windowed.run d (y.map eBit) j (init d)).2).length ≤ 3)
    (hC : y.length + sn + (Nat.sqrt ((tn + 1) * (sn + y.length.size + 2)) + 1) * (tn.size + 1) ≤
      C * τn + C) :
    let D := descLen d
    let K_r := 12 * D + 42
    let K_W := c + 3
    let K_b := (c + 2) * (c + 6)
    let K_step := subStepK D * (K_r * K_W + K_b + 3)
    let K_cert :=
      204 * (D + 1) ^ 2 * 6 * K_r * (K_b + 2 * K_W) + 20 * K_r * K_W + 20 * K_b + 40
    let K_tot := (K_step + K_cert + 408 * (D + 1) ^ 2 * K_r * K_W + 10) * (C + 2)
    ∃ bw m, decide ([1] = ((fun s => subStep d (y, (s, bw)))^[m] (init d, [])).2) = true ∧
      (∀ i < m, Tsub d (y, ((fun s => subStep d (y, (s, bw)))^[i] (init d, []), bw)) ≤
        K_tot * τn + K_tot) ∧
      (encProd encBits eCfgOut (y, (fun s => subStep d (y, (s, bw)))^[m] (init d, []))).length ≤
        K_tot * τn + K_tot ∧
      (encProd encBits (encList eCfgOut) (bw, (List.range m).map
        fun i => (fun s => subStep d (y, (s, bw)))^[i + 1] (init d, []))).length ≤
        K_tot * τn + K_tot := by
  intro D K_r K_W K_b K_step K_cert K_tot
  obtain ⟨n, hn⟩ : ∃ n, n = y.length := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = c * (tn + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = c * (sn + 1) + (encNat n).length + 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (12 * D + 40) * W := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = min (T + 1) (Nat.sqrt (T * W) + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = T / b + 1 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ,
      Φ = n + sn + (Nat.sqrt ((tn + 1) * (sn + n.size + 2)) + 1) * (tn.size + 1) + 1 := ⟨_, rfl⟩
  have hparams := sub_chain_param_bounds D c n tn sn
  dsimp only at hparams
  rw [← hT, ← hW, ← hr, ← hb, ← hm, ← hΦ] at hparams
  obtain ⟨hb1, hTmb, -, hr_le, hblog, hb_le, hmr_Φ⟩ := hparams
  change r + 1 ≤ K_r * K_W * Φ at hr_le
  change b * (Nat.log 2 b + 2) ≤ K_b * Φ at hblog
  change b ≤ K_b * Φ at hb_le
  change (m + 1) * (r + 1) ≤ K_r * (K_b + 2 * K_W) * Φ at hmr_Φ
  let bw := List.replicate b true ++ false :: List.replicate r true
  have hbw_b : leadTrues bw = b := leadTrues_replicate_append b _
  have hbw_len : bw.length = b + 1 + r := by
    simp only [bw, List.length_append, List.length_cons, List.length_replicate]
    omega
  have hΦ_le : Φ ≤ (C + 2) * τn + (C + 2) := by
    rw [hΦ, hn]
    have := Nat.zero_le τn
    nlinarith
  have hwinv := subStep_honest_winv d y b r r
    (fun j => ⟨(hcfg j).1.trans (by rw [hr, hW, hn]), (hcfg j).2⟩) le_rfl
  have hsm (j : ℕ) : (encList encUnary
      ((fun s => subStep d (y, (s, bw)))^[j] (init d, [])).2).length ≤ 3 :=
    (subStep_iterate d y bw (fun J => (hcfg J).2) j).2.symm ▸ hsm_run (j * leadTrues bw)
  have hpos_j (j : ℕ) :
      ((fun s => subStep d (y, (s, bw)))^[j] (init d, [])).1.inputPos ≤ y.length + 1 :=
    (subStep_iterate d y bw (fun J => (hcfg J).2) j).1.2.1.symm ▸ (hcfg (j * leadTrues bw)).2
  have hpos_len_j (j : ℕ) :
      (encNat ((fun s => subStep d (y, (s, bw)))^[j] (init d, [])).1.inputPos).length ≤ r + 1 := by
    have h1 := (length_encNat_mono (hn ▸ hpos_j j)).trans (length_encNat_add_le n 1)
    have h4 : W ≤ r := hr ▸ Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hstate_len (j : ℕ) :=
    length_eCfgOut_of_winv (hwinv j).1 (hpos_len_j j) (hsm j)
  have hscale (M : ℕ) (hM : M * (C + 2) ≤ K_tot) : M * Φ ≤ K_tot * τn + K_tot := by
    have h1 := Nat.mul_le_mul_left M hΦ_le
    have h2 : M * ((C + 2) * τn + (C + 2)) = M * (C + 2) * τn + M * (C + 2) := by ring
    have h3 := Nat.mul_le_mul_right τn hM
    omega
  refine ⟨bw, m, ?_, fun i _ => ?_, ?_, ?_⟩
  · rw [(subStep_iterate d y bw (fun J => (hcfg J).2) m).2, hbw_b, hfin (m * b) (hT ▸ hTmb)]
    rfl
  · have hts := honest_Tsub_le d hb1 (hpos_j i) (hpos_len_j i) (hwinv i).1 (hwinv i).2 (hsm i)
    have hX : y.length + r + b * (Nat.log 2 b + 2) + 1 ≤ (K_r * K_W + K_b + 3) * Φ := by
      nlinarith only [hr_le, hblog, hΦ, hn]
    exact (hts.trans ((Nat.mul_le_mul_left _ hX).trans_eq (by dsimp only [K_step]; ring))).trans
      (hscale K_step (Nat.mul_le_mul_right _ (by omega)))
  · rw [length_encProd (enc₁ := encBits) (enc₂ := eCfgOut), encBits_apply]
    have hst := (hstate_len m).trans (Nat.mul_le_mul_left _ hr_le)
    refine (?_ : _ ≤ (408 * (D + 1) ^ 2 * K_r * K_W + 4) * Φ).trans
      (hscale _ (Nat.mul_le_mul_right _ (by omega)))
    nlinarith only [hst, hΦ, hn]
  · rw [length_encProd, encBits_apply, hbw_len]
    have hl := length_encList_le eCfgOut
      ((List.range m).map fun i => (fun s => subStep d (y, (s, bw)))^[i + 1] (init d, []))
      (b := 204 * (D + 1) ^ 2 * (r + 1)) fun v hv => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
        exact hstate_len (i + 1)
    rw [List.length_map, List.length_range] at hl
    have hlist_le : m * (2 * (204 * (D + 1) ^ 2 * (r + 1)) + 1) ≤
        204 * (D + 1) ^ 2 * 6 * K_r * (K_b + 2 * K_W) * Φ := by
      have h1 : m * (2 * (204 * (D + 1) ^ 2 * (r + 1)) + 1) ≤
          (m + 1) * (6 * (204 * (D + 1) ^ 2 * (r + 1))) :=
        Nat.mul_le_mul (Nat.le_succ m) (by nlinarith)
      have h2 := Nat.mul_le_mul_left (204 * (D + 1) ^ 2 * 6) hmr_Φ
      nlinarith only [h1, h2]
    refine (?_ : _ ≤ K_cert * Φ).trans (hscale K_cert (Nat.mul_le_mul_right _ (by omega)))
    dsimp only [K_cert]
    nlinarith only [hl, hlist_le, hr_le, hb_le, hΦ]

/-- **Sublinear-space windowed speedup**: `TISP(t, s) ⊆ Σ₂TIME(τ)` whenever
`n + s n + (√((t n + 1) * (s n + n.size + 2)) + 1) * ((t n).size + 1) = O(τ n)`.
Avoids storing the full input tape in each guessed configuration by storing `inputPos` in binary
and slicing the radius-`b` input window on the fly inside each block check. -/
private theorem TISP_subset_SigmaTwoTIME_windowed_sublinear {α : Type} {enc : α ↪ List Bool}
    {t s τ : ℕ → ℕ}
    (hτ : ∃ C, ∀ n,
      n + s n + (Nat.sqrt ((t n + 1) * (s n + n.size + 2)) + 1) * ((t n).size + 1) ≤
        C * τ n + C) :
    TISP enc t s ⊆ SigmaTwoTIME enc τ := by
  obtain ⟨C, hC⟩ := hτ
  intro A hA
  obtain ⟨c, ⟨k, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp hA
  have hset : A = {a | indicator A a = true} := Set.ext (indicator_eq_iff.mp rfl)
  rw [hset]
  let := Fintype.ofFinite State
  obtain ⟨eS⟩ : Nonempty (State ↪ ℕ) :=
    ⟨(Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding⟩
  set d := desc eS eBit M
  let goalSub : List Bool × (SCfg × List ℕ) → Bool := fun q => decide ([1] = q.2.2)
  have hgoal : ComputableInO goalSub (encProd encBits eCfgOut) encBool
      (fun q => (encProd encBits eCfgOut q).length)
      (fun q => (encProd encBits eCfgOut q).length) :=
    computableInO_decide_one_eq_output encBits eCfg
  have hP : ComputableInO (fun a => enc a) enc encBits
      (fun a => (enc a).length) (fun a => (enc a).length) :=
    ComputableInO.of_eq fun _ => rfl
  have hhonest (a : α) (j : ℕ) :
      (eCfg (Windowed.run d ((enc a).map eBit) j (init d)).1).length ≤
          (12 * descLen d + 40) *
            (c * (s (enc a).length + 1) + (encNat (enc a).length).length + 2) ∧
        (Windowed.run d ((enc a).map eBit) j (init d)).1.inputPos ≤ (enc a).length + 1 ∧
        (Windowed.run d ((enc a).map eBit) j (init d)).2 =
          (M.runFrom (M.initCfg (enc a)) j).output.map eBit := by
    obtain ⟨h1, -, h3⟩ := honest_bounds eS M (hM a) j
    exact ⟨h1, h3, congrArg Prod.fst (simulate_desc eS eBit M (enc a) j)⟩
  have hsound : ∀ a bw m,
      goalSub (enc a, (fun s => subStep d (enc a, (s, bw)))^[m] (init d, [])) = true →
        indicator A a = true := by
    intro a bw m hg
    have hit := (subStep_iterate d (enc a) bw (fun J => (hhonest a J).2.1) m).2
    simp only [goalSub, hit, decide_eq_true_eq] at hg
    rw [(hhonest a (m * leadTrues bw)).2.2] at hg
    have hp := ((hM a).output_runFrom_prefix (m * leadTrues bw)).map eBit
    rw [← hg] at hp
    have heq : [1] = [eBit (indicator A a)] := hp.eq_of_length (by simp)
    cases hga : indicator A a
    · rw [hga] at heq; exact absurd heq (by decide)
    · rfl
  refine mem_SigmaTwoTIME_of_chain (eP := encBits) (eS := eCfgOut) (t := τ) (P := fun a => enc a)
    (s₀ := (init d, [])) (next := subStep d) (goal := goalSub) hP (subStep_inO d) hgoal hsound
    ⟨_, fun a ha => sub_chain_complete d (enc a)
      (fun j => ⟨(hhonest a j).1, (hhonest a j).2.1⟩)
      (fun j hj => by
        rw [(hhonest a j).2.2, ((hM a).runFrom_of_le hj).2, show indicator A a = true from ha]; rfl)
      (fun j => by
        rw [(hhonest a j).2.2]
        have h1 := length_encList_map_eBit_le (M.runFrom (M.initCfg (enc a)) j).output
        have h2 := ((hM a).output_runFrom_prefix j).length_le
        simp only [encBool_apply, List.length_singleton] at h2
        omega)
      (hC (enc a).length)⟩

end SublinearWindowedSpeedup

private lemma innerCompl_mem_SigmaTwoTIME (w₀ : List Bool) (acceptOut : List ℕ)
    {D_Z F_Z C_Z k_clk K_m K_a : ℕ} (hDZ : 0 < D_Z)
    (rBlk : List Bool × List Bool → List Bool)
    (hrBlk : ComputableInO rBlk (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length)) :
    let L_fixed (z : List Bool) : ℕ := K_m * (z.length + 1) + K_a
    {z : List Bool | ∃ i ≤ z.length, ∃ u' : List Bool, u'.length = L_fixed z ∧
      ∀ v' : List Bool, v'.length = L_fixed z →
        icCore w₀ acceptOut D_Z F_Z C_Z k_clk rBlk z i u' v' = true} ∈
      SigmaTwoTIME encBits id := by
  intro L_fixed
  refine mem_SigmaTwoTIME_iff.mpr ⟨fun x =>
    icCore w₀ acceptOut D_Z F_Z C_Z k_clk rBlk x.1 (leadTrues x.2.1)
      ((x.2.1.drop (x.1.length + 1)).take (L_fixed x.1))
      ((x.2.2.drop (x.1.length + 1)).take (L_fixed x.1)),
    K_m + K_a + 4,
    icVerifier_inO w₀ acceptOut D_Z F_Z C_Z k_clk K_m K_a hDZ rBlk hrBlk,
    fun z L hL => ?_⟩
  have hL_ge : z.length + 1 + L_fixed z ≤ L := by
    simp only [encBits_apply, id_eq] at hL
    dsimp only [L_fixed]
    nlinarith
  constructor
  · rintro ⟨i, hi, u', hu', hv'⟩
    let pre : List Bool := List.replicate i true ++ false :: List.replicate (z.length - i) false
    let post : List Bool := u' ++ List.replicate (L - (z.length + 1 + L_fixed z)) false
    let U' : List Bool := pre ++ post
    have hpre_len : pre.length = z.length + 1 := by
      simp only [pre, List.length_append, List.length_cons, List.length_replicate]
      omega
    have hU_len : U'.length = L := by
      simp only [U', post, List.length_append, hpre_len, hu', List.length_replicate]
      omega
    have hU_lead : leadTrues U' = i := by
      have : U' = List.replicate i true ++ false ::
          (List.replicate (z.length - i) false ++ post) := by
        simp only [U', pre, List.append_assoc, List.cons_append]
      rw [this]
      exact leadTrues_replicate_append i _
    have hU_drop : (U'.drop (z.length + 1)).take (L_fixed z) = u' := by
      rw [show U' = pre ++ post from rfl, List.drop_left' hpre_len,
        show post = u' ++ List.replicate (L - (z.length + 1 + L_fixed z)) false from rfl,
        List.take_left' hu']
    refine ⟨U', hU_len, fun V' hV' => ?_⟩
    dsimp only
    rw [hU_lead, hU_drop]
    apply hv'
    simp only [List.length_take, List.length_drop, hV']
    omega
  · rintro ⟨U', hU', hV'⟩
    have hi_le : leadTrues U' ≤ z.length := by
      by_contra hgt
      have h1 := length_frames_le (undelimit (dropDelimited (dropDelimited (dropDelimited z))))
      have h2 := length_undelimit_add_dropDelimited_le
        (dropDelimited (dropDelimited (dropDelimited z)))
      have h3 := length_dropDelimited_le (dropDelimited (dropDelimited z))
      have h4 := length_dropDelimited_le (dropDelimited z)
      have h5 := length_dropDelimited_le z
      have hnil : zRest w₀ z (leadTrues U') = [] := by
        rw [zRest, List.drop_eq_nil_iff, List.length_cons]
        omega
      have hf := hV' (List.replicate L false) List.length_replicate
      simp only [icCore, hnil, List.isEmpty_nil, ↓reduceIte] at hf
      cases hf
    refine ⟨leadTrues U', hi_le, (U'.drop (z.length + 1)).take (L_fixed z), ?_, fun v' hv' => ?_⟩
    · simp only [List.length_take, List.length_drop, hU']
      omega
    · let preV : List Bool := List.replicate (z.length + 1) false
      let postV : List Bool := v' ++ List.replicate (L - (z.length + 1 + L_fixed z)) false
      let V' : List Bool := preV ++ postV
      have hpreV : preV.length = z.length + 1 := List.length_replicate
      have hV_len : V'.length = L := by
        simp only [V', postV, List.length_append, hpreV, hv', List.length_replicate]
        omega
      have hV_drop : (V'.drop (z.length + 1)).take (L_fixed z) = v' := by
        rw [show V' = preV ++ postV from rfl, List.drop_left' hpreV,
          show postV = v' ++ List.replicate (L - (z.length + 1 + L_fixed z)) false from rfl,
          List.take_left' hv']
      have := hV' V' hV_len
      dsimp only at this
      rwa [hV_drop] at this

private lemma honest_chain_notMem_innerCompl {π : Type} {eP : π ↪ List Bool}
    {d : Desc} {look : π × ℕ → Option ℕ} {capP : π → ℕ} {acceptOut : List ℕ}
    {A_pow B_pow K_log D_Z F_Z C_Z k_clk c_blk : ℕ}
    {V_blk : BlockQuery π × (List Bool × List Bool) → Bool}
    {rBlk : List Bool × List Bool → List Bool} {L_fixed : List Bool → ℕ}
    (hc_blk : ∀ q L, c_blk * (powRootFloor D_Z F_Z ((encBlk eP q).length + 1) + 1) + c_blk ≤ L →
      (q ∈ (BlockLang eP d look capP A_pow B_pow K_log)ᶜ ↔
        ∃ u', u'.length = L ∧ ∀ v', v'.length = L → V_blk (q, (u', v')) = true))
    (hrBlk_eq : ∀ z u' v' i (q : BlockQuery π), zBlkWord (eCfgOut (init d, [])) z i = encBlk eP q →
      rBlk (repeatPow2 k_clk (true :: (z ++ (u' ++ v'))),
        delimit (zBlkWord (eCfgOut (init d, [])) z i) ++ (delimit u' ++ v')) =
        encBool (V_blk (q, (u', v'))))
    (hLf_of_sz : ∀ z N, N ^ D_Z ≤ C_Z * (z.length + 1) ^ F_Z →
      c_blk * (powRootFloor D_Z F_Z (N + 1) + 1) + c_blk ≤ L_fixed z)
    {p : π} {bw pad tail : List Bool} {m : ℕ}
    (hacc : (((lookStep d look p)^[ofBits bw])^[m] (init d, [])).2 = acceptOut)
    (hblks : ∀ i < m,
      let step := (lookStep d look p)^[ofBits bw]
      let ws := (List.range m).map (fun i => eCfgOut (step^[i + 1] (init d, [])))
      let z := delimit (eP p) ++
        (delimit bw ++ (delimit pad ++ (delimit (encList encBits ws) ++ tail)))
      let q : BlockQuery π :=
        ⟨p, step^[i] (init d, []), eCfgOut (step^[i + 1] (init d, [])), bw, pad⟩
      (encBlk eP q).length ^ D_Z ≤ C_Z * (z.length + 1) ^ F_Z ∧
        q ∈ BlockLang eP d look capP A_pow B_pow K_log) :
    let step := (lookStep d look p)^[ofBits bw]
    let ws := (List.range m).map (fun i => eCfgOut (step^[i + 1] (init d, [])))
    let z := delimit (eP p) ++
      (delimit bw ++ (delimit pad ++ (delimit (encList encBits ws) ++ tail)))
    ¬∃ i ≤ z.length, ∃ u' : List Bool, u'.length = L_fixed z ∧
      ∀ v' : List Bool, v'.length = L_fixed z →
        icCore (eCfgOut (init d, [])) acceptOut D_Z F_Z C_Z k_clk rBlk z i u' v' = true := by
  intro step ws z
  set w₀ := eCfgOut (init d, [])
  let u := delimit bw ++ (delimit pad ++ (delimit (encList encBits ws) ++ tail))
  rintro ⟨i, -, u', hu', hv'⟩
  have hdu : dropDelimited z = u := dropDelimited_delimit_append _ _
  have hpb : undelimit z = eP p := undelimit_delimit_append _ _
  have hchain : w₀ :: frames (undelimit (dropDelimited (dropDelimited (dropDelimited z)))) =
      (List.range (m + 1)).map (fun k => eCfgOut (step^[k] (init d, []))) := by
    have h1 : dropDelimited u = delimit pad ++ (delimit (encList encBits ws) ++ tail) :=
      dropDelimited_delimit_append _ _
    have h2 : dropDelimited (dropDelimited u) = delimit (encList encBits ws) ++ tail := by
      rw [h1]
      exact dropDelimited_delimit_append _ _
    rw [hdu, h2, undelimit_delimit_append, frames_encList]
    simp only [ws, List.map_map, List.range_succ_eq_map, List.map_cons]
    rfl
  by_cases him : i < m
  · obtain ⟨hblk_sz, hblk_mem⟩ := hblks i him
    have hR : zRest w₀ z i =
        eCfgOut (step^[i] (init d, [])) :: eCfgOut (step^[i + 1] (init d, [])) ::
          ((List.range (m + 1)).map
            (fun k => eCfgOut (step^[k] (init d, [])))).drop (i + 2) := by
      rw [zRest, hchain, List.drop_eq_getElem_cons (by simp; omega),
        List.drop_eq_getElem_cons (by simp; omega)]
      simp
    let q : BlockQuery π :=
      ⟨p, step^[i] (init d, []), eCfgOut (step^[i + 1] (init d, [])), bw, pad⟩
    have hblk_eq : zBlkWord w₀ z i = encBlk eP q := by
      have hbw : undelimit u = bw := undelimit_delimit_append _ _
      have hpad : undelimit (dropDelimited u) = pad := by
        rw [show dropDelimited u = delimit pad ++ (delimit (encList encBits ws) ++ tail) from
          dropDelimited_delimit_append _ _, undelimit_delimit_append]
      simp only [zBlkWord, hR, hdu, hpb, hbw, hpad, List.headD_cons, List.tail_cons, q,
        encBlk_apply, encProd_apply, encBits_apply]
    have hq_not : q ∉ (BlockLang eP d look capP A_pow B_pow K_log)ᶜ := by
      rw [Set.mem_compl_iff, not_not]
      exact hblk_mem
    rw [hc_blk q (L_fixed z) (hLf_of_sz z (encBlk eP q).length hblk_sz)] at hq_not
    push Not at hq_not
    obtain ⟨v', hv'_len, hv'_false⟩ := hq_not u' hu'
    have htrue := hv' v' hv'_len
    have hr_eq := hrBlk_eq z u' v' i q hblk_eq
    simp only [icCore, hR, List.isEmpty_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
      hr_eq, encBool_apply, List.cons.injEq, and_true] at htrue
    rw [hblk_eq, decide_eq_true hblk_sz] at htrue
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at htrue
    exact hv'_false htrue
  · by_cases heq : i = m
    · have hR : zRest w₀ z i = [eCfgOut (step^[m] (init d, []))] := by
        rw [heq, zRest, hchain, List.drop_eq_getElem_cons (by simp)]
        simp
      have htrue := hv' (List.replicate (L_fixed z) false) List.length_replicate
      have hdf : dropDelimited (eCfgOut (step^[m] (init d, []))) = encList encUnary acceptOut := by
        simp only [eCfgOut, encProd_apply, dropDelimited_delimit_append]
        exact congrArg (encList encUnary) hacc
      simp only [icCore, hR, List.isEmpty_cons, List.tail_cons, List.isEmpty_nil,
        Bool.false_eq_true, ↓reduceIte, List.headD_cons, hdf, decide_true, Bool.not_true] at htrue
    · have hnil : zRest w₀ z i = [] := by
        rw [zRest, hchain, List.drop_eq_nil_iff, List.length_map, List.length_range]
        omega
      have htrue := hv' (List.replicate (L_fixed z) false) List.length_replicate
      simp only [icCore, hnil, List.isEmpty_nil, ↓reduceIte] at htrue
      cases htrue

private lemma sound_chain_of_notMem_innerCompl {π : Type} {eP : π ↪ List Bool}
    {d : Desc} {look : π × ℕ → Option ℕ} {capP : π → ℕ} {acceptOut : List ℕ}
    {A_pow B_pow K_log D_Z F_Z C_Z k_clk c_blk : ℕ}
    {V_blk : BlockQuery π × (List Bool × List Bool) → Bool}
    {rBlk : List Bool × List Bool → List Bool} {L_fixed : List Bool → ℕ}
    (hc_blk : ∀ q L, c_blk * (powRootFloor D_Z F_Z ((encBlk eP q).length + 1) + 1) + c_blk ≤ L →
      (q ∈ (BlockLang eP d look capP A_pow B_pow K_log)ᶜ ↔
        ∃ u', u'.length = L ∧ ∀ v', v'.length = L → V_blk (q, (u', v')) = true))
    (hrBlk_eq : ∀ z u' v' i (q : BlockQuery π), zBlkWord (eCfgOut (init d, [])) z i = encBlk eP q →
      rBlk (repeatPow2 k_clk (true :: (z ++ (u' ++ v'))),
        delimit (zBlkWord (eCfgOut (init d, [])) z i) ++ (delimit u' ++ v')) =
        encBool (V_blk (q, (u', v'))))
    (hLf_of_sz : ∀ z N, N ^ D_Z ≤ C_Z * (z.length + 1) ^ F_Z →
      c_blk * (powRootFloor D_Z F_Z (N + 1) + 1) + c_blk ≤ L_fixed z)
    {p : π} {u : List Bool}
    (hz_mem : ¬∃ i ≤ (delimit (eP p) ++ u).length, ∃ u' : List Bool,
      u'.length = L_fixed (delimit (eP p) ++ u) ∧
      ∀ v' : List Bool, v'.length = L_fixed (delimit (eP p) ++ u) →
        icCore (eCfgOut (init d, [])) acceptOut D_Z F_Z C_Z k_clk rBlk
          (delimit (eP p) ++ u) i u' v' = true) :
    ∃ bw m, ((lookStep d look p)^[m * ofBits bw] (init d, [])).2 = acceptOut := by
  set w₀ := eCfgOut (init d, [])
  set z := delimit (eP p) ++ u
  let bw := undelimit u
  let pad := undelimit (dropDelimited u)
  let E := undelimit (dropDelimited (dropDelimited u))
  let step := (lookStep d look p)^[ofBits bw]
  have hdu : dropDelimited z = u := dropDelimited_delimit_append _ _
  have hpb : undelimit z = eP p := undelimit_delimit_append _ _
  have hm_le : (frames E).length ≤ z.length := by
    have h1 := length_frames_le E
    have h2 := length_undelimit_add_dropDelimited_le (dropDelimited (dropDelimited u))
    have h3 := length_dropDelimited_le (dropDelimited u)
    have h4 := length_dropDelimited_le u
    have h5 : u.length ≤ z.length := by
      simp only [z, List.length_append, length_delimit]
      omega
    dsimp only [E] at h1 ⊢
    omega
  have hchain : ∀ k ≤ (frames E).length,
      zRest w₀ z k = eCfgOut (step^[k] (init d, [])) :: (frames E).drop k := by
    intro k hk
    induction k with
    | zero => simp [zRest, hdu, E, w₀]
    | succ k ih =>
      have ihk := ih (by omega)
      obtain ⟨w', r, hwr⟩ : ∃ w' r, (frames E).drop k = w' :: r :=
        ⟨_, _, List.drop_eq_getElem_cons (by omega)⟩
      rw [hwr] at ihk
      let q : BlockQuery π := ⟨p, step^[k] (init d, []), w', bw, pad⟩
      have hblk_eq : zBlkWord w₀ z k = encBlk eP q := by
        simp only [zBlkWord, ihk, hdu, hpb, bw, pad, List.headD_cons, List.tail_cons, q,
          encBlk_apply, encProd_apply, encBits_apply]
      have hk_le : k ≤ z.length := by omega
      have hblk_sz : (encBlk eP q).length ^ D_Z ≤ C_Z * (z.length + 1) ^ F_Z := by
        by_contra hbad
        apply hz_mem
        refine ⟨k, hk_le, List.replicate (L_fixed z) false, List.length_replicate, fun v' _ => ?_⟩
        simp only [icCore, ihk, List.isEmpty_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
          hblk_eq, hbad, decide_false, Bool.not_false, Bool.true_or]
      have hq_mem : q ∈ BlockLang eP d look capP A_pow B_pow K_log := by
        by_contra hnot
        obtain ⟨u', hu', hv'⟩ :=
          (hc_blk q (L_fixed z) (hLf_of_sz z (encBlk eP q).length hblk_sz)).mp hnot
        apply hz_mem
        refine ⟨k, hk_le, u', hu', fun v' hv'_len => ?_⟩
        have hr_eq := hrBlk_eq z u' v' k q hblk_eq
        simp only [icCore, ihk, List.isEmpty_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
          hr_eq, hv' v' hv'_len]
        simp [encBool_apply]
      have hw'_eq : w' = eCfgOut (step^[k + 1] (init d, [])) := by
        simpa only [q, step, Function.iterate_succ_apply'] using eq_of_mem_blockLang hq_mem
      rw [zRest, ← List.tail_drop]
      change (zRest w₀ z k).tail = _
      rw [ihk, List.tail_cons, hw'_eq, ← List.tail_drop, hwr, List.tail_cons]
  set m := (frames E).length
  have hRm : zRest w₀ z m = [eCfgOut (step^[m] (init d, []))] := by
    rw [hchain m le_rfl, List.drop_length]
  have hacc : (step^[m] (init d, [])).2 = acceptOut := by
    apply (encList encUnary).injective
    by_contra hne
    apply hz_mem
    refine ⟨m, hm_le, List.replicate (L_fixed z) false, List.length_replicate, fun v' _ => ?_⟩
    have hdf : dropDelimited (eCfgOut (step^[m] (init d, []))) =
        encList encUnary (step^[m] (init d, [])).2 := by
      simp only [eCfgOut, encProd_apply, dropDelimited_delimit_append]
    simp only [icCore, hRm, List.isEmpty_cons, List.tail_cons, List.isEmpty_nil,
      Bool.false_eq_true, ↓reduceIte, List.headD_cons, hdf, hne, decide_false, Bool.not_false]
  refine ⟨bw, m, ?_⟩
  rw [show step^[m] = (lookStep d look p)^[m * ofBits bw] by
    dsimp only [step]
    rw [← Function.iterate_mul, Nat.mul_comm]] at hacc
  exact hacc

private lemma rBlk_eval_eq_of_zBlkWord {π : Type} {eP : π ↪ List Bool}
    {V_blk : BlockQuery π × (List Bool × List Bool) → Bool} {c_M k_M : ℕ} {Q_M : Type}
    {M_blk : MultiTapeTM k_M Bool Q_M}
    (hM_blk : ∀ p, M_blk.ComputesInTimeAndSpace
      (encProd (encBlk eP) (encProd encBits encBits) p) (encBool (V_blk p))
      (c_M * ((encProd (encBlk eP) (encProd encBits encBits) p).length + 1))
      (c_M * ((encProd (encBlk eP) (encProd encBits encBits) p).length + 1)))
    (w₀ z u' v' : List Bool) (i : ℕ) (q : BlockQuery π)
    (hq : zBlkWord w₀ z i = encBlk eP q) :
    (MultiTapePTM.ofDeterministic M_blk).runClosedCoins
      (repeatPow2 (c_M * (30 + 8 * w₀.length) + 30) (true :: (z ++ (u' ++ v'))))
      (delimit (zBlkWord w₀ z i) ++ (delimit u' ++ v')) = encBool (V_blk (q, (u', v'))) := by
  let k_clk : ℕ := c_M * (30 + 8 * w₀.length) + 30
  have h1 : delimit (zBlkWord w₀ z i) ++ (delimit u' ++ v') =
      encProd (encBlk eP) (encProd encBits encBits) (q, (u', v')) := by
    simp only [hq, encProd_apply, encBits_apply]
  rw [h1]
  have hclk_ge :
      c_M * ((encProd (encBlk eP) (encProd encBits encBits) (q, (u', v'))).length + 1) ≤
      (repeatPow2 k_clk (true :: (z ++ (u' ++ v')))).length := by
    have hlen_blk := length_zBlkWord_le w₀ z i
    have hp := length_encProd (enc₁ := encBlk eP) (enc₂ := encProd encBits encBits) (q, (u', v'))
    have hp2 := length_encProd (enc₁ := encBits) (enc₂ := encBits) (u', v')
    dsimp only [encBits_apply] at hp hp2
    rw [← hq] at hp
    have hlen_in : (encProd (encBlk eP) (encProd encBits encBits) (q, (u', v'))).length + 1 ≤
        (30 + 8 * w₀.length) * (z.length + u'.length + v'.length + 1) := by nlinarith
    have hk_clk : c_M * (30 + 8 * w₀.length) ≤ 2 ^ k_clk :=
      le_trans (by omega) (Nat.lt_two_pow_self (n := k_clk)).le
    rw [length_repeatPow2]
    simp only [List.length_cons, List.length_append]
    calc c_M * ((encProd (encBlk eP) (encProd encBits encBits) (q, (u', v'))).length + 1)
        ≤ c_M * ((30 + 8 * w₀.length) * (z.length + u'.length + v'.length + 1)) :=
          Nat.mul_le_mul_left c_M hlen_in
      _ = (c_M * (30 + 8 * w₀.length)) * (z.length + (u'.length + v'.length) + 1) := by ring
      _ ≤ 2 ^ k_clk * (z.length + (u'.length + v'.length) + 1) := Nat.mul_le_mul_right _ hk_clk
  simpa only [MultiTapePTM.runClosedCoins_ofDeterministic] using
    ((hM_blk (q, (u', v'))).runFrom_of_le hclk_ge).2

private lemma half_bounds_of_tau_dom {c_in C_τ L ulen τ_val τ_a : ℕ}
    (hL : ((2 * c_in + 4) * (C_τ + 1) + 2 * c_in + 8) * τ_a +
      ((2 * c_in + 4) * (C_τ + 1) + 2 * c_in + 8) ≤ L)
    (hdom : 2 * ulen + 1 + τ_val ≤ C_τ * τ_a + C_τ) :
    2 * (2 * ulen + 1) ≤ L ∧ 2 * (c_in * τ_val + c_in) ≤ L := by
  have h1 : (2 * c_in + 4) * (C_τ * τ_a + C_τ) + 2 * c_in ≤ L := by nlinarith
  have h2 := Nat.mul_le_mul_left (2 * c_in + 4) hdom
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Block-language amplification into `Σ₂TIME`.**
Given a `Σ₂TIME(powRootFloor D_Z F_Z (N + 1) + 1)` verifier for `(BlockLang ...)ᶜ` and a global
`Σ₂TIME(n) ⊆ TISP(t_s2, s_s2)` assumption, any language decided by an honest chain of `BlockLang`
transitions whose witness length `|u|` satisfies `|u| ^ I_den ≤ C_I * (n + 1) ^ I_num` belongs to
`Σ₂TIME(τ)` whenever `2 * |u| + 1 + τ_in (|frame (eP (P a)) ++ u|) ≤ O(τ n)`. -/
theorem mem_SigmaTwoTIME_of_blockLang {α π : Type} {enc : α ↪ List Bool}
    {eP : π ↪ List Bool} {A : Set α} {d : Desc} {P : α → π} {look : π × ℕ → Option ℕ}
    {capP : π → ℕ} {acceptOut : List ℕ} {A_pow B_pow K_log D_Z F_Z C_Z I_num I_den C_I : ℕ}
    {t_s2 s_s2 τ : ℕ → ℕ}
    (hP : ComputableInO P enc eP (fun a => (enc a).length) (fun a => (enc a).length))
    (hDZ : 0 < D_Z) (hFZ : 0 < F_Z) (hIden : 0 < I_den)
    (hBlk : (BlockLang eP d look capP A_pow B_pow K_log)ᶜ ∈
      SigmaTwoTIME (encBlk eP) (fun N => powRootFloor D_Z F_Z (N + 1) + 1))
    (hS2 : SigmaTwoTIME encBits id ⊆ TISP encBits t_s2 s_s2)
    (hτ_dom : ∃ C_τ : ℕ, ∀ (a : α) (u : List Bool),
      u.length ^ I_den ≤ C_I * ((enc a).length + 1) ^ I_num →
      2 * u.length + 1 +
        ((2 * (eP (P a)).length + 1 + u.length) +
          s_s2 (2 * (eP (P a)).length + 1 + u.length) +
          (Nat.sqrt ((t_s2 (2 * (eP (P a)).length + 1 + u.length) + 1) *
            (s_s2 (2 * (eP (P a)).length + 1 + u.length) +
              (2 * (eP (P a)).length + 1 + u.length).size + 2)) + 1) *
            ((t_s2 (2 * (eP (P a)).length + 1 + u.length)).size + 1)) ≤
        C_τ * τ (enc a).length + C_τ)
    (hsound : ∀ a bw m,
      ((lookStep d look (P a))^[m * ofBits bw] (init d, [])).2 = acceptOut → a ∈ A)
    (hcomplete : ∀ a ∈ A, ∃ (bw pad tail : List Bool) (m : ℕ),
      let step := (lookStep d look (P a))^[ofBits bw]
      let ws := (List.range m).map
        (fun i => eCfgOut (step^[i + 1] (init d, [])))
      let u := delimit bw ++ (delimit pad ++ (delimit (encList encBits ws) ++ tail))
      let z := delimit (eP (P a)) ++ u
      (step^[m] (init d, [])).2 = acceptOut ∧
      u.length ^ I_den ≤ C_I * ((enc a).length + 1) ^ I_num ∧
      (∀ i < m,
        let q : BlockQuery π := ⟨P a, step^[i] (init d, []),
          eCfgOut (step^[i + 1] (init d, [])), bw, pad⟩
        (encBlk eP q).length ^ D_Z ≤ C_Z * (z.length + 1) ^ F_Z ∧
        q ∈ BlockLang eP d look capP A_pow B_pow K_log)) :
    A ∈ SigmaTwoTIME enc τ := by
  obtain ⟨V_blk, c_blk, hV_blk, hc_blk⟩ := mem_SigmaTwoTIME_iff.mp hBlk
  obtain ⟨c_M, ⟨k_M, Q_M, _, M_blk, hM_blk⟩, -⟩ := hV_blk
  let w₀ : List Bool := eCfgOut (init d, [])
  let rBlk : List Bool × List Bool → List Bool := fun p =>
    (MultiTapePTM.ofDeterministic M_blk).runClosedCoins p.1 p.2
  have hrBlk : ComputableInO rBlk (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
    (MultiTapePTM.computableInDegree_runClosedCoins (MultiTapePTM.ofDeterministic M_blk)).inO_one
  let K_m : ℕ := c_blk * (2 ^ D_Z * (C_Z + 1) + 1)
  let L_fixed (z : List Bool) : ℕ := K_m * (z.length + 1) + c_blk
  let k_clk : ℕ := c_M * (30 + 8 * w₀.length) + 30
  have hrBlk_eq (z u' v' : List Bool) (i : ℕ) (q : BlockQuery π)
      (hq : zBlkWord w₀ z i = encBlk eP q) :
      rBlk (repeatPow2 k_clk (true :: (z ++ (u' ++ v'))),
        delimit (zBlkWord w₀ z i) ++ (delimit u' ++ v')) = encBool (V_blk (q, (u', v'))) :=
    rBlk_eval_eq_of_zBlkWord hM_blk w₀ z u' v' i q hq
  let InnerCompl : Set (List Bool) :=
    {z | ∃ i ≤ z.length, ∃ u' : List Bool, u'.length = L_fixed z ∧
      ∀ v' : List Bool, v'.length = L_fixed z →
        icCore w₀ acceptOut D_Z F_Z C_Z k_clk rBlk z i u' v' = true}
  let τ_in (m : ℕ) : ℕ :=
    m + s_s2 m + (Nat.sqrt ((t_s2 m + 1) * (s_s2 m + m.size + 2)) + 1) * ((t_s2 m).size + 1)
  have hInner : InnerComplᶜ ∈ SigmaTwoTIME encBits τ_in :=
    TISP_subset_SigmaTwoTIME_windowed_sublinear ⟨1, fun _ => by dsimp only [τ_in]; omega⟩
      (compl_mem_TISP (hS2 (innerCompl_mem_SigmaTwoTIME w₀ acceptOut hDZ rBlk hrBlk)))
  obtain ⟨V_in, c_in, hV_in, hc_in⟩ := mem_SigmaTwoTIME_iff.mp hInner
  obtain ⟨C_τ, hC_τ⟩ := hτ_dom
  let V_out (x : α × (List Bool × List Bool)) : Bool :=
    let u := undelimit x.2.1
    let w₁ := dropDelimited x.2.1
    decide (u.length ^ I_den ≤ C_I * ((enc x.1).length + 1) ^ I_num) &&
      (x.2.1.drop (w₁.length + w₁.length)).isEmpty &&
      (w₁.drop x.2.2.length).isEmpty &&
      V_in (delimit (eP (P x.1)) ++ u, (w₁, x.2.2.take w₁.length))
  let c_out : ℕ := (2 * c_in + 4) * (C_τ + 1) + 2 * c_in + 8
  refine mem_SigmaTwoTIME_iff.mpr
    ⟨V_out, c_out, outVerifier_inO (I_num := I_num) (C_I := C_I) hP hIden hV_in, fun a L hL => ?_⟩
  have hLf_of_sz (z : List Bool) (N : ℕ) (hsz : N ^ D_Z ≤ C_Z * (z.length + 1) ^ F_Z) :
      c_blk * (powRootFloor D_Z F_Z (N + 1) + 1) + c_blk ≤ L_fixed z := by
    have h1 := Nat.mul_le_mul_left c_blk (powRootFloor_le_of_pow_le hFZ hsz)
    dsimp only [L_fixed, K_m]
    nlinarith only [h1]
  constructor
  · intro ha
    obtain ⟨bw, pad, tail, m, hacc, hu_bd, hblks⟩ := hcomplete a ha
    let step := (lookStep d look (P a))^[ofBits bw]
    let ws := (List.range m).map (fun i => eCfgOut (step^[i + 1] (init d, [])))
    let u := delimit bw ++ (delimit pad ++ (delimit (encList encBits ws) ++ tail))
    let z := delimit (eP (P a)) ++ u
    have hz_mem := honest_chain_notMem_innerCompl hc_blk hrBlk_eq hLf_of_sz hacc hblks
    obtain ⟨hL1, hL2⟩ := half_bounds_of_tau_dom hL (hC_τ a u hu_bd)
    let L_in : ℕ := L - (2 * u.length + 1)
    have hLin_ge : c_in * τ_in (encBits z).length + c_in ≤ L_in := by
      simp only [encBits_apply, z, List.length_append, length_delimit, τ_in]
      omega
    obtain ⟨w₁, hw₁_len, hw₁_ok⟩ := (hc_in z L_in hLin_ge).mp hz_mem
    refine ⟨delimit u ++ w₁,
      by simp only [List.length_append, length_delimit, hw₁_len, L_in]; omega, fun V hV => ?_⟩
    have hg2 : ((delimit u ++ w₁).drop (w₁.length + w₁.length)).isEmpty = true := by
      rw [List.isEmpty_iff, List.drop_eq_nil_iff, List.length_append, length_delimit, hw₁_len]
      omega
    have hg3 : (w₁.drop V.length).isEmpty = true := by
      rw [List.isEmpty_iff, List.drop_eq_nil_iff, hw₁_len, hV]
      omega
    have hvin := hw₁_ok (V.take w₁.length) (by rw [List.length_take, hV, hw₁_len]; omega)
    dsimp only [V_out]
    rw [undelimit_delimit_append, dropDelimited_delimit_append, decide_eq_true hu_bd, hg2, hg3]
    simpa only [Bool.and_self, Bool.true_and] using hvin
  · rintro ⟨U, hU, hV⟩
    let u := undelimit U
    let w₁ := dropDelimited U
    let z := delimit (eP (P a)) ++ u
    have hbase := hV (List.replicate L false) List.length_replicate
    simp only [V_out, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
      List.drop_eq_nil_iff] at hbase
    have hU_2w₁ : L ≤ w₁.length + w₁.length := hU ▸ hbase.1.1.2
    have hw₁_le_L : w₁.length ≤ L := hU ▸ length_dropDelimited_le U
    obtain ⟨-, hL2⟩ := half_bounds_of_tau_dom hL (hC_τ a u hbase.1.1.1)
    have hw₁_ge : c_in * τ_in (encBits z).length + c_in ≤ w₁.length := by
      simp only [encBits_apply, z, List.length_append, length_delimit, τ_in]
      omega
    have hz_mem : z ∈ InnerComplᶜ := by
      rw [hc_in z w₁.length hw₁_ge]
      refine ⟨w₁, rfl, fun w₂ hw₂ => ?_⟩
      let V : List Bool := w₂ ++ List.replicate (L - w₁.length) false
      have hok := hV V (by simp only [V, List.length_append, List.length_replicate, hw₂]; omega)
      simp only [V_out, Bool.and_eq_true] at hok
      have hok2 : V_in (z, (w₁, V.take w₁.length)) = true := hok.2
      rwa [show V.take w₁.length = w₂ from List.take_left' hw₂] at hok2
    obtain ⟨bw, m, hacc⟩ := sound_chain_of_notMem_innerCompl hc_blk hrBlk_eq hLf_of_sz hz_mem
    exact hsound a bw m hacc

/-! ### Part 3: Shared universal-configuration bounds and virtual-padding bit oracle -/

/-- Encoded configuration, tape-count, input-position, and output-length bounds along any honest
run of a `MultiTapeTM` deciding a Boolean predicate in space `s`. -/
theorem honest_cfg_bounds {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (M : MultiTapeTM k Bool State) {y : List Bool} {b : Bool} {T s : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T s) (j : ℕ) :
    let d := desc eS eBit M
    let c := (stepOut d (y.map eBit))^[j] (init d, [])
    (eCfgOut c).length ≤
        (26 * descLen d + 84) * (s + (encNat y.length).length + 2) ∧
      c.1.workTapes.length ≤ descLen d ∧
      c.1.inputPos ≤ y.length + 1 ∧
      c.2.length ≤ 1 := by
  set d := desc eS eBit M
  set c := (stepOut d (y.map eBit))^[j] (init d, [])
  have hsim := simulate_desc eS eBit M y j
  have hinv := inv_iterate d (y.map eBit) j
  have hout : c.2 = (M.runFrom (M.initCfg y) j).output.map eBit := congrArg Prod.fst hsim
  have hout_len : c.2.length ≤ 1 := by
    rw [hout, List.length_map]
    simpa using (ComputesInTimeAndSpace.output_runFrom_prefix hM j).length_le
  have hcfg : (eCfg c.1).length ≤ (12 * descLen d + 40) * (s + (encNat y.length).length + 2) := by
    have hc := length_eCfg_le_space d (y.map eBit) j
    have hσ : simSpace d (y.map eBit) j ≤ s :=
      (simSpace_desc eS eBit M y j).trans_le (space_le_of_runsInSpace hM.2.2 j)
    have hE := length_encNat_add_le y.length 1
    have hk := tapes_le d
    simp only [List.length_map] at hc
    change (eCfg (run d (y.map eBit) j)).length ≤ _
    nlinarith
  have hlist : (encList encUnary c.2).length ≤ 2 * descLen d + 1 := by
    have h := length_encList_le encUnary c.2 (b := descLen d) fun o ho => by
      simpa only [encUnary_apply, List.length_replicate] using hinv.2.2 o ho
    have : c.2.length * (2 * descLen d + 1) ≤ 1 * (2 * descLen d + 1) :=
      Nat.mul_le_mul_right _ hout_len
    omega
  refine ⟨?_, hinv.1.tapes, by simpa using hinv.1.inputPos, hout_len⟩
  simp only [eCfgOut, length_encProd]
  nlinarith

/-- Plain-input oracle `look (x, pos) = inputSymbol (x.map eBit) pos` on `List Bool`. -/
theorem inputSymbol_bits_inO :
    ComputableInO (fun p : List Bool × ℕ => inputSymbol (p.1.map eBit) p.2)
      (encProd encBits encNat) eSym
      (fun p => ((p.1.length + 1) * ((encNat p.2).length + 1) ^ 2 +
        (encProd encBits encNat p).length))
      (fun p => (encProd encBits encNat p).length) := by
  have h1 := computableInO_map_eBit.comp_linear (ComputableInO.fst encBits encNat)
  have h2 := ComputableInO.snd encBits encNat
  refine (inputSymbol_stream_inO.comp (h1.prod h2)).mono 16 (fun p => ?_) (fun p => ?_)
  · have hmap : (encList encUnary (p.1.map eBit)).length ≤ 3 * p.1.length :=
      length_encList_map_eBit_le p.1
    have hpair : (encProd (encList encUnary) encNat (p.1.map eBit, p.2)).length ≤
        6 * p.1.length + 1 + (encNat p.2).length := by
      have hp := length_encProd (enc₁ := encList encUnary) (enc₂ := encNat) (p.1.map eBit, p.2)
      dsimp only at hp; omega
    have hp0 := length_encProd (enc₁ := encBits) (enc₂ := encNat) p
    dsimp only [Function.comp_apply, encBits_apply] at hp0 ⊢
    have hsq : 1 ≤ ((encNat p.2).length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hle : p.1.length + 1 ≤ (p.1.length + 1) * ((encNat p.2).length + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ hsq
    nlinarith
  · have hmap : (encList encUnary (p.1.map eBit)).length ≤ 3 * p.1.length :=
      length_encList_map_eBit_le p.1
    have hp := length_encProd (enc₁ := encList encUnary) (enc₂ := encNat) (p.1.map eBit, p.2)
    have hp0 := length_encProd (enc₁ := encBits) (enc₂ := encNat) p
    dsimp only [Function.comp_apply, encBits_apply] at hp hp0 ⊢
    omega

/-- Parameter `(frame y, (|frame y|, |frame y| + padLen))` for a virtually padded bitstring. -/
abbrev VPadBits := List Bool × (ℕ × ℕ)

/-- Binary encoding of `VPadBits`. -/
abbrev encVPadBits : VPadBits ↪ List Bool :=
  encProd encBits (encProd encNat encNat)

/-- Virtual input oracle for `frame y ++ List.replicate padLen false`. -/
@[expose] def vPadBitsLook : VPadBits × ℕ → Option ℕ
  | ((fy, flen, totLen), pos) =>
    if decide (pos ≤ flen) then
      inputSymbol (fy.map eBit) pos
    else if decide (pos ≤ totLen) then
      some (eBit false)
    else
      none

theorem vPadBitsLook_eq_inputSymbol (y : List Bool) (padLen pos : ℕ) :
    vPadBitsLook ((delimit y, ((delimit y).length, (delimit y).length + padLen)), pos) =
      inputSymbol ((delimit y ++ List.replicate padLen false).map eBit) pos := by
  dsimp only [vPadBitsLook, inputSymbol]
  simp only [List.map_append, List.map_replicate]
  by_cases hq0 : pos = 0
  · subst hq0; simp
  · simp only [hq0, ↓reduceIte]
    rw [List.drop_append]
    by_cases hle1 : pos ≤ (delimit y).length
    · simp only [hle1, decide_true, ↓reduceIte]
      have hne : ((delimit y).map eBit).drop (pos - 1) ≠ [] := by
        rw [ne_eq, List.drop_eq_nil_iff, List.length_map]; omega
      rw [List.head?_append_of_ne_nil _ hne]
    · simp only [hle1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnil : ((delimit y).map eBit).drop (pos - 1) = [] := by
        rw [List.drop_eq_nil_iff, List.length_map]; omega
      rw [hnil, List.nil_append, List.drop_replicate]
      by_cases hle2 : pos ≤ (delimit y).length + padLen
      · simp only [hle2, decide_true, ↓reduceIte]
        have hpos : 0 < padLen - (pos - 1 - ((delimit y).map eBit).length) := by
          simp only [List.length_map]; omega
        cases hrem : padLen - (pos - 1 - ((delimit y).map eBit).length) with
        | zero => omega
        | succ m => rfl
      · simp only [hle2, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hzero : padLen - (pos - 1 - ((delimit y).map eBit).length) = 0 := by
          simp only [List.length_map]; omega
        rw [hzero]; rfl

theorem vPadBitsLook_sym_le (p : VPadBits) (pos : ℕ) :
    (eSym (vPadBitsLook (p, pos))).length ≤ 2 := by
  rcases p with ⟨fy, flen, totLen⟩
  dsimp only [vPadBitsLook]
  split_ifs
  · exact length_eSym_inputSymbol_le fy pos
  · simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]; decide
  · simp

theorem vPadBitsLook_inO :
    ComputableInO vPadBitsLook (encProd encVPadBits encNat) eSym
      (fun x => (x.1.1.length + 1) * ((encNat x.2).length + 1) ^ 2 +
        (encProd encVPadBits encNat x).length)
      (fun x => (encProd encVPadBits encNat x).length) := by
  have hle_of {f : VPadBits × ℕ → ℕ}
      (hf : ComputableInO f (encProd encVPadBits encNat) encNat
        (fun x => (encProd encVPadBits encNat x).length)
        (fun x => (encProd encVPadBits encNat x).length))
      (hf_len : ∀ x, (encNat (f x)).length ≤ (encProd encVPadBits encNat x).length) :
      ComputableInO (fun x : VPadBits × ℕ => decide (x.2 ≤ f x))
        (encProd encVPadBits encNat) encBool
        (fun x => (encProd encVPadBits encNat x).length)
        (fun x => (encProd encVPadBits encNat x).length) := by
    have hpair := (ComputableInO.snd encVPadBits encNat).prod hf
    refine ((ComputableInO.of_linear ComputableInDegree.natLe).comp_linear hpair).mono 8
      (fun x => ?_) (fun x => ?_) <;>
      · have hp := length_encProd (enc₁ := encNat) (enc₂ := encNat) (x.2, f x)
        have h1 : (encNat x.2).length ≤ (encProd encVPadBits encNat x).length := by
          have := length_encProd (enc₁ := encVPadBits) (enc₂ := encNat) x; omega
        have h2 := hf_len x
        dsimp only [Function.comp_apply] at hp ⊢
        omega
  have hle1 := hle_of ((ComputableInO.fst encVPadBits encNat).snd'.fst') fun x => by
    simp only [encVPadBits, length_encProd]; omega
  have hle2 := hle_of ((ComputableInO.fst encVPadBits encNat).snd'.snd') fun x => by
    simp only [encVPadBits, length_encProd]; omega
  have hsym : ComputableInO (fun x : VPadBits × ℕ => inputSymbol (x.1.1.map eBit) x.2)
      (encProd encVPadBits encNat) eSym
      (fun x => (x.1.1.length + 1) * ((encNat x.2).length + 1) ^ 2 +
        (encProd encVPadBits encNat x).length)
      (fun x => (encProd encVPadBits encNat x).length) := by
    have hpair := ((ComputableInO.fst encVPadBits encNat).fst').prod
      (ComputableInO.snd encVPadBits encNat)
    refine (inputSymbol_bits_inO.comp hpair).mono 8 (fun x => ?_) (fun x => ?_) <;>
      · have hp := length_encProd (enc₁ := encBits) (enc₂ := encNat) (x.1.1, x.2)
        have h1 : x.1.1.length ≤ (encProd encVPadBits encNat x).length := by
          simp only [encVPadBits, length_encProd, encBits_apply]; omega
        have h2 : (encNat x.2).length ≤ (encProd encVPadBits encNat x).length := by
          simp only [encVPadBits, length_encProd]; omega
        dsimp only [Function.comp_apply, encBits_apply] at hp ⊢
        omega
  have hconst0 := ComputableInO.const (encIn := encProd encVPadBits encNat) (encMid := eSym)
    (some (eBit false))
  have hconstN := ComputableInO.const (encIn := encProd encVPadBits encNat) (encMid := eSym)
    (none : Option ℕ)
  have hall := hle1.ite hsym (hle2.ite hconst0 hconstN)
  refine (hall.mono 8 (fun x => ?_) (fun x => ?_)).of_enc_eq fun _ => rfl <;>
    · split_ifs <;> omega

private theorem vPadBitsParam_inO (c k : ℕ) :
    ComputableInO
      (fun y : List Bool =>
        (delimit y, ((delimit y).length, (delimit y).length + (c * (y.length + 1) ^ k + c))))
      encBits encVPadBits (fun y => y.length) (fun y => y.length) := by
  have hid : ComputableInO (fun y : List Bool => y) encBits encBits
      (fun y => y.length) (fun y => y.length) :=
    (ComputableInO.of_eq (encIn := encBits) (encMid := encBits) fun _ => rfl).mono 1
      (fun _ => by simp only [encBits_apply]; omega)
      (fun _ => by simp only [encBits_apply]; omega)
  have hfr : ComputableInO delimit encBits encBits (fun y => y.length) (fun y => y.length) :=
    (ComputableInO.delimit' hid).mono 4 (fun _ => by omega) (fun _ => by omega)
  have hlen1 : ComputableInO (fun y : List Bool => (delimit y).length) encBits encNat
      (fun y => y.length) (fun y => y.length) := by
    have h2 : ComputableInPolyTime (fun n : ℕ => 2 * n + 1) encNat encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id')
        (ComputableInPolyTime.const 1)
    exact ((h2.nat_inO.comp ComputableInO.lengthNat).mono 4
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun y => by
      simp only [Function.comp_apply, length_delimit]
  have hlen2 : ComputableInO
      (fun y : List Bool => (delimit y).length + (c * (y.length + 1) ^ k + c)) encBits encNat
      (fun y => y.length) (fun y => y.length) :=
    (((computableInPolyTime_padTotalLen c k).nat_inO.comp ComputableInO.lengthNat).mono 4
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun y => by
      simp only [Function.comp_apply, length_delimit, Nat.add_assoc]
  exact (hfr.prod (hlen1.prod hlen2)).mono 4 (fun _ => by omega) (fun _ => by omega)

/-! ### Shared block-speedup core for alternation-trading time-space lower bounds -/

/-- Combine two power bounds `x ^ D ≤ C₀ * (y + 1) ^ E` and `(y + 1) ^ P ≤ C₁ * (z + 1) ^ Q`
with `E * Q ≤ P * D` into a linear bound `x ≤ (C₀ + 1) * (C₁ + 1) * (z + 1)`. -/
theorem le_mul_of_pow_le_of_pow_le {x y z C₀ C₁ D E P Q : ℕ}
    (hD : 0 < D) (hQ : 0 < Q)
    (hx : x ^ D ≤ C₀ * (y + 1) ^ E) (hz : (y + 1) ^ P ≤ C₁ * (z + 1) ^ Q) (hEP : E * Q ≤ P * D) :
    x ≤ (C₀ + 1) * (C₁ + 1) * (z + 1) := by
  have hDQ : 0 < D * Q := Nat.mul_pos hD hQ
  have hpow : x ^ (D * Q) ≤ ((C₀ + 1) * (C₁ + 1) * (z + 1)) ^ (D * Q) := by
    have h1 : x ^ (D * Q) ≤ (C₀ * (y + 1) ^ E) ^ Q := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hx Q
    have h2 : (y + 1) ^ (E * Q) ≤ (C₁ * (z + 1) ^ Q) ^ D := by
      calc (y + 1) ^ (E * Q) ≤ (y + 1) ^ (P * D) := Nat.pow_le_pow_right (Nat.succ_pos y) hEP
        _ = ((y + 1) ^ P) ^ D := pow_mul _ _ _
        _ ≤ (C₁ * (z + 1) ^ Q) ^ D := Nat.pow_le_pow_left hz D
    rw [mul_pow, ← pow_mul] at h1
    rw [mul_pow, ← pow_mul] at h2
    have hC0 : C₀ ^ Q ≤ (C₀ + 1) ^ (D * Q) :=
      (Nat.pow_le_pow_left (Nat.le_succ C₀) Q).trans
        (Nat.pow_le_pow_right (Nat.succ_pos C₀) (Nat.le_mul_of_pos_left Q hD))
    have hC1 : C₁ ^ D ≤ (C₁ + 1) ^ (D * Q) :=
      (Nat.pow_le_pow_left (Nat.le_succ C₁) D).trans
        (Nat.pow_le_pow_right (Nat.succ_pos C₁) (Nat.le_mul_of_pos_right D hQ))
    calc x ^ (D * Q) ≤ C₀ ^ Q * (y + 1) ^ (E * Q) := h1
      _ ≤ C₀ ^ Q * (C₁ ^ D * (z + 1) ^ (Q * D)) := Nat.mul_le_mul_left _ h2
      _ = (C₀ ^ Q * C₁ ^ D) * (z + 1) ^ (D * Q) := by rw [Nat.mul_comm Q D]; ring
      _ ≤ ((C₀ + 1) ^ (D * Q) * (C₁ + 1) ^ (D * Q)) * (z + 1) ^ (D * Q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hC0 hC1)
      _ = ((C₀ + 1) * (C₁ + 1) * (z + 1)) ^ (D * Q) := by rw [mul_pow, mul_pow]
  exact (Nat.pow_le_pow_iff_left hDQ.ne').mp hpow

/-- Power upper bound for `powRootFloor b a (n + 1) + 1`. -/
theorem powRootFloor_succ_pow_le {b a n : ℕ} (ha : 0 < a) :
    (powRootFloor b a (n + 1) + 1) ^ a ≤ 2 ^ a * 2 * (n + 1) ^ b := by
  have h1 := powRootFloor_pow_le (b := b) (n := n + 1) ha
  have h2 : 1 ^ a ≤ (n + 1) ^ b := by rw [one_pow]; exact Nat.one_le_pow _ _ (Nat.succ_pos n)
  calc (powRootFloor b a (n + 1) + 1) ^ a
      ≤ 2 ^ a * ((powRootFloor b a (n + 1)) ^ a + 1 ^ a) := add_pow_le_two_pow_mul _ _ _
    _ ≤ 2 ^ a * ((n + 1) ^ b + (n + 1) ^ b) := Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
    _ = 2 ^ a * 2 * (n + 1) ^ b := by ring

/-- Scale a power bound `x ^ D ≤ C * (y + 1) ^ E` to `(c * (x + 1)) ^ D`. -/
theorem scaled_succ_pow_le {x y c C D E : ℕ} (hx : x ^ D ≤ C * (y + 1) ^ E) :
    (c * (x + 1)) ^ D ≤ ((c * 2) ^ D * (C + 1)) * (y + 1) ^ E := by
  have h1 : 1 ^ D ≤ (y + 1) ^ E := by rw [one_pow]; exact Nat.one_le_pow _ _ (Nat.succ_pos y)
  calc (c * (x + 1)) ^ D = c ^ D * (x + 1) ^ D := mul_pow _ _ _
    _ ≤ c ^ D * (2 ^ D * (x ^ D + 1 ^ D)) :=
        Nat.mul_le_mul_left _ (add_pow_le_two_pow_mul _ _ _)
    _ ≤ c ^ D * (2 ^ D * (C * (y + 1) ^ E + (y + 1) ^ E)) := by gcongr
    _ = ((c * 2) ^ D * (C + 1)) * (y + 1) ^ E := by rw [mul_pow]; ring

/-- Shared power bound for the windowed-speedup
`(√((t + 1) * (m + s + 1)) + 1) * (log₂ ((t + 1) * (m + s + 1)) + 2)` term. -/
private lemma windowed_sqrt_term_pow_le {t s : ℕ → ℕ} {C D E F K : ℕ}
    (hD : 0 < D) (hDF : D ≤ F)
    (ht : ∀ m, t m ^ D ≤ C * (m + 1) ^ E) (hs : ∀ m, s m ^ D ≤ C * (m + 1) ^ F) :
    ∃ C_sq : ℕ, ∀ m : ℕ,
      ((Nat.sqrt ((t m + 1) * (m + s m + 1)) + 1) *
        (Nat.log 2 ((t m + 1) * (m + s m + 1)) + 2)) ^ (2 * K * D) ≤
        C_sq * (m + 1) ^ (K * (E + F) + 2) := by
  obtain ⟨C_log2, hC_log2⟩ := size_pow_le_const_mul (2 * K * D)
  have hlog_sz (m : ℕ) :
      Nat.log 2 ((t m + 1) * (m + s m + 1)) + 2 ≤
        (2 * (C + 2) ^ 2 + (E + F) + 3) * (m.size + 1) := by
    have ht_c : t m ≤ (C + 1) * (m + 1) ^ E :=
      le_of_pow_le_mul_pow hD ((ht m).trans (Nat.mul_le_mul_left C (Nat.le_self_pow hD.ne' _)))
    have hs_c : s m ≤ (C + 1) * (m + 1) ^ F :=
      le_of_pow_le_mul_pow hD ((hs m).trans (Nat.mul_le_mul_left C (Nat.le_self_pow hD.ne' _)))
    have h1 : t m + 1 ≤ (C + 2) * (m + 1) ^ E := by
      have : 1 ≤ (m + 1) ^ E := Nat.one_le_pow _ _ (Nat.succ_pos m)
      nlinarith
    have h2 : m + s m + 1 ≤ (C + 2) * (m + 1) ^ F := by
      have hmF : m + 1 ≤ (m + 1) ^ F :=
        Nat.le_self_pow (Nat.pos_iff_ne_zero.mp (le_trans hD hDF)) (m + 1)
      nlinarith
    have hmul : (t m + 1) * (m + s m + 1) ≤ (C + 2) ^ 2 * (m + 1) ^ (E + F) :=
      (Nat.mul_le_mul h1 h2).trans_eq (by rw [pow_add]; ring)
    have hlog_le : Nat.log 2 ((t m + 1) * (m + s m + 1)) ≤ ((t m + 1) * (m + s m + 1)).size := by
      rcases eq_or_ne ((t m + 1) * (m + s m + 1)) 0 with h0 | hne
      · simp [h0]
      · rw [Nat.size_eq_log_two_add_one hne]
        omega
    have hsz := (Nat.add_le_add_right
      (Nat.size_le_size (hmul.trans (Nat.le_add_right _ ((C + 2) ^ 2)))) 1).trans
      (size_mul_pow_add_le ((C + 2) ^ 2) (E + F) m)
    have hmsz : 1 ≤ m.size + 1 := Nat.succ_pos _
    nlinarith
  let C_t1 := 2 ^ (K * D) * (C ^ K + 1)
  let C_s1 := 2 ^ (K * D) * (C + 1) ^ K
  let C_ts := (2 * (C + 2) ^ 2 + (E + F) + 3) ^ (2 * K * D) * C_log2
  refine ⟨2 ^ (2 * K * D) * (C_t1 * C_s1 + 1) * C_ts, fun m => ?_⟩
  have ht1 : (t m + 1) ^ (K * D) ≤ C_t1 * (m + 1) ^ (K * E) := by
    have h1 : t m ^ (K * D) ≤ C ^ K * (m + 1) ^ (K * E) := by
      rw [Nat.mul_comm K D, pow_mul]
      exact (Nat.pow_le_pow_left (ht m) K).trans_eq
        (by rw [mul_pow, ← pow_mul, Nat.mul_comm E K])
    simpa only [one_mul, C_t1] using scaled_succ_pow_le (c := 1) h1
  have hs1 : (m + s m + 1) ^ (K * D) ≤ C_s1 * (m + 1) ^ (K * F) := by
    have hs_d : (m + s m + 1) ^ D ≤ 2 ^ D * (C + 1) * (m + 1) ^ F := by
      have hm_d := Nat.pow_le_pow_right (Nat.succ_pos m) hDF
      calc (m + s m + 1) ^ D = (s m + (m + 1)) ^ D := by ring_nf
        _ ≤ 2 ^ D * (s m ^ D + (m + 1) ^ D) := add_pow_le_two_pow_mul _ _ _
        _ ≤ 2 ^ D * (C * (m + 1) ^ F + (m + 1) ^ F) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add (hs m) hm_d)
        _ = 2 ^ D * (C + 1) * (m + 1) ^ F := by ring
    rw [Nat.mul_comm K D, pow_mul]
    exact (Nat.pow_le_pow_left hs_d K).trans_eq (by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm D K, Nat.mul_comm F K])
  have hts : (Nat.log 2 ((t m + 1) * (m + s m + 1)) + 2) ^ (2 * K * D) ≤ C_ts * (m + 1) :=
    ((Nat.pow_le_pow_left (hlog_sz m) _).trans_eq (mul_pow _ _ _)).trans
      ((Nat.mul_le_mul_left _ (hC_log2 m)).trans_eq (by dsimp only [C_ts]; ring))
  have h1 : Nat.sqrt ((t m + 1) * (m + s m + 1)) ^ (2 * K * D) ≤
      C_t1 * C_s1 * (m + 1) ^ (K * (E + F) + 1) := by
    have hsqrt_sq : Nat.sqrt ((t m + 1) * (m + s m + 1)) ^ 2 ≤ (t m + 1) * (m + s m + 1) := by
      simpa only [sq] using Nat.sqrt_le ((t m + 1) * (m + s m + 1))
    calc Nat.sqrt ((t m + 1) * (m + s m + 1)) ^ (2 * K * D)
        = (Nat.sqrt ((t m + 1) * (m + s m + 1)) ^ 2) ^ (K * D) := by
          rw [← pow_mul, Nat.mul_assoc]
      _ ≤ ((t m + 1) * (m + s m + 1)) ^ (K * D) := Nat.pow_le_pow_left hsqrt_sq _
      _ = (t m + 1) ^ (K * D) * (m + s m + 1) ^ (K * D) := mul_pow _ _ _
      _ ≤ (C_t1 * (m + 1) ^ (K * E)) * (C_s1 * (m + 1) ^ (K * F)) := Nat.mul_le_mul ht1 hs1
      _ ≤ (C_t1 * (m + 1) ^ (K * E)) * (C_s1 * (m + 1) ^ (K * F + 1)) :=
          Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ _)))
      _ = C_t1 * C_s1 * (m + 1) ^ (K * (E + F) + 1) := by
          rw [show K * (E + F) + 1 = K * E + (K * F + 1) by ring, pow_add]
          ring
  have hadd : (Nat.sqrt ((t m + 1) * (m + s m + 1)) + 1) ^ (2 * K * D) ≤
      2 ^ (2 * K * D) * (C_t1 * C_s1 + 1) * (m + 1) ^ (K * (E + F) + 1) := by
    simpa only [one_mul] using scaled_succ_pow_le (c := 1) h1
  calc _ = (Nat.sqrt ((t m + 1) * (m + s m + 1)) + 1) ^ (2 * K * D) *
          (Nat.log 2 ((t m + 1) * (m + s m + 1)) + 2) ^ (2 * K * D) := mul_pow _ _ _
    _ ≤ (2 ^ (2 * K * D) * (C_t1 * C_s1 + 1) * (m + 1) ^ (K * (E + F) + 1)) *
          (C_ts * (m + 1)) := Nat.mul_le_mul hadd hts
    _ = 2 ^ (2 * K * D) * (C_t1 * C_s1 + 1) * C_ts * (m + 1) ^ (K * (E + F) + 2) := by
        rw [pow_succ]
        ring

/-- Base case (`j = 0`) of iterated Fact B from `TISP_subset_SigmaTwoTIME_windowed`. -/
theorem TISP_subset_SigmaTwoTIME_windowed_rpow {α : Type} {enc : α ↪ List Bool}
    {t₀ s₀ τ : ℕ → ℕ} {C₀ C₁ D E F P Q : ℕ}
    (hD : 0 < D) (hQ : 0 < Q) (hDF : D ≤ F)
    (ht₀ : ∀ m, t₀ m ^ D ≤ C₀ * (m + 1) ^ E) (hs₀ : ∀ m, s₀ m ^ D ≤ C₀ * (m + 1) ^ F)
    (hτ : ∀ n, (n + 1) ^ P ≤ C₁ * (τ n + 1) ^ Q) (hFP : F * Q ≤ P * D)
    (hstrict : (E + F) * Q < 2 * P * D) :
    TISP enc t₀ s₀ ⊆ SigmaTwoTIME enc τ := by
  by_cases hPQ : P ≤ Q
  · have hQ_le_P : Q ≤ P := by
      have : D * Q ≤ P * D := (Nat.mul_le_mul_right Q hDF).trans hFP
      nlinarith
    have hPQ_eq : P = Q := le_antisymm hPQ hQ_le_P
    have hFD_eq : F = D := by
      have h1 : F * Q ≤ D * Q := by
        calc F * Q ≤ P * D := hFP
          _ = Q * D := by rw [hPQ_eq]
          _ = D * Q := Nat.mul_comm Q D
      nlinarith
    have hED_lt : E < D := by
      have h1 : (E + D) * Q < 2 * Q * D := by
        rw [hFD_eq] at hstrict
        rw [hPQ_eq] at hstrict
        exact hstrict
      nlinarith
    have ht_le (m : ℕ) : t₀ m ≤ (C₀ + 1) * (C₁ + 1) * (τ m + 1) := by
      have h1 : t₀ m ^ D ≤ C₀ * (m + 1) ^ D :=
        (ht₀ m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m) hED_lt.le))
      have h2 : t₀ m ≤ (C₀ + 1) * (m + 1) := le_of_pow_le_mul_pow hD h1
      have h3 : (m + 1) ^ Q ≤ C₁ * (τ m + 1) ^ Q := by rw [hPQ_eq] at hτ; exact hτ m
      have h4 : m + 1 ≤ (C₁ + 1) * (τ m + 1) := le_of_pow_le_mul_pow hQ h3
      calc t₀ m ≤ (C₀ + 1) * (m + 1) := h2
        _ ≤ (C₀ + 1) * ((C₁ + 1) * (τ m + 1)) := Nat.mul_le_mul_left _ h4
        _ = (C₀ + 1) * (C₁ + 1) * (τ m + 1) := by ring
    exact TISP_subset_DTIME.trans
      (DTIME_subset_NTIME.trans
        (NTIME_subset_SigmaTwoTIME.trans
          (SigmaTwoTIME_mono_of_le_mul_add (C := (C₀ + 1) * (C₁ + 1)) fun m => by
            simpa only [Nat.mul_add, mul_one] using ht_le m)))
  · have hQP_lt : Q + 1 ≤ P := by omega
    let K := 4 * Q + 4
    obtain ⟨C_sz_q, hC_sz_q⟩ := size_pow_le_const_mul Q
    have hmlog_le (m : ℕ) : (m + 1) * (m.size + 1) ≤ (C_sz_q * C₁ + 1) * (τ m + 1) := by
      have h1 : ((m + 1) * (m.size + 1)) ^ Q ≤ C_sz_q * C₁ * (τ m + 1) ^ Q := by
        calc ((m + 1) * (m.size + 1)) ^ Q
            = (m + 1) ^ Q * (m.size + 1) ^ Q := mul_pow _ _ _
          _ ≤ (m + 1) ^ Q * (C_sz_q * (m + 1)) := Nat.mul_le_mul_left _ (hC_sz_q m)
          _ = C_sz_q * (m + 1) ^ (Q + 1) := by rw [pow_succ]; ring
          _ ≤ C_sz_q * (m + 1) ^ P :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m) hQP_lt)
          _ ≤ C_sz_q * (C₁ * (τ m + 1) ^ Q) := Nat.mul_le_mul_left _ (hτ m)
          _ = C_sz_q * C₁ * (τ m + 1) ^ Q := by ring
      exact le_of_pow_le_mul_pow hQ h1
    have hs_le (m : ℕ) : s₀ m ≤ (C₀ + 1) * (C₁ + 1) * (τ m + 1) :=
      le_mul_of_pow_le_of_pow_le hD hQ (hs₀ m) (hτ m) hFP
    obtain ⟨C_sq, hsq1⟩ := windowed_sqrt_term_pow_le (K := K) hD hDF ht₀ hs₀
    have hexp : (K * (E + F) + 2) * Q ≤ P * (2 * K * D) := by
      have hgap : (E + F) * Q + 1 ≤ 2 * P * D := hstrict
      have h1 := Nat.mul_le_mul_left K hgap
      have h2 : 2 * Q ≤ K := by dsimp only [K]; omega
      nlinarith
    have hsq_le (m : ℕ) :
        (Nat.sqrt ((t₀ m + 1) * (m + s₀ m + 1)) + 1) *
          (Nat.log 2 ((t₀ m + 1) * (m + s₀ m + 1)) + 2) ≤
          (C_sq + 1) * (C₁ + 1) * (τ m + 1) :=
      le_mul_of_pow_le_of_pow_le (by positivity : 0 < 2 * K * D) hQ (hsq1 m) (hτ m) hexp
    refine TISP_subset_SigmaTwoTIME_windowed
      ⟨(C_sz_q * C₁ + 1) + (C₀ + 1) * (C₁ + 1) + (C_sq + 1) * (C₁ + 1) + 2, fun m => ?_⟩
    have h1 := hmlog_le m; have h2 := hs_le m; have h3 := hsq_le m; nlinarith

/-- Shared lifting of `blockLang_compl_mem_TISP` through an arbitrary Fact-B-style `TISP ⊆ Σ₂TIME`
implication into `SigmaTwoTIME`. -/
private theorem blockLang_compl_mem_SigmaTwoTIME_core {π : Type} [Inhabited π] {eP : π ↪ List Bool}
    (d : Desc) {look : π × ℕ → Option ℕ} {TL SL : π × ℕ → ℕ} {capP : π → ℕ}
    {L_cap aJ bJ dJ mult A_pow B_pow K_cap D_Z F_Z I_den0 : ℕ}
    (hFactB : ∀ {t₀ s₀ τ₀ : ℕ → ℕ} {C₀ C₁ D₀ E₀ F₀ P₀ Q₀ : ℕ},
      0 < D₀ → 0 < Q₀ → D₀ ≤ F₀ →
      (∀ m, t₀ m ^ D₀ ≤ C₀ * (m + 1) ^ E₀) → (∀ m, s₀ m ^ D₀ ≤ C₀ * (m + 1) ^ F₀) →
      (∀ n, (n + 1) ^ P₀ ≤ C₁ * (τ₀ n + 1) ^ Q₀) → F₀ * Q₀ ≤ P₀ * D₀ →
      (aJ * E₀ + bJ * F₀) * Q₀ < dJ * P₀ * D₀ →
      TISP (encBlk eP) t₀ s₀ ⊆ SigmaTwoTIME (encBlk eP) τ₀)
    (hlook_inO : ComputableInO look (encProd eP encNat) eSym TL SL)
    (hcapP_inO : ComputableInO capP eP encNat (fun p => (eP p).length) (fun p => (eP p).length))
    (hsym_le : ∀ p pos, pos ≤ capP p → (eSym (look (p, pos))).length ≤ 2)
    (hTL_le : ∀ p pos, pos ≤ capP p →
      TL (p, pos) + SL (p, pos) ≤ L_cap * ((eP p).length + 1) * ((encNat (capP p)).length + 1) ^ 2)
    (hA_pos : 0 < A_pow) (hmult_pos : 0 < mult) (hIden0_pos : 0 < I_den0)
    (hFZ_eq : F_Z = mult * A_pow) (hFZ_lt_DZ : F_Z < D_Z)
    (hgap : mult * (aJ * (A_pow + B_pow) + bJ * A_pow) + I_den0 = dJ * D_Z) :
    (BlockLang eP d look capP A_pow B_pow K_cap)ᶜ ∈
      SigmaTwoTIME (encBlk eP) (fun N => powRootFloor D_Z F_Z (N + 1) + 1) := by
  have hFZ_pos : 0 < F_Z := hFZ_eq ▸ Nat.mul_pos hmult_pos hA_pos
  have hBlk_TISP := blockLang_compl_mem_TISP d hlook_inO hcapP_inO hsym_le hTL_le (B_pow := B_pow)
    (K_log := K_cap) hA_pos
  let L_log := 4 * (aJ + bJ + 1) * F_Z + 4
  have hLlog_pos : 0 < L_log := by
    dsimp only [L_log]
    omega
  let D_blk := L_log * A_pow
  let E_blk := L_log * (A_pow + B_pow) + 1
  let F_blk := L_log * A_pow + 1
  have hDblk_pos : 0 < D_blk := Nat.mul_pos hLlog_pos hA_pos
  obtain ⟨C_sz, hC_sz⟩ := size_pow_le_const_mul (2 * D_blk)
  have hS_blk (N : ℕ) : ((N + 1) * (N.size + 1) ^ 2) ^ D_blk ≤ C_sz * (N + 1) ^ F_blk := by
    calc ((N + 1) * (N.size + 1) ^ 2) ^ D_blk
        = (N + 1) ^ D_blk * (N.size + 1) ^ (2 * D_blk) := by rw [mul_pow, ← pow_mul]
      _ ≤ (N + 1) ^ D_blk * (C_sz * (N + 1)) := Nat.mul_le_mul_left _ (hC_sz N)
      _ = C_sz * (N + 1) ^ F_blk := by
          dsimp only [F_blk, D_blk]
          rw [pow_succ]
          ring
  have hT_blk (N : ℕ) :
      ((N + 1) * (N.size + 1) ^ 2 * (powRootFloor B_pow A_pow (N + 1) + 1)) ^ D_blk ≤
        (C_sz * 2 ^ D_blk * 2 ^ L_log) * (N + 1) ^ E_blk := by
    have hr_pow : (powRootFloor B_pow A_pow (N + 1) + 1) ^ D_blk ≤
        2 ^ D_blk * 2 ^ L_log * (N + 1) ^ (L_log * B_pow) := by
      dsimp only [D_blk]
      rw [Nat.mul_comm L_log A_pow, pow_mul]
      exact (Nat.pow_le_pow_left (powRootFloor_succ_pow_le hA_pos) L_log).trans_eq (by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm A_pow L_log,
          Nat.mul_comm B_pow L_log])
    calc ((N + 1) * (N.size + 1) ^ 2 * (powRootFloor B_pow A_pow (N + 1) + 1)) ^ D_blk
        = ((N + 1) * (N.size + 1) ^ 2) ^ D_blk *
            (powRootFloor B_pow A_pow (N + 1) + 1) ^ D_blk := mul_pow _ _ _
      _ ≤ (C_sz * (N + 1) ^ F_blk) * (2 ^ D_blk * 2 ^ L_log * (N + 1) ^ (L_log * B_pow)) :=
          Nat.mul_le_mul (hS_blk N) hr_pow
      _ = (C_sz * 2 ^ D_blk * 2 ^ L_log) * (N + 1) ^ (F_blk + L_log * B_pow) := by
          rw [pow_add]
          ring
      _ = (C_sz * 2 ^ D_blk * 2 ^ L_log) * (N + 1) ^ E_blk := by
          congr 2
          dsimp only [F_blk, E_blk]
          ring
  have hτ_blk (N : ℕ) : (N + 1) ^ D_Z ≤ 1 * ((powRootFloor D_Z F_Z (N + 1) + 1) + 1) ^ F_Z := by
    rw [one_mul]
    exact (lt_powRootFloor_succ_pow hFZ_pos).le.trans (Nat.pow_le_pow_left (Nat.le_succ _) F_Z)
  have hFP_blk : F_blk * F_Z ≤ D_Z * D_blk := by
    have h1 : L_log * F_Z + L_log ≤ L_log * D_Z := by
      have := Nat.mul_le_mul_left L_log (show F_Z + 1 ≤ D_Z from hFZ_lt_DZ)
      nlinarith
    have h2 : F_Z ≤ L_log := by
      dsimp only [L_log]
      nlinarith
    have hL : F_blk * F_Z = (L_log * F_Z) * A_pow + F_Z := by
      dsimp only [F_blk]
      ring
    have hR : D_Z * D_blk = (L_log * D_Z) * A_pow := by
      dsimp only [D_blk]
      ring
    rw [hL, hR]
    have h3 : (L_log * F_Z + L_log) * A_pow ≤ (L_log * D_Z) * A_pow :=
      Nat.mul_le_mul_right A_pow h1
    have h4 : (L_log * F_Z + L_log) * A_pow = (L_log * F_Z) * A_pow + L_log * A_pow := by ring
    have h5 : F_Z ≤ L_log * A_pow := h2.trans (Nat.le_mul_of_pos_right L_log hA_pos)
    omega
  have hstrict_blk : (aJ * E_blk + bJ * F_blk) * F_Z < dJ * D_Z * D_blk := by
    have h1 : (aJ * E_blk + bJ * F_blk) * F_Z =
        L_log * (mult * (aJ * (A_pow + B_pow) + bJ * A_pow)) * A_pow + (aJ + bJ) * F_Z := by
      dsimp only [E_blk, F_blk]
      rw [hFZ_eq]
      ring
    have h2 : dJ * D_Z * D_blk = L_log * (dJ * D_Z) * A_pow := by
      dsimp only [D_blk]
      ring
    rw [h1, h2, ← hgap]
    have h3 : L_log * (mult * (aJ * (A_pow + B_pow) + bJ * A_pow) + I_den0) * A_pow =
        L_log * (mult * (aJ * (A_pow + B_pow) + bJ * A_pow)) * A_pow +
          L_log * I_den0 * A_pow := by ring
    rw [h3]
    have h4 : (aJ + bJ) * F_Z < L_log := by
      have h1' : (aJ + bJ) * F_Z ≤ (aJ + bJ + 1) * F_Z := Nat.mul_le_mul_right F_Z (by omega)
      have h2' : 4 * (aJ + bJ + 1) * F_Z = 4 * ((aJ + bJ + 1) * F_Z) := by ring
      dsimp only [L_log]
      omega
    have h5 : L_log ≤ L_log * I_den0 * A_pow :=
      (Nat.le_mul_of_pos_right _ hIden0_pos).trans (Nat.le_mul_of_pos_right _ hA_pos)
    omega
  exact hFactB hDblk_pos hFZ_pos (by dsimp only [D_blk, F_blk]; omega)
    (C₀ := C_sz * 2 ^ D_blk * 2 ^ L_log + C_sz)
    (fun N => (hT_blk N).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (fun N => (hS_blk N).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    hτ_blk hFP_blk hstrict_blk hBlk_TISP

/-- Shared soundness bridge: if `lookStep` reaches output `[eBit true]` on `M` with exact oracle
`look`, then `a ∈ A`. -/
theorem oracle_soundness_of_desc {α π : Type} {A : Set α}
    {numTapes : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (M : MultiTapeTM numTapes Bool State) {ι : α → List Bool} {P_fn : α → π}
    {look : π × ℕ → Option ℕ} {T_a S_a : α → ℕ}
    (hlook_eq : ∀ a pos, pos ≤ (ι a).length + 1 →
      look (P_fn a, pos) = inputSymbol ((ι a).map eBit) pos)
    (hM : ∀ a, M.ComputesInTimeAndSpace (ι a) [indicator A a] (T_a a) (S_a a))
    (a : α) (steps : ℕ)
    (hout : ((lookStep (desc eS eBit M) look (P_fn a))^[steps]
      (init (desc eS eBit M), [])).2 = [eBit true]) :
    a ∈ A := by
  have hlook' : ∀ pos ≤ ((ι a).map eBit).length + 1,
      look (P_fn a, pos) = inputSymbol ((ι a).map eBit) pos := by
    simpa only [List.length_map] using hlook_eq a
  rw [lookStep_iterate_eq_stepOut (desc eS eBit M) look hlook' steps] at hout
  have hsim := simulate_desc eS eBit M (ι a) steps
  have hout_M : (M.runFrom (M.initCfg (ι a)) steps).output.map eBit = [eBit true] :=
    (congrArg Prod.fst hsim).symm.trans hout
  have hpre_map : [eBit true] <+: [indicator A a].map eBit := by
    rw [← hout_M]; exact (ComputesInTimeAndSpace.output_runFrom_prefix (hM a) steps).map eBit
  simp only [List.map_cons, List.map_nil] at hpre_map
  obtain ⟨_, hr_tail⟩ := hpre_map
  have hind_true : indicator A a = true := (eBit.injective (List.cons.inj hr_tail).1).symm
  by_contra hnot
  simp [indicator, hnot] at hind_true

/-- Shared per-configuration length and tape bound along an honest run of `M`. -/
private lemma honest_cfg_linear_bound {α π : Type} {enc : α ↪ List Bool} {A : Set α}
    {numTapes : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (M : MultiTapeTM numTapes Bool State) {ι : α → List Bool} {P_fn : α → π}
    {look : π × ℕ → Option ℕ} {capP : π → ℕ} {T_a S_a : α → ℕ} {K_cap C₀ D F : ℕ}
    (hlook_eq : ∀ a pos, pos ≤ (ι a).length + 1 →
      look (P_fn a, pos) = inputSymbol ((ι a).map eBit) pos)
    (hcapP_ge : ∀ a, (ι a).length + 1 ≤ capP (P_fn a))
    (hcapP_log : ∀ a, (encNat (capP (P_fn a))).length ≤ K_cap * ((enc a).length.size + 1))
    (hM : ∀ a, M.ComputesInTimeAndSpace (ι a) [indicator A a] (T_a a) (S_a a))
    (hD : 0 < D) (hDF : D ≤ F) (hS_a : ∀ a, (S_a a) ^ D ≤ C₀ * ((enc a).length + 1) ^ F)
    (a : α) (k : ℕ) :
    let d := desc eS eBit M
    let S_hon := powRootFloor F D ((enc a).length + 1) + 1
    let c := (lookStep d look (P_fn a))^[k] (init d, [])
    (eCfgOut c).length ≤ ((26 * descLen d + 84) * ((C₀ + 1) + K_cap + 4)) * S_hon ∧
      c.1.workTapes.length ≤ descLen d ∧ c.1.inputPos ≤ capP (P_fn a) ∧ c.2.length ≤ 1 := by
  set n := (enc a).length
  set S_hon := powRootFloor F D (n + 1) + 1
  have hShon_lb : (n + 1) ^ F < S_hon ^ D := lt_powRootFloor_succ_pow hD
  have hShon_ge : n + 1 ≤ S_hon :=
    (Nat.pow_le_pow_iff_left hD.ne').mp
      ((Nat.pow_le_pow_right (Nat.succ_pos n) hDF).trans hShon_lb.le)
  have hlook' : ∀ pos ≤ ((ι a).map eBit).length + 1,
      look (P_fn a, pos) = inputSymbol ((ι a).map eBit) pos := by
    simpa only [List.length_map] using hlook_eq a
  dsimp only
  rw [lookStep_iterate_eq_stepOut (desc eS eBit M) look hlook' k]
  obtain ⟨hl, ht, hp, ho⟩ := honest_cfg_bounds eS M (hM a) k
  have hSa_le : S_a a ≤ (C₀ + 1) * S_hon :=
    le_of_pow_le_mul_pow hD ((hS_a a).trans (Nat.mul_le_mul_left C₀ hShon_lb.le))
  have hι_sz : (encNat (ι a).length).length ≤ K_cap * (n.size + 1) :=
    (length_encNat_mono ((Nat.le_succ _).trans (hcapP_ge a))).trans (hcapP_log a)
  have hnsz : n.size + 1 ≤ S_hon := by
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n)); omega
  have hS1 : 1 ≤ S_hon := Nat.succ_pos _
  have hsum : S_a a + (encNat (ι a).length).length + 2 ≤ ((C₀ + 1) + K_cap + 4) * S_hon := by
    have h1 : K_cap * (n.size + 1) ≤ K_cap * S_hon := Nat.mul_le_mul_left K_cap hnsz
    have h2 : ((C₀ + 1) + K_cap + 4) * S_hon = (C₀ + 1) * S_hon + K_cap * S_hon + 4 * S_hon := by
      ring
    omega
  refine ⟨?_, ht, hp.trans (hcapP_ge a), ho⟩
  calc (eCfgOut ((stepOut (desc eS eBit M) ((ι a).map eBit))^[k]
          (init (desc eS eBit M), []))).length
      ≤ (26 * descLen (desc eS eBit M) + 84) * (S_a a + (encNat (ι a).length).length + 2) := hl
    _ ≤ (26 * descLen (desc eS eBit M) + 84) * (((C₀ + 1) + K_cap + 4) * S_hon) :=
        Nat.mul_le_mul_left _ hsum
    _ = ((26 * descLen (desc eS eBit M) + 84) * ((C₀ + 1) + K_cap + 4)) * S_hon := by ring

private lemma honestBlockChain_blockSize_bounds
    {n T C₀ D E F I_num I_den m_num B_pow C_cfg : ℕ}
    (hD : 0 < D) (hDF : D ≤ F) (hIden_pos : 0 < I_den) (hB_pow_pos : 0 < B_pow)
    (hm_num_eq : m_num + I_den * F = I_num * D)
    (hB_pow_eq : B_pow + I_num * D = E * I_den + F * I_den)
    (hT : T ^ D ≤ C₀ * (n + 1) ^ E) :
    let S_hon := powRootFloor F D (n + 1) + 1
    let m := powRootFloor m_num (I_den * D) (n + 1) + 1
    let b := T / m + 1
    let C_bm := 2 ^ (I_den * D) * (C₀ ^ I_den + 2 ^ (I_den * D) * 2)
    let C_pad := C_bm ^ F + C_cfg + 1
    n + 1 ≤ S_hon ∧ T ≤ m * b ∧ b ^ (F * I_den) ≤ (C_pad * S_hon) ^ B_pow ∧
      (Nat.bits b).length ≤ (2 * C_bm + B_pow + 10) * S_hon := by
  intro S_hon m b C_bm C_pad
  have hShon_lb : (n + 1) ^ F < S_hon ^ D := lt_powRootFloor_succ_pow hD
  have hShon_ge : n + 1 ≤ S_hon :=
    (Nat.pow_le_pow_iff_left hD.ne').mp
      ((Nat.pow_le_pow_right (Nat.succ_pos n) hDF).trans hShon_lb.le)
  have hm_lb : (n + 1) ^ m_num < m ^ (I_den * D) :=
    lt_powRootFloor_succ_pow (Nat.mul_pos hIden_pos hD)
  have hm_ub : m ^ (I_den * D) ≤ 2 ^ (I_den * D) * 2 * (n + 1) ^ m_num :=
    powRootFloor_succ_pow_le (Nat.mul_pos hIden_pos hD)
  have hbm_ge : T ≤ m * b := by
    have hdiv := Nat.div_add_mod T m
    have hmod : T % m < m := Nat.mod_lt T (Nat.succ_pos _)
    have hmul : m * (T / m + 1) = m * (T / m) + m := by ring
    dsimp only [b]
    omega
  have hb_pow_ID : b ^ (I_den * D) ≤ C_bm * (n + 1) ^ B_pow := by
    have hbm_le : b * m ≤ T + m := by
      have h1 : T / m * m ≤ T := Nat.div_mul_le_self T m
      have hmul : (T / m + 1) * m = T / m * m + m := by ring
      dsimp only [b]
      omega
    have hTa_pow : T ^ (I_den * D) ≤ C₀ ^ I_den * (n + 1) ^ (E * I_den) := by
      rw [Nat.mul_comm I_den D, pow_mul]
      exact (Nat.pow_le_pow_left hT _).trans_eq (by rw [mul_pow, ← pow_mul])
    have hcomm : I_den * F = F * I_den := Nat.mul_comm I_den F
    have hm_le_E : m ^ (I_den * D) ≤ 2 ^ (I_den * D) * 2 * (n + 1) ^ (E * I_den) :=
      hm_ub.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega : m_num ≤ E * I_den)))
    have hprod : b ^ (I_den * D) * m ^ (I_den * D) ≤
        C_bm * (n + 1) ^ B_pow * (n + 1) ^ m_num := by
      rw [← mul_pow]
      have hsum_exp : B_pow + m_num = E * I_den := by omega
      calc (b * m) ^ (I_den * D) ≤ (T + m) ^ (I_den * D) := Nat.pow_le_pow_left hbm_le _
        _ ≤ 2 ^ (I_den * D) * (T ^ (I_den * D) + m ^ (I_den * D)) := add_pow_le_two_pow_mul _ _ _
        _ ≤ 2 ^ (I_den * D) * (C₀ ^ I_den * (n + 1) ^ (E * I_den) +
              2 ^ (I_den * D) * 2 * (n + 1) ^ (E * I_den)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add hTa_pow hm_le_E)
        _ = C_bm * (n + 1) ^ (E * I_den) := by
            dsimp only [C_bm]
            ring
        _ = C_bm * (n + 1) ^ B_pow * (n + 1) ^ m_num := by
            rw [← hsum_exp, pow_add]
            ring
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hm_lb.le).trans hprod)
      (Nat.pow_pos (Nat.succ_pos n))
  have hb_step_le : b ^ (F * I_den) ≤ (C_pad * S_hon) ^ B_pow := by
    refine (Nat.pow_le_pow_iff_left hD.ne').mp ?_
    rw [← pow_mul, ← pow_mul, show F * I_den * D = (I_den * D) * F by ring, pow_mul,
      Nat.mul_comm B_pow D, mul_pow, pow_mul S_hon]
    have hC_ge : C_bm ^ F ≤ C_pad ^ (D * B_pow) :=
      (by dsimp only [C_pad]; omega : C_bm ^ F ≤ C_pad).trans
        (Nat.le_self_pow (Nat.mul_pos hD hB_pow_pos).ne' _)
    calc (b ^ (I_den * D)) ^ F ≤ (C_bm * (n + 1) ^ B_pow) ^ F := Nat.pow_le_pow_left hb_pow_ID F
      _ = C_bm ^ F * ((n + 1) ^ F) ^ B_pow := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm B_pow F, pow_mul]
      _ ≤ C_pad ^ (D * B_pow) * (S_hon ^ D) ^ B_pow :=
          Nat.mul_le_mul hC_ge (Nat.pow_le_pow_left hShon_lb.le B_pow)
  have hbw_len : (Nat.bits b).length ≤ (2 * C_bm + B_pow + 10) * S_hon := by
    have hb_le : b ≤ (C_bm + 1) * (n + 1) ^ B_pow :=
      le_of_pow_le_mul_pow (Nat.mul_pos hIden_pos hD)
        (hb_pow_ID.trans (Nat.mul_le_mul_left C_bm (Nat.le_self_pow
          (Nat.mul_pos hIden_pos hD).ne' _)))
    have hsz1 : b.size ≤ (2 * C_bm + B_pow + 10) * (n.size + 1) := by
      have h1 := Nat.size_le_size (hb_le.trans (Nat.le_add_right _ (C_bm + 1)))
      have h2 := size_mul_pow_add_le (C_bm + 1) B_pow n
      have hexp : (2 * C_bm + B_pow + 10) * (n.size + 1) =
          (2 * (C_bm + 1) + B_pow + 2) * (n.size + 1) + 6 * (n.size + 1) := by ring
      rw [hexp]
      omega
    have hnsz : n.size + 1 ≤ S_hon := by
      have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
      omega
    rw [show (Nat.bits b).length = b.size from Nat.size_eq_bits_len b]
    exact hsz1.trans (Nat.mul_le_mul_left _ hnsz)
  exact ⟨hShon_ge, hbm_ge, hb_step_le, hbw_len⟩

/-- Shared honest block-chain construction and bounds for alternation-trading lower bounds. -/
theorem honestBlockChain_spec {α π : Type} {enc : α ↪ List Bool} {eP : π ↪ List Bool}
    {A : Set α} {numTapes : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (M : MultiTapeTM numTapes Bool State) {ι : α → List Bool} {P_fn : α → π}
    {look : π × ℕ → Option ℕ} {capP : π → ℕ} {T_a S_a : α → ℕ}
    {C_P K_cap C₀ D E F I_num I_den m_num B_pow : ℕ}
    (hlook_eq : ∀ a pos, pos ≤ (ι a).length + 1 →
      look (P_fn a, pos) = inputSymbol ((ι a).map eBit) pos)
    (hcapP_ge : ∀ a, (ι a).length + 1 ≤ capP (P_fn a))
    (hcapP_log : ∀ a, (encNat (capP (P_fn a))).length ≤ K_cap * ((enc a).length.size + 1))
    (hM : ∀ a, M.ComputesInTimeAndSpace (ι a) [indicator A a] (T_a a) (S_a a))
    (hD : 0 < D) (hDF : D ≤ F) (hIden_pos : 0 < I_den) (hB_pow_pos : 0 < B_pow)
    (hm_num_eq : m_num + I_den * F = I_num * D)
    (hB_pow_eq : B_pow + I_num * D = E * I_den + F * I_den)
    (hT_a : ∀ a, (T_a a) ^ D ≤ C₀ * ((enc a).length + 1) ^ E)
    (hS_a : ∀ a, (S_a a) ^ D ≤ C₀ * ((enc a).length + 1) ^ F)
    (hP_len_S : ∀ a, (eP (P_fn a)).length ≤ C_P * (powRootFloor F D ((enc a).length + 1) + 1))
    (a : α) (ha : a ∈ A) :
    let d := desc eS eBit M
    let n := (enc a).length
    let S_hon := powRootFloor F D (n + 1) + 1
    let m := powRootFloor m_num (I_den * D) (n + 1) + 1
    let b := T_a a / m + 1
    let bw : List Bool := Nat.bits b
    let C_bm := 2 ^ (I_den * D) * (C₀ ^ I_den + 2 ^ (I_den * D) * 2)
    let C_cfg := (26 * descLen d + 84) * ((C₀ + 1) + K_cap + 4)
    let C_pad := C_bm ^ F + C_cfg + 1
    let C_u0 := 8 * C_cfg + 4 * C_pad + 4 * (2 * C_bm + B_pow + 10) + 32
    let C_blk_max := 2 * C_P + 4 * C_cfg + 2 * (2 * C_bm + B_pow + 10) + C_pad + 24
    let pad : List Bool := List.replicate (C_pad * S_hon) false
    let step := (lookStep d look (P_fn a))^[ofBits bw]
    let ws := (List.range m).map (fun i => eCfgOut (step^[i + 1] (init d, [])))
    (step^[m] (init d, [])).2 = [eBit true] ∧
    (delimit bw ++ (delimit pad ++ delimit (encList encBits ws))).length ≤ C_u0 * (m * S_hon) ∧
    ∀ i < m,
      let q_i : BlockQuery π :=
        ⟨P_fn a, step^[i] (init d, []), eCfgOut (step^[i + 1] (init d, [])), bw, pad⟩
      C_pad * S_hon ≤ (encBlk eP q_i).length ∧
      (encBlk eP q_i).length ≤ C_blk_max * S_hon ∧
      q_i ∈ BlockLang eP d look capP (F * I_den) B_pow K_cap := by
  intro d n S_hon m b bw C_bm C_cfg C_pad C_u0 C_blk_max pad step ws
  obtain ⟨hShon_ge, hbm_ge, hb_step_le, hbw_len⟩ :=
    honestBlockChain_blockSize_bounds (C_cfg := C_cfg) hD hDF hIden_pos hB_pow_pos hm_num_eq
      hB_pow_eq (hT_a a)
  change n + 1 ≤ S_hon at hShon_ge
  change bw.length ≤ (2 * C_bm + B_pow + 10) * S_hon at hbw_len
  have hbw_val : ofBits bw = b := Nat.foldr_bit_bits b
  have hlook' : ∀ pos ≤ ((ι a).map eBit).length + 1,
      look (P_fn a, pos) = inputSymbol ((ι a).map eBit) pos := by
    simpa only [List.length_map] using hlook_eq a
  have hstep_iter (k : ℕ) :
      step^[k] (init d, []) = (lookStep d look (P_fn a))^[k * b] (init d, []) := by
    dsimp only [step]
    rw [← Function.iterate_mul, hbw_val, Nat.mul_comm]
  have hcfg_le (k : ℕ) :=
    honest_cfg_linear_bound eS M hlook_eq hcapP_ge hcapP_log hM hD hDF hS_a a k
  have hws_len : (encList encBits ws).length ≤ m * (2 * (C_cfg * S_hon) + 1) := by
    have h := length_encList_le encBits ws (b := C_cfg * S_hon) fun w hw => by
      simp only [ws, List.mem_map, List.mem_range] at hw
      rcases hw with ⟨i, -, rfl⟩
      rw [hstep_iter (i + 1)]
      exact (hcfg_le ((i + 1) * b)).1
    simpa only [ws, List.length_map, List.length_range] using h
  refine ⟨?_, ?_, ?_⟩
  · have hout_eq : ((stepOut d ((ι a).map eBit))^[m * b] (init d, [])).2 =
        (M.runFrom (M.initCfg (ι a)) (m * b)).output.map eBit :=
      congrArg Prod.fst (simulate_desc eS eBit M (ι a) (m * b))
    rw [hstep_iter m, lookStep_iterate_eq_stepOut d look hlook' (m * b), hout_eq,
      ((hM a).runFrom_of_le hbm_ge).2]
    simp [indicator, ha]
  · have hS_mS : S_hon ≤ m * S_hon := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h1_mS : 1 ≤ m * S_hon := le_trans (Nat.succ_pos _) hS_mS
    have hws_mS : m * (2 * (C_cfg * S_hon) + 1) ≤ (2 * C_cfg + 1) * (m * S_hon) := by
      have : 1 ≤ S_hon := Nat.succ_pos _
      nlinarith
    simp only [List.length_append, length_delimit, pad, List.length_replicate]
    have hbw' := hbw_len.trans (Nat.mul_le_mul_left _ hS_mS)
    have hpad' : C_pad * S_hon ≤ C_pad * (m * S_hon) := Nat.mul_le_mul_left _ hS_mS
    dsimp only [C_u0]
    nlinarith only [hws_len, hws_mS, hbw', hpad', h1_mS]
  · intro i him
    let q_i : BlockQuery π :=
      ⟨P_fn a, step^[i] (init d, []), eCfgOut (step^[i + 1] (init d, [])), bw, pad⟩
    have hqi_len : (encBlk eP q_i).length =
        2 * (eP (P_fn a)).length + 1 +
          (2 * (eCfgOut (step^[i] (init d, []))).length + 1 +
            (2 * (eCfgOut (step^[i + 1] (init d, []))).length + 1 +
              (2 * bw.length + 1 + C_pad * S_hon))) := by
      simp only [encBlk_apply, q_i, length_encProd, encBits_apply, pad, List.length_replicate]
    have hqi_lb : C_pad * S_hon ≤ (encBlk eP q_i).length := by linarith only [hqi_len]
    have hqi_ub : (encBlk eP q_i).length ≤ C_blk_max * S_hon := by
      have h1 : (eP (P_fn a)).length ≤ C_P * S_hon := hP_len_S a
      have h2 : (eCfgOut (step^[i] (init d, []))).length ≤ C_cfg * S_hon :=
        hstep_iter i ▸ (hcfg_le (i * b)).1
      have h3 : (eCfgOut (step^[i + 1] (init d, []))).length ≤ C_cfg * S_hon :=
        hstep_iter (i + 1) ▸ (hcfg_le ((i + 1) * b)).1
      have hS1 : 1 ≤ S_hon := Nat.succ_pos _
      dsimp only [C_blk_max]
      nlinarith only [hqi_len, h1, h2, h3, hbw_len, hS1]
    refine ⟨hqi_lb, hqi_ub, mem_blockLang_of_honest (q := q_i) ?_ ?_ ?_ ?_⟩
    · change (ofBits bw) ^ (F * I_den) ≤ ((encBlk eP q_i).length + 1) ^ B_pow
      rw [hbw_val]
      exact hb_step_le.trans (Nat.pow_le_pow_left (hqi_lb.trans (Nat.le_succ _)) B_pow)
    · have hge_n : n ≤ (encBlk eP q_i).length := by
        have h3 : S_hon ≤ C_pad * S_hon := Nat.le_mul_of_pos_left _ (Nat.le_add_left 1 _)
        linarith only [hShon_ge, h3, hqi_lb]
      exact (hcapP_log a).trans (Nat.mul_le_mul_left K_cap (Nat.add_le_add_right
        (Nat.size_le_size hge_n) 1))
    · intro s_j _
      have hpad_ge : C_cfg * S_hon ≤ (encBlk eP q_i).length :=
        (Nat.mul_le_mul_right _ ((Nat.le_add_left C_cfg _).trans (Nat.le_succ _))).trans hqi_lb
      change let cj := (lookStep d look (P_fn a))^[s_j] (step^[i] (init d, []))
        (eCfgOut cj).length ≤ (encBlk eP q_i).length ∧
          cj.1.workTapes.length ≤ descLen d ∧ cj.1.inputPos ≤ capP (P_fn a) ∧ cj.2.length ≤ 1
      dsimp only
      rw [hstep_iter i, ← Function.iterate_add_apply]
      obtain ⟨hl, ht, hp, ho⟩ := hcfg_le (s_j + i * b)
      exact ⟨hl.trans hpad_ge, ht, hp, ho⟩
    · change eCfgOut (step^[i + 1] (init d, [])) =
        eCfgOut ((lookStep d look (P_fn a))^[ofBits bw] (step^[i] (init d, [])))
      rw [hstep_iter i, hstep_iter (i + 1), hbw_val, ← Function.iterate_add_apply]
      congr 2
      ring

/-- Linear-time length-plus-one cap oracle for plain bitstring inputs. -/
theorem bits_capP_inO :
    ComputableInO (fun x : List Bool => x.length + 1) encBits encNat
      (fun x => (encBits x).length) (fun x => (encBits x).length) :=
  ((ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear ComputableInO.lengthNat).mono 4
    (fun _ => by simp only [encBits_apply]; omega) (fun _ => by simp only [encBits_apply]; omega)

/-- Oracle time-plus-space envelope for `inputSymbol` on plain bitstring inputs. -/
theorem bits_inputSymbol_TL_le (x : List Bool) (pos : ℕ) (hpos : pos ≤ x.length + 1) :
    (x.length + 1) * ((encNat pos).length + 1) ^ 2 + (encProd encBits encNat (x, pos)).length +
      (encProd encBits encNat (x, pos)).length ≤
      16 * ((encBits x).length + 1) * ((encNat (x.length + 1)).length + 1) ^ 2 := by
  have hpos_len : (encNat pos).length ≤ (encNat (x.length + 1)).length := length_encNat_mono hpos
  have hp := length_encProd (enc₁ := encBits) (enc₂ := encNat) (x, pos)
  dsimp only [encBits_apply] at hp ⊢
  have h2 : ((encNat pos).length + 1) ^ 2 ≤ ((encNat (x.length + 1)).length + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h3 : (encNat (x.length + 1)).length + 1 ≤ ((encNat (x.length + 1)).length + 1) ^ 2 :=
    Nat.le_self_pow two_ne_zero _
  have h4 : 1 ≤ ((encNat (x.length + 1)).length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  nlinarith

/-- Linear-time cap oracle for virtually padded bitstring parameters `VPadBits`. -/
theorem vPadBits_capP_inO :
    ComputableInO (fun p : VPadBits => p.2.2 + 1) encVPadBits encNat
      (fun p => (encVPadBits p).length) (fun p => (encVPadBits p).length) :=
  ((ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear
    ((ComputableInO.snd encBits (encProd encNat encNat)).snd')).mono 4
    (fun _ => by dsimp only [encVPadBits]; omega) (fun _ => by dsimp only [encVPadBits]; omega)

/-- Oracle time-plus-space envelope for `vPadBitsLook` on `VPadBits`. -/
theorem vPadBits_TL_le (p : VPadBits) (pos : ℕ) :
    let (pref, (_, tot)) := p
    pos ≤ tot + 1 →
      (pref.length + 1) * ((encNat pos).length + 1) ^ 2 +
          (encProd encVPadBits encNat (p, pos)).length +
        (encProd encVPadBits encNat (p, pos)).length ≤
        16 * ((encVPadBits p).length + 1) * ((encNat (tot + 1)).length + 1) ^ 2 := by
  rcases p with ⟨pref, len, tot⟩
  intro hpos
  have hpos_len : (encNat pos).length ≤ (encNat (tot + 1)).length := length_encNat_mono hpos
  have hp := length_encProd (enc₁ := encVPadBits) (enc₂ := encNat) ((pref, (len, tot)), pos)
  have hp1 : pref.length ≤ (encVPadBits (pref, (len, tot))).length := by
    simp only [encVPadBits, length_encProd, encBits_apply]; omega
  dsimp only at hp ⊢
  have h2 : ((encNat pos).length + 1) ^ 2 ≤ ((encNat (tot + 1)).length + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h3 : (encNat (tot + 1)).length + 1 ≤ ((encNat (tot + 1)).length + 1) ^ 2 :=
    Nat.le_self_pow two_ne_zero _
  have h4 : 1 ≤ ((encNat (tot + 1)).length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  nlinarith

/-- Length, binary-size, and parameter-encoding bounds for polynomial virtual zero-padding. -/
theorem vPadBits_param_len_le {c k : ℕ} (hk : 1 ≤ k) (y : List Bool) :
    let padLen := c * (y.length + 1) ^ k + c
    let Kι := 2 * c + 3
    let D_sz := 2 * Kι + k + 2
    ((delimit y ++ List.replicate padLen false).length + 1 ≤ Kι * (y.length + 1) ^ k) ∧
    (((delimit y ++ List.replicate padLen false).length + 1).size + 1 ≤
      D_sz * (y.length.size + 1)) ∧
    (encVPadBits (delimit y, ((delimit y).length, (delimit y).length + padLen))).length ≤
      (16 + 32 * D_sz) * (y.length + 1) := by
  intro padLen Kι D_sz
  have hιLen : (delimit y ++ List.replicate padLen false).length = (delimit y).length + padLen := by
    simp only [List.length_append, List.length_replicate]
  have hι_le : (delimit y ++ List.replicate padLen false).length + 1 ≤ Kι * (y.length + 1) ^ k := by
    rw [hιLen, length_delimit]
    have h1 : y.length + 1 ≤ (y.length + 1) ^ k := Nat.le_self_pow (by omega) _
    have h2 : 1 ≤ (y.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [padLen, Kι]; nlinarith
  have hι_sz : ((delimit y ++ List.replicate padLen false).length + 1).size + 1 ≤
      D_sz * (y.length.size + 1) :=
    (Nat.add_le_add_right (Nat.size_le_size (hι_le.trans (Nat.le_add_right _ _))) 1).trans
      (size_mul_pow_add_le Kι k y.length)
  refine ⟨hι_le, hι_sz, ?_⟩
  have h1 : (encNat (delimit y).length).length ≤ (delimit y).length := by
    rw [length_encNat_eq_size]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 : (encNat ((delimit y).length + padLen)).length ≤ D_sz * (y.length.size + 1) := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size (by rw [← hιLen]; omega)).trans ((Nat.le_succ _).trans hι_sz)
  have hsz1 : y.length.size + 1 ≤ y.length + 1 := by
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := y.length)); omega
  simp only [encVPadBits, length_encProd, encBits_apply]
  have hfr := length_delimit y
  nlinarith

/-! ### Shared alternation-trading helpers -/

/-- Multiplying a unary natural number by a fixed constant `K` in linear time `O(n)`. -/
private theorem repeatUnary_inO (K : ℕ) :
    ComputableInO (fun n : ℕ => K * n) encUnary encUnary (fun n => n) (fun n => n) := by
  induction K with
  | zero =>
    exact ((ComputableInO.const (encIn := encUnary) (encMid := encUnary) 0).of_enc_eq
      (encC := encUnary) (g := fun n : ℕ => 0 * n) fun _ => congrArg encUnary (by simp)).mono 1
      (fun _ => by simp only [encUnary_apply, List.length_replicate]; omega)
      (fun _ => by simp only [encUnary_apply, List.length_replicate]; omega)
  | succ K ih =>
    have hid : ComputableInO (fun n : ℕ => n) encUnary encUnary (fun n => n) (fun n => n) :=
      (ComputableInO.of_eq (encIn := encUnary) (encMid := encUnary) fun _ => rfl).mono 1
        (fun _ => by simp only [encUnary_apply, List.length_replicate]; omega)
        (fun _ => by simp only [encUnary_apply, List.length_replicate]; omega)
    have hadd := hid.append ih (encOut := encUnary) (g := fun n => (K + 1) * n) fun n => by
      simp only [encUnary_apply, ← List.replicate_add]
      congr 1; ring
    exact hadd.mono 4 (fun _ => by omega) (fun _ => by omega)

/-- Checking `decide ((p.1 + a₁) ^ e₁ ≤ C * (p.2 + a₂) ^ e₂)` on binary numbers in time/space
`O(p.1 + p.2 + 1)` via `ComputableInPolyTime.natPair_inO`. -/
theorem binaryPowGuard_inO (a₁ e₁ C a₂ e₂ : ℕ) :
    ComputableInO (fun p : ℕ × ℕ => decide ((p.1 + a₁) ^ e₁ ≤ C * (p.2 + a₂) ^ e₂))
      (encProd encNat encNat) encBool (fun p => p.1 + p.2) (fun p => p.1 + p.2) := by
  have hle_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encProd encNat encNat) encBool :=
    (ComputableInO.of_linear ComputableInDegree.natLe).computableInPolyTime .self .self
  have hL : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 + a₁) ^ e₁)
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_pow'
      (ComputableInPolyTime.binary_add' (.fst encNat encNat) (.const a₁)) (.const e₁)
  have hR : ComputableInPolyTime (fun p : ℕ × ℕ => C * (p.2 + a₂) ^ e₂)
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_mul' (.const C)
      (ComputableInPolyTime.binary_pow'
        (ComputableInPolyTime.binary_add' (.snd encNat encNat) (.const a₂)) (.const e₂))
  exact (hle_pt.comp (hL.prod hR)).natPair_inO

/-- Polynomial unary buffer `y ↦ K_buf * (y.length + 1) ^ D₀` computable in uniform polynomial
degree `D_P ≥ D₀ + 1`. -/
theorem exists_unaryPow_inO (D₀ : ℕ) :
    ∃ D_P : ℕ, D₀ + 1 ≤ D_P ∧
      ∀ K_buf : ℕ,
        ComputableInO (fun y : List Bool => K_buf * (y.length + 1) ^ D₀) encBits encUnary
          (fun y => (y.length + 1) ^ D_P) (fun y => (y.length + 1) ^ D_P) := by
  let poly : Polynomial ℕ := (Polynomial.X + 1) ^ D₀
  obtain ⟨T, S, hT, hS, hbase⟩ := (ComputableInPolyTime.unary_eval poly).exists_computableInO
  obtain ⟨cT, dT, hT_le⟩ := hT.exists_le
  obtain ⟨cS, dS, hS_le⟩ := hS.exists_le
  let D_P : ℕ := max (max dT dS) (D₀ + 1)
  refine ⟨D_P, le_max_right _ _, fun K_buf => ?_⟩
  have h1 : ComputableInO (fun y : List Bool => (y.length + 1) ^ D₀) encBits encUnary
      (fun y => (y.length + 1) ^ D_P) (fun y => (y.length + 1) ^ D_P) := by
    have hcomp := hbase.comp ComputableInO.lengthUnary
    refine (hcomp.of_enc_eq (g := fun y : List Bool => (y.length + 1) ^ D₀) fun y => by
      simp only [Function.comp_apply, poly, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]).mono (cT + cS + 4) (fun y => ?_) (fun y => ?_)
    · have ht0 := hT_le y.length
      simp only [encUnary_apply, List.length_replicate] at ht0
      have ht := ht0.trans (Nat.mul_le_mul_left cT
        (Nat.pow_le_pow_right (Nat.succ_pos _)
          ((le_max_left dT dS).trans (le_max_left (max dT dS) (D₀ + 1)))))
      have hy : y.length ≤ (y.length + 1) ^ D_P :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by dsimp only [D_P]; omega) _)
      have hpos : 1 ≤ (y.length + 1) ^ D_P := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hle : cT ≤ cT + cS + 4 := by omega
      have hmul := Nat.mul_le_mul_right ((y.length + 1) ^ D_P) hle
      nlinarith
    · have hs0 := hS_le y.length
      simp only [encUnary_apply, List.length_replicate] at hs0
      have hs := hs0.trans (Nat.mul_le_mul_left cS
        (Nat.pow_le_pow_right (Nat.succ_pos _)
          ((le_max_right dT dS).trans (le_max_left (max dT dS) (D₀ + 1)))))
      have hy : y.length ≤ (y.length + 1) ^ D_P :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by dsimp only [D_P]; omega) _)
      have hpos : 1 ≤ (y.length + 1) ^ D_P := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hle : cS ≤ cT + cS + 4 := by omega
      have hmul := Nat.mul_le_mul_right ((y.length + 1) ^ D_P) hle
      nlinarith
  refine ((repeatUnary_inO K_buf).comp h1).mono 4 (fun y => ?_) (fun y => ?_) <;>
    · have hpow : (y.length + 1) ^ D₀ ≤ (y.length + 1) ^ D_P :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D_P]; omega)
      omega

/-- Unpacking the configuration list suffix from block index `i` of `u`, where
`u = frame bw ++ (frame pad ++ (frame blkLen ++ (frame (encList encBits ws) ++ tail)))`. -/
@[expose] def blkRest (w₀ u : List Bool) (i : ℕ) : List (List Bool) :=
  (w₀ :: frames (undelimit (dropDelimited (dropDelimited (dropDelimited u))))).drop i

/-- Forming the single-block word `encBlk eP q_i` from `(pb, u, i)`. -/
@[expose] def blkWord (w₀ pb u : List Bool) (i : ℕ) : List Bool :=
  let R := blkRest w₀ u i
  delimit pb ++
    (delimit (R.headD []) ++
      (delimit (R.tail.headD []) ++
        (delimit (undelimit u) ++ undelimit (dropDelimited u))))

/-- Linear bit-length bound for `blkWord w₀ pb u i`. -/
theorem length_blkWord_le (w₀ pb u : List Bool) (i : ℕ) :
    (blkWord w₀ pb u i).length ≤ 2 * pb.length + 8 * u.length + 4 * w₀.length + 12 := by
  set E := undelimit (dropDelimited (dropDelimited (dropDelimited u)))
  have hbw : (undelimit u).length ≤ u.length := by
    have := length_undelimit_add_dropDelimited_le u; omega
  have hdu : (dropDelimited u).length ≤ u.length := length_dropDelimited_le u
  have hpad : (undelimit (dropDelimited u)).length ≤ u.length := by
    have := length_undelimit_add_dropDelimited_le (dropDelimited u); omega
  have hE : E.length ≤ u.length := by
    have := length_undelimit_add_dropDelimited_le (dropDelimited (dropDelimited (dropDelimited u)))
    have := length_dropDelimited_le (dropDelimited (dropDelimited u))
    have := length_dropDelimited_le (dropDelimited u)
    dsimp only [E]; omega
  have hmem_le : ∀ w ∈ blkRest w₀ u i, w.length ≤ w₀.length + u.length := by
    intro w hw
    have h1 : w ∈ w₀ :: frames E := List.mem_of_mem_drop hw
    rw [List.mem_cons] at h1
    rcases h1 with rfl | h1
    · omega
    · exact (length_mem_frames_le E w h1).trans (by omega)
  have hh1 : ((blkRest w₀ u i).headD []).length ≤ w₀.length + u.length := by
    cases h : blkRest w₀ u i with
    | nil => simp
    | cons a l => simp only [List.headD_cons]; exact hmem_le a (by rw [h]; exact List.mem_cons_self)
  have hh2 : ((blkRest w₀ u i).tail.headD []).length ≤ w₀.length + u.length := by
    cases h : blkRest w₀ u i with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp
      | cons b r =>
        simp only [List.tail_cons, List.headD_cons]
        exact hmem_le b (by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self)
  simp only [blkWord, List.length_append, length_delimit]
  omega

/-- Collapse the inner existential quantifier of `BlockLangᶜ ∈ Σ₂TIME(τ)` into a deterministic
`DTIME(t_N)` predicate `GoodBlkPair` under `NTIME(n) ⊆ DTIME(t_N)`. -/
theorem goodBlkPair_mem_DTIME_of_SigmaTwoTIME {π : Type} {eP : π ↪ List Bool}
    {L : Set (BlockQuery π)} {τ_blk t_N : ℕ → ℕ}
    (hN : NTIME encBits id ⊆ DTIME encBits t_N)
    (hBlk : L ∈ SigmaTwoTIME (encBlk eP) τ_blk) :
    ∃ (V_blk : BlockQuery π × (List Bool × List Bool) → Bool) (c_blk : ℕ)
      (GoodBlkPair : Set (List Bool)),
      (∀ (q : BlockQuery π) (L₁ : ℕ), c_blk * τ_blk (encBlk eP q).length + c_blk ≤ L₁ →
        (q ∈ L ↔ ∃ u' : List Bool, u'.length = L₁ ∧
          ∀ v' : List Bool, v'.length = L₁ → V_blk (q, (u', v')) = true)) ∧
      ComputableInO (indicator GoodBlkPair) encBits encBool
        (fun w => t_N w.length) (fun w => t_N w.length) ∧
      ∀ (q : BlockQuery π) (u' : List Bool),
        (delimit (encBlk eP q) ++ u') ∈ GoodBlkPair ↔
          ∃ v' : List Bool, v'.length = u'.length ∧ V_blk (q, (u', v')) = false := by
  obtain ⟨V_blk, c_blk, hV_blk, hc_blk⟩ := mem_SigmaTwoTIME_iff.mp hBlk
  obtain ⟨c_M, ⟨k_M, Q_M, _, M_blk, hM_blk⟩, -⟩ := hV_blk
  let rBlk : List Bool × List Bool → List Bool := fun p =>
    (MultiTapePTM.ofDeterministic M_blk).runClosedCoins p.1 p.2
  have hrBlk : ComputableInO rBlk (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
    (MultiTapePTM.computableInDegree_runClosedCoins (MultiTapePTM.ofDeterministic M_blk)).inO_one
  let k_clk : ℕ := 4 * c_M + 8
  have hk_clk : 4 * c_M + 8 ≤ 2 ^ k_clk := (Nat.lt_two_pow_self (n := k_clk)).le
  let GoodBlkPair : Set (List Bool) :=
    {w | ∃ v' : List Bool, v'.length = (dropDelimited w).length ∧
      rBlk (repeatPow2 k_clk (true :: (w ++ v')),
        delimit (undelimit w) ++ (delimit (dropDelimited w) ++ v')) = [false]}
  have hGood_NTIME : GoodBlkPair ∈ NTIME encBits id := by
    let eW := encProd encBits encBits
    have hw := ComputableInO.fst encBits encBits
    have hv := ComputableInO.snd encBits encBits
    have hclk : ComputableInO (fun p : List Bool × List Bool =>
        repeatPow2 k_clk (true :: (p.1 ++ p.2))) eW encBits
        (fun p => (eW p).length) (fun p => (eW p).length) :=
      (repeatPow2_inO k_clk).comp_linear
        (linAppend (ComputableInO.const (encIn := eW) (encMid := encBits) [true])
          (linAppend hw hv))
    have hin : ComputableInO (fun p : List Bool × List Bool =>
        delimit (undelimit p.1) ++ (delimit (dropDelimited p.1) ++ p.2)) eW encBits
        (fun p => (eW p).length) (fun p => (eW p).length) :=
      linAppend hw.undelimit'.delimit' (linAppend hw.dropDelimited'.delimit' hv)
    have hW : ComputableInO (fun p : List Bool × List Bool =>
        decide (rBlk (repeatPow2 k_clk (true :: (p.1 ++ p.2)),
          delimit (undelimit p.1) ++ (delimit (dropDelimited p.1) ++ p.2)) = [false])) eW encBool
        (fun p => (eW p).length) (fun p => (eW p).length) :=
      linPair bitsEq_inO (linPair hrBlk hclk hin)
        (ComputableInO.const (encIn := eW) (encMid := encBits) [false])
    have hℓ : ComputableInO (fun w : List Bool => (dropDelimited w).length) encBits encUnary
        (fun w => w.length) (fun w => w.length) := by fun_prop
    have hNT := setOf_exists_mem_NTIME (t := id) (C := 5) hℓ hW fun w v hv => by
      have := length_dropDelimited_le w
      simp only [eW, length_encProd, encBits_apply, id_eq] at hv ⊢
      omega
    convert hNT using 1
    ext w
    simp only [GoodBlkPair, Set.mem_ofPred_eq, decide_eq_true_eq]
  have hGood_dec : ComputableInO (indicator GoodBlkPair) encBits encBool
      (fun w => t_N w.length) (fun w => t_N w.length) :=
    computableInO_indicator_of_mem_DTIME (hN hGood_NTIME)
  have hrBlk_eq (q : BlockQuery π) (u' v' : List Bool) :
      rBlk (repeatPow2 k_clk (true :: ((delimit (encBlk eP q) ++ u') ++ v')),
        delimit (encBlk eP q) ++ (delimit u' ++ v')) = encBool (V_blk (q, (u', v'))) := by
    have h1 : delimit (encBlk eP q) ++ (delimit u' ++ v') =
        encProd (encBlk eP) (encProd encBits encBits) (q, (u', v')) := by
      simp only [encProd_apply, encBits_apply]
    rw [h1]
    have hclk_ge :
        c_M * ((encProd (encBlk eP) (encProd encBits encBits) (q, (u', v'))).length + 1) ≤
        (repeatPow2 k_clk (true :: ((delimit (encBlk eP q) ++ u') ++ v'))).length := by
      rw [length_repeatPow2]
      have hp1 := length_encProd (enc₁ := encBlk eP) (enc₂ := encProd encBits encBits) (q, (u', v'))
      have hp2 := length_encProd (enc₁ := encBits) (enc₂ := encBits) (u', v')
      simp only [encBits_apply, List.length_cons, List.length_append, length_delimit] at hp1 hp2 ⊢
      have hlen : (encProd (encBlk eP) (encProd encBits encBits) (q, (u', v'))).length + 1 ≤
          4 * ((encBlk eP q).length * 2 + 1 + u'.length + v'.length + 1) := by omega
      calc c_M * ((encProd (encBlk eP) (encProd encBits encBits) (q, (u', v'))).length + 1)
          ≤ c_M * (4 * ((encBlk eP q).length * 2 + 1 + u'.length + v'.length + 1)) :=
            Nat.mul_le_mul_left c_M hlen
        _ = (4 * c_M) * ((encBlk eP q).length * 2 + 1 + u'.length + v'.length + 1) := by ring
        _ ≤ 2 ^ k_clk * (2 * (encBlk eP q).length + 1 + u'.length + v'.length + 1) := by
            have : (encBlk eP q).length * 2 + 1 + u'.length + v'.length + 1 =
                2 * (encBlk eP q).length + 1 + u'.length + v'.length + 1 := by omega
            rw [this]
            exact Nat.mul_le_mul_right _ (by omega)
    simpa only [rBlk, MultiTapePTM.runClosedCoins_ofDeterministic] using
      ((hM_blk (q, (u', v'))).runFrom_of_le hclk_ge).2
  refine ⟨V_blk, c_blk, GoodBlkPair, hc_blk, hGood_dec, fun q u' => ?_⟩
  simp only [GoodBlkPair, Set.mem_ofPred_eq, undelimit_delimit_append,
    dropDelimited_delimit_append, hrBlk_eq]
  refine exists_congr fun v' => and_congr_right fun _ => ?_
  cases V_blk (q, (u', v')) <;> simp [encBool_apply]

/-- Linear-time padded existential language `{x | ∃ w, |w| = |x| ∧ V (unframe x, w) = true}` lies
in `NTIME encBits id`. -/
theorem vPad_BA_mem_NTIME {V : List Bool × List Bool → Bool}
    (hV : ComputableInO V (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length)) :
    {x : List Bool | ∃ w : List Bool, w.length = x.length ∧ V (undelimit x, w) = true} ∈
      NTIME encBits id := by
  have hpair := (ComputableInO.undelimit' (ComputableInO.fst encBits encBits)).prod
    (ComputableInO.snd encBits encBits)
  have hV' := hV.comp_linear hpair
  have hlen : ComputableInO (fun x : List Bool => x.length) encBits encUnary
      (fun x => x.length) (fun x => x.length) := by fun_prop
  exact setOf_exists_mem_NTIME (t := id) (C := 10) hlen hV' fun x w hw => by
    simp only [length_encProd, encBits_apply, id_eq] at hw ⊢
    omega

/-- Choose integer exponents `(k, a, b)` for the alternation-trading hierarchy contradiction from a
strict rational tradeoff `(aJ * p + bJ * r) * p_s < dJ * q' * q`. -/
theorem choose_altTrading_exponents {aJ bJ dJ p r q p_s q' E : ℕ}
    (hq : 0 < q) (hq' : 0 < q') (hqp' : q' ≤ p_s) (hdJ : 0 < dJ) (hE : 1 ≤ E)
    (hstrict : (aJ * p + bJ * r) * p_s < dJ * q' * q) :
    let M : ℕ := 2 * (E + 1) * (p_s + q' + q) + 4
    let k : ℕ := dJ * q * M
    let a : ℕ := M * (aJ * p + bJ * r) + E
    let b : ℕ := max a ((a * p_s + q' - 1) / q')
    1 ≤ k ∧ 1 ≤ a ∧ a ≤ b ∧ a * p_s ≤ b * q' ∧ b < k := by
  intro M k a b
  have hk_pos : 1 ≤ k := Nat.mul_pos (Nat.mul_pos hdJ hq) (by dsimp only [M]; omega)
  have ha_pos : 1 ≤ a := by dsimp only [a]; omega
  have hab : a ≤ b := le_max_left _ _
  have hap : a * p_s ≤ b * q' := by
    have hdiv : a * p_s ≤ ((a * p_s + q' - 1) / q') * q' := by
      have hmod := Nat.div_add_mod (a * p_s + q' - 1) q'
      have hlt := Nat.mod_lt (a * p_s + q' - 1) hq'
      rw [Nat.mul_comm] at hmod; omega
    exact hdiv.trans (Nat.mul_le_mul_right q' (le_max_right _ _))
  have hbk : b < k := by
    have hak : a < k := by
      have hgap : aJ * p + bJ * r < dJ * q := by
        have h1 := Nat.mul_le_mul_left (aJ * p + bJ * r) hqp'
        have h2 : (aJ * p + bJ * r) * q' < (dJ * q) * q' := by
          have : dJ * q' * q = dJ * q * q' := by ring
          rw [this] at hstrict; exact lt_of_le_of_lt h1 hstrict
        exact Nat.lt_of_mul_lt_mul_right h2
      have hMbig : E < M := by
        have : 1 ≤ p_s + q' + q := by omega
        have : E + 1 ≤ 2 * (E + 1) * (p_s + q' + q) := by nlinarith
        dsimp only [M]; omega
      have h1 : k = M * (dJ * q) := by dsimp only [k]; ring
      dsimp only [a]; rw [h1]; nlinarith
    have hdiv_lt : (a * p_s + q' - 1) / q' < k := by
      refine (Nat.div_lt_iff_lt_mul hq').mpr ?_
      have hMbig : E * p_s + q' ≤ M := by
        have h1 : E * p_s ≤ (E + 1) * (p_s + q' + q) := Nat.mul_le_mul (Nat.le_succ E) (by omega)
        have h2 : q' ≤ (E + 1) * (p_s + q' + q) :=
          (by omega : q' ≤ p_s + q' + q).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos E))
        have h3 : 2 * (E + 1) * (p_s + q' + q) = 2 * ((E + 1) * (p_s + q' + q)) := by ring
        dsimp only [M]; rw [h3]; omega
      have hgoal : a * p_s + q' ≤ k * q' := by
        have h1 : a * p_s = M * ((aJ * p + bJ * r) * p_s) + E * p_s := by dsimp only [a]; ring
        have h2 : k * q' = M * (dJ * q' * q) := by dsimp only [k]; ring
        have h3 : (aJ * p + bJ * r) * p_s + 1 ≤ dJ * q' * q := hstrict
        rw [h1, h2]; nlinarith
      omega
    exact max_lt hak hdiv_lt
  exact ⟨hk_pos, ha_pos, hab, hap, hbk⟩

/-- Virtual zero-padding parameter map `VPadBits` with `(y.length + 1) ^ 1` time/space bound. -/
theorem vPadBitsParam_powOne_inO (c k : ℕ) :
    ComputableInO
      (fun y : List Bool =>
        (delimit y, ((delimit y).length, (delimit y).length + (c * (y.length + 1) ^ k + c))))
      encBits encVPadBits (fun y => (y.length + 1) ^ 1) (fun y => (y.length + 1) ^ 1) :=
  (vPadBitsParam_inO c k).mono 2
    (fun _ => by simp only [pow_one]; omega) (fun _ => by simp only [pow_one]; omega)

/-- Strict virtual-padding exponent inequality for `k = dJ * q * M`,
`a = M * (aJ * p + bJ * r) + (bJ + 2)`. -/
theorem vPad_NTIME_strict_ineq {aJ bJ dJ p r q M : ℕ} (hq : 0 < q) (hdJ : 0 < dJ) :
    let k := dJ * q * M
    let a := M * (aJ * p + bJ * r) + (bJ + 2)
    (aJ * (k * p) + bJ * max q (k * r)) * 1 < dJ * a * q := by
  intro k a
  rw [mul_one]
  have h1 : dJ * a * q = dJ * q * (M * (aJ * p + bJ * r)) + dJ * q * (bJ + 2) := by
    dsimp only [a]; ring
  have h2 : aJ * (k * p) = dJ * q * (M * (aJ * p)) := by dsimp only [k]; ring
  have h3 : bJ * (k * r) = dJ * q * (M * (bJ * r)) := by dsimp only [k]; ring
  have h4 : bJ * q < dJ * q * (bJ + 2) := by
    have h1' : bJ * q ≤ dJ * q * bJ := by
      have := Nat.le_mul_of_pos_left (bJ * q) hdJ; linarith
    have h2' : 0 < dJ * q * 2 := by positivity
    have h3' : dJ * q * (bJ + 2) = dJ * q * bJ + dJ * q * 2 := by ring
    omega
  rcases le_total q (k * r) with hle | hle
  · rw [max_eq_right hle, h1, h2, h3]
    have h5 : dJ * q * (M * (aJ * p + bJ * r)) =
        dJ * q * (M * (aJ * p)) + dJ * q * (M * (bJ * r)) := by ring
    have h6 : 0 < dJ * q * (bJ + 2) := Nat.mul_pos (Nat.mul_pos hdJ hq) (by omega)
    omega
  · rw [max_eq_left hle, h1, h2]
    have h5 : dJ * q * (M * (aJ * p)) ≤ dJ * q * (M * (aJ * p + bJ * r)) := by
      apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left; omega
    omega

/-- Virtual zero-padding `TISP` simulation setup for `A ∈ NTIME((n + 1) ^ k)` under
`NTIME encBits id ⊆ TISP encBits t s`. -/
theorem exists_vPad_tisp_sim_of_mem_NTIME {A : Set (List Bool)} {t s : ℕ → ℕ} {p r q C k : ℕ}
    (hNTISP : NTIME encBits id ⊆ TISP encBits t s)
    (ht : ∀ m, t m ^ q ≤ C * (m + 1) ^ p) (hs : ∀ m, s m ^ q ≤ C * (m + 1) ^ r)
    (hk : 1 ≤ k) (hA : A ∈ NTIME encBits (fun n => (n + 1) ^ k)) :
    ∃ (c cM numTapes : ℕ) (State : Type) (_ : Fintype State)
      (M_tm : MultiTapeTM numTapes Bool State),
      let padLen (y : List Bool) : ℕ := c * (y.length + 1) ^ k + c
      let ι (y : List Bool) : List Bool := delimit y ++ List.replicate (padLen y) false
      let Kι : ℕ := 2 * c + 3
      (∀ y, M_tm.ComputesInTimeAndSpace (ι y) [indicator A y]
        (cM * (t (ι y).length + 1)) (cM * (s (ι y).length + 1))) ∧
      (∀ y, t (ι y).length ^ q ≤ C * Kι ^ p * (y.length + 1) ^ (k * p)) ∧
      (∀ y, s (ι y).length ^ q ≤ C * Kι ^ r * (y.length + 1) ^ max q (k * r)) := by
  obtain ⟨V, c, hV, hc⟩ := exists_verifier_of_mem_NTIME hA
  let BA : Set (List Bool) := {x | ∃ w : List Bool, w.length = x.length ∧ V (undelimit x, w) = true}
  have hBA_NTIME : BA ∈ NTIME encBits id := vPad_BA_mem_NTIME hV
  obtain ⟨cM, ⟨numTapes, State, hfin, M_tm, hM⟩, -⟩ :=
    mem_TISP_iff_computableInO.mp (hNTISP hBA_NTIME)
  have : Fintype State := Fintype.ofFinite State
  refine ⟨c, cM, numTapes, State, inferInstance, M_tm, ?_, ?_, ?_⟩
  · intro y
    have hind : indicator BA (delimit y ++ List.replicate (c * (y.length + 1) ^ k + c) false) =
        indicator A y := by
      have hiff :
          (delimit y ++ List.replicate (c * (y.length + 1) ^ k + c) false) ∈ BA ↔ y ∈ A := by
        simp only [BA, Set.mem_ofPred_eq, undelimit_delimit_append]
        have hge : c * (y.length + 1) ^ k + c ≤
            (delimit y ++ List.replicate (c * (y.length + 1) ^ k + c) false).length := by
          rw [List.length_append, List.length_replicate]; exact Nat.le_add_left _ _
        exact (hc y _ (by simpa only [encBits_apply] using hge)).symm
      by_cases hy : y ∈ A <;> simp [indicator, hy, hiff]
    simpa only [hind, encBits_apply, encBool_apply] using
      hM (delimit y ++ List.replicate (c * (y.length + 1) ^ k + c) false)
  · intro y
    have hvp := (vPadBits_param_len_le hk (c := c) y).1
    calc t (delimit y ++ List.replicate (c * (y.length + 1) ^ k + c) false).length ^ q
        ≤ C * ((delimit y ++ List.replicate (c * (y.length + 1) ^ k + c) false).length + 1) ^ p :=
          ht _
      _ ≤ C * ((2 * c + 3) * (y.length + 1) ^ k) ^ p :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hvp p)
      _ = C * (2 * c + 3) ^ p * (y.length + 1) ^ (k * p) := by rw [mul_pow, ← pow_mul]; ring
  · intro y
    have hvp := (vPadBits_param_len_le hk (c := c) y).1
    calc s (delimit y ++ List.replicate (c * (y.length + 1) ^ k + c) false).length ^ q
        ≤ C * ((delimit y ++ List.replicate (c * (y.length + 1) ^ k + c) false).length + 1) ^ r :=
          hs _
      _ ≤ C * ((2 * c + 3) * (y.length + 1) ^ k) ^ r :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hvp r)
      _ = C * (2 * c + 3) ^ r * (y.length + 1) ^ (k * r) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ C * (2 * c + 3) ^ r * (y.length + 1) ^ max q (k * r) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

/-- Probe witness packing block index `k ≤ len` in unary (`leadTrues`) followed by an `L_b`-bit
sub-witness `u'` starting at offset `len + 1` inside a word of total length `L`. -/
theorem mkBlockProbe_spec {k len L L_b : ℕ} (hk : k ≤ len) (hL : len + 1 + L_b ≤ L)
    (u' : List Bool) (hu' : u'.length = L_b) :
    let w := List.replicate k true ++ false :: List.replicate (len - k) false ++
      (u' ++ List.replicate (L - (len + 1 + L_b)) false)
    w.length = L ∧ leadTrues w = k ∧ (w.drop (len + 1)).take L_b = u' := by
  let pre := List.replicate k true ++ false :: List.replicate (len - k) false
  let post := u' ++ List.replicate (L - (len + 1 + L_b)) false
  have hpre_len : pre.length = len + 1 := by
    simp only [pre, List.length_append, List.length_cons, List.length_replicate]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_replicate, hu']; omega
  · have hassoc : pre ++ post = List.replicate k true ++ false ::
        (List.replicate (len - k) false ++ post) := by
      simp only [pre, List.append_assoc, List.cons_append]
    rw [hassoc]; exact leadTrues_replicate_append k _
  · change ((pre ++ post).drop (len + 1)).take L_b = u'
    rw [List.drop_left' hpre_len]
    exact List.take_left' hu'

/-- Completeness helper: if `q ∈ BlockLang` satisfies the `D_Z / F_Z` length guard against `M_b`,
then every `L_b`-bit existential challenge `u'` lies in `GoodBlkPair`. -/
theorem goodBlkPair_mem_of_blockLang {π : Type} {eP : π ↪ List Bool}
    {d : Desc} {look : π × ℕ → Option ℕ} {capP : π → ℕ}
    {A_pow B_pow K_log D_Z F_Z c_blk M_b : ℕ}
    {V_blk : BlockQuery π × (List Bool × List Bool) → Bool}
    {GoodBlkPair : Set (List Bool)}
    (hFZ : 0 < F_Z)
    (hc_blk : ∀ (q : BlockQuery π) (L₁ : ℕ),
      c_blk * (powRootFloor D_Z F_Z ((encBlk eP q).length + 1) + 1) + c_blk ≤ L₁ →
        (q ∈ (BlockLang eP d look capP A_pow B_pow K_log)ᶜ ↔
          ∃ u' : List Bool, u'.length = L₁ ∧
            ∀ v' : List Bool, v'.length = L₁ → V_blk (q, (u', v')) = true))
    (hGood_iff : ∀ (q : BlockQuery π) (u' : List Bool),
      (delimit (encBlk eP q) ++ u') ∈ GoodBlkPair ↔
        ∃ v' : List Bool, v'.length = u'.length ∧ V_blk (q, (u', v')) = false)
    {q : BlockQuery π} (hq : q ∈ BlockLang eP d look capP A_pow B_pow K_log)
    (hg1 : ((encBlk eP q).length + 1) ^ D_Z ≤ M_b ^ F_Z)
    {u' : List Bool} (hu' : u'.length = c_blk * (M_b + 1) + c_blk) :
    (delimit (encBlk eP q) ++ u') ∈ GoodBlkPair := by
  let L_b := c_blk * (M_b + 1) + c_blk
  have hLb_ge : c_blk * (powRootFloor D_Z F_Z ((encBlk eP q).length + 1) + 1) + c_blk ≤ L_b := by
    have hr : powRootFloor D_Z F_Z ((encBlk eP q).length + 1) ≤ M_b := by
      have h1 := powRootFloor_pow_le (b := D_Z) (n := (encBlk eP q).length + 1) hFZ
      exact (Nat.pow_le_pow_iff_left hFZ.ne').mp (h1.trans hg1)
    have hmul := Nat.mul_le_mul_left c_blk (Nat.add_le_add_right hr 1)
    dsimp only [L_b]; omega
  have hq_not : q ∉ (BlockLang eP d look capP A_pow B_pow K_log)ᶜ := by
    rw [Set.mem_compl_iff, not_not]; exact hq
  rw [hc_blk q L_b hLb_ge] at hq_not
  push Not at hq_not
  obtain ⟨v', hv'_len, hv'_ne⟩ := hq_not u' hu'
  have hv'_false : V_blk (q, (u', v')) = false := Bool.eq_false_iff.mpr hv'_ne
  exact (hGood_iff q u').mpr ⟨v', hv'_len.trans hu'.symm, hv'_false⟩

/-- Soundness block-chain induction: if every step `k < (frames E).length` satisfies the `D_Z / F_Z`
length guard against `M_b` and has every `L_b`-bit challenge `u'` in `GoodBlkPair`, then every
suffix `blkRest w₀ u k` starts with the honest configuration `eCfgOut (step^[k] (init d, []))`. -/
theorem blkRest_eq_honest_of_goodBlkPair_step {π : Type} {eP : π ↪ List Bool}
    {d : Desc} {look : π × ℕ → Option ℕ} {capP : π → ℕ}
    {A_pow B_pow K_log D_Z F_Z c_blk M_b : ℕ}
    {V_blk : BlockQuery π × (List Bool × List Bool) → Bool}
    {GoodBlkPair : Set (List Bool)}
    (hFZ : 0 < F_Z)
    (hc_blk : ∀ (q : BlockQuery π) (L₁ : ℕ),
      c_blk * (powRootFloor D_Z F_Z ((encBlk eP q).length + 1) + 1) + c_blk ≤ L₁ →
        (q ∈ (BlockLang eP d look capP A_pow B_pow K_log)ᶜ ↔
          ∃ u' : List Bool, u'.length = L₁ ∧
            ∀ v' : List Bool, v'.length = L₁ → V_blk (q, (u', v')) = true))
    (hGood_iff : ∀ (q : BlockQuery π) (u' : List Bool),
      (delimit (encBlk eP q) ++ u') ∈ GoodBlkPair ↔
        ∃ v' : List Bool, v'.length = u'.length ∧ V_blk (q, (u', v')) = false)
    (pa : π) (u : List Bool)
    (hstep : ∀ k < (frames (undelimit (dropDelimited (dropDelimited (dropDelimited u))))).length,
      ∀ w' r,
        (frames (undelimit (dropDelimited (dropDelimited (dropDelimited u))))).drop k = w' :: r →
        let step := (lookStep d look pa)^[ofBits (undelimit u)]
        let q : BlockQuery π :=
          ⟨pa, step^[k] (init d, []), w', undelimit u, undelimit (dropDelimited u)⟩
        blkRest (eCfgOut (init d, [])) u k = eCfgOut (step^[k] (init d, [])) :: w' :: r →
        ((encBlk eP q).length + 1) ^ D_Z ≤ M_b ^ F_Z ∧
          ∀ u' : List Bool, u'.length = c_blk * (M_b + 1) + c_blk →
            (delimit (encBlk eP q) ++ u') ∈ GoodBlkPair) :
    ∀ k ≤ (frames (undelimit (dropDelimited (dropDelimited (dropDelimited u))))).length,
      blkRest (eCfgOut (init d, [])) u k =
        eCfgOut (((lookStep d look pa)^[ofBits (undelimit u)])^[k] (init d, [])) ::
          (frames (undelimit (dropDelimited (dropDelimited (dropDelimited u))))).drop k := by
  let w₀ := eCfgOut (init d, [])
  let bw := undelimit u
  let pad := undelimit (dropDelimited u)
  let E := undelimit (dropDelimited (dropDelimited (dropDelimited u)))
  let step := (lookStep d look pa)^[ofBits bw]
  let L_b := c_blk * (M_b + 1) + c_blk
  intro k hk
  induction k with
  | zero => simp [blkRest]
  | succ k ih =>
    have ihk := ih (by omega)
    obtain ⟨w', r, hwr⟩ : ∃ w' r, (frames E).drop k = w' :: r :=
      ⟨_, _, List.drop_eq_getElem_cons (by dsimp only [E]; omega)⟩
    rw [hwr] at ihk
    let q : BlockQuery π := ⟨pa, step^[k] (init d, []), w', bw, pad⟩
    obtain ⟨hg1, hgood⟩ := hstep k (by omega) w' r hwr ihk
    have hLb_ge : c_blk * (powRootFloor D_Z F_Z ((encBlk eP q).length + 1) + 1) + c_blk ≤ L_b := by
      have hr : powRootFloor D_Z F_Z ((encBlk eP q).length + 1) ≤ M_b := by
        have h1 := powRootFloor_pow_le (b := D_Z) (n := (encBlk eP q).length + 1) hFZ
        exact (Nat.pow_le_pow_iff_left hFZ.ne').mp (h1.trans hg1)
      have hmul := Nat.mul_le_mul_left c_blk (Nat.add_le_add_right hr 1)
      dsimp only [L_b]; omega
    have hq_mem : q ∈ BlockLang eP d look capP A_pow B_pow K_log := by
      by_contra hnot
      have hq_c : q ∈ (BlockLang eP d look capP A_pow B_pow K_log)ᶜ := hnot
      obtain ⟨u', hu', hv'⟩ := (hc_blk q L_b hLb_ge).mp hq_c
      obtain ⟨v', hv'_len, hv'_false⟩ := (hGood_iff q u').mp (hgood u' hu')
      have hv'_true := hv' v' (hv'_len.trans hu')
      rw [hv'_false] at hv'_true
      cases hv'_true
    have hw'_eq : w' = eCfgOut (step^[k + 1] (init d, [])) := by
      have := eq_of_mem_blockLang hq_mem
      simpa only [q, step, Function.iterate_succ_apply'] using this
    rw [blkRest, ← List.tail_drop]
    change (blkRest w₀ u k).tail = _
    rw [ihk, List.tail_cons, hw'_eq, ← List.tail_drop, hwr, List.tail_cons]

/-- Shared block-parameter and `BlockLangᶜ ∈ Σ₂TIME` setup for oracle-based block simulations
in both the unscaled (`p_eff = p_N, q_eff = q_N`) and rationally scaled
(`p_eff = rD * p_N, q_eff = rN * q_N`) exponent regimes. -/
theorem oracle_sim_blockLang_setup {π : Type} [Inhabited π] {eP : π ↪ List Bool}
    (d : Desc) {look : π × ℕ → Option ℕ} {TL SL : π × ℕ → ℕ} {capP : π → ℕ} {τ : ℕ → ℕ}
    {L_cap aJ bJ dJ p_eff q_eff K_cap C₁ D E F P Q D_P K_sc : ℕ}
    (hFactB : ∀ {t₀ s₀ τ₀ : ℕ → ℕ} {C₀ C₁' D₀ E₀ F₀ P₀ Q₀ : ℕ},
      0 < D₀ → 0 < Q₀ → D₀ ≤ F₀ →
      (∀ m, t₀ m ^ D₀ ≤ C₀ * (m + 1) ^ E₀) → (∀ m, s₀ m ^ D₀ ≤ C₀ * (m + 1) ^ F₀) →
      (∀ n, (n + 1) ^ P₀ ≤ C₁' * (τ₀ n + 1) ^ Q₀) → F₀ * Q₀ ≤ P₀ * D₀ →
      (aJ * E₀ + bJ * F₀) * Q₀ < dJ * P₀ * D₀ →
      TISP (encBlk eP) t₀ s₀ ⊆ SigmaTwoTIME (encBlk eP) τ₀)
    (hlook_inO : ComputableInO look (encProd eP encNat) eSym TL SL)
    (hcapP_inO : ComputableInO capP eP encNat (fun p => (eP p).length) (fun p => (eP p).length))
    (hsym_le : ∀ p pos, pos ≤ capP p → (eSym (look (p, pos))).length ≤ 2)
    (hTL_le : ∀ p pos, pos ≤ capP p →
      TL (p, pos) + SL (p, pos) ≤ L_cap * ((eP p).length + 1) * ((encNat (capP p)).length + 1) ^ 2)
    (hp_pos : 0 < p_eff) (hq_pos : 0 < q_eff) (hqp : q_eff ≤ p_eff)
    (haJ_pos : 0 < aJ) (hdJ_pos : 0 < dJ) (hab_ge : dJ ≤ aJ + bJ)
    (hD : 0 < D) (hDF : D ≤ F) (hQ : 0 < Q) (hDPF : D_P * D ≤ F)
    (hKsc_D : D < K_sc) (hτ : ∀ n, (n + 1) ^ P ≤ C₁ * (τ n + 1) ^ Q)
    (hEF_gt : (p_eff * aJ * E + p_eff * (2 * aJ + bJ) * F) * D <
      (E + F) * ((q_eff * dJ + p_eff * aJ) * D))
    (hI_lt_PQ : (K_sc * (p_eff * aJ * E + p_eff * (2 * aJ + bJ) * F) + 1) * Q <
      P * (K_sc * ((q_eff * dJ + p_eff * aJ) * D))) :
    let I_num0 := p_eff * aJ * E + p_eff * (2 * aJ + bJ) * F
    let I_den0 := (q_eff * dJ + p_eff * aJ) * D
    let I_num := K_sc * I_num0 + 1
    let I_den := K_sc * I_den0
    let m_num := I_num * D - I_den * F
    let B_pow := E * I_den + F * I_den - I_num * D
    let A_pow := F * I_den
    let D_Z := q_eff * I_num * D
    let F_Z := p_eff * A_pow
    0 < I_den ∧ I_den * F < I_num * D ∧ m_num + I_den * F = I_num * D ∧
      0 < B_pow ∧ B_pow + I_num * D = E * I_den + F * I_den ∧
      0 < A_pow ∧ 0 < F_Z ∧ F_Z < D_Z ∧ F * Q ≤ P * D ∧
      (∃ C_Pτ : ℕ, ∀ n, (n + 1) ^ D_P ≤ C_Pτ * τ n + C_Pτ) ∧
      (∀ n, (n + 1) ^ D_P ≤ powRootFloor F D (n + 1) + 1) ∧
      (∀ C_blk_max n,
        C_blk_max * (powRootFloor F D (n + 1) + 1) + 1 ≤
          powRootFloor D_Z F_Z (C_blk_max * (powRootFloor F D (n + 1) + 1) + 1) + 1) ∧
      (BlockLang eP d look capP A_pow B_pow K_cap)ᶜ ∈
        SigmaTwoTIME (encBlk eP) (fun N => powRootFloor D_Z F_Z (N + 1) + 1) := by
  intro I_num0 I_den0 I_num I_den m_num B_pow A_pow D_Z F_Z
  have hIden0_pos : 0 < I_den0 := Nat.mul_pos (Nat.add_pos_left (Nat.mul_pos hq_pos hdJ_pos) _) hD
  have hKsc_pos : 0 < K_sc := lt_trans hD hKsc_D
  have hIden_pos : 0 < I_den := Nat.mul_pos hKsc_pos hIden0_pos
  have hI0_ge_F : I_den0 * F ≤ I_num0 * D := by
    have h1 : q_eff * dJ + p_eff * aJ ≤ p_eff * (2 * aJ + bJ) := by
      have := Nat.mul_le_mul hqp hab_ge; nlinarith
    calc I_den0 * F = (q_eff * dJ + p_eff * aJ) * F * D := by dsimp only [I_den0]; ring
      _ ≤ p_eff * (2 * aJ + bJ) * F * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_right F h1)
      _ ≤ I_num0 * D := Nat.mul_le_mul_right D (Nat.le_add_left _ _)
  have hI_lt_EF : I_num * D < (E + F) * I_den := by
    have h1 := Nat.mul_le_mul_left K_sc (show I_num0 * D + 1 ≤ (E + F) * I_den0 from hEF_gt)
    rw [Nat.mul_add, Nat.mul_one] at h1
    have hL : I_num * D = K_sc * (I_num0 * D) + D := by dsimp only [I_num]; ring
    have hR : (E + F) * I_den = K_sc * ((E + F) * I_den0) := by dsimp only [I_den]; ring
    omega
  have hI_gt_F : I_den * F < I_num * D := by
    have h1 := Nat.mul_le_mul_left K_sc hI0_ge_F
    have hL : I_den * F = K_sc * (I_den0 * F) := by dsimp only [I_den]; ring
    have hR : I_num * D = K_sc * (I_num0 * D) + D := by dsimp only [I_num]; ring
    omega
  have hm_num_eq : m_num + I_den * F = I_num * D := Nat.sub_add_cancel hI_gt_F.le
  have hB_pow_pos : 0 < B_pow := by
    have : E * I_den + F * I_den = (E + F) * I_den := by ring
    dsimp only [B_pow]; omega
  have hB_pow_eq : B_pow + I_num * D = E * I_den + F * I_den := by
    have : (E + F) * I_den = E * I_den + F * I_den := by ring
    exact Nat.sub_add_cancel (by omega)
  have hA_pos : 0 < A_pow := Nat.mul_pos (lt_of_lt_of_le hD hDF) hIden_pos
  have hFZ_pos : 0 < F_Z := Nat.mul_pos hp_pos hA_pos
  have hmain_gap : p_eff * (aJ * (A_pow + B_pow) + bJ * A_pow) + I_den0 = dJ * D_Z := by
    have h1 : aJ * (A_pow + B_pow) + aJ * (I_num * D) = aJ * (E * I_den + 2 * F * I_den) := by
      calc aJ * (A_pow + B_pow) + aJ * (I_num * D) = aJ * (A_pow + (B_pow + I_num * D)) := by ring
        _ = aJ * (F * I_den + (E * I_den + F * I_den)) := by dsimp only [A_pow]; rw [hB_pow_eq]
        _ = aJ * (E * I_den + 2 * F * I_den) := by ring
    have h2 : p_eff * (aJ * (A_pow + B_pow) + bJ * A_pow) + p_eff * aJ * (I_num * D) =
        I_num0 * I_den := by
      have h3 : p_eff * (aJ * (A_pow + B_pow) + aJ * (I_num * D)) + p_eff * (bJ * A_pow) =
          I_num0 * I_den := by rw [h1]; dsimp only [I_num0, A_pow]; ring
      linarith
    have h4 : dJ * D_Z + p_eff * aJ * (I_num * D) = I_num0 * I_den + I_den0 := by
      dsimp only [D_Z, I_den0, I_num, I_den]; ring
    omega
  have hFZ_lt_DZ : F_Z < D_Z := by
    have h1 : dJ * F_Z < dJ * D_Z := by
      have haB : 0 < p_eff * (aJ * B_pow) := Nat.mul_pos hp_pos (Nat.mul_pos haJ_pos hB_pow_pos)
      have h2 : dJ * F_Z ≤ p_eff * (aJ * A_pow + bJ * A_pow) := by
        have := Nat.mul_le_mul_left p_eff (Nat.mul_le_mul_right A_pow hab_ge)
        dsimp only [F_Z]; linarith
      have h3 : p_eff * (aJ * (A_pow + B_pow) + bJ * A_pow) =
          p_eff * (aJ * A_pow + bJ * A_pow) + p_eff * (aJ * B_pow) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hBlk_S2 : (BlockLang eP d look capP A_pow B_pow K_cap)ᶜ ∈
      SigmaTwoTIME (encBlk eP) (fun N => powRootFloor D_Z F_Z (N + 1) + 1) :=
    blockLang_compl_mem_SigmaTwoTIME_core d (mult := p_eff) hFactB hlook_inO hcapP_inO hsym_le
      hTL_le hA_pos hp_pos hIden0_pos rfl hFZ_lt_DZ hmain_gap
  have hFP_le : F * Q ≤ P * D := by
    have h1 : F * I_den * Q < I_num * D * Q :=
      Nat.mul_lt_mul_of_pos_right (by rw [Nat.mul_comm F I_den]; exact hI_gt_F) hQ
    have h2 : I_num * D * Q < P * I_den * D := by
      have hPQ' : I_num * Q < P * I_den := hI_lt_PQ
      have := Nat.mul_lt_mul_of_pos_right hPQ' hD
      linarith
    exact (Nat.lt_of_mul_lt_mul_right (by linarith : (F * Q) * I_den < (P * D) * I_den)).le
  have hP_dom : ∃ C_Pτ : ℕ, ∀ n, (n + 1) ^ D_P ≤ C_Pτ * τ n + C_Pτ := by
    have hDPQ : D_P * Q ≤ P :=
      Nat.le_of_mul_le_mul_right (by
        calc (D_P * Q) * D = (D_P * D) * Q := by ring
          _ ≤ F * Q := Nat.mul_le_mul_right Q hDPF
          _ ≤ P * D := hFP_le) hD
    refine ⟨C₁ + 1, fun n => ?_⟩
    have h1 : ((n + 1) ^ D_P) ^ Q ≤ C₁ * (τ n + 1) ^ Q := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (Nat.succ_pos n) hDPQ).trans (hτ n)
    have h2 := le_of_pow_le_mul_pow hQ h1
    have h3 : (C₁ + 1) * (τ n + 1) = (C₁ + 1) * τ n + (C₁ + 1) := by ring
    omega
  have hShon_ge_DP (n : ℕ) : (n + 1) ^ D_P ≤ powRootFloor F D (n + 1) + 1 := by
    have h1 : ((n + 1) ^ D_P) ^ D ≤ (n + 1) ^ F := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (Nat.succ_pos n) hDPF
    exact (Nat.pow_le_pow_iff_left hD.ne').mp (h1.trans (lt_powRootFloor_succ_pow hD).le)
  have hMhon_ge (C_blk_max n : ℕ) :
      C_blk_max * (powRootFloor F D (n + 1) + 1) + 1 ≤
        powRootFloor D_Z F_Z (C_blk_max * (powRootFloor F D (n + 1) + 1) + 1) + 1 :=
    (Nat.pow_le_pow_iff_left hFZ_pos.ne').mp
      ((Nat.pow_le_pow_right (Nat.succ_pos _) hFZ_lt_DZ.le).trans
        (lt_powRootFloor_succ_pow hFZ_pos).le)
  exact ⟨hIden_pos, hI_gt_F, hm_num_eq, hB_pow_pos, hB_pow_eq, hA_pos, hFZ_pos, hFZ_lt_DZ, hFP_le,
    hP_dom, hShon_ge_DP, hMhon_ge, hBlk_S2⟩

end Cslib.Complexity
