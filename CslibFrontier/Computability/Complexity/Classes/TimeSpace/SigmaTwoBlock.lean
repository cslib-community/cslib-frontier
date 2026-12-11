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
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WindowedSpeedup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.LookupRun
public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Foundations.Data.Nat.SizePow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guarded block-transition language and `Σ₂TIME` amplification step

Provides shared block-verification, rational-root, and virtual-padding primitives for iterated
`Σ₂TIME` alternation-trading lower bounds tracked in
[#2896](https://github.com/cslib-community/cslib-frontier/issues/2896) (consumed in this repository
by `CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii` and
`CslibFrontier.Computability.Complexity.Classes.TimeSpace.WindowedCoNTIME`, and by the stacked
iterated-speedup separation layers under #2896):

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

## Main definitions

* `Cslib.Complexity.powRootFloor`: pure-`ℕ` integer `a`-th root floor `⌊n ^ (b / a)⌋`.
* `Cslib.Complexity.BlockQuery`, `Cslib.Complexity.encBlk`, `Cslib.Complexity.BlockLang`:
  typed single-block transition query, framed `enc_structure` encoding, and guarded transition
  language.
* `Cslib.Complexity.VPadBits`, `Cslib.Complexity.encVPadBits`, `Cslib.Complexity.vPadBitsLook`:
  virtually zero-padded bitstring parameter structure, encoding, and oracle.

## Main results

* `Cslib.Complexity.blockLang_compl_mem_TISP`: worst-case `TISP` bound for `BlockLangᶜ`.
* `Cslib.Complexity.mem_SigmaTwoTIME_of_blockLang`: one-step `Σ₂TIME` amplification via windowed
  speedup without escalating to `Σ₃TIME`.
* `Cslib.Complexity.honestBlockChain_spec`, `Cslib.Complexity.oracle_sim_blockLang_setup`,
  `Cslib.Complexity.goodBlkPair_mem_DTIME_of_SigmaTwoTIME`,
  `Cslib.Complexity.exists_vPad_tisp_sim_of_mem_NTIME`,
  `Cslib.Complexity.choose_altTrading_exponents`: shared honest-chain, oracle-setup, and
  alternation-trading exponent machinery for iterated `Σ₂TIME` lower bounds (#2896).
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

/-- Checking `u ^ A_pow ≤ C_mul * (v + 1) ^ B_pow` on binary numbers takes time and space
`O(|encProd (u, v)| + (v + 1))` by screening `u.size` before computing the binary powers. -/
private lemma powMulLeGuard_inO (A_pow B_pow C_mul : ℕ) (hA : 0 < A_pow) :
    ComputableInO (fun p : ℕ × ℕ => decide (p.1 ^ A_pow ≤ C_mul * (p.2 + 1) ^ B_pow))
      (encProd encNat encNat) encBool
      (fun p => (encProd encNat encNat p).length + (p.2 + 1))
      (fun p => (encProd encNat encNat p).length + (p.2 + 1)) := by
  let S_cap (v : ℕ) : ℕ := C_mul + B_pow * (v + 1).size + 2
  have hsz_imp : ∀ u v : ℕ, u ^ A_pow ≤ C_mul * (v + 1) ^ B_pow → u.size ≤ S_cap v := by
    intro u v h
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp [S_cap]
    · have h1 : 2 ^ (u.size - 1) ≤ u := Nat.lt_size.mp (by have := Nat.size_pos.mpr hu; omega)
      have h2 : 2 ^ ((u.size - 1) * A_pow) ≤ u ^ A_pow := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left h1 A_pow
      have hvB : (v + 1) ^ B_pow ≤ 2 ^ (B_pow * (v + 1).size) := by
        rw [Nat.mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_size_self (v + 1)).le B_pow
      have h3 : C_mul * (v + 1) ^ B_pow < 2 ^ (C_mul + B_pow * (v + 1).size) := by
        rw [pow_add]
        exact (Nat.mul_le_mul_left C_mul hvB).trans_lt
          (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _))
      have hexp : (u.size - 1) * A_pow < C_mul + B_pow * (v + 1).size :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp ((h2.trans h).trans_lt h3)
      have hle : u.size - 1 ≤ (u.size - 1) * A_pow := Nat.le_mul_of_pos_right _ hA
      dsimp only [S_cap]
      omega
  have husz : ComputableInO (fun p : ℕ × ℕ => p.1.size) (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length) :=
    ((ComputableInO.lengthNat.comp_linear
      ((ComputableInO.of_eq (encIn := encNat) (encMid := encBits) fun _ => rfl).comp_linear
        (ComputableInO.fst encNat encNat))).of_enc_eq (g := fun p : ℕ × ℕ => p.1.size) fun p =>
      congrArg encNat (Nat.size_eq_bits_len p.1).symm).mono 4
      (fun p => by simp only [length_encProd]; omega)
      (fun p => by simp only [length_encProd]; omega)
  have hvsz : ComputableInO (fun p : ℕ × ℕ => (p.2 + 1).size) (encProd encNat encNat) encNat
      (fun p => (encProd encNat encNat p).length) (fun p => (encProd encNat encNat p).length) := by
    have hsucc := (ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear
      (ComputableInO.snd encNat encNat)
    have h := ComputableInO.lengthNat.comp_linear
      ((ComputableInO.of_eq (encIn := encNat) (encMid := encBits) fun _ => rfl).comp_linear hsucc)
    exact (h.of_enc_eq (g := fun p : ℕ × ℕ => (p.2 + 1).size) fun p =>
      congrArg encNat (Nat.size_eq_bits_len (p.2 + 1)).symm).mono 4
      (fun p => by have := length_encNat_add_le p.2 1; simp only [length_encProd]; omega)
      (fun p => by have := length_encNat_add_le p.2 1; simp only [length_encProd]; omega)
  have hle_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encProd encNat encNat) encBool :=
    (ComputableInO.of_linear ComputableInDegree.natLe).computableInPolyTime .self .self
  have hcmp_sz_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ C_mul + B_pow * p.2 + 2))
      (encProd encNat encNat) encBool :=
    hle_pt.comp ((ComputableInPolyTime.fst encNat encNat).prod
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' (.const C_mul)
          (ComputableInPolyTime.binary_mul' (.const B_pow)
            (ComputableInPolyTime.snd encNat encNat)))
        (.const 2)))
  obtain ⟨Tsz, Ssz, hTsz, hSsz, hcmp_sz⟩ := hcmp_sz_pt.exists_computableInO
  obtain ⟨csz, dsz, hTsz_le⟩ := hTsz.exists_le
  obtain ⟨csz', dsz', hSsz_le⟩ := hSsz.exists_le
  obtain ⟨Csz_log, hCsz_log⟩ := Nat.size_pow_le_const_mul (max dsz dsz')
  have hscreen : ComputableInO (fun p : ℕ × ℕ => decide (p.1.size ≤ S_cap p.2))
      (encProd encNat encNat) encBool
      (fun p => (encProd encNat encNat p).length + (p.2 + 1))
      (fun p => (encProd encNat encNat p).length + (p.2 + 1)) := by
    let cM := csz + csz' + 1
    let dM := max dsz dsz'
    let K := cM * 4 ^ dM * Csz_log + 16
    have hbd (F : ℕ × ℕ → ℕ) (hF : ∀ q, F q ≤ cM * ((encProd encNat encNat q).length + 1) ^ dM)
        (p : ℕ × ℕ) :
        (encProd encNat encNat p).length + (encProd encNat encNat p).length +
          F (p.1.size, (p.2 + 1).size) ≤
          K * ((encProd encNat encNat p).length + (p.2 + 1) + 1) := by
      have hlen_sz : (encProd encNat encNat (p.1.size, (p.2 + 1).size)).length + 1 ≤
          4 * ((encProd encNat encNat p).length.size + 1) := by
        have hp1 : (encNat p.1).length = p.1.size := length_encNat_eq_size p.1
        have hp2 : (encNat p.2).length = p.2.size := length_encNat_eq_size p.2
        have hv1 : (p.2 + 1).size ≤ p.2.size + 1 := by
          rw [Nat.size_le, pow_succ]
          have := Nat.lt_size_self p.2
          omega
        have h1 : (encNat p.1.size).length ≤ (encProd encNat encNat p).length.size := by
          rw [length_encNat_eq_size]
          exact Nat.size_le_size (by rw [length_encProd, hp1]; omega)
        have h2 : (encNat (p.2 + 1).size).length ≤ (encProd encNat encNat p).length.size + 1 := by
          rw [length_encNat_eq_size]
          have h3 : ((encProd encNat encNat p).length + 1).size ≤
              (encProd encNat encNat p).length.size + 1 := by
            rw [Nat.size_le, pow_succ]
            have := Nat.lt_size_self (encProd encNat encNat p).length
            omega
          exact (Nat.size_le_size (by rw [length_encProd, hp2]; omega)).trans h3
        have hp_len := length_encProd (enc₁ := encNat) (enc₂ := encNat) (p.1.size, (p.2 + 1).size)
        dsimp only at hp_len
        omega
      have hFp : F (p.1.size, (p.2 + 1).size) ≤
          cM * 4 ^ dM * Csz_log * ((encProd encNat encNat p).length + 1) :=
        calc F (p.1.size, (p.2 + 1).size)
            ≤ cM * (4 * ((encProd encNat encNat p).length.size + 1)) ^ dM :=
              (hF _).trans (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left hlen_sz dM))
          _ = cM * (4 ^ dM * ((encProd encNat encNat p).length.size + 1) ^ dM) := by rw [mul_pow]
          _ ≤ cM * (4 ^ dM * (Csz_log * ((encProd encNat encNat p).length + 1))) :=
              Nat.mul_le_mul_left cM (Nat.mul_le_mul_left _ (hCsz_log _))
          _ = _ := by ring
      have hL : (encProd encNat encNat p).length + 1 ≤
          (encProd encNat encNat p).length + (p.2 + 1) + 1 := by omega
      have h2 : (encProd encNat encNat p).length + (encProd encNat encNat p).length +
          cM * 4 ^ dM * Csz_log * ((encProd encNat encNat p).length + 1) ≤
          K * ((encProd encNat encNat p).length + 1) := by
        dsimp only [K]
        nlinarith
      exact ((Nat.add_le_add_left hFp _).trans h2).trans (Nat.mul_le_mul_left K hL)
    exact (hcmp_sz.comp (husz.prod hvsz)).mono K
      (hbd Tsz fun q => (hTsz_le q).trans (Nat.mul_le_mul (by dsimp only [cM]; omega)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dsz dsz'))))
      (hbd Ssz fun q => (hSsz_le q).trans (Nat.mul_le_mul (by dsimp only [cM]; omega)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dsz dsz'))))
  have hexact_pt : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (p.1 ^ A_pow ≤ C_mul * (p.2 + 1) ^ B_pow))
      (encProd encNat encNat) encBool :=
    hle_pt.comp
      ((ComputableInPolyTime.binary_pow' (.fst encNat encNat) (.const A_pow)).prod
        (ComputableInPolyTime.binary_mul' (.const C_mul)
          (ComputableInPolyTime.binary_pow'
            (ComputableInPolyTime.binary_add' (.snd encNat encNat) (.const 1)) (.const B_pow))))
  obtain ⟨Tex, Sex, hTex, hSex, hexact⟩ := hexact_pt.exists_computableInO
  obtain ⟨cex, dex, hTex_le⟩ := hTex.exists_le
  obtain ⟨cex', dex', hSex_le⟩ := hSex.exists_le
  obtain ⟨Cex_log, hCex_log⟩ := Nat.size_pow_le_const_mul (max dex dex')
  have hite := hscreen.ite hexact
    (ComputableInO.const (encIn := encProd encNat encNat) (encMid := encBool) false)
  let cM := cex + cex' + 1
  let dM := max dex dex'
  let M_cap := 2 * C_mul + 4 * B_pow + 10
  let K2 := cM * M_cap ^ dM * Cex_log + 16
  have hbd2 (F : ℕ × ℕ → ℕ) (hF : ∀ q, F q ≤ cM * ((encProd encNat encNat q).length + 1) ^ dM)
      (p : ℕ × ℕ) :
      (encProd encNat encNat p).length + (p.2 + 1) +
        (if decide (p.1.size ≤ S_cap p.2) = true then F p else (encProd encNat encNat p).length) ≤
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
      have hFp : F p ≤ cM * M_cap ^ dM * Cex_log * (p.2 + 1) :=
        calc F p ≤ cM * (M_cap * (p.2.size + 1)) ^ dM :=
              (hF p).trans (Nat.mul_le_mul_left cM (Nat.pow_le_pow_left hlen dM))
          _ = cM * (M_cap ^ dM * (p.2.size + 1) ^ dM) := by rw [mul_pow]
          _ ≤ cM * (M_cap ^ dM * (Cex_log * (p.2 + 1))) :=
              Nat.mul_le_mul_left cM (Nat.mul_le_mul_left _ (hCex_log p.2))
          _ = _ := by ring
      have hP : p.2 + 1 ≤ (encProd encNat encNat p).length + (p.2 + 1) + 1 := by omega
      have hFp2 := hFp.trans (Nat.mul_le_mul_left _ hP)
      dsimp only [K2]
      nlinarith
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : 0 ≤ cM * M_cap ^ dM * Cex_log := Nat.zero_le _
      dsimp only [K2]
      nlinarith
  refine (hite.of_enc_eq fun p => ?_).mono K2
    (hbd2 Tex fun q => (hTex_le q).trans (Nat.mul_le_mul (by dsimp only [cM]; omega)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dex dex'))))
    (hbd2 Sex fun q => (hSex_le q).trans (Nat.mul_le_mul (by dsimp only [cM]; omega)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dex dex'))))
  by_cases hs : p.1.size ≤ S_cap p.2
  · simp [hs]
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ p.1 ^ A_pow ≤ C_mul * (p.2 + 1) ^ B_pow := fun h => hs (hsz_imp p.1 p.2 h)
    simp [hnot]

/-! ### Typed block-transition input and guarded step -/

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

section BlockEncHelpers

variable {π : Type}

/-- Canonical right-nested framed tuple encoding of `BlockQuery π` in declaration order
`(param, (startCfg, (nextBits, (stepBits, pad))))` under `eP`, `eCfgOut`, `encBits`, `encBits`,
and `encBits`. -/
enc_structure encBlk (eP : π ↪ List Bool) : BlockQuery π where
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
  have hplen : (eP q.param).length ≤ (encBlk eP q).length :=
    encBlk_param_length_le eP q
  refine ⟨hstep, (lookStep d look q.param)^[ofBits q.stepBits] q.startCfg, ?_, hnext.symm⟩
  dsimp only [guardedEnd]
  rw [guardedStep_iterate_of_honest hplen hcap_log hhon]

private lemma wTime_le_blk (d : Desc) (c : SCfg) (o : Option ℕ) (ho : (eSym o).length ≤ 2)
    (hk : c.workTapes.length ≤ descLen d) :
    wTime ((d, c), o) ≤ (2 * descLen d + 1) * (descLen d + 1) *
      (4 * descLen d + 2 * (eCfg c).length + 12) + ((encNat c.inputPos).length + 1) ^ 2 := by
  have ht := table_le d
  have hl : (eWCtx ((d, c), o)).length + 1 ≤ 4 * descLen d + 2 * (eCfg c).length + 12 := by
    simp only [eWCtx, descLen, length_encProd] at *
    omega
  unfold wTime
  simp only [WCtx.cfg, WCtx.desc]
  have h₁ : c.workTapes.length + d.table.length + 1 ≤ 2 * descLen d + 1 := by omega
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul h₁ (le_refl ((eDesc d).length + 1))) hl
  exact Nat.add_le_add_right h₂ _

/-- Linear-time bitstring equality via `Internal.NativeCompiler.wordEqT`. -/
theorem bitsEq_inO :
    ComputableInO (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
  (Internal.NativeCompiler.wordEqT.computableInDegree fun p =>
    (Internal.NativeCompiler.wordEqT_run_q₀ p.1 p.2).symm).inO_one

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
  obtain ⟨C_cap, hC_cap⟩ := hcapP_inO.length_le_time
  let eSt := eGuardedState eP
  let D := descLen d
  let c0Len := (eCfgOut (init d, [])).length
  have hp := eGuardedState_param_inO eP
  have hcap := eGuardedState_cap_inO eP
  have hoc := eGuardedState_cfg_inO eP
  have hisSome := (ComputableInDegree.isSome eCfgOut).inO_one.comp_linear hoc
  have hdef_len (st : GuardedState π) :
      (eCfgOut (st.cfg.getD (init d, []))).length ≤ (eSt st).length + c0Len := by
    rcases st with ⟨p, cap, _ | c⟩
    · simp only [Option.getD_none, c0Len]; omega
    · have hcfg := eGuardedState_cfg_length_le eP ⟨p, cap, some c⟩
      simp only [Option.getD_some, encOption_some, List.length_cons] at hcfg ⊢
      exact (Nat.le_of_succ_le hcfg).trans (Nat.le_add_right _ _)
  have hdef : ComputableInO (fun st : GuardedState π => st.cfg.getD (init d, [])) eSt eCfgOut
      (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    have h := (ComputableInDegree.optionElim_one (encA := encOption eCfgOut) (encB := eCfgOut)
      (encC := eCfgOut) (body := fun _ c => c) ComputableInDegree.id'
      (ComputableInDegree.const (encIn := encOption eCfgOut) (encMid := eCfgOut)
        (init d, [])).mono
      (ComputableInDegree.snd (encOption eCfgOut) eCfgOut)).inO_one
    have h2 := h.of_enc_eq (g := fun o : Option (SCfg × List ℕ) => o.getD (init d, []))
      fun o => by cases o <;> rfl
    refine (h2.comp_linear hoc).mono (c0Len + 8) (fun st => ?_) (fun st => ?_) <;>
      · have h1 := eGuardedState_cfg_length_le eP st
        dsimp only [Function.comp_apply, eSt] at h1 ⊢
        nlinarith
  have hlen_p : ComputableInO (fun st : GuardedState π => (eP st.param).length)
      eSt encNat (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    have h := ComputableInO.lengthNat.comp_linear
      ((ComputableInO.of_eq (encIn := eP) (encMid := encBits) fun _ => rfl).comp_linear hp)
    exact h.mono 4 (fun _ => by dsimp only [eSt]; omega) (fun _ => by dsimp only [eSt]; omega)
  have hlen_c : ComputableInO (fun st : GuardedState π =>
      (eCfgOut (st.cfg.getD (init d, []))).length) eSt encNat
      (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    have h := ComputableInO.lengthNat.comp_linear
      ((ComputableInO.of_eq (encIn := eCfgOut) (encMid := encBits) fun _ => rfl).comp_linear hdef)
    exact h.mono 4 (fun _ => by omega) (fun _ => by omega)
  have hg0 : ComputableInO (fun st : GuardedState π => decide ((eP st.param).length ≤ st.cap))
      eSt encBool (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    refine ((ComputableInO.of_linear ComputableInDegree.natLe).comp_linear
      (hlen_p.prod hcap)).mono 16 (fun st => ?_) (fun st => ?_) <;>
      · have h1 : (encNat (eP st.param).length).length ≤ (eSt st).length := by
          rw [length_encNat_eq_size]
          have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := (eP st.param).length))
          have := eGuardedState_param_length_le eP st
          dsimp only [eSt]; omega
        have h2 := eGuardedState_cap_length_le eP st
        simp only [eSt] at h1 ⊢; omega
  have hg1 : ComputableInO (fun st : GuardedState π =>
      decide ((eCfgOut (st.cfg.getD (init d, []))).length ≤ st.cap)) eSt encBool
      (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    refine ((ComputableInO.of_linear ComputableInDegree.natLe).comp_linear
      (hlen_c.prod hcap)).mono (4 * c0Len + 16) (fun st => ?_) (fun st => ?_) <;>
      · have h1 : (encNat (eCfgOut (st.cfg.getD (init d, []))).length).length ≤
            (eSt st).length + c0Len := by
          rw [length_encNat_eq_size]
          have hsz := Nat.size_le.mpr
            (Nat.lt_two_pow_self (n := (eCfgOut (st.cfg.getD (init d, []))).length))
          have hle := hdef_len st; omega
        have h2 := eGuardedState_cap_length_le eP st
        simp only [eSt] at h1 ⊢; nlinarith
  have hcf := hdef.fst'.of_enc_eq (encC := eCfgFields)
    (g := fun st : GuardedState π => ((st.cfg.getD (init d, [])).1.state,
      (st.cfg.getD (init d, [])).1.inputPos, (st.cfg.getD (init d, [])).1.workTapes)) fun _ => rfl
  have hpos := hcf.snd'.fst'
  have hts := hcf.snd'.snd'
  have hout := hdef.snd'
  have hg2 : ComputableInO (fun st : GuardedState π =>
      decide ((st.cfg.getD (init d, [])).1.workTapes.length ≤ D)) eSt encBool
      (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    have hd := (ComputableInDegree.dropUnary eTape).inO_one.comp
      (hts.prod (ComputableInO.const (encIn := eSt) (encMid := encUnary) D))
    have he := ComputableInO.isEmpty' hd
    refine (he.of_enc_eq
      (g := fun st : GuardedState π => decide ((st.cfg.getD (init d, [])).1.workTapes.length ≤ D))
      fun st => congrArg encBool (by
        dsimp only [Function.comp_apply]
        by_cases h : (st.cfg.getD (init d, [])).1.workTapes.length ≤ D
        · simp [List.drop_eq_nil_iff, h]
        · simp [List.drop_eq_nil_iff, h])).mono (4 * D + 8 * c0Len + 16)
      (fun st => ?_) (fun st => ?_) <;>
      · have h1 : (encList eTape (st.cfg.getD (init d, [])).1.workTapes).length ≤
            (eSt st).length + c0Len := by
          have hdl := hdef_len st
          simp only [eCfgOut, eCfg_apply, length_encProd] at hdl; omega
        have h2 := length_encList_sublist eTape
          (List.drop_sublist D (st.cfg.getD (init d, [])).1.workTapes)
        dsimp only [Function.comp_apply]
        simp only [length_encProd, encUnary_apply, List.length_replicate, eSt] at h1 ⊢
        nlinarith
  have hcapP := hcapP_inO.comp_linear hp
  have hg3 : ComputableInO (fun st : GuardedState π =>
      decide ((st.cfg.getD (init d, [])).1.inputPos ≤ capP st.param)) eSt encBool
      (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    refine ((ComputableInO.of_linear ComputableInDegree.natLe).comp_linear
      (hpos.prod hcapP)).mono (4 * c0Len + 4 * C_cap + 16) (fun st => ?_) (fun st => ?_) <;>
      · have h1 : (encNat (st.cfg.getD (init d, [])).1.inputPos).length ≤
            (eSt st).length + c0Len := by
          have hdl := hdef_len st
          simp only [eCfgOut, eCfg_apply, length_encProd] at hdl; omega
        have h2 : (encNat (capP st.param)).length ≤ C_cap * ((eSt st).length + 1) :=
          (hC_cap st.param).trans (Nat.mul_le_mul_left C_cap
            (Nat.add_le_add_right (eGuardedState_param_length_le eP st) 1))
        simp only [eSt] at h1 h2 ⊢; nlinarith
  have hg4 : ComputableInO (fun st : GuardedState π =>
      decide ((st.cfg.getD (init d, [])).2.length ≤ 1)) eSt encBool
      (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    have hd := (ComputableInDegree.dropUnary encUnary).inO_one.comp
      (hout.prod (ComputableInO.const (encIn := eSt) (encMid := encUnary) 1))
    have he := ComputableInO.isEmpty' hd
    refine (he.of_enc_eq
      (g := fun st : GuardedState π => decide ((st.cfg.getD (init d, [])).2.length ≤ 1))
      fun st => congrArg encBool (by
        dsimp only [Function.comp_apply]
        cases h : (st.cfg.getD (init d, [])).2 with
        | nil => simp
        | cons a l =>
          cases l with
          | nil => simp
          | cons b l => simp)).mono (8 * c0Len + 20)
      (fun st => ?_) (fun st => ?_) <;>
      · have h1 : (encList encUnary (st.cfg.getD (init d, [])).2).length ≤
            (eSt st).length + c0Len := by
          have hdl := hdef_len st
          simp only [eCfgOut, length_encProd] at hdl; omega
        have h2 := length_encList_sublist encUnary
          (List.drop_sublist 1 (st.cfg.getD (init d, [])).2)
        dsimp only [Function.comp_apply]
        simp only [length_encProd, encUnary_apply, List.length_replicate, eSt] at h1 ⊢
        nlinarith
  have hcapP_len : ComputableInO (fun st : GuardedState π => (encNat (capP st.param)).length)
      eSt encNat (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    have h := ComputableInO.lengthNat.comp_linear
      ((ComputableInO.of_eq (encIn := encNat) (encMid := encBits) fun _ => rfl).comp_linear hcapP)
    refine h.mono (4 * C_cap + 16) (fun st => ?_) (fun st => ?_) <;>
      · have h2 : (encNat (capP st.param)).length ≤ C_cap * ((eSt st).length + 1) :=
          (hC_cap st.param).trans (Nat.mul_le_mul_left C_cap
            (Nat.add_le_add_right (eGuardedState_param_length_le eP st) 1))
        dsimp only [Function.comp_apply, eSt] at h2 ⊢; nlinarith
  have hcap_sz : ComputableInO (fun st : GuardedState π => st.cap.size) eSt encNat
      (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    have h := ComputableInO.lengthNat.comp_linear
      ((ComputableInO.of_eq (encIn := encNat) (encMid := encBits) fun _ => rfl).comp_linear hcap)
    refine (h.of_enc_eq (g := fun st : GuardedState π => st.cap.size)
      fun st => congrArg encNat (Nat.size_eq_bits_len st.cap).symm).mono 8
      (fun st => ?_) (fun st => ?_) <;>
      · have h1 := eGuardedState_cap_length_le eP st
        dsimp only [Function.comp_apply, eSt] at h1 ⊢; omega
  have hg5 : ComputableInO (fun st : GuardedState π =>
      decide ((encNat (capP st.param)).length ≤ K_log * (st.cap.size + 1))) eSt encBool
      (fun st => (eSt st).length) (fun st => (eSt st).length) := by
    have h := (powMulLeGuard_inO 1 1 K_log Nat.one_pos).comp (hcapP_len.prod hcap_sz)
    refine (h.of_enc_eq
      (g := fun st : GuardedState π =>
        decide ((encNat (capP st.param)).length ≤ K_log * (st.cap.size + 1)))
      fun st => by simp only [Function.comp_apply, pow_one]).mono
      (8 * C_cap + 16) (fun st => ?_) (fun st => ?_) <;>
      · have h1 : (encNat (encNat (capP st.param)).length).length ≤
            C_cap * ((eSt st).length + 1) := by
          rw [length_encNat_eq_size]
          have hsz := Nat.size_le.mpr (Nat.lt_two_pow_self (n := (encNat (capP st.param)).length))
          exact hsz.trans ((hC_cap st.param).trans (Nat.mul_le_mul_left C_cap
            (Nat.add_le_add_right (eGuardedState_param_length_le eP st) 1)))
        have h2 : st.cap.size ≤ (eSt st).length := by
          rw [← length_encNat_eq_size]; exact eGuardedState_cap_length_le eP st
        have h3 : (encNat st.cap.size).length ≤ st.cap.size := by
          rw [length_encNat_eq_size]; exact Nat.size_le.mpr Nat.lt_two_pow_self
        have hpair := length_encProd (enc₁ := encNat) (enc₂ := encNat)
          ((encNat (capP st.param)).length, st.cap.size)
        dsimp only [Function.comp_apply, eSt] at h1 h2 hpair ⊢; nlinarith
  have hguard := hisSome.and' (hg0.and' (hg1.and' (hg2.and' (hg3.and' (hg4.and' hg5)))))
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
  have hthen := hchk_c'.ite hsome_c' hnone_st
  have hres_oc := hguard.ite hthen hnone_st
  have hall := (eGuardedState_mk_inO eP hp hcap hres_oc).of_enc_eq
    (g := guardedStep eP d look capP K_log) fun st => by
    apply congrArg eSt
    rcases st with ⟨p, cap, _ | c⟩
    · simp [guardedStep]
    · dsimp only [guardedStep, D, Function.comp_apply]
      simp only [Option.isSome_some, Option.getD_some, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      split_ifs <;> simp_all
  obtain ⟨C_step, hC_step⟩ := (lookStep_inO d look hlook).length_le_time
  set M_D := (2 * D + 1) * (D + 1) * (4 * D + 20)
  set K_L := (K_log + 2) ^ 2
  set M_lt := (L_cap + 1) * K_L * (M_D + 10)
  set K_all := 100 * (C_step + 1) * (M_lt + 10) + 1000
  refine (fun hbound => hall.mono K_all hbound hbound) fun st => ?_
  clear hp hcap hoc hisSome hdef hlen_p hlen_c hg0 hg1 hcf hpos hts hout hg2 hcapP hg3 hg4
    hcapP_len hcap_sz hg5 hguard hstep_c hlen_c' hchk_c' hsome_c' hnone_st hthen hres_oc hall
  by_cases hcond : st.cfg.isSome ∧ (eP st.param).length ≤ st.cap ∧
      (eCfgOut (st.cfg.getD (init d, []))).length ≤ st.cap ∧
      (st.cfg.getD (init d, [])).1.workTapes.length ≤ D ∧
      (st.cfg.getD (init d, [])).1.inputPos ≤ capP st.param ∧
      (st.cfg.getD (init d, [])).2.length ≤ 1 ∧
      (encNat (capP st.param)).length ≤ K_log * (st.cap.size + 1)
  · rcases hcond with ⟨hsome, g0, g1, g2, g3, g4, g5⟩
    have hg_true : (st.cfg.isSome && (decide ((eP st.param).length ≤ st.cap) &&
        (decide ((eCfgOut (st.cfg.getD (init d, []))).length ≤ st.cap) &&
        (decide ((st.cfg.getD (init d, [])).1.workTapes.length ≤ D) &&
        (decide ((st.cfg.getD (init d, [])).1.inputPos ≤ capP st.param) &&
        (decide ((st.cfg.getD (init d, [])).2.length ≤ 1) &&
        decide ((encNat (capP st.param)).length ≤ K_log * (st.cap.size + 1)))))))) = true := by
      simp only [hsome, g0, g1, g2, g3, g4, g5, decide_true, Bool.and_self]
    dsimp only [Function.comp_apply]
    simp only [hg_true, ↓reduceIte]
    set c := st.cfg.getD (init d, [])
    set W := (st.cap + 1) * (st.cap.size + 1) ^ 2
    have h1 : 1 ≤ (st.cap.size + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2 : 1 ≤ K_L := Nat.one_le_pow _ _ (by omega)
    have h3 : st.cap + 1 ≤ W := Nat.le_mul_of_pos_right _ h1
    have h4 : (st.cap.size + 1) ^ 2 ≤ W := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hlt_w : lookStepTime d look TL SL (st.param, c) ≤ M_lt * W := by
      have hsym := hsym_le st.param c.1.inputPos g3
      have hw := wTime_le_blk d c.1 _ hsym g2
      have htl := hTL_le st.param c.1.inputPos g3
      have hpos_le : (encNat c.1.inputPos).length ≤ (encNat (capP st.param)).length :=
        length_encNat_mono g3
      have hcfg_le : (eCfg c.1).length ≤ st.cap := by
        simp only [eCfgOut, length_encProd] at g1; omega
      have hlog_sq : ((encNat (capP st.param)).length + 1) ^ 2 ≤ K_L * (st.cap.size + 1) ^ 2 := by
        calc ((encNat (capP st.param)).length + 1) ^ 2
            ≤ ((K_log + 2) * (st.cap.size + 1)) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
          _ = K_L * (st.cap.size + 1) ^ 2 := mul_pow _ _ _
      have hpos_sq : ((encNat c.1.inputPos).length + 1) ^ 2 ≤ K_L * W :=
        ((Nat.pow_le_pow_left (by omega) 2).trans hlog_sq).trans (Nat.mul_le_mul_left K_L h4)
      have htl2 : TL (st.param, c.1.inputPos) + SL (st.param, c.1.inputPos) ≤ L_cap * K_L * W := by
        calc TL (st.param, c.1.inputPos) + SL (st.param, c.1.inputPos)
            ≤ L_cap * ((eP st.param).length + 1) * ((encNat (capP st.param)).length + 1) ^ 2 := htl
          _ ≤ L_cap * (st.cap + 1) * (K_L * (st.cap.size + 1) ^ 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left L_cap (by omega)) hlog_sq
          _ = L_cap * K_L * W := by dsimp only [W]; ring
      have hw2 : (2 * D + 1) * (D + 1) * (4 * D + 2 * (eCfg c.1).length + 12) ≤ M_D * W := by
        have ha : 4 * D + 2 * (eCfg c.1).length + 12 ≤ (4 * D + 20) * W := by
          have : 2 * (eCfg c.1).length + 12 ≤ 20 * W := by omega
          have : 4 * D ≤ 4 * D * W := Nat.le_mul_of_pos_right _ (by omega)
          have : (4 * D + 20) * W = 4 * D * W + 20 * W := Nat.add_mul _ _ _
          omega
        calc (2 * D + 1) * (D + 1) * (4 * D + 2 * (eCfg c.1).length + 12)
            ≤ (2 * D + 1) * (D + 1) * ((4 * D + 20) * W) := Nat.mul_le_mul_left _ ha
          _ = M_D * W := by dsimp only [M_D]; ring
      have hL_Mlt : L_cap * K_L * W + M_D * W + K_L * W + 2 * W ≤ M_lt * W := by
        have hsum : L_cap * K_L + M_D + K_L + 2 ≤ M_lt := by
          have ha : (L_cap + 1) * K_L * (M_D + 10) =
              (L_cap + 1) * K_L * M_D + 10 * ((L_cap + 1) * K_L) := by ring
          have hb : L_cap * K_L + K_L = (L_cap + 1) * K_L := by ring
          have h1' : 1 ≤ (L_cap + 1) * K_L := Nat.mul_pos (Nat.succ_pos _) h2
          have hc : M_D ≤ (L_cap + 1) * K_L * M_D := Nat.le_mul_of_pos_left M_D h1'
          dsimp only [M_lt]; omega
        calc L_cap * K_L * W + M_D * W + K_L * W + 2 * W
            = (L_cap * K_L + M_D + K_L + 2) * W := by ring
          _ ≤ M_lt * W := Nat.mul_le_mul_right W hsum
      dsimp only [lookStepTime]; dsimp only [D] at hw2; omega
    have hpair_pc : (encProd eP (encProd eCfg (encList encUnary)) (st.param, c)).length ≤
        3 * st.cap + 1 := by
      have hp := length_encProd (enc₁ := eP) (enc₂ := encProd eCfg (encList encUnary)) (st.param, c)
      dsimp only [eCfgOut] at g1 hp; omega
    have hc'_len : (eCfgOut (lookStep d look st.param c)).length ≤
        C_step * (3 * st.cap + 1 + lookStepTime d look TL SL (st.param, c) + 1) :=
      (hC_step (st.param, c)).trans (Nat.mul_le_mul_left C_step (by omega))
    have hc'_len2 : (eCfgOut (lookStep d look st.param c)).length ≤ C_step * ((M_lt + 4) * W) := by
      refine hc'_len.trans (Nat.mul_le_mul_left C_step ?_)
      have : (M_lt + 4) * W = M_lt * W + 4 * W := Nat.add_mul _ _ _; omega
    have hcap_enc := eGuardedState_cap_length_le eP st
    have hpair_chk : (encProd encNat encNat
        ((eCfgOut (lookStep d look st.param c)).length, st.cap)).length ≤
        2 * (eCfgOut (lookStep d look st.param c)).length + 1 + (eSt st).length := by
      have hp := length_encProd (enc₁ := encNat) (enc₂ := encNat)
        ((eCfgOut (lookStep d look st.param c)).length, st.cap)
      have hsz : (encNat (eCfgOut (lookStep d look st.param c)).length).length ≤
          (eCfgOut (lookStep d look st.param c)).length := by
        rw [length_encNat_eq_size]; exact Nat.size_le.mpr Nat.lt_two_pow_self
      dsimp only [eSt] at hcap_enc hp ⊢; omega
    have hK_W : 100 * ((C_step + 1) * ((M_lt + 10) * W)) ≤
        K_all * ((eSt st).length + W + 1) := by
      have h1' : 100 * (C_step + 1) * (M_lt + 10) ≤ K_all := by dsimp only [K_all]; omega
      calc 100 * ((C_step + 1) * ((M_lt + 10) * W))
          = (100 * (C_step + 1) * (M_lt + 10)) * W := by ring
        _ ≤ K_all * W := Nat.mul_le_mul_right W h1'
        _ ≤ K_all * ((eSt st).length + W + 1) := Nat.mul_le_mul_left K_all (by omega)
    have hK_E : 1000 * ((eSt st).length + W + 1) ≤ K_all * ((eSt st).length + W + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [K_all]; omega)
    have hCW_le : C_step * ((M_lt + 4) * W) ≤ (C_step + 1) * ((M_lt + 10) * W) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right W (by omega))
    have hMW_le : M_lt * W ≤ (C_step + 1) * ((M_lt + 10) * W) :=
      (Nat.mul_le_mul_right W (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hW_le' : W ≤ (C_step + 1) * ((M_lt + 10) * W) := by
      have : 1 ≤ (C_step + 1) * (M_lt + 10) := Nat.mul_pos (Nat.succ_pos _) (by omega)
      calc W ≤ (C_step + 1) * (M_lt + 10) * W := Nat.le_mul_of_pos_left W this
        _ = (C_step + 1) * ((M_lt + 10) * W) := Nat.mul_assoc _ _ _
    have hfold_c : st.cfg.getD (init d, []) = c := rfl
    split_ifs <;> (rw [hfold_c]; dsimp only [eSt] at hpair_chk hK_W hK_E ⊢; omega)
  · have hg_false : (st.cfg.isSome && (decide ((eP st.param).length ≤ st.cap) &&
        (decide ((eCfgOut (st.cfg.getD (init d, []))).length ≤ st.cap) &&
        (decide ((st.cfg.getD (init d, [])).1.workTapes.length ≤ D) &&
        (decide ((st.cfg.getD (init d, [])).1.inputPos ≤ capP st.param) &&
        (decide ((st.cfg.getD (init d, [])).2.length ≤ 1) &&
        decide ((encNat (capP st.param)).length ≤ K_log * (st.cap.size + 1)))))))) = false := by
      by_contra htrue
      rw [Bool.not_eq_false] at htrue
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
      rcases htrue with ⟨h0, h1, h2, h3, h4, h5, h6⟩
      exact hcond ⟨h0, h1, h2, h3, h4, h5, h6⟩
    dsimp only [Function.comp_apply]
    simp only [hg_false, Bool.false_eq_true, ↓reduceIte]
    have : 100 * ((eSt st).length + (st.cap + 1) * (st.cap.size + 1) ^ 2 + 1) ≤
        K_all * ((eSt st).length + (st.cap + 1) * (st.cap.size + 1) ^ 2 + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [K_all]; omega)
    dsimp only [eSt] at this ⊢; omega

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
  let eQ := encBlk eP
  let eSt := eGuardedState eP
  have hst_inO := guardedStep_inO d hlook hcapP_inO hsym_le hTL_le K_log
  have hN_inO : ComputableInO (fun q : BlockQuery π => (eQ q).length) eQ encNat
      (fun q => (eQ q).length) (fun q => (eQ q).length) :=
    (ComputableInO.lengthNat.comp_linear (ComputableInO.of_eq (encIn := eQ)
      (encMid := encBits) fun _ => rfl)).mono 4 (fun _ => by omega) (fun _ => by omega)
  have hbw_nat : ComputableInO (fun q : BlockQuery π => ofBits q.stepBits) eQ encNat
      (fun q => (eQ q).length) (fun q => (eQ q).length) :=
    ComputableInO.bitsToNat.comp_linear (encBlk_stepBits_inO eP)
  have hpow_ok : ComputableInO (fun q : BlockQuery π =>
      decide ((ofBits q.stepBits) ^ A_pow ≤ ((eQ q).length + 1) ^ B_pow))
      eQ encBool (fun q => (eQ q).length) (fun q => (eQ q).length) := by
    have h := (powMulLeGuard_inO A_pow B_pow 1 hA).comp (hbw_nat.prod hN_inO)
    refine (h.of_enc_eq (g := fun q : BlockQuery π =>
      decide ((ofBits q.stepBits) ^ A_pow ≤ ((eQ q).length + 1) ^ B_pow)) fun q => by
        simp only [Function.comp_apply, Nat.one_mul]).mono 32 (fun q => ?_) (fun q => ?_) <;>
      · have h1 : (encNat (ofBits q.stepBits)).length ≤ (eQ q).length :=
          (length_encNat_ofBits_le q.stepBits).trans (encBlk_stepBits_length_le eP q)
        have h2 : (encNat (eQ q).length).length ≤ (eQ q).length := by
          rw [length_encNat_eq_size]
          exact Nat.size_le.mpr Nat.lt_two_pow_self
        have hpair := length_encProd (enc₁ := encNat) (enc₂ := encNat)
          (ofBits q.stepBits, (eQ q).length)
        dsimp only at hpair
        omega
  have hn_steps : ComputableInO (fun q : BlockQuery π =>
      if (ofBits q.stepBits) ^ A_pow ≤ ((eQ q).length + 1) ^ B_pow then
        ofBits q.stepBits
      else 0) eQ encNat (fun q => (eQ q).length) (fun q => (eQ q).length) := by
    have h := hpow_ok.ite hbw_nat (ComputableInO.const (encIn := eQ) (encMid := encNat) 0)
    refine (h.of_enc_eq fun q => by
      by_cases hp : (ofBits q.stepBits) ^ A_pow ≤ ((eQ q).length + 1) ^ B_pow
      · simp only [hp, decide_true, ↓reduceIte]
      · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]).mono 8
      (fun q => ?_) (fun q => ?_) <;>
      · by_cases hp : (ofBits q.stepBits) ^ A_pow ≤ ((eQ q).length + 1) ^ B_pow
        · simp only [hp, decide_true, ↓reduceIte]
          omega
        · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
          omega
  have hinit_st : ComputableInO (fun q : BlockQuery π =>
      GuardedState.mk q.param (eQ q).length (some q.startCfg)) eQ eSt
      (fun q => (eQ q).length) (fun q => (eQ q).length) := by
    have h2 := (ComputableInDegree.optionSome (enc₁ := eCfgOut)
      (enc := encOption eCfgOut)).inO_one.comp_linear (encBlk_startCfg_inO eP)
    exact (eGuardedState_mk_inO eP (encBlk_param_inO eP) hN_inO h2).mono 8
      (fun _ => by dsimp only [eQ]; omega) (fun _ => by dsimp only [eQ]; omega)
  let N_fn (q : BlockQuery π) := (eQ q).length
  have hst_len_le (q : BlockQuery π) (k : ℕ) :
      (eSt ((guardedStep eP d look capP K_log)^[k]
        ⟨q.param, N_fn q, some q.startCfg⟩)).length ≤ 6 * (N_fn q + 1) := by
    obtain ⟨h1, h2⟩ := guardedStep_iterate_fst_eq eP d look capP K_log q.param (N_fn q)
      (some q.startCfg) k
    have hc0 : (eCfgOut q.startCfg).length ≤ N_fn q := encBlk_startCfg_length_le eP q
    have hlen := guardedStep_iterate_len_le eP d look capP K_log q.param (N_fn q) q.startCfg hc0 k
    have hp_le : (eP q.param).length ≤ N_fn q := encBlk_param_length_le eP q
    have hN_enc : (encNat (N_fn q)).length ≤ N_fn q := by
      rw [length_encNat_eq_size]
      exact Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [eSt, eGuardedState_apply, eGuardedStateFields, length_encProd, h1, h2]
    omega
  have hiter_bd : ∀ q k,
      let st := (guardedStep eP d look capP K_log)^[k] ⟨q.param, N_fn q, some q.startCfg⟩
      (eSt st).length + (st.cap + 1) * (st.cap.size + 1) ^ 2 ≤
        10 * (N_fn q + 1) * ((N_fn q).size + 1) ^ 2 := by
    intro q k
    have h2 := (guardedStep_iterate_fst_eq eP d look capP K_log q.param (N_fn q)
      (some q.startCfg) k).2
    have hst_len := hst_len_le q k
    have hW : N_fn q + 1 ≤ (N_fn q + 1) * ((N_fn q).size + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
    dsimp only
    rw [h2]
    nlinarith
  have hit := ComputableInO.iterate
    (n := fun q : BlockQuery π =>
      if (ofBits q.stepBits) ^ A_pow ≤ (N_fn q + 1) ^ B_pow then ofBits q.stepBits else 0)
    (init := fun q : BlockQuery π => GuardedState.mk q.param (N_fn q) (some q.startCfg))
    (step := guardedStep eP d look capP K_log)
    (R := fun q => 10 * (N_fn q + 1) * ((N_fn q).size + 1) ^ 2)
    (Q := fun q => 10 * (N_fn q + 1) * ((N_fn q).size + 1) ^ 2)
    (B := fun q => 8 * (N_fn q + 1))
    hn_steps hinit_st hst_inO
    (fun q k _ => hiter_bd q k)
    (fun q k _ => hiter_bd q k)
    (fun q k _ => (hst_len_le q k).trans (by omega))
  have hoc_fin := (eGuardedState_cfg_inO eP).comp_linear hit
  have hsome_fin := (ComputableInDegree.isSome eCfgOut).inO_one.comp hoc_fin
  have hbits_fin :=
    ((ComputableInDegree.optionElim_one (encA := encOption eCfgOut) (encB := eCfgOut)
      (encC := encBits) (body := fun _ c => eCfgOut c) ComputableInDegree.id'
      (ComputableInDegree.const (encIn := encOption eCfgOut) (encMid := encBits) []).mono
      ((ComputableInDegree.of_eq (encIn := eCfgOut) (encMid := encBits) fun _ => rfl).comp
        (ComputableInDegree.snd (encOption eCfgOut) eCfgOut))).inO_one).comp hoc_fin
  have hwnext := encBlk_nextBits_inO eP
  have heq_w := bitsEq_inO.comp (hbits_fin.prod hwnext)
  have hdec := (hpow_ok.and' (hsome_fin.and' heq_w)).not'
  rw [mem_TISP_iff_computableInO]
  refine (hdec.of_enc_eq
      (g := indicator (BlockLang eP d look capP A_pow B_pow K_log)ᶜ)
      fun q => ?_).mono (400 * (B_pow + 2) ^ 2) (fun q => ?_) (fun q => ?_)
  · apply congrArg encBool
    unfold indicator
    by_cases hmem : q ∈ (BlockLang eP d look capP A_pow B_pow K_log)ᶜ
    · rw [ite_eq_left hmem]
      simp only [Set.mem_compl_iff, BlockLang, guardedEnd, Set.mem_ofPred_eq, not_and,
        not_exists] at hmem
      symm
      simp only [Function.comp_apply, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      by_cases hp : (ofBits q.stepBits) ^ A_pow ≤ ((encBlk eP q).length + 1) ^ B_pow
      · right
        simp only [N_fn, eQ, hp, ↓reduceIte]
        cases hres : ((guardedStep eP d look capP K_log)^[ofBits q.stepBits]
            ⟨q.param, (encBlk eP q).length, some q.startCfg⟩).cfg with
        | none =>
          left
          rfl
        | some c' =>
          right
          simp only [Option.elim_some]
          exact hmem hp c' hres
      · left
        exact hp
    · rw [ite_eq_right hmem]
      simp only [Set.mem_compl_iff, not_not, BlockLang, guardedEnd, Set.mem_ofPred_eq] at hmem
      rcases hmem with ⟨hp, c', hres, heq⟩
      symm
      simp only [Function.comp_apply, N_fn, eQ, hp, decide_true, ↓reduceIte, hres,
        Option.isSome_some, Option.elim_some, heq, Bool.and_self, Bool.not_true]
  all_goals
    set N := N_fn q
    set n_s := if (ofBits q.stepBits) ^ A_pow ≤ (N + 1) ^ B_pow then ofBits q.stepBits else 0
    have hn_le : n_s ≤ powRootFloor B_pow A_pow (N + 1) := by
      dsimp only [n_s]
      split_ifs with hp
      · exact le_powRootFloor_of_pow_le hA hp
      · exact Nat.zero_le _
    have hn_sz : (encNat n_s).length ≤ B_pow * (N.size + 1) + 1 := by
      rw [length_encNat_eq_size]
      have h1 : n_s ^ A_pow ≤ (N + 1) ^ B_pow := by
        dsimp only [n_s]
        split_ifs with hp
        · exact hp
        · rw [Nat.zero_pow hA]
          exact Nat.zero_le _
      rcases Nat.eq_zero_or_pos n_s with h0 | hpos
      · simp [h0]
      · have h2 : 2 ^ (n_s.size - 1) ≤ n_s :=
          Nat.lt_size.mp (by have := Nat.size_pos.mpr hpos; omega)
        have h3 : 2 ^ ((n_s.size - 1) * A_pow) ≤ (N + 1) ^ B_pow := by
          calc 2 ^ ((n_s.size - 1) * A_pow) = (2 ^ (n_s.size - 1)) ^ A_pow := pow_mul 2 _ _
            _ ≤ n_s ^ A_pow := Nat.pow_le_pow_left h2 A_pow
            _ ≤ (N + 1) ^ B_pow := h1
        have h4 : (N + 1) < 2 ^ (N.size + 1) := by
          rw [pow_succ]
          have := Nat.lt_size_self N
          omega
        rcases Nat.eq_zero_or_pos B_pow with rfl | hB
        · simp only [pow_zero] at h3
          have : (n_s.size - 1) * A_pow = 0 := by
            by_contra hne
            have : 2 ≤ 2 ^ ((n_s.size - 1) * A_pow) := by
              have hge : 1 ≤ (n_s.size - 1) * A_pow := by omega
              exact (show 2 = 2 ^ 1 by rfl).le.trans (Nat.pow_le_pow_right (by omega) hge)
            omega
          have : n_s.size - 1 = 0 := by rcases Nat.mul_eq_zero.mp this with h | h <;> omega
          omega
        · have h5 : (N + 1) ^ B_pow < 2 ^ (B_pow * (N.size + 1)) := by
            rw [Nat.mul_comm, pow_mul]
            exact Nat.pow_lt_pow_left h4 hB.ne'
          have hexp : (n_s.size - 1) * A_pow < B_pow * (N.size + 1) :=
            (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (h3.trans_lt h5)
          have hle : n_s.size - 1 ≤ (n_s.size - 1) * A_pow := Nat.le_mul_of_pos_right _ hA
          omega
    have hnsz_sq : ((encNat n_s).length + 1) ^ 2 ≤ (B_pow + 2) ^ 2 * (N.size + 1) ^ 2 := by
      calc ((encNat n_s).length + 1) ^ 2 ≤ ((B_pow + 2) * (N.size + 1)) ^ 2 :=
            Nat.pow_le_pow_left (by nlinarith) 2
        _ = _ := mul_pow _ _ _
    have hc0 : (eCfgOut q.startCfg).length ≤ N := encBlk_startCfg_length_le eP q
    have hlen_fin : (encOption eCfgOut ((guardedStep eP d look capP K_log)^[n_s]
        ⟨q.param, N, some q.startCfg⟩).cfg).length ≤ N + 1 :=
      guardedStep_iterate_len_le eP d look capP K_log q.param N q.startCfg hc0 n_s
    have hbits_len : (((guardedStep eP d look capP K_log)^[n_s]
        ⟨q.param, N, some q.startCfg⟩).cfg.elim [] (fun c => eCfgOut c)).length ≤ N + 1 := by
      cases h : ((guardedStep eP d look capP K_log)^[n_s] ⟨q.param, N, some q.startCfg⟩).cfg with
      | none => simp
      | some c' =>
        rw [h] at hlen_fin
        simp only [encOption_some, List.length_cons] at hlen_fin
        simp only [Option.elim_some]
        omega
    have hwn_len : q.nextBits.length ≤ N := encBlk_nextBits_length_le eP q
    have h1_sq : 1 ≤ (N.size + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hN_le : N + 1 ≤ (N + 1) * (N.size + 1) ^ 2 := Nat.le_mul_of_pos_right _ h1_sq
    have hR_le : 1 ≤ powRootFloor B_pow A_pow (N + 1) + 1 := Nat.succ_pos _
    have hW_le : (N + 1) * (N.size + 1) ^ 2 ≤
        (N + 1) * (N.size + 1) ^ 2 * (powRootFloor B_pow A_pow (N + 1) + 1) :=
      Nat.le_mul_of_pos_right _ hR_le
    dsimp only [Function.comp_apply]
    change _ ≤ _
    have hpair_eq : (encProd encBits encBits
        (((guardedStep eP d look capP K_log)^[n_s]
            ⟨q.param, N, some q.startCfg⟩).cfg.elim [] (fun c => eCfgOut c),
          q.nextBits)).length ≤ 3 * (N + 1) := by
      have hp := length_encProd (enc₁ := encBits) (enc₂ := encBits)
        (((guardedStep eP d look capP K_log)^[n_s]
            ⟨q.param, N, some q.startCfg⟩).cfg.elim [] (fun c => eCfgOut c),
          q.nextBits)
      dsimp only [encBits_apply] at hp
      omega
    have hb : 1 ≤ (B_pow + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h1_mul : (n_s + 1) * (10 * (N + 1) * (N.size + 1) ^ 2 + 8 * (N + 1) +
        ((encNat n_s).length + 1) ^ 2) ≤
        20 * (B_pow + 2) ^ 2 * ((N + 1) * (N.size + 1) ^ 2 *
          (powRootFloor B_pow A_pow (N + 1) + 1)) := by
      have ha : 10 * (N + 1) * (N.size + 1) ^ 2 + 8 * (N + 1) + ((encNat n_s).length + 1) ^ 2 ≤
          20 * (B_pow + 2) ^ 2 * ((N + 1) * (N.size + 1) ^ 2) := by
        have hc : (N.size + 1) ^ 2 ≤ (N + 1) * (N.size + 1) ^ 2 :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        nlinarith
      calc (n_s + 1) * (10 * (N + 1) * (N.size + 1) ^ 2 + 8 * (N + 1) +
            ((encNat n_s).length + 1) ^ 2)
          ≤ (powRootFloor B_pow A_pow (N + 1) + 1) *
              (20 * (B_pow + 2) ^ 2 * ((N + 1) * (N.size + 1) ^ 2)) :=
            Nat.mul_le_mul (by omega) ha
        _ = _ := by ring
    have hn_sz_le : (encNat n_s).length ≤ (B_pow + 2) ^ 2 * ((N + 1) * (N.size + 1) ^ 2) := by
      have : (encNat n_s).length ≤ ((encNat n_s).length + 1) ^ 2 :=
        (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)
      have hc : (N.size + 1) ^ 2 ≤ (N + 1) * (N.size + 1) ^ 2 :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      nlinarith
    have hfold_N : (eQ q).length = N := rfl
    have hfold_ns : (if (ofBits q.stepBits) ^ A_pow ≤ (N_fn q + 1) ^ B_pow then
        ofBits q.stepBits else 0) = n_s := rfl
    have hfold_Nfn : N_fn q = N := rfl
    rw [hfold_ns, hfold_Nfn, hfold_N]
    set S_w := (N + 1) * (N.size + 1) ^ 2
    set T_w := S_w * (powRootFloor B_pow A_pow (N + 1) + 1)
    set B2 := (B_pow + 2) ^ 2
    have hSw_B2 : S_w ≤ B2 * S_w := Nat.le_mul_of_pos_left S_w hb
    have hTw_B2 : T_w ≤ B2 * T_w := Nat.le_mul_of_pos_left T_w hb
    have hN_B2 : N + 1 ≤ B2 * S_w := hN_le.trans hSw_B2
    have hN_T2 : N + 1 ≤ B2 * T_w := (hN_le.trans hW_le).trans hTw_B2
    have hR1 : B2 * T_w ≤ B2 * (T_w + 1) := Nat.mul_le_mul_left B2 (Nat.le_succ T_w)
    have hR2 : B2 * S_w ≤ B2 * (S_w + 1) := Nat.mul_le_mul_left B2 (Nat.le_succ S_w)
    have h400_T : 400 * B2 * (T_w + 1) = 400 * (B2 * (T_w + 1)) := Nat.mul_assoc 400 B2 (T_w + 1)
    have h400_S : 400 * B2 * (S_w + 1) = 400 * (B2 * (S_w + 1)) := Nat.mul_assoc 400 B2 (S_w + 1)
    have h20_T : 20 * B2 * T_w = 20 * (B2 * T_w) := Nat.mul_assoc 20 B2 T_w
    have h10_Sw : 10 * (N + 1) * (N.size + 1) ^ 2 = 10 * S_w := Nat.mul_assoc 10 _ _
    omega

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

private theorem length_mem_frames_le (E w : List Bool) (hw : w ∈ frames E) :
    w.length ≤ E.length := by
  induction hn : E.length using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    by_cases hE : E = []
    · subst hE
      simp at hw
    · rw [frames_of_ne_nil hE, List.mem_cons] at hw
      rcases hw with rfl | hw
      · have := length_undelimit_add_dropDelimited_le E
        omega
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
        icCore w₀ acceptOut D_Z F_Z C_Z k_clk rBlk x.1 (leadingTrues x.2.1)
          ((x.2.1.drop (x.1.length + 1)).take Lf)
          ((x.2.2.drop (x.1.length + 1)).take Lf))
      (encProd encBits (encProd encBits encBits)) encBool
      (fun x => (encProd encBits (encProd encBits encBits) x).length)
      (fun x => (encProd encBits (encProd encBits encBits) x).length) := by
  let eX := encProd encBits (encProd encBits encBits)
  have hz : ComputableInO (fun x : List Bool × (List Bool × List Bool) => x.1) eX encBits
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    ComputableInO.fst encBits (encProd encBits encBits)
  have hU : ComputableInO (fun x : List Bool × (List Bool × List Bool) => x.2.1) eX encBits
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    (ComputableInO.fst encBits encBits).comp_linear (ComputableInO.snd encBits _)
  have hV : ComputableInO (fun x : List Bool × (List Bool × List Bool) => x.2.2) eX encBits
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    (ComputableInO.snd encBits encBits).comp_linear (ComputableInO.snd encBits _)
  have hi : ComputableInO (fun x => leadingTrues x.2.1) eX encUnary
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    leadingTrues_inO.comp_linear hU
  have hz1 : ComputableInO (fun x : List Bool × (List Bool × List Bool) => x.1.length + 1)
      eX encUnary (fun x => (eX x).length) (fun x => (eX x).length) :=
    (ComputableInO.unarySucc'.comp_linear ComputableInO.lengthUnary).comp_linear hz
  have hLf : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
      K_m * (x.1.length + 1) + K_a) eX encUnary (fun x => (eX x).length) (fun x => (eX x).length) :=
    (unaryAffineLen_inO K_m K_a).comp_linear hz
  have hu' : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
      (x.2.1.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a)) eX encBits
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    linPair ComputableInDegree.bitsTake.inO_one
      (linPair ComputableInDegree.bitsDrop.inO_one hU hz1) hLf
  have hv' : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
      (x.2.2.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a)) eX encBits
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    linPair ComputableInDegree.bitsTake.inO_one
      (linPair ComputableInDegree.bitsDrop.inO_one hV hz1) hLf
  have hchain : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
      w₀ :: frames (undelimit (dropDelimited (dropDelimited (dropDelimited x.1)))))
      eX (encList encBits)
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    linPair (ComputableInO.cons' (enc := encBits))
      (ComputableInO.const (encIn := eX) (encMid := encBits) w₀)
      (computableInDegree_frames.inO_one.comp_linear
        hz.dropDelimited'.dropDelimited'.dropDelimited'.undelimit')
  have hR : ComputableInO (fun x => zRest w₀ x.1 (leadingTrues x.2.1)) eX (encList encBits)
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    linPair (ComputableInDegree.dropUnary encBits).inO_one hchain hi
  have hR_tail := (ComputableInO.tail' (enc := encBits)).comp_linear hR
  have hR_empty := (ComputableInDegree.listIsEmpty encBits).inO_one.comp_linear hR
  have hRt_empty := (ComputableInDegree.listIsEmpty encBits).inO_one.comp_linear hR_tail
  have hw := (ComputableInO.headD' (enc := encBits) []).comp_linear hR
  have hw' := (ComputableInO.headD' (enc := encBits) []).comp_linear hR_tail
  have hlast_chk : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
      !decide (dropDelimited ((zRest w₀ x.1 (leadingTrues x.2.1)).headD []) =
        encList encUnary acceptOut)) eX encBool
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    (linPair bitsEq_inO hw.dropDelimited'
      (ComputableInO.const (encIn := eX) (encMid := encBits) (encList encUnary acceptOut))).not'
  have hblk : ComputableInO (fun x => zBlkWord w₀ x.1 (leadingTrues x.2.1)) eX encBits
      (fun x => (eX x).length) (fun x => (eX x).length) := by
    have hpb := hz.undelimit'
    have hbw := hz.dropDelimited'.undelimit'
    have hpad := hz.dropDelimited'.dropDelimited'.undelimit'
    exact linAppend hpb.delimit'
      (linAppend hw.delimit' (linAppend hw'.delimit' (linAppend hbw.delimit' hpad)))
  have hblk_len := ComputableInO.lengthNat.comp_linear hblk
  have hz_len := ComputableInO.lengthNat.comp_linear hz
  have hguard_bad : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
      !decide ((zBlkWord w₀ x.1 (leadingTrues x.2.1)).length ^ D_Z ≤
        C_Z * (x.1.length + 1) ^ F_Z)) eX encBool
      (fun x => (eX x).length) (fun x => (eX x).length) := by
    have h := (powMulLeGuard_inO D_Z F_Z C_Z hDZ).comp (hblk_len.prod hz_len)
    refine (h.not').mono (40 + 8 * w₀.length) (fun x => ?_) (fun x => ?_) <;>
      · have h1 : (encNat (zBlkWord w₀ x.1 (leadingTrues x.2.1)).length).length ≤
            10 * x.1.length + 4 * w₀.length + 10 := by
          rw [length_encNat_eq_size]
          exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (length_zBlkWord_le w₀ x.1 _)
        have h2 : (encNat x.1.length).length ≤ x.1.length := by
          rw [length_encNat_eq_size]; exact Nat.size_le.mpr Nat.lt_two_pow_self
        have h3 : x.1.length ≤ (eX x).length := by
          simp only [eX, length_encProd, encBits_apply]; omega
        have hp := length_encProd (enc₁ := encNat) (enc₂ := encNat)
          ((zBlkWord w₀ x.1 (leadingTrues x.2.1)).length, x.1.length)
        dsimp only [Function.comp_apply] at hp ⊢
        have h4 : 2 * (eX x).length + (2 * (10 * x.1.length + 4 * w₀.length + 10) + 1 +
            x.1.length + (x.1.length + 1)) ≤ (40 + 8 * w₀.length) * ((eX x).length + 1) := by
          nlinarith
        omega
  have hclk : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
      repeatPow2 k_clk (true :: (x.1 ++
        ((x.2.1.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a) ++
         (x.2.2.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a))))) eX encBits
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    (repeatPow2_inO k_clk).comp_linear
      (linAppend (ComputableInO.const (encIn := eX) (encMid := encBits) [true])
        (linAppend hz (linAppend hu' hv')))
  have hin : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
      delimit (zBlkWord w₀ x.1 (leadingTrues x.2.1)) ++
        (delimit ((x.2.1.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a)) ++
          (x.2.2.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a))) eX encBits
      (fun x => (eX x).length) (fun x => (eX x).length) :=
    linAppend hblk.delimit' (linAppend hu'.delimit' hv')
  have hrep : ComputableInO (fun x : List Bool × (List Bool × List Bool) =>
      decide (rBlk (repeatPow2 k_clk (true :: (x.1 ++
        ((x.2.1.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a) ++
         (x.2.2.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a)))),
        delimit (zBlkWord w₀ x.1 (leadingTrues x.2.1)) ++
          (delimit ((x.2.1.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a)) ++
            (x.2.2.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a))) = [true]))
      eX encBool (fun x => (eX x).length) (fun x => (eX x).length) :=
    linPair bitsEq_inO (linPair hrBlk hclk hin)
      (ComputableInO.const (encIn := eX) (encMid := encBits) [true])
  have hstep_bad : ComputableInO (fun x =>
      !decide ((zBlkWord w₀ x.1 (leadingTrues x.2.1)).length ^ D_Z ≤
          C_Z * (x.1.length + 1) ^ F_Z) ||
        decide (rBlk (repeatPow2 k_clk (true :: (x.1 ++
          ((x.2.1.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a) ++
           (x.2.2.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a)))),
          delimit (zBlkWord w₀ x.1 (leadingTrues x.2.1)) ++
            (delimit ((x.2.1.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a)) ++
              (x.2.2.drop (x.1.length + 1)).take (K_m * (x.1.length + 1) + K_a))) = [true]))
      eX encBool (fun x => (eX x).length) (fun x => (eX x).length) :=
    (hguard_bad.or' hrep).mono 2 (fun _ => by omega) (fun _ => by omega)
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
  -- Step 1: Extract the linear-time verifier machine for `BlockLangᶜ`.
  obtain ⟨V_blk, c_blk, hV_blk, hc_blk⟩ := mem_SigmaTwoTIME_iff.mp hBlk
  obtain ⟨c_M, ⟨k_M, Q_M, _, M_blk, hM_blk⟩, -⟩ := hV_blk
  let w₀ : List Bool := eCfgOut (init d, [])
  let rBlk : List Bool × List Bool → List Bool := fun p =>
    (MultiTapePTM.ofDeterministic M_blk).runClosedCoins p.1 p.2
  have hrBlk : ComputableInO rBlk (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
    (MultiTapePTM.computableInDegree_runClosedCoins (MultiTapePTM.ofDeterministic M_blk)).inO_one
  let K_τ : ℕ := 2 ^ D_Z * (C_Z + 1) + 1
  let K_m : ℕ := c_blk * K_τ
  let K_a : ℕ := c_blk
  let L_fixed (z : List Bool) : ℕ := K_m * (z.length + 1) + K_a
  let k_clk : ℕ := c_M * (30 + 8 * w₀.length) + 30
  have hk_clk : c_M * (30 + 8 * w₀.length) + 30 ≤ 2 ^ k_clk :=
    (Nat.lt_two_pow_self (n := k_clk)).le
  have hrBlk_eq (z u' v' : List Bool) (i : ℕ) (q : BlockQuery π)
      (hq : zBlkWord w₀ z i = encBlk eP q) :
      rBlk (repeatPow2 k_clk (true :: (z ++ (u' ++ v'))),
        delimit (zBlkWord w₀ z i) ++ (delimit u' ++ v')) = encBool (V_blk (q, (u', v'))) := by
    have h1 : delimit (zBlkWord w₀ z i) ++ (delimit u' ++ v') =
        encProd (encBlk eP) (encProd encBits encBits) (q, (u', v')) := by
      simp only [hq, encProd_apply, encBits_apply]
    rw [h1]
    have hclk_ge :
        c_M * ((encProd (encBlk eP) (encProd encBits encBits) (q, (u', v'))).length + 1) ≤
        (repeatPow2 k_clk (true :: (z ++ (u' ++ v')))).length := by
      have hlen_blk := length_zBlkWord_le w₀ z i
      have hlen_in : (encProd (encBlk eP) (encProd encBits encBits) (q, (u', v'))).length + 1 ≤
          (30 + 8 * w₀.length) * (z.length + u'.length + v'.length + 1) := by
        have hp := length_encProd (enc₁ := encBlk eP) (enc₂ := encProd encBits encBits)
          (q, (u', v'))
        have hp2 := length_encProd (enc₁ := encBits) (enc₂ := encBits) (u', v')
        dsimp only [encBits_apply] at hp hp2
        rw [← hq] at hp
        nlinarith
      rw [length_repeatPow2]
      simp only [List.length_cons, List.length_append]
      calc c_M * ((encProd (encBlk eP) (encProd encBits encBits) (q, (u', v'))).length + 1)
          ≤ c_M * ((30 + 8 * w₀.length) * (z.length + u'.length + v'.length + 1)) :=
            Nat.mul_le_mul_left c_M hlen_in
        _ = (c_M * (30 + 8 * w₀.length)) * (z.length + u'.length + v'.length + 1) := by ring
        _ ≤ 2 ^ k_clk * (z.length + (u'.length + v'.length) + 1) := by
            have : z.length + u'.length + v'.length + 1 = z.length + (u'.length + v'.length) + 1 :=
              by omega
            rw [this]
            exact Nat.mul_le_mul_right _ (by omega)
    simpa only [rBlk, MultiTapePTM.runClosedCoins_ofDeterministic] using
      ((hM_blk (q, (u', v'))).runFrom_of_le hclk_ge).2
  -- Step 2: `InnerCompl ∈ SigmaTwoTIME encBits id`.
  let InnerCompl : Set (List Bool) :=
    {z | ∃ i ≤ z.length, ∃ u' : List Bool, u'.length = L_fixed z ∧
      ∀ v' : List Bool, v'.length = L_fixed z →
        icCore w₀ acceptOut D_Z F_Z C_Z k_clk rBlk z i u' v' = true}
  have hInnerCompl : InnerCompl ∈ SigmaTwoTIME encBits id := by
    refine mem_SigmaTwoTIME_iff.mpr ⟨fun x =>
      icCore w₀ acceptOut D_Z F_Z C_Z k_clk rBlk x.1 (leadingTrues x.2.1)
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
      have hU_lead : leadingTrues U' = i := by
        have : U' = List.replicate i true ++ false ::
            (List.replicate (z.length - i) false ++ post) := by
          simp only [U', pre, List.append_assoc, List.cons_append]
        rw [this]
        exact leadingTrues_replicate_append i _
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
      have hi_le : leadingTrues U' ≤ z.length := by
        by_contra hgt
        have hgt' : z.length < leadingTrues U' := by omega
        have hframes :
            (frames (undelimit (dropDelimited (dropDelimited (dropDelimited z))))).length ≤
            z.length := by
          have h1 := length_frames_le
            (undelimit (dropDelimited (dropDelimited (dropDelimited z))))
          have h2 := length_undelimit_add_dropDelimited_le
            (dropDelimited (dropDelimited (dropDelimited z)))
          have h3 := length_dropDelimited_le (dropDelimited (dropDelimited z))
          have h4 := length_dropDelimited_le (dropDelimited z)
          have h5 := length_dropDelimited_le z
          omega
        have hnil : zRest w₀ z (leadingTrues U') = [] := by
          rw [zRest, List.drop_eq_nil_iff, List.length_cons]
          omega
        have hf := hV' (List.replicate L false) List.length_replicate
        simp only [icCore, hnil, List.isEmpty_nil, ↓reduceIte] at hf
        cases hf
      refine ⟨leadingTrues U', hi_le, (U'.drop (z.length + 1)).take (L_fixed z), ?_,
        fun v' hv' => ?_⟩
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
  -- Step 3: Complement + windowed speedup gives `InnerComplᶜ ∈ SigmaTwoTIME encBits τ_in`.
  let τ_in (m : ℕ) : ℕ :=
    m + s_s2 m + (Nat.sqrt ((t_s2 m + 1) * (s_s2 m + m.size + 2)) + 1) * ((t_s2 m).size + 1)
  have hInner : InnerComplᶜ ∈ SigmaTwoTIME encBits τ_in :=
    TISP_subset_SigmaTwoTIME_windowed ⟨1, fun _ => by dsimp only [τ_in]; omega⟩
      (compl_mem_TISP (hS2 hInnerCompl))
  obtain ⟨V_in, c_in, hV_in, hc_in⟩ := mem_SigmaTwoTIME_iff.mp hInner
  obtain ⟨C_τ, hC_τ⟩ := hτ_dom
  -- Step 4: Merge outer `∃ u` with `V_in` into a linear-time `Σ₂TIME` verifier for `A`.
  let V_out (x : α × (List Bool × List Bool)) : Bool :=
    let u := undelimit x.2.1
    let w₁ := dropDelimited x.2.1
    decide (u.length ^ I_den ≤ C_I * ((enc x.1).length + 1) ^ I_num) &&
      (x.2.1.drop (w₁.length + w₁.length)).isEmpty &&
      (w₁.drop x.2.2.length).isEmpty &&
      V_in (delimit (eP (P x.1)) ++ u, (w₁, x.2.2.take w₁.length))
  have hV_out := outVerifier_inO (I_num := I_num) (C_I := C_I) hP hIden hV_in
  let c_out : ℕ := (2 * c_in + 4) * (C_τ + 1) + 2 * c_in + 8
  refine mem_SigmaTwoTIME_iff.mpr ⟨V_out, c_out, hV_out, fun a L hL => ?_⟩
  have hL_half (u : List Bool) (hu_bd : u.length ^ I_den ≤ C_I * ((enc a).length + 1) ^ I_num) :
      2 * (2 * u.length + 1) ≤ L ∧
      2 * (c_in * τ_in (2 * (eP (P a)).length + 1 + u.length) + c_in) ≤ L := by
    have hdom := hC_τ a u hu_bd
    dsimp only [τ_in] at *
    have h1 : (2 * c_in + 4) * (C_τ * τ (enc a).length + C_τ) + 2 * c_in ≤ L := by
      have hexp : (2 * c_in + 4) * (C_τ * τ (enc a).length + C_τ) + 2 * c_in ≤
          c_out * τ (enc a).length + c_out := by
        have hmul1 : (2 * c_in + 4) * C_τ ≤ c_out := by
          dsimp only [c_out]
          have : (2 * c_in + 4) * C_τ ≤ (2 * c_in + 4) * (C_τ + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ C_τ)
          omega
        have hmul2 : (2 * c_in + 4) * C_τ * τ (enc a).length ≤ c_out * τ (enc a).length :=
          Nat.mul_le_mul_right _ hmul1
        have hadd : (2 * c_in + 4) * (C_τ * τ (enc a).length + C_τ) =
            (2 * c_in + 4) * C_τ * τ (enc a).length + (2 * c_in + 4) * C_τ := by ring
        have hmul3 : (2 * c_in + 4) * C_τ + 2 * c_in ≤ c_out := by
          dsimp only [c_out]
          have : (2 * c_in + 4) * C_τ ≤ (2 * c_in + 4) * (C_τ + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ C_τ)
          omega
        omega
      exact hexp.trans hL
    have hmul_dom := Nat.mul_le_mul_left (2 * c_in + 4) hdom
    constructor
    · have : 2 * (2 * u.length + 1) ≤
          (2 * c_in + 4) * (2 * u.length + 1 + τ_in (2 * (eP (P a)).length + 1 + u.length)) := by
        have : 2 ≤ 2 * c_in + 4 := by omega
        exact (Nat.mul_le_mul this (Nat.le_add_right _ _))
      dsimp only [τ_in] at this; omega
    · have : 2 * (c_in * τ_in (2 * (eP (P a)).length + 1 + u.length)) ≤
          (2 * c_in + 4) * (2 * u.length + 1 + τ_in (2 * (eP (P a)).length + 1 + u.length)) := by
        have hle1 : 2 * c_in ≤ 2 * c_in + 4 := by omega
        calc 2 * (c_in * τ_in (2 * (eP (P a)).length + 1 + u.length))
            = (2 * c_in) * τ_in (2 * (eP (P a)).length + 1 + u.length) := by ring
          _ ≤ (2 * c_in + 4) * (2 * u.length + 1 + τ_in (2 * (eP (P a)).length + 1 + u.length)) :=
              Nat.mul_le_mul hle1 (Nat.le_add_left _ _)
      dsimp only [τ_in] at this; omega
  have hLf_of_sz (z : List Bool) (N : ℕ) (hsz : N ^ D_Z ≤ C_Z * (z.length + 1) ^ F_Z) :
      c_blk * (powRootFloor D_Z F_Z (N + 1) + 1) + c_blk ≤ L_fixed z := by
    have htau := powRootFloor_le_of_pow_le hFZ hsz
    have h1 := Nat.mul_le_mul_left c_blk htau
    have h2 : c_blk * ((2 ^ D_Z * (C_Z + 1) + 1) * (z.length + 1)) = K_m * (z.length + 1) := by
      dsimp only [K_m, K_τ]; ring
    dsimp only [L_fixed, K_a]; omega
  constructor
  · -- Completeness: honest chain `u` padded with `w₁` from `InnerComplᶜ`.
    intro ha
    obtain ⟨bw, pad, tail, m, hacc, hu_bd, hblks⟩ := hcomplete a ha
    let step := (lookStep d look (P a))^[ofBits bw]
    let ws := (List.range m).map (fun i => eCfgOut (step^[i + 1] (init d, [])))
    let u := delimit bw ++ (delimit pad ++ (delimit (encList encBits ws) ++ tail))
    let z := delimit (eP (P a)) ++ u
    have hz_len : z.length = 2 * (eP (P a)).length + 1 + u.length := by
      simp only [z, List.length_append, length_delimit]
    have hz_mem : z ∈ InnerComplᶜ := by
      rw [Set.mem_compl_iff]
      rintro ⟨i, hi, u', hu', hv'⟩
      have hchain : w₀ :: frames (undelimit (dropDelimited (dropDelimited (dropDelimited z)))) =
          (List.range (m + 1)).map (fun k => eCfgOut (step^[k] (init d, []))) := by
        have hdu : dropDelimited z = u := dropDelimited_delimit_append _ _
        have h1 : dropDelimited u = delimit pad ++ (delimit (encList encBits ws) ++ tail) :=
          dropDelimited_delimit_append _ _
        have h2 : dropDelimited (dropDelimited u) = delimit (encList encBits ws) ++ tail := by
          rw [h1]; exact dropDelimited_delimit_append _ _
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
        let q : BlockQuery π := ⟨P a, step^[i] (init d, []),
          eCfgOut (step^[i + 1] (init d, [])), bw, pad⟩
        have hblk_eq : zBlkWord w₀ z i = encBlk eP q := by
          have hdu : dropDelimited z = u := dropDelimited_delimit_append _ _
          have hpb : undelimit z = eP (P a) := undelimit_delimit_append _ _
          have hbw : undelimit u = bw := undelimit_delimit_append _ _
          have hpad : undelimit (dropDelimited u) = pad := by
            rw [show dropDelimited u = delimit pad ++ (delimit (encList encBits ws) ++ tail) from
              dropDelimited_delimit_append _ _, undelimit_delimit_append]
          simp only [zBlkWord, hR, hdu, hpb, hbw, hpad, List.headD_cons, List.tail_cons, q,
            encBlk_apply, encBlkFields, encProd_apply, encBits_apply]
        have hblk_sz' : (encBlk eP q).length ^ D_Z ≤ C_Z * (z.length + 1) ^ F_Z := hblk_sz
        have hLf_ge := hLf_of_sz z (encBlk eP q).length hblk_sz'
        have hq_not : q ∉ (BlockLang eP d look capP A_pow B_pow K_log)ᶜ := by
          rw [Set.mem_compl_iff, not_not]
          exact hblk_mem
        rw [hc_blk q (L_fixed z) hLf_ge] at hq_not
        push Not at hq_not
        obtain ⟨v', hv'_len, hv'_false⟩ := hq_not u' hu'
        have htrue := hv' v' hv'_len
        have hr_eq := hrBlk_eq z u' v' i q hblk_eq
        simp only [icCore, hR, List.isEmpty_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
          hr_eq, encBool_apply, List.cons.injEq, and_true] at htrue
        rw [hblk_eq, decide_eq_true hblk_sz'] at htrue
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at htrue
        exact hv'_false htrue
      · by_cases heq : i = m
        · have hR : zRest w₀ z i = [eCfgOut (step^[m] (init d, []))] := by
            rw [heq, zRest, hchain, List.drop_eq_getElem_cons (by simp)]
            simp
          have htrue := hv' (List.replicate (L_fixed z) false) List.length_replicate
          have hdf :
              dropDelimited (eCfgOut (step^[m] (init d, []))) = encList encUnary acceptOut := by
            simp only [eCfgOut, encProd_apply, dropDelimited_delimit_append]
            exact congrArg (encList encUnary) hacc
          simp only [icCore, hR, List.isEmpty_cons, List.tail_cons, List.isEmpty_nil,
            Bool.false_eq_true, ↓reduceIte, List.headD_cons, hdf, decide_true,
            Bool.not_true] at htrue
        · have hnil : zRest w₀ z i = [] := by
            rw [zRest, hchain, List.drop_eq_nil_iff, List.length_map, List.length_range]
            omega
          have htrue := hv' (List.replicate (L_fixed z) false) List.length_replicate
          simp only [icCore, hnil, List.isEmpty_nil, ↓reduceIte] at htrue
          cases htrue
    obtain ⟨hL1, hL2⟩ := hL_half u hu_bd
    let L_in : ℕ := L - (2 * u.length + 1)
    have hLin_ge : c_in * τ_in (encBits z).length + c_in ≤ L_in := by
      simp only [encBits_apply, hz_len]
      omega
    obtain ⟨w₁, hw₁_len, hw₁_ok⟩ := (hc_in z L_in hLin_ge).mp hz_mem
    let U : List Bool := delimit u ++ w₁
    have hU_len : U.length = L := by
      simp only [U, List.length_append, length_delimit, hw₁_len, L_in]
      omega
    refine ⟨U, hU_len, fun V hV => ?_⟩
    have hU_u : undelimit U = u := undelimit_delimit_append _ _
    have hU_w₁ : dropDelimited U = w₁ := dropDelimited_delimit_append _ _
    have hg2 : (U.drop (w₁.length + w₁.length)).isEmpty = true := by
      rw [List.isEmpty_iff, List.drop_eq_nil_iff, hU_len, hw₁_len]
      omega
    have hg3 : (w₁.drop V.length).isEmpty = true := by
      rw [List.isEmpty_iff, List.drop_eq_nil_iff, hw₁_len, hV]
      omega
    have hv_take : (V.take w₁.length).length = L_in := by
      rw [List.length_take, hV, hw₁_len]
      omega
    have hvin := hw₁_ok (V.take w₁.length) hv_take
    dsimp only [V_out]
    rw [hU_u, hU_w₁, decide_eq_true hu_bd, hg2, hg3]
    simpa only [Bool.and_self, Bool.true_and] using hvin
  · -- Soundness: extract `z = frame (eP (P a)) ++ u ∈ InnerComplᶜ` and walk the chain.
    rintro ⟨U, hU, hV⟩
    let u := undelimit U
    let w₁ := dropDelimited U
    let z := delimit (eP (P a)) ++ u
    have hbase := hV (List.replicate L false) List.length_replicate
    simp only [V_out, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
      List.drop_eq_nil_iff] at hbase
    have hu_bd : u.length ^ I_den ≤ C_I * ((enc a).length + 1) ^ I_num := hbase.1.1.1
    have hU_2w₁ : L ≤ w₁.length + w₁.length := hU ▸ hbase.1.1.2
    have hw₁_le_L : w₁.length ≤ L := hU ▸ length_dropDelimited_le U
    obtain ⟨_, hL2⟩ := hL_half u hu_bd
    have hz_len : (encBits z).length = 2 * (eP (P a)).length + 1 + u.length := by
      simp only [encBits_apply, z, List.length_append, length_delimit]
    have hw₁_ge : c_in * τ_in (encBits z).length + c_in ≤ w₁.length := by
      rw [hz_len]
      omega
    have hz_mem : z ∈ InnerComplᶜ := by
      rw [hc_in z w₁.length hw₁_ge]
      refine ⟨w₁, rfl, fun w₂ hw₂ => ?_⟩
      let V : List Bool := w₂ ++ List.replicate (L - w₁.length) false
      have hV_len : V.length = L := by
        simp only [V, List.length_append, List.length_replicate, hw₂]
        omega
      have hV_take : V.take w₁.length = w₂ := List.take_left' hw₂
      have hok := hV V hV_len
      simp only [V_out, Bool.and_eq_true] at hok
      have hok2 : V_in (z, (w₁, V.take w₁.length)) = true := hok.2
      rwa [hV_take] at hok2
    rw [Set.mem_compl_iff] at hz_mem
    let bw := undelimit u
    let pad := undelimit (dropDelimited u)
    let E := undelimit (dropDelimited (dropDelimited u))
    let step := (lookStep d look (P a))^[ofBits bw]
    have hdu : dropDelimited z = u := dropDelimited_delimit_append _ _
    have hpb : undelimit z = eP (P a) := undelimit_delimit_append _ _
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
        let q : BlockQuery π := ⟨P a, step^[k] (init d, []), w', bw, pad⟩
        have hblk_eq : zBlkWord w₀ z k = encBlk eP q := by
          simp only [zBlkWord, ihk, hdu, hpb, bw, pad, List.headD_cons, List.tail_cons, q,
            encBlk_apply, encBlkFields, encProd_apply, encBits_apply]
        have hk_le : k ≤ z.length := by omega
        have hblk_sz : (encBlk eP q).length ^ D_Z ≤ C_Z * (z.length + 1) ^ F_Z := by
          by_contra hbad
          apply hz_mem
          refine ⟨k, hk_le, List.replicate (L_fixed z) false, List.length_replicate, fun v' _ => ?_⟩
          simp only [icCore, ihk, List.isEmpty_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
            hblk_eq, hbad, decide_false, Bool.not_false, Bool.true_or]
        have hLf_ge := hLf_of_sz z (encBlk eP q).length hblk_sz
        have hq_mem : q ∈ BlockLang eP d look capP A_pow B_pow K_log := by
          by_contra hnot
          have hq_c : q ∈ (BlockLang eP d look capP A_pow B_pow K_log)ᶜ := hnot
          obtain ⟨u', hu', hv'⟩ := (hc_blk q (L_fixed z) hLf_ge).mp hq_c
          apply hz_mem
          refine ⟨k, hk_le, u', hu', fun v' hv'_len => ?_⟩
          have hr_eq := hrBlk_eq z u' v' k q hblk_eq
          simp only [icCore, ihk, List.isEmpty_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
            hr_eq, hv' v' hv'_len]
          simp [encBool_apply]
        have hw'_eq : w' = eCfgOut (step^[k + 1] (init d, [])) := by
          have := eq_of_mem_blockLang hq_mem
          simpa only [q, step, Function.iterate_succ_apply'] using this
        rw [zRest, ← List.tail_drop]
        change (zRest w₀ z k).tail = _
        rw [ihk, List.tail_cons, hw'_eq, ← List.tail_drop, hwr, List.tail_cons]
    set m := (frames E).length
    have hRm : zRest w₀ z m = [eCfgOut (step^[m] (init d, []))] := by
      rw [hchain m le_rfl, List.drop_length]
    have hacc : (step^[m] (init d, [])).2 = acceptOut := by
      have heq_enc : encList encUnary (step^[m] (init d, [])).2 = encList encUnary acceptOut := by
        by_contra hne
        apply hz_mem
        refine ⟨m, hm_le, List.replicate (L_fixed z) false, List.length_replicate, fun v' _ => ?_⟩
        have hdf : dropDelimited (eCfgOut (step^[m] (init d, []))) =
            encList encUnary (step^[m] (init d, [])).2 := by
          simp only [eCfgOut, encProd_apply, dropDelimited_delimit_append]
        simp only [icCore, hRm, List.isEmpty_cons, List.tail_cons, List.isEmpty_nil,
          Bool.false_eq_true, ↓reduceIte, List.headD_cons, hdf, hne, decide_false, Bool.not_false]
      exact (encList encUnary).injective heq_enc
    rw [show step^[m] = (lookStep d look (P a))^[m * ofBits bw] by
      dsimp only [step]
      rw [← Function.iterate_mul, Nat.mul_comm]] at hacc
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
  obtain ⟨hcfg, hout_len, hpos⟩ := honest_bounds eS M hM j
  have hlist := length_encList_output_stepOut_le eS M hM j
  refine ⟨?_, (inv_iterate (desc eS eBit M) (y.map eBit) j).1.tapes, hpos, hout_len⟩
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
      dsimp only at hp
      omega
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

/-- Parameter for a virtually zero-padded bitstring `framed ++ List.replicate padLen false`. -/
structure VPadBits where
  /-- Framed original input prefix (`delimit y`). -/
  framed : List Bool
  /-- Length of `framed`. -/
  framedLen : ℕ
  /-- Total virtual input length (`framed.length + padLen`). -/
  totalLen : ℕ
  deriving Inhabited

/-- Framed binary encoding of `VPadBits` (`encBits`, `encNat`, `encNat`). -/
enc_structure encVPadBits : VPadBits where
  framed : encBits,
  framedLen : encNat,
  totalLen : encNat

/-- Virtual input oracle for `framed ++ List.replicate (totalLen - framedLen) false`. -/
@[expose] def vPadBitsLook (x : VPadBits × ℕ) : Option ℕ :=
  if decide (x.2 ≤ x.1.framedLen) then
    inputSymbol (x.1.framed.map eBit) x.2
  else if decide (x.2 ≤ x.1.totalLen) then
    some (eBit false)
  else
    none

theorem vPadBitsLook_eq_inputSymbol (y : List Bool) (padLen pos : ℕ) :
    vPadBitsLook (⟨delimit y, (delimit y).length, (delimit y).length + padLen⟩, pos) =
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
        rw [ne_eq, List.drop_eq_nil_iff, List.length_map]
        omega
      rw [List.head?_append_of_ne_nil _ hne]
    · simp only [hle1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnil : ((delimit y).map eBit).drop (pos - 1) = [] := by
        rw [List.drop_eq_nil_iff, List.length_map]
        omega
      rw [hnil, List.nil_append, List.drop_replicate]
      by_cases hle2 : pos ≤ (delimit y).length + padLen
      · simp only [hle2, decide_true, ↓reduceIte]
        have hpos : 0 < padLen - (pos - 1 - ((delimit y).map eBit).length) := by
          simp only [List.length_map]
          omega
        cases hrem : padLen - (pos - 1 - ((delimit y).map eBit).length) with
        | zero => omega
        | succ m => rfl
      · simp only [hle2, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hzero : padLen - (pos - 1 - ((delimit y).map eBit).length) = 0 := by
          simp only [List.length_map]
          omega
        rw [hzero]
        rfl

theorem vPadBitsLook_sym_le (p : VPadBits) (pos : ℕ) :
    (eSym (vPadBitsLook (p, pos))).length ≤ 2 := by
  dsimp only [vPadBitsLook]
  split_ifs
  · exact length_eSym_inputSymbol_le p.framed pos
  · simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]; decide
  · simp

theorem vPadBitsLook_inO :
    ComputableInO vPadBitsLook (encProd encVPadBits encNat) eSym
      (fun x => (x.1.framed.length + 1) * ((encNat x.2).length + 1) ^ 2 +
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
          have := length_encProd (enc₁ := encVPadBits) (enc₂ := encNat) x
          omega
        have h2 := hf_len x
        dsimp only [Function.comp_apply] at hp ⊢
        omega
  have hfst := ComputableInO.fst encVPadBits encNat
  have hle1 := hle_of (encVPadBits_framedLen_inO.comp_linear hfst) fun x =>
    (encVPadBits_framedLen_length_le x.1).trans
      (by simp only [length_encProd]; omega)
  have hle2 := hle_of (encVPadBits_totalLen_inO.comp_linear hfst) fun x =>
    (encVPadBits_totalLen_length_le x.1).trans
      (by simp only [length_encProd]; omega)
  have hsym : ComputableInO (fun x : VPadBits × ℕ => inputSymbol (x.1.framed.map eBit) x.2)
      (encProd encVPadBits encNat) eSym
      (fun x => (x.1.framed.length + 1) * ((encNat x.2).length + 1) ^ 2 +
        (encProd encVPadBits encNat x).length)
      (fun x => (encProd encVPadBits encNat x).length) := by
    have hpair := (encVPadBits_framed_inO.comp_linear hfst).prod
      (ComputableInO.snd encVPadBits encNat)
    refine (inputSymbol_bits_inO.comp hpair).mono 8 (fun x => ?_) (fun x => ?_) <;>
      · have hp := length_encProd (enc₁ := encBits) (enc₂ := encNat) (x.1.framed, x.2)
        have h1 : x.1.framed.length ≤ (encProd encVPadBits encNat x).length :=
          (encVPadBits_framed_length_le x.1).trans (by simp only [length_encProd]; omega)
        have h2 : (encNat x.2).length ≤ (encProd encVPadBits encNat x).length := by
          simp only [length_encProd]
          omega
        dsimp only [Function.comp_apply, encBits_apply] at hp ⊢
        omega
  have hconst0 := ComputableInO.const (encIn := encProd encVPadBits encNat) (encMid := eSym)
    (some (eBit false))
  have hconstN := ComputableInO.const (encIn := encProd encVPadBits encNat) (encMid := eSym)
    (none : Option ℕ)
  have hall := hle1.ite hsym (hle2.ite hconst0 hconstN)
  refine (hall.mono 8 (fun x => ?_) (fun x => ?_)).of_enc_eq fun _ => rfl <;>
    · split_ifs <;> omega

theorem vPadBitsParam_inO (c k : ℕ) :
    ComputableInO
      (fun y : List Bool =>
        (⟨delimit y, (delimit y).length, (delimit y).length + (c * (y.length + 1) ^ k + c)⟩ :
          VPadBits))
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
  exact (encVPadBits_mk_inO hfr hlen1 hlen2).mono 4 (fun _ => by omega) (fun _ => by omega)

/-! ### Shared block-speedup core for iterated alternation trading (#2896) -/

/-- Power upper bound for `powRootFloor b a (n + 1) + 1`. -/
theorem powRootFloor_succ_pow_le {b a n : ℕ} (ha : 0 < a) :
    (powRootFloor b a (n + 1) + 1) ^ a ≤ 2 ^ a * 2 * (n + 1) ^ b := by
  have h1 := powRootFloor_pow_le (b := b) (n := n + 1) ha
  have h2 : 1 ^ a ≤ (n + 1) ^ b := by
    rw [one_pow]
    exact Nat.one_le_pow _ _ (Nat.succ_pos n)
  calc (powRootFloor b a (n + 1) + 1) ^ a
      ≤ 2 ^ a * ((powRootFloor b a (n + 1)) ^ a + 1 ^ a) := add_pow_le_two_pow_mul _ _ _
    _ ≤ 2 ^ a * ((n + 1) ^ b + (n + 1) ^ b) := Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
    _ = 2 ^ a * 2 * (n + 1) ^ b := by ring

/-- Scale a power bound `x ^ D ≤ C * (y + 1) ^ E` to `(c * (x + 1)) ^ D`. -/
theorem scaled_succ_pow_le {x y c C D E : ℕ} (hx : x ^ D ≤ C * (y + 1) ^ E) :
    (c * (x + 1)) ^ D ≤ ((c * 2) ^ D * (C + 1)) * (y + 1) ^ E := by
  have h1 : 1 ^ D ≤ (y + 1) ^ E := by
    rw [one_pow]
    exact Nat.one_le_pow _ _ (Nat.succ_pos y)
  calc (c * (x + 1)) ^ D = c ^ D * (x + 1) ^ D := mul_pow _ _ _
    _ ≤ c ^ D * (2 ^ D * (x ^ D + 1 ^ D)) :=
        Nat.mul_le_mul_left _ (add_pow_le_two_pow_mul _ _ _)
    _ ≤ c ^ D * (2 ^ D * (C * (y + 1) ^ E + (y + 1) ^ E)) := by gcongr
    _ = ((c * 2) ^ D * (C + 1)) * (y + 1) ^ E := by rw [mul_pow]; ring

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
  have hFZ_pos : 0 < F_Z := by
    rw [hFZ_eq]
    exact Nat.mul_pos hmult_pos hA_pos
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
  obtain ⟨C_sz, hC_sz⟩ := Nat.size_pow_le_const_mul (2 * D_blk)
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
      have h1 : (powRootFloor B_pow A_pow (N + 1)) ^ D_blk ≤ (N + 1) ^ (L_log * B_pow) := by
        dsimp only [D_blk]
        rw [Nat.mul_comm L_log A_pow, pow_mul, Nat.mul_comm L_log B_pow, pow_mul]
        exact Nat.pow_le_pow_left (powRootFloor_pow_le hA_pos) L_log
      have h2 : 1 ^ D_blk ≤ (N + 1) ^ (L_log * B_pow) := by
        rw [one_pow]
        exact Nat.one_le_pow _ _ (Nat.succ_pos N)
      have h2L : 2 ≤ 2 ^ L_log :=
        (show 2 = 2 ^ 1 by rfl).le.trans (Nat.pow_le_pow_right (by omega) hLlog_pos)
      calc (powRootFloor B_pow A_pow (N + 1) + 1) ^ D_blk
          ≤ 2 ^ D_blk * ((powRootFloor B_pow A_pow (N + 1)) ^ D_blk + 1 ^ D_blk) :=
            add_pow_le_two_pow_mul _ _ _
        _ ≤ 2 ^ D_blk * ((N + 1) ^ (L_log * B_pow) + (N + 1) ^ (L_log * B_pow)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
        _ = 2 ^ D_blk * 2 * (N + 1) ^ (L_log * B_pow) := by ring
        _ ≤ 2 ^ D_blk * 2 ^ L_log * (N + 1) ^ (L_log * B_pow) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2L)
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

/-- Shared honest block-chain construction and bounds for iterated `Σ₂TIME` alternation trading
(tracked in #2896). -/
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
  have hShon_lb : (n + 1) ^ F < S_hon ^ D := lt_powRootFloor_succ_pow hD
  have hShon_ge : n + 1 ≤ S_hon :=
    (Nat.pow_le_pow_iff_left hD.ne').mp
      ((Nat.pow_le_pow_right (Nat.succ_pos n) hDF).trans hShon_lb.le)
  have hm_lb : (n + 1) ^ m_num < m ^ (I_den * D) :=
    lt_powRootFloor_succ_pow (Nat.mul_pos hIden_pos hD)
  have hm_ub : m ^ (I_den * D) ≤ 2 ^ (I_den * D) * 2 * (n + 1) ^ m_num :=
    powRootFloor_succ_pow_le (Nat.mul_pos hIden_pos hD)
  have hbw_val : ofBits bw = b := Nat.foldr_bit_bits b
  have hbm_ge : T_a a ≤ m * b := by
    have hdiv := Nat.div_add_mod (T_a a) m
    have hmod : T_a a % m < m := Nat.mod_lt (T_a a) (Nat.succ_pos _)
    have hmul : m * (T_a a / m + 1) = m * (T_a a / m) + m := by ring
    dsimp only [b]
    omega
  have hlook' : ∀ pos ≤ ((ι a).map eBit).length + 1,
      look (P_fn a, pos) = inputSymbol ((ι a).map eBit) pos := by
    simpa only [List.length_map] using hlook_eq a
  have hstep_eq (k : ℕ) : (lookStep d look (P_fn a))^[k] (init d, []) =
      (stepOut d ((ι a).map eBit))^[k] (init d, []) :=
    lookStep_iterate_eq_stepOut d look hlook' k
  have hb_pow_ID : b ^ (I_den * D) ≤ C_bm * (n + 1) ^ B_pow := by
    have hbm_le : b * m ≤ T_a a + m := by
      have h1 : T_a a / m * m ≤ T_a a := Nat.div_mul_le_self (T_a a) m
      have hmul : (T_a a / m + 1) * m = T_a a / m * m + m := by ring
      dsimp only [b]
      omega
    have hTa_pow : (T_a a) ^ (I_den * D) ≤ C₀ ^ I_den * (n + 1) ^ (E * I_den) := by
      rw [Nat.mul_comm I_den D, pow_mul]
      calc ((T_a a) ^ D) ^ I_den ≤ (C₀ * (n + 1) ^ E) ^ I_den := Nat.pow_le_pow_left (hT_a a) _
        _ = C₀ ^ I_den * (n + 1) ^ (E * I_den) := by rw [mul_pow, ← pow_mul]
    have hm_le_E : m ^ (I_den * D) ≤ 2 ^ (I_den * D) * 2 * (n + 1) ^ (E * I_den) := by
      have hcomm : I_den * F = F * I_den := Nat.mul_comm I_den F
      exact hm_ub.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega : m_num ≤ E * I_den)))
    have hprod : b ^ (I_den * D) * m ^ (I_den * D) ≤
        C_bm * (n + 1) ^ B_pow * (n + 1) ^ m_num := by
      rw [← mul_pow]
      have hcomm : I_den * F = F * I_den := Nat.mul_comm I_den F
      have hsum_exp : B_pow + m_num = E * I_den := by omega
      calc (b * m) ^ (I_den * D) ≤ (T_a a + m) ^ (I_den * D) := Nat.pow_le_pow_left hbm_le _
        _ ≤ 2 ^ (I_den * D) * ((T_a a) ^ (I_den * D) + m ^ (I_den * D)) :=
            add_pow_le_two_pow_mul _ _ _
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
    have hpowD : (b ^ (F * I_den)) ^ D ≤ ((C_pad * S_hon) ^ B_pow) ^ D := by
      rw [← pow_mul, ← pow_mul, show F * I_den * D = (I_den * D) * F by ring, pow_mul,
        Nat.mul_comm B_pow D, mul_pow, pow_mul S_hon]
      have hC_ge : C_bm ^ F ≤ C_pad ^ (D * B_pow) :=
        (by dsimp only [C_pad]; omega : C_bm ^ F ≤ C_pad).trans
          (Nat.le_self_pow (Nat.mul_pos hD hB_pow_pos).ne' _)
      calc (b ^ (I_den * D)) ^ F ≤ (C_bm * (n + 1) ^ B_pow) ^ F :=
            Nat.pow_le_pow_left hb_pow_ID F
        _ = C_bm ^ F * ((n + 1) ^ F) ^ B_pow := by
            rw [mul_pow, ← pow_mul, Nat.mul_comm B_pow F, pow_mul]
        _ ≤ C_pad ^ (D * B_pow) * (S_hon ^ D) ^ B_pow :=
            Nat.mul_le_mul hC_ge (Nat.pow_le_pow_left hShon_lb.le B_pow)
    exact (Nat.pow_le_pow_iff_left hD.ne').mp hpowD
  have hbw_len : bw.length ≤ (2 * C_bm + B_pow + 10) * S_hon := by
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
    rw [show bw.length = b.size from Nat.size_eq_bits_len b]
    exact hsz1.trans (Nat.mul_le_mul_left _ hnsz)
  have hcfg_le (k : ℕ) :=
    honest_cfg_linear_bound eS M hlook_eq hcapP_ge hcapP_log hM hD hDF hS_a a k
  have hws_len : (encList encBits ws).length ≤ m * (2 * (C_cfg * S_hon) + 1) := by
    have h := length_encList_le encBits ws (b := C_cfg * S_hon) fun w hw => by
      simp only [ws, List.mem_map, List.mem_range] at hw
      rcases hw with ⟨i, -, rfl⟩
      rw [show step^[i + 1] = (lookStep d look (P_fn a))^[((i + 1) * b)] by
        dsimp only [step]
        rw [← Function.iterate_mul, hbw_val, Nat.mul_comm]]
      exact (hcfg_le ((i + 1) * b)).1
    simpa only [ws, List.length_map, List.length_range] using h
  refine ⟨?_, ?_, ?_⟩
  · rw [show step^[m] = (lookStep d look (P_fn a))^[m * b] by
      dsimp only [step]
      rw [← Function.iterate_mul, hbw_val, Nat.mul_comm], hstep_eq]
    have hout_eq : ((stepOut d ((ι a).map eBit))^[m * b] (init d, [])).2 =
        (M.runFrom (M.initCfg (ι a)) (m * b)).output.map eBit :=
      congrArg Prod.fst (simulate_desc eS eBit M (ι a) (m * b))
    rw [hout_eq, ((hM a).runFrom_of_le hbm_ge).2]
    simp [indicator, ha]
  · have hm1 : 1 ≤ m := Nat.succ_pos _
    have hS1 : 1 ≤ S_hon := Nat.succ_pos _
    have hS_mS : S_hon ≤ m * S_hon := Nat.le_mul_of_pos_left _ hm1
    have h1_mS : 1 ≤ m * S_hon := hS1.trans hS_mS
    have hws_mS : m * (2 * (C_cfg * S_hon) + 1) ≤ (2 * C_cfg + 1) * (m * S_hon) := by
      have : m * (2 * (C_cfg * S_hon) + 1) ≤ m * ((2 * C_cfg + 1) * S_hon) :=
        Nat.mul_le_mul_left _ (by
          have : (2 * C_cfg + 1) * S_hon = 2 * (C_cfg * S_hon) + S_hon := by ring
          omega)
      linarith
    simp only [List.length_append, length_delimit, pad, List.length_replicate]
    have hbw' : bw.length ≤ (2 * C_bm + B_pow + 10) * (m * S_hon) :=
      hbw_len.trans (Nat.mul_le_mul_left _ hS_mS)
    have hpad' : C_pad * S_hon ≤ C_pad * (m * S_hon) := Nat.mul_le_mul_left _ hS_mS
    have hCu : C_u0 * (m * S_hon) =
        8 * (C_cfg * (m * S_hon)) + 4 * (C_pad * (m * S_hon)) +
          4 * ((2 * C_bm + B_pow + 10) * (m * S_hon)) + 32 * (m * S_hon) := by
      dsimp only [C_u0]
      ring
    have hws2 : 2 * (encList encBits ws).length ≤
        4 * (C_cfg * (m * S_hon)) + 2 * (m * S_hon) := by
      have : (2 * C_cfg + 1) * (m * S_hon) = 2 * (C_cfg * (m * S_hon)) + m * S_hon := by ring
      omega
    omega
  · intro i him
    let q_i : BlockQuery π :=
      ⟨P_fn a, step^[i] (init d, []), eCfgOut (step^[i + 1] (init d, [])), bw, pad⟩
    have hqi_len : (encBlk eP q_i).length =
        2 * (eP (P_fn a)).length + 1 +
          (2 * (eCfgOut (step^[i] (init d, []))).length + 1 +
            (2 * (eCfgOut (step^[i + 1] (init d, []))).length + 1 +
              (2 * bw.length + 1 + C_pad * S_hon))) := by
      simp only [encBlk_apply, encBlkFields, q_i, length_encProd, encBits_apply, pad,
        List.length_replicate]
    have hqi_lb : C_pad * S_hon ≤ (encBlk eP q_i).length := by linarith only [hqi_len]
    have hstep_i : step^[i] (init d, []) = (lookStep d look (P_fn a))^[i * b] (init d, []) := by
      dsimp only [step]
      rw [← Function.iterate_mul, hbw_val, Nat.mul_comm]
    have hstep_i1 : step^[i + 1] (init d, []) =
        (lookStep d look (P_fn a))^[((i + 1) * b)] (init d, []) := by
      dsimp only [step]
      rw [← Function.iterate_mul, hbw_val, Nat.mul_comm]
    have hqi_ub : (encBlk eP q_i).length ≤ C_blk_max * S_hon := by
      have h1 : (eP (P_fn a)).length ≤ C_P * S_hon := hP_len_S a
      have h2 : (eCfgOut (step^[i] (init d, []))).length ≤ C_cfg * S_hon := by
        rw [hstep_i]
        exact (hcfg_le (i * b)).1
      have h3 : (eCfgOut (step^[i + 1] (init d, []))).length ≤ C_cfg * S_hon := by
        rw [hstep_i1]
        exact (hcfg_le ((i + 1) * b)).1
      have hS1 : 1 ≤ S_hon := Nat.succ_pos _
      have hC_eq : C_blk_max * S_hon =
          2 * (C_P * S_hon) + 4 * (C_cfg * S_hon) +
            2 * ((2 * C_bm + B_pow + 10) * S_hon) + C_pad * S_hon + 24 * S_hon := by
        dsimp only [C_blk_max]
        ring
      linarith only [hqi_len, h1, h2, h3, hbw_len, hC_eq, hS1]
    refine ⟨hqi_lb, hqi_ub, mem_blockLang_of_honest (q := q_i) ?_ ?_ ?_ ?_⟩
    · change (ofBits bw) ^ (F * I_den) ≤ ((encBlk eP q_i).length + 1) ^ B_pow
      rw [hbw_val]
      exact hb_step_le.trans (Nat.pow_le_pow_left (hqi_lb.trans (Nat.le_succ _)) B_pow)
    · have hge_n : n ≤ (encBlk eP q_i).length := by
        have h2 : 1 ≤ C_pad := Nat.le_add_left 1 _
        have h3 : S_hon ≤ C_pad * S_hon := Nat.le_mul_of_pos_left _ h2
        linarith only [hShon_ge, h3, hqi_lb]
      exact (hcapP_log a).trans (Nat.mul_le_mul_left K_cap (Nat.add_le_add_right
        (Nat.size_le_size hge_n) 1))
    · intro s_j _
      have hiter_j : (lookStep d look (P_fn a))^[s_j] (step^[i] (init d, [])) =
          (lookStep d look (P_fn a))^[s_j + i * b] (init d, []) := by
        rw [hstep_i, ← Function.iterate_add_apply]
      have hpad_ge : C_cfg * S_hon ≤ (encBlk eP q_i).length :=
        (Nat.mul_le_mul_right _ ((Nat.le_add_left C_cfg _).trans (Nat.le_succ _))).trans hqi_lb
      change let cj := (lookStep d look (P_fn a))^[s_j] (step^[i] (init d, []))
        (eCfgOut cj).length ≤ (encBlk eP q_i).length ∧
          cj.1.workTapes.length ≤ descLen d ∧ cj.1.inputPos ≤ capP (P_fn a) ∧ cj.2.length ≤ 1
      dsimp only
      rw [hiter_j]
      obtain ⟨hl, ht, hp, ho⟩ := hcfg_le (s_j + i * b)
      exact ⟨hl.trans hpad_ge, ht, hp, ho⟩
    · change eCfgOut (step^[i + 1] (init d, [])) =
        eCfgOut ((lookStep d look (P_fn a))^[ofBits bw] (step^[i] (init d, [])))
      rw [hstep_i, hstep_i1, hbw_val, ← Function.iterate_add_apply]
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
    ComputableInO (fun p : VPadBits => p.totalLen + 1) encVPadBits encNat
      (fun p => (encVPadBits p).length) (fun p => (encVPadBits p).length) :=
  ((ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear
    encVPadBits_totalLen_inO).mono 4 (fun _ => by omega) (fun _ => by omega)

/-- Oracle time-plus-space envelope for `vPadBitsLook` on `VPadBits`. -/
theorem vPadBits_TL_le (p : VPadBits) (pos : ℕ) (hpos : pos ≤ p.totalLen + 1) :
    (p.framed.length + 1) * ((encNat pos).length + 1) ^ 2 +
        (encProd encVPadBits encNat (p, pos)).length +
      (encProd encVPadBits encNat (p, pos)).length ≤
      16 * ((encVPadBits p).length + 1) * ((encNat (p.totalLen + 1)).length + 1) ^ 2 := by
  have hpos_len : (encNat pos).length ≤ (encNat (p.totalLen + 1)).length := length_encNat_mono hpos
  have hp := length_encProd (enc₁ := encVPadBits) (enc₂ := encNat) (p, pos)
  have hp1 : p.framed.length ≤ (encVPadBits p).length := encVPadBits_framed_length_le p
  dsimp only at hp ⊢
  have h2 : ((encNat pos).length + 1) ^ 2 ≤ ((encNat (p.totalLen + 1)).length + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h3 : (encNat (p.totalLen + 1)).length + 1 ≤ ((encNat (p.totalLen + 1)).length + 1) ^ 2 :=
    Nat.le_self_pow two_ne_zero _
  have h4 : 1 ≤ ((encNat (p.totalLen + 1)).length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  nlinarith

/-- Length, binary-size, and parameter-encoding bounds for polynomial virtual zero-padding. -/
theorem vPadBits_param_len_le {c k : ℕ} (hk : 1 ≤ k) (y : List Bool) :
    let padLen := c * (y.length + 1) ^ k + c
    let Kι := 2 * c + 3
    let D_sz := 2 * Kι + k + 2
    ((delimit y ++ List.replicate padLen false).length + 1 ≤ Kι * (y.length + 1) ^ k) ∧
    (((delimit y ++ List.replicate padLen false).length + 1).size + 1 ≤
      D_sz * (y.length.size + 1)) ∧
    (encVPadBits ⟨delimit y, (delimit y).length, (delimit y).length + padLen⟩).length ≤
      (16 + 32 * D_sz) * (y.length + 1) := by
  intro padLen Kι D_sz
  have hιLen : (delimit y ++ List.replicate padLen false).length = (delimit y).length + padLen := by
    simp only [List.length_append, List.length_replicate]
  have hι_le : (delimit y ++ List.replicate padLen false).length + 1 ≤ Kι * (y.length + 1) ^ k := by
    rw [hιLen, length_delimit]
    have h1 : y.length + 1 ≤ (y.length + 1) ^ k := Nat.le_self_pow (by omega) _
    have h2 : 1 ≤ (y.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [padLen, Kι]
    nlinarith
  have hι_sz : ((delimit y ++ List.replicate padLen false).length + 1).size + 1 ≤
      D_sz * (y.length.size + 1) :=
    (Nat.add_le_add_right (Nat.size_le_size (hι_le.trans (Nat.le_add_right _ _))) 1).trans
      (size_mul_pow_add_le Kι k y.length)
  refine ⟨hι_le, hι_sz, ?_⟩
  have h1 : (encNat (delimit y).length).length ≤ (delimit y).length := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 : (encNat ((delimit y).length + padLen)).length ≤ D_sz * (y.length.size + 1) := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size (by rw [← hιLen]; omega)).trans ((Nat.le_succ _).trans hι_sz)
  have hsz1 : y.length.size + 1 ≤ y.length + 1 := by
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := y.length))
    omega
  simp only [encVPadBits_apply, encVPadBitsFields, length_encProd, encBits_apply]
  have hfr := length_delimit y
  nlinarith

/-! ### Shared alternation-trading helpers (#2896) -/

/-- Multiplying a unary natural number by a fixed constant `K` in linear time `O(n)`. -/
theorem repeatUnary_inO (K : ℕ) :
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
    have := length_undelimit_le x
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
        (⟨delimit y, (delimit y).length, (delimit y).length + (c * (y.length + 1) ^ k + c)⟩ :
          VPadBits))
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

/-- Probe witness packing block index `k ≤ len` in unary (`leadingTrues`) followed by an `L_b`-bit
sub-witness `u'` starting at offset `len + 1` inside a word of total length `L`. -/
theorem mkBlockProbe_spec {k len L L_b : ℕ} (hk : k ≤ len) (hL : len + 1 + L_b ≤ L)
    (u' : List Bool) (hu' : u'.length = L_b) :
    let w := List.replicate k true ++ false :: List.replicate (len - k) false ++
      (u' ++ List.replicate (L - (len + 1 + L_b)) false)
    w.length = L ∧ leadingTrues w = k ∧ (w.drop (len + 1)).take L_b = u' := by
  let pre := List.replicate k true ++ false :: List.replicate (len - k) false
  let post := u' ++ List.replicate (L - (len + 1 + L_b)) false
  have hpre_len : pre.length = len + 1 := by
    simp only [pre, List.length_append, List.length_cons, List.length_replicate]
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_replicate, hu']
    omega
  · have hassoc : pre ++ post = List.replicate k true ++ false ::
        (List.replicate (len - k) false ++ post) := by
      simp only [pre, List.append_assoc, List.cons_append]
    rw [hassoc]
    exact leadingTrues_replicate_append k _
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

/-- Shared block-parameter and `BlockLangᶜ ∈ Σ₂TIME` setup for iterated alternation trading under
rational slowdown parameters `(p_eff, q_eff)` (tracked in #2896). -/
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
