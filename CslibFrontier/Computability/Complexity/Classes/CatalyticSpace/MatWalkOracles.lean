/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatWalkMachine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Logspace Matrix-Walk Oracles for KMPS Theorem 7

Defines the four canonical logspace matrix-walk oracles for Koucký–Mertz–Pyne–Sami Theorem 7
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §3) atop `matWalkNQM` (`MatWalkMachine.lean`):

- `Cslib.Complexity.MatWalkReachLang ∈ NL encBits` (for `CNSPACE`),
- `Cslib.Complexity.MatWalkCoReachLang ∈ coNL encBits` (for `coCNSPACE`),
- `Cslib.Complexity.MatWalkBPPromise ∈ PromiseBPL encBits` (for `CBPSPACE`),
- `Cslib.Complexity.MatWalkPrLang ∈ PL encBits` (for `CPrSPACE`),

together with exact matrix-power membership characterizations on `encMatWalkQuery tag K iStart A`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §3, Theorem 7, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity

open Matrix _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-! ### The four KMPS Theorem 7 logspace oracles and membership proofs -/

/-- **`NL` matrix-walk oracle for `CNSPACE`**: on `encMatWalkQuery false K iStart A`, accepts iff
some `K`-step branch escapes (`(C ^ K *ᵥ 1) iStart < 2 ^ K`); on `tag = true`, accepts iff some
non-escaping `K`-step branch ends at an accepting vertex (`0 < (C ^ K *ᵥ e) iStart`). -/
@[expose] def MatWalkReachLang : Set (List Bool) :=
  {w | 0 < nqmProb (matWalkNQM .reach) w (walkStart w) (walkFuel w.length)}

/-- **`coNL` matrix-walk oracle for `coCNSPACE`**: complement of `MatWalkReachLang`. -/
@[expose] def MatWalkCoReachLang : Set (List Bool) :=
  MatWalkReachLangᶜ

/-- **`PL` matrix-walk oracle for `CPrSPACE`**: on `tag = false`, accepts iff some `K`-step branch
escapes (`(C ^ K *ᵥ 1) iStart < 2 ^ K`); on `tag = true`, accepts iff strict majority of `K`-step
branches stay and accept (`2 ^ (K - 1) < (C ^ K *ᵥ e) iStart`). -/
@[expose] def MatWalkPrLang : Set (List Bool) :=
  {w | (1 : ℚ) / 2 < nqmProb (matWalkNQM .pr) w (walkStart w) (walkFuel w.length)}

/-- **`PromiseBPL` matrix-walk promise oracle for `CBPSPACE`**:
- On `tag = false`: `yes` = full stay probability `1`; `no` = stay probability `≤ 5 / 6`.
- On `tag = true`: `yes` = accept-and-stay probability `> 1 / 2`; `no` = `≤ 1 / 3`. -/
@[expose] def MatWalkBPPromise : PromiseProblem (List Bool) where
  yes := {w | if matWalkTag w then
      (1 : ℚ) / 2 < nqmProb (matWalkNQM .bpSingle) w (walkStart w) (walkFuel w.length)
    else
      nqmProb (matWalkNQM .bpSingle) w (walkStart w) (walkFuel w.length) = 1}
  no := {w | if matWalkTag w then
      nqmProb (matWalkNQM .bpSingle) w (walkStart w) (walkFuel w.length) ≤ 1 / 3
    else
      nqmProb (matWalkNQM .bpSingle) w (walkStart w) (walkFuel w.length) ≤ 5 / 6}
  disjoint := by
    rw [Set.disjoint_left]
    intro w hy hn
    simp only [Set.mem_ofPred_eq] at hy hn
    split_ifs at hy hn <;> linarith

/-- `MatWalkReachLang` belongs to `NL encBits`. -/
theorem MatWalkReachLang_mem_NL : MatWalkReachLang ∈ NL encBits := by
  obtain ⟨k, State, hFin, P, c, hP⟩ := matWalkNQM_compiled .reach
  refine ⟨k, State, hFin, P.toNTM, c, fun w => ?_, fun w => ?_⟩
  · obtain ⟨hs, fuel, htime, hrat⟩ := hP w
    refine ⟨by simpa only [encBits_apply] using hs, ?_⟩
    simp only [encBits_apply]
    rw [P.accepts_toNTM_iff htime]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ fuel := by positivity
    change 0 < nqmProb (matWalkNQM .reach) w (walkStart w) (walkFuel w.length) ↔ _
    rw [← hrat, div_pos_iff_of_pos_right hpos]
    exact_mod_cast Iff.rfl
  · obtain ⟨_, fuel, htime, _⟩ := hP w
    exact ⟨fuel, by simpa only [encBits_apply] using htime⟩

/-- `MatWalkCoReachLang` belongs to `coNL encBits`. -/
theorem MatWalkCoReachLang_mem_coNL : MatWalkCoReachLang ∈ coNL encBits := by
  change MatWalkCoReachLangᶜ ∈ NL encBits
  simpa [MatWalkCoReachLang] using MatWalkReachLang_mem_NL

/-- `MatWalkPrLang` belongs to `PL encBits` (`= PrSPACE encBits Nat.log2`). -/
theorem MatWalkPrLang_mem_PL : MatWalkPrLang ∈ PL encBits := by
  obtain ⟨k, State, hFin, P, c, hP⟩ := matWalkNQM_compiled .pr
  refine ⟨k, State, hFin, P, c, fun w => ?_⟩
  obtain ⟨hs, fuel, htime, hrat⟩ := hP w
  refine ⟨by simpa only [encBits_apply] using hs, fuel,
    by simpa only [encBits_apply] using htime, ?_⟩
  simp only [encBits_apply]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ fuel := by positivity
  change (1 : ℚ) / 2 < nqmProb (matWalkNQM .pr) w (walkStart w) (walkFuel w.length) ↔ _
  rw [← hrat, div_lt_div_iff₀ (by norm_num) hpos, one_mul, mul_comm _ (2 : ℚ)]
  exact_mod_cast Iff.rfl

/-- Exact amplification identity relating `matWalkNQM .bpAmp` to `matWalkNQM .bpSingle` on EVERY
bitstring `w : List Bool` (valid or malformed). -/
theorem nqmProb_bpAmp_eq_bpSingle (w : List Bool) :
    let p := nqmProb (matWalkNQM .bpSingle) w (walkStart w) (walkFuel w.length)
    0 ≤ p ∧ p ≤ 1 ∧
      nqmProb (matWalkNQM .bpAmp) w (walkStart w) (walkFuel w.length) =
        if matWalkTag w then binTail 11 5 p else p ^ 7 := by
  rcases nqmProb_prefix_decomp .bpSingle w with ⟨hno, h0⟩ |
    ⟨K, iStart, hK1, hlen, hiLt, hiPrev, hiFalse, hps⟩
  · rcases nqmProb_prefix_decomp .bpAmp w with ⟨_, h0A⟩ |
      ⟨K, iStart, hK1, hlen, hiLt, _, hiFalse, _⟩
    · refine ⟨by rw [h0], by rw [h0]; norm_num, ?_⟩
      rw [h0, h0A]
      cases matWalkTag w <;> norm_num [binTail]
    · exact absurd ⟨K, hK1, hlen, iStart, hiLt, hiFalse⟩ hno
  · rcases nqmProb_prefix_decomp .bpAmp w with ⟨hnoA, _⟩ |
      ⟨K', iStart', _, hlen', hiLt', hiPrev', hiFalse', hpa⟩
    · exact absurd ⟨K, hK1, hlen, iStart, hiLt, hiFalse⟩ hnoA
    · have hKK : K' = K := matWalkQueryLen_injective (hlen'.symm.trans hlen)
      subst K'
      have hiEq : iStart' = iStart := by
        rcases lt_trichotomy iStart' iStart with hlt | heq | hgt
        · exact absurd (hiPrev iStart' hlt) hiFalse'
        · exact heq
        · exact absurd (hiPrev' iStart hgt) hiFalse
      subst iStart'
      have hwtEq : ∀ u m, walkTrialProb .bpAmp w K (matWalkTag w) u m =
          walkTrialProb .bpSingle w K (matWalkTag w) u m := by
        intro u m
        induction m generalizing u with
        | zero => simp [walkTrialProb, walkStayIsHit]
        | succ m ih =>
          have hescA : walkEscapeIsHit .bpAmp (matWalkTag w) = false := by
            cases matWalkTag w <;> rfl
          have hescS : walkEscapeIsHit .bpSingle (matWalkTag w) = false := by
            cases matWalkTag w <;> rfl
          simp only [walkTrialProb, hescA, hescS, Bool.false_eq_true, ↓reduceIte]
          cases rowScan w K u 0 0 0 <;> cases rowScan w K u 1 0 0 <;> simp [ih]
      have hpB := walkTrialProb_bounds .bpSingle w K (matWalkTag w) iStart K
      simp only [show ¬ (WalkVariant.bpSingle = .pr ∧ matWalkTag w = false) by simp,
        show ¬ (WalkVariant.bpAmp = .pr ∧ matWalkTag w = false) by simp, ↓reduceIte,
        walkInitReps, walkTargetHits] at hps hpa
      have hps' : nqmProb (matWalkNQM .bpSingle) w (walkStart w) (walkFuel w.length) =
          walkTrialProb .bpSingle w K (matWalkTag w) iStart K := by
        simpa [binTail_self_pow] using hps
      refine ⟨hps' ▸ hpB.1, hps' ▸ hpB.2, ?_⟩
      rw [hpa, hwtEq, ← hps']
      cases htag : matWalkTag w with
      | true => simp
      | false => simp [binTail_self_pow]

/-- `MatWalkBPPromise` belongs to `PromiseBPL encBits` (`= PromiseBPSPACE encBits Nat.log2`). -/
theorem MatWalkBPPromise_mem_PromiseBPL : MatWalkBPPromise ∈ PromiseBPL encBits := by
  obtain ⟨k, State, hFin, P, c, hP⟩ := matWalkNQM_compiled .bpAmp
  refine ⟨k, State, hFin, P, c, fun w => ?_⟩
  obtain ⟨hs, fuel, htime, hrat⟩ := hP w
  obtain ⟨hp0, hp1, hamp⟩ := nqmProb_bpAmp_eq_bpSingle w
  set p := nqmProb (matWalkNQM .bpSingle) w (walkStart w) (walkFuel w.length)
  have hpos : (0 : ℚ) < (2 : ℚ) ^ fuel := by positivity
  refine ⟨by simpa only [encBits_apply] using hs, fuel, by simpa only [encBits_apply] using htime,
    ?_, ?_⟩
  · intro hy
    simp only [encBits_apply]
    have hge : (2 : ℚ) / 3 ≤ nqmProb (matWalkNQM .bpAmp) w (walkStart w) (walkFuel w.length) := by
      simp only [MatWalkBPPromise, Set.mem_ofPred_eq] at hy
      rw [hamp]
      cases htag : matWalkTag w with
      | true =>
        simp only [htag, ↓reduceIte] at hy ⊢
        exact binTail_11_5_half.trans (binTail_mono (by norm_num) (by linarith) hp1)
      | false =>
        simp only [htag, Bool.false_eq_true, ↓reduceIte] at hy ⊢
        change p = 1 at hy
        rw [hy]
        norm_num
    rw [← hrat, div_le_div_iff₀ (by norm_num) hpos, mul_comm _ (3 : ℚ)] at hge
    exact_mod_cast hge
  · intro hn
    simp only [encBits_apply]
    have hle : nqmProb (matWalkNQM .bpAmp) w (walkStart w) (walkFuel w.length) ≤ (1 : ℚ) / 3 := by
      simp only [MatWalkBPPromise, Set.mem_ofPred_eq] at hn
      rw [hamp]
      cases htag : matWalkTag w with
      | true =>
        simp only [htag, ↓reduceIte] at hn ⊢
        exact (binTail_mono hp0 hn (by norm_num)).trans binTail_11_5_third
      | false =>
        simp only [htag, Bool.false_eq_true, ↓reduceIte] at hn ⊢
        calc p ^ 7 ≤ ((5 : ℚ) / 6) ^ 7 := pow_le_pow_left₀ hp0 hn 7
          _ ≤ 1 / 3 := by norm_num
    rw [← hrat, div_le_div_iff₀ hpos (by norm_num), one_mul, mul_comm _ (3 : ℚ)] at hle
    exact_mod_cast hle

/-! ### Direct membership characterizations on `encMatWalkQuery` -/

/-- `MatWalkReachLang` on `tag = false` tests whether any `K`-step branch escapes. -/
theorem mem_MatWalkReachLang_enc_false {K : ℕ} (hK : 1 ≤ K) (iStart : Fin K)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, (A u.castSucc v.castSucc).val ≤ 2) :
    encMatWalkQuery false K iStart.val A ∈ MatWalkReachLang ↔
      ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ fun _ => 1) iStart <
        2 ^ K := by
  change 0 < nqmProb (matWalkNQM .reach) _ _ _ ↔ _
  rw [nqmProb_encMatWalkQuery .reach false hK iStart A hrow]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  rw [sub_pos, div_lt_one hpos]
  exact_mod_cast Iff.rfl

/-- `MatWalkReachLang` on `tag = true` tests whether any `K`-step branch stays and accepts. -/
theorem mem_MatWalkReachLang_enc_true {K : ℕ} (hK : 1 ≤ K) (iStart : Fin K)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, (A u.castSucc v.castSucc).val ≤ 2) :
    encMatWalkQuery true K iStart.val A ∈ MatWalkReachLang ↔
      0 < ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ
        fun i : Fin K => (A i.castSucc (Fin.last K)).val % 2) iStart := by
  change 0 < nqmProb (matWalkNQM .reach) _ _ _ ↔ _
  rw [nqmProb_encMatWalkQuery .reach true hK iStart A hrow]
  simp only [↓reduceIte]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  rw [div_pos_iff_of_pos_right hpos]
  exact_mod_cast Iff.rfl

/-- `MatWalkCoReachLang` on `tag = false` tests full stay count (no escape). -/
theorem mem_MatWalkCoReachLang_enc_false {K : ℕ} (hK : 1 ≤ K) (iStart : Fin K)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, (A u.castSucc v.castSucc).val ≤ 2)
    (hle : ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ fun _ => 1) iStart ≤
      2 ^ K) :
    encMatWalkQuery false K iStart.val A ∈ MatWalkCoReachLang ↔
      ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ fun _ => 1) iStart =
        2 ^ K := by
  change encMatWalkQuery false K iStart.val A ∉ MatWalkReachLang ↔ _
  rw [mem_MatWalkReachLang_enc_false hK iStart A hrow]
  exact ⟨fun h => le_antisymm hle (not_lt.mp h), fun h => by omega⟩

/-- `MatWalkCoReachLang` on `tag = true` tests zero accepting paths. -/
theorem mem_MatWalkCoReachLang_enc_true {K : ℕ} (hK : 1 ≤ K) (iStart : Fin K)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, (A u.castSucc v.castSucc).val ≤ 2) :
    encMatWalkQuery true K iStart.val A ∈ MatWalkCoReachLang ↔
      ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ
        fun i : Fin K => (A i.castSucc (Fin.last K)).val % 2) iStart = 0 := by
  change encMatWalkQuery true K iStart.val A ∉ MatWalkReachLang ↔ _
  rw [mem_MatWalkReachLang_enc_true hK iStart A hrow]
  omega

/-- `MatWalkPrLang` on `tag = false` tests whether any `K`-step branch escapes. -/
theorem mem_MatWalkPrLang_enc_false {K : ℕ} (hK : 1 ≤ K) (iStart : Fin K)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, (A u.castSucc v.castSucc).val ≤ 2) :
    encMatWalkQuery false K iStart.val A ∈ MatWalkPrLang ↔
      ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ fun _ => 1) iStart <
        2 ^ K := by
  change (1 : ℚ) / 2 < nqmProb (matWalkNQM .pr) _ _ _ ↔ _
  rw [nqmProb_encMatWalkQuery .pr false hK iStart A hrow]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  set s := ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ fun _ => 1) iStart
  have hiff : (1 : ℚ) / 2 < (1 + (1 - (s : ℚ) / 2 ^ K)) / 2 ↔ (s : ℚ) / 2 ^ K < 1 := by
    constructor <;> intro h <;> linarith
  rw [hiff, div_lt_one hpos]
  exact_mod_cast Iff.rfl

/-- `MatWalkPrLang` on `tag = true` tests strict-majority accepting stay count. -/
theorem mem_MatWalkPrLang_enc_true {K : ℕ} (hK : 1 ≤ K) (iStart : Fin K)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, (A u.castSucc v.castSucc).val ≤ 2) :
    encMatWalkQuery true K iStart.val A ∈ MatWalkPrLang ↔
      2 ^ (K - 1) < ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ
        fun i : Fin K => (A i.castSucc (Fin.last K)).val % 2) iStart := by
  change (1 : ℚ) / 2 < nqmProb (matWalkNQM .pr) _ _ _ ↔ _
  rw [nqmProb_encMatWalkQuery .pr true hK iStart A hrow]
  simp only [↓reduceIte]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  have h2K : (2 : ℕ) ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ, mul_comm]
  rw [div_lt_div_iff₀ (by norm_num) hpos, one_mul, mul_comm _ (2 : ℚ)]
  set v := ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ
    fun i : Fin K => (A i.castSucc (Fin.last K)).val % 2) iStart
  have hiff : (2 : ℕ) ^ K < 2 * v ↔ 2 ^ (K - 1) < v := by
    rw [h2K]
    omega
  rw [← hiff]
  exact_mod_cast Iff.rfl

/-- `MatWalkBPPromise` promise membership on `encMatWalkQuery false` (stay test). -/
theorem enc_MatWalkBPPromise_false {K : ℕ} (hK : 1 ≤ K) (iStart : Fin K)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, (A u.castSucc v.castSucc).val ≤ 2) :
    (((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ fun _ => 1) iStart =
        2 ^ K →
      encMatWalkQuery false K iStart.val A ∈ MatWalkBPPromise.yes) ∧
    (12 * ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ fun _ => 1) iStart ≤
        10 * 2 ^ K →
      encMatWalkQuery false K iStart.val A ∈ MatWalkBPPromise.no) := by
  have hp := nqmProb_encMatWalkQuery .bpSingle false hK iStart A hrow
  have hpos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  constructor
  · intro heq
    simp only [MatWalkBPPromise, Set.mem_ofPred_eq, matWalkTag_encMatWalkQuery, Bool.false_eq_true,
      ↓reduceIte, hp]
    rw [heq]
    push_cast
    exact div_self hpos.ne'
  · intro hle
    simp only [MatWalkBPPromise, Set.mem_ofPred_eq, matWalkTag_encMatWalkQuery, Bool.false_eq_true,
      ↓reduceIte, hp]
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have hq : (12 : ℚ) * (((Matrix.of fun i j : Fin K =>
        (A i.castSucc j.castSucc).val) ^ K *ᵥ fun _ => 1) iStart : ℚ) ≤ 10 * (2 : ℚ) ^ K := by
      exact_mod_cast hle
    linarith

/-- `MatWalkBPPromise` promise membership on `encMatWalkQuery true` (decision test). -/
theorem enc_MatWalkBPPromise_true {K : ℕ} (hK : 1 ≤ K) (iStart : Fin K)
    (A : Fin (K + 1) → Fin (K + 1) → Fin 3)
    (hrow : ∀ u : Fin K, ∑ v : Fin K, (A u.castSucc v.castSucc).val ≤ 2) :
    (2 ^ K < 2 * ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ
        fun i : Fin K => (A i.castSucc (Fin.last K)).val % 2) iStart →
      encMatWalkQuery true K iStart.val A ∈ MatWalkBPPromise.yes) ∧
    (3 * ((Matrix.of fun i j : Fin K => (A i.castSucc j.castSucc).val) ^ K *ᵥ
        fun i : Fin K => (A i.castSucc (Fin.last K)).val % 2) iStart ≤ 2 ^ K →
      encMatWalkQuery true K iStart.val A ∈ MatWalkBPPromise.no) := by
  have hp := nqmProb_encMatWalkQuery .bpSingle true hK iStart A hrow
  have hpos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  constructor
  · intro hgt
    simp only [MatWalkBPPromise, Set.mem_ofPred_eq, matWalkTag_encMatWalkQuery, ↓reduceIte, hp]
    rw [div_lt_div_iff₀ (by norm_num) hpos, one_mul, mul_comm _ (2 : ℚ)]
    exact_mod_cast hgt
  · intro hle
    simp only [MatWalkBPPromise, Set.mem_ofPred_eq, matWalkTag_encMatWalkQuery, ↓reduceIte, hp]
    rw [div_le_div_iff₀ hpos (by norm_num), one_mul, mul_comm _ (3 : ℚ)]
    exact_mod_cast hle

end Cslib.Complexity
