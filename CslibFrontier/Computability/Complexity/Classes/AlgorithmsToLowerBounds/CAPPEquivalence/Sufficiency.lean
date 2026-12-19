/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.CAPPEquivalence.Defs
public import CslibFrontier.Computability.Complexity.Classes.EXP

import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Decoding
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.CAPPEquivalence.BucketEngine
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.DeMorganVerify
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.DeMorganVerifyExt
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Sufficiency `(⟸)` for `NEXP` lower bounds from nondeterministic `CAPP`

Proves that infinitely-often subexponential nondeterministic `±1/12`-`CAPP` with sublinear advice
for `P/poly`, `NCᵏ` (`k ≥ 1`), or `TC⁰` implies `NEXP ⊄ P/poly`, `NEXP ⊄ NCᵏ`, or `NEXP ⊄ TC⁰`,
respectively, by instantiating `MABucketSetup.false_of_rawCertPair`.
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

open Finset
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.AlgorithmsToLowerBounds

private theorem computableInPolyTime_maPair (S : MABucketSetup) :
    ComputableInPolyTime (fun p : List Bool × List Bool => S.maArity (delimit p.1 ++ p.2))
      (encProd encBits encBits) encUnary ∧
    ComputableInPolyTime (fun p : List Bool × List Bool => (S.maCircuit (delimit p.1 ++ p.2)).code)
      (encProd encBits encBits) Boolean.encCode :=
  ⟨(show ComputableInPolyTime
      (fun p : List Bool × List Bool => S.randPoly.eval p.1.length + p.1.length + 1)
      (encProd encBits encBits) encUnary by polytime).of_enc_eq fun p =>
      congrArg encUnary (S.maArity_delimit ..),
    S.hCircuitCode.comp (ComputableInPolyTime.of_eq fun _ => rfl)⟩

private theorem one_add_le_of_bucket {S : MABucketSetup} {n m : ℕ} (hm_lo : S.arityBound n ≤ m) :
    n + 1 ≤ m :=
  (Nat.le_self_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one S.hBucketDegPos)) (n + 1))
    |>.trans ((Nat.le_mul_of_pos_left _ S.hBucketConstPos).trans hm_lo)

private theorem polylog_clog_pow_le {k cE eN n N : ℕ}
    (hN : Nat.clog 2 (N + 1) ≤ eN * (Nat.log 2 n + 1)) :
    cE * (Nat.log 2 N + 1) ^ k + 1 ≤ (cE * (eN + 1) ^ k + 1) * (Nat.log 2 n + 1) ^ k := by
  have hlog : Nat.log 2 N + 1 ≤ (eN + 1) * (Nat.log 2 n + 1) := by
    have h1 := (Nat.log_mono_right (Nat.le_add_right N 1)).trans (Nat.log_le_clog 2 _)
    rw [Nat.add_mul, one_mul]
    omega
  have hpow := (Nat.pow_le_pow_left hlog k).trans_eq (Nat.mul_pow _ _ k)
  nlinarith only [hpow, Nat.one_le_pow k (Nat.log 2 n + 1) (Nat.succ_pos _)]

private theorem polylog_add_le {k n m cE eB : ℕ} (hk : 1 ≤ k) (hnm : n ≤ m) :
    cE * (Nat.log 2 n + 1) ^ k + eB * (Nat.log 2 n + 1) + 6 ≤
      (cE + eB + 6) * (Nat.log 2 m + 1) ^ k := by
  have hlog_nm : Nat.log 2 n + 1 ≤ Nat.log 2 m + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right hnm) 1
  have h1pow : 1 ≤ (Nat.log 2 m + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow : (Nat.log 2 n + 1) ^ k ≤ (Nat.log 2 m + 1) ^ k := Nat.pow_le_pow_left hlog_nm k
  have hlog1 : Nat.log 2 n + 1 ≤ (Nat.log 2 m + 1) ^ k :=
    hlog_nm.trans (Nat.le_self_pow (by omega) _)
  nlinarith only [h1pow, hpow, hlog1]

/-- **Sufficiency for `P/poly`**: infinitely-often subexponential nondeterministic `CAPP` for
polynomial-size De Morgan circuits implies `NEXP ⊄ P/poly`. -/
theorem exists_mem_NEXP_notMem_PPoly_of_ioSubexpNondetCAPP
    (hCAPP : HasIOSubexpNondetCAPPForPPoly) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  classical
  by_contra hAll
  push Not at hAll
  obtain ⟨S⟩ := exists_ma_bucket_setup_of_NEXP_subset_PPoly fun L hL =>
    mem_PPolyOn_encBits_iff.mpr (hAll L hL)
  obtain ⟨d_s, hds⟩ := exists_succ_pow_bound_of_polynomiallyBounded
    (by fun_prop : PolynomiallyBounded S.sizeBound)
  let fbF (k : ℕ) : Circuit Boolean.signature k 1 :=
    Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0
  obtain ⟨hq2_pt, hcode2_pt⟩ := computableInPolyTime_maPair S
  let encP := encProd (encProd encBits encBits) encBits
  have hqu_pt := hq2_pt.comp (ComputableInPolyTime.fst (encProd encBits encBits) encBits)
  have hbad_pt : ComputableInPolyTime
      (fun ((x, y), _) =>
        (⟨S.maArity (delimit x ++ y), fbF _⟩ : Σ n, Circuit Boolean.signature n 1))
      encP (Boolean.encCircuit 1) :=
    (show ComputableInPolyTime (fun ((x, y), _) => (S.maArity (delimit x ++ y),
        ([(Boolean.Op.const false, ([] : List ℕ))], [S.maArity (delimit x ++ y)])))
      encP (encProd encUnary Boolean.encCode) by polytime).of_enc_eq fun ((_, _), _) => by
        simp only [fbF, Boolean.encCircuit_apply, Circuit.code_oneGate]
        rfl
  have hout_pt : ComputableInPolyTime
      (fun ((x, y), _) =>
        (⟨S.maArity (delimit x ++ y), S.maCircuit (delimit x ++ y)⟩ :
          Σ n, Circuit Boolean.signature n 1)) encP (Boolean.encCircuit 1) :=
    (hqu_pt.prod (hcode2_pt.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun ((_, _), _) => by
      rw [Circuit.encCircuit_apply]
      rfl
  refine S.false_of_rawCertPair (hCAPP d_s) (fun _ _ _ => fbF _)
    (fun x y _ => S.maCircuit (delimit x ++ y)) (Boolean.Op.const false) fbF
    (fun _ => Circuit.code_oneGate _ _) hbad_pt hout_pt
    (P_raw := fun m _ c => c.size ≤ (m + 1) ^ d_s) (fun _ _ hsz _ _ h => hsz ▸ h)
    (PolynomiallyBounded.const 0) fun n m x y hn4 hx hy hm_lo _ => ?_
  have hfb0 : (fbF (S.maArity (delimit x ++ y))).satCount Boolean.interpretation = 0 := by
    simp only [fbF, Circuit.satCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _
    simp only [Circuit.eval_oneGate, Boolean.interpretation, Bool.false_eq_true, not_false_eq_true]
  exact ⟨fun _ => ⟨by
      simpa only [fbF, Circuit.size_oneGate] using Nat.one_le_pow d_s (m + 1) (Nat.succ_pos m),
      (S.hCircuitSize hx hy).trans (hds (by omega) (one_add_le_of_bucket hm_lo)),
      Nat.le_add_right _ _⟩,
    ⟨[], le_rfl, hfb0, rfl⟩⟩

private theorem circuitEvalLanguage_mem_NEXP :
    (circuitEvalLanguage : Set (List Bool)) ∈ NEXP encBits :=
  EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P))

/-- **Sufficiency for `NCᵏ` (`k ≥ 1`)**: infinitely-often subexponential nondeterministic `CAPP`
for `NCᵏ` circuits implies `NEXP ⊄ NCᵏ`. -/
theorem exists_mem_NEXP_notMem_NC_of_ioSubexpNondetCAPP {k : ℕ} (hk : 1 ≤ k)
    (hCAPP : HasIOSubexpNondetCAPPForNC k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k := by
  classical
  by_contra hAll
  push Not at hAll
  obtain ⟨S⟩ := exists_ma_bucket_setup_of_NEXP_subset_PPoly fun L hL =>
    mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly k (hAll L hL))
  obtain ⟨cE, sE_raw, hsE_poly, hU_NC⟩ :=
    PolylogDepth.mem_iff.1 (hAll circuitEvalLanguage circuitEvalLanguage_mem_NEXP)
  obtain ⟨CE, dE, hsE_le⟩ := polynomiallyBounded_iff_le.mp hsE_poly
  let sE_fn (N : ℕ) : ℕ := CE * (N + 1) ^ dE
  let dE_fn (N : ℕ) : ℕ := cE * (Nat.log 2 N + 1) ^ k
  have hsE_mono : Monotone sE_fn :=
    fun _ _ h => Nat.mul_le_mul_left CE (Nat.pow_le_pow_left (by omega) dE)
  have hdE_mono : Monotone dE_fn := fun _ _ h =>
    Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) k)
  let N_max (n : ℕ) : ℕ := S.arityBound n + 124 * (S.sizeBound n + 1) *
    (S.arityBound n + S.sizeBound n + 2)
  let sE_bd (n : ℕ) : ℕ := S.sizeBound n * (sE_fn (N_max n) + 2)
  obtain ⟨eN, heN⟩ := PolynomiallyBounded.exists_clog_le_mul_log
    (by fun_prop : PolynomiallyBounded fun n => N_max n + 1)
  let dE_bd (n : ℕ) : ℕ := (cE * (eN + 1) ^ k + 1) * (Nat.log 2 n + 1) ^ k
  obtain ⟨eB, heB⟩ := PolynomiallyBounded.exists_clog_le_mul_log
    (by fun_prop : PolynomiallyBounded S.sizeBound)
  let c_d_tot : ℕ := cE * (eN + 1) ^ k + 1 + eB + 6
  let tot_sz (n : ℕ) : ℕ := sE_bd n + 8 * S.sizeBound n + 2
  obtain ⟨d_s, hds⟩ := exists_succ_pow_bound_of_polynomiallyBounded
    (by fun_prop : PolynomiallyBounded tot_sz)
  obtain ⟨hq2_pt, hcode2_pt⟩ := computableInPolyTime_maPair S
  have hsE_pt : ComputableInPolyTime (fun p : List Bool × List Bool => sE_bd p.1.length)
      (encProd encBits encBits) encUnary :=
    (show ComputableInPolyTime sE_bd encUnary encUnary by
      dsimp only [sE_bd, sE_fn, N_max]
      fun_prop).comp (by polytime)
  have hdE_pt : ComputableInPolyTime (fun p : List Bool × List Bool => dE_bd p.1.length)
      (encProd encBits encBits) encUnary :=
    (show ComputableInPolyTime dE_bd encUnary encUnary by polytime [dE_bd]).comp (by polytime)
  let L_E (n : ℕ) : ℕ := 2 * sE_bd n * (23 + 8 * (S.arityBound n + sE_bd n)) + 1 +
    S.sizeBound n * (2 * (S.arityBound n + sE_bd n) + 1)
  let Q (p : List Bool × List Bool) := S.maCircuit (delimit p.1 ++ p.2)
  refine S.false_of_rawCertPair (hCAPP d_s c_d_tot)
    (fun x y g => verifyCircuitBM (Q (x, y)) (sE_bd x.length) (dE_bd x.length) g)
    (fun x y g => outputCircuitBM (Q (x, y)) (sE_bd x.length) (dE_bd x.length) g)
    (Boolean.Op.const false) (fun m => Circuit.oneGate (.const false) Fin.elim0)
    (fun _ => Circuit.code_oneGate _ _)
    ((computableInPolyTime_verifyCircuitBM Q hq2_pt hcode2_pt hsE_pt hdE_pt).of_enc_eq
      fun ((_, _), _) => rfl)
    ((computableInPolyTime_outputCircuitBM Q hq2_pt hcode2_pt hsE_pt hdE_pt).of_enc_eq
      fun ((_, _), _) => rfl)
    (P_raw := fun m _ c => c.size ≤ (m + 1) ^ d_s ∧ c.depth ≤ c_d_tot * (Nat.log 2 m + 1) ^ k)
    (fun _ _ hsz hdep _ ⟨hs, hd⟩ => ⟨hsz ▸ hs, hdep.trans hd⟩)
    (by fun_prop : PolynomiallyBounded fun n => 2 * L_E n + 1) fun n m x y hn4 hx hy hm_lo _ => ?_
  have hmn : n + 1 ≤ m := one_add_le_of_bucket hm_lo
  have htot_le : tot_sz n ≤ (m + 1) ^ d_s := hds (by omega) hmn
  let B := Q (x, y)
  have hBs : B.size ≤ S.sizeBound n := S.hCircuitSize hx hy
  constructor
  · intro g
    have hdep_base : dE_bd n + eB * (Nat.log 2 n + 1) + 6 ≤ c_d_tot * (Nat.log 2 m + 1) ^ k :=
      polylog_add_le hk (by omega)
    have hcl := (Nat.clog_mono_right 2 hBs).trans (heB n)
    dsimp only [tot_sz] at htot_le
    rw [hx]
    exact ⟨⟨(size_verifyCircuitBM_le B (sE_bd n) (dE_bd n) g).trans (by omega),
        (depth_verifyCircuitBM_le B (sE_bd n) (dE_bd n) g).trans (by omega)⟩,
      ⟨(size_outputCircuitBM_le B (sE_bd n) (dE_bd n) g).trans (by omega),
        (depth_outputCircuitBM_le B (sE_bd n) (dE_bd n) g).trans (by omega)⟩,
      satCount_outputCircuitBM_le_add_verifyCircuitBM B (sE_bd n) (dE_bd n) g⟩
  · have hP_le : S.maArity (delimit x ++ y) ≤ S.arityBound n := hx ▸ S.maArity_delimit_le x y
    obtain ⟨E, hE_eval, hE_sz, hE_dep, hE_len⟩ :=
      exists_wireEvaluatorBM_of_evalCircuits hsE_mono hdE_mono (fun N =>
        let ⟨U, hUc, hUd, hUs⟩ := hU_NC N
        ⟨U, hUc, hUs.trans (hsE_le N), hUd⟩) B
    have hN_le : S.maArity (delimit x ++ y) + 124 * (B.size + 1) *
        (S.maArity (delimit x ++ y) + B.size + 2) ≤ N_max n := by
      dsimp only [N_max]
      gcongr
    have hSE_le : B.size * (sE_fn _ + 2) ≤ sE_bd n :=
      Nat.mul_le_mul hBs (Nat.add_le_add_right (hsE_mono hN_le) 2)
    have hE_dep' : E.depth ≤ dE_bd n :=
      (hE_dep.trans (Nat.add_le_add_right (hdE_mono hN_le) 1)).trans (polylog_clog_pow_le (heN n))
    have hE_len' : (Boolean.encCode E.code).length ≤ L_E n := hE_len.trans (by
      dsimp only [L_E]
      gcongr)
    let G := delimit (Boolean.encCode E.code)
    have hdec : decodeWireEvalBM _ B.size (sE_bd n) (dE_bd n) G = some E := by
      simpa only [G, List.append_nil] using
        decodeWireEvalBM_frame_append E (hE_sz.trans hSE_le) hE_dep' []
    rw [hx]
    exact ⟨G, by enc_len [G] at hE_len' ⊢,
      satCount_verifyCircuitBM_eq_zero_of_decode B hdec hE_eval,
      satCount_outputCircuitBM_eq_of_decode B hdec hE_eval⟩

/-! ### `TC⁰` Lemma 3.1 guarded decoding and sufficiency -/

private def decodeExtWireEvalLocal (q s : ℕ) (u : List Bool) :
    Option (Circuit Unbounded.extSignature q s) :=
  let code := Unbounded.decExtCode.decode (undelimit u)
  if Circuit.encCode Unbounded.encExtOp code = undelimit u then
    Circuit.ofCode (σ := Unbounded.extSignature) q s code
  else none

@[local simp, local grind =]
private theorem decodeExtWireEvalLocal_frame_append {q s : ℕ}
    (E : Circuit Unbounded.extSignature q s) (pad : List Bool) :
    decodeExtWireEvalLocal q s (delimit (Circuit.encCode Unbounded.encExtOp E.code) ++ pad) =
      some E := by
  simp only [decodeExtWireEvalLocal, undelimit_delimit_append, Unbounded.decExtCode.decode_enc,
    ↓reduceIte, Circuit.ofCode_code]

private def decodeExtWireEvalSzFan (q s sE fE : ℕ) (u : List Bool) :
    Option (Circuit Unbounded.extSignature q s) :=
  match decodeExtWireEvalLocal q s u with
  | some E =>
    if E.size ≤ sE ∧ E.code.1.all (fun g => decide (g.2.length ≤ fE)) then some E
    else none
  | none => none

private def constTrueExtLocal (q : ℕ) : Circuit Unbounded.extSignature q 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 0)) Fin.elim0

private def constFalseExtLocal (q : ℕ) : Circuit Unbounded.extSignature q 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 0)) Fin.elim0

@[local simp, local grind =]
private theorem satCount_constFalseExtLocal (q : ℕ) :
    (constFalseExtLocal q).satCount (Unbounded.extInterpretation majority) = 0 := by
  rw [Circuit.satCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ _
  simp [constFalseExtLocal, Circuit.eval_oneGate, Unbounded.extInterpretation_ac,
    Unbounded.interpretation_or]

private theorem fanInAtMost_iff_code_all_le {q s fE : ℕ}
    (E : Circuit Unbounded.extSignature q s) :
    E.FanInAtMost fE ↔ E.code.1.all (fun g => decide (g.2.length ≤ fE)) = true := by
  have hget (i : ℕ) (hi : i < E.code.1.length) :
      E.code.1[i]'hi = (E.program.lines ⟨i, by rwa [Circuit.length_code_fst] at hi⟩).code := by
    have hi' : i < E.size := by rwa [Circuit.length_code_fst] at hi
    change E.program.code[i]'((Program.length_code E.program).symm ▸ hi') = _
    simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn]
  unfold Circuit.FanInAtMost
  rw [Program.fanInAtMost_iff, List.all_eq_true]
  refine ⟨fun hfan g hg => ?_, fun hall k => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    rw [hget i hi, decide_eq_true_eq]
    simpa only [Line.code, List.length_ofFn] using hfan ⟨i, by rwa [Circuit.length_code_fst] at hi⟩
  · have hk : k.val < E.code.1.length := (Circuit.length_code_fst E).symm ▸ k.isLt
    have hmem : (E.program.lines k).code ∈ E.code.1 := hget k.val hk ▸ List.getElem_mem hk
    simpa only [Line.code, List.length_ofFn] using of_decide_eq_true (hall _ hmem)

private abbrev ExtCirc1 := Σ n, Circuit Unbounded.extSignature n 1

private def rawExtCertPair {q : ℕ} (Q : Circuit Boolean.signature q 1) (sE fE : ℕ)
    (u : List Bool) : Option (ExtCirc1 × ExtCirc1) :=
  (decodeExtWireEvalSzFan q Q.size sE fE u).map fun E =>
    (⟨q, verifyDeMorganExt Q E⟩, ⟨q, extractOutput0Ext Q E⟩)

/-- Paired guarded `(verify, output)` `TC⁰` circuits for a De Morgan circuit `Q` and wire-evaluator
certificate `u`, falling back to `(constTrue, constFalse)` on invalid or over-budget entries. -/
private def extCertPair {q : ℕ} (Q : Circuit Boolean.signature q 1) (sE d_tot fE : ℕ)
    (u : List Bool) :
    Circuit Unbounded.extSignature q 1 × Circuit Unbounded.extSignature q 1 :=
  match decodeExtWireEvalSzFan q Q.size sE fE u with
  | some E =>
    let V := verifyDeMorganExt Q E
    let O := extractOutput0Ext Q E
    if V.depth ≤ d_tot ∧ O.depth ≤ d_tot then (V, O)
    else (constTrueExtLocal q, constFalseExtLocal q)
  | none => (constTrueExtLocal q, constFalseExtLocal q)

private theorem extCertPair_props {q : ℕ} (Q : Circuit Boolean.signature q 1)
    {sE d_tot fE : ℕ} (hd : 1 ≤ d_tot) (u : List Bool) :
    let p := extCertPair Q sE d_tot fE u
    p.1.size ≤ sE + 8 * Q.size + 1 ∧ p.1.depth ≤ d_tot ∧
    p.1.FanInAtMost (max fE (max Q.size 3)) ∧
    p.2.size ≤ sE + 1 ∧ p.2.depth ≤ d_tot ∧ p.2.FanInAtMost fE ∧
    p.2.satCount (Unbounded.extInterpretation majority) ≤
      Q.satCount Boolean.interpretation + p.1.satCount (Unbounded.extInterpretation majority) := by
  have hfb := show
      (constTrueExtLocal q).size ≤ sE + 8 * Q.size + 1 ∧ (constTrueExtLocal q).depth ≤ d_tot ∧
      (constTrueExtLocal q).FanInAtMost (max fE (max Q.size 3)) ∧
      (constFalseExtLocal q).size ≤ sE + 1 ∧ (constFalseExtLocal q).depth ≤ d_tot ∧
      (constFalseExtLocal q).FanInAtMost fE ∧
      (constFalseExtLocal q).satCount (Unbounded.extInterpretation majority) ≤
        Q.satCount Boolean.interpretation +
          (constTrueExtLocal q).satCount (Unbounded.extInterpretation majority) from
    ⟨by simp [constTrueExtLocal], by simpa [constTrueExtLocal] using hd,
      Program.fanInAtMost_iff.2 fun k => (Fin.eq_zero k).symm ▸ Nat.zero_le _,
      by simp [constFalseExtLocal], by simpa [constFalseExtLocal] using hd,
      Program.fanInAtMost_iff.2 fun k => (Fin.eq_zero k).symm ▸ Nat.zero_le _, by grind⟩
  dsimp only [extCertPair]
  cases hdec : decodeExtWireEvalSzFan q Q.size sE fE u with
  | none => exact hfb
  | some E =>
    dsimp only
    have hE_ok : E.size ≤ sE ∧ E.code.1.all (fun g => decide (g.2.length ≤ fE)) = true := by
      unfold decodeExtWireEvalSzFan at hdec
      cases hraw : decodeExtWireEvalLocal q Q.size u with
      | none => simp [hraw] at hdec
      | some E' =>
        simp only [hraw] at hdec
        split_ifs at hdec with hcond
        exact Option.some.inj hdec ▸ hcond
    have hEfan : E.FanInAtMost fE := (fanInAtMost_iff_code_all_le E).2 hE_ok.2
    split_ifs with hdep
    · exact ⟨(size_verifyDeMorganExt_le Q E).trans (by omega), hdep.1,
        fanInAtMost_verifyDeMorganExt Q E hEfan,
        (size_extractOutput0Ext Q E).le.trans (by omega), hdep.2,
        fanInAtMost_extractOutput0Ext Q E hEfan,
        satCount_extractOutput0Ext_le_add_verifyDeMorganExt majority Q E⟩
    · exact hfb

private theorem isSome_ofCode_ext_eq (q s : ℕ) (c : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    (codeCheck Unbounded.extSignature q c.1 && decide (c.2.length = s) &&
      c.2.all (· < q + c.1.length)) =
      (Circuit.ofCode (σ := Unbounded.extSignature) q s c).isSome := by
  rw [Bool.eq_iff_iff, Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true,
    codeCheck_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
  simp only [decide_eq_true_eq, and_assoc]

private theorem computableInPolyTime_rawExtCertPair
    {α : Type} {enc : α ↪ List Bool} {q sE fE : α → ℕ}
    (Q : ∀ a, Circuit Boolean.signature (q a) 1)
    (hq : ComputableInPolyTime q enc encUnary)
    (hQ : ComputableInPolyTime (fun a => (Q a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hfE : ComputableInPolyTime fE enc encUnary) :
    ComputableInPolyTime (fun p : α × List Bool => rawExtCertPair (Q p.1) (sE p.1) (fE p.1) p.2)
      (encProd enc encBits)
      (encOption (encProd (Unbounded.encExtCircuit 1) (Unbounded.encExtCircuit 1))) := by
  open ComputableInPolyTime in
  let P := α × List Bool
  let encP := encProd enc encBits
  let encC := Circuit.encCode Unbounded.encExtOp
  let codeE (p : P) := Unbounded.decExtCode.decode (undelimit p.2)
  have hcE : ComputableInPolyTime codeE encP encC :=
    Unbounded.decExtCode.computableInPolyTime.comp (by polytime)
  have _ : ComputableInPolyTime (fun p : P => Circuit.encCode Unbounded.encExtOp (codeE p))
      encP encBits := hcE.of_enc_eq fun _ => rfl
  have _ := Circuits.computableInPolyTime_codeCheck Unbounded.computableInPolyTime_extArity
    (by polytime : ComputableInPolyTime (fun p : P => q p.1) encP encUnary) hcE.fst'
  have hQ' := hQ.comp (fst enc encBits)
  have _ : ComputableInPolyTime (fun p : P => (Q p.1).size) encP encUnary :=
    (show ComputableInPolyTime (fun p : P => (Q p.1).code.1.length) encP encUnary by
      polytime).of_enc_eq fun p => congrArg encUnary (Circuit.length_code_fst (Q p.1)).symm
  have _ : ComputableInPolyTime (fun p : P => (codeE p).2.all (· < q p.1 + (codeE p).1.length))
      encP encBool := allWithInput hcE.snd' (binary_lt' (by polytime) (by polytime))
  have _ := computableInPolyTime_verifyDeMorganExtCode.comp
    (show ComputableInPolyTime (fun p : P => (q p.1, (Q p.1).code.1, codeE p)) encP
      (encProd encUnary (encProd (encList Boolean.encGate) encC)) by polytime)
  have _ := computableInPolyTime_extractOutput0ExtCode.comp
    (show ComputableInPolyTime (fun p : P => (q p.1, (Q p.1).code.2, codeE p)) encP
      (encProd encUnary (encProd (encList encNat) encC)) by polytime)
  refine (show ComputableInPolyTime (fun p : P =>
      if decide (Circuit.encCode Unbounded.encExtOp (codeE p) = undelimit p.2) &&
          (codeCheck Unbounded.extSignature (q p.1) (codeE p).1 &&
            decide ((codeE p).2.length = (Q p.1).size) &&
            (codeE p).2.all (· < q p.1 + (codeE p).1.length)) &&
          (decide ((codeE p).1.length ≤ sE p.1) &&
            (codeE p).1.all fun g => decide (g.2.length ≤ fE p.1)) then
        some ((q p.1, verifyDeMorganExtCode (q p.1) (Q p.1).code.1 (codeE p)),
          (q p.1, extractOutput0ExtCode (q p.1) (Q p.1).code.2 (codeE p)))
      else none)
      encP (encOption (encProd (encProd encUnary encC) (encProd encUnary encC))) by
    polytime).of_enc_eq fun p => ?_
  dsimp only [rawExtCertPair, decodeExtWireEvalSzFan, decodeExtWireEvalLocal, codeE]
  by_cases hcan :
      Circuit.encCode Unbounded.encExtOp (Unbounded.decExtCode.decode (undelimit p.2)) =
      undelimit p.2
  · simp only [hcan, decide_true, Bool.true_and, ↓reduceIte, isSome_ofCode_ext_eq]
    rcases hE : Circuit.ofCode (σ := Unbounded.extSignature) (q p.1) (Q p.1).size
        (Unbounded.decExtCode.decode (undelimit p.2)) with _ | E
    · simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.map_none]
      rfl
    · have hcEq := Circuit.code_of_ofCode_eq_some hE
      simp only [Option.isSome_some, Bool.true_and, ← hcEq, Circuit.length_code_fst E,
        Bool.and_eq_true, decide_eq_true_eq]
      split_ifs
      · simp only [Unbounded.encExtCircuit, Option.map_some, encOption_some, encProd_apply, encC]
        rw [Circuit.encCircuit_apply, Circuit.encCircuit_apply, code_verifyDeMorganExt,
          code_extractOutput0Ext]
        rfl
      · simp only [Option.map_none]
        rfl
  · simp only [hcan, ↓reduceIte, Option.map_none]
    rfl

private theorem computableInPolyTime_extCertPair
    {α : Type} {enc : α ↪ List Bool} {q sE fE : α → ℕ}
    (Q : ∀ a, Circuit Boolean.signature (q a) 1) (d_tot : ℕ)
    (hq : ComputableInPolyTime q enc encUnary)
    (hQ : ComputableInPolyTime (fun a => (Q a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hfE : ComputableInPolyTime fE enc encUnary) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        let r := extCertPair (Q p.1) (sE p.1) d_tot (fE p.1) p.2
        ((⟨q p.1, r.1⟩ : ExtCirc1), (⟨q p.1, r.2⟩ : ExtCirc1)))
      (encProd enc encBits)
      (encProd (Unbounded.encExtCircuit 1) (Unbounded.encExtCircuit 1)) := by
  open ComputableInPolyTime in
  let encP := encProd enc encBits
  let encCirc := Unbounded.encExtCircuit 1
  have hrawVO := computableInPolyTime_rawExtCertPair Q hq hQ hsE hfE
  have hdep := Circuit.computableInPolyTime_circuitDepth (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1
  have hfb_pt : ComputableInPolyTime
      (fun p : α × List Bool =>
        ((⟨q p.1, constTrueExtLocal (q p.1)⟩ : ExtCirc1),
          (⟨q p.1, constFalseExtLocal (q p.1)⟩ : ExtCirc1))) encP (encProd encCirc encCirc) :=
    (show ComputableInPolyTime (fun p : α × List Bool =>
        ((q p.1, ([(Unbounded.ExtOp.ac (.and 0), ([] : List ℕ))], [q p.1])),
          (q p.1, ([(Unbounded.ExtOp.ac (.or 0), ([] : List ℕ))], [q p.1]))))
      encP (encProd (encProd encUnary (Circuit.encCode Unbounded.encExtOp))
        (encProd encUnary (Circuit.encCode Unbounded.encExtOp))) by polytime).of_enc_eq fun p => by
        simp only [encCirc, Unbounded.encExtCircuit, constTrueExtLocal, constFalseExtLocal]
        rfl
  let gGuard (p : α × List Bool) : ExtCirc1 × ExtCirc1 → ExtCirc1 × ExtCirc1
    | (v, o) =>
      if decide (v.2.depth ≤ d_tot) && decide (o.2.depth ≤ d_tot) then (v, o)
      else (⟨q p.1, constTrueExtLocal (q p.1)⟩, ⟨q p.1, constFalseExtLocal (q p.1)⟩)
  have hguard_pt : ComputableInPolyTime (fun s : (α × List Bool) × (ExtCirc1 × ExtCirc1) =>
      gGuard s.1 s.2) (encProd encP (encProd encCirc encCirc)) (encProd encCirc encCirc) :=
    ((bool_and' (unary_le' (hdep.comp ((fst encCirc encCirc).comp (snd encP _))) (.const d_tot))
      (unary_le' (hdep.comp ((snd encCirc encCirc).comp (snd encP _))) (.const d_tot))).ite
      (snd encP _) (hfb_pt.comp (fst encP _))).of_enc_eq fun (_, (_, _)) => rfl
  refine (hrawVO.optionElimWithInput (body := gGuard) hfb_pt hguard_pt).of_enc_eq fun p =>
    congrArg (encProd encCirc encCirc) ?_
  dsimp only [rawExtCertPair, extCertPair, gGuard]
  cases decodeExtWireEvalSzFan (q p.1) (Q p.1).size (sE p.1) (fE p.1) p.2 with
  | none => rfl
  | some E =>
    simp only [Option.map_some, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> rfl

/-- **Sufficiency for `TC⁰`**: infinitely-often subexponential nondeterministic `CAPP` for
Muroga-normalized `TC⁰` circuits implies `NEXP ⊄ TC⁰`. -/
theorem exists_mem_NEXP_notMem_TC0_of_ioSubexpNondetCAPP
    (hCAPP : HasIOSubexpNondetCAPPForTC0) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0 := by
  classical
  by_contra hAll
  push Not at hAll
  obtain ⟨S⟩ := exists_ma_bucket_setup_of_NEXP_subset_PPoly fun L hL =>
    mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly 1 (TC0_subset_NC_one (hAll L hL)))
  obtain ⟨d₀, cE, kE, hWE⟩ := exists_wireEvaluatorExt_of_circuitEval_mem_TC0
    (hAll circuitEvalLanguage circuitEvalLanguage_mem_NEXP)
  let sE_bd (n : ℕ) : ℕ := cE * (S.arityBound n + S.sizeBound n + 1) ^ kE
  let d_tot : ℕ := d₀ + 5
  let tot_bd (n : ℕ) : ℕ := sE_bd n + 8 * S.sizeBound n + 4
  obtain ⟨d_s, hds⟩ := exists_succ_pow_bound_of_polynomiallyBounded
    (by fun_prop : PolynomiallyBounded tot_bd)
  obtain ⟨hq2_pt, hcode2_pt⟩ := computableInPolyTime_maPair S
  have hsE_p : ComputableInPolyTime
      (fun p : List Bool × List Bool => sE_bd p.1.length) (encProd encBits encBits) encUnary :=
    (show ComputableInPolyTime sE_bd encUnary encUnary by
      dsimp only [sE_bd]
      fun_prop).comp (by polytime)
  let Q (p : List Bool × List Bool) := S.maCircuit (delimit p.1 ++ p.2)
  have hpair_pt := computableInPolyTime_extCertPair (enc := encProd encBits encBits) (Q := Q)
    d_tot hq2_pt hcode2_pt hsE_p hsE_p
  refine S.false_of_rawCertPair (hCAPP d_s d_tot)
    (fun x y g => (extCertPair (Q (x, y)) (sE_bd x.length) d_tot (sE_bd x.length) g).1)
    (fun x y g => (extCertPair (Q (x, y)) (sE_bd x.length) d_tot (sE_bd x.length) g).2)
    (Unbounded.ExtOp.ac (.or 0)) constFalseExtLocal
    (fun _ => by simp [constFalseExtLocal, Circuit.code_oneGate])
    (hpair_pt.fst'.of_enc_eq fun ((_, _), _) => rfl)
    (hpair_pt.snd'.of_enc_eq fun ((_, _), _) => rfl)
    (P_raw := fun m _ c => c.size ≤ (m + 1) ^ d_s ∧ c.depth ≤ d_tot ∧
      c.FanInAtMost ((m + 1) ^ d_s))
    (fun _ _ hsz hdep hfan ⟨hs, hd, hf⟩ => ⟨hsz ▸ hs, hdep.trans hd, hfan _ hf⟩)
    (by fun_prop : PolynomiallyBounded fun n => 2 * sE_bd n + 1)
    fun n m x y hn4 hx hy hm_lo _ => ?_
  have htot_le : tot_bd n ≤ (m + 1) ^ d_s := hds (by omega) (one_add_le_of_bucket hm_lo)
  let B := Q (x, y)
  have hBs : B.size ≤ S.sizeBound n := S.hCircuitSize hx hy
  constructor
  · intro g
    rw [hx]
    obtain ⟨hVs, hVd, hVf, hOs, hOd, hOf, hsand⟩ := extCertPair_props B (by omega : 1 ≤ d_tot) g
    dsimp only [tot_bd] at htot_le
    have hmax_le : max (sE_bd n) (max B.size 3) ≤ (m + 1) ^ d_s :=
      (by omega : max (sE_bd n) (max B.size 3) ≤ sE_bd n + 8 * S.sizeBound n + 4).trans htot_le
    exact ⟨⟨(hVs.trans (by omega)).trans htot_le, hVd, hVf.mono hmax_le⟩,
      ⟨(hOs.trans (by omega)).trans htot_le, hOd, hOf.mono ((le_max_left _ _).trans hmax_le)⟩,
      hsand⟩
  · have hP_le : S.maArity (delimit x ++ y) ≤ S.arityBound n := hx ▸ S.maArity_delimit_le x y
    obtain ⟨E, hE_eval, hE_dep, hE_sz, hE_tw, hE_len⟩ := hWE B
    have hbd_le : cE * (S.maArity (delimit x ++ y) + B.size + 1) ^ kE ≤ sE_bd n := by
      dsimp only [sE_bd]
      gcongr
    have hE_len' : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ sE_bd n :=
      hE_len.trans hbd_le
    let G := delimit (Circuit.encCode Unbounded.encExtOp E.code)
    have hdec : decodeExtWireEvalSzFan _ B.size (sE_bd n) (sE_bd n) G = some E := by
      unfold decodeExtWireEvalSzFan
      rw [show decodeExtWireEvalLocal _ B.size G = some E by
        simpa only [G, List.append_nil] using decodeExtWireEvalLocal_frame_append E []]
      exact ite_eq_left ⟨hE_sz.trans hbd_le,
        (fanInAtMost_iff_code_all_le E).1 (E.fanInAtMost_totalFanIn.mono (hE_tw.trans hbd_le))⟩
    have hpair_eq : extCertPair (Q (x, y)) (sE_bd n) d_tot (sE_bd n) G =
        (verifyDeMorganExt (Q (x, y)) E, extractOutput0Ext (Q (x, y)) E) := by
      have hguard : (verifyDeMorganExt (Q (x, y)) E).depth ≤ d_tot ∧
          (extractOutput0Ext (Q (x, y)) E).depth ≤ d_tot :=
        ⟨(depth_verifyDeMorganExt_le (Q (x, y)) E).trans (by omega),
          (depth_extractOutput0Ext_le (Q (x, y)) E).trans (by omega)⟩
      dsimp only [B] at hdec ⊢
      simp only [extCertPair, hdec, ite_eq_left hguard]
    rw [hx]
    refine ⟨G, by enc_len [G] at hE_len' ⊢, ?_, ?_⟩
    · simp only [hpair_eq, Circuit.satCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro idx _
      rw [(eval_verifyDeMorganExt_eq_false_iff majority B E idx).2 (congrFun hE_eval idx)]
      decide
    · simp only [hpair_eq]
      exact congrArg Finset.card (Finset.filter_congr fun idx _ => by
        rw [eval_extractOutput0Ext majority B E idx, congrFun hE_eval idx]
        rfl)

end Cslib.Complexity
