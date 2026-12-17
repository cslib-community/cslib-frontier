/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games.PolyRounds
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Interactive.GKR.ConfigEval
import CslibFrontier.Computability.Interactive.GKR.MatrixPowerPublicCoin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases

/-!
# Native public-coin (`AMPolyRounds`) certificate for GKR on `DSPACE(s)`

Instantiates the native public-coin repeated-squaring GKR protocol
(`Cslib.Interactive.GKR.MatrixPower.exists_publicCoin_of_family`) on the bit-local configuration
transition matrix of a deterministic multi-tape Turing machine
(`Cslib.Interactive.GKR.ConfigMachine`, `Cslib.Interactive.GKR.ConfigEval`), yielding an explicit
two-player public-coin extensive-form game (`Cslib.Complexity.GameShape`,
`Cslib.Complexity.IsAMPolyGameVerifier`, `Cslib.Complexity.AMPolyRounds`) without invoking
Goldwasser–Sipser compilation.

For any `A ∈ DSPACE enc s` whose space bound `s` is unary-computable in `poly(n, s n)` time:
* the dynamic game shape `g n` has `2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1` strictly
  alternating moves starting with the verifier (`GamePlayer.alternating .verifier`);
* `g` is computable in `poly(n, s n)` native time and space and the deterministic verifier `V` in
  `poly(|enc (a, tr)|, s |enc a|)` native time and space, both upgrading to `ComputableInPolyTime`
  (and `AMPolyRounds` membership) when `s` is unary polynomial-time;
* the deterministic honest prover `P` runs in `2 ^ O(s |enc a|) * poly(|enc (a, j, pref)|)` native
  time and space per move (binary move index `j`) with replies bounded by
  `moveLength (g |enc a|) j`;
* completeness is exact (`1`, attained by `P a` via `evalNatWithProver`) on `a ∈ A`, and soundness
  is at most `1 / 4` (hence `≤ 1 / 3` for `IsAMPolyGameVerifier`) on `a ∉ A` against all unbounded
  provers.

This is an intermediate step towards the full bounded-space GKR endpoint (tracked under #892):
verifier time is `poly(|enc a|, s |enc a|, |tr|)` rather than `n · poly(s)`, no verifier work-space
certificate is provided here, and `s` is assumed unary-computable rather than space-constructible.

## Main results

* `Cslib.Interactive.GKR.exists_publicCoin_of_mem_DSPACE`: public-coin GKR certificate for
  `A ∈ DSPACE enc s` with `s` unary-computable in `poly(n, s n)` time.
* `Cslib.Interactive.GKR.exists_publicCoin_of_mem_DSPACE_polyTime`: `ComputableInPolyTime` shape
  and verifier specialization when `s` is unary polynomial-time.
* `Cslib.Interactive.GKR.mem_AMPolyRounds_of_mem_DSPACE_polyTime`: `AMPolyRounds` membership
  corollary with `2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1` alternating moves.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
-/

public section

open MvPolynomial Cslib.BitString Cslib.Complexity Cslib.Complexity.GameShape
open Turing Turing.MultiTapeTM Turing.MultiTapeNTM.ConfigurationGraph
open scoped Fin.NatCast

namespace Cslib.Interactive.GKR

open ConfigEncoding ConfigMachine ConfigEval MatrixPower

/-! ### Bit-local configuration-matrix adapter -/

section ConfigAdapter

private abbrev CfgIdx := List Bool × ℕ

private abbrev encCfgIdx : CfgIdx ↪ List Bool := encProd encBits encUnary

private noncomputable def cfgFamily {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) : Family CfgIdx where
  dim ι := configBits k State ι.1.length ι.2
  steps ι := configBits k State ι.1.length ι.2
  matrix ι := stepMatrix ℕ (bitStepFin (k := k) (b := windowBits ι.2)
    (bq := stateBits State) (bin := inputPosBits ι.1.length) (localNext tm ι.1))
  evalBase ι p pt :=
    let m := configBits k State ι.1.length ι.2
    evalConfigMLEMod tm ⟨ι.1, ι.2, p, pt.take m, pt.drop m⟩
  evalBase_spec ι p hp pt := by
    have : NeZero p := ⟨hp.ne_zero⟩
    set m := configBits k State ι.1.length ι.2
    have hsplit : vecOfList p (m + m) pt =
        Fin.append (vecOfList p m (pt.take m)) (vecOfList p m (pt.drop m)) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        simp [vecOfList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt]
      · rw [Fin.append_right]
        simp [vecOfList, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]
    have hmap : (stepMatrix ℕ (bitStepFin (k := k) (b := windowBits ι.2) (bq := stateBits State)
        (bin := inputPosBits ι.1.length) (localNext tm ι.1))).map (Nat.cast : ℕ → ZMod p) =
        stepMatrix (ZMod p) (bitStepFin (localNext tm ι.1)) := by
      ext u v
      simp only [Matrix.map_apply, stepMatrix_apply]
      split_ifs <;> simp
    dsimp only
    rw [hsplit]
    exact (congrArg (fun M => MvPolynomial.eval _ (multilinearExtension (table M))) hmap).symm ▸
      natCast_evalConfigMLEMod tm ⟨ι.1, ι.2, p, pt.take m, pt.drop m⟩

private theorem cfgFamily_rowSum {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (ι : CfgIdx) (u : Fin ((cfgFamily tm).dim ι) → Bool) :
    ∑ v, (cfgFamily tm).matrix ι u v ≤ 1 := by
  change ∑ v : BitString _, (if bitStepFin (localNext tm ι.1) u = v then (1 : ℕ) else 0) ≤ 1
  simp

private theorem configBits_pt (k : ℕ) (State : Type) [Fintype State] :
    ComputableInPolyTime (fun p : ℕ × ℕ => configBits k State p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  open ComputableInPolyTime in
  have hb : ComputableInPolyTime (fun p : ℕ × ℕ => windowBits p.2)
      (encProd encUnary encUnary) encUnary := by polytime [windowBits]
  have hbin : ComputableInPolyTime (fun p : ℕ × ℕ => inputPosBits p.1)
      (encProd encUnary encUnary) encUnary := by polytime [inputPosBits]
  have hW : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ windowBits p.2)
      (encProd encUnary encUnary) encUnary :=
    (binary_min_unary' (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => 16 * p.2 + 10)
      (encProd encUnary encUnary) encUnary) (by polytime)).of_enc_eq fun p =>
      congrArg encUnary (Nat.min_eq_right (two_pow_windowBits_le p.2)).symm
  polytime [configBits, slotCount]

private theorem cfgFamily_isPolyTime {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) : (cfgFamily tm).IsPolyTime encCfgIdx := by
  open ComputableInPolyTime in
  have hdim : ComputableInPolyTime (fun ι : CfgIdx => configBits k State ι.1.length ι.2)
      encCfgIdx encUnary :=
    ((configBits_pt k State).comp ((length_bits.comp (fst encBits encUnary)).prod
      (snd encBits encUnary))).of_enc_eq fun _ => rfl
  refine ⟨hdim, hdim, (computableInPolyTime_evalConfigMLEMod tm).comp ?_⟩
  have hdm : ComputableInPolyTime
      (fun q : CfgIdx × ℕ × List ℕ => configBits k State q.1.1.length q.1.2)
      (encProd encCfgIdx (encProd encNat encNatList)) encUnary :=
    hdim.comp (fst encCfgIdx (encProd encNat encNatList))
  polytime

private noncomputable def startPfx {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) : List Bool :=
  [false, false] ++ (List.range (stateBits State)).map (stateCode (some tm.q₀)).testBit ++
    [false, false, true]

private def padPfx (len : ℕ) (pfx : List Bool) : List Bool :=
  pfx ++ List.replicate (len - pfx.length) false

private noncomputable def cfgInstance {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (ι : CfgIdx) : Instance CfgIdx :=
  let m := configBits k State ι.1.length ι.2
  ⟨ι, padPfx m (startPfx tm), padPfx m [false, true]⟩

private theorem cfgInstance_pt {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (cfgInstance tm) encCfgIdx (encInstance CfgIdx encCfgIdx) := by
  open ComputableInPolyTime in
  have hdim : ComputableInPolyTime (fun ι : CfgIdx => configBits k State ι.1.length ι.2)
      encCfgIdx encUnary :=
    ((configBits_pt k State).comp ((length_bits.comp (fst encBits encUnary)).prod
      (snd encBits encUnary))).of_enc_eq fun _ => rfl
  have hpad (pfx : List Bool) :
      ComputableInPolyTime (fun ι : CfgIdx => padPfx (configBits k State ι.1.length ι.2) pfx)
        encCfgIdx encBits := by
    have _hp : ComputableInPolyTime (fun _ : CfgIdx => pfx) encCfgIdx encBits := const pfx
    polytime [padPfx]
  exact encInstance_mk_polyTime CfgIdx encCfgIdx id' (hpad (startPfx tm)) (hpad [false, true])

private theorem padPfx_eq_ofFn {k : ℕ} {State : Type} [Fintype State] (n S : ℕ) (pfx : List Bool)
    (F : Fields k (windowBits S) (stateBits State) (inputPosBits n))
    (hle : pfx.length ≤ configBits k State n S)
    (hslot : ∀ s : Slot k (windowBits S) (stateBits State) (inputPosBits n),
      pfx.getD (slotEquiv k (windowBits S) (stateBits State) (inputPosBits n) s).val false =
        encode F s) :
    padPfx (configBits k State n S) pfx = List.ofFn (encodeFin F) := by
  have hl : (padPfx (configBits k State n S) pfx).length = configBits k State n S := by
    simp only [padPfx, List.length_append, List.length_replicate]
    omega
  refine List.ext_getElem (by simpa [configBits] using hl) fun i hi _ => ?_
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ false hi, padPfx, List.getD_append_replicate]
  simpa only [encodeFin, Function.comp_apply, Equiv.apply_symm_apply] using
    hslot ((slotEquiv k (windowBits S) (stateBits State) (inputPosBits n)).symm ⟨i, by
      have hi' : i < configBits k State n S := hl ▸ hi
      exact hi'⟩)

private theorem one_le_inputPosBits (n : ℕ) : 1 ≤ inputPosBits n := by
  have h := le_two_pow_inputPosBits n
  by_contra hlt
  have h0 : inputPosBits n = 0 := by omega
  rw [h0] at h
  omega

private theorem startPfx_slot {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (n S : ℕ)
    (s : Slot k (windowBits S) (stateBits State) (inputPosBits n)) :
    (startPfx tm).getD (slotEquiv k (windowBits S) (stateBits State) (inputPosBits n) s).val
      false = encode (startFields tm : Fields k (windowBits S) (stateBits State) (inputPosBits n))
      s := by
  have hbin1 := one_le_inputPosBits n
  have hp0 : ([false, false] ++ (List.range (stateBits State)).map
      (stateCode (some tm.q₀)).testBit).length = 2 + stateBits State := by
    simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_nil]
  have hpfx : (startPfx tm).length = 5 + stateBits State := by
    simp [startPfx]
    omega
  cases s with
  | mode e =>
    fin_cases e <;> simp only [startPfx, encode, startFields, slotEquiv_mode_val, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ,
      List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] <;> decide
  | state e =>
    have hst : ((stateCode (some tm.q₀) : ℕ) : Fin (2 ^ stateBits State)).val =
        stateCode (some tm.q₀) :=
      Nat.mod_eq_of_lt ((stateCode_lt _).trans_le (card_le_two_pow_stateBits State))
    have hlt_st : 2 + e.val < ([false, false] ++ (List.range (stateBits State)).map
        (stateCode (some tm.q₀)).testBit).length := by
      rw [hp0]
      omega
    rw [startPfx, List.getD_eq_getElem?_getD, slotEquiv_state_val,
      List.getElem?_append_left hlt_st, List.getElem?_append_right (by simp)]
    simp [encode, startFields, equivFin_symm_apply, hst, e.isLt]
  | out e =>
    have hle_out : ([false, false] ++ (List.range (stateBits State)).map
        (stateCode (some tm.q₀)).testBit).length ≤ 2 + stateBits State + e.val := by
      rw [hp0]
      omega
    rw [startPfx, List.getD_eq_getElem?_getD, slotEquiv_out_val,
      List.getElem?_append_right hle_out, hp0,
      show 2 + stateBits State + e.val - (2 + stateBits State) = e.val by omega]
    fin_cases e <;> simp only [encode, startFields, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] <;> decide
  | pos e =>
    have hmod : 1 % 2 ^ inputPosBits n = 1 := by
      have := le_two_pow_inputPosBits n
      exact Nat.mod_eq_of_lt (by omega)
    rcases hv : e.val with _ | r
    · have hle_pos : ([false, false] ++ (List.range (stateBits State)).map
          (stateCode (some tm.q₀)).testBit).length ≤ 2 + stateBits State + 2 := by
        rw [hp0]
        omega
      rw [startPfx, List.getD_eq_getElem?_getD, slotEquiv_pos_val, hv, add_zero,
        List.getElem?_append_right hle_pos, hp0,
        show 2 + stateBits State + 2 - (2 + stateBits State) = 2 by omega]
      simp [encode, startFields, equivFin_symm_apply, hv, hmod]
    · rw [List.getD_eq_default _ _ (by
        simp [hpfx, slotEquiv_pos_val, hv]
        omega)]
      simp [encode, startFields, equivFin_symm_apply, hv, hmod, Nat.testBit_succ]
  | cnt e =>
    rw [List.getD_eq_default _ _ (by
      simp [hpfx, slotEquiv_cnt_val]
      omega)]
    simp [encode, startFields, equivFin_symm_apply]
  | ptr t e =>
    rw [List.getD_eq_default _ _ (by
      simp [hpfx, slotEquiv_ptr_val]
      omega)]
    simp [encode, startFields, equivFin_symm_apply]
  | cell t c e =>
    rw [List.getD_eq_default _ _ (by
      simp [hpfx, slotEquiv_cell_val]
      omega)]
    simp only [encode, startFields]
    fin_cases e <;> decide

private theorem acceptPfx_slot (k : ℕ) (State : Type) [Fintype State] (n S : ℕ)
    (s : Slot k (windowBits S) (stateBits State) (inputPosBits n)) :
    ([false, true] : List Bool).getD
      (slotEquiv k (windowBits S) (stateBits State) (inputPosBits n) s).val false =
      encode (acceptFields : Fields k (windowBits S) (stateBits State) (inputPosBits n)) s := by
  cases s with
  | mode e =>
    fin_cases e <;> simp only [encode, acceptFields, acceptCtrl, slotEquiv_mode_val, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] <;> decide
  | state e =>
    rw [List.getD_eq_default _ _ (by simp [slotEquiv_state_val])]
    simp [encode, acceptFields, acceptCtrl, equivFin_symm_apply]
  | out e =>
    rw [List.getD_eq_default _ _ (by
      simp [slotEquiv_out_val]
      omega)]
    simp only [encode, acceptFields, acceptCtrl]
    fin_cases e <;> decide
  | pos e =>
    rw [List.getD_eq_default _ _ (by
      simp [slotEquiv_pos_val]
      omega)]
    simp [encode, acceptFields, acceptCtrl, equivFin_symm_apply]
  | cnt e =>
    rw [List.getD_eq_default _ _ (by
      simp [slotEquiv_cnt_val]
      omega)]
    simp [encode, acceptFields, acceptCtrl, equivFin_symm_apply]
  | ptr t e =>
    rw [List.getD_eq_default _ _ (by
      simp [slotEquiv_ptr_val]
      omega)]
    simp [encode, acceptFields, acceptCtrl, equivFin_symm_apply]
  | cell t c e =>
    rw [List.getD_eq_default _ _ (by
      simp [slotEquiv_cell_val]
      omega)]
    simp only [encode, acceptFields, acceptCtrl]
    fin_cases e <;> decide

private theorem cfgInstance_holds_iff {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {w : List Bool} {S : ℕ}
    (hs : tm.toMultiTapeNTM.RunsInSpace w S) :
    (cfgInstance tm (w, S)).Holds (cfgFamily tm) ↔ tm.toMultiTapeNTM.Accepts w := by
  have hbin1 := one_le_inputPosBits w.length
  have hrow := padPfx_eq_ofFn w.length S (startPfx tm) (startFields tm) (by
    unfold configBits slotCount
    simp [startPfx]
    omega) (startPfx_slot tm w.length S)
  have hcol := padPfx_eq_ofFn w.length S [false, true] acceptFields (by
    unfold configBits slotCount
    simp
    omega) (acceptPfx_slot k State w.length S)
  have hrl : (padPfx (configBits k State w.length S) (startPfx tm)).length =
      configBits k State w.length S := by
    rw [hrow, List.length_ofFn]
    rfl
  have hcl : (padPfx (configBits k State w.length S) [false, true]).length =
      configBits k State w.length S := by
    rw [hcol, List.length_ofFn]
    rfl
  simp only [Instance.Holds, cfgInstance, cfgFamily, hrl, hcl, true_and]
  rw [hrow, hcol]
  have hr' : ofList (configBits k State w.length S) (List.ofFn (encodeFin (startFields tm :
      Fields k (windowBits S) (stateBits State) (inputPosBits w.length)))) =
      encodeFin (startFields tm) := ofList_ofFn _
  have hc' : ofList (configBits k State w.length S) (List.ofFn (encodeFin (acceptFields :
      Fields k (windowBits S) (stateBits State) (inputPosBits w.length)))) =
      encodeFin acceptFields := ofList_ofFn _
  rw [hr', hc']
  exact stepMatrix_pow_apply_eq_one_iff_accepts_fin_of_runsInSpace (R := ℕ) hs

end ConfigAdapter

/-! ### Runtime composition and `DSPACE(s)` public-coin theorems -/

section DSPACEPublicCoin

private theorem roundBudget_ge (k : ℕ) (State : Type) [Fintype State] (c n sn : ℕ) :
    let K0 := (48 * k + 16) * c + stateBits State + (30 * k + 15) + 2
    let m := configBits k State n (c * (sn + 1))
    m * (m + 1) ≤ K0 ^ 2 * (sn + Nat.log2 (n + 2) + 1) ^ 2 := by
  intro K0 m
  have hcb := configBits_le k State n (c * (sn + 1))
  have hm_le : m + 1 ≤ K0 * (sn + Nat.log2 (n + 2) + 1) := by
    set A := (48 * k + 16) * c
    set B := stateBits State + (30 * k + 15)
    have hcb' : m ≤ A * (sn + 1) + Nat.log2 (n + 2) + B := by
      rw [← Nat.mul_assoc] at hcb
      dsimp only [m, A, B]
      omega
    have hK0 : K0 = A + B + 2 := by
      dsimp only [K0, A, B]
      omega
    rw [hK0]
    nlinarith
  calc m * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right _ (Nat.le_succ m)
    _ = (m + 1) ^ 2 := (sq _).symm
    _ ≤ (K0 * (sn + Nat.log2 (n + 2) + 1)) ^ 2 := Nat.pow_le_pow_left hm_le 2
    _ = K0 ^ 2 * (sn + Nat.log2 (n + 2) + 1) ^ 2 := Nat.mul_pow ..

private theorem two_pow_cfgBits_le (k : ℕ) (State : Type) [Fintype State] (n S : ℕ) :
    2 ^ configBits k State n S ≤
      2 ^ (stateBits State + (30 * k + 15) + 1) * 2 ^ ((48 * k + 16) * S) * (n + 1) := by
  have hcb := configBits_le k State n S
  have hlog : 2 ^ Nat.log2 (n + 2) ≤ n + 2 := Nat.log2_self_le (by omega)
  calc 2 ^ configBits k State n S
      ≤ 2 ^ ((48 * k + 16) * S + Nat.log2 (n + 2) + stateBits State + (30 * k + 15)) :=
        Nat.pow_le_pow_right (by decide) hcb
    _ = 2 ^ (stateBits State + (30 * k + 15)) * 2 ^ ((48 * k + 16) * S) *
          2 ^ Nat.log2 (n + 2) := by
        simp only [pow_add]
        ring
    _ ≤ 2 ^ (stateBits State + (30 * k + 15)) * 2 ^ ((48 * k + 16) * S) * (2 * (n + 1)) :=
        Nat.mul_le_mul_left _ (hlog.trans (by omega))
    _ = 2 ^ (stateBits State + (30 * k + 15) + 1) * 2 ^ ((48 * k + 16) * S) * (n + 1) := by
        rw [pow_succ]
        ring

private theorem unary_withOutput_of_bigO {s : ℕ → ℕ} {d : ℕ}
    (hs : ComputableInO s encUnary encUnary
      (fun n => (n + s n + 1) ^ d) (fun n => (n + s n + 1) ^ d)) :
    ComputableInOWithOutput s encUnary encUnary
      (fun n => (n + s n + 1) ^ max d 1) (fun n => (n + s n + 1) ^ max d 1) := by
  obtain ⟨cs, hcs⟩ := hs
  have hmono : ComputableInO s encUnary encUnary
      (fun n => (n + s n + 1) ^ max d 1) (fun n => (n + s n + 1) ^ max d 1) :=
    ⟨cs, hcs.mono
      (fun n => Nat.mul_le_mul_left cs (Nat.add_le_add_right
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)) 1))
      (fun n => Nat.mul_le_mul_left cs (Nat.add_le_add_right
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)) 1))⟩
  refine hmono.with_output_bound ⟨1, fun n => ?_⟩
  have h1 : n + s n + 1 ≤ (n + s n + 1) ^ max d 1 := Nat.le_self_pow (by omega) _
  enc_len [h1]

private theorem space_comp_len {α : Type} {enc : α ↪ List Bool} {s : ℕ → ℕ} {d : ℕ} (c : ℕ)
    (hsO : ComputableInOWithOutput s encUnary encUnary
      (fun n => (n + s n + 1) ^ d) (fun n => (n + s n + 1) ^ d)) :
    ∃ D : ℕ, ComputableInOWithOutput (fun a : α => c * (s (enc a).length + 1)) enc encUnary
      (fun a => ((enc a).length + s (enc a).length + 1) ^ D)
      (fun a => ((enc a).length + s (enc a).length + 1) ^ D) := by
  have hlen_pt : ComputableInPolyTime (fun a : α => (enc a).length) enc encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_eq (encIn := enc)
      (encOut := encBits) fun _ => rfl)
  obtain ⟨dl, hlenO⟩ := hlen_pt.exists_computableInO_pow
  obtain ⟨da, haffO⟩ := (by polytime : ComputableInPolyTime (fun x : ℕ => c * (x + 1))
    encUnary encUnary).exists_computableInO_pow
  set D := max (max d 1) (max dl da)
  have hstep (a : α) :
      ((enc a).length + 1) ^ dl +
          (((enc a).length + s (enc a).length + 1) ^ d +
            ((encUnary (s (enc a).length)).length + 1) ^ da) ≤
        3 * (((enc a).length + s (enc a).length + 1) ^ D + 1) := by
    have h1 : ((enc a).length + 1) ^ dl ≤ ((enc a).length + s (enc a).length + 1) ^ D :=
      (Nat.pow_le_pow_left (by omega) dl).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have h2 : ((enc a).length + s (enc a).length + 1) ^ d ≤
        ((enc a).length + s (enc a).length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h3 : ((encUnary (s (enc a).length)).length + 1) ^ da ≤
        ((enc a).length + s (enc a).length + 1) ^ D := by
      simp only [encUnary_apply, List.length_replicate]
      exact (Nat.pow_le_pow_left (by omega) da).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    omega
  exact ⟨D, ((haffO.comp hsO).comp hlenO).mono 3 (fun a => hstep a) (fun a => hstep a)⟩

private theorem cfgShape_bigO (k : ℕ) (State : Type) [Fintype State] (c C : ℕ)
    {s : ℕ → ℕ} {d : ℕ}
    (hsO : ComputableInOWithOutput s encUnary encUnary
      (fun n => (n + s n + 1) ^ d) (fun n => (n + s n + 1) ^ d)) :
    ∃ Dg : ℕ, ComputableInOWithOutput
      (fun n => let m := configBits k State n (c * (s n + 1))
        publicCoinShape m m (C * (s n + Nat.log2 (n + 2) + 1) ^ 2))
      encUnary encGameShape (fun n => (n + s n + 1) ^ Dg) (fun n => (n + s n + 1) ^ Dg) := by
  have hraw_pt : ComputableInPolyTime
      (fun q : ℕ × ℕ => let m := configBits k State q.1 (c * (q.2 + 1))
        publicCoinShape m m (C * (q.2 + Nat.log2 (q.1 + 2) + 1) ^ 2))
      (encProd encUnary encUnary) encGameShape := by
    open ComputableInPolyTime in
    have hm : ComputableInPolyTime (fun q : ℕ × ℕ => configBits k State q.1 (c * (q.2 + 1)))
        (encProd encUnary encUnary) encUnary :=
      ((configBits_pt k State).comp ((fst encUnary encUnary).prod
        (by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => c * (q.2 + 1))
          (encProd encUnary encUnary) encUnary))).of_enc_eq fun _ => rfl
    have hlog : ComputableInPolyTime (fun q : ℕ × ℕ => Nat.log2 (q.1 + 2))
        (encProd encUnary encUnary) encUnary :=
      (unary_log_two.comp ((fst encUnary encUnary).unary_add' (const 2))).of_enc_eq fun q =>
        congrArg encUnary Nat.log2_eq_log_two
    have hsum := ((snd encUnary encUnary).unary_add' hlog).unary_add' (const 1)
    have hbud : ComputableInPolyTime (fun q : ℕ × ℕ => C * (q.2 + Nat.log2 (q.1 + 2) + 1) ^ 2)
        (encProd encUnary encUnary) encUnary :=
      ((const C).unary_mul' (hsum.unary_mul' hsum)).of_enc_eq fun _ => by simp only [sq]
    exact (publicCoinShape_pt.comp ((hm.prod hm).prod hbud)).of_enc_eq fun _ => rfl
  obtain ⟨dg, hgrO⟩ := hraw_pt.exists_computableInO_pow
  set Dg := max (max d 1) dg
  have hstep (n : ℕ) :
      (encUnary n).length + (n + s n + 1) ^ d +
          ((encProd encUnary encUnary (n, s n)).length + 1) ^ dg ≤
        (2 + 2 ^ dg) * ((n + s n + 1) ^ Dg + 1) := by
    have h1 : n ≤ (n + s n + 1) ^ Dg :=
      (by omega : n ≤ n + s n + 1).trans (Nat.le_self_pow (by omega : Dg ≠ 0) _)
    have h2 : (n + s n + 1) ^ d ≤ (n + s n + 1) ^ Dg :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hlen : (encProd encUnary encUnary (n, s n)).length + 1 ≤ 2 * (n + s n + 1) := by
      enc_len
    have h3 : ((encProd encUnary encUnary (n, s n)).length + 1) ^ dg ≤
        2 ^ dg * (n + s n + 1) ^ Dg :=
      (Nat.pow_le_pow_left hlen dg).trans ((Nat.mul_pow ..).trans_le
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
    simp only [encUnary_apply, List.length_replicate]
    calc n + (n + s n + 1) ^ d + ((encProd encUnary encUnary (n, s n)).length + 1) ^ dg
        ≤ (2 + 2 ^ dg) * (n + s n + 1) ^ Dg := by
          rw [Nat.add_mul]
          omega
      _ ≤ (2 + 2 ^ dg) * ((n + s n + 1) ^ Dg + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact ⟨Dg, (hgrO.comp ((ComputableInOWithOutput.of_eq fun _ => rfl).prod hsO)).mono (2 + 2 ^ dg)
    hstep hstep⟩

private theorem cfgVerify_bigO {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] (tm : MultiTapeTM k Bool State) {s : ℕ → ℕ} {c dS : ℕ}
    (hSO : ComputableInOWithOutput (fun a : α => c * (s (enc a).length + 1)) enc encUnary
      (fun a => ((enc a).length + s (enc a).length + 1) ^ dS)
      (fun a => ((enc a).length + s (enc a).length + 1) ^ dS))
    (hV_pt : ComputableInPolyTime
      (fun x : Instance CfgIdx × List Bool => publicCoinVerify (cfgFamily tm) x.1 x.2)
      (encProd (encInstance CfgIdx encCfgIdx) encBits) encBool) :
    ∃ Dv : ℕ, ComputableInOWithOutput
      (fun x : α × List Bool =>
        publicCoinVerify (cfgFamily tm)
          (cfgInstance tm (enc x.1, c * (s (enc x.1).length + 1))) x.2)
      (encProd enc encBits) encBool
      (fun x => ((encProd enc encBits x).length + s (enc x.1).length + 1) ^ Dv)
      (fun x => ((encProd enc encBits x).length + s (enc x.1).length + 1) ^ Dv) := by
  let E := encProd enc encBits
  let h0O := ((ComputableInOWithOutput.of_eq (f := enc) (encIn := enc) (encMid := encBits)
    fun _ => rfl).comp_linear (ComputableInOWithOutput.fst enc encBits)).prod
    (hSO.comp (ComputableInOWithOutput.fst enc encBits))
    |>.prod (ComputableInOWithOutput.snd enc encBits)
  have hraw_pt : ComputableInPolyTime
      (fun q : CfgIdx × List Bool => publicCoinVerify (cfgFamily tm) (cfgInstance tm q.1) q.2)
      (encProd encCfgIdx encBits) encBool :=
    hV_pt.comp (((cfgInstance_pt tm).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))
  obtain ⟨dv, hrvO⟩ := hraw_pt.exists_computableInO_pow
  set Dv := max (max dS 1) dv
  let X (x : α × List Bool) := (E x).length + s (enc x.1).length + 1
  have hX1 (x : α × List Bool) : (E x).length ≤ X x ^ Dv := by
    have hx : (E x).length ≤ X x := by
      dsimp only [X]
      omega
    exact hx.trans (Nat.le_self_pow (by omega : Dv ≠ 0) _)
  have hX2 (x : α × List Bool) : ((enc x.1).length + s (enc x.1).length + 1) ^ dS ≤ X x ^ Dv :=
    (Nat.pow_le_pow_left (by
      have := length_le_encProd_left enc encBits x
      dsimp only [E, X]
      omega) dS).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have hX3 (x : α × List Bool) :
      ((encProd encCfgIdx encBits ((enc x.1, c * (s (enc x.1).length + 1)), x.2)).length + 1) ^ dv ≤
        (4 + 2 * c) ^ dv * X x ^ Dv := by
    have hl : (encProd encCfgIdx encBits
        ((enc x.1, c * (s (enc x.1).length + 1)), x.2)).length + 1 ≤ (4 + 2 * c) * X x := by
      simp only [encCfgIdx, E, X, length_encProd, encBits_apply, encUnary_apply,
        List.length_replicate]
      nlinarith
    exact (Nat.pow_le_pow_left hl dv).trans ((Nat.mul_pow ..).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
  refine ⟨Dv, (hrvO.comp h0O).mono (4 + (4 + 2 * c) ^ dv) ?_ ?_⟩ <;>
    exact fun x => by
      have ha := hX1 x
      have hb := hX2 x
      have hc := hX3 x
      dsimp only [Function.comp_apply, encCfgIdx, E, X] at ha hb hc ⊢
      calc _ ≤ (4 + (4 + 2 * c) ^ dv) *
              (((encProd enc encBits) x).length + s (enc x.1).length + 1) ^ Dv := by
            rw [Nat.add_mul]
            omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem cfgProver_bigO {α : Type} {enc : α ↪ List Bool} {k : ℕ} {State : Type}
    [Fintype State] (tm : MultiTapeTM k Bool State) {s : ℕ → ℕ} {c dS Df : ℕ}
    (hSO : ComputableInOWithOutput (fun a : α => c * (s (enc a).length + 1)) enc encUnary
      (fun a => ((enc a).length + s (enc a).length + 1) ^ dS)
      (fun a => ((enc a).length + s (enc a).length + 1) ^ dS))
    (hP_O : ComputableInOWithOutput
      (fun x : (Instance CfgIdx × ℕ) × List Bool => publicCoinProver (cfgFamily tm) x.1.1 x.1.2 x.2)
      (encProd (encProd (encInstance CfgIdx encCfgIdx) encNat) encBits) encBits
      (fun x => 2 ^ (Df * configBits k State x.1.1.index.1.length x.1.1.index.2) *
        ((encProd (encProd (encInstance CfgIdx encCfgIdx) encNat) encBits x).length + 1) ^ Df)
      (fun x => 2 ^ (Df * configBits k State x.1.1.index.1.length x.1.1.index.2) *
        ((encProd (encProd (encInstance CfgIdx encCfgIdx) encNat) encBits x).length + 1) ^ Df)) :
    ∃ Dp : ℕ, ComputableInOWithOutput
      (fun x : (α × ℕ) × List Bool =>
        publicCoinProver (cfgFamily tm)
          (cfgInstance tm (enc x.1.1, c * (s (enc x.1.1).length + 1))) x.1.2 x.2)
      (encProd (encProd enc encNat) encBits) encBits
      (fun x => 2 ^ (Dp * s (enc x.1.1).length) *
        ((encProd (encProd enc encNat) encBits x).length + 1) ^ Dp)
      (fun x => 2 ^ (Dp * s (enc x.1.1).length) *
        ((encProd (encProd enc encNat) encBits x).length + 1) ^ Dp) := by
  let Y := (α × ℕ) × List Bool
  let E := encProd (encProd enc encNat) encBits
  let Z := (CfgIdx × ℕ) × List Bool
  let EZ := encProd (encProd encCfgIdx encNat) encBits
  let ER := encProd (encProd (encInstance CfgIdx encCfgIdx) encNat) encBits
  let hfst12 := ComputableInOWithOutput.fst (encProd enc encNat) encBits
  let haO := (ComputableInOWithOutput.fst enc encNat).comp_linear hfst12
  let hjO := (ComputableInOWithOutput.snd enc encNat).comp_linear hfst12
  let hpO := ComputableInOWithOutput.snd (encProd enc encNat) encBits
  let h0O := (((ComputableInOWithOutput.of_eq (f := enc) (encIn := enc) (encMid := encBits)
    fun _ => rfl).comp_linear haO).prod (hSO.comp haO) |>.prod hjO).prod hpO
  have hprep_pt : ComputableInPolyTime (fun z : Z => ((cfgInstance tm z.1.1, z.1.2), z.2)) EZ ER :=
    ((((cfgInstance_pt tm).comp
      ((ComputableInPolyTime.fst encCfgIdx encNat).comp
        (ComputableInPolyTime.fst (encProd encCfgIdx encNat) encBits))).prod
      ((ComputableInPolyTime.snd encCfgIdx encNat).comp
        (ComputableInPolyTime.fst (encProd encCfgIdx encNat) encBits))).prod
      (ComputableInPolyTime.snd (encProd encCfgIdx encNat) encBits))
  obtain ⟨dp, hprepO⟩ := hprep_pt.exists_computableInO_pow
  obtain ⟨cL, hL⟩ := hprepO.length_le
  set D1 := max (max dS 1) (max dp (Df + dp * Df))
  set Dp := D1 + Df * (48 * k + 16) * c
  let X (y : Y) := (E y).length + s (enc y.1.1).length + 1
  let G (y : Y) := 2 ^ (Dp * s (enc y.1.1).length) * ((E y).length + 1) ^ Dp
  have hXD {e} (he : e ≤ D1) (y : Y) :
      X y ^ e ≤ 2 ^ (D1 * s (enc y.1.1).length) * ((E y).length + 1) ^ Dp := by
    have h1 : X y ≤ 2 ^ s (enc y.1.1).length * ((E y).length + 1) := by
      have hs := Nat.lt_two_pow_self (n := s (enc y.1.1).length)
      dsimp only [X]
      nlinarith
    calc X y ^ e ≤ (2 ^ s (enc y.1.1).length * ((E y).length + 1)) ^ e := Nat.pow_le_pow_left h1 e
      _ = 2 ^ (e * s (enc y.1.1).length) * ((E y).length + 1) ^ e := by
          rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm (s _)]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ he))
          (Nat.pow_le_pow_right (Nat.succ_pos _) (he.trans (Nat.le_add_right _ _)))
  have hZ (y : Y) : (EZ (((enc y.1.1, c * (s (enc y.1.1).length + 1)), y.1.2), y.2)).length + 1 ≤
      (16 + 4 * c) * X y := by
    simp only [EZ, encCfgIdx, E, X, length_encProd, encBits_apply, encUnary_apply,
      List.length_replicate]
    nlinarith
  set A := 2 ^ (stateBits State + (30 * k + 15) + 1) * 2 ^ ((48 * k + 16) * c)
  set Kr := cL * (16 + 4 * c) ^ dp + cL + 1
  have hmain : ∀ y : Y,
      2 ^ (Df * configBits k State (enc y.1.1).length (c * (s (enc y.1.1).length + 1))) *
        ((ER ((cfgInstance tm (enc y.1.1, c * (s (enc y.1.1).length + 1)), y.1.2), y.2)).length +
          1) ^ Df ≤ A ^ Df * Kr ^ Df * G y := fun y => by
    have hR :
        (ER ((cfgInstance tm (enc y.1.1, c * (s (enc y.1.1).length + 1)), y.1.2), y.2)).length +
          1 ≤ Kr * X y ^ dp := by
      have hlp := hL (((enc y.1.1, c * (s (enc y.1.1).length + 1)), y.1.2), y.2)
      have hp := (Nat.pow_le_pow_left (hZ y) dp).trans_eq (Nat.mul_pow ..)
      have h1 : 1 ≤ X y ^ dp := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [Kr]
      nlinarith
    have hcb : 2 ^ configBits k State (enc y.1.1).length (c * (s (enc y.1.1).length + 1)) ≤
        A * 2 ^ ((48 * k + 16) * c * s (enc y.1.1).length) * X y := by
      have hl : (enc y.1.1).length ≤ (E y).length :=
        (length_le_encProd_left enc encNat y.1).trans (length_le_encProd_left _ encBits y)
      have hpow : (48 * k + 16) * (c * (s (enc y.1.1).length + 1)) =
          (48 * k + 16) * c + (48 * k + 16) * c * s (enc y.1.1).length := by ring
      simpa only [hpow, pow_add, A, mul_assoc] using
        (two_pow_cfgBits_le k State (enc y.1.1).length (c * (s (enc y.1.1).length + 1))).trans
          (Nat.mul_le_mul_left _ (by
            dsimp only [X]
            omega))
    calc _ ≤ (A * 2 ^ ((48 * k + 16) * c * s (enc y.1.1).length) * X y) ^ Df *
            (Kr * X y ^ dp) ^ Df := by
          rw [Nat.mul_comm Df _, pow_mul]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left hcb Df) (Nat.pow_le_pow_left hR Df)
      _ = A ^ Df * Kr ^ Df * (2 ^ (Df * (48 * k + 16) * c * s (enc y.1.1).length) *
            X y ^ (Df + dp * Df)) := by
          simp only [Nat.mul_pow, ← pow_mul, pow_add]
          ring
      _ ≤ A ^ Df * Kr ^ Df * (2 ^ (Df * (48 * k + 16) * c * s (enc y.1.1).length) *
            (2 ^ (D1 * s (enc y.1.1).length) * ((E y).length + 1) ^ Dp)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hXD (by omega) y))
      _ = A ^ Df * Kr ^ Df * G y := by
          simp only [G, Dp, Nat.add_mul, pow_add]
          ring
  refine ⟨Dp, ((hP_O.comp hprepO).comp h0O).mono (8 + (16 + 4 * c) ^ dp + A ^ Df * Kr ^ Df)
    ?_ ?_⟩ <;>
    exact fun y => by
      have hXle {e} (he : e ≤ D1) : X y ^ e ≤ G y :=
        (hXD he y).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
      have h1 : (E y).length ≤ G y := by
        have hxy : (E y).length ≤ X y := by
          dsimp only [X]
          omega
        exact hxy.trans (by simpa only [pow_one] using hXle (e := 1) (by omega))
      have h2 : ((enc y.1.1).length + s (enc y.1.1).length + 1) ^ dS ≤ G y :=
        (Nat.pow_le_pow_left (by
          have := (length_le_encProd_left enc encNat y.1).trans (length_le_encProd_left _ encBits y)
          dsimp only [E, X]
          omega) dS).trans (hXle (by omega))
      have h4 : ((EZ (((enc y.1.1, c * (s (enc y.1.1).length + 1)), y.1.2), y.2)).length + 1) ^ dp ≤
          (16 + 4 * c) ^ dp * G y :=
        (Nat.pow_le_pow_left (hZ y) dp).trans ((Nat.mul_pow ..).trans_le
          (Nat.mul_le_mul_left _ (hXle (by omega))))
      have h5 := hmain y
      dsimp only [Function.comp_apply, EZ, ER, cfgInstance, encCfgIdx, E, G] at h1 h2 h4 h5 ⊢
      calc _ ≤ (8 + (16 + 4 * c) ^ dp + A ^ Df * Kr ^ Df) *
              (2 ^ (Dp * s (enc y.1.1).length) *
                (((encProd (encProd enc encNat) encBits) y).length + 1) ^ Dp) := by
            rw [Nat.add_mul, Nat.add_mul]
            omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- **Native public-coin GKR certificate for `DSPACE(s)`** (intermediate step; see module docstring
for scope). Every `A ∈ DSPACE enc s` whose space bound `s` is unary-computable in `poly(n, s n)`
time has a fixed-shape public-coin alternating game `(g, V)` of
`2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1` moves (Arthur first) and an explicit deterministic
honest prover `P` such that `g` is `poly(n, s n)`-time,
`V` is `poly(|enc (a, tr)|, s |enc a|)`-time,
`P` is `2 ^ O(s |enc a|) * poly(|enc (a, j, pref)|)`-time per move (binary `j`) with replies
bounded by `moveLength (g |enc a|) j`, completeness is `1` (attained by `P a`), and soundness is at
most `1 / 4` (hence `IsAMPolyGameVerifier enc g V A`). -/
theorem exists_publicCoin_of_mem_DSPACE {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {s : ℕ → ℕ} (hA : A ∈ DSPACE enc s)
    (hs : ∃ d, ComputableInO s encUnary encUnary
      (fun n => (n + s n + 1) ^ d) (fun n => (n + s n + 1) ^ d)) :
    ∃ (g : ℕ → GameShape) (V : α × List Bool → Bool) (P : α → ℕ → List Bool → List Bool)
        (C Dg Dv Dp : ℕ),
      (∀ n, (g n).map Prod.fst =
        GamePlayer.alternating .verifier (2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1)) ∧
      ComputableInOWithOutput g encUnary encGameShape
        (fun n => (n + s n + 1) ^ Dg) (fun n => (n + s n + 1) ^ Dg) ∧
      ComputableInOWithOutput V (encProd enc encBits) encBool
        (fun x => ((encProd enc encBits x).length + s (enc x.1).length + 1) ^ Dv)
        (fun x => ((encProd enc encBits x).length + s (enc x.1).length + 1) ^ Dv) ∧
      ComputableInOWithOutput (fun x : (α × ℕ) × List Bool => P x.1.1 x.1.2 x.2)
        (encProd (encProd enc encNat) encBits) encBits
        (fun x => 2 ^ (Dp * s (enc x.1.1).length) *
          ((encProd (encProd enc encNat) encBits x).length + 1) ^ Dp)
        (fun x => 2 ^ (Dp * s (enc x.1.1).length) *
          ((encProd (encProd enc encNat) encBits x).length + 1) ^ Dp) ∧
      (∀ a j pref, (P a j pref).length ≤ moveLength (g (enc a).length) j) ∧
      IsAMPolyGameVerifier enc g V A ∧
      (∀ a ∈ A, evalNatWithProver (P a) (g (enc a).length) 0 []
          (fun t => (V (a, t)).toNat) = 2 ^ verifierBits (g (enc a).length)) ∧
      (∀ a ∉ A, 4 * evalNat (g (enc a).length) (fun t => (V (a, t)).toNat) ≤
          2 ^ verifierBits (g (enc a).length)) := by
  classical
  obtain ⟨c₁, c₂, tM, hdec0⟩ := hA
  set c := max 1 (c₁ + c₂)
  obtain ⟨_, c', ⟨k, State, hfin, tm, htm⟩, -⟩ :
      ComputableInSpaceWithOutput (MultiTapeTM.indicator A) enc encBool
        (fun a => s (enc a).length) :=
    ⟨fun a => tM (enc a).length, c, hdec0.mono (fun _ => le_rfl) fun a => by
      have hm : c₁ + c₂ ≤ c := le_max_right _ _
      nlinarith, fun a => by
      simp only [encBool_apply, List.length_singleton]
      exact (le_max_left 1 (c₁ + c₂)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩
  let _ : Fintype State := Fintype.ofFinite State
  have hdecS := htm.decidesInSpace (A := A) (fun a => by simp [MultiTapeTM.indicator])
  obtain ⟨d0, hs0⟩ := hs
  have hsO := unary_withOutput_of_bigO hs0
  obtain ⟨dS, hSO⟩ := space_comp_len (enc := enc) c' hsO
  let C := ((48 * k + 16) * c' + stateBits State + (30 * k + 15) + 2) ^ 2
  obtain ⟨hV_pt, ⟨Df, hP_O⟩, hfam⟩ := exists_publicCoin_of_family (cfgFamily tm)
    (cfgFamily_isPolyTime tm) (cfgFamily_rowSum tm)
  obtain ⟨Dg, hgO⟩ := cfgShape_bigO k State c' C hsO
  obtain ⟨Dv, hVO⟩ := cfgVerify_bigO tm hSO hV_pt
  obtain ⟨Dp, hPO⟩ := cfgProver_bigO tm hSO hP_O
  let g (n : ℕ) : GameShape :=
    let m := configBits k State n (c' * (s n + 1))
    publicCoinShape m m (C * (s n + Nat.log2 (n + 2) + 1) ^ 2)
  let V (x : α × List Bool) : Bool :=
    publicCoinVerify (cfgFamily tm) (cfgInstance tm (enc x.1, c' * (s (enc x.1).length + 1))) x.2
  let P (a : α) : ℕ → List Bool → List Bool :=
    publicCoinProver (cfgFamily tm) (cfgInstance tm (enc a, c' * (s (enc a).length + 1)))
  have hinst (a : α) := hfam (cfgInstance tm (enc a, c' * (s (enc a).length + 1)))
    (C * (s (enc a).length + Nat.log2 ((enc a).length + 2) + 1) ^ 2)
    (roundBudget_ge k State c' (enc a).length (s (enc a).length))
  have hiff (a : α) :
      (cfgInstance tm (enc a, c' * (s (enc a).length + 1))).Holds (cfgFamily tm) ↔ a ∈ A :=
    (cfgInstance_holds_iff tm (hdecS.1 a).1).trans (hdecS.1 a).2.symm
  refine ⟨g, V, P, C, Dg, Dv, Dp,
    fun n => by
      rw [Nat.mul_assoc]
      exact publicCoinShape_map_fst _ _ _,
    hgO, hVO, hPO,
    fun a => (hinst a).1, fun a => ⟨fun ha => ?_, fun ha => ?_⟩,
    fun a ha => (hinst a).2.1 ((hiff a).mpr ha),
    fun a ha => (hinst a).2.2 (fun h => ha ((hiff a).mp h))⟩
  · have h1 : evalNatWithProver (P a) (g (enc a).length) 0 [] (fun t => (V (a, t)).toNat) =
        2 ^ verifierBits (g (enc a).length) := (hinst a).2.1 ((hiff a).mpr ha)
    have h2 : evalNatWithProver (P a) (g (enc a).length) 0 [] (fun t => (V (a, t)).toNat) ≤
        evalNat (g (enc a).length) (fun t => (V (a, t)).toNat) :=
      evalNatWithProver_le (P a) (g (enc a).length) 0 [] (fun t => (V (a, t)).toNat)
    omega
  · have h1 : 4 * evalNat (g (enc a).length) (fun t => (V (a, t)).toNat) ≤
        2 ^ verifierBits (g (enc a).length) := (hinst a).2.2 (fun h => ha ((hiff a).mp h))
    omega

/-- **Polynomial-time public-coin GKR specialization**: when `s` is unary polynomial-time, both
the dynamic shape `g` and deterministic verifier `V` run in `ComputableInPolyTime`, while `P`
keeps its `2 ^ O(s |enc a|) * poly(|enc (a, j, pref)|)` bound, completeness `1`, and soundness
`≤ 1 / 4`. -/
theorem exists_publicCoin_of_mem_DSPACE_polyTime {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {s : ℕ → ℕ} (hA : A ∈ DSPACE enc s)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ∃ (g : ℕ → GameShape) (V : α × List Bool → Bool) (P : α → ℕ → List Bool → List Bool)
        (C D : ℕ),
      (∀ n, (g n).map Prod.fst =
        GamePlayer.alternating .verifier (2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1)) ∧
      ComputableInPolyTime g encUnary encGameShape ∧
      ComputableInPolyTime V (encProd enc encBits) encBool ∧
      ComputableInOWithOutput (fun x : (α × ℕ) × List Bool => P x.1.1 x.1.2 x.2)
        (encProd (encProd enc encNat) encBits) encBits
        (fun x => 2 ^ (D * s (enc x.1.1).length) *
          ((encProd (encProd enc encNat) encBits x).length + 1) ^ D)
        (fun x => 2 ^ (D * s (enc x.1.1).length) *
          ((encProd (encProd enc encNat) encBits x).length + 1) ^ D) ∧
      (∀ a j pref, (P a j pref).length ≤ moveLength (g (enc a).length) j) ∧
      IsAMPolyGameVerifier enc g V A ∧
      (∀ a ∈ A, evalNatWithProver (P a) (g (enc a).length) 0 []
          (fun t => (V (a, t)).toNat) = 2 ^ verifierBits (g (enc a).length)) ∧
      (∀ a ∉ A, 4 * evalNat (g (enc a).length) (fun t => (V (a, t)).toNat) ≤
          2 ^ verifierBits (g (enc a).length)) := by
  obtain ⟨d, hsO⟩ := hs.exists_computableInO_pow
  have hs_step (n : ℕ) : ((encUnary n).length + 1) ^ d ≤ 1 * ((n + s n + 1) ^ d + 1) := by
    simp only [encUnary_apply, List.length_replicate]
    have hp := Nat.pow_le_pow_left (by omega : n + 1 ≤ n + s n + 1) d
    omega
  have hsB : ComputableInO s encUnary encUnary
      (fun n => (n + s n + 1) ^ d) (fun n => (n + s n + 1) ^ d) :=
    (hsO.mono 1 hs_step hs_step).computableInO
  obtain ⟨g, V, P, C, Dg, Dv, Dp, hpat, hgO, hVO, hPO, hlen, hAM, hcomp, hsound⟩ :=
    exists_publicCoin_of_mem_DSPACE hA ⟨d, hsB⟩
  have _hsPB : PolyBounded (fun n => (encUnary n).length) s := by
    simpa only [encUnary_apply, List.length_replicate] using hs.polyBounded_length
  have hgPB : PolyBounded (fun n => (encUnary n).length) (fun n => (n + s n + 1) ^ Dg) := by
    have _hn : PolyBounded (fun n => (encUnary n).length) (fun n => n) := by
      simp only [encUnary_apply, List.length_replicate]
      exact PolyBounded.of_forall_le 1 1 fun n => by
        simp only [pow_one]
        omega
    growth_poly
  have _hsV : PolyBounded (fun x : α × List Bool => (encProd enc encBits x).length)
      (fun x => s (enc x.1).length) := by
    obtain ⟨cs, ds, hcs⟩ := hs.polyBounded_length.exists_le
    refine PolyBounded.of_forall_le cs ds fun x => ?_
    have hl := length_le_encProd_left enc encBits x
    have hcsx := hcs (enc x.1).length
    simp only [encUnary_apply, List.length_replicate] at hcsx
    exact hcsx.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
  have hVPB : PolyBounded (fun x : α × List Bool => (encProd enc encBits x).length)
      (fun x => ((encProd enc encBits x).length + s (enc x.1).length + 1) ^ Dv) := by
    growth_poly
  exact ⟨g, V, P, C, Dp, hpat, hgO.computableInPolyTime hgPB hgPB,
    hVO.computableInPolyTime hVPB hVPB, hPO, hlen, hAM, hcomp, hsound⟩

/-- **`AMPolyRounds` membership for `DSPACE(s)`**: every `A ∈ DSPACE enc s` with unary
polynomial-time space bound `s` lies in `AMPolyRounds enc` with
`2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1` alternating moves (Arthur first), via the direct
public-coin GKR protocol (no Goldwasser–Sipser compilation). -/
theorem mem_AMPolyRounds_of_mem_DSPACE_polyTime {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {s : ℕ → ℕ} (hA : A ∈ DSPACE enc s)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ∃ C : ℕ, A ∈ AMPolyRounds enc
      (fun n => 2 * C * (s n + Nat.log2 (n + 2) + 1) ^ 2 + 1) :=
  let ⟨g, V, _, C, _, hpat, hg, hV, _, _, hAM, _, _⟩ :=
    exists_publicCoin_of_mem_DSPACE_polyTime hA hs
  ⟨C, g, V, hpat, hg, hV, hAM⟩

/-! ### Non-exported smoke tests -/

private example : (publicCoinShape 1 1 2).map Prod.fst = GamePlayer.alternating .verifier 5 :=
  publicCoinShape_map_fst 1 1 2

private example :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => publicCoinShape q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encUnary) encGameShape :=
  publicCoinShape_pt

private example {A : Set (List Bool)} (hA : A ∈ DSPACE encBits (fun _ => 0)) :
    ∃ (g : ℕ → GameShape) (V : List Bool × List Bool → Bool)
        (P : List Bool → ℕ → List Bool → List Bool) (C Dg Dv Dp : ℕ),
      (∀ n, (g n).map Prod.fst =
        GamePlayer.alternating .verifier (2 * C * (0 + Nat.log2 (n + 2) + 1) ^ 2 + 1)) ∧
      ComputableInOWithOutput g encUnary encGameShape
        (fun n => (n + 0 + 1) ^ Dg) (fun n => (n + 0 + 1) ^ Dg) ∧
      ComputableInOWithOutput V (encProd encBits encBits) encBool
        (fun x => ((encProd encBits encBits x).length + 0 + 1) ^ Dv)
        (fun x => ((encProd encBits encBits x).length + 0 + 1) ^ Dv) ∧
      ComputableInOWithOutput (fun x : (List Bool × ℕ) × List Bool => P x.1.1 x.1.2 x.2)
        (encProd (encProd encBits encNat) encBits) encBits
        (fun x => 2 ^ (Dp * 0) * ((encProd (encProd encBits encNat) encBits x).length + 1) ^ Dp)
        (fun x => 2 ^ (Dp * 0) * ((encProd (encProd encBits encNat) encBits x).length + 1) ^ Dp) ∧
      (∀ a j pref, (P a j pref).length ≤ moveLength (g (encBits a).length) j) ∧
      IsAMPolyGameVerifier encBits g V A ∧
      (∀ a ∈ A, evalNatWithProver (P a) (g (encBits a).length) 0 []
          (fun t => (V (a, t)).toNat) = 2 ^ verifierBits (g (encBits a).length)) ∧
      (∀ a ∉ A, 4 * evalNat (g (encBits a).length) (fun t => (V (a, t)).toNat) ≤
          2 ^ verifierBits (g (encBits a).length)) :=
  exists_publicCoin_of_mem_DSPACE hA
    ⟨1, ((ComputableInOWithOutput.const (encIn := encUnary) (encMid := encUnary) 0).mono 1
      (fun _ => by
        simp only [encUnary_apply, List.length_replicate, Nat.add_zero, pow_one, one_mul]
        omega)
      (fun _ => by
        simp only [encUnary_apply, List.length_replicate, Nat.add_zero, pow_one, one_mul]
        omega)).computableInO⟩

private example {A : Set (List Bool)} (hA : A ∈ DSPACE encBits (fun _ => 0)) :
    ∃ (g : ℕ → GameShape) (V : List Bool × List Bool → Bool)
        (P : List Bool → ℕ → List Bool → List Bool) (C D : ℕ),
      (∀ n, (g n).map Prod.fst =
        GamePlayer.alternating .verifier (2 * C * (0 + Nat.log2 (n + 2) + 1) ^ 2 + 1)) ∧
      ComputableInPolyTime g encUnary encGameShape ∧
      ComputableInPolyTime V (encProd encBits encBits) encBool ∧
      ComputableInOWithOutput (fun x : (List Bool × ℕ) × List Bool => P x.1.1 x.1.2 x.2)
        (encProd (encProd encBits encNat) encBits) encBits
        (fun x => 2 ^ (D * 0) * ((encProd (encProd encBits encNat) encBits x).length + 1) ^ D)
        (fun x => 2 ^ (D * 0) * ((encProd (encProd encBits encNat) encBits x).length + 1) ^ D) ∧
      (∀ a j pref, (P a j pref).length ≤ moveLength (g (encBits a).length) j) ∧
      IsAMPolyGameVerifier encBits g V A ∧
      (∀ a ∈ A, evalNatWithProver (P a) (g (encBits a).length) 0 []
          (fun t => (V (a, t)).toNat) = 2 ^ verifierBits (g (encBits a).length)) ∧
      (∀ a ∉ A, 4 * evalNat (g (encBits a).length) (fun t => (V (a, t)).toNat) ≤
          2 ^ verifierBits (g (encBits a).length)) :=
  exists_publicCoin_of_mem_DSPACE_polyTime hA (ComputableInPolyTime.const 0)

private example {A : Set (List Bool)} (hA : A ∈ DSPACE encBits (fun _ => 0)) :
    ∃ C : ℕ, A ∈ AMPolyRounds encBits (fun n => 2 * C * (0 + Nat.log2 (n + 2) + 1) ^ 2 + 1) :=
  mem_AMPolyRounds_of_mem_DSPACE_polyTime hA (ComputableInPolyTime.const 0)

private example :
    let F : Family Unit :=
      { dim := fun _ => 0
        steps := fun _ => 0
        matrix := fun _ => 1
        evalBase := fun _ _ _ => 1
        evalBase_spec := fun _ _ _ _ => by simp [table, multilinearExtension, indicatorPoly] }
    ∃ _ : ComputableInPolyTime (fun x : Instance Unit × List Bool => publicCoinVerify F x.1 x.2)
        (encProd (encInstance Unit (encFinEnum Unit)) encBits) encBool,
      publicCoinVerify F ⟨(), [], []⟩ [] = true := by
  intro F
  have hF : F.IsPolyTime (encFinEnum Unit) :=
    ⟨ComputableInPolyTime.const 0, ComputableInPolyTime.const 0, ComputableInPolyTime.const 1⟩
  have hres := exists_publicCoin_of_family F hF (fun _ u => by
    simp only [F, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, le_rfl])
  have hhold : (⟨(), [], []⟩ : Instance Unit).Holds F := ⟨rfl, rfl, by simp [F]⟩
  have hc := (hres.2.2 ⟨(), [], []⟩ 0 le_rfl).2.1 hhold
  refine ⟨hres.1, ?_⟩
  simp only [F, publicCoinShape, Nat.mul_zero, zero_add, List.range_one, List.map_singleton,
    Nat.zero_mod, ↓reduceIte, evalNatWithProver, evalWithProver, List.ofFn_zero, List.nil_append,
    Finset.univ_unique, Finset.sum_singleton, verifierBits_verifier, verifierBits_nil, pow_zero]
    at hc
  exact Bool.toNat_eq_one.mp hc

end DSPACEPublicCoin

end Cslib.Interactive.GKR
