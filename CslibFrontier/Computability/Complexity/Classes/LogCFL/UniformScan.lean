/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.AuxPDA.Counting
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.ScanMachine
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.DoubleCounting
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.MinIsolation
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform `CountingAuxPDA` min-isolation scan (Hoza / Pavan–Vinodchandran, Reinhardt–Allender)

Proves semantic correctness and native `CountingAuxPDA` compilation of the uniform min-isolation
double-counting scan ([Hoza2026NLUL]; [PavanVinodchandran2026], building on the non-uniform
double-counting framework of [ReinhardtAllender2000]). Specifically,
`LogCFL.UniformScan.scanMachine` starting from `scanStart`:

1. Maintains `O(log n)` binary state-encoding size across every reachable configuration (including
   non-surviving branches), via a uniform stack-potential invariant `StateBound`.
2. Halts on every branch within an explicit uniform polynomial clock `PolyBounded` in the encoded
   input length `n`.
3. Produces exact accepting branch count `1` when `M.Accepts (enc a) ↔ targetAccept = true` and
   `0` otherwise, using `DoubleCounting.existsUnique_layerTranscript_of_summary`,
   `DoubleCounting.scanOrFold_eq_of_summary`, and `exists_generatedGateWeight_isMinIsolating`.
4. Compiles via `Turing.CountingStackMachine.exists_countingAuxPDA_logSpace` into a single native
   `Turing.CountingAuxPDA` deciding either `A` (`targetAccept = true`) or `Aᶜ`
   (`targetAccept = false`) unambiguously in logarithmic work space and a polynomial all-branches
   clock (`exists_unambiguous_countingAuxPDA`).
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Code.JustesenFamily Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
open _root_.Turing.MultiTapeTM

/-! ### Generic `CountingStackMachine` step-composition helpers -/

section StackHelpers

/-- Combined halting and exact accepting-branch count specification for a `CountingStackMachine`. -/
private abbrev RunsTo {σ : Type*} (M : CountingStackMachine σ) (w : List Bool)
    (t : ℕ) (s : σ) (stk : List BitStackSym) (K : ℕ) : Prop :=
  M.HaltsIn w t s stk ∧ M.countAccept w t s stk = K

private theorem RunsTo.halt {σ : Type*} {M : CountingStackMachine σ}
    {w : List Bool} {t : ℕ} {s : σ} {stk : List BitStackSym} (hh : M.halted s = true) :
    RunsTo M w t s stk (if M.accept s then 1 else 0) :=
  ⟨.halt hh, by unfold CountingStackMachine.countAccept; cases t <;> simp [hh]⟩

private theorem RunsTo.mono {σ : Type*} {M : CountingStackMachine σ}
    {w : List Bool} {t t' K : ℕ} {s : σ} {stk : List BitStackSym}
    (h : RunsTo M w t s stk K) (hle : t ≤ t') :
    RunsTo M w t' s stk K :=
  ⟨CountingStackMachine.HaltsIn.mono M w h.1 hle,
    (CountingStackMachine.HaltsIn.countAccept_eq M w h.1 hle).trans h.2⟩

private theorem RunsTo.mono_eq {σ : Type*} {M : CountingStackMachine σ}
    {w : List Bool} {t t' K K' : ℕ} {s : σ} {stk : List BitStackSym}
    (h : RunsTo M w t s stk K) (hle : t ≤ t') (hK : K = K') :
    RunsTo M w t' s stk K' :=
  hK ▸ h.mono hle

private theorem RunsTo.det {σ : Type*} {M : CountingStackMachine σ}
    {w : List Bool} {t K : ℕ} {s s' : σ} {stk stk' : List BitStackSym}
    (hlive : M.halted s = false) (hdet : M.branches s = false)
    (hstep : M.stepState w s stk false = s')
    (hstk : applySafeStackOp (M.stackOp s') stk = stk')
    (hnext : RunsTo M w t s' stk' K) :
    RunsTo M w (t + 1) s stk K := by
  refine ⟨.det hlive hdet (by rw [hstep, hstk]; exact hnext.1), ?_⟩
  simp only [CountingStackMachine.countAccept, hlive, Bool.false_eq_true, ↓reduceIte, hdet]
  rw [hstep, hstk]
  exact hnext.2

private theorem RunsTo.branch {σ : Type*} {M : CountingStackMachine σ}
    {w : List Bool} {t K0 K1 : ℕ} {s s0 s1 : σ} {stk stk0 stk1 : List BitStackSym}
    (hlive : M.halted s = false) (hbr : M.branches s = true)
    (hstep0 : M.stepState w s stk false = s0)
    (hstk0 : applySafeStackOp (M.stackOp s0) stk = stk0)
    (h0 : RunsTo M w t s0 stk0 K0)
    (hstep1 : M.stepState w s stk true = s1)
    (hstk1 : applySafeStackOp (M.stackOp s1) stk = stk1)
    (h1 : RunsTo M w t s1 stk1 K1) :
    RunsTo M w (t + 1) s stk (K0 + K1) := by
  refine ⟨.branch hlive hbr fun b => by
    cases b
    · rw [hstep0, hstk0]
      exact h0.1
    · rw [hstep1, hstk1]
      exact h1.1, ?_⟩
  simp only [CountingStackMachine.countAccept, hlive, Bool.false_eq_true, ↓reduceIte, hbr]
  rw [hstep0, hstk0, hstep1, hstk1, h0.2, h1.2]

end StackHelpers

/-! ### Binary bit-stack encoding (`bitsOfNat` / `pushEncodedNat`) -/

section BitStack

/-- MSB-first binary bits of `n` (`0 => []`), reusing `Nat.bits`. -/
private abbrev bitsOfNat (n : ℕ) : List Bool := n.bits.reverse

private theorem bitsOfNat_succ (m : ℕ) :
    bitsOfNat (m + 1) = bitsOfNat ((m + 1) / 2) ++ [decide ((m + 1) % 2 = 1)] := by
  have hbit : Nat.bit (decide ((m + 1) % 2 = 1)) ((m + 1) / 2) = m + 1 := by
    rw [Nat.bit_val]
    by_cases h : (m + 1) % 2 = 1
    · simp only [h, decide_true, Bool.toNat_true]; omega
    · simp only [h, decide_false, Bool.toNat_false]; omega
  have hcons : (m + 1).bits = decide ((m + 1) % 2 = 1) :: ((m + 1) / 2).bits := by
    conv_lhs => rw [← hbit]
    exact Nat.bits_append_bit ((m + 1) / 2) (decide ((m + 1) % 2 = 1)) fun h0 =>
      decide_eq_true (by omega)
  simp only [bitsOfNat, hcons, List.reverse_cons]

private theorem bitsOfNat_length (n : ℕ) : (bitsOfNat n).length = Nat.size n := by
  rw [bitsOfNat, List.length_reverse, ← Nat.size_eq_bits_len]

private theorem le_foldl_bitsOfNat (bs : List Bool) (acc : ℕ) :
    acc ≤ bs.foldl (fun a b => 2 * a + b.toNat) acc := by
  induction bs generalizing acc with
  | nil => exact le_rfl
  | cons b bs ih => exact (by omega : acc ≤ 2 * acc + b.toNat).trans (ih _)

private theorem foldl_bitsOfNat (n : ℕ) :
    (bitsOfNat n).foldl (fun a b => 2 * a + b.toNat) 0 = n :=
  Cslib.BitString.binaryValue_reverse_bits n

/-- Push `r` onto `stk` as `bitsOfNat r` (MSB on top) terminated by frame delimiter `none`. -/
private def pushEncodedNat (r : ℕ) (stk : List BitStackSym) : List BitStackSym :=
  (bitsOfNat r).map some ++ (none :: stk)

private theorem finRange_map_sum {N : ℕ} (f : Fin N → ℕ) :
    ((List.finRange N).map f).sum = ∑ u : Fin N, f u := by
  rw [← List.sum_toFinset f (List.nodup_finRange N), List.toFinset_finRange]

end BitStack

/-! ### Correctness, `HaltsIn`, and exact `countAccept` on fixed input `w` -/

section FixedInput

attribute [local instance low] Classical.propDecidable

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

private abbrev sN (cSpace : ℕ) (w : List Bool) : ℕ := cSpace * (Nat.log2 w.length + 1)
private noncomputable abbrev S_w (_M : AuxPDA k Bool StackSym State) (cSpace : ℕ)
    (w : List Bool) : ℕ :=
  surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) w.length (sN cSpace w)
private abbrev R_w (At Dt : ℕ) (w : List Bool) : ℕ :=
  roundsForSize (4 * (At * (w.length + 1) ^ Dt) + 3)
private noncomputable abbrev N_w (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  balancedGateCount (S_w M cSpace w) (R_w At Dt w)
private noncomputable abbrev ℓ_w (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  codeLength (N_w M cSpace At Dt w) 0
private noncomputable abbrev cfg_w (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ScanConfig :=
  scanStartConfig M cSpace At Dt w.length
private noncomputable abbrev mach (M : AuxPDA k Bool StackSym State) (cSpace : ℕ)
    (targetAccept : Bool) : CountingStackMachine ScanState :=
  scanMachine M cSpace targetAccept

private noncomputable abbrev C_w (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : LayeredSemiUnboundedCircuit (Fin (N_w M cSpace At Dt w)) :=
  balancedCircuitFin
    (⟨startSurfID M.withEmptyStackHalt w.length (sN cSpace w),
      startSurfID_lt M.withEmptyStackHalt w.length (sN cSpace w)⟩ : Fin (S_w M cSpace w))
    (fun v => acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
      w.length (sN cSpace w) v.val = true)
    (fun a b => staySurfBool M.withEmptyStackHalt w.length (sN cSpace w) a.val b.val
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) a.val) false) = true)
    (fun a a' b' b => pushPopSurfBool M.withEmptyStackHalt w.length (sN cSpace w)
      a.val a'.val b'.val b.val
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) a.val) false)
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) b'.val) false) = true)
    (R_w At Dt w)

private noncomputable abbrev wt_w (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) (seed : ℕ) (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w) :
    Fin (N_w M cSpace At Dt w) → ℕ :=
  (C_w M cSpace At Dt w).generatedGateWeight ((BitString.equivFin _).symm ⟨seed, hseed⟩)

private noncomputable abbrev maxGateW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  generatedGateWeightBound (N_w M cSpace At Dt w) (R_w At Dt w + 2)

private noncomputable abbrev maxDfsW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  2 ^ (2 * R_w At Dt w + 5) * maxGateW M cSpace At Dt w

private abbrev mkScanRet (N : ℕ) (st : ScanState) (res : ScanOrResult) (dFin : DfsState) :
    ScanState :=
  { st with
    phase := .scanReturn
    scan := { st.scan with
      candU := N, seenCount := st.outer.curCount, seenSum := st.outer.curSum,
      gFound := res.found, gMinW := res.minW, gTie := res.tie }
    dfs := dFin }

variable (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool) (w : List Bool)

private theorem C_w_inNormalForm : (C_w M cSpace At Dt w).InNormalForm :=
  balancedCircuitFin_inNormalForm _ _ _ _ _

private theorem gateKind_C_w (g : Fin (N_w M cSpace At Dt w)) :
    match (C_w M cSpace At Dt w).kind g with
    | .leaf true => gateKindTag (S_w M cSpace w) (R_w At Dt w) g.val = 0
    | .leaf false => False
    | .and (.unary c) =>
        gateKindTag (S_w M cSpace w) (R_w At Dt w) g.val = 1 ∧
        gateChild1 (S_w M cSpace w) (R_w At Dt w)
          (startSurfID M.withEmptyStackHalt w.length (sN cSpace w)) g.val = c.val
    | .and (.binary l r) =>
        gateKindTag (S_w M cSpace w) (R_w At Dt w) g.val = 2 ∧
        gateChild1 (S_w M cSpace w) (R_w At Dt w)
          (startSurfID M.withEmptyStackHalt w.length (sN cSpace w)) g.val = l.val ∧
        gateChild2 (S_w M cSpace w) (R_w At Dt w) g.val = r.val
    | .or => gateKindTag (S_w M cSpace w) (R_w At Dt w) g.val = 3 := by
  have h := gateKind_eq (S := S_w M cSpace w) (R := R_w At Dt w)
    (start := ⟨startSurfID M.withEmptyStackHalt w.length (sN cSpace w),
      startSurfID_lt M.withEmptyStackHalt w.length (sN cSpace w)⟩)
    (accept := fun v => acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
      w.length (sN cSpace w) v.val = true)
    (stay := fun a b => staySurfBool M.withEmptyStackHalt w.length (sN cSpace w) a.val b.val
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) a.val) false) = true)
    (pushPop := fun a a' b' b => pushPopSurfBool M.withEmptyStackHalt w.length (sN cSpace w)
      a.val a'.val b'.val b.val
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) a.val) false)
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) b'.val) false) = true) g
  cases hk : (C_w M cSpace At Dt w).kind g with
  | leaf b =>
    cases b <;> (rw [show (balancedCircuitFin _ _ _ _ _).kind g = _ from hk] at h; exact h)
  | and inp =>
    cases inp <;> (rw [show (balancedCircuitFin _ _ _ _ _).kind g = _ from hk] at h; exact h)
  | or =>
    rw [show (balancedCircuitFin _ _ _ _ _).kind g = _ from hk] at h; exact h

private theorem haltReject_run (t : ℕ) (st : ScanState) (stk : List BitStackSym)
    (hph : st.phase = .haltReject) :
    RunsTo (mach M cSpace targetAccept) w t st stk 0 := by
  have h := RunsTo.halt (M := mach M cSpace targetAccept) (w := w) (t := t) (s := st) (stk := stk)
    (by simp only [mach, scanMachine, scanHalted, hph, decide_true, Bool.true_or])
  exact h.mono_eq le_rfl (by
    simp only [mach, scanMachine, scanAccept, hph, reduceCtorEq, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte])

private theorem scan_det_le {t t' K : ℕ} {st st' : ScanState} {stk stk' : List BitStackSym}
    (hph : st.phase ≠ .haltReject ∧ st.phase ≠ .haltDone ∧ st.phase ≠ .scanBranch ∧
      st.phase ≠ .dfsGuessOr)
    (hstep : (mach M cSpace targetAccept).stepState w st stk false = st')
    (hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk = stk')
    (hnext : RunsTo (mach M cSpace targetAccept) w t st' stk' K)
    (hle : t + 1 ≤ t' := by exact le_rfl) :
    RunsTo (mach M cSpace targetAccept) w t' st stk K :=
  (RunsTo.det
    (by simp [mach, scanMachine, scanHalted, hph.1, hph.2.1])
    (by simp [mach, scanMachine, scanBranches, hph.2.2.1, hph.2.2.2])
    hstep hstk hnext).mono hle

private lemma cfg_w_fields :
    (cfg_w M cSpace At Dt w).inputLen = w.length ∧
    (cfg_w M cSpace At Dt w).surfCount = S_w M cSpace w ∧
    (cfg_w M cSpace At Dt w).rounds = R_w At Dt w ∧
    (cfg_w M cSpace At Dt w).gateCount = N_w M cSpace At Dt w ∧
    (cfg_w M cSpace At Dt w).startSurf = startSurfID M.withEmptyStackHalt w.length (sN cSpace w) ∧
    (cfg_w M cSpace At Dt w).seedLen = ℓ_w M cSpace At Dt w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem orChildBool_query_eq (g c : Fin (N_w M cSpace At Dt w)) :
    orChildBool M.withEmptyStackHalt (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w)
      g.val c.val
      ((w[orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
        (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w) g.val]?).getD false)
      ((w[orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
        (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w) g.val]?).getD false) =
      decide ((C_w M cSpace At Dt w).orChild g c) := by
  have hiff := orChildBool_eq M.withEmptyStackHalt w (sN cSpace w) (R_w At Dt w) g c
  simp only [List.getD_eq_getElem?_getD] at hiff
  by_cases h : (C_w M cSpace At Dt w).orChild g c
  · simp [h, hiff.mpr h]
  · simp [h, Bool.eq_false_iff.mpr (mt hiff.mp h)]

/-- Shared layer-`m` outer-context invariant carried through OR-gate scans and outer sweeps. -/
private structure LayerCtx {seed : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w) (m : ℕ)
    (st : ScanState) : Prop where
  cfg_eq : st.cfg = cfg_w M cSpace At Dt w
  seed_eq : st.outer.seed = seed
  layerM_eq : st.outer.layerM = m
  curCount_eq : st.outer.curCount =
    ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).count
  curSum_eq : st.outer.curSum =
    ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).sum

private lemma LayerCtx.of_eq {seed : ℕ} {hseed : seed < 2 ^ ℓ_w M cSpace At Dt w} {m : ℕ}
    {st st' : ScanState} (h : LayerCtx M cSpace At Dt w hseed m st)
    (hcfg : st'.cfg = st.cfg := by rfl)
    (hsd : st'.outer.seed = st.outer.seed := by rfl)
    (hm : st'.outer.layerM = st.outer.layerM := by rfl)
    (hcc : st'.outer.curCount = st.outer.curCount := by rfl)
    (hcs : st'.outer.curSum = st.outer.curSum := by rfl) :
    LayerCtx M cSpace At Dt w hseed m st' :=
  ⟨hcfg.trans h.cfg_eq, hsd.trans h.seed_eq, hm.trans h.layerM_eq,
    hcc.trans h.curCount_eq, hcs.trans h.curSum_eq⟩

private theorem maxGateW_pos : 0 < maxGateW M cSpace At Dt w := by
  unfold maxGateW generatedGateWeightBound; positivity

private theorem evalGateWeight_eq_wt {seed : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    (g : Fin (N_w M cSpace At Dt w)) :
    evalGateWeight (cfg_w M cSpace At Dt w) seed g.val = wt_w M cSpace At Dt w seed hseed g := by
  unfold evalGateWeight cfg_w scanStartConfig
  dsimp only
  have hlay : gateLayer (S_w M cSpace w) (R_w At Dt w) g.val = (C_w M cSpace At Dt w).layer g :=
    gateLayer_eq g
  have hsz : Nat.size (2 ^ (ℓ_w M cSpace At Dt w + R_w At Dt w + 2)) =
      ℓ_w M cSpace At Dt w + R_w At Dt w + 3 := Nat.size_pow
  have hminW : min (ℓ_w M cSpace At Dt w) (Nat.size (2 ^
    (ℓ_w M cSpace At Dt w + R_w At Dt w + 2))) =
      ℓ_w M cSpace At Dt w := by rw [hsz]; omega
  have handLe : (C_w M cSpace At Dt w).andLevel g ≤ R_w At Dt w + 2 :=
    balancedCircuitFin_andLevel_le _ _ _ _ _ g
  have hminL : min (gateLayer (S_w M cSpace w) (R_w At Dt w) g.val / 2)
      (Nat.size (2 ^ (ℓ_w M cSpace At Dt w + R_w At Dt w + 2))) =
      (C_w M cSpace At Dt w).andLevel g := by
    rw [hlay, hsz]; change min ((C_w M cSpace At Dt w).andLevel g) _ = _; omega
  have hisAnd : decide (gateLayer (S_w M cSpace w) (R_w At Dt w) g.val % 2 = 1) =
      (C_w M cSpace At Dt w).isAndGate g := by
    rw [hlay]
    have hnorm := C_w_inNormalForm M cSpace At Dt w
    unfold LayeredSemiUnboundedCircuit.isAndGate
    cases hk : (C_w M cSpace At Dt w).kind g with
    | leaf b =>
      have h0 := hnorm.layer_zero_of_leaf hk
      simp [h0]
    | and inp =>
      obtain ⟨m, hm⟩ := hnorm.odd_of_and hk
      simp [hm]
    | or =>
      obtain ⟨_, m, hm⟩ := hnorm.pos_even_of_or hk
      simp [hm, show (m + m) % 2 ≠ 1 by omega]
  rw [hminW, hminL, hisAnd]
  exact WeightGenerator.gateWeightRank_justesen_eq (C_w M cSpace At Dt w) ⟨seed, hseed⟩ g

private theorem wt_lt_maxGateW {seed : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    (g : Fin (N_w M cSpace At Dt w)) :
    wt_w M cSpace At Dt w seed hseed g < maxGateW M cSpace At Dt w :=
  (C_w M cSpace At Dt w).generatedGateWeight_lt_bound _ g
    (balancedCircuitFin_andLevel_le _ _ _ _ _ g)

private theorem evalGateWeight_lt_maxGateW {st : ScanState}
    (hcfg : st.cfg = cfg_w M cSpace At Dt w) (hseed : st.outer.seed < 2 ^ ℓ_w M cSpace At Dt w)
    (g : Fin (N_w M cSpace At Dt w)) :
    evalGateWeight st.cfg st.outer.seed g.val < maxGateW M cSpace At Dt w := by
  rw [hcfg, evalGateWeight_eq_wt M cSpace At Dt w hseed g]
  exact wt_lt_maxGateW M cSpace At Dt w hseed g

private theorem wt_leaf_zero {seed : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    (g : Fin (N_w M cSpace At Dt w)) (b : Bool)
    (hk : (C_w M cSpace At Dt w).kind g = .leaf b) :
    wt_w M cSpace At Dt w seed hseed g = 0 := by
  simp [wt_w, generatedGateWeight, seededGateWeight, hk]

private theorem wt_or_zero {seed : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    (g : Fin (N_w M cSpace At Dt w))
    (hk : (C_w M cSpace At Dt w).kind g = .or) :
    wt_w M cSpace At Dt w seed hseed g = 0 := by
  simp [wt_w, generatedGateWeight, seededGateWeight, hk]

/-! ### Stack push, stack pop, OR-child guessing, and DFS correctness -/

private theorem pushNat_lift (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsPushDelim ∨ st.phase = .dfsPushBit)
    (hcont : ∀ pv pb,
      RunsTo (mach M cSpace targetAccept) w t
        { st with phase := .dfsStep, dfs := { st.dfs with pushVal := pv, pushBit := pb } }
        ((bitsOfNat st.dfs.pushVal).map some ++ stk) K) :
    RunsTo (mach M cSpace targetAccept) w (Nat.size st.dfs.pushVal + 1 + t) st stk K := by
  induction hn : st.dfs.pushVal using Nat.strong_induction_on generalizing st stk with
  | ind r ih =>
    have hnd : st.phase ≠ .haltReject ∧ st.phase ≠ .haltDone ∧ st.phase ≠ .scanBranch ∧
        st.phase ≠ .dfsGuessOr := by
      rcases hph with h | h <;> rw [h] <;> decide
    cases r with
    | zero =>
      have hc := hcont st.dfs.pushVal st.dfs.pushBit
      have h0 : (bitsOfNat st.dfs.pushVal).map some ++ stk = stk := by simp [hn, bitsOfNat]
      rw [h0] at hc
      exact scan_det_le M cSpace targetAccept w hnd (st' := { st with phase := .dfsStep })
        (stk' := stk)
        (by rcases hph with h | h <;>
          simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, h, hn])
        rfl hc (by simp)
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hsz : Nat.size (m + 1) = Nat.size ((m + 1) / 2) + 1 :=
        (Nat.size_div_two_add_one (Nat.succ_ne_zero m)).symm
      let st' : ScanState := { st with
        phase := .dfsPushBit
        dfs := { st.dfs with pushBit := decide ((m + 1) % 2 = 1), pushVal := (m + 1) / 2 } }
      refine scan_det_le M cSpace targetAccept w hnd (st' := st')
        (by rcases hph with h | h <;>
          simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, h, hn, st'])
        (rfl : applySafeStackOp _ stk = some (decide ((m + 1) % 2 = 1)) :: stk)
        (ih ((m + 1) / 2) hlt st' (some (decide ((m + 1) % 2 = 1)) :: stk) (Or.inr rfl)
          (fun pv pb => ?_) rfl) (by omega)
      have hlist : (bitsOfNat ((m + 1) / 2)).map some ++
          (some (decide ((m + 1) % 2 = 1)) :: stk) =
          (bitsOfNat (m + 1)).map some ++ stk := by
        rw [bitsOfNat_succ, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
      rw [hlist]
      simpa [st', hn] using hcont pv pb

private theorem popDone_step (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsPopDone)
    (hcont : RunsTo (mach M cSpace targetAccept) w t { st with phase := .dfsStep } stk K) :
    RunsTo (mach M cSpace targetAccept) w (t + 1) st stk K :=
  scan_det_le M cSpace targetAccept w (by rw [hph]; decide)
    (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph]) rfl hcont

private theorem popBits_lift (bs : List Bool) (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsPopBit)
    (hcont : ∀ pa,
      RunsTo (mach M cSpace targetAccept) w t
        { st with phase := .dfsStep, dfs := { st.dfs with
            dfsCur := bs.foldl (fun a b => 2 * a + b.toNat) st.dfs.popAcc, popAcc := pa } }
        stk K) :
    RunsTo (mach M cSpace targetAccept) w (bs.length + 2 + t) st (bs.map some ++ (none :: stk))
      K := by
  induction bs generalizing st with
  | nil =>
    let st1 : ScanState := { st with phase := .dfsPopDone, dfs := { st.dfs with dfsCur :=
      st.dfs.popAcc } }
    exact scan_det_le M cSpace targetAccept w (by rw [hph]; decide) (st' := st1)
      (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, st1]) rfl
      (popDone_step M cSpace targetAccept w st1 stk rfl (by simpa [st1] using hcont st.dfs.popAcc))
      (by simp only [List.length_nil]; omega)
  | cons b bs ih =>
    let st' : ScanState :=
      { st with phase := .dfsPopBit, dfs := { st.dfs with popAcc := 2 * st.dfs.popAcc + b.toNat } }
    exact scan_det_le M cSpace targetAccept w (by rw [hph]; decide) (st' := st')
      (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, st']) rfl
      (ih st' rfl fun pa => by simpa [st', List.foldl_cons] using hcont pa)
      (by simp only [List.length_cons]; omega)

private theorem popNat_from_leaf_lift (r : ℕ) (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsStep) (hcur : st.dfs.dfsCur = 0)
    (hcont : ∀ pa,
      RunsTo (mach M cSpace targetAccept) w t
        { st with dfs := { st.dfs with dfsCur := r, popAcc := pa } } stk K) :
    RunsTo (mach M cSpace targetAccept) w (Nat.size r + 2 + t) st (pushEncodedNat r stk) K := by
  have hnd : st.phase ≠ .haltReject ∧ st.phase ≠ .haltDone ∧ st.phase ≠ .scanBranch ∧
      st.phase ≠ .dfsGuessOr := by rw [hph]; decide
  have htag0 : gateKindTag st.cfg.surfCount st.cfg.rounds st.dfs.dfsCur = 0 := by
    simp [hcur, gateKindTag]
  have hlen := bitsOfNat_length r
  have hfold := foldl_bitsOfNat r
  cases hbits : bitsOfNat r with
  | nil =>
    have hr0 : r = 0 := by rw [← hfold, hbits]; rfl
    subst hr0
    let st1 : ScanState := { st with phase := .dfsPopDone, dfs := { st.dfs with dfsCur := 0 } }
    exact scan_det_le M cSpace targetAccept w hnd (st' := st1)
      (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, htag0,
        pushEncodedNat, bitsOfNat, st1])
      (by simp [pushEncodedNat, bitsOfNat, st1, mach, scanMachine, scanStackOp, applySafeStackOp])
      (popDone_step M cSpace targetAccept w st1 stk rfl
        (by simpa [st1, hph] using hcont st.dfs.popAcc))
      (by simp only [Nat.size_zero]; omega)
  | cons b bs =>
    have hsz : Nat.size r = bs.length + 1 := by rw [← hlen, hbits, List.length_cons]
    let st1 : ScanState := { st with phase := .dfsPopBit, dfs := { st.dfs with popAcc := b.toNat } }
    have hpushEq : pushEncodedNat r stk = some b :: (bs.map some ++ (none :: stk)) := by
      simp [pushEncodedNat, hbits]
    refine scan_det_le M cSpace targetAccept w hnd (st' := st1)
      (by rw [hpushEq]; simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase,
        hph, htag0, st1])
      (by rw [hpushEq]; rfl)
      (popBits_lift M cSpace targetAccept w bs st1 stk (t := t) rfl fun pa => ?_) (by omega)
    have hval : bs.foldl (fun a x => 2 * a + x.toNat) b.toNat = r := by
      have := hfold
      rw [hbits] at this
      simpa [List.foldl_cons] using this
    simpa [st1, hval, hph] using hcont pa

private theorem guessOr_lift (rem : ℕ) (st : ScanState) (stk : List BitStackSym)
    {t : ℕ} {K : ℕ → ℕ}
    (hph : st.phase = .dfsGuessOr) (hrem : st.dfs.guessRem = rem)
    (hcont : ∀ v < 2 ^ rem,
      RunsTo (mach M cSpace targetAccept) w t
        { st with dfs := { st.dfs with guessRem := 0, guessVal := st.dfs.guessVal * 2 ^ rem + v } }
        stk (K v)) :
    RunsTo (mach M cSpace targetAccept) w (rem + t) st stk (∑ v ∈ Finset.range (2 ^ rem), K v) := by
  induction rem generalizing st K with
  | zero =>
    simp only [zero_add, pow_zero, Finset.sum_range_one]
    have hst : ({ st with dfs := { st.dfs with
        guessRem := 0, guessVal := st.dfs.guessVal * 2 ^ 0 + 0 } } : ScanState) = st := by
      cases st with
      | mk c p r o sc d =>
        cases d
        simp only [pow_zero, mul_one, add_zero] at hrem ⊢
        simp [hrem]
    exact hst ▸ hcont 0 (by decide)
  | succ rem ih =>
    have hstep (b : Bool) :
        (mach M cSpace targetAccept).stepState w st stk b =
          { st with dfs := { st.dfs with
              guessVal := 2 * st.dfs.guessVal + b.toNat, guessRem := rem } } := by
      simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hrem]
    have hstk (b : Bool) : applySafeStackOp ((mach M cSpace targetAccept).stackOp
        { st with dfs := { st.dfs with
            guessVal := 2 * st.dfs.guessVal + b.toNat, guessRem := rem } }) stk = stk := by
      simp [mach, scanMachine, scanStackOp, hph, applySafeStackOp]
    have hbranch (b : Bool) :
        RunsTo (mach M cSpace targetAccept) w (rem + t)
          { st with dfs := { st.dfs with
              guessVal := 2 * st.dfs.guessVal + b.toNat, guessRem := rem } }
          stk (∑ v ∈ Finset.range (2 ^ rem), K (b.toNat * 2 ^ rem + v)) :=
      ih _ hph rfl fun v hv => by
        have hlt : b.toNat * 2 ^ rem + v < 2 ^ (rem + 1) := by
          rw [pow_succ, mul_two]
          cases b <;> simp <;> omega
        have heq : (2 * st.dfs.guessVal + b.toNat) * 2 ^ rem + v =
            st.dfs.guessVal * 2 ^ (rem + 1) + (b.toNat * 2 ^ rem + v) := by
          rw [pow_succ]
          ring
        simpa [heq] using hcont (b.toNat * 2 ^ rem + v) hlt
    exact (RunsTo.branch
      (by simp [mach, scanMachine, scanHalted, hph])
      (by simp [mach, scanMachine, scanBranches, hph, hrem])
      (hstep false) (hstk false) (hbranch false)
      (hstep true) (hstk true) (hbranch true)).mono_eq (by omega)
      (by simp [pow_succ, mul_two, Finset.sum_range_add])

/-- Per-layer DFS time upper bound (linear in `2 ^ layer * gateBits`). -/
private def dfsTime (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => (bits + 5) + 2 * dfsTime bits L + (bits + 5)

private theorem dfsTime_mono (bits : ℕ) {a b : ℕ} (hab : a ≤ b) :
    dfsTime bits a ≤ dfsTime bits b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [dfsTime]; omega)

private theorem dfsTime_le (bits L : ℕ) : dfsTime bits L ≤ 2 ^ (L + 1) * (2 * bits + 10) := by
  have haux : ∀ n, dfsTime bits n + (2 * bits + 10) ≤ 2 ^ n * (2 * bits + 10) := by
    intro n
    induction n with
    | zero => simp [dfsTime]
    | succ n ih =>
      simp only [dfsTime, pow_succ]
      nlinarith
  have h1 := haux L
  have h2 : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ L)
  nlinarith

/-- Continuation-passing DFS theorem: from any gate `cur` at layer `L` with arbitrary stack `stk`,
if reaching the true leaf `0` with stack `stk` and accumulated weight `st.dfs.dfsW + t.weight wt`
(for any proof tree `t : ProofTree C_w cur`) halts in `T_k` steps with count `K d0.dfsW`, then
starting at `cur` halts in `dfsTime gateBits L + T_k` steps and sums `K (dfsW + t.weight wt)` over
every `t : ProofTree C_w cur`. -/
private theorem dfs_lift {seed : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w) :
    ∀ (L : ℕ) (cur : Fin (N_w M cSpace At Dt w)),
      (C_w M cSpace At Dt w).layer cur = L →
      ∀ (st : ScanState) (stk : List BitStackSym) (T_k : ℕ) (K : ℕ → ℕ),
        st.cfg = cfg_w M cSpace At Dt w →
        st.outer.seed = seed →
        st.phase = .dfsStep →
        st.dfs.dfsCur = cur.val →
        (∀ (t : ProofTree (C_w M cSpace At Dt w) cur) (d0 : DfsState),
          d0.dfsCur = 0 →
          d0.dfsW = st.dfs.dfsW + t.weight (wt_w M cSpace At Dt w seed hseed) →
          RunsTo (mach M cSpace targetAccept) w T_k { st with dfs := d0 } stk (K d0.dfsW)) →
        letI : Fintype (ProofTree (C_w M cSpace At Dt w) cur) := Fintype.ofFinite _
        RunsTo (mach M cSpace targetAccept) w (dfsTime (cfg_w M cSpace At Dt w).gateBits L + T_k)
          st stk (∑ t : ProofTree (C_w M cSpace At Dt w) cur,
            K (st.dfs.dfsW + t.weight (wt_w M cSpace At Dt w seed hseed))) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro cur hL st stk T_k K hcfg hsd hph hcur hleaf
    classical
    let C := C_w M cSpace At Dt w
    let wt := wt_w M cSpace At Dt w seed hseed
    let bits := (cfg_w M cSpace At Dt w).gateBits
    let _ : Fintype (ProofTree C cur) := Fintype.ofFinite _
    have hnd : st.phase ≠ .haltReject ∧ st.phase ≠ .haltDone ∧ st.phase ≠ .scanBranch ∧
        st.phase ≠ .dfsGuessOr := by rw [hph]; decide
    have hwEq : evalGateWeight (cfg_w M cSpace At Dt w) seed cur.val = wt cur :=
      evalGateWeight_eq_wt M cSpace At Dt w hseed cur
    have hgk := gateKind_C_w M cSpace At Dt w cur
    change match C.kind cur with | _ => _ at hgk
    match hk : C.kind cur with
    | .leaf false =>
      rw [hk] at hgk
      exact hgk.elim
    | .leaf true =>
      have hL0 : L = 0 := hL.symm.trans ((C_w_inNormalForm M cSpace At Dt w).layer_zero_of_leaf hk)
      subst hL0
      have hcur0 : cur.val = 0 := by
        have hl0 : C.layer cur = 0 := hL
        rw [← (balancedGateEquivFin _ _).apply_symm_apply cur] at hl0 ⊢
        generalize (balancedGateEquivFin _ _).symm cur = bg at hl0 ⊢
        simp only [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex_layer,
          balancedCircuit] at hl0
        cases bg <;> simp only [BalancedGate.layer] at hl0
        · exact balancedGateEquivFin_leafTrue _ _
        all_goals omega
      have huniq : (Finset.univ : Finset (ProofTree C cur)) = {ProofTree.leaf hk} := by
        ext t
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        cases t with
        | leaf _ => rfl
        | andUnary h _ | andBinary h _ _ | orChoice h _ _ => cases hk.symm.trans h
      have hrun := hleaf (ProofTree.leaf hk) st.dfs (hcur.trans hcur0)
        (by simp [ProofTree.weight, wt_leaf_zero M cSpace At Dt w hseed cur true hk])
      exact hrun.mono_eq (by simp [dfsTime])
        (by rw [huniq, Finset.sum_singleton]
            simp [ProofTree.weight, wt_leaf_zero M cSpace At Dt w hseed cur true hk])
    | .and (.unary c) =>
      rw [hk] at hgk
      obtain ⟨htag1, hc1⟩ := hgk
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨C.layer c, (hL ▸ C.layer_andUnary hk).symm⟩
      let st1 : ScanState := { st with dfs := { st.dfs with
        dfsCur := c.val, dfsW := st.dfs.dfsW + wt cur } }
      have hsub := ih L' (Nat.lt_succ_self L') c
        (by have := C.layer_andUnary hk; dsimp only [C] at this hL ⊢; omega) st1 stk
        T_k K hcfg hsd hph rfl fun sub d0 hd0 hw0 =>
          hleaf (ProofTree.andUnary hk sub) d0 hd0 (by
            simpa [st1, ProofTree.weight, Nat.add_assoc] using hw0)
      have h1 := scan_det_le M cSpace targetAccept w hnd (st' := st1) (stk := stk) (stk' := stk)
        (t' := dfsTime bits (L' + 1) + T_k)
        (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hcfg,
          hsd, hcur, cfg_w_fields, htag1, hc1, hwEq, st1])
        (by simp [st1, mach, scanMachine, scanStackOp, hph, applySafeStackOp])
        hsub (by simp only [dfsTime, bits]; omega)
      let _ : Fintype (ProofTree C c) := Fintype.ofFinite _
      let e : ProofTree C c ≃ ProofTree C cur :=
        { toFun := ProofTree.andUnary hk
          invFun := fun
            | @ProofTree.andUnary _ _ _ _ h sub => by cases h.symm.trans hk; exact sub
            | .leaf h | .andBinary h _ _ | .orChoice h _ _ => (by cases hk.symm.trans h)
          left_inv := fun _ => rfl
          right_inv := fun
            | @ProofTree.andUnary _ _ _ _ h _ => by cases hk.symm.trans h; rfl
            | .leaf h | .andBinary h _ _ | .orChoice h _ _ => (by cases hk.symm.trans h) }
      exact h1.mono_eq le_rfl (by
        rw [← Equiv.sum_comp e]
        exact Finset.sum_congr rfl fun sub _ => by
          simp [e, st1, ProofTree.weight, wt, Nat.add_assoc])
    | .and (.binary l r) =>
      rw [hk] at hgk
      obtain ⟨htag2, hc1, hc2⟩ := hgk
      have hlr := C.layer_andBinary hk
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨C.layer l, (hL ▸ hlr.1).symm⟩
      let _ : Fintype (ProofTree C l) := Fintype.ofFinite _
      let _ : Fintype (ProofTree C r) := Fintype.ofFinite _
      let stPush : ScanState := { st with
        phase := .dfsPushDelim
        dfs := { st.dfs with dfsCur := l.val, dfsW := st.dfs.dfsW + wt cur, pushVal := r.val } }
      let T_r := Nat.size r.val + 2 + (dfsTime bits L' + T_k)
      let K_r : ℕ → ℕ := fun wAcc => ∑ tr : ProofTree C r, K (wAcc + tr.weight wt)
      have hpush := pushNat_lift M cSpace targetAccept w stPush (none :: stk) (Or.inl rfl)
        (t := dfsTime bits L' + T_r)
        (K := ∑ tl : ProofTree C l, K_r (st.dfs.dfsW + wt cur + tl.weight wt)) fun pv pb => by
          refine ih L' (Nat.lt_succ_self L') l (by dsimp only [C] at hlr hL ⊢; omega)
            { stPush with phase := .dfsStep, dfs := { stPush.dfs with pushVal := pv, pushBit :=
              pb } }
            (pushEncodedNat r.val stk) T_r K_r hcfg hsd rfl rfl fun tl d0 hd0 hw0 => ?_
          refine popNat_from_leaf_lift M cSpace targetAccept w r.val
            { stPush with phase := .dfsStep, dfs := d0 } stk rfl hd0 fun pa => ?_
          refine ih L' (Nat.lt_succ_self L') r (by dsimp only [C] at hlr hL ⊢; omega)
            { stPush with phase := .dfsStep, dfs := { d0 with dfsCur := r.val, popAcc := pa } }
            stk T_k K hcfg hsd rfl rfl fun tr d0' hd0' hw0' => ?_
          have hstEq : ({ stPush with phase := .dfsStep, dfs := d0' } : ScanState) =
              { st with dfs := d0' } := by
            cases st
            simp only [stPush] at *
            simp [hph]
          have hres' := hleaf (ProofTree.andBinary hk tl tr) d0' hd0' (by
            have h1 : d0.dfsW = st.dfs.dfsW + wt cur + tl.weight wt := by simpa [stPush] using hw0
            have h2 : d0'.dfsW = d0.dfsW + tr.weight wt := by simpa using hw0'
            simp [ProofTree.weight, h1, h2, wt, Nat.add_assoc])
          simpa [hstEq] using hres'
      have hrSz : Nat.size r.val ≤ bits := Nat.size_le_size r.isLt.le
      have h1 := scan_det_le M cSpace targetAccept w hnd (st' := stPush) (stk' := none :: stk)
        (t' := dfsTime bits (L' + 1) + T_k)
        (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hcfg,
          hsd, hcur, cfg_w_fields, htag2, hc1, hc2, hwEq, stPush])
        rfl hpush (by dsimp only [stPush, dfsTime, T_r, bits] at hrSz ⊢; omega)
      let e : ProofTree C l × ProofTree C r ≃ ProofTree C cur :=
        { toFun := fun p => ProofTree.andBinary hk p.1 p.2
          invFun := fun
            | @ProofTree.andBinary _ _ _ _ _ h tl tr => by cases h.symm.trans hk; exact (tl, tr)
            | .leaf h | .andUnary h _ | .orChoice h _ _ => (by cases hk.symm.trans h)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun
            | @ProofTree.andBinary _ _ _ _ _ h _ _ => by cases hk.symm.trans h; rfl
            | .leaf h | .andUnary h _ | .orChoice h _ _ => (by cases hk.symm.trans h) }
      exact h1.mono_eq le_rfl (by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun tl _ => Finset.sum_congr rfl fun tr _ => by
          simp [e, ProofTree.weight, wt, Nat.add_assoc])
    | .or =>
      rw [hk] at hgk
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := by
        have hpos := (C_w_inNormalForm M cSpace At Dt w).pos_even_of_or hk
        exact ⟨L - 1, by omega⟩
      let stGuess : ScanState := { st with
        phase := .dfsGuessOr, dfs := { st.dfs with guessRem := bits, guessVal := 0 } }
      let T_after := dfsTime bits L' + T_k + 3
      let K_cand : ℕ → ℕ := fun v =>
        if hv : v < N_w M cSpace At Dt w then
          if C.orChild cur ⟨v, hv⟩ then
            letI : Fintype (ProofTree C ⟨v, hv⟩) := Fintype.ofFinite _
            ∑ sub : ProofTree C ⟨v, hv⟩, K (st.dfs.dfsW + sub.weight wt)
          else 0
        else 0
      have hguess := guessOr_lift M cSpace targetAccept w bits stGuess stk (t := T_after)
        (K := K_cand) rfl rfl fun v hv => by
          simp only [stGuess, zero_mul, zero_add]
          let st0 : ScanState := { stGuess with dfs := { stGuess.dfs with
            guessRem := 0, guessVal := v } }
          by_cases hvN : v < N_w M cSpace At Dt w
          · let stQ1 : ScanState := { st0 with phase := .dfsOrQ1 }
            let b1 := (w[orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
              (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w) cur.val]?).getD false
            let stQ2 : ScanState := { stQ1 with phase := .dfsOrQ2, dfs := { stQ1.dfs with qBit1 :=
              b1 } }
            have horEq := orChildBool_query_eq M cSpace At Dt w cur ⟨v, hvN⟩
            let stC : ScanState := { stQ2 with phase := .dfsStep, dfs :=
              { stQ2.dfs with dfsCur := v } }
            let stR : ScanState := { stQ2 with phase := .haltReject }
            refine RunsTo.det rfl rfl (s' := stQ1)
              (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, st0,
                stGuess, stQ1, hcfg, cfg_w_fields, hvN]) (rfl : applySafeStackOp _ stk = stk)
              (scan_det_le M cSpace targetAccept w (by simp [stQ1]) (st' := stQ2) (stk' := stk)
                (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase,
                  scanQuery, stQ1, st0, stGuess, stQ2, hcfg, hcur, cfg_w_fields, b1])
                rfl
                (scan_det_le M cSpace targetAccept w (by simp [stQ2])
                  (st' := if C.orChild cur ⟨v, hvN⟩ then stC else stR) (stk' := stk)
                  (by simp only [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase,
                        scanQuery, stQ2, stQ1, st0, stGuess, hcfg, hcur, cfg_w_fields,
                        reduceCtorEq, ↓reduceIte]
                      have horEq' : orChildBool M.withEmptyStackHalt (S_w M cSpace w) (R_w At Dt w)
                          w.length (cSpace * (Nat.log2 w.length + 1)) cur.val v b1
                          ((w[orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
                            (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w)
                            cur.val]?).getD false) = decide (C.orChild cur ⟨v, hvN⟩) := horEq
                      rw [horEq']
                      by_cases hch : C.orChild cur ⟨v, hvN⟩ <;>
                        simp [stC, stR, stQ2, stQ1, st0, stGuess, hch, hcfg, hcur])
                  (by split_ifs <;> rfl) ?_))
            by_cases hch : C.orChild cur ⟨v, hvN⟩
            · simp only [hch, ↓reduceIte]
              have hvL : C.layer ⟨v, hvN⟩ = L' := by
                have h1 := C.layer_orChild hk hch
                dsimp only [C] at h1 hL ⊢
                omega
              have hsub := ih L' (Nat.lt_succ_self L') ⟨v, hvN⟩ hvL stC stk T_k K hcfg hsd rfl rfl
                fun sub d0 hd0' hw0' => by
                  have hstEq : ({ stC with dfs := d0 } : ScanState) = { st with dfs := d0 } := by
                    cases st
                    simp only [stC, stQ2, stQ1, st0, stGuess] at *
                    simp [hph]
                  have hres' := hleaf (ProofTree.orChoice hk hch sub) d0 hd0' (by
                    simpa [stC, stQ2, stQ1, st0, stGuess, ProofTree.weight, wt,
                      wt_or_zero M cSpace At Dt w hseed cur hk] using hw0')
                  simpa [hstEq] using hres'
              simpa [K_cand, hvN, hch, stC, stQ2, stQ1, st0, stGuess] using hsub
            · simp only [hch, ↓reduceIte]
              simpa only [K_cand, hvN, hch, ↓reduceDIte, ↓reduceIte] using
                haltReject_run M cSpace targetAccept w (dfsTime bits L' + T_k) stR stk rfl
          · let stR : ScanState := { st0 with phase := .haltReject }
            refine RunsTo.det rfl rfl (s' := stR)
              (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, st0,
                stGuess, stR, hcfg, cfg_w_fields, hvN]) (rfl : applySafeStackOp _ stk = stk) ?_
            simpa only [K_cand, hvN, ↓reduceDIte] using
              haltReject_run M cSpace targetAccept w (dfsTime bits L' + T_k + 2) stR stk rfl
      have h1 := scan_det_le M cSpace targetAccept w hnd (st' := stGuess) (stk' := stk)
        (t' := dfsTime bits (L' + 1) + T_k)
        (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hcfg,
          hcur, cfg_w_fields, hgk, bits, stGuess])
        rfl hguess (by dsimp only [dfsTime, T_after, bits]; omega)
      refine h1.mono_eq le_rfl ?_
      have hNlt : N_w M cSpace At Dt w < 2 ^ bits := Nat.lt_size_self _
      have hsumFin : ∑ v ∈ Finset.range (2 ^ bits), K_cand v =
          ∑ c : Fin (N_w M cSpace At Dt w),
            if C.orChild cur c then
              letI : Fintype (ProofTree C c) := Fintype.ofFinite _
              ∑ sub : ProofTree C c, K (st.dfs.dfsW + sub.weight wt)
            else 0 := by
        rw [← Finset.sum_subset (Finset.range_mono hNlt.le) (fun v _ hnot => by
          have hge : ¬(v < N_w M cSpace At Dt w) := by simpa [Finset.mem_range] using hnot
          simp [K_cand, hge]), ← Fin.sum_univ_eq_sum_range (fun v => K_cand v)]
        exact Finset.sum_congr rfl fun c _ => by simp [K_cand, c.isLt]
      rw [hsumFin]
      let _ : ∀ c : {c : Fin (N_w M cSpace At Dt w) // C.orChild cur c},
          Fintype (ProofTree C c.val) :=
        fun _ => Fintype.ofFinite _
      let e : (Σ c : {c : Fin (N_w M cSpace At Dt w) // C.orChild cur c}, ProofTree C c.val) ≃
          ProofTree C cur :=
        { toFun := fun ⟨c, sub⟩ => ProofTree.orChoice hk c.property sub
          invFun := fun
            | .orChoice (c := c) _ hch sub => ⟨⟨c, hch⟩, sub⟩
            | .leaf h | .andUnary h _ | .andBinary h _ _ => (by cases hk.symm.trans h)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun
            | .orChoice _ _ _ => rfl
            | .leaf h | .andUnary h _ | .andBinary h _ _ => (by cases hk.symm.trans h) }
      rw [← Equiv.sum_comp e, Fintype.sum_sigma, ← Finset.sum_filter,
        ← Finset.sum_subtype_eq_sum_filter]
      refine Finset.sum_congr (by ext x; simp) fun c _ => Finset.sum_congr rfl fun sub _ => ?_
      simp [e, ProofTree.weight, wt, wt_or_zero M cSpace At Dt w hseed cur hk]

/-! ### Double-counting OR-gate scan correctness (`scanOr_exact`) -/

theorem list_drop_finRange_eq {N k : ℕ} (hk : k < N) :
    (List.finRange N).drop k = ⟨k, hk⟩ :: (List.finRange N).drop (k + 1) := by
  have hlen : k < (List.finRange N).length := by simpa using hk
  rw [List.drop_eq_getElem_cons hlen]
  simp

private noncomputable abbrev scanOneCandTime (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) (w : List Bool) : ℕ :=
  dfsTime (cfg_w M cSpace At Dt w).gateBits (2 * R_w At Dt w + 3) + 6

private noncomputable abbrev scanTotalTime (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) (w : List Bool) : ℕ :=
  N_w M cSpace At Dt w * scanOneCandTime M cSpace At Dt w + 2

/-- Core backward induction for `.scanGate`: given a prefix `(seenCount, seenSum, res0)` coming from
some partial transcript `pre` on `< j` (so any extension matching `layerSummary m` must equal the
unique `τ*`), running from `candU = j` halts in `(N - j) * scanOneCandTime + 2 + T_ret` steps and
contributes `K_ret` iff `pre` agrees with `τ*` on `< j`. -/
private theorem scanGate_lift {seed m : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    (hm : m ≤ R_w At Dt w + 1)
    (hiso : (C_w M cSpace At Dt w).IsMinIsolatingUpTo (wt_w M cSpace At Dt w seed hseed)
      (2 * m + 1))
    (targetOr : Fin (N_w M cSpace At Dt w))
    (τStar : ScanLayerTranscript (C_w M cSpace At Dt w) m)
    (hτStar : τStar.summary (C_w M cSpace At Dt w) (wt_w M cSpace At Dt w seed hseed) =
      (C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m)
    (hτUniq : ∀ τ : ScanLayerTranscript (C_w M cSpace At Dt w) m,
      τ.summary (C_w M cSpace At Dt w) (wt_w M cSpace At Dt w seed hseed) =
        (C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m → τ = τStar)
    {T_ret K_ret : ℕ} :
    ∀ (d j : ℕ), j + d = N_w M cSpace At Dt w →
      ∀ (st : ScanState)
        (pre : (u : Fin (N_w M cSpace At Dt w)) → Option (ProofTree (C_w M cSpace At Dt w) u)),
        (∀ u : Fin (N_w M cSpace At Dt w), u.val < j →
          (C_w M cSpace At Dt w).layer u ≠ 2 * m + 1 → pre u = none) →
        LayerCtx M cSpace At Dt w hseed m st →
        st.phase = .scanGate →
        st.scan.targetOr = targetOr.val →
        st.scan.candU = j →
        st.scan.seenCount = (((List.finRange (N_w M cSpace At Dt w)).take j).map fun u =>
          if (pre u).isSome then 1 else 0).sum →
        st.scan.seenSum = (((List.finRange (N_w M cSpace At Dt w)).take j).map fun u =>
          (pre u).elim 0 (ProofTree.weight (wt_w M cSpace At Dt w seed hseed))).sum →
        (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) =
          scanOrFold (((List.finRange (N_w M cSpace At Dt w)).take j).map fun u =>
            if (C_w M cSpace At Dt w).orChild targetOr u then
              (pre u).map (ProofTree.weight (wt_w M cSpace At Dt w seed hseed))
            else none) →
        (∀ (dFin : DfsState),
          let resStar := scanOrFold ((List.finRange (N_w M cSpace At Dt w)).map fun u =>
            if (C_w M cSpace At Dt w).orChild targetOr u then
              (τStar.choice u).map (ProofTree.weight (wt_w M cSpace At Dt w seed hseed))
            else none)
          RunsTo (mach M cSpace targetAccept) w T_ret
            (mkScanRet (N_w M cSpace At Dt w) st resStar dFin) [] K_ret) →
        RunsTo (mach M cSpace targetAccept) w
          (d * scanOneCandTime M cSpace At Dt w + 2 + T_ret) st []
          (if (∀ u : Fin (N_w M cSpace At Dt w), u.val < j → pre u = τStar.choice u)
            then K_ret else 0) := by
  let C := C_w M cSpace At Dt w
  let wt := wt_w M cSpace At Dt w seed hseed
  intro d
  induction d with
  | zero =>
    intro j hjd st pre hpreNone hctx hph htgt hU hSC hSS hRes hRet
    have hjN : j = N_w M cSpace At Dt w := by omega
    subst hjN
    let τ : ScanLayerTranscript C m := ⟨pre, fun u hne => hpreNone u u.isLt hne⟩
    have htake : (List.finRange (N_w M cSpace At Dt w)).take (N_w M cSpace At Dt w) =
        List.finRange (N_w M cSpace At Dt w) := List.take_of_length_le (by simp)
    have hτCount : st.scan.seenCount = (τ.summary C wt).count := by
      rw [hSC, htake, finRange_map_sum]
      simp only [ScanLayerTranscript.summary, Finset.card_filter, τ]
    have hτSum : st.scan.seenSum = (τ.summary C wt).sum := by
      rw [hSS, htake, finRange_map_sum]
      unfold ScanLayerTranscript.summary
      dsimp only [τ]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases pre u <;> rfl
    have hmatchIff : (st.scan.seenCount = st.outer.curCount ∧ st.scan.seenSum = st.outer.curSum) ↔
        ∀ u : Fin (N_w M cSpace At Dt w),
          u.val < N_w M cSpace At Dt w → pre u = τStar.choice u := by
      rw [hτCount, hτSum, hctx.curCount_eq, hctx.curSum_eq]
      constructor
      · rintro ⟨hc, hs⟩ u _
        have hsumEq : τ.summary C wt = C.layerSummary wt m := by
          cases h1 : τ.summary C wt
          cases h2 : C.layerSummary wt m
          rw [h1, h2] at hc hs
          simp only at hc hs
          simp [hc, hs]
        exact congrArg (fun x => x.choice u) (hτUniq τ hsumEq)
      · intro hall
        have hτEq : τ = τStar := ScanLayerTranscript.ext fun u => hall u u.isLt
        rw [hτEq, hτStar]
        exact ⟨rfl, rfl⟩
    have hnd : st.phase ≠ .haltReject ∧ st.phase ≠ .haltDone ∧ st.phase ≠ .scanBranch ∧
        st.phase ≠ .dfsGuessOr := by rw [hph]; decide
    by_cases hgood : ∀ u : Fin (N_w M cSpace At Dt w), u.val < N_w M cSpace At Dt w →
        pre u = τStar.choice u
    · have hcond : st.scan.seenCount = st.outer.curCount ∧ st.scan.seenSum = st.outer.curSum :=
        hmatchIff.mpr hgood
      have hτEq : τ = τStar := ScanLayerTranscript.ext fun u => hgood u u.isLt
      let resStar := scanOrFold ((List.finRange (N_w M cSpace At Dt w)).map fun u =>
        if C.orChild targetOr u then (τStar.choice u).map (ProofTree.weight wt) else none)
      have hresStar : (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) = resStar := by
        rw [hRes, htake]
        have hpreEq : pre = τStar.choice := congrArg ScanLayerTranscript.choice hτEq
        simp [resStar, hpreEq, C, wt]
      have hstEq : ({ st with phase := .scanReturn } : ScanState) =
          mkScanRet (N_w M cSpace At Dt w) st resStar st.dfs := by
        cases st with
        | mk c p r o sc df =>
          cases sc
          simp only [mkScanRet, ScanState.mk.injEq, ScanAcc.mk.injEq, true_and,
            and_true] at hU hcond hresStar ⊢
          exact ⟨hU, hcond.1, hcond.2, congrArg ScanOrResult.found hresStar,
            congrArg ScanOrResult.minW hresStar, congrArg ScanOrResult.tie hresStar⟩
      have hret := hRet st.dfs
      dsimp only at hret
      rw [← hstEq] at hret
      refine (scan_det_le M cSpace targetAccept w hnd (st' := { st with phase := .scanReturn })
        (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph,
          hctx.cfg_eq, cfg_w_fields, hU, hcond]) rfl hret (by omega)).mono_eq le_rfl
        (by simp only [eq_true hgood, ↓reduceIte])
    · have hncond : ¬(st.scan.seenCount = st.outer.curCount ∧ st.scan.seenSum = st.outer.curSum) :=
        mt hmatchIff.mp hgood
      refine (scan_det_le M cSpace targetAccept w hnd (st' := { st with phase := .haltReject })
        (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph,
          hctx.cfg_eq, cfg_w_fields, hU, hncond]) rfl
        (haltReject_run M cSpace targetAccept w (T_ret + 1) _ [] rfl) (by omega)).mono_eq
        le_rfl (by simp only [hgood, ↓reduceIte])
  | succ d ih =>
    intro j hjd st pre hpreNone hctx hph htgt hU hSC hSS hRes hRet
    have hjLt : j < N_w M cSpace At Dt w := by omega
    let uJ : Fin (N_w M cSpace At Dt w) := ⟨j, hjLt⟩
    let extPre (val : Option (ProofTree C uJ)) (u : Fin (N_w M cSpace At Dt w)) :
        Option (ProofTree C u) :=
      if h : u = uJ then h ▸ val else pre u
    have hmap_ext {β : Type} (f : (u : Fin (N_w M cSpace At Dt w)) → Option (ProofTree C u) → β)
        (val : Option (ProofTree C uJ)) :
        ((List.finRange (N_w M cSpace At Dt w)).take (j + 1)).map (fun u => f u (extPre val u)) =
          ((List.finRange (N_w M cSpace At Dt w)).take j).map (fun u => f u (pre u)) ++
            [f uJ val] := by
      rw [List.take_succ_finRange hjLt, List.map_append, List.map_singleton]
      have hne : ∀ u ∈ (List.finRange (N_w M cSpace At Dt w)).take j, u ≠ uJ := by
        intro u hu hEq
        subst hEq
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hu
        have hiJ : i < j := by simp only [List.length_take, List.length_finRange] at hi; omega
        have : i = j := by
          have := congrArg Fin.val hget
          simpa [List.getElem_take, hiJ, uJ] using this
        omega
      congr 1
      · exact List.map_congr_left fun u hu => by simp [extPre, hne u hu]
      · change [f uJ (extPre val uJ)] = [f uJ val]
        simp only [extPre, ↓reduceDIte]
    have hnd : st.phase ≠ .haltReject ∧ st.phase ≠ .haltDone ∧ st.phase ≠ .scanBranch ∧
        st.phase ≠ .dfsGuessOr := by rw [hph]; decide
    have hlayEq : gateLayer (S_w M cSpace w) (R_w At Dt w) j = C.layer uJ := gateLayer_eq uJ
    have hRetShift (st' : ScanState) (h1 : st'.cfg = st.cfg)
        (h2 : st'.resultAccept = st.resultAccept) (h3 : st'.outer = st.outer)
        (h4 : st'.scan.targetOr = st.scan.targetOr) (h5 : st'.scan.scanSlot = st.scan.scanSlot)
        (dFin : DfsState) :
        let resStar := scanOrFold ((List.finRange (N_w M cSpace At Dt w)).map fun u =>
          if C.orChild targetOr u then (τStar.choice u).map (ProofTree.weight wt) else none)
        RunsTo (mach M cSpace targetAccept) w T_ret
          (mkScanRet (N_w M cSpace At Dt w) st' resStar dFin) [] K_ret := by
      dsimp only
      have heq : ∀ res, mkScanRet (N_w M cSpace At Dt w) st' res dFin =
          mkScanRet (N_w M cSpace At Dt w) st res dFin := fun res => by
        cases st
        cases st'
        simp only [mkScanRet, ScanState.mk.injEq, ScanAcc.mk.injEq, true_and,
          and_true] at h1 h2 h3 h4 h5 ⊢
        exact ⟨h1, h2, h3, h4, h5, congrArg OuterState.curCount h3, congrArg OuterState.curSum h3⟩
      rw [heq]
      exact hRet dFin
    have hRunSkip :
        let stSkip : ScanState :=
          { st with phase := .scanGate, scan := { st.scan with candU := j + 1 } }
        RunsTo (mach M cSpace targetAccept) w (d * scanOneCandTime M cSpace At Dt w + 2 + T_ret)
          stSkip [] (if (∀ u : Fin (N_w M cSpace At Dt w), u.val < j + 1 →
            extPre none u = τStar.choice u) then K_ret else 0) := by
      intro stSkip
      exact ih (j + 1) (by omega) stSkip (extPre none)
        (fun u hu hne => by
          dsimp only [extPre]
          split_ifs with h1
          · subst h1; rfl
          · exact hpreNone u (by have := Fin.val_ne_of_ne h1; dsimp only [uJ] at this; omega) hne)
        hctx.of_eq rfl htgt rfl
        (by rw [hmap_ext (fun _ o => if o.isSome then 1 else 0), List.sum_append,
              List.sum_singleton]
            simp only [stSkip, hSC, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero])
        (by rw [hmap_ext (fun _ o => o.elim 0 (ProofTree.weight wt)), List.sum_append,
              List.sum_singleton]
            simp only [stSkip, hSS, Option.elim_none, add_zero, wt])
        (by rw [hmap_ext (fun u o => if C.orChild targetOr u then o.map (ProofTree.weight wt)
              else none)]
            simp only [scanOrFold, List.foldl_append, List.foldl_cons, List.foldl_nil,
              Option.map_none, ite_self, stSkip]
            exact hRes)
        (hRetShift stSkip rfl rfl rfl rfl rfl)
    have hiff_extNone (hτK : τStar.choice uJ = none) :
        (∀ u : Fin (N_w M cSpace At Dt w), u.val < j + 1 → extPre none u = τStar.choice u) ↔
          (∀ u : Fin (N_w M cSpace At Dt w), u.val < j → pre u = τStar.choice u) := by
      constructor
      · intro h u hu
        have hne : u ≠ uJ := fun heq => by subst heq; exact Nat.lt_irrefl _ hu
        simpa [extPre, hne] using h u (Nat.lt_succ_of_lt hu)
      · intro h u hu
        dsimp only [extPre]
        split_ifs with h1
        · subst h1; exact hτK.symm
        · exact h u (by have := Fin.val_ne_of_ne h1; dsimp only [uJ] at this; omega)
    by_cases hlay : C.layer uJ = 2 * m + 1
    · -- Layer matches: branch `false` (skip `uJ`) vs `true` (verify `uJ` via DFS).
      let stBr : ScanState := { st with phase := .scanBranch }
      let stSkip : ScanState :=
        { st with phase := .scanGate, scan := { st.scan with candU := j + 1 } }
      let stDfs : ScanState :=
        { st with phase := .dfsStep, dfs := { st.dfs with dfsCur := j, dfsW := 0 } }
      let T_afterDfs := (d * scanOneCandTime M cSpace At Dt w + 2 + T_ret) + 3
      let K_dfs : ℕ → ℕ := fun wAcc =>
        if (∀ u : Fin (N_w M cSpace At Dt w), u.val < j → pre u = τStar.choice u) ∧
           (∃ t : ProofTree C uJ, τStar.choice uJ = some t ∧ t.weight wt = wAcc) then K_ret else 0
      have huniqTree {t tStar : ProofTree C uJ} (hτK : τStar.choice uJ = some tStar)
          (hwt : t.weight wt = tStar.weight wt) : t = tStar := by
        have hevalK : C.Eval uJ := (C.eval_iff_nonempty_proofTree uJ).mpr ⟨t⟩
        obtain ⟨tStar', htStar', htStarW⟩ := (C.layerTranscript_choice_spec wt m hiso hτStar uJ).1
          ⟨hlay, hevalK⟩
        have htEq : tStar' = tStar := Option.some.inj (htStar'.symm.trans hτK)
        subst htEq
        obtain ⟨_, _, huniq0⟩ := hiso uJ (by dsimp only [C] at hlay; omega) hevalK
        exact (huniq0 t ((C.isMinOn_iff_weight_eq_minWeight wt hevalK t).mpr
          (hwt.trans htStarW))).trans
          (huniq0 tStar' ((C.isMinOn_iff_weight_eq_minWeight wt hevalK tStar').mpr htStarW)).symm
      have htreeMatch (t : ProofTree C uJ) :
          (∀ u : Fin (N_w M cSpace At Dt w), u.val < j + 1 →
            extPre (some t) u = τStar.choice u) ↔
            ((∀ u : Fin (N_w M cSpace At Dt w), u.val < j → pre u = τStar.choice u) ∧
              ∃ t' : ProofTree C uJ, τStar.choice uJ = some t' ∧ t'.weight wt = t.weight wt) := by
        constructor
        · intro hall
          refine ⟨fun u hu => by
            have hne : u ≠ uJ := fun heq => by subst heq; exact Nat.lt_irrefl _ hu
            simpa [extPre, hne] using hall u (Nat.lt_succ_of_lt hu), t, ?_, rfl⟩
          simpa [extPre] using (hall uJ (Nat.lt_succ_self j)).symm
        · rintro ⟨hpre, t', ht', hwt⟩
          have htt : t = t' := huniqTree ht' hwt.symm
          intro u hu
          dsimp only [extPre]
          split_ifs with h1
          · subst h1; simpa [htt] using ht'.symm
          · exact hpre u (by have := Fin.val_ne_of_ne h1; dsimp only [uJ] at this; omega)
      have hdfs := dfs_lift M cSpace At Dt targetAccept w hseed (2 * m + 1) uJ hlay stDfs []
        T_afterDfs K_dfs hctx.cfg_eq hctx.seed_eq rfl rfl fun t d0 hd0 hw0 => by
          have hwEq : d0.dfsW = t.weight wt := by simpa [stDfs] using hw0
          let stLeaf : ScanState := { stDfs with dfs := d0 }
          have htag0 : gateKindTag stLeaf.cfg.surfCount stLeaf.cfg.rounds stLeaf.dfs.dfsCur = 0 :=
            by simp [stLeaf, hd0, gateKindTag]
          let stOC1 : ScanState := { stLeaf with
            phase := .orCheck1
            scan := { st.scan with
              seenCount := st.scan.seenCount + 1, seenSum := st.scan.seenSum + d0.dfsW } }
          let b1 := (w[orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
            (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w) targetOr.val]?).getD false
          let stOC2 : ScanState := { stOC1 with phase := .orCheck2, dfs := { d0 with qBit1 := b1 } }
          have horEq := orChildBool_query_eq M cSpace At Dt w targetOr uJ
          let resNext : ScanOrResult :=
            if C.orChild targetOr uJ then
              (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult).update d0.dfsW
            else ⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩
          let stNext : ScanState := { stOC2 with
            phase := .scanGate
            scan := { stOC2.scan with
              candU := j + 1, gFound := resNext.found, gMinW := resNext.minW,
              gTie := resNext.tie } }
          have hrunNext := ih (j + 1) (by omega) stNext (extPre (some t))
            (fun u hu hne => by
              dsimp only [extPre]
              split_ifs with h1
              · subst h1; exact (hne hlay).elim
              · exact hpreNone u (by have := Fin.val_ne_of_ne h1; dsimp only [uJ] at this; omega)
                  hne)
            hctx.of_eq rfl htgt rfl
            (by rw [hmap_ext (fun _ o => if o.isSome then 1 else 0), List.sum_append,
                  List.sum_singleton]
                simp only [stNext, stOC2, stOC1, hSC, Option.isSome_some, ↓reduceIte])
            (by rw [hmap_ext (fun _ o => o.elim 0 (ProofTree.weight wt)), List.sum_append,
                  List.sum_singleton]
                simp only [stNext, stOC2, stOC1, hSS, hwEq, Option.elim_some, wt])
            (by rw [hmap_ext (fun u o => if C.orChild targetOr u then o.map (ProofTree.weight wt)
                  else none)]
                have hRes' : (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) =
                    List.foldl (fun acc o => match o with | none => acc | some wu => acc.update wu)
                      ⟨false, 0, false⟩
                      (((List.finRange (N_w M cSpace At Dt w)).take j).map fun u =>
                        if C.orChild targetOr u then (pre u).map (ProofTree.weight wt) else none) :=
                  hRes
                simp only [scanOrFold, List.foldl_append, List.foldl_cons, List.foldl_nil,
                  Option.map_some, stNext, resNext, C, wt] at hRes' ⊢
                split_ifs with hch
                · rw [hRes', hwEq]
                  rfl
                · rw [hRes']
                  rfl)
            (hRetShift stNext rfl rfl rfl rfl rfl)
          refine scan_det_le M cSpace targetAccept w (by simp) (st' := stOC1)
            (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stLeaf,
              stDfs, stOC1, htag0]) rfl
            (scan_det_le M cSpace targetAccept w (by simp [stOC1]) (st' := stOC2)
              (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase,
                scanQuery, stOC1, stLeaf, stDfs, stOC2, hctx.cfg_eq, cfg_w_fields, htgt, b1]) rfl
              (scan_det_le M cSpace targetAccept w (by simp [stOC2]) (st' := stNext)
                (by dsimp only [sN] at horEq
                    simp only [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase,
                      scanQuery, stOC2, stOC1, stLeaf, stDfs, hctx.cfg_eq, cfg_w_fields,
                      htgt, hU, reduceCtorEq, ↓reduceIte]
                    have horEq' : orChildBool M.withEmptyStackHalt (S_w M cSpace w) (R_w At Dt w)
                        w.length (cSpace * (Nat.log2 w.length + 1)) targetOr.val j b1
                        ((w[orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
                          (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w)
                          targetOr.val]?).getD false) = decide (C.orChild targetOr uJ) := horEq
                    rw [horEq']
                    by_cases hch : C.orChild targetOr uJ <;>
                      simp [stNext, stOC2, stOC1, stLeaf, stDfs, resNext, C, hch, hctx.cfg_eq,
                        htgt]) rfl
                (hrunNext.mono_eq le_rfl (by
                  dsimp only [K_dfs]; rw [hwEq]; exact if_congr (htreeMatch t) rfl rfl))))
      let T_branch := dfsTime (cfg_w M cSpace At Dt w).gateBits (2 * R_w At Dt w + 3) + T_afterDfs
      have hbrRun := RunsTo.branch (s := stBr) rfl rfl (s0 := stSkip)
        (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stBr, stSkip,
          hU]) rfl
        (hRunSkip.mono (by dsimp only [T_branch, T_afterDfs]; omega))
        (s1 := stDfs)
        (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stBr, stDfs,
          hU]) rfl
        (hdfs.mono (Nat.add_le_add_right
          (dfsTime_mono _ (b := 2 * R_w At Dt w + 3) (by omega)) T_afterDfs))
      have hstepAll := scan_det_le M cSpace targetAccept w hnd (st' := stBr)
        (t' := (d + 1) * scanOneCandTime M cSpace At Dt w + 2 + T_ret)
        (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph,
          hctx.cfg_eq, hctx.layerM_eq, cfg_w_fields, hU, hjLt, hlayEq, hlay, stBr]) rfl
        hbrRun (by
          rw [Nat.add_mul, one_mul]
          dsimp only [T_branch, T_afterDfs, scanOneCandTime]
          omega)
      refine hstepAll.mono_eq le_rfl ?_
      let _ : Fintype (ProofTree C uJ) := Fintype.ofFinite _
      cases hτK : τStar.choice uJ with
      | none =>
        have hsum0 : ∑ t : ProofTree C uJ, K_dfs (stDfs.dfs.dfsW + t.weight wt) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [K_dfs, hτK]
        rw [hsum0, add_zero]
        simp only [hiff_extNone hτK]
      | some tStar =>
        have hskip0 : ¬(∀ u : Fin (N_w M cSpace At Dt w), u.val < j + 1 →
            extPre none u = τStar.choice u) := by
          intro h
          have hk0 := h uJ (Nat.lt_succ_self j)
          simp [extPre, hτK] at hk0
        simp only [hskip0, ↓reduceIte, zero_add]
        have hsumSingle : ∑ t : ProofTree C uJ, K_dfs (stDfs.dfs.dfsW + t.weight wt) =
            K_dfs (stDfs.dfs.dfsW + tStar.weight wt) := by
          refine Finset.sum_eq_single tStar (fun t _ hne => ?_) (fun h => absurd
            (Finset.mem_univ _) h)
          have hnot : ¬(∃ t' : ProofTree C uJ, τStar.choice uJ = some t' ∧
              t'.weight wt = stDfs.dfs.dfsW + t.weight wt) := by
            rintro ⟨t', ht', hwt⟩
            have htEq : t' = tStar := Option.some.inj (ht'.symm.trans hτK)
            subst htEq
            exact hne (huniqTree hτK (by simpa [stDfs] using hwt.symm))
          simp [K_dfs, hnot]
        rw [hsumSingle]
        simp [K_dfs, hτK, stDfs]
    · -- `C.layer uJ ≠ 2 * m + 1`: deterministically skip `uJ` (`val = none`).
      let stSkip : ScanState :=
        { st with phase := .scanGate, scan := { st.scan with candU := j + 1 } }
      refine (scan_det_le M cSpace targetAccept w hnd (st' := stSkip)
        (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph,
          hctx.cfg_eq, hctx.layerM_eq, cfg_w_fields, hU, hjLt, hlayEq, hlay, stSkip]) rfl
        hRunSkip (by rw [Nat.add_mul, one_mul]; unfold scanOneCandTime; omega)).mono_eq
        le_rfl (by simp only [hiff_extNone (τStar.none_of_ne uJ hlay)])

/-- Complete OR-gate scan specification: starting at `.scanGate` with `candU = 0` for any OR gate
`targetOr` at layer `2 * m + 2`, the unique surviving branch enters `.scanReturn` with
`(gFound, gMinW, gTie)` recording exact `Eval`, `minWeight`, and `HasOrTie`. -/
private theorem scanOr_exact {seed m : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    (hm : m ≤ R_w At Dt w + 1)
    (hiso : (C_w M cSpace At Dt w).IsMinIsolatingUpTo (wt_w M cSpace At Dt w seed hseed)
      (2 * m + 1))
    (targetOr : Fin (N_w M cSpace At Dt w))
    (htgtL : (C_w M cSpace At Dt w).layer targetOr = 2 * m + 2)
    (st : ScanState) (slot T_ret K_ret : ℕ)
    (hctx : LayerCtx M cSpace At Dt w hseed m st)
    (hph : st.phase = .scanGate)
    (hscan : st.scan = ⟨targetOr.val, slot, 0, 0, 0, false, 0, false⟩)
    (hcont : ∀ (res : ScanOrResult),
      (res.found = true ↔ (C_w M cSpace At Dt w).Eval targetOr) →
      (∀ hg : (C_w M cSpace At Dt w).Eval targetOr,
        res.minW = (C_w M cSpace At Dt w).minWeight (wt_w M cSpace At Dt w seed hseed) hg) →
      (res.tie = true ↔
        (C_w M cSpace At Dt w).HasOrTie (wt_w M cSpace At Dt w seed hseed) targetOr) →
      ∀ (dFin : DfsState),
        RunsTo (mach M cSpace targetAccept) w T_ret
          (mkScanRet (N_w M cSpace At Dt w) st res dFin) [] K_ret) :
    RunsTo (mach M cSpace targetAccept) w (scanTotalTime M cSpace At Dt w + T_ret) st [] K_ret := by
  classical
  let C := C_w M cSpace At Dt w
  let wt := wt_w M cSpace At Dt w seed hseed
  obtain ⟨τStar, hτStar, hτUniq⟩ := C.existsUnique_layerTranscript_of_summary wt m hiso
  have hwt0 : wt targetOr = 0 :=
    wt_or_zero M cSpace At Dt w hseed targetOr
      ((C_w_inNormalForm M cSpace At Dt w).or_of_pos_even (by omega) ⟨m + 1, by omega⟩)
  obtain ⟨hF, hMW, hT⟩ := C.scanOrFold_eq_of_summary wt (C_w_inNormalForm M cSpace At Dt w) m hiso
    hτStar htgtL hwt0
  have hrun := scanGate_lift M cSpace At Dt targetAccept w hseed hm hiso targetOr
    τStar hτStar hτUniq (N_w M cSpace At Dt w) 0 (zero_add _) st (fun _ => none)
    (fun _ h0 _ => absurd h0 (Nat.not_lt_zero _)) hctx hph
    (by simp [hscan]) (by simp [hscan]) (by simp [hscan]) (by simp [hscan])
    (by simp [hscan, scanOrFold]) (fun dFin => hcont _ hF hMW hT dFin)
  simpa [scanTotalTime] using hrun

/-! ### Outer sweeps (`tieSweep`, `buildNextSweep`), layer loop, and seed loop -/

/-- Execute `scanOr_exact` on `targetOr` and immediately fire the deterministic `.scanReturn`
transition on `[]`, handing the resulting next state to `hcont`. -/
private theorem scanOr_then_det {seed m : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    (hm : m ≤ R_w At Dt w + 1)
    (hiso : (C_w M cSpace At Dt w).IsMinIsolatingUpTo (wt_w M cSpace At Dt w seed hseed)
      (2 * m + 1))
    (targetOr : Fin (N_w M cSpace At Dt w))
    (htgtL : (C_w M cSpace At Dt w).layer targetOr = 2 * m + 2)
    (st : ScanState) (slot T_after K_ret : ℕ)
    (hctx : LayerCtx M cSpace At Dt w hseed m st)
    (hph : st.phase = .scanGate)
    (hscan : st.scan = ⟨targetOr.val, slot, 0, 0, 0, false, 0, false⟩)
    (hcont : ∀ (res : ScanOrResult),
      (res.found = true ↔ (C_w M cSpace At Dt w).Eval targetOr) →
      (∀ hg : (C_w M cSpace At Dt w).Eval targetOr,
        res.minW = (C_w M cSpace At Dt w).minWeight (wt_w M cSpace At Dt w seed hseed) hg) →
      (res.tie = true ↔
        (C_w M cSpace At Dt w).HasOrTie (wt_w M cSpace At Dt w seed hseed) targetOr) →
      ∀ (dFin : DfsState),
        let stNext := (mach M cSpace targetAccept).stepState w
          (mkScanRet (N_w M cSpace At Dt w) st res dFin) [] false
        RunsTo (mach M cSpace targetAccept) w T_after stNext [] K_ret) :
    RunsTo (mach M cSpace targetAccept) w (scanTotalTime M cSpace At Dt w + (T_after + 1))
      st [] K_ret := by
  refine scanOr_exact M cSpace At Dt targetAccept w hseed hm hiso targetOr htgtL st slot
    (T_after + 1) K_ret hctx hph hscan fun res hF hMW hT dFin => ?_
  set stRet := mkScanRet (N_w M cSpace At Dt w) st res dFin
  exact RunsTo.det rfl rfl rfl (by
    simp only [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet, mkScanRet]
    split_ifs <;> rfl) (hcont res hF hMW hT dFin)

private noncomputable abbrev sweepStepTime (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) (w : List Bool) : ℕ :=
  2 * scanTotalTime M cSpace At Dt w + 6

private noncomputable abbrev oneLayerTime (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) (w : List Bool) : ℕ :=
  2 * (N_w M cSpace At Dt w * sweepStepTime M cSpace At Dt w + 4)

private noncomputable abbrev oneSeedTime (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) (w : List Bool) : ℕ :=
  (R_w At Dt w + 2) * oneLayerTime M cSpace At Dt w + 4

private noncomputable abbrev totalAbsTime (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) (w : List Bool) : ℕ :=
  (2 ^ ℓ_w M cSpace At Dt w) * oneSeedTime M cSpace At Dt w + 4

/-- `outerMode = 0` tie-check sweep across `outerGate = g0 .. N`. -/
private theorem tieSweep_lift {seed m : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    (hm : m ≤ R_w At Dt w + 1)
    (hiso : (C_w M cSpace At Dt w).IsMinIsolatingUpTo (wt_w M cSpace At Dt w seed hseed)
      (2 * m + 1))
    {T_tie T_next K_tie K_next : ℕ} :
    ∀ (d g0 : ℕ), g0 + d = N_w M cSpace At Dt w →
      ∀ (st : ScanState),
        LayerCtx M cSpace At Dt w hseed m st →
        st.outer.outerMode = 0 →
        st.outer.outerGate = g0 →
        st.phase = .outerLoop →
        -- Continuation if a tie occurs at some gate `g ≥ g0` at layer `2 * m + 2`:
        ((∃ g : Fin (N_w M cSpace At Dt w),
            g0 ≤ g.val ∧ (C_w M cSpace At Dt w).layer g = 2 * m + 2 ∧
            (C_w M cSpace At Dt w).HasOrTie (wt_w M cSpace At Dt w seed hseed) g) →
          seed + 1 < 2 ^ ℓ_w M cSpace At Dt w →
          ∀ stSeed : ScanState,
            stSeed.cfg = cfg_w M cSpace At Dt w →
            stSeed.phase = .initSeed →
            stSeed.outer.seed = seed + 1 →
            RunsTo (mach M cSpace targetAccept) w T_tie stSeed [] K_tie) →
        -- Continuation if no tie occurs and `m < R + 1` (switches to `outerMode = 1`):
        (¬(∃ g : Fin (N_w M cSpace At Dt w),
            g0 ≤ g.val ∧ (C_w M cSpace At Dt w).layer g = 2 * m + 2 ∧
            (C_w M cSpace At Dt w).HasOrTie (wt_w M cSpace At Dt w seed hseed) g) →
          m < R_w At Dt w + 1 →
          ∀ stBuild : ScanState,
            stBuild.cfg = cfg_w M cSpace At Dt w →
            stBuild.phase = .outerLoop →
            stBuild.outer = { st.outer with
              outerMode := 1, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } →
            RunsTo (mach M cSpace targetAccept) w T_next stBuild [] K_next) →
        -- When `m = R + 1` and `g0 ≤ bOffOutput`:
        (m = R_w At Dt w + 1 → g0 ≤ bOffOutput (S_w M cSpace w) (R_w At Dt w)) →
        let hasTie := ∃ g : Fin (N_w M cSpace At Dt w),
          g0 ≤ g.val ∧ (C_w M cSpace At Dt w).layer g = 2 * m + 2 ∧
          (C_w M cSpace At Dt w).HasOrTie (wt_w M cSpace At Dt w seed hseed) g
        (hasTie → seed + 1 < 2 ^ ℓ_w M cSpace At Dt w) →
        RunsTo (mach M cSpace targetAccept) w
          (d * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next) st []
          (if hasTie then K_tie
           else if m = R_w At Dt w + 1 then
             if ((C_w M cSpace At Dt w).Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
                 targetAccept = true) then 1 else 0
           else K_next) := by
  classical
  let C := C_w M cSpace At Dt w
  let wt := wt_w M cSpace At Dt w seed hseed
  intro d
  induction d with
  | zero =>
    intro g0 hgd st hctx hmode hOG hph _ hBuildCont hTopLe hasTie _
    have hgN : g0 = N_w M cSpace At Dt w := by omega
    have hnotTop : m ≠ R_w At Dt w + 1 := by
      intro hEq
      have hle := hTopLe hEq
      have hN' := balancedGateCount_eq_bOffOutput_succ (S_w M cSpace w) (R_w At Dt w)
      dsimp only [N_w] at hgN
      omega
    have hmLt : m < R_w At Dt w + 1 := by omega
    have hnoTie : ¬hasTie := by
      rintro ⟨g, hge, _, _⟩
      have := g.isLt
      omega
    have hnd : st.phase ≠ .haltReject ∧ st.phase ≠ .haltDone ∧ st.phase ≠ .scanBranch ∧
        st.phase ≠ .dfsGuessOr := by rw [hph]; decide
    let stB : ScanState := { st with outer := { st.outer with
      outerMode := 1, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
    refine (scan_det_le M cSpace targetAccept w hnd (st' := stB)
      (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hctx.cfg_eq,
        hctx.layerM_eq, cfg_w_fields, hmode, hOG, hgN, Nat.lt_succ_iff.mp hmLt, stB])
      (by simp [stB, mach, scanMachine, scanStackOp, hph, applySafeStackOp])
      (hBuildCont hnoTie hmLt stB hctx.cfg_eq hph rfl)
      (by have := le_max_right T_tie T_next; omega)).mono_eq le_rfl (by simp [hnoTie, hnotTop])
  | succ d ih =>
    intro g0 hgd st hctx hmode hOG hph hTieCont hBuildCont hTopLe hasTie hSeedLt
    have hgLt : g0 < N_w M cSpace At Dt w := by omega
    let gFin : Fin (N_w M cSpace At Dt w) := ⟨g0, hgLt⟩
    have hnd : st.phase ≠ .haltReject ∧ st.phase ≠ .haltDone ∧ st.phase ≠ .scanBranch ∧
        st.phase ≠ .dfsGuessOr := by rw [hph]; decide
    have hlayEq : gateLayer (S_w M cSpace w) (R_w At Dt w) g0 = C.layer gFin := gateLayer_eq gFin
    let T_rest := d * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next
    let K_goal := if hasTie then K_tie
      else if m = R_w At Dt w + 1 then
        if (C.Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
            targetAccept = true) then 1 else 0
      else K_next
    have hAdvStep (st' : ScanState) (hc : st'.cfg = st.cfg)
        (ho : st'.outer = { st.outer with outerGate := g0 + 1 }) (hph' : st'.phase = .outerLoop)
        (hno : ¬(C.layer gFin = 2 * m + 2 ∧ C.HasOrTie wt gFin))
        (hTop' : m = R_w At Dt w + 1 → g0 + 1 ≤ bOffOutput (S_w M cSpace w) (R_w At Dt w)) :
        RunsTo (mach M cSpace targetAccept) w T_rest st' [] K_goal := by
      have hiff : (∃ g : Fin (N_w M cSpace At Dt w),
          g0 + 1 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g) ↔ hasTie := by
        refine ⟨fun ⟨g, hge, h1, h2⟩ => ⟨g, by omega, h1, h2⟩, fun ⟨g, hge, h1, h2⟩ => ?_⟩
        by_cases heq : g.val = g0
        · have hg : g = gFin := Fin.ext heq
          exact absurd ⟨hg ▸ h1, hg ▸ h2⟩ hno
        · exact ⟨g, by omega, h1, h2⟩
      refine (ih (g0 + 1) (by omega) st'
        ⟨hc.trans hctx.cfg_eq, by rw [ho]; exact hctx.seed_eq, by rw [ho]; exact hctx.layerM_eq,
          by rw [ho]; exact hctx.curCount_eq, by rw [ho]; exact hctx.curSum_eq⟩
        (by rw [ho]; exact hmode) (by rw [ho]) hph'
        (fun h => hTieCont (hiff.mp h))
        (fun hno' hmLt stB h1 h2 h3 =>
          hBuildCont (fun h => hno' (hiff.mpr h)) hmLt stB h1 h2 (by simpa [ho] using h3))
        hTop' (fun h => hSeedLt (hiff.mp h))).mono_eq le_rfl (if_congr hiff rfl rfl)
    by_cases hlay : C.layer gFin = 2 * m + 2
    · -- Start OR-gate scan on `gFin`.
      let stScan : ScanState := { st with
        phase := .scanGate, scan := ⟨g0, 0, 0, 0, 0, false, 0, false⟩ }
      have hstep0 : (mach M cSpace targetAccept).stepState w st [] false = stScan := by
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hctx.cfg_eq,
          hctx.layerM_eq, cfg_w_fields, hmode, hOG, hgLt, hlayEq, hlay, stScan]
      by_cases htieG : C.HasOrTie wt gFin
      · -- Tie at `gFin`: scanReturn jumps to `.initSeed` with `seed + 1`.
        have hhasTie : hasTie := ⟨gFin, le_rfl, hlay, htieG⟩
        have hsdLt := hSeedLt hhasTie
        have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hm hiso gFin hlay
          stScan 0 T_tie K_tie hctx.of_eq rfl rfl fun res _ _ hT dFin => by
            dsimp only
            have hresT : res.tie = true := hT.mpr htieG
            have hszOk : Nat.size (seed + 1) ≤ ℓ_w M cSpace At Dt w := Nat.size_le.mpr hsdLt
            set stRet := mkScanRet (N_w M cSpace At Dt w) stScan res dFin
            have hstR : (mach M cSpace targetAccept).stepState w stRet [] false =
                { stRet with phase := .initSeed, outer := { stRet.outer with seed := seed + 1 } } :=
              by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet,
                mkScanRet, stScan, hctx.cfg_eq, hctx.seed_eq, cfg_w_fields, hresT, hszOk]
            rw [hstR]
            exact hTieCont hhasTie hsdLt _ hctx.cfg_eq rfl rfl
        exact (scan_det_le M cSpace targetAccept w hnd hstep0 rfl hscanRun (by
          rw [Nat.add_mul, one_mul]
          have := le_max_left T_tie T_next
          dsimp only [sweepStepTime]
          omega)).mono_eq le_rfl (by simp [hhasTie])
      · -- No tie at `gFin`.
        by_cases htop : m = R_w At Dt w + 1
        · -- `gFin` MUST be `balancedOutputGate` (unique gate at layer `2 * R + 4`).
          have htopL : (C_w M cSpace At Dt w).layer gFin = 2 * R_w At Dt w + 4 := by
            dsimp only [C] at hlay
            omega
          have hgOut : gFin = balancedOutputGate (S_w M cSpace w) (R_w At Dt w) :=
            (layer_eq_top_iff gFin).mp htopL
          have hgVal : g0 = bOffOutput (S_w M cSpace w) (R_w At Dt w) := by
            simpa [gFin, balancedOutputGate_val] using congrArg Fin.val hgOut
          have hnoTie : ¬hasTie := by
            rintro ⟨g, _, hlg, htg⟩
            have hglTop : (C_w M cSpace At Dt w).layer g = 2 * R_w At Dt w + 4 := by omega
            have hgEq : g = gFin := ((layer_eq_top_iff g).mp hglTop).trans hgOut.symm
            exact htieG (hgEq ▸ htg)
          let K_ans := if (C.Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
              targetAccept = true) then 1 else 0
          have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hm hiso gFin hlay
            stScan 0 0 K_ans hctx.of_eq rfl rfl fun res hF _ hT dFin => by
              dsimp only
              have hresF : res.tie = false := Bool.eq_false_iff.mpr (mt hT.mp htieG)
              set stRet := mkScanRet (N_w M cSpace At Dt w) stScan res dFin
              let stDone : ScanState :=
                { stRet with phase := .haltDone, resultAccept := (res.found == targetAccept) }
              have hstR : (mach M cSpace targetAccept).stepState w stRet [] false = stDone := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet,
                  mkScanRet, stScan, stDone, hctx.cfg_eq, hctx.layerM_eq, cfg_w_fields,
                  hOG, htop, hgVal, hresF]
              rw [hstR]
              refine (RunsTo.halt (M := mach M cSpace targetAccept) (w := w) (t := 0) (s := stDone)
                (stk := []) (by simp [mach, scanMachine, scanHalted, stDone])).mono_eq le_rfl ?_
              simp only [mach, scanMachine, scanAccept, stDone, decide_true, Bool.true_and, K_ans,
                ← hgOut]
              cases hta : targetAccept <;> cases hrf : res.found <;> simp [hrf] at hF ⊢ <;>
                simp [C, hF]
          exact (scan_det_le M cSpace targetAccept w hnd hstep0 rfl hscanRun (by
            rw [Nat.add_mul, one_mul]
            dsimp only [sweepStepTime]
            omega)).mono_eq le_rfl (by simp [hnoTie, htop, K_ans, C])
        · -- `m < R + 1`, no tie at `gFin`: advance to `g0 + 1`.
          have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hm hiso gFin hlay
            stScan 0 T_rest K_goal hctx.of_eq rfl rfl fun res _ _ hT dFin => by
              dsimp only
              have hresF : res.tie = false := Bool.eq_false_iff.mpr (mt hT.mp htieG)
              set stRet := mkScanRet (N_w M cSpace At Dt w) stScan res dFin
              let stAdv : ScanState :=
                { stRet with
                  phase := .outerLoop, outer := { stRet.outer with outerGate := g0 + 1 } }
              have hstR : (mach M cSpace targetAccept).stepState w stRet [] false = stAdv := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet,
                  mkScanRet, stScan, stAdv, hctx.cfg_eq, hctx.layerM_eq, cfg_w_fields,
                  hOG, htop, hresF]
              rw [hstR]
              exact hAdvStep stAdv rfl rfl rfl (fun h => htieG h.2) (fun h => absurd h htop)
          exact scan_det_le M cSpace targetAccept w hnd hstep0 rfl hscanRun (by
            rw [Nat.add_mul, one_mul]
            dsimp only [T_rest, sweepStepTime]
            omega)
    · -- `C.layer gFin ≠ 2 * m + 2`: skip `g0` in 1 step.
      let stNext : ScanState := { st with outer := { st.outer with outerGate := g0 + 1 } }
      have hTopLe' : m = R_w At Dt w + 1 → g0 + 1 ≤ bOffOutput (S_w M cSpace w) (R_w At Dt w) := by
        intro htop
        have hle := hTopLe htop
        have hne : g0 ≠ bOffOutput (S_w M cSpace w) (R_w At Dt w) := by
          intro heq
          have h2 : (C_w M cSpace At Dt w).layer gFin = 2 * R_w At Dt w + 4 :=
            (layer_eq_top_iff gFin).mpr (Fin.ext (heq.trans (balancedOutputGate_val _ _).symm))
          dsimp only [C] at hlay
          omega
        omega
      exact scan_det_le M cSpace targetAccept w hnd (st' := stNext)
        (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph,
          hctx.cfg_eq, hctx.layerM_eq, cfg_w_fields, hmode, hOG, hgLt, hlayEq, hlay, stNext])
        (by simp [stNext, mach, scanMachine, scanStackOp, hph, applySafeStackOp])
        (hAdvStep stNext rfl rfl hph (fun h => hlay h.1) hTopLe')
        (by rw [Nat.add_mul, one_mul]; dsimp only [T_rest, sweepStepTime]; omega)

/-- `outerMode = 1` next-layer summary sweep across `outerGate = g0 .. N` for `m < R + 1`. -/
private theorem buildNextSweep_lift {seed m : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    (hmLt : m < R_w At Dt w + 1)
    (hiso : (C_w M cSpace At Dt w).IsMinIsolatingUpTo (wt_w M cSpace At Dt w seed hseed)
      (2 * m + 1))
    {T_next K_next : ℕ} :
    ∀ (d g0 : ℕ), g0 + d = N_w M cSpace At Dt w →
      ∀ (st : ScanState),
        LayerCtx M cSpace At Dt w hseed m st →
        st.outer.outerMode = 1 →
        st.outer.outerGate = g0 →
        st.phase = .outerLoop →
        st.outer.nextCount = (((List.finRange (N_w M cSpace At Dt w)).take g0).map fun u =>
          if (C_w M cSpace At Dt w).layer u = 2 * m + 3 ∧
            (C_w M cSpace At Dt w).Eval u then 1 else 0).sum →
        st.outer.nextSum = (((List.finRange (N_w M cSpace At Dt w)).take g0).map fun u =>
          if h : (C_w M cSpace At Dt w).layer u = 2 * m + 3 ∧
            (C_w M cSpace At Dt w).Eval u then
            (C_w M cSpace At Dt w).minWeight (wt_w M cSpace At Dt w seed hseed) h.2
          else 0).sum →
        (∀ stAdv : ScanState,
          LayerCtx M cSpace At Dt w hseed (m + 1) stAdv →
          stAdv.phase = .outerLoop →
          stAdv.outer.outerMode = 0 →
          stAdv.outer.outerGate = 0 →
          RunsTo (mach M cSpace targetAccept) w T_next stAdv [] K_next) →
        RunsTo (mach M cSpace targetAccept) w
          (d * sweepStepTime M cSpace At Dt w + 4 + T_next) st [] K_next := by
  classical
  let C := C_w M cSpace At Dt w
  let wt := wt_w M cSpace At Dt w seed hseed
  intro d
  induction d with
  | zero =>
    intro g0 hgd st hctx hmode hOG hph hNC hNS hAdv
    have hgN : g0 = N_w M cSpace At Dt w := by omega
    subst hgN
    have htake : (List.finRange (N_w M cSpace At Dt w)).take (N_w M cSpace At Dt w) =
        List.finRange (N_w M cSpace At Dt w) := List.take_of_length_le (by simp)
    have h2m : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have hNC_eq : st.outer.nextCount = (C.layerSummary wt (m + 1)).count := by
      rw [hNC, htake, finRange_map_sum]
      unfold LayeredSemiUnboundedCircuit.layerSummary LayeredSemiUnboundedCircuit.trueAndGatesAt
      simp only [Finset.card_filter, h2m, C]
    have hNS_eq : st.outer.nextSum = (C.layerSummary wt (m + 1)).sum := by
      rw [hNS, htake, finRange_map_sum]
      unfold LayeredSemiUnboundedCircuit.layerSummary
      simp only [h2m, C, wt]
    have hnd : st.phase ≠ .haltReject ∧ st.phase ≠ .haltDone ∧ st.phase ≠ .scanBranch ∧
        st.phase ≠ .dfsGuessOr := by rw [hph]; decide
    let stAdv : ScanState := { st with outer := { st.outer with
      layerM := m + 1, curCount := st.outer.nextCount, curSum := st.outer.nextSum,
      outerMode := 0, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
    exact scan_det_le M cSpace targetAccept w hnd (st' := stAdv)
      (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hctx.cfg_eq,
        hctx.layerM_eq, cfg_w_fields, hmode, hOG, stAdv])
      (by simp [stAdv, mach, scanMachine, scanStackOp, hph, applySafeStackOp])
      (hAdv stAdv ⟨hctx.cfg_eq, hctx.seed_eq, rfl, hNC_eq, hNS_eq⟩ hph rfl rfl) (by omega)
  | succ d ih =>
    intro g0 hgd st hctx hmode hOG hph hNC hNS hAdv
    have hgLt : g0 < N_w M cSpace At Dt w := by omega
    let gFin : Fin (N_w M cSpace At Dt w) := ⟨g0, hgLt⟩
    have hnd : st.phase ≠ .haltReject ∧ st.phase ≠ .haltDone ∧ st.phase ≠ .scanBranch ∧
        st.phase ≠ .dfsGuessOr := by rw [hph]; decide
    have hlayEq : gateLayer (S_w M cSpace w) (R_w At Dt w) g0 = C.layer gFin := gateLayer_eq gFin
    let T_rest := d * sweepStepTime M cSpace At Dt w + 4 + T_next
    have hAdvEval (stNext : ScanState) (hctxN : LayerCtx M cSpace At Dt w hseed m stNext)
        (hmd1 : stNext.outer.outerMode = 1) (hog1 : stNext.outer.outerGate = g0 + 1)
        (hph1 : stNext.phase = .outerLoop)
        (hnc1 : stNext.outer.nextCount = st.outer.nextCount +
          if C.layer gFin = 2 * m + 3 ∧ C.Eval gFin then 1 else 0)
        (hns1 : stNext.outer.nextSum = st.outer.nextSum +
          if h : C.layer gFin = 2 * m + 3 ∧ C.Eval gFin then C.minWeight wt h.2 else 0) :
        RunsTo (mach M cSpace targetAccept) w T_rest stNext [] K_next :=
      ih (g0 + 1) (by omega) stNext hctxN hmd1 hog1 hph1
        (by rw [List.take_succ_finRange hgLt, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ← hNC]
            exact hnc1)
        (by rw [List.take_succ_finRange hgLt, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ← hNS]
            exact hns1)
        hAdv
    by_cases hlay : C.layer gFin = 2 * m + 3
    · -- `gFin` is an AND gate at layer `2 * m + 3`.
      obtain ⟨inp, hk⟩ := (C_w_inNormalForm M cSpace At Dt w).and_of_odd ⟨m + 1, by omega⟩
      have hgk := gateKind_C_w M cSpace At Dt w gFin
      change match C.kind gFin with | _ => _ at hgk
      rw [hk] at hgk
      dsimp only [gFin] at hgk
      have hwtEq : evalGateWeight st.cfg st.outer.seed g0 = wt gFin := by
        rw [hctx.cfg_eq, hctx.seed_eq]
        exact evalGateWeight_eq_wt M cSpace At Dt w hseed gFin
      have hAdvSkip (stR : ScanState) (hctxR : LayerCtx M cSpace At Dt w hseed m stR)
          (hmdR : stR.outer.outerMode = 1) (hncR : stR.outer.nextCount = st.outer.nextCount)
          (hnsR : stR.outer.nextSum = st.outer.nextSum) (hng : ¬C.Eval gFin) :
          RunsTo (mach M cSpace targetAccept) w T_rest
            { stR with phase := .outerLoop, outer := { stR.outer with outerGate := g0 + 1 } } []
            K_next :=
        hAdvEval _ hctxR.of_eq hmdR rfl rfl
          (by simp only [hncR, hng, and_false, ↓reduceIte, add_zero])
          (by simp only [hnsR, hng, and_false, ↓reduceDIte, add_zero])
      have hAdvAdd (stR : ScanState) (hctxR : LayerCtx M cSpace At Dt w hseed m stR)
          (hmdR : stR.outer.outerMode = 1) (hgEval : C.Eval gFin) (delta : ℕ)
          (hminEq : delta = C.minWeight wt hgEval) :
          RunsTo (mach M cSpace targetAccept) w T_rest
            { stR with
              phase := .outerLoop,
              outer := { stR.outer with
                nextCount := st.outer.nextCount + 1, nextSum := st.outer.nextSum + delta,
                outerGate := g0 + 1 } } [] K_next :=
        hAdvEval _ hctxR.of_eq hmdR rfl rfl
          (by simp only [hlay, hgEval, and_self, ↓reduceIte])
          (by simp only [hlay, hgEval, and_self, ↓reduceDIte, hminEq])
      cases inp with
      | unary c =>
        obtain ⟨htag1, hc1⟩ := hgk
        have hcL : C.layer c = 2 * m + 2 := by have := C.layer_andUnary hk; omega
        let stScan : ScanState := { st with
          phase := .scanGate, scan := ⟨c.val, 1, 0, 0, 0, false, 0, false⟩ }
        have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hmLt.le hiso
          c hcL stScan 1 T_rest K_next hctx.of_eq rfl rfl fun res hF hMW _ dFin => by
            dsimp only
            set stRet := mkScanRet (N_w M cSpace At Dt w) stScan res dFin
            by_cases hcEval : C.Eval c
            · have hrf : res.found = true := hF.mpr hcEval
              have hgEval : C.Eval gFin := (C.eval_andUnary hk).mpr hcEval
              have hstR : (mach M cSpace targetAccept).stepState w stRet [] false =
                  { stRet with
                    phase := .outerLoop,
                    outer := { stRet.outer with
                      nextCount := st.outer.nextCount + 1,
                      nextSum := st.outer.nextSum + (wt gFin + res.minW),
                      outerGate := g0 + 1 } } := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet,
                  mkScanRet, stScan, hOG, hrf, hwtEq]
              rw [hstR]
              exact hAdvAdd stRet hctx.of_eq hmode hgEval _
                (by rw [hMW hcEval, C.minWeight_andUnary wt hk hgEval hcEval])
            · have hrf : res.found = false := Bool.eq_false_iff.mpr (mt hF.mp hcEval)
              have hstR : (mach M cSpace targetAccept).stepState w stRet [] false =
                  { stRet with
                    phase := .outerLoop, outer := { stRet.outer with outerGate := g0 + 1 } } := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet,
                  mkScanRet, stScan, hOG, hrf]
              rw [hstR]
              exact hAdvSkip stRet hctx.of_eq hmode rfl rfl
                (fun h => hcEval ((C.eval_andUnary hk).mp h))
        exact scan_det_le M cSpace targetAccept w hnd (st' := stScan)
          (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph,
            hctx.cfg_eq, hctx.layerM_eq, cfg_w_fields, hmode, hOG, hgLt, hlayEq, hlay,
            htag1, hc1, stScan])
          rfl hscanRun (by rw [Nat.add_mul, one_mul]; dsimp only [T_rest, sweepStepTime]; omega)
      | binary l r =>
        obtain ⟨htag2, hc1, hc2⟩ := hgk
        have hlr := C.layer_andBinary hk
        have hlL : C.layer l = 2 * m + 2 := by have := hlr.1; omega
        have hrL : C.layer r = 2 * m + 2 := by have := hlr.2; omega
        let stScan1 : ScanState := { st with
          phase := .scanGate, scan := ⟨l.val, 2, 0, 0, 0, false, 0, false⟩ }
        let T_afterL := scanTotalTime M cSpace At Dt w + (T_rest + 1)
        have hscan1 := scanOr_then_det M cSpace At Dt targetAccept w hseed hmLt.le hiso
          l hlL stScan1 2 T_afterL K_next hctx.of_eq rfl rfl fun resL hFL hMWL _ dFinL => by
            dsimp only
            set stRet1 := mkScanRet (N_w M cSpace At Dt w) stScan1 resL dFinL
            by_cases hlEval : C.Eval l
            · have hrfL : resL.found = true := hFL.mpr hlEval
              let stScan2 : ScanState := { stRet1 with
                phase := .scanGate,
                outer := { stRet1.outer with andLeftW := resL.minW },
                scan := ⟨r.val, 3, 0, 0, 0, false, 0, false⟩ }
              have hstR1 : (mach M cSpace targetAccept).stepState w stRet1 [] false = stScan2 := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet1,
                  mkScanRet, stScan1, stScan2, hctx.cfg_eq, cfg_w_fields, hOG, hrfL, hc2]
              rw [hstR1]
              exact scanOr_then_det M cSpace At Dt targetAccept w hseed hmLt.le hiso
                r hrL stScan2 3 T_rest K_next hctx.of_eq rfl rfl fun resR hFR hMWR _ dFinR => by
                  dsimp only
                  set stRet2 := mkScanRet (N_w M cSpace At Dt w) stScan2 resR dFinR
                  by_cases hrEval : C.Eval r
                  · have hrfR : resR.found = true := hFR.mpr hrEval
                    have hgEval : C.Eval gFin := (C.eval_andBinary hk).mpr ⟨hlEval, hrEval⟩
                    have hstR2 : (mach M cSpace targetAccept).stepState w stRet2 [] false =
                        { stRet2 with
                          phase := .outerLoop,
                          outer := { stRet2.outer with
                            nextCount := st.outer.nextCount + 1,
                            nextSum := st.outer.nextSum + (wt gFin + resL.minW + resR.minW),
                            outerGate := g0 + 1 } } := by
                      simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase,
                        stRet2, stScan2, stRet1, mkScanRet, stScan1, hOG, hrfR, hwtEq]
                    rw [hstR2]
                    exact hAdvAdd stRet2 hctx.of_eq hmode hgEval _
                      (by rw [hMWL hlEval, hMWR hrEval,
                        C.minWeight_andBinary wt hk hgEval hlEval hrEval])
                  · have hrfR : resR.found = false := Bool.eq_false_iff.mpr (mt hFR.mp hrEval)
                    have hstR2 : (mach M cSpace targetAccept).stepState w stRet2 [] false =
                        { stRet2 with
                          phase := .outerLoop,
                          outer := { stRet2.outer with outerGate := g0 + 1 } } := by
                      simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase,
                        stRet2, stScan2, stRet1, mkScanRet, stScan1, hOG, hrfR]
                    rw [hstR2]
                    exact hAdvSkip stRet2 hctx.of_eq hmode rfl rfl
                      (fun h => hrEval ((C.eval_andBinary hk).mp h).2)
            · have hrfL : resL.found = false := Bool.eq_false_iff.mpr (mt hFL.mp hlEval)
              have hstR1 : (mach M cSpace targetAccept).stepState w stRet1 [] false =
                  { stRet1 with
                    phase := .outerLoop, outer := { stRet1.outer with outerGate := g0 + 1 } } := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet1,
                  mkScanRet, stScan1, hOG, hrfL]
              rw [hstR1]
              exact (hAdvSkip stRet1 hctx.of_eq hmode rfl rfl
                (fun h => hlEval ((C.eval_andBinary hk).mp h).1)).mono
                (by dsimp only [T_afterL]; omega)
        exact scan_det_le M cSpace targetAccept w hnd (st' := stScan1)
          (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph,
            hctx.cfg_eq, hctx.layerM_eq, cfg_w_fields, hmode, hOG, hgLt, hlayEq, hlay,
            htag2, hc1, stScan1])
          rfl hscan1 (by
            rw [Nat.add_mul, one_mul]
            dsimp only [T_afterL, T_rest, sweepStepTime]
            omega)
    · -- `C.layer gFin ≠ 2 * m + 3`: skip in 1 step.
      let stNext : ScanState := { st with outer := { st.outer with outerGate := g0 + 1 } }
      exact scan_det_le M cSpace targetAccept w hnd (st' := stNext)
        (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph,
          hctx.cfg_eq, hctx.layerM_eq, cfg_w_fields, hmode, hOG, hgLt, hlayEq, hlay, stNext])
        (by simp [stNext, mach, scanMachine, scanStackOp, hph, applySafeStackOp])
        (hAdvEval stNext hctx.of_eq hmode rfl hph
          (by simp only [stNext, hlay, false_and, ↓reduceIte, add_zero])
          (by simp only [stNext, hlay, false_and, ↓reduceDIte, add_zero]))
        (by rw [Nat.add_mul, one_mul]; dsimp only [T_rest, sweepStepTime]; omega)

/-- Complete layer loop for a single seed starting from AND-layer `m ≤ R + 1`. -/
private theorem layerLoop_lift {seed : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    {T_tie K_tie : ℕ} :
    ∀ (rem m : ℕ), m + rem = R_w At Dt w + 1 →
      (C_w M cSpace At Dt w).IsMinIsolatingUpTo (wt_w M cSpace At Dt w seed hseed) (2 * m + 1) →
      ∀ (st : ScanState),
        LayerCtx M cSpace At Dt w hseed m st →
        st.phase = .outerLoop →
        st.outer.outerMode = 0 →
        st.outer.outerGate = 0 →
        (¬(C_w M cSpace At Dt w).IsMinIsolating (wt_w M cSpace At Dt w seed hseed) →
          seed + 1 < 2 ^ ℓ_w M cSpace At Dt w) →
        (¬(C_w M cSpace At Dt w).IsMinIsolating (wt_w M cSpace At Dt w seed hseed) →
          seed + 1 < 2 ^ ℓ_w M cSpace At Dt w →
          ∀ stSeed : ScanState,
            stSeed.cfg = cfg_w M cSpace At Dt w →
            stSeed.phase = .initSeed →
            stSeed.outer.seed = seed + 1 →
            RunsTo (mach M cSpace targetAccept) w T_tie stSeed [] K_tie) →
        RunsTo (mach M cSpace targetAccept) w
          ((rem + 1) * oneLayerTime M cSpace At Dt w + T_tie) st []
          (if (C_w M cSpace At Dt w).IsMinIsolating (wt_w M cSpace At Dt w seed hseed) then
             if ((C_w M cSpace At Dt w).Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
                 targetAccept = true) then 1 else 0
           else K_tie) := by
  classical
  let C := C_w M cSpace At Dt w
  let wt := wt_w M cSpace At Dt w seed hseed
  intro rem
  induction rem with
  | zero =>
    intro m hmEq hiso st hctx hph hmode hOG hNotIsoLt hTieCont
    have hmTop : m = R_w At Dt w + 1 := by omega
    have hisoIff : C.IsMinIsolating wt ↔ ¬∃ g : Fin (N_w M cSpace At Dt w),
        0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g := by
      refine ⟨fun hIso ⟨g, _, hlay, ht⟩ => C.not_hasOrTie_of_isMinIsolating wt hIso
        ((C_w_inNormalForm M cSpace At Dt w).or_of_pos_even (by dsimp only [C] at hlay; omega)
          ⟨m + 1, by dsimp only [C] at hlay; omega⟩) ht,
        fun hno g hg => C.isMinIsolatingUpTo_succ_of_not_hasOrTie wt
          (C_w_inNormalForm M cSpace At Dt w) hiso (fun x hx ht => hno ⟨x, Nat.zero_le _, hx, ht⟩) g
          (by have hgl : C.layer g ≤ 2 * R_w At Dt w + 4 := balancedCircuitFin_layer_le g
              omega) hg⟩
    have hrun := tieSweep_lift M cSpace At Dt targetAccept w hseed (by omega) hiso
      (T_tie := T_tie) (T_next := 0) (K_tie := K_tie) (K_next := 0)
      (N_w M cSpace At Dt w) 0 (zero_add _) st hctx hmode hOG hph
      (fun htie => hTieCont (mt hisoIff.mp (not_not.mpr htie)))
      (fun _ h => by omega) (fun _ => Nat.zero_le _)
      (fun h => hNotIsoLt (mt hisoIff.mp (not_not.mpr h)))
    refine hrun.mono_eq (by dsimp only [oneLayerTime]; omega) ?_
    by_cases hisoFull : C.IsMinIsolating wt
    · have hno : ¬∃ g : Fin (N_w M cSpace At Dt w),
          0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g := hisoIff.mp hisoFull
      dsimp only [C, wt] at hisoFull hno ⊢
      simp only [hisoFull, hno, ↓reduceIte]
      simp only [hmTop, ↓reduceIte]
    · have hyes : ∃ g : Fin (N_w M cSpace At Dt w),
          0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g := by
        by_contra hno
        exact hisoFull (hisoIff.mpr hno)
      dsimp only [C, wt] at hisoFull hyes ⊢
      simp only [hisoFull, hyes, ↓reduceIte]
  | succ rem ih =>
    intro m hmEq hiso st hctx hph hmode hOG hNotIsoLt hTieCont
    have hmLt : m < R_w At Dt w + 1 := by omega
    let K_ans := if C.IsMinIsolating wt then
      if (C.Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔ targetAccept = true)
      then 1 else 0 else K_tie
    by_cases htieM : ∃ g : Fin (N_w M cSpace At Dt w),
        0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g
    · have hnotIso : ¬C.IsMinIsolating wt := fun hIso =>
        let ⟨g, _, hlay, ht⟩ := htieM
        C.not_hasOrTie_of_isMinIsolating wt hIso
          ((C_w_inNormalForm M cSpace At Dt w).or_of_pos_even (by dsimp only [C] at hlay; omega)
            ⟨m + 1, by dsimp only [C] at hlay; omega⟩) ht
      have hrun := tieSweep_lift M cSpace At Dt targetAccept w hseed (by omega) hiso
        (T_tie := T_tie) (T_next := 0) (K_tie := K_tie) (K_next := K_ans)
        (N_w M cSpace At Dt w) 0 (zero_add _) st hctx hmode hOG hph
        (fun _ => hTieCont hnotIso)
        (fun hno => absurd htieM hno) (fun h => by omega) (fun _ => hNotIsoLt hnotIso)
      refine hrun.mono_eq (by
        have : 1 * oneLayerTime M cSpace At Dt w ≤ (rem + 1 + 1) * oneLayerTime M cSpace At Dt w :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [oneLayerTime] at this ⊢
        omega) (by simp only [C, wt, htieM, hnotIso, ↓reduceIte])
    · have hisoNext : C.IsMinIsolatingUpTo wt (2 * (m + 1) + 1) :=
        C.isMinIsolatingUpTo_succ_of_not_hasOrTie wt (C_w_inNormalForm M cSpace At Dt w) hiso
          fun g hgl ht => htieM ⟨g, Nat.zero_le _, hgl, ht⟩
      let T_nextLayer := (rem + 1) * oneLayerTime M cSpace At Dt w + T_tie
      let T_build := N_w M cSpace At Dt w * sweepStepTime M cSpace At Dt w + 4 + T_nextLayer
      have hrun := tieSweep_lift M cSpace At Dt targetAccept w hseed (by omega) hiso
        (T_tie := T_tie) (T_next := T_build) (K_tie := K_tie) (K_next := K_ans)
        (N_w M cSpace At Dt w) 0 (zero_add _) st hctx hmode hOG hph
        (fun h => absurd h htieM)
        (fun _ _ stBuild h1 h2 h3 =>
          buildNextSweep_lift M cSpace At Dt targetAccept w hseed hmLt hiso
            (T_next := T_nextLayer) (K_next := K_ans) (N_w M cSpace At Dt w) 0 (zero_add _)
            stBuild
            ⟨h1, by rw [h3]; exact hctx.seed_eq, by rw [h3]; exact hctx.layerM_eq,
              by rw [h3]; exact hctx.curCount_eq, by rw [h3]; exact hctx.curSum_eq⟩
            (by rw [h3]) (by rw [h3]) h2 (by rw [h3]; rfl) (by rw [h3]; rfl)
            fun stAdv hctxAdv ha2 ha7 ha8 =>
              ih (m + 1) (by omega) hisoNext stAdv hctxAdv ha2 ha7 ha8 hNotIsoLt hTieCont)
        (fun h => by omega) (fun h => absurd h htieM)
      refine hrun.mono_eq (by
        have hmax : max T_tie T_build = T_build :=
          max_eq_right (by dsimp only [T_build, T_nextLayer]; omega)
        rw [hmax, Nat.add_mul, one_mul]
        dsimp only [T_build, T_nextLayer, oneLayerTime]
        omega)
        (by dsimp only [K_ans, C, wt] at htieM ⊢
            simp only [htieM, show m ≠ R_w At Dt w + 1 by omega, ↓reduceIte])

/-- Single seed iteration starting from `.initSeed` into `layerLoop_lift`. -/
private theorem initSeed_layerLoop {seed T_tie K_tie : ℕ}
    (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w) (st : ScanState)
    (hcfg : st.cfg = cfg_w M cSpace At Dt w) (hph : st.phase = .initSeed)
    (hsd : st.outer.seed = seed)
    (hNotIsoLt : ¬(C_w M cSpace At Dt w).IsMinIsolating (wt_w M cSpace At Dt w seed hseed) →
      seed + 1 < 2 ^ ℓ_w M cSpace At Dt w)
    (hTieCont : ¬(C_w M cSpace At Dt w).IsMinIsolating (wt_w M cSpace At Dt w seed hseed) →
      seed + 1 < 2 ^ ℓ_w M cSpace At Dt w →
      ∀ stNext : ScanState,
        stNext.cfg = cfg_w M cSpace At Dt w → stNext.phase = .initSeed →
        stNext.outer.seed = seed + 1 →
        RunsTo (mach M cSpace targetAccept) w T_tie stNext [] K_tie) :
    RunsTo (mach M cSpace targetAccept) w (oneSeedTime M cSpace At Dt w + T_tie) st []
      (if (C_w M cSpace At Dt w).IsMinIsolating (wt_w M cSpace At Dt w seed hseed) then
         if ((C_w M cSpace At Dt w).Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
             targetAccept = true) then 1 else 0
       else K_tie) := by
  let C := C_w M cSpace At Dt w
  let g1 : Fin (N_w M cSpace At Dt w) :=
    balancedGateEquivFin (S_w M cSpace w) (R_w At Dt w) .andTrue
  have hwt1 : evalGateWeight st.cfg st.outer.seed 1 = wt_w M cSpace At Dt w seed hseed g1 := by
    rw [hcfg, hsd, ← balancedGateEquivFin_andTrue (S_w M cSpace w) (R_w At Dt w)]
    exact evalGateWeight_eq_wt M cSpace At Dt w hseed g1
  have hsum0 : C.layerSummary (wt_w M cSpace At Dt w seed hseed) 0 =
      ⟨1, wt_w M cSpace At Dt w seed hseed g1⟩ :=
    balancedCircuitFin_layerSummary_zero _ (wt_leaf_zero M cSpace At Dt w hseed)
  let stOut : ScanState := { st with
    phase := .outerLoop
    outer := { st.outer with
      layerM := 0, curCount := 1, curSum := wt_w M cSpace At Dt w seed hseed g1,
      outerMode := 0, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
  exact scan_det_le M cSpace targetAccept w (by rw [hph]; decide) (st' := stOut)
    (by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hwt1, stOut])
    rfl
    (layerLoop_lift M cSpace At Dt targetAccept w hseed (T_tie := T_tie) (K_tie := K_tie)
      (R_w At Dt w + 1) 0 (zero_add _)
      (C.isMinIsolatingUpTo_one (wt_w M cSpace At Dt w seed hseed)
        (C_w_inNormalForm M cSpace At Dt w))
      stOut ⟨hcfg, hsd, rfl, by dsimp only [stOut]; rw [hsum0], by dsimp only [stOut]; rw [hsum0]⟩
      rfl rfl rfl hNotIsoLt hTieCont)
    (by have hR2 : R_w At Dt w + 1 + 1 = R_w At Dt w + 2 := by omega
        rw [hR2]
        dsimp only [oneSeedTime]
        omega)

/-- Seed loop starting from `.initSeed` at `seed ≤ sStar < 2 ^ ℓ_w`, where `sStar` is
min-isolating. -/
private theorem seedLoop_lift {sStar : ℕ} (hsStarLt : sStar < 2 ^ ℓ_w M cSpace At Dt w)
    (hsStarIso : (C_w M cSpace At Dt w).IsMinIsolating
      (wt_w M cSpace At Dt w sStar hsStarLt)) :
    ∀ (d seed : ℕ), seed + d = sStar →
      ∀ (st : ScanState),
        st.cfg = cfg_w M cSpace At Dt w →
        st.phase = .initSeed →
        st.outer.seed = seed →
        RunsTo (mach M cSpace targetAccept) w ((d + 1) * oneSeedTime M cSpace At Dt w) st []
          (if ((C_w M cSpace At Dt w).Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
              targetAccept = true) then 1 else 0) := by
  intro d
  induction d with
  | zero =>
    intro seed hsdEq st hcfg hph hsd
    have hEq : seed = sStar := by omega
    subst hEq
    exact (initSeed_layerLoop M cSpace At Dt targetAccept w hsStarLt st hcfg hph hsd
      (T_tie := 0) (K_tie := 0) (fun h => absurd hsStarIso h) (fun h => absurd hsStarIso h)).mono_eq
      (by simp) (by simp only [hsStarIso, ↓reduceIte])
  | succ d ih =>
    intro seed hsdEq st hcfg hph hsd
    have hseedLt : seed < 2 ^ ℓ_w M cSpace At Dt w := by omega
    exact (initSeed_layerLoop M cSpace At Dt targetAccept w hseedLt st hcfg hph hsd
      (T_tie := (d + 1) * oneSeedTime M cSpace At Dt w)
      (K_tie := if ((C_w M cSpace At Dt w).Eval
        (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔ targetAccept = true) then 1 else 0)
      (fun _ => by omega)
      (fun _ _ stNext hn1 hn2 hn3 => ih (seed + 1) (by omega) stNext hn1 hn2 hn3)).mono_eq
      (by rw [Nat.add_mul (d + 1) 1, one_mul, Nat.add_comm])
      (by split_ifs <;> rfl)

/-- End-to-end halting and exact accepting-branch count on any input `w` for which `M` runs in
space `sN cSpace w` and time `At * (w.length + 1) ^ Dt`. -/
private theorem scanMachine_haltsIn_and_countAccept
    (hs : M.RunsInSpace w (sN cSpace w))
    (ht : M.RunsInTime w (At * (w.length + 1) ^ Dt)) :
    let st0 : ScanState :=
      { cfg := cfg_w M cSpace At Dt w
        phase := .initSeed
        resultAccept := false
        outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
        scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
        dfs := ⟨0, 0, 0, false, 0, 0, 0, false⟩ }
    RunsTo (mach M cSpace targetAccept) w (totalAbsTime M cSpace At Dt w) st0 []
      (if (M.Accepts w ↔ targetAccept = true) then 1 else 0) := by
  intro st0
  obtain ⟨seedFn, hisoFn⟩ :=
    (C_w M cSpace At Dt w).exists_generatedGateWeight_isMinIsolating
      (C_w_inNormalForm M cSpace At Dt w)
  let sFin := BitString.equivFin (ℓ_w M cSpace At Dt w) seedFn
  have hiso : (C_w M cSpace At Dt w).IsMinIsolating
      (wt_w M cSpace At Dt w sFin.val sFin.isLt) := by
    have hη : (⟨sFin.val, sFin.isLt⟩ : Fin (2 ^ ℓ_w M cSpace At Dt w)) = sFin := rfl
    simpa only [wt_w, hη, sFin, Equiv.symm_apply_apply] using hisoFn
  exact (seedLoop_lift M cSpace At Dt targetAccept w sFin.isLt hiso sFin.val 0 (zero_add _)
    st0 rfl rfl rfl).mono_eq
    (by have h1 : sFin.val + 1 ≤ 2 ^ ℓ_w M cSpace At Dt w := sFin.isLt
        have h2 := Nat.mul_le_mul_right (oneSeedTime M cSpace At Dt w) h1
        dsimp only [totalAbsTime]
        omega)
    (by simp only [auxPDA_balancedCircuitFin_iff M w hs ht])

/-! ### Uniform polynomial-magnitude invariant on all reachable states (`StateBound`) -/

/-- Encode a list of pending right-child gates on the pushdown stack. -/
private def encodeGateStack {N : ℕ} : List (Fin N) → List BitStackSym
  | [] => []
  | r :: gs => pushEncodedNat r.val (encodeGateStack gs)

/-- Stack-potential invariant for DFS phases (and `stk = []` outside DFS). -/
private def dfsStackInv (st : ScanState) (stk : List BitStackSym) : Prop :=
  let C := C_w M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  match st.phase with
  | .dfsStep | .dfsGuessOr | .dfsOrQ1 | .dfsOrQ2 =>
      ∃ (cur : Fin (N_w M cSpace At Dt w)) (gs : List (Fin (N_w M cSpace At Dt w))),
        st.dfs.dfsCur = cur.val ∧ stk = encodeGateStack gs ∧
        st.dfs.dfsW + C.dfsPotential cur gs * W ≤ D
  | .dfsPushDelim | .dfsPushBit =>
      ∃ (cur r : Fin (N_w M cSpace At Dt w)) (gs : List (Fin (N_w M cSpace At Dt w))),
        st.dfs.dfsCur = cur.val ∧ st.dfs.pushVal ≤ r.val ∧
        (bitsOfNat st.dfs.pushVal).map some ++ stk =
          pushEncodedNat r.val (encodeGateStack gs) ∧
        st.dfs.dfsW + C.dfsPotential cur (r :: gs) * W ≤ D
  | .dfsPopBit =>
      ∃ (r : Fin (N_w M cSpace At Dt w)) (gs : List (Fin (N_w M cSpace At Dt w))) (bs : List Bool),
        stk = bs.map some ++ (none :: encodeGateStack gs) ∧
        bs.foldl (fun a b => 2 * a + b.toNat) st.dfs.popAcc = r.val ∧
        st.dfs.dfsW + C.dfsPotential r gs * W ≤ D
  | .dfsPopDone =>
      ∃ (r : Fin (N_w M cSpace At Dt w)) (gs : List (Fin (N_w M cSpace At Dt w))),
        st.dfs.dfsCur = r.val ∧ stk = encodeGateStack gs ∧
        st.dfs.dfsW + C.dfsPotential r gs * W ≤ D
  | .haltReject | .haltDone => True
  | _ => stk = []

/-- Phase classifier for `orCheck1`/`orCheck2` (where `seenCount` may be `candU + 1`). -/
private def ScanPhase.isOrCheck : ScanPhase → Bool
  | .orCheck1 | .orCheck2 => true
  | _ => false

/-- Phase classifier for phases with an active scan candidate `candU < N_w`. -/
private def ScanPhase.inCand : ScanPhase → Bool
  | .scanBranch | .orCheck1 | .orCheck2 | .dfsStep | .dfsPushDelim | .dfsPushBit
  | .dfsPopBit | .dfsPopDone | .dfsGuessOr | .dfsOrQ1 | .dfsOrQ2 => true
  | _ => false

/-- Phase classifier for all scan and DFS phases (where `outerGate < N_w`). -/
private def ScanPhase.inScan : ScanPhase → Bool
  | .initSeed | .outerLoop | .haltReject | .haltDone => false
  | _ => true

/-- Phase classifier for DFS OR-child query phases (`dfsOrQ1`/`dfsOrQ2`). -/
private def ScanPhase.isDfsOrQ : ScanPhase → Bool
  | .dfsOrQ1 | .dfsOrQ2 => true
  | _ => false

/-- Uniform polynomial field bounds preserved by every reachable step (including non-surviving
branches). -/
private structure StateBound (st : ScanState) (stk : List BitStackSym) : Prop where
  cfg_eq : st.cfg = cfg_w M cSpace At Dt w
  seed_lt : st.outer.seed < 2 ^ ℓ_w M cSpace At Dt w
  layerM_le : st.outer.layerM ≤ R_w At Dt w + 1
  outerMode_le : st.outer.outerMode ≤ 1
  outerGate_le : st.outer.outerGate ≤ N_w M cSpace At Dt w
  curCount_le : st.outer.curCount ≤ N_w M cSpace At Dt w
  nextCount_le : st.outer.nextCount ≤ st.outer.outerGate
  curSum_le : st.outer.curSum ≤ 3 * N_w M cSpace At Dt w * maxDfsW M cSpace At Dt w
  nextSum_le : st.outer.nextSum ≤ st.outer.outerGate * (3 * maxDfsW M cSpace At Dt w)
  andLeftW_le : st.outer.andLeftW ≤ maxDfsW M cSpace At Dt w
  targetOr_le : st.scan.targetOr ≤ N_w M cSpace At Dt w
  scanSlot_le : st.scan.scanSlot ≤ 3
  candU_le : st.scan.candU ≤ N_w M cSpace At Dt w
  seenCount_le : st.scan.seenCount ≤ N_w M cSpace At Dt w
  seenSum_le : st.scan.seenSum ≤ N_w M cSpace At Dt w * maxDfsW M cSpace At Dt w
  gMinW_le : st.scan.gMinW ≤ maxDfsW M cSpace At Dt w
  dfsCur_le : st.dfs.dfsCur ≤ N_w M cSpace At Dt w
  dfsW_le : st.dfs.dfsW ≤ maxDfsW M cSpace At Dt w
  pushVal_le : st.dfs.pushVal ≤ N_w M cSpace At Dt w
  popAcc_le : st.dfs.popAcc ≤ N_w M cSpace At Dt w
  guessRem_le : st.dfs.guessRem ≤ (cfg_w M cSpace At Dt w).gateBits
  guessVal_lt : st.dfs.guessVal < 2 ^ ((cfg_w M cSpace At Dt w).gateBits - st.dfs.guessRem)
  stack_inv : dfsStackInv M cSpace At Dt w st stk
  -- Extra invariant when `outerMode = 1`: `layerM < R + 1` so `layerM + 1 ≤ R + 1`.
  mode1_layer : st.outer.outerMode = 1 → st.outer.layerM < R_w At Dt w + 1
  -- Extra invariant for `seenCount`/`seenSum`: bounded by `candU` (or `candU + 1` in `orCheck1/2`).
  seenCount_cand : st.scan.seenCount ≤ st.scan.candU + st.phase.isOrCheck.toNat
  seenSum_cand :
    st.scan.seenSum ≤ (st.scan.candU + st.phase.isOrCheck.toNat) * maxDfsW M cSpace At Dt w
  -- In `scanBranch`, `orCheck1`, `orCheck2`, and DFS phases, `candU < N_w`.
  orCheck_candLt : st.phase.inCand = true → st.scan.candU < N_w M cSpace At Dt w
  -- In all scan, scanReturn, and DFS phases, `outerGate < N_w`.
  inScan_gateLt : st.phase.inScan = true → st.outer.outerGate < N_w M cSpace At Dt w
  -- In `dfsOrQ1`/`dfsOrQ2`, `guessVal < N_w`.
  orQ_guessLt : st.phase.isDfsOrQ = true → st.dfs.guessVal < N_w M cSpace At Dt w
  -- In `dfsOrQ2`, `qBit1` equals the first query bit for `dfsCur`.
  dfsOrQ2_qBit1 : st.phase = .dfsOrQ2 →
    st.dfs.qBit1 = w.getD (orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
      (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w) st.dfs.dfsCur) false

private theorem stateBound_init :
    StateBound M cSpace At Dt w
      { cfg := cfg_w M cSpace At Dt w
        phase := .initSeed
        resultAccept := false
        outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
        scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
        dfs := ⟨0, 0, 0, false, 0, 0, 0, false⟩ } [] where
  cfg_eq := rfl
  seed_lt := Nat.two_pow_pos _
  layerM_le := Nat.zero_le _
  outerMode_le := Nat.zero_le _
  outerGate_le := Nat.zero_le _
  curCount_le := Nat.zero_le _
  nextCount_le := Nat.zero_le _
  curSum_le := Nat.zero_le _
  nextSum_le := Nat.zero_le _
  andLeftW_le := Nat.zero_le _
  targetOr_le := Nat.zero_le _
  scanSlot_le := Nat.zero_le _
  candU_le := Nat.zero_le _
  seenCount_le := Nat.zero_le _
  seenSum_le := Nat.zero_le _
  gMinW_le := Nat.zero_le _
  dfsCur_le := Nat.zero_le _
  dfsW_le := Nat.zero_le _
  pushVal_le := Nat.zero_le _
  popAcc_le := Nat.zero_le _
  guessRem_le := Nat.zero_le _
  guessVal_lt := Nat.two_pow_pos _
  stack_inv := rfl
  mode1_layer := by simp
  seenCount_cand := Nat.zero_le _
  seenSum_cand := Nat.zero_le _
  orCheck_candLt := nofun
  inScan_gateLt := nofun
  orQ_guessLt := nofun
  dfsOrQ2_qBit1 := nofun

private theorem gateChild1_C_w_le (g : Fin (N_w M cSpace At Dt w))
    (htag : gateKindTag (S_w M cSpace w) (R_w At Dt w) g.val = 1 ∨
      gateKindTag (S_w M cSpace w) (R_w At Dt w) g.val = 2) :
    gateChild1 (S_w M cSpace w) (R_w At Dt w)
      (startSurfID M.withEmptyStackHalt w.length (sN cSpace w)) g.val ≤
      N_w M cSpace At Dt w := by
  have hgk := gateKind_C_w M cSpace At Dt w g
  cases hk : (C_w M cSpace At Dt w).kind g with
  | leaf b =>
    cases b
    · rw [hk] at hgk; exact hgk.elim
    · rw [hk] at hgk; rcases htag with h | h <;> rw [hgk] at h <;> cases h
  | or => rw [hk] at hgk; rcases htag with h | h <;> rw [hgk] at h <;> cases h
  | and inp =>
    cases inp with
    | unary c => rw [hk] at hgk; rw [hgk.2]; exact c.isLt.le
    | binary l _ => rw [hk] at hgk; obtain ⟨_, hl, _⟩ := hgk; rw [hl]; exact l.isLt.le

/-! ### `StateBound` frame-preservation constructors -/

section StateBoundFrames

variable {M : AuxPDA k Bool StackSym State} {cSpace At Dt : ℕ} {w : List Bool}

private lemma StateBound.seen_notOC {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase.isOrCheck = false) :
    st.scan.seenCount ≤ st.scan.candU ∧
    st.scan.seenSum ≤ st.scan.candU * maxDfsW M cSpace At Dt w :=
  ⟨by simpa [hph] using hb.seenCount_cand, by simpa [hph] using hb.seenSum_cand⟩

private lemma StateBound.dfsStack_of_eq {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase = .dfsStep ∨ st.phase = .dfsPopDone ∨
      st.phase = .dfsGuessOr ∨ st.phase = .dfsOrQ1 ∨ st.phase = .dfsOrQ2) :
    ∃ (cur : Fin (N_w M cSpace At Dt w)) (gs : List (Fin (N_w M cSpace At Dt w))),
      st.dfs.dfsCur = cur.val ∧ stk = encodeGateStack gs ∧
      st.dfs.dfsW + (C_w M cSpace At Dt w).dfsPotential cur gs * maxGateW M cSpace At Dt w ≤
        maxDfsW M cSpace At Dt w := by
  have h := hb.stack_inv
  unfold dfsStackInv at h
  rcases hph with hph | hph | hph | hph | hph <;> rw [hph] at h <;> exact h

private lemma StateBound.toHalt {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase.isOrCheck = false)
    {ph : ScanPhase} (hph' : ph = .haltReject ∨ ph = .haltDone) (res : Bool := st.resultAccept) :
    StateBound M cSpace At Dt w { st with phase := ph, resultAccept := res } stk := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  rcases hph' with rfl | rfl <;>
    exact { hb with
      stack_inv := trivial, seenCount_cand := hsc, seenSum_cand := hss
      orCheck_candLt := nofun, inScan_gateLt := nofun, orQ_guessLt := nofun
      dfsOrQ2_qBit1 := nofun }

private lemma StateBound.toOuter {st : ScanState}
    (hb : StateBound M cSpace At Dt w st []) (hph : st.phase.isOrCheck = false)
    {ph : ScanPhase} (hph' : ph = .outerLoop ∨ ph = .initSeed) {o' : OuterState}
    (hsd : o'.seed < 2 ^ ℓ_w M cSpace At Dt w := by exact hb.seed_lt)
    (hlm : o'.layerM ≤ R_w At Dt w + 1 := by exact hb.layerM_le)
    (hmd : o'.outerMode ≤ 1 := by exact hb.outerMode_le)
    (hog : o'.outerGate ≤ N_w M cSpace At Dt w := by exact hb.outerGate_le)
    (hcc : o'.curCount ≤ N_w M cSpace At Dt w := by exact hb.curCount_le)
    (hnc : o'.nextCount ≤ o'.outerGate := by exact hb.nextCount_le)
    (hcs : o'.curSum ≤ 3 * N_w M cSpace At Dt w * maxDfsW M cSpace At Dt w := by exact hb.curSum_le)
    (hns : o'.nextSum ≤ o'.outerGate * (3 * maxDfsW M cSpace At Dt w) := by exact hb.nextSum_le)
    (halw : o'.andLeftW ≤ maxDfsW M cSpace At Dt w := by exact hb.andLeftW_le)
    (hm1 : o'.outerMode = 1 → o'.layerM < R_w At Dt w + 1 := by exact hb.mode1_layer) :
    StateBound M cSpace At Dt w { st with phase := ph, outer := o' } [] := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  rcases hph' with rfl | rfl <;>
    exact { hb with
      seed_lt := hsd, layerM_le := hlm, outerMode_le := hmd, outerGate_le := hog,
      curCount_le := hcc, nextCount_le := hnc, curSum_le := hcs, nextSum_le := hns,
      andLeftW_le := halw, stack_inv := rfl, mode1_layer := hm1,
      seenCount_cand := hsc, seenSum_cand := hss,
      orCheck_candLt := nofun, inScan_gateLt := nofun, orQ_guessLt := nofun,
      dfsOrQ2_qBit1 := nofun }

private lemma StateBound.stepOuterGate {st : ScanState}
    (hb : StateBound M cSpace At Dt w st []) (hph : st.phase.isOrCheck = false)
    (hOG : st.outer.outerGate < N_w M cSpace At Dt w)
    {nc ns : ℕ} (hnc : nc ≤ st.outer.outerGate + 1)
    (hns : ns ≤ (st.outer.outerGate + 1) * (3 * maxDfsW M cSpace At Dt w)) :
    StateBound M cSpace At Dt w
      { st with phase := .outerLoop
                outer := { st.outer with outerGate := st.outer.outerGate + 1,
                                         nextCount := nc, nextSum := ns } } [] :=
  hb.toOuter hph (Or.inl rfl) (hog := hOG) (hnc := hnc) (hns := hns)

private lemma StateBound.enterScan {st : ScanState}
    (hb : StateBound M cSpace At Dt w st [])
    (hOG : st.outer.outerGate < N_w M cSpace At Dt w)
    {alw tgt slot : ℕ} (halw : alw ≤ maxDfsW M cSpace At Dt w)
    (htgt : tgt ≤ N_w M cSpace At Dt w) (hslot : slot ≤ 3) :
    StateBound M cSpace At Dt w
      { st with phase := .scanGate
                outer := { st.outer with andLeftW := alw }
                scan := ⟨tgt, slot, 0, 0, 0, false, 0, false⟩ } [] :=
  { hb with
    andLeftW_le := halw, targetOr_le := htgt, scanSlot_le := hslot
    candU_le := Nat.zero_le _, seenCount_le := Nat.zero_le _
    seenSum_le := Nat.zero_le _, gMinW_le := Nat.zero_le _
    stack_inv := rfl, seenCount_cand := Nat.zero_le _, seenSum_cand := Nat.zero_le _
    orCheck_candLt := nofun, inScan_gateLt := fun _ => hOG
    orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }

private lemma StateBound.nextScanCand {st : ScanState}
    (hb : StateBound M cSpace At Dt w st [])
    (hOG : st.outer.outerGate < N_w M cSpace At Dt w)
    (hU : st.scan.candU < N_w M cSpace At Dt w)
    {gf gt : Bool} {gmw : ℕ} (hgmw : gmw ≤ maxDfsW M cSpace At Dt w)
    (hsc : st.scan.seenCount ≤ st.scan.candU + 1)
    (hss : st.scan.seenSum ≤ (st.scan.candU + 1) * maxDfsW M cSpace At Dt w) :
    StateBound M cSpace At Dt w
      { st with phase := .scanGate
                scan := { st.scan with
                  candU := st.scan.candU + 1, gFound := gf, gMinW := gmw, gTie := gt } } [] :=
  { hb with
    candU_le := hU, gMinW_le := hgmw, stack_inv := rfl
    seenCount_cand := hsc, seenSum_cand := hss
    orCheck_candLt := nofun, inScan_gateLt := fun _ => hOG
    orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }

private lemma StateBound.stepDfs {st : ScanState} {stk stk' : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase.isOrCheck = false)
    (hOG : st.outer.outerGate < N_w M cSpace At Dt w)
    (hU : st.scan.candU < N_w M cSpace At Dt w)
    {ph' : ScanPhase} (hOC' : ph'.isOrCheck = false := by rfl)
    (hOrQ' : ph'.isDfsOrQ = false := by rfl) (hNotQ2 : ph' ≠ .dfsOrQ2 := by decide)
    {d' : DfsState}
    (hcur : d'.dfsCur ≤ N_w M cSpace At Dt w := by exact hb.dfsCur_le)
    (hw : d'.dfsW ≤ maxDfsW M cSpace At Dt w := by exact hb.dfsW_le)
    (hpv : d'.pushVal ≤ N_w M cSpace At Dt w := by exact hb.pushVal_le)
    (hpa : d'.popAcc ≤ N_w M cSpace At Dt w := by exact hb.popAcc_le)
    (hgr : d'.guessRem ≤ (cfg_w M cSpace At Dt w).gateBits := by exact hb.guessRem_le)
    (hgv : d'.guessVal < 2 ^ ((cfg_w M cSpace At Dt w).gateBits - d'.guessRem) := by
      exact hb.guessVal_lt)
    (hstk : dfsStackInv M cSpace At Dt w { st with phase := ph', dfs := d' } stk') :
    StateBound M cSpace At Dt w { st with phase := ph', dfs := d' } stk' := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  exact { hb with
    dfsCur_le := hcur, dfsW_le := hw, pushVal_le := hpv, popAcc_le := hpa
    guessRem_le := hgr, guessVal_lt := hgv, stack_inv := hstk
    seenCount_cand := by simpa [hOC'] using hsc
    seenSum_cand := by simpa [hOC'] using hss
    orCheck_candLt := fun _ => hU, inScan_gateLt := fun _ => hOG
    orQ_guessLt := fun h => by rw [hOrQ'] at h; exact nomatch h
    dfsOrQ2_qBit1 := fun h => (hNotQ2 h).elim }

private lemma StateBound.stepOrQ {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase.isOrCheck = false)
    (hOG : st.outer.outerGate < N_w M cSpace At Dt w)
    (hU : st.scan.candU < N_w M cSpace At Dt w)
    {ph' : ScanPhase} (hph' : ph' = .dfsOrQ1 ∨ ph' = .dfsOrQ2)
    (qb : Bool) (hgv : st.dfs.guessVal < N_w M cSpace At Dt w)
    (hq1 : ph' = .dfsOrQ2 → qb = w.getD (orChildQuery1 (k := k) (StackSym := StackSym)
      (State' := Option State) (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w)
      st.dfs.dfsCur) false)
    (hstk : dfsStackInv M cSpace At Dt w
      { st with phase := ph', dfs := { st.dfs with qBit1 := qb } } stk) :
    StateBound M cSpace At Dt w
      { st with phase := ph', dfs := { st.dfs with qBit1 := qb } } stk := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  rcases hph' with rfl | rfl <;>
    exact { hb with
      stack_inv := hstk, seenCount_cand := hsc, seenSum_cand := hss
      orCheck_candLt := fun _ => hU, inScan_gateLt := fun _ => hOG
      orQ_guessLt := fun _ => hgv, dfsOrQ2_qBit1 := hq1 }

end StateBoundFrames

private theorem stateBound_step_dfsCore {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase = .dfsStep) :
    let st' := (mach M cSpace targetAccept).stepState w st stk b
    StateBound M cSpace At Dt w st'
      (applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk) := by
  rcases st with ⟨cfg, phase, res, outer, scan, dfs⟩
  have hcfg : cfg = cfg_w M cSpace At Dt w := hb.cfg_eq
  subst hcfg
  dsimp only at hph
  subst hph
  intro st'
  let C := C_w M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  obtain ⟨cur, gs, hcurEq, hstkEq, hpot⟩ := hb.dfsStack_of_eq (Or.inl rfl)
  dsimp only at hcurEq hpot
  have hOGlt := hb.inScan_gateLt rfl
  have hUlt := hb.orCheck_candLt rfl
  have hgk := gateKind_C_w M cSpace At Dt w cur
  change match C.kind cur with | _ => _ at hgk
  simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase,
    cfg_w_fields, hcurEq]
  match hk : C.kind cur with
  | .leaf false => rw [hk] at hgk; exact hgk.elim
  | .leaf true =>
    rw [hk] at hgk
    simp only [hgk, ↓reduceIte]
    cases gs with
    | nil =>
      obtain ⟨hSC, hSS⟩ := hb.seen_notOC rfl
      dsimp only at hSC hSS hUlt
      simp only [hstkEq, encodeGateStack, List.head?_nil]
      refine { hb with
        seenCount_le := by dsimp only; omega,
        seenSum_le := by
          calc scan.seenSum + dfs.dfsW
              ≤ scan.candU * D + D := Nat.add_le_add hSS hb.dfsW_le
            _ = (scan.candU + 1) * D := by ring
            _ ≤ N_w M cSpace At Dt w * D := Nat.mul_le_mul_right D hUlt,
        stack_inv := rfl,
        seenCount_cand := Nat.succ_le_succ hSC,
        seenSum_cand := by
          dsimp only [ScanPhase.isOrCheck, Bool.toNat, cond]
          calc scan.seenSum + dfs.dfsW
              ≤ scan.candU * D + D := Nat.add_le_add hSS hb.dfsW_le
            _ = (scan.candU + 1) * D := by ring,
        orCheck_candLt := fun _ => hUlt, inScan_gateLt := fun _ => hOGlt
        orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }
    | cons r tail =>
      have hpotTail : C.dfsPotential r tail ≤ C.dfsPotential cur (r :: tail) := by
        unfold LayeredSemiUnboundedCircuit.dfsPotential
        simp only [List.map_cons, List.sum_cons]
        omega
      have hpotR : dfs.dfsW + C.dfsPotential r tail * W ≤ D :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right W hpotTail) _).trans hpot
      cases hbits : bitsOfNat r.val with
      | nil =>
        have hr0 : r.val = 0 := by
          have := foldl_bitsOfNat r.val
          rw [hbits] at this
          exact this.symm
        have hstkNone : stk = none :: encodeGateStack tail := by
          simpa only [encodeGateStack, pushEncodedNat, hbits, List.map_nil, List.nil_append]
            using hstkEq
        simp only [hstkNone, List.head?_cons]
        exact hb.stepDfs rfl hOGlt hUlt (hcur := Nat.zero_le _)
          (hstk := ⟨r, tail, hr0.symm, rfl, hpotR⟩)
      | cons bit bs =>
        have hstkBit : stk = some bit :: (bs.map some ++ (none :: encodeGateStack tail)) := by
          simpa only [encodeGateStack, pushEncodedNat, hbits, List.map_cons, List.cons_append]
            using hstkEq
        have hfold : bs.foldl (fun a x => 2 * a + x.toNat) bit.toNat = r.val := by
          have := foldl_bitsOfNat r.val
          rw [hbits] at this
          simpa [List.foldl_cons] using this
        simp only [hstkBit, List.head?_cons]
        exact hb.stepDfs rfl hOGlt hUlt (hcur := cur.isLt.le)
          (hpa := ((le_foldl_bitsOfNat bs bit.toNat).trans_eq hfold).trans r.isLt.le)
          (hstk := ⟨r, tail, bs, rfl, hfold, hpotR⟩)
  | .and (.unary c) =>
    rw [hk] at hgk
    obtain ⟨htag1, hc1⟩ := hgk
    have hpotDec : C.dfsPotential c gs + 1 ≤ C.dfsPotential cur gs := by
      have h1 := C.layer_andUnary hk
      unfold LayeredSemiUnboundedCircuit.dfsPotential
      have hpow : 2 ^ (C.layer c + 1) < 2 ^ (C.layer cur + 1) :=
        Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      have := Nat.one_le_two_pow (n := C.layer c + 1)
      omega
    have hwLt := evalGateWeight_lt_maxGateW M cSpace At Dt w hb.cfg_eq hb.seed_lt cur
    have hpotNew : (dfs.dfsW + evalGateWeight (cfg_w M cSpace At Dt w) outer.seed cur.val) +
        C.dfsPotential c gs * W ≤ D := by
      have := Nat.mul_le_mul_right W hpotDec
      rw [Nat.add_mul, one_mul] at this
      dsimp only [C, W, D] at this hwLt ⊢
      omega
    simp only [htag1, hc1, Nat.one_ne_zero, ↓reduceIte]
    exact hb.stepDfs rfl hOGlt hUlt (hcur := c.isLt.le) (hw := by dsimp only; omega)
      (hstk := ⟨c, gs, rfl, hstkEq, hpotNew⟩)
  | .and (.binary l r) =>
    rw [hk] at hgk
    obtain ⟨htag2, hc1, hc2⟩ := hgk
    have hpotDec : C.dfsPotential l (r :: gs) + 1 ≤ C.dfsPotential cur gs := by
      have hlr := C.layer_andBinary hk
      simp only [LayeredSemiUnboundedCircuit.dfsPotential, List.map_cons, List.sum_cons]
      rw [hlr.1, hlr.2, pow_succ, mul_two]
      have : 1 ≤ 2 ^ C.layer cur := Nat.one_le_two_pow
      omega
    have hwLt := evalGateWeight_lt_maxGateW M cSpace At Dt w hb.cfg_eq hb.seed_lt cur
    have hpotNew : (dfs.dfsW + evalGateWeight (cfg_w M cSpace At Dt w) outer.seed cur.val) +
        C.dfsPotential l (r :: gs) * W ≤ D := by
      have := Nat.mul_le_mul_right W hpotDec
      rw [Nat.add_mul, one_mul] at this
      dsimp only [C, W, D] at this hwLt ⊢
      omega
    simp only [htag2, hc1, hc2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact hb.stepDfs rfl hOGlt hUlt (hcur := l.isLt.le) (hw := by dsimp only; omega)
      (hpv := r.isLt.le)
      (hstk := ⟨l, r, gs, rfl, le_rfl, by simp only [pushEncodedNat, hstkEq]; rfl, hpotNew⟩)
  | .or =>
    rw [hk] at hgk
    simp only [hgk, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    exact hb.stepDfs rfl hOGlt hUlt (hcur := cur.isLt.le) (hgr := le_rfl)
      (hgv := Nat.two_pow_pos _) (hstk := ⟨cur, gs, rfl, hstkEq, hpot⟩)

private theorem stateBound_step_dfsPushPop {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase = .dfsPushDelim ∨ st.phase = .dfsPushBit ∨
      st.phase = .dfsPopBit ∨ st.phase = .dfsPopDone) :
    let st' := (mach M cSpace targetAccept).stepState w st stk b
    StateBound M cSpace At Dt w st'
      (applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk) := by
  intro st'
  let C := C_w M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  have hnotOC : st.phase.isOrCheck = false := by
    rcases hph with h | h | h | h <;> rw [h] <;> rfl
  have hOGlt := hb.inScan_gateLt (by rcases hph with h | h | h | h <;> rw [h] <;> rfl)
  have hUlt := hb.orCheck_candLt (by rcases hph with h | h | h | h <;> rw [h] <;> rfl)
  have hpush (hp : st.phase = .dfsPushDelim ∨ st.phase = .dfsPushBit) :
      StateBound M cSpace At Dt w st'
        (applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk) := by
    obtain ⟨cur, r, gs, hcurEq, hpvLe, hstkEq, hpot⟩ :
        ∃ (cur r : Fin (N_w M cSpace At Dt w)) (gs : List (Fin (N_w M cSpace At Dt w))),
          st.dfs.dfsCur = cur.val ∧ st.dfs.pushVal ≤ r.val ∧
          (bitsOfNat st.dfs.pushVal).map some ++ stk =
            pushEncodedNat r.val (encodeGateStack gs) ∧
          st.dfs.dfsW + C.dfsPotential cur (r :: gs) * W ≤ D := by
      have h := hb.stack_inv
      unfold dfsStackInv at h
      rcases hp with hp | hp <;> rw [hp] at h <;> exact h
    have hstepEq : st' = if st.dfs.pushVal = 0 then { st with phase := .dfsStep }
        else { st with phase := .dfsPushBit,
                       dfs := { st.dfs with pushVal := st.dfs.pushVal / 2,
                                            pushBit := decide (st.dfs.pushVal % 2 = 1) } } := by
      rcases hp with hp | hp <;>
        simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hp]
    rw [hstepEq]
    by_cases hp0 : st.dfs.pushVal = 0
    · simp only [hp0, ↓reduceIte]
      have hstkFin : stk = encodeGateStack (r :: gs) := by
        simpa only [hp0, bitsOfNat, Nat.zero_bits, List.reverse_nil, List.map_nil,
          List.nil_append, encodeGateStack] using hstkEq
      exact hb.stepDfs hnotOC hOGlt hUlt (hstk := ⟨cur, r :: gs, hcurEq, hstkFin, hpot⟩)
    · simp only [hp0, ↓reduceIte]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      have hbitsEq : (bitsOfNat (st.dfs.pushVal / 2)).map some ++
          (some (decide (st.dfs.pushVal % 2 = 1)) :: stk) =
          pushEncodedNat r.val (encodeGateStack gs) := by
        rw [← hstkEq, hm, bitsOfNat_succ, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
      exact hb.stepDfs hnotOC hOGlt hUlt (hpv := (Nat.div_le_self _ 2).trans hb.pushVal_le)
        (hstk := ⟨cur, r, gs, hcurEq, (Nat.div_le_self _ 2).trans hpvLe, hbitsEq, hpot⟩)
  rcases hph with hph | hph | hph | hph
  · exact hpush (Or.inl hph)
  · exact hpush (Or.inr hph)
  · obtain ⟨r, gs, bs, hstkEq, hfold, hpot⟩ :
        ∃ (r : Fin (N_w M cSpace At Dt w)) (gs : List (Fin (N_w M cSpace At Dt w)))
          (bs : List Bool),
          stk = bs.map some ++ (none :: encodeGateStack gs) ∧
          bs.foldl (fun a b => 2 * a + b.toNat) st.dfs.popAcc = r.val ∧
          st.dfs.dfsW + C.dfsPotential r gs * W ≤ D := by
      have h := hb.stack_inv
      unfold dfsStackInv at h
      rw [hph] at h
      exact h
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph]
    cases bs with
    | nil =>
      have hstkNone : stk = none :: encodeGateStack gs := by simpa using hstkEq
      have hpaEq : st.dfs.popAcc = r.val := by simpa using hfold
      simp only [hstkNone, List.head?_cons]
      exact hb.stepDfs hnotOC hOGlt hUlt (hcur := hpaEq ▸ r.isLt.le)
        (hstk := ⟨r, gs, hpaEq, rfl, hpot⟩)
    | cons bit bs' =>
      have hstkBit : stk = some bit :: (bs'.map some ++ (none :: encodeGateStack gs)) := by
        simpa using hstkEq
      have hfold' : bs'.foldl (fun a x => 2 * a + x.toNat) (2 * st.dfs.popAcc + bit.toNat) =
        r.val := by simpa [List.foldl_cons] using hfold
      simp only [hstkBit, List.head?_cons]
      exact hb.stepDfs hnotOC hOGlt hUlt
        (hpa := ((le_foldl_bitsOfNat bs' _).trans_eq hfold').trans r.isLt.le)
        (hstk := ⟨r, gs, bs', rfl, hfold', hpot⟩)
  · obtain ⟨r, gs, hcurEq, hstkEq, hpot⟩ := hb.dfsStack_of_eq (Or.inr (Or.inl hph))
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph]
    exact hb.stepDfs hnotOC hOGlt hUlt (hstk := ⟨r, gs, hcurEq, hstkEq, hpot⟩)

private theorem stateBound_step_dfsOr {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase = .dfsGuessOr ∨ st.phase = .dfsOrQ1 ∨ st.phase = .dfsOrQ2) :
    let st' := (mach M cSpace targetAccept).stepState w st stk b
    StateBound M cSpace At Dt w st'
      (applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk) := by
  rcases st with ⟨cfg, phase, res, outer, scan, dfs⟩
  have hcfg : cfg = cfg_w M cSpace At Dt w := hb.cfg_eq
  subst hcfg
  dsimp only at hph
  intro st'
  let C := C_w M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  have hOGlt := hb.inScan_gateLt (by rcases hph with h | h | h <;> rw [h] <;> rfl)
  have hUlt := hb.orCheck_candLt (by rcases hph with h | h | h <;> rw [h] <;> rfl)
  obtain ⟨cur, gs, hcurEq, hstkEq, hpot⟩ := hb.dfsStack_of_eq (Or.inr (Or.inr hph))
  dsimp only at hcurEq hpot
  rcases hph with rfl | rfl | rfl
  · simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, cfg_w_fields]
    split_ifs with hrem hval
    · have hsub : (cfg_w M cSpace At Dt w).gateBits - (dfs.guessRem - 1) =
          ((cfg_w M cSpace At Dt w).gateBits - dfs.guessRem) + 1 := by
        have := hb.guessRem_le
        dsimp only at this
        omega
      have hgvLt : 2 * dfs.guessVal + b.toNat <
          2 ^ ((cfg_w M cSpace At Dt w).gateBits - (dfs.guessRem - 1)) := by
        rw [hsub, pow_succ, mul_two]
        have := hb.guessVal_lt
        dsimp only at this
        have : b.toNat ≤ 1 := by cases b <;> decide
        omega
      exact hb.stepDfs rfl hOGlt hUlt (hgr := (Nat.sub_le _ 1).trans hb.guessRem_le)
        (hgv := hgvLt) (hstk := ⟨cur, gs, hcurEq, hstkEq, hpot⟩)
    · exact hb.stepOrQ rfl hOGlt hUlt (Or.inl rfl) dfs.qBit1 hval nofun
        ⟨cur, gs, hcurEq, hstkEq, hpot⟩
    · exact hb.toHalt rfl (Or.inl rfl)
  · have hgvLt := hb.orQ_guessLt rfl
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, scanQuery,
      cfg_w_fields, ↓reduceIte]
    exact hb.stepOrQ rfl hOGlt hUlt (Or.inr rfl) _ hgvLt
      (fun _ => by simp only [List.getD_eq_getElem?_getD]) ⟨cur, gs, hcurEq, hstkEq, hpot⟩
  · have hgvLt := hb.orQ_guessLt rfl
    have hq1 := hb.dfsOrQ2_qBit1 rfl
    dsimp only at hq1
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, scanQuery,
      cfg_w_fields, reduceCtorEq, ↓reduceIte]
    split_ifs with hok
    · have hch : C.orChild cur ⟨dfs.guessVal, hgvLt⟩ := by
        refine (orChildBool_eq M.withEmptyStackHalt w (sN cSpace w) (R_w At Dt w) cur
          ⟨dfs.guessVal, hgvLt⟩).mp ?_
        simpa only [hcurEq, hq1, List.getD_eq_getElem?_getD] using hok
      have hkindOr : C.kind cur = .or := by
        rw [← (balancedGateEquivFin (S_w M cSpace w) (R_w At Dt w)).apply_symm_apply cur] at hch ⊢
        generalize (balancedGateEquivFin _ _).symm cur = bg at hch ⊢
        rw [← (balancedGateEquivFin (S_w M cSpace w) (R_w At Dt w)).apply_symm_apply
          ⟨dfs.guessVal, hgvLt⟩] at hch
        generalize (balancedGateEquivFin _ _).symm ⟨dfs.guessVal, hgvLt⟩ = bc at hch
        simp only [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex,
          balancedCircuit, Equiv.symm_apply_apply] at hch ⊢
        cases bg <;> simp [BalancedGate.orChild, BalancedGate.kind, GateKind.map] at hch ⊢
      have hpotDec : C.dfsPotential ⟨dfs.guessVal, hgvLt⟩ gs ≤ C.dfsPotential cur gs := by
        have h1 := C.layer_orChild hkindOr hch
        unfold LayeredSemiUnboundedCircuit.dfsPotential
        have hpow : 2 ^ (C.layer ⟨dfs.guessVal, hgvLt⟩ + 1) ≤ 2 ^ (C.layer cur + 1) :=
          Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        omega
      exact hb.stepDfs rfl hOGlt hUlt (hcur := hgvLt.le)
        (hstk := ⟨⟨dfs.guessVal, hgvLt⟩, gs, rfl, hstkEq,
          (Nat.add_le_add_left (Nat.mul_le_mul_right W hpotDec) _).trans hpot⟩)
    · exact hb.toHalt rfl (Or.inl rfl)

private theorem stateBound_step {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk)
    (hlive : (mach M cSpace targetAccept).halted st = false) :
    let st' := (mach M cSpace targetAccept).stepState w st stk b
    StateBound M cSpace At Dt w st'
      (applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk) := by
  rcases st with ⟨cfg, phase, res, outer, scan, dfs⟩
  have hcfg : cfg = cfg_w M cSpace At Dt w := hb.cfg_eq
  subst hcfg
  intro st'
  let C := C_w M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  have hWpos : 0 < W := maxGateW_pos M cSpace At Dt w
  have hNpos : 3 ≤ N_w M cSpace At Dt w := (Nat.le_add_left 3 _).trans (le_balancedGateCount _ _)
  have hDgeW : W ≤ D := Nat.le_mul_of_pos_left W (Nat.two_pow_pos _)
  cases phase with
  | haltReject | haltDone => simp [mach, scanMachine, scanHalted] at hlive
  | initSeed =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hwt1 : evalGateWeight (cfg_w M cSpace At Dt w) outer.seed 1 < W :=
      evalGateWeight_lt_maxGateW M cSpace At Dt w rfl hb.seed_lt ⟨1, by omega⟩
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase]
    exact hb.toOuter rfl (Or.inl rfl) (hlm := Nat.zero_le _) (hmd := Nat.zero_le _)
      (hog := Nat.zero_le _) (hcc := by dsimp only; omega) (hnc := Nat.zero_le _)
      (hcs := (hwt1.le.trans hDgeW).trans (Nat.le_mul_of_pos_left D (by omega)))
      (hns := Nat.zero_le _) (halw := Nat.zero_le _)
      (hm1 := by simp only [zero_ne_one, IsEmpty.forall_iff])
  | outerLoop =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, cfg_w_fields]
    split_ifs with hM0 hOG1 hL1 hMLt hOG2 hL2 hT1 hT2
    · exact hb.enterScan hOG1 hb.andLeftW_le hOG1.le (by decide)
    · exact hb.stepOuterGate rfl hOG1 (hb.nextCount_le.trans (Nat.le_succ _))
        (hb.nextSum_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    · exact hb.toOuter rfl (Or.inl rfl) (hmd := le_rfl) (hog := Nat.zero_le _)
        (hnc := Nat.zero_le _) (hns := Nat.zero_le _) (halw := Nat.zero_le _) (hm1 := fun _ => hMLt)
    · exact hb.toHalt rfl (Or.inl rfl)
    · exact hb.enterScan hOG2 hb.andLeftW_le
        (gateChild1_C_w_le M cSpace At Dt w ⟨outer.outerGate, hOG2⟩ (Or.inl hT1)) (by decide)
    · exact hb.enterScan hOG2 hb.andLeftW_le
        (gateChild1_C_w_le M cSpace At Dt w ⟨outer.outerGate, hOG2⟩ (Or.inr hT2)) (by decide)
    · exact hb.toHalt rfl (Or.inl rfl)
    · exact hb.stepOuterGate rfl hOG2 (hb.nextCount_le.trans (Nat.le_succ _))
        (hb.nextSum_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    · have hm1 : outer.outerMode = 1 := by have := hb.outerMode_le; dsimp only at this; omega
      exact hb.toOuter rfl (Or.inl rfl) (hlm := hb.mode1_layer hm1) (hmd := Nat.zero_le _)
        (hog := Nat.zero_le _) (hcc := hb.nextCount_le.trans hb.outerGate_le) (hnc := Nat.zero_le _)
        (hcs := hb.nextSum_le.trans (by
          have := Nat.mul_le_mul_right (3 * D) hb.outerGate_le
          dsimp only [D] at this
          linarith))
        (hns := Nat.zero_le _) (halw := Nat.zero_le _)
        (hm1 := by simp only [zero_ne_one, IsEmpty.forall_iff])
  | scanGate =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt rfl
    obtain ⟨hSC, hSS⟩ := hb.seen_notOC rfl
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, cfg_w_fields]
    split_ifs with hU hL hMatch
    · exact hb.stepDfs rfl hOGlt hU (hstk := rfl)
    · exact hb.nextScanCand hOGlt hU hb.gMinW_le (hSC.trans (Nat.le_succ _))
        (hSS.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    · exact { hb with
        stack_inv := rfl, seenCount_cand := hSC, seenSum_cand := hSS
        orCheck_candLt := nofun, inScan_gateLt := fun _ => hOGlt
        orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }
    · exact hb.toHalt rfl (Or.inl rfl)
  | scanBranch =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt rfl
    have hUlt := hb.orCheck_candLt rfl
    obtain ⟨hSC, hSS⟩ := hb.seen_notOC rfl
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hb.nextScanCand hOGlt hUlt hb.gMinW_le (hSC.trans (Nat.le_succ _))
        (hSS.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    | true =>
      simp only [↓reduceIte]
      have hlayLe : C.layer ⟨scan.candU, hUlt⟩ ≤ 2 * R_w At Dt w + 4 :=
        balancedCircuitFin_layer_le ⟨scan.candU, hUlt⟩
      have hpotLe : C.dfsPotential ⟨scan.candU, hUlt⟩ [] ≤ 2 ^ (2 * R_w At Dt w + 5) := by
        unfold LayeredSemiUnboundedCircuit.dfsPotential
        have hpow : 2 ^ (C.layer ⟨scan.candU, hUlt⟩ + 1) ≤ 2 ^ (2 * R_w At Dt w + 5) :=
          Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp only [C] at hlayLe ⊢; omega)
        simp only [List.map_nil, List.sum_nil, add_zero]
        exact (Nat.sub_le _ 1).trans hpow
      exact hb.stepDfs rfl hOGlt hUlt (hcur := hUlt.le) (hw := Nat.zero_le _)
        (hstk := ⟨⟨scan.candU, hUlt⟩, [], rfl, rfl, by
          dsimp only [D, W, maxDfsW]
          simp only [zero_add]
          exact Nat.mul_le_mul_right _ hpotLe⟩)
  | dfsStep => exact stateBound_step_dfsCore M cSpace At Dt targetAccept w hb rfl
  | dfsPushDelim => exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inl rfl)
  | dfsPushBit =>
    exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inr (Or.inl rfl))
  | dfsPopBit =>
    exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inr (Or.inr (Or.inl rfl)))
  | dfsPopDone =>
    exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inr (Or.inr (Or.inr rfl)))
  | dfsGuessOr => exact stateBound_step_dfsOr M cSpace At Dt targetAccept w hb (Or.inl rfl)
  | dfsOrQ1 => exact stateBound_step_dfsOr M cSpace At Dt targetAccept w hb (Or.inr (Or.inl rfl))
  | dfsOrQ2 => exact stateBound_step_dfsOr M cSpace At Dt targetAccept w hb (Or.inr (Or.inr rfl))
  | orCheck1 =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt rfl
    have hUlt := hb.orCheck_candLt rfl
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase]
    exact { hb with
      stack_inv := rfl, seenCount_cand := hb.seenCount_cand, seenSum_cand := hb.seenSum_cand
      orCheck_candLt := fun _ => hUlt, inScan_gateLt := fun _ => hOGlt
      orQ_guessLt := nofun, dfsOrQ2_qBit1 := nofun }
  | orCheck2 =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt rfl
    have hUlt := hb.orCheck_candLt rfl
    have hSC : scan.seenCount ≤ scan.candU + 1 := hb.seenCount_cand
    have hSS : scan.seenSum ≤ (scan.candU + 1) * D := hb.seenSum_cand
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase]
    have hminLe :
      (if orChildBool M.withEmptyStackHalt (cfg_w M cSpace At Dt w).surfCount
        (cfg_w M cSpace At Dt w).rounds (cfg_w M cSpace At Dt w).inputLen
        (cSpace * (Nat.log2 (cfg_w M cSpace At Dt w).inputLen + 1)) scan.targetOr scan.candU
          dfs.qBit1
          ((w[scanQuery (k := k) (StackSym := StackSym) (State := State) cSpace
            ⟨cfg_w M cSpace At Dt w, .orCheck2, res, outer, scan, dfs⟩]?).getD false) = true then
        (⟨scan.gFound, scan.gMinW, scan.gTie⟩ : ScanOrResult).update dfs.dfsW
      else ⟨scan.gFound, scan.gMinW, scan.gTie⟩).minW ≤ D := by
      split_ifs
      · unfold ScanOrResult.update
        split_ifs <;> first | exact hb.dfsW_le | exact hb.gMinW_le
      · exact hb.gMinW_le
    exact hb.nextScanCand hOGlt hUlt hminLe hSC hSS
  | scanReturn =>
    have hstk : stk = [] := by simpa [dfsStackInv] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt rfl
    have hwtOG : evalGateWeight (cfg_w M cSpace At Dt w) outer.seed outer.outerGate < W :=
      evalGateWeight_lt_maxGateW M cSpace At Dt w rfl hb.seed_lt ⟨outer.outerGate, hOGlt⟩
    have hSkipOG := hb.stepOuterGate rfl hOGlt (hb.nextCount_le.trans (Nat.le_succ _))
      (hb.nextSum_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have hAddOG (delta : ℕ) (hd : delta ≤ 3 * D) := hb.stepOuterGate rfl hOGlt
      (Nat.succ_le_succ hb.nextCount_le) (by
        calc outer.nextSum + delta ≤ outer.outerGate * (3 * D) + 3 * D :=
              Nat.add_le_add hb.nextSum_le hd
          _ = (outer.outerGate + 1) * (3 * D) := by ring)
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, cfg_w_fields]
    split_ifs with hS0 hTie hSeedOk hTop hS1 hF1 hS2 hF2 hS3 hF3
    · exact hb.toOuter rfl (Or.inr rfl) (hsd := Nat.size_le.mp hSeedOk)
    · exact hb.toHalt rfl (Or.inl rfl)
    · exact hb.toHalt rfl (Or.inr rfl) (scan.gFound == targetAccept)
    · exact hSkipOG
    · exact hAddOG _ (by have := hb.gMinW_le; dsimp only at this; omega)
    · exact hSkipOG
    · exact hb.enterScan hOGlt hb.gMinW_le (gateChild2_lt_balancedGateCount _ _ _).le le_rfl
    · exact hSkipOG
    · exact hAddOG _ (by have := hb.andLeftW_le; have := hb.gMinW_le; dsimp only at *; omega)
    · exact hSkipOG
    · exact hb.toHalt rfl (Or.inl rfl)

private theorem reachable_stateBound {st : ScanState} {stk : List BitStackSym}
    (hreach : (mach M cSpace targetAccept).Reachable w
      { cfg := cfg_w M cSpace At Dt w
        phase := .initSeed
        resultAccept := false
        outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
        scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
        dfs := ⟨0, 0, 0, false, 0, 0, 0, false⟩ } st stk) :
    StateBound M cSpace At Dt w st stk := by
  induction hreach with
  | init => exact stateBound_init M cSpace At Dt w
  | det _ hlive _ ih => exact stateBound_step M cSpace At Dt targetAccept w ih hlive
  | branch _ hlive _ _ ih => exact stateBound_step M cSpace At Dt targetAccept w ih hlive

end FixedInput

/-! ### Polynomial abstract clock, `O(log n)` state-encoding bound, and native compilation -/

section Compile

variable {α : Type} {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

private noncomputable abbrev S_n (k : ℕ) (StackSym State : Type) [Fintype StackSym] [Fintype State]
    (cSpace n : ℕ) : ℕ :=
  surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n (cSpace * (Nat.log2 n + 1))

private abbrev R_n (At Dt n : ℕ) : ℕ :=
  roundsForSize (4 * (At * (n + 1) ^ Dt) + 3)

private noncomputable abbrev N_n (k : ℕ) (StackSym State : Type) [Fintype StackSym] [Fintype State]
    (cSpace At Dt n : ℕ) : ℕ :=
  balancedGateCount (S_n k StackSym State cSpace n) (R_n At Dt n)

private theorem polynomiallyBounded_circuit_params (cSpace At Dt : ℕ) :
    let R := R_n At Dt
    let N := N_n k StackSym State cSpace At Dt
    PolynomiallyBounded R ∧
    PolynomiallyBounded N ∧
    PolynomiallyBounded (fun n => 2 ^ (2 * R n + 5)) ∧
    PolynomiallyBounded (fun n => generatedGateWeightBound (N n) (R n + 2)) ∧
    PolynomiallyBounded (fun n => 2 ^ codeLength (N n) 0) := by
  intro R N
  obtain ⟨KR, hKR⟩ := rounds_le_mul_log At Dt
  have hpolyS : PolynomiallyBounded (S_n k StackSym State cSpace) :=
    polynomiallyBounded_surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) cSpace
  have hpolyR : PolynomiallyBounded R :=
    ((PolynomiallyBounded.const KR).mul (PolynomiallyBounded.id.add (.const 1))).mono_of_le fun n =>
      (hKR n).trans (Nat.mul_le_mul_left KR (Nat.add_le_add_right (Nat.log_le_self 2 n) 1))
  have hpolyN : PolynomiallyBounded N :=
    (((PolynomiallyBounded.const 6).mul (hpolyR.add (.const 1))).mul
      ((hpolyS.add (.const 1)).pow 6)).mono_of_le fun n => balancedGateCount_le _ _
  have hpoly2R : PolynomiallyBounded (fun n => 2 ^ (2 * R n + 5)) := by
    refine ((PolynomiallyBounded.const 32).mul
      (polynomiallyBounded_two_pow_mul_log (2 * KR))).mono_of_le fun n => ?_
    have h1 := hKR n
    calc 2 ^ (2 * R n + 5) = 32 * 2 ^ (2 * R n) := by rw [pow_add, Nat.mul_comm]; rfl
      _ ≤ 32 * 2 ^ (2 * KR * (Nat.log 2 n + 1)) :=
          Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right Nat.zero_lt_two (by nlinarith))
  obtain ⟨KN, hKN⟩ := size_poly_le_mul_log hpolyN
  have hlogN : ∀ n, Nat.log 2 (N n) + 1 ≤ (KN + 1) * (Nat.log 2 n + 1) := fun n => by
    have h1 := hKN n
    have h2 : Nat.log 2 (N n) ≤ Nat.size (N n) := by
      by_cases h0 : N n = 0
      · simp [h0]
      · have hp := (Nat.pow_log_le_self 2 h0).trans_lt (Nat.lt_size_self (N n))
        exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hp).le
    have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    nlinarith
  have hpolySeed : PolynomiallyBounded (fun n => 2 ^ codeLength (N n) 0) := by
    refine (polynomiallyBounded_two_pow_mul_log (268435456 * (KN + 1))).mono_of_le fun n => ?_
    have hcl : codeLength (N n) 0 ≤ 268435456 * (Nat.log 2 (N n) + 1) := by
      simpa using (codeLength_bounds (N n) 0).2
    exact Nat.pow_le_pow_right Nat.zero_lt_two
      (hcl.trans ((Nat.mul_le_mul_left _ (hlogN n)).trans (by rw [Nat.mul_assoc])))
  have hpolyW : PolynomiallyBounded (fun n => generatedGateWeightBound (N n) (R n + 2)) := by
    obtain ⟨Dw, hDw⟩ := generatedGateWeightBound_le_poly (KR + 2)
    have hpolyBase : PolynomiallyBounded fun n => (2 * (N n + 1)) ^ Dw :=
      ((PolynomiallyBounded.const 2).mul (hpolyN.add (.const 1))).pow Dw
    refine hpolyBase.mono_of_le fun n => ?_
    have hdepth : R n + 2 ≤ (KR + 2) * (Nat.log 2 (N n) + 1) := by
      have h1 := hKR n
      have hge : n + 2 ≤ S_n k StackSym State cSpace n :=
        input_add_two_le_surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n _
      have hgeN : S_n k StackSym State cSpace n + 3 ≤ N n := le_balancedGateCount _ _
      have hlogLe : Nat.log 2 n ≤ Nat.log 2 (N n) := Nat.log_mono_right (by omega)
      have hL : 1 ≤ Nat.log 2 (N n) + 1 := Nat.succ_pos _
      nlinarith
    exact hDw (N n) (R n + 2) hdepth
  exact ⟨hpolyR, hpolyN, hpoly2R, hpolyW, hpolySeed⟩

private theorem polyBounded_totalAbsTime (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) :
    PolyBounded (fun a => (enc a).length)
      (fun a => totalAbsTime M cSpace At Dt (enc a)) := by
  obtain ⟨hpolyR, hpolyN, hpoly2R, _, hpolySeed⟩ :=
    polynomiallyBounded_circuit_params (k := k) (StackSym := StackSym) (State := State)
      cSpace At Dt
  let R := R_n At Dt
  let N := N_n k StackSym State cSpace At Dt
  have hpolyBits : PolynomiallyBounded fun n => Nat.size (N n) :=
    hpolyN.mono_of_le fun n => Nat.size_le.mpr Nat.lt_two_pow_self
  let tDom (n : ℕ) : ℕ :=
    (2 ^ codeLength (N n) 0) * ((R n + 2) * (2 * (N n * (2 * (N n *
      (2 ^ (2 * R n + 5) * (2 * Nat.size (N n) + 10) + 6) + 2) + 6) + 4)) + 4) + 4
  have hpolyDom : PolynomiallyBounded tDom := by
    dsimp only [tDom]
    exact (hpolySeed.mul (((hpolyR.add (.const 2)).mul ((PolynomiallyBounded.const 2).mul
      ((hpolyN.mul (((PolynomiallyBounded.const 2).mul ((hpolyN.mul ((hpoly2R.mul
        (((PolynomiallyBounded.const 2).mul hpolyBits).add (.const 10))).add (.const 6))).add
        (.const 2))).add (.const 6))).add (.const 4)))).add (.const 4))).add (.const 4)
  refine (PolyBounded.of_polynomiallyBounded (fun a => (enc a).length) hpolyDom).mono fun a => ?_
  have h1 := dfsTime_le (Nat.size (N (enc a).length)) (2 * R (enc a).length + 3)
  have h2 : 2 ^ (2 * R (enc a).length + 3 + 1) ≤ 2 ^ (2 * R (enc a).length + 5) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have h3 : dfsTime (Nat.size (N (enc a).length)) (2 * R (enc a).length + 3) ≤
      2 ^ (2 * R (enc a).length + 5) * (2 * Nat.size (N (enc a).length) + 10) :=
    h1.trans (Nat.mul_le_mul_right _ h2)
  dsimp only [totalAbsTime, oneSeedTime, oneLayerTime, sweepStepTime, scanTotalTime,
    scanOneCandTime, cfg_w, scanStartConfig, tDom, N, R, N_n, R_n, S_n]
  gcongr

private theorem reachable_encLength_le (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) (targetAccept : Bool) :
    ∃ C, ∀ a st stk,
      (scanMachine M cSpace targetAccept).Reachable (enc a)
        (scanStart enc M cSpace At Dt a) st stk →
      (encScanState st).length ≤ C * (Nat.log2 (enc a).length + 1) := by
  obtain ⟨_, C0, _, hStartLen⟩ := scanStart_inSpace enc M cSpace At Dt
  obtain ⟨hpolyR, hpolyN, hpoly2R, hpolyW, hpolySeed⟩ :=
    polynomiallyBounded_circuit_params (k := k) (StackSym := StackSym) (State := State)
      cSpace At Dt
  let R := R_n At Dt
  let N := N_n k StackSym State cSpace At Dt
  let polyMax (n : ℕ) : ℕ :=
    3 * N n * (2 ^ (2 * R n + 5) * generatedGateWeightBound (N n) (R n + 2)) +
      2 ^ codeLength (N n) 0 + 2 * (N n + 1) + R n + 10
  have hpolyMax : PolynomiallyBounded polyMax := by
    dsimp only [polyMax]
    exact (((((PolynomiallyBounded.const 3).mul hpolyN).mul (hpoly2R.mul hpolyW)).add
      hpolySeed).add ((PolynomiallyBounded.const 2).mul (hpolyN.add (.const 1)))).add
      (hpolyR.add (.const 10))
  obtain ⟨KV, hKV⟩ := size_poly_le_mul_log hpolyMax
  refine ⟨4 * C0 + 200 * KV + 100, fun a st stk hreach => ?_⟩
  have hb := reachable_stateBound M cSpace At Dt targetAccept (enc a) hreach
  set n := (enc a).length
  set L := Nat.log2 n + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hcfgLen : (encScanConfig st.cfg).length ≤ 2 * C0 * L := by
    have h1 := encScanState_cfg_length_le (scanStart enc M cSpace At Dt a)
    have h2 := hStartLen a
    have hcfgEq : st.cfg = (scanStart enc M cSpace At Dt a).cfg := hb.cfg_eq
    rw [hcfgEq]
    dsimp only [L] at hL1 ⊢
    nlinarith
  have hP (x : ℕ) (hx : x ≤ 3 * N_w M cSpace At Dt (enc a) * maxDfsW M cSpace At Dt (enc a) +
      2 ^ ℓ_w M cSpace At Dt (enc a) + 2 * (N_w M cSpace At Dt (enc a) + 1) +
      R_w At Dt (enc a) + 10) : (encNat x).length ≤ KV * L := by
    have h1 : (encNat x).length ≤ Nat.size (polyMax n) := by
      rw [length_encNat_eq_size]
      exact Nat.size_le_size hx
    have h2 := hKV n
    rw [← Nat.log2_eq_log_two] at h2
    exact h1.trans h2
  have hphLen : (encScanPhase st.phase).length ≤ 5 := by
    change (encNat (phaseCode st.phase)).length ≤ 5
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size (by cases st.phase <;> decide : phaseCode st.phase ≤ 16)).trans
      (by decide)
  have hNpos : 0 < N_w M cSpace At Dt (enc a) := by
    dsimp only [N_w]
    have := le_balancedGateCount (S_w M cSpace (enc a)) (R_w At Dt (enc a))
    omega
  have h2BitsLe : 2 ^ (cfg_w M cSpace At Dt (enc a)).gateBits ≤
      2 * (N_w M cSpace At Dt (enc a) + 1) := by
    change 2 ^ Nat.size (N n) ≤ 2 * (N n + 1)
    have h1 : Nat.size (N n) ≤ Nat.log 2 (N n) + 1 :=
      Nat.size_le.mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two (N n))
    calc 2 ^ Nat.size (N n) ≤ 2 ^ (Nat.log 2 (N n) + 1) := Nat.pow_le_pow_right Nat.zero_lt_two h1
      _ = 2 * 2 ^ Nat.log 2 (N n) := pow_succ' 2 _
      _ ≤ 2 * (N n + 1) := Nat.mul_le_mul_left 2 (Nat.pow_log_le_add_one 2 (N n))
  have hqPos : 1 ≤ 2 ^ ℓ_w M cSpace At Dt (enc a) := Nat.one_le_two_pow
  have hD_le : maxDfsW M cSpace At Dt (enc a) ≤
      3 * N_w M cSpace At Dt (enc a) * maxDfsW M cSpace At Dt (enc a) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hPN (x : ℕ) (hx : x ≤ N_w M cSpace At Dt (enc a)) : (encNat x).length ≤ KV * L :=
    hP x (by omega)
  have hPD (x : ℕ) (hx : x ≤ maxDfsW M cSpace At Dt (enc a)) : (encNat x).length ≤ KV * L :=
    hP x (by have := hx.trans hD_le; omega)
  have h1 := hP st.outer.seed (by have := hb.seed_lt; omega)
  have h2 := hP st.outer.layerM (by have := hb.layerM_le; omega)
  have h3 := hPN _ hb.curCount_le
  have h4 := hP st.outer.curSum (by have := hb.curSum_le; omega)
  have h5 := hP st.outer.outerMode (by have := hb.outerMode_le; omega)
  have h6 := hPN _ hb.outerGate_le
  have h7 := hPN _ (hb.nextCount_le.trans hb.outerGate_le)
  have h8 := hP st.outer.nextSum (by
    have hns := hb.nextSum_le.trans (Nat.mul_le_mul_right _ hb.outerGate_le)
    have : N_w M cSpace At Dt (enc a) * (3 * maxDfsW M cSpace At Dt (enc a)) =
        3 * N_w M cSpace At Dt (enc a) * maxDfsW M cSpace At Dt (enc a) := by ring
    omega)
  have h9 := hPD _ hb.andLeftW_le
  have h10 := hPN _ hb.targetOr_le
  have h11 := hP st.scan.scanSlot (by have := hb.scanSlot_le; omega)
  have h12 := hPN _ hb.candU_le
  have h13 := hPN _ hb.seenCount_le
  have h14 := hP st.scan.seenSum (by
    have hss := hb.seenSum_le
    have : N_w M cSpace At Dt (enc a) * maxDfsW M cSpace At Dt (enc a) ≤
        3 * N_w M cSpace At Dt (enc a) * maxDfsW M cSpace At Dt (enc a) :=
      Nat.mul_le_mul_right _ (by omega)
    omega)
  have h15 := hPD _ hb.gMinW_le
  have h16 := hPN _ hb.dfsCur_le
  have h17 := hPD _ hb.dfsW_le
  have h18 := hPN _ hb.pushVal_le
  have h19 := hPN _ hb.popAcc_le
  have h20 := hP st.dfs.guessRem (by
    have := hb.guessRem_le.trans (Nat.lt_two_pow_self.le.trans h2BitsLe)
    omega)
  have h21 := hP st.dfs.guessVal (by
    have := hb.guessVal_lt.le.trans ((Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.sub_le _ _)).trans h2BitsLe)
    omega)
  simp only [encScanState_apply, encScanStateFields, encOuterState_apply, encOuterStateFields,
    encScanAcc_apply, encScanAccFields, encDfsState_apply, encDfsStateFields,
    length_encProd, encBool_apply, List.length_singleton]
  have hcfgLen' : (encScanConfig st.cfg).length ≤ 2 * (C0 * L) := by
    simpa only [Nat.mul_assoc] using hcfgLen
  have hRhs : (4 * C0 + 200 * KV + 100) * L = 4 * (C0 * L) + 200 * (KV * L) + 100 * L := by ring
  rw [hRhs]
  omega

open scoped Classical in
/-- **Uniform min-isolation double-counting compilation to a native `CountingAuxPDA`**
([Hoza2026NLUL]; [PavanVinodchandran2026], building on the non-uniform double-counting framework
of [ReinhardtAllender2000]): any logarithmic-space, polynomial-time `AuxPDA` deciding `A` compiles
into a single finite-state `CountingAuxPDA` over `BitStackSym` running in logarithmic work space
and a polynomial all-branches clock with exact accepting branch count `1` when
`(a ∈ A ↔ targetAccept = true)` and `0` otherwise. -/
theorem exists_unambiguous_countingAuxPDA {α : Type} {k : ℕ} {StackSym State : Type}
    [Finite StackSym] [Finite State] (enc : α ↪ List Bool)
    (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool)
    {A : Set α}
    (hdec : M.DecidesInTimeAndSpace enc A
      (fun a => cSpace * (Nat.log2 (enc a).length + 1))
      (fun a => At * ((enc a).length + 1) ^ Dt)) :
    ∃ (k' : ℕ) (State' : Type) (_ : Finite State')
      (A_cnt : CountingAuxPDA k' Bool BitStackSym State') (c' : ℕ) (tNat : α → ℕ),
      PolyBounded (fun a => (enc a).length) tNat ∧
      A_cnt.CountsInTimeAndSpace enc
        (fun a => if (a ∈ A ↔ targetAccept = true) then 1 else 0)
        (fun a => c' * (Nat.log2 (enc a).length + 1)) tNat := by
  let _ : Fintype StackSym := Fintype.ofFinite StackSym
  let _ : Fintype State := Fintype.ofFinite State
  obtain ⟨k', State', hfin', A_cnt, c', tNat, hpoly, hcnt⟩ :=
    CountingStackMachine.exists_countingAuxPDA_logSpace (enc := enc) (encS := encScanState)
      (scanMachine M cSpace targetAccept)
      (scanQuery_inSpace (k := k) (StackSym := StackSym) (State := State) cSpace)
      scanHalted_inSpace scanAccept_inSpace scanBranches_inSpace scanStackOp_inSpace
      (scanNext_inSpace M cSpace targetAccept)
      (scanStart enc M cSpace At Dt)
      (scanStart_inSpace enc M cSpace At Dt)
      (reachable_encLength_le enc M cSpace At Dt targetAccept)
      (fun a => totalAbsTime M cSpace At Dt (enc a))
      (polyBounded_totalAbsTime enc M cSpace At Dt)
      (fun a =>
        let ⟨hspA, htmA, _⟩ := hdec a
        (scanMachine_haltsIn_and_countAccept M cSpace At Dt targetAccept (enc a) hspA htmA).1)
  refine ⟨k', State', hfin', A_cnt, c', tNat, hpoly, fun a => ?_⟩
  obtain ⟨hsp, hht, haccEq⟩ := hcnt a
  obtain ⟨hspA, htmA, hmemIff⟩ := hdec a
  have hcntExact :=
    (scanMachine_haltsIn_and_countAccept M cSpace At Dt targetAccept (enc a) hspA htmA).2
  refine ⟨hsp, hht, ?_⟩
  dsimp only at haccEq ⊢
  rw [← haccEq]
  dsimp only [scanStart]
  change (if (a ∈ A ↔ targetAccept = true) then 1 else 0) =
    (mach M cSpace targetAccept).countAccept (enc a) (totalAbsTime M cSpace At Dt (enc a))
      { cfg := cfg_w M cSpace At Dt (enc a)
        phase := .initSeed
        resultAccept := false
        outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
        scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
        dfs := ⟨0, 0, 0, false, 0, 0, 0, false⟩ } []
  rw [hcntExact]
  simp only [hmemIff]

end Compile

end Cslib.Complexity.LogCFL.UniformScan

