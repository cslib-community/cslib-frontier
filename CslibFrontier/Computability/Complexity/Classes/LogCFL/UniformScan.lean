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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.BitString.List.Binary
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

private theorem haltsIn_and_count_halt {σ : Type*} {M : CountingStackMachine σ}
    {w : List Bool} {t : ℕ} {s : σ} {stk : List BitStackSym}
    (hh : M.halted s = true) :
    M.HaltsIn w t s stk ∧ M.countAccept w t s stk = if M.accept s then 1 else 0 :=
  ⟨.halt hh, by unfold CountingStackMachine.countAccept; cases t <;> simp [hh]⟩

private theorem haltsIn_and_count_det {σ : Type*} {M : CountingStackMachine σ}
    {w : List Bool} {t K : ℕ} {s : σ} {stk : List BitStackSym}
    (hlive : M.halted s = false) (hdet : M.branches s = false)
    (hnext :
      M.HaltsIn w t (M.stepState w s stk false)
        (applySafeStackOp (M.stackOp (M.stepState w s stk false)) stk) ∧
      M.countAccept w t (M.stepState w s stk false)
        (applySafeStackOp (M.stackOp (M.stepState w s stk false)) stk) = K) :
    M.HaltsIn w (t + 1) s stk ∧ M.countAccept w (t + 1) s stk = K := by
  refine ⟨.det hlive hdet hnext.1, ?_⟩
  simp only [CountingStackMachine.countAccept, hlive, Bool.false_eq_true, ↓reduceIte, hdet]
  exact hnext.2

private theorem haltsIn_and_count_branch {σ : Type*} {M : CountingStackMachine σ}
    {w : List Bool} {t K0 K1 : ℕ} {s : σ} {stk : List BitStackSym}
    (hlive : M.halted s = false) (hbr : M.branches s = true)
    (h0 :
      M.HaltsIn w t (M.stepState w s stk false)
        (applySafeStackOp (M.stackOp (M.stepState w s stk false)) stk) ∧
      M.countAccept w t (M.stepState w s stk false)
        (applySafeStackOp (M.stackOp (M.stepState w s stk false)) stk) = K0)
    (h1 :
      M.HaltsIn w t (M.stepState w s stk true)
        (applySafeStackOp (M.stackOp (M.stepState w s stk true)) stk) ∧
      M.countAccept w t (M.stepState w s stk true)
        (applySafeStackOp (M.stackOp (M.stepState w s stk true)) stk) = K1) :
    M.HaltsIn w (t + 1) s stk ∧ M.countAccept w (t + 1) s stk = K0 + K1 := by
  refine ⟨.branch hlive hbr fun b => by cases b with | false => exact h0.1 | true => exact h1.1, ?_⟩
  simp only [CountingStackMachine.countAccept, hlive, Bool.false_eq_true, ↓reduceIte, hbr]
  rw [h0.2, h1.2]

private theorem haltsIn_and_count_mono {σ : Type*} {M : CountingStackMachine σ}
    {w : List Bool} {t t' K : ℕ} {s : σ} {stk : List BitStackSym}
    (h : M.HaltsIn w t s stk ∧ M.countAccept w t s stk = K) (hle : t ≤ t') :
    M.HaltsIn w t' s stk ∧ M.countAccept w t' s stk = K :=
  ⟨CountingStackMachine.HaltsIn.mono M w h.1 hle,
    (CountingStackMachine.HaltsIn.countAccept_eq M w h.1 hle).trans h.2⟩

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

private theorem foldl_bitsOfNat_aux (bs : List Bool) (acc : ℕ) :
    bs.foldl (fun a b => 2 * a + b.toNat) acc =
      acc * 2 ^ bs.length + bs.foldl (fun a b => 2 * a + b.toNat) 0 := by
  induction bs generalizing acc with
  | nil => simp only [List.foldl_nil, List.length_nil, pow_zero, mul_one, add_zero]
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.mul_zero, zero_add]
    rw [ih (2 * acc + b.toNat), ih b.toNat]
    ring

private theorem foldl_bitsOfNat (n : ℕ) :
    (bitsOfNat n).foldl (fun a b => 2 * a + b.toNat) 0 = n :=
  Cslib.BitString.binaryValue_reverse_bits n

/-- Push `r` onto `stk` as `bitsOfNat r` (MSB on top) terminated by frame delimiter `none`. -/
private def pushEncodedNat (r : ℕ) (stk : List BitStackSym) : List BitStackSym :=
  (bitsOfNat r).map some ++ (none :: stk)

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
    (mach M cSpace targetAccept).HaltsIn w t st stk ∧
    (mach M cSpace targetAccept).countAccept w t st stk = 0 := by
  have h := haltsIn_and_count_halt (M := mach M cSpace targetAccept) (w := w) (t := t)
    (s := st) (stk := stk)
    (by simp only [mach, scanMachine, scanHalted, hph, decide_true, Bool.true_or])
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [mach, scanMachine, scanAccept, hph, reduceCtorEq, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

private theorem det_step_stay {t K : ℕ} {st st' : ScanState} {stk : List BitStackSym}
    (hlive : (mach M cSpace targetAccept).halted st = false)
    (hdet : (mach M cSpace targetAccept).branches st = false)
    (hstep : (mach M cSpace targetAccept).stepState w st stk false = st')
    (hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk = stk)
    (hrun : (mach M cSpace targetAccept).HaltsIn w t st' stk ∧
      (mach M cSpace targetAccept).countAccept w t st' stk = K) :
    (mach M cSpace targetAccept).HaltsIn w (t + 1) st stk ∧
    (mach M cSpace targetAccept).countAccept w (t + 1) st stk = K :=
  haltsIn_and_count_det hlive hdet (by rw [hstep, hstk]; exact hrun)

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
      (mach M cSpace targetAccept).HaltsIn w t
        { st with phase := .dfsStep, dfs := { st.dfs with pushVal := pv, pushBit := pb } }
        ((bitsOfNat st.dfs.pushVal).map some ++ stk) ∧
      (mach M cSpace targetAccept).countAccept w t
        { st with phase := .dfsStep, dfs := { st.dfs with pushVal := pv, pushBit := pb } }
        ((bitsOfNat st.dfs.pushVal).map some ++ stk) = K) :
    (mach M cSpace targetAccept).HaltsIn w (Nat.size st.dfs.pushVal + 1 + t) st stk ∧
    (mach M cSpace targetAccept).countAccept w (Nat.size st.dfs.pushVal + 1 + t) st stk = K := by
  induction hn : st.dfs.pushVal using Nat.strong_induction_on generalizing st stk with
  | ind r ih =>
    have hlive : (mach M cSpace targetAccept).halted st = false := by
      rcases hph with h | h <;> simp [mach, scanMachine, scanHalted, h]
    have hdet : (mach M cSpace targetAccept).branches st = false := by
      rcases hph with h | h <;> simp [mach, scanMachine, scanBranches, h]
    cases r with
    | zero =>
      have hstepEq : (mach M cSpace targetAccept).stepState w st stk false =
          { st with phase := .dfsStep } := by
        rcases hph with h | h <;>
          simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, h, hn]
      have hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp
          { st with phase := .dfsStep }) stk = stk := rfl
      have h0 : Nat.size 0 + 1 + t = t + 1 := by simp; omega
      rw [h0]
      refine haltsIn_and_count_det hlive hdet ?_
      rw [hstepEq, hstk]
      let s1 : ScanState := { st with
        phase := .dfsStep
        dfs := { st.dfs with pushVal := st.dfs.pushVal, pushBit := st.dfs.pushBit } }
      have heq : s1 = { st with phase := .dfsStep } := by
        cases st with
        | mk c p r o sc d => cases d; rfl
      have hc := hcont st.dfs.pushVal st.dfs.pushBit
      change (mach M cSpace targetAccept).HaltsIn w t s1 _ ∧
        (mach M cSpace targetAccept).countAccept w t s1 _ = K at hc
      rw [heq, hn] at hc
      simpa only [bitsOfNat, Nat.zero_bits, List.reverse_nil, List.map_nil,
        List.nil_append] using hc
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hsz : Nat.size (m + 1) = Nat.size ((m + 1) / 2) + 1 :=
        (Nat.size_div_two_add_one (Nat.succ_ne_zero m)).symm
      have htime : Nat.size (m + 1) + 1 + t = (Nat.size ((m + 1) / 2) + 1 + t) + 1 := by omega
      rw [htime]
      let st' : ScanState :=
        { st with
          phase := .dfsPushBit
          dfs := { st.dfs with
            pushBit := decide ((m + 1) % 2 = 1)
            pushVal := (m + 1) / 2 } }
      have hstepEq : (mach M cSpace targetAccept).stepState w st stk false = st' := by
        rcases hph with h | h <;>
          simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, h, hn, st']
      have hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk =
          some (decide ((m + 1) % 2 = 1)) :: stk := rfl
      refine haltsIn_and_count_det hlive hdet ?_
      rw [hstepEq, hstk]
      refine ih ((m + 1) / 2) hlt st' (some (decide ((m + 1) % 2 = 1)) :: stk) (Or.inr rfl)
        (fun pv pb => ?_) rfl
      have hlist : (bitsOfNat ((m + 1) / 2)).map some ++
          (some (decide ((m + 1) % 2 = 1)) :: stk) =
          (bitsOfNat (m + 1)).map some ++ stk := by
        rw [bitsOfNat_succ, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
      rw [hlist]
      simpa [st', hn] using hcont pv pb

private theorem popDone_step (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsPopDone)
    (hcont : (mach M cSpace targetAccept).HaltsIn w t { st with phase := .dfsStep } stk ∧
      (mach M cSpace targetAccept).countAccept w t { st with phase := .dfsStep } stk = K) :
    (mach M cSpace targetAccept).HaltsIn w (t + 1) st stk ∧
    (mach M cSpace targetAccept).countAccept w (t + 1) st stk = K := by
  refine haltsIn_and_count_det (by simp [mach, scanMachine, scanHalted, hph])
    (by simp [mach, scanMachine, scanBranches, hph]) ?_
  have hstep : (mach M cSpace targetAccept).stepState w st stk false =
      { st with phase := .dfsStep } := by
    simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph]
  rw [hstep]
  exact hcont

private theorem popBits_lift (bs : List Bool) (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsPopBit)
    (hcont : ∀ pa,
      (mach M cSpace targetAccept).HaltsIn w t
        { st with phase := .dfsStep, dfs := { st.dfs with
            dfsCur := bs.foldl (fun a b => 2 * a + b.toNat) st.dfs.popAcc, popAcc := pa } } stk ∧
      (mach M cSpace targetAccept).countAccept w t
        { st with phase := .dfsStep, dfs := { st.dfs with
            dfsCur := bs.foldl (fun a b => 2 * a + b.toNat) st.dfs.popAcc, popAcc := pa } }
        stk = K) :
    (mach M cSpace targetAccept).HaltsIn w (bs.length + 2 + t) st (bs.map some ++ (none :: stk)) ∧
    (mach M cSpace targetAccept).countAccept w (bs.length + 2 + t) st
      (bs.map some ++ (none :: stk)) = K := by
  induction bs generalizing st with
  | nil =>
    let st1 : ScanState := { st with phase := .dfsPopDone, dfs := { st.dfs with dfsCur :=
      st.dfs.popAcc } }
    have hstep1 : (mach M cSpace targetAccept).stepState w st (none :: stk) false = st1 := by
      simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, st1]
    have htime : ([] : List Bool).length + 2 + t = (t + 1) + 1 := by
      simp only [List.length_nil]; omega
    rw [htime]
    simp only [List.map_nil, List.nil_append]
    refine haltsIn_and_count_det (by simp [mach, scanMachine, scanHalted, hph])
      (by simp [mach, scanMachine, scanBranches, hph]) ?_
    rw [hstep1]
    exact popDone_step M cSpace targetAccept w st1 stk rfl
      (by simpa [st1] using hcont st.dfs.popAcc)
  | cons b bs ih =>
    let st' : ScanState :=
      { st with phase := .dfsPopBit, dfs := { st.dfs with popAcc := 2 * st.dfs.popAcc + b.toNat } }
    have hstep : (mach M cSpace targetAccept).stepState w st
        ((b :: bs).map some ++ (none :: stk)) false = st' := by
      simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, st']
    have htime : (b :: bs).length + 2 + t = (bs.length + 2 + t) + 1 := by
      simp only [List.length_cons]; omega
    rw [htime]
    refine haltsIn_and_count_det (by simp [mach, scanMachine, scanHalted, hph])
      (by simp [mach, scanMachine, scanBranches, hph]) ?_
    rw [hstep]
    exact ih st' rfl fun pa => by simpa [st', List.foldl_cons] using hcont pa

private theorem popNat_from_leaf_lift (r : ℕ) (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (_hcfg : st.cfg = cfg_w M cSpace At Dt w) (hph : st.phase = .dfsStep)
    (hcur : st.dfs.dfsCur = 0)
    (hcont : ∀ pa,
      (mach M cSpace targetAccept).HaltsIn w t
        { st with dfs := { st.dfs with dfsCur := r, popAcc := pa } } stk ∧
      (mach M cSpace targetAccept).countAccept w t
        { st with dfs := { st.dfs with dfsCur := r, popAcc := pa } } stk = K) :
    (mach M cSpace targetAccept).HaltsIn w (Nat.size r + 2 + t) st (pushEncodedNat r stk) ∧
    (mach M cSpace targetAccept).countAccept w (Nat.size r + 2 + t) st (pushEncodedNat r stk) =
      K := by
  have hlive : (mach M cSpace targetAccept).halted st = false := by
    simp [mach, scanMachine, scanHalted, hph]
  have hdet : (mach M cSpace targetAccept).branches st = false := by
    simp [mach, scanMachine, scanBranches, hph]
  have htag0 : gateKindTag st.cfg.surfCount st.cfg.rounds st.dfs.dfsCur = 0 := by
    simp [hcur, gateKindTag]
  have hlen := bitsOfNat_length r
  have hfold := foldl_bitsOfNat r
  cases hbits : bitsOfNat r with
  | nil =>
    have hr0 : r = 0 := by rw [← hfold, hbits]; rfl
    subst hr0
    let st1 : ScanState := { st with phase := .dfsPopDone, dfs := { st.dfs with dfsCur := 0 } }
    have hstep1 : (mach M cSpace targetAccept).stepState w st (pushEncodedNat 0 stk) false =
        st1 := by
      simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, htag0,
        pushEncodedNat, bitsOfNat, st1]
    have hstk1 : applySafeStackOp ((mach M cSpace targetAccept).stackOp st1)
        (pushEncodedNat 0 stk) = stk := by
      simp [pushEncodedNat, bitsOfNat, st1, mach, scanMachine, scanStackOp, applySafeStackOp]
    have htime : Nat.size 0 + 2 + t = (t + 1) + 1 := by simp only [Nat.size_zero]; omega
    rw [htime]
    refine haltsIn_and_count_det hlive hdet ?_
    rw [hstep1, hstk1]
    exact popDone_step M cSpace targetAccept w st1 stk rfl
      (by simpa [st1, hph] using hcont st.dfs.popAcc)
  | cons b bs =>
    have hsz : Nat.size r = bs.length + 1 := by rw [← hlen, hbits, List.length_cons]
    have htime : Nat.size r + 2 + t = (bs.length + 2 + t) + 1 := by omega
    rw [htime]
    let st1 : ScanState := { st with phase := .dfsPopBit, dfs := { st.dfs with popAcc := b.toNat } }
    have hpushEq : pushEncodedNat r stk = some b :: (bs.map some ++ (none :: stk)) := by
      simp [pushEncodedNat, hbits]
    have hstep1 : (mach M cSpace targetAccept).stepState w st (pushEncodedNat r stk) false = st1 :=
      by
      rw [hpushEq]
      simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, htag0, st1]
    have hstk1 : applySafeStackOp ((mach M cSpace targetAccept).stackOp st1)
        (pushEncodedNat r stk) = bs.map some ++ (none :: stk) := by
      rw [hpushEq]; rfl
    refine haltsIn_and_count_det hlive hdet ?_
    rw [hstep1, hstk1]
    refine popBits_lift M cSpace targetAccept w bs st1 stk rfl fun pa => ?_
    have hval : bs.foldl (fun a x => 2 * a + x.toNat) b.toNat = r := by
      have := hfold; rw [hbits] at this; simpa [List.foldl_cons] using this
    simpa [st1, hval, hph] using hcont pa

private theorem guessOr_lift (rem : ℕ) (st : ScanState) (stk : List BitStackSym)
    {t : ℕ} {K : ℕ → ℕ}
    (hph : st.phase = .dfsGuessOr) (hrem : st.dfs.guessRem = rem)
    (hcont : ∀ v < 2 ^ rem,
      (mach M cSpace targetAccept).HaltsIn w t
        { st with dfs := { st.dfs with guessRem := 0, guessVal := st.dfs.guessVal * 2 ^ rem + v } }
        stk ∧
      (mach M cSpace targetAccept).countAccept w t
        { st with dfs := { st.dfs with guessRem := 0, guessVal := st.dfs.guessVal * 2 ^ rem + v } }
        stk = K v) :
    (mach M cSpace targetAccept).HaltsIn w (rem + t) st stk ∧
    (mach M cSpace targetAccept).countAccept w (rem + t) st stk =
      ∑ v ∈ Finset.range (2 ^ rem), K v := by
  induction rem generalizing st K with
  | zero =>
    simp only [zero_add, pow_zero, Finset.sum_range_one]
    have hc := hcont 0 (by decide)
    have hst : ({ st with dfs := { st.dfs with
        guessRem := 0, guessVal := st.dfs.guessVal * 2 ^ 0 + 0 } } : ScanState) = st := by
      cases st with
      | mk c p r o sc d =>
        cases d
        simp only [pow_zero, mul_one, add_zero] at hrem ⊢
        simp [hrem]
    rw [hst] at hc
    exact hc
  | succ rem ih =>
    have hlive : (mach M cSpace targetAccept).halted st = false := by
      simp [mach, scanMachine, scanHalted, hph]
    have hbr : (mach M cSpace targetAccept).branches st = true := by
      simp [mach, scanMachine, scanBranches, hph, hrem]
    have hstep (b : Bool) :
        (mach M cSpace targetAccept).stepState w st stk b =
          { st with dfs := { st.dfs with
              guessVal := 2 * st.dfs.guessVal + b.toNat, guessRem := rem } } := by
      simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hrem]
    have hstk (b : Bool) : applySafeStackOp ((mach M cSpace targetAccept).stackOp
        ((mach M cSpace targetAccept).stepState w st stk b)) stk = stk := by
      rw [hstep b]; simp [mach, scanMachine, scanStackOp, hph, applySafeStackOp]
    have h0 := ih { st with dfs := { st.dfs with guessVal := 2 * st.dfs.guessVal, guessRem :=
      rem } }
      (K := fun v => K v) hph rfl fun v hv => by
        have hlt : v < 2 ^ (rem + 1) :=
          hv.trans (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _))
        have heq : 2 * st.dfs.guessVal * 2 ^ rem + v = st.dfs.guessVal * 2 ^ (rem + 1) + v := by
          rw [pow_succ]; ring
        simpa [heq] using hcont v hlt
    have h1 := ih { st with dfs := { st.dfs with
        guessVal := 2 * st.dfs.guessVal + 1, guessRem := rem } }
      (K := fun v => K (2 ^ rem + v)) hph rfl fun v hv => by
        have hlt : 2 ^ rem + v < 2 ^ (rem + 1) := by rw [pow_succ, mul_two]; omega
        have heq : (2 * st.dfs.guessVal + 1) * 2 ^ rem + v =
            st.dfs.guessVal * 2 ^ (rem + 1) + (2 ^ rem + v) := by
          rw [pow_succ]; ring
        simpa [heq] using hcont (2 ^ rem + v) hlt
    have htime : rem + 1 + t = (rem + t) + 1 := by omega
    rw [htime]
    have hres := haltsIn_and_count_branch hlive hbr
      (by rw [hstk false, hstep false]; simpa using h0)
      (by rw [hstk true, hstep true]; simpa using h1)
    refine ⟨hres.1, hres.2.trans ?_⟩
    rw [pow_succ, mul_two, Finset.sum_range_add]

/-- Per-layer DFS time upper bound (linear in `2 ^ layer * gateBits`). -/
private def dfsTime (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => (bits + 5) + 2 * dfsTime bits L + (bits + 5)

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
          (mach M cSpace targetAccept).HaltsIn w T_k { st with dfs := d0 } stk ∧
          (mach M cSpace targetAccept).countAccept w T_k { st with dfs := d0 } stk = K d0.dfsW) →
        letI : Fintype (ProofTree (C_w M cSpace At Dt w) cur) := Fintype.ofFinite _
        (mach M cSpace targetAccept).HaltsIn w (dfsTime (cfg_w M cSpace At Dt w).gateBits L + T_k)
          st stk ∧
        (mach M cSpace targetAccept).countAccept w (dfsTime
          (cfg_w M cSpace At Dt w).gateBits L + T_k)
          st stk = ∑ t : ProofTree (C_w M cSpace At Dt w) cur,
            K (st.dfs.dfsW + t.weight (wt_w M cSpace At Dt w seed hseed)) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro cur hL st stk T_k K hcfg hsd hph hcur hleaf
    classical
    let C := C_w M cSpace At Dt w
    let wt := wt_w M cSpace At Dt w seed hseed
    let bits := (cfg_w M cSpace At Dt w).gateBits
    let _ : Fintype (ProofTree C cur) := Fintype.ofFinite _
    have hlive : (mach M cSpace targetAccept).halted st = false := by
      simp [mach, scanMachine, scanHalted, hph]
    have hdet : (mach M cSpace targetAccept).branches st = false := by
      simp [mach, scanMachine, scanBranches, hph]
    have hwEq : evalGateWeight st.cfg st.outer.seed st.dfs.dfsCur = wt cur := by
      rw [hcfg, hsd, hcur]; exact evalGateWeight_eq_wt M cSpace At Dt w hseed cur
    have hgk := gateKind_C_w M cSpace At Dt w cur
    change match C.kind cur with | _ => _ at hgk
    match hk : C.kind cur with
    | .leaf false => rw [hk] at hgk; exact hgk.elim
    | .leaf true =>
      have hL0 : L = 0 := hL.symm.trans ((C_w_inNormalForm M cSpace At Dt w).layer_zero_of_leaf hk)
      subst hL0
      have hcur0 : cur.val = 0 := by
        have hbg : (balancedGateEquivFin (S_w M cSpace w) (R_w At Dt w)).symm cur = .leafTrue := by
          have hl0 : C.layer cur = 0 := hL
          rw [← (balancedGateEquivFin _ _).apply_symm_apply cur] at hl0
          generalize (balancedGateEquivFin _ _).symm cur = bg at hl0 ⊢
          simp only [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex_layer,
            balancedCircuit] at hl0
          cases bg <;> simp only [BalancedGate.layer] at hl0
          · rfl
          all_goals omega
        have := congrArg (fun x => (balancedGateEquivFin _ _ x).val) hbg
        simpa [balancedGateEquivFin_leafTrue] using this
      have hrun := hleaf (ProofTree.leaf hk) st.dfs (hcur.trans hcur0)
        (by simp [ProofTree.weight, wt_leaf_zero M cSpace At Dt w hseed cur true hk])
      have huniq : (Finset.univ : Finset (ProofTree C cur)) = {ProofTree.leaf hk} := by
        ext t; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        cases t with
        | leaf _ => rfl
        | andUnary h _ | andBinary h _ _ | orChoice h _ _ => cases hk.symm.trans h
      refine ⟨by simpa [dfsTime] using hrun.1, ?_⟩
      rw [huniq, Finset.sum_singleton]
      simpa only [dfsTime, zero_add, ProofTree.weight, wt,
        wt_leaf_zero M cSpace At Dt w hseed cur true hk, add_zero] using hrun.2
    | .and (.unary c) =>
      rw [hk] at hgk
      obtain ⟨htag1, hc1⟩ := hgk
      have hcL : C.layer c + 1 = L := hL ▸ C.layer_andUnary hk
      have hLpos : ∃ L', L = L' + 1 := ⟨C.layer c, hcL.symm⟩
      obtain ⟨L', rfl⟩ := hLpos
      have hcLeq : C.layer c = L' := by omega
      let st1 : ScanState := { st with dfs := { st.dfs with
        dfsCur := c.val, dfsW := st.dfs.dfsW + wt cur } }
      have hstep : (mach M cSpace targetAccept).stepState w st stk false = st1 := by
        have htag : gateKindTag st.cfg.surfCount st.cfg.rounds st.dfs.dfsCur = 1 := by
          simpa only [hcfg, hcur, cfg_w, scanStartConfig] using htag1
        have hc : gateChild1 st.cfg.surfCount st.cfg.rounds st.cfg.startSurf st.dfs.dfsCur =
          c.val := by
          simpa only [hcfg, hcur, cfg_w, scanStartConfig] using hc1
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, htag, hc,
          hwEq, st1]
      have hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp st1) stk = stk := by
        simp [st1, mach, scanMachine, scanStackOp, hph, applySafeStackOp]
      have hsub := ih L' (Nat.lt_succ_self L') c hcLeq st1 stk T_k K hcfg hsd hph rfl
        fun sub d0 hd0 hw0 => hleaf (ProofTree.andUnary hk sub) d0 hd0 (by
          simpa [st1, ProofTree.weight, Nat.add_assoc] using hw0)
      have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep, hstk]; exact hsub)
      have hle : dfsTime bits L' + T_k + 1 ≤ dfsTime bits (L' + 1) + T_k := by
        simp only [dfsTime]; omega
      have hres := haltsIn_and_count_mono h1 hle
      refine ⟨hres.1, hres.2.trans ?_⟩
      let _ : Fintype (ProofTree C c) := Fintype.ofFinite _
      let e : ProofTree C c ≃ ProofTree C cur :=
        { toFun := ProofTree.andUnary hk
          invFun := fun
            | @ProofTree.andUnary _ _ _ c' h sub => by
                have hcEq : c' = c := by
                  simpa only [GateKind.and.injEq, AndInputs.unary.injEq] using h.symm.trans hk
                exact hcEq ▸ sub
            | .leaf h | .andBinary h _ _ | .orChoice h _ _ => (by cases hk.symm.trans h)
          left_inv := fun sub => rfl
          right_inv := fun
            | @ProofTree.andUnary _ _ _ _ h sub => by cases hk.symm.trans h; rfl
            | .leaf h | .andBinary h _ _ | .orChoice h _ _ => (by cases hk.symm.trans h) }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun sub _ => ?_
      simp [e, st1, ProofTree.weight, wt, Nat.add_assoc]
    | .and (.binary l r) =>
      rw [hk] at hgk
      obtain ⟨htag2, hc1, hc2⟩ := hgk
      have hlr := C.layer_andBinary hk
      have hLpos : ∃ L', L = L' + 1 := ⟨C.layer l, (hL ▸ hlr.1).symm⟩
      obtain ⟨L', rfl⟩ := hLpos
      have hL' : C.layer cur = L' + 1 := hL
      have hlL : C.layer l = L' := by have := hlr.1; omega
      have hrL : C.layer r = L' := by have := hlr.2; omega
      let _ : Fintype (ProofTree C l) := Fintype.ofFinite _
      let _ : Fintype (ProofTree C r) := Fintype.ofFinite _
      let stPush : ScanState := { st with
        phase := .dfsPushDelim
        dfs := { st.dfs with dfsCur := l.val, dfsW := st.dfs.dfsW + wt cur, pushVal := r.val } }
      have hstep : (mach M cSpace targetAccept).stepState w st stk false = stPush := by
        have htag : gateKindTag st.cfg.surfCount st.cfg.rounds st.dfs.dfsCur = 2 := by
          simpa only [hcfg, hcur, cfg_w, scanStartConfig] using htag2
        have hc1' : gateChild1 st.cfg.surfCount st.cfg.rounds st.cfg.startSurf st.dfs.dfsCur =
          l.val := by
          simpa only [hcfg, hcur, cfg_w, scanStartConfig] using hc1
        have hc2' : gateChild2 st.cfg.surfCount st.cfg.rounds st.dfs.dfsCur = r.val := by
          simpa only [hcfg, hcur, cfg_w, scanStartConfig] using hc2
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, htag, hc1',
          hc2', hwEq, stPush]
      have hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp stPush) stk =
          none :: stk := rfl
      let T_r := Nat.size r.val + 2 + (dfsTime bits L' + T_k)
      let K_r : ℕ → ℕ := fun wAcc => ∑ tr : ProofTree C r, K (wAcc + tr.weight wt)
      have hpush := pushNat_lift M cSpace targetAccept w stPush (none :: stk) (Or.inl rfl)
        (t := dfsTime bits L' + T_r)
        (K := ∑ tl : ProofTree C l, K_r (st.dfs.dfsW + wt cur + tl.weight wt)) fun pv pb => by
          refine ih L' (Nat.lt_succ_self L') l hlL
            { stPush with phase := .dfsStep, dfs := { stPush.dfs with pushVal := pv, pushBit :=
              pb } }
            (pushEncodedNat r.val stk) T_r K_r hcfg hsd rfl rfl fun tl d0 hd0 hw0 => ?_
          refine popNat_from_leaf_lift M cSpace At Dt targetAccept w r.val
            { stPush with phase := .dfsStep, dfs := d0 } stk hcfg rfl hd0 fun pa => ?_
          refine ih L' (Nat.lt_succ_self L') r hrL
            { stPush with phase := .dfsStep, dfs := { d0 with dfsCur := r.val, popAcc := pa } }
            stk T_k K hcfg hsd rfl rfl fun tr d0' hd0' hw0' => ?_
          have hstEq : ({ stPush with phase := .dfsStep, dfs := d0' } : ScanState) =
              { st with dfs := d0' } := by
            cases st; simp only [stPush] at *; simp [hph]
          have hres' := hleaf (ProofTree.andBinary hk tl tr) d0' hd0' (by
            have h1 : d0.dfsW = st.dfs.dfsW + wt cur + tl.weight wt := by simpa [stPush] using hw0
            have h2 : d0'.dfsW = d0.dfsW + tr.weight wt := by simpa using hw0'
            simp [ProofTree.weight, h1, h2, wt, Nat.add_assoc])
          simpa [hstEq] using hres'
      have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep, hstk]; exact hpush)
      have hrSz : Nat.size r.val ≤ bits := Nat.size_le_size r.isLt.le
      have hle : Nat.size r.val + 1 + (dfsTime bits L' + T_r) + 1 ≤
          dfsTime bits (L' + 1) + T_k := by
        simp only [dfsTime, T_r]; omega
      have hres := haltsIn_and_count_mono h1 hle
      refine ⟨hres.1, hres.2.trans ?_⟩
      let e : ProofTree C l × ProofTree C r ≃ ProofTree C cur :=
        { toFun := fun p => ProofTree.andBinary hk p.1 p.2
          invFun := fun
            | @ProofTree.andBinary _ _ _ l' r' h tl tr => by
                have hEq : l' = l ∧ r' = r := by
                  simpa only [GateKind.and.injEq, AndInputs.binary.injEq] using h.symm.trans hk
                exact (hEq.1 ▸ tl, hEq.2 ▸ tr)
            | .leaf h | .andUnary h _ | .orChoice h _ _ => (by cases hk.symm.trans h)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun
            | @ProofTree.andBinary _ _ _ _ _ h _ _ => by cases hk.symm.trans h; rfl
            | .leaf h | .andUnary h _ | .orChoice h _ _ => (by cases hk.symm.trans h) }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun tl _ => Finset.sum_congr rfl fun tr _ => ?_
      simp [e, ProofTree.weight, wt, Nat.add_assoc]
    | .or =>
      rw [hk] at hgk
      have hLpos : ∃ L', L = L' + 1 := by
        have hpos := (C_w_inNormalForm M cSpace At Dt w).pos_even_of_or hk
        exact ⟨L - 1, by omega⟩
      obtain ⟨L', rfl⟩ := hLpos
      let stGuess : ScanState := { st with
        phase := .dfsGuessOr
        dfs := { st.dfs with guessRem := bits, guessVal := 0 } }
      have hstep : (mach M cSpace targetAccept).stepState w st stk false = stGuess := by
        have htag : gateKindTag st.cfg.surfCount st.cfg.rounds st.dfs.dfsCur = 3 := by
          simpa only [hcfg, hcur, cfg_w, scanStartConfig] using hgk
        have hbits : st.cfg.gateBits = bits := by simp [hcfg, bits]
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, htag, hbits,
          stGuess]
      have hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp stGuess) stk = stk := rfl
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
            have hvLt : v < st.cfg.gateCount := by
              simpa only [hcfg, cfg_w, scanStartConfig] using hvN
            have hst0 : (mach M cSpace targetAccept).stepState w st0 stk false = stQ1 := by
              simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, st0, stGuess,
                stQ1, hvLt]
            let b1 := w.getD (orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
              (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w) cur.val) false
            let stQ2 : ScanState := { stQ1 with phase := .dfsOrQ2, dfs := { stQ1.dfs with qBit1 :=
              b1 } }
            have hq1 : (w[scanQuery (k := k) (StackSym := StackSym) (State :=
              State) cSpace stQ1]?).getD false = b1 := by
              simp only [scanQuery, stQ1, st0, stGuess, hcfg, hcur, cfg_w, scanStartConfig,
                ↓reduceIte, b1, List.getD_eq_getElem?_getD]
            have hst1 : (mach M cSpace targetAccept).stepState w stQ1 stk false = stQ2 := by
              simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase,
                stQ1, stQ2, hq1]
            let b2 := w.getD (orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
              (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w) cur.val) false
            have hq2 : (w[scanQuery (k := k) (StackSym := StackSym) (State :=
              State) cSpace stQ2]?).getD false = b2 := by
              simp only [scanQuery, stQ2, stQ1, st0, stGuess, hcfg, hcur, cfg_w, scanStartConfig,
                reduceCtorEq, ↓reduceIte, b2, List.getD_eq_getElem?_getD]
            have horIff : orChildBool M.withEmptyStackHalt (S_w M cSpace w) (R_w At Dt w) w.length
                (sN cSpace w) cur.val v b1 b2 = true ↔ C.orChild cur ⟨v, hvN⟩ :=
              orChildBool_eq M.withEmptyStackHalt w (sN cSpace w) (R_w At Dt w) cur ⟨v, hvN⟩
            have hT3 : T_after = ((dfsTime bits L' + T_k) + 1 + 1) + 1 := rfl
            rw [hT3]
            refine det_step_stay M cSpace targetAccept w rfl rfl hst0 rfl
              (det_step_stay M cSpace targetAccept w rfl rfl hst1 rfl ?_)
            by_cases hch : C.orChild cur ⟨v, hvN⟩
            · have hok : orChildBool M.withEmptyStackHalt st.cfg.surfCount st.cfg.rounds
                  st.cfg.inputLen (cSpace * (Nat.log2 st.cfg.inputLen + 1)) st.dfs.dfsCur v b1 b2 =
                  true := by
                simpa only [hcfg, hcur, cfg_w, scanStartConfig] using horIff.mpr hch
              let stC : ScanState := { stQ2 with phase := .dfsStep, dfs :=
                { stQ2.dfs with dfsCur := v } }
              have hst2 : (mach M cSpace targetAccept).stepState w stQ2 stk false = stC := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase,
                  stQ2, stQ1, st0, stGuess, stC, hq2, hok]
              refine det_step_stay M cSpace targetAccept w rfl rfl hst2 rfl ?_
              have hvL : C.layer ⟨v, hvN⟩ = L' := by
                have h1 := C.layer_orChild hk hch
                dsimp only [C] at h1 hL ⊢; omega
              have hsub := ih L' (Nat.lt_succ_self L') ⟨v, hvN⟩ hvL stC stk T_k K hcfg hsd rfl rfl
                fun sub d0 hd0' hw0' => by
                  have hstEq : ({ stC with dfs := d0 } : ScanState) = { st with dfs := d0 } := by
                    cases st; simp only [stC, stQ2, stQ1, st0, stGuess] at *; simp [hph]
                  have hres' := hleaf (ProofTree.orChoice hk hch sub) d0 hd0' (by
                    simpa [stC, stQ2, stQ1, st0, stGuess, ProofTree.weight, wt,
                      wt_or_zero M cSpace At Dt w hseed cur hk] using hw0')
                  simpa [hstEq] using hres'
              simpa [K_cand, hvN, hch, stC, stQ2, stQ1, st0, stGuess] using hsub
            · have hnok : orChildBool M.withEmptyStackHalt st.cfg.surfCount st.cfg.rounds
                  st.cfg.inputLen (cSpace * (Nat.log2 st.cfg.inputLen + 1)) st.dfs.dfsCur v b1 b2 =
                  false := by
                simpa only [hcfg, hcur, cfg_w, scanStartConfig] using
                  Bool.eq_false_iff.mpr (mt horIff.mp hch)
              let stR : ScanState := { stQ2 with phase := .haltReject }
              have hst2 : (mach M cSpace targetAccept).stepState w stQ2 stk false = stR := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase,
                  stQ2, stQ1, st0, stGuess, stR, hq2, hnok]
              refine det_step_stay M cSpace targetAccept w rfl rfl hst2 rfl ?_
              simpa only [K_cand, hvN, hch, ↓reduceDIte, ↓reduceIte] using
                haltReject_run M cSpace targetAccept w (dfsTime bits L' + T_k) stR stk rfl
          · let stR : ScanState := { st0 with phase := .haltReject }
            have hvGe : ¬(v < st.cfg.gateCount) := by
              simpa only [hcfg, cfg_w, scanStartConfig] using hvN
            have hst0 : (mach M cSpace targetAccept).stepState w st0 stk false = stR := by
              simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, st0, stGuess,
                stR, hvGe]
            have hT1 : T_after = (dfsTime bits L' + T_k + 2) + 1 := rfl
            rw [hT1]
            refine det_step_stay M cSpace targetAccept w rfl rfl hst0 rfl ?_
            simpa only [K_cand, hvN, ↓reduceDIte] using
              haltReject_run M cSpace targetAccept w (dfsTime bits L' + T_k + 2) stR stk rfl
      have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep, hstk]; exact hguess)
      have hle : bits + T_after + 1 ≤ dfsTime bits (L' + 1) + T_k := by
        simp only [dfsTime, T_after]; omega
      have hres := haltsIn_and_count_mono h1 hle
      refine ⟨hres.1, hres.2.trans ?_⟩
      have hNlt : N_w M cSpace At Dt w < 2 ^ bits := Nat.lt_size_self _
      have hsumFin : ∑ v ∈ Finset.range (2 ^ bits), K_cand v =
          ∑ c : Fin (N_w M cSpace At Dt w),
            if C.orChild cur c then
              letI : Fintype (ProofTree C c) := Fintype.ofFinite _
              ∑ sub : ProofTree C c, K (st.dfs.dfsW + sub.weight wt)
            else 0 := by
        rw [← Finset.sum_subset (Finset.range_mono hNlt.le) (fun v _ hnot => by
          have hge : ¬(v < N_w M cSpace At Dt w) := by simpa [Finset.mem_range] using hnot
          simp [K_cand, hge])]
        rw [← Fin.sum_univ_eq_sum_range (fun v => K_cand v)]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [K_cand, c.isLt]
      rw [hsumFin]
      let _ : ∀ c : Fin (N_w M cSpace At Dt w), Fintype (PLift (C.orChild cur c)) :=
        fun _ => Fintype.ofFinite _
      let _ : ∀ c : Fin (N_w M cSpace At Dt w), Fintype (ProofTree C c) :=
        fun _ => Fintype.ofFinite _
      let SigmaT := Σ (c : Fin (N_w M cSpace At Dt w)) (_ : PLift (C.orChild cur c)), ProofTree C c
      let e : SigmaT ≃ ProofTree C cur :=
        { toFun := fun ⟨c, hch, sub⟩ => ProofTree.orChoice hk hch.down sub
          invFun := fun
            | .orChoice (c := c) _ hch sub => ⟨c, ⟨hch⟩, sub⟩
            | .leaf h | .andUnary h _ | .andBinary h _ _ => (by cases hk.symm.trans h)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun
            | .orChoice _ _ _ => rfl
            | .leaf h | .andUnary h _ | .andBinary h _ _ => (by cases hk.symm.trans h) }
      rw [← Equiv.sum_comp e]
      dsimp only [SigmaT]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hch : C.orChild cur c
      · simp only [hch, ↓reduceIte]
        have hsing : (Finset.univ : Finset (PLift (C.orChild cur c))) = {⟨hch⟩} := by
          ext x; simp
        rw [Fintype.sum_sigma, hsing, Finset.sum_singleton]
        refine Finset.sum_congr rfl fun sub _ => ?_
        simp [e, ProofTree.weight, wt, wt_or_zero M cSpace At Dt w hseed cur hk]
      · simp only [hch, ↓reduceIte]
        have hemp : IsEmpty (PLift (C.orChild cur c)) := ⟨fun x => hch x.down⟩
        simp

/-! ### Double-counting OR-gate scan correctness (`scanOr_exact`) -/

/-- Partial layer-`m` scan transcript over suffix gates `u ≥ k`. -/
private structure SuffixTranscript {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N)) (m k : ℕ) where
  choice : (u : Fin N) → Option (ProofTree C u)
  none_of : ∀ u : Fin N, u.val < k ∨ C.layer u ≠ 2 * m + 1 → choice u = none

private theorem SuffixTranscript.ext {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} {m k : ℕ}
    {τ₁ τ₂ : SuffixTranscript C m k} (h : ∀ u, τ₁.choice u = τ₂.choice u) : τ₁ = τ₂ := by
  cases τ₁; cases τ₂; congr; funext u; exact h u

private instance instFiniteSuffixTranscript {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (m k : ℕ) : Finite (SuffixTranscript C m k) :=
  Finite.of_injective (fun τ => τ.choice) fun _ _ h => SuffixTranscript.ext (congrFun h)

/-- Suffix count, suffix weight sum, and suffix `ScanOrResult` fold starting from index `k`. -/
private def suffixCount {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} {m k : ℕ}
    (τ : SuffixTranscript C m k) : ℕ :=
  ((List.finRange N).drop k).foldl (fun acc u => acc + if (τ.choice u).isSome then 1 else 0) 0

private def suffixSum {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} (w : Fin N → ℕ) {m k : ℕ}
    (τ : SuffixTranscript C m k) : ℕ :=
  ((List.finRange N).drop k).foldl
    (fun acc u => acc + match τ.choice u with | none => 0 | some t => t.weight w) 0

private def suffixFold {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} [DecidableRel C.orChild]
    (w : Fin N → ℕ) (g : Fin N) {m k : ℕ} (res0 : ScanOrResult) (τ : SuffixTranscript C m k) :
    ScanOrResult :=
  ((List.finRange N).drop k).foldl (fun acc u =>
    match τ.choice u with
    | none => acc
    | some t => if C.orChild g u then acc.update (t.weight w) else acc) res0

theorem list_drop_finRange_eq {N k : ℕ} (hk : k < N) :
    (List.finRange N).drop k = ⟨k, hk⟩ :: (List.finRange N).drop (k + 1) := by
  have hlen : k < (List.finRange N).length := by simpa using hk
  rw [List.drop_eq_getElem_cons hlen]
  simp

private theorem foldl_add_init {α : Type*} (l : List α) (f : α → ℕ) (a : ℕ) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (a + f x), ih (f x), Nat.add_assoc]

private theorem list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α] (l : List α)
    (hnd : l.Nodup) (f : α → ℕ) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using hx), ih hnd']

private theorem suffixCount_zero_eq_summary {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (m : ℕ) (τ : SuffixTranscript C m 0) :
    let τ' : ScanLayerTranscript C m := ⟨τ.choice, fun u hne => τ.none_of u (Or.inr hne)⟩
    suffixCount τ = (Finset.univ.filter fun u : Fin N => (τ'.choice u).isSome).card := by
  classical
  intro τ'
  have h1 : ∀ (l : List (Fin N)) (f : Fin N → ℕ),
      l.foldl (fun acc u => acc + f u) 0 = (l.map f).sum := by
    intro l f
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.foldl_cons, zero_add, List.map_cons, List.sum_cons]
      rw [foldl_add_init, ih]
  rw [suffixCount, List.drop_zero, h1, list_map_sum_eq_toFinset_sum _ (List.nodup_finRange N),
    List.toFinset_finRange, Finset.card_filter]

private theorem suffixSum_zero_eq_summary {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (w : Fin N → ℕ) (m : ℕ) (τ : SuffixTranscript C m 0) :
    suffixSum w τ = ∑ u : Fin N, match τ.choice u with | none => 0 | some t => t.weight w := by
  have h1 : ∀ (l : List (Fin N)) (f : Fin N → ℕ),
      l.foldl (fun acc u => acc + f u) 0 = (l.map f).sum := by
    intro l f
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.foldl_cons, zero_add, List.map_cons, List.sum_cons]
      rw [foldl_add_init, ih]
  rw [suffixSum, List.drop_zero, h1, list_map_sum_eq_toFinset_sum _ (List.nodup_finRange N),
    List.toFinset_finRange]

private theorem suffixFold_zero_eq_scanOrFold {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (w : Fin N → ℕ) (g : Fin N) (m : ℕ) (τ : SuffixTranscript C m 0) :
    suffixFold w g ⟨false, 0, false⟩ τ =
      scanOrFold ((List.finRange N).map fun u =>
        if C.orChild g u then (τ.choice u).map (ProofTree.weight w) else none) := by
  unfold suffixFold scanOrFold
  rw [List.drop_zero, List.foldl_map]
  congr 1
  funext acc u
  cases τ.choice u <;> by_cases h : C.orChild g u <;> simp [h]

private noncomputable abbrev scanOneCandTime (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) (w : List Bool) : ℕ :=
  dfsTime (cfg_w M cSpace At Dt w).gateBits (2 * R_w At Dt w + 3) + 6

private noncomputable abbrev scanTotalTime (M : AuxPDA k Bool StackSym State)
    (cSpace At Dt : ℕ) (w : List Bool) : ℕ :=
  N_w M cSpace At Dt w * scanOneCandTime M cSpace At Dt w + 2

/-- Core backward induction for `.scanGate`: given a prefix `(seenCount, seenSum, res0)` coming from
some partial transcript `pre` on `< k` (so any extension matching `layerSummary m` must equal the
unique `τ*`!), running from `candU = k` halts in `(N - k) * scanOneCandTime + 2 + T_ret` steps and
contributes `K_ret` iff `pre` agrees with `τ*` on `< k`. -/
private theorem scanGate_lift {seed m : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    (hm : m ≤ R_w At Dt w + 1)
    (hiso : (C_w M cSpace At Dt w).IsMinIsolatingUpTo (wt_w M cSpace At Dt w seed hseed)
      (2 * m + 1))
    (targetOr : Fin (N_w M cSpace At Dt w))
    (_htgtL : (C_w M cSpace At Dt w).layer targetOr = 2 * m + 2)
    (τStar : ScanLayerTranscript (C_w M cSpace At Dt w) m)
    (hτStar : τStar.summary (C_w M cSpace At Dt w) (wt_w M cSpace At Dt w seed hseed) =
      (C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m)
    (hτUniq : ∀ τ : ScanLayerTranscript (C_w M cSpace At Dt w) m,
      τ.summary (C_w M cSpace At Dt w) (wt_w M cSpace At Dt w seed hseed) =
        (C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m → τ = τStar)
    {T_ret K_ret : ℕ} :
    ∀ (d k : ℕ), k + d = N_w M cSpace At Dt w →
      ∀ (st : ScanState)
        (pre : (u : Fin (N_w M cSpace At Dt w)) → u.val < k →
          Option (ProofTree (C_w M cSpace At Dt w) u)),
        (∀ u (hu : u.val < k), (C_w M cSpace At Dt w).layer u ≠ 2 * m + 1 → pre u hu = none) →
        st.cfg = cfg_w M cSpace At Dt w →
        st.outer.seed = seed →
        st.outer.layerM = m →
        st.outer.curCount =
          ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).count →
        st.outer.curSum =
          ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).sum →
        st.phase = .scanGate →
        st.scan.targetOr = targetOr.val →
        st.scan.candU = k →
        st.scan.seenCount = ((List.finRange (N_w M cSpace At Dt w)).take k).foldl
          (fun acc u => acc + if h : u.val < k then if (pre u h).isSome then 1 else 0 else 0) 0 →
        st.scan.seenSum = ((List.finRange (N_w M cSpace At Dt w)).take k).foldl
          (fun acc u => acc + if h : u.val < k then
            (pre u h).elim 0 (ProofTree.weight (wt_w M cSpace At Dt w seed hseed))
            else 0) 0 →
        (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) =
          ((List.finRange (N_w M cSpace At Dt w)).take k).foldl (fun acc u =>
            if h : u.val < k then
              (pre u h).elim acc fun t =>
                if (C_w M cSpace At Dt w).orChild targetOr u then
                  acc.update (t.weight (wt_w M cSpace At Dt w seed hseed))
                else acc
            else acc) ⟨false, 0, false⟩ →
        (∀ (dFin : DfsState),
          let resStar := scanOrFold ((List.finRange (N_w M cSpace At Dt w)).map fun u =>
            if (C_w M cSpace At Dt w).orChild targetOr u then
              (τStar.choice u).map (ProofTree.weight (wt_w M cSpace At Dt w seed hseed))
            else none)
          let stRet := mkScanRet (N_w M cSpace At Dt w) st resStar dFin
          (mach M cSpace targetAccept).HaltsIn w T_ret stRet [] ∧
          (mach M cSpace targetAccept).countAccept w T_ret stRet [] = K_ret) →
        (mach M cSpace targetAccept).HaltsIn w (d * scanOneCandTime M cSpace At Dt w + 2 + T_ret)
          st [] ∧
        (mach M cSpace targetAccept).countAccept w
          (d * scanOneCandTime M cSpace At Dt w + 2 + T_ret)
          st [] = if (∀ u (hu : u.val < k), pre u hu = τStar.choice u) then K_ret else 0 := by
  let kTape := k
  let C := C_w M cSpace At Dt w
  let wt := wt_w M cSpace At Dt w seed hseed
  intro d
  induction d with
  | zero =>
    intro k hkd st pre hpreNone hcfg hsd hmEq hCC hCS hph htgt hU hSC hSS hRes hRet
    have hkN : k = N_w M cSpace At Dt w := by omega
    subst hkN
    let τ : ScanLayerTranscript C m :=
      ⟨fun u => pre u u.isLt, fun u hne => hpreNone u u.isLt hne⟩
    let τ0 : SuffixTranscript C m 0 :=
      ⟨τ.choice, fun u h => h.elim (fun h0 => absurd h0 (Nat.not_lt_zero _)) (τ.none_of_ne u)⟩
    have htake : (List.finRange (N_w M cSpace At Dt w)).take (N_w M cSpace At Dt w) =
        List.finRange (N_w M cSpace At Dt w) := List.take_of_length_le (by simp)
    have hN : st.cfg.gateCount = N_w M cSpace At Dt w := by rw [hcfg]; rfl
    have hτCount : st.scan.seenCount = (τ.summary C wt).count := by
      have hsub : suffixCount (C := C) (m := m) (k := 0) τ0 = (τ.summary C wt).count := by
        simpa only [ScanLayerTranscript.summary] using suffixCount_zero_eq_summary C m τ0
      rw [hSC, htake, ← hsub, suffixCount, List.drop_zero]
      congr 1; funext acc u; simp [u.isLt, τ0, τ]
    have hτSum : st.scan.seenSum = (τ.summary C wt).sum := by
      have hsub : suffixSum wt (C := C) (m := m) (k := 0) τ0 = (τ.summary C wt).sum :=
        suffixSum_zero_eq_summary C wt m τ0
      rw [hSS, htake, ← hsub, suffixSum, List.drop_zero]
      congr 1; funext acc u; dsimp only [τ0, τ]; simp only [u.isLt, ↓reduceDIte]
      cases pre u u.isLt <;> rfl
    have hτFold : (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) =
        scanOrFold ((List.finRange (N_w M cSpace At Dt w)).map fun u =>
          if C.orChild targetOr u then (τ.choice u).map (ProofTree.weight wt) else none) := by
      rw [hRes, htake, ← suffixFold_zero_eq_scanOrFold C wt targetOr m τ0, suffixFold,
        List.drop_zero]
      congr 1; funext acc u; simp only [u.isLt, ↓reduceDIte, τ0, τ]; cases pre u u.isLt <;> rfl
    have hlive : (mach M cSpace targetAccept).halted st = false := by
      simp [mach, scanMachine, scanHalted, hph]
    have hdet : (mach M cSpace targetAccept).branches st = false := by
      simp [mach, scanMachine, scanBranches, hph]
    have hmatchIff : (st.scan.seenCount = st.outer.curCount ∧ st.scan.seenSum = st.outer.curSum) ↔
        ∀ u (hu : u.val < N_w M cSpace At Dt w), pre u hu = τStar.choice u := by
      rw [hτCount, hτSum, hCC, hCS]
      constructor
      · rintro ⟨hc, hs⟩ u hu
        have hsumEq : τ.summary C wt = C.layerSummary wt m := by
          cases h1 : τ.summary C wt; cases h2 : C.layerSummary wt m
          rw [h1, h2] at hc hs; simp only at hc hs; simp [hc, hs]
        exact congrArg (fun x => x.choice u) (hτUniq τ hsumEq)
      · intro hall
        have hτEq : τ = τStar := ScanLayerTranscript.ext fun u => hall u u.isLt
        rw [hτEq, hτStar]; exact ⟨rfl, rfl⟩
    have htime : 0 * scanOneCandTime M cSpace At Dt w + 2 + T_ret = (T_ret + 1) + 1 := by omega
    rw [htime]
    by_cases hgood : ∀ u (hu : u.val < N_w M cSpace At Dt w), pre u hu = τStar.choice u
    · have hcond : st.scan.seenCount = st.outer.curCount ∧ st.scan.seenSum = st.outer.curSum :=
        hmatchIff.mpr hgood
      have hτEq : τ = τStar := ScanLayerTranscript.ext fun u => hgood u u.isLt
      let resStar := scanOrFold ((List.finRange (N_w M cSpace At Dt w)).map fun u =>
        if C.orChild targetOr u then (τStar.choice u).map (ProofTree.weight wt) else none)
      have hresStar : (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) = resStar := by
        simpa [hτEq, resStar] using hτFold
      have hstep : (mach M cSpace targetAccept).stepState w st [] false =
          { st with phase := .scanReturn } := by
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hU, hN, hcond]
      refine det_step_stay M cSpace targetAccept w hlive hdet hstep rfl ?_
      have hstEq : ({ st with phase := .scanReturn } : ScanState) =
          mkScanRet (N_w M cSpace At Dt w) st resStar st.dfs := by
        cases st with
        | mk c p r o sc df =>
          cases sc
          simp only [mkScanRet, ScanState.mk.injEq, ScanAcc.mk.injEq, true_and,
            and_true] at hU hcond hresStar ⊢
          exact ⟨hU, hcond.1, hcond.2, congrArg ScanOrResult.found hresStar,
            congrArg ScanOrResult.minW hresStar, congrArg ScanOrResult.tie hresStar⟩
      rw [hstEq]
      simpa [hgood] using haltsIn_and_count_mono (hRet st.dfs) (Nat.le_succ T_ret)
    · have hncond : ¬(st.scan.seenCount = st.outer.curCount ∧ st.scan.seenSum = st.outer.curSum) :=
        mt hmatchIff.mp hgood
      have hstep : (mach M cSpace targetAccept).stepState w st [] false =
          { st with phase := .haltReject } := by
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hU, hN, hncond]
      refine det_step_stay M cSpace targetAccept w hlive hdet hstep rfl ?_
      simpa only [hgood, ↓reduceIte] using
        haltReject_run M cSpace targetAccept w (T_ret + 1) { st with phase := .haltReject } [] rfl
  | succ d ih =>
    intro k hkd st pre hpreNone hcfg hsd hmEq hCC hCS hph htgt hU hSC hSS hRes hRet
    have hkLt : k < N_w M cSpace At Dt w := by omega
    let uK : Fin (N_w M cSpace At Dt w) := ⟨k, hkLt⟩
    have htakeSucc : (List.finRange (N_w M cSpace At Dt w)).take (k + 1) =
        (List.finRange (N_w M cSpace At Dt w)).take k ++ [uK] := by
      have hlen : k < (List.finRange (N_w M cSpace At Dt w)).length := by simpa using hkLt
      rw [List.take_succ_eq_append_getElem hlen]; simp [uK]
    let extPre (val : Option (ProofTree C uK)) :
        (u : Fin (N_w M cSpace At Dt w)) → u.val < k + 1 → Option (ProofTree C u) :=
      fun u hu => if hlt : u.val < k then pre u hlt else
        (show uK = u from Fin.ext (by change k = u.val; omega)) ▸ val
    have hpreFold_ext (val : Option (ProofTree C uK)) :
        ((List.finRange (N_w M cSpace At Dt w)).take (k + 1)).foldl
          (fun acc u => acc + if h : u.val < k + 1 then
            if (extPre val u h).isSome then 1 else 0 else 0) 0 =
        st.scan.seenCount + (if val.isSome then 1 else 0) ∧
        ((List.finRange (N_w M cSpace At Dt w)).take (k + 1)).foldl
          (fun acc u => acc + if h : u.val < k + 1 then
            (extPre val u h).elim 0 (ProofTree.weight wt) else 0) 0 =
        st.scan.seenSum + val.elim 0 (ProofTree.weight wt) ∧
        ((List.finRange (N_w M cSpace At Dt w)).take (k + 1)).foldl (fun acc u =>
          if h : u.val < k + 1 then
            (extPre val u h).elim acc fun t =>
              if C.orChild targetOr u then acc.update (t.weight wt) else acc
          else acc) ⟨false, 0, false⟩ =
        val.elim (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) fun t =>
          if C.orChild targetOr uK then
            (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult).update (t.weight wt)
          else (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult) := by
      have hmemLt : ∀ u ∈ (List.finRange (N_w M cSpace At Dt w)).take k, u.val < k := by
        intro u hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        have hiK : i < k := by simp only [List.length_take, List.length_finRange] at hi; omega
        simp [List.getElem_take, hiK]
      have hfoldEq {β : Type} (f1 f2 : β → Fin (N_w M cSpace At Dt w) → β) (init : β)
          (hagree : ∀ acc u, u.val < k → f1 acc u = f2 acc u) :
          ((List.finRange (N_w M cSpace At Dt w)).take k).foldl f1 init =
            ((List.finRange (N_w M cSpace At Dt w)).take k).foldl f2 init := by
        have aux : ∀ (l : List (Fin (N_w M cSpace At Dt w))) (init : β),
            (∀ u ∈ l, u.val < k) → l.foldl f1 init = l.foldl f2 init := by
          intro l; induction l with
          | nil => intros; rfl
          | cons x l ihl =>
            intro init hall; simp only [List.foldl_cons]
            rw [hagree init x (hall x (List.mem_cons_self ..))]
            exact ihl _ fun y hy => hall y (List.mem_cons_of_mem _ hy)
        exact aux _ init hmemLt
      have hnot : ¬(uK.val < k) := Nat.lt_irrefl k
      have hlt1 : uK.val < k + 1 := Nat.lt_succ_self k
      refine ⟨?_, ?_, ?_⟩
      · rw [htakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil, hSC]
        rw [hfoldEq (β := ℕ) _
          (fun acc u => acc + if h : u.val < k then if (pre u h).isSome then 1 else 0 else 0) 0
          (fun _ _ hu => by simp [extPre, hu, Nat.lt_succ_of_lt hu])]
        simp [extPre, hnot, hlt1]
      · rw [htakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil, hSS]
        rw [hfoldEq (β := ℕ) _
          (fun acc u => acc + if h : u.val < k then (pre u h).elim 0 (ProofTree.weight wt) else 0) 0
          (fun _ _ hu => by simp only [extPre, hu, Nat.lt_succ_of_lt hu, ↓reduceDIte])]
        simp [extPre, hnot, hlt1]; rfl
      · rw [htakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil, hRes]
        rw [hfoldEq (β := ScanOrResult) _
          (fun acc u => if h : u.val < k then
            (pre u h).elim acc fun t => if C.orChild targetOr u then acc.update (t.weight wt)
              else acc else acc) ⟨false, 0, false⟩
          (fun _ _ hu => by simp only [extPre, hu, Nat.lt_succ_of_lt hu, ↓reduceDIte]; rfl)]
        simp [extPre, hnot, hlt1]; rfl
    have hN : st.cfg.gateCount = N_w M cSpace At Dt w := by rw [hcfg]; rfl
    have hS : st.cfg.surfCount = S_w M cSpace w := by rw [hcfg]; rfl
    have hR : st.cfg.rounds = R_w At Dt w := by rw [hcfg]; rfl
    have hIn : st.cfg.inputLen = w.length := by rw [hcfg]; rfl
    have hlive : (mach M cSpace targetAccept).halted st = false := by
      simp [mach, scanMachine, scanHalted, hph]
    have hdet : (mach M cSpace targetAccept).branches st = false := by
      simp [mach, scanMachine, scanBranches, hph]
    have hlayEq : gateLayer (S_w M cSpace w) (R_w At Dt w) k = C.layer uK := gateLayer_eq uK
    have hRetShift (st' : ScanState) (h1 : st'.cfg = st.cfg)
        (h2 : st'.resultAccept = st.resultAccept) (h3 : st'.outer = st.outer)
        (h4 : st'.scan.targetOr = st.scan.targetOr) (h5 : st'.scan.scanSlot = st.scan.scanSlot)
        (dFin : DfsState) :
        let resStar := scanOrFold ((List.finRange (N_w M cSpace At Dt w)).map fun u =>
          if C.orChild targetOr u then (τStar.choice u).map (ProofTree.weight wt) else none)
        let stRet := mkScanRet (N_w M cSpace At Dt w) st' resStar dFin
        (mach M cSpace targetAccept).HaltsIn w T_ret stRet [] ∧
        (mach M cSpace targetAccept).countAccept w T_ret stRet [] = K_ret := by
      dsimp only
      have heq : ∀ res, mkScanRet (N_w M cSpace At Dt w) st' res dFin =
          mkScanRet (N_w M cSpace At Dt w) st res dFin := fun res => by
        cases st; cases st'
        simp only [mkScanRet, ScanState.mk.injEq, ScanAcc.mk.injEq, true_and,
          and_true] at h1 h2 h3 h4 h5 ⊢
        exact ⟨h1, h2, h3, h4, h5, congrArg OuterState.curCount h3, congrArg OuterState.curSum h3⟩
      rw [heq]; exact hRet dFin
    have hRunSkip :
        let stSkip : ScanState :=
          { st with phase := .scanGate, scan := { st.scan with candU := k + 1 } }
        (mach M cSpace targetAccept).HaltsIn w (d * scanOneCandTime M cSpace At Dt w + 2 + T_ret)
          stSkip [] ∧
        (mach M cSpace targetAccept).countAccept w
          (d * scanOneCandTime M cSpace At Dt w + 2 + T_ret) stSkip [] =
          if (∀ u (hu : u.val < k + 1), extPre none u hu = τStar.choice u) then K_ret else 0 := by
      intro stSkip
      obtain ⟨hpf0_c, hpf0_s, hpf0_r⟩ := hpreFold_ext none
      exact ih (k + 1) (by omega) stSkip (extPre none) (fun u hu hne => by
          dsimp only [extPre]; split_ifs with h1
          · exact hpreNone u h1 hne
          · have huEq : uK = u := Fin.ext (by change k = u.val; omega); subst huEq; rfl)
        hcfg hsd hmEq hCC hCS rfl htgt rfl
        (by simpa only [stSkip, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] using
          hpf0_c.symm)
        (by simpa only [stSkip, Option.elim_none, add_zero] using hpf0_s.symm)
        (by simpa only [stSkip, Option.elim_none] using hpf0_r.symm)
        (hRetShift stSkip rfl rfl rfl rfl rfl)
    have hiff_extNone (hτK : τStar.choice uK = none) :
        (∀ u (hu : u.val < k + 1), extPre none u hu = τStar.choice u) ↔
          (∀ u (hu : u.val < k), pre u hu = τStar.choice u) := by
      constructor
      · intro h u hu; simpa [extPre, hu] using h u (Nat.lt_succ_of_lt hu)
      · intro h u hu; dsimp only [extPre]; split_ifs with h1
        · exact h u h1
        · have huEq : uK = u := Fin.ext (by change k = u.val; omega); subst huEq; exact hτK.symm
    by_cases hlay : C.layer uK = 2 * m + 1
    · -- Layer matches: branch `false` (skip `uK`) vs `true` (verify `uK` via DFS).
      let stBr : ScanState := { st with phase := .scanBranch }
      have hstep0 : (mach M cSpace targetAccept).stepState w st [] false = stBr := by
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hN, hS, hR,
          hU, hkLt, hmEq, hlayEq, hlay, stBr]
      let stSkip : ScanState :=
        { st with phase := .scanGate, scan := { st.scan with candU := k + 1 } }
      have hstepF : (mach M cSpace targetAccept).stepState w stBr [] false = stSkip := by
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stBr, stSkip, hU]
      let stDfs : ScanState :=
        { st with phase := .dfsStep, dfs := { st.dfs with dfsCur := k, dfsW := 0 } }
      have hstepT : (mach M cSpace targetAccept).stepState w stBr [] true = stDfs := by
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stBr, stDfs, hU]
      let T_afterDfs := (d * scanOneCandTime M cSpace At Dt w + 2 + T_ret) + 3
      let K_dfs : ℕ → ℕ := fun wAcc =>
        if (∀ u (hu : u.val < k), pre u hu = τStar.choice u) ∧
           (∃ t : ProofTree C uK, τStar.choice uK = some t ∧ t.weight wt = wAcc) then K_ret else 0
      have htreeMatch (t : ProofTree C uK) :
          (∀ u (hu : u.val < k + 1), extPre (some t) u hu = τStar.choice u) ↔
            ((∀ u (hu : u.val < k), pre u hu = τStar.choice u) ∧
              ∃ t' : ProofTree C uK, τStar.choice uK = some t' ∧ t'.weight wt = t.weight wt) := by
        have hevalK : C.Eval uK := (C.eval_iff_nonempty_proofTree uK).mpr ⟨t⟩
        obtain ⟨tStar, htStar, htStarW⟩ := (C.layerTranscript_choice_spec wt m hiso hτStar uK).1
          ⟨hlay, hevalK⟩
        constructor
        · intro hall
          refine ⟨fun u hu => by simpa [extPre, hu] using hall u (Nat.lt_succ_of_lt hu), t, ?_, rfl⟩
          have hkt := hall uK (Nat.lt_succ_self k)
          simpa [extPre, uK] using hkt.symm
        · rintro ⟨hpre, t', ht', hwt⟩
          have htEq : t' = tStar := Option.some.inj (ht'.symm.trans htStar)
          subst t'
          have htMin : IsMinOn (ProofTree.weight wt) Set.univ t :=
            (C.isMinOn_iff_weight_eq_minWeight wt hevalK t).mpr (hwt.symm.trans htStarW)
          have htStarMin : IsMinOn (ProofTree.weight wt) Set.univ tStar :=
            (C.isMinOn_iff_weight_eq_minWeight wt hevalK tStar).mpr htStarW
          obtain ⟨t0, _, huniq0⟩ := hiso uK (by dsimp only [C] at hlay; omega) hevalK
          have htt : t = tStar := (huniq0 t htMin).trans (huniq0 tStar htStarMin).symm
          intro u hu; dsimp only [extPre]; split_ifs with hlt
          · exact hpre u hlt
          · have huEq : uK = u := Fin.ext (by change k = u.val; omega)
            subst huEq; simpa [htt] using htStar.symm
      have hdfs := dfs_lift M cSpace At Dt targetAccept w hseed (2 * m + 1) uK hlay stDfs []
        T_afterDfs K_dfs hcfg hsd rfl rfl fun t d0 hd0 hw0 => by
          have hwEq : d0.dfsW = t.weight wt := by simpa [stDfs] using hw0
          let stLeaf : ScanState := { stDfs with dfs := d0 }
          have htag0 : gateKindTag stLeaf.cfg.surfCount stLeaf.cfg.rounds stLeaf.dfs.dfsCur = 0 :=
            by simp [stLeaf, hd0, gateKindTag]
          let stOC1 : ScanState := { stLeaf with
            phase := .orCheck1
            scan := { st.scan with
              seenCount := st.scan.seenCount + 1, seenSum := st.scan.seenSum + d0.dfsW } }
          have hst0 : (mach M cSpace targetAccept).stepState w stLeaf [] false = stOC1 := by
            simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stLeaf, stDfs,
              stOC1, htag0]
          let b1 := w.getD (orChildQuery1 (k := kTape) (StackSym := StackSym) (State' :=
            Option State) (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w) targetOr.val) false
          let stOC2 : ScanState := { stOC1 with phase := .orCheck2, dfs := { d0 with qBit1 := b1 } }
          have hq1 : (w[scanQuery (k := kTape) (StackSym := StackSym) (State := State) cSpace
              stOC1]?).getD false = b1 := by
            simp only [scanQuery, stOC1, stLeaf, stDfs, hS, hR, hIn, htgt, reduceCtorEq, ↓reduceIte,
              b1, List.getD_eq_getElem?_getD]
          have hst1 : (mach M cSpace targetAccept).stepState w stOC1 [] false = stOC2 := by
            rw [CountingStackMachine.stepState]; dsimp only [mach, scanMachine, scanNextPhase]
            dsimp only [kTape] at hq1; rw [hq1]
          let b2 := w.getD (orChildQuery2 (k := kTape) (StackSym := StackSym) (State' :=
            Option State) (S_w M cSpace w) (R_w At Dt w) w.length (sN cSpace w) targetOr.val) false
          have hq2 : (w[scanQuery (k := kTape) (StackSym := StackSym) (State := State) cSpace
              stOC2]?).getD false = b2 := by
            simp only [scanQuery, stOC2, stOC1, stLeaf, stDfs, hS, hR, hIn, htgt, reduceCtorEq,
              ↓reduceIte, b2, List.getD_eq_getElem?_getD]
          have horIff : orChildBool M.withEmptyStackHalt (S_w M cSpace w) (R_w At Dt w) w.length
              (sN cSpace w) targetOr.val k b1 b2 = true ↔ C.orChild targetOr uK :=
            orChildBool_eq M.withEmptyStackHalt w (sN cSpace w) (R_w At Dt w) targetOr uK
          let resNext : ScanOrResult :=
            if C.orChild targetOr uK then
              (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult).update d0.dfsW
            else ⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩
          let stNext : ScanState := { stOC2 with
            phase := .scanGate
            scan := { stOC2.scan with
              candU := k + 1, gFound := resNext.found, gMinW := resNext.minW,
              gTie := resNext.tie } }
          have hst2 : (mach M cSpace targetAccept).stepState w stOC2 [] false = stNext := by
            rw [CountingStackMachine.stepState]; dsimp only [mach, scanMachine, scanNextPhase]
            dsimp only [kTape] at hq2; rw [hq2]
            simp only [stOC2, stOC1, stLeaf, stDfs, hS, hR, hIn, htgt, hU]
            by_cases hch : C.orChild targetOr uK
            · have hok : orChildBool M.withEmptyStackHalt (S_w M cSpace w) (R_w At Dt w) w.length
                  (sN cSpace w) targetOr.val k b1 b2 = true := horIff.mpr hch
              simp [stNext, stOC2, stOC1, stLeaf, stDfs, resNext, htgt, hch, hok]
            · have hnok : orChildBool M.withEmptyStackHalt (S_w M cSpace w) (R_w At Dt w) w.length
                  (sN cSpace w) targetOr.val k b1 b2 = false :=
                Bool.eq_false_iff.mpr (mt horIff.mp hch)
              simp [stNext, stOC2, stOC1, stLeaf, stDfs, resNext, htgt, hch, hnok]
          obtain ⟨hpfT_c, hpfT_s, hpfT_r⟩ := hpreFold_ext (some t)
          have hrunNext := ih (k + 1) (by omega) stNext (extPre (some t)) (fun u hu hne => by
              dsimp only [extPre]; split_ifs with h1
              · exact hpreNone u h1 hne
              · exfalso; have huEq : uK = u := Fin.ext (by change k = u.val; omega)
                subst huEq; exact hne hlay)
            hcfg hsd hmEq hCC hCS rfl htgt rfl
            (by simpa only [stNext, stOC2, stOC1, Option.isSome_some, ↓reduceIte] using hpfT_c.symm)
            (by simpa only [stNext, stOC2, stOC1, Option.elim_some, hwEq] using hpfT_s.symm)
            (by simpa only [stNext, resNext, Option.elim_some, hwEq] using hpfT_r.symm)
            (hRetShift stNext rfl rfl rfl rfl rfl)
          have hT3 : T_afterDfs =
            ((d * scanOneCandTime M cSpace At Dt w + 2 + T_ret) + 1 + 1) + 1 := rfl
          rw [hT3]
          refine det_step_stay M cSpace targetAccept w rfl rfl hst0 rfl
            (det_step_stay M cSpace targetAccept w rfl rfl hst1 rfl
              (det_step_stay M cSpace targetAccept w rfl rfl hst2 rfl ?_))
          refine ⟨hrunNext.1, hrunNext.2.trans ?_⟩
          dsimp only [K_dfs]; rw [hwEq]; exact if_congr (htreeMatch t) rfl rfl
      have hdfsMono : dfsTime (cfg_w M cSpace At Dt w).gateBits (2 * m + 1) ≤
          dfsTime (cfg_w M cSpace At Dt w).gateBits (2 * R_w At Dt w + 3) := by
        have hmono : ∀ a b, a ≤ b → dfsTime (cfg_w M cSpace At Dt w).gateBits a ≤
            dfsTime (cfg_w M cSpace At Dt w).gateBits b := by
          intro a b hab; induction hab with
          | refl => exact le_rfl
          | step _ ih' => exact ih'.trans (by simp only [dfsTime]; omega)
        exact hmono _ _ (by omega)
      let T_branch := dfsTime (cfg_w M cSpace At Dt w).gateBits (2 * R_w At Dt w + 3) + T_afterDfs
      have hrunF' := haltsIn_and_count_mono hRunSkip
        (show d * scanOneCandTime M cSpace At Dt w + 2 + T_ret ≤ T_branch by
          dsimp only [T_branch, T_afterDfs]; omega)
      have hrunT' := haltsIn_and_count_mono hdfs (Nat.add_le_add_right hdfsMono T_afterDfs)
      have hbrRun := haltsIn_and_count_branch (s := stBr) rfl rfl
        (by rw [hstepF]; exact hrunF') (by rw [hstepT]; exact hrunT')
      have hstepAll := haltsIn_and_count_det hlive hdet (by rw [hstep0]; exact hbrRun)
      have hle : T_branch + 1 + 1 ≤ (d + 1) * scanOneCandTime M cSpace At Dt w + 2 + T_ret := by
        rw [Nat.add_mul, one_mul]; dsimp only [T_branch, T_afterDfs, scanOneCandTime]; omega
      have hfin := haltsIn_and_count_mono hstepAll hle
      refine ⟨hfin.1, hfin.2.trans ?_⟩
      let _ : Fintype (ProofTree C uK) := Fintype.ofFinite _
      cases hτK : τStar.choice uK with
      | none =>
        have hsum0 : ∑ t : ProofTree C uK, K_dfs (stDfs.dfs.dfsW + t.weight wt) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [K_dfs, hτK]
        rw [hsum0, add_zero]; simp only [hiff_extNone hτK]
      | some tStar =>
        have hskip0 : ¬(∀ u (hu : u.val < k + 1), extPre none u hu = τStar.choice u) := by
          intro h; have hk0 := h uK (Nat.lt_succ_self k); simp [extPre, uK, hτK] at hk0
        simp only [hskip0, ↓reduceIte, zero_add]
        have hevalK : C.Eval uK := (C.eval_iff_nonempty_proofTree uK).mpr ⟨tStar⟩
        obtain ⟨tStar', htStar', htStarW'⟩ := (C.layerTranscript_choice_spec wt m hiso hτStar uK).1
          ⟨hlay, hevalK⟩
        have htsEq : tStar' = tStar := Option.some.inj (htStar'.symm.trans hτK)
        subst tStar'
        have hsumSingle : ∑ t : ProofTree C uK, K_dfs (stDfs.dfs.dfsW + t.weight wt) =
            K_dfs (stDfs.dfs.dfsW + tStar.weight wt) := by
          refine Finset.sum_eq_single tStar (fun t _ hne => ?_) (fun h => absurd
            (Finset.mem_univ _) h)
          have hnot : ¬(∃ t' : ProofTree C uK, τStar.choice uK = some t' ∧
              t'.weight wt = stDfs.dfs.dfsW + t.weight wt) := by
            rintro ⟨t', ht', hwt⟩
            have htEq : t' = tStar := Option.some.inj (ht'.symm.trans hτK)
            subst t'
            have htMin : IsMinOn (ProofTree.weight wt) Set.univ t :=
              (C.isMinOn_iff_weight_eq_minWeight wt hevalK t).mpr
                (by simpa [stDfs] using hwt.symm.trans htStarW')
            have htStarMin : IsMinOn (ProofTree.weight wt) Set.univ tStar :=
              (C.isMinOn_iff_weight_eq_minWeight wt hevalK tStar).mpr htStarW'
            obtain ⟨t0, _, huniq0⟩ := hiso uK (by dsimp only [C] at hlay; omega) hevalK
            exact hne ((huniq0 t htMin).trans (huniq0 tStar htStarMin).symm)
          simp [K_dfs, hnot]
        rw [hsumSingle]; simp [K_dfs, hτK, stDfs]
    · -- `C.layer uK ≠ 2 * m + 1`: deterministically skip `uK` (`val = none`).
      let stSkip : ScanState :=
        { st with phase := .scanGate, scan := { st.scan with candU := k + 1 } }
      have hstep : (mach M cSpace targetAccept).stepState w st [] false = stSkip := by
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hN, hS, hR,
          hU, hkLt, hmEq, hlayEq, hlay, stSkip]
      have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep]; exact hRunSkip)
      have hle : d * scanOneCandTime M cSpace At Dt w + 2 + T_ret + 1 ≤
          (d + 1) * scanOneCandTime M cSpace At Dt w + 2 + T_ret := by
        rw [Nat.add_mul, one_mul]; unfold scanOneCandTime; omega
      have hres := haltsIn_and_count_mono h1 hle
      exact ⟨hres.1, hres.2.trans (by simp only [hiff_extNone (τStar.none_of_ne uK hlay)])⟩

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
    (hcfg : st.cfg = cfg_w M cSpace At Dt w)
    (hsd : st.outer.seed = seed) (hmEq : st.outer.layerM = m)
    (hCC : st.outer.curCount =
      ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).count)
    (hCS : st.outer.curSum =
      ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).sum)
    (hph : st.phase = .scanGate)
    (hscan : st.scan = ⟨targetOr.val, slot, 0, 0, 0, false, 0, false⟩)
    (hcont : ∀ (res : ScanOrResult),
      (res.found = true ↔ (C_w M cSpace At Dt w).Eval targetOr) →
      (∀ hg : (C_w M cSpace At Dt w).Eval targetOr,
        res.minW = (C_w M cSpace At Dt w).minWeight (wt_w M cSpace At Dt w seed hseed) hg) →
      (res.tie = true ↔
        (C_w M cSpace At Dt w).HasOrTie (wt_w M cSpace At Dt w seed hseed) targetOr) →
      ∀ (dFin : DfsState),
        let stRet := mkScanRet (N_w M cSpace At Dt w) st res dFin
        (mach M cSpace targetAccept).HaltsIn w T_ret stRet [] ∧
        (mach M cSpace targetAccept).countAccept w T_ret stRet [] = K_ret) :
    (mach M cSpace targetAccept).HaltsIn w (scanTotalTime M cSpace At Dt w + T_ret) st [] ∧
    (mach M cSpace targetAccept).countAccept w (scanTotalTime M cSpace At Dt w + T_ret) st [] =
      K_ret := by
  classical
  let C := C_w M cSpace At Dt w
  let wt := wt_w M cSpace At Dt w seed hseed
  obtain ⟨τStar, hτStar, hτUniq⟩ := C.existsUnique_layerTranscript_of_summary wt m hiso
  have hwt0 : wt targetOr = 0 :=
    wt_or_zero M cSpace At Dt w hseed targetOr
      ((C_w_inNormalForm M cSpace At Dt w).or_of_pos_even (by omega) ⟨m + 1, by omega⟩)
  obtain ⟨hF, hMW, hT⟩ := C.scanOrFold_eq_of_summary wt (C_w_inNormalForm M cSpace At Dt w) m hiso
    hτStar htgtL hwt0
  have hrun := scanGate_lift M cSpace At Dt targetAccept w hseed hm hiso targetOr htgtL
    τStar hτStar hτUniq (N_w M cSpace At Dt w) 0 (zero_add _) st
    (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) (fun _ h0 => absurd h0 (Nat.not_lt_zero _))
    hcfg hsd hmEq hCC hCS hph (by simp [hscan]) (by simp [hscan])
    (by simp [hscan]) (by simp [hscan]) (by simp [hscan])
    (fun dFin => hcont _ hF hMW hT dFin)
  have htriv : ∀ u (hu : u.val < 0), (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) u hu =
      τStar.choice u := fun _ h0 => absurd h0 (Nat.not_lt_zero _)
  simpa [scanTotalTime, htriv] using hrun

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
    (hcfg : st.cfg = cfg_w M cSpace At Dt w)
    (hsd : st.outer.seed = seed) (hmEq : st.outer.layerM = m)
    (hCC : st.outer.curCount =
      ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).count)
    (hCS : st.outer.curSum =
      ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).sum)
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
        (mach M cSpace targetAccept).HaltsIn w T_after stNext [] ∧
        (mach M cSpace targetAccept).countAccept w T_after stNext [] = K_ret) :
    (mach M cSpace targetAccept).HaltsIn w (scanTotalTime M cSpace At Dt w + (T_after + 1))
      st [] ∧
    (mach M cSpace targetAccept).countAccept w (scanTotalTime M cSpace At Dt w + (T_after + 1))
      st [] = K_ret := by
  refine scanOr_exact M cSpace At Dt targetAccept w hseed hm hiso targetOr htgtL st slot
    (T_after + 1) K_ret hcfg hsd hmEq hCC hCS hph hscan fun res hF hMW hT dFin => ?_
  dsimp only
  set stRet := mkScanRet (N_w M cSpace At Dt w) st res dFin
  refine haltsIn_and_count_det rfl rfl ?_
  have hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp
      ((mach M cSpace targetAccept).stepState w stRet [] false)) [] = [] := by
    simp only [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet, mkScanRet]
    split_ifs <;> rfl
  rw [hstk]
  exact hcont res hF hMW hT dFin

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
        st.cfg = cfg_w M cSpace At Dt w →
        st.outer.seed = seed →
        st.outer.layerM = m →
        st.outer.curCount =
          ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).count →
        st.outer.curSum =
          ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).sum →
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
            (mach M cSpace targetAccept).HaltsIn w T_tie stSeed [] ∧
            (mach M cSpace targetAccept).countAccept w T_tie stSeed [] = K_tie) →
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
            (mach M cSpace targetAccept).HaltsIn w T_next stBuild [] ∧
            (mach M cSpace targetAccept).countAccept w T_next stBuild [] = K_next) →
        -- When `m = R + 1` and `g0 ≤ bOffOutput`:
        (m = R_w At Dt w + 1 → g0 ≤ bOffOutput (S_w M cSpace w) (R_w At Dt w)) →
        let hasTie := ∃ g : Fin (N_w M cSpace At Dt w),
          g0 ≤ g.val ∧ (C_w M cSpace At Dt w).layer g = 2 * m + 2 ∧
          (C_w M cSpace At Dt w).HasOrTie (wt_w M cSpace At Dt w seed hseed) g
        (hasTie → seed + 1 < 2 ^ ℓ_w M cSpace At Dt w) →
        (mach M cSpace targetAccept).HaltsIn w
          (d * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next) st [] ∧
        (mach M cSpace targetAccept).countAccept w
          (d * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next) st [] =
          if hasTie then K_tie
          else if m = R_w At Dt w + 1 then
            if ((C_w M cSpace At Dt w).Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
                targetAccept = true) then 1 else 0
          else K_next := by
  classical
  let C := C_w M cSpace At Dt w
  let wt := wt_w M cSpace At Dt w seed hseed
  intro d
  induction d with
  | zero =>
    intro g0 hgd st hcfg hsd hmEq hCC hCS hmode hOG hph hTieCont hBuildCont hTopLe hasTie hSeedLt
    have hN : st.cfg.gateCount = N_w M cSpace At Dt w := by rw [hcfg]; rfl
    have hR : st.cfg.rounds = R_w At Dt w := by rw [hcfg]; rfl
    have hgN : g0 = N_w M cSpace At Dt w := by omega
    have hnotTop : m ≠ R_w At Dt w + 1 := by
      intro hEq
      have hle := hTopLe hEq
      have hN' := balancedGateCount_eq_bOffOutput_succ (S_w M cSpace w) (R_w At Dt w)
      dsimp only [N_w] at hgN
      omega
    have hmLt : m < R_w At Dt w + 1 := by omega
    have hnoTie : ¬∃ g : Fin (N_w M cSpace At Dt w),
        g0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g := by
      rintro ⟨g, hge, _, _⟩; have := g.isLt; omega
    have hlive : (mach M cSpace targetAccept).halted st = false := by
      simp [mach, scanMachine, scanHalted, hph]
    have hdet : (mach M cSpace targetAccept).branches st = false := by
      simp [mach, scanMachine, scanBranches, hph]
    let stB : ScanState := { st with outer := { st.outer with
      outerMode := 1, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
    have hstep : (mach M cSpace targetAccept).stepState w st [] false = stB := by
      simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hN, hR,
        hmode, hOG, hgN, hmEq, Nat.lt_succ_iff.mp hmLt, stB]
    have hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp stB) [] = [] := by
      simp [stB, mach, scanMachine, scanStackOp, hph, applySafeStackOp]
    have hrun := hBuildCont hnoTie hmLt stB hcfg hph rfl
    have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep, hstk]; exact hrun)
    have hle : T_next + 1 ≤ 0 * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next := by
      have := le_max_right T_tie T_next; omega
    simpa [hasTie, C, wt, hnoTie, hnotTop] using haltsIn_and_count_mono h1 hle
  | succ d ih =>
    intro g0 hgd st hcfg hsd hmEq hCC hCS hmode hOG hph hTieCont hBuildCont hTopLe hasTie hSeedLt
    have hN : st.cfg.gateCount = N_w M cSpace At Dt w := by rw [hcfg]; rfl
    have hS : st.cfg.surfCount = S_w M cSpace w := by rw [hcfg]; rfl
    have hR : st.cfg.rounds = R_w At Dt w := by rw [hcfg]; rfl
    have hL : st.cfg.seedLen = ℓ_w M cSpace At Dt w := by rw [hcfg]; rfl
    have hgLt : g0 < N_w M cSpace At Dt w := by omega
    let gFin : Fin (N_w M cSpace At Dt w) := ⟨g0, hgLt⟩
    have hlive : (mach M cSpace targetAccept).halted st = false := by
      simp [mach, scanMachine, scanHalted, hph]
    have hdet : (mach M cSpace targetAccept).branches st = false := by
      simp [mach, scanMachine, scanBranches, hph]
    have hlayEq : gateLayer (S_w M cSpace w) (R_w At Dt w) g0 = C.layer gFin := gateLayer_eq gFin
    have hBuildShift (st' : ScanState) (ho : st'.outer = { st.outer with outerGate := g0 + 1 })
        (himp : (∃ g : Fin (N_w M cSpace At Dt w),
          g0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g) →
          ∃ g : Fin (N_w M cSpace At Dt w),
            g0 + 1 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g) :
        ¬(∃ g : Fin (N_w M cSpace At Dt w),
            g0 + 1 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g) →
        m < R_w At Dt w + 1 →
        ∀ stBuild : ScanState,
          stBuild.cfg = cfg_w M cSpace At Dt w →
          stBuild.phase = .outerLoop →
          stBuild.outer = { st'.outer with
            outerMode := 1, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } →
          (mach M cSpace targetAccept).HaltsIn w T_next stBuild [] ∧
          (mach M cSpace targetAccept).countAccept w T_next stBuild [] = K_next := by
      intro hno hmLt stBuild h1 h2 h3
      exact hBuildCont (fun h => hno (himp h)) hmLt stBuild h1 h2 (by simpa [ho] using h3)
    by_cases hlay : C.layer gFin = 2 * m + 2
    · -- Start OR-gate scan on `gFin`.
      let stScan : ScanState := { st with
        phase := .scanGate, scan := ⟨g0, 0, 0, 0, 0, false, 0, false⟩ }
      have hstep0 : (mach M cSpace targetAccept).stepState w st [] false = stScan := by
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hN, hS, hR,
          hmode, hOG, hgLt, hmEq, hlayEq, hlay, stScan]
      have hstk0 : applySafeStackOp ((mach M cSpace targetAccept).stackOp stScan) [] = [] := rfl
      by_cases htieG : C.HasOrTie wt gFin
      · -- Tie at `gFin`: scanReturn jumps to `.initSeed` with `seed + 1`.
        have hhasTie : ∃ g : Fin (N_w M cSpace At Dt w),
            g0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g := ⟨gFin, le_rfl, hlay, htieG⟩
        have hsdLt := hSeedLt hhasTie
        have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hm hiso gFin hlay
          stScan 0 T_tie K_tie hcfg hsd hmEq hCC hCS rfl rfl fun res _ _ hT dFin => by
            dsimp only
            have hresT : res.tie = true := hT.mpr htieG
            have hszOk : Nat.size (seed + 1) ≤ ℓ_w M cSpace At Dt w := Nat.size_le.mpr hsdLt
            set stRet := mkScanRet (N_w M cSpace At Dt w) stScan res dFin
            have hstR : (mach M cSpace targetAccept).stepState w stRet [] false =
                { stRet with phase := .initSeed, outer := { stRet.outer with seed := seed + 1 } } :=
              by simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet,
                mkScanRet, stScan, hL, hsd, hresT, hszOk]
            rw [hstR]
            exact hTieCont hhasTie hsdLt _ hcfg rfl rfl
        have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep0, hstk0]; exact hscanRun)
        have hle : scanTotalTime M cSpace At Dt w + (T_tie + 1) + 1 ≤
            (d + 1) * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next := by
          rw [Nat.add_mul, one_mul]
          have := le_max_left T_tie T_next
          dsimp only [sweepStepTime]; omega
        simpa [hasTie, C, wt, hhasTie] using haltsIn_and_count_mono h1 hle
      · -- No tie at `gFin`.
        by_cases htop : m = R_w At Dt w + 1
        · -- `gFin` MUST be `balancedOutputGate` (unique gate at layer `2 * R + 4`).
          have htopL : (C_w M cSpace At Dt w).layer gFin = 2 * R_w At Dt w + 4 := by
            dsimp only [C] at hlay; omega
          have hgOut : gFin = balancedOutputGate (S_w M cSpace w) (R_w At Dt w) :=
            (layer_eq_top_iff gFin).mp htopL
          have hgVal : g0 = bOffOutput (S_w M cSpace w) (R_w At Dt w) := by
            have := congrArg Fin.val hgOut
            simpa [gFin, balancedOutputGate_val] using this
          have hnoTie : ¬∃ g : Fin (N_w M cSpace At Dt w),
              g0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g := by
            rintro ⟨g, hge, hlg, htg⟩
            have hglTop : (C_w M cSpace At Dt w).layer g = 2 * R_w At Dt w + 4 := by
              dsimp only [C] at hlg; omega
            have hgEq : g = gFin := ((layer_eq_top_iff g).mp hglTop).trans hgOut.symm
            exact htieG (hgEq ▸ htg)
          let K_ans := if (C.Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
              targetAccept = true) then 1 else 0
          have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hm hiso gFin hlay
            stScan 0 0 K_ans hcfg hsd hmEq hCC hCS rfl rfl fun res hF _ hT dFin => by
              dsimp only
              have hresF : res.tie = false := Bool.eq_false_iff.mpr (mt hT.mp htieG)
              set stRet := mkScanRet (N_w M cSpace At Dt w) stScan res dFin
              let stDone : ScanState :=
                { stRet with phase := .haltDone, resultAccept := (res.found == targetAccept) }
              have hstR : (mach M cSpace targetAccept).stepState w stRet [] false = stDone := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet,
                  mkScanRet, stScan, stDone, hS, hR, hmEq, hOG, htop, hgVal, hresF]
              rw [hstR]
              have hd := haltsIn_and_count_halt (M := mach M cSpace targetAccept) (w := w) (t := 0)
                (s := stDone) (stk := []) (by simp [mach, scanMachine, scanHalted, stDone])
              refine ⟨hd.1, hd.2.trans ?_⟩
              simp only [mach, scanMachine, scanAccept, stDone, decide_true, Bool.true_and, K_ans,
                ← hgOut]
              cases hta : targetAccept <;> cases hrf : res.found <;> simp [hrf] at hF ⊢ <;>
                simp [C, hF]
          have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep0, hstk0]; exact hscanRun)
          have hle : scanTotalTime M cSpace At Dt w + 1 + 1 ≤
              (d + 1) * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next := by
            rw [Nat.add_mul, one_mul]; dsimp only [sweepStepTime]; omega
          simpa [hasTie, C, wt, hnoTie, htop, K_ans] using haltsIn_and_count_mono h1 hle
        · -- `m < R + 1`, no tie at `gFin`: advance to `g0 + 1`.
          have htieIff : (∃ g : Fin (N_w M cSpace At Dt w),
              g0 + 1 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g) ↔
            (∃ g : Fin (N_w M cSpace At Dt w),
              g0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g) := by
            constructor
            · rintro ⟨g, hge, h1, h2⟩; exact ⟨g, by omega, h1, h2⟩
            · rintro ⟨g, hge, h1, h2⟩
              by_cases heq : g.val = g0
              · have hgEq : g = gFin := Fin.ext heq; subst hgEq; exact absurd h2 htieG
              · exact ⟨g, by omega, h1, h2⟩
          let T_rest := d * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next
          let K_rest := if (∃ g : Fin (N_w M cSpace At Dt w),
              g0 + 1 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g) then K_tie else K_next
          have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hm hiso gFin hlay
            stScan 0 T_rest K_rest hcfg hsd hmEq hCC hCS rfl rfl fun res _ _ hT dFin => by
              dsimp only
              have hresF : res.tie = false := Bool.eq_false_iff.mpr (mt hT.mp htieG)
              set stRet := mkScanRet (N_w M cSpace At Dt w) stScan res dFin
              let stAdv : ScanState :=
                { stRet with
                  phase := .outerLoop, outer := { stRet.outer with outerGate := g0 + 1 } }
              have hstR : (mach M cSpace targetAccept).stepState w stRet [] false = stAdv := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet,
                  mkScanRet, stScan, stAdv, hR, hmEq, hOG, htop, hresF]
              rw [hstR]
              have hnext := ih (g0 + 1) (by omega) stAdv hcfg hsd hmEq hCC hCS hmode rfl rfl
                (fun h => hTieCont (htieIff.mp h)) (hBuildShift stAdv rfl htieIff.mpr)
                (fun h => absurd h htop) (fun h => hSeedLt (htieIff.mp h))
              simpa [T_rest, K_rest, htop] using hnext
          have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep0, hstk0]; exact hscanRun)
          have hle : scanTotalTime M cSpace At Dt w + (T_rest + 1) + 1 ≤
              (d + 1) * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next := by
            rw [Nat.add_mul, one_mul]
            dsimp only [T_rest, sweepStepTime]; omega
          have hfin := haltsIn_and_count_mono h1 hle
          refine ⟨hfin.1, hfin.2.trans ?_⟩
          dsimp only [hasTie, K_rest]
          simp only [htop, ↓reduceIte]
          exact if_congr htieIff rfl rfl
    · -- `C.layer gFin ≠ 2 * m + 2`: skip `g0` in 1 step.
      let stNext : ScanState := { st with outer := { st.outer with outerGate := g0 + 1 } }
      have hstep : (mach M cSpace targetAccept).stepState w st [] false = stNext := by
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hN, hS, hR,
          hmode, hOG, hgLt, hmEq, hlayEq, hlay, stNext]
      have hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp stNext) [] = [] := by
        simp [stNext, mach, scanMachine, scanStackOp, hph, applySafeStackOp]
      have hTopLe' : m = R_w At Dt w + 1 → g0 + 1 ≤ bOffOutput (S_w M cSpace w) (R_w At Dt w) := by
        intro htop
        have hle := hTopLe htop
        have hne : g0 ≠ bOffOutput (S_w M cSpace w) (R_w At Dt w) := by
          intro heq
          have hgEq : gFin = balancedOutputGate (S_w M cSpace w) (R_w At Dt w) :=
            Fin.ext (heq.trans (balancedOutputGate_val _ _).symm)
          have h2 : (C_w M cSpace At Dt w).layer gFin = 2 * R_w At Dt w + 4 :=
            (layer_eq_top_iff gFin).mpr hgEq
          dsimp only [C] at hlay
          omega
        omega
      have htieIff : (∃ g : Fin (N_w M cSpace At Dt w),
          g0 + 1 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g) ↔
        (∃ g : Fin (N_w M cSpace At Dt w),
          g0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g) := by
        constructor
        · rintro ⟨g, hge, h1, h2⟩; exact ⟨g, by omega, h1, h2⟩
        · rintro ⟨g, hge, h1, h2⟩
          by_cases heq : g.val = g0
          · have hgEq : g = gFin := Fin.ext heq; subst hgEq; exact absurd h1 hlay
          · exact ⟨g, by omega, h1, h2⟩
      have hnext := ih (g0 + 1) (by omega) stNext hcfg hsd hmEq hCC hCS hmode rfl hph
        (fun h => hTieCont (htieIff.mp h)) (hBuildShift stNext rfl htieIff.mpr) hTopLe'
        (fun h => hSeedLt (htieIff.mp h))
      have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep, hstk]; exact hnext)
      have hle : d * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next + 1 ≤
          (d + 1) * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_next := by
        rw [Nat.add_mul, one_mul]; dsimp only [sweepStepTime]; omega
      have hfin := haltsIn_and_count_mono h1 hle
      refine ⟨hfin.1, hfin.2.trans ?_⟩
      dsimp only [hasTie]
      exact if_congr htieIff rfl rfl

/-- `outerMode = 1` next-layer summary sweep across `outerGate = g0 .. N` for `m < R + 1`. -/
private theorem buildNextSweep_lift {seed m : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    (hmLt : m < R_w At Dt w + 1)
    (hiso : (C_w M cSpace At Dt w).IsMinIsolatingUpTo (wt_w M cSpace At Dt w seed hseed)
      (2 * m + 1))
    {T_next K_next : ℕ} :
    ∀ (d g0 : ℕ), g0 + d = N_w M cSpace At Dt w →
      ∀ (st : ScanState),
        st.cfg = cfg_w M cSpace At Dt w →
        st.outer.seed = seed →
        st.outer.layerM = m →
        st.outer.curCount =
          ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).count →
        st.outer.curSum =
          ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).sum →
        st.outer.outerMode = 1 →
        st.outer.outerGate = g0 →
        st.phase = .outerLoop →
        st.outer.nextCount = ((List.finRange (N_w M cSpace At Dt w)).take g0).foldl
          (fun acc u => acc + if (C_w M cSpace At Dt w).layer u = 2 * m + 3 ∧
            (C_w M cSpace At Dt w).Eval u then 1 else 0) 0 →
        st.outer.nextSum = ((List.finRange (N_w M cSpace At Dt w)).take g0).foldl
          (fun acc u => acc + if h : (C_w M cSpace At Dt w).layer u = 2 * m + 3 ∧
            (C_w M cSpace At Dt w).Eval u then
              (C_w M cSpace At Dt w).minWeight (wt_w M cSpace At Dt w seed hseed) h.2
            else 0) 0 →
        (∀ stAdv : ScanState,
          stAdv.cfg = cfg_w M cSpace At Dt w →
          stAdv.phase = .outerLoop →
          stAdv.outer.seed = seed →
          stAdv.outer.layerM = m + 1 →
          stAdv.outer.curCount =
            ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) (m + 1)).count →
          stAdv.outer.curSum =
            ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) (m + 1)).sum →
          stAdv.outer.outerMode = 0 →
          stAdv.outer.outerGate = 0 →
          (mach M cSpace targetAccept).HaltsIn w T_next stAdv [] ∧
          (mach M cSpace targetAccept).countAccept w T_next stAdv [] = K_next) →
        (mach M cSpace targetAccept).HaltsIn w
          (d * sweepStepTime M cSpace At Dt w + 4 + T_next) st [] ∧
        (mach M cSpace targetAccept).countAccept w
          (d * sweepStepTime M cSpace At Dt w + 4 + T_next) st [] = K_next := by
  classical
  let C := C_w M cSpace At Dt w
  let wt := wt_w M cSpace At Dt w seed hseed
  intro d
  induction d with
  | zero =>
    intro g0 hgd st hcfg hsd hmEq hCC hCS hmode hOG hph hNC hNS hAdv
    have hN : st.cfg.gateCount = N_w M cSpace At Dt w := by rw [hcfg]; rfl
    have hgN : g0 = N_w M cSpace At Dt w := by omega
    subst hgN
    have htake : (List.finRange (N_w M cSpace At Dt w)).take (N_w M cSpace At Dt w) =
        List.finRange (N_w M cSpace At Dt w) := List.take_of_length_le (by simp)
    have hfoldSum {f : Fin (N_w M cSpace At Dt w) → ℕ} :
        (List.finRange (N_w M cSpace At Dt w)).foldl (fun acc u => acc + f u) 0 =
          ∑ u : Fin (N_w M cSpace At Dt w), f u := by
      have aux : ∀ l : List (Fin (N_w M cSpace At Dt w)),
          l.foldl (fun acc u => acc + f u) 0 = (l.map f).sum := by
        intro l; induction l with
        | nil => rfl
        | cons x l ih =>
          simp only [List.foldl_cons, zero_add, List.map_cons, List.sum_cons]
          rw [foldl_add_init, ih]
      rw [aux, list_map_sum_eq_toFinset_sum _ (List.nodup_finRange _), List.toFinset_finRange]
    have hNC_eq : st.outer.nextCount = (C.layerSummary wt (m + 1)).count := by
      rw [hNC, htake, hfoldSum]
      unfold LayeredSemiUnboundedCircuit.layerSummary LayeredSemiUnboundedCircuit.trueAndGatesAt
      simp only [Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      have : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      simp [this, C]
    have hNS_eq : st.outer.nextSum = (C.layerSummary wt (m + 1)).sum := by
      rw [hNS, htake, hfoldSum]
      unfold LayeredSemiUnboundedCircuit.layerSummary
      refine Finset.sum_congr rfl fun u _ => ?_
      have h2m : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      simp only [C, wt, h2m]
    have hlive : (mach M cSpace targetAccept).halted st = false := by
      simp [mach, scanMachine, scanHalted, hph]
    have hdet : (mach M cSpace targetAccept).branches st = false := by
      simp [mach, scanMachine, scanBranches, hph]
    let stAdv : ScanState := { st with outer := { st.outer with
      layerM := m + 1, curCount := st.outer.nextCount, curSum := st.outer.nextSum,
      outerMode := 0, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
    have hstep : (mach M cSpace targetAccept).stepState w st [] false = stAdv := by
      simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hN,
        hmode, hOG, hmEq, stAdv]
    have hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp stAdv) [] = [] := by
      simp [stAdv, mach, scanMachine, scanStackOp, hph, applySafeStackOp]
    have hrun := hAdv stAdv hcfg hph hsd rfl hNC_eq hNS_eq rfl rfl
    have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep, hstk]; exact hrun)
    exact haltsIn_and_count_mono h1 (by omega)
  | succ d ih =>
    intro g0 hgd st hcfg hsd hmEq hCC hCS hmode hOG hph hNC hNS hAdv
    have hN : st.cfg.gateCount = N_w M cSpace At Dt w := by rw [hcfg]; rfl
    have hS : st.cfg.surfCount = S_w M cSpace w := by rw [hcfg]; rfl
    have hR : st.cfg.rounds = R_w At Dt w := by rw [hcfg]; rfl
    have hStart : st.cfg.startSurf = startSurfID M.withEmptyStackHalt w.length (sN cSpace w) := by
      rw [hcfg]; rfl
    have hgLt : g0 < N_w M cSpace At Dt w := by omega
    let gFin : Fin (N_w M cSpace At Dt w) := ⟨g0, hgLt⟩
    have htakeSucc : (List.finRange (N_w M cSpace At Dt w)).take (g0 + 1) =
        (List.finRange (N_w M cSpace At Dt w)).take g0 ++ [gFin] := by
      have hlen : g0 < (List.finRange (N_w M cSpace At Dt w)).length := by simpa using hgLt
      rw [List.take_succ_eq_append_getElem hlen]; simp [gFin]
    have hlive : (mach M cSpace targetAccept).halted st = false := by
      simp [mach, scanMachine, scanHalted, hph]
    have hdet : (mach M cSpace targetAccept).branches st = false := by
      simp [mach, scanMachine, scanBranches, hph]
    have hlayEq : gateLayer (S_w M cSpace w) (R_w At Dt w) g0 = C.layer gFin := gateLayer_eq gFin
    let T_rest := d * sweepStepTime M cSpace At Dt w + 4 + T_next
    have hAdvEval (stNext : ScanState) (hc1 : stNext.cfg = cfg_w M cSpace At Dt w)
        (hs1 : stNext.outer.seed = seed) (hm1 : stNext.outer.layerM = m)
        (hcc1 : stNext.outer.curCount = (C.layerSummary wt m).count)
        (hcs1 : stNext.outer.curSum = (C.layerSummary wt m).sum)
        (hmd1 : stNext.outer.outerMode = 1) (hog1 : stNext.outer.outerGate = g0 + 1)
        (hph1 : stNext.phase = .outerLoop)
        (hnc1 : stNext.outer.nextCount = st.outer.nextCount +
          if C.layer gFin = 2 * m + 3 ∧ C.Eval gFin then 1 else 0)
        (hns1 : stNext.outer.nextSum = st.outer.nextSum +
          if h : C.layer gFin = 2 * m + 3 ∧ C.Eval gFin then C.minWeight wt h.2 else 0) :
        (mach M cSpace targetAccept).HaltsIn w T_rest stNext [] ∧
        (mach M cSpace targetAccept).countAccept w T_rest stNext [] = K_next :=
      ih (g0 + 1) (by omega) stNext hc1 hs1 hm1 hcc1 hcs1 hmd1 hog1 hph1
        (by rw [htakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hNC]; exact hnc1)
        (by rw [htakeSucc, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hNS]; exact hns1)
        hAdv
    by_cases hlay : C.layer gFin = 2 * m + 3
    · -- `gFin` is an AND gate at layer `2 * m + 3`.
      obtain ⟨inp, hk⟩ := (C_w_inNormalForm M cSpace At Dt w).and_of_odd ⟨m + 1, by omega⟩
      have hgk := gateKind_C_w M cSpace At Dt w gFin
      change match C.kind gFin with | _ => _ at hgk
      rw [hk] at hgk; dsimp only [gFin] at hgk
      have hwtEq : evalGateWeight st.cfg st.outer.seed g0 = wt gFin := by
        rw [hcfg, hsd]; exact evalGateWeight_eq_wt M cSpace At Dt w hseed gFin
      have hAdvSkip (stR : ScanState) (hcR : stR.cfg = cfg_w M cSpace At Dt w)
          (hsR : stR.outer.seed = seed) (hmR : stR.outer.layerM = m)
          (hccR : stR.outer.curCount = (C.layerSummary wt m).count)
          (hcsR : stR.outer.curSum = (C.layerSummary wt m).sum)
          (hmdR : stR.outer.outerMode = 1) (hncR : stR.outer.nextCount = st.outer.nextCount)
          (hnsR : stR.outer.nextSum = st.outer.nextSum) (hng : ¬C.Eval gFin) :
          let stN :=
            { stR with phase := .outerLoop, outer := { stR.outer with outerGate := g0 + 1 } }
          (mach M cSpace targetAccept).HaltsIn w T_rest stN [] ∧
          (mach M cSpace targetAccept).countAccept w T_rest stN [] = K_next :=
        hAdvEval _ hcR hsR hmR hccR hcsR hmdR rfl rfl
          (by simp only [hncR, hng, and_false, ↓reduceIte, add_zero])
          (by simp only [hnsR, hng, and_false, ↓reduceDIte, add_zero])
      have hAdvAdd (stR : ScanState) (hcR : stR.cfg = cfg_w M cSpace At Dt w)
          (hsR : stR.outer.seed = seed) (hmR : stR.outer.layerM = m)
          (hccR : stR.outer.curCount = (C.layerSummary wt m).count)
          (hcsR : stR.outer.curSum = (C.layerSummary wt m).sum)
          (hmdR : stR.outer.outerMode = 1) (hgEval : C.Eval gFin) (delta : ℕ)
          (hminEq : delta = C.minWeight wt hgEval) :
          let stN := { stR with
            phase := .outerLoop,
            outer := { stR.outer with
              nextCount := st.outer.nextCount + 1, nextSum := st.outer.nextSum + delta,
              outerGate := g0 + 1 } }
          (mach M cSpace targetAccept).HaltsIn w T_rest stN [] ∧
          (mach M cSpace targetAccept).countAccept w T_rest stN [] = K_next :=
        hAdvEval _ hcR hsR hmR hccR hcsR hmdR rfl rfl
          (by simp only [hlay, hgEval, and_self, ↓reduceIte])
          (by simp only [hlay, hgEval, and_self, ↓reduceDIte, hminEq])
      cases inp with
      | unary c =>
        obtain ⟨htag1, hc1⟩ := hgk
        have hcL : C.layer c = 2 * m + 2 := by have := C.layer_andUnary hk; omega
        let stScan : ScanState := { st with
          phase := .scanGate, scan := ⟨c.val, 1, 0, 0, 0, false, 0, false⟩ }
        have hstep0 : (mach M cSpace targetAccept).stepState w st [] false = stScan := by
          simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hN, hS, hR,
            hStart, hmode, hOG, hgLt, hmEq, hlayEq, hlay, htag1, hc1, stScan]
        have hscanRun := scanOr_then_det M cSpace At Dt targetAccept w hseed hmLt.le hiso
          c hcL stScan 1 T_rest K_next hcfg hsd hmEq hCC hCS rfl rfl
          fun res hF hMW _ dFin => by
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
              exact hAdvAdd stRet hcfg hsd hmEq hCC hCS hmode hgEval _
                (by rw [hMW hcEval, C.minWeight_andUnary wt hk hgEval hcEval])
            · have hrf : res.found = false := Bool.eq_false_iff.mpr (mt hF.mp hcEval)
              have hstR : (mach M cSpace targetAccept).stepState w stRet [] false =
                  { stRet with
                    phase := .outerLoop, outer := { stRet.outer with outerGate := g0 + 1 } } := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet,
                  mkScanRet, stScan, hOG, hrf]
              rw [hstR]
              exact hAdvSkip stRet hcfg hsd hmEq hCC hCS hmode rfl rfl
                (fun h => hcEval ((C.eval_andUnary hk).mp h))
        have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep0]; exact hscanRun)
        have hle : scanTotalTime M cSpace At Dt w + (T_rest + 1) + 1 ≤
            (d + 1) * sweepStepTime M cSpace At Dt w + 4 + T_next := by
          rw [Nat.add_mul, one_mul]; dsimp only [T_rest, sweepStepTime]; omega
        exact haltsIn_and_count_mono h1 hle
      | binary l r =>
        obtain ⟨htag2, hc1, hc2⟩ := hgk
        have hlr := C.layer_andBinary hk
        have hlL : C.layer l = 2 * m + 2 := by have := hlr.1; omega
        have hrL : C.layer r = 2 * m + 2 := by have := hlr.2; omega
        let stScan1 : ScanState := { st with
          phase := .scanGate, scan := ⟨l.val, 2, 0, 0, 0, false, 0, false⟩ }
        have hstep0 : (mach M cSpace targetAccept).stepState w st [] false = stScan1 := by
          simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hN, hS, hR,
            hStart, hmode, hOG, hgLt, hmEq, hlayEq, hlay, htag2, hc1, stScan1]
        let T_afterL := scanTotalTime M cSpace At Dt w + (T_rest + 1)
        have hscan1 := scanOr_then_det M cSpace At Dt targetAccept w hseed (Nat.le_of_lt hmLt) hiso
          l hlL stScan1 2 T_afterL K_next hcfg hsd hmEq hCC hCS rfl rfl
          fun resL hFL hMWL _ dFinL => by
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
                  mkScanRet, stScan1, stScan2, hS, hR, hOG, hrfL, hc2]
              rw [hstR1]
              exact scanOr_then_det M cSpace At Dt targetAccept w hseed (Nat.le_of_lt hmLt) hiso
                r hrL stScan2 3 T_rest K_next hcfg hsd hmEq hCC hCS rfl rfl
                fun resR hFR hMWR _ dFinR => by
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
                    exact hAdvAdd stRet2 hcfg hsd hmEq hCC hCS hmode hgEval _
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
                    exact hAdvSkip stRet2 hcfg hsd hmEq hCC hCS hmode rfl rfl
                      (fun h => hrEval ((C.eval_andBinary hk).mp h).2)
            · have hrfL : resL.found = false := Bool.eq_false_iff.mpr (mt hFL.mp hlEval)
              have hstR1 : (mach M cSpace targetAccept).stepState w stRet1 [] false =
                  { stRet1 with
                    phase := .outerLoop, outer := { stRet1.outer with outerGate := g0 + 1 } } := by
                simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, stRet1,
                  mkScanRet, stScan1, hOG, hrfL]
              rw [hstR1]
              exact haltsIn_and_count_mono
                (hAdvSkip stRet1 hcfg hsd hmEq hCC hCS hmode rfl rfl
                  (fun h => hlEval ((C.eval_andBinary hk).mp h).1))
                (by dsimp only [T_afterL]; omega)
        have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep0]; exact hscan1)
        have hle : scanTotalTime M cSpace At Dt w + (T_afterL + 1) + 1 ≤
            (d + 1) * sweepStepTime M cSpace At Dt w + 4 + T_next := by
          rw [Nat.add_mul, one_mul]; dsimp only [T_afterL, T_rest, sweepStepTime]; omega
        exact haltsIn_and_count_mono h1 hle
    · -- `C.layer gFin ≠ 2 * m + 3`: skip in 1 step.
      let stNext : ScanState := { st with outer := { st.outer with outerGate := g0 + 1 } }
      have hstep : (mach M cSpace targetAccept).stepState w st [] false = stNext := by
        simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hN, hS, hR,
          hmode, hOG, hgLt, hmEq, hlayEq, hlay, stNext]
      have hstk : applySafeStackOp ((mach M cSpace targetAccept).stackOp stNext) [] = [] := by
        simp [stNext, mach, scanMachine, scanStackOp, hph, applySafeStackOp]
      have hnext := hAdvEval stNext hcfg hsd hmEq hCC hCS hmode rfl hph
        (by simp only [stNext, hlay, false_and, ↓reduceIte, add_zero])
        (by simp only [stNext, hlay, false_and, ↓reduceDIte, add_zero])
      have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep, hstk]; exact hnext)
      exact haltsIn_and_count_mono h1 (by
        rw [Nat.add_mul, one_mul]; dsimp only [T_rest, sweepStepTime]; omega)

/-- Complete layer loop for a single seed starting from AND-layer `m ≤ R + 1`. -/
private theorem layerLoop_lift {seed : ℕ} (hseed : seed < 2 ^ ℓ_w M cSpace At Dt w)
    {T_tie K_tie : ℕ} :
    ∀ (rem m : ℕ), m + rem = R_w At Dt w + 1 →
      (C_w M cSpace At Dt w).IsMinIsolatingUpTo (wt_w M cSpace At Dt w seed hseed) (2 * m + 1) →
      ∀ (st : ScanState),
        st.cfg = cfg_w M cSpace At Dt w →
        st.phase = .outerLoop →
        st.outer.seed = seed →
        st.outer.layerM = m →
        st.outer.curCount =
          ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).count →
        st.outer.curSum =
          ((C_w M cSpace At Dt w).layerSummary (wt_w M cSpace At Dt w seed hseed) m).sum →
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
            (mach M cSpace targetAccept).HaltsIn w T_tie stSeed [] ∧
            (mach M cSpace targetAccept).countAccept w T_tie stSeed [] = K_tie) →
        (mach M cSpace targetAccept).HaltsIn w
          ((rem + 1) * oneLayerTime M cSpace At Dt w + T_tie) st [] ∧
        (mach M cSpace targetAccept).countAccept w
          ((rem + 1) * oneLayerTime M cSpace At Dt w + T_tie) st [] =
          if (C_w M cSpace At Dt w).IsMinIsolating (wt_w M cSpace At Dt w seed hseed) then
            if ((C_w M cSpace At Dt w).Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
                targetAccept = true) then 1 else 0
          else K_tie := by
  classical
  let C := C_w M cSpace At Dt w
  let wt := wt_w M cSpace At Dt w seed hseed
  intro rem
  induction rem with
  | zero =>
    intro m hmEq hiso st hcfg hph hsd hm hCC hCS hmode hOG hNotIsoLt hTieCont
    have hmTop : m = R_w At Dt w + 1 := by omega
    have hisoIff : C.IsMinIsolating wt ↔ ¬∃ g : Fin (N_w M cSpace At Dt w),
        0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g := by
      rw [C.isMinIsolating_iff_forall_not_hasOrTie wt (C_w_inNormalForm M cSpace At Dt w)]
      constructor
      · intro hall; rintro ⟨g, _, hlay, ht⟩
        dsimp only [C] at hlay
        exact hall g ((C_w_inNormalForm M cSpace At Dt w).or_of_pos_even (by omega) ⟨m + 1,
          by omega⟩) ht
      · intro hno g hkind ht
        have hgl : C.layer g ≤ 2 * R_w At Dt w + 4 := balancedCircuitFin_layer_le g
        by_cases hlt : C.layer g < 2 * m + 2
        · have hge : C.layer g ≤ 2 * m + 1 := by omega
          rcases ht with ⟨u, v, hcu, hcv, hne, hu, hv, heq, hmin⟩
          have hg : C.Eval g := (C.eval_or hkind).mpr ⟨u, hcu, hu⟩
          obtain ⟨tu, htu⟩ := C.exists_isMinOn_proofTree wt hu
          obtain ⟨tv, htv⟩ := C.exists_isMinOn_proofTree wt hv
          have hminU : IsMinOn (ProofTree.weight wt) Set.univ (.orChoice hkind hcu tu) :=
            isMinOn_univ_iff.mpr fun q => by
              cases q with
              | @orChoice _ c h' hch sub =>
                have hc : C.Eval c := (C.eval_iff_nonempty_proofTree c).mpr ⟨sub⟩
                have := hmin c hch hc
                have := C.minWeight_le wt hc sub
                have := C.minWeight_eq_of_isMinOn wt hu htu
                simp only [ProofTree.weight]; omega
              | _ => cases hkind.symm.trans ‹_›
          have hminV : IsMinOn (ProofTree.weight wt) Set.univ (.orChoice hkind hcv tv) :=
            isMinOn_univ_iff.mpr fun q => by
              have hle := isMinOn_univ_iff.mp hminU q
              have hwu := C.minWeight_eq_of_isMinOn wt hu htu
              have hwv := C.minWeight_eq_of_isMinOn wt hv htv
              simp only [ProofTree.weight] at hle ⊢; omega
          obtain ⟨_, _, huniq⟩ := hiso g hge hg
          have htree := (huniq _ hminU).trans (huniq _ hminV).symm
          cases htree; exact hne rfl
        · exact hno ⟨g, Nat.zero_le _, by dsimp only [C] at hlt hgl ⊢; omega, ht⟩
    have hrun := tieSweep_lift M cSpace At Dt targetAccept w hseed (by omega) hiso
      (T_tie := T_tie) (T_next := 0) (K_tie := K_tie) (K_next := 0)
      (N_w M cSpace At Dt w) 0 (zero_add _) st hcfg hsd hm hCC hCS hmode hOG hph
      (fun htie hsdLt stS h1 h2 h3 => hTieCont (mt hisoIff.mp
        (not_not.mpr htie)) hsdLt stS h1 h2 h3)
      (fun _ h => by omega) (fun _ => Nat.zero_le _)
      (fun h => hNotIsoLt (mt hisoIff.mp (not_not.mpr h)))
    have hle : N_w M cSpace At Dt w * sweepStepTime M cSpace At Dt w + 4 + max T_tie 0 ≤
        (0 + 1) * oneLayerTime M cSpace At Dt w + T_tie := by
      dsimp only [oneLayerTime]; omega
    have hfin := haltsIn_and_count_mono hrun hle
    refine ⟨hfin.1, hfin.2.trans ?_⟩
    by_cases hisoFull : C.IsMinIsolating wt
    · have hno : ¬∃ g : Fin (N_w M cSpace At Dt w),
          0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g := hisoIff.mp hisoFull
      dsimp only [C, wt] at hisoFull hno ⊢
      simp only [hisoFull, hno, ↓reduceIte]
      simp only [hmTop, ↓reduceIte]
    · have hyes : ∃ g : Fin (N_w M cSpace At Dt w),
          0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g := by
        by_contra hno; exact hisoFull (hisoIff.mpr hno)
      dsimp only [C, wt] at hisoFull hyes ⊢
      simp only [hisoFull, hyes, ↓reduceIte]
  | succ rem ih =>
    intro m hmEq hiso st hcfg hph hsd hm hCC hCS hmode hOG hNotIsoLt hTieCont
    have hmLt : m < R_w At Dt w + 1 := by omega
    let K_ans := if C.IsMinIsolating wt then
      if (C.Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔ targetAccept = true)
      then 1 else 0 else K_tie
    by_cases htieM : ∃ g : Fin (N_w M cSpace At Dt w),
        0 ≤ g.val ∧ C.layer g = 2 * m + 2 ∧ C.HasOrTie wt g
    · have hnotIso : ¬C.IsMinIsolating wt := by
        intro hIso
        obtain ⟨g, _, hlay, ht⟩ := htieM
        dsimp only [C] at hlay
        exact (C.isMinIsolating_iff_forall_not_hasOrTie wt
          (C_w_inNormalForm M cSpace At Dt w)).mp hIso g
          ((C_w_inNormalForm M cSpace At Dt w).or_of_pos_even (by omega) ⟨m + 1, by omega⟩) ht
      have hrun := tieSweep_lift M cSpace At Dt targetAccept w hseed (by omega) hiso
        (T_tie := T_tie) (T_next := 0) (K_tie := K_tie) (K_next := K_ans)
        (N_w M cSpace At Dt w) 0 (zero_add _) st hcfg hsd hm hCC hCS hmode hOG hph
        (fun _ => hTieCont hnotIso)
        (fun hno => absurd htieM hno) (fun h => by omega) (fun _ => hNotIsoLt hnotIso)
      have hle : N_w M cSpace At Dt w * sweepStepTime M cSpace At Dt w + 4 + max T_tie 0 ≤
          (rem + 1 + 1) * oneLayerTime M cSpace At Dt w + T_tie := by
        have : 1 * oneLayerTime M cSpace At Dt w ≤ (rem + 1 + 1) * oneLayerTime M cSpace At Dt w :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [oneLayerTime] at this ⊢; omega
      have hfin := haltsIn_and_count_mono hrun hle
      refine ⟨hfin.1, hfin.2.trans ?_⟩
      dsimp only [C, wt] at htieM hnotIso ⊢
      simp only [htieM, hnotIso, ↓reduceIte]
    · have hisoNext : C.IsMinIsolatingUpTo wt (2 * (m + 1) + 1) :=
        C.isMinIsolatingUpTo_succ_of_not_hasOrTie wt (C_w_inNormalForm M cSpace At Dt w) hiso
          fun g hgl => fun ht => htieM ⟨g, Nat.zero_le _, hgl, ht⟩
      let T_nextLayer := (rem + 1) * oneLayerTime M cSpace At Dt w + T_tie
      let T_build := N_w M cSpace At Dt w * sweepStepTime M cSpace At Dt w + 4 + T_nextLayer
      have hrun := tieSweep_lift M cSpace At Dt targetAccept w hseed (by omega) hiso
        (T_tie := T_tie) (T_next := T_build) (K_tie := K_tie) (K_next := K_ans)
        (N_w M cSpace At Dt w) 0 (zero_add _) st hcfg hsd hm hCC hCS hmode hOG hph
        (fun h => absurd h htieM)
        (fun _ _ stBuild h1 h2 h3 => by
          refine buildNextSweep_lift M cSpace At Dt targetAccept w hseed hmLt hiso
            (T_next := T_nextLayer) (K_next := K_ans) (N_w M cSpace At Dt w) 0 (zero_add _)
            stBuild h1 (by rw [h3]; exact hsd) (by rw [h3]; exact hm)
            (by rw [h3]; exact hCC) (by rw [h3]; exact hCS) (by rw [h3]) (by rw [h3]) h2
            (by rw [h3]; rfl) (by rw [h3]; rfl)
            fun stAdv ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 =>
              ih (m + 1) (by omega) hisoNext stAdv ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8
                hNotIsoLt hTieCont)
        (fun h => by omega) (fun h => absurd h htieM)
      have hle : N_w M cSpace At Dt w * sweepStepTime M cSpace At Dt w + 4 + max T_tie T_build ≤
          (rem + 1 + 1) * oneLayerTime M cSpace At Dt w + T_tie := by
        have hmax : max T_tie T_build = T_build :=
          max_eq_right (by dsimp only [T_build, T_nextLayer]; omega)
        rw [hmax, Nat.add_mul, one_mul]
        dsimp only [T_build, T_nextLayer, oneLayerTime]; omega
      have hfin := haltsIn_and_count_mono hrun hle
      refine ⟨hfin.1, hfin.2.trans ?_⟩
      dsimp only [K_ans, C, wt] at htieM ⊢
      simp only [htieM, show m ≠ R_w At Dt w + 1 by omega, ↓reduceIte]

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
        (mach M cSpace targetAccept).HaltsIn w T_tie stNext [] ∧
        (mach M cSpace targetAccept).countAccept w T_tie stNext [] = K_tie) :
    (mach M cSpace targetAccept).HaltsIn w (oneSeedTime M cSpace At Dt w + T_tie) st [] ∧
    (mach M cSpace targetAccept).countAccept w (oneSeedTime M cSpace At Dt w + T_tie) st [] =
      if (C_w M cSpace At Dt w).IsMinIsolating (wt_w M cSpace At Dt w seed hseed) then
        if ((C_w M cSpace At Dt w).Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
            targetAccept = true) then 1 else 0
      else K_tie := by
  let C := C_w M cSpace At Dt w
  let g1 : Fin (N_w M cSpace At Dt w) :=
    balancedGateEquivFin (S_w M cSpace w) (R_w At Dt w) .andTrue
  have hwt1 : evalGateWeight (cfg_w M cSpace At Dt w) seed 1 =
      wt_w M cSpace At Dt w seed hseed g1 := by
    rw [← balancedGateEquivFin_andTrue (S_w M cSpace w) (R_w At Dt w)]
    exact evalGateWeight_eq_wt M cSpace At Dt w hseed g1
  have hsum0 : C.layerSummary (wt_w M cSpace At Dt w seed hseed) 0 =
      ⟨1, wt_w M cSpace At Dt w seed hseed g1⟩ :=
    balancedCircuitFin_layerSummary_zero _ (wt_leaf_zero M cSpace At Dt w hseed)
  let stOut : ScanState := { st with
    phase := .outerLoop
    outer := { st.outer with
      layerM := 0, curCount := 1, curSum := wt_w M cSpace At Dt w seed hseed g1,
      outerMode := 0, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
  have hstep : (mach M cSpace targetAccept).stepState w st [] false = stOut := by
    have hw : evalGateWeight st.cfg st.outer.seed 1 = wt_w M cSpace At Dt w seed hseed g1 := by
      rw [hcfg, hsd]; exact hwt1
    simp [CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hw, stOut]
  have hlay := layerLoop_lift M cSpace At Dt targetAccept w hseed (T_tie := T_tie) (K_tie := K_tie)
    (R_w At Dt w + 1) 0 (zero_add _)
    (C.isMinIsolatingUpTo_one (wt_w M cSpace At Dt w seed hseed)
      (C_w_inNormalForm M cSpace At Dt w))
    stOut hcfg rfl hsd rfl (by dsimp only [stOut]; rw [hsum0]) (by dsimp only [stOut]; rw [hsum0])
    rfl rfl hNotIsoLt hTieCont
  have hlive : (mach M cSpace targetAccept).halted st = false := by
    simp [mach, scanMachine, scanHalted, hph]
  have hdet : (mach M cSpace targetAccept).branches st = false := by
    simp [mach, scanMachine, scanBranches, hph]
  have h1 := haltsIn_and_count_det hlive hdet (by rw [hstep]; exact hlay)
  exact haltsIn_and_count_mono h1 (by
    have hR2 : R_w At Dt w + 1 + 1 = R_w At Dt w + 2 := by omega
    rw [hR2]; dsimp only [oneSeedTime]; omega)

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
        (mach M cSpace targetAccept).HaltsIn w ((d + 1) * oneSeedTime M cSpace At Dt w) st [] ∧
        (mach M cSpace targetAccept).countAccept w ((d + 1) * oneSeedTime M cSpace At Dt w) st [] =
          if ((C_w M cSpace At Dt w).Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
              targetAccept = true) then 1 else 0 := by
  intro d
  induction d with
  | zero =>
    intro seed hsdEq st hcfg hph hsd
    have hEq : seed = sStar := by omega
    subst hEq
    have hrun := initSeed_layerLoop M cSpace At Dt targetAccept w hsStarLt st hcfg hph hsd
      (T_tie := 0) (K_tie := 0) (fun h => absurd hsStarIso h) (fun h => absurd hsStarIso h)
    simpa only [hsStarIso, ↓reduceIte, zero_add, one_mul, add_zero] using hrun
  | succ d ih =>
    intro seed hsdEq st hcfg hph hsd
    have hseedLt : seed < 2 ^ ℓ_w M cSpace At Dt w := by omega
    have hseedSuccLt : seed + 1 < 2 ^ ℓ_w M cSpace At Dt w := by omega
    have hrun := initSeed_layerLoop M cSpace At Dt targetAccept w hseedLt st hcfg hph hsd
      (T_tie := (d + 1) * oneSeedTime M cSpace At Dt w)
      (K_tie := if ((C_w M cSpace At Dt w).Eval
        (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔ targetAccept = true) then 1 else 0)
      (fun _ => hseedSuccLt)
      (fun _ _ stNext hn1 hn2 hn3 => ih (seed + 1) (by omega) stNext hn1 hn2 hn3)
    have hfin := haltsIn_and_count_mono hrun
      (show oneSeedTime M cSpace At Dt w + (d + 1) * oneSeedTime M cSpace At Dt w ≤
        (d + 1 + 1) * oneSeedTime M cSpace At Dt w by
          rw [Nat.add_mul (d + 1) 1, one_mul, Nat.add_comm])
    refine ⟨hfin.1, hfin.2.trans ?_⟩
    split_ifs <;> rfl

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
    (mach M cSpace targetAccept).HaltsIn w (totalAbsTime M cSpace At Dt w) st0 [] ∧
    (mach M cSpace targetAccept).countAccept w (totalAbsTime M cSpace At Dt w) st0 [] =
      if (M.Accepts w ↔ targetAccept = true) then 1 else 0 := by
  intro st0
  obtain ⟨seedFn, hisoFn⟩ :=
    (C_w M cSpace At Dt w).exists_generatedGateWeight_isMinIsolating
      (C_w_inNormalForm M cSpace At Dt w)
  let sFin := BitString.equivFin (ℓ_w M cSpace At Dt w) seedFn
  have hiso : (C_w M cSpace At Dt w).IsMinIsolating
      (wt_w M cSpace At Dt w sFin.val sFin.isLt) := by
    have hη : (⟨sFin.val, sFin.isLt⟩ : Fin (2 ^ ℓ_w M cSpace At Dt w)) = sFin := rfl
    simpa only [wt_w, hη, sFin, Equiv.symm_apply_apply] using hisoFn
  have hrun := seedLoop_lift M cSpace At Dt targetAccept w sFin.isLt hiso sFin.val 0 (zero_add _)
    st0 rfl rfl rfl
  have hle : (sFin.val + 1) * oneSeedTime M cSpace At Dt w ≤ totalAbsTime M cSpace At Dt w := by
    have h1 : sFin.val + 1 ≤ 2 ^ ℓ_w M cSpace At Dt w := sFin.isLt
    have h2 := Nat.mul_le_mul_right (oneSeedTime M cSpace At Dt w) h1
    dsimp only [totalAbsTime]; omega
  have hfin := haltsIn_and_count_mono hrun hle
  have hiff : (C_w M cSpace At Dt w).Eval (balancedOutputGate (S_w M cSpace w) (R_w At Dt w)) ↔
      M.Accepts w := auxPDA_balancedCircuitFin_iff M w hs ht
  refine ⟨hfin.1, hfin.2.trans ?_⟩
  simp only [hiff]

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
  seenCount_cand :
    st.scan.seenCount ≤ st.scan.candU +
      if st.phase = .orCheck1 ∨ st.phase = .orCheck2 then 1 else 0
  seenSum_cand :
    st.scan.seenSum ≤ (st.scan.candU +
      if st.phase = .orCheck1 ∨ st.phase = .orCheck2 then 1 else 0) * maxDfsW M cSpace At Dt w
  -- In `scanBranch`, `orCheck1`, `orCheck2`, and DFS phases, `candU < N_w`.
  orCheck_candLt : (st.phase = .scanBranch ∨ st.phase = .orCheck1 ∨ st.phase = .orCheck2 ∨
    st.phase = .dfsStep ∨ st.phase = .dfsPushDelim ∨ st.phase = .dfsPushBit ∨
    st.phase = .dfsPopBit ∨ st.phase = .dfsPopDone ∨ st.phase = .dfsGuessOr ∨
    st.phase = .dfsOrQ1 ∨ st.phase = .dfsOrQ2) →
    st.scan.candU < N_w M cSpace At Dt w
  -- In `scanReturn`, `outerGate < N_w`.
  scanReturn_gateLt : (st.phase = .scanReturn) → st.outer.outerGate < N_w M cSpace At Dt w
  -- In `scanGate`/`scanBranch`/`orCheck1`/`orCheck2` and DFS, `outerGate < N_w`.
  inScan_gateLt : (st.phase = .scanGate ∨ st.phase = .scanBranch ∨ st.phase = .orCheck1 ∨
    st.phase = .orCheck2 ∨ st.phase = .dfsStep ∨ st.phase = .dfsPushDelim ∨
    st.phase = .dfsPushBit ∨ st.phase = .dfsPopBit ∨ st.phase = .dfsPopDone ∨
    st.phase = .dfsGuessOr ∨ st.phase = .dfsOrQ1 ∨ st.phase = .dfsOrQ2) →
    st.outer.outerGate < N_w M cSpace At Dt w

  -- In `dfsOrQ1`/`dfsOrQ2`, `guessVal < N_w`.
  orQ_guessLt : (st.phase = .dfsOrQ1 ∨ st.phase = .dfsOrQ2) →
    st.dfs.guessVal < N_w M cSpace At Dt w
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
  seenCount_cand := by simp
  seenSum_cand := by simp
  orCheck_candLt := by simp
  scanReturn_gateLt := by simp
  inScan_gateLt := by simp
  orQ_guessLt := by simp
  dfsOrQ2_qBit1 := by simp

private theorem gateChild2_le_gateCount {S R : ℕ} (g : Fin (balancedGateCount S R)) :
    gateChild2 S R g.val ≤ balancedGateCount S R := by
  have hSpos : 0 < S ∨ S = 0 := (Nat.eq_zero_or_pos S).symm
  rcases hSpos with hS | rfl
  · let C0 := balancedCircuitFin (⟨0, hS⟩ : Fin S) (fun _ => False) (fun _ _ => False)
      (fun _ _ _ _ => False) R
    have hgk := gateKind_eq (start := (⟨0, hS⟩ : Fin S)) (accept := fun _ => False)
      (stay := fun _ _ => False) (pushPop := fun _ _ _ _ => False) g
    change match C0.kind g with | _ => _ at hgk
    have hNonBin (hnb : ∀ l r, C0.kind g ≠ .and (.binary l r)) : gateChild2 S R g.val = 0 := by
      have hrb := balancedGateEquivFin_bounds S R ((balancedGateEquivFin S R).symm g)
      rw [Equiv.apply_symm_apply] at hrb
      cases hsym : (balancedGateEquivFin S R).symm g with
      | leafTrue | andTrue | orP _ _ _ | orQ _ _ _ _ _ | andAccept _ | output =>
        rw [hsym] at hrb; dsimp only at hrb; unfold gateChild2
        have hm : 2 = bOffOrP ∧ bOffOrP ≤ bOffOrQ S R ∧ bOffOrQ S R ≤ bOffAndPPlug S R ∧
            bOffAndPPlug S R ≤ bOffAndQComp S R ∧ bOffAndQComp S R ≤ bOffAndQLeft S R ∧
            bOffAndQLeft S R ≤ bOffAndQRight S R ∧ bOffAndQRight S R ≤ bOffAndAccept S R ∧
            bOffAndAccept S R ≤ bOffOutput S R := by
          unfold bOffOrP bOffOrQ bOffAndPPlug bOffAndQComp bOffAndQLeft bOffAndQRight
            bOffAndAccept bOffOutput
          exact ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
            Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
            Nat.le_add_right _ _⟩
        split_ifs <;> first | rfl | omega
      | andPPlug _ _ _ _ _ | andQComp _ _ _ _ _ _ _ | andQLeft _ _ _ _ _ _
      | andQRight _ _ _ _ _ _ =>
        have hk : C0.kind g = (BalancedGate.kind (⟨0, hS⟩ : Fin S)
            ((balancedGateEquivFin S R).symm g)).map (balancedGateEquivFin S R) := rfl
        rw [hsym] at hk
        simp only [BalancedGate.kind, GateKind.map, AndInputs.map] at hk
        exact (hnb _ _ hk).elim
    cases hk : C0.kind g with
    | and inp =>
      cases inp with
      | binary _ r =>
        rw [hk] at hgk; obtain ⟨_, _, hr⟩ := hgk; rw [hr]; exact r.isLt.le
      | unary _ =>
        rw [hNonBin (fun _ _ h => by cases hk.symm.trans h)]; exact Nat.zero_le _
    | leaf _ | or =>
      rw [hNonBin (fun _ _ h => by cases hk.symm.trans h)]; exact Nat.zero_le _
  · simp only [gateChild2, bOffAndPPlug, bOffAndQComp, bOffAndQLeft, bOffAndQRight, bOffAndAccept,
      bOffOrQ, bOffOrP, bS2, bS4, bS5, bS6, balancedGateCount, Nat.mul_zero, Nat.zero_mul,
      Nat.add_zero]
    split_ifs <;> omega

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
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2) :
    st.scan.seenCount ≤ st.scan.candU ∧
    st.scan.seenSum ≤ st.scan.candU * maxDfsW M cSpace At Dt w := by
  have hnot : ¬(st.phase = .orCheck1 ∨ st.phase = .orCheck2) := fun h => h.elim hph.1 hph.2
  have hsc := hb.seenCount_cand; have hss := hb.seenSum_cand
  simp only [hnot, ↓reduceIte, add_zero] at hsc hss
  exact ⟨hsc, hss⟩

private lemma StateBound.dfsStack_of_eq {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase = .dfsStep ∨ st.phase = .dfsPopDone ∨
      st.phase = .dfsGuessOr ∨ st.phase = .dfsOrQ1 ∨ st.phase = .dfsOrQ2) :
    ∃ (cur : Fin (N_w M cSpace At Dt w)) (gs : List (Fin (N_w M cSpace At Dt w))),
      st.dfs.dfsCur = cur.val ∧ stk = encodeGateStack gs ∧
      st.dfs.dfsW + (C_w M cSpace At Dt w).dfsPotential cur gs * maxGateW M cSpace At Dt w ≤
        maxDfsW M cSpace At Dt w := by
  have h := hb.stack_inv; unfold dfsStackInv at h
  rcases hph with hph | hph | hph | hph | hph <;> rw [hph] at h <;> exact h

private lemma StateBound.toHalt {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2)
    {ph : ScanPhase} (hph' : ph = .haltReject ∨ ph = .haltDone) (res : Bool := st.resultAccept) :
    StateBound M cSpace At Dt w { st with phase := ph, resultAccept := res } stk := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  rcases hph' with rfl | rfl <;>
    exact { hb with
      stack_inv := trivial
      seenCount_cand := by simp only [reduceCtorEq, or_self, ↓reduceIte, add_zero]; exact hsc
      seenSum_cand := by simp only [reduceCtorEq, or_self, ↓reduceIte, add_zero]; exact hss
      orCheck_candLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff]
      scanReturn_gateLt := by simp only [reduceCtorEq, IsEmpty.forall_iff]
      inScan_gateLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff]
      orQ_guessLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff]
      dfsOrQ2_qBit1 := by simp only [reduceCtorEq, IsEmpty.forall_iff] }

private lemma StateBound.toOuter {st : ScanState}
    (hb : StateBound M cSpace At Dt w st [])
    (hph : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2)
    {ph : ScanPhase} (hph' : ph = .outerLoop ∨ ph = .initSeed) {o' : OuterState}
    (hsd : o'.seed < 2 ^ ℓ_w M cSpace At Dt w) (hlm : o'.layerM ≤ R_w At Dt w + 1)
    (hmd : o'.outerMode ≤ 1) (hog : o'.outerGate ≤ N_w M cSpace At Dt w)
    (hcc : o'.curCount ≤ N_w M cSpace At Dt w) (hnc : o'.nextCount ≤ o'.outerGate)
    (hcs : o'.curSum ≤ 3 * N_w M cSpace At Dt w * maxDfsW M cSpace At Dt w)
    (hns : o'.nextSum ≤ o'.outerGate * (3 * maxDfsW M cSpace At Dt w))
    (halw : o'.andLeftW ≤ maxDfsW M cSpace At Dt w)
    (hm1 : o'.outerMode = 1 → o'.layerM < R_w At Dt w + 1) :
    StateBound M cSpace At Dt w { st with phase := ph, outer := o' } [] := by
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  rcases hph' with rfl | rfl <;>
    exact { hb with
      seed_lt := hsd, layerM_le := hlm, outerMode_le := hmd, outerGate_le := hog,
      curCount_le := hcc, nextCount_le := hnc, curSum_le := hcs, nextSum_le := hns,
      andLeftW_le := halw, stack_inv := rfl, mode1_layer := hm1,
      seenCount_cand := by simp only [reduceCtorEq, or_self, ↓reduceIte, add_zero]; exact hsc,
      seenSum_cand := by simp only [reduceCtorEq, or_self, ↓reduceIte, add_zero]; exact hss,
      orCheck_candLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff],
      scanReturn_gateLt := by simp only [reduceCtorEq, IsEmpty.forall_iff],
      inScan_gateLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff],
      orQ_guessLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff],
      dfsOrQ2_qBit1 := by simp only [reduceCtorEq, IsEmpty.forall_iff] }

private lemma StateBound.stepOuterGate {st : ScanState}
    (hb : StateBound M cSpace At Dt w st [])
    (hph : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2)
    (hOG : st.outer.outerGate < N_w M cSpace At Dt w)
    {nc ns : ℕ} (hnc : nc ≤ st.outer.outerGate + 1)
    (hns : ns ≤ (st.outer.outerGate + 1) * (3 * maxDfsW M cSpace At Dt w)) :
    StateBound M cSpace At Dt w
      { st with phase := .outerLoop
                outer := { st.outer with outerGate := st.outer.outerGate + 1,
                                         nextCount := nc, nextSum := ns } } [] :=
  hb.toOuter hph (Or.inl rfl) hb.seed_lt hb.layerM_le hb.outerMode_le hOG hb.curCount_le hnc
    hb.curSum_le hns hb.andLeftW_le hb.mode1_layer

private lemma StateBound.enterScan {st : ScanState}
    (hb : StateBound M cSpace At Dt w st [])
    (hOG : st.outer.outerGate < N_w M cSpace At Dt w)
    {alw tgt slot : ℕ} (halw : alw ≤ maxDfsW M cSpace At Dt w)
    (htgt : tgt ≤ N_w M cSpace At Dt w) (hslot : slot ≤ 3) :
    StateBound M cSpace At Dt w
      { st with phase := .scanGate
                outer := { st.outer with andLeftW := alw }
                scan := ⟨tgt, slot, 0, 0, 0, false, 0, false⟩ } [] where
  cfg_eq := hb.cfg_eq; seed_lt := hb.seed_lt; layerM_le := hb.layerM_le
  outerMode_le := hb.outerMode_le; outerGate_le := hb.outerGate_le
  curCount_le := hb.curCount_le; nextCount_le := hb.nextCount_le
  curSum_le := hb.curSum_le; nextSum_le := hb.nextSum_le; andLeftW_le := halw
  targetOr_le := htgt; scanSlot_le := hslot; candU_le := Nat.zero_le _
  seenCount_le := Nat.zero_le _; seenSum_le := Nat.zero_le _; gMinW_le := Nat.zero_le _
  dfsCur_le := hb.dfsCur_le; dfsW_le := hb.dfsW_le; pushVal_le := hb.pushVal_le
  popAcc_le := hb.popAcc_le; guessRem_le := hb.guessRem_le; guessVal_lt := hb.guessVal_lt
  stack_inv := rfl; mode1_layer := hb.mode1_layer
  seenCount_cand := Nat.zero_le _; seenSum_cand := Nat.zero_le _
  orCheck_candLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff]
  scanReturn_gateLt := by simp only [reduceCtorEq, IsEmpty.forall_iff]
  inScan_gateLt := fun _ => hOG
  orQ_guessLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff]
  dfsOrQ2_qBit1 := by simp only [reduceCtorEq, IsEmpty.forall_iff]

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
    candU_le := hU, gMinW_le := hgmw, stack_inv := rfl,
    seenCount_cand := by simp only [reduceCtorEq, or_self, ↓reduceIte, add_zero]; exact hsc,
    seenSum_cand := by simp only [reduceCtorEq, or_self, ↓reduceIte, add_zero]; exact hss,
    orCheck_candLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff],
    scanReturn_gateLt := by simp only [reduceCtorEq, IsEmpty.forall_iff],
    inScan_gateLt := fun _ => hOG,
    orQ_guessLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff],
    dfsOrQ2_qBit1 := by simp only [reduceCtorEq, IsEmpty.forall_iff] }

private lemma StateBound.stepDfs {st : ScanState} {stk stk' : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2)
    (hOG : st.outer.outerGate < N_w M cSpace At Dt w)
    (hU : st.scan.candU < N_w M cSpace At Dt w)
    {ph' : ScanPhase}
    (hph' : ph' ≠ .orCheck1 ∧ ph' ≠ .orCheck2 ∧ ph' ≠ .scanReturn ∧
      ph' ≠ .dfsOrQ1 ∧ ph' ≠ .dfsOrQ2)
    {d' : DfsState}
    (hcur : d'.dfsCur ≤ N_w M cSpace At Dt w)
    (hw : d'.dfsW ≤ maxDfsW M cSpace At Dt w)
    (hpv : d'.pushVal ≤ N_w M cSpace At Dt w)
    (hpa : d'.popAcc ≤ N_w M cSpace At Dt w)
    (hgr : d'.guessRem ≤ (cfg_w M cSpace At Dt w).gateBits)
    (hgv : d'.guessVal < 2 ^ ((cfg_w M cSpace At Dt w).gateBits - d'.guessRem))
    (hstk : dfsStackInv M cSpace At Dt w { st with phase := ph', dfs := d' } stk') :
    StateBound M cSpace At Dt w { st with phase := ph', dfs := d' } stk' := by
  obtain ⟨hn1, hn2, hnr, hnq1, hnq2⟩ := hph'
  obtain ⟨hsc, hss⟩ := hb.seen_notOC hph
  have hnotOC' : ¬(ph' = .orCheck1 ∨ ph' = .orCheck2) := fun h => h.elim hn1 hn2
  exact { hb with
    dfsCur_le := hcur, dfsW_le := hw, pushVal_le := hpv, popAcc_le := hpa
    guessRem_le := hgr, guessVal_lt := hgv, stack_inv := hstk
    seenCount_cand := by simp only [hnotOC', ↓reduceIte, add_zero]; exact hsc
    seenSum_cand := by simp only [hnotOC', ↓reduceIte, add_zero]; exact hss
    orCheck_candLt := fun _ => hU
    scanReturn_gateLt := fun h => (hnr h).elim
    inScan_gateLt := fun _ => hOG
    orQ_guessLt := fun h => h.elim (fun h => (hnq1 h).elim) (fun h => (hnq2 h).elim)
    dfsOrQ2_qBit1 := fun h => (hnq2 h).elim }

private lemma StateBound.stepOrQ {st : ScanState} {stk : List BitStackSym}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2)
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
      stack_inv := hstk
      seenCount_cand := by simp only [reduceCtorEq, or_self, ↓reduceIte, add_zero]; exact hsc
      seenSum_cand := by simp only [reduceCtorEq, or_self, ↓reduceIte, add_zero]; exact hss
      orCheck_candLt := fun _ => hU
      scanReturn_gateLt := by simp only [reduceCtorEq, IsEmpty.forall_iff]
      inScan_gateLt := fun _ => hOG
      orQ_guessLt := fun _ => hgv
      dfsOrQ2_qBit1 := hq1 }

end StateBoundFrames

private theorem stateBound_step_dfsCore {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk) (hph : st.phase = .dfsStep) :
    let st' := (mach M cSpace targetAccept).stepState w st stk b
    StateBound M cSpace At Dt w st'
      (applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk) := by
  intro st'
  let C := C_w M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  have hcfg := hb.cfg_eq
  have hR : st.cfg.rounds = R_w At Dt w := by rw [hcfg]; rfl
  have hS : st.cfg.surfCount = S_w M cSpace w := by rw [hcfg]; rfl
  have hStart : st.cfg.startSurf = startSurfID M.withEmptyStackHalt w.length (sN cSpace w) := by
    rw [hcfg]; rfl
  have hBits : st.cfg.gateBits = (cfg_w M cSpace At Dt w).gateBits := by rw [hcfg]
  have hnotOC : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2 := by rw [hph]; decide
  obtain ⟨cur, gs, hcurEq, hstkEq, hpot⟩ := hb.dfsStack_of_eq (Or.inl hph)
  have hOGlt := hb.inScan_gateLt (by simp only [hph, true_or, or_true])
  have hUlt := hb.orCheck_candLt (by simp only [hph, true_or, or_true])
  have hgk := gateKind_C_w M cSpace At Dt w cur
  change match C.kind cur with | _ => _ at hgk
  simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hS, hR,
    hStart, hBits, hcurEq]
  match hk : C.kind cur with
  | .leaf false => rw [hk] at hgk; exact hgk.elim
  | .leaf true =>
    rw [hk] at hgk
    simp only [hgk, ↓reduceIte]
    cases gs with
    | nil =>
      have hstkNil : stk = [] := hstkEq
      obtain ⟨hSC, hSS⟩ := hb.seen_notOC hnotOC
      simp only [hstkNil, List.head?_nil]
      refine { hb with
        seenCount_le := by dsimp only; omega,
        seenSum_le := by
          calc st.scan.seenSum + st.dfs.dfsW
              ≤ st.scan.candU * D + D := Nat.add_le_add hSS hb.dfsW_le
            _ = (st.scan.candU + 1) * D := by ring
            _ ≤ N_w M cSpace At Dt w * D := Nat.mul_le_mul_right D hUlt,
        stack_inv := rfl,
        seenCount_cand := by simp only [true_or, ↓reduceIte]; omega,
        seenSum_cand := by
          simp only [true_or, ↓reduceIte]
          calc st.scan.seenSum + st.dfs.dfsW
              ≤ st.scan.candU * D + D := Nat.add_le_add hSS hb.dfsW_le
            _ = (st.scan.candU + 1) * D := by ring,
        orCheck_candLt := fun _ => hUlt,
        scanReturn_gateLt := by simp only [reduceCtorEq, IsEmpty.forall_iff],
        inScan_gateLt := fun _ => hOGlt,
        orQ_guessLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff],
        dfsOrQ2_qBit1 := by simp only [reduceCtorEq, IsEmpty.forall_iff] }
    | cons r tail =>
      have hpotTail : C.dfsPotential r tail ≤ C.dfsPotential cur (r :: tail) := by
        unfold LayeredSemiUnboundedCircuit.dfsPotential
        simp only [List.map_cons, List.sum_cons]; omega
      have hpotR : st.dfs.dfsW + C.dfsPotential r tail * W ≤ D :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right W hpotTail) _).trans hpot
      have hstkCons : stk = pushEncodedNat r.val (encodeGateStack tail) := hstkEq
      cases hbits : bitsOfNat r.val with
      | nil =>
        have hr0 : r.val = 0 := by
          have := foldl_bitsOfNat r.val; rw [hbits] at this; exact this.symm
        have hstkNone : stk = none :: encodeGateStack tail := by
          simpa only [pushEncodedNat, hbits, List.map_nil, List.nil_append] using hstkCons
        simp only [hstkNone, List.head?_cons]
        exact hb.stepDfs hnotOC hOGlt hUlt (by decide) (Nat.zero_le _) hb.dfsW_le hb.pushVal_le
          hb.popAcc_le hb.guessRem_le hb.guessVal_lt ⟨r, tail, hr0.symm, rfl, hpotR⟩
      | cons bit bs =>
        have hstkBit : stk = some bit :: (bs.map some ++ (none :: encodeGateStack tail)) := by
          simpa only [pushEncodedNat, hbits, List.map_cons, List.cons_append] using hstkCons
        have hfold : bs.foldl (fun a x => 2 * a + x.toNat) bit.toNat = r.val := by
          have := foldl_bitsOfNat r.val; rw [hbits] at this; simpa [List.foldl_cons] using this
        have hbitLe : bit.toNat ≤ r.val := by
          have h1 := foldl_bitsOfNat_aux bs bit.toNat
          have h2 : bit.toNat ≤ bit.toNat * 2 ^ bs.length :=
            Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
          omega
        simp only [hstkBit, List.head?_cons]
        exact hb.stepDfs hnotOC hOGlt hUlt (by decide) cur.isLt.le hb.dfsW_le hb.pushVal_le
          (hbitLe.trans r.isLt.le) hb.guessRem_le hb.guessVal_lt ⟨r, tail, bs, rfl, hfold, hpotR⟩
  | .and (.unary c) =>
    rw [hk] at hgk; obtain ⟨htag1, hc1⟩ := hgk
    have hpotDec : C.dfsPotential c gs + 1 ≤ C.dfsPotential cur gs := by
      have h1 := C.layer_andUnary hk
      unfold LayeredSemiUnboundedCircuit.dfsPotential
      have hpow : 2 ^ (C.layer c + 1) < 2 ^ (C.layer cur + 1) :=
        Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      have := Nat.one_le_two_pow (n := C.layer c + 1); omega
    have hwLt := evalGateWeight_lt_maxGateW M cSpace At Dt w hcfg hb.seed_lt cur
    have hpotNew : (st.dfs.dfsW + evalGateWeight st.cfg st.outer.seed cur.val) +
        C.dfsPotential c gs * W ≤ D := by
      have := Nat.mul_le_mul_right W hpotDec; rw [Nat.add_mul, one_mul] at this
      dsimp only [C, W, D] at this ⊢; omega
    simp only [htag1, hc1, Nat.one_ne_zero, ↓reduceIte]
    exact hb.stepDfs hnotOC hOGlt hUlt (by decide) c.isLt.le (by dsimp only; omega)
      hb.pushVal_le hb.popAcc_le hb.guessRem_le hb.guessVal_lt ⟨c, gs, rfl, hstkEq, hpotNew⟩
  | .and (.binary l r) =>
    rw [hk] at hgk; obtain ⟨htag2, hc1, hc2⟩ := hgk
    have hpotDec : C.dfsPotential l (r :: gs) + 1 ≤ C.dfsPotential cur gs := by
      have hlr := C.layer_andBinary hk
      unfold LayeredSemiUnboundedCircuit.dfsPotential
      simp only [List.map_cons, List.sum_cons]
      have hl : 2 ^ (C.layer l + 1) = 2 ^ C.layer cur := by rw [hlr.1]
      have hr : 2 ^ (C.layer r + 1) = 2 ^ C.layer cur := by rw [hlr.2]
      have hcur2 : 2 ^ (C.layer cur + 1) = 2 ^ C.layer cur + 2 ^ C.layer cur := by
        rw [pow_succ, mul_two]
      have hpos : 1 ≤ 2 ^ C.layer cur := Nat.one_le_two_pow; omega
    have hwLt := evalGateWeight_lt_maxGateW M cSpace At Dt w hcfg hb.seed_lt cur
    have hpotNew : (st.dfs.dfsW + evalGateWeight st.cfg st.outer.seed cur.val) +
        C.dfsPotential l (r :: gs) * W ≤ D := by
      have := Nat.mul_le_mul_right W hpotDec; rw [Nat.add_mul, one_mul] at this
      dsimp only [C, W, D] at this ⊢; omega
    simp only [htag2, hc1, hc2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact hb.stepDfs hnotOC hOGlt hUlt (by decide) l.isLt.le (by dsimp only; omega) r.isLt.le
      hb.popAcc_le hb.guessRem_le hb.guessVal_lt
      ⟨l, r, gs, rfl, le_rfl, by simp only [pushEncodedNat, hstkEq]; rfl, hpotNew⟩
  | .or =>
    rw [hk] at hgk
    simp only [hgk, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    exact hb.stepDfs hnotOC hOGlt hUlt (by decide) cur.isLt.le hb.dfsW_le hb.pushVal_le
      hb.popAcc_le le_rfl (Nat.two_pow_pos _) ⟨cur, gs, rfl, hstkEq, hpot⟩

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
  have hnotOC : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2 := by
    rcases hph with h | h | h | h <;> rw [h] <;> decide
  have hOGlt := hb.inScan_gateLt (by
    rcases hph with h | h | h | h <;> simp only [h, true_or, or_true])
  have hUlt := hb.orCheck_candLt (by
    rcases hph with h | h | h | h <;> simp only [h, true_or, or_true])
  have hpush (hp : st.phase = .dfsPushDelim ∨ st.phase = .dfsPushBit) :
      StateBound M cSpace At Dt w st'
        (applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk) := by
    obtain ⟨cur, r, gs, hcurEq, hpvLe, hstkEq, hpot⟩ :
        ∃ (cur r : Fin (N_w M cSpace At Dt w)) (gs : List (Fin (N_w M cSpace At Dt w))),
          st.dfs.dfsCur = cur.val ∧ st.dfs.pushVal ≤ r.val ∧
          (bitsOfNat st.dfs.pushVal).map some ++ stk =
            pushEncodedNat r.val (encodeGateStack gs) ∧
          st.dfs.dfsW + C.dfsPotential cur (r :: gs) * W ≤ D := by
      have h := hb.stack_inv; unfold dfsStackInv at h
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
      exact hb.stepDfs hnotOC hOGlt hUlt (by decide) hb.dfsCur_le hb.dfsW_le hb.pushVal_le
        hb.popAcc_le hb.guessRem_le hb.guessVal_lt ⟨cur, r :: gs, hcurEq, hstkFin, hpot⟩
    · simp only [hp0, ↓reduceIte]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp0
      have hbitsEq : (bitsOfNat (st.dfs.pushVal / 2)).map some ++
          (some (decide (st.dfs.pushVal % 2 = 1)) :: stk) =
          pushEncodedNat r.val (encodeGateStack gs) := by
        rw [← hstkEq, hm, bitsOfNat_succ, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
      exact hb.stepDfs hnotOC hOGlt hUlt (by decide) hb.dfsCur_le hb.dfsW_le
        ((Nat.div_le_self _ 2).trans hb.pushVal_le) hb.popAcc_le hb.guessRem_le hb.guessVal_lt
        ⟨cur, r, gs, hcurEq, (Nat.div_le_self _ 2).trans hpvLe, hbitsEq, hpot⟩
  rcases hph with hph | hph | hph | hph
  · exact hpush (Or.inl hph)
  · exact hpush (Or.inr hph)
  · obtain ⟨r, gs, bs, hstkEq, hfold, hpot⟩ :
        ∃ (r : Fin (N_w M cSpace At Dt w)) (gs : List (Fin (N_w M cSpace At Dt w)))
          (bs : List Bool),
          stk = bs.map some ++ (none :: encodeGateStack gs) ∧
          bs.foldl (fun a b => 2 * a + b.toNat) st.dfs.popAcc = r.val ∧
          st.dfs.dfsW + C.dfsPotential r gs * W ≤ D := by
      have h := hb.stack_inv; unfold dfsStackInv at h; rw [hph] at h; exact h
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph]
    cases bs with
    | nil =>
      have hstkNone : stk = none :: encodeGateStack gs := by simpa using hstkEq
      have hpaEq : st.dfs.popAcc = r.val := by simpa using hfold
      simp only [hstkNone, List.head?_cons]
      exact hb.stepDfs hnotOC hOGlt hUlt (by decide) (hpaEq ▸ r.isLt.le) hb.dfsW_le hb.pushVal_le
        hb.popAcc_le hb.guessRem_le hb.guessVal_lt ⟨r, gs, hpaEq, rfl, hpot⟩
    | cons bit bs' =>
      have hstkBit : stk = some bit :: (bs'.map some ++ (none :: encodeGateStack gs)) := by
        simpa using hstkEq
      have hfold' : bs'.foldl (fun a x => 2 * a + x.toNat) (2 * st.dfs.popAcc + bit.toNat) =
        r.val := by simpa [List.foldl_cons] using hfold
      have hpaLe : 2 * st.dfs.popAcc + bit.toNat ≤ r.val := by
        have h1 := foldl_bitsOfNat_aux bs' (2 * st.dfs.popAcc + bit.toNat)
        have h2 : 2 * st.dfs.popAcc + bit.toNat ≤
            (2 * st.dfs.popAcc + bit.toNat) * 2 ^ bs'.length :=
          Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        omega
      simp only [hstkBit, List.head?_cons]
      exact hb.stepDfs hnotOC hOGlt hUlt (by decide) hb.dfsCur_le hb.dfsW_le hb.pushVal_le
        (hpaLe.trans r.isLt.le) hb.guessRem_le hb.guessVal_lt ⟨r, gs, bs', rfl, hfold', hpot⟩
  · obtain ⟨r, gs, hcurEq, hstkEq, hpot⟩ := hb.dfsStack_of_eq (Or.inr (Or.inl hph))
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph]
    exact hb.stepDfs hnotOC hOGlt hUlt (by decide) hb.dfsCur_le hb.dfsW_le hb.pushVal_le
      hb.popAcc_le hb.guessRem_le hb.guessVal_lt ⟨r, gs, hcurEq, hstkEq, hpot⟩

private theorem stateBound_step_dfsOr {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk)
    (hph : st.phase = .dfsGuessOr ∨ st.phase = .dfsOrQ1 ∨ st.phase = .dfsOrQ2) :
    let st' := (mach M cSpace targetAccept).stepState w st stk b
    StateBound M cSpace At Dt w st'
      (applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk) := by
  intro st'
  let C := C_w M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  have hcfg := hb.cfg_eq
  have hN : st.cfg.gateCount = N_w M cSpace At Dt w := by rw [hcfg]; rfl
  have hR : st.cfg.rounds = R_w At Dt w := by rw [hcfg]; rfl
  have hS : st.cfg.surfCount = S_w M cSpace w := by rw [hcfg]; rfl
  have hInLen : st.cfg.inputLen = w.length := by rw [hcfg]; rfl
  have hnotOC : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2 := by
    rcases hph with h | h | h <;> rw [h] <;> decide
  have hOGlt := hb.inScan_gateLt (by rcases hph with h | h | h <;> simp only [h, true_or, or_true])
  have hUlt := hb.orCheck_candLt (by rcases hph with h | h | h <;> simp only [h, true_or, or_true])
  obtain ⟨cur, gs, hcurEq, hstkEq, hpot⟩ := hb.dfsStack_of_eq (Or.inr (Or.inr hph))
  rcases hph with hph | hph | hph
  · simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hN]
    split_ifs with hrem hval
    · have hsub : (cfg_w M cSpace At Dt w).gateBits - (st.dfs.guessRem - 1) =
          ((cfg_w M cSpace At Dt w).gateBits - st.dfs.guessRem) + 1 := by
        have := hb.guessRem_le; omega
      have hgvLt : 2 * st.dfs.guessVal + b.toNat <
          2 ^ ((cfg_w M cSpace At Dt w).gateBits - (st.dfs.guessRem - 1)) := by
        rw [hsub, pow_succ, mul_two]
        have := hb.guessVal_lt; have : b.toNat ≤ 1 := by cases b <;> decide
        omega
      exact hb.stepDfs hnotOC hOGlt hUlt (by decide) hb.dfsCur_le hb.dfsW_le hb.pushVal_le
        hb.popAcc_le ((Nat.sub_le _ 1).trans hb.guessRem_le) hgvLt ⟨cur, gs, hcurEq, hstkEq, hpot⟩
    · exact hb.stepOrQ hnotOC hOGlt hUlt (Or.inl rfl) st.dfs.qBit1 hval
        (by simp only [reduceCtorEq, IsEmpty.forall_iff]) ⟨cur, gs, hcurEq, hstkEq, hpot⟩
    · exact hb.toHalt hnotOC (Or.inl rfl)
  · have hgvLt := hb.orQ_guessLt (Or.inl hph)
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, scanQuery,
      hph, hS, hR, hInLen, ↓reduceIte]
    exact hb.stepOrQ hnotOC hOGlt hUlt (Or.inr rfl) _ hgvLt
      (fun _ => by simp only [List.getD_eq_getElem?_getD]) ⟨cur, gs, hcurEq, hstkEq, hpot⟩
  · have hgvLt := hb.orQ_guessLt (Or.inr hph)
    have hq1 := hb.dfsOrQ2_qBit1 hph
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, scanQuery,
      hph, hS, hR, hInLen, reduceCtorEq, ↓reduceIte]
    split_ifs with hok
    · have hch : C.orChild cur ⟨st.dfs.guessVal, hgvLt⟩ := by
        refine (orChildBool_eq M.withEmptyStackHalt w (sN cSpace w) (R_w At Dt w) cur
          ⟨st.dfs.guessVal, hgvLt⟩).mp ?_
        simpa only [hcurEq, hq1, List.getD_eq_getElem?_getD] using hok
      have hkindOr : C.kind cur = .or := by
        rw [← (balancedGateEquivFin (S_w M cSpace w) (R_w At Dt w)).apply_symm_apply cur] at hch ⊢
        generalize (balancedGateEquivFin _ _).symm cur = bg at hch ⊢
        rw [← (balancedGateEquivFin (S_w M cSpace w) (R_w At Dt w)).apply_symm_apply
          ⟨st.dfs.guessVal, hgvLt⟩] at hch
        generalize (balancedGateEquivFin _ _).symm ⟨st.dfs.guessVal, hgvLt⟩ = bc at hch
        simp only [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex,
          balancedCircuit, Equiv.symm_apply_apply] at hch ⊢
        cases bg <;> simp [BalancedGate.orChild, BalancedGate.kind, GateKind.map] at hch ⊢
      have hpotDec : C.dfsPotential ⟨st.dfs.guessVal, hgvLt⟩ gs ≤ C.dfsPotential cur gs := by
        have h1 := C.layer_orChild hkindOr hch
        unfold LayeredSemiUnboundedCircuit.dfsPotential
        have hpow : 2 ^ (C.layer ⟨st.dfs.guessVal, hgvLt⟩ + 1) ≤ 2 ^ (C.layer cur + 1) :=
          Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        omega
      exact hb.stepDfs hnotOC hOGlt hUlt (by decide) hgvLt.le hb.dfsW_le hb.pushVal_le
        hb.popAcc_le hb.guessRem_le hb.guessVal_lt
        ⟨⟨st.dfs.guessVal, hgvLt⟩, gs, rfl, hstkEq,
          (Nat.add_le_add_left (Nat.mul_le_mul_right W hpotDec) _).trans hpot⟩
    · exact hb.toHalt hnotOC (Or.inl rfl)

private theorem stateBound_step {st : ScanState} {stk : List BitStackSym} {b : Bool}
    (hb : StateBound M cSpace At Dt w st stk)
    (hlive : (mach M cSpace targetAccept).halted st = false) :
    let st' := (mach M cSpace targetAccept).stepState w st stk b
    StateBound M cSpace At Dt w st'
      (applySafeStackOp ((mach M cSpace targetAccept).stackOp st') stk) := by
  intro st'
  let C := C_w M cSpace At Dt w
  let W := maxGateW M cSpace At Dt w
  let D := maxDfsW M cSpace At Dt w
  have hWpos : 0 < W := maxGateW_pos M cSpace At Dt w
  have hNpos : 3 ≤ N_w M cSpace At Dt w := (Nat.le_add_left 3 _).trans (le_balancedGateCount _ _)
  have hDgeW : W ≤ D := Nat.le_mul_of_pos_left W (Nat.two_pow_pos _)
  have hcfg := hb.cfg_eq
  have hN : st.cfg.gateCount = N_w M cSpace At Dt w := by rw [hcfg]; rfl
  have hR : st.cfg.rounds = R_w At Dt w := by rw [hcfg]; rfl
  have hS : st.cfg.surfCount = S_w M cSpace w := by rw [hcfg]; rfl
  have hStart : st.cfg.startSurf = startSurfID M.withEmptyStackHalt w.length (sN cSpace w) := by
    rw [hcfg]; rfl
  have hSeedLen : st.cfg.seedLen = ℓ_w M cSpace At Dt w := by rw [hcfg]; rfl
  cases hph : st.phase with
  | haltReject | haltDone => simp [mach, scanMachine, scanHalted, hph] at hlive
  | initSeed =>
    have hstk : stk = [] := by simpa [dfsStackInv, hph] using hb.stack_inv
    subst hstk
    have hnotOC : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2 := by simp [hph]
    have hwt1 : evalGateWeight st.cfg st.outer.seed 1 < W :=
      evalGateWeight_lt_maxGateW M cSpace At Dt w hcfg hb.seed_lt ⟨1, by omega⟩
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph]
    exact hb.toOuter hnotOC (Or.inl rfl) hb.seed_lt (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (by dsimp only; omega) (Nat.zero_le _)
      ((hwt1.le.trans hDgeW).trans (Nat.le_mul_of_pos_left D (by omega)))
      (Nat.zero_le _) (Nat.zero_le _) (by simp only [zero_ne_one, IsEmpty.forall_iff])
  | outerLoop =>
    have hstk : stk = [] := by simpa [dfsStackInv, hph] using hb.stack_inv
    subst hstk
    have hnotOC : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2 := by simp [hph]
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph,
      hN, hR, hS, hStart]
    split_ifs with hM0 hOG1 hL1 hMLt hOG2 hL2 hT1 hT2
    · exact hb.enterScan hOG1 hb.andLeftW_le hOG1.le (by decide)
    · exact hb.stepOuterGate hnotOC hOG1 (hb.nextCount_le.trans (Nat.le_succ _))
        (hb.nextSum_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    · exact hb.toOuter hnotOC (Or.inl rfl) hb.seed_lt hb.layerM_le le_rfl (Nat.zero_le _)
        hb.curCount_le (Nat.zero_le _) hb.curSum_le (Nat.zero_le _) (Nat.zero_le _) (fun _ => hMLt)
    · exact hb.toHalt hnotOC (Or.inl rfl)
    · exact hb.enterScan hOG2 hb.andLeftW_le
        (gateChild1_C_w_le M cSpace At Dt w ⟨st.outer.outerGate, hOG2⟩ (Or.inl hT1)) (by decide)
    · exact hb.enterScan hOG2 hb.andLeftW_le
        (gateChild1_C_w_le M cSpace At Dt w ⟨st.outer.outerGate, hOG2⟩ (Or.inr hT2)) (by decide)
    · exact hb.toHalt hnotOC (Or.inl rfl)
    · exact hb.stepOuterGate hnotOC hOG2 (hb.nextCount_le.trans (Nat.le_succ _))
        (hb.nextSum_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    · have hm1 : st.outer.outerMode = 1 := by have := hb.outerMode_le; omega
      exact hb.toOuter hnotOC (Or.inl rfl) hb.seed_lt (hb.mode1_layer hm1) (Nat.zero_le _)
        (Nat.zero_le _) (hb.nextCount_le.trans hb.outerGate_le) (Nat.zero_le _)
        (hb.nextSum_le.trans (by
          have := Nat.mul_le_mul_right (3 * D) hb.outerGate_le; dsimp only [D] at this; linarith))
        (Nat.zero_le _) (Nat.zero_le _) (by simp only [zero_ne_one, IsEmpty.forall_iff])
  | scanGate =>
    have hstk : stk = [] := by simpa [dfsStackInv, hph] using hb.stack_inv
    subst hstk
    have hnotOC : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2 := by simp [hph]
    have hOGlt := hb.inScan_gateLt (Or.inl hph)
    obtain ⟨hSC, hSS⟩ := hb.seen_notOC hnotOC
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph, hN, hS,
      hR]
    split_ifs with hU hL hMatch
    · exact hb.stepDfs hnotOC hOGlt hU (by decide) hb.dfsCur_le hb.dfsW_le hb.pushVal_le
        hb.popAcc_le hb.guessRem_le hb.guessVal_lt rfl
    · exact hb.nextScanCand hOGlt hU hb.gMinW_le (hSC.trans (Nat.le_succ _))
        (hSS.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    · refine { hb with
        stack_inv := rfl,
        seenCount_cand := by simp only [reduceCtorEq, or_self, ↓reduceIte, add_zero]; exact hSC,
        seenSum_cand := by simp only [reduceCtorEq, or_self, ↓reduceIte, add_zero]; exact hSS,
        orCheck_candLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff],
        scanReturn_gateLt := fun _ => hOGlt,
        inScan_gateLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff],
        orQ_guessLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff],
        dfsOrQ2_qBit1 := by simp only [reduceCtorEq, IsEmpty.forall_iff] }
    · exact hb.toHalt hnotOC (Or.inl rfl)
  | scanBranch =>
    have hstk : stk = [] := by simpa [dfsStackInv, hph] using hb.stack_inv
    subst hstk
    have hnotOC : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2 := by simp [hph]
    have hOGlt := hb.inScan_gateLt (Or.inr (Or.inl hph))
    have hUlt := hb.orCheck_candLt (Or.inl hph)
    obtain ⟨hSC, hSS⟩ := hb.seen_notOC hnotOC
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hb.nextScanCand hOGlt hUlt hb.gMinW_le (hSC.trans (Nat.le_succ _))
        (hSS.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    | true =>
      simp only [↓reduceIte]
      have hlayLe : C.layer ⟨st.scan.candU, hUlt⟩ ≤ 2 * R_w At Dt w + 4 :=
        balancedCircuitFin_layer_le ⟨st.scan.candU, hUlt⟩
      have hpotLe : C.dfsPotential ⟨st.scan.candU, hUlt⟩ [] ≤ 2 ^ (2 * R_w At Dt w + 5) := by
        unfold LayeredSemiUnboundedCircuit.dfsPotential
        have hpow : 2 ^ (C.layer ⟨st.scan.candU, hUlt⟩ + 1) ≤ 2 ^ (2 * R_w At Dt w + 5) :=
          Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp only [C] at hlayLe ⊢; omega)
        simp only [List.map_nil, List.sum_nil, add_zero]
        exact (Nat.sub_le _ 1).trans hpow
      exact hb.stepDfs hnotOC hOGlt hUlt (by decide) hUlt.le (Nat.zero_le _) hb.pushVal_le
        hb.popAcc_le hb.guessRem_le hb.guessVal_lt
        ⟨⟨st.scan.candU, hUlt⟩, [], rfl, rfl, by
          dsimp only [D, W, maxDfsW]; simp only [zero_add]
          exact Nat.mul_le_mul_right _ hpotLe⟩
  | dfsStep => exact stateBound_step_dfsCore M cSpace At Dt targetAccept w hb hph
  | dfsPushDelim => exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inl hph)
  | dfsPushBit =>
    exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inr (Or.inl hph))
  | dfsPopBit =>
    exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inr (Or.inr (Or.inl hph)))
  | dfsPopDone =>
    exact stateBound_step_dfsPushPop M cSpace At Dt targetAccept w hb (Or.inr (Or.inr (Or.inr hph)))
  | dfsGuessOr => exact stateBound_step_dfsOr M cSpace At Dt targetAccept w hb (Or.inl hph)
  | dfsOrQ1 => exact stateBound_step_dfsOr M cSpace At Dt targetAccept w hb (Or.inr (Or.inl hph))
  | dfsOrQ2 => exact stateBound_step_dfsOr M cSpace At Dt targetAccept w hb (Or.inr (Or.inr hph))
  | orCheck1 =>
    have hstk : stk = [] := by simpa [dfsStackInv, hph] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt (Or.inr (Or.inr (Or.inl hph)))
    have hUlt := hb.orCheck_candLt (Or.inr (Or.inl hph))
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph]
    refine { hb with
      stack_inv := rfl,
      seenCount_cand := by simpa [hph] using hb.seenCount_cand,
      seenSum_cand := by simpa [hph] using hb.seenSum_cand,
      orCheck_candLt := fun _ => hUlt,
      scanReturn_gateLt := by simp only [reduceCtorEq, IsEmpty.forall_iff],
      inScan_gateLt := fun _ => hOGlt,
      orQ_guessLt := by simp only [reduceCtorEq, or_self, IsEmpty.forall_iff],
      dfsOrQ2_qBit1 := by simp only [reduceCtorEq, IsEmpty.forall_iff] }
  | orCheck2 =>
    have hstk : stk = [] := by simpa [dfsStackInv, hph] using hb.stack_inv
    subst hstk
    have hOGlt := hb.inScan_gateLt (Or.inr (Or.inr (Or.inr (Or.inl hph))))
    have hUlt := hb.orCheck_candLt (Or.inr (Or.inr (Or.inl hph)))
    have hSC := hb.seenCount_cand; have hSS := hb.seenSum_cand
    simp only [hph, or_true, ↓reduceIte] at hSC hSS
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph]
    have hminLe :
      (if orChildBool M.withEmptyStackHalt st.cfg.surfCount st.cfg.rounds st.cfg.inputLen
        (cSpace * (Nat.log2 st.cfg.inputLen + 1)) st.scan.targetOr st.scan.candU st.dfs.qBit1
          ((w[scanQuery (k := k) (StackSym := StackSym) (State :=
            State) cSpace st]?).getD false) = true then
        (⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩ : ScanOrResult).update st.dfs.dfsW
      else ⟨st.scan.gFound, st.scan.gMinW, st.scan.gTie⟩).minW ≤ D := by
      split_ifs
      · unfold ScanOrResult.update
        split_ifs <;> first | exact hb.dfsW_le | exact hb.gMinW_le
      · exact hb.gMinW_le
    exact hb.nextScanCand hOGlt hUlt hminLe hSC hSS
  | scanReturn =>
    have hstk : stk = [] := by simpa [dfsStackInv, hph] using hb.stack_inv
    subst hstk
    have hnotOC : st.phase ≠ .orCheck1 ∧ st.phase ≠ .orCheck2 := by simp [hph]
    have hOGlt := hb.scanReturn_gateLt hph
    have hwtOG : evalGateWeight st.cfg st.outer.seed st.outer.outerGate < W :=
      evalGateWeight_lt_maxGateW M cSpace At Dt w hcfg hb.seed_lt ⟨st.outer.outerGate, hOGlt⟩
    have hSkipOG := hb.stepOuterGate hnotOC hOGlt (hb.nextCount_le.trans (Nat.le_succ _))
      (hb.nextSum_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have hAddOG (delta : ℕ) (hd : delta ≤ 3 * D) := hb.stepOuterGate hnotOC hOGlt
      (Nat.succ_le_succ hb.nextCount_le) (by
        calc st.outer.nextSum + delta ≤ st.outer.outerGate * (3 * D) + 3 * D :=
              Nat.add_le_add hb.nextSum_le hd
          _ = (st.outer.outerGate + 1) * (3 * D) := by ring)
    simp only [st', CountingStackMachine.stepState, mach, scanMachine, scanNextPhase, hph,
      hS, hR, hSeedLen]
    split_ifs with hS0 hTie hSeedOk hTop hS1 hF1 hS2 hF2 hS3 hF3
    · exact hb.toOuter hnotOC (Or.inr rfl) (Nat.size_le.mp hSeedOk) hb.layerM_le hb.outerMode_le
        hb.outerGate_le hb.curCount_le hb.nextCount_le hb.curSum_le hb.nextSum_le hb.andLeftW_le
        hb.mode1_layer
    · exact hb.toHalt hnotOC (Or.inl rfl)
    · exact hb.toHalt hnotOC (Or.inr rfl) (st.scan.gFound == targetAccept)
    · exact hSkipOG
    · exact hAddOG _ (by have := hb.gMinW_le; omega)
    · exact hSkipOG
    · exact hb.enterScan hOGlt hb.gMinW_le (gateChild2_le_gateCount ⟨st.outer.outerGate, hOGlt⟩)
        le_rfl
    · exact hSkipOG
    · exact hAddOG _ (by have := hb.andLeftW_le; have := hb.gMinW_le; omega)
    · exact hSkipOG
    · exact hb.toHalt hnotOC (Or.inl rfl)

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

private theorem polynomiallyBounded_circuit_params (cSpace At Dt : ℕ) :
    let mState' := Fintype.card (Option State)
    let mStack := Fintype.card StackSym
    let S (n : ℕ) := surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1))
    let R (n : ℕ) := roundsForSize (4 * (At * (n + 1) ^ Dt) + 3)
    let N (n : ℕ) := balancedGateCount (S n) (R n)
    PolynomiallyBounded R ∧
    PolynomiallyBounded N ∧
    PolynomiallyBounded (fun n => 2 ^ (2 * R n + 5)) ∧
    PolynomiallyBounded (fun n => generatedGateWeightBound (N n) (R n + 2)) ∧
    PolynomiallyBounded (fun n => 2 ^ codeLength (N n) 0) := by
  intro mState' mStack S R N
  obtain ⟨KR, hKR⟩ := rounds_le_mul_log At Dt
  have hpolyS : PolynomiallyBounded S := polynomiallyBounded_surfBound k mState' mStack cSpace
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
      have hge : n + 2 ≤ S n := input_add_two_le_surfBound k mState' mStack n _
      have hgeN : S n + 3 ≤ N n := le_balancedGateCount (S n) (R n)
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
  have hpolyBits : PolynomiallyBounded fun n =>
      Nat.size (balancedGateCount
        (surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n
          (cSpace * (Nat.log2 n + 1)))
        (roundsForSize (4 * (At * (n + 1) ^ Dt) + 3))) :=
    hpolyN.mono_of_le fun n => Nat.size_le.mpr Nat.lt_two_pow_self
  let mState' := Fintype.card (Option State)
  let mStack := Fintype.card StackSym
  let S (n : ℕ) := surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1))
  let R (n : ℕ) := roundsForSize (4 * (At * (n + 1) ^ Dt) + 3)
  let N (n : ℕ) := balancedGateCount (S n) (R n)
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
    scanOneCandTime, cfg_w, scanStartConfig, tDom, N, R, S, mState', mStack]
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
  let mState' := Fintype.card (Option State)
  let mStack := Fintype.card StackSym
  let S (n : ℕ) := surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1))
  let R (n : ℕ) := roundsForSize (4 * (At * (n + 1) ^ Dt) + 3)
  let N (n : ℕ) := balancedGateCount (S n) (R n)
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
  have hV : ∀ x, x ≤ polyMax n → (encNat x).length ≤ KV * L := fun x hx => by
    have h1 : (encNat x).length ≤ Nat.size (polyMax n) := by
      rw [length_encNat_eq_size]; exact Nat.size_le_size hx
    have h2 := hKV n
    rw [← Nat.log2_eq_log_two] at h2
    exact h1.trans h2
  have hphLen : (encScanPhase st.phase).length ≤ 5 := by
    change (encNat (phaseCode st.phase)).length ≤ 5
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size (by cases st.phase <;> decide : phaseCode st.phase ≤ 16)).trans
      (by decide)
  have hNpos : 0 < N n := by dsimp only [N]; have := le_balancedGateCount (S n) (R n); omega
  have h2BitsLe : 2 ^ (cfg_w M cSpace At Dt (enc a)).gateBits ≤ 2 * (N n + 1) := by
    change 2 ^ Nat.size (N n) ≤ 2 * (N n + 1)
    have h1 : Nat.size (N n) ≤ Nat.log 2 (N n) + 1 :=
      Nat.size_le.mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two (N n))
    calc 2 ^ Nat.size (N n) ≤ 2 ^ (Nat.log 2 (N n) + 1) := Nat.pow_le_pow_right Nat.zero_lt_two h1
      _ = 2 * 2 ^ Nat.log 2 (N n) := pow_succ' 2 _
      _ ≤ 2 * (N n + 1) := Nat.mul_le_mul_left 2 (Nat.pow_log_le_add_one 2 (N n))
  have hNeq : N_w M cSpace At Dt (enc a) = N n := rfl
  have hReq : R_w At Dt (enc a) = R n := rfl
  have hLeq : ℓ_w M cSpace At Dt (enc a) = codeLength (N n) 0 := rfl
  have hDeq : maxDfsW M cSpace At Dt (enc a) =
      2 ^ (2 * R n + 5) * generatedGateWeightBound (N n) (R n + 2) := rfl
  have hD_le : maxDfsW M cSpace At Dt (enc a) ≤ 3 * N n * maxDfsW M cSpace At Dt (enc a) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hqPos : 1 ≤ 2 ^ codeLength (N n) 0 := Nat.one_le_two_pow
  have hP (x : ℕ) (hx : x ≤ 3 * N n * maxDfsW M cSpace At Dt (enc a) +
      2 ^ codeLength (N n) 0 + 2 * (N n + 1) + R n + 10) : (encNat x).length ≤ KV * L :=
    hV x (by dsimp only [polyMax]; rw [← hDeq]; exact hx)
  have hPN (x : ℕ) (hx : x ≤ N_w M cSpace At Dt (enc a)) : (encNat x).length ≤ KV * L :=
    hP x (by rw [hNeq] at hx; omega)
  have hPD (x : ℕ) (hx : x ≤ maxDfsW M cSpace At Dt (enc a)) : (encNat x).length ≤ KV * L :=
    hP x (by have := hx.trans hD_le; omega)
  have h1 := hP st.outer.seed (by have := hb.seed_lt; rw [hLeq] at this; omega)
  have h2 := hP st.outer.layerM (by have := hb.layerM_le; rw [hReq] at this; omega)
  have h3 := hPN _ hb.curCount_le
  have h4 := hP st.outer.curSum (by have := hb.curSum_le; rw [hNeq] at this; omega)
  have h5 := hP st.outer.outerMode (by have := hb.outerMode_le; omega)
  have h6 := hPN _ hb.outerGate_le
  have h7 := hPN _ (hb.nextCount_le.trans hb.outerGate_le)
  have h8 := hP st.outer.nextSum (by
    have hns := hb.nextSum_le.trans (Nat.mul_le_mul_right _ hb.outerGate_le); rw [hNeq] at hns
    have : N n * (3 * maxDfsW M cSpace At Dt (enc a)) =
        3 * N n * maxDfsW M cSpace At Dt (enc a) := by ring
    omega)
  have h9 := hPD _ hb.andLeftW_le; have h10 := hPN _ hb.targetOr_le
  have h11 := hP st.scan.scanSlot (by have := hb.scanSlot_le; omega)
  have h12 := hPN _ hb.candU_le
  have h13 := hPN _ hb.seenCount_le
  have h14 := hP st.scan.seenSum (by
    have hss := hb.seenSum_le; rw [hNeq] at hss
    have : N n * maxDfsW M cSpace At Dt (enc a) ≤ 3 * N n * maxDfsW M cSpace At Dt (enc a) :=
      Nat.mul_le_mul_right _ (by omega)
    omega)
  have h15 := hPD _ hb.gMinW_le; have h16 := hPN _ hb.dfsCur_le
  have h17 := hPD _ hb.dfsW_le; have h18 := hPN _ hb.pushVal_le; have h19 := hPN _ hb.popAcc_le
  have h20 := hP st.dfs.guessRem (by
    have := hb.guessRem_le.trans (Nat.lt_two_pow_self.le.trans h2BitsLe); omega)
  have h21 := hP st.dfs.guessVal (by
    have := hb.guessVal_lt.le.trans ((Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.sub_le _ _)).trans h2BitsLe); omega)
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

