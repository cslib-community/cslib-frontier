/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.AuxPDACompiler
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuit
public import CslibFrontier.Computability.Machines.AuxPDA.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Radix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Tape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Compact radix encoding and logspace predicates for bounded `AuxPDA` surfaces

Packs bounded-space surface configurations (`Turing.AuxPDA.BoundedSurfaceCfg`) into
`Fin (surfBound …)` via `Cslib.Radix.pack` over a polynomial radix `surfRadix`, providing
logspace-computable predicates (`staySurfBool`, `pushPopSurfBool`, `acceptSurfBool`, `startSurfID`,
`surfQueryIdx`), polynomial bounds (`polynomiallyBounded_surfBound`, `rounds_le_mul_log`), and
exact equivalence with the balanced semi-unbounded circuit (`auxPDA_balancedCircuit_iff`,
`auxPDA_balancedCircuitFin_iff`).

Shared between `CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL` (Venkateswaran–Ruzzo
`L`-uniform `NC²`) and `CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan`
(Reinhardt–Allender `LogCFL = UAuxPDA = coUAuxPDA`).
-/

public section

namespace Turing.AuxPDA.SurfaceRadix

open Cslib Cslib.Circuits.Boolean Cslib.Complexity
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapeTM.ComputableInSpace
  _root_.Turing.MultiTapeNTM.ConfigurationGraph

/-! ### Compact radix encoding of bounded `AuxPDA` surface configurations -/

section AuxPDASurfaceRadix

/-- Little-endian base-3 encoding of `m` ternary digits. -/
private def encodeBase3 : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, d => d 0 + 3 * encodeBase3 m (fun i => d i.succ)

private theorem encodeBase3_lt (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, d j < 3) :
    encodeBase3 m d < 3 ^ m := by
  induction m with
  | zero => simp [encodeBase3]
  | succ m ih =>
    have h0 := hd 0
    have hrest := ih (fun i => d i.succ) (fun i => hd i.succ)
    simp only [encodeBase3, pow_succ']
    omega

private theorem encodeBase3_digit (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, d j < 3) (j : Fin m) :
    (encodeBase3 m d / 3 ^ j.val) % 3 = d j := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, encodeBase3, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hd 0)]
    · have h0 := hd 0
      simp only [Fin.val_succ, pow_succ', encodeBase3, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih (fun k => d k.succ) (fun k => hd k.succ) i

private theorem encodeBase3_injective (m : ℕ) {d₁ d₂ : Fin m → ℕ}
    (h₁ : ∀ j, d₁ j < 3) (h₂ : ∀ j, d₂ j < 3)
    (heq : encodeBase3 m d₁ = encodeBase3 m d₂) : d₁ = d₂ := by
  funext j
  rw [← encodeBase3_digit m d₁ h₁ j, heq, encodeBase3_digit m d₂ h₂ j]

private theorem encodeBase3_surjective (m : ℕ) {T : ℕ} (hT : T < 3 ^ m) :
    encodeBase3 m (fun j => (T / 3 ^ j.val) % 3) = T := by
  induction m generalizing T with
  | zero => simp [encodeBase3]; omega
  | succ m ih =>
    simp only [encodeBase3, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ',
      ← Nat.div_div_eq_div_mul]
    rw [ih (T := T / 3) (by rw [pow_succ'] at hT; omega)]
    exact Nat.mod_add_div T 3

/-- Replace ternary digit `p` of `T` with `v < 3` without subtraction. -/
private def setTernaryDigit (T p v : ℕ) : ℕ :=
  let P := 3 ^ p
  (T / (3 * P)) * (3 * P) + v * P + T % P

private theorem setTernaryDigit_lt {m T p v : ℕ} (hT : T < 3 ^ m) (hp : p < m) (hv : v < 3) :
    setTernaryDigit T p v < 3 ^ m := by
  dsimp only [setTernaryDigit]
  have hPpos : 0 < 3 ^ p := Nat.pow_pos (by decide)
  have h3Ppos : 0 < 3 * 3 ^ p := by omega
  have hsplit : 3 ^ m = 3 ^ (m - p - 1) * (3 * 3 ^ p) := by
    rw [← pow_succ', ← pow_add, show m - p - 1 + (p + 1) = m by omega]
  have hdiv : T / (3 * 3 ^ p) < 3 ^ (m - p - 1) :=
    (Nat.div_lt_iff_lt_mul h3Ppos).mpr (hsplit ▸ hT)
  have hmod : T % 3 ^ p < 3 ^ p := Nat.mod_lt T hPpos
  have hmul : (T / (3 * 3 ^ p) + 1) * (3 * 3 ^ p) ≤ 3 ^ m := by
    rw [hsplit]
    exact Nat.mul_le_mul_right _ hdiv
  rw [Nat.add_mul, Nat.one_mul] at hmul
  nlinarith

private theorem setTernaryDigit_digit {T p v j : ℕ} (hv : v < 3) :
    (setTernaryDigit T p v / 3 ^ j) % 3 = if j = p then v else (T / 3 ^ j) % 3 := by
  dsimp only [setTernaryDigit]
  have hPpos : 0 < 3 ^ p := Nat.pow_pos (by decide)
  have hJpos : 0 < 3 ^ j := Nat.pow_pos (by decide)
  have hmod : T % 3 ^ p < 3 ^ p := Nat.mod_lt T hPpos
  rcases lt_trichotomy j p with hlt | rfl | hgt
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]
    have hpow : 3 ^ p = 3 ^ (p - j - 1) * (3 * 3 ^ j) := by
      rw [← pow_succ', ← pow_add, show p - j - 1 + (j + 1) = p by omega]
    have hdiv1 : ((T / (3 * 3 ^ p)) * (3 * 3 ^ p) + v * 3 ^ p + T % 3 ^ p) / 3 ^ j =
        ((T / (3 * 3 ^ p)) * 3 + v) * (3 ^ (p - j - 1) * 3) + (T % 3 ^ p) / 3 ^ j := by
      have heq : (T / (3 * 3 ^ p)) * (3 * 3 ^ p) + v * 3 ^ p =
          (((T / (3 * 3 ^ p)) * 3 + v) * (3 ^ (p - j - 1) * 3)) * 3 ^ j := by
        rw [hpow]; ring
      rw [heq, Nat.add_comm, Nat.add_mul_div_right _ _ hJpos, Nat.add_comm]
    have hdiv2 : T / 3 ^ j = (T / 3 ^ p) * (3 ^ (p - j - 1) * 3) + (T % 3 ^ p) / 3 ^ j := by
      conv_lhs => rw [← Nat.div_add_mod T (3 ^ p)]
      have heq : 3 ^ p * (T / 3 ^ p) = ((T / 3 ^ p) * (3 ^ (p - j - 1) * 3)) * 3 ^ j := by
        rw [hpow]; ring
      rw [heq, Nat.add_comm, Nat.add_mul_div_right _ _ hJpos, Nat.add_comm]
    rw [hdiv1, hdiv2]
    have hm1 : (((T / (3 * 3 ^ p)) * 3 + v) * (3 ^ (p - j - 1) * 3) + (T % 3 ^ p) / 3 ^ j) % 3 =
        ((T % 3 ^ p) / 3 ^ j) % 3 := by
      rw [show ((T / (3 * 3 ^ p)) * 3 + v) * (3 ^ (p - j - 1) * 3) =
        3 * (((T / (3 * 3 ^ p)) * 3 + v) * 3 ^ (p - j - 1)) by ring, Nat.mul_add_mod]
    have hm2 : ((T / 3 ^ p) * (3 ^ (p - j - 1) * 3) + (T % 3 ^ p) / 3 ^ j) % 3 =
        ((T % 3 ^ p) / 3 ^ j) % 3 := by
      rw [show (T / 3 ^ p) * (3 ^ (p - j - 1) * 3) = 3 * ((T / 3 ^ p) * 3 ^ (p - j - 1)) by ring,
        Nat.mul_add_mod]
    rw [hm1, hm2]
  · rw [ite_eq_left rfl]
    have heq : (T / (3 * 3 ^ j)) * (3 * 3 ^ j) + v * 3 ^ j + T % 3 ^ j =
        T % 3 ^ j + ((T / (3 * 3 ^ j)) * 3 + v) * 3 ^ j := by ring
    rw [heq, Nat.add_mul_div_right _ _ hJpos, Nat.div_eq_of_lt hmod, Nat.zero_add,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
  · rw [ite_eq_right (Nat.ne_of_gt hgt)]
    have hpow : 3 ^ j = (3 * 3 ^ p) * 3 ^ (j - p - 1) := by
      rw [← pow_succ', ← pow_add, show p + 1 + (j - p - 1) = j by omega]
    have h3Ppos : 0 < 3 * 3 ^ p := by omega
    have hrem_lt : v * 3 ^ p + T % 3 ^ p < 3 * 3 ^ p := by nlinarith
    have hdiv3P : ((T / (3 * 3 ^ p)) * (3 * 3 ^ p) + v * 3 ^ p + T % 3 ^ p) / (3 * 3 ^ p) =
        T / (3 * 3 ^ p) := by
      rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ h3Ppos, Nat.div_eq_of_lt hrem_lt,
        Nat.zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul _ (3 * 3 ^ p), ← Nat.div_div_eq_div_mul T (3 * 3 ^ p),
      hdiv3P]

private theorem setTernaryDigit_encodeBase3 {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, d j < 3)
    (p : Fin m) {v : ℕ} (hv : v < 3) :
    setTernaryDigit (encodeBase3 m d) p.val v = encodeBase3 m (Function.update d p v) := by
  have hlt1 := setTernaryDigit_lt (encodeBase3_lt m d hd) p.isLt hv
  have hlt2 := encodeBase3_lt m (Function.update d p v) fun j => by
    by_cases h : j = p
    · subst h; simpa using hv
    · simpa [Function.update_of_ne h] using hd j
  rw [← encodeBase3_surjective m hlt1, ← encodeBase3_surjective m hlt2]
  congr 1 with j : 1
  rw [setTernaryDigit_digit hv, encodeBase3_digit m d hd j,
    encodeBase3_digit m (Function.update d p v) (fun i => by
      by_cases h : i = p
      · subst h; simpa using hv
      · simpa [Function.update_of_ne h] using hd i) j]
  by_cases h : j = p
  · subst h; simp
  · have hval : j.val ≠ p.val := fun hv' => h (Fin.ext hv')
    simp [hval, Function.update_of_ne h]

/-- Fixed registers of a bounded-space `AuxPDA` surface configuration with `k` work tapes. -/
private inductive SurfReg (k : ℕ)
  | inputPos | state | topSym | output
  | workPos (i : Fin k) | workTape (i : Fin k)
  deriving DecidableEq, Fintype

/-- Common radix base exceeding every bounded-space `AuxPDA` surface-register code. -/
def surfRadix (mState' mStack n s : ℕ) : ℕ :=
  (n + 2) + (mState' + 1) + (mStack + 1) + 3 + 3 ^ (2 * s + 1)

/-- Strict upper bound `surfRadix ^ |SurfReg k|` on radix-packed `AuxPDA` surface IDs. -/
def surfBound (k mState' mStack n s : ℕ) : ℕ :=
  (surfRadix mState' mStack n s) ^ Fintype.card (SurfReg k)

private theorem surfRadix_pos (mState' mStack n s : ℕ) :
    0 < surfRadix mState' mStack n s := by
  unfold surfRadix
  have : 0 < 3 ^ (2 * s + 1) := Nat.pow_pos (by decide)
  omega

theorem surfBound_pos (k mState' mStack n s : ℕ) :
    1 ≤ surfBound k mState' mStack n s :=
  Nat.pow_pos (surfRadix_pos mState' mStack n s)

private def outputSummaryCode : OutputSummary → ℕ
  | .empty => 0
  | .accept => 1
  | .other => 2

private def outputSummaryOfCode : ℕ → OutputSummary
  | 0 => .empty
  | 1 => .accept
  | _ => .other

private theorem outputSummaryCode_lt (o : OutputSummary) : outputSummaryCode o < 3 := by
  cases o <;> decide

private theorem outputSummaryOfCode_code (o : OutputSummary) :
    outputSummaryOfCode (outputSummaryCode o) = o := by
  cases o <;> rfl

private theorem outputSummaryCode_ofCode {m : ℕ} (hm : m < 3) :
    outputSummaryCode (outputSummaryOfCode m) = m := by
  match m with | 0 | 1 | 2 => rfl

private theorem outputSummaryCode_append (o : OutputSummary) (b : Option Bool) :
    outputSummaryCode (o.append b) = outputStep (outputSummaryCode o) b := by
  cases o <;> cases b with
  | none => rfl
  | some b => cases b <;> rfl

private def symbolOfCode : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

private theorem symbolCode_ofCode {m : ℕ} (hm : m < 3) : symbolCode (symbolOfCode m) = m := by
  match m with | 0 | 1 | 2 => rfl

private def windowOfFin {s : ℕ} (j : Fin (2 * s + 1)) : Turing.window s :=
  ⟨(j.val : ℤ) - s, Finset.mem_Icc.mpr (by have := j.isLt; omega)⟩

private def finOfWindow {s : ℕ} (z : Turing.window s) : Fin (2 * s + 1) :=
  ⟨(z.val + s).toNat, by have hz := Finset.mem_Icc.mp z.property; omega⟩

private theorem windowOfFin_finOfWindow {s : ℕ} (z : Turing.window s) :
    windowOfFin (finOfWindow z) = z := by
  ext; dsimp only [windowOfFin, finOfWindow]; have hz := Finset.mem_Icc.mp z.property; omega

private theorem finOfWindow_windowOfFin {s : ℕ} (j : Fin (2 * s + 1)) :
    finOfWindow (windowOfFin j) = j := by
  ext; dsimp only [windowOfFin, finOfWindow]; omega

private def workMoveFits (s p : ℕ) : SignType → Bool
  | .neg => decide (0 < p)
  | .zero => true
  | .pos => decide (p < 2 * s)

private def workMovePos (p : ℕ) : SignType → ℕ
  | .neg => p - 1
  | .zero => p
  | .pos => p + 1

private theorem workMoveFits_iff {s : ℕ} (z : Turing.window s) (d : SignType) :
    workMoveFits s (finOfWindow z).val d = true ↔ z.val + (d : ℤ) ∈ Turing.window s := by
  have hz := Finset.mem_Icc.mp z.property
  dsimp only [Turing.window]
  rw [Finset.mem_Icc]
  cases d with
  | neg =>
    change decide (0 < (z.val + s).toNat) = true ↔
      -(s : ℤ) ≤ z.val + (-1 : ℤ) ∧ z.val + (-1 : ℤ) ≤ s
    rw [decide_eq_true_eq]
    omega
  | zero =>
    simp only [workMoveFits, SignType.cast, add_zero, true_iff]
    exact hz
  | pos =>
    change decide ((z.val + s).toNat < 2 * s) = true ↔
      -(s : ℤ) ≤ z.val + (1 : ℤ) ∧ z.val + (1 : ℤ) ≤ s
    rw [decide_eq_true_eq]
    omega

private theorem finOfWindow_move {s : ℕ} (z : Turing.window s) (d : SignType)
    (h : z.val + (d : ℤ) ∈ Turing.window s) :
    (finOfWindow ⟨z.val + (d : ℤ), h⟩).val = workMovePos (finOfWindow z).val d := by
  have hz := Finset.mem_Icc.mp z.property
  have h' := Finset.mem_Icc.mp h
  cases d <;> simp only [finOfWindow, workMovePos, SignType.cast] at * <;> omega

private theorem inputMove_eq_moveInputPos {n : ℕ} (p : Fin (n + 2)) (d : SignType) :
    inputMove n p.val d = (moveInputPos p d).val := by
  have h := val_moveInputPos_eq p d
  have hb := p.isLt
  cases d <;> simp only [inputMove, SignType.cast] at * <;> omega

section WithMachine

variable {k : ℕ} {StackSym State' : Type} [Fintype StackSym] [Fintype State']

private noncomputable def optStateCode (q : Option State') : ℕ :=
  (Fintype.equivFin (Option State') q).val

private noncomputable def optStackCode (t : Option StackSym) : ℕ :=
  (Fintype.equivFin (Option StackSym) t).val

private theorem optStateCode_injective : Function.Injective (optStateCode (State' := State')) :=
  fun _ _ h => (Fintype.equivFin (Option State')).injective (Fin.ext h)

private theorem optStackCode_injective : Function.Injective (optStackCode (StackSym := StackSym)) :=
  fun _ _ h => (Fintype.equivFin (Option StackSym)).injective (Fin.ext h)

private noncomputable def surfRegs {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) : SurfReg k → ℕ
  | .inputPos => b.inputPos.val
  | .state => optStateCode b.state
  | .topSym => optStackCode b.topSym
  | .output => outputSummaryCode b.outputSummary
  | .workPos i => (finOfWindow (b.workTapePos i)).val
  | .workTape i => encodeBase3 (2 * s + 1) (fun j => symbolCode (b.workTapes i (windowOfFin j)))

private theorem surfRegs_lt_radix {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) (r : SurfReg k) :
    surfRegs b r < surfRadix (Fintype.card State') (Fintype.card StackSym) input.length s := by
  have h3p : 0 < 3 ^ (2 * s + 1) := Nat.pow_pos (by decide)
  unfold surfRadix
  cases r with
  | inputPos =>
    have := b.inputPos.isLt
    change b.inputPos.val < _; omega
  | state =>
    have h1 := (Fintype.equivFin (Option State') b.state).isLt
    have h2 : Fintype.card (Option State') = Fintype.card State' + 1 := Fintype.card_option
    change (Fintype.equivFin (Option State') b.state).val < _; omega
  | topSym =>
    have h1 := (Fintype.equivFin (Option StackSym) b.topSym).isLt
    have h2 : Fintype.card (Option StackSym) = Fintype.card StackSym + 1 := Fintype.card_option
    change (Fintype.equivFin (Option StackSym) b.topSym).val < _; omega
  | output =>
    have := outputSummaryCode_lt b.outputSummary
    change outputSummaryCode b.outputSummary < _; omega
  | workPos i =>
    have h1 := (finOfWindow (b.workTapePos i)).isLt
    have h2 : 2 * s + 1 < 3 ^ (2 * s + 1) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
    change (finOfWindow (b.workTapePos i)).val < _; omega
  | workTape i =>
    have h := encodeBase3_lt (2 * s + 1)
      (fun j => symbolCode (b.workTapes i (windowOfFin j))) (fun _ => symbolCode_lt _)
    change encodeBase3 (2 * s + 1) (fun j => symbolCode (b.workTapes i (windowOfFin j))) < _
    omega

private noncomputable def surfID {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) : ℕ :=
  Cslib.Radix.pack (surfRadix (Fintype.card State') (Fintype.card StackSym) input.length s)
    (surfRegs b)

private theorem surfID_lt {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) :
    surfID b < surfBound k (Fintype.card State') (Fintype.card StackSym) input.length s :=
  Cslib.Radix.pack_lt (surfRadix_pos _ _ _ _) (surfRegs_lt_radix b)

private noncomputable def readSurfReg (B u : ℕ) (r : SurfReg k) : ℕ :=
  Cslib.Radix.component B u r

private theorem readSurfReg_surfID {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) (r : SurfReg k) :
    readSurfReg (surfRadix (Fintype.card State') (Fintype.card StackSym) input.length s)
      (surfID b) r = surfRegs b r :=
  Cslib.Radix.component_pack (surfRadix_pos _ _ _ _) (surfRegs_lt_radix b) r

private theorem surfID_injective {input : List Bool} {s : ℕ} :
    Function.Injective (surfID (k := k) (StackSym := StackSym) (State' := State')
      (input := input) (s := s)) := by
  intro a b hab
  have hreg (r : SurfReg k) : surfRegs a r = surfRegs b r := by
    rw [← readSurfReg_surfID a r, hab, readSurfReg_surfID b r]
  refine BoundedSurfaceCfg.ext (Fin.ext (hreg .inputPos)) (optStateCode_injective (hreg .state))
    (funext fun i => funext fun z => ?_) (funext fun i => ?_)
    (optStackCode_injective (hreg .topSym)) ?_
  · have ht := encodeBase3_injective (2 * s + 1) (fun _ => symbolCode_lt _)
      (fun _ => symbolCode_lt _) (by simpa only [surfRegs] using hreg (.workTape i))
    have hz := congrFun ht (finOfWindow z)
    rw [windowOfFin_finOfWindow] at hz
    exact symbolCode_injective hz
  · rw [← windowOfFin_finOfWindow (a.workTapePos i), ← windowOfFin_finOfWindow (b.workTapePos i)]
    congr 1; exact Fin.ext (hreg (.workPos i))
  · rw [← outputSummaryOfCode_code a.outputSummary, ← outputSummaryOfCode_code b.outputSummary]
    exact congrArg outputSummaryOfCode (hreg .output)

private noncomputable def validSurface (n s u : ℕ) : Bool :=
  let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
  let W := 2 * s + 1
  let P3 := 3 ^ W
  let r := readSurfReg (k := k) B u
  decide (u < surfBound k (Fintype.card State') (Fintype.card StackSym) n s) &&
    decide (r .inputPos < n + 2) &&
    decide (r .state < Fintype.card (Option State')) &&
    decide (r .topSym < Fintype.card (Option StackSym)) &&
    decide (r .output < 3) &&
    (List.ofFn fun i : Fin k => decide (r (.workPos i) < W) && decide (r (.workTape i) < P3)).all id

private theorem validSurface_surfID {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) :
    validSurface (k := k) (StackSym := StackSym) (State' := State') input.length s (surfID b) =
      true := by
  simp only [validSurface, readSurfReg_surfID, surfRegs, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_ofFn, id_eq, forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨⟨⟨⟨⟨surfID_lt b, b.inputPos.isLt⟩, (Fintype.equivFin _ _).isLt⟩,
    (Fintype.equivFin _ _).isLt⟩, outputSummaryCode_lt _⟩,
    fun i => ⟨(finOfWindow _).isLt, encodeBase3_lt _ _ fun _ => symbolCode_lt _⟩⟩

private theorem pack_component_eq {ι : Type} [Fintype ι] {B u : ℕ}
    (hu : u < B ^ Fintype.card ι) :
    Cslib.Radix.pack B (Cslib.Radix.component (ι := ι) B u) = u := by
  obtain ⟨x, hx, hxv⟩ := Nat.exists_ofDigits_ofFn hu
  have hcomp (i : ι) : Cslib.Radix.component B u i = x (Fintype.equivFin ι i) := by
    rw [← hxv]
    unfold Cslib.Radix.component
    rw [Cslib.Radix.digit_eq_div_pow_mod]
    exact Nat.ofDigits_ofFn_div_mod x hx (Fintype.equivFin ι i)
  unfold Cslib.Radix.pack
  simpa only [hcomp, Equiv.apply_symm_apply] using hxv

private theorem exists_surfID_of_validSurface {input : List Bool} {s u : ℕ}
    (hv : validSurface (k := k) (StackSym := StackSym) (State' := State') input.length s u = true) :
    ∃ b : BoundedSurfaceCfg k StackSym State' input s, surfID b = u := by
  simp only [validSurface, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_ofFn,
    id_eq, forall_exists_index, forall_apply_eq_imp_iff] at hv
  obtain ⟨⟨⟨⟨⟨huLt, hinp⟩, hst⟩, htop⟩, hout⟩, hwork⟩ := hv
  set B := surfRadix (Fintype.card State') (Fintype.card StackSym) input.length s
  set r := readSurfReg (k := k) B u
  let b : BoundedSurfaceCfg k StackSym State' input s :=
    { inputPos := ⟨r .inputPos, hinp⟩
      state := (Fintype.equivFin (Option State')).symm ⟨r .state, hst⟩
      workTapes := fun i z => symbolOfCode ((r (.workTape i) / 3 ^ (finOfWindow z).val) % 3)
      workTapePos := fun i => windowOfFin ⟨r (.workPos i), (hwork i).1⟩
      topSym := (Fintype.equivFin (Option StackSym)).symm ⟨r .topSym, htop⟩
      outputSummary := outputSummaryOfCode (r .output) }
  refine ⟨b, ?_⟩
  have hreg : surfRegs b = r := by
    funext reg
    cases reg with
    | inputPos => rfl
    | state => simp [surfRegs, optStateCode, b]
    | topSym => simp [surfRegs, optStackCode, b]
    | output => exact outputSummaryCode_ofCode hout
    | workPos i => simp [surfRegs, b, finOfWindow_windowOfFin]
    | workTape i =>
      dsimp only [surfRegs, b]
      have hsym (j : Fin (2 * s + 1)) :
          symbolCode (symbolOfCode
              ((r (.workTape i) / 3 ^ (finOfWindow (windowOfFin j)).val) % 3)) =
            (r (.workTape i) / 3 ^ j.val) % 3 := by
        rw [finOfWindow_windowOfFin]
        exact symbolCode_ofCode (Nat.mod_lt _ (by decide))
      simp_rw [hsym]
      exact encodeBase3_surjective (2 * s + 1) (hwork i).2
  unfold surfID
  rw [hreg]
  exact pack_component_eq (ι := SurfReg k) huLt

/-- Fixed finite instruction record of an `AuxPDA`. -/
private abbrev AuxInstruction (k : ℕ) (StackSym State' : Type) :=
  State' × Option Bool × (Fin k → Option Bool) × Option StackSym ×
    AuxPDA.Action k Bool StackSym State'

private noncomputable def auxInstructions (M : AuxPDA k Bool StackSym State') :
    List (AuxInstruction k StackSym State') := by
  classical
  exact (Finset.univ.filter fun t : AuxInstruction k StackSym State' =>
    M.Tr t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).toList

private theorem mem_auxInstructions (M : AuxPDA k Bool StackSym State')
    (t : AuxInstruction k StackSym State') :
    t ∈ auxInstructions M ↔ M.Tr t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  classical
  simp [auxInstructions]

private def readWorkHeadCode (s : ℕ) (r : SurfReg k → ℕ) (i : Fin k) : ℕ :=
  (r (.workTape i) / 3 ^ min (r (.workPos i)) (2 * s + 1)) % 3

private theorem readWorkHeadCode_surfRegs {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) (i : Fin k) :
    readWorkHeadCode s (surfRegs b) i = symbolCode (b.workTapeSymbols i) := by
  have hlt : (finOfWindow (b.workTapePos i)).val < 2 * s + 1 := (finOfWindow _).isLt
  unfold readWorkHeadCode
  simp only [surfRegs, Nat.min_eq_left hlt.le]
  rw [encodeBase3_digit (2 * s + 1) _ (fun _ => symbolCode_lt _) (finOfWindow (b.workTapePos i)),
    windowOfFin_finOfWindow]
  rfl

private noncomputable def surfMatches (n s : ℕ) (r : SurfReg k → ℕ) (bIn : Bool)
    (t : AuxInstruction k StackSym State') : Bool :=
  decide (r .state = optStateCode (some t.1)) &&
    decide (inputSymbol n (r .inputPos) (some bIn) = t.2.1) &&
    decide (r .topSym = optStackCode t.2.2.2.1) &&
    (List.ofFn fun i : Fin k => decide (readWorkHeadCode s r i = symbolCode (t.2.2.1 i))).all id

private theorem surfMatches_surfRegs_iff {n s : ℕ} (x : BitString n)
    (b : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s)
    (t : AuxInstruction k StackSym State') :
    surfMatches n s (surfRegs b) ((List.ofFn x).getD (b.inputPos.val - 1) false) t = true ↔
      b.state = some t.1 ∧ b.inputSymbol = t.2.1 ∧ b.topSym = t.2.2.2.1 ∧
        b.workTapeSymbols = t.2.2.1 := by
  have hinp : inputSymbol n b.inputPos.val (some ((List.ofFn x).getD (b.inputPos.val - 1) false)) =
      b.inputSymbol := by
    unfold BoundedSurfaceCfg.inputSymbol SurfaceCfg.inputSymbol inputSymbol
    by_cases h0 : b.toSurface.inputPos = 0
    · have hv : b.inputPos.val = 0 := congrArg Fin.val h0
      rw [dite_eq_left h0, ite_eq_left (Or.inl hv)]
    · rw [dite_eq_right h0]
      by_cases hmax : b.toSurface.inputPos.val = (List.ofFn x).length + 1
      · have hv : b.inputPos.val = n + 1 := by
          simpa only [BoundedSurfaceCfg.toSurface, List.length_ofFn] using hmax
        rw [dite_eq_left hmax, ite_eq_left (Or.inr hv)]
      · have hv0 : b.inputPos.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hvn : b.inputPos.val ≠ n + 1 := fun h =>
          hmax (h.trans (congrArg (· + 1) (List.length_ofFn (f := x)).symm))
        have hlt : b.inputPos.val - 1 < (List.ofFn x).length := by
          have h1 := b.inputPos.isLt
          have h2 : b.inputPos.val ≠ (List.ofFn x).length + 1 := hmax
          omega
        rw [dite_eq_right hmax, ite_eq_right (not_or.mpr ⟨hv0, hvn⟩), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
        rfl
  simp only [surfMatches, surfRegs, readWorkHeadCode_surfRegs, Bool.and_eq_true,
    List.all_eq_true, List.mem_ofFn, id_eq, hinp, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨optStateCode_injective (of_decide_eq_true h1), of_decide_eq_true h2,
      optStackCode_injective (of_decide_eq_true h3),
      funext fun i => symbolCode_injective (of_decide_eq_true (h4 _ ⟨i, rfl⟩))⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨decide_eq_true (congrArg optStateCode h1), decide_eq_true h2,
      decide_eq_true (congrArg optStackCode h3),
      fun _ ⟨i, hi⟩ => hi ▸ decide_eq_true (congrArg symbolCode (congrFun h4 i))⟩

private def actionFitsWindow (s : ℕ) (r : SurfReg k → ℕ) (act : Turing.Action k Bool State') :
    Bool :=
  (List.ofFn fun i : Fin k => workMoveFits s (r (.workPos i)) (act.workTapes i).2).all id

private noncomputable def nextSurfRegs (n s : ℕ) (r : SurfReg k → ℕ)
    (act : Turing.Action k Bool State') (newTopCode : ℕ) : SurfReg k → ℕ
  | .inputPos => inputMove n (r .inputPos) act.inputTape
  | .state => optStateCode act.state
  | .topSym => newTopCode
  | .output => outputStep (r .output) act.output
  | .workPos i => workMovePos (r (.workPos i)) (act.workTapes i).2
  | .workTape i =>
    match (act.workTapes i).1 with
    | none => r (.workTape i)
    | some sym =>
      setTernaryDigit (r (.workTape i)) (min (r (.workPos i)) (2 * s + 1)) (symbolCode sym)

private theorem applyBoundedTapes?_eq_some_iff_regs {input : List Bool} {s : ℕ}
    (act : Turing.Action k Bool State')
    (b c : BoundedSurfaceCfg k StackSym State' input s) (newTop : Option StackSym) :
    applyBoundedTapes? act b newTop = some c ↔
      actionFitsWindow s (surfRegs b) act = true ∧
        surfID c = Cslib.Radix.pack
          (surfRadix (Fintype.card State') (Fintype.card StackSym) input.length s)
          (nextSurfRegs input.length s (surfRegs b) act (optStackCode newTop)) := by
  have hfits : actionFitsWindow s (surfRegs b) act = true ↔
      ∀ i : Fin k, (b.workTapePos i).val + (act.workTapes i).2 ∈ Turing.window s := by
    simp only [actionFitsWindow, surfRegs, List.all_eq_true, List.mem_ofFn, id_eq,
      forall_exists_index, forall_apply_eq_imp_iff, workMoveFits_iff]
  unfold applyBoundedTapes?
  split_ifs with hwin
  · simp only [Option.some.injEq, hfits.mpr hwin, true_and]
    let c₀ : BoundedSurfaceCfg k StackSym State' input s :=
      { inputPos := moveInputPos b.inputPos act.inputTape
        state := act.state
        workTapes := fun i z =>
          if z = b.workTapePos i then
            match (act.workTapes i).1 with
            | none => b.workTapes i z
            | some sym => sym
          else b.workTapes i z
        workTapePos := fun i => ⟨(b.workTapePos i).val + (act.workTapes i).2, hwin i⟩
        topSym := newTop
        outputSummary := b.outputSummary.append act.output }
    have hreg : surfRegs c₀ =
        nextSurfRegs input.length s (surfRegs b) act (optStackCode newTop) := by
      funext reg
      cases reg with
      | inputPos => exact (inputMove_eq_moveInputPos b.inputPos act.inputTape).symm
      | state => rfl
      | topSym => rfl
      | output => exact outputSummaryCode_append b.outputSummary act.output
      | workPos i => exact finOfWindow_move (b.workTapePos i) (act.workTapes i).2 (hwin i)
      | workTape i =>
        dsimp only [surfRegs, nextSurfRegs, c₀]
        cases hw : (act.workTapes i).1 with
        | none =>
          congr 1 with j : 1
          by_cases h : windowOfFin j = b.workTapePos i <;> simp [h]
        | some sym =>
          have hp : (finOfWindow (b.workTapePos i)).val < 2 * s + 1 := (finOfWindow _).isLt
          dsimp only [surfRegs]
          rw [Nat.min_eq_left hp.le,
            setTernaryDigit_encodeBase3 (fun j => symbolCode (b.workTapes i (windowOfFin j)))
              (fun _ => symbolCode_lt _) (finOfWindow (b.workTapePos i)) (symbolCode_lt sym)]
          congr 1 with j : 1
          by_cases h : j = finOfWindow (b.workTapePos i)
          · subst h; simp [windowOfFin_finOfWindow]
          · have hne : windowOfFin j ≠ b.workTapePos i := fun heq =>
              h (by rw [← heq, finOfWindow_windowOfFin])
            simp [Function.update_of_ne h, hne]
    rw [← hreg]
    exact ⟨fun h => h ▸ rfl, fun h => surfID_injective h.symm⟩
  · exact ⟨fun h => (by cases h), fun ⟨hf, _⟩ => absurd (hfits.mp hf) hwin⟩

/-- Boolean predicate testing whether radix surface `u` transitions to `v` via a stack-stay step
(or halting self-loop) when reading input bit `bIn`. -/
noncomputable def staySurfBool (M : AuxPDA k Bool StackSym State') (n s u v : ℕ)
    (bIn : Bool) : Bool := by
  classical
  exact
    let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
    let r := readSurfReg (k := k) B u
    validSurface (k := k) (StackSym := StackSym) (State' := State') n s u &&
      validSurface (k := k) (StackSym := StackSym) (State' := State') n s v &&
      ((decide (r .state = optStateCode (none : Option State')) && decide (v = u)) ||
        (auxInstructions M).any fun t =>
          decide (t.2.2.2.2.stackOp = .stay) &&
          surfMatches n s r bIn t &&
          actionFitsWindow s r t.2.2.2.2.tape &&
          decide (v = Cslib.Radix.pack B (nextSurfRegs n s r t.2.2.2.2.tape (r .topSym))))

private noncomputable def pushSurfBool (M : AuxPDA k Bool StackSym State') (n s u u' : ℕ)
    (γ : StackSym) (bIn : Bool) : Bool := by
  classical
  exact
    let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
    let r := readSurfReg (k := k) B u
    validSurface (k := k) (StackSym := StackSym) (State' := State') n s u &&
      validSurface (k := k) (StackSym := StackSym) (State' := State') n s u' &&
      (auxInstructions M).any fun t =>
        decide (t.2.2.2.2.stackOp = .push γ) &&
        surfMatches n s r bIn t &&
        actionFitsWindow s r t.2.2.2.2.tape &&
        decide (u' = Cslib.Radix.pack B
          (nextSurfRegs n s r t.2.2.2.2.tape (optStackCode (some γ))))

private noncomputable def popSurfBool (M : AuxPDA k Bool StackSym State') (n s v' v : ℕ)
    (γ : StackSym) (baseTopCode : ℕ) (bIn : Bool) : Bool := by
  classical
  exact
    let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
    let r := readSurfReg (k := k) B v'
    validSurface (k := k) (StackSym := StackSym) (State' := State') n s v' &&
      validSurface (k := k) (StackSym := StackSym) (State' := State') n s v &&
      decide (r .topSym = optStackCode (some γ)) &&
      (auxInstructions M).any fun t =>
        decide (t.2.2.2.2.stackOp = .pop) &&
        surfMatches n s r bIn t &&
        actionFitsWindow s r t.2.2.2.2.tape &&
        decide (v = Cslib.Radix.pack B (nextSurfRegs n s r t.2.2.2.2.tape baseTopCode))

/-- Boolean predicate testing whether `(u, u', v', v)` forms a matched push–pop surface transition
under input bits `b1` (at `u`) and `b2` (at `v'`). -/
noncomputable def pushPopSurfBool (M : AuxPDA k Bool StackSym State') (n s u u' v' v : ℕ)
    (b1 b2 : Bool) : Bool :=
  let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
  let baseTop := readSurfReg (k := k) B u .topSym
  (Finset.univ.toList : List StackSym).any fun γ =>
    pushSurfBool M n s u u' γ b1 && popSurfBool M n s v' v γ baseTop b2

/-- Boolean predicate testing whether radix surface `v` is a halting, empty-stack accepting
surface. -/
noncomputable def acceptSurfBool (n s v : ℕ) : Bool :=
  let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
  let r := readSurfReg (k := k) B v
  validSurface (k := k) (StackSym := StackSym) (State' := State') n s v &&
    decide (r .state = optStateCode (none : Option State')) &&
    decide (r .output = 1) &&
    decide (r .topSym = optStackCode (none : Option StackSym))

/-- Radix-packed surface ID of the initial `AuxPDA` configuration on length-`n` inputs. -/
noncomputable def startSurfID (M : AuxPDA k Bool StackSym State') (n s : ℕ) : ℕ :=
  Cslib.Radix.pack (surfRadix (Fintype.card State') (Fintype.card StackSym) n s)
    fun r : SurfReg k => match r with
      | .inputPos => 1
      | .state => optStateCode (some M.q₀)
      | .topSym => optStackCode (none : Option StackSym)
      | .output => 0
      | .workPos _ => s
      | .workTape _ => 0

private theorem surfID_initBoundedSurface (M : AuxPDA k Bool StackSym State')
    (input : List Bool) (s : ℕ) :
    surfID (initBoundedSurface M input s) = startSurfID M input.length s := by
  unfold surfID startSurfID
  congr 1 with reg : 1
  cases reg with
  | inputPos | state | topSym | output => rfl
  | workPos i => simp [surfRegs, initBoundedSurface, finOfWindow]
  | workTape i =>
    dsimp only [surfRegs, initBoundedSurface]
    have hzero (m : ℕ) : encodeBase3 m (fun _ => 0) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => simp [encodeBase3, ih]
    exact hzero (2 * s + 1)

theorem startSurfID_lt (M : AuxPDA k Bool StackSym State') (n s : ℕ) :
    startSurfID M n s < surfBound k (Fintype.card State') (Fintype.card StackSym) n s := by
  have h := surfID_lt (initBoundedSurface M (List.replicate n false) s)
  rw [surfID_initBoundedSurface, List.length_replicate] at h
  exact h

private theorem acceptSurfBool_surfID_iff {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) :
    acceptSurfBool (k := k) (StackSym := StackSym) (State' := State') input.length s (surfID b) =
        true ↔
      b.IsAcceptingEmpty := by
  simp only [acceptSurfBool, validSurface_surfID, readSurfReg_surfID, surfRegs,
    Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, optStateCode_injective.eq_iff,
    optStackCode_injective.eq_iff, BoundedSurfaceCfg.IsAcceptingEmpty,
    BoundedSurfaceCfg.IsAccepting]
  have hout : outputSummaryCode b.outputSummary = 1 ↔ b.outputSummary = .accept := by
    cases b.outputSummary <;> decide
  rw [hout, and_assoc]

private theorem staySurfBool_surfID_iff (M : AuxPDA k Bool StackSym State') {n s : ℕ}
    (x : BitString n) (u v : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    staySurfBool M n s (surfID u) (surfID v) ((List.ofFn x).getD (u.inputPos.val - 1) false) =
        true ↔
      M.BoundedStayStep u v := by
  classical
  have hvalU : validSurface (k := k) (StackSym := StackSym) (State' := State') n s (surfID u) =
      true := by
    have h := validSurface_surfID u; rw [List.length_ofFn] at h; exact h
  have hvalV : validSurface (k := k) (StackSym := StackSym) (State' := State') n s (surfID v) =
      true := by
    have h := validSurface_surfID v; rw [List.length_ofFn] at h; exact h
  have hreg : readSurfReg (surfRadix (Fintype.card State') (Fintype.card StackSym) n s)
      (surfID u) = surfRegs u := funext fun r => by
    have h := readSurfReg_surfID u r; rw [List.length_ofFn] at h; exact h
  have happ_iff (act : Turing.Action k Bool State') :
      applyBoundedTapes? act u u.topSym = some v ↔
        actionFitsWindow s (surfRegs u) act = true ∧
          surfID v = Cslib.Radix.pack
            (surfRadix (Fintype.card State') (Fintype.card StackSym) n s)
            (nextSurfRegs n s (surfRegs u) act (optStackCode u.topSym)) := by
    simpa only [List.length_ofFn] using applyBoundedTapes?_eq_some_iff_regs act u v u.topSym
  rw [boundedStayStep_iff]
  simp only [staySurfBool, hvalU, hvalV, hreg, surfRegs,
    Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro (⟨hst, heq⟩ | ⟨t, ht, ⟨⟨⟨hop, hm⟩, hfit⟩, heq⟩⟩)
    · exact Or.inl ⟨optStateCode_injective hst, surfID_injective heq⟩
    · obtain ⟨hq, hinp, htop, hwork⟩ := (surfMatches_surfRegs_iff x u t).mp hm
      refine Or.inr ⟨t.1, t.2.2.2.2, hq, ?_, hop, (happ_iff _).mpr ⟨hfit, heq⟩⟩
      rw [hinp, hwork, htop]; exact (mem_auxInstructions M t).mp ht
  · rintro (⟨hst, rfl⟩ | ⟨q, act, hq, htr, hop, happ⟩)
    · exact Or.inl ⟨congrArg optStateCode hst, rfl⟩
    · obtain ⟨hfit, heq⟩ := (happ_iff _).mp happ
      refine Or.inr ⟨(q, u.inputSymbol, u.workTapeSymbols, u.topSym, act),
        (mem_auxInstructions M _).mpr htr, ⟨⟨⟨hop, ?_⟩, hfit⟩, heq⟩⟩
      exact (surfMatches_surfRegs_iff x u _).mpr ⟨hq, rfl, rfl, rfl⟩

private theorem pushPopSurfBool_surfID_iff (M : AuxPDA k Bool StackSym State') {n s : ℕ}
    (x : BitString n) (u u' v' v : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    pushPopSurfBool M n s (surfID u) (surfID u') (surfID v') (surfID v)
        ((List.ofFn x).getD (u.inputPos.val - 1) false)
        ((List.ofFn x).getD (v'.inputPos.val - 1) false) = true ↔
      M.BoundedPushPopStep u u' v' v := by
  classical
  have hvalU : validSurface (k := k) (StackSym := StackSym) (State' := State') n s (surfID u) =
      true := by have h := validSurface_surfID u; rw [List.length_ofFn] at h; exact h
  have hvalU' : validSurface (k := k) (StackSym := StackSym) (State' := State') n s (surfID u') =
      true := by have h := validSurface_surfID u'; rw [List.length_ofFn] at h; exact h
  have hvalV' : validSurface (k := k) (StackSym := StackSym) (State' := State') n s (surfID v') =
      true := by have h := validSurface_surfID v'; rw [List.length_ofFn] at h; exact h
  have hvalV : validSurface (k := k) (StackSym := StackSym) (State' := State') n s (surfID v) =
      true := by have h := validSurface_surfID v; rw [List.length_ofFn] at h; exact h
  have hregU : readSurfReg (surfRadix (Fintype.card State') (Fintype.card StackSym) n s)
      (surfID u) = surfRegs u := funext fun r => by
    have h := readSurfReg_surfID u r; rw [List.length_ofFn] at h; exact h
  have hregV' : readSurfReg (surfRadix (Fintype.card State') (Fintype.card StackSym) n s)
      (surfID v') = surfRegs v' := funext fun r => by
    have h := readSurfReg_surfID v' r; rw [List.length_ofFn] at h; exact h
  simp only [pushPopSurfBool, List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
    Bool.and_eq_true, BoundedPushPopStep]
  refine exists_congr fun γ => and_congr ?_ ?_
  · have happ_iff (act : Turing.Action k Bool State') :
        applyBoundedTapes? act u (some γ) = some u' ↔
          actionFitsWindow s (surfRegs u) act = true ∧
            surfID u' = Cslib.Radix.pack
              (surfRadix (Fintype.card State') (Fintype.card StackSym) n s)
              (nextSurfRegs n s (surfRegs u) act (optStackCode (some γ))) := by
      simpa only [List.length_ofFn] using applyBoundedTapes?_eq_some_iff_regs act u u' (some γ)
    rw [boundedPushStep_iff]
    simp only [pushSurfBool, hvalU, hvalU', hregU, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro ⟨t, ht, ⟨⟨⟨hop, hm⟩, hfit⟩, heq⟩⟩
      obtain ⟨hq, hinp, htop, hwork⟩ := (surfMatches_surfRegs_iff x u t).mp hm
      refine ⟨t.1, t.2.2.2.2, hq, ?_, hop, (happ_iff _).mpr ⟨hfit, heq⟩⟩
      rw [hinp, hwork, htop]; exact (mem_auxInstructions M t).mp ht
    · rintro ⟨q, act, hq, htr, hop, happ⟩
      obtain ⟨hfit, heq⟩ := (happ_iff _).mp happ
      refine ⟨(q, u.inputSymbol, u.workTapeSymbols, u.topSym, act),
        (mem_auxInstructions M _).mpr htr, ⟨⟨⟨hop, ?_⟩, hfit⟩, heq⟩⟩
      exact (surfMatches_surfRegs_iff x u _).mpr ⟨hq, rfl, rfl, rfl⟩
  · have happ_iff (act : Turing.Action k Bool State') :
        applyBoundedTapes? act v' u.topSym = some v ↔
          actionFitsWindow s (surfRegs v') act = true ∧
            surfID v = Cslib.Radix.pack
              (surfRadix (Fintype.card State') (Fintype.card StackSym) n s)
              (nextSurfRegs n s (surfRegs v') act (optStackCode u.topSym)) := by
      simpa only [List.length_ofFn] using applyBoundedTapes?_eq_some_iff_regs act v' v u.topSym
    rw [boundedPopStep_iff]
    have htopU : readSurfReg (k := k)
        (surfRadix (Fintype.card State') (Fintype.card StackSym) n s)
        (surfID u) .topSym = optStackCode u.topSym := by rw [hregU]; rfl
    simp only [popSurfBool, hvalV', hvalV, hregV', htopU, surfRegs, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro ⟨htopV, t, ht, ⟨⟨⟨hop, hm⟩, hfit⟩, heq⟩⟩
      obtain ⟨hq, hinp, htop, hwork⟩ := (surfMatches_surfRegs_iff x v' t).mp hm
      have hvTop : v'.topSym = some γ := optStackCode_injective htopV
      refine ⟨hvTop, t.1, t.2.2.2.2, hq, ?_, hop, (happ_iff _).mpr ⟨hfit, heq⟩⟩
      rw [hinp, hwork, ← hvTop, htop]; exact (mem_auxInstructions M t).mp ht
    · rintro ⟨hvTop, q, act, hq, htr, hop, happ⟩
      obtain ⟨hfit, heq⟩ := (happ_iff _).mp happ
      refine ⟨congrArg optStackCode hvTop, (q, v'.inputSymbol, v'.workTapeSymbols, some γ, act),
        (mem_auxInstructions M _).mpr htr, ⟨⟨⟨hop, ?_⟩, hfit⟩, heq⟩⟩
      exact (surfMatches_surfRegs_iff x v' _).mpr ⟨hq, rfl, hvTop, rfl⟩

/-- Query index of a packed surface ID: `inputPos - 1`. -/
noncomputable def surfQueryIdx (n s u : ℕ) : ℕ :=
  readSurfReg (k := k) (surfRadix (Fintype.card State') (Fintype.card StackSym) n s) u .inputPos - 1

private theorem surfQueryIdx_surfID {n s : ℕ} (x : BitString n)
    (b : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s (surfID b) =
      b.inputPos.val - 1 := by
  have h := readSurfReg_surfID b .inputPos
  rw [List.length_ofFn] at h
  exact congrArg (· - 1) h

private theorem surfID_lt_ofFn {n s : ℕ} (x : BitString n)
    (b : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    surfID b < surfBound k (Fintype.card State') (Fintype.card StackSym) n s := by
  have h := surfID_lt b
  rwa [List.length_ofFn] at h

private theorem acceptSurfBool_surfID_ofFn_iff {n s : ℕ} (x : BitString n)
    (b : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    acceptSurfBool (k := k) (StackSym := StackSym) (State' := State') n s (surfID b) = true ↔
      b.IsAcceptingEmpty := by
  have h := acceptSurfBool_surfID_iff b
  rwa [List.length_ofFn] at h


/-- Transfer a `RealTree` on packed valid surface IDs back to `BoundedSurfaceCfg`. -/
private theorem realTree_of_packed {M : AuxPDA k Bool StackSym State'} {n s : ℕ} (x : BitString n) :
    ∀ {u v : Fin (surfBound k (Fintype.card State') (Fintype.card StackSym) n s)},
      RealTree
        (fun a b => staySurfBool M n s a.val b.val
          ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s
            a.val) false) = true)
        (fun a a' b' b => pushPopSurfBool M n s a.val a'.val b'.val b.val
          ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s
            a.val) false)
          ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s
            b'.val) false) = true) u v →
      ∀ (bu : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s),
        surfID bu = u.val →
        ∃ bv : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s,
          surfID bv = v.val ∧
          Nonempty (RealTree (M.BoundedStayStep (input := List.ofFn x) (s := s))
            (M.BoundedPushPopStep (input := List.ofFn x) (s := s)) bu bv) := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  intro u v T
  induction T with
  | refl u =>
    intro bu hbu
    exact ⟨bu, hbu, ⟨.refl bu⟩⟩
  | @stay u v h =>
    intro bu hbu
    have hvValid : validSurface (k := k) (StackSym := StackSym) (State' := State')
        (List.ofFn x).length s v.val = true := by
      simp only [staySurfBool, Bool.and_eq_true] at h
      simpa only [hlen] using h.1.2
    obtain ⟨bv, hbv⟩ := exists_surfID_of_validSurface (input := List.ofFn x) hvValid
    rw [← hbu, ← hbv, surfQueryIdx_surfID x bu, staySurfBool_surfID_iff] at h
    exact ⟨bv, hbv, ⟨.stay h⟩⟩
  | @pushPop u u' v' v h sub ih =>
    intro bu hbu
    simp only [pushPopSurfBool, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨γ, -, hpush, hpop⟩ := h
    have hu'Valid : validSurface (k := k) (StackSym := StackSym) (State' := State')
        (List.ofFn x).length s u'.val = true := by
      simp only [pushSurfBool, Bool.and_eq_true] at hpush
      simpa only [hlen] using hpush.1.2
    have hv'Valid : validSurface (k := k) (StackSym := StackSym) (State' := State')
        (List.ofFn x).length s v'.val = true := by
      simp only [popSurfBool, Bool.and_eq_true] at hpop
      simpa only [hlen] using hpop.1.1.1
    have hvValid : validSurface (k := k) (StackSym := StackSym) (State' := State')
        (List.ofFn x).length s v.val = true := by
      simp only [popSurfBool, Bool.and_eq_true] at hpop
      simpa only [hlen] using hpop.1.1.2
    obtain ⟨bu', hbu'⟩ := exists_surfID_of_validSurface (input := List.ofFn x) hu'Valid
    obtain ⟨bv', hbv'⟩ := exists_surfID_of_validSurface (input := List.ofFn x) hv'Valid
    obtain ⟨bv, hbv⟩ := exists_surfID_of_validSurface (input := List.ofFn x) hvValid
    obtain ⟨bv'', hbv'', ⟨Tsub⟩⟩ := ih bu' hbu'
    have hEq : bv'' = bv' := surfID_injective (hbv''.trans hbv'.symm)
    subst hEq
    have hpp : M.BoundedPushPopStep bu bu' bv'' bv := by
      rw [← pushPopSurfBool_surfID_iff M x]
      simp only [pushPopSurfBool, List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
        Bool.and_eq_true]
      exact ⟨γ, by rwa [← hbu, ← hbu', surfQueryIdx_surfID x bu] at hpush,
        by rwa [← hbv'', ← hbv, ← hbu, surfQueryIdx_surfID x bv''] at hpop⟩
    exact ⟨bv, hbv, ⟨.pushPop hpp Tsub⟩⟩
  | trans _ _ ihl ihr =>
    intro bu hbu
    obtain ⟨bw, hbw, ⟨Tl⟩⟩ := ihl bu hbu
    obtain ⟨bv, hbv, ⟨Tr⟩⟩ := ihr bw hbw
    exact ⟨bv, hbv, ⟨.trans Tl Tr⟩⟩

/-- Transfer a `RealTree` on `BoundedSurfaceCfg` forward to packed valid surface IDs, preserving
its exact tree size. -/
private noncomputable def realTree_to_packed {M : AuxPDA k Bool StackSym State'} {n s : ℕ}
    (x : BitString n) :
    {u v : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s} →
      RealTree (M.BoundedStayStep (input := List.ofFn x) (s := s))
        (M.BoundedPushPopStep (input := List.ofFn x) (s := s)) u v →
      RealTree
        (fun a b : Fin (surfBound k (Fintype.card State') (Fintype.card StackSym) n s) =>
          staySurfBool M n s a.val b.val
            ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
              n s a.val) false) = true)
        (fun a a' b' b : Fin (surfBound k (Fintype.card State') (Fintype.card StackSym) n s) =>
          pushPopSurfBool M n s a.val a'.val b'.val b.val
            ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
              n s a.val) false)
            ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
              n s b'.val) false) = true)
        ⟨surfID u, surfID_lt_ofFn x u⟩
        ⟨surfID v, surfID_lt_ofFn x v⟩
  | _, _, .refl u =>
      .refl (⟨surfID u, surfID_lt_ofFn x u⟩ :
        Fin (surfBound k (Fintype.card State') (Fintype.card StackSym) n s))
  | u, _, .stay h => .stay (by
      rw [surfQueryIdx_surfID x u, staySurfBool_surfID_iff]
      exact h)
  | u, _, .pushPop (v' := v') h sub => .pushPop (by
      rw [surfQueryIdx_surfID x u, surfQueryIdx_surfID x v', pushPopSurfBool_surfID_iff]
      exact h) (realTree_to_packed x sub)
  | _, _, .trans l r => .trans (realTree_to_packed x l) (realTree_to_packed x r)

private theorem realTree_to_packed_size {M : AuxPDA k Bool StackSym State'} {n s : ℕ}
    (x : BitString n) {u v : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s}
    (T : RealTree (M.BoundedStayStep (input := List.ofFn x) (s := s))
      (M.BoundedPushPopStep (input := List.ofFn x) (s := s)) u v) :
    (realTree_to_packed x T).size = T.size := by
  induction T <;> simp_all [realTree_to_packed, RealTree.size]

end WithMachine

/-! ### Linear-workspace certificates and polynomial bounds for packed `AuxPDA` surfaces -/

section SurfaceSpace

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

private theorem all_inSpace {ι : Type} (l : List ι) {f : ι → α → Bool}
    (hf : ∀ i, ComputableInSpace (f i) encIn encBool Bs) :
    ComputableInSpace (fun a => (l.map fun i => f i a).all id) encIn encBool Bs := by
  induction l with
  | nil => exact budget_const true
  | cons i l ih => exact budget_boolAnd (hf i) ih

private theorem any_inSpace {ι : Type} (l : List ι) {f : ι → α → Bool}
    (hf : ∀ i, ComputableInSpace (f i) encIn encBool Bs) :
    ComputableInSpace (fun a => l.any fun i => f i a) encIn encBool Bs := by
  induction l with
  | nil => exact budget_const false
  | cons i l ih => exact budget_boolOr (hf i) ih

private theorem log2_add_one_eq_ite_size (n : ℕ) :
    Nat.log2 n + 1 = if n = 0 then 1 else Nat.size n := by
  rw [Nat.log2_eq_size_sub_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpos : 1 ≤ Nat.size n := Nat.size_pos.mpr hn
    simp only [hn.ne', ↓reduceIte]
    omega

theorem log2_add_one_inSpace {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => Nat.log2 (n a) + 1) encIn encNat Bs := by
  have h := budget_ite (budget_natIsZero hn) (budget_const 1) (budget_comp_linear natSize hn)
  exact h.of_enc_eq fun a => by
    congr 1
    rw [log2_add_one_eq_ite_size]
    simp only [decide_eq_true_eq]

private theorem pow3_le_window_inSpace {n e : α → ℕ} (c : ℕ)
    (hn : ComputableInSpace n encIn encNat Bs)
    (he : ComputableInSpace e encIn encNat Bs)
    (hle : ∀ a, e a ≤ 2 * (c * (Nat.log2 (n a) + 1)) + 1) :
    ComputableInSpace (fun a => 3 ^ e a) encIn encNat Bs := by
  refine budget_natPow_variable (budget_const 3) he ?_
  obtain ⟨K, hK⟩ := hn.length_le
  refine ⟨3 * (2 * c + 1) * K + 3 * (2 * c + 1) + 6, fun a => ?_⟩
  have hnLen : (encNat (n a)).length ≤ K * Bs a + K := hK a
  have hlogLe : Nat.log2 (n a) + 1 ≤ (encNat (n a)).length + 1 := by
    rw [log2_add_one_eq_ite_size, length_encNat_eq_size]
    split_ifs <;> omega
  have heLe : e a ≤ (2 * c + 1) * ((encNat (n a)).length + 1) := by
    have := hle a; nlinarith
  have heLen : (encNat (e a)).length ≤ e a := by
    rw [length_encNat_eq_size]; exact Nat.size_le_self _
  have h3 : (encNat 3).length = 2 := by decide
  rw [h3]
  nlinarith

private theorem surfRadix_inSpace (mState' mStack c : ℕ) {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace
      (fun a => surfRadix mState' mStack (n a) (c * (Nat.log2 (n a) + 1)))
      encIn encNat Bs := by
  have hs := budget_natMul (budget_const c) (log2_add_one_inSpace hn)
  have hW := budget_natAdd (budget_natMul (budget_const 2) hs) (budget_const 1)
  have hP3 := pow3_le_window_inSpace c hn hW fun _ => le_rfl
  exact budget_natAdd
    (budget_natAdd
      (budget_natAdd
        (budget_natAdd (budget_natAdd hn (budget_const 2)) (budget_const (mState' + 1)))
        (budget_const (mStack + 1)))
      (budget_const 3))
    hP3

theorem surfBound_inSpace (k mState' mStack c : ℕ) {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace
      (fun a => surfBound k mState' mStack (n a) (c * (Nat.log2 (n a) + 1)))
      encIn encNat Bs :=
  budget_natPow (surfRadix_inSpace mState' mStack c hn) (Fintype.card (SurfReg k))

private theorem setTernaryDigit_inSpace (c : ℕ) {n T p : α → ℕ} (v : ℕ)
    (hn : ComputableInSpace n encIn encNat Bs)
    (hT : ComputableInSpace T encIn encNat Bs)
    (hp : ComputableInSpace p encIn encNat Bs)
    (hle : ∀ a, p a ≤ 2 * (c * (Nat.log2 (n a) + 1)) + 1) :
    ComputableInSpace (fun a => setTernaryDigit (T a) (p a) v) encIn encNat Bs := by
  have hP := pow3_le_window_inSpace c hn hp hle
  have h3P := budget_natMul (budget_const 3) hP
  exact budget_natAdd
    (budget_natAdd (budget_natMul (budget_natDiv hT h3P) h3P) (budget_natMul (budget_const v) hP))
    (budget_natMod hT hP)

variable {k : ℕ} {StackSym State' : Type} [Fintype StackSym] [Fintype State']

private theorem readSurfReg_inSpace {B u : α → ℕ}
    (hB : ComputableInSpace B encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs) (reg : SurfReg k) :
    ComputableInSpace (fun a => readSurfReg (k := k) (B a) (u a) reg) encIn encNat Bs :=
  budget_comp_linear (component_inSpace reg) (budget_prod hB hu)

private theorem validSurface_inSpace (c : ℕ) {n u : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs) :
    ComputableInSpace
      (fun a => validSurface (k := k) (StackSym := StackSym) (State' := State')
        (n a) (c * (Nat.log2 (n a) + 1)) (u a))
      encIn encBool Bs := by
  have hB := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  have hs := budget_natMul (budget_const c) (log2_add_one_inSpace hn)
  have hW := budget_natAdd (budget_natMul (budget_const 2) hs) (budget_const 1)
  have hP3 := pow3_le_window_inSpace c hn hW fun _ => le_rfl
  have hr := readSurfReg_inSpace (k := k) hB hu
  have hwork := all_inSpace (List.ofFn fun i : Fin k => i) fun i =>
    budget_boolAnd (budget_natLt (hr (.workPos i)) hW) (budget_natLt (hr (.workTape i)) hP3)
  refine (budget_boolAnd (budget_boolAnd (budget_boolAnd (budget_boolAnd (budget_boolAnd
    (budget_natLt hu (surfBound_inSpace k (Fintype.card State') (Fintype.card StackSym) c hn))
    (budget_natLt (hr .inputPos) (budget_natAdd hn (budget_const 2))))
    (budget_natLt (hr .state) (budget_const (Fintype.card (Option State')))))
    (budget_natLt (hr .topSym) (budget_const (Fintype.card (Option StackSym)))))
    (budget_natLt (hr .output) (budget_const 3))) hwork).of_enc_eq fun a => ?_
  congr 1
  simp [validSurface, List.map_ofFn, Function.comp_def]

private theorem surfMatches_inSpace (c : ℕ) {n : α → ℕ} {r : α → SurfReg k → ℕ} (bIn : Bool)
    (t : AuxInstruction k StackSym State')
    (hn : ComputableInSpace n encIn encNat Bs)
    (hr : ∀ reg, ComputableInSpace (fun a => r a reg) encIn encNat Bs) :
    ComputableInSpace (fun a => surfMatches (n a) (c * (Nat.log2 (n a) + 1)) (r a) bIn t)
      encIn encBool Bs := by
  have hs := budget_natMul (budget_const c) (log2_add_one_inSpace hn)
  have hW := budget_natAdd (budget_natMul (budget_const 2) hs) (budget_const 1)
  have hst := budget_natEq (hr .state) (budget_const (optStateCode (some t.1)))
  have hinpCond := budget_boolOr (budget_natIsZero (hr .inputPos))
    (budget_natEq (hr .inputPos) (budget_natSucc hn))
  have hinpSym : ComputableInSpace
      (fun a => inputSymbol (n a) (r a .inputPos) (some bIn)) encIn (encOption encBool) Bs := by
    simpa only [inputSymbol, Bool.or_eq_true, decide_eq_true_eq] using
      budget_ite hinpCond (budget_const none) (budget_const (some bIn))
  have hinp := budget_finite (encC := encBool) (fun b : Option Bool => decide (b = t.2.1)) hinpSym
  have htop := budget_natEq (hr .topSym) (budget_const (optStackCode t.2.2.2.1))
  have hwork := all_inSpace (List.ofFn fun i : Fin k => i)
    (f := fun i a => decide (readWorkHeadCode (c * (Nat.log2 (n a) + 1)) (r a) i =
      symbolCode (t.2.2.1 i))) fun i => by
    have hp := budget_natMin (hr (.workPos i)) hW
    have hpow := pow3_le_window_inSpace c hn hp fun _ => Nat.min_le_right _ _
    have hdig := budget_natMod (budget_natDiv (hr (.workTape i)) hpow) (budget_const 3)
    exact budget_natEq hdig (budget_const (symbolCode (t.2.2.1 i)))
  refine (budget_boolAnd (budget_boolAnd (budget_boolAnd hst hinp) htop) hwork).of_enc_eq
    fun a => ?_
  congr 1
  simp [surfMatches, List.map_ofFn, Function.comp_def]

omit [Fintype StackSym] [Fintype State'] in
private theorem actionFitsWindow_inSpace (c : ℕ) {n : α → ℕ} {r : α → SurfReg k → ℕ}
    (act : Turing.Action k Bool State')
    (hn : ComputableInSpace n encIn encNat Bs)
    (hr : ∀ reg, ComputableInSpace (fun a => r a reg) encIn encNat Bs) :
    ComputableInSpace (fun a => actionFitsWindow (c * (Nat.log2 (n a) + 1)) (r a) act)
      encIn encBool Bs := by
  have hs := budget_natMul (budget_const c) (log2_add_one_inSpace hn)
  have h2s := budget_natMul (budget_const 2) hs
  have hall := all_inSpace (List.ofFn fun i : Fin k => i)
    (f := fun i a => workMoveFits (c * (Nat.log2 (n a) + 1)) (r a (.workPos i))
      (act.workTapes i).2) fun i => by
    cases hd : (act.workTapes i).2 with
    | neg => exact budget_natLt (budget_const 0) (hr (.workPos i))
    | zero => exact budget_const true
    | pos => exact budget_natLt (hr (.workPos i)) h2s
  refine hall.of_enc_eq fun a => ?_
  congr 1
  simp [actionFitsWindow, List.map_ofFn, Function.comp_def]

private theorem nextSurfRegs_inSpace (c : ℕ) {n newTop : α → ℕ} {r : α → SurfReg k → ℕ}
    (act : Turing.Action k Bool State')
    (hn : ComputableInSpace n encIn encNat Bs)
    (hr : ∀ reg, ComputableInSpace (fun a => r a reg) encIn encNat Bs)
    (htop : ComputableInSpace newTop encIn encNat Bs) (reg : SurfReg k) :
    ComputableInSpace
      (fun a => nextSurfRegs (n a) (c * (Nat.log2 (n a) + 1)) (r a) act (newTop a) reg)
      encIn encNat Bs := by
  cases reg with
  | inputPos =>
    cases hm : act.inputTape with
    | neg => simpa only [nextSurfRegs, hm, inputMove] using budget_natPred (hr .inputPos)
    | zero => simpa only [nextSurfRegs, hm, inputMove] using hr .inputPos
    | pos =>
      simpa only [nextSurfRegs, hm, inputMove] using
        budget_natMin (budget_natSucc (hr .inputPos)) (budget_natSucc hn)
  | state => exact budget_const _
  | topSym => exact htop
  | output =>
    cases ho : act.output with
    | none => simpa only [nextSurfRegs, ho, outputStep] using hr .output
    | some b =>
      simpa only [nextSurfRegs, ho, outputStep, decide_eq_true_eq] using
        budget_ite (budget_natIsZero (hr .output))
          (budget_const (encB := encNat) (if b then 1 else 2)) (budget_const 2)
  | workPos i =>
    cases hm : (act.workTapes i).2 with
    | neg => simpa only [nextSurfRegs, hm, workMovePos] using budget_natPred (hr (.workPos i))
    | zero => simpa only [nextSurfRegs, hm, workMovePos] using hr (.workPos i)
    | pos => simpa only [nextSurfRegs, hm, workMovePos] using budget_natSucc (hr (.workPos i))
  | workTape i =>
    cases hw : (act.workTapes i).1 with
    | none => simpa only [nextSurfRegs, hw] using hr (.workTape i)
    | some sym =>
      have hs := budget_natMul (budget_const c) (log2_add_one_inSpace hn)
      have hW := budget_natAdd (budget_natMul (budget_const 2) hs) (budget_const 1)
      have hp := budget_natMin (hr (.workPos i)) hW
      simpa only [nextSurfRegs, hw] using
        setTernaryDigit_inSpace c (symbolCode sym) hn (hr (.workTape i)) hp
          fun _ => Nat.min_le_right _ _

theorem staySurfBool_inSpace (M : AuxPDA k Bool StackSym State') (c : ℕ) (bIn : Bool)
    {n u v : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace
      (fun a => staySurfBool M (n a) (c * (Nat.log2 (n a) + 1)) (u a) (v a) bIn)
      encIn encBool Bs := by
  classical
  have hB := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  have hr := readSurfReg_inSpace (k := k) hB hu
  have hh := budget_boolAnd
    (budget_natEq (hr .state) (budget_const (optStateCode (none : Option State'))))
    (budget_natEq hv hu)
  have hentry (t : AuxInstruction k StackSym State') :=
    let hnxt := nextSurfRegs_inSpace c t.2.2.2.2.tape hn hr (hr .topSym)
    budget_boolAnd
      (budget_boolAnd
        (budget_boolAnd (budget_const (decide (t.2.2.2.2.stackOp = .stay)))
          (surfMatches_inSpace c bIn t hn hr))
        (actionFitsWindow_inSpace c t.2.2.2.2.tape hn hr))
      (budget_natEq hv (pack_inSpace hB hnxt))
  refine (budget_boolAnd
    (budget_boolAnd
      (validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hu)
      (validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hv))
    (budget_boolOr hh (any_inSpace (auxInstructions M) hentry))).of_enc_eq fun a => ?_
  congr 1

theorem pushPopSurfBool_inSpace (M : AuxPDA k Bool StackSym State') (c : ℕ) (b1 b2 : Bool)
    {n u u' v' v : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs)
    (hu' : ComputableInSpace u' encIn encNat Bs)
    (hv' : ComputableInSpace v' encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace
      (fun a => pushPopSurfBool M (n a) (c * (Nat.log2 (n a) + 1)) (u a) (u' a) (v' a) (v a) b1 b2)
      encIn encBool Bs := by
  classical
  have hB := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  have hru := readSurfReg_inSpace (k := k) hB hu
  have hrv' := readSurfReg_inSpace (k := k) hB hv'
  refine any_inSpace (Finset.univ.toList : List StackSym) fun γ => ?_
  have hpushEntry (t : AuxInstruction k StackSym State') :=
    let hnxt := nextSurfRegs_inSpace c t.2.2.2.2.tape hn hru
      (budget_const (optStackCode (some γ)))
    budget_boolAnd
      (budget_boolAnd
        (budget_boolAnd (budget_const (decide (t.2.2.2.2.stackOp = .push γ)))
          (surfMatches_inSpace c b1 t hn hru))
        (actionFitsWindow_inSpace c t.2.2.2.2.tape hn hru))
      (budget_natEq hu' (pack_inSpace hB hnxt))
  have hpush := budget_boolAnd
    (budget_boolAnd
      (validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hu)
      (validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hu'))
    (any_inSpace (auxInstructions M) hpushEntry)
  have hpopEntry (t : AuxInstruction k StackSym State') :=
    let hnxt := nextSurfRegs_inSpace c t.2.2.2.2.tape hn hrv' (hru .topSym)
    budget_boolAnd
      (budget_boolAnd
        (budget_boolAnd (budget_const (decide (t.2.2.2.2.stackOp = .pop)))
          (surfMatches_inSpace c b2 t hn hrv'))
        (actionFitsWindow_inSpace c t.2.2.2.2.tape hn hrv'))
      (budget_natEq hv (pack_inSpace hB hnxt))
  have hpop := budget_boolAnd
    (budget_boolAnd
      (budget_boolAnd
        (validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hv')
        (validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hv))
      (budget_natEq (hrv' .topSym) (budget_const (optStackCode (some γ)))))
    (any_inSpace (auxInstructions M) hpopEntry)
  refine (budget_boolAnd hpush hpop).of_enc_eq fun a => ?_
  congr 1

theorem acceptSurfBool_inSpace (c : ℕ) {n v : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace
      (fun a => acceptSurfBool (k := k) (StackSym := StackSym) (State' := State')
        (n a) (c * (Nat.log2 (n a) + 1)) (v a))
      encIn encBool Bs := by
  have hB := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  have hr := readSurfReg_inSpace (k := k) hB hv
  exact budget_boolAnd
    (budget_boolAnd
      (budget_boolAnd
        (validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hv)
        (budget_natEq (hr .state) (budget_const (optStateCode (none : Option State')))))
      (budget_natEq (hr .output) (budget_const 1)))
    (budget_natEq (hr .topSym) (budget_const (optStackCode (none : Option StackSym))))

theorem startSurfID_inSpace (M : AuxPDA k Bool StackSym State') (c : ℕ) {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace
      (fun a => startSurfID M (n a) (c * (Nat.log2 (n a) + 1)))
      encIn encNat Bs := by
  have hB := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  have hs := budget_natMul (budget_const c) (log2_add_one_inSpace hn)
  exact pack_inSpace hB fun reg => by
    cases reg with
    | inputPos | state | topSym | output | workTape _ => exact budget_const _
    | workPos _ => exact hs

theorem surfQueryIdx_inSpace (c : ℕ) {n u : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs) :
    ComputableInSpace
      (fun a => surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
        (n a) (c * (Nat.log2 (n a) + 1)) (u a))
      encIn encNat Bs :=
  budget_natPred (readSurfReg_inSpace (k := k)
    (surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn) hu .inputPos)

end SurfaceSpace

/-! ### Polynomial size and logarithmic / polylogarithmic depth bounds -/

private theorem polynomiallyBounded_pow3_log (c : ℕ) :
    PolynomiallyBounded fun n => 3 ^ (2 * (c * (Nat.log2 n + 1)) + 1) := by
  have hdom : PolynomiallyBounded fun n => 3 * (4 * (n + 1) ^ 2) ^ (2 * c) := by fun_prop
  refine hdom.mono_of_le fun n => ?_
  have h2 := Nat.two_pow_log2_succ_le n
  calc 3 ^ (2 * (c * (Nat.log2 n + 1)) + 1)
      = 3 * (3 ^ (Nat.log2 n + 1)) ^ (2 * c) := by
          rw [pow_succ', ← pow_mul, show (Nat.log2 n + 1) * (2 * c) = 2 * (c * (Nat.log2 n + 1)) by
            ring]
    _ ≤ 3 * (4 ^ (Nat.log2 n + 1)) ^ (2 * c) :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _)
    _ = 3 * ((2 ^ (Nat.log2 n + 1)) ^ 2) ^ (2 * c) := by
          have h4 : 4 ^ (Nat.log2 n + 1) = (2 ^ (Nat.log2 n + 1)) ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, Nat.mul_comm, pow_mul]
          rw [h4]
    _ ≤ 3 * ((2 * (n + 1)) ^ 2) ^ (2 * c) :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.pow_le_pow_left h2 2) _)
    _ = 3 * (4 * (n + 1) ^ 2) ^ (2 * c) := by ring

theorem polynomiallyBounded_surfBound (k mState' mStack c : ℕ) :
    PolynomiallyBounded fun n => surfBound k mState' mStack n (c * (Nat.log2 n + 1)) := by
  have h3 := polynomiallyBounded_pow3_log c
  have hB : PolynomiallyBounded fun n => surfRadix mState' mStack n (c * (Nat.log2 n + 1)) := by
    unfold surfRadix
    fun_prop
  exact hB.pow (Fintype.card (SurfReg k))

theorem rounds_le_mul_log (At Dt : ℕ) :
    ∃ K : ℕ, ∀ n,
      roundsForSize (4 * (At * (n + 1) ^ Dt) + 3) ≤ K * (Nat.log 2 n + 1) := by
  let B := Nat.log2 (4 * At + 3) + 1
  refine ⟨6 * (B + Dt + 2), fun n => ?_⟩
  set L := Nat.log 2 n + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hn1 : n + 1 ≤ 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
  have hAlt : 4 * At + 3 < 2 ^ B := Nat.lt_log2_self
  have hpow : (n + 1) ^ Dt ≤ 2 ^ (Dt * L) := by
    calc (n + 1) ^ Dt ≤ (2 ^ L) ^ Dt := Nat.pow_le_pow_left hn1 Dt
      _ = 2 ^ (Dt * L) := by rw [← pow_mul, Nat.mul_comm]
  have h4t : 4 * (At * (n + 1) ^ Dt) + 3 < 2 ^ (B + Dt * L) := by
    have h1 : 1 ≤ (n + 1) ^ Dt := Nat.one_le_pow _ _ (Nat.succ_pos n)
    calc 4 * (At * (n + 1) ^ Dt) + 3 ≤ (4 * At + 3) * (n + 1) ^ Dt := by nlinarith
      _ < 2 ^ B * 2 ^ (Dt * L) :=
          Nat.mul_lt_mul_of_lt_of_le hAlt hpow (Nat.two_pow_pos _)
      _ = 2 ^ (B + Dt * L) := (pow_add ..).symm
  have hlog : Nat.log2 (4 * (At * (n + 1) ^ Dt) + 3) ≤ B + Dt * L := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) (by rw [pow_succ']; omega))
  dsimp only [roundsForSize]
  nlinarith

theorem size_poly_le_mul_log {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ K : ℕ, ∀ n, Nat.size (f n) ≤ K * (Nat.log 2 n + 1) := by
  obtain ⟨A, D, hAD⟩ := polynomiallyBounded_iff_le.mp hf
  let B := Nat.size (A + 1)
  refine ⟨B + D + 1, fun n => ?_⟩
  set L := Nat.log 2 n + 1
  have hn1 : n + 1 ≤ 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
  have hA : A < 2 ^ B := (Nat.lt_succ_self A).trans (Nat.lt_size_self (A + 1))
  have hpow : (n + 1) ^ D ≤ 2 ^ (D * L) := by
    calc (n + 1) ^ D ≤ (2 ^ L) ^ D := Nat.pow_le_pow_left hn1 D
      _ = 2 ^ (D * L) := by rw [← pow_mul, Nat.mul_comm]
  have hlt : f n < 2 ^ (B + D * L) :=
    calc f n ≤ A * (n + 1) ^ D := hAD n
      _ < 2 ^ B * 2 ^ (D * L) :=
          Nat.mul_lt_mul_of_lt_of_le hA hpow (Nat.two_pow_pos _)
      _ = 2 ^ (B + D * L) := (pow_add ..).symm
  have hsize : Nat.size (f n) ≤ B + D * L := Nat.size_le.mpr hlt
  have hL : 1 ≤ L := Nat.succ_pos _
  nlinarith

end AuxPDASurfaceRadix

private theorem balancedCircuit_eval_output_complete_cast {V : Type*} {st₁ st₂ v : V}
    {acc : V → Prop} {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R sz : ℕ}
    (hst : st₁ = st₂) (hR : roundsForSize sz ≤ R) (hacc : acc v)
    (T : RealTree stay pp st₁ v) (hsz : T.size ≤ sz) :
    (balancedCircuit st₂ acc stay pp R).Eval .output := by
  subst hst
  exact balancedCircuit_eval_output_complete hR hacc T hsz

theorem auxPDA_balancedCircuit_iff {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (M : AuxPDA k Bool StackSym State) {n s t : ℕ} (x : BitString n)
    (hs : M.RunsInSpace (List.ofFn x) s) (ht : M.RunsInTime (List.ofFn x) t) :
    let M' := M.withEmptyStackHalt
    let S := surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n s
    let R := roundsForSize (4 * t + 3)
    (balancedCircuit
      (⟨startSurfID M' n s, startSurfID_lt M' n s⟩ : Fin S)
      (fun v => acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) n s v.val =
        true)
      (fun a b => staySurfBool M' n s a.val b.val
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          n s a.val) false) = true)
      (fun a a' b' b => pushPopSurfBool M' n s a.val a'.val b'.val b.val
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          n s a.val) false)
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          n s b'.val) false) = true)
      R).Eval .output ↔ M.Accepts (List.ofFn x) := by
  intro M' S R
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  rw [AuxPDACompiler.accepts_iff_exists_boundedRealTree hs ht]
  constructor
  · intro hev
    obtain ⟨v, hacc, ⟨T⟩⟩ := balancedCircuit_eval_output_sound hev
    have hstartEq : surfID (initBoundedSurface M' (List.ofFn x) s) = startSurfID M' n s := by
      rw [surfID_initBoundedSurface, hlen]
    obtain ⟨bv, hbv, ⟨Tsurf⟩⟩ :=
      realTree_of_packed x T (initBoundedSurface M' (List.ofFn x) s) hstartEq
    have hbvAcc : bv.IsAcceptingEmpty := by
      rw [← acceptSurfBool_surfID_ofFn_iff x bv, hbv]
      exact hacc
    have hMacc : M.Accepts (List.ofFn x) := by
      obtain ⟨d, hd⟩ := AuxPDACompiler.realTree_toRealizable Tsurf
      rw [toSurface_initBoundedSurface] at hd
      exact withEmptyStackHalt_accepts_iff.mp <|
        (accepts_iff_exists_realizable_of_emptyStackHalt withEmptyStackHalt_halted_stack_nil).mpr
          ⟨bv.toSurface, d, hbvAcc.1, hbvAcc.2, hd⟩
    exact (AuxPDACompiler.accepts_iff_exists_boundedRealTree hs ht).mp hMacc
  · rintro ⟨bv, hbvAcc, T, hsz⟩
    have hacc : acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) n s
        (surfID bv) = true := (acceptSurfBool_surfID_ofFn_iff x bv).mpr hbvAcc
    have hstartEq : (⟨surfID (initBoundedSurface M' (List.ofFn x) s),
        surfID_lt_ofFn x (initBoundedSurface M' (List.ofFn x) s)⟩ : Fin S) =
        ⟨startSurfID M' n s, startSurfID_lt M' n s⟩ :=
      Fin.ext (by dsimp only; rw [surfID_initBoundedSurface, hlen])
    exact balancedCircuit_eval_output_complete_cast
      (v := (⟨surfID bv, surfID_lt_ofFn x bv⟩ : Fin S))
      hstartEq (sz := 4 * t + 3) le_rfl hacc
      (realTree_to_packed x T) ((realTree_to_packed_size x T).trans_le hsz)


/-- List-indexed `Fin N` balanced-circuit equivalence for any input word `w : List Bool`. -/
theorem auxPDA_balancedCircuitFin_iff {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (M : AuxPDA k Bool StackSym State) {s t : ℕ} (w : List Bool)
    (hs : M.RunsInSpace w s) (ht : M.RunsInTime w t) :
    let M' := M.withEmptyStackHalt
    let S := surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) w.length s
    let R := roundsForSize (4 * t + 3)
    (balancedCircuitFin
      (⟨startSurfID M' w.length s, startSurfID_lt M' w.length s⟩ : Fin S)
      (fun v => acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
        w.length s v.val = true)
      (fun a b => staySurfBool M' w.length s a.val b.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s a.val) false) = true)
      (fun a a' b' b => pushPopSurfBool M' w.length s a.val a'.val b'.val b.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s a.val) false)
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s b'.val) false) = true)
      R).Eval (balancedOutputGate S R) ↔ M.Accepts w := by
  simpa only [List.ofFn_get, balancedCircuitFin, balancedOutputGate,
    LayeredSemiUnboundedCircuit.reindex_eval_iff] using
    auxPDA_balancedCircuit_iff M w.get
      (by simpa only [List.ofFn_get] using hs) (by simpa only [List.ofFn_get] using ht)

private theorem realTree_cast {V : Type*} {stay : V → V → Prop}
    {pushPop : V → V → V → V → Prop} {u v : V} (u' v' : V) (hu : u = u') (hv : v = v')
    (T : RealTree stay pushPop u v) :
    Nonempty (RealTree stay pushPop u' v') :=
  hu ▸ hv ▸ ⟨T⟩

private theorem exists_boundedRealTree_of_sameHeightRun {k : ℕ} {StackSym State : Type*}
    {input : List Bool} {s : ℕ} {M : AuxPDA k Bool StackSym State}
    (p : M.RunPath input) (hsame : SameHeightRun p)
    (hfits : ∀ c ∈ p, c.surface.storage.FitsIn (fun _ => s)) :
    Nonempty (RealTree (M.BoundedStayStep (input := input) (s := s))
      (M.BoundedPushPopStep (input := input) (s := s))
      (BoundedSurfaceCfg.ofSurface p.head.surface (hfits p.head p.head_mem))
      (BoundedSurfaceCfg.ofSurface p.last.surface (hfits p.last p.last_mem))) := by
  induction p using (measure RelSeries.length).wf.induction with
  | h p ih =>
    match hlen : p.length with
    | 0 =>
      have hlast : p.last = p.head := congrArg p (Fin.ext hlen)
      exact realTree_cast _ _ rfl (BoundedSurfaceCfg.toSurface_injective (by simp [hlast]))
        (.refl (BoundedSurfaceCfg.ofSurface p.head.surface (hfits p.head p.head_mem)))
    | 1 =>
      exact ⟨.stay (by simpa only [BoundedStayStep, BoundedSurfaceCfg.toSurface_ofSurface] using
        (hsame.stayStep_and_stack_eq_of_length_one hlen).1)⟩
    | _ + 2 =>
      rcases sameHeightRun_split_ge_two p hlen hsame with
        ⟨j, hjpos, hjlt, h1, h2⟩ |
        ⟨γ, pmid, hmidLen, hmidSame, hmidSub, hmidHeadStack, hpush, hpopFn⟩
      · have hfits1 : ∀ c ∈ p.take j, c.surface.storage.FitsIn (fun _ => s) := fun c ⟨i, hi⟩ =>
          hfits c ⟨Fin.castLE j.isLt i, hi⟩
        have hfits2 : ∀ c ∈ p.drop j, c.surface.storage.FitsIn (fun _ => s) :=
          fun c ⟨⟨iv, hiv⟩, hi⟩ => by
            dsimp only [RelSeries.drop] at hiv hi
            exact hfits c ⟨⟨iv + j.val, by omega⟩, hi⟩
        obtain ⟨T₁⟩ := ih (p.take j) hjlt h1 hfits1
        have hdrop : (p.drop j).length < p.length := by
          rw [RelSeries.drop_length]
          exact Nat.sub_lt (hjpos.trans hjlt) hjpos
        obtain ⟨T₂⟩ := ih (p.drop j) hdrop h2 hfits2
        obtain ⟨T₁'⟩ := realTree_cast
          (BoundedSurfaceCfg.ofSurface p.head.surface (hfits p.head p.head_mem))
          (BoundedSurfaceCfg.ofSurface (p.drop j).head.surface (hfits2 _ (p.drop j).head_mem))
          (BoundedSurfaceCfg.toSurface_injective (by simp [RelSeries.head_take]))
          (BoundedSurfaceCfg.toSurface_injective
            (by simp [RelSeries.last_take, RelSeries.head_drop])) T₁
        obtain ⟨T₂'⟩ := realTree_cast _
          (BoundedSurfaceCfg.ofSurface p.last.surface (hfits p.last p.last_mem)) rfl
          (BoundedSurfaceCfg.toSurface_injective (by simp [RelSeries.last_drop])) T₂
        exact ⟨.trans T₁' T₂'⟩
      · have hfitsMid : ∀ c ∈ pmid, c.surface.storage.FitsIn (fun _ => s) := fun c hc =>
          hfits c (hmidSub c hc)
        have hmid : pmid.length < p.length := by rw [hmidLen, hlen]; omega
        obtain ⟨Tmid⟩ := ih pmid hmid hmidSame hfitsMid
        obtain ⟨-, hpop⟩ := hpopFn (hmidSame.last_stack_eq.trans hmidHeadStack)
        refine ⟨.pushPop ⟨γ, ?_, ?_⟩ Tmid⟩
        · simpa only [BoundedPushStep, BoundedSurfaceCfg.toSurface_ofSurface] using hpush
        · unfold BoundedPopStep
          rwa [BoundedSurfaceCfg.toSurface_ofSurface, BoundedSurfaceCfg.toSurface_ofSurface]

private theorem accepts_iff_exists_boundedRealTree_of_runsInSpace
    {k : ℕ} {StackSym State : Type*} {input : List Bool} {s : ℕ}
    {M : AuxPDA k Bool StackSym State} (hs : M.RunsInSpace input s) :
    M.Accepts input ↔
      ∃ v : BoundedSurfaceCfg k StackSym (Option State) input s,
        v.IsAcceptingEmpty ∧
        Nonempty (RealTree
          (M.withEmptyStackHalt.BoundedStayStep (input := input) (s := s))
          (M.withEmptyStackHalt.BoundedPushPopStep (input := input) (s := s))
          (initBoundedSurface M.withEmptyStackHalt input s) v) := by
  constructor
  · intro hacc
    obtain ⟨p, hhalt, hout⟩ := withEmptyStackHalt_accepts_iff.mpr hacc
    have hs' := withEmptyStackHalt_runsInSpace hs
    have hstack : p.last.stack = [] := withEmptyStackHalt_halted_stack_nil p hhalt
    have hsame : SameHeightRun p.toRunPath :=
      ⟨by simp [hstack, p.head_eq], fun _ => by simp [p.head_eq]⟩
    have hfits : ∀ c ∈ p.toRunPath, c.surface.storage.FitsIn (fun _ => s) := by
      rintro c ⟨i, rfl⟩
      let pi : M.withEmptyStackHalt.ComputationPath input :=
        ⟨p.toRunPath.take i, by rw [RelSeries.head_take]; exact p.head_eq⟩
      have hle : ∀ j, pi.spaceUsedByTape j ≤ s := fun j =>
        (Finset.single_le_sum (fun m _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hs' pi)
      exact RelSeries.last_take p.toRunPath i ▸ Turing.Storage.FitsIn_mono hle pi.storage_fitsIn
    obtain ⟨T⟩ := exists_boundedRealTree_of_sameHeightRun p.toRunPath hsame hfits
    let v := BoundedSurfaceCfg.ofSurface p.toRunPath.last.surface
      (hfits p.toRunPath.last p.toRunPath.last_mem)
    obtain ⟨T'⟩ := realTree_cast (initBoundedSurface M.withEmptyStackHalt input s) v
      (BoundedSurfaceCfg.toSurface_injective (by simp [p.head_eq]; rfl)) rfl T
    refine ⟨v, ⟨?_, List.head?_eq_none_iff.mpr hstack⟩, ⟨T'⟩⟩
    change v.toSurface.IsAccepting
    simpa only [v, BoundedSurfaceCfg.toSurface_ofSurface, Cfg.isAccepting_surface_iff] using
      ⟨hhalt, hout⟩
  · rintro ⟨v, hvAcc, ⟨T⟩⟩
    obtain ⟨d, hd⟩ := AuxPDACompiler.realTree_toRealizable T
    rw [toSurface_initBoundedSurface] at hd
    exact withEmptyStackHalt_accepts_iff.mp <|
      (accepts_iff_exists_realizable_of_emptyStackHalt withEmptyStackHalt_halted_stack_nil).mpr
        ⟨v.toSurface, d, hvAcc.1, hvAcc.2, hd⟩

/-- **Unbounded-time packed realizability characterization of `AuxPDA` acceptance**: under work
space `s` (with no time bound), `M` accepts `w` iff there exists an accepting empty-stack packed
surface ID `v < surfBound` and a `RealTree` on packed surface IDs from `startSurfID` to `v`. -/
theorem auxPDA_accepts_iff_exists_packedRealTree {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (M : AuxPDA k Bool StackSym State) {s : ℕ} (w : List Bool)
    (hs : M.RunsInSpace w s) :
    let M' := M.withEmptyStackHalt
    let S := surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) w.length s
    M.Accepts w ↔
      ∃ v : Fin S,
        acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s v.val = true ∧
        Nonempty (RealTree
          (fun a b => staySurfBool M' w.length s a.val b.val
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length s a.val) false) = true)
          (fun a a' b' b => pushPopSurfBool M' w.length s a.val a'.val b'.val b.val
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length s a.val) false)
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length s b'.val) false) = true)
          ⟨startSurfID M' w.length s, startSurfID_lt M' w.length s⟩ v) := by
  have hofFn : ∀ {n : ℕ} (x : BitString n),
      M.RunsInSpace (List.ofFn x) s →
      let M' := M.withEmptyStackHalt
      let S := surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n s
      M.Accepts (List.ofFn x) ↔
        ∃ v : Fin S,
          acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
            n s v.val = true ∧
          Nonempty (RealTree
            (fun a b => staySurfBool M' n s a.val b.val
              ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym)
                (State' := Option State) n s a.val) false) = true)
            (fun a a' b' b => pushPopSurfBool M' n s a.val a'.val b'.val b.val
              ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym)
                (State' := Option State) n s a.val) false)
              ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym)
                (State' := Option State) n s b'.val) false) = true)
            ⟨startSurfID M' n s, startSurfID_lt M' n s⟩ v) := by
    intro n x hsx M' S
    have hlen : (List.ofFn x).length = n := List.length_ofFn
    rw [accepts_iff_exists_boundedRealTree_of_runsInSpace hsx]
    constructor
    · rintro ⟨bv, hbvAcc, ⟨T⟩⟩
      have hacc : acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) n s
          (surfID bv) = true := (acceptSurfBool_surfID_ofFn_iff x bv).mpr hbvAcc
      have hstartEq : (⟨surfID (initBoundedSurface M' (List.ofFn x) s),
          surfID_lt_ofFn x (initBoundedSurface M' (List.ofFn x) s)⟩ : Fin S) =
          ⟨startSurfID M' n s, startSurfID_lt M' n s⟩ :=
        Fin.ext (by dsimp only; rw [surfID_initBoundedSurface, hlen])
      exact ⟨⟨surfID bv, surfID_lt_ofFn x bv⟩, hacc, ⟨hstartEq ▸ realTree_to_packed x T⟩⟩
    · rintro ⟨v, hacc, ⟨T⟩⟩
      have hstartEq : surfID (initBoundedSurface M' (List.ofFn x) s) = startSurfID M' n s := by
        rw [surfID_initBoundedSurface, hlen]
      obtain ⟨bv, hbv, ⟨Tsurf⟩⟩ :=
        realTree_of_packed x T (initBoundedSurface M' (List.ofFn x) s) hstartEq
      have hbvAcc : bv.IsAcceptingEmpty := by
        rw [← acceptSurfBool_surfID_ofFn_iff x bv, hbv]
        exact hacc
      exact ⟨bv, hbvAcc, ⟨Tsurf⟩⟩
  simpa only [List.ofFn_get] using hofFn w.get (by simpa only [List.ofFn_get] using hs)

/-- Lower bound `n + 2 ≤ surfBound` (at least one radix factor). -/
theorem input_add_two_le_surfBound (k mState' mStack n s : ℕ) :
    n + 2 ≤ surfBound k mState' mStack n s := by
  have hcard : 1 ≤ Fintype.card (SurfReg k) :=
    Fintype.card_pos_iff.mpr ⟨.inputPos⟩
  have hrad : n + 2 ≤ surfRadix mState' mStack n s := by
    unfold surfRadix
    have : 0 < 3 ^ (2 * s + 1) := by positivity
    omega
  exact hrad.trans (Nat.le_self_pow (by omega) _)

end Turing.AuxPDA.SurfaceRadix
