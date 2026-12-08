/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedPairCode
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame

/-!
# Word-RAM code for Case 3 of the packed `4n - 9d` refuter

Standard-basis Word-RAM programs for the step `.partnersShareChild p` (Case 3) of the packed refuter
(`pApplyStep`) on the memory image `Stored` of a packed state with the bounds `CodeOK`, each with an
execution theorem in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every
instruction is charged). The execution theorems are stated for the image `Stored L P` at a layout
`L`, with the addresses of `Layout`. This file continues `PackedPairCode` (issue `#4322`, Milestone
4); it claims no running time for the refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.partnersShareChildCode`, `partnersShareChildTime`: Case 3,
  the step `.partnersShareChild p` (`pPartnersShareChild`) on the image, a fixed
  `Code .standard 32`, and its instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_partnersShareChildCode`: `partnersShareChildCode` turns
  the image of `P` at `L` into the image of `pApplyStep L.N L.E P (.partnersShareChild p)` within
  `partnersShareChildTime L.N L.E L.n k` instructions.

The dispatch on the step choice is not in this file.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n
open Reg (dA dB dC)

variable {n : ℕ}

/-! ### Case 3 -/

/-- The zero constant. -/
private abbrev kZ : Fin 32 := 0
/-- The one constant. -/
private abbrev kO : Fin 32 := 1
/-- The first member of the pair. -/
private abbrev kF : Fin 32 := 2
/-- Its bias. -/
private abbrev kFB : Fin 32 := 3
/-- The second member of the pair. -/
private abbrev kS : Fin 32 := 4
/-- Its bias. -/
private abbrev kSB : Fin 32 := 5
/-- The negated second bias. -/
private abbrev kNS : Fin 32 := 6
/-- Whether the left argument is the first member. -/
private abbrev kLa : Fin 32 := 7
/-- Whether the right argument is the first member. -/
private abbrev kRa : Fin 32 := 8
/-- A scratch word. -/
private abbrev kTa : Fin 32 := 9
/-- A scratch word. -/
private abbrev kT1 : Fin 32 := 10
/-- A scratch word. -/
private abbrev kT2 : Fin 32 := 11
/-- A value of the gate. -/
private abbrev kV1 : Fin 32 := 12
/-- A value of the gate. -/
private abbrev kV2 : Fin 32 := 13

/-- The members of a candidate of the pair search are `p` and `q / 8`, below `N` for `p < N`
and `q < 8 N`. -/
private theorem pairCand_lt {N p q : ℕ} (hp : p < N) (hq : q < 8 * N) :
    (pairCand p q).fst < N ∧ (pairCand p q).snd < N := by
  unfold pairCand pairCandidate
  split <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- Right-shifting a packed `(member, bias)` word recovers the member. -/
private theorem encodeBias_shiftRight_one (x : ℕ) (b : Bool) : (2 * x + b.toNat) >>> 1 = x := by
  rw [← Nat.bit_val, Nat.bit_shiftRight_one]

/-- Masking a packed `(member, bias)` word with `1` recovers the bias bit. -/
private theorem encodeBias_and_one (x : ℕ) (b : Bool) : (2 * x + b.toNat) &&& 1 = b.toNat := by
  rw [← Nat.bit_val, Nat.and_one_is_mod, Nat.bit_mod_two]

/-- Complemented XOR of two bias bits, matching `!(a ^^ b)` in `pPartnersShareChildStep`. -/
private theorem xor_bias_toNat (a b : Bool) : (a.toNat ^^^ b.toNat) ^^^ 1 = (!(a ^^ b)).toNat := by
  cases a <;> cases b <;> rfl

/-- Shared word-width and bit-bound hypotheses for the bias-XOR step in `c3Eqn` and `c3Br3`. -/
private theorem c3BiasBounds (fb sb : Bool) {w N : ℕ} (hw : N + 2 ≤ w) :
    Fits w (N + 2) ∧ fb.toNat ≤ 1 ∧ sb.toNat ≤ 1 ∧ (!(fb ^^ sb)).toNat ≤ 1 :=
  ⟨(fits_self w).of_le hw, Bool.toNat_le _, Bool.toNat_le _, Bool.toNat_le _⟩

open Reg in
/-- `rowPhi` of the row `Reg.argD`, with the indicators `kLa`, `kRa` of the arguments equal to
the first member, at the values `a`, `b`, into `o`. -/
private def phiCode (a b o : Fin 32) : Code .standard 32 := ram[
  kTa ← a ^^^ b; kT1 ← kLa &&& kTa; kT1 ← b ^^^ kT1; kT2 ← kRa &&& kTa; kT2 ← b ^^^ kT2;
  kT1 ← kT1 + kT1; kT1 ← kT1 + kT2; kT1 ← argD >>> kT1; o ← kT1 &&& kO ]

private theorem exec_phiCode {w t : ℕ} {r : GateRow} {A B : Bool} (a b o : Fin 32) (z : Data 32)
    (ha : z.regs a = A.toNat) (hb : z.regs b = B.toNat) (htt : z.regs Reg.argD = r.tt)
    (hla : z.regs kLa = (decide (r.left = t + 2)).toNat)
    (hra : z.regs kRa = (decide (r.right = t + 2)).toNat) (hone : z.regs kO = 1)
    (hb₁ : b ≠ kTa) (hb₂ : b ≠ kT1) (hb₃ : b ≠ kT2) (hft : Fits w r.tt) (h4 : 4 ≤ w) :
    ∃ z', ExecWithin w (phiCode a b o) z z' 9 ∧ z'.mem = z.mem ∧
      z'.regs o = (rowPhi r t A B).toNat ∧
      ∀ i : Fin 32, i ≠ o → i ≠ kTa → i ≠ kT1 → i ≠ kT2 → z'.regs i = z.regs i := by
  have h15 : Fits w 15 := Fits.mono (by decide : 15 < 2 ^ 4) h4
  have hq0 : r.tt &&& 1 = (r.tt.testBit 0).toNat := by simpa using Nat.shiftRight_and_one r.tt 0
  have hb : ∀ k, Fits w (r.tt.testBit k).toNat := fun k =>
    h15.of_le ((Bool.toNat_le _).trans (by omega))
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  by_cases hl : r.left = t + 2 <;> by_cases hr : r.right = t + 2 <;> cases A <;> cases B <;>
    simp only [hl, hr, decide_true, decide_false, Bool.toNat_true,
      Bool.toNat_false] at hla hra ha hb <;>
    refine WP.exists_execWithin ?_ <;>
    unfold phiCode <;>
    wram_exec [ha, hb, htt, hla, hra, hone, hq0, Nat.shiftRight_and_one, Nat.shiftRight_zero,
      Nat.xor_self, Nat.zero_xor, Nat.xor_zero, Nat.and_self, Nat.and_zero, Nat.zero_and] <;>
    exact ⟨rfl, by wram_simp; simp [rowPhi, hl, hr, idx], fun i h₁ h₂ h₃ h₄ => by wram_simp⟩

open Reg in
/-- From the pair record `Reg.pairFst`, `Reg.pairSnd` and the arguments `Reg.tmp₁`, `Reg.tmp₂` of
the gate row: the constants, the members and their biases, the negated second bias, and the
indicators of the arguments equal to the first member. -/
private def c3Prep : Code .standard 32 := ram[
  kZ ← #0; kO ← #1; kF ← pairFst >>> kO; kFB ← pairFst &&& kO; kS ← pairSnd >>> kO;
  kSB ← pairSnd &&& kO; kNS ← kSB ^^^ kO; kTa ← #2; kTa ← kF + kTa;
  if tmp₁ = kTa then [ kLa ← #1 ] else [ kLa ← #0 ];
  if tmp₂ = kTa then [ kRa ← #1 ] else [ kRa ← #0 ] ]

private theorem exec_c3Prep {w N f s : ℕ} {fb sb : Bool} {r : GateRow} (z : Data 32)
    (h₁ : z.regs Reg.pairFst = 2 * f + fb.toNat) (h₂ : z.regs Reg.pairSnd = 2 * s + sb.toNat)
    (hl : z.regs Reg.tmp₁ = r.left) (hr : z.regs Reg.tmp₂ = r.right) (hf : f < N) (hs : s < N)
    (hw : N + 2 ≤ w) :
    ∃ z', ExecWithin w c3Prep z z' 15 ∧ z'.mem = z.mem ∧ z'.regs kZ = 0 ∧ z'.regs kO = 1 ∧
      z'.regs kF = f ∧ z'.regs kFB = fb.toNat ∧ z'.regs kS = s ∧ z'.regs kSB = sb.toNat ∧
      z'.regs kNS = (!sb).toNat ∧ z'.regs kLa = (decide (r.left = f + 2)).toNat ∧
      z'.regs kRa = (decide (r.right = f + 2)).toNat ∧
      ∀ i : Fin 32, 14 ≤ i.val → z'.regs i = z.regs i := by
  have hNw : Fits w (N + 2) := (fits_self w).of_le hw
  have hfb := Bool.toNat_le fb
  have hsb := Bool.toNat_le sb
  have hns := Bool.toNat_le (!sb)
  obtain ⟨z', he, h0, h1', hF, hFB, hS, hSB, hNS, hLa, hRa⟩ :
      ∃ z', ExecWithin w c3Prep z z' 15 ∧ z'.regs kZ = 0 ∧ z'.regs kO = 1 ∧
        z'.regs kF = f ∧ z'.regs kFB = fb.toNat ∧ z'.regs kS = s ∧ z'.regs kSB = sb.toNat ∧
        z'.regs kNS = (!sb).toNat ∧ z'.regs kLa = (decide (r.left = f + 2)).toNat ∧
        z'.regs kRa = (decide (r.right = f + 2)).toNat := by
    by_cases el : r.left = f + 2 <;> by_cases er : r.right = f + 2 <;>
      simp only [el, er, eq_self, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;>
      refine WP.exists_execWithin ?_ <;>
      unfold c3Prep <;>
      wram_exec [h₁, h₂, hl, hr, encodeBias_shiftRight_one, encodeBias_and_one,
        Bool.toNat_xor_one, el, er] <;>
      exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp⟩
  exact ⟨z', he, he.mem_eq (by decide), h0, h1', hF, hFB, hS, hSB, hNS, hLa, hRa,
    fun i hi => he.regs_eq (Code.preserves_of_writeEnd (by decide) hi)⟩

open Reg in
/-- Fix `Reg.passVar` to the literal `Reg.argB`, `Reg.argC` (`restrictCode`), then delete the gate
`Reg.argQ` as the constant `Reg.tmp₂` (`deleteGateCode`). -/
private def c3Tail : Code .standard 32 :=
  .seq restrictCode (.seq (ram[ passVar ← argQ; argB ← tmp₂; argC ← #0 ]) deleteGateCode)

private theorem exec_c3Tail {w b N E n xv la ln G c : ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hx : z.regs Reg.passVar = xv) (hla : z.regs Reg.argB = la)
    (hln : z.regs Reg.argC = ln) (hG : z.regs Reg.argQ = G) (hc : z.regs Reg.tmp₂ = c)
    (hxN : xv < N) (haN : la < N + 2) (hln1 : ln ≤ 1) (hGN : G < N) (hc1 : c ≤ 1) (h4 : 4 ≤ w)
    (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w c3Tail z y (74 * N + 28 * E + 14 * n + 20 * P.pairs.length + 156) ∧
      Stored ⟨b, N, E, n⟩ ((P.restrictAvoid N xv la ln).deleteGate N G c 0) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passVar →
        i ≠ Reg.passWord → i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD →
        y.regs i = z.regs i) ∧
      ∀ c', (c' < b ∨ b + 5 + 3 * N + E + n + 2 * P.pairs.length ≤ c') → y.mem c' = z.mem c' := by
  have haddrL : Fits w (Layout.phiAddr ⟨b, N, E, n⟩ 0) :=
    haddr.of_le (by dsimp only [Layout.phiAddr]; omega)
  refine WP.exists_execWithin ?_
  unfold c3Tail
  wram_call (exec_restrictCode_of_codeOK (L := ⟨b, N, E, n⟩) z hb hN hE hn hx hla hln hxN haN hln1
      h4 hw haddr hI hP)
    with x₁ ⟨I₁, r₁, f₁⟩
  dsimp only [Set.EqOn, Layout.pairAddr, Nat.add_zero] at r₁ f₁
  have hP₁ := hP.restrictAvoid hxN haN hln1
  have h0 : Fits w 0 := fits_zero w
  wram_exec * [h0]
  wram_call (exec_deleteGateCode_of_codeOK (L := ⟨b, N, E, n⟩) (la := c) (ln := 0))
      [haddrL, I₁, hP₁]
    with y ⟨Iy, ry, my⟩
  dsimp only [Layout.phiAddr, Nat.add_zero] at my
  exact ⟨by omega, Iy, fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => by
    rw [ry i hi h₁ h₂ h₄ h₅ h₆ h₈]; wram_simp *
    exact r₁ ⟨hi, by simp [restrictChanged, h₁, h₂, h₄, h₅, h₆, h₈]⟩, by mem_frame⟩

open Reg in
/-- A member `m` fixed to its bias `mb`: the constant `kV1` into `Reg.tmp₂` and the literal of
`m` into `Reg.passVar`, `Reg.argB`, `Reg.argC`. -/
private def c3Fix (m mb : Fin 32) : Code .standard 32 :=
  ram[ tmp₂ ← kV1; passVar ← m; argB ← mb; argC ← kZ ]

/-- Postcondition shared by the Case 3 branch specifications: `Stored` image, preserved layout
registers, and memory frame outside `[L.base, L.pairAddr k 0)`. -/
private abbrev C3Post (L : Layout) (P' : PackedState) (k : ℕ) (mem₀ : ℕ → ℕ) (y : Data 32) : Prop :=
  Stored L P' y.mem ∧ y.regs Reg.base = L.base ∧ y.regs Reg.argN = L.N ∧ y.regs Reg.numE = L.E ∧
    y.regs Reg.numIn = L.n ∧ ∀ c, (c < L.base ∨ L.pairAddr k 0 ≤ c) → y.mem c = mem₀ c

/-- Shared execution of `c3Br1` (`kF, kFB`) and `c3Br2` (`kS, kSB`): evaluate `rowPhi r f fb sb`,
fix member `m` to its bias `mb`, and run `c3Tail`. -/
private theorem exec_c3FixBranch {w b N E n G f M : ℕ} {fb sb MB : Bool} {r : GateRow}
    {P : PackedState} {mem₀ : ℕ → ℕ} (m mb : Fin 32)
    (hmb : m = kF ∧ mb = kFB ∨ m = kS ∧ mb = kSB) (z : Data 32)
    (hmem : z.mem = mem₀) (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N)
    (hE : z.regs Reg.numE = E) (hn : z.regs Reg.numIn = n) (hG : z.regs Reg.argQ = G)
    (hD : z.regs Reg.argD = r.tt) (hZ : z.regs kZ = 0) (hO : z.regs kO = 1)
    (hFB : z.regs kFB = fb.toNat) (hSB : z.regs kSB = sb.toNat)
    (hLa : z.regs kLa = (decide (r.left = f + 2)).toNat)
    (hRa : z.regs kRa = (decide (r.right = f + 2)).toNat)
    (hm : z.regs m = M) (hmb_r : z.regs mb = MB.toNat)
    (hMN : M < N) (hGN : G < N) (hft : Fits w r.tt) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P mem₀) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (.seq (phiCode kFB kSB kV1) (.seq (c3Fix m mb) c3Tail)) z y
        (74 * N + 28 * E + 14 * n + 20 * P.pairs.length + 169) ∧
      C3Post ⟨b, N, E, n⟩
        ((P.restrictAvoid N M MB.toNat 0).deleteGate N G (rowPhi r f fb sb).toNat 0)
        P.pairs.length mem₀ y := by
  subst hmem
  have hMB : MB.toNat < N + 2 := (Bool.toNat_le _).trans_lt (by omega)
  have hrc : (rowPhi r f fb sb).toNat ≤ 1 := Bool.toNat_le _
  refine WP.exists_execWithin ?_
  wram_call (exec_phiCode (t := f) (r := r) (A := fb) (B := sb) kFB kSB kV1) [hft]
    with z₁ ⟨m₁, v₁, r₁⟩
  rcases hmb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
    wram_exec * [c3Fix]
    wram_call (exec_c3Tail (b := b) (N := N) (E := E) (n := n) (P := P) (xv := M)
        (la := MB.toNat) (ln := 0)) [hMN, hMB, hrc, haddr, hI, hP]
      with y ⟨Iy, ry, my⟩
    exact ⟨by omega, Iy, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      fun c hc => by
        dsimp only [Layout.pairAddr, Nat.add_zero] at hc
        mem_frame⟩)

/-- The three outcomes of `pPartnersShareChildStep` for the gate `Reg.argQ`: the constant into
`Reg.tmp₂` and the literal of the fixed member into `Reg.passVar`, `Reg.argB`, `Reg.argC`. -/
private def c3Br1 : Code .standard 32 :=
  .seq (phiCode kFB kSB kV1) (.seq (c3Fix kF kFB) c3Tail)

private def c3Br2 : Code .standard 32 :=
  .seq (phiCode kFB kSB kV1) (.seq (c3Fix kS kSB) c3Tail)

open Reg in
private def c3Br3 : Code .standard 32 :=
  .seq (phiCode kFB kNS kV1) (.seq (ram[ tmp₂ ← kV1; passVar ← kF; kT1 ← #2; argB ← kS + kT1;
    kT2 ← kFB ^^^ kSB; argC ← kT2 ^^^ kO ]) c3Tail)

open Reg in
/-- The gate child `G = Reg.argC`: its row, the pair data, and the decision of
`pPartnersShareChildStep`. -/
private def c3Gate : Code .standard 32 :=
  .seq (ram[ passVar ← argC; argQ ← argC ]) (.seq gateRowLoadCode (.seq c3Prep
    (.seq (phiCode kFB kZ kV1) (.seq (phiCode kFB kO kV2) (.branch (.eq kV1 kV2) c3Br1
      (.seq (phiCode kZ kSB kV1) (.seq (phiCode kO kSB kV2)
        (.branch (.eq kV1 kV2) c3Br2 c3Br3))))))))

open Reg in
/-- The equation child `Reg.argC = N + e`: fix the first member to the literal of the second and
delete `e` (`restrictCode`, `deleteConstraintCode`). -/
private def c3Eqn : Code .standard 32 :=
  .seq (ram[ tmp₁ ← argC; dA ← #1; passVar ← pairFst >>> dA; dB ← pairSnd >>> dA; dC ← #2;
    argB ← dB + dC; dB ← pairFst &&& dA; dC ← pairSnd &&& dA; dB ← dB ^^^ dC;
    argC ← dB ^^^ dA ]) (.seq restrictCode deleteConstraintCode)

open Reg in
/-- A pair was found: the first child of `p` (`childrenCode`), then `pPartnersShareChildStep` at
that child, for a gate (`c3Gate`) or an equation (`c3Eqn`). -/
private def c3Found : Code .standard 32 :=
  .seq childrenCode (.seq (ram[ dC ← argN + numE ])
    (.branch (.eq argC dC) keepCode (.branch (.lt argC argN) c3Gate c3Eqn)))

/-- The step `.partnersShareChild p` for the parameter `Reg.passVar`
(`exec_partnersShareChildCode`): the pair lookup of `p` (`pairLookupCode`) and, on a pair, the
first child of `p` (`childrenCode`); then `pPartnersShareChildStep` at that child, for a gate
(`c3Gate`) or an equation (`c3Eqn`). -/
def partnersShareChildCode : Code .standard 32 := pairLookupCode c3Found

/-- The time bound of `partnersShareChildCode` in the library's Word-RAM cost model, for `k` pair
records. -/
@[expose] def partnersShareChildTime (N E n k : ℕ) : ℕ :=
  8 * N * (12 * k + 32) + 61 * (N + E) + 102 * N + 28 * E + 14 * n + 20 * k + 320

private theorem exec_c3Eqn {w b N E n p e : ℕ} {pr : ZeroPair} {P : PackedState} {mem₀ : ℕ → ℕ}
    (z : Data 32) (hmem : z.mem = mem₀) (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N)
    (hE : z.regs Reg.numE = E) (hn : z.regs Reg.numIn = n) (hC : z.regs Reg.argC = N + e)
    (hpf : z.regs Reg.pairFst = (pairCode pr).1) (hps : z.regs Reg.pairSnd = (pairCode pr).2)
    (hfN : pr.fst < N) (hsN : pr.snd < N) (hmH : (.inr e : ℕ ⊕ ℕ) ∈ pGetChildren N E p P)
    (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddrR : Fits w (Layout.pairAddr ⟨b, N, E, n⟩ P.pairs.length 0))
    (haddrL : Fits w (Layout.phiAddr ⟨b, N, E, n⟩ 0))
    (hI : Stored ⟨b, N, E, n⟩ P mem₀) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w c3Eqn z y
        (deleteConstraintTime N E + 37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 103) ∧
      C3Post ⟨b, N, E, n⟩ (pPartnersShareChildStep N pr P (.inr e)) P.pairs.length mem₀ y := by
  subst hmem
  obtain ⟨hNw, hfb, hsb, hnx⟩ := c3BiasBounds pr.fstBias pr.sndBias hw
  have haddrR' : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length) := by
    simpa only [Layout.pairAddr, Nat.add_zero] using haddrR
  refine WP.exists_execWithin ?_
  wram_exec * [c3Eqn, pairCode, encodeBias_shiftRight_one, encodeBias_and_one, xor_bias_toNat]
  wram_call (exec_restrictCode_of_codeOK (L := ⟨b, N, E, n⟩)) [haddrR, hI, hP, hnx]
    with x₇ ⟨I₇, r₇, f₇⟩
  dsimp only [Set.EqOn, Layout.pairAddr, Nat.add_zero] at r₇ f₇
  have hP₇ := hP.restrictAvoid hfN (by omega : pr.snd + 2 < N + 2) hnx
  wram_call (exec_deleteConstraintCode_of_mem (L := ⟨b, N, E, n⟩) (hm := hmH))
      [haddrL, I₇, hP₇, show childCode N (.inr e) = N + e from rfl]
    with y ⟨Iy, _, ry, my⟩
  dsimp only [Layout.phiAddr, Nat.add_zero] at my
  exact ⟨by omega, Iy, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    fun c hc => by
      dsimp only [Layout.pairAddr, Nat.add_zero] at hc
      mem_frame⟩

private theorem exec_c3Gate {w b N E n G : ℕ} {pr : ZeroPair} {P : PackedState} {mem₀ : ℕ → ℕ}
    (z : Data 32) (hmem : z.mem = mem₀) (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N)
    (hE : z.regs Reg.numE = E) (hn : z.regs Reg.numIn = n) (hC : z.regs Reg.argC = G)
    (hpf : z.regs Reg.pairFst = (pairCode pr).1) (hps : z.regs Reg.pairSnd = (pairCode pr).2)
    (hfN : pr.fst < N) (hsN : pr.snd < N) (hGN : G < N) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (haddrG : Fits w (Layout.eqnAddr ⟨b, N, E, n⟩ 0))
    (haddrT : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P mem₀) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w c3Gate z y (74 * N + 28 * E + 14 * n + 20 * P.pairs.length + 240) ∧
      C3Post ⟨b, N, E, n⟩ (pPartnersShareChildStep N pr P (.inl G)) P.pairs.length mem₀ y := by
  subst hmem
  rcases pr with ⟨f, fb, s, sb⟩
  obtain ⟨r, hr⟩ : ∃ r, P.gateRows.getD G ⟨0, 0, 0⟩ = r := ⟨_, rfl⟩
  have hrow : RowLt N r := hr ▸ hP.rowLt_getD G
  have hft : Fits w r.tt := Fits.mono (w := 4) hrow.1 h4
  refine WP.exists_execWithin ?_
  wram_exec * [c3Gate]
  wram_call (exec_gateRowLoadCode (L := ⟨b, N, E, n⟩) (r := r))
      [haddrG, hI, hP.gateRows_length, hr, hrow]
    with x₇ ⟨m₇, t₇, l₇, r₇', -, k₇⟩
  wram_call (exec_c3Prep (N := N) (r := r) (f := f) (s := s) (fb := fb) (sb := sb))
      [show pairCode ⟨f, fb, s, sb⟩ = (2 * f + fb.toNat, 2 * s + sb.toNat) from rfl, hfN, hsN]
    with x₈ ⟨m₈, z₈, o₈, f₈, fb₈, s₈, sb₈, ns₈, la₈, ra₈, k₈⟩
  wram_call (exec_phiCode (t := f) (r := r) (A := fb) (B := false) kFB kZ kV1) [hft]
    with x₉ ⟨m₉, v₉, r₉⟩
  wram_call (exec_phiCode (t := f) (r := r) (A := fb) (B := true) kFB kO kV2) [hft]
    with x₁₀ ⟨m₁₀, v₁₀, r₁₀⟩
  by_cases hd₁ : rowPhi r f fb false = rowPhi r f fb true
  · wram_exec * [hd₁]
    unfold c3Br1
    wram_call (exec_c3FixBranch (b := b) (N := N) (E := E) (n := n) (G := G) (f := f) (M := f)
        (fb := fb) (sb := sb) (MB := fb) (r := r) (P := P) (mem₀ := z.mem) kF kFB (.inl ⟨rfl, rfl⟩))
        [show x₁₀.mem = z.mem by mem_frame, hfN, hGN, hft, haddrT, hI, hP] with y hy
    simp only [pPartnersShareChildStep, hr, hd₁, ↓reduceIte]
    exact ⟨by omega, hy⟩
  · have hne₁ : (rowPhi r f fb false).toNat ≠ (rowPhi r f fb true).toNat :=
      fun h => hd₁ (Bool.toNat_inj.1 h)
    wram_exec * [hne₁]
    wram_call (exec_phiCode (t := f) (r := r) (A := false) (B := sb) kZ kSB kV1) [hft]
      with x₁₁ ⟨m₁₁, v₁₁, r₁₁⟩
    wram_call (exec_phiCode (t := f) (r := r) (A := true) (B := sb) kO kSB kV2) [hft]
      with x₁₂ ⟨m₁₂, v₁₂, r₁₂⟩
    by_cases hd₂ : rowPhi r f false sb = rowPhi r f true sb
    · wram_exec * [hd₂]
      unfold c3Br2
      wram_call (exec_c3FixBranch (b := b) (N := N) (E := E) (n := n) (G := G) (f := f) (M := s)
          (fb := fb) (sb := sb) (MB := sb) (r := r) (P := P) (mem₀ := z.mem) kS kSB
          (.inr ⟨rfl, rfl⟩))
          [show x₁₂.mem = z.mem by mem_frame, hsN, hGN, hft, haddrT, hI, hP] with y hy
      simp only [pPartnersShareChildStep, hr, hd₁, hd₂, ↓reduceIte]
      exact ⟨by omega, hy⟩
    · have hne₂ : (rowPhi r f false sb).toNat ≠ (rowPhi r f true sb).toNat :=
        fun h => hd₂ (Bool.toNat_inj.1 h)
      wram_exec * [c3Br3, hne₂]
      wram_call (exec_phiCode (t := f) (r := r) (A := fb) (B := !sb) kFB kNS kV1) [hft]
        with x₁₃ ⟨m₁₃, v₁₃, r₁₃⟩
      obtain ⟨hNw, hfb1, hsb1, hnx⟩ := c3BiasBounds fb sb hw
      have hrc := Bool.toNat_le (rowPhi r f fb (!sb))
      wram_exec * [xor_bias_toNat]
      wram_call (exec_c3Tail (b := b) (N := N) (E := E) (n := n) (P := P))
          [hfN, hnx, hrc, haddrT, hI, hP]
        with y ⟨Iy, ry, my⟩
      simp only [pPartnersShareChildStep, hr, hd₁, hd₂, ↓reduceIte]
      exact ⟨by omega, Iy, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
        fun c hc => by
          dsimp only [Layout.pairAddr, Nat.add_zero] at hc
          mem_frame⟩

/-- **The step `.partnersShareChild p` on the memory image.** With the base address `L.base`, the
name bound `L.N`, the numbers `L.E` and `L.n` of equation words and parameter rows and a parameter
`p < L.N` in `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn` and `Reg.passVar`, for the image of `P`
at the layout `L` with `CodeOK L.N L.E L.n P` and `k` pair records, `partnersShareChildCode` turns
the image of `P` into the image of `pApplyStep L.N L.E P (.partnersShareChild p)` within
`partnersShareChildTime L.N L.E L.n k` instructions, at every width `w ≥ max 4 (L.N + 2)` at which
`8 L.N + 1` and `L.pairAddr k 1` fit. It keeps `Reg.base`, `Reg.argN`, `Reg.numE` and `Reg.numIn`,
and every cell below `L.base` or from `L.pairAddr k 0` on. -/
theorem exec_partnersShareChildCode {w p : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (hv : x.regs Reg.passVar = p) (hpN : p < L.N) (h4 : 4 ≤ w)
    (hw : L.N + 2 ≤ w) (h8 : Fits w (8 * L.N + 1))
    (haddr : Fits w (L.pairAddr P.pairs.length 1))
    (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w partnersShareChildCode x y
        (partnersShareChildTime L.N L.E L.n P.pairs.length) ∧
      Stored L (pApplyStep L.N L.E P (.partnersShareChild p)) y.mem ∧
      y.regs Reg.base = L.base ∧ y.regs Reg.argN = L.N ∧ y.regs Reg.numE = L.E ∧
        y.regs Reg.numIn = L.n ∧
      ∀ c, (c < L.base ∨ L.pairAddr P.pairs.length 0 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨haddrG, haddrL, haddrC, haddrR, hfNE⟩ := fits_layout_of_pairAddr haddr
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at haddr ⊢
  dsimp only at *
  apply exec_pairLookup_cases (L := ⟨b, N, E, n⟩) hb hN hE hn hv hpN h4 hw h8 haddr hI hP
  · intro x₃ hpf m₃ r₃
    have hpd : pApplyStep N E P (.partnersShareChild p) = P := by
      simp only [pApplyStep, pPartnersShareChild, hpf]
    exact ⟨by dsimp only [partnersShareChildTime]; omega, by rw [hpd, m₃]; exact hI,
      by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩
  · intro x₃ Q hQ8 _ hpf m₃ b₃ _ pf ps r₃
    dsimp only at hQ8 hpf
    change WP w c3Found x₃ _
    obtain ⟨hfN, hsN⟩ := pairCand_lt hpN hQ8
    unfold c3Found
    wram_call (exec_childrenCode_of_codeOK (L := ⟨b, N, E, n⟩)) [haddrC, hI, hP]
      with x₄ ⟨m₄, c₄, -, r₄⟩
    wram_exec * -split
    rcases hLp : pGetChildren N E p P with _ | ⟨H, L⟩
    · wram_exec * [hLp, List.map_nil, List.head?_nil, Option.getD_none]
      wram_call (exec_keepCode (w := w) _)
      have hpd : pApplyStep N E P (.partnersShareChild p) = P := by
        simp only [pApplyStep, pPartnersShareChild, hpf, hLp]
      exact ⟨by dsimp only [partnersShareChildTime]; omega,
        by rw [hpd]; convert hI using 1; mem_frame,
        by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩
    have hmH : H ∈ pGetChildren N E p P := by rw [hLp]; simp
    have hlH := childCode_lt hmH
    have hpd : pApplyStep N E P (.partnersShareChild p) =
        pPartnersShareChildStep N (pairCand p Q) P H := by
      simp only [pApplyStep, pPartnersShareChild, hpf, hLp]
    cases H with
    | inr e =>
      have hc₄ : x₄.regs Reg.argC = N + e := by
        simp only [c₄, hLp, List.map_cons, List.head?_cons, Option.getD_some]; rfl
      wram_exec * [hc₄, show N + e ≠ N + E by change N + e < N + E at hlH; omega,
        show ¬ N + e < N by omega]
      wram_call (exec_c3Eqn (b := b) (N := N) (E := E) (n := n) (p := p) (e := e)
          (pr := pairCand p Q) (P := P) (mem₀ := x.mem))
          [show x₄.mem = x.mem by mem_frame, hc₄, hfN, hsN, hmH, haddrR, haddrL, hI, hP]
        with y hy
      rw [hpd]
      exact ⟨by dsimp only [partnersShareChildTime, deleteConstraintTime, pDeleteEqnTime]; omega,
        hy⟩
    | inl G =>
      have hGN : G < N := lt_of_child_inl hmH
      have hc₄ : x₄.regs Reg.argC = G := by
        simp only [c₄, hLp, List.map_cons, List.head?_cons, Option.getD_some]; rfl
      have haddrT : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length) := haddr.of_le (by omega)
      wram_exec * [hc₄, show G ≠ N + E by omega]
      wram_call (exec_c3Gate (b := b) (N := N) (E := E) (n := n) (G := G)
          (pr := pairCand p Q) (P := P) (mem₀ := x.mem))
          [show x₄.mem = x.mem by mem_frame, hc₄, hfN, hsN, hGN, haddrG, haddrT, hI, hP]
        with y hy
      rw [hpd]
      exact ⟨by dsimp only [partnersShareChildTime]; omega, hy⟩

end Cslib.Algorithms.WordRAM.Refuter4n
