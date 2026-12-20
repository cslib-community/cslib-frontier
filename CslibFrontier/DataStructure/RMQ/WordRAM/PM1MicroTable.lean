/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.DataStructure.RMQ.PM1FourRussians
public meta import Lean.Elab.Tactic

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.GetD

/-!
# Word-RAM Register Layout, `±1` RMQ Index Memory, and Micro-Table Preprocessing

This module defines the 28-register Word-RAM layout (`Reg`) over `Cslib.WordRAM.Basis.standard`,
the batch `±1` RMQ input/output encodings (`PM1RMQInput`, `encodePM1Input`, `pm1BatchAnswers`),
the memory and register invariants (`PM1IndexMem`, `PM1Regs`, `pm1IndexSpace`), and the first
half of linear-time `±1` RMQ preprocessing (`pm1MicroPreprocCode`): computing block parameters,
padding the depth array, filling the floor-`log₂` table, and building the Four-Russians
micro-block lookup table.

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.Reg.zero`, `Reg.out`, `Reg.w0`: named
  register layout on `Fin 28` (`Reg` namespace).
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.decodeAnswer`: output answer decoder.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.PM1RMQInput`, `encodePM1Input`,
  `pm1BatchAnswers`: canonical batch `±1` RMQ input/output specification.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.PM1IndexMem`, `pm1IndexSpace`, `pm1StBase`,
  `PM1Regs`: memory layout and register invariants for the Farach-Colton–Bender `±1` RMQ index.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1MicroPreprocCode`: `O(m)` Word-RAM
  preprocessing for block parameters, padded depth copy, `log₂` table, and micro-block table.

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1IndexSpace_le`: linear workspace
  bound `pm1IndexSpace m ≤ 10 * m + 1`.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1MicroPreprocCode_spec`: `83 * m + 43`
  instruction execution certificate for the first four preprocessing phases.

## Implementation notes

* All Word-RAM modules in this hierarchy share the same 28-register ABI (`0..17` persistent
  constants, base pointers, and metadata; `18..27` scratch/argument registers `w0..w9`).
* Shared arithmetic bounds (`microIdx_lt`, `microEntry_lt`, `macroTable_lt_paddedLen`,
  `pm1StBase_add_table_eq`) and register-frame helpers (`init_mem_of_pos`, `regs_set_of_lt18`,
  `regs_set_of_ge15`, `PM1Regs.of_eq_lt12`) are factored here to eliminate duplicated inline
  arithmetic across preprocessing, query, LCA, and RMQ proofs.
-/

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM Cslib.DataStructure.RMQ

/-! ### Register layout (`Fin 28`) -/

namespace Reg

/-- Constant `0`. -/
abbrev zero : Fin 28 := 0
/-- Constant `1`. -/
abbrev one : Fin 28 := 1
/-- Constant `2`. -/
abbrev two : Fin 28 := 2
/-- Length `m` of the `±1` array (`m ≥ 1`). -/
abbrev mLen : Fin 28 := 3
/-- Micro-block size `b = blockSize m`. -/
abbrev blkSize : Fin 28 := 4
/-- Squared block size `b * b`. -/
abbrev blkSq : Fin 28 := 5
/-- Number of blocks `numBlocks m`. -/
abbrev numBlk : Fin 28 := 6
/-- Base address of the padded `±1` depth array `padD[0 .. paddedLen m - 1]`. -/
abbrev padBase : Fin 28 := 7
/-- Base address of the precomputed floor-log₂ table `log2Tab[0 .. numBlocks m]`. -/
abbrev logBase : Fin 28 := 8
/-- Base address of the Four-Russians micro-block table `microTab`. -/
abbrev microBase : Fin 28 := 9
/-- Base address of the block type masks `blockType[0 .. numBlocks m - 1]`. -/
abbrev typeBase : Fin 28 := 10
/-- Base address of the macro sparse table `st[0 .. (maxLog m + 1) * numBlocks m - 1]`. -/
abbrev stBase : Fin 28 := 11
/-- Number of vertices / array elements `n` in LCA and general RMQ programs. -/
abbrev nVerts : Fin 28 := 12
/-- Base address of the Euler tour array `tour[0 .. 2n - 2]`. -/
abbrev tourBase : Fin 28 := 13
/-- Base address of the first-occurrence array `firstOcc[0 .. n - 1]`. -/
abbrev firstBase : Fin 28 := 14
/-- Base address of the query-pair array `queries[0 .. 2q - 1]`. -/
abbrev qBase : Fin 28 := 15
/-- Number of queries `q`. -/
abbrev qCount : Fin 28 := 16
/-- Address of the length-prefixed output list returned by `halt out`. -/
abbrev out : Fin 28 := 17
/-- Working / argument register `w0`. -/
abbrev w0 : Fin 28 := 18
/-- Working / argument register `w1`. -/
abbrev w1 : Fin 28 := 19
/-- Working / return-value register `w2`. -/
abbrev w2 : Fin 28 := 20
/-- Scratch register `w3`. -/
abbrev w3 : Fin 28 := 21
/-- Scratch register `w4`. -/
abbrev w4 : Fin 28 := 22
/-- Scratch register `w5`. -/
abbrev w5 : Fin 28 := 23
/-- Scratch register `w6`. -/
abbrev w6 : Fin 28 := 24
/-- Scratch register `w7`. -/
abbrev w7 : Fin 28 := 25
/-- Scratch register `w8`. -/
abbrev w8 : Fin 28 := 26
/-- Scratch register `w9`. -/
abbrev w9 : Fin 28 := 27

end Reg

open Reg

/-! ### Reflected Pure-`ℕ` Farkas Linear Arithmetic & `Fits` Certificates -/

namespace NatLin

/-- Reflected `ℕ` linear expression over an atom table `vs`. -/
inductive LinExpr where
  /-- Natural-number constant. -/
  | const (n : ℕ)
  /-- Index into the atom table `vs`. -/
  | var (i : ℕ)
  /-- Sum of two linear expressions. -/
  | add (a b : LinExpr)
  /-- Left scalar multiplication by a numeral. -/
  | mulL (c : ℕ) (a : LinExpr)
  /-- Right scalar multiplication by a numeral. -/
  | mulR (a : LinExpr) (c : ℕ)

/-- Direct evaluation of `LinExpr` against `vs` (definitionally equal to the source `ℕ` term). -/
@[expose] noncomputable def LinExpr.eval (vs : List ℕ) : LinExpr → ℕ
  | .const n => n
  | .var i => vs.getD i 0
  | .add a b => a.eval vs + b.eval vs
  | .mulL c a => c * a.eval vs
  | .mulR a c => a.eval vs * c

/-- Inner product of coefficient vector `cs` and atom table `vs`. -/
@[expose] noncomputable def evalVec : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | c :: cs, v :: vs' => c * v + evalVec cs vs'

/-- Evaluate affine form `(constCoeff, varCoeffs)` against `vs`. -/
@[expose] noncomputable def evalLin (vs : List ℕ) (p : ℕ × List ℕ) : ℕ :=
  p.1 + evalVec p.2 vs

/-- Coordinatewise addition of coefficient vectors. -/
@[expose] noncomputable def vecAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

/-- Scalar multiplication of a coefficient vector. -/
@[expose] noncomputable def vecScale (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (k * x) :: vecScale k xs

/-- Unit vector with `c` at index `i`. -/
@[expose] noncomputable def vecUnit : ℕ → ℕ → List ℕ
  | 0, c => [c]
  | i + 1, c => 0 :: vecUnit i c

/-- Boolean coordinatewise `≤` check between coefficient vectors. -/
@[expose] noncomputable def vecLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | x :: xs, [] => decide (x = 0) && vecLe xs []
  | x :: xs, y :: ys => decide (x ≤ y) && vecLe xs ys

/-- Add two affine forms. -/
@[expose] noncomputable def linAdd (p q : ℕ × List ℕ) : ℕ × List ℕ :=
  (p.1 + q.1, vecAdd p.2 q.2)

/-- Scale an affine form by `k`. -/
@[expose] noncomputable def linScale (k : ℕ) (p : ℕ × List ℕ) : ℕ × List ℕ :=
  (k * p.1, vecScale k p.2)

/-- Normalize a `LinExpr` to its affine coefficient form `(const, coeffs)`. -/
@[expose] noncomputable def LinExpr.toLin : LinExpr → ℕ × List ℕ
  | .const n => (n, [])
  | .var i => (0, vecUnit i 1)
  | .add a b => linAdd a.toLin b.toLin
  | .mulL c a => linScale c a.toLin
  | .mulR a c => linScale c a.toLin

private theorem evalVec_vecAdd (vs xs ys : List ℕ) :
    evalVec (vecAdd xs ys) vs = evalVec xs vs + evalVec ys vs := by
  induction xs generalizing vs ys with
  | nil => simp [vecAdd, evalVec]
  | cons x xs ih =>
    cases ys <;> cases vs <;>
      simp [vecAdd, evalVec, ih, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm]

private theorem evalVec_vecScale (vs : List ℕ) (k : ℕ) (xs : List ℕ) :
    evalVec (vecScale k xs) vs = k * evalVec xs vs := by
  induction xs generalizing vs with
  | nil => simp [vecScale, evalVec]
  | cons x xs ih => cases vs <;> simp [vecScale, evalVec, ih, Nat.mul_add, Nat.mul_assoc]

private theorem evalVec_vecUnit (vs : List ℕ) (i c : ℕ) :
    evalVec (vecUnit i c) vs = c * vs.getD i 0 := by
  induction i generalizing vs with
  | zero => cases vs <;> simp [vecUnit, evalVec]
  | succ i ih => cases vs <;> simp [vecUnit, evalVec, ih]

private theorem evalVec_le_of_vecLe {vs xs ys : List ℕ} (h : vecLe xs ys = true) :
    evalVec xs vs ≤ evalVec ys vs := by
  induction xs generalizing vs ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [vecLe, Bool.and_eq_true, decide_eq_true_eq] at h
      cases vs with
      | nil => exact Nat.zero_le _
      | cons v vs =>
        simp only [evalVec, h.1, Nat.zero_mul, Nat.zero_add]
        exact ih h.2
    | cons y ys =>
      simp only [vecLe, Bool.and_eq_true, decide_eq_true_eq] at h
      cases vs with
      | nil => exact Nat.zero_le _
      | cons v vs => exact Nat.add_le_add (Nat.mul_le_mul_right v h.1) (ih h.2)

private theorem LinExpr.eval_eq_evalLin (vs : List ℕ) (e : LinExpr) :
    e.eval vs = evalLin vs e.toLin := by
  induction e with
  | const n => simp [LinExpr.eval, LinExpr.toLin, evalLin, evalVec]
  | var i => simp [LinExpr.eval, LinExpr.toLin, evalLin, evalVec_vecUnit]
  | add a b iha ihb =>
    simp [LinExpr.eval, LinExpr.toLin, linAdd, evalLin, evalVec_vecAdd, iha, ihb,
      Nat.add_assoc, Nat.add_left_comm]
  | mulL c a ih =>
    simp [LinExpr.eval, LinExpr.toLin, linScale, evalLin, evalVec_vecScale, ih, Nat.mul_add]
  | mulR a c ih =>
    simp [LinExpr.eval, LinExpr.toLin, linScale, evalLin, evalVec_vecScale, ih,
      Nat.mul_comm _ c, Nat.mul_add]

/-- Conjunction of weighted `≤` hypotheses over `vs`. -/
@[expose] def HypLe (vs : List ℕ) : List (ℕ × LinExpr × LinExpr) → Prop
  | [] => True
  | (_, l, r) :: hs => l.eval vs ≤ r.eval vs ∧ HypLe vs hs

/-- Weighted sum of left-hand sides of `hs`. -/
@[expose] noncomputable def hypsSumL : List (ℕ × LinExpr × LinExpr) → ℕ × List ℕ
  | [] => (0, [])
  | (w, l, _) :: hs => linAdd (linScale w l.toLin) (hypsSumL hs)

/-- Weighted sum of right-hand sides of `hs`. -/
@[expose] noncomputable def hypsSumR : List (ℕ × LinExpr × LinExpr) → ℕ × List ℕ
  | [] => (0, [])
  | (w, _, r) :: hs => linAdd (linScale w r.toLin) (hypsSumR hs)

private theorem hypsSum_le {vs : List ℕ} {hs : List (ℕ × LinExpr × LinExpr)} (h : HypLe vs hs) :
    evalLin vs (hypsSumL hs) ≤ evalLin vs (hypsSumR hs) := by
  induction hs with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    rcases hd with ⟨w, l, r⟩
    rcases h with ⟨hlr, htl⟩
    simp only [hypsSumL, hypsSumR, linAdd, linScale, evalLin, evalVec_vecAdd, evalVec_vecScale]
    have h1 : w * l.toLin.1 + w * evalVec l.toLin.2 vs ≤
        w * r.toLin.1 + w * evalVec r.toLin.2 vs := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← evalLin, ← evalLin, ← LinExpr.eval_eq_evalLin,
        ← LinExpr.eval_eq_evalLin]
      exact Nat.mul_le_mul_left w hlr
    have h2 := ih htl
    simp only [evalLin] at h2
    simpa only [Nat.add_assoc, Nat.add_left_comm] using Nat.add_le_add h1 h2

/-- Decidable certificate check: `s > 0` and `s * lhs + ∑ w_i * r_i ≤ s * rhs + ∑ w_i * l_i`. -/
@[expose] noncomputable def checkLinLe (s : ℕ) (lhs rhs : LinExpr)
    (hs : List (ℕ × LinExpr × LinExpr)) : Bool :=
  let L := linAdd (linScale s lhs.toLin) (hypsSumR hs)
  let R := linAdd (linScale s rhs.toLin) (hypsSumL hs)
  decide (0 < s) && decide (L.1 ≤ R.1) && vecLe L.2 R.2

/-- Soundness of a reflected Farkas `≤` certificate over `ℕ`. -/
theorem prove_le {vs : List ℕ} {s : ℕ} {lhs rhs : LinExpr} {hs : List (ℕ × LinExpr × LinExpr)}
    (hhyps : HypLe vs hs) (hchk : checkLinLe s lhs rhs hs = true) :
    lhs.eval vs ≤ rhs.eval vs := by
  simp only [checkLinLe, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hs_pos, hc⟩, hv⟩
  have hL : evalLin vs (linAdd (linScale s lhs.toLin) (hypsSumR hs)) ≤
      evalLin vs (linAdd (linScale s rhs.toLin) (hypsSumL hs)) :=
    Nat.add_le_add hc (evalVec_le_of_vecLe hv)
  have hS := hypsSum_le hhyps
  simp only [linAdd, linScale, evalLin, evalVec_vecAdd, evalVec_vecScale] at hL hS
  have hcomb : s * lhs.toLin.1 + s * evalVec lhs.toLin.2 vs +
      ((hypsSumR hs).1 + evalVec (hypsSumR hs).2 vs) ≤
      s * rhs.toLin.1 + s * evalVec rhs.toLin.2 vs +
      ((hypsSumR hs).1 + evalVec (hypsSumR hs).2 vs) :=
    Nat.le_trans (by simpa only [Nat.add_assoc, Nat.add_left_comm] using hL)
      (Nat.add_le_add_left hS _)
  have hmul : s * (lhs.toLin.1 + evalVec lhs.toLin.2 vs) ≤
      s * (rhs.toLin.1 + evalVec rhs.toLin.2 vs) := by
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.le_of_add_le_add_right hcomb
  rw [LinExpr.eval_eq_evalLin, LinExpr.eval_eq_evalLin]
  exact Nat.le_of_mul_le_mul_left hmul hs_pos

/-- Soundness of a reflected `Fits w` certificate derived from `hf : Fits w (rhs.eval vs)`. -/
theorem prove_fits {w : ℕ} {vs : List ℕ} {s : ℕ} {lhs rhs : LinExpr}
    {hs : List (ℕ × LinExpr × LinExpr)}
    (hf : Fits w (rhs.eval vs)) (hhyps : HypLe vs hs) (hchk : checkLinLe s lhs rhs hs = true) :
    Fits w (lhs.eval vs) :=
  hf.of_le (prove_le hhyps hchk)

/-- Soundness of a reflected Farkas contradiction certificate (`1 ≤ 0`). -/
theorem prove_false {vs : List ℕ} {s : ℕ} {hs : List (ℕ × LinExpr × LinExpr)}
    (hhyps : HypLe vs hs) (hchk : checkLinLe s (.const 1) (.const 0) hs = true) :
    False :=
  Nat.not_succ_le_zero 0 (prove_le hhyps hchk)

/-- Dominance peel for `Fits w (a - b)`. -/
theorem fits_sub {w a b : ℕ} (h : Fits w a) : Fits w (a - b) := h.of_le (Nat.sub_le a b)

/-- Dominance peel for `Fits w (a / b)`. -/
theorem fits_div {w a b : ℕ} (h : Fits w a) : Fits w (a / b) := h.of_le (Nat.div_le_self a b)

/-- Dominance peel for `Fits w (a % b)`. -/
theorem fits_mod {w a b : ℕ} (h : Fits w a) : Fits w (a % b) := h.of_le (Nat.mod_le a b)

/-- Left dominance peel for `Fits w (a &&& b)`. -/
theorem fits_and_l {w a b : ℕ} (h : Fits w a) : Fits w (a &&& b) := h.of_le Nat.and_le_left

/-- Right dominance peel for `Fits w (a &&& b)`. -/
theorem fits_and_r {w a b : ℕ} (h : Fits w b) : Fits w (a &&& b) := h.of_le Nat.and_le_right

/-- Dominance peel for `Fits w (a >>> b)`. -/
theorem fits_shr {w a b : ℕ} (h : Fits w a) : Fits w (a >>> b) :=
  h.of_le (Nat.shiftRight_le a b)

/-- Unconditional `ℕ` subtraction upper-bound fact `a ≤ a - b + b`. -/
theorem nat_le_sub_add (a b : ℕ) : a ≤ a - b + b :=
  Nat.sub_le_iff_le_add.mp (Nat.le_refl (a - b))

/-- Exact `ℕ` subtraction lower-bound fact `a - b + b ≤ a` when `b ≤ a`. -/
theorem nat_sub_add_le {a b : ℕ} (h : b ≤ a) : a - b + b ≤ a :=
  Nat.le_of_eq (Nat.sub_add_cancel h)

end NatLin

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

end

public meta section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.NatLin

open Lean Meta Elab Tactic

@[nospecialize]
private partial def foldRange {α : Type} (i n : Nat) (s : α) (f : Nat → α → α) : α :=
  if i < n then foldRange (i + 1) n (f i s) f else s

@[nospecialize]
private partial def findRange (i n : Nat) (f : Nat → Bool) : Option Nat :=
  if i < n then if f i then some i else findRange (i + 1) n f else none

@[nospecialize]
private partial def foldRangeM {α : Type} (i n : Nat) (s : α)
    (f : Nat → α → MetaM α) : MetaM α := do
  if i < n then foldRangeM (i + 1) n (← f i s) f else return s

private abbrev Q := Int × Nat

private def qNorm (n d : Int) : Q :=
  if d == 0 then (0, 1)
  else
    let (n, d) := if d < 0 then (-n, (-d).toNat) else (n, d.toNat)
    let g := Nat.gcd n.natAbs d
    if g == 0 then (0, 1) else (n / (g : Int), d / g)

private def qSub (a b : Q) : Q :=
  qNorm (a.1 * (b.2 : Int) - b.1 * (a.2 : Int)) ((a.2 : Int) * (b.2 : Int))

private def qMul (a b : Q) : Q :=
  qNorm (a.1 * b.1) ((a.2 : Int) * (b.2 : Int))

private def qDiv (a b : Q) : Q :=
  qNorm (a.1 * (b.2 : Int)) ((a.2 : Int) * b.1)

private partial def simplexLoop (dim nVars nCols : Nat) :
    Nat → Array (Array Q) → Array Nat → Option (Array (Array Q) × Array Nat)
  | 0, tab, basis => some (tab, basis)
  | iter + 1, tab, basis =>
    let objRow := tab[dim]!
    match findRange 0 nVars (fun c => objRow[c]!.1 < 0) with
    | none => some (tab, basis)
    | some enter =>
      let leave? := foldRange 0 dim (none : Option (Nat × Q)) fun r acc =>
        let rr := tab[r]!
        let a := rr[enter]!
        if a.1 > 0 then
          let ratio := qDiv rr[nVars]! a
          match acc with
          | none => some (r, ratio)
          | some (lr, br) =>
            let lt := ratio.1 * (br.2 : Int) < br.1 * (ratio.2 : Int)
            let eq := ratio.1 == br.1 && ratio.2 == br.2
            if lt || (eq && basis[r]! < basis[lr]!) then some (r, ratio) else acc
        else acc
      match leave? with
      | none => none
      | some (leave, _) =>
        let rawPiv := tab[leave]!
        let piv := rawPiv[enter]!
        let pivRow := foldRange 0 nCols rawPiv fun c r => r.set! c (qDiv r[c]! piv)
        let tab1 := tab.set! leave pivRow
        let tab2 := foldRange 0 (dim + 1) tab1 fun r t =>
          if r == leave then t
          else
            let row := t[r]!
            let fac := row[enter]!
            if fac.1 == 0 then t
            else t.set! r (foldRange 0 nCols row fun c rw =>
              rw.set! c (qSub rw[c]! (qMul fac pivRow[c]!)))
        simplexLoop dim nVars nCols iter tab2 (basis.set! leave enter)

private def solveFarkas (dim : Nat) (g : Array Int) (hs : Array (Array Int)) :
    Option (Nat × Array (Nat × Nat)) :=
  if (findRange 0 dim (fun j => g[j]! < 0)).isNone then some (1, #[])
  else
    let m := hs.size
    match findRange 0 m (fun i =>
      let hi := hs[i]!
      (findRange 0 dim (fun j => g[j]! + hi[j]! < 0)).isNone) with
    | some i => some (1, #[(i, 1)])
    | none =>
      if m == 0 then none
      else
        let nArt := foldRange 0 dim 0 fun j c => if g[j]! < 0 then c + 1 else c
        let nVars := m + dim + nArt
        let nCols := nVars + 1
        let zeroRow : Array Q := Array.replicate nCols (0, 1)
        let (tab0, basis0, _) := foldRange 0 dim
          (Array.replicate (dim + 1) zeroRow, Array.replicate dim 0, 0) fun j (tab, basis, art) =>
          if g[j]! ≥ 0 then
            let row := foldRange 0 m zeroRow fun i rw => rw.set! i (-(hs[i]!)[j]!, 1)
            let row := row.set! (m + j) (1, 1) |>.set! nVars (g[j]!, 1)
            (tab.set! j row, basis.set! j (m + j), art)
          else
            let row := foldRange 0 m zeroRow fun i rw => rw.set! i ((hs[i]!)[j]!, 1)
            let aCol := m + dim + art
            let row := row.set! (m + j) (-1, 1) |>.set! aCol (1, 1) |>.set! nVars (-g[j]!, 1)
            (tab.set! j row, basis.set! j aCol, art + 1)
        let obj0 := foldRange 0 nArt zeroRow fun k o => o.set! (m + dim + k) (1, 1)
        let obj := foldRange 0 dim obj0 fun j o =>
          if basis0[j]! ≥ m + dim then
            let rj := tab0[j]!
            foldRange 0 nCols o fun c o' => o'.set! c (qSub o'[c]! rj[c]!)
          else o
        match simplexLoop dim nVars nCols 120 (tab0.set! dim obj) basis0 with
        | none => none
        | some (tabF, basisF) =>
          if ((tabF[dim]!)[nVars]!).1 != 0 then none
          else
            let (wRat, lcmDen) := foldRange 0 dim ((#[] : Array (Nat × Q)), 1) fun r (wr, ld) =>
              let bv := basisF[r]!
              if bv < m then
                let val := (tabF[r]!)[nVars]!
                if val.1 > 0 then
                  let g := Nat.gcd ld val.2
                  (wr.push (bv, val), (ld / g) * val.2)
                else (wr, ld)
              else (wr, ld)
            let wNat := wRat.foldl (init := #[]) fun acc (idx, q) =>
              let w := q.1.toNat * (lcmDen / q.2)
              if w > 0 then acc.push (idx, w) else acc
            some (lcmDen, wNat)

private instance : Inhabited LinExpr := ⟨.const 0⟩

private def linSucc (e : LinExpr) : LinExpr := .add e (.const 1)

private def internAtom (ref : IO.Ref (Array Expr)) (e : Expr) : MetaM Nat := do
  let atoms ← ref.get
  match findRange 0 atoms.size (fun i => atoms[i]! == e) with
  | some i => return i
  | none =>
    ref.set (atoms.push e)
    return atoms.size

private partial def reflectNat (ref : IO.Ref (Array Expr)) (e : Expr) : MetaM LinExpr := do
  let e := e.cleanupAnnotations
  if let some n := e.nat? then return .const n
  match e.getAppFnArgs with
  | (``Nat.zero, #[]) => return .const 0
  | (``Nat.succ, #[a]) => return linSucc (← reflectNat ref a)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) =>
    return .add (← reflectNat ref a) (← reflectNat ref b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) =>
    if let some c := a.nat? then return .mulL c (← reflectNat ref b)
    if let some c := b.nat? then return .mulR (← reflectNat ref a) c
    return .var (← internAtom ref e)
  | _ =>
    if !e.hasFVar && !e.hasMVar then
      let ew ← whnf e
      if let some n := ew.nat? <|> ew.rawNatLit? then return .const n
    return .var (← internAtom ref e)

private partial def linExprToIntVec (dim : Nat) (e : LinExpr) : Array Int :=
  let rec go (scale : Int) (e : LinExpr) (v : Array Int) : Array Int :=
    match e with
    | .const n => v.set! 0 (v[0]! + scale * (n : Int))
    | .var i => if i + 1 < dim then v.set! (i + 1) (v[i + 1]! + scale) else v
    | .add a b => go scale b (go scale a v)
    | .mulL c a => go (scale * (c : Int)) a v
    | .mulR a c => go (scale * (c : Int)) a v
  go 1 e (Array.replicate dim (0 : Int))

private def mkLinExprExpr : LinExpr → Expr
  | .const n => mkApp (.const ``LinExpr.const []) (mkNatLit n)
  | .var i => mkApp (.const ``LinExpr.var []) (mkNatLit i)
  | .add a b => mkApp2 (.const ``LinExpr.add []) (mkLinExprExpr a) (mkLinExprExpr b)
  | .mulL c a => mkApp2 (.const ``LinExpr.mulL []) (mkNatLit c) (mkLinExprExpr a)
  | .mulR a c => mkApp2 (.const ``LinExpr.mulR []) (mkLinExprExpr a) (mkNatLit c)

private def remapLinExpr (f : Nat → Nat) : LinExpr → LinExpr
  | .const n => .const n
  | .var i => .var (f i)
  | .add a b => .add (remapLinExpr f a) (remapLinExpr f b)
  | .mulL c a => .mulL c (remapLinExpr f a)
  | .mulR a c => .mulR (remapLinExpr f a) c

private def collectVars : LinExpr → Array Nat → Array Nat
  | .const _, acc => acc
  | .var i, acc => if acc.contains i then acc else acc.push i
  | .add a b, acc => collectVars b (collectVars a acc)
  | .mulL _ a, acc => collectVars a acc
  | .mulR a _, acc => collectVars a acc

private abbrev NatHyp := LinExpr × LinExpr × Expr
private abbrev SubAtom := Expr × Expr × LinExpr × LinExpr × LinExpr
private abbrev HarvestAcc := Array NatHyp × Array (Expr × Expr × Expr) × Array NatHyp

private def isNatType (ty : Expr) : Bool := ty.cleanupAnnotations.isConstOf ``Nat

private partial def harvestHyp (ref : IO.Ref (Array Expr)) (ty prf : Expr) (depth : Nat)
    (acc : HarvestAcc) : MetaM HarvestAcc := do
  if depth > 3 then return acc
  let (hyps, fits, nes) := acc
  match ty.cleanupAnnotations.getAppFnArgs with
  | (``And, #[p, q]) =>
    let acc1 ← harvestHyp ref p (mkApp3 (.const ``And.left []) p q prf) (depth + 1) acc
    harvestHyp ref q (mkApp3 (.const ``And.right []) p q prf) (depth + 1) acc1
  | (``LE.le, #[α, _, a, b]) =>
    if isNatType α then return (hyps.push (← reflectNat ref a, ← reflectNat ref b, prf), fits, nes)
    return acc
  | (``LT.lt, #[α, _, a, b]) =>
    if isNatType α then
      return (hyps.push (linSucc (← reflectNat ref a), ← reflectNat ref b, prf), fits, nes)
    return acc
  | (``GE.ge, #[α, _, a, b]) =>
    if isNatType α then return (hyps.push (← reflectNat ref b, ← reflectNat ref a, prf), fits, nes)
    return acc
  | (``GT.gt, #[α, _, a, b]) =>
    if isNatType α then
      return (hyps.push (linSucc (← reflectNat ref b), ← reflectNat ref a, prf), fits, nes)
    return acc
  | (``Eq, #[α, a, b]) =>
    if isNatType α then
      let la ← reflectNat ref a
      let lb ← reflectNat ref b
      let p1 ← mkAppM ``Nat.le_of_eq #[prf]
      let p2 ← mkAppM ``Nat.le_of_eq #[← mkEqSymm prf]
      return (hyps.push (la, lb, p1) |>.push (lb, la, p2), fits, nes)
    return acc
  | (``Ne, #[α, a, b]) =>
    if isNatType α then return (hyps, fits, nes.push (← reflectNat ref a, ← reflectNat ref b, prf))
    return acc
  | (``Not, #[p]) =>
    match p.cleanupAnnotations.getAppFnArgs with
    | (``Eq, #[α, a, b]) =>
      if isNatType α then
        return (hyps, fits, nes.push (← reflectNat ref a, ← reflectNat ref b, prf))
      return acc
    | (``LT.lt, #[α, _, a, b]) =>
      if isNatType α then
        return (hyps.push (← reflectNat ref b, ← reflectNat ref a,
          ← mkAppM ``Nat.le_of_not_lt #[prf]), fits, nes)
      return acc
    | (``LE.le, #[α, _, a, b]) =>
      if isNatType α then
        return (hyps.push (linSucc (← reflectNat ref b), ← reflectNat ref a,
          ← mkAppM ``Nat.lt_of_not_le #[prf]), fits, nes)
      return acc
    | _ => return acc
  | (``Cslib.WordRAM.Fits, #[w, v]) =>
    let pow2 ← mkAppM ``HPow.hPow #[mkNatLit 2, w]
    return (hyps.push (linSucc (← reflectNat ref v), ← reflectNat ref pow2, prf),
      fits.push (w, v, prf), nes)
  | _ => return acc

private def addOneAtomFact (ref : IO.Ref (Array Expr)) (a : Expr)
    (st : Array NatHyp × Array SubAtom) : MetaM (Array NatHyp × Array SubAtom) := do
  let (hyps, subs) := st
  let a := a.cleanupAnnotations
  if let .proj ``Fin 0 x := a then
    if let (``Fin, #[n]) := (← inferType x).cleanupAnnotations.getAppFnArgs then
      let la ← reflectNat ref a
      let ln ← reflectNat ref n
      return (hyps.push (linSucc la, ln, mkApp2 (.const ``Fin.isLt []) n x), subs)
  match a.getAppFnArgs with
  | (``HSub.hSub, #[_, _, _, _, x, y]) | (``Nat.sub, #[x, y]) =>
    let la ← reflectNat ref a; let lx ← reflectNat ref x; let ly ← reflectNat ref y
    return (hyps.push (la, lx, mkApp2 (.const ``Nat.sub_le []) x y)
      |>.push (lx, .add la ly, mkApp2 (.const ``nat_le_sub_add []) x y),
      subs.push (x, y, la, lx, ly))
  | (``HDiv.hDiv, #[_, _, _, _, x, y]) =>
    let la ← reflectNat ref a; let lx ← reflectNat ref x
    let hyps := hyps.push (la, lx, mkApp2 (.const ``Nat.div_le_self []) x y)
    if let some k := y.nat? then
      if k > 0 then
        return (hyps.push (.mulL k la, lx, mkApp2 (.const ``Nat.mul_div_le []) x y), subs)
    return (hyps, subs)
  | (``HMod.hMod, #[_, _, _, _, x, y]) =>
    return (hyps.push (← reflectNat ref a, ← reflectNat ref x,
      mkApp2 (.const ``Nat.mod_le []) x y), subs)
  | (``HShiftRight.hShiftRight, #[_, _, _, _, x, y]) =>
    return (hyps.push (← reflectNat ref a, ← reflectNat ref x,
      mkApp2 (.const ``Nat.shiftRight_le []) x y), subs)
  | (``HAnd.hAnd, #[_, _, _, _, x, y]) =>
    let la ← reflectNat ref a; let lx ← reflectNat ref x; let ly ← reflectNat ref y
    return (hyps.push (la, lx, mkApp2 (.const ``Nat.and_le_left []) x y)
      |>.push (la, ly, mkApp2 (.const ``Nat.and_le_right []) x y), subs)
  | (``HPow.hPow, #[_, _, _, _, base, exp]) =>
    if base.nat? == some 2 then
      return (hyps.push (.const 1, ← reflectNat ref a, mkApp (.const ``Nat.two_pow_pos []) exp),
        subs)
    return st
  | (``Fin.val, #[n, x]) =>
    let la ← reflectNat ref a; let ln ← reflectNat ref n
    return (hyps.push (linSucc la, ln, mkApp2 (.const ``Fin.isLt []) n x), subs)
  | _ => return st

private def mkRflTrue : Expr :=
  mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])

private def buildLeCert (atoms : Array Expr) (hyps : Array NatHyp) (lhs rhs : LinExpr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let dim := atoms.size + 1
  let lhsV := linExprToIntVec dim lhs
  let rhsV := linExprToIntVec dim rhs
  let g := foldRange 0 dim (Array.replicate dim (0 : Int)) fun j v => v.set! j (rhsV[j]! - lhsV[j]!)
  let hVecs := foldRange 0 hyps.size (Array.mkEmpty hyps.size) fun i acc =>
    let (hl, hr, _) := hyps[i]!
    let lv := linExprToIntVec dim hl
    let rv := linExprToIntVec dim hr
    acc.push (foldRange 0 dim (Array.replicate dim (0 : Int)) fun j v => v.set! j (lv[j]! - rv[j]!))
  let some (s, used) := solveFarkas dim g hVecs | return none
  let usedVars := used.foldl (init := collectVars rhs (collectVars lhs #[])) fun acc (i, _) =>
    let (hl, hr, _) := hyps[i]!
    collectVars hr (collectVars hl acc)
  let remap (old : Nat) : Nat := (usedVars.findIdx? (· == old)).getD 0
  let natTy := .const ``Nat []
  let linTy := .const ``LinExpr []
  let vsExpr := usedVars.foldr (init := mkApp (.const ``List.nil [0]) natTy) fun idx acc =>
    mkApp3 (.const ``List.cons [0]) natTy atoms[idx]! acc
  let lhsExpr := mkLinExprExpr (remapLinExpr remap lhs)
  let rhsExpr := mkLinExprExpr (remapLinExpr remap rhs)
  let prodLinTy := mkApp2 (.const ``Prod [0, 0]) linTy linTy
  let tripTy := mkApp2 (.const ``Prod [0, 0]) natTy prodLinTy
  let nilTrip := mkApp (.const ``List.nil [0]) tripTy
  let (hsExpr, hypPrf) ← used.foldrM (init := (nilTrip, .const ``True.intro []))
    fun (idx, w) (tailList, tailPrf) => do
      let (hl0, hr0, hProof) := hyps[idx]!
      let hl := mkLinExprExpr (remapLinExpr remap hl0)
      let hr := mkLinExprExpr (remapLinExpr remap hr0)
      let pA ← mkAppM ``LE.le #[mkApp2 (.const ``LinExpr.eval []) vsExpr hl,
        mkApp2 (.const ``LinExpr.eval []) vsExpr hr]
      let pB := mkApp2 (.const ``HypLe []) vsExpr tailList
      let prf := mkApp4 (.const ``And.intro []) pA pB hProof tailPrf
      let pair := mkApp4 (.const ``Prod.mk [0, 0]) linTy linTy hl hr
      let trip := mkApp4 (.const ``Prod.mk [0, 0]) natTy prodLinTy (mkNatLit w) pair
      return (mkApp3 (.const ``List.cons [0]) tripTy trip tailList, prf)
  return some (vsExpr, mkNatLit s, lhsExpr, rhsExpr, hsExpr, hypPrf)

private def mkProveLe (atoms : Array Expr) (hyps : Array NatHyp) (la lb : LinExpr) :
    MetaM (Option Expr) := do
  let some (vsE, sE, lE, rE, hsE, hPrf) ← buildLeCert atoms hyps la lb | return none
  return some (mkAppN (.const ``prove_le []) #[vsE, sE, lE, rE, hsE, hPrf, mkRflTrue])

private def harvestAll (ref : IO.Ref (Array Expr)) (extra : Array Expr) :
    MetaM (Array NatHyp × Array (Expr × Expr × Expr)) := do
  let acc0 ← (← getLCtx).foldlM (init := ((#[], #[], #[]) : HarvestAcc)) fun acc d => do
    if d.isImplementationDetail then return acc
    let mut (hyps, fits, nes) := acc
    if let some val := d.value? then
      if isNatType (← instantiateMVars d.type) then
        let lv ← reflectNat ref d.toExpr
        let rv ← reflectNat ref (← instantiateMVars val)
        let rflLe := mkApp (.const ``Nat.le_refl []) d.toExpr
        hyps := hyps.push (lv, rv, rflLe) |>.push (rv, lv, rflLe)
    harvestHyp ref (← instantiateMVars d.type) d.toExpr 0 (hyps, fits, nes)
  let (hyps0, fits, nes) ← extra.foldlM (init := acc0) fun acc h => do
    harvestHyp ref (← instantiateMVars (← inferType h)) h 0 acc
  let (hyps1, subs, _) ← foldRangeM 0 2 (hyps0, (#[] : Array SubAtom), 0) fun _ (hs, ss, proc) => do
    let cur ← ref.get
    if proc >= cur.size then return (hs, ss, proc)
    let (hs', ss') ← foldRangeM proc cur.size (hs, ss) fun idx st => addOneAtomFact ref cur[idx]! st
    return (hs', ss', cur.size)
  if nes.isEmpty && subs.isEmpty then return (hyps1, fits)
  let atoms ← ref.get
  let (hypsF, _, _) ← foldRangeM 0 3
    (hyps1, Array.replicate nes.size false, Array.replicate subs.size false)
    fun _ (hs, neD, subD) => do
      let (hs, neD) ← foldRangeM 0 nes.size (hs, neD) fun i (hs, nd) => do
        if nd[i]! then return (hs, nd)
        let (la, lb, prf) := nes[i]!
        if let some hab ← mkProveLe atoms hs la lb then
          let hlt ← mkAppM ``Nat.lt_of_le_of_ne #[hab, prf]
          return (hs.push (linSucc la, lb, hlt), nd.set! i true)
        if let some hba ← mkProveLe atoms hs lb la then
          let hlt ← mkAppM ``Nat.lt_of_le_of_ne #[hba, ← mkAppM ``Ne.symm #[prf]]
          return (hs.push (linSucc lb, la, hlt), nd.set! i true)
        return (hs, nd)
      let (hs, subD) ← foldRangeM 0 subs.size (hs, subD) fun i (hs, sd) => do
        if sd[i]! then return (hs, sd)
        let (x, y, la, lx, ly) := subs[i]!
        if let some hba ← mkProveLe atoms hs ly lx then
          return (hs.push (.add la ly, lx, mkApp3 (.const ``nat_sub_add_le []) x y hba),
            sd.set! i true)
        return (hs, sd)
      return (hs, neD, subD)
  return (hypsF, fits)

private partial def proveFitsExpr (extra : Array Expr) (w e : Expr) : MetaM (Option Expr) := do
  let e := e.cleanupAnnotations
  if e == w then return some (mkApp (.const ``Nat.lt_two_pow_self []) w)
  if e.nat? == some 0 then return some (mkApp (.const ``Nat.two_pow_pos []) w)
  match e.getAppFnArgs with
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Nat.sub, #[a, b]) =>
    if let some p ← proveFitsExpr extra w a then
      return some (mkApp4 (.const ``fits_sub []) w a b p)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    if let some p ← proveFitsExpr extra w a then
      return some (mkApp4 (.const ``fits_div []) w a b p)
  | (``HMod.hMod, #[_, _, _, _, a, b]) =>
    if let some p ← proveFitsExpr extra w a then
      return some (mkApp4 (.const ``fits_mod []) w a b p)
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) =>
    if let some p ← proveFitsExpr extra w a then
      return some (mkApp4 (.const ``fits_shr []) w a b p)
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) =>
    if let some p ← proveFitsExpr extra w a then
      return some (mkApp4 (.const ``fits_and_l []) w a b p)
    if let some p ← proveFitsExpr extra w b then
      return some (mkApp4 (.const ``fits_and_r []) w a b p)
  | _ => pure ()
  let ref ← IO.mkRef (#[] : Array Expr)
  let lhs ← reflectNat ref e
  let (hyps, fits) ← harvestAll ref extra
  let found ← fits.foldlM (init := none) fun acc (fw, fv, fprf) => do
    if acc.isSome || fw != w then return acc
    let rhs ← reflectNat ref fv
    if let some (vsE, sE, lE, rE, hsE, hPrf) ← buildLeCert (← ref.get) hyps lhs rhs then
      let prf := mkAppN (.const ``prove_fits []) #[w, vsE, sE, lE, rE, hsE, fprf, hPrf, mkRflTrue]
      return some prf
    return none
  if found.isSome then return found
  let pow2 ← mkAppM ``HPow.hPow #[mkNatLit 2, w]
  let rhs ← reflectNat ref pow2
  mkProveLe (← ref.get) hyps (linSucc lhs) rhs

private def reflectPair (extra : Array Expr) (a b : Expr) :
    MetaM (Array Expr × Array NatHyp × LinExpr × LinExpr) := do
  let ref ← IO.mkRef (#[] : Array Expr)
  let la ← reflectNat ref a
  let lb ← reflectNat ref b
  let (hyps, _) ← harvestAll ref extra
  return (← ref.get, hyps, la, lb)

private def proveNe (extra : Array Expr) (g : MVarId) (a b : Expr) : MetaM Bool := do
  let (atoms, hyps, la, lb) ← reflectPair extra a b
  if let some p ← mkProveLe atoms hyps (linSucc la) lb then
    g.assign (← mkAppM ``Nat.ne_of_lt #[p]); return true
  if let some p ← mkProveLe atoms hyps (linSucc lb) la then
    g.assign (← mkAppM ``Nat.ne_of_gt #[p]); return true
  return false

private partial def proveNatGoal (extra : Array Expr) (g : MVarId) : MetaM Bool := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  match tgt.getAppFnArgs with
  | (``Cslib.WordRAM.Fits, #[w, e]) =>
    if let some p ← proveFitsExpr extra w e then g.assign p; return true
    return false
  | (``LE.le, #[α, _, a, b]) =>
    if !isNatType α then return false
    let (atoms, hyps, la, lb) ← reflectPair extra a b
    if let some p ← mkProveLe atoms hyps la lb then g.assign p; return true
    return false
  | (``LT.lt, #[α, _, a, b]) =>
    if !isNatType α then return false
    let (atoms, hyps, la, lb) ← reflectPair extra a b
    if let some p ← mkProveLe atoms hyps (linSucc la) lb then g.assign p; return true
    return false
  | (``Eq, #[α, a, b]) =>
    if !isNatType α then return false
    let (atoms, hyps, la, lb) ← reflectPair extra a b
    if let some p1 ← mkProveLe atoms hyps la lb then
      if let some p2 ← mkProveLe atoms hyps lb la then
        g.assign (← mkAppM ``Nat.le_antisymm #[p1, p2]); return true
    return false
  | (``Ne, #[α, a, b]) =>
    if !isNatType α then return false
    proveNe extra g a b
  | (``Not, #[p]) =>
    match p.cleanupAnnotations.getAppFnArgs with
    | (``Eq, #[α, a, b]) =>
      if !isNatType α then return false
      proveNe extra g a b
    | (``LT.lt, #[α, _, a, b]) =>
      if !isNatType α then return false
      let (atoms, hyps, la, lb) ← reflectPair extra a b
      if let some p ← mkProveLe atoms hyps lb la then
        g.assign (← mkAppM ``Nat.not_lt_of_ge #[p]); return true
      return false
    | (``LE.le, #[α, _, a, b]) =>
      if !isNatType α then return false
      let (atoms, hyps, la, lb) ← reflectPair extra a b
      if let some p ← mkProveLe atoms hyps (linSucc lb) la then
        g.assign (← mkAppM ``Nat.not_le_of_gt #[p]); return true
      return false
    | _ => return false
  | (``False, #[]) =>
    let ref ← IO.mkRef (#[] : Array Expr)
    let (hyps, _) ← harvestAll ref extra
    if let some (vsE, sE, _, _, hsE, hPrf) ←
        buildLeCert (← ref.get) hyps (.const 1) (.const 0) then
      g.assign (mkAppN (.const ``prove_false []) #[vsE, sE, hsE, hPrf, mkRflTrue])
      return true
    (← getLCtx).foldlM (init := false) fun found d => do
      if found || d.isImplementationDetail then return found
      if let (``Not, #[inner]) := (← instantiateMVars d.type).cleanupAnnotations.getAppFnArgs then
        if let (``And, #[p, q]) := inner.cleanupAnnotations.getAppFnArgs then
          let mp ← mkFreshExprSyntheticOpaqueMVar p
          if ← proveNatGoal extra mp.mvarId! then
            let mq ← mkFreshExprSyntheticOpaqueMVar q
            if ← proveNatGoal extra mq.mvarId! then
              g.assign (mkApp d.toExpr (← mkAppM ``And.intro
                #[← instantiateMVars mp, ← instantiateMVars mq]))
              return true
      return false
  | _ => return false

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.NatLin

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Lean Meta Elab Tactic

/-- Reflected pure-`ℕ` Farkas linear arithmetic and `Fits` closer avoiding `omega` proof bloat. -/
scoped syntax (name := rmqNat) "rmq_nat" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| rmq_nat $[[$args,*]]?) => withMainContext do
    let extra ← ((args.map (·.getElems)).getD #[]).mapM fun t => elabTerm t none
    let g ← getMainGoal
    if ← NatLin.proveNatGoal extra g then
      replaceMainGoal []
      return
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if tgt.isAppOfArity ``Not 1 || tgt.isAppOfArity ``Ne 3 then
      let saved ← saveState
      let (_, g') ← g.intro1
      if ← NatLin.proveNatGoal extra g' then
        replaceMainGoal []
        return
      saved.restore
    throwError "rmq_nat: could not prove goal{indentExpr tgt}"

/-- Compact discharger for `wram_exec` and `wram_simp`: tries reflected pure-`ℕ` `rmq_nat` first
and falls back to `omega` only when needed. -/
scoped macro (name := rmqDisch) "rmq_disch" : tactic => `(tactic| first | rmq_nat | omega)

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

end

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM Cslib.DataStructure.RMQ Reg

/-! ### Shared I/O, Bounds, and Register-Frame Helpers -/

/-- Output decoder for the `i`-th answer in a returned answer list. -/
@[expose] def decodeAnswer (out : List ℕ) (i : ℕ) : Option ℕ := out[i]?

/-- Linearized micro-table index `(mk * b + i) * b + j` stays strictly below `nm * (b * b)`. -/
theorem microIdx_lt {mk nm b i j : ℕ} (hmk : mk < nm) (hi : i < b) (hj : j < b) :
    (mk * b + i) * b + j < nm * (b * b) := by
  have h1 : (mk * b + i) * b + j < (mk * b + (i + 1)) * b := by
    rw [Nat.add_mul (mk * b) i b, Nat.add_mul (mk * b) (i + 1) b, Nat.add_mul i 1 b, Nat.one_mul,
      Nat.add_assoc]
    exact Nat.add_lt_add_left (Nat.add_lt_add_left hj (i * b)) (mk * b * b)
  have h2 : (mk * b + (i + 1)) * b ≤ (mk + 1) * (b * b) := by
    rw [Nat.add_mul mk 1 (b * b), Nat.one_mul, ← Nat.mul_assoc, ← Nat.add_mul]
    exact Nat.mul_le_mul_right b (Nat.add_le_add_left hi (mk * b))
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.mul_le_mul_right (b * b) hmk))

/-- Every `microEntry b mask i j` with `i ≤ j < b` is strictly less than `b`. -/
theorem microEntry_lt {b mask i j : ℕ} (hij : i ≤ j) (hj : j < b) :
    microEntry b mask i j < b :=
  lt_of_le_of_lt (isRMQ_rmqArgmin (relDepth b mask) hij).le_right hj

/-- Every valid macro sparse-table entry lies strictly below `paddedLen m`. -/
theorem macroTable_lt_paddedLen {D : ℕ → ℕ} {m k i : ℕ} (hm : 1 ≤ m) (hpm1 : IsPM1 D m)
    (hi : i + 2 ^ k ≤ numBlocks m) :
    macroTable (padDepth D m) m k i < paddedLen m := by
  have hrmq := isRMQ_macroTable (isPM1_padDepth hm hpm1 (paddedLen m)) k i hi
  have h1 : (i + 2 ^ k) * blockSize m ≤ paddedLen m := Nat.mul_le_mul_right _ hi
  have hpos : 0 < (i + 2 ^ k) * blockSize m :=
    Nat.mul_pos (Nat.add_pos_right i (Nat.two_pow_pos k)) (blockSize_pos m)
  exact Nat.lt_of_le_of_lt hrmq.le_right (Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) h1)

/-- Positive-address readback from `Data.init xs`. -/
theorem init_mem_of_pos {k : ℕ} (xs : List ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (Data.init xs : Data k).mem a = xs.getD (a - 1) 0 := by
  cases a with
  | zero => exact absurd ha (Nat.not_succ_le_zero 0)
  | succ n => exact Data.init_mem_succ xs n

/-- Slice readback from `Data.init (pre ++ mid ++ post)` at offset `pre.length + 1 + i`. -/
theorem init_mem_slice {k : ℕ} (pre mid post : List ℕ) {i : ℕ} (hi : i < mid.length) :
    (Data.init (pre ++ mid ++ post) : Data k).mem (pre.length + 1 + i) = mid[i] := by
  have hsub : pre.length + 1 + i - 1 = pre.length + i := by
    rw [Nat.add_right_comm, Nat.add_sub_cancel]
  rw [init_mem_of_pos _ (by rmq_nat), hsub, List.append_assoc,
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]

/-- Left-entry readback of a flattened pair array appended after `hdr` in `Data.init`. -/
theorem init_mem_pair_left {k : ℕ} {α : Type*} (hdr : List ℕ) (xs : List α) (f g : α → ℕ)
    {j : ℕ} (hj : j < xs.length) :
    (Data.init (hdr ++ xs.flatMap fun p => [f p, g p]) : Data k).mem (hdr.length + 1 + 2 * j) =
      f xs[j] := by
  have hsub : hdr.length + 1 + 2 * j - 1 = hdr.length + (j * 2 + 0) := by
    rw [Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_zero, Nat.mul_comm]
  rw [init_mem_of_pos _ (by rmq_nat), hsub,
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD,
    List.getElem?_flatMap_mul_add _ _ 2 (fun _ _ => rfl) hj (by decide)]
  rfl

/-- Right-entry readback of a flattened pair array appended after `hdr` in `Data.init`. -/
theorem init_mem_pair_right {k : ℕ} {α : Type*} (hdr : List ℕ) (xs : List α) (f g : α → ℕ)
    {j : ℕ} (hj : j < xs.length) :
    (Data.init (hdr ++ xs.flatMap fun p => [f p, g p]) : Data k).mem
        (hdr.length + 1 + 2 * j + 1) = g xs[j] := by
  have hsub : hdr.length + 1 + 2 * j + 1 - 1 = hdr.length + (j * 2 + 1) := by
    rw [Nat.add_sub_cancel, Nat.add_assoc, Nat.add_comm 1, Nat.mul_comm]
  rw [init_mem_of_pos _ (by rmq_nat), hsub,
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD,
    List.getElem?_flatMap_mul_add _ _ 2 (fun _ _ => rfl) hj (by decide)]
  rfl

/-- Any persistent register (`r.val < 18`) is distinct from any working register (`18 ≤ s.val`). -/
private theorem reg_ne_work {r s : Fin 28} (hr : r.val < 18) (hs : 18 ≤ s.val) : r ≠ s :=
  Fin.ne_of_val_ne (by rmq_nat)

/-- Setting a working register (`18 ≤ s.val`) preserves every persistent register (`r.val < 18`).
-/
theorem regs_set_of_lt18 {d : Data 28} {r s : Fin 28} {v : ℕ}
    (hr : r.val < 18) (hs : 18 ≤ s.val) : (d.set s v).regs r = d.regs r :=
  Data.set_regs_of_ne (reg_ne_work hr hs) v

/-- Setting any register below index `15` preserves registers with index `≥ 15`. -/
theorem regs_set_of_ge15 {d : Data 28} {r s : Fin 28} {v : ℕ}
    (hr : 15 ≤ r.val) (hs : s.val < 15) : (d.set s v).regs r = d.regs r :=
  Data.set_regs_of_ne (Fin.ne_of_val_ne (by rmq_nat)) v

/-- Batch `±1` RMQ input instance: a `±1` array `depth` of length `len ≥ 1` and a list of valid
closed range queries `(l, r)`. -/
structure PM1RMQInput where
  /-- Length of the `±1` array (`len ≥ 1`). -/
  len : ℕ
  /-- Positivity of `len`. -/
  len_pos : 0 < len
  /-- Entries of the `±1` array. -/
  depth : Fin len → ℕ
  /-- Adjacent entries differ by exactly `1`. -/
  pm1 : ∀ i : ℕ, (hi : i + 1 < len) →
    depth ⟨i + 1, hi⟩ = depth ⟨i, Nat.lt_of_succ_lt hi⟩ + 1 ∨
    depth ⟨i, Nat.lt_of_succ_lt hi⟩ = depth ⟨i + 1, hi⟩ + 1
  /-- Batch of range queries `(l, r)` with `l ≤ r < len`. -/
  queries : List (ℕ × ℕ)
  /-- Every query is a valid closed subrange of `[0, len)`. -/
  queries_valid : ∀ p ∈ queries, p.1 ≤ p.2 ∧ p.2 < len

/-- Total function view of `inp.depth` (`0` outside `[0, inp.len)`). -/
@[expose] def PM1RMQInput.depthFn (inp : PM1RMQInput) (i : ℕ) : ℕ :=
  if hi : i < inp.len then inp.depth ⟨i, hi⟩ else 0

/-- `inp.depthFn` satisfies `IsPM1` on `[0, inp.len)`. -/
theorem PM1RMQInput.isPM1_depthFn (inp : PM1RMQInput) : IsPM1 inp.depthFn inp.len := by
  intro i hi
  have hi' : i < inp.len := Nat.lt_of_succ_lt hi
  simp only [depthFn, hi, hi', ↓reduceDIte]
  exact inp.pm1 i hi

/-- Canonical word-list encoding of a `PM1RMQInput`: `[len, q, depth[0..len-1], queries...]`. -/
@[expose] def encodePM1Input (inp : PM1RMQInput) : List ℕ :=
  inp.len :: inp.queries.length ::
    (List.ofFn inp.depth ++ inp.queries.flatMap fun p => [p.1, p.2])

/-- Ground-truth batch answers computed by `pm1Query` on `inp`. -/
@[expose] def pm1BatchAnswers (inp : PM1RMQInput) : List ℕ :=
  inp.queries.map fun p => pm1Query inp.depthFn inp.len p.1 p.2

/-- Length of `encodePM1Input inp` equals `2 + inp.len + 2 * inp.queries.length`. -/
theorem length_encodePM1Input (inp : PM1RMQInput) :
    (encodePM1Input inp).length = 2 + inp.len + 2 * inp.queries.length := by
  have hflat : (inp.queries.flatMap fun p : ℕ × ℕ => [p.1, p.2]).length =
      inp.queries.length * 2 :=
    List.length_flatMap_of_forall_length_eq fun _ _ => rfl
  simp only [encodePM1Input, List.length_cons, List.length_append, List.length_ofFn, hflat]
  rmq_nat

/-- Length of `pm1BatchAnswers inp` equals `inp.queries.length`. -/
theorem length_pm1BatchAnswers (inp : PM1RMQInput) :
    (pm1BatchAnswers inp).length = inp.queries.length := by
  simp [pm1BatchAnswers]

/-- Every decoded answer in `pm1BatchAnswers inp` satisfies `IsRMQ`. -/
theorem isRMQ_decodeAnswer_pm1Batch (inp : PM1RMQInput) {j : ℕ} (hj : j < inp.queries.length) :
    ∃ idx, decodeAnswer (pm1BatchAnswers inp) j = some idx ∧
      IsRMQ inp.depthFn inp.queries[j].1 inp.queries[j].2 idx := by
  refine ⟨pm1Query inp.depthFn inp.len inp.queries[j].1 inp.queries[j].2, ?_, ?_⟩
  · simp [decodeAnswer, pm1BatchAnswers, hj]
  · have hv := inp.queries_valid inp.queries[j] (List.getElem_mem hj)
    exact isRMQ_pm1Query inp.len_pos inp.isPM1_depthFn hv.1 hv.2

/-- Memory invariant describing a completely constructed Farach-Colton–Bender `±1` RMQ index for
`D` of length `m ≥ 1` starting at `base`. -/
structure PM1IndexMem (D : ℕ → ℕ) (m base : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Padded depth array `padD[0 .. paddedLen m - 1]` stored at `base`. -/
  pad_eq : ∀ i < paddedLen m, mem (base + i) = padDepth D m i
  /-- Floor-log₂ table `log2Tab[0 .. numBlocks m]` stored at `base + paddedLen m`. -/
  log_eq : ∀ i ≤ numBlocks m, mem (base + paddedLen m + i) = Nat.log 2 i
  /-- Four-Russians micro-block table `microTab` stored at
  `base + paddedLen m + numBlocks m + 1 + blockSize m`. -/
  micro_eq : ∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
    mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
      (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j
  /-- Block type masks `blockType[0 .. numBlocks m - 1]`. -/
  type_eq : ∀ blk < numBlocks m,
    mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + blk) =
      blockMask (padDepth D m) (blockSize m) (blk * blockSize m)
  /-- Macro sparse table `st[k, i]` for `k ≤ maxLog m` and `i + 2^k ≤ numBlocks m`. -/
  st_eq : ∀ k ≤ maxLog m, ∀ i, i + 2 ^ k ≤ numBlocks m →
    mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + numBlocks m +
      k * numBlocks m + i) = macroTable (padDepth D m) m k i

/-- Base address of the macro sparse table inside a `PM1IndexMem` starting at `base`. -/
@[expose] def pm1StBase (base m : ℕ) : ℕ :=
  base + paddedLen m + (numBlocks m + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m) + numBlocks m

/-- Total memory words occupied by the `±1` RMQ index of length `m`. -/
@[expose] def pm1IndexSpace (m : ℕ) : ℕ :=
  paddedLen m + (numBlocks m + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m) + numBlocks m +
    (maxLog m + 1) * numBlocks m

/-- The macro sparse table ends at exact address `base + pm1IndexSpace m`. -/
theorem pm1StBase_add_table_eq (base m : ℕ) :
    pm1StBase base m + (maxLog m + 1) * numBlocks m = base + pm1IndexSpace m := by
  unfold pm1StBase pm1IndexSpace
  rmq_nat

/-- `PM1IndexMem` transfers to any memory agreeing with `mem` below `base + pm1IndexSpace m`. -/
theorem PM1IndexMem.of_eq_lt {D : ℕ → ℕ} {m base : ℕ} {mem mem' : ℕ → ℕ}
    (hmem : PM1IndexMem D m base mem) (h : ∀ a < base + pm1IndexSpace m, mem' a = mem a) :
    PM1IndexMem D m base mem' := by
  have hsp : pm1IndexSpace m = paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + numBlocks m + (maxLog m + 1) * numBlocks m := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun mk hmk i hi j' hj' hij' => ?_,
    fun blk hblk => ?_, fun k hk i hi => ?_⟩
  · rw [h _ (by rmq_nat)]
    exact hmem.pad_eq i hi
  · rw [h _ (by rmq_nat)]
    exact hmem.log_eq i hi
  · have hlt_msz := microIdx_lt hmk hi hj'
    rw [h _ (by rmq_nat)]
    exact hmem.micro_eq mk hmk i hi j' hj' hij'
  · rw [h _ (by rmq_nat)]
    exact hmem.type_eq blk hblk
  · have h1 : k * numBlocks m + i < (maxLog m + 1) * numBlocks m := by
      have ha : (k + 1) * numBlocks m ≤ (maxLog m + 1) * numBlocks m :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ hk)
      have hb : k * numBlocks m + numBlocks m = (k + 1) * numBlocks m := by
        rw [Nat.add_mul, Nat.one_mul]
      rmq_nat [ha, hb]
    rw [h _ (by rmq_nat)]
    exact hmem.st_eq k hk i hi

/-- Linear space bound: for every `m ≥ 1`, `pm1IndexSpace m ≤ 10 * m + 1`. -/
theorem pm1IndexSpace_le {m : ℕ} (hm : 1 ≤ m) : pm1IndexSpace m ≤ 10 * m + 1 := by
  unfold pm1IndexSpace
  rmq_nat [paddedLen_lt_two_mul hm, numBlocks_le hm, blockSize_le hm,
    microTableSize_le hm, sparseTableSize_le hm]

/-- Register invariant matching `PM1IndexMem D m base` during `±1` RMQ queries. -/
structure PM1Regs (m base : ℕ) (regs : Fin 28 → ℕ) : Prop where
  /-- `zero = 0`. -/
  h0 : regs zero = 0
  /-- `one = 1`. -/
  h1 : regs one = 1
  /-- `two = 2`. -/
  h2 : regs two = 2
  /-- `mLen = m`. -/
  hm : regs mLen = m
  /-- `blkSize = blockSize m`. -/
  hb : regs blkSize = blockSize m
  /-- `blkSq = blockSize m * blockSize m`. -/
  hbSq : regs blkSq = blockSize m * blockSize m
  /-- `numBlk = numBlocks m`. -/
  hnb : regs numBlk = numBlocks m
  /-- `padBase = base`. -/
  hpad : regs padBase = base
  /-- `logBase = base + paddedLen m`. -/
  hlog : regs logBase = base + paddedLen m
  /-- `microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m`. -/
  hmicro : regs microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m
  /-- `typeBase = microBase + numMasks m * (blockSize m * blockSize m)`. -/
  htype : regs typeBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m)
  /-- `stBase = typeBase + numBlocks m`. -/
  hst : regs stBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
    numMasks m * (blockSize m * blockSize m) + numBlocks m

/-- `PM1Regs` transfers across any register file agreeing on indices `< 12`. -/
theorem PM1Regs.of_eq_lt12 {m base : ℕ} {r₁ r₂ : Fin 28 → ℕ}
    (h : PM1Regs m base r₁) (heq : ∀ reg : Fin 28, reg.val < 12 → r₂ reg = r₁ reg) :
    PM1Regs m base r₂ where
  h0 := (heq zero (by decide)).trans h.h0
  h1 := (heq one (by decide)).trans h.h1
  h2 := (heq two (by decide)).trans h.h2
  hm := (heq mLen (by decide)).trans h.hm
  hb := (heq blkSize (by decide)).trans h.hb
  hbSq := (heq blkSq (by decide)).trans h.hbSq
  hnb := (heq numBlk (by decide)).trans h.hnb
  hpad := (heq padBase (by decide)).trans h.hpad
  hlog := (heq logBase (by decide)).trans h.hlog
  hmicro := (heq microBase (by decide)).trans h.hmicro
  htype := (heq typeBase (by decide)).trans h.htype
  hst := (heq stBase (by decide)).trans h.hst

/-! ### Word-RAM `±1` RMQ Micro-Table Preprocessing Subprograms -/

/-- Phase 5.1: compute `b = blockSize m`, `b^2`, `numBlocks m`, `paddedLen m` (in `w4`),
`padBase`, and `logBase`. -/
private def pm1BlockParamsCode : Code .standard 28 := ram[
  w3 ← mLen;
  w4 ← zero;
  while one < w3 do [
    w3 ← w3 >>> one;
    w4 ← w4 + one
  ];
  blkSize ← w4 / two;
  if blkSize < one then [ blkSize ← one ] else [ blkSize ← blkSize ];
  blkSq ← blkSize * blkSize;
  w3 ← mLen + blkSize;
  w3 ← w3 - one;
  numBlk ← w3 / blkSize;
  w4 ← numBlk * blkSize;
  padBase ← w1;
  logBase ← padBase + w4 ]

/-- Phase 5.2: copy `D[0..m-1]` from `w0` to `padBase[0..m-1]` and pad `[m..mPad-1]` with `+1`
steps. -/
private def pm1PadCopyCode : Code .standard 28 := ram[
  w3 ← zero;
  while w3 < mLen do [
    w5 ← w0 + w3;
    w6 ← *w5;
    w5 ← padBase + w3;
    *w5 ← w6;
    w3 ← w3 + one
  ];
  w5 ← padBase + mLen;
  w5 ← w5 - one;
  w6 ← *w5;
  while w3 < w4 do [
    w6 ← w6 + one;
    w5 ← padBase + w3;
    *w5 ← w6;
    w3 ← w3 + one
  ] ]

/-- Phase 5.3: precompute `log2Tab[0..numBlk]` at `logBase`. -/
private def pm1LogTableCode : Code .standard 28 := ram[
  *logBase ← zero;
  w3 ← logBase + one;
  *w3 ← zero;
  w3 ← two;
  w4 ← numBlk + one;
  while w3 < w4 do [
    w5 ← w3 >>> one;
    w6 ← logBase + w5;
    w6 ← *w6;
    w6 ← w6 + one;
    w5 ← logBase + w3;
    *w5 ← w6;
    w3 ← w3 + one
  ] ]

/-- Inner loop of Phase 5.4: fill `rel[0..b-1]` at `w0` for mask `w2`. -/
private def pm1RelFillCode : Code .standard 28 := ram[
  *w0 ← blkSize;
  w3 ← zero;
  w4 ← blkSize - one;
  w6 ← blkSize;
  while w3 < w4 do [
    w5 ← w2 >>> w3;
    w5 ← w5 &&& one;
    if w5 = one then [ w6 ← w6 + one ] else [ w6 ← w6 - one ];
    w3 ← w3 + one;
    w5 ← w0 + w3;
    *w5 ← w6
  ] ]

/-- Innermost `j`-loop of Phase 5.4: fill `microTab[mask, i, i..b-1]` at row `w7`. -/
private def pm1MicroJLoop : Code .standard 28 := ram[
  w8 ← w0 + w3;
  w6 ← *w8;
  w5 ← w3;
  w4 ← w3;
  while w4 < blkSize do [
    w8 ← w0 + w4;
    w8 ← *w8;
    if w8 < w6 then [
      w6 ← w8;
      w5 ← w4
    ] else [
      w6 ← w6
    ];
    w9 ← w7 + w4;
    *w9 ← w5;
    w4 ← w4 + one
  ] ]

/-- Middle `i`-loop of Phase 5.4: fill all `(i, j)` entries for mask `w2`. -/
private def pm1MicroILoop : Code .standard 28 := ram[
  w3 ← zero;
  w7 ← w2 * blkSq;
  w7 ← microBase + w7;
  while w3 < blkSize do [
    ⟪pm1MicroJLoop⟫;
    w7 ← w7 + blkSize;
    w3 ← w3 + one
  ] ]

/-- Phase 5.4: build the Four-Russians micro-block table `microTab` for all masks `0..2^(b-1)-1`
and `0 ≤ i ≤ j < b`. -/
private def pm1MicroTableCode : Code .standard 28 := ram[
  w0 ← logBase + numBlk;
  w0 ← w0 + one;
  microBase ← w0 + blkSize;
  w8 ← blkSize - one;
  w1 ← one <<< w8;
  w8 ← w1 * blkSq;
  typeBase ← microBase + w8;
  w2 ← zero;
  while w2 < w1 do [
    ⟪pm1RelFillCode⟫;
    ⟪pm1MicroILoop⟫;
    w2 ← w2 + one
  ] ]

/-- First four phases of `±1` RMQ preprocessing: block parameters, padded depth array, floor-`log₂`
table, and Four-Russians micro-block lookup table. -/
def pm1MicroPreprocCode : Code .standard 28 :=
  .seq pm1BlockParamsCode <|
  .seq pm1PadCopyCode <|
  .seq pm1LogTableCode pm1MicroTableCode

/-- `pm1MicroPreprocCode` never reads physical word width. -/
theorem pm1MicroPreprocCode_not_readsWidth : ¬pm1MicroPreprocCode.ReadsWidth := by decide

/-- `pm1MicroPreprocCode` is deterministic (`rand`-free). -/
theorem pm1MicroPreprocCode_isRandFree : pm1MicroPreprocCode.IsRandFree := by decide

/-! ### Execution Specifications for Micro-Table Preprocessing -/

private theorem pm1BlockParamsCode_spec {w m depthBase base : ℕ} (hm : 1 ≤ m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hm_reg : x.regs mLen = m) (hw0 : x.regs w0 = depthBase) (hw1 : x.regs w1 = base) :
    ∃ y, ExecWithin w pm1BlockParamsCode x y (4 * m + 16) ∧
      y.mem = x.mem ∧
      (∀ r : Fin 28, r.val < 4 ∨ (12 ≤ r.val ∧ r.val < 18) → y.regs r = x.regs r) ∧
      y.regs w0 = depthBase ∧
      y.regs blkSize = blockSize m ∧
      y.regs blkSq = blockSize m * blockSize m ∧
      y.regs numBlk = numBlocks m ∧
      y.regs w4 = paddedLen m ∧
      y.regs padBase = base ∧
      y.regs logBase = base + paddedLen m := by
  have hlog_lt : Nat.log 2 m < m := Nat.log_lt_self 2 (by rmq_nat)
  have hb_pos : 1 ≤ blockSize m := blockSize_pos m
  have hb_le : blockSize m ≤ m := blockSize_le hm
  have hbsq_le : blockSize m * blockSize m ≤ m :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (microTableSize_le hm)
  have hnb_le : numBlocks m ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  wram_exec * (disch := rmq_disch) [pm1BlockParamsCode, h0, h1, h2, hm_reg, hw0, hw1]
  wram_loop_invariant
    (fun z => z.mem = x.mem ∧ 1 ≤ z.regs w3 ∧ z.regs w3 ≤ m ∧
      z.regs w4 + Nat.log 2 (z.regs w3) = Nat.log 2 m)
    measure (fun z => Nat.log 2 (z.regs w3)) cost 2 [hm]
  · intro vr mem ⟨hsm, hs3_ge, hs3_le, hs_sum⟩ hc
    have hgt1 : 1 < vr w3 := by
      wram_simp [h1] at hc
      exact hc
    have hshr : vr w3 >>> 1 = vr w3 / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
    have hlog_step : Nat.log 2 (vr w3) = Nat.log 2 (vr w3 / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by decide) (by rmq_nat)
    have hdiv_pos : 1 ≤ vr w3 / 2 := Nat.div_pos (by rmq_nat) (by decide)
    wram_exec * (disch := rmq_disch) [h1, hshr]
    exact ⟨⟨by wram_simp [hsm],
        by
          wram_simp
          rmq_nat,
        by
          wram_simp
          rmq_nat,
        by
          wram_simp
          rmq_nat⟩,
      by
        wram_simp
        rmq_nat⟩
  · intro vr mem ⟨hzm, hz3_ge, _, hz_sum⟩ hnc
    have hz3_eq : vr w3 = 1 := by
      wram_simp [h1] at hnc
      rmq_nat
    have hzw4 : vr w4 = Nat.log 2 m := by
      rw [hz3_eq, Nat.log_one_right, add_zero] at hz_sum
      exact hz_sum
    have hpres : ∀ r : Fin 28, r.val < 4 ∨ (12 ≤ r.val ∧ r.val < 18) →
        Code.Preserves r
          ((Code.op (Op.bin BinOp.shiftRight w3 w3 one)).seq
            (Code.op (Op.bin BinOp.add w4 w4 one))) ∧
        r ≠ w3 ∧ r ≠ w4 ∧ r ≠ blkSize ∧ r ≠ blkSq ∧ r ≠ numBlk ∧ r ≠ padBase ∧ r ≠ logBase := by
      intro r hr
      revert r hr
      decide +kernel
    wram_exec * -split (disch := rmq_disch) [hzw4, h0, h1, h2, hm_reg, hw0, hw1]
    refine WP.cut (fun t T => T ≤ 3 ∧ t.mem = x.mem ∧ t.regs blkSize = blockSize m ∧
        t.regs one = 1 ∧ t.regs mLen = m ∧ t.regs w0 = depthBase ∧ t.regs w1 = base ∧
        ∀ r : Fin 28, r.val < 4 ∨ (12 ≤ r.val ∧ r.val < 18) → t.regs r = x.regs r) ?_ ?_
    · wram_exec * (disch := rmq_disch) [h0, h1, h2, hm_reg, hw0, hw1]
      · refine ⟨by wram_simp [hzm],
          by wram_simp [blockSize, Nat.max_eq_left (Nat.le_of_lt hc)],
          by wram_simp [h1], by wram_simp [hm_reg], by wram_simp [hw0], by wram_simp [hw1],
          fun r hr => ?_⟩
        obtain ⟨hp, hw3, hw4, hblk, _, _, _, _⟩ := hpres r hr
        wram_simp [hw3, hw4, hblk, Data.havoc_regs_of_preserves hp]
      · refine ⟨by wram_simp [hzm],
          by wram_simp [blockSize, Nat.max_eq_right (Nat.le_of_not_lt hc)],
          by wram_simp [h1], by wram_simp [hm_reg], by wram_simp [hw0], by wram_simp [hw1],
          fun r hr => ?_⟩
        obtain ⟨hp, hw3, hw4, hblk, _, _, _, _⟩ := hpres r hr
        wram_simp [hw3, hw4, hblk, Data.havoc_regs_of_preserves hp]
    · intro t T ⟨hT, htm, htb, ht1, htmL, htw0, htw1, htr⟩
      have hnb_eq : (m + blockSize m - 1) / blockSize m = numBlocks m := rfl
      have hmp_eq : numBlocks m * blockSize m = paddedLen m := rfl
      wram_exec * (disch := rmq_disch) [ht1, htmL, htb, htw0, htw1, hnb_eq, hmp_eq]
      refine ⟨by wram_simp [htm], fun r hr => ?_, by wram_simp [htw0],
        by wram_simp [htb], by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
      obtain ⟨_, hw3, hw4, _, hblkSq, hnb, hpad, hlog⟩ := hpres r hr
      wram_simp [hw3, hw4, hblkSq, hnb, hpad, hlog, htr r hr]

private theorem pm1PadCopyCode_spec {w m depthBase base : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hdisj : depthBase + m ≤ base)
    (hfit : Fits w (base + 10 * m + 2))
    (hfitD : Fits w (D (m - 1) + blockSize m))
    {x : Data 28}
    (hD : ∀ i < m, x.mem (depthBase + i) = D i)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hm_reg : x.regs mLen = m) (hw0 : x.regs w0 = depthBase)
    (hpad : x.regs padBase = base) (hw4 : x.regs w4 = paddedLen m) :
    ∃ y, ExecWithin w pm1PadCopyCode x y (14 * m + 8) ∧
      (∀ i < paddedLen m, y.mem (base + i) = padDepth D m i) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + paddedLen m) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  have hmp_ge : m ≤ paddedLen m := le_paddedLen hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmp_sub : paddedLen m - m < blockSize m := by
    have hb := blockSize_pos m
    have hmul : paddedLen m ≤ m + blockSize m - 1 := Nat.div_mul_le_self _ _
    rmq_nat
  wram_exec * (disch := rmq_disch) [pm1PadCopyCode, h0, h1, hm_reg, hw0, hpad, hw4]
  wram_loop_count
    (fun j z => (∀ i < j, z.mem (base + i) = D i) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + j) → z.mem a = x.mem a))
    limit m cost 5 [hm_reg, Nat.zero_le]
  · intro j hlt vr mem hj ⟨hzm, hzout⟩
    have hmem_src : mem (depthBase + j) = D j := by
      rw [hzout (depthBase + j) (by rmq_nat)]
      exact hD j hlt
    wram_exec * (disch := rmq_disch) [h1, hw0, hpad, hj, hmem_src]
    obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := x.mem) (e := D) hzm hzout rfl
    exact ⟨by wram_simp [hj],
      by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hm',
      by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hout'⟩
  · intro vr₁ mem₁ hw3₁ ⟨hz1m, hz1out⟩
    have hmem_last : mem₁ (base + m - 1) = D (m - 1) := by
      rw [show base + m - 1 = base + (m - 1) by rmq_nat]
      exact hz1m (m - 1) (by rmq_nat)
    wram_exec * (disch := rmq_disch) [h1, hm_reg, hpad, hw4, hmem_last]
    wram_loop_count
      (fun j z => m ≤ j ∧ z.regs w6 = D (m - 1) + (j - m) ∧
        (∀ i < j, z.mem (base + i) = padDepth D m i) ∧
        (∀ a, ¬(base ≤ a ∧ a < base + j) → z.mem a = x.mem a))
      limit (paddedLen m) cost 4 [hw4, hw3₁, hmp_ge]
    · refine ⟨le_rfl, fun i hi => ?_, hz1out⟩
      rw [padDepth_of_lt D hi]
      exact hz1m i hi
    · intro j hlt vr mem hj ⟨hj_ge, hzw6, hzm, hzout⟩
      have hsub_add : j - m + m = j := Nat.sub_add_cancel hj_ge
      have hsub_j1 : j + 1 - m = j - m + 1 := Nat.succ_sub hj_ge
      wram_exec * (disch := rmq_disch) [h1, hpad, hj, hzw6]
      have hpad_val : D (m - 1) + (j - m) + 1 = padDepth D m j := by
        unfold padDepth
        have hnotlt : ¬(j < m) := by rmq_nat
        simp only [hnotlt, ↓reduceIte]
        rmq_nat [Nat.sub_add_cancel hm]
      obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := x.mem) (e := padDepth D m)
        (z := Function.update mem (base + j) (D (m - 1) + (j - m) + 1)) hzm hzout
        (by rw [hpad_val])
      exact ⟨by wram_simp [hj], by rmq_nat,
        by
          wram_simp [hsub_j1]
          rmq_nat,
        by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hm',
        by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hout'⟩
    · intro vr mem _ ⟨_, hym, hyout⟩
      refine ⟨by rmq_nat, hym, hyout, fun r hr => ?_⟩
      obtain ⟨hw3, hw5, hw6⟩ : r ≠ w3 ∧ r ≠ w5 ∧ r ≠ w6 := by
        revert r hr
        decide +kernel
      rw [Data.havoc_regs_of_preserves (by
        revert r hr
        decide +kernel)]
      wram_simp [hw3, hw5, hw6]
      rw [Data.havoc_regs_of_preserves (by
        revert r hr
        decide +kernel)]
      wram_simp [hw3]

private theorem pm1LogTableCode_spec {w m base : ℕ} (hm : 1 ≤ m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hnb : x.regs numBlk = numBlocks m) (hlog : x.regs logBase = base + paddedLen m) :
    ∃ y, ExecWithin w pm1LogTableCode x y (9 * m + 7) ∧
      (∀ i ≤ numBlocks m, y.mem (base + paddedLen m + i) = Nat.log 2 i) ∧
      (∀ a, ¬(base + paddedLen m ≤ a ∧ a < base + paddedLen m + (numBlocks m + 1)) →
        y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  set lb := base + paddedLen m
  set nb := numBlocks m
  have hnb_pos : 1 ≤ nb := numBlocks_pos hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  wram_exec * (disch := rmq_disch) [pm1LogTableCode, h0, h1, h2, hnb, hlog]
  wram_loop_count
    (fun j z => 2 ≤ j ∧
      (∀ i < j, z.mem (lb + i) = Nat.log 2 i) ∧
      (∀ a, ¬(lb ≤ a ∧ a < lb + j) → z.mem a = x.mem a))
    limit (nb + 1) cost 7
  · refine ⟨fun i hi => ?_, fun a ha => by wram_simp (disch := rmq_disch)⟩
    rcases i with _ | _ | i
    · wram_simp (disch := rmq_disch) [Nat.log_zero_right]
    · wram_simp (disch := rmq_disch) [Nat.log_one_right]
    · exact absurd hi (by rmq_nat)
  · intro j hlt vr mem hj ⟨hj2, hzm, hzout⟩
    have hshr : j >>> 1 = j / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
    have hhalf_lt : j / 2 < j := Nat.div_lt_self (by rmq_nat) (by decide)
    have hmem_half : mem (lb + j / 2) = Nat.log 2 (j / 2) := hzm (j / 2) hhalf_lt
    have hlog_eq : Nat.log 2 (j / 2) + 1 = Nat.log 2 j :=
      (Nat.log_of_one_lt_of_le (by decide) (by rmq_nat)).symm
    have hlog_le : Nat.log 2 j ≤ j := le_of_lt (Nat.log_lt_self 2 (by rmq_nat))
    wram_exec * (disch := rmq_disch) [h1, hlog, hj, hshr, hmem_half]
    obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := x.mem) (e := Nat.log 2)
      (z := Function.update mem (lb + j) (Nat.log 2 (j / 2) + 1))
      hzm hzout (by rw [hlog_eq])
    exact ⟨by wram_simp [hj], by rmq_nat,
      by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hm',
      by simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem] using hout'⟩
  · intro vr mem _ ⟨_, hym, hyout⟩
    refine ⟨by rmq_nat, fun i hi => hym i (by rmq_nat), hyout, fun r hr => ?_⟩
    obtain ⟨hw3, hw4⟩ : r ≠ w3 ∧ r ≠ w4 := by
      revert r hr
      decide +kernel
    rw [Data.havoc_regs_of_preserves (by
      revert r hr
      decide +kernel)]
    wram_simp [hw3, hw4]

private theorem pm1RelFillCode_spec {w b relBase mk : ℕ} (hb : 1 ≤ b)
    (hfit_rel : Fits w (relBase + b)) (hfit_b : Fits w (2 * b)) (hfit_mk : Fits w mk)
    {z : Data 28}
    (hz0 : z.regs zero = 0) (hz1 : z.regs one = 1) (hzb : z.regs blkSize = b)
    (hzw0 : z.regs w0 = relBase) (hzw2 : z.regs w2 = mk) :
    ∃ s, ExecWithin w pm1RelFillCode z s (11 * (b - 1) + 6) ∧
      (∀ r : Fin 28, r.val < 21 → s.regs r = z.regs r) ∧
      (∀ u < b, s.mem (relBase + u) = relDepth b mk u) ∧
      (∀ a, ¬(relBase ≤ a ∧ a < relBase + b) → s.mem a = z.mem a) := by
  wram_exec * (disch := rmq_disch) [pm1RelFillCode, hz0, hz1, hzb, hzw0, hzw2]
  wram_loop_count
    (fun t s => t ≤ b - 1 ∧ s.regs w6 = relDepth b mk t ∧
      (∀ u ≤ t, s.mem (relBase + u) = relDepth b mk u) ∧
      (∀ a, ¬(relBase ≤ a ∧ a < relBase + (t + 1)) → s.mem a = z.mem a))
    limit (b - 1) cost 9 [Nat.zero_le]
  · refine ⟨by wram_simp [relDepth], fun u hu => ?_, fun a ha => by wram_simp (disch := rmq_disch)⟩
    have hu0 : u = 0 := by rmq_nat
    subst hu0
    wram_simp (disch := rmq_disch) [relDepth]
  · intro t hlt vr mem ht ⟨ht_le, hsw6, hsm, hsout⟩
    have hbit_eq : (mk >>> t) &&& 1 = if mk.testBit t then 1 else 0 := by
      rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
      have hmod : mk / 2 ^ t % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h : mk / 2 ^ t % 2 = 1
      · simp [h]
      · have h0' : mk / 2 ^ t % 2 = 0 := by rmq_nat
        simp [h0']
    have hrel_bnd := relDepth_bounds b mk t (by rmq_nat)
    have hbit_le : (mk >>> t) &&& 1 ≤ 1 := Nat.and_le_right
    wram_exec * -split (disch := rmq_disch) [hz1, hzw0, hzw2, ht, hsw6, hbit_eq]
    refine WP.cut (fun s1 T1 => T1 ≤ 3 ∧ s1.mem = mem ∧ s1.regs one = 1 ∧
        s1.regs w0 = relBase ∧ s1.regs w3 = t ∧ s1.regs w6 = relDepth b mk (t + 1)) ?_ ?_
    · wram_exec * (disch := rmq_disch) [hz1, hzw0, hzw2, ht, hsw6, hbit_eq]
      · have htb : mk.testBit t = true := by
          cases h : mk.testBit t <;> simp_all
        refine ⟨by wram_simp, by wram_simp [hz1], by wram_simp [hzw0],
          by wram_simp [ht], by wram_simp [relDepth, htb]⟩
      · have htb : mk.testBit t = false := by
          cases h : mk.testBit t <;> simp_all
        refine ⟨by wram_simp, by wram_simp [hz1], by wram_simp [hzw0],
          by wram_simp [ht], by wram_simp [relDepth, htb, Bool.false_eq_true]⟩
    · intro s1 T1 ⟨hT1, hs1m, hs1_1, hs1_w0, hs1_w3, hs1_w6⟩
      wram_exec * (disch := rmq_disch) [hs1_1, hs1_w0, hs1_w3, hs1_w6]
      refine ⟨by wram_simp, by rmq_nat, by wram_simp [hs1_w6], fun u hu => ?_, fun a ha => ?_⟩
      · by_cases hue : u = t + 1
        · subst hue
          wram_simp
        · wram_simp (disch := rmq_disch) [hs1m]
          exact hsm u (by rmq_nat)
      · wram_simp (disch := rmq_disch) [hs1m]
        exact hsout a (by rmq_nat)
  · intro vr mem _ ⟨_, _, hsm, hsout⟩
    refine ⟨by rmq_nat, fun r hr => ?_, fun u hu => hsm u (by rmq_nat),
      fun a ha => hsout a (by rmq_nat [Nat.sub_add_cancel hb])⟩
    obtain ⟨hr3, hr4, hr6⟩ : r ≠ w3 ∧ r ≠ w4 ∧ r ≠ w6 := by
      revert r hr
      decide +kernel
    rw [Data.havoc_regs_of_preserves (by
      revert r hr
      decide +kernel)]
    wram_simp [hr3, hr4, hr6]

private theorem pm1MicroJLoop_spec {w b relBase rowBase mk ii : ℕ}
    (hii : ii < b) (hdisj : relBase + b ≤ rowBase)
    (hfit_row : Fits w (rowBase + b))
    {s : Data 28}
    (hs1 : s.regs one = 1) (hsb : s.regs blkSize = b)
    (hsw0 : s.regs w0 = relBase) (hsw3 : s.regs w3 = ii) (hsw7 : s.regs w7 = rowBase)
    (hsrel : ∀ u < b, s.mem (relBase + u) = relDepth b mk u) :
    ∃ t, ExecWithin w pm1MicroJLoop s t (14 * b + 6) ∧
      (∀ r : Fin 28, r.val < 22 ∨ r = w7 → t.regs r = s.regs r) ∧
      (∀ j' < b, ii ≤ j' → t.mem (rowBase + j') = microEntry b mk ii j') ∧
      (∀ a, ¬(rowBase + ii ≤ a ∧ a < rowBase + b) → t.mem a = s.mem a) := by
  have hmem_ii : s.mem (relBase + ii) = relDepth b mk ii := hsrel ii hii
  wram_exec * (disch := rmq_disch) [pm1MicroJLoop, hs1, hsb, hsw0, hsw3, hsw7, hmem_ii]
  wram_loop_count
    (fun jj t => ii ≤ jj ∧ jj ≤ b ∧
      (∀ _ : ii < jj, t.regs w5 = microEntry b mk ii (jj - 1) ∧
        t.regs w6 = relDepth b mk (microEntry b mk ii (jj - 1))) ∧
      (jj = ii → t.regs w5 = ii ∧ t.regs w6 = relDepth b mk ii) ∧
      (∀ j' < jj, ii ≤ j' → t.mem (rowBase + j') = microEntry b mk ii j') ∧
      (∀ a, ¬(rowBase + ii ≤ a ∧ a < rowBase + jj) → t.mem a = s.mem a))
    limit b cost 12 [hsb, hsw3]
  · exact ⟨le_rfl, hii.le, fun _ h1 h2 => absurd h1 (by rmq_nat)⟩
  · intro jj hjj_lt vr mem hjj ⟨hjj_ge, hjj_le, htpos, hteq, htmic, htout⟩
    have hmem_jj : mem (relBase + jj) = relDepth b mk jj := by
      rw [htout _ (by rmq_nat)]
      exact hsrel jj hjj_lt
    have hstep_val :
        (if relDepth b mk jj < vr w6 then jj else vr w5) = microEntry b mk ii jj := by
      by_cases hji : jj = ii
      · obtain ⟨h5, h6⟩ := hteq hji
        rw [h5, h6, hji]
        simp [microEntry, rmqArgmin, rmqArgminAux]
      · obtain ⟨h5, h6⟩ := htpos (by rmq_nat)
        rw [h5, h6]
        have hd : jj - ii = (jj - 1 - ii) + 1 := by rmq_nat
        have hjj_eq : ii + (jj - 1 - ii) + 1 = jj := by rmq_nat
        unfold microEntry rmqArgmin
        rw [hd]
        dsimp only [rmqArgminAux]
        rw [hjj_eq]
    wram_exec * -split (disch := rmq_disch) [hs1, hsw0, hsw7, hjj, hmem_jj]
    refine WP.cut (fun t1 T1 => T1 ≤ 4 ∧ t1.mem = mem ∧ t1.regs one = 1 ∧
        t1.regs w4 = jj ∧ t1.regs w7 = rowBase ∧ t1.regs w5 = microEntry b mk ii jj ∧
        t1.regs w6 = relDepth b mk (microEntry b mk ii jj)) ?_ ?_
    · wram_exec * (disch := rmq_disch) [hs1, hsw0, hsw7, hjj, hmem_jj]
      · have hme : jj = microEntry b mk ii jj := by simpa only [hc, ↓reduceIte] using hstep_val
        refine ⟨by wram_simp, by wram_simp [hs1], by wram_simp [hjj],
          by wram_simp [hsw7],
          by
            wram_simp
            exact hme,
          by
            wram_simp
            rw [← hme]⟩
      · have hme : vr w5 = microEntry b mk ii jj := by simpa only [hc, ↓reduceIte] using hstep_val
        have hval_eq : vr w6 = relDepth b mk (microEntry b mk ii jj) := by
          by_cases hji : jj = ii
          · obtain ⟨h5, h6⟩ := hteq hji
            rw [← hme, h5, h6]
          · obtain ⟨h5, h6⟩ := htpos (by rmq_nat)
            rw [← hme, h5, h6]
        refine ⟨by wram_simp, by wram_simp [hs1], by wram_simp [hjj],
          by wram_simp [hsw7], by wram_simp [hme], by wram_simp [hval_eq]⟩
    · intro t1 T1 ⟨hT1, ht1m, ht1_1, ht1_w4, ht1_w7, ht1_w5, ht1_w6⟩
      wram_exec * (disch := rmq_disch) [ht1_1, ht1_w4, ht1_w7, ht1_w5, ht1_w6]
      refine ⟨by wram_simp, by rmq_nat, by rmq_nat,
        fun _ => ⟨by wram_simp [ht1_w5], by wram_simp [ht1_w6]⟩, fun h => absurd h (by rmq_nat),
        fun j' hj'1 hj'2 => ?_, fun a ha => ?_⟩
      · by_cases hje : j' = jj
        · subst hje
          wram_simp
        · wram_simp (disch := rmq_disch) [ht1m]
          exact htmic j' (by rmq_nat) hj'2
      · wram_simp (disch := rmq_disch) [ht1m]
        exact htout a (by rmq_nat)
  · intro vr mem _ ⟨_, _, _, _, htmic, htout⟩
    refine ⟨by rmq_nat, fun r hr => ?_, htmic, htout⟩
    obtain ⟨hr4, hr5, hr6, hr8⟩ : r ≠ w4 ∧ r ≠ w5 ∧ r ≠ w6 ∧ r ≠ w8 := by
      revert r hr
      decide +kernel
    rw [Data.havoc_regs_of_preserves (by
      revert r hr
      decide +kernel)]
    wram_simp [hr4, hr5, hr6, hr8]

private theorem pm1MicroILoop_spec {w b relBase mb mk : ℕ} (_hb : 1 ≤ b)
    (hdisj : relBase + b ≤ mb) (hfit_end : Fits w (mb + (mk + 1) * (b * b)))
    {s1 : Data 28}
    (hs0 : s1.regs zero = 0) (hs1 : s1.regs one = 1)
    (hsb : s1.regs blkSize = b) (hsbSq : s1.regs blkSq = b * b)
    (hsmb : s1.regs microBase = mb) (hsw0 : s1.regs w0 = relBase) (hsw2 : s1.regs w2 = mk)
    (hsrel : ∀ u < b, s1.mem (relBase + u) = relDepth b mk u) :
    ∃ s2, ExecWithin w pm1MicroILoop s1 s2 (14 * (b * b) + 10 * b + 5) ∧
      (∀ r : Fin 28, r.val < 21 → s2.regs r = s1.regs r) ∧
      (∀ i < b, ∀ j < b, i ≤ j →
        s2.mem (mb + (mk * b + i) * b + j) = microEntry b mk i j) ∧
      (∀ a, ¬(mb + mk * (b * b) ≤ a ∧ a < mb + (mk + 1) * (b * b)) → s2.mem a = s1.mem a) := by
  have hmk_le : mk * (b * b) + b * b = (mk + 1) * (b * b) := by rw [Nat.add_mul, Nat.one_mul]
  wram_exec * (disch := rmq_disch) [pm1MicroILoop, hs0, hs1, hsb, hsbSq, hsmb, hsw0, hsw2]
  wram_loop_count
    (fun ii s => ii ≤ b ∧ s.regs w7 = mb + (mk * b + ii) * b ∧
      (∀ u < b, s.mem (relBase + u) = relDepth b mk u) ∧
      (∀ i' < ii, ∀ j' < b, i' ≤ j' →
        s.mem (mb + (mk * b + i') * b + j') = microEntry b mk i' j') ∧
      (∀ a, ¬(mb + mk * (b * b) ≤ a ∧ a < mb + (mk * b + ii) * b) → s.mem a = s1.mem a))
    limit b cost (14 * b + 8) [hsb, Nat.zero_le]
  · exact ⟨by rw [Nat.mul_assoc], hsrel⟩
  · intro ii hii_lt vr mem hii ⟨hii_le, hsw7, hsrel', hsmic, hsout⟩
    have hrow_next : mb + (mk * b + ii) * b + b = mb + (mk * b + (ii + 1)) * b := by
      rw [Nat.add_assoc, ← Nat.add_assoc (mk * b) ii 1, Nat.add_mul (mk * b + ii) 1 b, Nat.one_mul]
    have hrow_le : (mk * b + (ii + 1)) * b ≤ (mk + 1) * (b * b) := by
      have h1 : (mk * b + (ii + 1)) * b ≤ (mk * b + b) * b := Nat.mul_le_mul_right b (by rmq_nat)
      have h2 : (mk * b + b) * b = (mk + 1) * (b * b) := by
        rw [Nat.add_mul, Nat.mul_assoc, hmk_le]
      rmq_nat
    have h_i1 : ii + 1 ≤ (mk + 1) * (b * b) :=
      le_trans (le_trans hii_lt (Nat.le_mul_self b)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos mk))
    wram_call (pm1MicroJLoop_spec (relBase := relBase)
        (rowBase := mb + (mk * b + ii) * b) (mk := mk)
        hii_lt (by rmq_nat) (by rmq_nat) (by wram_simp [hs1]) (by wram_simp [hsb])
        (by wram_simp [hsw0]) (by wram_simp [hii]) (by wram_simp [hsw7])
        (by simpa only [Data.havoc_mem] using hsrel')) with t ⟨htf, htmic, htout⟩
    have ht1 : t.regs one = 1 := (htf one (by decide)).trans (by wram_simp [hs1])
    have htb : t.regs blkSize = b := (htf blkSize (by decide)).trans (by wram_simp [hsb])
    have htw3 : t.regs w3 = ii := (htf w3 (by decide)).trans (by wram_simp [hii])
    have htw7 : t.regs w7 = mb + (mk * b + ii) * b :=
      (htf w7 (Or.inr rfl)).trans (by wram_simp [hsw7])
    wram_exec * (disch := rmq_disch) [ht1, htb, htw3, htw7]
    refine ⟨by wram_simp, by rmq_nat, by wram_simp [hrow_next],
      fun u hu => by wram_simp [htout (relBase + u) (by rmq_nat), hsrel' u hu],
      fun i' hi' j' hj' hij' => ?_, fun a ha => ?_⟩
    · wram_simp
      by_cases hie : i' = ii
      · subst hie
        exact htmic j' hj' hij'
      · have h1 : (mk * b + i') * b + b = (mk * b + (i' + 1)) * b := by
          rw [Nat.add_mul (mk * b) (i' + 1) b, Nat.add_mul i' 1 b, Nat.one_mul, Nat.add_mul,
            Nat.add_assoc]
        have h2 : (mk * b + (i' + 1)) * b ≤ (mk * b + ii) * b :=
          Nat.mul_le_mul_right b (by rmq_nat)
        rw [htout _ (by rmq_nat), Data.havoc_mem]
        exact hsmic i' (by rmq_nat) j' hj' hij'
    · wram_simp
      have hbase_le : mk * (b * b) ≤ (mk * b + ii) * b := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right b (Nat.le_add_right _ _)
      have ha_out : ¬(mb + (mk * b + ii) * b + ii ≤ a ∧ a < mb + (mk * b + ii) * b + b) := by
        rw [← hrow_next] at ha
        rmq_nat
      rw [htout a ha_out, Data.havoc_mem]
      exact hsout a (by rmq_nat [hrow_next])
  · intro vr mem _ ⟨_, _, _, hs2mic, hs2out⟩
    have hmul : (mk * b + b) * b = (mk + 1) * (b * b) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul mk 1 (b * b), Nat.one_mul]
    have htime : b * (14 * b + 8 + 2) = 14 * (b * b) + 10 * b := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm b 14 b]
      rmq_nat
    refine ⟨by rmq_nat [htime], fun r hr => ?_, hs2mic, fun a ha => hs2out a (hmul ▸ ha)⟩
    obtain ⟨hw3, hw7⟩ : r ≠ w3 ∧ r ≠ w7 := by
      revert r hr
      decide +kernel
    rw [Data.havoc_regs_of_preserves (by
      revert r hr
      decide +kernel)]
    wram_simp [hw3, hw7]

private theorem pm1MicroTableCode_spec {w m base : ℕ} (hm : 1 ≤ m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hb : x.regs blkSize = blockSize m) (hbSq : x.regs blkSq = blockSize m * blockSize m)
    (hnb : x.regs numBlk = numBlocks m) (hlog : x.regs logBase = base + paddedLen m) :
    ∃ y, ExecWithin w pm1MicroTableCode x y (56 * m + 12) ∧
      (∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
        y.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
          (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j) ∧
      (∀ a, ¬(base + paddedLen m + (numBlocks m + 1) ≤ a ∧
        a < base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m)) → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r ≠ microBase → r ≠ typeBase → r.val < 18 → y.regs r = x.regs r) ∧
      y.regs microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m ∧
      y.regs typeBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
        numMasks m * (blockSize m * blockSize m) := by
  set b := blockSize m
  set nb := numBlocks m
  set nm := numMasks m
  set relBase := base + paddedLen m + (nb + 1)
  set mb := relBase + b
  set tb := mb + nm * (b * b)
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hb_le : b ≤ m := blockSize_le hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmicro_le : nm * (b * b) ≤ m := microTableSize_le hm
  have hnm_pos : 1 ≤ nm := Nat.two_pow_pos _
  have hnm_le : nm ≤ m :=
    le_trans (Nat.le_mul_of_pos_right nm (Nat.mul_pos hb_pos hb_pos)) hmicro_le
  have hshl : 1 <<< (b - 1) = nm := by
    rw [Nat.shiftLeft_eq, one_mul]
    rfl
  wram_exec * (disch := rmq_disch) [pm1MicroTableCode, h0, h1, hb, hbSq, hnb, hlog, hshl]
  wram_loop_count
    (fun msk z =>
      (∀ mk < msk, ∀ i < b, ∀ j < b, i ≤ j →
        z.mem (mb + (mk * b + i) * b + j) = microEntry b mk i j) ∧
      (∀ a, ¬(relBase ≤ a ∧ a < mb + msk * (b * b)) → z.mem a = x.mem a))
    limit nm cost (54 * (b * b)) [Nat.zero_le]
  · intro mk hmsk_lt vr mem hmk ⟨hzmicro, hzout⟩
    have hmk_end : (mk + 1) * (b * b) ≤ nm * (b * b) := Nat.mul_le_mul_right _ (by rmq_nat)
    wram_call (pm1RelFillCode_spec (relBase := relBase) (mk := mk)
        hb_pos (by rmq_nat) (by rmq_nat) (by rmq_nat)
        (by wram_simp [h0]) (by wram_simp [h1]) (by wram_simp [hb])
        (by
          wram_simp [relBase]
          rmq_nat)
        (by wram_simp [hmk])) with s1 ⟨hs1f, hs1m, hs1out⟩
    have hs1_0 : s1.regs zero = 0 := (hs1f zero (by decide)).trans (by wram_simp [h0])
    have hs1_1 : s1.regs one = 1 := (hs1f one (by decide)).trans (by wram_simp [h1])
    have hs1_mb : s1.regs microBase = mb :=
      (hs1f microBase (by decide)).trans (by
        wram_simp [mb, relBase]
        rmq_nat)
    have hs1_w0 : s1.regs w0 = relBase :=
      (hs1f w0 (by decide)).trans (by
        wram_simp [relBase]
        rmq_nat)
    have hs1_w2 : s1.regs w2 = mk := (hs1f w2 (by decide)).trans (by wram_simp [hmk])
    wram_call (pm1MicroILoop_spec hb_pos (by rmq_nat) (by rmq_nat)
        hs1_0 hs1_1 ((hs1f blkSize (by decide)).trans (by wram_simp [hb]))
        ((hs1f blkSq (by decide)).trans (by wram_simp [hbSq]))
        hs1_mb hs1_w0 hs1_w2 hs1m) with s2 ⟨hs2f, hs2mic, hs2out⟩
    have hs2_1 : s2.regs one = 1 := (hs2f one (by decide)).trans hs1_1
    have hs2_w2 : s2.regs w2 = mk := (hs2f w2 (by decide)).trans hs1_w2
    wram_exec * (disch := rmq_disch) [hs2_1, hs2_w2]
    have htime : 11 * (b - 1) + 6 + (14 * (b * b) + 10 * b + 5) + 1 ≤ 54 * (b * b) := by
      rmq_nat [Nat.le_mul_self b, Nat.mul_pos hb_pos hb_pos]
    refine ⟨by rmq_nat, by wram_simp, fun mk' hmk' i hi j hj hij => ?_, fun a ha => ?_⟩
    · wram_simp
      by_cases hmke : mk' = mk
      · subst hmke
        exact hs2mic i hi j hj hij
      · have hbound := microIdx_lt (by rmq_nat : mk' < mk) hi hj
        rw [hs2out _ (by rmq_nat), hs1out _ (by rmq_nat), Data.havoc_mem]
        exact hzmicro mk' (by rmq_nat) i hi j hj hij
    · wram_simp
      have hmul : (mk + 1) * (b * b) = mk * (b * b) + b * b := by rw [Nat.add_mul, Nat.one_mul]
      rw [hs2out a (by rmq_nat), hs1out a (by rmq_nat), Data.havoc_mem]
      exact hzout a (by rmq_nat)
  · intro vr mem _ ⟨hymic, hyout⟩
    have htime : 8 + (nm * (54 * (b * b) + 2) + 2) ≤ 56 * m + 12 := by
      have h1 : nm * (54 * (b * b) + 2) = 54 * (nm * (b * b)) + 2 * nm := by
        rw [Nat.mul_add, Nat.mul_left_comm nm 54 (b * b), Nat.mul_comm nm 2]
      rmq_nat [h1]
    refine ⟨by rmq_nat, hymic, hyout, fun r hrm hrt hr18 => ?_,
      by
        wram_simp [mb, relBase]
        rmq_nat,
      by
        wram_simp [tb, mb, relBase]
        rmq_nat⟩
    have hpres : Code.Preserves r
        (pm1RelFillCode.seq (pm1MicroILoop.seq (Code.op (Op.bin BinOp.add w2 w2 one)))) := by
      revert r hrm hrt hr18
      decide +kernel
    obtain ⟨hw0, hw1, hw2, hw8⟩ : r ≠ w0 ∧ r ≠ w1 ∧ r ≠ w2 ∧ r ≠ w8 := by
      revert r hr18
      decide +kernel
    rw [Data.havoc_regs_of_preserves hpres]
    wram_simp [hw0, hw1, hw2, hw8, hrm, hrt]

/-- Execution certificate for `pm1MicroPreprocCode`: fills the padded depth array, floor-`log₂`
table, and Four-Russians micro-block table in `83 * m + 43` instructions. -/
theorem pm1MicroPreprocCode_spec {w m depthBase base : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hdisj : depthBase + m ≤ base)
    (hfit : Fits w (base + 10 * m + 2)) (hfitD : Fits w (D (m - 1) + blockSize m))
    {x : Data 28}
    (hD : ∀ i < m, x.mem (depthBase + i) = D i)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hm_reg : x.regs mLen = m) (hw0 : x.regs w0 = depthBase) (hw1 : x.regs w1 = base) :
    ∃ y, ExecWithin w pm1MicroPreprocCode x y (83 * m + 43) ∧
      (∀ i < paddedLen m, y.mem (base + i) = padDepth D m i) ∧
      (∀ i ≤ numBlocks m, y.mem (base + paddedLen m + i) = Nat.log 2 i) ∧
      (∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
        y.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
          (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m)) → y.mem a = x.mem a) ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs mLen = m ∧
      y.regs blkSize = blockSize m ∧ y.regs blkSq = blockSize m * blockSize m ∧
      y.regs numBlk = numBlocks m ∧ y.regs padBase = base ∧
      y.regs logBase = base + paddedLen m ∧
      y.regs microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m ∧
      y.regs typeBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
        numMasks m * (blockSize m * blockSize m) ∧
      (∀ r : Fin 28, 12 ≤ r.val → r.val < 18 → y.regs r = x.regs r) := by
  obtain ⟨y1, he1, hm1, hr1, hw01, hb1, hbsq1, hnb1, hw41, hpad1, hlog1⟩ :=
    pm1BlockParamsCode_spec hm hfit h0 h1 h2 hm_reg hw0 hw1
  have hr1_0 : y1.regs zero = 0 := (hr1 zero (by decide)).trans h0
  have hr1_1 : y1.regs one = 1 := (hr1 one (by decide)).trans h1
  have hr1_2 : y1.regs two = 2 := (hr1 two (by decide)).trans h2
  have hr1_m : y1.regs mLen = m := (hr1 mLen (by decide)).trans hm_reg
  obtain ⟨y2, he2, hpad2, hout2, hr2⟩ :=
    pm1PadCopyCode_spec hm hdisj hfit hfitD (hm1 ▸ hD) hr1_0 hr1_1 hr1_m hw01 hpad1 hw41
  obtain ⟨y3, he3, hlog3, hout3, hr3⟩ :=
    pm1LogTableCode_spec hm hfit ((hr2 zero (by decide)).trans hr1_0)
      ((hr2 one (by decide)).trans hr1_1) ((hr2 two (by decide)).trans hr1_2)
      ((hr2 numBlk (by decide)).trans hnb1) ((hr2 logBase (by decide)).trans hlog1)
  obtain ⟨y4, he4, hmic4, hout4, hr4, hmb4, htb4⟩ :=
    pm1MicroTableCode_spec hm hfit
      ((hr3 zero (by decide)).trans ((hr2 zero (by decide)).trans hr1_0))
      ((hr3 one (by decide)).trans ((hr2 one (by decide)).trans hr1_1))
      ((hr3 blkSize (by decide)).trans ((hr2 blkSize (by decide)).trans hb1))
      ((hr3 blkSq (by decide)).trans ((hr2 blkSq (by decide)).trans hbsq1))
      ((hr3 numBlk (by decide)).trans ((hr2 numBlk (by decide)).trans hnb1))
      ((hr3 logBase (by decide)).trans ((hr2 logBase (by decide)).trans hlog1))
  have hkeep : ∀ r : Fin 28, r ≠ microBase → r ≠ typeBase → r.val < 18 →
      y4.regs r = y1.regs r := fun r hrm hrt hr18 =>
    (hr4 r hrm hrt hr18).trans ((hr3 r hr18).trans (hr2 r hr18))
  refine ⟨y4, (he1.seq (he2.seq (he3.seq he4))).mono (by rmq_nat),
    fun i hi => ?_, fun i hi => ?_, hmic4, fun a ha => ?_,
    (hkeep zero (by decide) (by decide) (by decide)).trans hr1_0,
    (hkeep one (by decide) (by decide) (by decide)).trans hr1_1,
    (hkeep two (by decide) (by decide) (by decide)).trans hr1_2,
    (hkeep mLen (by decide) (by decide) (by decide)).trans hr1_m,
    (hkeep blkSize (by decide) (by decide) (by decide)).trans hb1,
    (hkeep blkSq (by decide) (by decide) (by decide)).trans hbsq1,
    (hkeep numBlk (by decide) (by decide) (by decide)).trans hnb1,
    (hkeep padBase (by decide) (by decide) (by decide)).trans hpad1,
    (hkeep logBase (by decide) (by decide) (by decide)).trans hlog1,
    hmb4, htb4, fun r hr12 hr18 => ?_⟩
  · rw [hout4 _ (by rmq_nat), hout3 _ (by rmq_nat)]
    exact hpad2 i hi
  · rw [hout4 _ (by rmq_nat)]
    exact hlog3 i hi
  · rw [hout4 a (by rmq_nat), hout3 a (by rmq_nat), hout2 a (by rmq_nat), hm1]
  · have hrm : r ≠ microBase := Fin.ne_of_val_ne (by rmq_nat)
    have hrt : r ≠ typeBase := Fin.ne_of_val_ne (by rmq_nat)
    exact (hkeep r hrm hrt hr18).trans (hr1 r (Or.inr ⟨hr12, hr18⟩))

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender
