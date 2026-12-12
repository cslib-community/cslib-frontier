/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Communication.KRWCommon
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.CompleteRows
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unshared XOR-KRW Composition, `P ⊄ NC¹` Reduction, and `U_n ⊞ KW_g` Embedding

Formalizes Mihajlin–Smal's unshared XOR-KRW composition framework [MihajlinSmal2021]:

* Unshared blockwise XOR-composition `xorBlockCompose f g X Y = f (i ↦ X i + g (Y i))` for
  `f : BooleanFunction (d * m)` and vector function `g : BitString m → BitString m` (at `d = 1`,
  `(f ⊞ g)(x, y) = f (x + g y)` with no shared-mask promise), its KW game `xorKWCompose f g`,
  exact XOR-shift depth invariance `formulaDepth (fun w => g (w + z)) = formulaDepth g`,
  `formulaDepth f ≤ formulaDepth (xorComposeFn f g)`, and exact equality
  `CC(xorKWCompose f g) = formulaDepth (xorComposeFn f g)`.
* Explicit polynomial-time iterated unshared XOR-composition language
  `iterXorKrwLang ∈ P encBits` taking `k` vector truth tables `g_1, ..., g_k : BitString m →
  BitString m` and a `(2 ^ k * m)`-bit input, proving Mihajlin–Smal's reduction
  `WeakXORKRWConjecture → ∃ L ∈ P encBits, L ∉ NC 1`.
* Exact embedding of `urXorFuncCompose n g` (`U_n ⊞ KW_g` for `g : BitString n → BitString n`)
  into `krwURFuncCompose n G` (`U_n ⋄_{KRW} KW_G` for a single Boolean function `G` on
  `1 + Nat.clog 2 n + n` bits).

## Main definitions

* `Cslib.Communication.xorBlockCompose`, `Cslib.Communication.xorComposeFn`,
  `Cslib.Communication.xorKWCompose`, `Cslib.Communication.WeakXORKRWConjecture`,
  `Cslib.Communication.vecTableFn`, `Cslib.Communication.vecTableOfFn`,
  `Cslib.Communication.iterXorFn`, `Cslib.Communication.xorKrwBlockSize`,
  `Cslib.Communication.xorKrwDepthParam`, `Cslib.Communication.iterXorKrwSlice`,
  `Cslib.Communication.iterXorKrwLang`, `Cslib.Communication.krwURFuncCompose`,
  `Cslib.Communication.urXorFuncCompose`, `Cslib.Communication.urXorScalarFn`:
  XOR-KRW composition, polynomial-time iterated language, and universal-with-function composition
  relations [MihajlinSmal2021].

## Main results

* `Cslib.Communication.formulaDepth_comp_add`,
  `Cslib.Communication.formulaDepth_le_formulaDepth_xorComposeFn`,
  `Cslib.Communication.ecomplexity_xorKWCompose_eq_formulaDepth_xorComposeFn`: XOR-shift depth
  invariance and exact unshared `f ⊞ g` KW equivalence.
* `Cslib.Communication.iterXorKrwLang_mem_P`,
  `Cslib.Communication.iterXorKrwLang_notMem_NC_one_of_weakXORKRW`,
  `Cslib.Communication.exists_mem_P_notMem_NC_one_of_weakXORKRW`: polynomial-time uniformity and
  conditional separation `WeakXORKRWConjecture → P ⊄ NC¹` [MihajlinSmal2021].
* `Cslib.Communication.ecomplexity_urXorFuncCompose_le_krwURFuncCompose`: zero-overhead embedding
  `U_n ⊞ KW_g ≤ U_n ⋄_{KRW} KW_G` [MihajlinSmal2021].

## References

* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [I. Mihajlin and A. V. Smal, *Toward Better Depth Lower Bounds: The XOR-KRW
  Conjecture*][MihajlinSmal2021]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.BooleanFunction Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM
open scoped Cslib.Circuits

section XORKRW

/-- **Unshared blockwise XOR-composition `(f ⊞ g)(X, Y) = f (i ↦ X i + g (Y i))`**
[MihajlinSmal2021]: for `f : BooleanFunction (d * m)` and vector function
`g : BitString m → BitString m`, Alice and Bob hold independent (unshared) `d`-block inputs
`(X, Y)`. At `d = 1`, this is `(f ⊞ g)(x, y) = f (x + g y)`. -/
@[expose] def xorBlockCompose {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) (X Y : Fin d → BitString m) : Bool :=
  f (blocksEquiv.symm fun i => X i + g (Y i))

/-- Uncurried Boolean function `xorComposeFn f g : BooleanFunction (d * m + d * m)` computing
`xorBlockCompose f g (block X) (block Y)` on two independent `d * m`-bit halves `(X, Y)`
[MihajlinSmal2021]. -/
@[expose] def xorComposeFn {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) : BooleanFunction (d * m + d * m) :=
  fun w => xorBlockCompose f g (BitString.block (fstBits w)) (BitString.block (sndBits w))

/-- Evaluating `xorComposeFn` on the concatenation of two `d * m`-bit strings recovers
`xorBlockCompose` on their block decompositions. -/
@[simp] theorem xorComposeFn_append {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) (X Y : BitString (d * m)) :
    xorComposeFn f g (Fin.append X Y) =
      xorBlockCompose f g (BitString.block X) (BitString.block Y) := by
  simp only [xorComposeFn, fstBits_append, sndBits_append]

/-- **Unshared XOR-KRW communication game `xorKWCompose f g` (`KW_{f ⊞ g}`)** [MihajlinSmal2021]:
Alice holds `(X, Y)` with `xorBlockCompose f g X Y = true` and Bob holds `(X', Y')` with
`xorBlockCompose f g X' Y' = false` (with NO shared-mask promise between `X` and `X'`); they must
output either `Sum.inl (i, j)` with `DiffersAt (X i) (X' i) j` or `Sum.inr (i, j)` with
`DiffersAt (Y i) (Y' i) j`. -/
def xorKWCompose {d m : ℕ} (f : BooleanFunction (d * m)) (g : BitString m → BitString m)
    (a b : (Fin d → BitString m) × (Fin d → BitString m))
    (out : (Fin d × Fin m) ⊕ (Fin d × Fin m)) : Prop :=
  (xorBlockCompose f g a.1 a.2 = true ∧ xorBlockCompose f g b.1 b.2 = false) →
    match out with
    | .inl p => DiffersAt (a.1 p.1) (b.1 p.1) p.2
    | .inr p => DiffersAt (a.2 p.1) (b.2 p.1) p.2

@[simp] theorem xorKWCompose_iff {d m : ℕ} {f : BooleanFunction (d * m)}
    {g : BitString m → BitString m}
    {a b : (Fin d → BitString m) × (Fin d → BitString m)}
    {out : (Fin d × Fin m) ⊕ (Fin d × Fin m)} :
    xorKWCompose f g a b out ↔
      ((xorBlockCompose f g a.1 a.2 = true ∧ xorBlockCompose f g b.1 b.2 = false) →
        match out with
        | .inl p => DiffersAt (a.1 p.1) (b.1 p.1) p.2
        | .inr p => DiffersAt (a.2 p.1) (b.2 p.1) p.2) :=
  Iff.rfl

/-- **Exact XOR-shift invariance of De Morgan formula depth:** shifting inputs by any mask
`z : BitString n` preserves `formulaDepth` identically, because literal negations have binary cost
`0`. -/
theorem formulaDepth_comp_add {n : ℕ} (g : BooleanFunction n) (z : BitString n) :
    formulaDepth (fun w : BitString n => g (w + z)) = formulaDepth g := by
  have hle (h : BooleanFunction n) (s : BitString n) :
      formulaDepth (fun w => h (w + s)) ≤ formulaDepth h :=
    formulaDepth_le_of_literal_sub
      (fun i : Fin n => if s i then (Cslib.Circuits.Formula.input i).not
        else Cslib.Circuits.Formula.input i)
      (fun i => by cases s i <;> simp [Cslib.Circuits.Formula.depthWith_not, binaryCost_not])
      fun w => by
        congr 1
        funext i
        cases hsi : s i <;>
          simp only [hsi, Bool.false_eq_true, ↓reduceIte, Cslib.Circuits.Formula.eval_not,
            Cslib.Circuits.Formula.eval_input, Pi.add_apply, Bool.add_eq_xor] <;>
          cases w i <;> decide
  refine le_antisymm (hle g z) ?_
  have hinv : (fun w : BitString n => g ((w + z) + z)) = g := funext fun w => by
    rw [BitString.add_cancel_right]
  simpa only [hinv] using hle (fun w => g (w + z)) z

/-- Fixing `Y = 0` and shifting `X` by `g 0` embeds `f` into `xorComposeFn f g` without increasing
formula depth: `formulaDepth f ≤ formulaDepth (xorComposeFn f g)`. -/
theorem formulaDepth_le_formulaDepth_xorComposeFn {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) :
    formulaDepth f ≤ formulaDepth (xorComposeFn f g) := by
  let shift : BitString (d * m) := blocksEquiv.symm fun _ : Fin d => g 0
  rw [← formulaDepth_comp_add f shift]
  let sub : Fin (d * m + d * m) → Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature (d * m) :=
    fun k =>
      if hk : k.val < d * m then Cslib.Circuits.Formula.input ⟨k.val, hk⟩
      else Cslib.Circuits.Formula.const false
  refine formulaDepth_le_of_literal_sub sub
    (fun k => by
      dsimp only [sub]
      split_ifs <;>
        simp only [Cslib.Circuits.Formula.depthWith_input, Cslib.Circuits.Formula.depthWith_const,
          binaryCost_const])
    fun w => ?_
  dsimp only [xorComposeFn, xorBlockCompose]
  congr 1
  funext k
  have hX : fstBits (fun i : Fin (d * m + d * m) =>
      (sub i).eval Cslib.Circuits.Boolean.interpretation w) = w :=
    funext fun j => by
      simp only [fstBits_apply, sub, Fin.val_castAdd, j.isLt, ↓reduceDIte,
        Cslib.Circuits.Formula.eval_input]
  have hY : sndBits (fun i : Fin (d * m + d * m) =>
      (sub i).eval Cslib.Circuits.Boolean.interpretation w) = 0 := funext fun j => by
    have hge : ¬ (d * m + j.val < d * m) := by omega
    simp only [sndBits_apply, sub, Fin.val_natAdd, hge, ↓reduceDIte,
      Cslib.Circuits.Formula.eval_const]
    rfl
  rw [hX, hY]
  simp only [blocksEquiv_symm_apply, Pi.add_apply, BitString.block_apply, shift]
  have hzero : BitString.block (0 : BitString (d * m)) (finProdFinEquiv.symm k).1 = 0 :=
    funext fun _ => rfl
  rw [hzero, Equiv.apply_symm_apply]

/-- **Exact equivalence `CC(xorKWCompose f g) = formulaDepth (xorComposeFn f g)`:** the unshared
communication game `xorKWCompose f g` is isomorphic to the Karchmer–Wigderson game of
`xorComposeFn f g` on `d * m + d * m` bits. -/
theorem ecomplexity_xorKWCompose_eq_formulaDepth_xorComposeFn {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (f : BooleanFunction (d * m)) (g : BitString m → BitString m) :
    Protocol.ecomplexity (xorKWCompose f g) Set.univ Set.univ =
      (formulaDepth (xorComposeFn f g) : ℕ∞) := by
  have hpos : 0 < d * m + d * m := Nat.add_pos_left (Nat.mul_pos hd hm) _
  have : NeZero (d * m + d * m) := ⟨Nat.ne_of_gt hpos⟩
  rw [formulaDepth_eq_ecomplexity (xorComposeFn f g)]
  let embed (a : (Fin d → BitString m) × (Fin d → BitString m)) : BitString (d * m + d * m) :=
    Fin.append (blocksEquiv.symm a.1) (blocksEquiv.symm a.2)
  let unembed (w : BitString (d * m + d * m)) : (Fin d → BitString m) × (Fin d → BitString m) :=
    (BitString.block (fstBits w), BitString.block (sndBits w))
  let decode (k : Fin (d * m + d * m)) : (Fin d × Fin m) ⊕ (Fin d × Fin m) :=
    (finSumFinEquiv.symm k).map finProdFinEquiv.symm finProdFinEquiv.symm
  let encode : (Fin d × Fin m) ⊕ (Fin d × Fin m) → Fin (d * m + d * m)
    | .inl p => Fin.castAdd (d * m) (finProdFinEquiv p)
    | .inr p => Fin.natAdd (d * m) (finProdFinEquiv p)
  have heval (a : (Fin d → BitString m) × (Fin d → BitString m)) :
      xorComposeFn f g (embed a) = xorBlockCompose f g a.1 a.2 := by
    simp only [embed, xorComposeFn_append, block_blocksEquiv_symm]
  apply le_antisymm
  · refine ecomplexity_le_of_comap_map embed embed decode fun a _ b _ k hk => ?_
    rw [xorKWCompose_iff]
    rintro ⟨ha, hb⟩
    have hdiff : embed a k ≠ embed b k := hk ((heval a).trans ha) ((heval b).trans hb)
    obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
    rcases k' with k₁ | k₂
    · simp only [embed, finSumFinEquiv_apply_left, Fin.append_left, blocksEquiv_symm_apply] at hdiff
      simpa only [decode, Equiv.symm_apply_apply, Sum.map_inl, differsAt_iff] using hdiff
    · simp only [embed, finSumFinEquiv_apply_right, Fin.append_right, blocksEquiv_symm_apply]
        at hdiff
      simpa only [decode, Equiv.symm_apply_apply, Sum.map_inr, differsAt_iff] using hdiff
  · refine ecomplexity_le_of_comap_map unembed unembed encode fun x hx y hy z hz => ?_
    have hres := (xorKWCompose_iff.mp (hz trivial trivial)) ⟨hx, hy⟩
    cases z with
    | inl idx | inr idx =>
      simpa only [encode, unembed, BitString.block_apply, fstBits_apply, sndBits_apply,
        differsAt_iff] using hres

/-- **Weak XOR-KRW composition conjecture** [MihajlinSmal2021]: there exist `ε > 0` and `c : ℝ`
such that for all `1 ≤ d`, `1 ≤ m`, and every surjective `f : BooleanFunction (d * m)`, there
exists a vector function `g : BitString m → BitString m` satisfying
`formulaDepth f + ε * m ≤ CC(xorKWCompose f g) + c` (equivalently
`formulaDepth f + ε * m ≤ formulaDepth (xorComposeFn f g) + c`).
This conjecture is open and is stated as a hypothesis, not an axiom. -/
@[expose] def WeakXORKRWConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, ∀ {d m : ℕ} (f : BooleanFunction (d * m)),
    1 ≤ d → 1 ≤ m → Function.Surjective f →
    ∃ g : BitString m → BitString m,
      (formulaDepth f : ℝ) + ε * (m : ℝ) ≤
        ((Protocol.ecomplexity (xorKWCompose f g) Set.univ Set.univ).toNat : ℝ) + c

/-- Decode a flat `(2 ^ m * m)`-bit truth table `T` as a vector function
`BitString m → BitString m`: on input `y : BitString m`, coordinate `j : Fin m` looks up bit
`finProdFinEquiv (idx, j)` of `T`, where `idx = binaryValue (List.ofFn y)`. -/
@[expose] def vecTableFn (m : ℕ) (T : BitString (2 ^ m * m)) : BitString m → BitString m :=
  fun y j => tableFn m (fun idx : Fin (2 ^ m) => T (finProdFinEquiv (idx, j))) y

/-- Encode any vector function `g : BitString m → BitString m` as a `(2 ^ m * m)`-bit string. -/
@[expose] def vecTableOfFn {m : ℕ} (g : BitString m → BitString m) : BitString (2 ^ m * m) :=
  blocksEquiv.symm fun idx : Fin (2 ^ m) => g (ofList m (binaryWord m idx.val))

@[simp] theorem vecTableFn_vecTableOfFn {m : ℕ} (g : BitString m → BitString m) (y : BitString m) :
    vecTableFn m (vecTableOfFn g) y = g y := by
  funext j
  dsimp only [vecTableFn, vecTableOfFn]
  have hrow : (fun idx : Fin (2 ^ m) =>
      blocksEquiv.symm (fun idx' : Fin (2 ^ m) => g (ofList m (binaryWord m idx'.val)))
        (finProdFinEquiv (idx, j))) = tableOfFn (fun u => g u j) := by
    funext idx
    rw [blocksEquiv_symm_apply, Equiv.symm_apply_apply]
    rfl
  rw [hrow, tableFn_tableOfFn]

private theorem two_pow_succ_mul_eq (m k : ℕ) :
    2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m := by
  rw [pow_succ]
  ring

/-- `k`-fold iterated unshared XOR-composition `iterXorFn k gs : BooleanFunction (2 ^ k * m)`
applying `gs 0, ..., gs (k - 1) : BitString m → BitString m` from outermost to innermost layer
[MihajlinSmal2021]. -/
@[expose] def iterXorFn {m : ℕ} :
    (k : ℕ) → (Fin k → BitString m → BitString m) → BooleanFunction (2 ^ k * m)
  | 0, _ => fun x => if h : 0 < 2 ^ 0 * m then x ⟨0, h⟩ else false
  | k + 1, gs => fun w =>
      xorComposeFn (iterXorFn k (fun r => gs r.succ)) (gs 0) (fun i => w ⟨i.val, by
        rw [two_pow_succ_mul_eq]
        exact i.isLt⟩)

private theorem surjective_xorComposeFn {d m : ℕ} {f : BooleanFunction (d * m)}
    (g : BitString m → BitString m) (hf : Function.Surjective f) :
    Function.Surjective (xorComposeFn f g) := by
  intro b
  obtain ⟨u, hu⟩ := hf b
  let shift : BitString (d * m) := blocksEquiv.symm fun _ : Fin d => g 0
  let X : BitString (d * m) := u + shift
  refine ⟨Fin.append X 0, ?_⟩
  rw [xorComposeFn_append, xorBlockCompose, ← hu]
  congr 1
  funext k
  simp only [blocksEquiv_symm_apply, Pi.add_apply, BitString.block_apply, X, shift]
  have hzero : BitString.block (0 : BitString (d * m)) (finProdFinEquiv.symm k).1 = 0 :=
    funext fun _ => rfl
  rw [hzero, Equiv.apply_symm_apply]
  simp only [Bool.add_eq_xor]
  cases u k <;> cases g 0 (finProdFinEquiv.symm k).2 <;> decide

private theorem surjective_iterXorFn {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k : ℕ) (gs : Fin k → BitString m → BitString m), Function.Surjective (iterXorFn k gs)
  | 0, _ => fun b => ⟨fun _ => b, by
      dsimp only [iterXorFn]
      have hpos : 0 < 2 ^ 0 * m := by
        simp only [pow_zero, one_mul]
        omega
      simp only [hpos, ↓reduceDIte]⟩
  | k + 1, gs => by
      intro b
      obtain ⟨w, hw⟩ := surjective_xorComposeFn (gs 0) (surjective_iterXorFn hm k _) b
      refine ⟨fun i => w ⟨i.val, by
        rw [← two_pow_succ_mul_eq]
        exact i.isLt⟩, ?_⟩
      simpa only [iterXorFn] using hw

private theorem formulaDepth_iterXorFn_succ {m k : ℕ}
    (gs : Fin (k + 1) → BitString m → BitString m) :
    formulaDepth (iterXorFn (k + 1) gs) =
      formulaDepth (xorComposeFn (iterXorFn k (fun r => gs r.succ)) (gs 0)) :=
  have heq : 2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m := two_pow_succ_mul_eq m k
  le_antisymm
    (formulaDepth_le_of_literal_sub
      (fun i => Cslib.Circuits.Formula.input ⟨i.val, by
        rw [heq]
        exact i.isLt⟩)
      (fun _ => rfl) fun _ => rfl)
    (formulaDepth_le_of_literal_sub
      (fun i => Cslib.Circuits.Formula.input ⟨i.val, by
        rw [← heq]
        exact i.isLt⟩)
      (fun _ => rfl) fun _ => rfl)

/-- Block width `m(n) = ⌊log₂ n / 3⌋` for `iterXorKrwLang`. -/
@[expose] def xorKrwBlockSize (n : ℕ) : ℕ := Nat.log 2 n / 3

/-- Iteration depth `k(n) = ⌊log₂ n / 6⌋` for `iterXorKrwLang`. -/
@[expose] def xorKrwDepthParam (n : ℕ) : ℕ := Nat.log 2 n / 6

/-- Arity fit bound for `iterXorKrwLang`: `k * (2 ^ m * m) + 2 ^ k * m ≤ n` for all `n ≥ 4096`. -/
theorem xorKrwInputBound_le {n : ℕ} (hn : 4096 ≤ n) :
    xorKrwDepthParam n * (2 ^ xorKrwBlockSize n * xorKrwBlockSize n) +
      2 ^ xorKrwDepthParam n * xorKrwBlockSize n ≤ n := by
  set m := xorKrwBlockSize n
  set k := xorKrwDepthParam n
  have hlog12 : 12 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 12 ≤ n)
  have hm4 : 4 ≤ m := by
    change 4 ≤ Nat.log 2 n / 3
    omega
  have hkm : k ≤ m := by
    change Nat.log 2 n / 6 ≤ Nat.log 2 n / 3
    omega
  have hsq : m ^ 2 ≤ 2 ^ m := Nat.sq_le_two_pow hm4
  have htbl : k * (2 ^ m * m) ≤ 2 ^ (2 * m) := by
    have hkm2 : k * m ≤ 2 ^ m := (Nat.mul_le_mul_right m hkm).trans (by nlinarith)
    calc k * (2 ^ m * m) = (k * m) * 2 ^ m := by ring
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hkm2
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hleaf : 2 ^ k * m ≤ 2 ^ (2 * m) := by
    have h1 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hkm
    have h2 : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    calc 2 ^ k * m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h1 h2
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hsum : 2 ^ (2 * m) + 2 ^ (2 * m) ≤ 2 ^ (3 * m) := by
    have hexp : 2 * m + 1 ≤ 3 * m := by omega
    calc 2 ^ (2 * m) + 2 ^ (2 * m) = 2 ^ (2 * m + 1) := by
          rw [pow_succ]
          ring
      _ ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right two_pos hexp
  have h3m : 2 ^ (3 * m) ≤ n := two_pow_mul_log_div_le 3 (by omega)
  omega

/-- Slice `n` of the explicit unshared XOR-KRW iterated vector-table language: for `n ≥ 4096`,
reads `k` independent `(2 ^ m * m)`-bit vector truth tables `T_0, ..., T_{k-1}` followed by a
`(2 ^ k * m)`-bit leaf input `x`, and evaluates `iterXorFn k (r ↦ vecTableFn m (T r)) x`. -/
@[expose] def iterXorKrwSlice (n : ℕ) : BooleanFunction n :=
  if hn : 4096 ≤ n then
    let m := xorKrwBlockSize n
    let k := xorKrwDepthParam n
    have hb : k * (2 ^ m * m) + 2 ^ k * m ≤ n := xorKrwInputBound_le hn
    fun w =>
      let tablesFlat : BitString (k * (2 ^ m * m)) := fun i => w ⟨i.val, by omega⟩
      let x : BitString (2 ^ k * m) := fun i => w ⟨k * (2 ^ m * m) + i.val, by omega⟩
      iterXorFn k (fun r => vecTableFn m (BitString.block tablesFlat r)) x
  else
    fun _ => false

/-- Explicit polynomial-time unshared XOR-KRW iterated truth-table language
`Language.ofSlices iterXorKrwSlice` [MihajlinSmal2021]. -/
@[expose] def iterXorKrwLang : Language Bool :=
  Language.ofSlices iterXorKrwSlice

/-- One bottom-up unshared XOR-composition evaluation step on `(tablesRem, cur)`: pops the front
`(twoPowM * m)`-bit vector truth table `tbl`, evaluates it on every `m`-bit block of the second
half `right` of `cur`, flattens the resulting `m`-bit vectors, and XORs them with the first half
`left` of `cur`. -/
private def xorKrwListStep (m twoPowM : ℕ) (acc : List Bool × List Bool) :
    List Bool × List Bool :=
  let tblSize := twoPowM * m
  let tbl := acc.1.take tblSize
  let tablesNext := acc.1.drop tblSize
  let half := acc.2.length / 2
  let left := acc.2.take half
  let right := acc.2.drop half
  let rows := listRows (right.length / m) m right
  let gVec := rows.flatMap fun row =>
    (tbl.drop (boundedBinaryValue twoPowM row * m)).take m
  (tablesNext, left.zipWith xor gVec)

private theorem length_xorKrwListStep_le (m twoPowM : ℕ) (acc : List Bool × List Bool) :
    (xorKrwListStep m twoPowM acc).1.length ≤ acc.1.length ∧
      (xorKrwListStep m twoPowM acc).2.length ≤ acc.2.length := by
  refine ⟨?_, ?_⟩
  · simp only [xorKrwListStep, List.length_drop]
    exact Nat.sub_le _ _
  · simp only [xorKrwListStep, List.length_zipWith, List.length_take]
    exact (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)

private theorem length_iterate_xorKrwListStep_le (m twoPowM : ℕ) (acc : List Bool × List Bool) :
    ∀ i : ℕ, ((xorKrwListStep m twoPowM)^[i] acc).1.length ≤ acc.1.length ∧
      ((xorKrwListStep m twoPowM)^[i] acc).2.length ≤ acc.2.length
  | 0 => ⟨le_rfl, le_rfl⟩
  | i + 1 => by
      rw [Function.iterate_succ_apply']
      have h1 := length_xorKrwListStep_le m twoPowM ((xorKrwListStep m twoPowM)^[i] acc)
      have h2 := length_iterate_xorKrwListStep_le m twoPowM acc i
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem xorKrwListStep_ofFn {m j : ℕ} (hm : 0 < m) (T : BitString (2 ^ m * m))
    (tablesTail : List Bool) (x : BitString (2 ^ (j + 1) * m)) :
    xorKrwListStep m (2 ^ m) (List.ofFn T ++ tablesTail, List.ofFn x) =
      (tablesTail, List.ofFn (blocksEquiv.symm fun i : Fin (2 ^ j) =>
        BitString.block (fun k : Fin (2 ^ j * m) =>
            x ⟨k.val, by
              rw [two_pow_succ_mul_eq]
              omega⟩) i +
          vecTableFn m T (BitString.block (fun k : Fin (2 ^ j * m) =>
            x ⟨2 ^ j * m + k.val, by
              rw [two_pow_succ_mul_eq]
              omega⟩) i))) := by
  have hlen : 2 ^ (j + 1) * m = 2 ^ j * m + 2 ^ j * m := two_pow_succ_mul_eq m j
  have htakeT : (List.ofFn T ++ tablesTail).take (2 ^ m * m) = List.ofFn T := by
    rw [List.take_left' (List.length_ofFn)]
  have hdropT : (List.ofFn T ++ tablesTail).drop (2 ^ m * m) = tablesTail := by
    rw [List.drop_left' (List.length_ofFn)]
  have hhalf : (List.ofFn x).length / 2 = 2 ^ j * m := by
    rw [List.length_ofFn, hlen]
    omega
  let X : BitString (2 ^ j * m) := fun k => x ⟨k.val, by
    rw [hlen]
    omega⟩
  let Y : BitString (2 ^ j * m) := fun k => x ⟨2 ^ j * m + k.val, by
    rw [hlen]
    omega⟩
  have hleft : (List.ofFn x).take ((List.ofFn x).length / 2) = List.ofFn X := by
    rw [hhalf]
    simpa only [List.drop_zero, zero_add] using
      drop_take_ofFn x (off := 0) (len := 2 ^ j * m) (by omega)
  have hright : (List.ofFn x).drop ((List.ofFn x).length / 2) = List.ofFn Y := by
    rw [hhalf]
    have h := drop_take_ofFn x (off := 2 ^ j * m) (len := 2 ^ j * m) (by omega)
    have hdropLen : ((List.ofFn x).drop (2 ^ j * m)).length ≤ 2 ^ j * m := by
      rw [List.length_drop, List.length_ofFn]
      omega
    rwa [List.take_of_length_le hdropLen] at h
  dsimp only [xorKrwListStep]
  rw [htakeT, hdropT, hleft, hright]
  refine Prod.ext rfl ?_
  have hdiv : (List.ofFn Y).length / m = 2 ^ j := by
    rw [List.length_ofFn, Nat.mul_div_cancel _ hm]
  rw [hdiv, listRows_ofFn (k := 2 ^ j) (m := m) Y]
  have hrowLookup (i : Fin (2 ^ j)) :
      ((List.ofFn T).drop
        (boundedBinaryValue (2 ^ m) (List.ofFn (BitString.block Y i)) * m)).take m =
        List.ofFn (vecTableFn m T (BitString.block Y i)) := by
    have hlt : binaryValue (List.ofFn (BitString.block Y i)) < 2 ^ m := by
      simpa only [List.length_ofFn] using
        binaryValue_lt_two_pow (List.ofFn (BitString.block Y i))
    have hbd : boundedBinaryValue (2 ^ m) (List.ofFn (BitString.block Y i)) =
        binaryValue (List.ofFn (BitString.block Y i)) := by
      rw [boundedBinaryValue_eq, Nat.min_eq_right hlt.le]
    rw [hbd]
    refine List.ext_getElem ?_ fun r hr _ => ?_
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      have hmul : (binaryValue (List.ofFn (BitString.block Y i)) + 1) * m ≤ 2 ^ m * m :=
        Nat.mul_le_mul_right m hlt
      have hmul' : binaryValue (List.ofFn (BitString.block Y i)) * m + m ≤ 2 ^ m * m := by
        nlinarith
      omega
    · simp only [List.length_take, List.length_drop, List.length_ofFn] at hr
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, vecTableFn, tableFn]
      congr 1
      apply Fin.ext
      simp only [finProdFinEquiv, Equiv.coe_fn_mk]
      ring
  have hflat : (List.ofFn fun i : Fin (2 ^ j) => List.ofFn (BitString.block Y i)).flatMap
      (fun row => ((List.ofFn T).drop (boundedBinaryValue (2 ^ m) row * m)).take m) =
      List.ofFn (blocksEquiv.symm fun i : Fin (2 ^ j) => vecTableFn m T (BitString.block Y i)) := by
    have hflat_map (l : List (List Bool)) (f : List Bool → List Bool) :
        l.flatMap f = (l.map f).flatten := by
      rw [List.flatten_eq_flatMap, List.flatMap_map]
      rfl
    rw [hflat_map, List.map_ofFn]
    have hfn : (fun i : Fin (2 ^ j) =>
        ((List.ofFn T).drop
          (boundedBinaryValue (2 ^ m) (List.ofFn (BitString.block Y i)) * m)).take m) =
        fun i : Fin (2 ^ j) => List.ofFn (vecTableFn m T (BitString.block Y i)) :=
      funext hrowLookup
    rw [show ((fun row => ((List.ofFn T).drop (boundedBinaryValue (2 ^ m) row * m)).take m) ∘
        fun i : Fin (2 ^ j) => List.ofFn (BitString.block Y i)) =
        fun i : Fin (2 ^ j) => List.ofFn (vecTableFn m T (BitString.block Y i)) from hfn]
    exact (BitString.ofFn_blocksEquiv_symm _).symm
  rw [hflat]
  refine List.ext_getElem ?_ fun p hp _ => ?_
  · simp only [List.length_zipWith, List.length_ofFn, min_self]
  · simp only [List.length_zipWith, List.length_ofFn, min_self] at hp
    simp only [List.getElem_zipWith, List.getElem_ofFn, blocksEquiv_symm_apply, Pi.add_apply,
      Bool.add_eq_xor, BitString.block_apply, Prod.mk.eta, Equiv.apply_symm_apply, X, Y]

private theorem iterate_xorKrwListStep_ofFn {m : ℕ} (hm : 0 < m) :
    ∀ (k : ℕ) (Ts : Fin k → BitString (2 ^ m * m)) (x : BitString (2 ^ k * m)),
      (((xorKrwListStep m (2 ^ m))^[k]
          ((List.ofFn fun r : Fin k => List.ofFn (Ts r)).flatten, List.ofFn x)).2[0]?).getD false =
        iterXorFn k (fun r => vecTableFn m (Ts r)) x
  | 0, _, x => by
      have hpos : 0 < 2 ^ 0 * m := by
        simp only [pow_zero, one_mul]
        exact hm
      have hlen0 : 0 < (List.ofFn x).length := by
        rw [List.length_ofFn]
        exact hpos
      simp only [Function.iterate_zero, id_eq, iterXorFn, hpos, ↓reduceDIte,
        List.getElem?_eq_getElem hlen0, Option.getD_some, List.getElem_ofFn]
  | k + 1, Ts, x => by
      rw [Function.iterate_succ_apply, List.ofFn_succ, List.flatten_cons,
        xorKrwListStep_ofFn hm (Ts 0) _ x]
      exact iterate_xorKrwListStep_ofFn hm k (fun r => Ts r.succ) _

private theorem iterXorKrwSlice_ofList (w : List Bool) :
    iterXorKrwSlice w.length (ofList w.length w) =
      let m := xorKrwBlockSize w.length
      let k := xorKrwDepthParam w.length
      let tblTotal := k * (2 ^ m * m)
      if 4096 ≤ w.length then
        (((xorKrwListStep m (2 ^ m))^[k]
          (w.take tblTotal, (w.drop tblTotal).take (2 ^ k * m))).2[0]?).getD false
      else false := by
  dsimp only
  by_cases hn : 4096 ≤ w.length
  · simp only [iterXorKrwSlice, hn, ↓reduceDIte, ↓reduceIte]
    set m := xorKrwBlockSize w.length
    set k := xorKrwDepthParam w.length
    have hb : k * (2 ^ m * m) + 2 ^ k * m ≤ w.length := xorKrwInputBound_le hn
    have hmpos : 0 < m := by
      have hlog12 : 12 ≤ Nat.log 2 w.length :=
        Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 12 ≤ w.length)
      change 0 < Nat.log 2 w.length / 3
      omega
    have hTflat := drop_take_ofList_eq_ofFn w (off := 0) (len := k * (2 ^ m * m)) (by omega)
    simp only [List.drop_zero, zero_add] at hTflat
    have hT : w.take (k * (2 ^ m * m)) =
        (List.ofFn fun r : Fin k => List.ofFn (BitString.block
          (fun i : Fin (k * (2 ^ m * m)) => ofList w.length w ⟨i.val, by omega⟩) r)).flatten := by
      rw [hTflat, ← BitString.ofFn_blocksEquiv_symm, blocksEquiv_symm_block]
    have hx := drop_take_ofList_eq_ofFn w (off := k * (2 ^ m * m)) (len := 2 ^ k * m) hb
    rw [hT, hx, iterate_xorKrwListStep_ofFn hmpos k]
  · simp only [iterXorKrwSlice, hn, ↓reduceDIte, ↓reduceIte]

/-- Input to one `xorKrwListStep`: block size `m`, table length `2 ^ m`, remaining truth tables,
and current data bits. -/
structure XorKrwStepIn where
  /-- Block width `m`. -/
  blockSize : ℕ
  /-- Truth-table entry count `2 ^ m`. -/
  tableSize : ℕ
  /-- Remaining flattened vector truth tables. -/
  tables : List Bool
  /-- Current data bit list. -/
  data : List Bool

/-- Framing encoding of `XorKrwStepIn` as `(blockSize, (tableSize, (tables, data)))`. -/
public enc_structure encXorKrwStepIn : XorKrwStepIn where
  blockSize : encUnary,
  tableSize : encUnary,
  tables : encBits,
  data : encBits

private theorem computableInPolyTime_xorKrwListStep :
    ComputableInPolyTime
      (fun p : XorKrwStepIn => xorKrwListStep p.blockSize p.tableSize (p.tables, p.data))
      encXorKrwStepIn (encProd encBits encBits) := by
  have hrowsP : ComputableInPolyTime
      (fun p : XorKrwStepIn =>
        BitString.listRows ((p.data.drop (p.data.length / 2)).length / p.blockSize) p.blockSize
          (p.data.drop (p.data.length / 2)))
      encXorKrwStepIn (encList encBits) :=
    ComputableInPolyTime.bitsCompleteRowsWithInput (by polytime) (by polytime)
  have hlookup : ComputableInPolyTime
      (fun q : XorKrwStepIn × List Bool =>
        ((q.1.tables.take (q.1.tableSize * q.1.blockSize)).drop
          (boundedBinaryValue q.1.tableSize q.2 * q.1.blockSize)).take q.1.blockSize)
      (encProd encXorKrwStepIn encBits) encBits := by
    have hidxQ : ComputableInPolyTime
        (fun q : XorKrwStepIn × List Bool => boundedBinaryValue q.1.tableSize q.2)
        (encProd encXorKrwStepIn encBits) encUnary :=
      ComputableInPolyTime.bitsBoundedBinaryValueWithInput (by polytime) (by polytime)
    polytime
  have hflat : ComputableInPolyTime
      (fun p : XorKrwStepIn =>
        (BitString.listRows ((p.data.drop (p.data.length / 2)).length / p.blockSize) p.blockSize
          (p.data.drop (p.data.length / 2))).flatMap fun row =>
            ((p.tables.take (p.tableSize * p.blockSize)).drop
              (boundedBinaryValue p.tableSize row * p.blockSize)).take p.blockSize)
      encXorKrwStepIn encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput hrowsP hlookup
  polytime [xorKrwListStep]

/-- **Machine-checked polynomial-time uniformity (`iterXorKrwLang ∈ P encBits`)**:
`iterXorKrwLang` is decided in polynomial time on canonical multi-tape Turing machines. -/
theorem iterXorKrwLang_mem_P : (iterXorKrwLang : Set (List Bool)) ∈ P encBits := by
  have hm : ComputableInPolyTime (fun w : List Bool => xorKrwBlockSize w.length)
      encBits encUnary := polyTime_log_div 3
  have hk : ComputableInPolyTime (fun w : List Bool => xorKrwDepthParam w.length)
      encBits encUnary := polyTime_log_div 6
  have htwoPow : ComputableInPolyTime
      (fun w : List Bool => 2 ^ xorKrwBlockSize w.length) encBits encUnary :=
    polyTime_two_pow_log_div 3
  have htwoPowK : ComputableInPolyTime
      (fun w : List Bool => 2 ^ xorKrwDepthParam w.length) encBits encUnary :=
    polyTime_two_pow_log_div 6
  let encState : List Bool × List Bool ↪ List Bool := encProd encBits encBits
  let initPair (w : List Bool) : List Bool × List Bool :=
    let tblTotal := xorKrwDepthParam w.length *
      (2 ^ xorKrwBlockSize w.length * xorKrwBlockSize w.length)
    (w.take tblTotal,
      (w.drop tblTotal).take (2 ^ xorKrwDepthParam w.length * xorKrwBlockSize w.length))
  have hinit : ComputableInPolyTime initPair encBits encState := by
    polytime [initPair]
  have hpar : ComputableInPolyTime
      (fun w : List Bool => (xorKrwBlockSize w.length, 2 ^ xorKrwBlockSize w.length))
      encBits (encProd encUnary encUnary) := by
    polytime
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => xorKrwListStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encState) encState := by
    have hmk : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (List Bool × List Bool) => XorKrwStepIn.mk p.1.1 p.1.2 p.2.1 p.2.2)
        (encProd (encProd encUnary encUnary) encState) encXorKrwStepIn := by
      polytime
    exact computableInPolyTime_xorKrwListStep.comp hmk
  have hbound : ComputableInPolyTime (fun w : List Bool => 4 * w.length + 4) encBits encUnary := by
    polytime
  exact ofSlices_mem_P_of_iteratedHead iterXorKrwSlice 4096 (encProd encUnary encUnary) encState
    (fun w => (xorKrwBlockSize w.length, 2 ^ xorKrwBlockSize w.length))
    (fun w => xorKrwDepthParam w.length)
    initPair
    (fun p => xorKrwListStep p.1 p.2) Prod.snd hpar hk hinit hstep (by polytime)
    (fun w => 4 * w.length + 4)
    (by simpa only [encUnary_apply, List.length_replicate] using hbound.polyBounded)
    (fun w i _ => by
      have hle := length_iterate_xorKrwListStep_le (xorKrwBlockSize w.length)
        (2 ^ xorKrwBlockSize w.length) (initPair w) i
      have h1 : (initPair w).1.length ≤ w.length := by
        dsimp only [initPair]
        rw [List.length_take]
        exact Nat.min_le_right _ _
      have h2 : (initPair w).2.length ≤ w.length := by
        dsimp only [initPair]
        rw [List.length_take, List.length_drop]
        exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _)
      dsimp only [encState]
      simp only [encProd_apply, List.length_append, length_delimit, encBits_apply]
      omega)
    iterXorKrwSlice_ofList

/-- Unconditional restriction lower bound: fixing the `k` vector truth tables of
`iterXorKrwSlice n` to `vecTableOfFn (gs r)` embeds `iterXorFn k gs` without increasing formula
depth. -/
private theorem formulaDepth_iterXorFn_le_iterXorKrwSlice {n : ℕ} (hn : 4096 ≤ n)
    (gs : Fin (xorKrwDepthParam n) →
      BitString (xorKrwBlockSize n) → BitString (xorKrwBlockSize n)) :
    formulaDepth (iterXorFn (xorKrwDepthParam n) gs) ≤ formulaDepth (iterXorKrwSlice n) := by
  let m := xorKrwBlockSize n
  let k := xorKrwDepthParam n
  have hb : k * (2 ^ m * m) + 2 ^ k * m ≤ n := xorKrwInputBound_le hn
  let tablesConst : BitString (k * (2 ^ m * m)) :=
    blocksEquiv.symm fun r : Fin k => vecTableOfFn (gs r)
  let s : Fin n → Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature (2 ^ k * m) := fun i =>
    if h1 : i.val < k * (2 ^ m * m) then Cslib.Circuits.Formula.const (tablesConst ⟨i.val, h1⟩)
    else if h2 : i.val < k * (2 ^ m * m) + 2 ^ k * m then
      Cslib.Circuits.Formula.input ⟨i.val - k * (2 ^ m * m), by omega⟩
    else Cslib.Circuits.Formula.const false
  refine formulaDepth_le_of_literal_sub s
    (fun i => by
      dsimp only [s]
      split_ifs <;>
        simp only [Cslib.Circuits.Formula.depthWith_input, Cslib.Circuits.Formula.depthWith_const,
          binaryCost_const])
    fun x => ?_
  simp only [iterXorKrwSlice, hn, ↓reduceDIte]
  have hT : (fun i : Fin (k * (2 ^ m * m)) => (s ⟨i.val, by omega⟩).eval
      Cslib.Circuits.Boolean.interpretation x) = tablesConst :=
    funext fun i => by simp only [s, i.isLt, ↓reduceDIte, Cslib.Circuits.Formula.eval_const]
  have hx : (fun i : Fin (2 ^ k * m) => (s ⟨k * (2 ^ m * m) + i.val, by omega⟩).eval
      Cslib.Circuits.Boolean.interpretation x) = x := funext fun i => by
    have h1 : ¬ (k * (2 ^ m * m) + i.val < k * (2 ^ m * m)) := by omega
    have h2 : k * (2 ^ m * m) + i.val < k * (2 ^ m * m) + 2 ^ k * m := by omega
    simp only [s, h1, ↓reduceDIte, h2, Cslib.Circuits.Formula.eval_input, Nat.add_sub_cancel_left]
  have hgs : (fun r : Fin k => vecTableFn m (BitString.block
      (fun i : Fin (k * (2 ^ m * m)) => (s ⟨i.val, by omega⟩).eval
        Cslib.Circuits.Boolean.interpretation x) r)) = gs := by
    funext r y
    rw [hT]
    dsimp only [tablesConst]
    rw [congrFun (block_blocksEquiv_symm (fun r' : Fin k => vecTableOfFn (gs r'))) r,
      vecTableFn_vecTableOfFn]
  rw [hgs, hx]

/-- **Mihajlin–Smal (CCC 2021) (`WeakXORKRWConjecture → iterXorKrwLang ∉ NC¹`):**
assuming `WeakXORKRWConjecture` for the unshared blockwise XOR-composition `f ⊞ g`, the explicit
polynomial-time language `iterXorKrwLang` does not belong to non-uniform `NC 1`
[MihajlinSmal2021]. -/
theorem iterXorKrwLang_notMem_NC_one_of_weakXORKRW (hxor : WeakXORKRWConjecture) :
    iterXorKrwLang ∉ NC 1 := by
  obtain ⟨ε, hε, c, hstep⟩ := hxor
  refine notMem_NC_one_of_depth_amplification iterXorKrwLang (α := 2 * ε) (β := 7) (c := c)
    (by positivity) fun M => ?_
  set t := max 2 (M + 1)
  set n := 2 ^ (6 * t)
  have hn4096 : 4096 ≤ n :=
    (by decide : 4096 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right two_pos (by omega : 12 ≤ 6 * t))
  have hlogn : Nat.log 2 n = 6 * t := Nat.log_pow one_lt_two (6 * t)
  have hm_eq : xorKrwBlockSize n = 2 * t := by
    rw [xorKrwBlockSize, hlogn]
    omega
  have hk_eq : xorKrwDepthParam n = t := by
    rw [xorKrwDepthParam, hlogn]
    omega
  have hm_pos : 1 ≤ xorKrwBlockSize n := by omega
  have hind : ∀ j : ℕ, ∃ gs : Fin j →
      BitString (xorKrwBlockSize n) → BitString (xorKrwBlockSize n),
      (j : ℝ) * (ε * (xorKrwBlockSize n : ℝ) - c) ≤ (formulaDepth (iterXorFn j gs) : ℝ) := by
    intro j
    induction j with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      simp only [Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _
    | succ j ih =>
      obtain ⟨gs', hgs'⟩ := ih
      obtain ⟨g₀, hg₀⟩ := hstep (iterXorFn j gs') Nat.one_le_two_pow hm_pos
        (surjective_iterXorFn hm_pos j gs')
      rw [ecomplexity_xorKWCompose_eq_formulaDepth_xorComposeFn Nat.one_le_two_pow hm_pos,
        ENat.toNat_natCast] at hg₀
      refine ⟨Fin.cons g₀ gs', ?_⟩
      have hsucc : formulaDepth (iterXorFn (j + 1) (Fin.cons g₀ gs')) =
          formulaDepth (xorComposeFn (iterXorFn j gs') g₀) := by
        simpa only [Fin.cons_zero, Fin.cons_succ] using
          formulaDepth_iterXorFn_succ (Fin.cons g₀ gs')
      rw [hsucc]
      cast_linarith
  obtain ⟨gs, hgs⟩ := hind (xorKrwDepthParam n)
  have ht_gt : M < t := by omega
  refine ⟨n, t, (t : ℝ), by exact_mod_cast ht_gt, by exact_mod_cast ht_gt, ?_, ?_⟩
  · rw [hlogn]
    have ht1 : 1 ≤ t := by omega
    cast_linarith
  · have hrest : (formulaDepth (iterXorFn (xorKrwDepthParam n) gs) : ℝ) ≤
        (formulaDepth (iterXorKrwLang.slice n) : ℝ) := by
      simpa only [iterXorKrwLang, Language.slice_ofSlices] using
        (Nat.cast_le (α := ℝ)).mpr (formulaDepth_iterXorFn_le_iterXorKrwSlice hn4096 gs)
    have hgs' := hgs.trans hrest
    rw [hk_eq, hm_eq] at hgs'
    refine (le_of_eq ?_).trans hgs'
    push_cast
    ring

/-- **Mihajlin–Smal (CCC 2021) Separation Reduction (`WeakXORKRWConjecture → P ⊄ NC¹`):**
assuming `WeakXORKRWConjecture`, `iterXorKrwLang ∈ P encBits` lies outside non-uniform `NC 1`
[MihajlinSmal2021]. -/
theorem exists_mem_P_notMem_NC_one_of_weakXORKRW (hxor : WeakXORKRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 :=
  ⟨iterXorKrwLang, iterXorKrwLang_mem_P, iterXorKrwLang_notMem_NC_one_of_weakXORKRW hxor⟩

/-! #### Reverse-direction composition `U_m ⋄_{KRW} KW_g` and `U_n ⊞ KW_g` embedding -/

/-- **Reverse-direction universal-with-function composition `U_m ⋄_{KRW} KW_g`:**
Alice holds `X : Fin m → BitString n`, Bob holds `Y : Fin m → BitString n`; under the promise
`(fun i => g (X i)) ≠ (fun i => g (Y i))`, they must output `(i, j)` with
`DiffersAt (X i) (Y i) j`. -/
def krwURFuncCompose (m : ℕ) {n : ℕ} (g : BooleanFunction n)
    (X Y : Fin m → BitString n) (out : Fin m × Fin n) : Prop :=
  (fun i => g (X i)) ≠ (fun i => g (Y i)) → DiffersAt (X out.1) (Y out.1) out.2

@[simp] theorem krwURFuncCompose_iff {m n : ℕ} {g : BooleanFunction n}
    {X Y : Fin m → BitString n} {out : Fin m × Fin n} :
    krwURFuncCompose m g X Y out ↔
      ((fun i => g (X i)) ≠ (fun i => g (Y i)) → DiffersAt (X out.1) (Y out.1) out.2) :=
  Iff.rfl

/-- **Vector XOR-composition `U_n ⊞ KW_g`** [MihajlinSmal2021] for `g : BitString n → BitString n`:
Alice holds `(xA, yA)`, Bob holds `(xB, yB)`; under `xA + g yA ≠ xB + g yB`, they must output
either `Sum.inl i` with `DiffersAt xA xB i` or `Sum.inr j` with `DiffersAt yA yB j`. -/
def urXorFuncCompose (n : ℕ) (g : BitString n → BitString n)
    (a b : BitString n × BitString n) (out : Fin n ⊕ Fin n) : Prop :=
  (a.1 + g a.2 ≠ b.1 + g b.2) →
    match out with
    | .inl i => DiffersAt a.1 b.1 i
    | .inr j => DiffersAt a.2 b.2 j

@[simp] theorem urXorFuncCompose_iff {n : ℕ} {g : BitString n → BitString n}
    {a b : BitString n × BitString n} {out : Fin n ⊕ Fin n} :
    urXorFuncCompose n g a b out ↔
      ((a.1 + g a.2 ≠ b.1 + g b.2) →
        match out with
        | .inl i => DiffersAt a.1 b.1 i
        | .inr j => DiffersAt a.2 b.2 j) :=
  Iff.rfl

/-- Single Boolean function `urXorScalarFn g` on `1 + Nat.clog 2 n + n` bits computing
`b ^^ g w i` for `(b, indexBits i, w)`. -/
@[expose] def urXorScalarFn {n : ℕ} (hn : 1 ≤ n) (g : BitString n → BitString n) :
    BooleanFunction (1 + Nat.clog 2 n + n) :=
  fun z =>
    let head : BitString (1 + Nat.clog 2 n) := fstBits z
    let b : Bool := fstBits head ⟨0, Nat.zero_lt_one⟩
    let idxBits : BitString (Nat.clog 2 n) := sndBits head
    let i : Fin n := ⟨(BitString.equivFin (Nat.clog 2 n) idxBits : ℕ) % n, Nat.mod_lt _ hn⟩
    let w : BitString n := sndBits z
    xor b (g w i)

/-- **Reduction `U_n ⊞ KW_g ≤ U_n ⋄_{KRW} KW_G`:** for every `1 ≤ n` and
`g : BitString n → BitString n`, the vector XOR-composition `urXorFuncCompose n g` reduces with
zero communication overhead to `krwURFuncCompose n (urXorScalarFn hn g)` on `1 + ⌈log₂ n⌉ + n`
bits. -/
theorem ecomplexity_urXorFuncCompose_le_krwURFuncCompose {n : ℕ} (hn : 1 ≤ n)
    (g : BitString n → BitString n) :
    Protocol.ecomplexity (urXorFuncCompose n g) Set.univ Set.univ ≤
      Protocol.ecomplexity (krwURFuncCompose n (urXorScalarFn hn g)) Set.univ Set.univ := by
  let emb (a : BitString n × BitString n) : Fin n → BitString (1 + Nat.clog 2 n + n) :=
    fun i => Fin.append (Fin.append (fun _ : Fin 1 => a.1 i) (BitString.indexBits i)) a.2
  let dec (out : Fin n × Fin (1 + Nat.clog 2 n + n)) : Fin n ⊕ Fin n :=
    (finSumFinEquiv.symm out.2).elim (fun _ => .inl out.1) Sum.inr
  have heval (a : BitString n × BitString n) (i : Fin n) :
      urXorScalarFn hn g (emb a i) = (a.1 + g a.2) i := by
    have hfin : (⟨(BitString.equivFin (Nat.clog 2 n) (BitString.indexBits i) : ℕ) % n,
        Nat.mod_lt _ hn⟩ : Fin n) = i :=
      Fin.ext (by
        simp only [BitString.indexBits, Equiv.apply_symm_apply, Fin.val_castLE,
          Nat.mod_eq_of_lt i.isLt])
    simp only [urXorScalarFn, emb, fstBits_append, sndBits_append, hfin]
    rfl
  refine ecomplexity_le_of_comap_map emb emb dec fun a _ b _ out hout => ?_
  rw [urXorFuncCompose_iff]
  intro hne
  have hdiff := (krwURFuncCompose_iff.mp (hout trivial trivial)) (by simpa only [heval] using hne)
  rcases out with ⟨i, k⟩
  obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
  rcases k' with k₁ | k₂
  · obtain ⟨k'', rfl⟩ := finSumFinEquiv.surjective k₁
    rcases k'' with k₀ | kidx
    · simp only [emb, finSumFinEquiv_apply_left, Fin.append_left, differsAt_iff] at hdiff
      simpa only [dec, Equiv.symm_apply_apply, Sum.elim_inl, differsAt_iff] using hdiff
    · simp only [emb, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
        Fin.append_right, differsAt_iff] at hdiff
      exact absurd rfl hdiff
  · simp only [emb, finSumFinEquiv_apply_right, Fin.append_right, differsAt_iff] at hdiff
    simpa only [dec, Equiv.symm_apply_apply, Sum.elim_inr, differsAt_iff] using hdiff

end XORKRW

end Cslib.Communication
