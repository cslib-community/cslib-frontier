/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
import CslibFrontier.Computability.Circuit.Boolean.Yablonskii
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Computability.Communication.UniversalRelation
import CslibFrontier.Foundations.Data.Hamming

/-!
# XOR-KRW Composition Cardinality, Multiplexor Sensitivity Leaf Bounds, and Parity-3 Formula Size

This module establishes four unconditional quantitative bounds in the Karchmer–Raz–Wigderson (KRW)
communication and De Morgan formula complexity program [KarchmerRazWigderson1995],
[Meir2020], [MihajlinSmal2021], [Khrapchenko1971b], [Yablonskii1954]:

1. **Sharp XOR-composition image cardinality** (`two_pow_two_pow_pred_le_card_xorComposeFn`,
   `card_xorComposeFn_two_block_xor_firstBit`): for any non-constant `f : BooleanFunction (d * m)`,
   the map `g ↦ xorComposeFn f g` ranges over at least `2 ^ (2 ^ m - 1)` distinct Boolean functions
   on `d * m + d * m` bits. This bound is sharp for every `m ≥ 1`, attained at `d = 2` by the
   two-block first-bit parity `(X₀, X₁) ↦ X₀ 0 ^^ X₁ 0`.
2. **Sensitivity-product protocol-leaf lower bound on `KWMuxCompose`**
   (`card_sensitive_mul_formulaSize_le_minLeafCount_kwMuxCompose`): for `f : BooleanFunction m`,
   input `w : BitString m`, and `g : BooleanFunction n`, every deterministic protocol
   solving `KWMuxCompose f n` has at least `s(f, w) * formulaSize g` leaves, where `s(f, w)` is the
   number of coordinates sensitive for `f` at `w`.
3. **Exact `parity 3` formula size and strict size submultiplicativity at `parity 9`**
   (`formulaSize_parity_three`, `formulaSize_parity_nine_le`): `formulaSize (parity 3) = 10`
   (combining Yablonskii's upper bound with a root-splitting Khrapchenko lower bound ruling out
   size `9`) and `formulaSize (parity 9) ≤ 88` (`< 10 ^ 2`, showing strict leaf-size
   submultiplicativity under `parity 3 ⋄ parity 3 = parity 9`).
4. **Diagonal-tiling leaf lower bound and identity upper bound on `urXorFuncCompose`**
   (`two_pow_pred_le_minLeafCount_urXorFuncCompose`, `ecomplexity_urXorFuncCompose_id_le`): for
   every `g : BitString n → BitString n`,
   `2 ^ (n - 1) ≤ Protocol.minLeafCount (urXorFuncCompose n g) Set.univ Set.univ`, and for
   `g = id` (`1 ≤ n`),
   `Protocol.ecomplexity (urXorFuncCompose n id) Set.univ Set.univ ≤ n + Nat.clog 2 n + 1`.

## Main results

* `Cslib.Communication.two_pow_two_pow_pred_le_card_xorComposeFn`: lower bound `2 ^ (2 ^ m - 1)` on
  the number of distinct functions `xorComposeFn f g` for any non-constant `f`.
* `Cslib.Communication.card_xorComposeFn_two_block_xor_firstBit`: matching exact equality
  `2 ^ (2 ^ m - 1)` at `d = 2` for `X₀ 0 ^^ X₁ 0`, proving sharpness for every `1 ≤ m`.
* `Cslib.Communication.card_sensitive_mul_formulaSize_le_minLeafCount_kwMuxCompose`: sensitivity-
  product protocol-leaf lower bound `s(f, w) * formulaSize g ≤ minLeafCount (KWMuxCompose f n)`.
* `Cslib.Communication.formulaSize_parity_three`: exact De Morgan formula leaf size
  `formulaSize (parity 3) = 10`.
* `Cslib.Communication.formulaSize_parity_nine_le`: Yablonskii upper bound
  `formulaSize (parity 9) ≤ 88`.
* `Cslib.Communication.two_pow_pred_le_minLeafCount_urXorFuncCompose`: diagonal-tiling lower bound
  `2 ^ (n - 1) ≤ minLeafCount (urXorFuncCompose n g)` for every `g : BitString n → BitString n`.
* `Cslib.Communication.ecomplexity_urXorFuncCompose_id_le`: constructive upper bound
  `Protocol.ecomplexity (urXorFuncCompose n id) Set.univ Set.univ ≤ n + Nat.clog 2 n + 1` for
  `1 ≤ n`.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [O. Meir, *Toward Better Depth Lower Bounds: Two Results on the Multiplexor Relation*][Meir2020]
* [I. Mihajlin and A. V. Smal, *Toward Better Depth Lower Bounds: The XOR-KRW
  Conjecture*][MihajlinSmal2021]
* [S. V. Yablonskii, *Realization of a linear function in the class of π-schemes*][Yablonskii1954]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Section 1: Sharp XOR-composition image cardinality -/

section XorComposeCardinality

/-- A non-constant function on `d * m` bits varies on some single `m`-bit block while all other
blocks are held fixed. -/
private theorem exists_sensitive_block {d m : ℕ} {f : BooleanFunction (d * m)}
    (hf : ∃ x y, f x ≠ f y) :
    ∃ (i₀ : Fin d) (A : Fin d → BitString m) (z₀ z₁ : BitString m),
      f (blocksEquiv.symm (Function.update A i₀ z₀)) ≠
        f (blocksEquiv.symm (Function.update A i₀ z₁)) := by
  obtain ⟨x, y, hxy⟩ := hf
  let X : Fin d → BitString m := BitString.block x
  let Y : Fin d → BitString m := BitString.block y
  let H : ℕ → Fin d → BitString m := fun k i => if i.val < k then Y i else X i
  have hH0 : blocksEquiv.symm (H 0) = x := by
    have : H 0 = X := funext fun i => by simp only [H, Nat.not_lt_zero, ↓reduceIte]
    rw [this, blocksEquiv_symm_block]
  have hHd : blocksEquiv.symm (H d) = y := by
    have : H d = Y := funext fun i => by simp only [H, i.isLt, ↓reduceIte]
    rw [this, blocksEquiv_symm_block]
  have hstep : ∃ k < d,
      f (blocksEquiv.symm (H k)) ≠ f (blocksEquiv.symm (H (k + 1))) := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ k ≤ d, f (blocksEquiv.symm (H k)) = f (blocksEquiv.symm (H 0)) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => exact (hnone k (by omega)).symm.trans (ih (by omega))
    have h0d := hall d le_rfl
    rw [hH0, hHd] at h0d
    exact hxy h0d.symm
  obtain ⟨k, hk, hdiff⟩ := hstep
  refine ⟨⟨k, hk⟩, H k, X ⟨k, hk⟩, Y ⟨k, hk⟩, ?_⟩
  have hleft : Function.update (H k) ⟨k, hk⟩ (X ⟨k, hk⟩) = H k := by
    funext i
    by_cases hi : i = ⟨k, hk⟩
    · subst hi
      simp only [Function.update_self, H, lt_self_iff_false, ↓reduceIte]
    · simp only [Function.update_of_ne hi]
  have hright : Function.update (H k) ⟨k, hk⟩ (Y ⟨k, hk⟩) = H (k + 1) := by
    funext i
    by_cases hi : i = ⟨k, hk⟩
    · subst hi
      simp only [Function.update_self, H, Nat.lt_add_one, ↓reduceIte]
    · have hne : i.val ≠ k := fun heq => hi (Fin.ext heq)
      simp only [Function.update_of_ne hi, H]
      by_cases hlt : i.val < k
      · have hlt' : i.val < k + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte]
      · have hlt' : ¬ i.val < k + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte]
  rw [hleft, hright]
  exact hdiff

/-- Concatenating two `d * m`-bit block tuples and evaluating `xorComposeFn` recovers
`xorBlockCompose`. -/
private theorem xorComposeFn_concat {d m : ℕ} (f : BooleanFunction (d * m))
    (g : BitString m → BitString m) (X Y : Fin d → BitString m) :
    xorComposeFn f g (fun k : Fin (d * m + d * m) =>
      if hk : k.val < d * m then blocksEquiv.symm X ⟨k.val, hk⟩
      else blocksEquiv.symm Y ⟨k.val - d * m, by omega⟩) =
      xorBlockCompose f g X Y := by
  dsimp only [xorComposeFn]
  have hX : (fun k : Fin (d * m) =>
      if hk : k.val < d * m then blocksEquiv.symm X ⟨k.val, hk⟩
      else blocksEquiv.symm Y ⟨k.val - d * m, by omega⟩) = blocksEquiv.symm X := by
    funext k
    simp only [k.isLt, ↓reduceDIte]
  have hY : (fun k : Fin (d * m) =>
      if hk : d * m + k.val < d * m then blocksEquiv.symm X ⟨d * m + k.val, hk⟩
      else blocksEquiv.symm Y ⟨d * m + k.val - d * m, by omega⟩) = blocksEquiv.symm Y := by
    funext k
    have hge : ¬ (d * m + k.val < d * m) := by omega
    simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [hX, hY, block_blocksEquiv_symm, block_blocksEquiv_symm]

private theorem card_nonzero_bitstring_fun (m : ℕ) :
    Fintype.card ({y : BitString m // y ≠ 0} → Bool) = 2 ^ (2 ^ m - 1) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    BitString.card, Fintype.card_unique]

/-- **Lower bound on the image size of `g ↦ xorComposeFn f g`:** for every non-constant
`f : BooleanFunction (d * m)`, the unshared blockwise XOR-composition `g ↦ xorComposeFn f g`
takes at least `2 ^ (2 ^ m - 1)` distinct values as `g` ranges over `BitString m → BitString m`.
See `card_xorComposeFn_two_block_xor_firstBit` for the matching tightness witness at `d = 2`. -/
theorem two_pow_two_pow_pred_le_card_xorComposeFn {d m : ℕ}
    {f : BooleanFunction (d * m)} (hf : ∃ x y, f x ≠ f y) :
    2 ^ (2 ^ m - 1) ≤
      #(univ.image fun g : BitString m → BitString m => xorComposeFn f g) := by
  obtain ⟨i₀, A, z₀, z₁, hne⟩ := exists_sensitive_block hf
  let δ : BitString m := z₀ + z₁
  let phi : ({y : BitString m // y ≠ 0} → Bool) → (BitString m → BitString m) :=
    fun c y => if hy : y = 0 then 0 else if c ⟨y, hy⟩ then δ else 0
  have hinj : Function.Injective (fun c => xorComposeFn f (phi c)) := by
    intro c₁ c₂ hceq
    funext ⟨y, hy⟩
    let X : Fin d → BitString m := Function.update A i₀ z₀
    let Y : Fin d → BitString m := Function.update (fun _ => 0) i₀ y
    let w : BitString (d * m + d * m) := fun k =>
      if hk : k.val < d * m then blocksEquiv.symm X ⟨k.val, hk⟩
      else blocksEquiv.symm Y ⟨k.val - d * m, by omega⟩
    have heval (c : {y : BitString m // y ≠ 0} → Bool) :
        xorComposeFn f (phi c) w =
          if c ⟨y, hy⟩ then f (blocksEquiv.symm (Function.update A i₀ z₁))
          else f (blocksEquiv.symm (Function.update A i₀ z₀)) := by
      rw [xorComposeFn_concat, xorBlockCompose]
      have harg : (fun i : Fin d => X i + phi c (Y i)) =
          Function.update A i₀ (if c ⟨y, hy⟩ then z₁ else z₀) := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          simp only [X, Y, Function.update_self, phi, hy, ↓reduceDIte]
          cases c ⟨y, hy⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          · simp only [↓reduceIte, δ]
            funext j
            simp only [Pi.add_apply, Bool.add_eq_xor]
            cases z₀ j <;> cases z₁ j <;> decide
        · simp only [X, Y, Function.update_of_ne hi, phi, ↓reduceDIte, add_zero]
      rw [harg]
      cases c ⟨y, hy⟩ <;> rfl
    have hval : xorComposeFn f (phi c₁) w = xorComposeFn f (phi c₂) w := congrFun hceq w
    rw [heval c₁, heval c₂] at hval
    cases h1 : c₁ ⟨y, hy⟩ <;> cases h2 : c₂ ⟨y, hy⟩
    · rfl
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hval
      exact absurd hval hne
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hval
      exact absurd hval.symm hne
    · rfl
  have hsub : (univ.image fun c => xorComposeFn f (phi c)) ⊆
      (univ.image fun g : BitString m → BitString m => xorComposeFn f g) := by
    intro F hF
    rcases mem_image.mp hF with ⟨c, _, rfl⟩
    exact mem_image.mpr ⟨phi c, mem_univ _, rfl⟩
  calc 2 ^ (2 ^ m - 1)
      = Fintype.card ({y : BitString m // y ≠ 0} → Bool) :=
          (card_nonzero_bitstring_fun m).symm
    _ = #(univ : Finset ({y : BitString m // y ≠ 0} → Bool)) := (card_univ).symm
    _ = #(univ.image fun c => xorComposeFn f (phi c)) :=
          (card_image_of_injective univ hinj).symm
    _ ≤ #(univ.image fun g : BitString m → BitString m => xorComposeFn f g) :=
          card_le_card hsub

/-- **Sharpness witness for `two_pow_two_pow_pred_le_card_xorComposeFn`:** at `d = 2` and
`f(X₀, X₁) = X₀ 0 ^^ X₁ 0`, the image of `g ↦ xorComposeFn f g` has cardinality **exactly**
`2 ^ (2 ^ m - 1)` for every `1 ≤ m`, since shifting `g` by a constant cancels in the XOR of two
blocks. -/
theorem card_xorComposeFn_two_block_xor_firstBit {m : ℕ} (hm : 1 ≤ m) :
    #(univ.image fun g : BitString m → BitString m =>
      xorComposeFn (d := 2) (m := m)
        (fun w => BitString.block w (0 : Fin 2) ⟨0, hm⟩ ^^
          BitString.block w (1 : Fin 2) ⟨0, hm⟩) g) = 2 ^ (2 ^ m - 1) := by
  let f : BooleanFunction (2 * m) :=
    fun w => BitString.block w (0 : Fin 2) ⟨0, hm⟩ ^^ BitString.block w (1 : Fin 2) ⟨0, hm⟩
  have hf : ∃ x y, f x ≠ f y := by
    let x : BitString (2 * m) := fun _ => false
    let y : BitString (2 * m) :=
      blocksEquiv.symm (fun i j => decide (i = (0 : Fin 2) ∧ j = ⟨0, hm⟩))
    refine ⟨x, y, ?_⟩
    have hx : f x = false := rfl
    have hy : f y = true := by
      dsimp only [f, y]
      rw [block_blocksEquiv_symm]
      simp only [and_true, decide_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        decide_false, Bool.xor_false]
    rw [hx, hy]
    decide
  refine le_antisymm ?_ (two_pow_two_pow_pred_le_card_xorComposeFn hf)
  let psi : ({y : BitString m // y ≠ 0} → Bool) → BooleanFunction (2 * m + 2 * m) :=
    fun c w =>
      let X : BitString (2 * m) := fun k => w ⟨k.val, by omega⟩
      let Y : BitString (2 * m) := fun k => w ⟨2 * m + k.val, by omega⟩
      let y₀ : BitString m := BitString.block Y (0 : Fin 2)
      let y₁ : BitString m := BitString.block Y (1 : Fin 2)
      let b₀ : Bool := if h0 : y₀ = 0 then false else c ⟨y₀, h0⟩
      let b₁ : Bool := if h1 : y₁ = 0 then false else c ⟨y₁, h1⟩
      (BitString.block X (0 : Fin 2) ⟨0, hm⟩ ^^ BitString.block X (1 : Fin 2) ⟨0, hm⟩) ^^
        (b₀ ^^ b₁)
  have hsub : (univ.image fun g : BitString m → BitString m => xorComposeFn f g) ⊆
      univ.image psi := by
    intro F hF
    rcases mem_image.mp hF with ⟨g, _, rfl⟩
    refine mem_image.mpr ⟨fun y => g y.val ⟨0, hm⟩ ^^ g 0 ⟨0, hm⟩, mem_univ _, ?_⟩
    funext w
    dsimp only [psi, xorComposeFn, xorBlockCompose, f]
    rw [block_blocksEquiv_symm]
    simp only [Pi.add_apply, Bool.add_eq_xor]
    set x₀ := BitString.block (fun k : Fin (2 * m) => w ⟨k.val, by omega⟩) 0 ⟨0, hm⟩
    set x₁ := BitString.block (fun k : Fin (2 * m) => w ⟨k.val, by omega⟩) 1 ⟨0, hm⟩
    set y₀ := BitString.block (fun k : Fin (2 * m) => w ⟨2 * m + k.val, by omega⟩) 0
    set y₁ := BitString.block (fun k : Fin (2 * m) => w ⟨2 * m + k.val, by omega⟩) 1
    by_cases h0 : y₀ = 0 <;> by_cases h1 : y₁ = 0
    · simp only [h0, h1, ↓reduceDIte]
      cases x₀ <;> cases x₁ <;> cases g 0 ⟨0, hm⟩ <;> decide
    · simp only [h0, h1, ↓reduceDIte]
      cases x₀ <;> cases x₁ <;> cases g 0 ⟨0, hm⟩ <;> cases g y₁ ⟨0, hm⟩ <;> decide
    · simp only [h0, h1, ↓reduceDIte]
      cases x₀ <;> cases x₁ <;> cases g y₀ ⟨0, hm⟩ <;> cases g 0 ⟨0, hm⟩ <;> decide
    · simp only [h0, h1, ↓reduceDIte]
      cases x₀ <;> cases x₁ <;> cases g y₀ ⟨0, hm⟩ <;> cases g y₁ ⟨0, hm⟩ <;>
        cases g 0 ⟨0, hm⟩ <;> decide
  calc #(univ.image fun g : BitString m → BitString m => xorComposeFn f g)
      ≤ #(univ.image psi) := card_le_card hsub
    _ ≤ #(univ : Finset ({y : BitString m // y ≠ 0} → Bool)) := card_image_le
    _ = 2 ^ (2 ^ m - 1) := by rw [card_univ, card_nonzero_bitstring_fun]

end XorComposeCardinality

/-! ### Section 2: Sensitivity-product protocol-leaf lower bound on `KWMuxCompose` -/

section MuxSensitivityLeafBound

/-- Number of leaves of a protocol whose output label satisfies `P`. -/
private def matchingLeafCount {X Y Z : Type*} (P : Z → Prop) [DecidablePred P] :
    Protocol X Y Z → ℕ
  | .output z => if P z then 1 else 0
  | .alice _ p₀ p₁ => matchingLeafCount P p₀ + matchingLeafCount P p₁
  | .bob _ p₀ p₁ => matchingLeafCount P p₀ + matchingLeafCount P p₁

/-- If a protocol outputs a label satisfying `P` on some input pair, it has at least one matching
leaf. -/
private theorem matchingLeafCount_pos_of_run {X Y Z : Type*} (P : Z → Prop) [DecidablePred P]
    (p : Protocol X Y Z) (x : X) (y : Y) (h : P (p.run x y)) :
    0 < matchingLeafCount P p := by
  induction p with
  | output z =>
    simp only [Protocol.run_output] at h
    simp only [matchingLeafCount, h, ↓reduceIte, Nat.zero_lt_one]
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.run_alice] at h
    simp only [matchingLeafCount]
    cases hs : send x <;> simp only [hs, Bool.cond_false, Bool.cond_true] at h
    · have := ih₀ h; omega
    · have := ih₁ h; omega
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.run_bob] at h
    simp only [matchingLeafCount]
    cases hs : send y <;> simp only [hs, Bool.cond_false, Bool.cond_true] at h
    · have := ih₀ h; omega
    · have := ih₁ h; omega

/-- Summing matching leaf counts across the fibers of `key : Z → Q` recovers `p.leafCount`. -/
private theorem sum_matchingLeafCount {X Y Z Q : Type*} [Fintype Q] [DecidableEq Q]
    (key : Z → Q) (p : Protocol X Y Z) :
    ∑ q : Q, matchingLeafCount (fun z => key z = q) p = p.leafCount := by
  induction p with
  | output z =>
    simp only [matchingLeafCount, Protocol.leafCount_output, sum_ite_eq, mem_univ, ↓reduceIte]
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    simp only [matchingLeafCount, Protocol.leafCount_alice, Protocol.leafCount_bob,
      sum_add_distrib, ih₀, ih₁]

/-- Prune a protocol tree to the subtrees containing at least one leaf satisfying `P`. -/
private def pruneToPred {X Y Z : Type*} (P : Z → Prop) [DecidablePred P] :
    (p : Protocol X Y Z) → 0 < matchingLeafCount P p → Protocol X Y Z
  | .output z, _ => .output z
  | .alice send p₀ p₁, h =>
    if h₀ : 0 < matchingLeafCount P p₀ then
      if h₁ : 0 < matchingLeafCount P p₁ then
        .alice send (pruneToPred P p₀ h₀) (pruneToPred P p₁ h₁)
      else pruneToPred P p₀ h₀
    else pruneToPred P p₁ (by simp only [matchingLeafCount] at h; omega)
  | .bob send p₀ p₁, h =>
    if h₀ : 0 < matchingLeafCount P p₀ then
      if h₁ : 0 < matchingLeafCount P p₁ then
        .bob send (pruneToPred P p₀ h₀) (pruneToPred P p₁ h₁)
      else pruneToPred P p₀ h₀
    else pruneToPred P p₁ (by simp only [matchingLeafCount] at h; omega)

/-- Pruning preserves the number of leaves matching `P`. -/
private theorem leafCount_pruneToPred {X Y Z : Type*} (P : Z → Prop) [DecidablePred P]
    (p : Protocol X Y Z) (h : 0 < matchingLeafCount P p) :
    (pruneToPred P p h).leafCount = matchingLeafCount P p := by
  induction p with
  | output z =>
    simp only [pruneToPred, Protocol.leafCount_output, matchingLeafCount] at h ⊢
    split_ifs at h ⊢ with hz
    · rfl
    · omega
  | alice send p₀ p₁ ih₀ ih₁ | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [pruneToPred, matchingLeafCount]
    split_ifs with h₀ h₁
    · simp only [Protocol.leafCount_alice, Protocol.leafCount_bob, ih₀ h₀, ih₁ h₁]
    · have hm₁ : matchingLeafCount P p₁ = 0 := by omega
      rw [ih₀ h₀, hm₁, Nat.add_zero]
    · have hm₀ : matchingLeafCount P p₀ = 0 := by omega
      rw [ih₁ _, hm₀, Nat.zero_add]

/-- Pruning preserves the output of `p` on every input pair whose output satisfies `P`. -/
private theorem run_pruneToPred_eq {X Y Z : Type*} (P : Z → Prop) [DecidablePred P]
    (p : Protocol X Y Z) (h : 0 < matchingLeafCount P p) (x : X) (y : Y)
    (hrun : P (p.run x y)) :
    (pruneToPred P p h).run x y = p.run x y := by
  induction p with
  | output z => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.run_alice] at hrun ⊢
    simp only [pruneToPred]
    cases hs : send x
    · simp only [hs, Bool.cond_false] at hrun ⊢
      have h₀ : 0 < matchingLeafCount P p₀ := matchingLeafCount_pos_of_run P p₀ x y hrun
      split_ifs with h₁'
      · simp only [Protocol.run_alice, hs, Bool.cond_false, ih₀ h₀ hrun]
      · exact ih₀ h₀ hrun
    · simp only [hs, Bool.cond_true] at hrun ⊢
      have h₁ : 0 < matchingLeafCount P p₁ := matchingLeafCount_pos_of_run P p₁ x y hrun
      split_ifs with h₀'
      · simp only [Protocol.run_alice, hs, Bool.cond_true, ih₁ h₁ hrun]
      · exact ih₁ _ hrun
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.run_bob] at hrun ⊢
    simp only [pruneToPred]
    cases hs : send y
    · simp only [hs, Bool.cond_false] at hrun ⊢
      have h₀ : 0 < matchingLeafCount P p₀ := matchingLeafCount_pos_of_run P p₀ x y hrun
      split_ifs with h₁'
      · simp only [Protocol.run_bob, hs, Bool.cond_false, ih₀ h₀ hrun]
      · exact ih₀ h₀ hrun
    · simp only [hs, Bool.cond_true] at hrun ⊢
      have h₁ : 0 < matchingLeafCount P p₁ := matchingLeafCount_pos_of_run P p₁ x y hrun
      split_ifs with h₀'
      · simp only [Protocol.run_bob, hs, Bool.cond_true, ih₁ h₁ hrun]
      · exact ih₁ _ hrun

private theorem exists_sensitive_pair {m : ℕ} (f : BooleanFunction m) (w : BitString m)
    {i : Fin m} (hsens : f (Function.update w i (!w i)) ≠ f w) :
    ∃ u₀ v₀ : BitString m,
      f u₀ = true ∧ f v₀ = false ∧ (∀ j : Fin m, j ≠ i → u₀ j = v₀ j) ∧ u₀ i ≠ v₀ i := by
  refine ⟨if f w then w else Function.update w i (!w i),
    if f w then Function.update w i (!w i) else w, ?_, ?_, ?_, ?_⟩
  · cases hfw : f w
    · simp only [hfw, Bool.false_eq_true, ↓reduceIte] at hsens ⊢
      exact Bool.eq_true_of_not_eq_false hsens
    · simp only [↓reduceIte, hfw]
  · cases hfw : f w
    · simp only [Bool.false_eq_true, ↓reduceIte, hfw]
    · simp only [hfw, ↓reduceIte] at hsens ⊢
      exact Bool.eq_false_of_not_eq_true hsens
  · intro j hj
    cases f w <;> simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hj]
  · cases f w <;> simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self]
    · exact Bool.not_ne_self (w i)
    · exact (Bool.not_ne_self (w i)).symm

private theorem formulaSize_le_matchingLeafCount_of_sensitive {m n : ℕ} [NeZero n]
    {f : BooleanFunction m} {w : BitString m} {g : BooleanFunction n}
    (hg : Function.Surjective g)
    {p : Protocol (BitString (2 ^ n) × (Fin m → BitString n))
      (BitString (2 ^ n) × (Fin m → BitString n)) (Fin m × Fin n)}
    (hp : p.Solves (KWMuxCompose f n) Set.univ Set.univ)
    {i : Fin m} (hsens : f (Function.update w i (!w i)) ≠ f w) :
    formulaSize g ≤ matchingLeafCount (fun z : Fin m × Fin n => z.1 = i) p := by
  obtain ⟨u₀, v₀, hu₀, hv₀, hagree, hdiff_i⟩ := exists_sensitive_pair f w hsens
  let g' : BooleanFunction n := if u₀ i then g else fun z => !g z
  have hg' : Function.Surjective g' := fun b => by
    dsimp only [g']
    cases u₀ i
    · obtain ⟨z, hz⟩ := hg (!b)
      exact ⟨z, by simp only [Bool.false_eq_true, ↓reduceIte, hz, Bool.not_not]⟩
    · obtain ⟨z, hz⟩ := hg b
      exact ⟨z, by simp only [↓reduceIte, hz]⟩
  choose fill hfill using hg'
  let T : BitString (2 ^ n) := tableOfFn g'
  let mkEmb (u : BitString m) (x : BitString n) : BitString (2 ^ n) × (Fin m → BitString n) :=
    (T, fun j => if j = i then x else fill (u j))
  let embA := mkEmb u₀
  let embB := mkEmb v₀
  have heval_emb (u : BitString m) (x : BitString n) (hx : g' x = u i) :
      (fun j => tableFn n (mkEmb u x).1 ((mkEmb u x).2 j)) = u := by
    funext j
    dsimp only [mkEmb, T]
    rw [tableFn_tableOfFn]
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte, hx]
    · simp only [hj, ↓reduceIte, hfill]
  have hrun : ∀ x ∈ {x | g x = true}, ∀ y ∈ {y | g y = false},
      (p.run (embA x) (embB y)).1 = i ∧ DiffersAt x y (p.run (embA x) (embB y)).2 := by
    intro x hx y hy
    change g x = true at hx
    change g y = false at hy
    have hx' : g' x = u₀ i := by
      dsimp only [g']
      cases u₀ i <;> simp only [Bool.false_eq_true, ↓reduceIte, hx, Bool.not_true]
    have hy' : g' y = v₀ i := by
      dsimp only [g']
      cases hu : u₀ i <;> cases hv : v₀ i
      · exact absurd (hu.trans hv.symm) hdiff_i
      · simp only [Bool.false_eq_true, ↓reduceIte, hy, Bool.not_false]
      · simp only [↓reduceIte, hy]
      · exact absurd (hu.trans hv.symm) hdiff_i
    have hfA : f (fun j => tableFn n (embA x).1 ((embA x).2 j)) = true := by
      rw [heval_emb u₀ x hx', hu₀]
    have hfB : f (fun j => tableFn n (embB y).1 ((embB y).2 j)) = false := by
      rw [heval_emb v₀ y hy', hv₀]
    have hres := kwMuxCompose_iff.mp
      (hp (embA x) (Set.mem_univ _) (embB y) (Set.mem_univ _)) ⟨rfl, hfA, hfB⟩
    set out := p.run (embA x) (embB y)
    have hout1 : out.1 = i := by
      by_contra hne
      have hsame : (embA x).2 out.1 = (embB y).2 out.1 := by
        simp only [embA, embB, mkEmb, hne, ↓reduceIte, hagree out.1 hne]
      exact (differsAt_iff.mp hres) (congrFun hsame out.2)
    refine ⟨hout1, ?_⟩
    have hAx : (embA x).2 out.1 = x := by simp only [embA, mkEmb, hout1, ↓reduceIte]
    have hBy : (embB y).2 out.1 = y := by simp only [embB, mkEmb, hout1, ↓reduceIte]
    rw [hAx, hBy] at hres
    exact hres
  obtain ⟨x₀, hx₀⟩ := hg true
  obtain ⟨y₀, hy₀⟩ := hg false
  have hpos : 0 < matchingLeafCount (fun z : Fin m × Fin n => z.1 = i) p :=
    matchingLeafCount_pos_of_run _ p (embA x₀) (embB y₀) (hrun x₀ hx₀ y₀ hy₀).1
  let pq : Protocol (BitString n) (BitString n) (Fin n) :=
    ((pruneToPred (fun z : Fin m × Fin n => z.1 = i) p hpos).comap embA embB).map Prod.snd
  have hpq_solves : pq.Solves DiffersAt {x | g x = true} {y | g y = false} :=
    fun x hx y hy => by
      simp only [pq, Protocol.run_map, Protocol.run_comap]
      rw [run_pruneToPred_eq _ p hpos (embA x) (embB y) (hrun x hx y hy).1]
      exact (hrun x hx y hy).2
  have hleaf_eq : pq.leafCount = matchingLeafCount (fun z : Fin m × Fin n => z.1 = i) p := by
    simp only [pq, Protocol.leafCount_map, Protocol.leafCount_comap, leafCount_pruneToPred]
  rw [← hleaf_eq]
  exact Nat.cast_le.mp ((formulaSize_eq_minLeafCount hg).symm ▸
    Protocol.minLeafCount_le_leafCount hpq_solves)

/-- **Sensitivity-product protocol-leaf lower bound on `KWMuxCompose`:** if `w : BitString m` has
sensitivity `k = #{i : Fin m | f (Function.update w i (!w i)) ≠ f w}` for `f : BooleanFunction m`
and `g : BooleanFunction n`, then every deterministic protocol solving `KWMuxCompose f n` has at
least `k * formulaSize g` leaves (disjoint leaf buckets per sensitive coordinate `i`). -/
theorem card_sensitive_mul_formulaSize_le_minLeafCount_kwMuxCompose {m n : ℕ}
    (f : BooleanFunction m) (w : BitString m) (g : BooleanFunction n) :
    ((#{i : Fin m | f (Function.update w i (!w i)) ≠ f w} * formulaSize g : ℕ) : ℕ∞) ≤
      Protocol.minLeafCount (KWMuxCompose f n) Set.univ Set.univ := by
  by_cases hg : Function.Surjective g
  · have : NeZero n := ⟨by
      rintro rfl
      obtain ⟨x, hx⟩ := hg true
      obtain ⟨y, hy⟩ := hg false
      exact Bool.noConfusion (hx.symm.trans ((Subsingleton.elim x y) ▸ hy))⟩
    refine Protocol.le_minLeafCount_iff.mpr fun p hp => Nat.cast_le.mpr ?_
    let S : Finset (Fin m) := univ.filter fun i => f (Function.update w i (!w i)) ≠ f w
    calc #S * formulaSize g
        = ∑ _ ∈ S, formulaSize g := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ S, matchingLeafCount (fun z : Fin m × Fin n => z.1 = i) p :=
          sum_le_sum fun i hi =>
            formulaSize_le_matchingLeafCount_of_sensitive hg hp (mem_filter.mp hi).2
      _ ≤ ∑ i : Fin m, matchingLeafCount (fun z : Fin m × Fin n => z.1 = i) p :=
          sum_le_sum_of_subset (subset_univ S)
      _ = p.leafCount := sum_matchingLeafCount Prod.fst p
  · simp only [formulaSize_eq_zero_of_not_surjective hg, Nat.mul_zero, Nat.cast_zero, zero_le]

end MuxSensitivityLeafBound

/-! ### Section 3: Exact `formulaSize (parity 3) = 10` and `formulaSize (parity 9) ≤ 88` -/

section ParityFormulaSize

/-- Every `x : BitString 3` has `3` Hamming-1 neighbors of opposite parity. -/
private theorem card_hammingEdges_parity3_subset (b : Bool)
    (S : Finset (BitString 3)) (hS : ∀ y ∈ S, (parity 3 y ^^ b) = false) :
    3 * #S ≤ #(hammingEdges (univ.filter fun x : BitString 3 => (parity 3 x ^^ b) = true) S) := by
  let A : Finset (BitString 3) := univ.filter fun x : BitString 3 => (parity 3 x ^^ b) = true
  rw [card_hammingEdges_comm, card_hammingEdges_eq_sum_card_filter]
  have hdeg : ∀ y ∈ S, 3 ≤ #{a ∈ A | hammingDist y a = 1} := by
    intro y hy
    have hyb : (parity 3 y ^^ b) = false := hS y hy
    have hinj : Set.InjOn (fun i : Fin 3 => Function.update y i (!y i))
        ((univ : Finset (Fin 3)) : Set (Fin 3)) := by
      intro i _ j _ h
      by_contra hij
      have hi := congrFun h i
      simp only [Function.update_self, Function.update_of_ne hij] at hi
      exact Bool.not_ne_self (y i) hi
    calc 3 = #(univ : Finset (Fin 3)) := by simp
      _ ≤ #{a ∈ A | hammingDist y a = 1} := card_le_card_of_injOn
          (fun i : Fin 3 => Function.update y i (!y i))
          (fun i _ => by
            simp only [mem_coe, mem_filter, A, mem_univ, true_and]
            refine ⟨?_, hammingDist_update_of_ne (Bool.not_ne_self (y i)).symm⟩
            rw [parity, parityOn_update_not (mem_univ i)]
            cases hp : parityOn univ y <;> cases b <;> simp_all [parity])
          hinj
  calc 3 * #S = ∑ _ ∈ S, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ S, #{a ∈ A | hammingDist y a = 1} := sum_le_sum hdeg

/-- Every `3`-bit parity class (or its negation) has cardinality `4`. -/
private theorem card_parity3_xor (b c : Bool) :
    #{x : BitString 3 | (parity 3 x ^^ b) = c} = 4 := by
  have heq : (univ.filter fun x : BitString 3 => (parity 3 x ^^ b) = c) =
      univ.filter fun x : BitString 3 => parity 3 x = (c ^^ b) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    cases parity 3 x <;> cases b <;> cases c <;> decide
  rw [heq]
  cases c ^^ b
  · exact card_filter_parity_eq_false (by decide : 1 ≤ 3)
  · exact card_filter_parity_eq_true (by decide : 1 ≤ 3)

private theorem nine_le_leafSize_of_computes_parity3_xor (F : Formula signature 3) (b : Bool)
    (hF : ∀ x : BitString 3, F.eval interpretation x = (parity 3 x ^^ b)) :
    9 ≤ F.leafSize := by
  have hcomp : (if b then F.not else F).Computes interpretation (parity 3) := fun x => by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Formula.eval_not, hF x]
    · exact Bool.xor_false _
    · cases parity 3 x <;> decide
  have h9 := sq_le_leafSize_of_computes_parity hcomp
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Formula.leafSize_not] at h9 <;> omega

private theorem ten_le_leafSize_and_of_computes_parity3_xor (G H : Formula signature 3) (b : Bool)
    (hF : ∀ x : BitString 3,
      (G.eval interpretation x && H.eval interpretation x) = (parity 3 x ^^ b))
    (ihG : (∀ x, G.eval interpretation x = (parity 3 x ^^ b)) → 10 ≤ G.leafSize)
    (ihH : (∀ x, H.eval interpretation x = (parity 3 x ^^ b)) → 10 ≤ H.leafSize) :
    10 ≤ G.leafSize + H.leafSize := by
  let A : Finset (BitString 3) := univ.filter fun x => (parity 3 x ^^ b) = true
  let B : Finset (BitString 3) := univ.filter fun x => (parity 3 x ^^ b) = false
  let B₁ : Finset (BitString 3) := B.filter fun y => G.eval interpretation y = false
  let B₂ : Finset (BitString 3) := B.filter fun y => ¬ (G.eval interpretation y = false)
  have hAcard : #A = 4 := card_parity3_xor b true
  have hsumB : #B₁ + #B₂ = 4 :=
    (card_filter_add_card_filter_not (s := B) _).trans (card_parity3_xor b false)
  have hA_GH : ∀ x ∈ A, G.eval interpretation x = true ∧ H.eval interpretation x = true :=
    fun x hx => Bool.and_eq_true _ _ |>.mp ((hF x).trans (mem_filter.mp hx).2)
  have hB₂_H : ∀ y ∈ B₂, H.eval interpretation y = false := fun y hy => by
    have hyB : y ∈ B := (mem_filter.mp hy).1
    have hGtrue : G.eval interpretation y = true :=
      Bool.eq_true_of_not_eq_false (mem_filter.mp hy).2
    simpa only [hGtrue, Bool.true_and] using (hF y).trans (mem_filter.mp hyB).2
  by_cases h0 : #B₁ = 0
  · have h10 : 10 ≤ H.leafSize := ihH fun x => by
      cases hx : (parity 3 x ^^ b)
      · have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, hx⟩
        have hGne : ¬ (G.eval interpretation x = false) := fun hGf => by
          have : x ∈ B₁ := mem_filter.mpr ⟨hxB, hGf⟩
          rw [card_eq_zero.mp h0] at this
          exact notMem_empty x this
        exact hB₂_H x (mem_filter.mpr ⟨hxB, hGne⟩)
      · exact (hA_GH x (mem_filter.mpr ⟨mem_univ _, hx⟩)).2
    omega
  · by_cases h4 : #B₂ = 0
    · have h10 : 10 ≤ G.leafSize := ihG fun x => by
        cases hx : (parity 3 x ^^ b)
        · have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, hx⟩
          by_contra hne
          have : x ∈ B₂ := mem_filter.mpr ⟨hxB, hne⟩
          rw [card_eq_zero.mp h4] at this
          exact notMem_empty x this
        · exact (hA_GH x (mem_filter.mpr ⟨mem_univ _, hx⟩)).1
      omega
    · have hsq (K : Formula signature 3) (S : Finset (BitString 3))
          (hA : ∀ x ∈ A, K.eval interpretation x = true)
          (hS : ∀ y ∈ S, K.eval interpretation y = false)
          (hsub : ∀ y ∈ S, (parity 3 y ^^ b) = false) :
          (3 * #S) ^ 2 ≤ K.leafSize * 4 * #S :=
        (Nat.pow_le_pow_left (card_hammingEdges_parity3_subset b S hsub) 2).trans
          (hAcard ▸ K.sq_card_hammingEdges_le hA hS)
      have hsq1 := hsq G B₁ (fun x hx => (hA_GH x hx).1) (fun y hy => (mem_filter.mp hy).2)
        (fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2)
      have hsq2 := hsq H B₂ (fun x hx => (hA_GH x hx).2) hB₂_H
        (fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2)
      have hB1 : #B₁ = 1 ∨ #B₁ = 2 ∨ #B₁ = 3 := by omega
      rcases hB1 with h1 | h2 | h3
      · have hB2 : #B₂ = 3 := by omega
        rw [h1] at hsq1
        rw [hB2] at hsq2
        omega
      · have hB2 : #B₂ = 2 := by omega
        rw [h2] at hsq1
        rw [hB2] at hsq2
        omega
      · have hB2 : #B₂ = 1 := by omega
        rw [h3] at hsq1
        rw [hB2] at hsq2
        omega

/-- Any De Morgan formula computing `parity 3 ^^ b` (`b : Bool`) has leaf size at least `10`,
proved by root-splitting Khrapchenko inequalities (`3 + 7`, `5 + 5`, `7 + 3`) and De Morgan
duality for `or`. -/
private theorem ten_le_leafSize_of_computes_parity3_xor :
    ∀ (F : Formula signature 3) (b : Bool),
      (∀ x : BitString 3, F.eval interpretation x = (parity 3 x ^^ b)) →
      10 ≤ F.leafSize := by
  intro F
  induction F with
  | input i =>
    intro b hF
    have h9 := nine_le_leafSize_of_computes_parity3_xor (.input i) b hF
    simp only [Formula.leafSize_input] at h9
    omega
  | gate op args ih =>
    intro b hF
    cases op with
    | const c =>
      have h9 := nine_le_leafSize_of_computes_parity3_xor (.gate (Op.const c) args) b hF
      simp only [Formula.leafSize_gate, univ_eq_empty, sum_empty] at h9
      omega
    | not =>
      have harg : ∀ x, (args 0).eval interpretation x = (parity 3 x ^^ !b) := fun x => by
        have hx := hF x
        simp only [Formula.eval_gate, interpretation] at hx
        cases ha : (args 0).eval interpretation x <;> cases hp : parity 3 x <;>
          cases b <;> simp_all
      simpa only [Formula.leafSize_gate, Fin.sum_univ_one] using ih 0 (!b) harg
    | and =>
      rw [Formula.leafSize_gate, Fin.sum_univ_two]
      exact ten_le_leafSize_and_of_computes_parity3_xor (args 0) (args 1) b
        (fun x => by simpa [Formula.eval_gate, interpretation] using hF x) (ih 0 b) (ih 1 b)
    | or =>
      have hOrNot : ∀ a₁ a₂ c d : Bool, (a₁ || a₂) = (c ^^ d) → (!a₁ && !a₂) = (c ^^ !d) := by
        decide
      have hNotEq : ∀ a c d : Bool, (!a) = (c ^^ !d) → a = (c ^^ d) := by decide
      rw [Formula.leafSize_gate, Fin.sum_univ_two]
      have h := ten_le_leafSize_and_of_computes_parity3_xor (args 0).not (args 1).not (!b)
        (fun x => by
          have hx := hF x
          simp only [Formula.eval_gate, interpretation] at hx
          simpa only [Formula.eval_not] using hOrNot _ _ _ _ hx)
        (fun hG => by
          rw [Formula.leafSize_not]
          exact ih 0 b fun x => hNotEq _ _ _ (by simpa only [Formula.eval_not] using hG x))
        (fun hH => by
          rw [Formula.leafSize_not]
          exact ih 1 b fun x => hNotEq _ _ _ (by simpa only [Formula.eval_not] using hH x))
      simpa only [Formula.leafSize_not] using h

/-- **Exact De Morgan formula leaf size of `parity 3`:** `formulaSize (parity 3) = 10`
(strictly above Khrapchenko's `3 ^ 2 = 9` bound). -/
theorem formulaSize_parity_three : formulaSize (parity 3) = 10 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hF, hL⟩ := exists_formula_parity_two_pow_add (k := 1) (r := 1) (by decide)
    exact (formulaSize_le hF).trans hL
  · exact le_formulaSize_iff.mpr fun F hF =>
      ten_le_leafSize_of_computes_parity3_xor F false fun x => by
        rw [Bool.xor_false]; exact hF x

/-- **Yablonskii strict leaf-size submultiplicativity witness at `parity 9`:**
`formulaSize (parity 9) ≤ 88` (`< 90` and `< 100 = formulaSize (parity 3) ^ 2`)
[Yablonskii1954]. -/
theorem formulaSize_parity_nine_le : formulaSize (parity 9) ≤ 88 := by
  obtain ⟨F, hF, hL⟩ := exists_formula_parity_two_pow_add (k := 3) (r := 1) (by decide)
  exact (formulaSize_le hF).trans hL

end ParityFormulaSize

/-! ### Section 4: Diagonal-tiling lower bound and identity upper bound on `urXorFuncCompose` -/

section URXorFuncComposeBounds

/-- Every deterministic protocol solving `UniversalRel (Fin n)` has at least `2 ^ (n - 1)` leaves
(vacuously when `n = 0` since `Fin 0` is empty). -/
private theorem two_pow_pred_le_leafCount_of_universalRel {n : ℕ}
    {p : Protocol (BitString n) (BitString n) (Fin n)}
    (hp : p.Solves (UniversalRel (Fin n)) Set.univ Set.univ) :
    2 ^ (n - 1) ≤ p.leafCount := by
  rcases n with _ | _ | k
  · exact Fin.elim0 (p.run Fin.elim0 Fin.elim0)
  · exact Nat.succ_le_of_lt p.leafCount_pos
  · have hlt := two_pow_pred_lt_size_of_universalRel (by omega) p.toRectanglePartition
      fun i x hx y hy => by
        simpa only [Protocol.toRectanglePartition] using
          hp.solves_leafOutput i x ⟨Set.mem_univ _, hx⟩ y ⟨Set.mem_univ _, hy⟩
    exact Nat.le_of_lt hlt

/-- **Diagonal-tiling leaf lower bound on `urXorFuncCompose n g`:** for every `n : ℕ` and every
vector function `g : BitString n → BitString n`, every deterministic protocol solving
`urXorFuncCompose n g` has at least `2 ^ (n - 1)` leaves (obtained by fixing the second input half
to `0`, which embeds `UniversalRel (Fin n)` with identical leaf count; at the degenerate edge
`n = 0`, the output type `Fin 0 ⊕ Fin 0` is empty so `minLeafCount = ⊤`). -/
theorem two_pow_pred_le_minLeafCount_urXorFuncCompose {n : ℕ}
    (g : BitString n → BitString n) :
    ((2 ^ (n - 1) : ℕ) : ℕ∞) ≤
      Protocol.minLeafCount (urXorFuncCompose n g) Set.univ Set.univ := by
  refine Protocol.le_minLeafCount_iff.mpr fun p hp => Nat.cast_le.mpr ?_
  let q : Protocol (BitString n) (BitString n) (Fin n) :=
    (p.comap (fun x => (x, 0)) (fun y => (y, 0))).map (Sum.elim id id)
  have hq : q.Solves (UniversalRel (Fin n)) Set.univ Set.univ := by
    intro x _ y _
    rw [universalRel_iff]
    intro hne
    have hne' : x + g 0 ≠ y + g 0 := fun heq => hne <| funext fun i => by
      have hi := congrFun heq i
      simp only [Pi.add_apply, Bool.add_eq_xor] at hi
      cases hx : x i <;> cases hy : y i <;> cases hg : g 0 i <;> simp_all
    have hres := urXorFuncCompose_iff.mp
      (hp (x, 0) (Set.mem_univ _) (y, 0) (Set.mem_univ _)) hne'
    simp only [q, Protocol.run_map, Protocol.run_comap]
    cases hrun : p.run (x, 0) (y, 0) with
    | inl i =>
      rw [hrun] at hres
      exact hres
    | inr j =>
      rw [hrun] at hres
      exact absurd rfl hres
  have hleaf := two_pow_pred_le_leafCount_of_universalRel hq
  simpa only [q, Protocol.leafCount_map, Protocol.leafCount_comap] using hleaf

/-- **Constructive communication upper bound for `urXorFuncCompose n id`:** for every `1 ≤ n`,
Alice and Bob first run `universalRelUpperProtocol n hn` on `xA + yA` and `xB + yB` to locate a
coordinate `i` where `(xA + yA) i ≠ (xB + yB) i`, then exchange `xA i` and `xB i` in `2` extra
bits to determine whether `xA i ≠ xB i` or `yA i ≠ yB i`, giving
`CC(urXorFuncCompose n id) ≤ n + Nat.clog 2 n + 1`. -/
theorem ecomplexity_urXorFuncCompose_id_le {n : ℕ} (hn : 1 ≤ n) :
    Protocol.ecomplexity (urXorFuncCompose n id) Set.univ Set.univ ≤
      ((n + Nat.clog 2 n + 1 : ℕ) : ℕ∞) := by
  let p : Protocol (BitString n × BitString n) (BitString n × BitString n) (Fin n ⊕ Fin n) :=
    ((universalRelUpperProtocol n hn).comap
      (fun a : BitString n × BitString n => a.1 + a.2)
      (fun b : BitString n × BitString n => b.1 + b.2)).bind fun i =>
        Protocol.alice (fun a => a.1 i)
          (Protocol.bob (fun b => b.1 i) (Protocol.output (.inr i)) (Protocol.output (.inl i)))
          (Protocol.bob (fun b => b.1 i) (Protocol.output (.inl i)) (Protocol.output (.inr i)))
  have hp : p.Solves (urXorFuncCompose n id) Set.univ Set.univ := by
    intro a _ b _
    rw [urXorFuncCompose_iff]
    intro hne
    have hdiff := universalRel_iff.mp
      (solves_universalRelUpperProtocol hn (a.1 + a.2) (Set.mem_univ _) (b.1 + b.2)
        (Set.mem_univ _)) hne
    set i := (universalRelUpperProtocol n hn).run (a.1 + a.2) (b.1 + b.2)
    have hbit : (a.1 i ^^ a.2 i) ≠ (b.1 i ^^ b.2 i) := by
      simpa only [differsAt_iff, Pi.add_apply, Bool.add_eq_xor] using hdiff
    simp only [p, Protocol.run_bind, Protocol.run_comap, Protocol.run_alice, Protocol.run_bob,
      Protocol.run_output]
    cases ha : a.1 i <;> cases hb : b.1 i
    · simp only [Bool.cond_false, differsAt_iff]
      intro hy
      rw [ha, hb, hy] at hbit
      exact hbit rfl
    · simp only [Bool.cond_false, Bool.cond_true, differsAt_iff]
      rw [ha, hb]
      decide
    · simp only [Bool.cond_true, Bool.cond_false, differsAt_iff]
      rw [ha, hb]
      decide
    · simp only [Bool.cond_true, differsAt_iff]
      intro hy
      rw [ha, hb, hy] at hbit
      exact hbit rfl
  have hdepth : p.depth ≤ n + Nat.clog 2 n + 1 := by
    have h1 := Protocol.depth_bind_le (p := (universalRelUpperProtocol n hn).comap
        (fun a : BitString n × BitString n => a.1 + a.2)
        (fun b : BitString n × BitString n => b.1 + b.2))
      (q := fun i => Protocol.alice (fun a => a.1 i)
        (Protocol.bob (fun b => b.1 i)
          (Protocol.output (Sum.inr i)) (Protocol.output (Sum.inl i)))
        (Protocol.bob (fun b => b.1 i)
          (Protocol.output (Sum.inl i)) (Protocol.output (Sum.inr i))))
      (d := 2) (fun _ => by simp only [Protocol.depth_alice, Protocol.depth_bob,
        Protocol.depth_output, max_self, le_refl])
    change p.depth ≤
        ((universalRelUpperProtocol n hn).comap
          (fun a : BitString n × BitString n => a.1 + a.2)
          (fun b : BitString n × BitString n => b.1 + b.2)).depth + 2 at h1
    rw [Protocol.depth_comap] at h1
    have h2 := depth_universalRelUpperProtocol_le hn
    omega
  exact (Protocol.ecomplexity_le_depth hp).trans (Nat.cast_le.mpr hdepth)

end URXorFuncComposeBounds

end Cslib.Communication

end
