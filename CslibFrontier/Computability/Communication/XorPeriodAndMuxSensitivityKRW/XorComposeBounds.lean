/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize
public import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.XORKRW
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Computability.Communication.UniversalRelation

/-!
# XOR-KRW Composition Cardinality and `urXorFuncCompose` Communication Bounds

Establishes two quantitative bounds in the Mihajlin–Smal XOR-KRW program [MihajlinSmal2021]:

1. **Sharp XOR-composition image cardinality** (`two_pow_two_pow_pred_le_card_xorComposeFn`,
   `card_xorComposeFn_two_block_xor_firstBit`): for any non-constant `f : BooleanFunction (d * m)`,
   the map `g ↦ xorComposeFn f g` ranges over at least `2 ^ (2 ^ m - 1)` distinct Boolean functions
   on `d * m + d * m` bits. This bound is sharp for every `m ≥ 1`, attained at `d = 2` by the
   two-block first-bit parity `(X₀, X₁) ↦ X₀ 0 ^^ X₁ 0`.
2. **Diagonal-tiling leaf lower bound and identity upper bound on `urXorFuncCompose`**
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
* `Cslib.Communication.two_pow_pred_le_minLeafCount_urXorFuncCompose`: diagonal-tiling lower bound
  `2 ^ (n - 1) ≤ minLeafCount (urXorFuncCompose n g)` for every `g : BitString n → BitString n`.
* `Cslib.Communication.ecomplexity_urXorFuncCompose_id_le`: constructive upper bound
  `Protocol.ecomplexity (urXorFuncCompose n id) Set.univ Set.univ ≤ n + Nat.clog 2 n + 1` for
  `1 ≤ n`.

## References

* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [I. Mihajlin and A. V. Smal, *Toward Better Depth Lower Bounds: The XOR-KRW
  Conjecture*][MihajlinSmal2021]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString

/-! ### Sharp XOR-composition image cardinality -/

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
    let w : BitString (d * m + d * m) := Fin.append (blocksEquiv.symm X) (blocksEquiv.symm Y)
    have heval (c : {y : BitString m // y ≠ 0} → Bool) :
        xorComposeFn f (phi c) w =
          if c ⟨y, hy⟩ then f (blocksEquiv.symm (Function.update A i₀ z₁))
          else f (blocksEquiv.symm (Function.update A i₀ z₀)) := by
      simp only [w, xorComposeFn_append, block_blocksEquiv_symm, xorBlockCompose]
      have harg : (fun i : Fin d => X i + phi c (Y i)) =
          Function.update A i₀ (if c ⟨y, hy⟩ then z₁ else z₀) := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          simp only [X, Y, Function.update_self, phi, hy, ↓reduceDIte]
          cases c ⟨y, hy⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          · simp only [↓reduceIte, δ, BitString.add_cancel_left]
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
      let X : BitString (2 * m) := fstBits w
      let Y : BitString (2 * m) := sndBits w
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
    have hb (y : BitString m) :
        (if h : y = 0 then false else g y ⟨0, hm⟩ ^^ g 0 ⟨0, hm⟩) =
          (g y ⟨0, hm⟩ ^^ g 0 ⟨0, hm⟩) := by
      split_ifs with h
      · rw [h, Bool.xor_self]
      · rfl
    rw [hb (BitString.block (sndBits w) 0), hb (BitString.block (sndBits w) 1)]
    have hxor : ∀ a b c d e : Bool,
        ((a ^^ b) ^^ ((c ^^ e) ^^ (d ^^ e))) = ((a ^^ c) ^^ (b ^^ d)) := by
      decide
    exact hxor _ _ _ _ _
  calc #(univ.image fun g : BitString m → BitString m => xorComposeFn f g)
      ≤ #(univ.image psi) := card_le_card hsub
    _ ≤ #(univ : Finset ({y : BitString m // y ≠ 0} → Bool)) := card_image_le
    _ = 2 ^ (2 ^ m - 1) := by rw [card_univ, card_nonzero_bitstring_fun]

end XorComposeCardinality

/-! ### Diagonal-tiling lower bound and identity upper bound on `urXorFuncCompose` -/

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
