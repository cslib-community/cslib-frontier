/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic protocol-tree balancing and depth-vs-leaf-count equivalence

Whereas `CslibFrontier/Computability/Circuit/Boolean/Spira.lean` and
`CslibFrontier/Computability/Circuit/Boolean/Formula/AndreevCubic.lean` balance De Morgan Boolean
formulas, this module proves simultaneous `(1 + ε)`-leaf and `O_ε(log L)`-depth balancing directly
on **arbitrary** deterministic two-party communication protocols `Protocol X Y Z` (for arbitrary
search relations `R : X → Y → Z → Prop` on `A × B`, not only Boolean formulas) [Spira1971],
[Kushilevitz and Nisan, Chapter 2][KushilevitzNisan1997]:

1. **Protocol-tree `(1 + ε)`-leaf, `O_ε(log L)`-depth balancing (`Protocol.exists_balanced`):**
   using one-hole protocol contexts and two-bit Alice/Bob reachability jumps along a heavy spine
   (the communication-tree analogue of Bonet–Buss [BonetBuss1994] / Bshouty–Cleve–Eberly
   balancing), for every
   `ε > 0` and integer `K ≥ 2` with `2 * (1 / K) ^ ε ≤ 1`, every deterministic protocol
   `p : Protocol X Y Z` has an input-by-input equivalent protocol `p'`
   (`∀ x y, p'.run x y = p.run x y`) with `(p'.leafCount : ℝ) ≤ (p.leafCount : ℝ) ^ (1 + ε)` and
   `(p'.depth : ℝ) ≤ K + 3 * K * Real.log (p.leafCount : ℝ)`.
2. **Depth-vs-leaf-count converse
   (`Protocol.ecomplexity_toNat_le_two_add_six_mul_log_minLeafCount`):**
   instantiating `Protocol.exists_balanced` at `(K, ε) = (2, 1)` yields the general-relation
   converse to `Protocol.minLeafCount_le_two_pow_ecomplexity`: whenever `minLeafCount R A B ≠ ⊤`,
   `((ecomplexity R A B).toNat : ℝ) ≤ 2 + 6 * Real.log ((minLeafCount R A B).toNat : ℝ)`.

## Main results

* `Cslib.Communication.Protocol.exists_balanced`: simultaneous `(1 + ε)`-leaf and `O_ε(log L)`-depth
  balancing for arbitrary deterministic two-party communication protocols.
* `Cslib.Communication.Protocol.ecomplexity_toNat_le_two_add_six_mul_log_minLeafCount`: logarithmic
  depth upper bound `CC(R, A, B) ≤ 2 + 6 * Real.log PL(R, A, B)` for arbitrary two-party search
  relations `R : X → Y → Z → Prop`.

## References

* [M. L. Bonet and S. R. Buss, *Size-Depth Tradeoffs for Boolean Formulae*][BonetBuss1994]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*, Chapter 2][KushilevitzNisan1997]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/

public section

namespace Cslib.Communication

/-! ### Private one-hole protocol contexts for heavy-spine splitting -/

private inductive ProtocolCtx (X Y Z : Type*) : Type _ where
  | hole : ProtocolCtx X Y Z
  | aliceLeft (send : X → Bool) (C : ProtocolCtx X Y Z) (p₁ : Protocol X Y Z) : ProtocolCtx X Y Z
  | aliceRight (send : X → Bool) (p₀ : Protocol X Y Z) (C : ProtocolCtx X Y Z) : ProtocolCtx X Y Z
  | bobLeft (send : Y → Bool) (C : ProtocolCtx X Y Z) (p₁ : Protocol X Y Z) : ProtocolCtx X Y Z
  | bobRight (send : Y → Bool) (p₀ : Protocol X Y Z) (C : ProtocolCtx X Y Z) : ProtocolCtx X Y Z

namespace ProtocolCtx

variable {X Y Z : Type*}

private def plug : ProtocolCtx X Y Z → Protocol X Y Z → Protocol X Y Z
  | .hole, q => q
  | .aliceLeft send C p₁, q => .alice send (C.plug q) p₁
  | .aliceRight send p₀ C, q => .alice send p₀ (C.plug q)
  | .bobLeft send C p₁, q => .bob send (C.plug q) p₁
  | .bobRight send p₀ C, q => .bob send p₀ (C.plug q)

private def comp : ProtocolCtx X Y Z → ProtocolCtx X Y Z → ProtocolCtx X Y Z
  | .hole, C₂ => C₂
  | .aliceLeft send C₁ p₁, C₂ => .aliceLeft send (C₁.comp C₂) p₁
  | .aliceRight send p₀ C₁, C₂ => .aliceRight send p₀ (C₁.comp C₂)
  | .bobLeft send C₁ p₁, C₂ => .bobLeft send (C₁.comp C₂) p₁
  | .bobRight send p₀ C₁, C₂ => .bobRight send p₀ (C₁.comp C₂)

private def sideLeafCount : ProtocolCtx X Y Z → ℕ
  | .hole => 0
  | .aliceLeft _ C p₁ => C.sideLeafCount + p₁.leafCount
  | .aliceRight _ p₀ C => p₀.leafCount + C.sideLeafCount
  | .bobLeft _ C p₁ => C.sideLeafCount + p₁.leafCount
  | .bobRight _ p₀ C => p₀.leafCount + C.sideLeafCount

private def aliceReaches : ProtocolCtx X Y Z → X → Bool
  | .hole, _ => true
  | .aliceLeft send C _, x => !(send x) && C.aliceReaches x
  | .aliceRight send _ C, x => send x && C.aliceReaches x
  | .bobLeft _ C _, x => C.aliceReaches x
  | .bobRight _ _ C, x => C.aliceReaches x

private def bobReaches : ProtocolCtx X Y Z → Y → Bool
  | .hole, _ => true
  | .aliceLeft _ C _, y => C.bobReaches y
  | .aliceRight _ _ C, y => C.bobReaches y
  | .bobLeft send C _, y => !(send y) && C.bobReaches y
  | .bobRight send _ C, y => send y && C.bobReaches y

private def hasAlice : ProtocolCtx X Y Z → Bool
  | .hole => false
  | .aliceLeft _ _ _ => true
  | .aliceRight _ _ _ => true
  | .bobLeft _ C _ => C.hasAlice
  | .bobRight _ _ C => C.hasAlice

private def hasBob : ProtocolCtx X Y Z → Bool
  | .hole => false
  | .aliceLeft _ C _ => C.hasBob
  | .aliceRight _ _ C => C.hasBob
  | .bobLeft _ _ _ => true
  | .bobRight _ _ _ => true

private def swap : ProtocolCtx X Y Z → ProtocolCtx Y X Z
  | .hole => .hole
  | .aliceLeft send C p₁ => .bobLeft send C.swap p₁.swap
  | .aliceRight send p₀ C => .bobRight send p₀.swap C.swap
  | .bobLeft send C p₁ => .aliceLeft send C.swap p₁.swap
  | .bobRight send p₀ C => .aliceRight send p₀.swap C.swap

private theorem swap_plug (C : ProtocolCtx X Y Z) (q : Protocol X Y Z) :
    (C.plug q).swap = C.swap.plug q.swap := by
  induction C with
  | hole => rfl
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [plug, swap, Protocol.swap, ih]

private theorem leafCount_swap (p : Protocol X Y Z) : p.swap.leafCount = p.leafCount := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    simp only [Protocol.swap, Protocol.leafCount_alice, Protocol.leafCount_bob, ih₀, ih₁]

private theorem sideLeafCount_swap (C : ProtocolCtx X Y Z) :
    C.swap.sideLeafCount = C.sideLeafCount := by
  induction C with
  | hole => rfl
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [swap, sideLeafCount, leafCount_swap, ih]

private theorem bobReaches_eq_swap (C : ProtocolCtx X Y Z) (y : Y) :
    C.bobReaches y = C.swap.aliceReaches y := by
  induction C with
  | hole => rfl
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [bobReaches, swap, aliceReaches, ih]

private theorem hasBob_eq_swap (C : ProtocolCtx X Y Z) :
    C.hasBob = C.swap.hasAlice := by
  induction C with
  | hole => rfl
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [hasBob, swap, hasAlice, ih]

private def pruneHoleAlice : (C : ProtocolCtx X Y Z) → C.hasAlice = true → Protocol X Y Z
  | .hole, h => False.elim (Bool.noConfusion h)
  | .aliceLeft send C p₁, _ =>
    if hC : C.hasAlice = true then .alice send (C.pruneHoleAlice hC) p₁ else p₁
  | .aliceRight send p₀ C, _ =>
    if hC : C.hasAlice = true then .alice send p₀ (C.pruneHoleAlice hC) else p₀
  | .bobLeft send C p₁, h => .bob send (C.pruneHoleAlice h) p₁
  | .bobRight send p₀ C, h => .bob send p₀ (C.pruneHoleAlice h)

private def pruneHoleBob (C : ProtocolCtx X Y Z) (h : C.hasBob = true) : Protocol X Y Z :=
  (C.swap.pruneHoleAlice (C.hasBob_eq_swap ▸ h)).swap

private theorem plug_comp (C₁ C₂ : ProtocolCtx X Y Z) (q : Protocol X Y Z) :
    (C₁.comp C₂).plug q = C₁.plug (C₂.plug q) := by
  induction C₁ with
  | hole => rfl
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [comp, plug, ih]

private theorem sideLeafCount_comp (C₁ C₂ : ProtocolCtx X Y Z) :
    (C₁.comp C₂).sideLeafCount = C₁.sideLeafCount + C₂.sideLeafCount := by
  induction C₁ with
  | hole => simp only [comp, sideLeafCount, zero_add]
  | aliceLeft _ _ _ ih | aliceRight _ _ _ ih | bobLeft _ _ _ ih | bobRight _ _ _ ih =>
    simp only [comp, sideLeafCount, ih]; omega

private theorem aliceReaches_eq_true_of_hasAlice_eq_false (C : ProtocolCtx X Y Z)
    (h : C.hasAlice = false) (x : X) : C.aliceReaches x = true := by
  induction C with
  | hole => rfl
  | aliceLeft _ _ _ _ | aliceRight _ _ _ _ => cases h
  | bobLeft _ _ _ ih | bobRight _ _ _ ih => exact ih h

private theorem bobReaches_eq_true_of_hasBob_eq_false (C : ProtocolCtx X Y Z)
    (h : C.hasBob = false) (y : Y) : C.bobReaches y = true := by
  rw [bobReaches_eq_swap]
  exact aliceReaches_eq_true_of_hasAlice_eq_false C.swap (C.hasBob_eq_swap ▸ h) y

private theorem run_plug_of_reaches (C : ProtocolCtx X Y Z) (q : Protocol X Y Z) (x : X) (y : Y)
    (hx : C.aliceReaches x = true) (hy : C.bobReaches y = true) :
    (C.plug q).run x y = q.run x y := by
  induction C with
  | hole => rfl
  | aliceLeft send C p₁ ih =>
    simp only [aliceReaches, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp only [plug, Protocol.run_alice, hx.1, Bool.cond_false]
    exact ih hx.2 hy
  | aliceRight send p₀ C ih =>
    simp only [aliceReaches, Bool.and_eq_true] at hx
    simp only [plug, Protocol.run_alice, hx.1, Bool.cond_true]
    exact ih hx.2 hy
  | bobLeft send C p₁ ih =>
    simp only [bobReaches, Bool.and_eq_true, Bool.not_eq_true'] at hy
    simp only [plug, Protocol.run_bob, hy.1, Bool.cond_false]
    exact ih hx hy.2
  | bobRight send p₀ C ih =>
    simp only [bobReaches, Bool.and_eq_true] at hy
    simp only [plug, Protocol.run_bob, hy.1, Bool.cond_true]
    exact ih hx hy.2

private theorem leafCount_pruneHoleAlice_le (C : ProtocolCtx X Y Z) (h : C.hasAlice = true) :
    (C.pruneHoleAlice h).leafCount ≤ C.sideLeafCount := by
  induction C with
  | hole => cases h
  | aliceLeft send C p₁ ih =>
    simp only [pruneHoleAlice, sideLeafCount]
    split_ifs with hC
    · simp only [Protocol.leafCount_alice]; have := ih hC; omega
    · omega
  | aliceRight send p₀ C ih =>
    simp only [pruneHoleAlice, sideLeafCount]
    split_ifs with hC
    · simp only [Protocol.leafCount_alice]; have := ih hC; omega
    · omega
  | bobLeft send C p₁ ih =>
    simp only [pruneHoleAlice, sideLeafCount, Protocol.leafCount_bob]; have := ih h; omega
  | bobRight send p₀ C ih =>
    simp only [pruneHoleAlice, sideLeafCount, Protocol.leafCount_bob]; have := ih h; omega

private theorem leafCount_pruneHoleBob_le (C : ProtocolCtx X Y Z) (h : C.hasBob = true) :
    (C.pruneHoleBob h).leafCount ≤ C.sideLeafCount := by
  rw [pruneHoleBob, leafCount_swap, ← sideLeafCount_swap]
  exact leafCount_pruneHoleAlice_le C.swap (C.hasBob_eq_swap ▸ h)

private theorem run_pruneHoleAlice (C : ProtocolCtx X Y Z) (h : C.hasAlice = true)
    (q : Protocol X Y Z) (x : X) (y : Y) (hx : C.aliceReaches x = false) :
    (C.pruneHoleAlice h).run x y = (C.plug q).run x y := by
  induction C with
  | hole => cases h
  | aliceLeft send C p₁ ih =>
    simp only [pruneHoleAlice, plug, Protocol.run_alice]
    simp only [aliceReaches] at hx
    split_ifs with hC
    · cases hs : send x with
      | true => simp only [Protocol.run_alice, hs, Bool.cond_true]
      | false =>
        simp only [hs, Bool.not_false, Bool.true_and] at hx
        simp only [Protocol.run_alice, hs, Bool.cond_false]
        exact ih hC hx
    · have hCf : C.hasAlice = false := Bool.eq_false_iff.2 hC
      have hreach := aliceReaches_eq_true_of_hasAlice_eq_false C hCf x
      rw [hreach, Bool.and_true, Bool.not_eq_false'] at hx
      simp only [hx, Bool.cond_true]
  | aliceRight send p₀ C ih =>
    simp only [pruneHoleAlice, plug, Protocol.run_alice]
    simp only [aliceReaches] at hx
    split_ifs with hC
    · cases hs : send x with
      | false => simp only [Protocol.run_alice, hs, Bool.cond_false]
      | true =>
        simp only [hs, Bool.true_and] at hx
        simp only [Protocol.run_alice, hs, Bool.cond_true]
        exact ih hC hx
    · have hCf : C.hasAlice = false := Bool.eq_false_iff.2 hC
      have hreach := aliceReaches_eq_true_of_hasAlice_eq_false C hCf x
      rw [hreach, Bool.and_true] at hx
      simp only [hx, Bool.cond_false]
  | bobLeft send C p₁ ih =>
    simp only [pruneHoleAlice, plug, Protocol.run_bob]
    cases send y
    · simp only [Bool.cond_false]; exact ih h hx
    · simp only [Bool.cond_true]
  | bobRight send p₀ C ih =>
    simp only [pruneHoleAlice, plug, Protocol.run_bob]
    cases send y
    · simp only [Bool.cond_false]
    · simp only [Bool.cond_true]; exact ih h hx

private theorem run_pruneHoleBob (C : ProtocolCtx X Y Z) (h : C.hasBob = true)
    (q : Protocol X Y Z) (x : X) (y : Y) (hy : C.bobReaches y = false) :
    (C.pruneHoleBob h).run x y = (C.plug q).run x y := by
  rw [pruneHoleBob, Protocol.run_swap,
    run_pruneHoleAlice C.swap (C.hasBob_eq_swap ▸ h) q.swap y x (C.bobReaches_eq_swap y ▸ hy),
    ← swap_plug, Protocol.run_swap]

private def recombine (C : ProtocolCtx X Y Z) (q' : Protocol X Y Z)
    (cA : C.hasAlice = true → Protocol X Y Z) (cB : C.hasBob = true → Protocol X Y Z) :
    Protocol X Y Z :=
  if hA : C.hasAlice = true then
    .alice C.aliceReaches (cA hA)
      (if hB : C.hasBob = true then .bob C.bobReaches (cB hB) q' else q')
  else
    if hB : C.hasBob = true then .bob C.bobReaches (cB hB) q' else q'

private theorem leafCount_recombine_le (C : ProtocolCtx X Y Z) (q' : Protocol X Y Z)
    (cA : C.hasAlice = true → Protocol X Y Z) (cB : C.hasBob = true → Protocol X Y Z)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hA : ∀ h, ((cA h).leafCount : ℝ) ≤ M) (hB : ∀ h, ((cB h).leafCount : ℝ) ≤ M) :
    ((C.recombine q' cA cB).leafCount : ℝ) ≤ (q'.leafCount : ℝ) + 2 * M := by
  dsimp only [recombine]
  split_ifs with h1 h2 h2
  · simp only [Protocol.leafCount_alice, Protocol.leafCount_bob, Nat.cast_add]
    linarith [hA h1, hB h2]
  · simp only [Protocol.leafCount_alice, Nat.cast_add]
    linarith [hA h1]
  · simp only [Protocol.leafCount_bob, Nat.cast_add]
    linarith [hB h2]
  · linarith

private theorem depth_recombine_le (C : ProtocolCtx X Y Z) (q' : Protocol X Y Z)
    (cA : C.hasAlice = true → Protocol X Y Z) (cB : C.hasBob = true → Protocol X Y Z)
    {B : ℝ} (hq : (q'.depth : ℝ) + 2 ≤ B)
    (hA : ∀ h, ((cA h).depth : ℝ) + 2 ≤ B) (hB : ∀ h, ((cB h).depth : ℝ) + 2 ≤ B) :
    ((C.recombine q' cA cB).depth : ℝ) ≤ B := by
  dsimp only [recombine]
  split_ifs with h1 h2 h2
  · simp only [Protocol.depth_alice, Protocol.depth_bob, Nat.cast_add, Nat.cast_one, Nat.cast_max]
    have hm2 : max ((cB h2).depth : ℝ) (q'.depth : ℝ) ≤ B - 2 :=
      max_le (by linarith [hB h2]) (by linarith)
    have hm1 : max ((cA h1).depth : ℝ) (max ((cB h2).depth : ℝ) (q'.depth : ℝ) + 1) ≤ B - 1 :=
      max_le (by linarith [hA h1]) (by linarith)
    linarith
  · simp only [Protocol.depth_alice, Nat.cast_add, Nat.cast_one, Nat.cast_max]
    have hm : max ((cA h1).depth : ℝ) (q'.depth : ℝ) ≤ B - 2 :=
      max_le (by linarith [hA h1]) (by linarith)
    linarith
  · simp only [Protocol.depth_bob, Nat.cast_add, Nat.cast_one, Nat.cast_max]
    have hm : max ((cB h2).depth : ℝ) (q'.depth : ℝ) ≤ B - 2 :=
      max_le (by linarith [hB h2]) (by linarith)
    linarith
  · linarith

private theorem run_recombine (C : ProtocolCtx X Y Z) (q q' : Protocol X Y Z)
    (cA : C.hasAlice = true → Protocol X Y Z) (cB : C.hasBob = true → Protocol X Y Z)
    (hq : ∀ x y, C.aliceReaches x = true → C.bobReaches y = true → q'.run x y = q.run x y)
    (hA : ∀ h x y, C.aliceReaches x = false → (cA h).run x y = (C.plug q).run x y)
    (hB : ∀ h x y, C.bobReaches y = false → (cB h).run x y = (C.plug q).run x y)
    (x : X) (y : Y) :
    (C.recombine q' cA cB).run x y = (C.plug q).run x y := by
  dsimp only [recombine]
  by_cases ha : C.hasAlice = true
  · simp only [ha, ↓reduceDIte, Protocol.run_alice]
    cases hxa : C.aliceReaches x with
    | false =>
      simp only [Bool.cond_false]
      exact hA ha x y hxa
    | true =>
      simp only [Bool.cond_true]
      by_cases hb : C.hasBob = true
      · simp only [hb, ↓reduceDIte, Protocol.run_bob]
        cases hyb : C.bobReaches y with
        | false =>
          simp only [Bool.cond_false]
          exact hB hb x y hyb
        | true =>
          simp only [Bool.cond_true]
          rw [hq x y hxa hyb, run_plug_of_reaches C q x y hxa hyb]
      · simp only [hb, Bool.false_eq_true, ↓reduceDIte]
        have hyb := bobReaches_eq_true_of_hasBob_eq_false C (Bool.eq_false_iff.2 hb) y
        rw [hq x y hxa hyb, run_plug_of_reaches C q x y hxa hyb]
  · simp only [ha, Bool.false_eq_true, ↓reduceDIte]
    have hxa := aliceReaches_eq_true_of_hasAlice_eq_false C (Bool.eq_false_iff.2 ha) x
    by_cases hb : C.hasBob = true
    · simp only [hb, ↓reduceDIte, Protocol.run_bob]
      cases hyb : C.bobReaches y with
      | false =>
        simp only [Bool.cond_false]
        exact hB hb x y hyb
      | true =>
        simp only [Bool.cond_true]
        rw [hq x y hxa hyb, run_plug_of_reaches C q x y hxa hyb]
    · simp only [hb, Bool.false_eq_true, ↓reduceDIte]
      have hyb := bobReaches_eq_true_of_hasBob_eq_false C (Bool.eq_false_iff.2 hb) y
      rw [hq x y hxa hyb, run_plug_of_reaches C q x y hxa hyb]

end ProtocolCtx

/-! ### Protocol balancing and depth-vs-leaf-count converse -/

namespace Protocol

variable {X Y Z : Type*}

private theorem mul_le_pred_mul_of_two_mul_le {K m L : ℕ} (hK : 2 ≤ K) (h2m : 2 * m ≤ L) :
    K * m ≤ (K - 1) * L := by
  have hK2 : K ≤ 2 * (K - 1) := by omega
  calc K * m ≤ 2 * (K - 1) * m := Nat.mul_le_mul_right m hK2
    _ = (K - 1) * (2 * m) := by ring
    _ ≤ (K - 1) * L := Nat.mul_le_mul_left (K - 1) h2m

private theorem mul_le_pred_mul_of_gt {K c m L : ℕ} (hK : 2 ≤ K) (hsum : c + m = L)
    (hgt : ¬ K * c ≤ L) : K * m ≤ (K - 1) * L := by
  have h1 : K * c + K * m = K * L := by rw [← Nat.mul_add, hsum]
  have h2 : (K - 1) * L + L = K * L := by
    cases K with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  omega

private def branchNode (isBob : Bool) (sA : X → Bool) (sB : Y → Bool)
    (u₀ u₁ : Protocol X Y Z) : Protocol X Y Z :=
  if isBob then .bob sB u₀ u₁ else .alice sA u₀ u₁

private theorem run_branchNode (isBob : Bool) (sA : X → Bool) (sB : Y → Bool)
    {u₀ u₁ u₀' u₁' : Protocol X Y Z}
    (h₀ : ∀ x y, u₀'.run x y = u₀.run x y) (h₁ : ∀ x y, u₁'.run x y = u₁.run x y) (x : X) (y : Y) :
    (branchNode isBob sA sB u₀' u₁').run x y = (branchNode isBob sA sB u₀ u₁).run x y := by
  cases isBob <;> simp only [branchNode, Bool.false_eq_true, ↓reduceIte, run_alice, run_bob]
  · cases sA x <;> [exact h₀ x y; exact h₁ x y]
  · cases sB y <;> [exact h₀ x y; exact h₁ x y]

private theorem leafCount_branchNode (isBob : Bool) (sA : X → Bool) (sB : Y → Bool)
    (u₀ u₁ : Protocol X Y Z) :
    (branchNode isBob sA sB u₀ u₁).leafCount = u₀.leafCount + u₁.leafCount := by
  cases isBob <;> simp [branchNode]

private theorem depth_branchNode (isBob : Bool) (sA : X → Bool) (sB : Y → Bool)
    (u₀ u₁ : Protocol X Y Z) :
    (branchNode isBob sA sB u₀ u₁).depth = max u₀.depth u₁.depth + 1 := by
  cases isBob <;> simp [branchNode]

private theorem balance_spine_split_node {K L : ℕ} (hK : 2 ≤ K)
    {C : ProtocolCtx X Y Z} {u₀ u₁ : Protocol X Y Z}
    (isBob : Bool) (sendA : X → Bool) (sendB : Y → Bool)
    (hsum : C.sideLeafCount + (u₀.leafCount + u₁.leafCount) = L)
    (hKC : K * C.sideLeafCount ≤ L)
    (ih₀ : ∀ C₁ : ProtocolCtx X Y Z,
      C₁.sideLeafCount + u₀.leafCount = L → K * C₁.sideLeafCount ≤ L →
      ∃ (C' : ProtocolCtx X Y Z) (a b : Protocol X Y Z) (isBob' : Bool)
        (sA : X → Bool) (sB : Y → Bool),
        C₁.plug u₀ = C'.plug (branchNode isBob' sA sB a b) ∧
        K * C'.sideLeafCount ≤ L ∧ K * a.leafCount ≤ (K - 1) * L ∧
        K * b.leafCount ≤ (K - 1) * L ∧ C'.sideLeafCount + a.leafCount + b.leafCount = L)
    (ih₁ : ∀ C₁ : ProtocolCtx X Y Z,
      C₁.sideLeafCount + u₁.leafCount = L → K * C₁.sideLeafCount ≤ L →
      ∃ (C' : ProtocolCtx X Y Z) (a b : Protocol X Y Z) (isBob' : Bool)
        (sA : X → Bool) (sB : Y → Bool),
        C₁.plug u₁ = C'.plug (branchNode isBob' sA sB a b) ∧
        K * C'.sideLeafCount ≤ L ∧ K * a.leafCount ≤ (K - 1) * L ∧
        K * b.leafCount ≤ (K - 1) * L ∧ C'.sideLeafCount + a.leafCount + b.leafCount = L) :
    ∃ (C' : ProtocolCtx X Y Z) (a b : Protocol X Y Z) (isBob' : Bool)
      (sA : X → Bool) (sB : Y → Bool),
      C.plug (branchNode isBob sendA sendB u₀ u₁) = C'.plug (branchNode isBob' sA sB a b) ∧
      K * C'.sideLeafCount ≤ L ∧ K * a.leafCount ≤ (K - 1) * L ∧
      K * b.leafCount ≤ (K - 1) * L ∧ C'.sideLeafCount + a.leafCount + b.leafCount = L := by
  let stepL : ProtocolCtx X Y Z :=
    if isBob then .bobLeft sendB .hole u₁ else .aliceLeft sendA .hole u₁
  let stepR : ProtocolCtx X Y Z :=
    if isBob then .bobRight sendB u₀ .hole else .aliceRight sendA u₀ .hole
  have hL_plug : (C.comp stepL).plug u₀ = C.plug (branchNode isBob sendA sendB u₀ u₁) := by
    cases isBob <;> simp [stepL, branchNode, ProtocolCtx.plug_comp, ProtocolCtx.plug]
  have hR_plug : (C.comp stepR).plug u₁ = C.plug (branchNode isBob sendA sendB u₀ u₁) := by
    cases isBob <;> simp [stepR, branchNode, ProtocolCtx.plug_comp, ProtocolCtx.plug]
  have hL_side : (C.comp stepL).sideLeafCount = C.sideLeafCount + u₁.leafCount := by
    cases isBob <;> simp [stepL, ProtocolCtx.sideLeafCount_comp, ProtocolCtx.sideLeafCount]
  have hR_side : (C.comp stepR).sideLeafCount = C.sideLeafCount + u₀.leafCount := by
    cases isBob <;> simp [stepR, ProtocolCtx.sideLeafCount_comp, ProtocolCtx.sideLeafCount]
  by_cases h01 : u₀.leafCount ≤ u₁.leafCount
  · by_cases hstep : K * (C.sideLeafCount + u₀.leafCount) ≤ L
    · obtain ⟨C', a, b, isBob', sA, sB, heq, h1, h2, h3, h4⟩ :=
        ih₁ (C.comp stepR) (by omega) (by rw [hR_side]; exact hstep)
      exact ⟨C', a, b, isBob', sA, sB, hR_plug.symm.trans heq, h1, h2, h3, h4⟩
    · exact ⟨C, u₀, u₁, isBob, sendA, sendB, rfl, hKC,
        mul_le_pred_mul_of_two_mul_le hK (by omega),
        mul_le_pred_mul_of_gt hK (by omega) hstep, by omega⟩
  · by_cases hstep : K * (C.sideLeafCount + u₁.leafCount) ≤ L
    · obtain ⟨C', a, b, isBob', sA, sB, heq, h1, h2, h3, h4⟩ :=
        ih₀ (C.comp stepL) (by omega) (by rw [hL_side]; exact hstep)
      exact ⟨C', a, b, isBob', sA, sB, hL_plug.symm.trans heq, h1, h2, h3, h4⟩
    · exact ⟨C, u₀, u₁, isBob, sendA, sendB, rfl, hKC,
        mul_le_pred_mul_of_gt hK (by omega) hstep,
        mul_le_pred_mul_of_two_mul_le hK (by omega), by omega⟩

private theorem balance_spine_split_aux {K L : ℕ} (hK : 2 ≤ K) (hLK : K < L) :
    ∀ (u : Protocol X Y Z) (C : ProtocolCtx X Y Z),
      C.sideLeafCount + u.leafCount = L →
      K * C.sideLeafCount ≤ L →
      ∃ (C' : ProtocolCtx X Y Z) (u₀ u₁ : Protocol X Y Z) (isBob : Bool)
        (sendA : X → Bool) (sendB : Y → Bool),
        C.plug u = C'.plug (branchNode isBob sendA sendB u₀ u₁) ∧
        K * C'.sideLeafCount ≤ L ∧
        K * u₀.leafCount ≤ (K - 1) * L ∧
        K * u₁.leafCount ≤ (K - 1) * L ∧
        C'.sideLeafCount + u₀.leafCount + u₁.leafCount = L := by
  intro u
  induction u with
  | output _ =>
    intro C hsum hKC
    simp only [leafCount_output] at hsum
    have hCeq : C.sideLeafCount = L - 1 := by omega
    rw [hCeq] at hKC
    have : 2 * (L - 1) ≤ K * (L - 1) := Nat.mul_le_mul_right _ hK
    omega
  | alice send u₀ u₁ ih₀ ih₁ =>
    intro C hsum hKC
    exact balance_spine_split_node hK false send (fun _ => false)
      (by simpa only [leafCount_alice] using hsum) hKC ih₀ ih₁
  | bob send u₀ u₁ ih₀ ih₁ =>
    intro C hsum hKC
    exact balance_spine_split_node hK true (fun _ => false) send
      (by simpa only [leafCount_bob] using hsum) hKC ih₀ ih₁

private theorem rpow_add_le_of_one_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  have hab : 0 < a + b := by linarith
  have h1 : (a / (a + b)) ^ p ≤ a / (a + b) := by
    calc (a / (a + b)) ^ p ≤ (a / (a + b)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hab).2 (by linarith)) hp
      _ = a / (a + b) := Real.rpow_one _
  have h2 : (b / (a + b)) ^ p ≤ b / (a + b) := by
    calc (b / (a + b)) ^ p ≤ (b / (a + b)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hab).2 (by linarith)) hp
      _ = b / (a + b) := Real.rpow_one _
  rw [Real.div_rpow ha hab.le] at h1
  rw [Real.div_rpow hb hab.le] at h2
  have hsum : (a ^ p + b ^ p) / (a + b) ^ p ≤ 1 := by
    rw [add_div]
    have : a / (a + b) + b / (a + b) = 1 := by field_simp
    linarith
  exact (div_le_one (Real.rpow_pos_of_pos hab p)).1 hsum

private theorem balance_rpow_step {a b c L ε : ℝ} {K : ℕ}
    (hK : 2 ≤ K) (hε : 0 < ε) (hKε : 2 * (1 / (K : ℝ)) ^ ε ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hL : 0 < L)
    (hsum : c + a + b = L) (hcL : (K : ℝ) * c ≤ L) :
    a ^ (1 + ε) + b ^ (1 + ε) + 2 * c ^ (1 + ε) ≤ L ^ (1 + ε) := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hab : a ^ (1 + ε) + b ^ (1 + ε) ≤ (a + b) ^ (1 + ε) :=
    rpow_add_le_of_one_le ha hb (by linarith)
  have h1 : (a + b) ^ (1 + ε) ≤ (a + b) * L ^ ε := by
    have hab_le : a + b ≤ L := by linarith
    have hpow : (a + b) ^ ε ≤ L ^ ε := Real.rpow_le_rpow (by linarith) hab_le hε.le
    rw [Real.rpow_add' (by linarith) (by linarith), Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hpow (by linarith)
  have h2 : 2 * c ^ (1 + ε) ≤ c * L ^ ε := by
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp [Real.zero_rpow (by linarith : (1 : ℝ) + ε ≠ 0)]
    have hc_div : c / L ≤ 1 / (K : ℝ) := by
      rw [div_le_div_iff₀ hL hKpos]
      linarith
    have hpow : (c / L) ^ ε ≤ (1 / (K : ℝ)) ^ ε :=
      Real.rpow_le_rpow (by positivity) hc_div hε.le
    have h2pow : 2 * (c / L) ^ ε ≤ 1 := by linarith
    have hmul : 2 * c ^ ε ≤ L ^ ε := by
      rw [Real.div_rpow hc hL.le] at h2pow
      have hLε : 0 < L ^ ε := Real.rpow_pos_of_pos hL ε
      have := (div_le_iff₀ hLε).1 (show c ^ ε / L ^ ε ≤ 1 / 2 by linarith)
      linarith
    rw [Real.rpow_add hcpos, Real.rpow_one]
    nlinarith
  have hL_eq : L ^ (1 + ε) = (a + b + c) * L ^ ε := by
    rw [Real.rpow_add hL, Real.rpow_one]
    have : a + b + c = L := by linarith
    rw [this]
  linarith

private theorem depth_le_leafCount (p : Protocol X Y Z) : p.depth ≤ p.leafCount := by
  induction p with
  | output _ => simp
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
    have h0 := p₀.leafCount_pos
    have h1 := p₁.leafCount_pos
    simp only [depth_alice, depth_bob, leafCount_alice, leafCount_bob]
    omega

private theorem log_step_le {K : ℕ} (hK : 2 ≤ K) {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hKm : K * m ≤ (K - 1) * L) :
    (3 : ℝ) * (K : ℝ) * Real.log (m : ℝ) + 3 ≤ (3 : ℝ) * (K : ℝ) * Real.log (L : ℝ) := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hmpos : (0 : ℝ) < m := by positivity
  have hLpos : (0 : ℝ) < L := by positivity
  have hKm_r : (K : ℝ) * (m : ℝ) ≤ ((K : ℝ) - 1) * (L : ℝ) := by
    have h1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h1]
    exact_mod_cast hKm
  have hdiv : (m : ℝ) / (L : ℝ) ≤ 1 - 1 / (K : ℝ) := by
    rw [div_le_iff₀ hLpos]
    have : (1 - 1 / (K : ℝ)) * (L : ℝ) = ((K : ℝ) - 1) * (L : ℝ) / (K : ℝ) := by field_simp
    rw [this, le_div_iff₀ hKpos]
    linarith
  have hexp : 1 - 1 / (K : ℝ) ≤ Real.exp (-(1 / (K : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (K : ℝ)))]
  have hlog : Real.log ((m : ℝ) / (L : ℝ)) ≤ -(1 / (K : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) (hdiv.trans hexp)
    rwa [Real.log_exp] at h1
  rw [Real.log_div hmpos.ne' hLpos.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 3 * (K : ℝ) by positivity)
  have hcancel : 3 * (K : ℝ) * (-(1 / (K : ℝ))) = -3 := by field_simp
  linarith

private theorem pos_of_two_mul_rpow_le_one {K : ℕ} {ε : ℝ} (hK : 2 ≤ K)
    (hKε : 2 * (1 / (K : ℝ)) ^ ε ≤ 1) : 0 < ε := by
  by_contra hle
  push Not at hle
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hinv_pos : 0 < 1 / (K : ℝ) := by positivity
  have hinv_le : 1 / (K : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hK1
  have hpow : (1 : ℝ) ≤ (1 / (K : ℝ)) ^ ε := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hinv_pos hinv_le hle
  linarith

/-- **Protocol-tree `(1 + ε)`-leaf, `O_ε(log L)`-depth balancing**: for every integer `K ≥ 2` and
real `ε` with `2 * (1 / K) ^ ε ≤ 1` (which automatically forces `0 < ε`), every deterministic
two-party protocol `p : Protocol X Y Z` has an input-by-input equivalent protocol `p'`
(`∀ x y, p'.run x y = p.run x y`) with `p'.leafCount ≤ p.leafCount ^ (1 + ε)` and
`p'.depth ≤ K + 3 * K * Real.log p.leafCount`. -/
theorem exists_balanced {K : ℕ} {ε : ℝ} (hK : 2 ≤ K)
    (hKε : 2 * (1 / (K : ℝ)) ^ ε ≤ 1) (p : Protocol X Y Z) :
    ∃ p' : Protocol X Y Z,
      (∀ x y, p'.run x y = p.run x y) ∧
      (p'.leafCount : ℝ) ≤ (p.leafCount : ℝ) ^ (1 + ε) ∧
      (p'.depth : ℝ) ≤ (K : ℝ) + 3 * (K : ℝ) * Real.log (p.leafCount : ℝ) := by
  have hε : 0 < ε := pos_of_two_mul_rpow_le_one hK hKε
  suffices hmain : ∀ N : ℕ, ∀ p : Protocol X Y Z, p.leafCount ≤ N →
      ∃ p' : Protocol X Y Z,
        (∀ x y, p'.run x y = p.run x y) ∧
        (p'.leafCount : ℝ) ≤ (p.leafCount : ℝ) ^ (1 + ε) ∧
        (p'.depth : ℝ) ≤ (K : ℝ) + 3 * (K : ℝ) * Real.log (p.leafCount : ℝ) from
    hmain p.leafCount p le_rfl
  intro N
  induction N with
  | zero => intro p hp; exact absurd hp (not_le_of_gt p.leafCount_pos)
  | succ N ih =>
    intro p hpN
    by_cases hsmall : p.leafCount ≤ K
    · refine ⟨p, fun _ _ => rfl, ?_, ?_⟩
      · have h1 : (1 : ℝ) ≤ (p.leafCount : ℝ) := by exact_mod_cast p.leafCount_pos
        calc (p.leafCount : ℝ) = (p.leafCount : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p.leafCount : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      · have hle : p.depth ≤ K := (depth_le_leafCount p).trans hsmall
        have hlog : 0 ≤ Real.log (p.leafCount : ℝ) :=
          Real.log_nonneg (by exact_mod_cast p.leafCount_pos)
        cast_nlinarith [show (0 : ℝ) ≤ 3 * (K : ℝ) by positivity]
    · have hLK : K < p.leafCount := by omega
      obtain ⟨C, u₀, u₁, isBob, sA, sB, hplug, hKC, hu₀, hu₁, hsum⟩ :=
        balance_spine_split_aux hK hLK p .hole (by simp [ProtocolCtx.sideLeafCount])
          (by simp [ProtocolCtx.sideLeafCount])
      obtain ⟨u₀', hu₀_run, hu₀_leaf, hu₀_dep⟩ := ih u₀ (by have := u₁.leafCount_pos; omega)
      obtain ⟨u₁', hu₁_run, hu₁_leaf, hu₁_dep⟩ := ih u₁ (by have := u₀.leafCount_pos; omega)
      have hc_lt : C.sideLeafCount ≤ N := by
        have := u₀.leafCount_pos
        have := u₁.leafCount_pos
        omega
      let q := branchNode isBob sA sB u₀ u₁
      let q' := branchNode isBob sA sB u₀' u₁'
      have hprune_bal : ∀ r : Protocol X Y Z, r.leafCount ≤ C.sideLeafCount →
          ∃ r' : Protocol X Y Z,
            (∀ x y, r'.run x y = r.run x y) ∧
            (r'.leafCount : ℝ) ≤ (C.sideLeafCount : ℝ) ^ (1 + ε) ∧
            (r'.depth : ℝ) ≤ (K : ℝ) + 3 * (K : ℝ) * Real.log (C.sideLeafCount : ℝ) :=
        fun r hle => by
          obtain ⟨r', hrun, hleaf, hdep⟩ := ih r (hle.trans hc_lt)
          have hpos_r : (0 : ℝ) < (r.leafCount : ℝ) := by exact_mod_cast r.leafCount_pos
          have hle_r : (r.leafCount : ℝ) ≤ (C.sideLeafCount : ℝ) := by exact_mod_cast hle
          refine ⟨r', hrun,
            hleaf.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hle_r (by positivity)),
            hdep.trans (by nlinarith [Real.log_le_log hpos_r hle_r])⟩
      have hA_ex (hA : C.hasAlice = true) :=
        hprune_bal (C.pruneHoleAlice hA) (C.leafCount_pruneHoleAlice_le hA)
      have hB_ex (hB : C.hasBob = true) :=
        hprune_bal (C.pruneHoleBob hB) (C.leafCount_pruneHoleBob_le hB)
      classical
      let cA : C.hasAlice = true → Protocol X Y Z := fun hA => Classical.choose (hA_ex hA)
      let cB : C.hasBob = true → Protocol X Y Z := fun hB => Classical.choose (hB_ex hB)
      refine ⟨C.recombine q' cA cB, fun x y => ?_, ?_, ?_⟩
      · have h1 := C.run_recombine q q' cA cB
          (fun x' y' _ _ => run_branchNode isBob sA sB hu₀_run hu₁_run x' y')
          (fun hA x' y' hx' => (Classical.choose_spec (hA_ex hA)).1 x' y' |>.trans
            (C.run_pruneHoleAlice hA q x' y' hx'))
          (fun hB x' y' hy' => (Classical.choose_spec (hB_ex hB)).1 x' y' |>.trans
            (C.run_pruneHoleBob hB q x' y' hy')) x y
        exact h1.trans (congrFun (congrFun (congrArg Protocol.run hplug.symm) x) y)
      · have hrecomb := C.leafCount_recombine_le q' cA cB
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (fun hA => (Classical.choose_spec (hA_ex hA)).2.1)
          (fun hB => (Classical.choose_spec (hB_ex hB)).2.1)
        have hstep := balance_rpow_step (L := (p.leafCount : ℝ)) hK hε hKε
          (Nat.cast_nonneg u₀.leafCount) (Nat.cast_nonneg u₁.leafCount)
          (Nat.cast_nonneg C.sideLeafCount) (by exact_mod_cast p.leafCount_pos)
          (by exact_mod_cast hsum) (by exact_mod_cast hKC)
        rw [leafCount_branchNode, Nat.cast_add] at hrecomb
        linarith
      · set B_dep : ℝ := (K : ℝ) + 3 * (K : ℝ) * Real.log (p.leafCount : ℝ)
        have hd_u0 : (u₀'.depth : ℝ) + 3 ≤ B_dep := by
          linarith [hu₀_dep, log_step_le hK u₀.leafCount_pos p.leafCount_pos hu₀]
        have hd_u1 : (u₁'.depth : ℝ) + 3 ≤ B_dep := by
          linarith [hu₁_dep, log_step_le hK u₁.leafCount_pos p.leafCount_pos hu₁]
        have hd_q : (q'.depth : ℝ) + 2 ≤ B_dep := by
          rw [depth_branchNode, Nat.cast_add, Nat.cast_one, Nat.cast_max]
          linarith [max_le (by linarith : (u₀'.depth : ℝ) ≤ B_dep - 3)
            (by linarith : (u₁'.depth : ℝ) ≤ B_dep - 3)]
        have hK_step_c (hcne : C.sideLeafCount ≠ 0) :
            3 * (K : ℝ) * Real.log (C.sideLeafCount : ℝ) + 3 ≤
              3 * (K : ℝ) * Real.log (p.leafCount : ℝ) :=
          log_step_le hK (Nat.pos_of_ne_zero hcne) p.leafCount_pos
            (hKC.trans (Nat.le_mul_of_pos_left p.leafCount (by omega)))
        refine C.depth_recombine_le q' cA cB hd_q
          (fun hA => by
            have := C.leafCount_pruneHoleAlice_le hA
            have := (C.pruneHoleAlice hA).leafCount_pos
            linarith [(Classical.choose_spec (hA_ex hA)).2.2, hK_step_c (by omega)])
          (fun hB => by
            have := C.leafCount_pruneHoleBob_le hB
            have := (C.pruneHoleBob hB).leafCount_pos
            linarith [(Classical.choose_spec (hB_ex hB)).2.2, hK_step_c (by omega)])

/-- **Protocol-level depth-vs-leaf-count converse** [Spira1971],
[Kushilevitz and Nisan, Chapter 2][KushilevitzNisan1997]: for any deterministic two-party search
relation `R : X → Y → Z → Prop` on `A × B` with finite minimum protocol leaf count
(`minLeafCount R A B ≠ ⊤`), the deterministic communication complexity satisfies
`CC(R, A, B) ≤ 2 + 6 * Real.log (PL(R, A, B))` (matching the converse
`minLeafCount_le_two_pow_ecomplexity`). -/
theorem ecomplexity_toNat_le_two_add_six_mul_log_minLeafCount
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y}
    (hfin : minLeafCount R A B ≠ ⊤) :
    ((ecomplexity R A B).toNat : ℝ) ≤
      2 + 6 * Real.log ((minLeafCount R A B).toNat : ℝ) := by
  set m := (minLeafCount R A B).toNat
  have hm : (m : ℕ∞) = minLeafCount R A B := ENat.natCast_toNat hfin
  have hex : ∃ p : Protocol X Y Z, p.Solves R A B ∧ p.leafCount ≤ m := by
    by_contra h
    push Not at h
    have hge : ((m + 1 : ℕ) : ℕ∞) ≤ minLeafCount R A B :=
      le_minLeafCount_iff.2 fun p hp => by exact_mod_cast h p hp
    have hnat : m + 1 ≤ m := Nat.cast_le.1 (hge.trans hm.ge)
    omega
  obtain ⟨p, hp, hple⟩ := hex
  have hKε : 2 * (1 / (2 : ℝ)) ^ (1 : ℝ) ≤ 1 := by norm_num
  obtain ⟨p', hrun, _, hdep⟩ := p.exists_balanced (K := 2) (ε := 1) le_rfl hKε
  have hp' : p'.Solves R A B := fun x hx y hy => by
    rw [hrun x y]
    exact hp x hx y hy
  have hec_le : ecomplexity R A B ≤ p'.depth := ecomplexity_le_depth hp'
  have hec_fin : ecomplexity R A B ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hec_le
  have hec_nat : (ecomplexity R A B).toNat ≤ p'.depth := by
    have : ((ecomplexity R A B).toNat : ℕ∞) ≤ p'.depth := by
      rwa [ENat.natCast_toNat hec_fin]
    exact Nat.cast_le.1 this
  have hlog_le : Real.log (p.leafCount : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by exact_mod_cast p.leafCount_pos) (by exact_mod_cast hple)
  have hdep' : (p'.depth : ℝ) ≤ 2 + 6 * Real.log (p.leafCount : ℝ) := by
    simpa only [Nat.cast_ofNat, show (3 : ℝ) * 2 = 6 by norm_num] using hdep
  cast_linarith

end Protocol

end Cslib.Communication
