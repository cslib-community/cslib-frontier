/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.Completeness
import Mathlib.Tactic.Linarith

/-!
# Balanced binary counting formulas and quantitative Frege counting

This module constructs polynomial-size propositional counting formulas (as balanced binary trees of
ripple-carry adders) and proves their basic arithmetic properties inside `Cslib.Logic.PL.Frege`
with explicit line-count and formula-width budgets, following [Buss][Buss1987].

1. **Ripple-carry addition and balanced counting trees with polynomial formula size**
   (`Cslib.Logic.PL.Frege.addBits`, `Cslib.Logic.PL.Frege.countBits`). Adding two little-endian
   bit vectors where the `k`-th bit has size at most `B * 2 ^ k` produces a vector where the `k`-th
   bit has size at most `45 * B * 2 ^ k` independently of the bit width, because the full-adder
   carry `maj x y c = (x ∧ y) ∨ ((x ∨ y) ∧ c)` mentions the carry-in `c` only once. A balanced
   adder tree of height `H` over leaves of size at most `s` therefore evaluates to the number of
   true leaves in `[off, off + 2 ^ H)` under any valuation
   (`Cslib.Logic.PL.Frege.bval_map_countBits`) while producing `H + 1` count bits each of size at
   most `2 * 90 ^ H * s` (`Cslib.Logic.PL.Frege.countBits_size_le`), which is polynomial in
   `2 ^ H`.
2. **Decision-tree arithmetic predicates** (`Cslib.Logic.PL.Frege.Formula.eqNat`,
   `Cslib.Logic.PL.Frege.Formula.relNat`, `Cslib.Logic.PL.Frege.Formula.leAddNat`). Any Boolean
   predicate on `O(H)` count bits is expressed as a binary decision tree of size `2 ^ O(H) * E`,
   still polynomial in `2 ^ H`.
3. **Quantitative Frege counting lemmas**. Applying `derivableInSizeAndWidth_of_valid` to template
   identities over `≤ 3 * H + 5` template variables yields polynomial-size Frege proofs of:
   - the single-bit increment identity along a root-to-leaf path
     (`Cslib.Logic.PL.Frege.derivableInSizeAndWidth_count_inc_single_bit`);
   - exact evaluation of a counting tree on decided leaves
     (`Cslib.Logic.PL.Frege.derivableInSizeAndWidth_count_const`);
   - invariant initialization, single-step propagation, phase weakening, and final contradiction
     (`Cslib.Logic.PL.Frege.derivableInSizeAndWidth_le_init`,
     `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_le_step`,
     `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_le_weaken`,
     `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_le_contra`).

## Main definitions

* `Cslib.Logic.PL.Frege.bval`: value of a little-endian list of Booleans.
* `Cslib.Logic.PL.Frege.addBits`, `Cslib.Logic.PL.Frege.countBits`: ripple-carry addition and
  balanced binary counting tree on `Cslib.Logic.PL.Frege.Formula`.
* `Cslib.Logic.PL.Frege.Formula.eqNat`, `Cslib.Logic.PL.Frege.Formula.relNat`,
  `Cslib.Logic.PL.Frege.Formula.leAddNat`: decision-tree arithmetic predicates on bit vectors.
* `Cslib.Logic.PL.Frege.CountSizeOK`, `Cslib.Logic.PL.Frege.cntRange`,
  `Cslib.Logic.PL.Frege.ttSize`, `Cslib.Logic.PL.Frege.bacLines`,
  `Cslib.Logic.PL.Frege.countWidth`, `Cslib.Logic.PL.Frege.cstLines`: uniform size and proof
  budgets for counting trees of height `H`.

## Main results

* `Cslib.Logic.PL.Frege.bval_map_countBits`, `Cslib.Logic.PL.Frege.bval_map_addBits`,
  `Cslib.Logic.PL.Frege.countBits_size_le`: semantic evaluation law and polynomial formula-size
  bound for the counting tree and its ripple-carry adder.
* `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_count_inc_single_bit`: single-bit increment lemma.
* `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_count_const`: exact count evaluation on decided
  leaves.
* `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_le_init`,
  `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_le_step`,
  `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_le_weaken`,
  `Cslib.Logic.PL.Frege.derivableInSizeAndWidth_le_contra`: invariant reasoning for Buss's
  pigeonhole counting proof.

## References

* [S. R. Buss, *Polynomial size proofs of the propositional pigeonhole principle*][Buss1987]
-/

public section

namespace Cslib.Logic.PL.Frege

open Formula

variable {V : Type*}

/-! ### Bit-vector formulas and ripple-carry addition -/

private def xor2 (u v : Formula V) : Formula V :=
  .or (.and u (Proposition.neg v)) (.and (Proposition.neg u) v)

private def xor3 (x y c : Formula V) : Formula V :=
  xor2 (xor2 x y) c

/-- Full-adder carry bit `(x ∧ y) ∨ ((x ∨ y) ∧ c)`: note that `c` occurs only once. -/
private def maj (x y c : Formula V) : Formula V :=
  .or (.and x y) (.and (.or x y) c)

private theorem eval_xor3 (v : V → Bool) (x y c : Formula V) :
    (xor3 x y c).eval v = xor (xor (x.eval v) (y.eval v)) (c.eval v) := by
  simp only [xor3, xor2, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Proposition.neg, Proposition.eval_imp_bool]
  cases x.eval v <;> cases y.eval v <;> cases c.eval v <;> rfl

private theorem eval_maj (v : V → Bool) (x y c : Formula V) :
    (maj x y c).eval v = ((x.eval v && y.eval v) || ((x.eval v || y.eval v) && c.eval v)) := rfl

private theorem size_xor3 (x y c : Formula V) :
    (xor3 x y c).size = 4 * x.size + 4 * y.size + 2 * c.size + 21 := by
  simp only [xor3, xor2, Proposition.size]
  omega

private theorem size_maj (x y c : Formula V) :
    (maj x y c).size = 2 * x.size + 2 * y.size + c.size + 4 := by
  simp only [maj, Proposition.size]
  omega

private theorem subst_xor3 {α : Type*} (σ : α → Formula V) (x y c : Formula α) :
    (xor3 x y c).subst σ = xor3 (x.subst σ) (y.subst σ) (c.subst σ) := rfl

private theorem subst_maj {α : Type*} (σ : α → Formula V) (x y c : Formula α) :
    (maj x y c).subst σ = maj (x.subst σ) (y.subst σ) (c.subst σ) := rfl

private theorem atoms_xor3_lt {m : ℕ} {x y c : Formula ℕ}
    (hx : ∀ a ∈ x.atoms, a < m) (hy : ∀ a ∈ y.atoms, a < m) (hc : ∀ a ∈ c.atoms, a < m) :
    ∀ a ∈ (xor3 x y c).atoms, a < m := by
  intro a ha
  simp only [xor3, xor2, Proposition.neg, Proposition.atoms, List.mem_append, List.not_mem_nil,
    or_false] at ha
  rcases ha with (((ha | ha) | (ha | ha)) | ha) | (((ha | ha) | (ha | ha)) | ha)
  all_goals first | exact hx a ha | exact hy a ha | exact hc a ha

private theorem atoms_maj_lt {m : ℕ} {x y c : Formula ℕ}
    (hx : ∀ a ∈ x.atoms, a < m) (hy : ∀ a ∈ y.atoms, a < m) (hc : ∀ a ∈ c.atoms, a < m) :
    ∀ a ∈ (maj x y c).atoms, a < m := by
  intro a ha
  simp only [maj, Proposition.atoms, List.mem_append] at ha
  rcases ha with (ha | ha) | ((ha | ha) | ha)
  all_goals first | exact hx a ha | exact hy a ha | exact hc a ha

/-- Value of a little-endian list of Booleans. -/
@[expose] def bval : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bval bs

private theorem full_adder_identity (x y c : Bool) :
    (xor (xor x y) c).toNat + 2 * ((x && y) || ((x || y) && c)).toNat =
      x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> rfl

private def addAux : Formula V → List (Formula V) → List (Formula V) → List (Formula V)
  | c, x :: xs, y :: ys => xor3 x y c :: addAux (maj x y c) xs ys
  | c, _, _ => [c]

/-- Ripple-carry addition of two little-endian bit-vector formulas of equal length. -/
def addBits (X Y : List (Formula V)) : List (Formula V) :=
  addAux ⊥ X Y

private theorem addAux_length :
    ∀ (X Y : List (Formula V)) (c : Formula V), X.length = Y.length →
      (addAux c X Y).length = X.length + 1
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: _, [], _, h => absurd h (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, c, h => by
    simp only [addAux, List.length_cons, addAux_length xs ys _ (Nat.succ.inj h)]

/-- The ripple-carry sum of two equal-length bit vectors has one extra bit (the final carry). -/
theorem addBits_length (X Y : List (Formula V)) (h : X.length = Y.length) :
    (addBits X Y).length = X.length + 1 :=
  addAux_length X Y ⊥ h

private theorem bval_map_addAux (v : V → Bool) :
    ∀ (X Y : List (Formula V)) (c : Formula V), X.length = Y.length →
      bval ((addAux c X Y).map (Proposition.eval v)) =
        bval (X.map (Proposition.eval v)) + bval (Y.map (Proposition.eval v)) + (c.eval v).toNat
  | [], [], c, _ => by simp only [addAux, List.map_cons, List.map_nil, bval]; omega
  | [], _ :: _, _, h => absurd h.symm (Nat.succ_ne_zero _)
  | _ :: _, [], _, h => absurd h (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, c, h => by
    have ih := bval_map_addAux v xs ys (maj x y c) (Nat.succ.inj h)
    have hfa := full_adder_identity (x.eval v) (y.eval v) (c.eval v)
    simp only [addAux, List.map_cons, bval, ih, eval_xor3, eval_maj]
    omega

/-- Semantic correctness of ripple-carry addition: exact sum with no overflow. -/
theorem bval_map_addBits (v : V → Bool) (X Y : List (Formula V)) (h : X.length = Y.length) :
    bval ((addBits X Y).map (Proposition.eval v)) =
      bval (X.map (Proposition.eval v)) + bval (Y.map (Proposition.eval v)) := by
  rw [addBits, bval_map_addAux v X Y ⊥ h]
  rfl

private theorem map_subst_addAux {α : Type*} (σ : α → Formula V) :
    ∀ (X Y : List (Formula α)) (c : Formula α),
      (addAux c X Y).map (Proposition.subst σ) =
        addAux (c.subst σ) (X.map (Proposition.subst σ)) (Y.map (Proposition.subst σ))
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, c => by
    simp only [addAux, List.map_cons, subst_xor3, subst_maj, map_subst_addAux σ xs ys]

private theorem map_subst_addBits {α : Type*} (σ : α → Formula V) (X Y : List (Formula α)) :
    (addBits X Y).map (Proposition.subst σ) =
      addBits (X.map (Proposition.subst σ)) (Y.map (Proposition.subst σ)) :=
  map_subst_addAux σ X Y ⊥

private theorem atoms_addAux_lt {m : ℕ} :
    ∀ (X Y : List (Formula ℕ)) (c : Formula ℕ),
      (∀ a ∈ c.atoms, a < m) →
      (∀ x ∈ X, ∀ a ∈ x.atoms, a < m) →
      (∀ y ∈ Y, ∀ a ∈ y.atoms, a < m) →
      ∀ z ∈ addAux c X Y, ∀ a ∈ z.atoms, a < m
  | [], _, c, hc, _, _, z, hz => by
    simp only [addAux, List.mem_singleton] at hz; exact hz ▸ hc
  | _ :: _, [], c, hc, _, _, z, hz => by
    simp only [addAux, List.mem_singleton] at hz; exact hz ▸ hc
  | x :: xs, y :: ys, c, hc, hX, hY, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact atoms_xor3_lt (hX x List.mem_cons_self) (hY y List.mem_cons_self) hc
    · exact atoms_addAux_lt xs ys (maj x y c)
        (atoms_maj_lt (hX x List.mem_cons_self) (hY y List.mem_cons_self) hc)
        (fun u hu => hX u (List.mem_cons_of_mem _ hu))
        (fun u hu => hY u (List.mem_cons_of_mem _ hu)) z hz

private theorem atoms_addBits_lt {m : ℕ} {X Y : List (Formula ℕ)}
    (hX : ∀ x ∈ X, ∀ a ∈ x.atoms, a < m) (hY : ∀ y ∈ Y, ∀ a ∈ y.atoms, a < m) :
    ∀ z ∈ addBits X Y, ∀ a ∈ z.atoms, a < m :=
  atoms_addAux_lt X Y ⊥ (fun _ h => nomatch h) hX hY

/-- Weighted formula-size bound: the `k`-th bit of `X` has size at most `B * 2 ^ k`. -/
private def SzB : ℕ → List (Formula V) → Prop
  | _, [] => True
  | B, x :: xs => x.size ≤ B ∧ SzB (2 * B) xs

private theorem SzB.mono : ∀ (X : List (Formula V)) {B B' : ℕ}, B ≤ B' → SzB B X → SzB B' X
  | [], _, _, _, _ => trivial
  | _ :: xs, _, _, hB, h => ⟨h.1.trans hB, SzB.mono xs (Nat.mul_le_mul_left 2 hB) h.2⟩

private theorem SzB.of_forall_le :
    ∀ (X : List (Formula V)) {B : ℕ}, (∀ x ∈ X, x.size ≤ B) → SzB B X
  | [], _, _ => trivial
  | x :: xs, B, h =>
    ⟨h x List.mem_cons_self,
      SzB.mono xs (by omega) (SzB.of_forall_le xs fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

private theorem SzB.size_le :
    ∀ (X : List (Formula V)) {B : ℕ}, SzB B X → ∀ x ∈ X, x.size ≤ B * 2 ^ X.length
  | [], _, _, _, hx => nomatch hx
  | y :: ys, B, h, x, hx => by
    have hpos : 1 ≤ 2 ^ ys.length := Nat.one_le_two_pow
    have hE : B * 2 ^ (y :: ys).length = 2 * B * 2 ^ ys.length := by
      rw [List.length_cons, pow_succ, Nat.mul_comm (2 ^ ys.length) 2, ← Nat.mul_assoc,
        Nat.mul_comm B 2]
    rw [hE]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have h1 : 2 * B * 1 ≤ 2 * B * 2 ^ ys.length := Nat.mul_le_mul_left _ hpos
      have := h.1
      omega
    · exact SzB.size_le ys h.2 x hx'

private theorem SzB.addAux :
    ∀ (X Y : List (Formula V)) (c : Formula V) {B : ℕ}, 1 ≤ B → c.size ≤ 8 * B →
      SzB B X → SzB B Y → SzB (45 * B) (addAux c X Y)
  | [], _, c, B, _, hc, _, _ => ⟨by omega, trivial⟩
  | _ :: _, [], c, B, _, hc, _, _ => ⟨by omega, trivial⟩
  | x :: xs, y :: ys, c, B, hB, hc, hX, hY => by
    have ih := SzB.addAux xs ys (maj x y c) (B := 2 * B) (by omega)
      (by rw [size_maj]; have := hX.1; have := hY.1; omega) hX.2 hY.2
    refine ⟨by rw [size_xor3]; have := hX.1; have := hY.1; omega, ?_⟩
    rw [show 2 * (45 * B) = 45 * (2 * B) by omega]
    exact ih

private theorem SzB.addBits (X Y : List (Formula V)) {B : ℕ} (hB : 1 ≤ B)
    (hX : SzB B X) (hY : SzB B Y) : SzB (45 * B) (addBits X Y) :=
  SzB.addAux X Y ⊥ hB (by simp only [Proposition.size]; omega) hX hY

/-! ### Decision-tree arithmetic predicates -/

private def tt : List (Formula V) → (List Bool → Bool) → Formula V
  | [], P => if P [] then Proposition.neg ⊥ else ⊥
  | x :: xs, P =>
    .or (.and x (tt xs fun bs => P (true :: bs)))
      (.and (Proposition.neg x) (tt xs fun bs => P (false :: bs)))

private theorem eval_tt (v : V → Bool) :
    ∀ (X : List (Formula V)) (P : List Bool → Bool),
      (tt X P).eval v = P (X.map (Proposition.eval v))
  | [], P => by
    simp only [tt, List.map_nil]
    cases P [] <;> simp
  | x :: xs, P => by
    simp only [tt, Proposition.eval_or_bool, Proposition.eval_and_bool, Proposition.neg,
      Proposition.eval_imp_bool, eval_tt v xs, List.map_cons]
    cases x.eval v <;> simp

private theorem subst_tt {α : Type*} (σ : α → Formula V) :
    ∀ (X : List (Formula α)) (P : List Bool → Bool),
      (tt X P).subst σ = tt (X.map (Proposition.subst σ)) P
  | [], P => by
    simp only [tt, List.map_nil]
    cases h : P [] <;> rfl
  | x :: xs, P => by
    have h1 := subst_tt σ xs (fun bs => P (true :: bs))
    have h2 := subst_tt σ xs (fun bs => P (false :: bs))
    simp only [tt, List.map_cons]
    change Proposition.or (.and (x.subst σ) ((tt xs fun bs => P (true :: bs)).subst σ))
      (.and (Proposition.neg (x.subst σ)) ((tt xs fun bs => P (false :: bs)).subst σ)) = _
    rw [h1, h2]

private theorem atoms_tt_lt {m : ℕ} :
    ∀ (X : List (Formula ℕ)) (P : List Bool → Bool),
      (∀ x ∈ X, ∀ a ∈ x.atoms, a < m) → ∀ a ∈ (tt X P).atoms, a < m
  | [], P, _, a, ha => by
    simp only [tt] at ha
    cases h : P [] <;> simp [h, Proposition.neg, Proposition.atoms] at ha
  | x :: xs, P, hX, a, ha => by
    simp only [tt, Proposition.neg, Proposition.atoms, List.mem_append, List.not_mem_nil,
      or_false] at ha
    rcases ha with (ha | ha) | (ha | ha)
    · exact hX x List.mem_cons_self a ha
    · exact atoms_tt_lt xs _ (fun y hy => hX y (List.mem_cons_of_mem _ hy)) a ha
    · exact hX x List.mem_cons_self a ha
    · exact atoms_tt_lt xs _ (fun y hy => hX y (List.mem_cons_of_mem _ hy)) a ha

private theorem size_tt_aux (s : ℕ) :
    ∀ (X : List (Formula V)) (P : List Bool → Bool), (∀ x ∈ X, x.size ≤ s) →
      (tt X P).size + (2 * s + 5) ≤ 2 ^ X.length * (2 * s + 8)
  | [], P, _ => by
    simp only [tt, List.length_nil, pow_zero, one_mul]
    cases P [] <;> simp [Proposition.size] <;> omega
  | x :: xs, P, h => by
    have h₁ := size_tt_aux s xs (fun bs => P (true :: bs))
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h₂ := size_tt_aux s xs (fun bs => P (false :: bs))
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have hE : 2 ^ (x :: xs).length * (2 * s + 8) = 2 * (2 ^ xs.length * (2 * s + 8)) := by
      rw [List.length_cons, pow_succ, Nat.mul_comm (2 ^ xs.length) 2, Nat.mul_assoc]
    rw [hE]
    simp only [tt, Proposition.size]
    generalize 2 ^ xs.length * (2 * s + 8) = Z at h₁ h₂ ⊢
    omega

private theorem size_tt_le {s K : ℕ} (X : List (Formula V)) (P : List Bool → Bool)
    (hX : ∀ x ∈ X, x.size ≤ s) (hK : X.length ≤ K) : (tt X P).size ≤ 2 ^ K * (2 * s + 8) := by
  have h₁ := size_tt_aux s X P hX
  have h₂ : 2 ^ X.length * (2 * s + 8) ≤ 2 ^ K * (2 * s + 8) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hK)
  omega

/-- Decision-tree formula asserting `bval X = u`. -/
def Formula.eqNat (X : List (Formula V)) (u : ℕ) : Formula V :=
  tt X fun bs => decide (bval bs = u)

private theorem atoms_eqNat_lt {m : ℕ} {X : List (Formula ℕ)} {u : ℕ}
    (hX : ∀ x ∈ X, ∀ a ∈ x.atoms, a < m) : ∀ a ∈ (Formula.eqNat X u).atoms, a < m :=
  atoms_tt_lt X _ hX

private theorem eval_eqNat (v : V → Bool) (X : List (Formula V)) (u : ℕ) :
    (Formula.eqNat X u).eval v = decide (bval (X.map (Proposition.eval v)) = u) :=
  eval_tt v X _

private theorem subst_eqNat {α : Type*} (σ : α → Formula V) (X : List (Formula α)) (u : ℕ) :
    (Formula.eqNat X u).subst σ = Formula.eqNat (X.map (Proposition.subst σ)) u :=
  subst_tt σ X _

/-- Symbol-size bound for `Formula.eqNat`. -/
private theorem size_eqNat_le {s K : ℕ} (X : List (Formula V)) (u : ℕ)
    (hX : ∀ x ∈ X, x.size ≤ s) (hK : X.length ≤ K) :
    (Formula.eqNat X u).size ≤ 2 ^ K * (2 * s + 8) :=
  size_tt_le X _ hX hK

private def relP (v : ℕ) : List Bool → Bool
  | b :: b' :: rest => decide (bval (rest.drop v) + b.toNat = bval (rest.take v) + b'.toNat)
  | _ => false

/-- Decision-tree formula asserting `bval X' + [y] = bval X + [y']`. -/
def Formula.relNat (y y' : Formula V) (X X' : List (Formula V)) : Formula V :=
  tt (y :: y' :: (X ++ X')) (relP X.length)

private theorem atoms_relNat_lt {m : ℕ} {y y' : Formula ℕ} {X X' : List (Formula ℕ)}
    (hy : ∀ a ∈ y.atoms, a < m) (hy' : ∀ a ∈ y'.atoms, a < m)
    (hX : ∀ x ∈ X, ∀ a ∈ x.atoms, a < m) (hX' : ∀ x ∈ X', ∀ a ∈ x.atoms, a < m) :
    ∀ a ∈ (Formula.relNat y y' X X').atoms, a < m :=
  atoms_tt_lt _ _ fun x hx => by
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hx | hx
    · exact hy
    · exact hy'
    · exact hX x hx
    · exact hX' x hx

private theorem eval_relNat (v : V → Bool) (y y' : Formula V) (X X' : List (Formula V)) :
    (Formula.relNat y y' X X').eval v =
      decide (bval (X'.map (Proposition.eval v)) + (y.eval v).toNat =
        bval (X.map (Proposition.eval v)) + (y'.eval v).toNat) := by
  rw [Formula.relNat, eval_tt]
  simp only [List.map_cons, List.map_append, relP]
  rw [List.take_left' (List.length_map _), List.drop_left' (List.length_map _)]

private theorem subst_relNat {α : Type*} (σ : α → Formula V) (y y' : Formula α)
    (X X' : List (Formula α)) :
    (Formula.relNat y y' X X').subst σ =
      Formula.relNat (y.subst σ) (y'.subst σ) (X.map (Proposition.subst σ))
        (X'.map (Proposition.subst σ)) := by
  simp only [Formula.relNat, subst_tt, List.map_cons, List.map_append, List.length_map]

/-- Symbol-size bound for `Formula.relNat`. -/
private theorem size_relNat_le {s K : ℕ} (y y' : Formula V) (X X' : List (Formula V))
    (hy : y.size ≤ s) (hy' : y'.size ≤ s) (hX : ∀ x ∈ X, x.size ≤ s) (hX' : ∀ x ∈ X', x.size ≤ s)
    (hK : X.length + X'.length + 2 ≤ K) :
    (Formula.relNat y y' X X').size ≤ 2 ^ K * (2 * s + 8) := by
  refine size_tt_le _ _ (fun x hx => ?_)
    (by simp only [List.length_cons, List.length_append]; omega)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hy'
    · rcases List.mem_append.mp hx with h | h
      · exact hX x h
      · exact hX' x h

private def leP (ℓ : ℕ) : List Bool → Bool
  | p :: rest => decide (bval rest ≤ ℓ + p.toNat)
  | [] => false

/-- Decision-tree formula asserting `bval C ≤ ℓ + [P]`. -/
def Formula.leAddNat (ℓ : ℕ) (P : Formula V) (C : List (Formula V)) : Formula V :=
  tt (P :: C) (leP ℓ)

private theorem atoms_leAddNat_lt {m ℓ : ℕ} {P : Formula ℕ} {C : List (Formula ℕ)}
    (hP : ∀ a ∈ P.atoms, a < m) (hC : ∀ x ∈ C, ∀ a ∈ x.atoms, a < m) :
    ∀ a ∈ (Formula.leAddNat ℓ P C).atoms, a < m :=
  atoms_tt_lt _ _ fun x hx => (List.mem_cons.mp hx).elim (· ▸ hP) (hC x)

private theorem eval_leAddNat (v : V → Bool) (ℓ : ℕ) (P : Formula V) (C : List (Formula V)) :
    (Formula.leAddNat ℓ P C).eval v =
      decide (bval (C.map (Proposition.eval v)) ≤ ℓ + (P.eval v).toNat) := by
  rw [Formula.leAddNat, eval_tt]
  rfl

private theorem subst_leAddNat {α : Type*} (σ : α → Formula V) (ℓ : ℕ) (P : Formula α)
    (C : List (Formula α)) :
    (Formula.leAddNat ℓ P C).subst σ =
      Formula.leAddNat ℓ (P.subst σ) (C.map (Proposition.subst σ)) := by
  simp only [Formula.leAddNat, subst_tt, List.map_cons]

/-- Symbol-size bound for `Formula.leAddNat`. -/
private theorem size_leAddNat_le {s K : ℕ} (ℓ : ℕ) (P : Formula V) (C : List (Formula V))
    (hP : P.size ≤ s) (hC : ∀ x ∈ C, x.size ≤ s) (hK : C.length + 1 ≤ K) :
    (Formula.leAddNat ℓ P C).size ≤ 2 ^ K * (2 * s + 8) := by
  refine size_tt_le _ _ (fun x hx => ?_) (by simp only [List.length_cons]; omega)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hP
  · exact hC x hx

/-! ### Balanced binary counting tree -/

/-- `countBits leaf h off`: little-endian `h + 1`-bit binary sum of
`leaf off, …, leaf (off + 2 ^ h - 1)` built as a balanced binary tree of ripple-carry adders. -/
@[expose] def countBits (leaf : ℕ → Formula V) : ℕ → ℕ → List (Formula V)
  | 0, off => [leaf off]
  | h + 1, off => addBits (countBits leaf h off) (countBits leaf h (off + 2 ^ h))

/-- The counting tree at height `h` outputs `h + 1` bits. -/
theorem countBits_length (leaf : ℕ → Formula V) :
    ∀ h off : ℕ, (countBits leaf h off).length = h + 1
  | 0, _ => rfl
  | h + 1, off => by
    rw [countBits, addBits_length _ _ (by rw [countBits_length leaf h, countBits_length leaf h]),
      countBits_length leaf h]

/-- The counting tree depends only on the leaves in `[off, off + 2 ^ h)`. -/
theorem countBits_congr (leaf leaf' : ℕ → Formula V) :
    ∀ h off : ℕ, (∀ i, off ≤ i → i < off + 2 ^ h → leaf i = leaf' i) →
      countBits leaf h off = countBits leaf' h off
  | 0, off, h => by
    simp only [countBits, h off (Nat.le_refl _) (by simp only [pow_zero]; omega)]
  | h + 1, off, hl => by
    have hp : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
    rw [countBits, countBits,
      countBits_congr leaf leaf' h off (fun i h₁ h₂ => hl i h₁ (by omega)),
      countBits_congr leaf leaf' h (off + 2 ^ h) (fun i h₁ h₂ => hl i (by omega) (by omega))]

private theorem countBits_SzB (leaf : ℕ → Formula V) {s : ℕ} (hs1 : 1 ≤ s)
    (hs : ∀ i, (leaf i).size ≤ s) : ∀ h off : ℕ, SzB (45 ^ h * s) (countBits leaf h off)
  | 0, off => ⟨by simp only [pow_zero, one_mul]; exact hs off, trivial⟩
  | h + 1, off => by
    have hB : 1 ≤ 45 ^ h * s := Nat.mul_pos (Nat.pow_pos (by decide)) hs1
    have hE : 45 ^ (h + 1) * s = 45 * (45 ^ h * s) := by
      rw [pow_succ, Nat.mul_comm (45 ^ h) 45, Nat.mul_assoc]
    rw [hE, countBits]
    exact SzB.addBits _ _ hB (countBits_SzB leaf hs1 hs h off)
      (countBits_SzB leaf hs1 hs h (off + 2 ^ h))

/-- **Polynomial size of the counting tree**: with leaves of size at most `s`, every bit of a
height-`h ≤ H` counting tree has symbol size at most `2 * 90 ^ H * s`. -/
theorem countBits_size_le (leaf : ℕ → Formula V) {s : ℕ} (hs1 : 1 ≤ s)
    (hs : ∀ i, (leaf i).size ≤ s) {h H : ℕ} (hH : h ≤ H) (off : ℕ) :
    ∀ x ∈ countBits leaf h off, x.size ≤ 2 * 90 ^ H * s := by
  intro x hx
  have h₁ := SzB.size_le _ (countBits_SzB leaf hs1 hs h off) x hx
  rw [countBits_length] at h₁
  have h₂ : 45 ^ h * s * 2 ^ (h + 1) = 2 * 90 ^ h * s := by
    have h90 : (90 : ℕ) ^ h = 45 ^ h * 2 ^ h := by rw [← Nat.mul_pow]
    rw [h90, pow_succ]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have h₃ : 2 * 90 ^ h * s ≤ 2 * 90 ^ H * s :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hH))
  omega

/-! ### Uniform budgets and template substitution helpers -/

/-- Uniform size bound for decision-tree predicates over at most `2 * H + 4` formulas of size at
most `E`. -/
@[expose] def ttSize (H E : ℕ) : ℕ := 2 ^ (2 * H + 4) * (2 * E + 8)

private def tmplSize (H : ℕ) : ℕ := ttSize H (90 * 2 ^ H)

/-- Line-count budget for one substituted template derivation at tree height at most `H`. -/
@[expose] def bacLines (H : ℕ) : ℕ :=
  2 ^ (3 * H + 5) * (2020 * (3 * H + 6) * (4 * ttSize H (90 * 2 ^ H) + 12) + 6702)

/-- Formula-width budget sufficient for all counting derivations at height `H` and bit size `E`. -/
@[expose] def countWidth (H E : ℕ) : ℕ :=
  3000 * ((3 * H + 5) * E + 3 * (3 * H + 5) + (4 * ttSize H E + 12)) + 8000

/-- Every bit of every subtree count of height at most `H` has symbol size at most `E`. -/
@[expose] def CountSizeOK (leaf : ℕ → Formula V) (H E : ℕ) : Prop :=
  ∀ h, h ≤ H → ∀ off, ∀ x ∈ countBits leaf h off, x.size ≤ E

private theorem CountSizeOK.leaf {leaf : ℕ → Formula V} {H E : ℕ}
    (hS : CountSizeOK leaf H E) (i : ℕ) : (leaf i).size ≤ E :=
  hS 0 (Nat.zero_le _) i _ (List.mem_singleton.mpr rfl)

/-- Leaves of size at most `s` satisfy `CountSizeOK` with the polynomial bound `2 * 90 ^ H * s`. -/
theorem countSizeOK_of_leaf {leaf : ℕ → Formula V} {s : ℕ} (hs1 : 1 ≤ s)
    (hs : ∀ i, (leaf i).size ≤ s) (H : ℕ) : CountSizeOK leaf H (2 * 90 ^ H * s) :=
  fun _ hH off => countBits_size_le leaf hs1 hs hH off

/-- Number of indices `i ∈ [off, off + len)` with `g i = true`. -/
@[expose] def cntRange (g : ℕ → Bool) (off : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => cntRange g off len + (g (off + len)).toNat

/-- `cntRange` is additive across adjacent intervals. -/
private theorem cntRange_add (g : ℕ → Bool) (off a : ℕ) :
    ∀ b : ℕ, cntRange g off (a + b) = cntRange g off a + cntRange g (off + a) b
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc]
    simp only [cntRange, cntRange_add g off a b, Nat.add_assoc]

/-- **Evaluation law for the counting tree**: under any valuation `v`, the little-endian bit
vector `countBits leaf h off` evaluates to the number of indices in `[off, off + 2 ^ h)` whose
leaf evaluates to `true`. -/
theorem bval_map_countBits (v : V → Bool) (leaf : ℕ → Formula V) :
    ∀ h off : ℕ,
      bval ((countBits leaf h off).map (Proposition.eval v)) =
        cntRange (fun i => (leaf i).eval v) off (2 ^ h)
  | 0, off => by
    simp only [countBits, List.map_cons, List.map_nil, bval, pow_zero, cntRange, Nat.add_zero,
      Nat.zero_add]
    omega
  | h + 1, off => by
    have hp : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
    rw [countBits, bval_map_addBits v _ _ (by rw [countBits_length, countBits_length]),
      bval_map_countBits v leaf h off, bval_map_countBits v leaf h (off + 2 ^ h), hp, cntRange_add]

/-- Line budget of bottom-up constant evaluation over a tree of height `h` with per-node cost
`c`. -/
@[expose] def cstLines (c : ℕ) : ℕ → ℕ
  | 0 => c
  | h + 1 => 2 * cstLines c h + c

/-- Closed-form exponential-in-height (hence linear-in-leaves) bound on `cstLines`. -/
theorem cstLines_le (c : ℕ) : ∀ h : ℕ, cstLines c h + c ≤ 2 ^ (h + 1) * c
  | 0 => by simp only [cstLines, zero_add, pow_one]; omega
  | h + 1 => by
    have ih := cstLines_le c h
    have hE : 2 ^ (h + 1 + 1) * c = 2 * (2 ^ (h + 1) * c) := by
      rw [pow_succ, Nat.mul_comm (2 ^ (h + 1)) 2, Nat.mul_assoc]
    rw [hE]
    simp only [cstLines]
    omega

/-- `ttSize H E` dominates `2 * E + 8`. -/
private theorem le_ttSize (H E : ℕ) : 2 * E + 8 ≤ ttSize H E := by
  have h₁ : 1 * (2 * E + 8) ≤ 2 ^ (2 * H + 4) * (2 * E + 8) :=
    Nat.mul_le_mul_right _ Nat.one_le_two_pow
  unfold ttSize
  omega

private theorem le_tmpl (H : ℕ) : 90 ≤ 90 * 2 ^ H :=
  Nat.le_mul_of_pos_right 90 Nat.one_le_two_pow

private theorem le_tmplSize (H : ℕ) : 188 ≤ tmplSize H := by
  have h₁ := le_ttSize H (90 * 2 ^ H)
  have h₂ := le_tmpl H
  unfold tmplSize
  omega

private def varsFrom : ℕ → ℕ → List (Formula ℕ)
  | _, 0 => []
  | off, v + 1 => var off :: varsFrom (off + 1) v

private theorem varsFrom_length : ∀ off v : ℕ, (varsFrom off v).length = v
  | _, 0 => rfl
  | off, v + 1 => by simp only [varsFrom, List.length_cons, varsFrom_length (off + 1) v]

private theorem varsFrom_size : ∀ (off v : ℕ), ∀ x ∈ varsFrom off v, x.size ≤ 1
  | _, 0, _, hx => nomatch hx
  | off, v + 1, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_refl 1
    · exact varsFrom_size (off + 1) v x hx'

private theorem atoms_varsFrom_lt :
    ∀ (off v : ℕ), ∀ x ∈ varsFrom off v, ∀ a ∈ x.atoms, a < off + v
  | _, 0, _, hx, _, _ => nomatch hx
  | off, v + 1, x, hx, a, ha => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp only [Proposition.atoms, List.mem_singleton] at ha; omega
    · have := atoms_varsFrom_lt (off + 1) v x hx' a ha; omega

private theorem atoms_var_lt {k m : ℕ} (h : k < m) : ∀ b ∈ (var k).atoms, b < m := fun _ hb => by
  simp only [Proposition.atoms, List.mem_singleton] at hb; omega

private theorem atoms_varsFrom_le_lt {o v m : ℕ} (h : o + v ≤ m) :
    ∀ x ∈ varsFrom o v, ∀ b ∈ x.atoms, b < m := fun x hx b hb =>
  lt_of_lt_of_le (atoms_varsFrom_lt o v x hx b hb) h

private def atomσ (atoms : List (Formula V)) (i : ℕ) : Formula V :=
  atoms.getD i ⊥

private theorem map_atomσ_range :
    ∀ atoms : List (Formula V), (List.range atoms.length).map (atomσ atoms) = atoms
  | [] => rfl
  | x :: xs => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have h0 : atomσ (x :: xs) 0 = x := rfl
    have htl : (List.range xs.length).map (atomσ (x :: xs) ∘ Nat.succ) = xs := by
      have heq : (atomσ (x :: xs) ∘ Nat.succ) = atomσ xs := by
        funext i; rfl
      rw [heq]
      exact map_atomσ_range xs
    rw [h0, htl]

private theorem getD_append_cons {α : Type*} (d x : α) (rest : List α) :
    ∀ pre : List α, (pre ++ x :: rest).getD pre.length d = x
  | [] => rfl
  | _ :: pre => by
    rw [List.cons_append, List.length_cons, List.getD_cons_succ]
    exact getD_append_cons d x rest pre

private theorem varsFrom_subst :
    ∀ (X pre post : List (Formula V)),
      (varsFrom pre.length X.length).map (Proposition.subst (atomσ (pre ++ X ++ post))) = X
  | [], _, _ => rfl
  | x :: xs, pre, post => by
    have ih := varsFrom_subst xs (pre ++ [x]) post
    have e : pre ++ [x] ++ xs ++ post = pre ++ (x :: xs) ++ post := by
      simp only [List.append_assoc, List.singleton_append]
    rw [List.length_append, List.length_singleton, e] at ih
    have h0 : atomσ (pre ++ (x :: xs) ++ post) pre.length = x := by
      rw [List.append_assoc, List.cons_append]
      exact getD_append_cons _ x (xs ++ post) pre
    simp only [List.length_cons, varsFrom, List.map_cons, var, Proposition.subst, h0, ih]

private theorem varsFrom_subst_eq {atoms pre X post : List (Formula V)} {off v : ℕ}
    (h : atoms = pre ++ X ++ post) (hoff : off = pre.length) (hv : v = X.length) :
    (varsFrom off v).map (Proposition.subst (atomσ atoms)) = X := by
  subst h hoff hv
  exact varsFrom_subst X pre post

private theorem tmpl_vars_size (H off v : ℕ) : ∀ x ∈ varsFrom off v, x.size ≤ 90 * 2 ^ H := by
  intro x hx
  have h₁ := varsFrom_size off v x hx
  have h₂ := le_tmpl H
  omega

private theorem tmpl_add_size {H v : ℕ} (hv : v ≤ H) (o o' : ℕ) :
    ∀ x ∈ addBits (varsFrom o v) (varsFrom o' v), x.size ≤ 90 * 2 ^ H := by
  intro x hx
  have hS : SzB (45 * 1) (addBits (varsFrom o v) (varsFrom o' v)) :=
    SzB.addBits _ _ (Nat.le_refl 1) (SzB.of_forall_le _ (varsFrom_size o v))
      (SzB.of_forall_le _ (varsFrom_size o' v))
  have h₁ := SzB.size_le _ hS x hx
  rw [addBits_length _ _ (by rw [varsFrom_length, varsFrom_length]), varsFrom_length] at h₁
  have h₂ : 2 ^ (v + 1) ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 45 * 1 * 2 ^ (v + 1) ≤ 45 * 1 * 2 ^ (H + 1) := Nat.mul_le_mul_left _ h₂
  have h₄ : 45 * 1 * 2 ^ (H + 1) = 90 * 2 ^ H := by rw [pow_succ]; omega
  omega

private theorem le_step_arith (P p y : Bool) (c c' ℓ : ℕ) (h₁ : (!(p && P)) = true)
    (h₂ : c' + y.toNat = c + (y || p).toNat) (h₃ : c ≤ ℓ + P.toNat) :
    c' ≤ ℓ + (P || p).toNat := by
  cases P <;> cases p <;> cases y <;> simp at h₁ h₂ h₃ ⊢ <;> omega

/-! ### Quantitative Frege counting derivations -/

section CountingProofs

variable {Γ : List (Formula V)}

/-- Packaged template-tautology instantiation at tree height `H` and bit-size budget `E`. -/
private theorem bac {H E : ℕ} (atoms : List (Formula V)) (T : Formula ℕ) {φ : Formula V}
    (hφ : T.subst (atomσ atoms) = φ)
    (hA : ∀ a ∈ T.atoms, a < atoms.length)
    (hvalid : ∀ v : ℕ → Bool, T.eval v = true)
    (hlen : atoms.length ≤ 3 * H + 5)
    (hE : ∀ x ∈ atoms, x.size ≤ E)
    (hT : T.size ≤ 4 * tmplSize H + 12)
    (hφs : φ.size ≤ 4 * ttSize H E + 12) :
    DerivableInSizeAndWidth Γ φ (bacLines H) (countWidth H E) := by
  have hd := derivableInSizeAndWidth_of_valid (Γ := Γ) (List.range atoms.length)
    List.nodup_range (atomσ atoms) T (fun a ha => List.mem_range.2 (hA a ha)) hvalid
  rw [hφ, map_atomσ_range, List.length_range] at hd
  have hps : proofSize atoms ≤ (3 * H + 5) * E :=
    (proofSize_le_mul hE).trans (Nat.mul_le_mul_right E hlen)
  refine hd.mono ?_ ?_
  · unfold bacLines
    have hpow : 2 ^ atoms.length ≤ 2 ^ (3 * H + 5) := Nat.pow_le_pow_right (by decide) hlen
    have hmul : 2020 * (atoms.length + 1) * T.size ≤
        2020 * (3 * H + 6) * (4 * ttSize H (90 * 2 ^ H) + 12) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2020 (Nat.mul_le_mul (by omega) hT)
    exact Nat.mul_le_mul hpow (by omega)
  · unfold countWidth
    omega

private theorem frege_rel_leaf {H E : ℕ} (y y' : Formula V) (hy : y.size ≤ E) (hy' : y'.size ≤ E) :
    DerivableInSizeAndWidth Γ (Formula.relNat y y' [y] [y']) (bacLines H) (countWidth H E) := by
  have h90 := le_tmpl H
  have hv0 : ∀ a ∈ (var (0 : ℕ)).atoms, a < ([y, y'] : List (Formula V)).length := fun a ha => by
    simp only [Proposition.atoms, List.mem_singleton] at ha; simp [ha]
  have hv1 : ∀ a ∈ (var (1 : ℕ)).atoms, a < ([y, y'] : List (Formula V)).length := fun a ha => by
    simp only [Proposition.atoms, List.mem_singleton] at ha; simp [ha]
  refine bac (H := H) (E := E) [y, y'] (Formula.relNat (var 0) (var 1) [var 0] [var 1])
    (by simp only [subst_relNat, List.map_cons, List.map_nil]; rfl)
    (atoms_relNat_lt hv0 hv1 (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv0)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv1))
    (fun v => by
      rw [eval_relNat, decide_eq_true_eq]
      simp only [List.map_cons, List.map_nil, bval]
      omega)
    (by simp) (by simp [hy, hy']) ?_ ?_
  · have h := size_relNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) (var 0) (var 1) [var 0] [var 1]
      (by simp only [Proposition.size]; omega) (by simp only [Proposition.size]; omega)
      (by simp [Proposition.size]; omega) (by simp [Proposition.size]; omega) (by simp)
    change _ ≤ tmplSize H at h
    omega
  · have h := size_relNat_le (s := E) (K := 2 * H + 4) y y' [y] [y'] hy hy'
      (by simp [hy]) (by simp [hy']) (by simp)
    change _ ≤ ttSize H E at h
    omega

private def addSide (right : Bool) (A B : List (Formula V)) : List (Formula V) :=
  if right then addBits A B else addBits B A

private theorem frege_rel_add {H E v : ℕ} (right : Bool) (y y' : Formula V)
    (A B B' : List (Formula V))
    (hA : A.length = v) (hB : B.length = v) (hB' : B'.length = v) (hv : v ≤ H)
    (hy : y.size ≤ E) (hy' : y'.size ≤ E) (hEA : ∀ x ∈ A, x.size ≤ E)
    (hEB : ∀ x ∈ B, x.size ≤ E) (hEB' : ∀ x ∈ B', x.size ≤ E)
    (hEP : ∀ x ∈ addSide right A B, x.size ≤ E)
    (hEP' : ∀ x ∈ addSide right A B', x.size ≤ E) :
    DerivableInSizeAndWidth Γ
      (imp (Formula.relNat y y' B B')
        (Formula.relNat y y' (addSide right A B) (addSide right A B')))
      (bacLines H) (countWidth H E) := by
  set atoms := y :: y' :: (A ++ B ++ B')
  have eA : (varsFrom 2 v).map (Proposition.subst (atomσ atoms)) = A :=
    varsFrom_subst_eq (pre := [y, y']) (post := B ++ B')
      (by simp only [atoms, List.append_assoc, List.cons_append, List.nil_append]) rfl hA.symm
  have eB : (varsFrom (2 + v) v).map (Proposition.subst (atomσ atoms)) = B :=
    varsFrom_subst_eq (pre := y :: y' :: A) (post := B')
      (by simp only [atoms, List.append_assoc, List.cons_append])
      (by simp only [List.length_cons, hA]; omega) hB.symm
  have eB' : (varsFrom (2 + 2 * v) v).map (Proposition.subst (atomσ atoms)) = B' :=
    varsFrom_subst_eq (pre := y :: y' :: (A ++ B)) (post := [])
      (by simp only [atoms, List.append_nil, List.cons_append])
      (by simp only [List.length_cons, List.length_append, hA, hB]; omega) hB'.symm
  have hvv : ∀ o o' : ℕ, (varsFrom o v).length = (varsFrom o' v).length := fun _ _ => by
    rw [varsFrom_length, varsFrom_length]
  have hlenS (X Y : List (Formula V)) (hXY : X.length = Y.length) :
      (addSide right X Y).length = X.length + 1 := by
    cases right <;> simp only [addSide, ↓reduceIte, Bool.false_eq_true]
    · rw [addBits_length _ _ hXY.symm, hXY]
    · rw [addBits_length _ _ hXY]
  have hlenSV (o o' : ℕ) : (addSide right (varsFrom o v) (varsFrom o' v)).length = v + 1 := by
    cases right <;> simp only [addSide, ↓reduceIte, Bool.false_eq_true,
      addBits_length _ _ (hvv _ _), varsFrom_length]
  have hatoms_len : atoms.length = 2 + 3 * v := by
    simp only [atoms, List.length_cons, List.length_append, hA, hB, hB']; omega
  have h90 := le_tmpl H
  refine bac (H := H) (E := E) atoms
    (imp (Formula.relNat (var 0) (var 1) (varsFrom (2 + v) v) (varsFrom (2 + 2 * v) v))
      (Formula.relNat (var 0) (var 1)
        (addSide right (varsFrom 2 v) (varsFrom (2 + v) v))
        (addSide right (varsFrom 2 v) (varsFrom (2 + 2 * v) v))))
    (by
      cases right <;>
        simp only [addSide, ↓reduceIte, Bool.false_eq_true, subst_imp, subst_relNat,
          map_subst_addBits, eA, eB, eB'] <;> rfl)
    ?_ ?_ (by omega) ?_ ?_ ?_
  · rw [hatoms_len]
    intro a ha
    have hv0 := atoms_var_lt (k := 0) (m := 2 + 3 * v) (by omega)
    have hv1 := atoms_var_lt (k := 1) (m := 2 + 3 * v) (by omega)
    have hside (o o' : ℕ) (ho : o + v ≤ 2 + 3 * v) (ho' : o' + v ≤ 2 + 3 * v) :
        ∀ x ∈ addSide right (varsFrom o v) (varsFrom o' v), ∀ b ∈ x.atoms, b < 2 + 3 * v := by
      cases right <;> simp only [addSide, ↓reduceIte, Bool.false_eq_true]
      · exact atoms_addBits_lt (atoms_varsFrom_le_lt ho') (atoms_varsFrom_le_lt ho)
      · exact atoms_addBits_lt (atoms_varsFrom_le_lt ho) (atoms_varsFrom_le_lt ho')
    simp only [Proposition.atoms, List.mem_append] at ha
    rcases ha with ha | ha
    · exact atoms_relNat_lt hv0 hv1 (atoms_varsFrom_le_lt (by omega))
        (atoms_varsFrom_le_lt (by omega)) a ha
    · exact atoms_relNat_lt hv0 hv1
        (hside 2 (2 + v) (by omega) (by omega))
        (hside 2 (2 + 2 * v) (by omega) (by omega)) a ha
  · intro val
    have hbv (o o' : ℕ) :
        bval ((addSide right (varsFrom o v) (varsFrom o' v)).map (Proposition.eval val)) =
          bval ((varsFrom o v).map (Proposition.eval val)) +
            bval ((varsFrom o' v).map (Proposition.eval val)) := by
      cases right <;> simp only [addSide, ↓reduceIte, Bool.false_eq_true,
        bval_map_addBits _ _ _ (hvv _ _)]
      omega
    simp only [Proposition.eval_imp_bool, eval_relNat, hbv]
    cases h : decide (bval ((varsFrom (2 + 2 * v) v).map (Proposition.eval val)) +
        ((var 0).eval val).toNat =
        bval ((varsFrom (2 + v) v).map (Proposition.eval val)) + ((var 1).eval val).toNat)
    · simp
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h ⊢
      omega
  · intro x hx
    simp only [atoms, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | (hx | hx) | hx
    · exact hy
    · exact hy'
    · exact hEA x hx
    · exact hEB x hx
    · exact hEB' x hx
  · have hsz (o o' : ℕ) :
        ∀ x ∈ addSide right (varsFrom o v) (varsFrom o' v), x.size ≤ 90 * 2 ^ H := by
      cases right <;> simp only [addSide, ↓reduceIte, Bool.false_eq_true] <;>
        exact tmpl_add_size hv _ _
    have h₁ := size_relNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) (var 0) (var 1)
      (varsFrom (2 + v) v) (varsFrom (2 + 2 * v) v)
      (by simp only [Proposition.size]; omega) (by simp only [Proposition.size]; omega)
      (tmpl_vars_size H _ _) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length, varsFrom_length]; omega)
    have h₂ := size_relNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) (var 0) (var 1)
      (addSide right (varsFrom 2 v) (varsFrom (2 + v) v))
      (addSide right (varsFrom 2 v) (varsFrom (2 + 2 * v) v))
      (by simp only [Proposition.size]; omega) (by simp only [Proposition.size]; omega)
      (hsz _ _) (hsz _ _) (by rw [hlenSV, hlenSV]; omega)
    change _ ≤ tmplSize H at h₁ h₂
    simp only [Proposition.size]
    omega
  · have h₁ := size_relNat_le (s := E) (K := 2 * H + 4) y y' B B' hy hy' hEB hEB' (by omega)
    have h₂ := size_relNat_le (s := E) (K := 2 * H + 4) y y'
      (addSide right A B) (addSide right A B') hy hy' hEP hEP'
      (by rw [hlenS A B (by omega), hlenS A B' (by omega)]; omega)
    change _ ≤ ttSize H E at h₁ h₂
    simp only [Proposition.size]
    omega

private theorem frege_eq_add {H E v : ℕ} (L R : List (Formula V)) (u u' : ℕ)
    (hL : L.length = v) (hR : R.length = v) (hv : v ≤ H)
    (hEL : ∀ x ∈ L, x.size ≤ E) (hER : ∀ x ∈ R, x.size ≤ E)
    (hEP : ∀ x ∈ addBits L R, x.size ≤ E) :
    DerivableInSizeAndWidth Γ
      (imp (Formula.eqNat L u) (imp (Formula.eqNat R u') (Formula.eqNat (addBits L R) (u + u'))))
      (bacLines H) (countWidth H E) := by
  have eL : (varsFrom 0 v).map (Proposition.subst (atomσ (L ++ R))) = L :=
    varsFrom_subst_eq (pre := []) (post := R) (by simp) rfl hL.symm
  have eR : (varsFrom v v).map (Proposition.subst (atomσ (L ++ R))) = R :=
    varsFrom_subst_eq (pre := L) (post := []) (by simp) hL.symm hR.symm
  have hvv : (varsFrom 0 v).length = (varsFrom v v).length := by
    rw [varsFrom_length, varsFrom_length]
  have hatoms_len : (L ++ R).length = 2 * v := by simp only [List.length_append, hL, hR]; omega
  refine bac (H := H) (E := E) (L ++ R)
    (imp (Formula.eqNat (varsFrom 0 v) u)
      (imp (Formula.eqNat (varsFrom v v) u')
        (Formula.eqNat (addBits (varsFrom 0 v) (varsFrom v v)) (u + u'))))
    (by simp only [subst_imp, subst_eqNat, map_subst_addBits, eL, eR])
    ?_ ?_ (by omega) ?_ ?_ ?_
  · rw [hatoms_len]
    intro a ha
    have hvlt (o : ℕ) (ho : o + v ≤ 2 * v) :
        ∀ x ∈ varsFrom o v, ∀ b ∈ x.atoms, b < 2 * v := fun x hx b hb =>
      lt_of_lt_of_le (atoms_varsFrom_lt o v x hx b hb) ho
    simp only [Proposition.atoms, List.mem_append] at ha
    rcases ha with ha | ha | ha
    · exact atoms_eqNat_lt (hvlt 0 (by omega)) a ha
    · exact atoms_eqNat_lt (hvlt v (by omega)) a ha
    · exact atoms_eqNat_lt (atoms_addBits_lt (hvlt 0 (by omega)) (hvlt v (by omega))) a ha
  · intro val
    simp only [Proposition.eval_imp_bool, eval_eqNat, bval_map_addBits _ _ _ hvv]
    cases h₁ : decide (bval ((varsFrom 0 v).map (Proposition.eval val)) = u)
    · simp
    · cases h₂ : decide (bval ((varsFrom v v).map (Proposition.eval val)) = u')
      · simp
      · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h₁ h₂ ⊢
        omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hEL x h
    · exact hER x h
  · have h₁ := size_eqNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) (varsFrom 0 v) u
      (tmpl_vars_size H _ _) (by rw [varsFrom_length]; omega)
    have h₂ := size_eqNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) (varsFrom v v) u'
      (tmpl_vars_size H _ _) (by rw [varsFrom_length]; omega)
    have h₃ := size_eqNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4)
      (addBits (varsFrom 0 v) (varsFrom v v)) (u + u') (tmpl_add_size hv _ _)
      (by rw [addBits_length _ _ hvv, varsFrom_length]; omega)
    change _ ≤ tmplSize H at h₁ h₂ h₃
    simp only [Proposition.size]
    omega
  · have h₁ := size_eqNat_le (s := E) (K := 2 * H + 4) L u hEL (by omega)
    have h₂ := size_eqNat_le (s := E) (K := 2 * H + 4) R u' hER (by omega)
    have h₃ := size_eqNat_le (s := E) (K := 2 * H + 4) (addBits L R) (u + u') hEP
      (by rw [addBits_length _ _ (by omega)]; omega)
    change _ ≤ ttSize H E at h₁ h₂ h₃
    simp only [Proposition.size]
    omega

private theorem frege_eq_leaf {H E : ℕ} (y : Formula V) (hy : y.size ≤ E) :
    DerivableInSizeAndWidth Γ (imp y (Formula.eqNat [y] 1)) (bacLines H) (countWidth H E) ∧
    DerivableInSizeAndWidth Γ (imp (Proposition.neg y) (Formula.eqNat [y] 0))
      (bacLines H) (countWidth H E) := by
  have h90 := le_tmpl H
  have hTT := le_ttSize H E
  have hTS := le_tmplSize H
  have hv0 : ∀ a ∈ (var (0 : ℕ)).atoms, a < ([y] : List (Formula V)).length := fun a ha => by
    simp only [Proposition.atoms, List.mem_singleton] at ha; simp [ha]
  have hsT (u : ℕ) : (Formula.eqNat [var (0 : ℕ)] u).size ≤ tmplSize H :=
    size_eqNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) [var 0] u
      (by simp [Proposition.size]; omega) (by simp)
  have hsR (u : ℕ) : (Formula.eqNat [y] u).size ≤ ttSize H E :=
    size_eqNat_le (s := E) (K := 2 * H + 4) [y] u (by simp [hy]) (by simp)
  constructor
  · refine bac (H := H) (E := E) [y] (imp (var 0) (Formula.eqNat [var 0] 1))
      (by simp only [subst_imp, subst_eqNat, List.map_cons, List.map_nil]; rfl)
      (fun a ha => by
        simp only [Proposition.atoms, List.mem_append] at ha
        rcases ha with ha | ha
        · exact hv0 a ha
        · exact atoms_eqNat_lt (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv0) a ha)
      (fun val => by
        simp only [Proposition.eval_imp_bool, eval_eqNat, List.map_cons, List.map_nil, bval]
        cases (var 0).eval val <;> rfl)
      (by simp) (by simp [hy])
      (by have := hsT 1; simp only [Proposition.size]; omega)
      (by have := hsR 1; simp only [Proposition.size]; omega)
  · refine bac (H := H) (E := E) [y] (imp (Proposition.neg (var 0)) (Formula.eqNat [var 0] 0))
      (by simp only [subst_imp, subst_eqNat, List.map_cons, List.map_nil]; rfl)
      (fun a ha => by
        simp only [Proposition.atoms, List.mem_append, List.not_mem_nil, or_false] at ha
        rcases ha with ha | ha
        · exact hv0 a ha
        · exact atoms_eqNat_lt (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv0) a ha)
      (fun val => by
        simp only [Proposition.eval_imp_bool, Proposition.neg, eval_eqNat, List.map_cons,
          List.map_nil, bval]
        cases (var 0).eval val <;> rfl)
      (by simp) (by simp [hy])
      (by have := hsT 0; simp only [Proposition.size]; omega)
      (by have := hsR 0; simp only [Proposition.size]; omega)

private theorem count_inc_step {H E : ℕ} {leaf leaf' : ℕ → Formula V} {t h off : ℕ}
    (right : Bool) (hH : h + 1 ≤ H)
    (hS : CountSizeOK leaf H E) (hS' : CountSizeOK leaf' H E)
    (hunch : countBits leaf h (if right then off else off + 2 ^ h) =
      countBits leaf' h (if right then off else off + 2 ^ h))
    (ih : DerivableInSizeAndWidth Γ
      (Formula.relNat (leaf t) (leaf' t)
        (countBits leaf h (if right then off + 2 ^ h else off))
        (countBits leaf' h (if right then off + 2 ^ h else off)))
      ((h + 1) * (bacLines H + 1)) (countWidth H E)) :
    DerivableInSizeAndWidth Γ
      (Formula.relNat (leaf t) (leaf' t)
        (countBits leaf (h + 1) off) (countBits leaf' (h + 1) off))
      ((h + 1 + 1) * (bacLines H + 1)) (countWidth H E) := by
  have hE : (h + 1 + 1) * (bacLines H + 1) = (h + 1) * (bacLines H + 1) + (bacLines H + 1) :=
    Nat.succ_mul _ _
  have hside (lf : ℕ → Formula V) :
      addSide right (countBits lf h (if right then off else off + 2 ^ h))
        (countBits lf h (if right then off + 2 ^ h else off)) = countBits lf (h + 1) off := by
    cases right <;> rfl
  have hP : ∀ x ∈ addSide right (countBits leaf h (if right then off else off + 2 ^ h))
      (countBits leaf h (if right then off + 2 ^ h else off)), x.size ≤ E := by
    rw [hside]; exact hS (h + 1) hH off
  have hP' : ∀ x ∈ addSide right (countBits leaf h (if right then off else off + 2 ^ h))
      (countBits leaf' h (if right then off + 2 ^ h else off)), x.size ≤ E := by
    rw [hunch, hside]; exact hS' (h + 1) hH off
  have hnode := frege_rel_add (Γ := Γ) (H := H) right (leaf t) (leaf' t)
    (countBits leaf h (if right then off else off + 2 ^ h))
    (countBits leaf h (if right then off + 2 ^ h else off))
    (countBits leaf' h (if right then off + 2 ^ h else off))
    (countBits_length _ _ _) (countBits_length _ _ _) (countBits_length _ _ _) (by omega)
    (hS.leaf t) (hS'.leaf t) (hS h (by omega) _) (hS h (by omega) _) (hS' h (by omega) _) hP hP'
  rw [hside leaf, hunch, hside leaf'] at hnode
  exact (hnode.mp ih).mono (by omega) (max_le le_rfl le_rfl)

/-- **Single-bit increment lemma (Buss 1987)**: if two leaf vectors agree everywhere in
`[off, off + 2 ^ h)` except at position `t`, then Frege derives
`bval (countBits leaf' h off) + [leaf t] = bval (countBits leaf h off) + [leaf' t]` in
`(h + 1) * (bacLines H + 1)` lines of width `countWidth H E`. -/
theorem derivableInSizeAndWidth_count_inc_single_bit {H E : ℕ} (leaf leaf' : ℕ → Formula V)
    (t : ℕ) (hS : CountSizeOK leaf H E) (hS' : CountSizeOK leaf' H E) :
    ∀ (h off : ℕ), h ≤ H → off ≤ t → t < off + 2 ^ h →
      (∀ i, off ≤ i → i < off + 2 ^ h → i ≠ t → leaf i = leaf' i) →
      DerivableInSizeAndWidth Γ
        (Formula.relNat (leaf t) (leaf' t) (countBits leaf h off) (countBits leaf' h off))
        ((h + 1) * (bacLines H + 1)) (countWidth H E)
  | 0, off, _, h1, h2, _ => by
    have ht : t = off := by simp only [pow_zero] at h2; omega
    subst ht
    exact (frege_rel_leaf (H := H) (leaf t) (leaf' t) (hS.leaf t) (hS'.leaf t)).mono
      (by omega) le_rfl
  | h + 1, off, hH, h1, h2, hag => by
    have hp : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
    rcases Nat.lt_or_ge t (off + 2 ^ h) with hlt | hge
    · exact count_inc_step false hH hS hS'
        (countBits_congr _ _ h (off + 2 ^ h) fun i a b => hag i (by omega) (by omega) (by omega))
        (derivableInSizeAndWidth_count_inc_single_bit leaf leaf' t hS hS' h off (by omega)
          h1 hlt fun i a b c => hag i a (by omega) c)
    · exact count_inc_step true hH hS hS'
        (countBits_congr _ _ h off fun i a b => hag i a (by omega) (by omega))
        (derivableInSizeAndWidth_count_inc_single_bit leaf leaf' t hS hS' h (off + 2 ^ h)
          (by omega) hge (by omega) fun i a b c => hag i (by omega) (by omega) c)

/-- **Exact evaluation of a counting tree on decided leaves**: if every leaf in `[off, off + 2 ^ h)`
is provable (when `g i = true`) or refutable (when `g i = false`) within `nL` lines of width
`countWidth H E`, then Frege derives `Formula.eqNat (countBits leaf h off) (cntRange g off (2 ^ h))`
in `cstLines (nL + bacLines H + 2) h` lines of width `countWidth H E`. -/
theorem derivableInSizeAndWidth_count_const {H E nL : ℕ} (leaf : ℕ → Formula V) (g : ℕ → Bool)
    (hS : CountSizeOK leaf H E) :
    ∀ (h off : ℕ), h ≤ H →
      (∀ i, off ≤ i → i < off + 2 ^ h →
        (g i = true → DerivableInSizeAndWidth Γ (leaf i) nL (countWidth H E)) ∧
        (g i = false → DerivableInSizeAndWidth Γ (Proposition.neg (leaf i)) nL (countWidth H E))) →
      DerivableInSizeAndWidth Γ (Formula.eqNat (countBits leaf h off) (cntRange g off (2 ^ h)))
        (cstLines (nL + bacLines H + 2) h) (countWidth H E)
  | 0, off, _, hleaf => by
    have hc : cntRange g off (2 ^ 0) = (g off).toNat := by
      change 0 + (g (off + 0)).toNat = _
      rw [Nat.zero_add]; rfl
    have hl := hleaf off (Nat.le_refl _) (by simp only [pow_zero]; omega)
    have hb := frege_eq_leaf (Γ := Γ) (H := H) (leaf off) (hS.leaf off)
    change DerivableInSizeAndWidth Γ (Formula.eqNat [leaf off] (cntRange g off (2 ^ 0))) _ _
    rw [hc]
    cases hg : g off with
    | true =>
      exact (hb.1.mp (hl.1 hg)).mono (by simp only [cstLines]; omega) (max_le le_rfl le_rfl)
    | false =>
      exact (hb.2.mp (hl.2 hg)).mono (by simp only [cstLines]; omega) (max_le le_rfl le_rfl)
  | h + 1, off, hH, hleaf => by
    have hp : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; omega
    have hlen (o : ℕ) : (countBits leaf h o).length = h + 1 := countBits_length leaf h o
    have ihL := derivableInSizeAndWidth_count_const leaf g hS h off (by omega)
      fun i a b => hleaf i a (by omega)
    have ihR := derivableInSizeAndWidth_count_const leaf g hS h (off + 2 ^ h) (by omega)
      fun i a b => hleaf i (by omega) (by omega)
    have hnode := frege_eq_add (Γ := Γ) (H := H)
      (countBits leaf h off) (countBits leaf h (off + 2 ^ h))
      (cntRange g off (2 ^ h)) (cntRange g (off + 2 ^ h) (2 ^ h)) (hlen _) (hlen _) (by omega)
      (hS h (by omega) off) (hS h (by omega) _) (hS (h + 1) hH off)
    rw [hp, cntRange_add]
    exact ((hnode.mp ihL).mp ihR).mono (by simp only [cstLines]; omega)
      (max_le (max_le le_rfl le_rfl) le_rfl)

/-- **Invariant step**: if `¬(p ∧ P)`, `bval C' + [y] = bval C + [y ∨ p]`, and `bval C ≤ ℓ + [P]`,
then `bval C' ≤ ℓ + [P ∨ p]`. -/
theorem derivableInSizeAndWidth_le_step {H E v ℓ : ℕ} (P p y : Formula V)
    (C C' : List (Formula V)) (hC : C.length = v) (hC' : C'.length = v) (hv : v ≤ H + 1)
    (hP : P.size ≤ E) (hy : y.size ≤ E)
    (hy' : (Proposition.or y p).size ≤ E) (hP' : (Proposition.or P p).size ≤ E)
    (hEC : ∀ x ∈ C, x.size ≤ E) (hEC' : ∀ x ∈ C', x.size ≤ E) :
    DerivableInSizeAndWidth Γ
      (imp (Proposition.neg (.and p P))
        (imp (Formula.relNat y (.or y p) C C')
          (imp (Formula.leAddNat ℓ P C) (Formula.leAddNat ℓ (.or P p) C'))))
      (bacLines H) (countWidth H E) := by
  have hp : p.size ≤ E := by simp only [Proposition.size] at hy'; omega
  set atoms := P :: p :: y :: (C ++ C')
  have eC : (varsFrom 3 v).map (Proposition.subst (atomσ atoms)) = C :=
    varsFrom_subst_eq (pre := [P, p, y]) (post := C')
      (by simp only [atoms, List.cons_append, List.nil_append]) rfl hC.symm
  have eC' : (varsFrom (3 + v) v).map (Proposition.subst (atomσ atoms)) = C' :=
    varsFrom_subst_eq (pre := P :: p :: y :: C) (post := [])
      (by simp only [atoms, List.append_nil, List.cons_append])
      (by simp only [List.length_cons, hC]; omega) hC'.symm
  have hatoms_len : atoms.length = 3 + 2 * v := by
    simp only [atoms, List.length_cons, List.length_append, hC, hC']; omega
  have h90 := le_tmpl H
  have hTS := le_tmplSize H
  have hTT := le_ttSize H E
  refine bac (H := H) (E := E) atoms
    (imp (Proposition.neg (.and (var 1) (var 0)))
      (imp (Formula.relNat (var 2) (.or (var 2) (var 1)) (varsFrom 3 v) (varsFrom (3 + v) v))
        (imp (Formula.leAddNat ℓ (var 0) (varsFrom 3 v))
          (Formula.leAddNat ℓ (.or (var 0) (var 1)) (varsFrom (3 + v) v)))))
    (by simp only [subst_imp, subst_and, subst_or, subst_relNat, subst_leAddNat,
      eC, eC']; rfl)
    ?_ ?_ (by omega) ?_ ?_ ?_
  · rw [hatoms_len]
    intro a ha
    have hv0 := atoms_var_lt (k := 0) (m := 3 + 2 * v) (by omega)
    have hv1 := atoms_var_lt (k := 1) (m := 3 + 2 * v) (by omega)
    have hv2 := atoms_var_lt (k := 2) (m := 3 + 2 * v) (by omega)
    simp only [Proposition.atoms, List.mem_append, List.not_mem_nil, or_false] at ha
    rcases ha with (ha | ha) | ha | ha | ha
    · exact hv1 a ha
    · exact hv0 a ha
    · exact atoms_relNat_lt hv2
        (fun b hb => by
          simp only [Proposition.atoms, List.mem_append] at hb; exact hb.elim (hv2 b) (hv1 b))
        (atoms_varsFrom_le_lt (by omega)) (atoms_varsFrom_le_lt (by omega)) a ha
    · exact atoms_leAddNat_lt hv0 (atoms_varsFrom_le_lt (by omega)) a ha
    · exact atoms_leAddNat_lt
        (fun b hb => by
          simp only [Proposition.atoms, List.mem_append] at hb; exact hb.elim (hv0 b) (hv1 b))
        (atoms_varsFrom_le_lt (by omega)) a ha
  · intro val
    simp only [Proposition.eval_imp_bool, Proposition.neg, Proposition.eval_and_bool,
      Proposition.eval_or_bool, Proposition.eval_bot_bool, Bool.or_false,
      eval_relNat, eval_leAddNat, var, Proposition.eval_atom_bool]
    by_cases h₁ : (!(val 1 && val 0)) = true
    · by_cases h₂ : bval ((varsFrom (3 + v) v).map (Proposition.eval val)) + (val 2).toNat =
          bval ((varsFrom 3 v).map (Proposition.eval val)) + (val 2 || val 1).toNat
      · by_cases h₃ : bval ((varsFrom 3 v).map (Proposition.eval val)) ≤ ℓ + (val 0).toNat
        · have h₄ := le_step_arith (val 0) (val 1) (val 2)
            (bval ((varsFrom 3 v).map (Proposition.eval val)))
            (bval ((varsFrom (3 + v) v).map (Proposition.eval val))) ℓ h₁ h₂ h₃
          simp [h₁, h₂, h₃, h₄]
        · simp [h₁, h₂, h₃]
      · simp [h₁, h₂]
    · simp [h₁]
  · intro x hx
    simp only [atoms, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | rfl | hx | hx
    · exact hP
    · exact hp
    · exact hy
    · exact hEC x hx
    · exact hEC' x hx
  · have h₁ := size_relNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) (var 2) (.or (var 2) (var 1))
      (varsFrom 3 v) (varsFrom (3 + v) v)
      (by simp only [Proposition.size]; omega) (by simp only [Proposition.size]; omega)
      (tmpl_vars_size H _ _) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length, varsFrom_length]; omega)
    have h₂ := size_leAddNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) ℓ (var 0) (varsFrom 3 v)
      (by simp only [Proposition.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
    have h₃ := size_leAddNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) ℓ (.or (var 0) (var 1))
      (varsFrom (3 + v) v) (by simp only [Proposition.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
    change _ ≤ tmplSize H at h₁ h₂ h₃
    simp only [Proposition.size]
    omega
  · have h₁ := size_relNat_le (s := E) (K := 2 * H + 4) y (.or y p) C C' hy hy' hEC hEC'
      (by omega)
    have h₂ := size_leAddNat_le (s := E) (K := 2 * H + 4) ℓ P C hP hEC (by omega)
    have h₃ := size_leAddNat_le (s := E) (K := 2 * H + 4) ℓ (.or P p) C' hP' hEC' (by omega)
    change _ ≤ ttSize H E at h₁ h₂ h₃
    simp only [Proposition.size]
    omega

/-- **Invariant initialization**: `bval C = 0 → bval C ≤ 0 + [⊥]`. -/
theorem derivableInSizeAndWidth_le_init {H E v : ℕ} (C : List (Formula V)) (hC : C.length = v)
    (hv : v ≤ H + 1) (hE1 : 1 ≤ E) (hEC : ∀ x ∈ C, x.size ≤ E) :
    DerivableInSizeAndWidth Γ (imp (Formula.eqNat C 0) (Formula.leAddNat 0 ⊥ C))
      (bacLines H) (countWidth H E) := by
  have eC : (varsFrom 0 v).map (Proposition.subst (atomσ C)) = C :=
    varsFrom_subst_eq (pre := []) (post := []) (by simp) rfl hC.symm
  have h90 := le_tmpl H
  refine bac (H := H) (E := E) C
    (imp (Formula.eqNat (varsFrom 0 v) 0) (Formula.leAddNat 0 ⊥ (varsFrom 0 v)))
    (by simp only [subst_imp, subst_eqNat, subst_leAddNat, eC]; rfl)
    (fun a ha => by
      rw [hC]
      simp only [Proposition.atoms, List.mem_append] at ha
      rcases ha with ha | ha
      · exact atoms_eqNat_lt (fun x hx b hb => by
          have := atoms_varsFrom_lt 0 v x hx b hb; omega) a ha
      · exact atoms_leAddNat_lt (fun _ h => by simp [Proposition.atoms] at h)
          (fun x hx b hb => by have := atoms_varsFrom_lt 0 v x hx b hb; omega) a ha)
    (fun val => by
      simp only [Proposition.eval_imp_bool, eval_eqNat, eval_leAddNat]
      cases h₁ : decide (bval ((varsFrom 0 v).map (Proposition.eval val)) = 0)
      · simp
      · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h₁ ⊢
        omega)
    (by omega) hEC ?_ ?_
  · have h₁ := size_eqNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) (varsFrom 0 v) 0
      (tmpl_vars_size H _ _) (by rw [varsFrom_length]; omega)
    have h₂ := size_leAddNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) 0 ⊥ (varsFrom 0 v)
      (by simp only [Proposition.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
    change _ ≤ tmplSize H at h₁ h₂
    simp only [Proposition.size]
    omega
  · have h₁ := size_eqNat_le (s := E) (K := 2 * H + 4) C 0 hEC (by omega)
    have h₂ := size_leAddNat_le (s := E) (K := 2 * H + 4) 0 ⊥ C
      (by simp only [Proposition.size]; omega) hEC (by omega)
    change _ ≤ ttSize H E at h₁ h₂
    simp only [Proposition.size]
    omega

/-- **Invariant weakening between phases**: `bval C ≤ ℓ + [P] → bval C ≤ (ℓ + 1) + [⊥]`. -/
theorem derivableInSizeAndWidth_le_weaken {H E v ℓ : ℕ} (P : Formula V) (C : List (Formula V))
    (hC : C.length = v) (hv : v ≤ H + 1) (hE1 : 1 ≤ E) (hP : P.size ≤ E)
    (hEC : ∀ x ∈ C, x.size ≤ E) :
    DerivableInSizeAndWidth Γ (imp (Formula.leAddNat ℓ P C) (Formula.leAddNat (ℓ + 1) ⊥ C))
      (bacLines H) (countWidth H E) := by
  have eC : (varsFrom 1 v).map (Proposition.subst (atomσ (P :: C))) = C :=
    varsFrom_subst_eq (pre := [P]) (post := []) (by simp) rfl hC.symm
  have h90 := le_tmpl H
  refine bac (H := H) (E := E) (P :: C)
    (imp (Formula.leAddNat ℓ (var 0) (varsFrom 1 v)) (Formula.leAddNat (ℓ + 1) ⊥ (varsFrom 1 v)))
    (by simp only [subst_imp, subst_leAddNat, eC]; rfl)
    (fun a ha => by
      simp only [List.length_cons, hC, Proposition.atoms, List.mem_append] at ha ⊢
      rcases ha with ha | ha
      · exact atoms_leAddNat_lt
          (fun b hb => by simp only [Proposition.atoms, List.mem_singleton] at hb; omega)
          (fun x hx b hb => by have := atoms_varsFrom_lt 1 v x hx b hb; omega) a ha
      · exact atoms_leAddNat_lt (fun _ h => by simp [Proposition.atoms] at h)
          (fun x hx b hb => by have := atoms_varsFrom_lt 1 v x hx b hb; omega) a ha)
    (fun val => by
      simp only [Proposition.eval_imp_bool, eval_leAddNat]
      cases h₁ : decide (bval ((varsFrom 1 v).map (Proposition.eval val)) ≤
          ℓ + ((var 0).eval val).toNat)
      · simp
      · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h₁ ⊢
        have := Bool.toNat_le ((var 0).eval val)
        omega)
    (by simp only [List.length_cons, hC]; omega)
    (fun x hx => (List.mem_cons.mp hx).elim (· ▸ hP) (hEC x)) ?_ ?_
  · have h₁ := size_leAddNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) ℓ (var 0) (varsFrom 1 v)
      (by simp only [Proposition.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
    have h₂ := size_leAddNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) (ℓ + 1) ⊥ (varsFrom 1 v)
      (by simp only [Proposition.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
    change _ ≤ tmplSize H at h₁ h₂
    simp only [Proposition.size]
    omega
  · have h₁ := size_leAddNat_le (s := E) (K := 2 * H + 4) ℓ P C hP hEC (by omega)
    have h₂ := size_leAddNat_le (s := E) (K := 2 * H + 4) (ℓ + 1) ⊥ C
      (by simp only [Proposition.size]; omega) hEC (by omega)
    change _ ≤ ttSize H E at h₁ h₂
    simp only [Proposition.size]
    omega

/-- **Final counting contradiction**: `bval C ≤ ℓ + [⊥]` and `bval C = ℓ + 1` imply `⊥`. -/
theorem derivableInSizeAndWidth_le_contra {H E v ℓ : ℕ} (C : List (Formula V))
    (hC : C.length = v) (hv : v ≤ H + 1) (hE1 : 1 ≤ E) (hEC : ∀ x ∈ C, x.size ≤ E) :
    DerivableInSizeAndWidth Γ (imp (Formula.leAddNat ℓ ⊥ C) (imp (Formula.eqNat C (ℓ + 1)) ⊥))
      (bacLines H) (countWidth H E) := by
  have eC : (varsFrom 0 v).map (Proposition.subst (atomσ C)) = C :=
    varsFrom_subst_eq (pre := []) (post := []) (by simp) rfl hC.symm
  have h90 := le_tmpl H
  refine bac (H := H) (E := E) C
    (imp (Formula.leAddNat ℓ ⊥ (varsFrom 0 v)) (imp (Formula.eqNat (varsFrom 0 v) (ℓ + 1)) ⊥))
    (by simp only [subst_imp, subst_leAddNat, subst_eqNat, eC]; rfl)
    (fun a ha => by
      rw [hC]
      simp only [Proposition.atoms, List.mem_append, List.not_mem_nil, or_false] at ha
      rcases ha with ha | ha
      · exact atoms_leAddNat_lt (fun _ h => by simp [Proposition.atoms] at h)
          (fun x hx b hb => by have := atoms_varsFrom_lt 0 v x hx b hb; omega) a ha
      · exact atoms_eqNat_lt (fun x hx b hb => by
          have := atoms_varsFrom_lt 0 v x hx b hb; omega) a ha)
    (fun val => by
      simp only [Proposition.eval_imp_bool, eval_leAddNat, eval_eqNat]
      by_cases h₁ : bval ((varsFrom 0 v).map (Proposition.eval val)) ≤ ℓ
      · by_cases h₂ : bval ((varsFrom 0 v).map (Proposition.eval val)) = ℓ + 1
        · omega
        · simp [h₁, h₂]
      · simp [h₁])
    (by omega) hEC ?_ ?_
  · have h₁ := size_leAddNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) ℓ ⊥ (varsFrom 0 v)
      (by simp only [Proposition.size]; omega) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length]; omega)
    have h₂ := size_eqNat_le (s := 90 * 2 ^ H) (K := 2 * H + 4) (varsFrom 0 v) (ℓ + 1)
      (tmpl_vars_size H _ _) (by rw [varsFrom_length]; omega)
    change _ ≤ tmplSize H at h₁ h₂
    simp only [Proposition.size]
    omega
  · have h₁ := size_leAddNat_le (s := E) (K := 2 * H + 4) ℓ ⊥ C
      (by simp only [Proposition.size]; omega) hEC (by omega)
    have h₂ := size_eqNat_le (s := E) (K := 2 * H + 4) C (ℓ + 1) hEC (by omega)
    change _ ≤ ttSize H E at h₁ h₂
    simp only [Proposition.size]
    omega

end CountingProofs

end Cslib.Logic.PL.Frege
