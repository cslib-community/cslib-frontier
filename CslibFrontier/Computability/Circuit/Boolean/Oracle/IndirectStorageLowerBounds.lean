/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.Circuit.Boolean.OracleFormula
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.Nechiporuk
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.NAry
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle-augmented Nečiporuk lower bounds and `NC¹` upper bound for Indirect Storage Access

Unconditional lower bounds across three oracle-augmented models together with an explicit `NC¹`
full-binary-basis (`B₂`) upper bound for Indirect Storage Access `ISA_{a,b}` (`b ≥ 3`, `T = 2 ^ b`,
`a = ⌊log₂(T / b)⌋`, `m = 2 ^ a`):

* **Explicit `B₂` upper bound (`isaCircuit`):** `ISA_{a,b}` vanishes at `0`, achieves `2 ^ T`
  subfunctions on each of its `m` disjoint `b`-bit pointer blocks (for `ISA_{a,b}` and
  `¬ISA_{a,b}`), and has size `3 * b * (m - 1) + 3 * (T - 1) < 6 * T` and depth `< 4 * b`.
* **Internal-oracle formulas (`Formula.FanInAtMost ℓ`, `OracleFormula`):** `s_i ≤ 2` if `L_i = 0`
  and `2 ^ ℓ * s_i ≤ 2 ^ ((ℓ + 2) * L_i)` if `L_i ≥ 1`, giving `m * (T + ℓ) ≤ (ℓ + 2) * F.leafSize`.
* **Adaptive oracle branching programs (`OracleBP n ℓ`):**
  `s_i ≤ 2 ^ ((ℓ - 1) * S_i) * (S_i + 2) ^ (2 * S_i + 1)`, forcing
  `m * T ≤ ℓ * (ℓ + 6 * b) * P.internalNodeCount` and `m * T / (ℓ * (ℓ + 6 * log₂ T)) ≤ S`.
* **Unbounded-weight `TC⁰₂ ∘ O_ℓ^coord` (`DepthTwoThresholdOracleCircuit n ℓ`):**
  `s_i ≤ 2 ^ ((ℓ + b) * W_i + b + 1)`, forcing `m * (T - b - 1) ≤ ℓ * (ℓ + b) * C.bottomWireCount`.

## Main definitions

* `Cslib.Circuits.Boolean.indirectStorage`, `Cslib.Circuits.Boolean.isaBlock`,
  `Cslib.Circuits.Boolean.isaCircuit`, `Cslib.Circuits.Boolean.LocalOracleQuery`,
  `Cslib.Circuits.Boolean.OracleBP`, `Cslib.Circuits.Boolean.DepthTwoThresholdOracleCircuit`

## Main results

* `Cslib.Circuits.Boolean.isaCircuit_computes`, `Cslib.Circuits.Boolean.isaCircuit_size_lt`,
  `Cslib.Circuits.Boolean.isaCircuit_depth_lt`,
  `Cslib.Circuits.Boolean.card_subfunctions_indirectStorage`,
  `Cslib.Circuits.Boolean.card_subfunctions_le_of_fanInAtMost`,
  `Cslib.Circuits.Boolean.indirectStorage_formula_leafSize_lower_bound`,
  `Cslib.Circuits.Boolean.indirectStorage_oracleFormula_leafSize_lower_bound`,
  `Cslib.Circuits.Boolean.OracleBP.card_subfunctions_le`,
  `Cslib.Circuits.Boolean.indirectStorage_oracleBP_node_lower_bound`,
  `Cslib.Circuits.Boolean.indirectStorage_oracleBP_node_lower_bound_real`,
  `Cslib.Circuits.Boolean.DepthTwoThresholdOracleCircuit.card_subfunctions_le`,
  `Cslib.Circuits.Boolean.indirectStorage_tc02Oracle_wire_lower_bound`,
  `Cslib.Circuits.Boolean.indirectStorage_tc02Oracle_wire_lower_bound_real`

## References

* [E. I. Nechiporuk, *On a Boolean function*][Nechiporuk1966]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapters 6 & 15][Jukna2012]
* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Finset Function BitString Cslib.Circuits Cslib.BranchingPrograms
open Cslib.Circuits.Boolean.WeightedThreshold
open scoped BigOperators

private theorem card_subfunctions_le_of_summary {n : ℕ} {S : Type*} [Fintype S]
    (f : BooleanFunction n) (B : Finset (Fin n)) (summary : BitString n → S)
    (hcongr : ∀ z₁ z₂ : BitString n, summary z₁ = summary z₂ →
      (fun x => f (B.piecewise x z₁)) = (fun x => f (B.piecewise x z₂))) :
    #(subfunctions f B) ≤ Fintype.card S := by
  classical
  let decode : S → BooleanFunction n := fun s =>
    if h : ∃ z, summary z = s then fun x => f (B.piecewise x h.choose) else fun _ => false
  have hsub : subfunctions f B ⊆ univ.image decode := fun g hg => by
    obtain ⟨z, rfl⟩ := mem_subfunctions.mp hg
    refine mem_image.mpr ⟨summary z, mem_univ _, ?_⟩
    have hex : ∃ z', summary z' = summary z := ⟨z, rfl⟩
    simp only [decode, hex, ↓reduceDIte]
    exact hcongr hex.choose z hex.choose_spec
  exact (card_le_card hsub).trans card_image_le

/-! ### Part 1: Indirect Storage Access `ISA_{a,b}` and explicit `B₂` circuit upper bound -/

section IndirectStorage

/-- Total input length `2 ^ b + 2 ^ a * b + a` of `ISA_{a,b}`. -/
abbrev isaInputLen (a b : ℕ) : ℕ := 2 ^ b + 2 ^ a * b + a

/-- Canonical address bit-length `a = ⌊log₂(2 ^ b / b)⌋` for `ISA_{a,b}`. -/
def isaAddrBits (b : ℕ) : ℕ := Nat.log 2 (2 ^ b / b)

/-- Coordinate index of data bit `t : Fin (2 ^ b)` in `ISA_{a,b}`. -/
def isaDataIdx (a b : ℕ) (t : Fin (2 ^ b)) : Fin (isaInputLen a b) :=
  Fin.castAdd a (Fin.castAdd (2 ^ a * b) t)
/-- Coordinate index of bit `k` of pointer block `i` in `ISA_{a,b}`. -/
def isaPtrIdx (a b : ℕ) (i : Fin (2 ^ a)) (k : Fin b) : Fin (isaInputLen a b) :=
  Fin.castAdd a (Fin.natAdd (2 ^ b) (finProdFinEquiv (i, k)))
/-- Coordinate index of selector bit `r : Fin a` in `ISA_{a,b}`. -/
def isaAddrIdx (a b : ℕ) (r : Fin a) : Fin (isaInputLen a b) :=
  Fin.natAdd (2 ^ b + 2 ^ a * b) r
/-- Indirect Storage Access `ISA_{a,b}(y, p^(0), ..., p^(2^a - 1), j) = y_{p^(j)}`. -/
def indirectStorage (a b : ℕ) (x : BitString (isaInputLen a b)) : Bool :=
  let j : Fin (2 ^ a) := BitString.equivFin a fun r => x (isaAddrIdx a b r)
  let p : Fin (2 ^ b) := BitString.equivFin b fun k => x (isaPtrIdx a b j k)
  x (isaDataIdx a b p)
/-- `ISA_{a,b}` evaluates to `false` on the all-zero bit string. -/
theorem indirectStorage_zero (a b : ℕ) : indirectStorage a b (fun _ => false) = false := rfl
/-- The `i`-th `b`-bit pointer block `B_i = {isaPtrIdx a b i k | k : Fin b}`. -/
def isaBlock (a b : ℕ) (i : Fin (2 ^ a)) : Finset (Fin (isaInputLen a b)) :=
  univ.image (isaPtrIdx a b i)

private theorem isaPtrIdx_injective (a b : ℕ) :
    Function.Injective (fun p : Fin (2 ^ a) × Fin b => isaPtrIdx a b p.1 p.2) := by
  intro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
  have hval := congrArg Fin.val h
  simp only [isaPtrIdx, Fin.val_castAdd, Fin.val_natAdd] at hval
  exact finProdFinEquiv.injective (Fin.ext (by omega))
/-- Each pointer block `isaBlock a b i` has size `b`. -/
theorem card_isaBlock (a b : ℕ) (i : Fin (2 ^ a)) : #(isaBlock a b i) = b := by
  rw [isaBlock, card_image_of_injective]
  · simp
  · exact fun k₁ k₂ h => congrArg Prod.snd
      (isaPtrIdx_injective a b (show isaPtrIdx a b (i, k₁).1 (i, k₁).2 =
        isaPtrIdx a b (i, k₂).1 (i, k₂).2 from h))
/-- The `2 ^ a` pointer blocks of `ISA_{a,b}` are pairwise disjoint. -/
theorem pairwiseDisjoint_isaBlock (a b : ℕ) :
    ((univ : Finset (Fin (2 ^ a))) : Set (Fin (2 ^ a))).PairwiseDisjoint (isaBlock a b) := by
  intro i₁ _ i₂ _ hne
  refine Finset.disjoint_left.mpr fun _ h₁ h₂ => ?_
  obtain ⟨k₁, _, rfl⟩ := mem_image.mp h₁; obtain ⟨k₂, _, hk⟩ := mem_image.mp h₂
  exact hne (congrArg Prod.fst (isaPtrIdx_injective a b
    (show isaPtrIdx a b (i₂, k₂).1 (i₂, k₂).2 = isaPtrIdx a b (i₁, k₁).1 (i₁, k₁).2 from hk))).symm
private theorem isaDataIdx_notMem_isaBlock (a b : ℕ) (i : Fin (2 ^ a)) (t : Fin (2 ^ b)) :
    isaDataIdx a b t ∉ isaBlock a b i := by
  intro h; obtain ⟨k, _, hk⟩ := mem_image.mp h
  have := congrArg Fin.val hk
  simp only [isaPtrIdx, isaDataIdx, Fin.val_castAdd, Fin.val_natAdd] at this
  omega
private theorem isaAddrIdx_notMem_isaBlock (a b : ℕ) (i : Fin (2 ^ a)) (r : Fin a) :
    isaAddrIdx a b r ∉ isaBlock a b i := by
  intro h; obtain ⟨k, _, hk⟩ := mem_image.mp h
  have := congrArg Fin.val hk
  simp only [isaPtrIdx, isaAddrIdx, Fin.val_castAdd, Fin.val_natAdd] at this
  have := (finProdFinEquiv (i, k)).isLt; omega

/-- Pack `(y, p, j)` into a single `BitString (isaInputLen a b)`. -/
def isaPack (a b : ℕ) (y : BitString (2 ^ b)) (p : Fin (2 ^ a) → BitString b)
    (j : BitString a) : BitString (isaInputLen a b) :=
  Fin.append (Fin.append y (BitString.blocksEquiv.symm p)) j

@[simp] theorem isaPack_data (a b : ℕ) (y : BitString (2 ^ b)) (p : Fin (2 ^ a) → BitString b)
    (j : BitString a) (t : Fin (2 ^ b)) : isaPack a b y p j (isaDataIdx a b t) = y t := by
  simp only [isaPack, isaDataIdx, Fin.append_left]
@[simp] theorem isaPack_ptr (a b : ℕ) (y : BitString (2 ^ b)) (p : Fin (2 ^ a) → BitString b)
    (j : BitString a) (i : Fin (2 ^ a)) (k : Fin b) :
    isaPack a b y p j (isaPtrIdx a b i k) = p i k := by
  simp only [isaPack, isaPtrIdx, Fin.append_left, Fin.append_right]
  exact congrFun (congrFun (BitString.block_blocksEquiv_symm p) i) k
@[simp] theorem isaPack_addr (a b : ℕ) (y : BitString (2 ^ b)) (p : Fin (2 ^ a) → BitString b)
    (j : BitString a) (r : Fin a) : isaPack a b y p j (isaAddrIdx a b r) = j r := by
  simp only [isaPack, isaAddrIdx, Fin.append_right]

/-- On every pointer block `isaBlock a b i`, `ISA_{a,b}` achieves all `2 ^ (2 ^ b)` subfunctions. -/
theorem card_subfunctions_indirectStorage (a b : ℕ) (i : Fin (2 ^ a)) :
    #(subfunctions (indirectStorage a b) (isaBlock a b i)) = 2 ^ (2 ^ b) := by
  classical
  refine le_antisymm ?_ ?_
  · let B := isaBlock a b i
    have hle := card_subfunctions_le_of_summary (indirectStorage a b) B
      (fun z (u : B → Bool) =>
        indirectStorage a b (B.piecewise (fun idx => if h : idx ∈ B then u ⟨idx, h⟩ else false) z))
      (fun z₁ z₂ h => funext fun x => by
        have hpt := congrFun h (fun c : B => x c.val)
        have hpw (z : BitString (isaInputLen a b)) :
            B.piecewise (fun idx => if h : idx ∈ B then x idx else false) z = B.piecewise x z :=
          funext fun idx => by by_cases hi : idx ∈ B <;> simp [hi]
        rwa [hpw z₁, hpw z₂] at hpt)
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, B, card_isaBlock] using hle
  · let mkSub : BitString (2 ^ b) → BooleanFunction (isaInputLen a b) := fun y x =>
      indirectStorage a b ((isaBlock a b i).piecewise x
        (isaPack a b y (fun _ _ => false) ((BitString.equivFin a).symm i)))
    have heval (y : BitString (2 ^ b)) (x : BitString (isaInputLen a b)) :
        mkSub y x = y (BitString.equivFin b fun k => x (isaPtrIdx a b i k)) := by
      dsimp only [mkSub, indirectStorage]
      rw [show (fun r => (isaBlock a b i).piecewise x _ (isaAddrIdx a b r)) =
            (BitString.equivFin a).symm i from funext fun r => by
          rw [Finset.piecewise_eq_of_notMem _ _ _ (isaAddrIdx_notMem_isaBlock a b i r),
            isaPack_addr],
        Equiv.apply_symm_apply,
        show (fun k => (isaBlock a b i).piecewise x _ (isaPtrIdx a b i k)) =
            fun k => x (isaPtrIdx a b i k) from funext fun k =>
          Finset.piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ (mem_univ k)),
        Finset.piecewise_eq_of_notMem _ _ _ (isaDataIdx_notMem_isaBlock a b i _), isaPack_data]
    have hinj : Function.Injective mkSub := fun y₁ y₂ h => funext fun t => by
      let x := isaPack a b (fun _ => false)
        (fun _ => (BitString.equivFin b).symm t) (fun _ => false)
      have hx := congrFun h x; rw [heval, heval] at hx
      rwa [show (fun k => x (isaPtrIdx a b i k)) = (BitString.equivFin b).symm t from
        funext fun k => isaPack_ptr a b _ _ _ i k, Equiv.apply_symm_apply] at hx
    calc 2 ^ (2 ^ b) = #(univ.image mkSub) := by
          rw [card_image_of_injective univ hinj, card_univ, BitString.card]
      _ ≤ #(subfunctions (indirectStorage a b) (isaBlock a b i)) := card_le_card fun _ hg => by
          obtain ⟨_, _, rfl⟩ := mem_image.mp hg; exact mem_subfunctions.mpr ⟨_, rfl⟩

/-- Negating a Boolean function preserves its subfunction count on every block. -/
theorem card_subfunctions_not {n : ℕ} (f : BooleanFunction n) (B : Finset (Fin n)) :
    #(subfunctions (fun x => !f x) B) = #(subfunctions f B) := by
  classical
  have himg : subfunctions (fun x => !f x) B = (subfunctions f B).image (fun g x => !g x) := by
    ext h; simp only [mem_subfunctions, mem_image]
    exact ⟨fun ⟨z, hz⟩ => ⟨_, ⟨z, rfl⟩, hz⟩, fun ⟨_, ⟨z, rfl⟩, hh⟩ => ⟨z, hh⟩⟩
  rw [himg, card_image_of_injective]
  exact fun _ _ h => funext fun x => Bool.not_inj (congrFun h x)

/-- `¬ISA_{a,b}` also achieves all `2 ^ (2 ^ b)` subfunctions on every pointer block. -/
theorem card_subfunctions_not_indirectStorage (a b : ℕ) (i : Fin (2 ^ a)) :
    #(subfunctions (fun x => !indirectStorage a b x) (isaBlock a b i)) = 2 ^ (2 ^ b) := by
  rw [card_subfunctions_not, card_subfunctions_indirectStorage]

private theorem card_subfunctions_isa_of_eq_or_not {a b : ℕ} {f : BooleanFunction (isaInputLen a b)}
    (hf : (∀ x, f x = indirectStorage a b x) ∨ (∀ x, f x = !indirectStorage a b x))
    (i : Fin (2 ^ a)) : #(subfunctions f (isaBlock a b i)) = 2 ^ (2 ^ b) := by
  rcases hf with hc | hc
  · rw [show f = indirectStorage a b from funext hc, card_subfunctions_indirectStorage]
  · rw [show f = (fun x => !indirectStorage a b x) from funext hc,
      card_subfunctions_not_indirectStorage]

/-! #### Explicit `B₂` multiplexer-tree circuit for `ISA_{a,b}` (`size < 6T`, `depth < 4b`) -/

/-- A 3-gate, depth-2 `B₂` 2-to-1 multiplexer: `(s, x₀, x₁) ↦ if s then x₁ else x₀`. -/
def b2Mux : Circuit (fullSignature 2 Bool) 3 1 :=
  let g₀ : Line (fullSignature 2 Bool) 3 0 := ⟨.fn fun v => !v 0 && v 1, ![.input 0, .input 1]⟩
  let g₁ : Line (fullSignature 2 Bool) 3 1 := ⟨.fn fun v => v 0 && v 1, ![.input 0, .input 2]⟩
  let g₂ : Line (fullSignature 2 Bool) 3 2 := ⟨.fn fun v => v 0 || v 1, ![.gate 0, .gate 1]⟩
  ⟨((Program.empty.gate g₀).gate g₁).gate g₂, fun _ => .gate 2⟩

@[simp] theorem b2Mux_size : b2Mux.size = 3 := rfl
theorem b2Mux_depth : b2Mux.depth = 2 := rfl
theorem b2Mux_eval (x : BitString 3) :
    b2Mux.eval fullInterpretation x 0 = if x 0 then x 2 else x 1 := by
  change ((!x 0 && x 1) || (x 0 && x 2)) = if x 0 then x 2 else x 1
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
/-- Left-half wiring for the recursive `2 ^ (k + 1)`-to-1 multiplexer tree. -/
def b2MuxLeftWire (k : ℕ) : Fin (2 ^ k + k) → Fin (2 ^ (k + 1) + (k + 1)) :=
  Fin.addCases (fun t => Fin.castAdd (k + 1) ⟨t.val, by have := t.isLt; rw [pow_succ]; omega⟩)
    (fun r => Fin.natAdd (2 ^ (k + 1)) r.castSucc)
/-- Right-half wiring for the recursive `2 ^ (k + 1)`-to-1 multiplexer tree. -/
def b2MuxRightWire (k : ℕ) : Fin (2 ^ k + k) → Fin (2 ^ (k + 1) + (k + 1)) :=
  Fin.addCases
    (fun t => Fin.castAdd (k + 1) ⟨t.val + 2 ^ k, by have := t.isLt; rw [pow_succ]; omega⟩)
    (fun r => Fin.natAdd (2 ^ (k + 1)) r.castSucc)
/-- Explicit `B₂` binary tree of `2 ^ k - 1` multiplexers selecting one of `2 ^ k` data bits
according to a `k`-bit selector (LSB first via `BitString.equivFin k`). -/
def b2MuxTree : (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ k + k) 1
  | 0 => Circuit.wiring (fullSignature 2 Bool) fun _ => (0 : Fin (2 ^ 0 + 0))
  | k + 1 =>
    b2Mux.comp (Circuit.pi
      ![Circuit.wiring (fullSignature 2 Bool) fun _ => Fin.natAdd (2 ^ (k + 1)) (Fin.last k),
        (b2MuxTree k).comp (Circuit.wiring (fullSignature 2 Bool) (b2MuxLeftWire k)),
        (b2MuxTree k).comp (Circuit.wiring (fullSignature 2 Bool) (b2MuxRightWire k))])
theorem b2MuxTree_size (k : ℕ) : (b2MuxTree k).size = 3 * (2 ^ k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [b2MuxTree, Circuit.size_comp, Circuit.size_pi, Circuit.size_wiring, b2Mux_size,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add, ih]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
theorem b2MuxTree_depth_le (k : ℕ) : (b2MuxTree k).depth ≤ 2 * k := by
  induction k with
  | zero => change (Circuit.wiring (fullSignature 2 Bool) _).depth ≤ 0; simp [Circuit.depth_wiring]
  | succ k ih =>
    dsimp only [b2MuxTree]; refine (Circuit.depth_comp_le _ _).trans ?_; rw [b2Mux_depth]
    have hpi : (Circuit.pi
        ![Circuit.wiring (fullSignature 2 Bool) (fun _ => Fin.natAdd (2 ^ (k + 1)) (Fin.last k)),
          (b2MuxTree k).comp (Circuit.wiring (fullSignature 2 Bool) (b2MuxLeftWire k)),
          (b2MuxTree k).comp (Circuit.wiring (fullSignature 2 Bool) (b2MuxRightWire k))]).depth ≤
        2 * k := Circuit.depth_pi_le _ fun j => by
      fin_cases j
      · simp [Circuit.depth_wiring]
      · exact (Circuit.depth_comp_le _ _).trans (by simp [Circuit.depth_wiring, ih])
      · exact (Circuit.depth_comp_le _ _).trans (by simp [Circuit.depth_wiring, ih])
    omega

theorem b2MuxTree_eval (k : ℕ) (x : BitString (2 ^ k + k)) :
    (b2MuxTree k).eval fullInterpretation x 0 =
      x (Fin.castAdd k (BitString.equivFin k (fun r => x (Fin.natAdd (2 ^ k) r)))) := by
  induction k with
  | zero => rw [Fin.eq_zero (BitString.equivFin 0 _)]; rfl
  | succ k ih =>
    dsimp only [b2MuxTree]; rw [Circuit.eval_comp, b2Mux_eval]
    simp only [Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Circuit.eval_comp, Circuit.eval_wiring]
    rw [ih (x ∘ b2MuxLeftWire k), ih (x ∘ b2MuxRightWire k)]
    simp only [Function.comp_apply, b2MuxLeftWire, b2MuxRightWire, Fin.addCases_left,
      Fin.addCases_right]
    set s : BitString (k + 1) := fun r => x (Fin.natAdd (2 ^ (k + 1)) r)
    have hval := BitString.val_equivFin_succ s
    change (if s (Fin.last k) then
        x (Fin.castAdd (k + 1) ⟨(BitString.equivFin k (Fin.init s)).val + 2 ^ k, _⟩)
      else x (Fin.castAdd (k + 1) ⟨(BitString.equivFin k (Fin.init s)).val, _⟩)) =
      x (Fin.castAdd (k + 1) (BitString.equivFin (k + 1) s))
    cases hs : s (Fin.last k)
    · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; apply Fin.ext
      simp only [Fin.val_castAdd]; rw [hval, hs]; simp only [Bool.toNat_false, zero_mul, add_zero]
    · simp only [↓reduceIte]; congr 1; apply Fin.ext
      simp only [Fin.val_castAdd]; rw [hval, hs]; simp only [Bool.toNat_true, one_mul]

/-- Pointer-selection wire map for bit `k` of all `2 ^ a` pointers plus the `a`-bit address. -/
def isaPtrWire (a b : ℕ) (k : Fin b) : Fin (2 ^ a + a) → Fin (isaInputLen a b) :=
  Fin.addCases (fun i => isaPtrIdx a b i k) (fun r => isaAddrIdx a b r)
/-- Explicit `B₂` circuit for `ISA_{a,b}` of size `3 * b * (2 ^ a - 1) + 3 * (2 ^ b - 1)` and
depth at most `2 * (a + b)`. -/
def isaCircuit (a b : ℕ) : Circuit (fullSignature 2 Bool) (isaInputLen a b) 1 :=
  (b2MuxTree b).comp
    ((Circuit.wiring (fullSignature 2 Bool) (isaDataIdx a b)).append
      (Circuit.pi fun k : Fin b =>
        (b2MuxTree a).comp (Circuit.wiring (fullSignature 2 Bool) (isaPtrWire a b k))))
/-- `isaCircuit a b` computes `indirectStorage a b` over the full binary basis `B₂`. -/
theorem isaCircuit_computes (a b : ℕ) :
    (isaCircuit a b).Computes fullInterpretation (single (indirectStorage a b)) := by
  intro x; funext o; fin_cases o
  change (isaCircuit a b).eval fullInterpretation x 0 = indirectStorage a b x
  dsimp only [isaCircuit, indirectStorage]; rw [Circuit.eval_comp, b2MuxTree_eval]
  simp only [Circuit.eval_append, Fin.append_left, Fin.append_right, Circuit.eval_wiring,
    Circuit.eval_pi, Circuit.eval_comp]
  congr 1; congr 1; funext k; rw [b2MuxTree_eval]
  simp only [Function.comp_apply, isaPtrWire, Fin.addCases_left, Fin.addCases_right]
/-- Exact gate count of `isaCircuit a b`. -/
theorem isaCircuit_size (a b : ℕ) :
    (isaCircuit a b).size = 3 * b * (2 ^ a - 1) + 3 * (2 ^ b - 1) := by
  simp only [isaCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.size_pi, b2MuxTree_size, zero_add, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]; ring
/-- Depth upper bound `2 * (a + b)` for `isaCircuit a b`. -/
theorem isaCircuit_depth_le (a b : ℕ) : (isaCircuit a b).depth ≤ 2 * (a + b) := by
  dsimp only [isaCircuit]; refine (Circuit.depth_comp_le _ _).trans ?_
  have h1 : ((Circuit.wiring (fullSignature 2 Bool) (isaDataIdx a b)).append
      (Circuit.pi fun k : Fin b =>
        (b2MuxTree a).comp (Circuit.wiring (fullSignature 2 Bool) (isaPtrWire a b k)))).depth ≤
      2 * a := (Circuit.depth_append_le _ _).trans (max_le (by simp [Circuit.depth_wiring])
    (Circuit.depth_pi_le _ fun _ =>
      (Circuit.depth_comp_le _ _).trans (by simp [Circuit.depth_wiring, b2MuxTree_depth_le a])))
  have := b2MuxTree_depth_le b; omega
/-- Parameter inequalities for `b ≥ 3`, `T = 2 ^ b`, `a = isaAddrBits b`, `m = 2 ^ a`. -/
theorem isaParams_bounds {b : ℕ} (hb : 3 ≤ b) :
    1 ≤ isaAddrBits b ∧ isaAddrBits b < b ∧
      2 ^ isaAddrBits b * b ≤ 2 ^ b ∧ 2 ^ b < 2 * (2 ^ isaAddrBits b * b) ∧ b + 1 ≤ 2 ^ b := by
  have h2b : 2 * b ≤ 2 ^ b := by
    induction b, hb using Nat.le_induction with
    | base => norm_num | succ k _ ih => rw [pow_succ]; omega
  have hdiv_ge : 2 ≤ 2 ^ b / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hdiv_lt : 2 ^ b / b < 2 ^ b := Nat.div_lt_self (Nat.two_pow_pos b) (by omega)
  have hmb : 2 ^ isaAddrBits b * b ≤ 2 ^ b :=
    (Nat.le_div_iff_mul_le (by omega)).mp (Nat.pow_log_le_self 2 (by omega))
  have hT_lt : 2 ^ b < 2 * (2 ^ isaAddrBits b * b) := by
    have hlt : 2 ^ b / b + 1 ≤ 2 ^ (isaAddrBits b + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 ^ b / b)
    have hmul : (2 ^ b / b + 1) * b ≤ 2 ^ (isaAddrBits b + 1) * b := Nat.mul_le_mul_right b hlt
    have hdm := Nat.div_add_mod (2 ^ b) b; have hml := Nat.mod_lt (2 ^ b) (by omega : 0 < b)
    have hmod : 2 ^ b < (2 ^ b / b + 1) * b := by nlinarith
    have heq : 2 ^ (isaAddrBits b + 1) * b = 2 * (2 ^ isaAddrBits b * b) := by rw [pow_succ]; ring
    omega
  exact ⟨Nat.le_log_of_pow_le (by norm_num) (by simpa only [pow_one] using hdiv_ge),
    Nat.log_lt_of_lt_pow (by omega) hdiv_lt, hmb, hT_lt, by omega⟩
/-- For `b ≥ 3`, `isaCircuit (isaAddrBits b) b` has fewer than `6 * 2 ^ b` binary `B₂` gates. -/
theorem isaCircuit_size_lt {b : ℕ} (hb : 3 ≤ b) :
    (isaCircuit (isaAddrBits b) b).size < 6 * 2 ^ b := by
  have ⟨_, _, hmb, _, _⟩ := isaParams_bounds hb
  rw [isaCircuit_size]
  have h1 : 1 ≤ 2 ^ isaAddrBits b := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hmul : 3 * b * (2 ^ isaAddrBits b - 1) + 3 * b = 3 * (2 ^ isaAddrBits b * b) := by
    zify [h1]; ring
  omega
/-- For `b ≥ 3`, `isaCircuit (isaAddrBits b) b` has depth strictly less than `4 * b`. -/
theorem isaCircuit_depth_lt {b : ℕ} (hb : 3 ≤ b) :
    (isaCircuit (isaAddrBits b) b).depth < 4 * b := by
  have ⟨_, ha_lt, _, _, _⟩ := isaParams_bounds hb
  have := isaCircuit_depth_le (isaAddrBits b) b; omega

end IndirectStorage

/-! ### Part 2: Arbitrary-depth fan-in-`ℓ` internal-oracle formulas -/

section OracleFormulaLB

private def unaryClose {n : ℕ} (S : Finset (BooleanFunction n)) : Finset (BooleanFunction n) :=
  image₂ (fun (u : Bool → Bool) g => u ∘ g) univ S
private theorem subset_unaryClose {n : ℕ} (S : Finset (BooleanFunction n)) : S ⊆ unaryClose S :=
  fun _ hg => mem_image₂_of_mem (mem_univ id) hg
private theorem unaryClose_mono_subset {n : ℕ} {S T : Finset (BooleanFunction n)}
    (h : S ⊆ unaryClose T) : unaryClose S ⊆ unaryClose T := fun _ hg => by
  obtain ⟨u, _, g', hg', rfl⟩ := mem_image₂.mp hg
  obtain ⟨v, _, g'', hg'', rfl⟩ := mem_image₂.mp (h hg')
  exact mem_image₂.mpr ⟨u ∘ v, mem_univ _, g'', hg'', rfl⟩
private theorem card_unaryClose_le_two_of_const {n : ℕ} {S : Finset (BooleanFunction n)}
    (h : ∀ g ∈ S, IsConst g) : #(unaryClose S) ≤ 2 :=
  (card_le_card (t := {fun _ => false, fun _ => true}) fun _ hg => by
    obtain ⟨u, -, g', hg', rfl⟩ := mem_image₂.mp hg
    obtain ⟨c, hc⟩ := isConst_iff_exists_forall_eq.mp (h g' hg')
    rw [show u ∘ g' = fun _ => u c from funext fun x => by simp [hc x]]; cases u c <;> simp).trans
      card_le_two

private theorem unaryClose_subfunctions_le_of_fanInAtMost {σ : Signature} {n ℓ : ℕ}
    (I : Interpretation σ Bool) (F : Formula σ n) (hF : F.FanInAtMost ℓ) (Y : Finset (Fin n)) :
    (F.leafSizeIn Y = 0 → #(unaryClose (subfunctions (F.eval I) Y)) ≤ 2) ∧
    (1 ≤ F.leafSizeIn Y →
      2 ^ ℓ * #(unaryClose (subfunctions (F.eval I) Y)) ≤ 2 ^ ((ℓ + 2) * F.leafSizeIn Y)) := by
  classical
  have h4le (S : Finset (BooleanFunction n)) : #(unaryClose S) ≤ 4 * #S :=
    (card_image₂_le _ _ _).trans_eq (by rw [card_univ]; rfl)
  induction F with
  | input i =>
    refine ⟨fun h0 => card_unaryClose_le_two_of_const fun _ hg => isConst_of_mem_subfunctions h0 hg,
      fun h1 => ?_⟩
    have hi : i ∈ Y := by by_contra hni; simp [Formula.leafSizeIn_input, hni] at h1
    have hs : subfunctions ((Formula.input i).eval I) Y = {fun x => x i} := by
      ext g; simp only [mem_subfunctions, Formula.eval_input, mem_singleton]
      exact ⟨fun ⟨_, hz⟩ => hz ▸ funext fun _ => by simp [hi],
        fun hg => ⟨fun _ => false, hg ▸ funext fun _ => by simp [hi]⟩⟩
    simp only [Formula.leafSizeIn_input, hi, ↓reduceIte, mul_one, pow_add]
    have h4 : #(unaryClose (subfunctions ((Formula.input i).eval I) Y)) ≤ 4 :=
      (h4le _).trans_eq (by rw [hs, card_singleton, mul_one])
    exact Nat.mul_le_mul_left (2 ^ ℓ) h4
  | gate op args ih =>
    obtain ⟨hop, hargs⟩ := hF
    refine ⟨fun h0 => card_unaryClose_le_two_of_const fun _ hg => isConst_of_mem_subfunctions h0 hg,
      fun h1 => ?_⟩
    let d := σ.Arity op
    let A : Finset (Fin d) := univ.filter fun j => 1 ≤ (args j).leafSizeIn Y
    let C : Finset (Fin d) := univ.filter fun j => (args j).leafSizeIn Y = 0
    have hsum_leaf : (Formula.gate op args).leafSizeIn Y = ∑ j ∈ A, (args j).leafSizeIn Y := by
      rw [Formula.leafSizeIn_gate, ← Finset.sum_filter_add_sum_filter_not univ
        (fun j : Fin d => 1 ≤ (args j).leafSizeIn Y),
        show ∑ j ∈ univ.filter (fun j : Fin d => ¬ 1 ≤ (args j).leafSizeIn Y),
          (args j).leafSizeIn Y = 0 from
          Finset.sum_eq_zero fun j hj => by have := (mem_filter.mp hj).2; omega, add_zero]
    have hA_pos : 1 ≤ #A := by
      by_contra h0; have hAe : A = ∅ := card_eq_zero.mp (by omega)
      rw [hAe, sum_empty] at hsum_leaf; rw [hsum_leaf] at h1; omega
    by_cases hA1 : #A = 1
    · obtain ⟨j₀, hj₀⟩ := card_eq_one.mp hA1
      have hj₀_pos : 1 ≤ (args j₀).leafSizeIn Y :=
        (mem_filter.mp (show j₀ ∈ A from hj₀.symm ▸ mem_singleton_self j₀)).2
      have hsub : subfunctions ((Formula.gate op args).eval I) Y ⊆
          unaryClose (subfunctions ((args j₀).eval I) Y) := fun _ hg => by
        obtain ⟨z, rfl⟩ := mem_subfunctions.mp hg
        let u : Bool → Bool := fun b => I op fun j => if j = j₀ then b else (args j).eval I z
        have heq : (fun x => (Formula.gate op args).eval I (Y.piecewise x z)) =
            u ∘ fun x => (args j₀).eval I (Y.piecewise x z) := funext fun x => by
          simp only [Formula.eval_gate, Function.comp_apply, u]; congr 1; funext j
          by_cases hj : j = j₀
          · subst hj; simp
          · simp only [hj, ↓reduceIte]
            have hj0 : (args j).leafSizeIn Y = 0 := by
              by_contra hne; have hm : j ∈ A := mem_filter.mpr ⟨mem_univ j, by omega⟩
              rw [hj₀, mem_singleton] at hm; exact hj hm
            exact (Formula.eval_piecewise_eq_of_leafSizeIn_eq_zero hj0 I x z z).trans
              (congrArg ((args j).eval I) (Finset.piecewise_same Y z))
        exact heq.symm ▸ mem_image₂_of_mem (mem_univ u) (mem_subfunctions.mpr ⟨z, rfl⟩)
      rw [hsum_leaf, hj₀, sum_singleton]
      exact (Nat.mul_le_mul_left (2 ^ ℓ) (card_le_card (unaryClose_mono_subset hsub))).trans
        ((ih j₀ (hargs j₀)).2 hj₀_pos)
    · have hA2 : 2 ≤ #A := by omega
      have hCA : #C + #A = d := by
        have hdisj : Disjoint C A := Finset.disjoint_left.mpr fun j hc ha => by
          have := (mem_filter.mp hc).2; have := (mem_filter.mp ha).2; omega
        have hunion : C ∪ A = univ := by
          ext j; simp only [C, A, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
        rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
      let Dom := (C → Bool) × ∀ j : A, {g // g ∈ subfunctions ((args j.val).eval I) Y}
      have hcard_dom_le : #(subfunctions ((Formula.gate op args).eval I) Y) ≤ Fintype.card Dom :=
        card_subfunctions_le_of_summary _ Y
          (fun z => (fun j : C => (args j.val).eval I z,
            fun j : A => ⟨fun x => (args j.val).eval I (Y.piecewise x z),
              mem_subfunctions.mpr ⟨z, rfl⟩⟩))
          fun z₁ z₂ h => funext fun x => by
            simp only [Formula.eval_gate]; congr 1; funext j
            by_cases hj : j ∈ A
            · exact congrFun (congrArg Subtype.val (congrFun (congrArg Prod.snd h) ⟨j, hj⟩)) x
            · have hj0 : (args j).leafSizeIn Y = 0 := by
                have : ¬ 1 ≤ (args j).leafSizeIn Y := fun h1 => hj (mem_filter.mpr ⟨mem_univ j, h1⟩)
                omega
              rw [(Formula.eval_piecewise_eq_of_leafSizeIn_eq_zero hj0 I x z₁ z₁).trans
                (congrArg ((args j).eval I) (Finset.piecewise_same Y z₁)),
                (Formula.eval_piecewise_eq_of_leafSizeIn_eq_zero hj0 I x z₂ z₂).trans
                (congrArg ((args j).eval I) (Finset.piecewise_same Y z₂))]
              exact congrFun (congrArg Prod.fst h) ⟨j, mem_filter.mpr ⟨mem_univ j, hj0⟩⟩
      let fSub : Fin d → ℕ := fun j => #(subfunctions ((args j).eval I) Y)
      let fUn : Fin d → ℕ := fun j => #(unaryClose (subfunctions ((args j).eval I) Y))
      have hcard_sub : #(subfunctions ((Formula.gate op args).eval I) Y) ≤
          2 ^ #C * ∏ j ∈ A, fUn j := by
        have hdom : Fintype.card Dom = 2 ^ #C * ∏ j ∈ A, fSub j := by
          simp only [Dom, fSub, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe, Fintype.card_pi]; exact congrArg _ (Finset.prod_attach A fSub)
        exact hcard_dom_le.trans (hdom.le.trans (Nat.mul_le_mul_left _
          (Finset.prod_le_prod fun _ _ => card_le_card (subset_unaryClose _))))
      have hexp : ℓ + 2 + #C ≤ ℓ * #A := by
        have := Nat.mul_le_mul_left (ℓ + 1) hA2; have : #C + #A ≤ ℓ := hCA.le.trans hop; nlinarith
      calc 2 ^ ℓ * #(unaryClose (subfunctions ((Formula.gate op args).eval I) Y))
          ≤ 2 ^ (ℓ + 2 + #C) * ∏ j ∈ A, fUn j :=
            (Nat.mul_le_mul_left _ ((h4le _).trans (Nat.mul_le_mul_left 4 hcard_sub))).trans_eq
              (by rw [pow_add, pow_add]; ring)
        _ ≤ ∏ j ∈ A, (2 ^ ℓ * fUn j) :=
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp)).trans_eq
              (by rw [prod_mul_distrib, prod_const, ← pow_mul])
        _ ≤ 2 ^ ((ℓ + 2) * (Formula.gate op args).leafSizeIn Y) :=
            (Finset.prod_le_prod fun j hj => (ih j (hargs j)).2 (mem_filter.mp hj).2).trans_eq
              (by rw [prod_pow_eq_pow_sum, ← mul_sum, hsum_leaf])

/-- **Oracle-formula Nečiporuk lemma**: for any signature `σ`, interpretation `I`, and formula `F`
of fan-in at most `ℓ`, `#(subfunctions (F.eval I) Y) ≤ 2` if `F.leafSizeIn Y = 0`, and
`2 ^ ℓ * #(subfunctions (F.eval I) Y) ≤ 2 ^ ((ℓ + 2) * F.leafSizeIn Y)` if `1 ≤ F.leafSizeIn Y`. -/
theorem card_subfunctions_le_of_fanInAtMost {σ : Signature} {n ℓ : ℕ}
    (I : Interpretation σ Bool) (F : Formula σ n) (hF : F.FanInAtMost ℓ) (Y : Finset (Fin n)) :
    (F.leafSizeIn Y = 0 → #(subfunctions (F.eval I) Y) ≤ 2) ∧
    (1 ≤ F.leafSizeIn Y →
      2 ^ ℓ * #(subfunctions (F.eval I) Y) ≤ 2 ^ ((ℓ + 2) * F.leafSizeIn Y)) := by
  have h := unaryClose_subfunctions_le_of_fanInAtMost I F hF Y
  have hle : #(subfunctions (F.eval I) Y) ≤ #(unaryClose (subfunctions (F.eval I) Y)) :=
    card_le_card (subset_unaryClose _)
  exact ⟨fun h0 => hle.trans (h.1 h0), fun h1 => (Nat.mul_le_mul_left _ hle).trans (h.2 h1)⟩

/-- **Exact `ℕ` formula leaf-size lower bound for `ISA_{a,b}`** (and `¬ISA_{a,b}`):
`m * (T + ℓ) ≤ (ℓ + 2) * F.leafSize`. -/
theorem indirectStorage_formula_leafSize_lower_bound {σ : Signature} {b ℓ : ℕ} (hb : 3 ≤ b)
    {I : Interpretation σ Bool} {F : Formula σ (isaInputLen (isaAddrBits b) b)}
    (hComp : F.Computes I (indirectStorage (isaAddrBits b) b) ∨
      F.Computes I (fun x => !indirectStorage (isaAddrBits b) b x))
    (hF : F.FanInAtMost ℓ) :
    2 ^ isaAddrBits b * (2 ^ b + ℓ) ≤ (ℓ + 2) * F.leafSize := by
  let a := isaAddrBits b; let T := 2 ^ b
  have hT2 : 2 ≤ T := (by norm_num : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hb)
  have hblk : ∀ i : Fin (2 ^ a), T + ℓ ≤ (ℓ + 2) * F.leafSizeIn (isaBlock a b i) := fun i => by
    have hbd := card_subfunctions_le_of_fanInAtMost I F hF (isaBlock a b i)
    have hcard := card_subfunctions_isa_of_eq_or_not hComp i
    have hpos : 1 ≤ F.leafSizeIn (isaBlock a b i) := by
      by_contra h0; have hle2 := hbd.1 (by omega); rw [hcard] at hle2
      have h4 : 4 ≤ 2 ^ (2 ^ b) :=
        (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hT2)
      omega
    have hpow := hbd.2 hpos; rw [hcard, ← pow_add] at hpow
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow; omega
  calc 2 ^ a * (T + ℓ) = ∑ _i : Fin (2 ^ a), (T + ℓ) := by simp
    _ ≤ (ℓ + 2) * ∑ i : Fin (2 ^ a), F.leafSizeIn (isaBlock a b i) := by
        rw [mul_sum]; exact sum_le_sum fun i _ => hblk i
    _ ≤ (ℓ + 2) * F.leafSize :=
        Nat.mul_le_mul_left _ (F.sum_leafSizeIn_le_leafSize (pairwiseDisjoint_isaBlock a b))

/-- Real-division form: `F.leafSize ≥ m * (T + ℓ) / (ℓ + 2)`. -/
theorem indirectStorage_formula_leafSize_lower_bound_real {σ : Signature} {b ℓ : ℕ} (hb : 3 ≤ b)
    {I : Interpretation σ Bool} {F : Formula σ (isaInputLen (isaAddrBits b) b)}
    (hComp : F.Computes I (indirectStorage (isaAddrBits b) b) ∨
      F.Computes I (fun x => !indirectStorage (isaAddrBits b) b x))
    (hF : F.FanInAtMost ℓ) :
    ((2 ^ isaAddrBits b : ℕ) * ((2 ^ b : ℕ) + (ℓ : ℝ))) / ((ℓ : ℝ) + 2) ≤ (F.leafSize : ℝ) := by
  have hnat : ((2 ^ isaAddrBits b * (2 ^ b + ℓ) : ℕ) : ℝ) ≤ (((ℓ + 2) * F.leafSize : ℕ) : ℝ) :=
    Nat.cast_le.mpr (indirectStorage_formula_leafSize_lower_bound hb hComp hF)
  rw [div_le_iff₀ (by positivity)]; push_cast at hnat ⊢; linarith

/-- Every `OracleFormula n` with `F.maxQueryArity ≤ ℓ` (`ℓ ≥ 2`) satisfies `F.FanInAtMost ℓ`. -/
theorem OracleFormula.fanInAtMost_of_maxQueryArity_le {n ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (F : OracleFormula n) (hArity : F.maxQueryArity ≤ ℓ) : F.FanInAtMost ℓ := by
  induction F with
  | input _ => trivial
  | gate op args ih =>
    simp only [OracleFormula.maxQueryArity_gate, max_le_iff, Finset.sup_le_iff] at hArity
    refine ⟨?_, fun j => ih j (hArity.2 j (mem_univ j))⟩
    cases op with
    | base bop => cases bop <;> simp only [OracleOp.arity] <;> omega
    | query _ => exact hArity.1

/-- Instantiation to `OracleFormula`: max query arity `≤ ℓ` (`ℓ ≥ 2`) forces
`m * (T + ℓ) ≤ (ℓ + 2) * F.leafSize` on `ISA_{a,b}`. -/
theorem indirectStorage_oracleFormula_leafSize_lower_bound {b ℓ : ℕ} (hb : 3 ≤ b) (hℓ : 2 ≤ ℓ)
    {O : Language Bool} {F : OracleFormula (isaInputLen (isaAddrBits b) b)}
    (hComp : F.Computes (oracleInterpretation O) (indirectStorage (isaAddrBits b) b) ∨
      F.Computes (oracleInterpretation O) (fun x => !indirectStorage (isaAddrBits b) b x))
    (hArity : F.maxQueryArity ≤ ℓ) :
    2 ^ isaAddrBits b * (2 ^ b + ℓ) ≤ (ℓ + 2) * F.leafSize :=
  indirectStorage_formula_leafSize_lower_bound hb hComp
    (OracleFormula.fanInAtMost_of_maxQueryArity_le hℓ F hArity)

end OracleFormulaLB

/-! ### Part 3: Local coordinate oracle gates & adaptive oracle branching programs (`ℓ ≥ 1`) -/

section OracleBPLB

/-- An arbitrary Boolean oracle gate depending on at most `ℓ` coordinates of `BitString n`. -/
structure LocalOracleQuery (n ℓ : ℕ) where
  /-- Coordinates read by the oracle gate. -/
  support : Finset (Fin n)
  /-- Fan-in bound `#support ≤ ℓ`. -/
  card_support_le : #support ≤ ℓ
  /-- Semantic Boolean function computed by the gate. -/
  eval : BitString n → Bool
  /-- Dependency restriction to `support`. -/
  dependsOn : DependsOn eval (support : Set (Fin n))

theorem LocalOracleQuery.eval_piecewise_eq_of_disjoint {n ℓ : ℕ} (q : LocalOracleQuery n ℓ)
    {B : Finset (Fin n)} (hdisj : Disjoint q.support B) (x z : BitString n) :
    q.eval (B.piecewise x z) = q.eval z :=
  q.dependsOn fun _ hi => Finset.piecewise_eq_of_notMem B x z (Finset.disjoint_left.mp hdisj hi)

theorem LocalOracleQuery.eval_piecewise_congr {n ℓ : ℕ} (q : LocalOracleQuery n ℓ)
    (B : Finset (Fin n)) {z₁ z₂ : BitString n}
    (hz : ∀ i ∈ q.support \ B, z₁ i = z₂ i) (x : BitString n) :
    q.eval (B.piecewise x z₁) = q.eval (B.piecewise x z₂) :=
  q.dependsOn fun i hi => by
    by_cases hB : i ∈ B
    · rw [Finset.piecewise_eq_of_mem _ _ _ hB, Finset.piecewise_eq_of_mem _ _ _ hB]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hB, Finset.piecewise_eq_of_notMem _ _ _ hB]
      exact hz i (mem_sdiff.mpr ⟨hi, hB⟩)

/-- An arbitrary-depth adaptive deterministic branching program whose internal nodes query arbitrary
Boolean functions of at most `ℓ` coordinates. -/
abbrev OracleBP (n ℓ : ℕ) : Type := BranchingProgram (LocalOracleQuery n ℓ) Bool

namespace OracleBP

/-- Evaluate an oracle branching program on `x : BitString n`. -/
def eval {n ℓ : ℕ} (P : OracleBP n ℓ) (x : BitString n) : Bool :=
  BranchingProgram.eval P (fun q => q.eval x)
/-- Step action at node `v` inside a topological node sequence `N`. -/
def stepAt {n ℓ : ℕ} :
    {k : ℕ} → BranchingProgram.Nodes (LocalOracleQuery n ℓ) Bool k → Fin k →
      BranchingProgram.Step (LocalOracleQuery n ℓ) Bool (Fin k)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink b => .sink b | .branch q next => .branch q fun a => (next a).castSucc)
      (fun u => match stepAt P u with
        | .sink b => .sink b | .branch q next => .branch q fun a => (next a).castSucc) v
private theorem stepAt_lt {n ℓ : ℕ} :
    ∀ {k : ℕ} (P : BranchingProgram.Nodes (LocalOracleQuery n ℓ) Bool k) (v : Fin k)
      {q : LocalOracleQuery n ℓ} {next : Bool → Fin k},
      stepAt P v = .branch q next → ∀ a, (next a).val < v.val
  | _, .empty, v, _, _, _, _ => v.elim0
  | _, .node P step, v, _, _, hv, a => by
    induction v using Fin.lastCases with
    | last =>
      simp only [stepAt, Fin.lastCases_last] at hv
      cases step with | sink _ => cases hv | branch _ nxt => cases hv; exact (nxt a).isLt
    | cast u =>
      simp only [stepAt, Fin.lastCases_castSucc] at hv
      cases hpu : stepAt P u with
      | sink _ => rw [hpu] at hv; cases hv
      | branch _ _ => rw [hpu] at hv; cases hv; exact stepAt_lt P u hpu a
private theorem eval_eq_of_stepAt {n ℓ : ℕ} (x : BitString n) :
    ∀ {k : ℕ} (P : BranchingProgram.Nodes (LocalOracleQuery n ℓ) Bool k) (v : Fin k),
      P.eval (fun q => q.eval x) v = match stepAt P v with
        | .sink b => b
        | .branch q next => P.eval (fun q => q.eval x) (next (q.eval x))
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step <;> simp [stepAt, BranchingProgram.Nodes.eval_node_last_sink,
        BranchingProgram.Nodes.eval_node_last_branch, BranchingProgram.Nodes.eval_node_castSucc]
    | cast u =>
      simp only [stepAt, Fin.lastCases_castSucc, BranchingProgram.Nodes.eval_node_castSucc]
      have ih := eval_eq_of_stepAt x P u
      cases hpu : stepAt P u <;> simp [hpu, ih, BranchingProgram.Nodes.eval_node_castSucc]

/-- Internal (non-sink query) nodes of an oracle branching program. -/
def internalNodes {n ℓ : ℕ} (P : OracleBP n ℓ) : Finset (Fin P.size) :=
  univ.filter fun v =>
    (match stepAt P.nodes v with | .sink _ => false | .branch _ _ => true) = true
/-- Number of internal query nodes of `P`. -/
def internalNodeCount {n ℓ : ℕ} (P : OracleBP n ℓ) : ℕ := #(P.internalNodes)
/-- `P.internalNodeCount ≤ P.size`. -/
theorem internalNodeCount_le_size {n ℓ : ℕ} (P : OracleBP n ℓ) : P.internalNodeCount ≤ P.size :=
  (card_le_univ _).trans_eq (Fintype.card_fin P.size)
/-- The internal nodes of `P` whose oracle query intersects variable block `B`. -/
def activeNodesIn {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n)) : Finset (Fin P.size) :=
  univ.filter fun v =>
    (match stepAt P.nodes v with
      | .sink _ => false | .branch q _ => decide (q.support ∩ B).Nonempty) = true

private theorem double_count_disjoint_inter {n ℓ : ℕ} {α ι : Type*}
    (s : Finset ι) {B : ι → Finset (Fin n)} (hB : (s : Set ι).PairwiseDisjoint B)
    (q : α → LocalOracleQuery n ℓ) (w : α → ℕ) (S : Finset α) :
    ∑ i ∈ s, ∑ a ∈ S.filter (fun a => ((q a).support ∩ B i).Nonempty), w a ≤
      ℓ * ∑ a ∈ S, w a := by
  classical
  have hswap :
      ∑ i ∈ s, ∑ a ∈ S.filter (fun a => ((q a).support ∩ B i).Nonempty), w a =
        ∑ a ∈ S, #(s.filter fun i => ((q a).support ∩ B i).Nonempty) * w a := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [Finset.card_filter, Finset.sum_mul]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hswap, mul_sum]
  refine sum_le_sum fun a _ => Nat.mul_le_mul_right (w a) ?_
  let pick : {i // i ∈ s.filter fun i => ((q a).support ∩ B i).Nonempty} → Fin n :=
    fun i => ((mem_filter.mp i.property).2).choose
  have hinj : Function.Injective pick := fun i₁ i₂ heq => Subtype.ext <| by
    by_contra hne
    have hdisj := hB (mem_filter.mp i₁.property).1 (mem_filter.mp i₂.property).1 hne
    have h1 : pick i₁ ∈ B i₁.val := (mem_inter.mp ((mem_filter.mp i₁.property).2).choose_spec).2
    have h2 : pick i₂ ∈ B i₂.val := (mem_inter.mp ((mem_filter.mp i₂.property).2).choose_spec).2
    rw [← heq] at h2; exact Finset.disjoint_left.mp hdisj h1 h2
  have hcard : #(s.filter fun i => ((q a).support ∩ B i).Nonempty) ≤ #((q a).support) := by
    rw [← Fintype.card_coe, ← card_univ, ← card_image_of_injective univ hinj]
    exact card_le_card fun _ hc => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      exact (mem_inter.mp ((mem_filter.mp i.property).2).choose_spec).1
  exact hcard.trans (q a).card_support_le

/-- Double-counting active oracle nodes across pairwise disjoint variable blocks. -/
theorem sum_card_activeNodesIn_le {n ℓ : ℕ} {ι : Type*} {s : Finset ι}
    {B : ι → Finset (Fin n)} (hB : (s : Set ι).PairwiseDisjoint B) (P : OracleBP n ℓ) :
    ∑ i ∈ s, #(P.activeNodesIn (B i)) ≤ ℓ * P.internalNodeCount := by
  classical
  let dummy : LocalOracleQuery n ℓ := ⟨∅, by simp, fun _ => false, fun _ _ _ => rfl⟩
  let nodeQ : Fin P.size → LocalOracleQuery n ℓ := fun v =>
    match stepAt P.nodes v with | .sink _ => dummy | .branch q _ => q
  have hEq : ∀ i, #(P.activeNodesIn (B i)) =
      ∑ v ∈ P.internalNodes.filter (fun v => ((nodeQ v).support ∩ B i).Nonempty), 1 := fun i => by
    rw [sum_const, smul_eq_mul, mul_one]; congr 1; ext v
    simp only [activeNodesIn, internalNodes, nodeQ, mem_filter, mem_univ, true_and]
    cases stepAt P.nodes v <;> simp
  simp_rw [hEq]
  simpa only [internalNodeCount, sum_const, smul_eq_mul, mul_one] using
    double_count_disjoint_inter s hB nodeQ (fun _ => 1) P.internalNodes

private def followOutside {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n)) (z : BitString n)
    (v : Fin P.size) : Bool ⊕ {u : Fin P.size // u ∈ P.activeNodesIn B} :=
  match h : stepAt P.nodes v with
  | .sink b => .inl b
  | .branch q next =>
    if hq : (q.support ∩ B).Nonempty then
      .inr ⟨v, mem_filter.mpr ⟨mem_univ v, by rw [h]; exact decide_eq_true hq⟩⟩
    else
      have _ : (next (q.eval z)).val < v.val := stepAt_lt P.nodes v h (q.eval z)
      followOutside P B z (next (q.eval z))
termination_by v.val
private theorem eval_eq_of_followOutside {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n))
    (x z : BitString n) (v : Fin P.size) :
    match followOutside P B z v with
    | .inl b => P.nodes.eval (fun q => q.eval (B.piecewise x z)) v = b
    | .inr u => u.val.val ≤ v.val ∧
        P.nodes.eval (fun q => q.eval (B.piecewise x z)) v =
          P.nodes.eval (fun q => q.eval (B.piecewise x z)) u.val := by
  induction hn : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    cases hb : stepAt P.nodes v with
    | sink b =>
      rw [show followOutside P B z v = .inl b by rw [followOutside]; split <;> simp_all]
      simpa only [hb] using eval_eq_of_stepAt (B.piecewise x z) P.nodes v
    | branch q next =>
      by_cases hq : (q.support ∩ B).Nonempty
      · have hv : v ∈ P.activeNodesIn B := by
          unfold activeNodesIn
          exact mem_filter.mpr ⟨mem_univ v, by rw [hb]; exact decide_eq_true hq⟩
        rw [show followOutside P B z v = .inr ⟨v, hv⟩ by rw [followOutside]; split <;> simp_all]
        exact ⟨hn.le, rfl⟩
      · rw [show followOutside P B z v = followOutside P B z (next (q.eval z)) by
          rw [followOutside]; split <;> simp_all]
        have hdisj : Disjoint q.support B :=
          Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hq)
        have hlt : (next (q.eval z)).val < v.val := stepAt_lt P.nodes v hb (q.eval z)
        have hstep : P.nodes.eval (fun q => q.eval (B.piecewise x z)) v =
            P.nodes.eval (fun q => q.eval (B.piecewise x z)) (next (q.eval z)) := by
          have he := eval_eq_of_stepAt (B.piecewise x z) P.nodes v
          simp only [hb, q.eval_piecewise_eq_of_disjoint hdisj x z] at he; exact he
        have hrec := ih (next (q.eval z)).val (hn ▸ hlt) (next (q.eval z)) rfl
        rw [hstep]
        cases hfo2 : followOutside P B z (next (q.eval z)) with
        | inl b => simpa only [hfo2] using hrec
        | inr u => simp only [hfo2] at hrec; exact ⟨hrec.1.trans (hlt.le.trans hn.le), hrec.2⟩
private def outsideSupport {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n)) (v : Fin P.size) :
    Finset (Fin n) :=
  match stepAt P.nodes v with | .sink _ => ∅ | .branch q _ => q.support \ B
private theorem card_outsideSupport_le {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n))
    {v : Fin P.size} (hv : v ∈ P.activeNodesIn B) : #(outsideSupport P B v) ≤ ℓ - 1 := by
  have hv' := (mem_filter.mp hv).2
  cases hs : stepAt P.nodes v with
  | sink _ => rw [hs] at hv'; cases hv'
  | branch q _ =>
    rw [hs] at hv'
    have h1 : 1 ≤ #(q.support ∩ B) := card_pos.mpr (of_decide_eq_true hv')
    have hadd := card_sdiff_add_card_inter q.support B; have hle := q.card_support_le
    simp only [outsideSupport, hs]; omega

/-- **Oracle branching-program Nečiporuk lemma**: on any block `B` intersected by
`S_B = #(P.activeNodesIn B)` nodes of `P : OracleBP n ℓ`,
`#(subfunctions P.eval B) ≤ 2 ^ ((ℓ - 1) * S_B) * (S_B + 2) ^ (2 * S_B + 1)`. -/
theorem card_subfunctions_le {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n)) :
    #(subfunctions P.eval B) ≤
      2 ^ ((ℓ - 1) * #(P.activeNodesIn B)) *
        (#(P.activeNodesIn B) + 2) ^ (2 * #(P.activeNodesIn B) + 1) := by
  classical
  let V := {u : Fin P.size // u ∈ P.activeNodesIn B}
  let Summary := (Bool ⊕ V) × (V → Bool → Bool ⊕ V) × (∀ v : V, outsideSupport P B v.val → Bool)
  let summary : BitString n → Summary := fun z =>
    (followOutside P B z P.start,
     fun v b => match stepAt P.nodes v.val with
       | .sink c => .inl c | .branch _ next => followOutside P B z (next b),
     fun v i => z i.val)
  have hle := card_subfunctions_le_of_summary P.eval B summary fun z₁ z₂ hsum => by
    have hstart := congrArg Prod.fst hsum
    have htrans := congrArg (fun p => p.2.1) hsum
    have hbits := congrArg (fun p => p.2.2) hsum
    dsimp only [summary] at hstart htrans hbits
    funext x
    have hnodes : ∀ v : Fin P.size, v ∈ P.activeNodesIn B →
        P.nodes.eval (fun q => q.eval (B.piecewise x z₁)) v =
          P.nodes.eval (fun q => q.eval (B.piecewise x z₂)) v := fun v hv => by
      induction hn : v.val using Nat.strong_induction_on generalizing v with
      | ind k ih =>
        have hv' := (mem_filter.mp hv).2
        cases hstep : stepAt P.nodes v with
        | sink _ => rw [hstep] at hv'; cases hv'
        | branch q next =>
          have hqeq : q.eval (B.piecewise x z₁) = q.eval (B.piecewise x z₂) :=
            q.eval_piecewise_congr B (fun i hi =>
              congrFun (congrFun hbits ⟨v, hv⟩)
                ⟨i, by simp only [outsideSupport, hstep]; exact hi⟩) x
          rw [eval_eq_of_stepAt (B.piecewise x z₁) P.nodes v,
            eval_eq_of_stepAt (B.piecewise x z₂) P.nodes v]
          simp only [hstep, hqeq]
          set b := q.eval (B.piecewise x z₂)
          have htr : followOutside P B z₁ (next b) = followOutside P B z₂ (next b) := by
            simpa only [hstep] using congrFun (congrFun htrans ⟨v, hv⟩) b
          have hlt := stepAt_lt P.nodes v hstep b
          have hfo1 := eval_eq_of_followOutside P B x z₁ (next b)
          have hfo2 := eval_eq_of_followOutside P B x z₂ (next b)
          cases hres : followOutside P B z₁ (next b) with
          | inl c => rw [hres] at hfo1 htr; rw [← htr] at hfo2; exact hfo1.trans hfo2.symm
          | inr u =>
            rw [hres] at hfo1 htr; rw [← htr] at hfo2; rw [hfo1.2, hfo2.2]
            exact ih u.val.val (hn ▸ lt_of_le_of_lt hfo1.1 hlt) u.val u.property rfl
    have hfo1 := eval_eq_of_followOutside P B x z₁ P.start
    have hfo2 := eval_eq_of_followOutside P B x z₂ P.start
    dsimp only [OracleBP.eval, BranchingProgram.eval]
    cases hres : followOutside P B z₁ P.start with
    | inl c => rw [hres] at hfo1 hstart; rw [← hstart] at hfo2; exact hfo1.trans hfo2.symm
    | inr u =>
      rw [hres] at hfo1 hstart; rw [← hstart] at hfo2
      rw [hfo1.2, hfo2.2]; exact hnodes u.val u.property
  have hcard_bits : Fintype.card (∀ v : V, outsideSupport P B v.val → Bool) ≤
      2 ^ ((ℓ - 1) * #(P.activeNodesIn B)) := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact (Finset.prod_le_prod fun v _ => Nat.pow_le_pow_right (by decide)
      (card_outsideSupport_le P B v.property)).trans_eq
      (by rw [prod_const, card_univ, Fintype.card_coe, ← pow_mul])
  set S := #(P.activeNodesIn B)
  have hcard_sum : Fintype.card Summary =
      Fintype.card (∀ v : V, outsideSupport P B v.val → Bool) * (S + 2) ^ (2 * S + 1) := by
    simp only [Summary, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_coe, V]
    change (2 + S) * (((2 + S) ^ 2) ^ S * _) = _
    rw [Nat.add_comm 2 S, ← pow_mul, pow_succ']; ring
  exact hle.trans (hcard_sum.le.trans (Nat.mul_le_mul_right _ hcard_bits))

/-- General numeric oracle-BP node lower bound: if `1 ≤ ℓ`, `2 ≤ T`, and
`2 ^ T ≤ #(subfunctions P.eval (B i))` on pairwise disjoint blocks `B i`, then
`#s * T / (ℓ * (ℓ + 6 * Real.logb 2 T)) ≤ P.internalNodeCount`. -/
theorem internalNodeCount_lower_bound_of_pow_le {n ℓ T : ℕ} (hℓ : 1 ≤ ℓ) (hT : 2 ≤ T)
    (P : OracleBP n ℓ) {ι : Type*} {s : Finset ι} {B : ι → Finset (Fin n)}
    (hB : (s : Set ι).PairwiseDisjoint B)
    (hsub : ∀ i ∈ s, 2 ^ T ≤ #(subfunctions P.eval (B i))) :
    ((#s : ℝ) * (T : ℝ)) / ((ℓ : ℝ) * ((ℓ : ℝ) + 6 * Real.logb 2 (T : ℝ))) ≤
      (P.internalNodeCount : ℝ) := by
  have hlogT : (1 : ℝ) ≤ Real.logb 2 (T : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]; exact_mod_cast hT
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hblk : ∀ i ∈ s, (T : ℝ) ≤ ((ℓ : ℝ) + 6 * Real.logb 2 (T : ℝ)) * #(P.activeNodesIn (B i)) :=
    fun i hi => by
      set S := #(P.activeNodesIn (B i))
      have hbd := (hsub i hi).trans (P.card_subfunctions_le (B i))
      have hS_pos : 1 ≤ S := by
        by_contra h0; rw [show #(P.activeNodesIn (B i)) = 0 from by omega] at hbd
        simp only [mul_zero, pow_zero, zero_add, pow_one, one_mul] at hbd
        have : 4 ≤ 2 ^ T := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hT)
        omega
      by_cases hST : T ≤ S
      · have : (T : ℝ) ≤ (S : ℝ) := by exact_mod_cast hST
        nlinarith
      · have hS2 : S + 2 ≤ T ^ 2 := by nlinarith
        have h1 : (2 : ℝ) ^ T ≤ (2 : ℝ) ^ ((ℓ - 1) * S) * ((S : ℝ) + 2) ^ (2 * S + 1) := by
          exact_mod_cast hbd
        have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
          nlinarith
        have hpow_le : (2 : ℝ) ^ T ≤ (2 : ℝ) ^ ((ℓ - 1) * S) * ((T : ℝ) ^ 2) ^ (3 * S) :=
          h1.trans (mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast hS2) _).trans
              (pow_le_pow_right₀ hT1 (by omega))) (by positivity))
        have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_le
        rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
          mul_one] at hlog
        have hsubℓ : ((ℓ - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.sub_le ℓ 1
        push_cast at hlog; nlinarith
  have hsum : (#s : ℝ) * (T : ℝ) ≤
      ((ℓ : ℝ) + 6 * Real.logb 2 (T : ℝ)) * ((ℓ : ℝ) * (P.internalNodeCount : ℝ)) := by
    calc (#s : ℝ) * (T : ℝ)
        ≤ ((ℓ : ℝ) + 6 * Real.logb 2 (T : ℝ)) * ((∑ i ∈ s, #(P.activeNodesIn (B i)) : ℕ) : ℝ) := by
          rw [Nat.cast_sum, mul_sum]; simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hblk
      _ ≤ ((ℓ : ℝ) + 6 * Real.logb 2 (T : ℝ)) * ((ℓ * P.internalNodeCount : ℕ) : ℝ) := by
          gcongr; exact P.sum_card_activeNodesIn_le hB
      _ = _ := by push_cast; rfl
  rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]; linarith

end OracleBP

/-- **Adaptive oracle-BP node lower bound for `ISA_{a,b}`** (and `¬ISA_{a,b}`), real form:
`m * T / (ℓ * (ℓ + 6 * log₂ T)) ≤ P.internalNodeCount`. -/
theorem indirectStorage_oracleBP_node_lower_bound_real {b ℓ : ℕ} (hb : 3 ≤ b) (hℓ : 1 ≤ ℓ)
    (P : OracleBP (isaInputLen (isaAddrBits b) b) ℓ)
    (hComp : (∀ x, P.eval x = indirectStorage (isaAddrBits b) b x) ∨
      (∀ x, P.eval x = !indirectStorage (isaAddrBits b) b x)) :
    ((2 ^ isaAddrBits b : ℕ) * (2 ^ b : ℕ) : ℝ) /
        ((ℓ : ℝ) * ((ℓ : ℝ) + 6 * Real.logb 2 ((2 ^ b : ℕ) : ℝ))) ≤
      (P.internalNodeCount : ℝ) := by
  let a := isaAddrBits b
  have hT2 : 2 ≤ 2 ^ b := (by norm_num : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hb)
  have hsub : ∀ i ∈ (univ : Finset (Fin (2 ^ a))),
      2 ^ (2 ^ b) ≤ #(subfunctions P.eval (isaBlock a b i)) :=
    fun i _ => (card_subfunctions_isa_of_eq_or_not hComp i).symm.le
  simpa only [card_univ, Fintype.card_fin] using
    P.internalNodeCount_lower_bound_of_pow_le hℓ hT2 (pairwiseDisjoint_isaBlock a b) hsub

/-- **Exact `ℕ` adaptive oracle-BP node lower bound for `ISA_{a,b}`**:
`m * T ≤ ℓ * (ℓ + 6 * b) * P.internalNodeCount`. -/
theorem indirectStorage_oracleBP_node_lower_bound {b ℓ : ℕ} (hb : 3 ≤ b) (hℓ : 1 ≤ ℓ)
    (P : OracleBP (isaInputLen (isaAddrBits b) b) ℓ)
    (hComp : (∀ x, P.eval x = indirectStorage (isaAddrBits b) b x) ∨
      (∀ x, P.eval x = !indirectStorage (isaAddrBits b) b x)) :
    2 ^ isaAddrBits b * 2 ^ b ≤ ℓ * (ℓ + 6 * b) * P.internalNodeCount := by
  have hr := indirectStorage_oracleBP_node_lower_bound_real hb hℓ P hComp
  have hlog : Real.logb 2 ((2 ^ b : ℕ) : ℝ) = (b : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hpos : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) + 6 * (b : ℝ)) := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    positivity
  rw [hlog, div_le_iff₀ hpos] at hr
  exact Nat.cast_le.mp (show ((2 ^ isaAddrBits b * 2 ^ b : ℕ) : ℝ) ≤
    ((ℓ * (ℓ + 6 * b) * P.internalNodeCount : ℕ) : ℝ) by push_cast at hr ⊢; linarith)

end OracleBPLB

/-! ### Part 4: Unbounded-weight depth-2 threshold circuits over coordinate oracle gates -/

section TC02OracleLB

/-- Unbounded-weight depth-2 threshold circuit over fan-in-`≤ ℓ` coordinate oracle gates
(`TC⁰₂ ∘ O_ℓ^coord`), allowing direct skip wires from bottom oracle gates to the top gate. -/
structure DepthTwoThresholdOracleCircuit (n ℓ : ℕ) where
  /-- Number of bottom fan-in-`≤ ℓ` oracle gates. -/
  numOracles : ℕ
  /-- Bottom coordinate oracle gates. -/
  oracles : Fin numOracles → LocalOracleQuery n ℓ
  /-- Number of middle threshold gates. -/
  numMiddle : ℕ
  /-- Middle-layer real weights. -/
  midWeight : Fin numMiddle → Fin numOracles → ℝ
  /-- Middle-layer real thresholds. -/
  midThreshold : Fin numMiddle → ℝ
  /-- Top-gate weights on middle gates. -/
  topMidWeight : Fin numMiddle → ℝ
  /-- Top-gate direct skip weights on bottom oracle gates. -/
  topSkipWeight : Fin numOracles → ℝ
  /-- Top-gate real threshold. -/
  topThreshold : ℝ

namespace DepthTwoThresholdOracleCircuit

/-- Value of middle threshold gate `j` on `x`, via `WeightedThreshold.ltfEval`. -/
noncomputable def evalMiddle {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (j : Fin C.numMiddle) (x : BitString n) : Bool :=
  ltfEval (C.midWeight j) (C.midThreshold j) (fun a => (C.oracles a).eval x)
/-- Output of `C` on `x`, via `WeightedThreshold.ltfEval`. -/
noncomputable def eval {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (x : BitString n) : Bool :=
  ltfEval (Sum.elim C.topMidWeight C.topSkipWeight) C.topThreshold
    (Sum.elim (fun j => C.evalMiddle j x) (fun a => (C.oracles a).eval x))
/-- Number of nonzero outgoing wires leaving bottom oracle gate `a`. -/
noncomputable def outWireCount {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (a : Fin C.numOracles) : ℕ :=
  #{j : Fin C.numMiddle | C.midWeight j a ≠ 0} + if C.topSkipWeight a ≠ 0 then 1 else 0
/-- Total number of wires leaving the bottom oracle layer. -/
noncomputable def bottomWireCount {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ) : ℕ :=
  ∑ a : Fin C.numOracles, C.outWireCount a
/-- Bottom oracle gates intersecting block `B` that carry at least one outgoing wire. -/
noncomputable def activeOraclesIn {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) : Finset (Fin C.numOracles) :=
  univ.filter fun a => ((C.oracles a).support ∩ B).Nonempty ∧ 1 ≤ C.outWireCount a
/-- Middle threshold gates receiving a nonzero wire from an active oracle gate on `B`. -/
noncomputable def activeMiddleIn {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) : Finset (Fin C.numMiddle) :=
  univ.filter fun j => ∃ a ∈ C.activeOraclesIn B, C.midWeight j a ≠ 0
/-- Total outgoing wires from bottom oracle gates intersecting `B`. -/
noncomputable def activeBottomWireCount {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) : ℕ :=
  ∑ a ∈ C.activeOraclesIn B, C.outWireCount a

private theorem card_activeOraclesIn_le {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) : #(C.activeOraclesIn B) ≤ C.activeBottomWireCount B := by
  classical
  unfold activeBottomWireCount
  calc #(C.activeOraclesIn B) = ∑ _a ∈ C.activeOraclesIn B, 1 := by simp
    _ ≤ ∑ a ∈ C.activeOraclesIn B, C.outWireCount a :=
        sum_le_sum fun _ ha => (mem_filter.mp ha).2.2
private theorem card_activeMiddleIn_le {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) : #(C.activeMiddleIn B) ≤ C.activeBottomWireCount B := by
  classical
  have hsub : C.activeMiddleIn B ⊆
      (C.activeOraclesIn B).biUnion fun a => univ.filter fun j => C.midWeight j a ≠ 0 := by
    intro j hj; obtain ⟨a, ha, hne⟩ := (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ j, hne⟩⟩
  exact (card_le_card hsub).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _ => Nat.le_add_right _ _))

/-- Double-counting active bottom-layer wires across pairwise disjoint blocks. -/
theorem sum_activeBottomWireCount_le {n ℓ : ℕ} {ι : Type*} {s : Finset ι}
    {B : ι → Finset (Fin n)} (hB : (s : Set ι).PairwiseDisjoint B)
    (C : DepthTwoThresholdOracleCircuit n ℓ) :
    ∑ i ∈ s, C.activeBottomWireCount (B i) ≤ ℓ * C.bottomWireCount := by
  classical
  let nonEmptyOracles : Finset (Fin C.numOracles) := univ.filter fun a => 1 ≤ C.outWireCount a
  simp_rw [show ∀ i, C.activeBottomWireCount (B i) =
      ∑ a ∈ nonEmptyOracles.filter (fun a => ((C.oracles a).support ∩ B i).Nonempty),
        C.outWireCount a from fun i => Finset.sum_congr (by
    ext a; simp only [activeOraclesIn, nonEmptyOracles, mem_filter, mem_univ, true_and]; tauto)
    fun _ _ => rfl]
  exact (OracleBP.double_count_disjoint_inter s hB C.oracles C.outWireCount nonEmptyOracles).trans
    (Nat.mul_le_mul_left ℓ (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))

private noncomputable def encodeThreshold {α : Type*} [Fintype α] (Φ : α → ℝ) (c : ℝ) : Option α :=
  let S := univ.filter fun u => c ≤ Φ u
  if h : S.Nonempty then some (Finset.exists_min_image S Φ h).choose else none
private noncomputable def decodeThreshold {α : Type*} (Φ : α → ℝ) : Option α → α → Bool
  | none, _ => false | some u₀, u => decide (Φ u₀ ≤ Φ u)
private theorem decodeThreshold_encodeThreshold {α : Type*} [Fintype α] (Φ : α → ℝ) (c : ℝ)
    (u : α) : decodeThreshold Φ (encodeThreshold Φ c) u = decide (c ≤ Φ u) := by
  classical
  dsimp only [encodeThreshold]; split_ifs with h
  · dsimp only [decodeThreshold]
    have hsp := (Finset.exists_min_image (univ.filter fun u => c ≤ Φ u) Φ h).choose_spec
    rw [decide_eq_decide]
    exact ⟨fun hle => (mem_filter.mp hsp.1).2.trans hle,
      fun hc => hsp.2 u (mem_filter.mpr ⟨mem_univ u, hc⟩)⟩
  · dsimp only [decodeThreshold]; symm; rw [decide_eq_false_iff_not]
    exact fun hc => h ⟨u, mem_filter.mpr ⟨mem_univ u, hc⟩⟩
private theorem oracle_disjoint_of_notMem_active {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) {a : Fin C.numOracles} (ha : a ∉ C.activeOraclesIn B)
    (hout : 1 ≤ C.outWireCount a) : Disjoint (C.oracles a).support B := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne; exact ha (mem_filter.mpr ⟨mem_univ a, Finset.ne_empty_iff_nonempty.mp hne, hout⟩)
private theorem midWeight_eval_eq_of_notMem_active {n ℓ : ℕ}
    (C : DepthTwoThresholdOracleCircuit n ℓ) (B : Finset (Fin n)) (j : Fin C.numMiddle)
    {a : Fin C.numOracles} (ha : a ∉ C.activeOraclesIn B) (x z : BitString n) :
    C.midWeight j a * ((C.oracles a).eval (B.piecewise x z)).toNat =
      C.midWeight j a * ((C.oracles a).eval z).toNat := by
  by_cases hw : C.midWeight j a = 0
  · simp [hw]
  · have hout : 1 ≤ C.outWireCount a := by
      dsimp only [outWireCount]
      have : 0 < #{k : Fin C.numMiddle | C.midWeight k a ≠ 0} :=
        card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hw⟩⟩
      omega
    rw [(C.oracles a).eval_piecewise_eq_of_disjoint (C.oracle_disjoint_of_notMem_active B ha hout)]
private theorem evalMiddle_eq_of_notMem_active {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) {j : Fin C.numMiddle} (hj : j ∉ C.activeMiddleIn B)
    (x z : BitString n) : C.evalMiddle j (B.piecewise x z) = C.evalMiddle j z := by
  dsimp only [evalMiddle, ltfEval]; congr 2; refine sum_congr rfl fun a _ => ?_
  by_cases hw : C.midWeight j a = 0
  · simp [hw]
  · exact C.midWeight_eval_eq_of_notMem_active B j
      (fun ha => hj (mem_filter.mpr ⟨mem_univ j, ⟨a, ha, hw⟩⟩)) x z
private theorem topSkip_eq_of_notMem_active {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) {a : Fin C.numOracles} (ha : a ∉ C.activeOraclesIn B)
    (x z : BitString n) :
    C.topSkipWeight a * ((C.oracles a).eval (B.piecewise x z)).toNat =
      C.topSkipWeight a * ((C.oracles a).eval z).toNat := by
  by_cases hw : C.topSkipWeight a = 0
  · simp [hw]
  · have hout : 1 ≤ C.outWireCount a := by dsimp only [outWireCount]; simp [hw]
    rw [(C.oracles a).eval_piecewise_eq_of_disjoint (C.oracle_disjoint_of_notMem_active B ha hout)]

/-- **Unbounded-weight `TC⁰₂ ∘ O_ℓ^coord` Nečiporuk lemma**: for `ℓ ≥ 1` and any block `B`,
`#(subfunctions C.eval B) ≤ 2 ^ ((ℓ + #B) * C.activeBottomWireCount B + #B + 1)`. -/
theorem card_subfunctions_le {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) :
    #(subfunctions C.eval B) ≤ 2 ^ ((ℓ + #B) * C.activeBottomWireCount B + #B + 1) := by
  classical
  let ActO := {a : Fin C.numOracles // a ∈ C.activeOraclesIn B}
  let ActG := {j : Fin C.numMiddle // j ∈ C.activeMiddleIn B}
  let BlockAssign := B → Bool
  let extB : BlockAssign → BitString n := fun u i => if h : i ∈ B then u ⟨i, h⟩ else false
  let midLive (j : Fin C.numMiddle) (z : BitString n) (u : BlockAssign) : ℝ :=
    ∑ a ∈ C.activeOraclesIn B,
      C.midWeight j a * ((C.oracles a).eval (B.piecewise (extB u) z)).toNat
  let midThr (j : Fin C.numMiddle) (z : BitString n) : ℝ :=
    C.midThreshold j -
      ∑ a ∈ (C.activeOraclesIn B)ᶜ, C.midWeight j a * ((C.oracles a).eval z).toNat
  let topLive (z : BitString n) (u : BlockAssign) : ℝ :=
    (∑ j ∈ C.activeMiddleIn B,
      C.topMidWeight j * (C.evalMiddle j (B.piecewise (extB u) z)).toNat) +
    ∑ a ∈ C.activeOraclesIn B,
      C.topSkipWeight a * ((C.oracles a).eval (B.piecewise (extB u) z)).toNat
  let topThr (z : BitString n) : ℝ :=
    C.topThreshold - (∑ j ∈ (C.activeMiddleIn B)ᶜ, C.topMidWeight j * (C.evalMiddle j z).toNat) -
      ∑ a ∈ (C.activeOraclesIn B)ᶜ, C.topSkipWeight a * ((C.oracles a).eval z).toNat
  have hmid_eq (j : Fin C.numMiddle) (z : BitString n) (u : BlockAssign) :
      C.evalMiddle j (B.piecewise (extB u) z) = decide (midThr j z ≤ midLive j z u) := by
    dsimp only [evalMiddle, ltfEval, midThr, midLive]; rw [decide_eq_decide]
    rw [← Finset.sum_add_sum_compl (C.activeOraclesIn B), sum_congr rfl fun a ha =>
      C.midWeight_eval_eq_of_notMem_active B j (mem_compl.mp ha) (extB u) z]
    constructor <;> intro _ <;> linarith
  have htop_eq (z : BitString n) (u : BlockAssign) :
      C.eval (B.piecewise (extB u) z) = decide (topThr z ≤ topLive z u) := by
    dsimp only [eval, ltfEval, topThr, topLive]
    rw [Fintype.sum_sum_type, decide_eq_decide]; simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_sum_compl (C.activeMiddleIn B) (f := fun j =>
        C.topMidWeight j * (C.evalMiddle j (B.piecewise (extB u) z)).toNat),
      ← Finset.sum_add_sum_compl (C.activeOraclesIn B) (f := fun a =>
        C.topSkipWeight a * ((C.oracles a).eval (B.piecewise (extB u) z)).toNat),
      show ∑ j ∈ (C.activeMiddleIn B)ᶜ,
          C.topMidWeight j * (C.evalMiddle j (B.piecewise (extB u) z)).toNat =
        ∑ j ∈ (C.activeMiddleIn B)ᶜ, C.topMidWeight j * (C.evalMiddle j z).toNat from
        sum_congr rfl fun j hj => by rw [C.evalMiddle_eq_of_notMem_active B (mem_compl.mp hj)],
      show ∑ a ∈ (C.activeOraclesIn B)ᶜ,
          C.topSkipWeight a * ((C.oracles a).eval (B.piecewise (extB u) z)).toNat =
        ∑ a ∈ (C.activeOraclesIn B)ᶜ, C.topSkipWeight a * ((C.oracles a).eval z).toNat from
        sum_congr rfl fun a ha => C.topSkip_eq_of_notMem_active B (mem_compl.mp ha) (extB u) z]
    constructor <;> intro _ <;> linarith
  let Summary := (∀ a : ActO, {i : Fin n // i ∈ (C.oracles a.val).support \ B} → Bool) ×
      (ActG → Option BlockAssign) × Option BlockAssign
  let summary : BitString n → Summary := fun z =>
    (fun a i => z i.val, fun j => encodeThreshold (midLive j.val z) (midThr j.val z),
     encodeThreshold (topLive z) (topThr z))
  have hle := card_subfunctions_le_of_summary C.eval B summary fun z₁ z₂ hsum => by
    have hbits := congrArg Prod.fst hsum; have hmidCode := congrArg (fun p => p.2.1) hsum
    have htopCode := congrArg (fun p => p.2.2) hsum
    dsimp only [summary] at hbits hmidCode htopCode
    have horacle : ∀ a ∈ C.activeOraclesIn B, ∀ u : BlockAssign,
        (C.oracles a).eval (B.piecewise (extB u) z₁) =
          (C.oracles a).eval (B.piecewise (extB u) z₂) := fun a ha u =>
      (C.oracles a).eval_piecewise_congr B
        (fun i hi => congrFun (congrFun hbits ⟨a, ha⟩) ⟨i, hi⟩) (extB u)
    have hmidForm : ∀ j, midLive j z₁ = midLive j z₂ := fun j =>
      funext fun u => sum_congr rfl fun a ha => by rw [horacle a ha u]
    have hmidEval : ∀ j ∈ C.activeMiddleIn B, ∀ u : BlockAssign,
        C.evalMiddle j (B.piecewise (extB u) z₁) =
          C.evalMiddle j (B.piecewise (extB u) z₂) := fun j hj u => by
      rw [hmid_eq, hmid_eq, ← decodeThreshold_encodeThreshold, ← decodeThreshold_encodeThreshold,
        congrFun hmidCode ⟨j, hj⟩, hmidForm j]
    have htopForm : topLive z₁ = topLive z₂ := funext fun u => by
      dsimp only [topLive]; congr 1
      · exact sum_congr rfl fun j hj => by rw [hmidEval j hj u]
      · exact sum_congr rfl fun a ha => by rw [horacle a ha u]
    funext x; let u : BlockAssign := fun c => x c.val
    have hpw (z : BitString n) : B.piecewise (extB u) z = B.piecewise x z := by
      funext i; by_cases hi : i ∈ B <;> simp [extB, u, hi]
    rw [← hpw z₁, ← hpw z₂, htop_eq, htop_eq,
      ← decodeThreshold_encodeThreshold, ← decodeThreshold_encodeThreshold, htopCode, htopForm]
  have hcard_o :
      Fintype.card (∀ a : ActO, {i : Fin n // i ∈ (C.oracles a.val).support \ B} → Bool) ≤
        2 ^ ((ℓ - 1) * #(C.activeOraclesIn B)) := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    refine (Finset.prod_le_prod (g := fun _ => 2 ^ (ℓ - 1)) fun a _ =>
      Nat.pow_le_pow_right (by decide) ?_).trans_eq
      (by rw [prod_const, card_univ, Fintype.card_coe, ← pow_mul])
    have : 1 ≤ #((C.oracles a.val).support ∩ B) := card_pos.mpr (mem_filter.mp a.property).2.1
    have := card_sdiff_add_card_inter (C.oracles a.val).support B
    have := (C.oracles a.val).card_support_le; omega
  have hcard_opt : Fintype.card (Option BlockAssign) ≤ 2 ^ (#B + 1) := by
    have : 2 ^ #B + 1 ≤ 2 ^ (#B + 1) := by
      have : 1 ≤ 2 ^ #B := Nat.one_le_two_pow; rw [pow_succ]; omega
    simpa only [Fintype.card_option, BlockAssign, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe] using this
  have hcard_sum : Fintype.card Summary ≤
      2 ^ ((ℓ - 1) * #(C.activeOraclesIn B) + (#B + 1) * #(C.activeMiddleIn B) + #B + 1) := by
    simp only [Summary, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ActG]
    refine (Nat.mul_le_mul hcard_o (Nat.mul_le_mul (Nat.pow_le_pow_left hcard_opt _)
      hcard_opt)).trans_eq ?_
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  refine (hle.trans hcard_sum).trans (Nat.pow_le_pow_right (by decide) ?_)
  have hexp : (ℓ - 1) * C.activeBottomWireCount B + (#B + 1) * C.activeBottomWireCount B =
      (ℓ + #B) * C.activeBottomWireCount B := by rw [← add_mul]; congr 1; omega
  have := Nat.mul_le_mul_left (ℓ - 1) (C.card_activeOraclesIn_le B)
  have := Nat.mul_le_mul_left (#B + 1) (C.card_activeMiddleIn_le B); omega

/-- General logarithmic wire lower bound for `TC⁰₂ ∘ O_ℓ^coord` (`ℓ ≥ 1`) across pairwise disjoint
`b`-bit blocks `B i`. -/
theorem bottomWireCount_lower_bound {n ℓ b : ℕ} (hℓ : 1 ≤ ℓ)
    (C : DepthTwoThresholdOracleCircuit n ℓ)
    {ι : Type*} {s : Finset ι} {B : ι → Finset (Fin n)}
    (hB : (s : Set ι).PairwiseDisjoint B) (hSize : ∀ i ∈ s, #(B i) = b) :
    (∑ i ∈ s, Real.logb 2 #(subfunctions C.eval (B i)) - (#s : ℝ) * ((b : ℝ) + 1)) /
        ((ℓ : ℝ) * ((ℓ : ℝ) + (b : ℝ))) ≤
      (C.bottomWireCount : ℝ) := by
  have hblk : ∀ i ∈ s, Real.logb 2 #(subfunctions C.eval (B i)) ≤
      ((ℓ + b : ℕ) : ℝ) * (C.activeBottomWireCount (B i) : ℝ) + ((b : ℝ) + 1) := fun i hi => by
    have hbd := C.card_subfunctions_le hℓ (B i); rw [hSize i hi] at hbd
    have hpos : (0 : ℝ) < (#(subfunctions C.eval (B i)) : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_subfunctions.mpr ⟨fun _ => false, rfl⟩⟩)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos
      (show (#(subfunctions C.eval (B i)) : ℝ) ≤
        (2 : ℝ) ^ ((ℓ + b) * C.activeBottomWireCount (B i) + b + 1) by exact_mod_cast hbd)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    push_cast at hlog ⊢; linarith
  have h1 : ∑ i ∈ s, Real.logb 2 #(subfunctions C.eval (B i)) ≤
      ((ℓ + b : ℕ) : ℝ) * ((∑ i ∈ s, C.activeBottomWireCount (B i) : ℕ) : ℝ) +
        (#s : ℝ) * ((b : ℝ) + 1) :=
    (sum_le_sum hblk).trans_eq (by
      rw [sum_add_distrib, ← mul_sum, Nat.cast_sum, sum_const, nsmul_eq_mul])
  have h2 : ((∑ i ∈ s, C.activeBottomWireCount (B i) : ℕ) : ℝ) ≤
      (ℓ : ℝ) * (C.bottomWireCount : ℝ) := by exact_mod_cast C.sum_activeBottomWireCount_le hB
  have hden : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) + (b : ℝ)) := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    positivity
  rw [div_le_iff₀ hden]
  have hcomb : ∑ i ∈ s, Real.logb 2 #(subfunctions C.eval (B i)) - (#s : ℝ) * ((b : ℝ) + 1) ≤
      ((ℓ + b : ℕ) : ℝ) * ((ℓ : ℝ) * (C.bottomWireCount : ℝ)) := by
    have : (0 : ℝ) ≤ ((ℓ + b : ℕ) : ℝ) := by positivity
    nlinarith
  push_cast at hcomb; linarith

end DepthTwoThresholdOracleCircuit

/-- Real-division form: `C.bottomWireCount ≥ m * (T - b - 1) / (ℓ * (ℓ + b))`. -/
theorem indirectStorage_tc02Oracle_wire_lower_bound_real {b ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (C : DepthTwoThresholdOracleCircuit (isaInputLen (isaAddrBits b) b) ℓ)
    (hComp : (∀ x, C.eval x = indirectStorage (isaAddrBits b) b x) ∨
      (∀ x, C.eval x = !indirectStorage (isaAddrBits b) b x)) :
    ((2 ^ isaAddrBits b : ℕ) * (((2 ^ b : ℕ) : ℝ) - (b : ℝ) - 1)) /
        ((ℓ : ℝ) * ((ℓ : ℝ) + (b : ℝ))) ≤
      (C.bottomWireCount : ℝ) := by
  let a := isaAddrBits b
  have hlog := C.bottomWireCount_lower_bound hℓ (pairwiseDisjoint_isaBlock a b)
    (fun i _ => card_isaBlock a b i)
  have heq : ∑ i : Fin (2 ^ a), Real.logb 2 #(subfunctions C.eval (isaBlock a b i)) =
      (2 ^ a : ℕ) * ((2 ^ b : ℕ) : ℝ) :=
    (sum_congr rfl fun i _ => by
      rw [card_subfunctions_isa_of_eq_or_not hComp i, Nat.cast_pow, Nat.cast_ofNat,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]).trans (by simp)
  rw [heq, card_univ, Fintype.card_fin] at hlog
  simpa only [show ((2 ^ a : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) - ((2 ^ a : ℕ) : ℝ) * ((b : ℝ) + 1) =
    ((2 ^ a : ℕ) : ℝ) * (((2 ^ b : ℕ) : ℝ) - (b : ℝ) - 1) by ring] using hlog

/-- **Exact `ℕ` wire lower bound for `TC⁰₂ ∘ O_ℓ^coord` on `ISA_{a,b}`** (and `¬ISA_{a,b}`):
`m * (T - b - 1) ≤ ℓ * (ℓ + b) * C.bottomWireCount`. -/
theorem indirectStorage_tc02Oracle_wire_lower_bound {b ℓ : ℕ} (hb : 3 ≤ b) (hℓ : 1 ≤ ℓ)
    (C : DepthTwoThresholdOracleCircuit (isaInputLen (isaAddrBits b) b) ℓ)
    (hComp : (∀ x, C.eval x = indirectStorage (isaAddrBits b) b x) ∨
      (∀ x, C.eval x = !indirectStorage (isaAddrBits b) b x)) :
    2 ^ isaAddrBits b * (2 ^ b - b - 1) ≤ ℓ * (ℓ + b) * C.bottomWireCount := by
  have hr := indirectStorage_tc02Oracle_wire_lower_bound_real hℓ C hComp
  have ⟨_, _, _, _, hb1⟩ := isaParams_bounds hb
  have hden : (0 : ℝ) < (ℓ : ℝ) * ((ℓ : ℝ) + (b : ℝ)) := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    positivity
  rw [div_le_iff₀ hden] at hr
  have hsub : (((2 ^ b - b - 1 : ℕ) : ℝ)) = ((2 ^ b : ℕ) : ℝ) - (b : ℝ) - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub hb1]; push_cast; ring
  exact Nat.cast_le.mp (show ((2 ^ isaAddrBits b * (2 ^ b - b - 1) : ℕ) : ℝ) ≤
    ((ℓ * (ℓ + b) * C.bottomWireCount : ℕ) : ℝ) by
    rw [Nat.cast_mul, hsub]; push_cast at hr ⊢; linarith)

end TC02OracleLB

end Cslib.Circuits.Boolean
