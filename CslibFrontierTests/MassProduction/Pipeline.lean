/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Pipeline
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Scheduler
import CslibFrontier.Foundations.Combinatorics.LineCode.HighRate
import CslibFrontier.Foundations.Combinatorics.LineCode.HighRate.Packing
import CslibFrontier.Foundations.Combinatorics.LineCode.Line
import CslibFrontier.Foundations.Combinatorics.LineCode.Menu
import CslibFrontier.Foundations.Combinatorics.LineCode.Menu.Collision
import CslibFrontier.Foundations.Combinatorics.LineCode.Menu.Counting
import CslibFrontier.Foundations.FieldTheory.Finite.ReducedMonomial
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-! # High-rate line codes, universal recovery menus, schedulers, and scheduled pipeline tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.MassProduction.Pipeline

open Cslib Cslib.BitString Cslib.LineCode Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.MassProduction Cslib.Circuits.Boolean.MassProduction.Pipeline

/-! ### The two-element field -/

/-- The bit of an element of `ZMod 2`. -/
def bits2 : ZMod 2 ≃+ BitString 1 where
  toFun x _ := decide (x = 1)
  invFun y := if y 0 then 1 else 0
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

/-- The only nonzero scalar. -/
def scalar2 : Fin 1 ≃ {c : ZMod 2 // c ≠ 0} where
  toFun _ := ⟨1, by decide⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv c := Subtype.ext (by obtain ⟨c, hc⟩ := c; revert c; decide)

-- The field has `s + 1 = 2 ^ b` elements.
example : 1 + 1 = 2 ^ 1 := succ_eq_two_pow bits2 scalar2

/-- Over `ZMod 2` the constant codewords are line-parity codewords on every `ZMod 2 ^ ℓ`: each
punctured line has a single point. -/
def constantCode (ℓ : ℕ) : LineCode (ZMod 2) ℓ where
  info := {0}
  extend data _ := data 0
  extend_eq data u hu := by rw [Finset.mem_singleton.mp hu]
  sum_extend data u v _ := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
    exact one_smul ℕ _

/-- Each of the two prefixes of one bit gets its own copy of the constant code. -/
def place2 (ℓ : ℕ) : BitString 1 ↪ Fin 2 × (constantCode ℓ).info × Fin 1 where
  toFun a := (if a 0 then 1 else 0, ⟨0, Finset.mem_singleton_self 0⟩, 0)
  inj' a a' h := by
    have h0 : (if a 0 then (1 : Fin 2) else 0) = if a' 0 then 1 else 0 := congrArg Prod.fst h
    funext i
    rw [Subsingleton.elim i 0]
    cases h1 : a 0 <;> cases h2 : a' 0 <;> simp_all

/-- Every function of `w` bits has a circuit of size `2 ^ w * (2 * w + 2) + 1`. -/
theorem complexity_single_le (w : ℕ) (g : BooleanFunction w) :
    complexity interpretation (single g) ≤ 2 ^ w * (2 * w + 2) + 1 :=
  (Synthesis.selected id g).complexity_le

/-! ### Schedulers -/

/-- Some circuit lists every choice of directions: a scheduler exists whenever every tuple of
targets has nonzero directions with pairwise disjoint punctured lines. -/
theorem exists_isScheduler {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ℓ b s t : ℕ}
    (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (h : ∀ targets : Fin t → Fin ℓ → K, ∃ directions : Fin t → Fin ℓ → K,
      (∀ i, directions i ≠ 0) ∧ ∀ i j, i ≠ j →
        Disjoint (puncturedLine (targets i) (directions i))
          (puncturedLine (targets j) (directions j))) :
    ∃ sched : Circuit signature (t * (ℓ * b)) (t * (s * (ℓ * b))),
      IsScheduler bits scalar sched := by
  choose directions hdirections using h
  let decode : BitString (t * (ℓ * b)) → Fin t → Fin ℓ → K :=
    fun y i => (pointEquiv bits.toEquiv).symm fun k => y (finProdFinEquiv (i, k))
  have hdecode (targets : Fin t → Fin ℓ → K) : decode (targetBits bits targets) = targets := by
    funext i
    apply (pointEquiv bits.toEquiv).symm_apply_eq.mpr
    funext k
    simp only [targetBits, blocksEquiv_symm_apply, Function.comp_apply, Equiv.symm_apply_apply,
      pointEquiv_apply]
    rfl
  obtain ⟨sched, hsched⟩ := Interpretation.IsComplete.exists_computes (I := interpretation)
    fun y => lineBits bits (fun j => (scalar j : K)) (decode y) (directions (decode y))
  refine ⟨sched, fun targets => ⟨directions targets, (hdirections targets).1,
    (hdirections targets).2, ?_⟩⟩
  rw [hsched]
  dsimp only
  rw [hdecode]

-- One request on the line `ZMod 2`: the direction `1` always works.
example : ∃ sched : Circuit signature (1 * (1 * 1)) (1 * (1 * (1 * 1))),
    IsScheduler bits2 scalar2 sched :=
  exists_isScheduler bits2 scalar2 fun _ =>
    ⟨fun _ _ => 1, fun _ => Function.ne_iff.mpr ⟨0, one_ne_zero⟩,
      fun i j h => absurd (Subsingleton.elim i j) h⟩

/-- Two requests on the plane `ZMod 2 ^ 2`, which may share their target, always have nonzero
directions with disjoint punctured lines. -/
theorem exists_directions_two : ∀ targets : Fin 2 → Fin 2 → ZMod 2,
    ∃ directions : Fin 2 → Fin 2 → ZMod 2, (∀ i, directions i ≠ 0) ∧ ∀ i j, i ≠ j →
      Disjoint (puncturedLine (targets i) (directions i))
        (puncturedLine (targets j) (directions j)) := by
  decide

/-! ### The composition bound -/

/-- **All hypotheses at once.** For two requests with one prefix bit and one suffix bit, packed
into two copies of the constant code on `ZMod 2 ^ 2`, some scheduler satisfies the composition
bound. -/
theorem exists_bound_two :
    ∃ sched : Circuit signature (2 * (2 * 1)) (2 * (1 * (2 * 1))),
      IsScheduler bits2 scalar2 sched ∧ ∀ f : BooleanFunction (1 + 1),
        complexity interpretation (directProduct f 2) ≤
          sched.size + 2 * Fintype.card (ZMod 2) ^ 2 * 1 * 9 + pipelineOverhead 2 1 1 2 1 1 2 := by
  obtain ⟨sched, hsched⟩ := exists_isScheduler bits2 scalar2 exists_directions_two
  exact ⟨sched, hsched, complexity_directProduct_le_of_isScheduler bits2 scalar2
    (constantCode 2) (place2 2) sched hsched (complexity_single_le 1)⟩

/-- Repeated prefixes: when both requests read the prefix `true`, the recovery circuit still
returns `f` on each request. -/
theorem lineSums_eval_recoveryCircuit_repeated (f : BooleanFunction (1 + 1)) :
    ∃ sched : Circuit signature (2 * (2 * 1)) (2 * (1 * (2 * 1))),
      IsScheduler bits2 scalar2 sched ∧
      ∃ members : Fin (2 * 2 ^ (2 * 1)) → Fin 1 → Circuit signature 1 1,
        ∀ z₁ z₂ : Bool,
          lineSums 2 1 ((recoveryCircuit bits2 (constantCode 2) (place2 2) sched members).eval
            interpretation ![true, z₁, true, z₂]) = ![f ![true, z₁], f ![true, z₂]] := by
  obtain ⟨sched, hsched⟩ := exists_isScheduler bits2 scalar2 exists_directions_two
  choose members hmembers using fun q r => Interpretation.IsComplete.exists_computes
    (I := interpretation) (single (slotResource bits2 (constantCode 2) (place2 2) f q r))
  refine ⟨sched, hsched, members, fun z₁ z₂ => ?_⟩
  rw [lineSums_eval_recoveryCircuit scalar2 hsched hmembers]
  funext i
  fin_cases i <;> exact congrArg f (funext fun k => by fin_cases k <;> rfl)

/-! ### Boundary cases -/

-- Zero requests: every circuit with no inputs and no outputs is a scheduler.
example (sched : Circuit signature (0 * (2 * 1)) (0 * (1 * (2 * 1)))) :
    IsScheduler bits2 scalar2 sched :=
  fun _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, funext fun i => i.elim0⟩

-- The explicit bound at zero requests.
example (f : BooleanFunction (1 + 1))
    (sched : Circuit signature (0 * (2 * 1)) (0 * (1 * (2 * 1)))) :
    complexity interpretation (directProduct f 0) ≤
      sched.size + 2 * Fintype.card (ZMod 2) ^ 2 * 1 * 9 +
        1444 * (2 ^ 1 + 0 * Fintype.card (ZMod 2) + 2 * Fintype.card (ZMod 2) ^ 2) *
          (1 + 1 + 2 * 1 + Nat.log 2 (0 + 2) + 2) ^ 4 :=
  complexity_directProduct_le_explicit_of_isScheduler bits2 scalar2 (constantCode 2) (place2 2)
    sched (fun _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      funext fun i => i.elim0⟩) (complexity_single_le 1) f

-- The closed-form estimate at the two-request instance.
example : pipelineOverhead 2 1 1 2 1 1 2 ≤
    1444 * (2 ^ 1 + 2 * (1 + 1) + 2 * (1 + 1) ^ 2) * (1 + 1 + 2 * 1 + Nat.log 2 (2 + 2) + 2) ^ 4 :=
  pipelineOverhead_le rfl (by decide)

end CslibFrontierTests.MassProduction.Pipeline

namespace CslibFrontierTests.MassProduction.HighRate

open Cslib Cslib.LineCode Cslib.LineCode.HighRate

/-! ### Concrete codes -/

noncomputable instance (n : ℕ) : Fintype (GaloisField 2 n) := Fintype.ofFinite _

noncomputable instance (n : ℕ) : DecidableEq (GaloisField 2 n) := Classical.decEq _

private theorem card_galoisField {n : ℕ} (hn : n ≠ 0) : Fintype.card (GaloisField 2 n) = 2 ^ n := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 n hn]

-- The prime field: `h = m = 1` and `ℓ = 2`; the code is the constants, one information symbol.
example : ∃ C : LineCode (ZMod 2) 2, C.info.card = 1 :=
  exists_lineCode 1 1 le_rfl rfl

-- `GF(4)` with `h = 1`, `m = 2` and the boundary `ℓ = 2 = 2 ^ h`: 7 of the 16 points carry
-- information, so the information set is nonempty.
example : ∃ C : LineCode (GaloisField 2 2) 2, C.info.card = 7 ∧ C.info.Nonempty := by
  obtain ⟨C, hC⟩ := exists_lineCode (K := GaloisField 2 2) (ℓ := 2) 1 2 le_rfl
    (card_galoisField (by norm_num))
  refine ⟨C, hC.trans (by decide), Finset.card_pos.mp ?_⟩
  rw [hC]
  decide

-- `GF(2 ^ 10)` with `h = 1`, `m = 10`, `ℓ = 2`: `4 ^ 10 - 3 ^ 10 = 989527` of the `1048576`
-- points carry information, a rate above `9 / 10`.
example : ∃ C : LineCode (GaloisField 2 10) 2,
    C.info.card = 989527 ∧ 9 * 1048576 ≤ 10 * C.info.card := by
  obtain ⟨C, hC⟩ := exists_lineCode (K := GaloisField 2 10) (ℓ := 2) 1 10 le_rfl
    (card_galoisField (by norm_num))
  have hC' : C.info.card = 989527 := hC.trans (by decide)
  exact ⟨C, hC', by rw [hC']; decide⟩

-- The codewords of a line code satisfy the recovery identity on every punctured line; without a
-- common zero digit line parity fails, while with a zero column the line sum vanishes.
example (C : LineCode (GaloisField 2 2) 2) (data : (Fin 2 → GaloisField 2 2) → GaloisField 2 2)
    (u v : Fin 2 → GaloisField 2 2) (hv : v ≠ 0) :
    C.extend data u = ∑ c ∈ (Finset.univ : Finset (GaloisField 2 2)).erase 0,
        C.extend data (u + c • v) ∧
      ∑ x : ZMod 2, ((0 : ZMod 2) + x * 1) ^ 1 ≠ 0 ∧
      ∑ x : ZMod 2, ∏ i, ((0 : Fin 2 → ZMod 2) i + x * (fun _ : Fin 2 => (1 : ZMod 2)) i) ^
        (finFunctionFinEquiv fun k => (0 : Fin 1 → Fin 2 → Fin 2) k i : ℕ) = 0 :=
  ⟨(C.sum_extend data u v hv).symm, by decide,
    sum_prod_digits_eq_zero (h := 1) (m := 1) (j := 0) le_rfl rfl 0 rfl 0 (fun _ => 1)⟩

/-! ### Dimension and rate -/

example :
    retainedDimension 4 2 = 7 ∧
    retainedDimension 4 10 = 989527 ∧
    Fintype.card {w : Fin 2 → Fin 3 // ∃ j, w j = 0} = 5 ∧
    0 < retainedDimension 2 1 ∧
    3 * 4 ^ 10 ≤ (3 + 1) * retainedDimension 4 10 ∧
    1 * 2 ^ 1 = (1 + 1) * retainedDimension 2 1 ∧
    ¬1 * 3 ^ 1 ≤ (1 + 1) * retainedDimension 3 1 ∧
    ¬1 * 1 ^ 0 ≤ (1 + 1) * retainedDimension 1 0 :=
  ⟨by decide, by decide,
    by rw [card_exists_eq_retainedDimension]; decide,
    retainedDimension_pos (by norm_num) (by norm_num),
    retainedDimension_rate 4 10 3 (by norm_num) (by norm_num),
    by decide, by decide, by decide⟩

/-! ### Packing -/

example :
    packingCopies 100 7 3 = 5 ∧
    100 ≤ packingCopies 100 7 3 * 7 * 3 ∧
    packingCopies 21 7 3 = 2 ∧
    ¬5 ≤ packingCopies 5 0 3 * 0 * 3 ∧
    1 * (packingCopies 100 7 3 * 14 * 3) ≤ (1 + 1) * 100 + 1 * (14 * 3) ∧
    Nonempty (Fin 100 ↪ Fin (packingCopies 100 7 3) × Fin 7 × Fin 3) :=
  ⟨by decide,
    le_packingCopies_mul 100 7 3 (by norm_num) (by norm_num),
    by decide, by decide,
    mul_packingCopies_mul_le 100 7 14 3 1 (by norm_num),
    by simpa using nonempty_embedding_packingCopies (I := Fin 7) 100 3 (by norm_num) (by norm_num)⟩

/-! ### Binary fields -/

example :
    Nonempty (ZMod 2 ≃+ BitString 1) ∧
    Nonempty (GaloisField 2 3 ≃+ BitString 3) ∧
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), CharP K 2 ∧ Fintype.card K = 2 ^ 5 :=
  ⟨nonempty_addEquiv_bitString rfl,
    nonempty_addEquiv_bitString (card_galoisField (by norm_num)),
    exists_field_card_eq_two_pow (by norm_num)⟩

end CslibFrontierTests.MassProduction.HighRate

namespace CslibFrontierTests.MassProduction.Menu

open Cslib Cslib.LineCode Finset

/-! ### Punctured lines -/

-- Concrete punctured lines over `ZMod 2` and `ZMod 3`, disjointness for non-proportional
-- directions, direction blocking, and occupied points.
example :
    puncturedLine (![0, 0] : Fin 2 → ZMod 2) ![1, 0] = {![1, 0]} ∧
    puncturedLine (![1, 1] : Fin 2 → ZMod 2) 0 = {![1, 1]} ∧
    puncturedLine (![0, 1] : Fin 2 → ZMod 3) ![1, 1] = {![1, 2], ![2, 0]} ∧
    Disjoint (puncturedLine (0 : Fin 2 → ZMod 3) ![1, 0]) (puncturedLine 0 ![0, 1]) ∧
    ¬Disjoint (puncturedLine (0 : Fin 2 → ZMod 3) ![1, 1]) (puncturedLine 0 ![2, 2]) ∧
    #{v ∈ univ.erase 0 | (![1, 2] : Fin 2 → ZMod 3) ∈ puncturedLine 0 v} = 2 ∧
    occupiedPoints (fun _ : Fin 1 =>
      some ((![1, 0], ![1, 0]) : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))) = {0} := by
  decide

-- The line through zero in a coordinate direction has both nonzero scalar multiples.
example : #(puncturedLine (0 : Fin 2 → ZMod 3) ![1, 0]) = 2 := by
  rw [card_puncturedLine _ (by decide), ZMod.card]

-- Translating the anchor preserves disjointness of these independent directions.
example : Disjoint (puncturedLine (![1, 2] : Fin 2 → ZMod 3) ![1, 0])
    (puncturedLine ![1, 2] ![0, 1]) := by
  rw [disjoint_puncturedLine_iff]
  decide

-- The two nonzero multiples leading to `![2, 0]` are the only blocking directions.
example : #{v ∈ univ.erase 0 | (![2, 0] : Fin 2 → ZMod 3) ∈ puncturedLine 0 v} = 2 := by
  rw [card_filter_mem_puncturedLine (by decide), ZMod.card]

-- The anchor itself lies in no punctured line with a nonzero direction.
example : Disjoint (puncturedLine (![1, 1] : Fin 2 → ZMod 2) ![1, 0]) {![1, 1]} :=
  disjoint_singleton_right.mpr (notMem_puncturedLine_self _ (by decide))

example : #{v ∈ univ.erase 0 |
    ¬Disjoint (puncturedLine (![1, 1] : Fin 2 → ZMod 2) v) {![1, 1]}} = 0 := by
  have h := card_filter_not_disjoint_puncturedLine_le (![1, 1] : Fin 2 → ZMod 2) {![1, 1]}
  rwa [erase_singleton, card_empty, zero_mul, Nat.le_zero] at h

-- Seven repeated requests occupy the same two-point line, within the `7 * (3 - 1)` bound.
private def repeatedLines : Fin 7 → Option ((Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)) :=
  fun _ => some (0, ![1, 0])

example : #(occupiedPoints repeatedLines) = 2 ∧ #(occupiedPoints repeatedLines) ≤ 14 := by
  refine ⟨by decide, ?_⟩
  have h := card_occupiedPoints_le repeatedLines
  rwa [ZMod.card] at h

/-! ### Menu lengths -/

example :
    menuLength 1 1 11 = 35 ∧
    menuLength 8 3 16 = 131 ∧
    8 * (1 + 3 * 16) < 3 * menuLength 8 3 16 ∧
    3 * menuLength 8 3 16 ≤ 8 * (1 + 3 * 16) + 3 :=
  ⟨by decide, by decide, lt_mul_menuLength 8 16 (by decide), mul_menuLength_le 8 3 16⟩

/-! ### Covering menus and collision cuts -/

-- Each candidate fails one of two states, and two entries cover both.
example : ∃ menu : Fin 2 → Bool, ∀ s : Bool, ∃ e, menu e = s :=
  exists_coveringMenu (fun s a => a = s) 1 2 (fun s => by cases s <;> decide) (by decide)

-- On the complete graph of four vertices, two of them have neighbors outside.
example : ∃ S ⊆ (univ : Finset (Fin 4)), 4 ≤ 2 * #S ∧
    ∀ v ∈ S, False ∨ ∃ w ∉ S, (⊤ : SimpleGraph (Fin 4)).Adj v w :=
  exists_collisionCut ⊤ (fun _ => False) univ fun v _ =>
    Or.inr ⟨v + 1, by simp only [SimpleGraph.top_adj, ne_eq]; omega⟩

/-! ### The collision tail with a satisfied budget -/

-- With `q = 2`, `ℓ = 10`, one request and no occupied points the budget is `256 ≤ 1023`, and
-- at most half of the `1023` directions leave the request unclean.
example (targets : Fin 1 → Fin 10 → ZMod 2) :
    #{d : Fin 1 → {v : Fin 10 → ZMod 2 // v ≠ 0} |
        2 * #{i | IsClean ∅ targets (fun j => (d j).val) i} < 1} * 2 ^ 1 ≤ (2 ^ 10 - 1) ^ 1 := by
  have h := card_filter_two_mul_card_isClean_lt_mul_two_pow_le (∅ : Finset (Fin 10 → ZMod 2))
    targets (by rw [ZMod.card, card_empty]; decide)
  rwa [ZMod.card] at h

/-! ### Universal menus -/

-- `q = 2`, one occupied line and one request: the budget is `512 * 1 * 2 ≤ 2 ^ 10`.
theorem exists_menu_zmod_two :
    ∃ menu : Fin (menuLength 1 1 (11 * 1)) → Fin 1 → Fin 11 → ZMod 2, IsUniversalMenu 1 menu :=
  exists_isUniversalMenu (by rw [ZMod.card, pow_one]) (by rw [ZMod.card]; decide) one_pos le_rfl

-- `q = 4`, eight occupied lines and three requests: the budget is `512 * 8 * 4 ≤ 4 ^ 7`.
example : ∃ menu : Fin (menuLength 8 3 (8 * 2)) → Fin 3 → Fin 8 → GaloisField 2 2,
    IsUniversalMenu 8 menu :=
  exists_isUniversalMenu (by rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero])
    (by rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero]; decide) (by decide)
    (by decide)

-- A single request is clean in some entry.
theorem exists_isClean_of_isUniversalMenu {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {ℓ g r : ℕ} {menu : Fin r → Fin 1 → Fin ℓ → K} (h : IsUniversalMenu g menu)
    (lines : Fin g → Option ((Fin ℓ → K) × (Fin ℓ → K))) (targets : Fin 1 → Fin ℓ → K) :
    ∃ e, IsClean (occupiedPoints lines) targets (menu e) 0 := by
  obtain ⟨e, clean, hcard, hclean⟩ := h.2 lines targets
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < #clean by omega)
  exact ⟨e, Subsingleton.elim i 0 ▸ hclean i hi⟩

-- An occupied target: the line through `a` in direction `a` covers the target `0`, and a menu
-- entry still serves the request at `0`.
example :
    (∃ menu : Fin (menuLength 1 1 (11 * 1)) → Fin 1 → Fin 11 → ZMod 2, ∃ e,
      IsClean (occupiedPoints fun _ : Fin 1 => some (Pi.single 0 1, Pi.single 0 1)) (fun _ => 0)
        (menu e) 0) ∧
    (0 : Fin 11 → ZMod 2) ∈
      occupiedPoints fun _ : Fin 1 => some (Pi.single 0 1, Pi.single 0 1) := by
  refine ⟨?_, by decide⟩
  obtain ⟨menu, h⟩ := exists_menu_zmod_two
  exact ⟨menu, exists_isClean_of_isUniversalMenu h _ _⟩

-- Repeated targets: the clean requests at one target have pairwise non-proportional directions.
example {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ℓ g k r : ℕ}
    {menu : Fin r → Fin k → Fin ℓ → K} (h : IsUniversalMenu g menu)
    (lines : Fin g → Option ((Fin ℓ → K) × (Fin ℓ → K))) (u : Fin ℓ → K) :
    ∃ e, ∃ clean : Finset (Fin k), k ≤ 2 * #clean ∧
      ∀ i ∈ clean, ∀ j, j ≠ i → ∀ c : K, c ≠ 0 → menu e i ≠ c • menu e j := by
  obtain ⟨e, clean, hcard, hclean⟩ := h.2 lines fun _ => u
  exact ⟨e, clean, hcard, fun i hi j hji => disjoint_puncturedLine_iff.mp ((hclean i hi).2 j hji)⟩

end CslibFrontierTests.MassProduction.Menu

namespace CslibFrontierTests.MassProduction.Scheduler

open Cslib Cslib.BitString Cslib.LineCode Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Circuits.Boolean.MassProduction

/-! ### Zero requests -/

-- With no requests every circuit is a scheduler.
example {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ℓ b s : ℕ}
    (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (c : Circuit signature (0 * (ℓ * b)) (0 * (s * (ℓ * b)))) : IsScheduler bits scalar c :=
  fun _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    funext fun q => (Fin.cast (Nat.zero_mul _) q).elim0⟩

/-! ### A concrete field -/

/-- The bit of an element of `ZMod 2`. -/
def bits : ZMod 2 ≃+ BitString 1 where
  toFun z _ := decide (z = 1)
  invFun x := if x 0 then 1 else 0
  left_inv := by decide
  right_inv x := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    cases h : x 0 <;> simp [h]
  map_add' := by decide

/-- The single nonzero scalar of `ZMod 2`. -/
def scalar : Fin 1 ≃ {c : ZMod 2 // c ≠ 0} where
  toFun _ := ⟨1, by decide⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv := by
    rintro ⟨c, hc⟩
    apply Subtype.ext
    revert c
    decide

/-- The two unit directions of `(ZMod 2) ^ 2`, one menu entry each. -/
def menu : Fin 2 → Fin 1 → Fin 2 → ZMod 2 := fun e _ => Pi.single e 1

-- Over `ZMod 2` a punctured line is a single point.
theorem puncturedLine_eq (u v : Fin 2 → ZMod 2) : puncturedLine u v = {u + v} := by
  rw [puncturedLine, show (Finset.univ : Finset (ZMod 2)).erase 0 = {1} by decide,
    Finset.image_singleton, one_smul]

-- One occupied line covers at most one point.
theorem eq_of_mem_occupiedPoints {lines : Fin 1 → Option ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2))}
    {w w' : Fin 2 → ZMod 2} (hw : w ∈ occupiedPoints lines) (hw' : w' ∈ occupiedPoints lines) :
    w = w' := by
  simp only [occupiedPoints, Finset.mem_biUnion, Finset.mem_univ, true_and] at hw hw'
  obtain ⟨i, hi⟩ := hw
  obtain ⟨i', hi'⟩ := hw'
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim i' 0
  cases h : lines 0 with
  | none => simp [h] at hi
  | some line =>
    simp only [h, Option.elim_some, puncturedLine_eq, Finset.mem_singleton] at hi hi'
    rw [hi, hi']

-- For one request and one occupied line, one of the two unit directions is clean.
theorem isUniversalMenu_menu : IsUniversalMenu 1 menu := by
  refine ⟨by decide, fun lines targets => ?_⟩
  have hclean (e : Fin 2) (he : targets 0 + menu e 0 ∉ occupiedPoints lines) :
      ∃ e, ∃ clean : Finset (Fin 1), 1 ≤ 2 * clean.card ∧
        ∀ i ∈ clean, IsClean (occupiedPoints lines) targets (menu e) i :=
    ⟨e, Finset.univ, by decide, fun i _ => by
      obtain rfl := Subsingleton.elim i 0
      refine ⟨?_, fun j hj => absurd (Subsingleton.elim j 0) hj⟩
      rw [puncturedLine_eq, Finset.disjoint_singleton_left]
      exact he⟩
  by_cases h : targets 0 + menu 0 0 ∈ occupiedPoints lines
  · refine hclean 1 fun h' => ?_
    have := add_left_cancel (eq_of_mem_occupiedPoints h h')
    exact absurd this (by decide)
  · exact hclean 0 h

-- The menu hypothesis of the scheduler theorem holds for one request.
theorem hmenu : ∀ k, 0 < k → k ≤ 2 ^ 0 → ∃ r, k * r ≤ 2 ^ 0 * (2 + 3 * (2 * 1)) + 2 * k ∧
    ∃ menu : Fin r → Fin k → Fin 2 → ZMod 2, IsUniversalMenu (2 ^ 0) menu := by
  intro k hk hk'
  obtain rfl : k = 1 := by simp at hk'; lia
  exact ⟨2, by decide, menu, isUniversalMenu_menu⟩

-- The hypothesis-to-conclusion chain: a scheduler for one request over `ZMod 2`.
example : ∃ c : Circuit signature (2 ^ 0 * (2 * 1)) (2 ^ 0 * (1 * (2 * 1))),
    IsScheduler bits scalar c ∧ c.size ≤ schedulerBound 0 2 1 1 :=
  exists_isScheduler bits scalar hmenu

example : schedulerBound 0 2 1 1 = 1073741824 := by decide

/-! ### Repeated targets -/

-- Two requests at the same point are served by disjoint lines through it.
example : Disjoint (puncturedLine (0 : Fin 2 → ZMod 2) (menu 0 0))
    (puncturedLine (0 : Fin 2 → ZMod 2) (menu 1 0)) := by
  rw [puncturedLine_eq, puncturedLine_eq, Finset.disjoint_singleton]
  decide

-- The scheduler accepts repeated targets: for two requests at one point, every scheduler lists
-- disjoint lines through it with nonzero directions.
example {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ℓ b s : ℕ}
    (bits : K ≃+ BitString b) (scalar : Fin s ≃ {c : K // c ≠ 0})
    (c : Circuit signature (2 * (ℓ * b)) (2 * (s * (ℓ * b)))) (hc : IsScheduler bits scalar c)
    (u : Fin ℓ → K) : ∃ v w : Fin ℓ → K, v ≠ 0 ∧ w ≠ 0 ∧
      Disjoint (puncturedLine u v) (puncturedLine u w) := by
  obtain ⟨directions, hne, hdisj, -⟩ := hc fun _ => u
  exact ⟨directions 0, directions 1, hne 0, hne 1, hdisj 0 1 (by decide)⟩

-- In a phase, clean flags are exactly `IsClean`, for any targets, repeated or not.
example {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ℓ b s D p a r : ℕ}
    (hk : a + BitonicSort.arity p = 2 ^ D) (bits : K ≃+ BitString b)
    (scalar : Fin s ≃ {c : K // c ≠ 0}) (menu : Fin r → Fin (BitonicSort.arity p) → Fin ℓ → K)
    (hmenu : ∀ e i, menu e i ≠ 0) {targets : Fin (2 ^ D) → Fin ℓ → K}
    {x : BitString (2 ^ D * Scheduler.width D (ℓ * b) s)}
    (hx : Scheduler.Good bits scalar targets a x) (e : Fin r) (i : Fin (BitonicSort.arity p)) :
    ∃ T dirs : Fin (2 ^ D) → Fin ℓ → K,
      (Scheduler.clean hk bits scalar menu x e i = true ↔
        IsClean (occupiedPoints (Scheduler.acceptedLines a T dirs))
          (fun i => T (Scheduler.pending hk i)) (menu e) i) := by
  obtain ⟨π, dirs, -, htarget, hline, -⟩ := hx
  exact ⟨_, dirs, Scheduler.clean_iff bits scalar menu htarget hline hmenu e i⟩

end CslibFrontierTests.MassProduction.Scheduler
