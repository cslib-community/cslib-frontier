/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Probability.Fooling.Sandwiching
import CslibFrontier.Computability.Circuit.Boolean.Braverman.Fooling
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.ParityCorrelation
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Foundations.Combinatorics.Hypergeometric
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Multi-switching lemma, optimal-exponent `AC⁰` parity correlation, and linear-exponent fooling

This module formalizes Håstad's multi-switching lemma (J. Håstad, *On the correlation of parity and
small-depth circuits*, 2014) and its consequences for `AC⁰` parity correlation, Fourier tails
[Tal2017], and `k`-wise independent fooling and sandwiching [Braverman2010].

1. **Multi-shallow families and whole-term `8k`-alphabet multi-switching** (`MultiShallow`,
   `card_filter_not_multiShallow_le`): a restriction `ρ` makes a family `Fs : Fin M → BitString n →
   Bool` `(D, m)`-multi-shallow when a common decision tree `T` of depth at most `D` extends `ρ` on
   every input to a leaf restriction under which every `Fs i` is `m`-shallow. For `M` width-`k`
   DNFs (with variable-nodup terms) and `(32 * k + 1) * ℓ ≤ #ρ₀.free`, `a`-round whole-term
   encoding (in the encoding style of [Razborov1995]) over an alphabet of size `8 * k` shows that
   at most a `2 * M ^ a / (2 ^ m) ^ a` fraction of `ρ₀.extensions ℓ` fail to be
   `(a * (m + k - 1), m)`-multi-shallow.
2. **Optimal-exponent `AC⁰` parity correlation and Tal Fourier tail**
   (`abs_expect_signVal_mul_parity_le_hastad2014`, `sum_fourierCoeff_sq_le_tal`): for circuits of
   AND/OR depth (`Circuit.depthWith andOrCost`, negations free) at most `d ≥ 1`, iterating `d - 1`
   multi-switching stages (union-bounding over the at most `2 ^ D_{j-1}` leaves of the common tree
   partitioned by the leaf-compatible free intersection) followed by one single-gate top switching
   stage [Hastad1986] yields `|𝔼[signVal (C x) * signVal (parity n x)]| ≤ d / 2 ^ r` under
   `68 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * (r + 2 * max 1 (Nat.clog 2 M)) ≤ n`, and
   `∑_{|U| > t} f̂(U)² ≤ 2 * d / 2 ^ r` under
   `272 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * (r + 2 * max 1 (Nat.clog 2 M)) ≤ t + 1`
   [Tal2017], [LinialMansourNisan1993]. The explicit numerical constants (`32 * k + 1`, `68`,
   `272`, `340`) are our own formalization bounds rather than the tightest literature constants.
3. **Linear-depth-exponent Braverman fooling and sandwiching**
   (`fools_ac0_of_isKWiseIndependent_linearExp`, `isSandwiched_ac0_linearExp`): feeding
   `sum_fourierCoeff_sq_le_tal` into `Braverman.fools_of_isKWiseIndependent_of_tail` lowers the
   `k`-wise independence exponent for `AC⁰` circuits of depth at most `d` (counting negations,
   `Circuit.depth`), size at most `2 ^ q`, and fan-in at most `2 ^ q - 1` (`q ≥ 1`) from quadratic
   to linear in `d`, namely `(65536 * q) ^ (4 * d + 14)` [Braverman2010], [Tal2017] (our own
   explicit exponent and constant); Farkas LP duality (`isSandwiched_iff_forall_fools`) yields the
   matching sandwiching polynomials.

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.MultiShallow`: common-decision-tree shallowness for a family of
  Boolean functions under a restriction.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.card_filter_not_multiShallow_le`: whole-term `8k`-alphabet
  multi-switching lemma.
* `Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_hastad2014`: optimal-exponent
  `AC⁰` parity correlation bound.
* `Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_tal`: Tal's optimal-exponent `AC⁰`
  high-degree Fourier tail bound.
* `Cslib.Circuits.Boolean.Unbounded.fools_ac0_of_isKWiseIndependent_linearExp`: linear-in-`d`
  exponent `k`-wise independent fooling for `AC⁰`.
* `Cslib.Circuits.Boolean.Unbounded.isSandwiched_ac0_linearExp`: linear-in-`d` exponent degree
  sandwiching polynomials for `AC⁰`.

## References

* J. Håstad, *On the correlation of parity and small-depth circuits*, 2014.
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. A. Razborov, *Bounded arithmetic and lower bounds in Boolean complexity*][Razborov1995]
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [M. Braverman, *Polylogarithmic independence fools AC⁰ circuits*][Braverman2010]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL Finset
open scoped BigOperators

variable {n M d q k r t : ℕ}

/-- A restriction `ρ` makes a family `Fs` `(D, m)`-multi-shallow if there is a common decision
tree `T` of depth at most `D` whose leaf restriction `T.eval (ρ.fill x)` extends `ρ`, preserves
`ρ.fill x`, and makes every `Fs i` `m`-shallow. -/
@[expose] def MultiShallow (D m : ℕ) (ρ : PartialAssignment (Fin n))
    (Fs : Fin M → BitString n → Bool) : Prop :=
  ∃ T : DecisionTree (Fin n) (PartialAssignment (Fin n)), T.depth ≤ D ∧
    ∀ x : BitString n, (T.eval (ρ.fill x)).Extends ρ ∧ (T.eval (ρ.fill x)).fill x = ρ.fill x ∧
      ∀ i : Fin M, Shallow m (T.eval (ρ.fill x)) (Fs i)

/-! ### Part 1: Whole-term `8k`-alphabet multi-switching lemma -/

section MultiSwitching

/-- One symbol of the `8k`-alphabet whole-term multi-switching code: position in the current term,
value in the witness input `y`, value in the branch input `x`, and end-of-term marker. -/
private structure MultiSymbol where
  pos : ℕ
  yVal : Bool
  xVal : Bool
  endTerm : Bool
  deriving DecidableEq

/-- The finite alphabet of symbols with position below `k`, of size at most `8 * k`. -/
private def symbolSet (k : ℕ) : Finset MultiSymbol :=
  (range k).biUnion fun p =>
    ({false, true} : Finset Bool).biUnion fun y =>
      ({false, true} : Finset Bool).biUnion fun x =>
        ({false, true} : Finset Bool).image fun e =>
          ⟨p, y, x, e⟩

private theorem mem_symbolSet_of_lt {s : MultiSymbol} (hs : s.pos < k) :
    s ∈ symbolSet k := by
  refine mem_biUnion.2 ⟨s.pos, mem_range.2 hs, ?_⟩
  refine mem_biUnion.2 ⟨s.yVal, by cases s.yVal <;> simp only [mem_insert, mem_singleton,
    true_or, or_true], ?_⟩
  refine mem_biUnion.2 ⟨s.xVal, by cases s.xVal <;> simp only [mem_insert, mem_singleton,
    true_or, or_true], ?_⟩
  refine mem_image.2 ⟨s.endTerm, by cases s.endTerm <;> simp only [mem_insert, mem_singleton,
    true_or, or_true], rfl⟩

private theorem card_symbolSet_le (k : ℕ) : #(symbolSet k) ≤ 8 * k := by
  have hpair : #({false, true} : Finset Bool) = 2 := by decide
  refine card_biUnion_le.trans ?_
  calc ∑ _p ∈ range k, #(({false, true} : Finset Bool).biUnion fun y =>
          ({false, true} : Finset Bool).biUnion fun x =>
            ({false, true} : Finset Bool).image fun e => (⟨_p, y, x, e⟩ : MultiSymbol))
      ≤ ∑ _p ∈ range k, 8 := sum_le_sum fun p _ => by
        refine card_biUnion_le.trans ?_
        calc ∑ _y ∈ ({false, true} : Finset Bool), _
            ≤ ∑ _y ∈ ({false, true} : Finset Bool), 4 := sum_le_sum fun y _ => by
              refine card_biUnion_le.trans ?_
              calc ∑ _x ∈ ({false, true} : Finset Bool), _
                  ≤ ∑ _x ∈ ({false, true} : Finset Bool), 2 := sum_le_sum fun x _ =>
                    card_image_le.trans (by rw [hpair])
                _ = 4 := by rw [sum_const, hpair, smul_eq_mul]
          _ = 8 := by rw [sum_const, hpair, smul_eq_mul]
    _ = 8 * k := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

private theorem term_satisfying_of_mem {t : Term (Fin n)} (ht : (t.map Prod.fst).Nodup)
    {v : Fin n} {b : Bool} (hl : (v, b) ∈ t) : t.satisfying v = b := by
  induction t with
  | nil => simp only [List.not_mem_nil] at hl
  | cons a t ih =>
    rcases a with ⟨w, c⟩
    obtain ⟨hat, ht'⟩ := List.nodup_cons.1 ht
    rcases List.mem_cons.1 hl with heq | hl'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [Term.satisfying, List.lookup_cons_self, Option.getD_some]
    · have hne : w ≠ v := fun h => hat (List.mem_map.2 ⟨(v, b), hl', h.symm⟩)
      simpa only [Term.satisfying, List.lookup_cons, beq_eq_false_iff_ne.2 hne.symm] using
        ih ht' hl'

private theorem firstTerm_assign_satisfying_whole {F : DNF (Fin n)}
    {σ θ : PartialAssignment (Fin n)} {t : Term (Fin n)}
    (hnd : ∀ c ∈ F, (c.map Prod.fst).Nodup) (ht : F.firstTerm σ = some t) (hext : θ.Extends σ) :
    F.firstTerm (θ.assign (F.queried σ).toFinset t.satisfying) = some t := by
  have hext' : (θ.assign (F.queried σ).toFinset t.satisfying).Extends σ := fun i b hi => by
    have hiq : i ∉ (F.queried σ).toFinset := fun h => by
      have hnone := DNF.free_of_mem_queried (List.mem_toFinset.1 h)
      rw [hnone] at hi
      cases hi
    rw [PartialAssignment.assign_of_notMem hiq]
    exact hext i b hi
  have hnotfal : ¬ t.FalsifiedBy (θ.assign (F.queried σ).toFinset t.satisfying) := by
    rintro ⟨⟨v, b⟩, hl, hθ⟩
    have htf : ¬ t.FalsifiedBy σ := by
      have hsome := List.find?_some ht
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hsome
    by_cases hmem : v ∈ (F.queried σ).toFinset
    · rw [PartialAssignment.assign_of_mem hmem,
        term_satisfying_of_mem (hnd t (List.mem_of_find?_eq_some ht)) hl] at hθ
      have hne := Option.some.inj hθ
      cases b <;> cases hne
    · rw [PartialAssignment.assign_of_notMem hmem] at hθ
      cases hσv : σ v with
      | none =>
        have hq : v ∈ F.queried σ := by
          simp only [DNF.queried, ht, Option.map_some, Option.getD_some]
          exact Term.mem_freeVars.2 ⟨b, hl, hσv⟩
        exact hmem (List.mem_toFinset.2 hq)
      | some c =>
        have hc : θ v = some c := hext v c hσv
        rw [hc] at hθ
        exact htf ⟨(v, b), hl, hθ ▸ hσv⟩
  rw [DNF.firstTerm, List.find?_eq_some_iff_append] at ht ⊢
  obtain ⟨_, as, bs, rfl, has⟩ := ht
  refine ⟨by simp only [hnotfal, decide_false, Bool.not_false], as, bs, rfl, fun a ha => ?_⟩
  have haσ : a.FalsifiedBy σ := by
    simpa only [Bool.not_not, decide_eq_true_eq] using has a ha
  simp only [haσ.mono hext', decide_true, Bool.not_true, Bool.not_false]

/-- Whole-term code for one queried term `t` along witness `y` and branch `x`. -/
private def stageCode8 (t : Term (Fin n)) (y x : BitString n) : List (Fin n) → List MultiSymbol
  | [] => []
  | v :: W => ⟨(t.map Prod.fst).idxOf v, y v, x v, W.isEmpty⟩ :: stageCode8 t y x W

private theorem length_stageCode8 (t : Term (Fin n)) (y x : BitString n) (W : List (Fin n)) :
    (stageCode8 t y x W).length = W.length := by
  induction W with
  | nil => rfl
  | cons _ _ ih => simp only [stageCode8, List.length_cons, ih]

private theorem pos_lt_of_mem_stageCode8 {t : Term (Fin n)} {y x : BitString n} {W : List (Fin n)}
    (hW : ∀ v ∈ W, v ∈ t.map Prod.fst) {e : MultiSymbol} (he : e ∈ stageCode8 t y x W) :
    e.pos < t.length := by
  induction W with
  | nil => simp only [stageCode8, List.not_mem_nil] at he
  | cons v W ih =>
    rcases List.mem_cons.1 he with rfl | he'
    · simpa only [List.length_map] using List.idxOf_lt_length_iff.2 (hW v List.mem_cons_self)
    · exact ih (fun w hw => hW w (List.mem_cons_of_mem _ hw)) he'

/-- Variables queried by whole-term canonical evaluation of `F` on `y` from `σ` until at least `q`
variables have been queried (or `F` becomes constant). -/
private def termList (F : DNF (Fin n)) (q : ℕ) (σ : PartialAssignment (Fin n))
    (y : BitString n) : List (Fin n) :=
  if q = 0 then []
  else if h : F.queried σ = [] then []
  else
    have := DNF.card_free_assign_lt h y
    F.queried σ ++ termList F (q - (F.queried σ).length) (σ.assign (F.queried σ).toFinset y) y
termination_by #σ.free
decreasing_by exact this

private theorem termList_zero (F : DNF (Fin n)) (σ : PartialAssignment (Fin n)) (y : BitString n) :
    termList F 0 σ y = [] := by
  rw [termList, ite_eq_left rfl]

private theorem termList_of_queried_eq_nil {F : DNF (Fin n)} {σ : PartialAssignment (Fin n)}
    (h : F.queried σ = []) (q : ℕ) (y : BitString n) :
    termList F q σ y = [] := by
  rw [termList]
  split_ifs
  · rfl
  · rfl

private theorem termList_step {F : DNF (Fin n)} {σ : PartialAssignment (Fin n)} {q : ℕ}
    (hq : q ≠ 0) (h : F.queried σ ≠ []) (y : BitString n) :
    termList F q σ y =
      F.queried σ ++
        termList F (q - (F.queried σ).length) (σ.assign (F.queried σ).toFinset y) y := by
  rw [termList, ite_eq_right hq, dite_eq_right h]

private theorem length_termList_ge {F : DNF (Fin n)} {σ : PartialAssignment (Fin n)} {q : ℕ}
    {y : BitString n} (hpath : q ≤ F.pathLength σ y) :
    q ≤ (termList F q σ y).length := by
  by_cases hq : q = 0
  · subst hq; exact Nat.zero_le _
  by_cases h : F.queried σ = []
  · rw [DNF.pathLength_of_queried_eq_nil h] at hpath
    omega
  rw [termList_step hq h, List.length_append]
  rw [DNF.pathLength_of_queried_ne_nil h] at hpath
  have ih := length_termList_ge (F := F) (σ := σ.assign (F.queried σ).toFinset y)
    (q := q - (F.queried σ).length) (y := y) (by omega)
  omega
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

private theorem length_queried_le {F : DNF (Fin n)} (hlen : ∀ c ∈ F, c.length ≤ k)
    (σ : PartialAssignment (Fin n)) : (F.queried σ).length ≤ k := by
  unfold DNF.queried
  cases ht : F.firstTerm σ with
  | none => simp only [Option.map_none, Option.getD_none, List.length_nil, Nat.zero_le]
  | some t =>
    simp only [Option.map_some, Option.getD_some, Term.freeVars, List.length_map]
    exact (List.length_filter_le _ _).trans (hlen t (List.mem_of_find?_eq_some ht))

private theorem length_termList_le {F : DNF (Fin n)} (hlen : ∀ c ∈ F, c.length ≤ k) (hk : 1 ≤ k)
    {q : ℕ} (hq : 1 ≤ q) (σ : PartialAssignment (Fin n)) (y : BitString n) :
    (termList F q σ y).length ≤ q + k - 1 := by
  by_cases h : F.queried σ = []
  · rw [termList_of_queried_eq_nil h]; exact Nat.zero_le _
  rw [termList_step (by omega) h, List.length_append]
  have hVk : (F.queried σ).length ≤ k := length_queried_le hlen σ
  by_cases hle : q ≤ (F.queried σ).length
  · rw [Nat.sub_eq_zero_of_le hle, termList_zero, List.length_nil, add_zero]
    omega
  · have ih := length_termList_le hlen hk (q := q - (F.queried σ).length) (by omega)
      (σ.assign (F.queried σ).toFinset y) y
    omega
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

private theorem toFinset_termList_subset_free (F : DNF (Fin n)) (q : ℕ)
    (σ : PartialAssignment (Fin n)) (y : BitString n) :
    (termList F q σ y).toFinset ⊆ σ.free := by
  by_cases hq : q = 0
  · subst hq; rw [termList_zero, List.toFinset_nil]; exact empty_subset _
  by_cases h : F.queried σ = []
  · rw [termList_of_queried_eq_nil h, List.toFinset_nil]; exact empty_subset _
  rw [termList_step hq h, List.toFinset_append]
  refine union_subset DNF.toFinset_queried_subset_free ?_
  exact (toFinset_termList_subset_free F (q - (F.queried σ).length)
    (σ.assign (F.queried σ).toFinset y) y).trans
    (by rw [PartialAssignment.free_assign]; exact sdiff_subset)
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

private theorem nodup_termList {F : DNF (Fin n)} (hnd : ∀ c ∈ F, (c.map Prod.fst).Nodup) (q : ℕ)
    (σ : PartialAssignment (Fin n)) (y : BitString n) : (termList F q σ y).Nodup := by
  by_cases hq : q = 0
  · subst hq; rw [termList_zero]; exact List.nodup_nil
  by_cases h : F.queried σ = []
  · rw [termList_of_queried_eq_nil h]; exact List.nodup_nil
  rw [termList_step hq h, List.nodup_append]
  refine ⟨DNF.nodup_queried hnd, nodup_termList hnd _ _ y, fun v hv₁ w hw₂ hvw => ?_⟩
  subst hvw
  have hmem := toFinset_termList_subset_free F _ (σ.assign (F.queried σ).toFinset y) y
    (List.mem_toFinset.2 hw₂)
  rw [PartialAssignment.free_assign] at hmem
  exact (mem_sdiff.1 hmem).2 (List.mem_toFinset.2 hv₁)
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

/-- Overwrite each queried term's variables in `θ` with their term-satisfying values. -/
private def roundAssign (F : DNF (Fin n)) (q : ℕ) (σ : PartialAssignment (Fin n))
    (y : BitString n) (θ : PartialAssignment (Fin n)) : PartialAssignment (Fin n) :=
  if q = 0 then θ
  else if h : F.queried σ = [] then θ
  else
    have := DNF.card_free_assign_lt h y
    (roundAssign F (q - (F.queried σ).length) (σ.assign (F.queried σ).toFinset y) y θ).assign
      (F.queried σ).toFinset ((F.firstTerm σ).getD []).satisfying
termination_by #σ.free
decreasing_by exact this

/-- The `8k`-alphabet code of one whole-term round. -/
private def roundCode (F : DNF (Fin n)) (q : ℕ) (σ : PartialAssignment (Fin n))
    (y x : BitString n) : List MultiSymbol :=
  if q = 0 then []
  else if h : F.queried σ = [] then []
  else
    have := DNF.card_free_assign_lt h y
    stageCode8 ((F.firstTerm σ).getD []) y x (F.queried σ) ++
      roundCode F (q - (F.queried σ).length) (σ.assign (F.queried σ).toFinset y) y x
termination_by #σ.free
decreasing_by exact this

private theorem roundAssign_zero (F : DNF (Fin n)) (σ : PartialAssignment (Fin n))
    (y : BitString n) (θ : PartialAssignment (Fin n)) :
    roundAssign F 0 σ y θ = θ := by
  rw [roundAssign, ite_eq_left rfl]

private theorem roundAssign_step {F : DNF (Fin n)} {σ : PartialAssignment (Fin n)} {q : ℕ}
    (hq : q ≠ 0) (h : F.queried σ ≠ []) (y : BitString n) (θ : PartialAssignment (Fin n)) :
    roundAssign F q σ y θ =
      (roundAssign F (q - (F.queried σ).length) (σ.assign (F.queried σ).toFinset y) y θ).assign
        (F.queried σ).toFinset ((F.firstTerm σ).getD []).satisfying := by
  rw [roundAssign, ite_eq_right hq, dite_eq_right h]

private theorem roundCode_zero (F : DNF (Fin n)) (σ : PartialAssignment (Fin n))
    (y x : BitString n) : roundCode F 0 σ y x = [] := by
  rw [roundCode, ite_eq_left rfl]

private theorem roundCode_step {F : DNF (Fin n)} {σ : PartialAssignment (Fin n)} {q : ℕ}
    (hq : q ≠ 0) (h : F.queried σ ≠ []) (y x : BitString n) :
    roundCode F q σ y x =
      stageCode8 ((F.firstTerm σ).getD []) y x (F.queried σ) ++
        roundCode F (q - (F.queried σ).length) (σ.assign (F.queried σ).toFinset y) y x := by
  rw [roundCode, ite_eq_right hq, dite_eq_right h]

private theorem length_roundCode (F : DNF (Fin n)) (q : ℕ) (σ : PartialAssignment (Fin n))
    (y x : BitString n) : (roundCode F q σ y x).length = (termList F q σ y).length := by
  by_cases hq : q = 0
  · subst hq; rw [roundCode_zero, termList_zero]
    rfl
  by_cases h : F.queried σ = []
  · rw [roundCode, ite_eq_right hq, dite_eq_left h, termList_of_queried_eq_nil h]
    rfl
  rw [roundCode_step hq h, termList_step hq h, List.length_append, List.length_append,
    length_stageCode8, length_roundCode]
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

private theorem pos_lt_of_mem_roundCode {F : DNF (Fin n)} (hlen : ∀ c ∈ F, c.length ≤ k) (q : ℕ)
    (σ : PartialAssignment (Fin n)) (y x : BitString n) {e : MultiSymbol}
    (he : e ∈ roundCode F q σ y x) : e.pos < k := by
  by_cases hq : q = 0
  · subst hq; rw [roundCode_zero] at he; cases he
  by_cases h : F.queried σ = []
  · rw [roundCode, ite_eq_right hq, dite_eq_left h] at he; cases he
  rw [roundCode_step hq h] at he
  rcases List.mem_append.1 he with he₁ | he₂
  · cases ht : F.firstTerm σ with
    | none =>
      exfalso
      apply h
      simp only [DNF.queried, ht, Option.map_none, Option.getD_none]
    | some t =>
      rw [ht, Option.getD_some] at he₁
      have htV : ∀ v ∈ F.queried σ, v ∈ t.map Prod.fst := fun v hv => by
        simp only [DNF.queried, ht, Option.map_some, Option.getD_some] at hv
        obtain ⟨b, hb, -⟩ := Term.mem_freeVars.1 hv
        exact List.mem_map.2 ⟨(v, b), hb, rfl⟩
      exact (pos_lt_of_mem_stageCode8 htV he₁).trans_le (hlen t (List.mem_of_find?_eq_some ht))
  · exact pos_lt_of_mem_roundCode hlen _ _ y x he₂
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

private theorem roundAssign_of_notMem_free (F : DNF (Fin n)) (q : ℕ)
    (σ : PartialAssignment (Fin n)) (y : BitString n) (θ : PartialAssignment (Fin n))
    {i : Fin n} (hi : i ∉ σ.free) : roundAssign F q σ y θ i = θ i := by
  by_cases hq : q = 0
  · subst hq; rw [roundAssign_zero]
  by_cases h : F.queried σ = []
  · rw [roundAssign, ite_eq_right hq, dite_eq_left h]
  have hiq : i ∉ (F.queried σ).toFinset := fun hmem => hi (DNF.toFinset_queried_subset_free hmem)
  have hi' : i ∉ (σ.assign (F.queried σ).toFinset y).free := by
    rw [PartialAssignment.free_assign]
    exact fun hmem => hi (mem_sdiff.1 hmem).1
  rw [roundAssign_step hq h, PartialAssignment.assign_of_notMem hiq,
    roundAssign_of_notMem_free F _ _ y θ hi']
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

private theorem roundAssign_extends (F : DNF (Fin n)) (q : ℕ) (σ : PartialAssignment (Fin n))
    (y : BitString n) {θ : PartialAssignment (Fin n)} (hθ : θ.Extends σ) :
    (roundAssign F q σ y θ).Extends σ := fun i b hi => by
  have hnf : i ∉ σ.free := by
    simp only [PartialAssignment.mem_free, hi, reduceCtorEq, not_false_eq_true]
  rw [roundAssign_of_notMem_free F q σ y θ hnf]
  exact hθ i b hi

private theorem assign_comm_of_disjoint (θ : PartialAssignment (Fin n)) {A B : Finset (Fin n)}
    (hd : Disjoint A B) (a b : BitString n) :
    (θ.assign A a).assign B b = (θ.assign B b).assign A a := by
  funext i
  by_cases hiA : i ∈ A
  · have hiB : i ∉ B := disjoint_left.1 hd hiA
    simp only [PartialAssignment.assign_of_mem hiA, PartialAssignment.assign_of_notMem hiB]
  · by_cases hiB : i ∈ B
    · simp only [PartialAssignment.assign_of_mem hiB, PartialAssignment.assign_of_notMem hiA]
    · simp only [PartialAssignment.assign_of_notMem hiA, PartialAssignment.assign_of_notMem hiB]

private theorem roundAssign_assign_of_disjoint (F : DNF (Fin n)) (q : ℕ)
    (σ : PartialAssignment (Fin n)) (y : BitString n) (θ : PartialAssignment (Fin n))
    {V : Finset (Fin n)} (hV : Disjoint V σ.free) (a : BitString n) :
    roundAssign F q σ y (θ.assign V a) = (roundAssign F q σ y θ).assign V a := by
  by_cases hq : q = 0
  · subst hq; rw [roundAssign_zero, roundAssign_zero]
  by_cases h : F.queried σ = []
  · rw [roundAssign, ite_eq_right hq, dite_eq_left h, roundAssign, ite_eq_right hq, dite_eq_left h]
  have hV' : Disjoint V (σ.assign (F.queried σ).toFinset y).free := by
    rw [PartialAssignment.free_assign]
    exact hV.mono_right sdiff_subset
  have hVq : Disjoint V (F.queried σ).toFinset := hV.mono_right DNF.toFinset_queried_subset_free
  rw [roundAssign_step hq h, roundAssign_step hq h,
    roundAssign_assign_of_disjoint F _ _ y θ hV' a,
    assign_comm_of_disjoint _ hVq]
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

private theorem free_roundAssign_of_disjoint (F : DNF (Fin n)) (q : ℕ)
    (σ : PartialAssignment (Fin n)) (y : BitString n) {θ : PartialAssignment (Fin n)}
    (hd : Disjoint (termList F q σ y).toFinset θ.free) :
    (roundAssign F q σ y θ).free = θ.free := by
  by_cases hq : q = 0
  · subst hq; rw [roundAssign_zero]
  by_cases h : F.queried σ = []
  · rw [roundAssign, ite_eq_right hq, dite_eq_left h]
  rw [termList_step hq h, List.toFinset_append, disjoint_union_left] at hd
  rw [roundAssign_step hq h, PartialAssignment.free_assign,
    free_roundAssign_of_disjoint F _ _ y hd.2, sdiff_eq_self_of_disjoint hd.1.symm]
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt h y

/-- Output of decoding one whole-term round. -/
private structure DecodeState (n : ℕ) where
  θx : PartialAssignment (Fin n)
  queried : Finset (Fin n)
  rest : List MultiSymbol

/-- Decode one whole-term round of `F` with threshold `m`, replaying `θy` along the witness path
and `θx` along the branch input. -/
private def roundDecodeAux (F : DNF (Fin n)) (m : ℕ) :
    Option (Term (Fin n)) → ℕ → PartialAssignment (Fin n) → PartialAssignment (Fin n) →
      Finset (Fin n) → List MultiSymbol → DecodeState n
  | _, _, _, θx, Q, [] => ⟨θx, Q, []⟩
  | cur, cnt, θy, θx, Q, sym :: rest =>
    let t := cur.getD ((F.firstTerm θy).getD [])
    match (t.map Prod.fst)[sym.pos]? with
    | none => ⟨θx, Q, rest⟩
    | some v =>
      let θy' := Function.update θy v (some sym.yVal)
      let θx' := Function.update θx v (some sym.xVal)
      let Q' := insert v Q
      let cnt' := cnt + 1
      if sym.endTerm then
        if m ≤ cnt' then ⟨θx', Q', rest⟩
        else roundDecodeAux F m none cnt' θy' θx' Q' rest
      else
        roundDecodeAux F m (some t) cnt' θy' θx' Q' rest

private theorem roundDecodeAux_stageCode8 {F : DNF (Fin n)} {m : ℕ} {t : Term (Fin n)}
    {W : List (Fin n)} (hW : ∀ v ∈ W, v ∈ t.map Prod.fst) (hne : W ≠ []) (y x : BitString n)
    (cnt : ℕ) (θy θx : PartialAssignment (Fin n)) (Q : Finset (Fin n)) (rest : List MultiSymbol) :
    roundDecodeAux F m (some t) cnt θy θx Q (stageCode8 t y x W ++ rest) =
      if m ≤ cnt + W.length then
        ⟨θx.assign W.toFinset x, Q ∪ W.toFinset, rest⟩
      else
        roundDecodeAux F m none (cnt + W.length)
          (θy.assign W.toFinset y) (θx.assign W.toFinset x) (Q ∪ W.toFinset) rest := by
  induction W generalizing cnt θy θx Q with
  | nil => exact absurd rfl hne
  | cons v W ih =>
    have hv := List.getElem?_idxOf (hW v List.mem_cons_self)
    have hass (z : BitString n) (θ : PartialAssignment (Fin n)) (L : List (Fin n)) :
        PartialAssignment.assign (Function.update θ v (some (z v))) L.toFinset z =
          θ.assign (v :: L).toFinset z := by
      funext i
      by_cases hi : i ∈ L.toFinset
      · have hiv : i ∈ (v :: L).toFinset := by
          rw [List.toFinset_cons]; exact mem_insert_of_mem hi
        simp only [PartialAssignment.assign_of_mem hi, PartialAssignment.assign_of_mem hiv]
      · rcases eq_or_ne i v with rfl | hne'
        · have hiv : i ∈ (i :: L).toFinset := by
            rw [List.toFinset_cons]; exact mem_insert_self i _
          simp only [PartialAssignment.assign_of_notMem hi, Function.update_self,
            PartialAssignment.assign_of_mem hiv]
        · have hiv : i ∉ (v :: L).toFinset := by
            rw [List.toFinset_cons, mem_insert]; exact not_or.2 ⟨hne', hi⟩
          simp only [PartialAssignment.assign_of_notMem hi, Function.update_of_ne hne',
            PartialAssignment.assign_of_notMem hiv]
    have hset (L : List (Fin n)) : insert v Q ∪ L.toFinset = Q ∪ (v :: L).toFinset := by
      rw [List.toFinset_cons, union_insert, insert_union]
    cases W with
    | nil =>
      rw [stageCode8, stageCode8, List.cons_append, List.nil_append, roundDecodeAux]
      simp only [Option.getD_some, hv, List.isEmpty_nil, ↓reduceIte, List.length_singleton]
      have h1 : Function.update θx v (some (x v)) = θx.assign [v].toFinset x := by
        have h := hass x θx []
        rw [List.toFinset_nil, PartialAssignment.assign, piecewise_empty] at h
        exact h
      have h2 : Function.update θy v (some (y v)) = θy.assign [v].toFinset y := by
        have h := hass y θy []
        rw [List.toFinset_nil, PartialAssignment.assign, piecewise_empty] at h
        exact h
      have h3 : insert v Q = Q ∪ [v].toFinset := by
        simpa only [List.toFinset_nil, union_empty] using hset []
      rw [h1, h2, h3]
    | cons w W =>
      rw [stageCode8, List.cons_append, roundDecodeAux]
      simp only [Option.getD_some, hv, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (fun u hu => hW u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil w W)
        (cnt + 1) (Function.update θy v (some (y v))) (Function.update θx v (some (x v)))
        (insert v Q)
      rw [hrec, hass y θy (w :: W), hass x θx (w :: W), hset (w :: W)]
      have hlen : cnt + 1 + (w :: W).length = cnt + (v :: w :: W).length := by
        simp only [List.length_cons]; omega
      rw [hlen]

private theorem roundDecodeAux_none {F : DNF (Fin n)} {m cnt : ℕ}
    {θy θx : PartialAssignment (Fin n)} {Q : Finset (Fin n)} {code : List MultiSymbol}
    (hc : code ≠ []) :
    roundDecodeAux F m none cnt θy θx Q code =
      roundDecodeAux F m (some ((F.firstTerm θy).getD [])) cnt θy θx Q code := by
  obtain ⟨sym, rest, rfl⟩ := List.exists_cons_of_ne_nil hc
  simp only [roundDecodeAux, Option.getD_none, Option.getD_some]

private theorem roundDecodeAux_roundCode {F : DNF (Fin n)}
    (hnd : ∀ c ∈ F, (c.map Prod.fst).Nodup) {m q cnt : ℕ} (hq : 1 ≤ q) (hcm : cnt + q = m)
    {σ θy θx : PartialAssignment (Fin n)} {y x : BitString n} (hpath : q ≤ F.pathLength σ y)
    (hext : θy.Extends σ) (Q : Finset (Fin n)) (rest : List MultiSymbol) :
    roundDecodeAux F m none cnt (roundAssign F q σ y θy) (roundAssign F q σ y θx) Q
        (roundCode F q σ y x ++ rest) =
      ⟨θx.assign (termList F q σ y).toFinset x, Q ∪ (termList F q σ y).toFinset, rest⟩ := by
  have hqne : q ≠ 0 := by omega
  have hne : F.queried σ ≠ [] := by
    intro h0
    rw [DNF.pathLength_of_queried_eq_nil h0] at hpath
    omega
  cases ht : F.firstTerm σ with
  | none =>
    simp only [DNF.queried, ht, Option.map_none, Option.getD_none] at hne
    exact absurd rfl hne
  | some t =>
    set V := F.queried σ
    set σ' := σ.assign V.toFinset y
    have hVsub : V.toFinset ⊆ σ.free := DNF.toFinset_queried_subset_free
    have hVmem : ∀ v ∈ V, v ∈ t.map Prod.fst := fun v hv => by
      simp only [V, DNF.queried, ht, Option.map_some, Option.getD_some] at hv
      obtain ⟨b, hb, -⟩ := Term.mem_freeVars.1 hv
      exact List.mem_map.2 ⟨(v, b), hb, rfl⟩
    have hcode_ne : stageCode8 t y x V ++ roundCode F (q - V.length) σ' y x ++ rest ≠ [] := by
      intro h0
      have hlen : (stageCode8 t y x V).length = 0 := by
        have := congrArg List.length h0
        simp only [List.length_append, List.length_nil] at this
        omega
      rw [length_stageCode8] at hlen
      exact hne (List.eq_nil_of_length_eq_zero hlen)
    rw [roundCode_step hqne hne, roundAssign_step hqne hne, roundAssign_step hqne hne,
      termList_step hqne hne, ht, Option.getD_some]
    rw [List.append_assoc]
    rw [roundDecodeAux_none (by simpa only [List.append_assoc] using hcode_ne)]
    have hext_rest : (roundAssign F (q - V.length) σ' y θy).Extends σ := fun i b hi => by
      have hnf : i ∉ σ'.free := by
        rw [PartialAssignment.free_assign]
        intro hmem
        have hnone := PartialAssignment.mem_free.1 (mem_sdiff.1 hmem).1
        rw [hnone] at hi
        cases hi
      rw [roundAssign_of_notMem_free F _ σ' y θy hnf]
      exact hext i b hi
    have hfirst : F.firstTerm ((roundAssign F (q - V.length) σ' y θy).assign V.toFinset
        t.satisfying) = some t :=
      firstTerm_assign_satisfying_whole hnd ht hext_rest
    rw [hfirst, Option.getD_some, roundDecodeAux_stageCode8 hVmem hne]
    have hdisj : Disjoint V.toFinset σ'.free := by
      rw [PartialAssignment.free_assign]
      exact disjoint_sdiff_self_right
    have hassign_y :
        ((roundAssign F (q - V.length) σ' y θy).assign V.toFinset t.satisfying).assign
          V.toFinset y = roundAssign F (q - V.length) σ' y (θy.assign V.toFinset y) := by
      rw [PartialAssignment.assign_assign, roundAssign_assign_of_disjoint F _ σ' y θy hdisj y]
    have hassign_x :
        ((roundAssign F (q - V.length) σ' y θx).assign V.toFinset t.satisfying).assign
          V.toFinset x = roundAssign F (q - V.length) σ' y (θx.assign V.toFinset x) := by
      rw [PartialAssignment.assign_assign, roundAssign_assign_of_disjoint F _ σ' y θx hdisj x]
    split_ifs with hm
    · have hqle : q ≤ V.length := by omega
      have hsub0 : q - V.length = 0 := Nat.sub_eq_zero_of_le hqle
      rw [hassign_x, hsub0, roundAssign_zero, roundCode_zero, termList_zero, List.nil_append,
        List.append_nil]
    · have hqgt : 1 ≤ q - V.length := by omega
      have hpath' : q - V.length ≤ F.pathLength σ' y := by
        rw [DNF.pathLength_of_queried_ne_nil hne] at hpath
        dsimp only [V, σ'] at hpath ⊢
        omega
      have hext' : (θy.assign V.toFinset y).Extends σ' := fun i b hi => by
        dsimp only [σ'] at hi
        by_cases hiV : i ∈ V.toFinset
        · rw [PartialAssignment.assign_of_mem hiV] at hi ⊢
          exact hi
        · rw [PartialAssignment.assign_of_notMem hiV] at hi ⊢
          exact hext i b hi
      rw [hassign_y, hassign_x,
        roundDecodeAux_roundCode hnd hqgt (by omega) hpath' hext' (Q ∪ V.toFinset) rest]
      have hassign_union :
          (θx.assign V.toFinset x).assign (termList F (q - V.length) σ' y).toFinset x =
            θx.assign (V ++ termList F (q - V.length) σ' y).toFinset x := by
        funext i
        rw [List.toFinset_append]
        by_cases h₂ : i ∈ (termList F (q - V.length) σ' y).toFinset
        · simp only [PartialAssignment.assign_of_mem h₂,
            PartialAssignment.assign_of_mem (mem_union_right _ h₂)]
        · by_cases h₁ : i ∈ V.toFinset
          · simp only [PartialAssignment.assign_of_notMem h₂, PartialAssignment.assign_of_mem h₁,
              PartialAssignment.assign_of_mem (mem_union_left _ h₁)]
          · have hnot : i ∉ V.toFinset ∪ (termList F (q - V.length) σ' y).toFinset := by
              rw [mem_union]
              exact not_or.2 ⟨h₁, h₂⟩
            simp only [PartialAssignment.assign_of_notMem h₂, PartialAssignment.assign_of_notMem h₁,
              PartialAssignment.assign_of_notMem hnot]
      rw [hassign_union, List.toFinset_append, union_assoc]
termination_by #σ.free
decreasing_by exact DNF.card_free_assign_lt hne y

/-- Multi-round decoder recovering `ρ` from `(idxs, θ, code)`. -/
private def multiDecodeAux (Fs : Fin M → DNF (Fin n)) (m : ℕ) :
    List (Fin M) → PartialAssignment (Fin n) → Finset (Fin n) → List MultiSymbol →
      PartialAssignment (Fin n)
  | [], θ, Q, _ => θ.unassign Q
  | i :: is, θ, Q, code =>
    let st := roundDecodeAux (Fs i) m none 0 θ θ Q code
    multiDecodeAux Fs m is st.θx st.queried st.rest

open scoped Classical in
/-- Canonical `r`-round common decision tree for `Fs` with per-round threshold `m`. -/
private noncomputable def multiTree (Fs : Fin M → DNF (Fin n)) (m : ℕ) :
    ℕ → PartialAssignment (Fin n) → DecisionTree (Fin n) (PartialAssignment (Fin n))
  | 0, σ => .leaf σ
  | r + 1, σ =>
    if h : ∃ i : Fin M, ∃ y : BitString n, m ≤ (Fs i).pathLength σ y then
      let i := h.choose
      let y := h.choose_spec.choose
      let W := termList (Fs i) m σ y
      graft W (fun a => multiTree Fs m r (σ.assign W.toFinset a)) (fun _ => false)
    else
      .leaf σ

private theorem depth_multiTree_le (Fs : Fin M → DNF (Fin n)) {m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hlen : ∀ i c, c ∈ Fs i → c.length ≤ k) (r : ℕ) (σ : PartialAssignment (Fin n)) :
    (multiTree Fs m r σ).depth ≤ r * (m + k - 1) := by
  induction r generalizing σ with
  | zero => simp only [multiTree, depth_leaf, zero_mul, le_refl]
  | succ r ih =>
    unfold multiTree
    split_ifs with h
    · set i := h.choose
      set y := h.choose_spec.choose
      set W := termList (Fs i) m σ y
      have hWlen : W.length ≤ m + k - 1 := length_termList_le (hlen i) hk hm σ y
      refine (depth_graft_le W _ _ (d := r * (m + k - 1)) fun a => ih _).trans ?_
      have : (r + 1) * (m + k - 1) = (m + k - 1) + r * (m + k - 1) := by ring
      omega
    · simp only [depth_leaf, Nat.zero_le]

private theorem assign_graft_eval_eq {W : List (Fin n)} {σ : PartialAssignment (Fin n)}
    (hWsub : W.toFinset ⊆ σ.free) (x : BitString n) :
    σ.assign W.toFinset (fun j => if j ∈ W then σ.fill x j else false) =
      σ.assign W.toFinset x := by
  funext j
  by_cases hj : j ∈ W.toFinset
  · have hjW : j ∈ W := List.mem_toFinset.1 hj
    have hnone : σ j = none := PartialAssignment.mem_free.1 (hWsub hj)
    simp only [PartialAssignment.assign_of_mem hj, hjW, ↓reduceIte,
      PartialAssignment.fill_of_eq_none hnone]
  · simp only [PartialAssignment.assign_of_notMem hj]

private theorem eval_multiTree_extends_and_fill (Fs : Fin M → DNF (Fin n)) (m r : ℕ)
    (σ : PartialAssignment (Fin n)) (x : BitString n) :
    ((multiTree Fs m r σ).eval (σ.fill x)).Extends σ ∧
      ((multiTree Fs m r σ).eval (σ.fill x)).fill x = σ.fill x := by
  induction r generalizing σ with
  | zero => exact ⟨PartialAssignment.Extends.refl σ, rfl⟩
  | succ r ih =>
    unfold multiTree
    split_ifs with h
    · set i := h.choose
      set y := h.choose_spec.choose
      set W := termList (Fs i) m σ y
      have hWsub : W.toFinset ⊆ σ.free := toFinset_termList_subset_free (Fs i) m σ y
      rw [eval_graft, assign_graft_eval_eq hWsub x]
      have hfill : (σ.assign W.toFinset x).fill x = σ.fill x :=
        PartialAssignment.fill_assign hWsub fun _ _ => rfl
      rw [← hfill]
      obtain ⟨hext, hfill'⟩ := ih (σ.assign W.toFinset x)
      exact ⟨hext.trans (PartialAssignment.extends_assign hWsub x), hfill'⟩
    · exact ⟨PartialAssignment.Extends.refl σ, rfl⟩

private theorem exists_multiEncoding_of_not_forall_shallow (Fs : Fin M → DNF (Fin n)) {m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hlen : ∀ i c, c ∈ Fs i → c.length ≤ k)
    (hnd : ∀ i c, c ∈ Fs i → (c.map Prod.fst).Nodup) (r : ℕ) (σ : PartialAssignment (Fin n))
    (x : BitString n)
    (hbad : ¬ ∀ i : Fin M,
      Shallow m ((multiTree Fs m r σ).eval (σ.fill x)) (fun z => (Fs i).eval z)) :
    ∃ (θ : PartialAssignment (Fin n)) (idxs : List (Fin M)) (code : List MultiSymbol),
      θ.Extends σ ∧ idxs.length = r ∧ r * m ≤ code.length ∧ code.length ≤ r * (m + k - 1) ∧
      #θ.free + code.length = #σ.free ∧ (∀ e ∈ code, e.pos < k) ∧
      ∀ Q, multiDecodeAux Fs m idxs θ Q code = σ.unassign Q := by
  induction r generalizing σ with
  | zero =>
    refine ⟨σ, [], [], PartialAssignment.Extends.refl σ, rfl,
      by simp only [zero_mul, List.length_nil, le_refl],
      by simp only [zero_mul, List.length_nil, le_refl],
      by simp only [List.length_nil, add_zero], fun _ h => (List.not_mem_nil h).elim, fun _ => rfl⟩
  | succ r ih =>
    unfold multiTree at hbad
    split_ifs at hbad with h
    · set i := h.choose
      set y := h.choose_spec.choose
      have hy : m ≤ (Fs i).pathLength σ y := h.choose_spec.choose_spec
      set W := termList (Fs i) m σ y
      have hWsub : W.toFinset ⊆ σ.free := toFinset_termList_subset_free (Fs i) m σ y
      have hWnd : W.Nodup := nodup_termList (hnd i) m σ y
      have hWge : m ≤ W.length := length_termList_ge hy
      have hWle : W.length ≤ m + k - 1 := length_termList_le (hlen i) hk hm σ y
      rw [eval_graft, assign_graft_eval_eq hWsub x] at hbad
      set σ₁ := σ.assign W.toFinset x
      have hfill : σ₁.fill x = σ.fill x := PartialAssignment.fill_assign hWsub fun _ _ => rfl
      rw [← hfill] at hbad
      obtain ⟨θ₁, idxs₁, code₁, hext₁, hlen₁, hge₁, hle₁, hfree₁, hpos₁, hdec₁⟩ := ih σ₁ hbad
      set θ := roundAssign (Fs i) m σ y θ₁
      set code := roundCode (Fs i) m σ y x ++ code₁
      have hext_σ : θ₁.Extends σ := hext₁.trans (PartialAssignment.extends_assign hWsub x)
      have hdisj : Disjoint W.toFinset θ₁.free := disjoint_left.2 fun v hv hvf => by
        have hv1 : σ₁ v = some (x v) := PartialAssignment.assign_of_mem hv x
        have hvθ : θ₁ v = some (x v) := hext₁ v (x v) hv1
        have hnone := PartialAssignment.mem_free.1 hvf
        rw [hnone] at hvθ
        cases hvθ
      have hθfree : θ.free = θ₁.free := free_roundAssign_of_disjoint (Fs i) m σ y hdisj
      have hcard_σ₁ : #σ₁.free + W.length = #σ.free := by
        rw [PartialAssignment.free_assign, card_sdiff_of_subset hWsub,
          List.toFinset_card_of_nodup hWnd]
        have hle_free : W.length ≤ #σ.free := by
          rw [← List.toFinset_card_of_nodup hWnd]
          exact card_le_card hWsub
        omega
      have hclen : code.length = W.length + code₁.length := by
        rw [List.length_append, length_roundCode]
      refine ⟨θ, i :: idxs₁, code, roundAssign_extends (Fs i) m σ y hext_σ,
        by simp only [List.length_cons, hlen₁], ?_, ?_, ?_, ?_, fun Q => ?_⟩
      · rw [hclen, Nat.succ_mul]; omega
      · rw [hclen, Nat.succ_mul]; omega
      · rw [hθfree, hclen]; omega
      · intro e he
        rcases List.mem_append.1 he with he₁ | he₂
        · exact pos_lt_of_mem_roundCode (hlen i) m σ y x he₁
        · exact hpos₁ e he₂
      · simp only [multiDecodeAux, θ, code]
        rw [roundDecodeAux_roundCode (hnd i) hm (zero_add m) hy hext_σ Q code₁]
        have hself : θ₁.assign W.toFinset x = θ₁ :=
          PartialAssignment.assign_eq_self fun v hv =>
            hext₁ v (x v) (PartialAssignment.assign_of_mem hv x)
        rw [hself, hdec₁ (Q ∪ W.toFinset)]
        exact PartialAssignment.unassign_union_assign hWsub x
    · exfalso
      apply hbad
      intro i
      refine DNF.complexity_lt_of_forall_pathLength_lt fun y => ?_
      by_contra hge
      exact h ⟨i, y, not_lt.1 hge⟩

private theorem sum_two_pow_sub_le (L : ℕ) :
    ∑ j ∈ range (L + 1), 2 ^ (L - j) ≤ 2 * 2 ^ L := by
  induction L with
  | zero => simp only [Nat.reduceAdd, range_one, sum_singleton, Nat.sub_self, pow_zero, mul_one,
      Nat.one_le_ofNat]
  | succ L ih =>
    rw [sum_range_succ']
    have hEq : ∑ j ∈ range (L + 1), 2 ^ (L + 1 - (j + 1)) = ∑ j ∈ range (L + 1), 2 ^ (L - j) :=
      sum_congr rfl fun j _ => by rw [Nat.succ_sub_succ_eq_sub]
    rw [hEq, Nat.sub_zero, pow_succ]
    omega

private theorem mem_image_ofFn_finset {α : Type*} [DecidableEq α] {S : Finset α} {L : ℕ}
    {c : List α} (hc : c.length = L) (hmem : ∀ e ∈ c, e ∈ S) :
    c ∈ (Fintype.piFinset fun _ : Fin L => S).image List.ofFn := by
  subst hc
  refine mem_image.2 ⟨fun i => c[i], Fintype.mem_piFinset.2 fun i => ?_, List.ofFn_getElem⟩
  exact hmem _ (List.getElem_mem _)

/-- Whole-term `8k`-alphabet counting bound turning an encoding count into a `2 ^ (-S)` fraction of
`ρ₀.extensions ℓ` under `(32 * k + 1) * ℓ ≤ #ρ₀.free`. -/
private theorem two_pow_mul_card_extensions_mul_eight_pow_le {ρ₀ : PartialAssignment (Fin n)}
    {k S ℓ : ℕ} (hSℓ : S ≤ ℓ) (hfree : (32 * k + 1) * ℓ ≤ #ρ₀.free) :
    2 ^ S * (#(ρ₀.extensions (ℓ - S)) * (8 * k) ^ S) ≤ #(ρ₀.extensions ℓ) := by
  have hN : ℓ ≤ #ρ₀.free := (Nat.le_mul_of_pos_left ℓ (by omega)).trans hfree
  have h2 : 2 ^ (#ρ₀.free - (ℓ - S)) = 2 ^ (#ρ₀.free - ℓ) * 2 ^ S := by
    rw [← pow_add]
    congr 1
    omega
  have h32 : (32 * k) ^ S = 2 ^ S * 2 ^ S * (8 * k) ^ S := by
    rw [← mul_pow, ← mul_pow]
    ring_nf
  calc 2 ^ S * (#(ρ₀.extensions (ℓ - S)) * (8 * k) ^ S)
      = (32 * k) ^ S * (#ρ₀.free).choose (ℓ - S) * 2 ^ (#ρ₀.free - ℓ) := by
          rw [PartialAssignment.card_extensions, h2, h32]
          ring
    _ ≤ (#ρ₀.free).choose ℓ * 2 ^ (#ρ₀.free - ℓ) :=
        Nat.mul_le_mul_right _ (Nat.pow_mul_choose_sub_le_choose_of_mul_le hSℓ hfree)
    _ = #(ρ₀.extensions ℓ) := (PartialAssignment.card_extensions ρ₀ ℓ).symm

open scoped Classical in
/-- **Håstad's whole-term `8k`-alphabet multi-switching lemma** (after J. Håstad, 2014): for `M`
width-`k` DNFs with variable-nodup terms, `1 ≤ k`, `1 ≤ m`, `a * (m + k - 1) ≤ ℓ`, and
`(32 * k + 1) * ℓ ≤ #ρ₀.free` (explicit formalization constant), at most a `2 * M ^ a / (2 ^ m) ^ a`
fraction of `ρ₀.extensions ℓ` fail to be `(a * (m + k - 1), m)`-multi-shallow. -/
theorem card_filter_not_multiShallow_le {m a ℓ : ℕ} (Fs : Fin M → DNF (Fin n))
    (ρ₀ : PartialAssignment (Fin n)) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hlen : ∀ i c, c ∈ Fs i → c.length ≤ k) (hnd : ∀ i c, c ∈ Fs i → (c.map Prod.fst).Nodup)
    (haℓ : a * (m + k - 1) ≤ ℓ) (hfree : (32 * k + 1) * ℓ ≤ #ρ₀.free) :
    (2 ^ m) ^ a * #((ρ₀.extensions ℓ).filter fun ρ =>
      ¬ MultiShallow (a * (m + k - 1)) m ρ (fun i x => (Fs i).eval x)) ≤
      2 * M ^ a * #(ρ₀.extensions ℓ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [pow_zero, one_mul, mul_one]
    exact (card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hempty : ((ρ₀.extensions ℓ).filter fun ρ =>
        ¬ MultiShallow (a * (m + k - 1)) m ρ (fun i x => (Fs i).eval x)) = ∅ :=
      filter_eq_empty_iff.2 fun ρ _ => not_not.2 ⟨.leaf ρ, Nat.zero_le _, fun _ =>
        ⟨PartialAssignment.Extends.refl ρ, rfl, fun i => Fin.elim0 i⟩⟩
    rw [hempty, card_empty, mul_zero]
    exact Nat.zero_le _
  set Bad := (ρ₀.extensions ℓ).filter fun ρ =>
    ¬ MultiShallow (a * (m + k - 1)) m ρ (fun i x => (Fs i).eval x)
  set L := a * (k - 1)
  have hSmax : a * m + L = a * (m + k - 1) := by
    rw [show m + k - 1 = m + (k - 1) by omega, mul_add]
  set Idxs : Finset (List (Fin M)) :=
    (Fintype.piFinset fun _ : Fin a => (univ : Finset (Fin M))).image List.ofFn
  set Codes : ℕ → Finset (List MultiSymbol) := fun S =>
    (Fintype.piFinset fun _ : Fin S => symbolSet k).image List.ofFn
  set Piece : ℕ → Finset (PartialAssignment (Fin n)) := fun j =>
    ((ρ₀.extensions (ℓ - (a * m + j)) ×ˢ (Idxs ×ˢ Codes (a * m + j))).image
      fun ⟨θ, idxs, code⟩ => multiDecodeAux Fs m idxs θ ∅ code)
  have hBad_sub : Bad ⊆ (range (L + 1)).biUnion Piece := by
    intro ρ hρ
    obtain ⟨hρext, hnotMS⟩ := mem_filter.1 hρ
    obtain ⟨hext₀, hρfree⟩ := PartialAssignment.mem_extensions.1 hρext
    have hnot_all : ∃ x : BitString n,
        ¬ ∀ i : Fin M,
          Shallow m ((multiTree Fs m a ρ).eval (ρ.fill x)) (fun z => (Fs i).eval z) := by
      by_contra hgood
      push Not at hgood
      exact hnotMS ⟨multiTree Fs m a ρ, depth_multiTree_le Fs hk hm hlen a ρ, fun x =>
        ⟨(eval_multiTree_extends_and_fill Fs m a ρ x).1,
         (eval_multiTree_extends_and_fill Fs m a ρ x).2, hgood x⟩⟩
    obtain ⟨x, hx⟩ := hnot_all
    obtain ⟨θ, idxs, code, hextθ, hilen, hcge, hcle, hθfree, hpos, hdec⟩ :=
      exists_multiEncoding_of_not_forall_shallow Fs hk hm hlen hnd a ρ x hx
    set j := code.length - a * m
    have hS : a * m + j = code.length := by omega
    refine mem_biUnion.2 ⟨j, mem_range.2 (by omega), mem_image.2 ⟨(θ, (idxs, code)), ?_,
      by simpa only [PartialAssignment.unassign_empty] using hdec ∅⟩⟩
    exact mem_product.2 ⟨PartialAssignment.mem_extensions.2 ⟨hextθ.trans hext₀, by
        dsimp only; rw [hS]; omega⟩,
      mem_product.2 ⟨mem_image_ofFn_finset hilen (fun _ _ => mem_univ _),
        mem_image_ofFn_finset hS.symm (fun e he => mem_symbolSet_of_lt (hpos e he))⟩⟩
  have hPiece_bound (j : ℕ) (hj : j ∈ range (L + 1)) :
      2 ^ (a * m + j) * #(Piece j) ≤ M ^ a * #(ρ₀.extensions ℓ) := by
    set S := a * m + j
    have hSℓ : S ≤ ℓ := by have := mem_range.1 hj; omega
    have hIdxs : #Idxs ≤ M ^ a := card_image_le.trans (by simp)
    have hCodes : #(Codes S) ≤ (8 * k) ^ S := card_image_le.trans (by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left (card_symbolSet_le k) S)
    have hcard_p : #(Piece j) ≤ #(ρ₀.extensions (ℓ - S)) * (M ^ a * (8 * k) ^ S) :=
      card_image_le.trans (by rw [card_product, card_product]; gcongr)
    calc 2 ^ S * #(Piece j)
        ≤ M ^ a * (2 ^ S * (#(ρ₀.extensions (ℓ - S)) * (8 * k) ^ S)) := by
          have := Nat.mul_le_mul_left (2 ^ S) hcard_p; linarith
      _ ≤ M ^ a * #(ρ₀.extensions ℓ) :=
          Nat.mul_le_mul_left _ (two_pow_mul_card_extensions_mul_eight_pow_le hSℓ hfree)
  rw [show (2 ^ m) ^ a = 2 ^ (a * m) by rw [← pow_mul, mul_comm]]
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ L) ?_ (by positivity)
  calc 2 ^ L * (2 ^ (a * m) * #Bad)
      ≤ 2 ^ L * (2 ^ (a * m) * ∑ j ∈ range (L + 1), #(Piece j)) :=
        Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ ((card_le_card hBad_sub).trans card_biUnion_le))
    _ = ∑ j ∈ range (L + 1), 2 ^ (L - j) * (2 ^ (a * m + j) * #(Piece j)) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hjL : j ≤ L := Nat.lt_succ_iff.1 (mem_range.1 hj)
        have hexp : 2 ^ (L - j) * 2 ^ (a * m + j) = 2 ^ L * 2 ^ (a * m) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        calc 2 ^ L * (2 ^ (a * m) * #(Piece j))
            = (2 ^ L * 2 ^ (a * m)) * #(Piece j) := by ring
          _ = (2 ^ (L - j) * 2 ^ (a * m + j)) * #(Piece j) := by rw [hexp]
          _ = 2 ^ (L - j) * (2 ^ (a * m + j) * #(Piece j)) := by ring
    _ ≤ ∑ j ∈ range (L + 1), 2 ^ (L - j) * (M ^ a * #(ρ₀.extensions ℓ)) :=
        sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hPiece_bound j hj)
    _ = (∑ j ∈ range (L + 1), 2 ^ (L - j)) * (M ^ a * #(ρ₀.extensions ℓ)) := (sum_mul _ _ _).symm
    _ ≤ (2 * 2 ^ L) * (M ^ a * #(ρ₀.extensions ℓ)) :=
        Nat.mul_le_mul_right _ (sum_two_pow_sub_le L)
    _ = 2 ^ L * (2 * M ^ a * #(ρ₀.extensions ℓ)) := by ring

end MultiSwitching

/-! ### Part 2: Leaf partition, multi-stage collapse, parity correlation, and Tal tail -/

section AC0Collapse

/-- Two partial assignments are compatible if they never assign conflicting values to the same
coordinate. -/
private def Compatible (σ ρ' : PartialAssignment (Fin n)) : Prop :=
  ∀ i b₁ b₂, σ i = some b₁ → ρ' i = some b₂ → b₁ = b₂

/-- Pointwise join of two partial assignments, preferring `σ` on coordinates fixed by `σ`. -/
private def join (σ ρ' : PartialAssignment (Fin n)) : PartialAssignment (Fin n) :=
  fun i => (σ i).or (ρ' i)

private theorem join_extends_left (σ ρ' : PartialAssignment (Fin n)) :
    (join σ ρ').Extends σ := fun i b hi => by
  simp only [join, hi, Option.some_or]

private theorem join_extends_right {σ ρ' : PartialAssignment (Fin n)} (hc : Compatible σ ρ') :
    (join σ ρ').Extends ρ' := fun i b hi => by
  cases hσ : σ i with
  | none => simp only [join, hσ, Option.none_or, hi]
  | some c =>
    have hcb : c = b := hc i c b hσ hi
    simp only [join, hσ, Option.some_or, hcb]

private theorem free_join (σ ρ' : PartialAssignment (Fin n)) :
    (join σ ρ').free = σ.free ∩ ρ'.free := by
  ext i
  simp only [PartialAssignment.mem_free, mem_inter, join]
  cases σ i <;> cases ρ' i <;> simp only [Option.none_or, Option.some_or, reduceCtorEq,
    and_self, and_false, false_and]

private theorem fill_fill_of_extends_right {τ ρ' : PartialAssignment (Fin n)} (h : τ.Extends ρ')
    (x : BitString n) : τ.fill (ρ'.fill x) = τ.fill x := by
  funext i
  cases hτ : τ i with
  | some b => simp only [PartialAssignment.fill_of_eq_some hτ]
  | none =>
    have hρ' : ρ' i = none := by
      cases h' : ρ' i with
      | none => rfl
      | some c =>
        have := h i c h'
        rw [hτ] at this
        cases this
    simp only [PartialAssignment.fill_of_eq_none hτ, PartialAssignment.fill_of_eq_none hρ']

private theorem compatible_and_fill_join {σ ρ ρ' : PartialAssignment (Fin n)} {x : BitString n}
    (hρ' : ρ'.Extends ρ) (hfill : σ.fill (ρ'.fill x) = ρ.fill (ρ'.fill x)) :
    Compatible σ ρ' ∧ (join σ ρ').fill x = ρ'.fill x := by
  have hrf : ρ.fill (ρ'.fill x) = ρ'.fill x := PartialAssignment.fill_fill_of_extends hρ' x
  rw [hrf] at hfill
  have hc : Compatible σ ρ' := fun i b₁ b₂ h₁ h₂ => by
    have h := congrFun hfill i
    rw [PartialAssignment.fill_of_eq_some h₁, PartialAssignment.fill_of_eq_some h₂] at h
    exact h
  refine ⟨hc, funext fun i => ?_⟩
  cases hσ : σ i with
  | none => simp only [PartialAssignment.fill, join, hσ, Option.none_or]
  | some b =>
    have h := congrFun hfill i
    rw [PartialAssignment.fill_of_eq_some hσ] at h
    simp only [PartialAssignment.fill_of_eq_some (show join σ ρ' i = some b by
      simp only [join, hσ, Option.some_or]), h]

private theorem unassign_join_inter {σ ρ ρ' : PartialAssignment (Fin n)}
    (hρ' : ρ'.Extends ρ) (hc : Compatible σ ρ') :
    (join σ ρ').unassign (ρ'.free ∩ (ρ.free \ σ.free)) = ρ' := by
  funext i
  by_cases hi : i ∈ ρ'.free ∩ (ρ.free \ σ.free)
  · rw [PartialAssignment.unassign_of_mem hi, PartialAssignment.mem_free.1 (mem_inter.1 hi).1]
  · rw [PartialAssignment.unassign_of_notMem hi]
    cases hσi : σ i with
    | none => simp only [join, hσi, Option.none_or]
    | some b =>
      simp only [join, hσi, Option.some_or]
      cases hρ'i : ρ' i with
      | some c => exact congrArg some (hc i b c hσi hρ'i)
      | none =>
        exfalso
        have hρi : ρ i = none := PartialAssignment.mem_free.1 (hρ'.free_subset
          (PartialAssignment.mem_free.2 hρ'i))
        have hns : i ∉ σ.free := by simp only [PartialAssignment.mem_free, hσi, reduceCtorEq,
          not_false_eq_true]
        exact hi (mem_inter.2 ⟨PartialAssignment.mem_free.2 hρ'i,
          mem_sdiff.2 ⟨PartialAssignment.mem_free.2 hρi, hns⟩⟩)

/-- Unassigning `U ⊆ ρ.free \ σ.free` embeds the disjoint union of `σ.extensions (ℓ' - #U)` into
`ρ.extensions ℓ'`. -/
private theorem sum_card_extensions_sdiff_le {ρ σ : PartialAssignment (Fin n)} (hσ : σ.Extends ρ)
    (ℓ' : ℕ) :
    ∑ U ∈ (ρ.free \ σ.free).powerset.filter fun U => #U ≤ ℓ', #(σ.extensions (ℓ' - #U)) ≤
      #(ρ.extensions ℓ') := by
  set F := ρ.free \ σ.free
  set T := F.powerset.filter fun U => #U ≤ ℓ'
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun ⟨U, τ⟩ => τ.unassign U)
    (fun ⟨U, τ⟩ hp => ?_) (fun ⟨U₁, τ₁⟩ h₁ ⟨U₂, τ₂⟩ h₂ heq => ?_)
  · obtain ⟨hU, hτ⟩ := mem_sigma.1 hp
    dsimp only at hU hτ ⊢
    obtain ⟨hUsub, hUle⟩ := mem_filter.1 hU
    have hUF : U ⊆ F := mem_powerset.1 hUsub
    obtain ⟨hτext, hτfree⟩ := PartialAssignment.mem_extensions.1 hτ
    have hdisj : Disjoint τ.free U := disjoint_left.2 fun i hi₁ hi₂ =>
      (mem_sdiff.1 (hUF hi₂)).2 (hτext.free_subset hi₁)
    have hfree_un : (τ.unassign U).free = τ.free ∪ U := by
      ext i
      by_cases hi : i ∈ U <;>
        simp [PartialAssignment.mem_free, PartialAssignment.unassign_of_mem,
          PartialAssignment.unassign_of_notMem, hi]
    refine PartialAssignment.mem_extensions.2 ⟨fun i b hi => ?_, by
      rw [hfree_un, card_union_of_disjoint hdisj, hτfree]; omega⟩
    have hiU : i ∉ U := fun hmem => by
      have hnone := PartialAssignment.mem_free.1 (mem_sdiff.1 (hUF hmem)).1
      rw [hnone] at hi
      cases hi
    rw [PartialAssignment.unassign_of_notMem hiU]
    exact (hτext.trans hσ) i b hi
  · dsimp only at heq
    obtain ⟨hU₁, hτ₁⟩ := mem_sigma.1 h₁
    obtain ⟨hU₂, hτ₂⟩ := mem_sigma.1 h₂
    have hUF₁ : U₁ ⊆ F := mem_powerset.1 (mem_filter.1 hU₁).1
    have hUF₂ : U₂ ⊆ F := mem_powerset.1 (mem_filter.1 hU₂).1
    have hrecU (U : Finset (Fin n)) (τ : PartialAssignment (Fin n))
        (hUF : U ⊆ F) (hτ : τ.Extends σ) : (τ.unassign U).free ∩ F = U := by
      ext i
      simp only [mem_inter, PartialAssignment.mem_free]
      by_cases hi : i ∈ U
      · simp only [PartialAssignment.unassign_of_mem hi, hUF hi, hi, and_self]
      · simp only [PartialAssignment.unassign_of_notMem hi, hi, iff_false, not_and]
        intro hnone hF
        exact (mem_sdiff.1 hF).2 (hτ.free_subset (PartialAssignment.mem_free.2 hnone))
    have hrecτ (U : Finset (Fin n)) (τ : PartialAssignment (Fin n))
        (hUF : U ⊆ F) (hτ : τ.Extends σ) : join σ (τ.unassign U) = τ := by
      funext i
      by_cases hi : i ∈ U
      · have hns : i ∉ σ.free := (mem_sdiff.1 (hUF hi)).2
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 fun h => hns (PartialAssignment.mem_free.2 h)
        simp only [join, hb, Option.some_or]
        exact (hτ i b hb).symm
      · dsimp only [join]
        rw [PartialAssignment.unassign_of_notMem hi]
        cases hσi : σ i with
        | none => simp only [Option.none_or]
        | some b => simp only [Option.some_or]; exact (hτ i b hσi).symm
    have h1eq : U₁ = U₂ := by
      rw [← hrecU U₁ τ₁ hUF₁ (PartialAssignment.mem_extensions.1 hτ₁).1,
        ← hrecU U₂ τ₂ hUF₂ (PartialAssignment.mem_extensions.1 hτ₂).1, heq]
    have h2eq : τ₁ = τ₂ := by
      rw [← hrecτ U₁ τ₁ hUF₁ (PartialAssignment.mem_extensions.1 hτ₁).1,
        ← hrecτ U₂ τ₂ hUF₂ (PartialAssignment.mem_extensions.1 hτ₂).1, heq]
    exact Sigma.ext h1eq (heq_of_eq h2eq)

/-- Leaf-compatibility partition bound: if a bad predicate has fraction at most `C_num / C_den` on
`σ.extensions (ℓ' - #U)` for every `U ⊆ ρ.free \ σ.free` with `#U ≤ ℓ'`, then at most a
`C_num / C_den` fraction of `ρ.extensions ℓ'` are compatible with `σ` and make `join σ ρ'` bad. -/
private theorem card_filter_compatible_join_le {ρ σ : PartialAssignment (Fin n)}
    (hσ : σ.Extends ρ) {ℓ' C_den C_num : ℕ} {Bad : PartialAssignment (Fin n) → Prop}
    [DecidablePred Bad] [DecidablePred fun ρ' => Compatible σ ρ' ∧ Bad (join σ ρ')]
    (hbound : ∀ U ⊆ ρ.free \ σ.free, #U ≤ ℓ' →
      C_den * #{τ ∈ σ.extensions (ℓ' - #U) | Bad τ} ≤ C_num * #(σ.extensions (ℓ' - #U))) :
    C_den * #{ρ' ∈ ρ.extensions ℓ' | Compatible σ ρ' ∧ Bad (join σ ρ')} ≤
      C_num * #(ρ.extensions ℓ') := by
  set F := ρ.free \ σ.free
  set S := {ρ' ∈ ρ.extensions ℓ' | Compatible σ ρ' ∧ Bad (join σ ρ')}
  set T := F.powerset.filter fun U => #U ≤ ℓ'
  have hmaps : ∀ ρ' ∈ S, ρ'.free ∩ F ∈ T := fun ρ' hρ' => by
    have hfree : #ρ'.free = ℓ' := (PartialAssignment.mem_extensions.1 (mem_filter.1 hρ').1).2
    exact mem_filter.2 ⟨mem_powerset.2 inter_subset_right,
      (card_le_card inter_subset_left).trans_eq hfree⟩
  have hfiber (U : Finset (Fin n)) (hU : U ∈ T) :
      #{ρ' ∈ S | ρ'.free ∩ F = U} ≤ #{τ ∈ σ.extensions (ℓ' - #U) | Bad τ} := by
    refine card_le_card_of_injOn (join σ) (fun ρ' hρ' => ?_) (fun ρ₁ h₁ ρ₂ h₂ heq => ?_)
    · obtain ⟨hS, hUeq⟩ := mem_filter.1 hρ'
      obtain ⟨hρ'ext, hc, hbad⟩ := mem_filter.1 hS
      obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.1 hρ'ext
      refine mem_filter.2 ⟨PartialAssignment.mem_extensions.2 ⟨join_extends_left σ ρ', ?_⟩, hbad⟩
      rw [free_join]
      have hdisj : Disjoint (σ.free ∩ ρ'.free) (ρ'.free ∩ F) := disjoint_left.2 fun i h1 h2 =>
        (mem_sdiff.1 (mem_inter.1 h2).2).2 (mem_inter.1 h1).1
      have hunion : (σ.free ∩ ρ'.free) ∪ (ρ'.free ∩ F) = ρ'.free := by
        ext i
        simp only [mem_union, mem_inter, mem_sdiff, F]
        refine ⟨fun h => h.elim And.right And.left, fun hi => ?_⟩
        by_cases hsi : i ∈ σ.free
        · exact Or.inl ⟨hsi, hi⟩
        · exact Or.inr ⟨hi, hext.free_subset hi, hsi⟩
      have hsum := card_union_of_disjoint hdisj
      rw [hunion, hcard, hUeq] at hsum
      omega
    · obtain ⟨hS₁, hU₁⟩ := mem_filter.1 h₁
      obtain ⟨hS₂, hU₂⟩ := mem_filter.1 h₂
      obtain ⟨hext₁, hc₁, -⟩ := mem_filter.1 hS₁
      obtain ⟨hext₂, hc₂, -⟩ := mem_filter.1 hS₂
      have hr₁ := unassign_join_inter (PartialAssignment.mem_extensions.1 hext₁).1 hc₁
      have hr₂ := unassign_join_inter (PartialAssignment.mem_extensions.1 hext₂).1 hc₂
      rw [hU₁] at hr₁
      rw [hU₂] at hr₂
      rw [← hr₁, ← hr₂, heq]
  calc C_den * #S
      = C_den * ∑ U ∈ T, #{ρ' ∈ S | ρ'.free ∩ F = U} := by rw [card_eq_sum_card_fiberwise hmaps]
    _ = ∑ U ∈ T, C_den * #{ρ' ∈ S | ρ'.free ∩ F = U} := mul_sum _ _ _
    _ ≤ ∑ U ∈ T, C_den * #{τ ∈ σ.extensions (ℓ' - #U) | Bad τ} :=
        sum_le_sum fun U hU => Nat.mul_le_mul_left _ (hfiber U hU)
    _ ≤ ∑ U ∈ T, C_num * #(σ.extensions (ℓ' - #U)) := sum_le_sum fun U hU =>
        hbound U (mem_powerset.1 (mem_filter.1 hU).1) (mem_filter.1 hU).2
    _ = C_num * ∑ U ∈ T, #(σ.extensions (ℓ' - #U)) := (mul_sum _ _ _).symm
    _ ≤ C_num * #(ρ.extensions ℓ') := Nat.mul_le_mul_left _ (sum_card_extensions_sdiff_le hσ ℓ')

/-- Any leaf of a tree preserving `ρ.fill x` fixes at most `T.depth` coordinates of `ρ.free`. -/
private theorem card_sdiff_free_le_depth {T : DecisionTree (Fin n) (PartialAssignment (Fin n))}
    {ρ : PartialAssignment (Fin n)}
    (hfill : ∀ x : BitString n, (T.eval (ρ.fill x)).fill x = ρ.fill x) (x : BitString n) :
    #(ρ.free \ (T.eval (ρ.fill x)).free) ≤ T.depth := by
  have hsub : ρ.free \ (T.eval (ρ.fill x)).free ⊆ T.queries (ρ.fill x) := by
    intro v hv
    by_contra hnq
    obtain ⟨hvρ, hvσ⟩ := mem_sdiff.1 hv
    have hnone : ρ v = none := PartialAssignment.mem_free.1 hvρ
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun h => hvσ (PartialAssignment.mem_free.2 h)
    set y : BitString n := Function.update x v (!c)
    have hag : ∀ i ∈ T.queries (ρ.fill x), ρ.fill y i = ρ.fill x i := fun i hi => by
      have hiv : i ≠ v := fun h => hnq (h ▸ hi)
      simp only [PartialAssignment.fill, y, Function.update_of_ne hiv]
    have heq : T.eval (ρ.fill y) = T.eval (ρ.fill x) :=
      DecisionTree.eval_eq_of_forall_mem_queries T hag
    have h1 := congrFun (hfill y) v
    rw [heq, PartialAssignment.fill_of_eq_some hc, PartialAssignment.fill_of_eq_none hnone] at h1
    simp only [y, Function.update_self] at h1
    cases c <;> simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false,
      Bool.false_eq_true] at h1
  exact (card_le_card hsub).trans (T.card_queries_le_depth (ρ.fill x))

/-- Every AND/OR gate of AND/OR depth at most `j` is `m`-shallow at every leaf of a depth-`≤ D`
common decision tree under `ρ`. -/
private def GoodDepthTree {n g : ℕ} (D m : ℕ) (p : Program signature n g) (j : ℕ)
    (ρ : PartialAssignment (Fin n)) : Prop :=
  ∃ T : DecisionTree (Fin n) (PartialAssignment (Fin n)), T.depth ≤ D ∧
    ∀ x : BitString n, (T.eval (ρ.fill x)).Extends ρ ∧ (T.eval (ρ.fill x)).fill x = ρ.fill x ∧
      ∀ k : Fin g, (p.lines k).op ≠ .not → p.depthsWith andOrCost k ≤ j →
        Shallow m (T.eval (ρ.fill x)) (fun z => p.eval interpretation z k)

/-- Depth bound `D_j` of the common decision tree after `j` multi-switching stages. -/
private def stageDepth (r b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => ((r + b) / b) * (2 * b)
  | j + 2 => stageDepth r b (j + 1) + ((stageDepth r b (j + 1) + r + b) / b) * (4 * b - 2)

private theorem stageDepth_le {b : ℕ} (hb : 1 ≤ b) (r j : ℕ) :
    stageDepth r b j ≤ (5 ^ j - 1) * (r + 2 * b) := by
  induction j with
  | zero => simp only [stageDepth, pow_zero, Nat.sub_self, zero_mul, le_refl]
  | succ j ih =>
    cases j with
    | zero =>
      simp only [stageDepth]
      have hdiv : (r + b) / b * b ≤ r + b := Nat.div_mul_le_self (r + b) b
      have : (r + b) / b * (2 * b) = 2 * ((r + b) / b * b) := by ring
      omega
    | succ j =>
      simp only [stageDepth]
      set D := stageDepth r b (j + 1)
      have hdiv : (D + r + b) / b * b ≤ D + r + b := Nat.div_mul_le_self (D + r + b) b
      have h4 : (D + r + b) / b * (4 * b - 2) ≤ 4 * ((D + r + b) / b * b) := by
        calc (D + r + b) / b * (4 * b - 2) ≤ (D + r + b) / b * (4 * b) :=
              Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = 4 * ((D + r + b) / b * b) := by ring
      have h5 : 1 ≤ 5 ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
      have hstep : 5 * (5 ^ (j + 1) - 1) + 4 = 5 ^ (j + 2) - 1 := by
        conv_rhs => rw [pow_succ']
        omega
      have hlin : D + (D + r + b) / b * (4 * b - 2) ≤ 5 * D + 4 * (r + 2 * b) := by omega
      calc D + (D + r + b) / b * (4 * b - 2)
          ≤ 5 * D + 4 * (r + 2 * b) := hlin
        _ ≤ 5 * ((5 ^ (j + 1) - 1) * (r + 2 * b)) + 4 * (r + 2 * b) := by gcongr
        _ = (5 * (5 ^ (j + 1) - 1) + 4) * (r + 2 * b) := by ring
        _ = (5 ^ (j + 2) - 1) * (r + 2 * b) := by rw [hstep]

/-- Arithmetic for `M ≤ 2 ^ b` and `D + r + 1 ≤ a * b`: the multi-switching factor
`2 ^ D * (2 * M ^ a)` is at most `(2 ^ (2 * b)) ^ a / 2 ^ r`. -/
private theorem two_pow_mul_multiSwitch_le {b D a : ℕ} (hM : M ≤ 2 ^ b)
    (hab : D + r + 1 ≤ a * b) :
    2 ^ r * (2 ^ D * (2 * M ^ a)) ≤ (2 ^ (2 * b)) ^ a := by
  have hMa : M ^ a ≤ (2 ^ b) ^ a := Nat.pow_le_pow_left hM a
  calc 2 ^ r * (2 ^ D * (2 * M ^ a))
      = 2 ^ (D + r + 1) * M ^ a := by rw [pow_add, pow_add, pow_one]; ring
    _ ≤ 2 ^ (a * b) * (2 ^ b) ^ a :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hab) hMa
    _ = (2 ^ b) ^ a * (2 ^ b) ^ a := by rw [mul_comm a b, pow_mul]
    _ = (2 ^ (2 * b)) ^ a := by rw [← mul_pow, ← pow_add, two_mul]

open scoped Classical in
/-- One multi-switching step at a fixed leaf `σ`: given that every AND/OR gate of depth at most
`j` is `(k + 1)`-shallow under `σ`, at most a `2 * M ^ a / (2 ^ m) ^ a` fraction of
`σ.extensions ℓ'` fail to have a depth-`≤ a * (m + k - 1)` common tree making all AND/OR gates of
depth at most `j + 1` `m`-shallow. -/
private theorem multiSwitch_leaf_step {n g m a ℓ' j : ℕ} {p : Program signature n g}
    {σ : PartialAssignment (Fin n)} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hM : #{i | (p.lines i).op ≠ .not} ≤ M) (haℓ : a * (m + k - 1) ≤ ℓ')
    (hfree : (32 * k + 1) * ℓ' ≤ #σ.free)
    (hprev : ∀ i : Fin g, (p.lines i).op ≠ .not → p.depthsWith andOrCost i ≤ j →
      Shallow (k + 1) σ fun z => p.eval interpretation z i)
    (hkm : k + 1 ≤ m) :
    (2 ^ m) ^ a * #{τ ∈ σ.extensions ℓ' |
        ¬ GoodDepthTree (a * (m + k - 1)) m p (j + 1) τ} ≤
      2 * M ^ a * #(σ.extensions ℓ') := by
  set Gset : Finset (Fin g) := univ.filter fun i =>
    (p.lines i).op ≠ .not ∧ p.depthsWith andOrCost i = j + 1
  have hGcard : #Gset ≤ M :=
    (card_le_card fun i hi => by
      obtain ⟨-, hop, -⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨mem_univ i, hop⟩).trans hM
  set eqv : {i // i ∈ Gset} ≃ Fin #Gset := Gset.equivFin
  have hgate_dnf (idx : Fin #Gset) :
      ∃ (D : DNF (Fin n)) (b : Bool),
        (∀ c ∈ D, c.length ≤ k ∧ (c.map Prod.fst).Nodup) ∧
        ∀ y, D.eval y = (p.eval interpretation (σ.fill y) (eqv.symm idx).val != b) := by
    set gi := (eqv.symm idx).val
    obtain ⟨hop, hdep⟩ := (mem_filter.1 (eqv.symm idx).property).2
    change (p.lines gi).op ≠ .not at hop
    change p.depthsWith andOrCost gi = j + 1 at hdep
    have hargs : ∀ arg,
        Shallow (k + 1) σ fun z => p.trace interpretation z ((p.lines gi).wires arg) := by
      intro arg
      have hlt := p.wireDepthsWith_lines_add_le andOrCost gi arg
      rw [andOrCost_eq_one_of_ne_not hop] at hlt
      exact shallow_trace_of_forall_ne_not (by omega) hprev _ (by omega)
    obtain ⟨D, b, hD, heval⟩ := exists_dnf_of_shallow hop hargs
    refine ⟨D, b, fun c hc => ⟨Nat.lt_succ_iff.1 (hD c hc).1, (hD c hc).2⟩, fun y => ?_⟩
    rw [heval y]
    exact congrArg (· != b) (p.lines_eval interpretation (σ.fill y) gi)
  choose Fs bs hFprop hFeval using hgate_dnf
  have hsub : {τ ∈ σ.extensions ℓ' | ¬ GoodDepthTree (a * (m + k - 1)) m p (j + 1) τ} ⊆
      {τ ∈ σ.extensions ℓ' |
        ¬ MultiShallow (a * (m + k - 1)) m τ fun idx z => (Fs idx).eval z} := by
    intro τ hτ
    obtain ⟨hτext, hnotG⟩ := mem_filter.1 hτ
    refine mem_filter.2 ⟨hτext, fun hMS => hnotG ?_⟩
    obtain ⟨T, hTd, hT⟩ := hMS
    refine ⟨T, hTd, fun x => ?_⟩
    obtain ⟨hext, hfill, hsh⟩ := hT x
    refine ⟨hext, hfill, fun i hop hdi => ?_⟩
    have hextσ : (T.eval (τ.fill x)).Extends σ :=
      hext.trans (PartialAssignment.mem_extensions.1 hτext).1
    by_cases hle : p.depthsWith andOrCost i ≤ j
    · exact ((hprev i hop hle).of_le hkm).mono hextσ
    · have hiG : i ∈ Gset := mem_filter.2 ⟨mem_univ i, hop, by omega⟩
      set idx := eqv ⟨i, hiG⟩
      have hgi : (eqv.symm idx).val = i := by
        simp only [idx, Equiv.symm_apply_apply]
      have hDsh : Shallow m (T.eval (τ.fill x)) fun z => (Fs idx).eval z := hsh idx
      have hfun : (fun y => (Fs idx).eval ((T.eval (τ.fill x)).fill y)) =
          (· != bs idx) ∘ fun y => p.eval interpretation ((T.eval (τ.fill x)).fill y) i := by
        funext y
        rw [Function.comp_apply, hFeval idx, hgi, PartialAssignment.fill_fill_of_extends hextσ]
      change DecisionTree.complexity _ < m at hDsh ⊢
      rwa [hfun, complexity_comp_of_injective (by cases bs idx <;> decide)] at hDsh
  have hms := card_filter_not_multiShallow_le Fs σ hk (by omega)
    (fun idx c hc => (hFprop idx c hc).1) (fun idx c hc => (hFprop idx c hc).2) haℓ hfree
  exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans
    (hms.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hGcard a))))

private theorem mul_q_factor_eq {b e : ℕ} (he : 1 ≤ e) (r : ℕ) :
    34 * (34 * (2 * b)) ^ (e - 1) * (17 * (2 * b)) * (4 * 5 ^ e * (r + 2 * b)) =
      68 * (340 * b) ^ e * (r + 2 * b) := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  calc 34 * (34 * (2 * b)) ^ e' * (17 * (2 * b)) * (4 * 5 ^ (e' + 1) * (r + 2 * b))
      = 68 * ((68 * b) ^ e' * (68 * b)) * 5 ^ (e' + 1) * (r + 2 * b) := by ring
    _ = 68 * ((68 * b) ^ (e' + 1) * 5 ^ (e' + 1)) * (r + 2 * b) := by rw [pow_succ]; ring
    _ = 68 * (340 * b) ^ (e' + 1) * (r + 2 * b) := by rw [← mul_pow]; ring

private theorem card_image_tree_eval_le {D : ℕ}
    (T : DecisionTree (Fin n) (PartialAssignment (Fin n))) (hTd : T.depth ≤ D)
    (ρ : PartialAssignment (Fin n)) :
    #((univ : Finset (BitString n)).image fun x => T.eval (ρ.fill x)) ≤ 2 ^ D :=
  (card_image_eval_le_leafCount T (univ.image ρ.fill)).trans'
    (card_le_card fun σ hσ => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hσ
      exact mem_image.2 ⟨ρ.fill x, mem_image.2 ⟨x, mem_univ x, rfl⟩, rfl⟩)
    |>.trans ((leafCount_le_two_pow_depth T).trans (Nat.pow_le_pow_right (by omega) hTd))

private theorem card_free_extends_eq {ρ σ : PartialAssignment (Fin n)} {ℓ : ℕ}
    (hρ : ρ ∈ PartialAssignment.withFree (Fin n) ℓ) (hσ : σ.Extends ρ) :
    #σ.free = ℓ - #(ρ.free \ σ.free) := by
  have := card_sdiff_add_card_eq_card hσ.free_subset
  have hρcard : #ρ.free = ℓ := PartialAssignment.mem_withFree.1 hρ
  omega

private theorem mul_sub_le_free_of_step {c d m ℓ ℓprev u f : ℕ} (hm : 2 ≤ m) (hc : 1 ≤ c)
    (hstep : (c + d) * m * ℓ ≤ ℓprev) (hf : f ≤ d * m * ℓ) :
    (c * (m - 1) + 1) * (ℓ - u) ≤ ℓprev - f := by
  have h1 : c * (m - 1) + 1 ≤ c * m := by
    have : c * (m - 1) + c = c * m := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have h2 : (c * (m - 1) + 1) * (ℓ - u) ≤ c * m * ℓ := Nat.mul_le_mul h1 (Nat.sub_le _ _)
  have h3 : c * m * ℓ + d * m * ℓ = (c + d) * m * ℓ := by ring
  omega

private theorem mul_sub_le_free_of_leaf_extends {c d m ℓ ℓprev D u : ℕ}
    {ρ σ : PartialAssignment (Fin n)} (hρ : ρ ∈ PartialAssignment.withFree (Fin n) ℓprev)
    (hσ : σ.Extends ρ) (hFcard : #(ρ.free \ σ.free) ≤ D) (hm : 2 ≤ m) (hc : 1 ≤ c)
    (hstep : (c + d) * m * ℓ ≤ ℓprev) (hD : D ≤ d * m * ℓ) :
    (c * (m - 1) + 1) * (ℓ - u) ≤ #σ.free := by
  rw [card_free_extends_eq hρ hσ]
  exact mul_sub_le_free_of_step (c := c) (d := d) hm hc hstep (hFcard.trans hD)

open scoped Classical in
/-- One inductive multi-switching stage: extending a restriction `ρ` satisfying
`GoodDepthTree Dprev m p (j + 1)` to `ℓcur` free bits fails `GoodDepthTree (Dprev + Δ) m p (j + 2)`
on at most a `2 ^ (-r)` fraction of extensions. -/
private theorem multiSwitch_stage_step {n g b ℓprev ℓcur Dprev j : ℕ}
    {p : Program signature n g} {ρ : PartialAssignment (Fin n)}
    (hb : 1 ≤ b) (hM2b : M ≤ 2 ^ b) (hcard : #{i | (p.lines i).op ≠ .not} ≤ M)
    (hρ : ρ ∈ PartialAssignment.withFree (Fin n) ℓprev)
    (hGρ : GoodDepthTree Dprev (2 * b) p (j + 1) ρ)
    (hℓstep : (34 * (2 * b)) * ℓcur ≤ ℓprev)
    (hDcur_le_ℓ : Dprev + ((Dprev + r + b) / b) * (2 * b + (2 * b - 1) - 1) ≤ ℓcur) :
    2 ^ r * #{ρ' ∈ ρ.extensions ℓcur |
        ¬ GoodDepthTree (Dprev + ((Dprev + r + b) / b) * (2 * b + (2 * b - 1) - 1))
          (2 * b) p (j + 2) ρ'} ≤
      #(ρ.extensions ℓcur) := by
  set m := 2 * b
  set acur := (Dprev + r + b) / b
  set Δ := acur * (m + (m - 1) - 1)
  have hm : 2 ≤ m := by omega
  obtain ⟨T, hTd, hT⟩ := hGρ
  set L := (univ : Finset (BitString n)).image fun x => T.eval (ρ.fill x)
  have hLcard : #L ≤ 2 ^ Dprev := card_image_tree_eval_le T hTd ρ
  have hbad_sub : {ρ' ∈ ρ.extensions ℓcur | ¬ GoodDepthTree (Dprev + Δ) m p (j + 2) ρ'} ⊆
      L.biUnion fun σ => {ρ' ∈ ρ.extensions ℓcur |
        Compatible σ ρ' ∧ ¬ GoodDepthTree Δ m p (j + 2) (join σ ρ')} := by
    intro ρ' hρ'
    obtain ⟨hρ'ext, hnotG⟩ := mem_filter.1 hρ'
    by_contra hnone
    apply hnotG
    have hall : ∀ σ ∈ L, Compatible σ ρ' → GoodDepthTree Δ m p (j + 2) (join σ ρ') := fun σ hσ hc =>
      by_contra fun hbadσ => hnone (mem_biUnion.2 ⟨σ, hσ, mem_filter.2 ⟨hρ'ext, hc, hbadσ⟩⟩)
    let fTree : PartialAssignment (Fin n) → DecisionTree (Fin n) (PartialAssignment (Fin n)) :=
      fun σ => if h : σ ∈ L ∧ Compatible σ ρ' then (hall σ h.1 h.2).choose else .leaf ρ'
    refine ⟨T.bind fTree, depth_bind_le T fTree (fun σ => by
      simp only [fTree]
      split_ifs with h
      · exact (hall σ h.1 h.2).choose_spec.1
      · exact Nat.zero_le Δ) |>.trans (Nat.add_le_add_right hTd Δ), fun x => ?_⟩
    rw [eval_bind]
    set σ := T.eval (ρ.fill (ρ'.fill x))
    have hσL : σ ∈ L := mem_image.2 ⟨ρ'.fill x, mem_univ _, rfl⟩
    have hhext : ρ'.Extends ρ := (PartialAssignment.mem_extensions.1 hρ'ext).1
    obtain ⟨hcomp, hjoinfill⟩ := compatible_and_fill_join hhext (hT (ρ'.fill x)).2.1
    rw [show T.eval (ρ'.fill x) = σ by simp only [σ, PartialAssignment.fill_fill_of_extends hhext],
      show fTree σ = (hall σ hσL hcomp).choose from dite_eq_left ⟨hσL, hcomp⟩]
    obtain ⟨hextτ, hfillτ, hshτ⟩ := (hall σ hσL hcomp).choose_spec.2 x
    rw [hjoinfill] at hextτ hfillτ hshτ
    exact ⟨hextτ.trans (join_extends_right hcomp), hfillτ, hshτ⟩
  have hleaf_bound (σ : PartialAssignment (Fin n)) (hσL : σ ∈ L) :
      (2 ^ m) ^ acur * #{ρ' ∈ ρ.extensions ℓcur |
          Compatible σ ρ' ∧ ¬ GoodDepthTree Δ m p (j + 2) (join σ ρ')} ≤
        2 * M ^ acur * #(ρ.extensions ℓcur) := by
    obtain ⟨x₀, -, rfl⟩ := mem_image.1 hσL
    obtain ⟨hσext, -, hσsh⟩ := hT x₀
    have hFcard : #(ρ.free \ (T.eval (ρ.fill x₀)).free) ≤ Dprev :=
      (card_sdiff_free_le_depth (fun x => (hT x).2.1) x₀).trans hTd
    refine card_filter_compatible_join_le (Bad := fun τ => ¬ GoodDepthTree Δ m p (j + 2) τ)
      hσext fun U hUF hUle => ?_
    have hUcard : #U ≤ Dprev := (card_le_card hUF).trans hFcard
    have hfree_cond := mul_sub_le_free_of_leaf_extends (c := 32) (d := 2) (u := #U) hρ hσext hFcard
      hm (by omega) hℓstep ((Nat.le_add_right Dprev Δ).trans
        (hDcur_le_ℓ.trans (Nat.le_mul_of_pos_left ℓcur (by omega))))
    exact multiSwitch_leaf_step (k := m - 1) (m := m) (a := acur) (ℓ' := ℓcur - #U)
      (j := j + 1) (p := p) (σ := T.eval (ρ.fill x₀)) (by omega) hm hcard (by omega) hfree_cond
      (fun i hop hdi => by rw [Nat.sub_add_cancel (by omega)]; exact hσsh i hop hdi) (by omega)
  have hab : Dprev + r + 1 ≤ acur * b := by
    have h : b * acur + (Dprev + r + b) % b = Dprev + r + b := Nat.div_add_mod (Dprev + r + b) b
    have hlt := Nat.mod_lt (Dprev + r + b) (by omega : 0 < b)
    have hmul : b * acur = acur * b := mul_comm b acur
    omega
  have hfactor : 2 ^ r * (2 ^ Dprev * (2 * M ^ acur)) ≤ (2 ^ m) ^ acur :=
    two_pow_mul_multiSwitch_le hM2b hab
  refine Nat.le_of_mul_le_mul_left (c := (2 ^ m) ^ acur) ?_ (by positivity)
  calc (2 ^ m) ^ acur * (2 ^ r * #{ρ' ∈ ρ.extensions ℓcur |
          ¬ GoodDepthTree (Dprev + Δ) m p (j + 2) ρ'})
      ≤ 2 ^ r * ((2 ^ m) ^ acur * ∑ σ ∈ L, #{ρ' ∈ ρ.extensions ℓcur |
          Compatible σ ρ' ∧ ¬ GoodDepthTree Δ m p (j + 2) (join σ ρ')}) := by
        have := (card_le_card hbad_sub).trans card_biUnion_le
        calc (2 ^ m) ^ acur * (2 ^ r * _) = 2 ^ r * ((2 ^ m) ^ acur * _) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
    _ = 2 ^ r * ∑ σ ∈ L, (2 ^ m) ^ acur * #{ρ' ∈ ρ.extensions ℓcur |
          Compatible σ ρ' ∧ ¬ GoodDepthTree Δ m p (j + 2) (join σ ρ')} := by rw [mul_sum]
    _ ≤ 2 ^ r * ∑ _σ ∈ L, (2 * M ^ acur * #(ρ.extensions ℓcur)) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun σ hσ => hleaf_bound σ hσ)
    _ = 2 ^ r * (#L * (2 * M ^ acur)) * #(ρ.extensions ℓcur) := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ 2 ^ r * (2 ^ Dprev * (2 * M ^ acur)) * #(ρ.extensions ℓcur) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hLcard))
    _ ≤ (2 ^ m) ^ acur * #(ρ.extensions ℓcur) := Nat.mul_le_mul_right _ hfactor

open scoped Classical in
/-- Multi-stage induction: for `1 ≤ j ≤ e` and `68 * (340 * b) ^ e * (r + 2 * b) ≤ n`, at most a
`j / 2 ^ r` fraction of restrictions with `n / (34 * (34 * m) ^ (j - 1))` free coordinates fail to
satisfy `GoodDepthTree (stageDepth r b j) m p j`. -/
private theorem two_pow_mul_card_filter_not_goodDepthTree_le {n g e : ℕ}
    {p : Program signature n g} (hcard : #{i | (p.lines i).op ≠ .not} ≤ M)
    (he : 1 ≤ e)
    (hn : 68 * (340 * max 1 (Nat.clog 2 M)) ^ e * (r + 2 * max 1 (Nat.clog 2 M)) ≤ n)
    (j : ℕ) (hj1 : 1 ≤ j) (hje : j ≤ e) :
    let b := max 1 (Nat.clog 2 M)
    let m := 2 * b
    let ℓ := n / (34 * (34 * m) ^ (j - 1))
    2 ^ r * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
        ¬ GoodDepthTree (stageDepth r b j) m p j ρ} ≤
      j * #(PartialAssignment.withFree (Fin n) ℓ) := by
  set b := max 1 (Nat.clog 2 M)
  set m := 2 * b
  have hb : 1 ≤ b := le_max_left 1 _
  have hm : 2 ≤ m := by omega
  have hM2b : M ≤ 2 ^ b :=
    (Nat.le_pow_clog (by norm_num : 1 < 2) M).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right 1 _))
  have hQfact : 34 * (34 * m) ^ (e - 1) * (17 * m) * (4 * 5 ^ e * (r + m)) =
      68 * (340 * b) ^ e * (r + m) := mul_q_factor_eq he r
  have hℓj_lower (i : ℕ) (hi1 : 1 ≤ i) (hie : i ≤ e) :
      4 * 5 ^ e * (r + m) ≤ n / (34 * (34 * m) ^ (i - 1)) := by
    refine (Nat.le_div_iff_mul_le (by positivity)).2 ?_
    have hpow : (34 * m) ^ (i - 1) ≤ (34 * m) ^ (e - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc 4 * 5 ^ e * (r + m) * (34 * (34 * m) ^ (i - 1))
        ≤ 4 * 5 ^ e * (r + m) * (34 * (34 * m) ^ (e - 1) * (17 * m)) :=
          Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 34 hpow).trans
            (Nat.le_mul_of_pos_right _ (by omega)))
      _ = 68 * (340 * b) ^ e * (r + m) := by rw [← hQfact]; ring
      _ ≤ n := hn
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simp only [zero_add, Nat.sub_self, pow_zero, mul_one, one_mul]
      set ℓ₁ := n / 34
      set a₁ := (r + b) / b
      have ha₁b : 0 + r + 1 ≤ a₁ * b := by
        have h : b * a₁ + (r + b) % b = r + b := Nat.div_add_mod (r + b) b
        have hlt := Nat.mod_lt (r + b) (by omega : 0 < b)
        have hmul : b * a₁ = a₁ * b := mul_comm b a₁
        omega
      have hD₁ : stageDepth r b 1 ≤ ℓ₁ := by
        have h1 := (stageDepth_le hb r 1).trans (Nat.mul_le_mul_right _
          (show 5 ^ 1 - 1 ≤ 4 * 5 ^ e from by
            have : 1 ≤ 5 ^ e := Nat.one_le_pow _ _ (by omega); omega))
        exact h1.trans (by simpa only [Nat.sub_self, pow_zero, mul_one] using hℓj_lower 1 le_rfl he)
      have hms := multiSwitch_leaf_step (k := 1) (m := m) (a := a₁) (ℓ' := ℓ₁) (j := 0)
        (p := p) (σ := PartialAssignment.empty) le_rfl hm hcard
        (by simpa only [stageDepth, Nat.add_sub_cancel] using hD₁)
        (by
          rw [PartialAssignment.free_empty, card_univ, Fintype.card_fin]
          calc (32 * 1 + 1) * (n / 34) ≤ 34 * (n / 34) := Nat.mul_le_mul_right _ (by omega)
            _ ≤ n := Nat.mul_div_le n 34)
        (fun i hop hdi => absurd hdi (by
          have := p.cost_le_depthsWith andOrCost i
          rw [andOrCost_eq_one_of_ne_not hop] at this; omega)) (by omega)
      have hfactor : 2 ^ r * (2 * M ^ a₁) ≤ (2 ^ m) ^ a₁ := by
        simpa only [pow_zero, one_mul] using two_pow_mul_multiSwitch_le hM2b ha₁b
      have hD1_eq : stageDepth r b 1 = a₁ * (m + 1 - 1) := by
        simp only [stageDepth, Nat.add_sub_cancel, m, a₁]
      refine Nat.le_of_mul_le_mul_left (c := (2 ^ m) ^ a₁) ?_ (by positivity)
      calc (2 ^ m) ^ a₁ * (2 ^ r * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ₁ |
              ¬ GoodDepthTree (stageDepth r b 1) m p 1 ρ})
          = 2 ^ r * ((2 ^ m) ^ a₁ * #{ρ ∈ PartialAssignment.empty.extensions ℓ₁ |
              ¬ GoodDepthTree (a₁ * (m + 1 - 1)) m p (0 + 1) ρ}) := by
            rw [hD1_eq, zero_add]; simp only [PartialAssignment.withFree]; ring
        _ ≤ 2 ^ r * (2 * M ^ a₁ * #(PartialAssignment.withFree (Fin n) ℓ₁)) :=
            Nat.mul_le_mul_left _ hms
        _ = 2 ^ r * (2 * M ^ a₁) * #(PartialAssignment.withFree (Fin n) ℓ₁) := by ring
        _ ≤ (2 ^ m) ^ a₁ * #(PartialAssignment.withFree (Fin n) ℓ₁) :=
            Nat.mul_le_mul_right _ hfactor
    | succ j =>
      set ℓprev := n / (34 * (34 * m) ^ j)
      set ℓcur := n / (34 * (34 * m) ^ (j + 1))
      set Dprev := stageDepth r b (j + 1)
      have hDcur_eq : stageDepth r b (j + 2) =
          Dprev + ((Dprev + r + b) / b) * (m + (m - 1) - 1) := by
        simp only [stageDepth, Dprev, m]; congr 2; omega
      have hℓstep : (34 * m) * ℓcur ≤ ℓprev := by
        have hdiv : ℓcur = ℓprev / (34 * m) := by
          simp only [ℓcur, ℓprev, pow_succ, ← mul_assoc, ← Nat.div_div_eq_div_mul]
        exact hdiv ▸ Nat.mul_div_le ℓprev (34 * m)
      have hℓle : ℓcur ≤ ℓprev := (Nat.le_mul_of_pos_left ℓcur (by omega)).trans hℓstep
      have hih := ih (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hih ⊢
      refine PartialAssignment.mul_card_filter_withFree_le hℓle (Nat.div_le_self n _) hih
        (fun ρ hρ hgood => ?_) le_rfl
      have hDcur_le_ℓ : Dprev + ((Dprev + r + b) / b) * (m + (m - 1) - 1) ≤ ℓcur := by
        rw [← hDcur_eq]
        have h1 := (stageDepth_le hb r (j + 2)).trans (Nat.mul_le_mul_right _
          (show 5 ^ (j + 2) - 1 ≤ 4 * 5 ^ e from by
            have : 5 ^ (j + 2) ≤ 5 ^ e := Nat.pow_le_pow_right (by omega) hje; omega))
        exact h1.trans (hℓj_lower (j + 2) (by omega) hje)
      rw [hDcur_eq, one_mul]
      exact multiSwitch_stage_step hb hM2b hcard hρ (not_not.1 hgood) hℓstep hDcur_le_ℓ

/-- Single-wire top-gate switching at a leaf `σ` where every AND/OR gate of depth at most `j` is
`m`-shallow (`2 ≤ m ≤ s`). -/
private theorem two_pow_mul_card_filter_not_shallow_wire {n g m s j ℓ' : ℕ}
    {p : Program signature n g} {σ : PartialAssignment (Fin n)} (hm : 2 ≤ m) (hms : m ≤ s)
    (hsℓ' : s ≤ ℓ') (hfree : (16 * (m - 1) + 1) * ℓ' ≤ #σ.free)
    (hgood : ∀ i : Fin g, (p.lines i).op ≠ .not → p.depthsWith andOrCost i ≤ j →
      Shallow m σ fun z => p.eval interpretation z i)
    (w : Wire n g) (hw : p.wireDepthsWith andOrCost w ≤ j + 1) :
    2 ^ s * #{τ ∈ σ.extensions ℓ' | ¬ Shallow s τ fun z => p.trace interpretation z w} ≤
      #(σ.extensions ℓ') := by
  refine p.wire_induction (P := fun w => p.wireDepthsWith andOrCost w ≤ j + 1 →
      2 ^ s * #{τ ∈ σ.extensions ℓ' | ¬ Shallow s τ fun z => p.trace interpretation z w} ≤
        #(σ.extensions ℓ'))
    ?_ ?_ w hw
  · intro i _
    have h0 : {τ ∈ σ.extensions ℓ' | ¬ Shallow s τ fun z => p.trace interpretation z (.input i)} =
        ∅ :=
      filter_eq_empty_iff.2 fun τ _ => not_not.2 (by
        simpa only [Program.trace_input] using shallow_proj (by omega) τ i)
    rw [h0, card_empty, mul_zero]
    exact Nat.zero_le _
  · intro i ih hi
    by_cases hop : (p.lines i).op = .not
    · have h0lt : 0 < (p.lines i).op.arity := by rw [hop]; exact Nat.zero_lt_one
      have hle : p.wireDepthsWith andOrCost ((p.lines i).wires ⟨0, h0lt⟩) ≤ j + 1 :=
        (Nat.le_add_right _ _).trans ((p.wireDepthsWith_lines_add_le andOrCost i _).trans hi)
      have heq : (fun z => p.trace interpretation z (.gate i)) =
          fun z => !p.trace interpretation z ((p.lines i).wires ⟨0, h0lt⟩) :=
        funext fun z => (p.trace_gate interpretation z i).trans
          (interpretation_of_op_eq_not hop (p.trace interpretation z))
      have hsub :
          {τ ∈ σ.extensions ℓ' | ¬ Shallow s τ fun z => p.trace interpretation z (.gate i)} ⊆
          {τ ∈ σ.extensions ℓ' |
            ¬ Shallow s τ fun z => p.trace interpretation z ((p.lines i).wires ⟨0, h0lt⟩)} := by
        intro τ hτ
        obtain ⟨h1, h2⟩ := mem_filter.1 hτ
        exact mem_filter.2 ⟨h1, fun hsh => h2 (heq ▸ hsh.not)⟩
      exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans (ih _ hle)
    · by_cases hlow : p.depthsWith andOrCost i ≤ j
      · have h0 : {τ ∈ σ.extensions ℓ' |
            ¬ Shallow s τ fun z => p.trace interpretation z (.gate i)} = ∅ :=
          filter_eq_empty_iff.2 fun τ hτ => not_not.2
            (((hgood i hop hlow).of_le hms).mono (PartialAssignment.mem_extensions.1 hτ).1)
        rw [h0, card_empty, mul_zero]
        exact Nat.zero_le _
      · have hargs : ∀ a, Shallow ((m - 1) + 1) σ fun z =>
            p.trace interpretation z ((p.lines i).wires a) := fun a => by
          rw [Nat.sub_add_cancel (by omega)]
          have hlt := p.wireDepthsWith_lines_add_le andOrCost i a
          rw [andOrCost_eq_one_of_ne_not hop] at hlt
          have hdi : p.depthsWith andOrCost i ≤ j + 1 := hi
          exact shallow_trace_of_forall_ne_not hm hgood _ (by omega)
        have hgate : (fun z => p.trace interpretation z (.gate i)) = fun z =>
            interpretation (p.lines i).op fun a => p.trace interpretation z ((p.lines i).wires a) :=
          funext fun z => (p.trace_gate interpretation z i).trans rfl
        rw [hgate]
        exact two_pow_mul_card_filter_not_shallow_le_of_ne_not hop hargs hsℓ' hfree

open scoped Classical in
/-- Top-gate leaf-stitching step: given a restriction `ρ` with `GoodDepthTree Dprev m p e ρ`,
stitching the leaf switching trees yields a `(2 * Dprev + r + m)`-shallow tree for the circuit
output on all but a `2 ^ (-r)` fraction of `ρ.extensions ℓ`. -/
private theorem topGate_leaf_stitch_step {m ℓprev ℓ Dprev e : ℕ}
    (C : Cslib.Circuits.Circuit signature n 1) {ρ : PartialAssignment (Fin n)}
    (hm : 2 ≤ m) (hρ : ρ ∈ PartialAssignment.withFree (Fin n) ℓprev)
    (hGρ : GoodDepthTree Dprev m C.program e ρ)
    (hcout : C.program.wireDepthsWith andOrCost (C.outputs 0) ≤ e + 1)
    (hℓstep : (17 * m) * ℓ ≤ ℓprev) (hsℓ : 2 * Dprev + r + m ≤ ℓ) :
    2 ^ r * #{ρ' ∈ ρ.extensions ℓ |
        ¬ Shallow (2 * Dprev + r + m) ρ' fun x => C.eval interpretation x 0} ≤
      #(ρ.extensions ℓ) := by
  set s := 2 * Dprev + r + m
  set stop := Dprev + r + m
  obtain ⟨T, hTd, hT⟩ := hGρ
  set L := (univ : Finset (BitString n)).image fun x => T.eval (ρ.fill x)
  have hLcard : #L ≤ 2 ^ Dprev := card_image_tree_eval_le T hTd ρ
  have hsub : {ρ' ∈ ρ.extensions ℓ | ¬ Shallow s ρ' fun x => C.eval interpretation x 0} ⊆
      L.biUnion fun σ => {ρ' ∈ ρ.extensions ℓ |
        Compatible σ ρ' ∧ ¬ Shallow stop (join σ ρ') fun x => C.eval interpretation x 0} := by
    intro ρ' hρ'
    obtain ⟨hρ'ext, hdeep⟩ := mem_filter.1 hρ'
    by_contra hnone
    apply hdeep
    have hall : ∀ σ ∈ L, Compatible σ ρ' →
        Shallow stop (join σ ρ') fun x => C.eval interpretation x 0 := fun σ hσ hc =>
      by_contra fun hbadσ => hnone (mem_biUnion.2 ⟨σ, hσ, mem_filter.2 ⟨hρ'ext, hc, hbadσ⟩⟩)
    let fTree : PartialAssignment (Fin n) → DecisionTree (Fin n) Bool := fun σ =>
      if h : σ ∈ L ∧ Compatible σ ρ' then (hall σ h.1 h.2).exists_tree.choose else .leaf false
    set T_out : DecisionTree (Fin n) Bool := (T.bind fTree).restrict ρ'
    have hcomp : T_out.Computes fun x => C.eval interpretation (ρ'.fill x) 0 := fun x => by
      rw [eval_restrict, eval_bind]
      have hhext : ρ'.Extends ρ := (PartialAssignment.mem_extensions.1 hρ'ext).1
      set σ := T.eval (ρ.fill (ρ'.fill x))
      have hσL : σ ∈ L := mem_image.2 ⟨ρ'.fill x, mem_univ _, rfl⟩
      obtain ⟨hcomp, hjoinfill⟩ := compatible_and_fill_join hhext (hT (ρ'.fill x)).2.1
      rw [show T.eval (ρ'.fill x) = σ by
            simp only [σ, PartialAssignment.fill_fill_of_extends hhext],
        show fTree σ = (hall σ hσL hcomp).exists_tree.choose from dite_eq_left ⟨hσL, hcomp⟩,
        (hall σ hσL hcomp).exists_tree.choose_spec.1,
        fill_fill_of_extends_right (join_extends_right hcomp), hjoinfill]
    have hdepth_out : T_out.depth < s := by
      have h1 : T_out.depth ≤ (T.bind fTree).depth := depth_restrict_le ρ' (T.bind fTree)
      have h2 := depth_bind_le T fTree (d := stop - 1) fun σ => by
        simp only [fTree]
        split_ifs with h
        · have hlt := (hall σ h.1 h.2).exists_tree.choose_spec.2; omega
        · exact Nat.zero_le _
      dsimp only [s, stop] at h1 h2 ⊢
      omega
    exact (complexity_le_depth hcomp).trans_lt hdepth_out
  have hleaf_bound (σ : PartialAssignment (Fin n)) (hσL : σ ∈ L) :
      2 ^ stop * #{ρ' ∈ ρ.extensions ℓ |
          Compatible σ ρ' ∧ ¬ Shallow stop (join σ ρ') fun x => C.eval interpretation x 0} ≤
        1 * #(ρ.extensions ℓ) := by
    obtain ⟨x₀, -, rfl⟩ := mem_image.1 hσL
    obtain ⟨hσext, -, hσsh⟩ := hT x₀
    have hFcard : #(ρ.free \ (T.eval (ρ.fill x₀)).free) ≤ Dprev :=
      (card_sdiff_free_le_depth (fun x => (hT x).2.1) x₀).trans hTd
    refine card_filter_compatible_join_le
      (Bad := fun τ => ¬ Shallow stop τ fun x => C.eval interpretation x 0)
      hσext fun U hUF hUle => ?_
    have hUcard : #U ≤ Dprev := (card_le_card hUF).trans hFcard
    have hfree_cond := mul_sub_le_free_of_leaf_extends (c := 16) (d := 1) (u := #U) hρ hσext hFcard
      hm (by omega) hℓstep ((show Dprev ≤ s by omega).trans
        (hsℓ.trans (by rw [one_mul]; exact Nat.le_mul_of_pos_left ℓ (by omega))))
    rw [one_mul]
    exact two_pow_mul_card_filter_not_shallow_wire (j := e) hm (by omega) (by omega) hfree_cond
      hσsh (C.outputs 0) hcout
  have h2pow : 2 ^ r * 2 ^ Dprev ≤ 2 ^ stop := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ Dprev) ?_ (by positivity)
  calc 2 ^ Dprev * (2 ^ r * #{ρ' ∈ ρ.extensions ℓ |
          ¬ Shallow s ρ' fun x => C.eval interpretation x 0})
      = (2 ^ r * 2 ^ Dprev) * #{ρ' ∈ ρ.extensions ℓ |
          ¬ Shallow s ρ' fun x => C.eval interpretation x 0} := by ring
    _ ≤ 2 ^ stop * #{ρ' ∈ ρ.extensions ℓ |
          ¬ Shallow s ρ' fun x => C.eval interpretation x 0} := Nat.mul_le_mul_right _ h2pow
    _ ≤ 2 ^ stop * ∑ σ ∈ L, #{ρ' ∈ ρ.extensions ℓ |
          Compatible σ ρ' ∧ ¬ Shallow stop (join σ ρ') fun x => C.eval interpretation x 0} :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ σ ∈ L, 2 ^ stop * #{ρ' ∈ ρ.extensions ℓ |
          Compatible σ ρ' ∧ ¬ Shallow stop (join σ ρ') fun x => C.eval interpretation x 0} :=
        mul_sum _ _ _
    _ ≤ ∑ _σ ∈ L, (1 * #(ρ.extensions ℓ)) := sum_le_sum fun σ hσ => hleaf_bound σ hσ
    _ = #L * #(ρ.extensions ℓ) := by rw [sum_const, smul_eq_mul, one_mul]
    _ ≤ 2 ^ Dprev * #(ρ.extensions ℓ) := Nat.mul_le_mul_right _ hLcard

open scoped Classical in
/-- Master `AC⁰` collapse theorem: after `d - 1` multi-switching stages and one top-gate stage,
at most a `d / 2 ^ r` fraction of restrictions with `ℓ = n / Q` free bits leave `C` `s`-deep. -/
private theorem card_filter_not_shallow_ac0_le (C : Cslib.Circuits.Circuit signature n 1)
    (hd : 1 ≤ d) (hdepth : C.depthWith andOrCost ≤ d)
    (hcard : #(univ.filter fun g : Fin C.size => (C.program.lines g).op ≠ .not) ≤ M)
    (hn : 68 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * (r + 2 * max 1 (Nat.clog 2 M)) ≤ n) :
    let b := max 1 (Nat.clog 2 M)
    let m := 2 * b
    let Q := if d = 1 then 17 else 34 * (34 * m) ^ (d - 2) * (17 * m)
    let ℓ := n / Q
    let s := 2 * stageDepth r b (d - 1) + r + m
    s ≤ ℓ ∧ ℓ ≤ n ∧ s ≤ 2 * 5 ^ (d - 1) * (r + m) ∧
      Q * (4 * 5 ^ (d - 1) * (r + m)) = 68 * (340 * b) ^ (d - 1) * (r + m) ∧
      2 ^ r * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
          ¬ Shallow s ρ fun x => C.eval interpretation x 0} ≤
        d * #(PartialAssignment.withFree (Fin n) ℓ) := by
  set b := max 1 (Nat.clog 2 M)
  set m := 2 * b
  set Q := if d = 1 then 17 else 34 * (34 * m) ^ (d - 2) * (17 * m)
  set ℓ := n / Q
  set Dprev := stageDepth r b (d - 1)
  set s := 2 * Dprev + r + m
  have hb : 1 ≤ b := le_max_left 1 _
  have hm : 2 ≤ m := by omega
  have hQeq : Q * (4 * 5 ^ (d - 1) * (r + m)) = 68 * (340 * b) ^ (d - 1) * (r + m) := by
    by_cases hd1 : d = 1
    · subst hd1
      simp only [Q, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
      ring
    · simp only [Q, hd1, ↓reduceIte, show d - 2 = d - 1 - 1 by omega]
      exact mul_q_factor_eq (by omega) r
  have hQpos : 0 < Q := by
    by_cases hd1 : d = 1
    · simp only [Q, hd1, ↓reduceIte]
      omega
    · simp only [Q, hd1, ↓reduceIte]
      positivity
  have hℓlower : 4 * 5 ^ (d - 1) * (r + m) ≤ ℓ :=
    (Nat.le_div_iff_mul_le hQpos).2 (by
      rw [mul_comm, hQeq]
      exact hn)
  have hDprev_le : Dprev ≤ (5 ^ (d - 1) - 1) * (r + m) := stageDepth_le hb r (d - 1)
  have hs_bound : s ≤ 2 * 5 ^ (d - 1) * (r + m) := by
    have h5pos : 1 ≤ 5 ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    have h1 : 2 * (5 ^ (d - 1) - 1) + 1 ≤ 2 * 5 ^ (d - 1) := by omega
    calc s = 2 * Dprev + (r + m) := by omega
      _ ≤ 2 * ((5 ^ (d - 1) - 1) * (r + m)) + (r + m) := by gcongr
      _ = (2 * (5 ^ (d - 1) - 1) + 1) * (r + m) := by ring
      _ ≤ 2 * 5 ^ (d - 1) * (r + m) := Nat.mul_le_mul_right _ h1
  have hsℓ : s ≤ ℓ := hs_bound.trans (by
    calc 2 * 5 ^ (d - 1) * (r + m) ≤ 4 * 5 ^ (d - 1) * (r + m) := by
          gcongr
          omega
      _ ≤ ℓ := hℓlower)
  have hℓn : ℓ ≤ n := Nat.div_le_self n Q
  have hcout : C.program.wireDepthsWith andOrCost (C.outputs 0) ≤ d :=
    (C.wireDepthsWith_outputs_le_depthWith andOrCost 0).trans hdepth
  refine ⟨hsℓ, hℓn, hs_bound, hQeq, ?_⟩
  by_cases hd1 : d = 1
  · subst hd1
    have hQ17 : Q = 17 := ite_eq_left rfl
    have htop := two_pow_mul_card_filter_not_shallow_wire (m := 2) (s := s) (j := 0) (ℓ' := ℓ)
      (p := C.program) (σ := PartialAssignment.empty) le_rfl (by omega) hsℓ
      (by
        rw [PartialAssignment.free_empty, card_univ, Fintype.card_fin]
        simpa only [ℓ, hQ17] using Nat.mul_div_le n 17)
      (fun i hop hi => absurd hi (by
        have := C.program.cost_le_depthsWith andOrCost i
        rw [andOrCost_eq_one_of_ne_not hop] at this
        omega)) (C.outputs 0) hcout
    rw [one_mul]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans htop
  · set e := d - 1
    have hprev_stage := two_pow_mul_card_filter_not_goodDepthTree_le (p := C.program) hcard
      (by omega : 1 ≤ e) hn e (by omega) le_rfl
    set ℓprev := n / (34 * (34 * m) ^ (e - 1))
    have hℓ_div : ℓ = ℓprev / (17 * m) := by
      simp only [ℓ, ℓprev, Q, hd1, ↓reduceIte, e, show d - 1 - 1 = d - 2 by omega,
        ← Nat.div_div_eq_div_mul]
    have hℓstep : (17 * m) * ℓ ≤ ℓprev := hℓ_div ▸ Nat.mul_div_le ℓprev (17 * m)
    have hℓle : ℓ ≤ ℓprev := (Nat.le_mul_of_pos_left ℓ (by omega)).trans hℓstep
    refine PartialAssignment.mul_card_filter_withFree_le (H := 1) hℓle (Nat.div_le_self n _)
      hprev_stage (fun ρ hρ hgood => ?_) (by dsimp only [e]; omega)
    rw [one_mul]
    exact topGate_leaf_stitch_step C hm hρ (not_not.1 hgood) (by omega) hℓstep hsℓ

/-- **Optimal-exponent `AC⁰` parity correlation bound** (J. Håstad, 2014): a circuit of AND/OR
depth (`Circuit.depthWith andOrCost`, negations free) at most `d ≥ 1` with at most `M` AND/OR gates
has parity correlation at most `d / 2 ^ r` whenever
`68 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * (r + 2 * max 1 (Nat.clog 2 M)) ≤ n` (explicit
formalization constants). -/
theorem abs_expect_signVal_mul_parity_le_hastad2014 (C : Cslib.Circuits.Circuit signature n 1)
    (hd : 1 ≤ d) (hdepth : C.depthWith andOrCost ≤ d)
    (hcard : #(univ.filter fun g : Fin C.size => (C.program.lines g).op ≠ .not) ≤ M)
    (hr : 68 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * (r + 2 * max 1 (Nat.clog 2 M)) ≤ n) :
    |𝔼 x, signVal (C.eval interpretation x 0) * signVal (Cslib.parity n x)| ≤ (d : ℝ) / 2 ^ r := by
  obtain ⟨hsℓ, hℓn, -, -, hbad⟩ := card_filter_not_shallow_ac0_le C hd hdepth hcard hr
  set b := max 1 (Nat.clog 2 M)
  set m := 2 * b
  set Q := if d = 1 then 17 else 34 * (34 * m) ^ (d - 2) * (17 * m)
  set ℓ := n / Q
  set s := 2 * stageDepth r b (d - 1) + r + m
  have hWpos : (0 : ℝ) < #(PartialAssignment.withFree (Fin n) ℓ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓn) (by positivity)
  have hbadR : (2 : ℝ) ^ r * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ |
      ¬ Shallow s ρ fun x => C.eval interpretation x 0} ≤
      (d : ℝ) * #(PartialAssignment.withFree (Fin n) ℓ) := by
    exact_mod_cast hbad
  refine (abs_expect_signVal_mul_parity_le_of_withFree
    (fun x => C.eval interpretation x 0) hsℓ hℓn).trans ?_
  rw [div_le_div_iff₀ hWpos (by positivity)]
  linarith

/-- Generic LMN subsampling bridge: if at most a `G / 2 ^ r` fraction of restrictions with `ℓ` free
bits leave `f` `s`-deep and `max 8 (2 * s) * n ≤ (t + 1) * ℓ`, then the Fourier weight of `f` above
degree `t` is at most `2 * G / 2 ^ r`. -/
private theorem sum_fourierCoeff_sq_le_of_withFree {f : BooleanFunction n} {s ℓ G : ℕ}
    (hn0 : 0 < n) (hℓn : ℓ ≤ n) (hμ : 8 * n ≤ (t + 1) * ℓ) (hm : 2 * s * n ≤ (t + 1) * ℓ)
    (hbad : 2 ^ r * #{ρ ∈ PartialAssignment.withFree (Fin n) ℓ | ¬ Shallow s ρ f} ≤
      G * #(PartialAssignment.withFree (Fin n) ℓ)) :
    ∑ U with t < #U, fourierCoeff (fun x => signVal (f x)) U ^ 2 ≤ 2 * (G : ℝ) / 2 ^ r := by
  let w (U : Finset (Fin n)) : ℝ := fourierCoeff (fun x => signVal (f x)) U ^ 2
  set bad := (PartialAssignment.withFree (Fin n) ℓ).filter fun ρ => ¬ Shallow s ρ f
  have hpt (J : Finset (Fin n)) (z : BitString n) :
      ∑ S with s ≤ #S, fourierCoeff (fun x => signVal (f (J.piecewise x z))) S ^ 2 ≤
        if Shallow s (PartialAssignment.outside J z) f then (0 : ℝ) else 1 := by
    split_ifs with hsh
    · obtain ⟨T, hT, hTd⟩ := hsh.exists_tree
      have hfn : (fun x => signVal (f (J.piecewise x z))) = fun x => signVal (T.eval x) :=
        funext fun x => by rw [hT, PartialAssignment.fill_outside]
      exact (sum_eq_zero fun S hS => by
        rw [hfn, DecisionTree.fourierCoeff_eq_zero_of_depth_lt signVal T
          (hTd.trans_le (mem_filter.1 hS).2), zero_pow (by norm_num)]).le
    · exact sum_fourierCoeff_sq_signVal_le_one (fun x => f (J.piecewise x z)) _
  have hJ_bound (J : Finset (Fin n)) :
      ∑ U with s ≤ #(U ∩ J), w U ≤
        (#{z : BitString n | ¬ Shallow s (PartialAssignment.outside J z) f} : ℝ) / 2 ^ n := by
    rw [← expect_sum_fourierCoeff_piecewise_sq (fun x => signVal (f x)) J s]
    calc 𝔼 z, ∑ S with s ≤ #S, fourierCoeff (fun x => signVal (f (J.piecewise x z))) S ^ 2
        ≤ 𝔼 z : BitString n, (if Shallow s (PartialAssignment.outside J z) f then (0 : ℝ) else 1) :=
          expect_le_expect fun z _ => hpt J z
      _ = _ := by
          rw [expect_eq_sum_div_card, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul,
            mul_one, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Nat.cast_pow, Nat.cast_ofNat]
  set P := (univ : Finset (Fin n)).powersetCard ℓ
  have hupper : ∑ J ∈ P, ∑ U with s ≤ #(U ∩ J), w U ≤ (2 ^ ℓ * #bad : ℝ) / 2 ^ n :=
    calc ∑ J ∈ P, ∑ U with s ≤ #(U ∩ J), w U
        ≤ ∑ J ∈ P, (#{z : BitString n |
            ¬ Shallow s (PartialAssignment.outside J z) f} : ℝ) / 2 ^ n :=
          sum_le_sum fun J _ => hJ_bound J
      _ = (2 ^ ℓ * #bad : ℝ) / 2 ^ n := by
          rw [← sum_div]
          congr 1
          exact_mod_cast PartialAssignment.sum_card_filter_outside (fun ρ => ¬ Shallow s ρ f) ℓ
  have hlower : (n.choose ℓ : ℝ) / 2 * ∑ U with t < #U, w U ≤
      ∑ J ∈ P, ∑ U with s ≤ #(U ∩ J), w U := by
    have hcomm : ∑ J ∈ P, ∑ U with s ≤ #(U ∩ J), w U =
        ∑ U, (#{J ∈ P | s ≤ #(U ∩ J)} : ℝ) * w U := by
      trans ∑ U, ∑ J ∈ P, if s ≤ #(U ∩ J) then w U else 0
      · rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_filter ..
      · exact sum_congr rfl fun U _ => by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    rw [hcomm, mul_sum, sum_filter]
    refine sum_le_sum fun U _ => ?_
    split_ifs with hU
    · have hU1 : t + 1 ≤ #U := hU
      have hsmall : 2 * #{J ∈ P | #(U ∩ J) < s} ≤ n.choose ℓ := by
        have h1 := two_mul_card_filter_card_inter_lt_le (s := (univ : Finset (Fin n))) (U := U)
          (ℓ := ℓ) (m := s) (subset_univ U) (by rw [card_univ, Fintype.card_fin]; exact hn0)
          (by rw [card_univ, Fintype.card_fin]; exact hμ.trans (Nat.mul_le_mul_right ℓ hU1))
          (by rw [card_univ, Fintype.card_fin]; exact hm.trans (Nat.mul_le_mul_right ℓ hU1))
        simpa only [P, card_univ, Fintype.card_fin] using h1
      have htot := card_filter_add_card_filter_not (s := P) (fun J => s ≤ #(U ∩ J))
      have hPcard : #P = n.choose ℓ := by
        simp only [P, card_powersetCard, card_univ, Fintype.card_fin]
      rw [filter_congr fun _ _ => not_le, hPcard] at htot
      have hbig : n.choose ℓ ≤ 2 * #{J ∈ P | s ≤ #(U ∩ J)} := by omega
      have hw0 : 0 ≤ w U := sq_nonneg _
      cast_nlinarith
    · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hcomb := hlower.trans hupper
  have hbadR : (2 : ℝ) ^ r * #bad ≤ (G : ℝ) * ((n.choose ℓ : ℝ) * 2 ^ (n - ℓ)) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin] at hbad
    exact_mod_cast hbad
  have h2n : (2 : ℝ) ^ ℓ * 2 ^ (n - ℓ) = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hℓn]
  have hNR : (0 : ℝ) < (n.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓn
  rw [le_div_iff₀ (by positivity)] at hcomb ⊢
  have h4 : (n.choose ℓ : ℝ) / 2 * (∑ U with t < #U, w U) * 2 ^ r * 2 ^ n ≤
      (G : ℝ) * (n.choose ℓ : ℝ) * 2 ^ n :=
    calc (n.choose ℓ : ℝ) / 2 * (∑ U with t < #U, w U) * 2 ^ r * 2 ^ n
        = ((n.choose ℓ : ℝ) / 2 * (∑ U with t < #U, w U) * 2 ^ n) * 2 ^ r := by ring
      _ ≤ 2 ^ ℓ * #bad * 2 ^ r := by gcongr
      _ = 2 ^ ℓ * (2 ^ r * #bad) := by ring
      _ ≤ 2 ^ ℓ * ((G : ℝ) * ((n.choose ℓ : ℝ) * 2 ^ (n - ℓ))) :=
          mul_le_mul_of_nonneg_left hbadR (pow_nonneg zero_le_two ℓ)
      _ = (G : ℝ) * (n.choose ℓ : ℝ) * 2 ^ n := by rw [← h2n]; ring
  nlinarith [le_of_mul_le_mul_right h4 (pow_pos two_pos n)]

/-- **Tal's optimal-exponent `AC⁰` Fourier tail bound** [Tal2017]: for a circuit of AND/OR depth
(`Circuit.depthWith andOrCost`, negations free) at most `d ≥ 1` and size at most `M`, whenever
`272 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * (r + 2 * max 1 (Nat.clog 2 M)) ≤ t + 1` (explicit
formalization constants), the Fourier weight on sets of size greater than `t` is at most
`2 * d / 2 ^ r`. -/
theorem sum_fourierCoeff_sq_le_tal (C : Cslib.Circuits.Circuit signature n 1) (hd : 1 ≤ d)
    (hdepth : C.depthWith andOrCost ≤ d) (hsize : C.size ≤ M)
    (ht : 272 * (340 * max 1 (Nat.clog 2 M)) ^ (d - 1) * (r + 2 * max 1 (Nat.clog 2 M)) ≤ t + 1) :
    ∑ U with t < #U, fourierCoeff (fun x => signVal (C.eval interpretation x 0)) U ^ 2 ≤
      2 * d / 2 ^ r := by
  rcases le_or_gt n t with hnt | htn
  · rw [sum_eq_zero fun U hU => absurd ((mem_filter.1 hU).2.trans_le
      ((card_le_univ U).trans (by rw [Fintype.card_fin]; exact hnt))) (lt_irrefl t)]
    positivity
  set b := max 1 (Nat.clog 2 M)
  set m := 2 * b
  have hb : 1 ≤ b := le_max_left 1 _
  have hm : 2 ≤ m := by omega
  have hcard : #(univ.filter fun g : Fin C.size => (C.program.lines g).op ≠ .not) ≤ M :=
    ((card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])).trans hsize
  have hn : 68 * (340 * b) ^ (d - 1) * (r + m) ≤ n := by
    have h4 : 68 * (340 * b) ^ (d - 1) * (r + m) ≤ 272 * (340 * b) ^ (d - 1) * (r + m) := by
      gcongr; omega
    exact h4.trans (ht.trans htn)
  obtain ⟨hsℓ, hℓn, hs_bound, hQeq, hbad⟩ :=
    card_filter_not_shallow_ac0_le C hd hdepth hcard hn
  set Q := if d = 1 then 17 else 34 * (34 * m) ^ (d - 2) * (17 * m)
  set ℓ := n / Q
  set s := 2 * stageDepth r b (d - 1) + r + m
  have hQpos : 0 < Q := by
    by_cases hd1 : d = 1
    · simp only [Q, hd1, ↓reduceIte]; omega
    · simp only [Q, hd1, ↓reduceIte]; positivity
  have hℓpos : 1 ≤ ℓ := (show 1 ≤ s by omega).trans hsℓ
  have hn_le : n ≤ 2 * Q * ℓ := by
    calc n ≤ Q * (ℓ + 1) := (Nat.lt_mul_div_succ n hQpos).le
      _ ≤ Q * (2 * ℓ) := Nat.mul_le_mul_left Q (by omega)
      _ = 2 * Q * ℓ := by ring
  have h4s : 2 * s ≤ 4 * 5 ^ (d - 1) * (r + m) :=
    calc 2 * s ≤ 2 * (2 * 5 ^ (d - 1) * (r + m)) := Nat.mul_le_mul_left 2 hs_bound
      _ = 4 * 5 ^ (d - 1) * (r + m) := by ring
  have h8 : 8 ≤ 4 * 5 ^ (d - 1) * (r + m) := by
    have h5 : 1 ≤ 5 ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    have hrm : 2 ≤ r + m := by omega
    nlinarith
  have hkey : (4 * 5 ^ (d - 1) * (r + m)) * n ≤ (t + 1) * ℓ :=
    calc (4 * 5 ^ (d - 1) * (r + m)) * n
        ≤ (4 * 5 ^ (d - 1) * (r + m)) * (2 * Q * ℓ) := Nat.mul_le_mul_left _ hn_le
      _ = 2 * (Q * (4 * 5 ^ (d - 1) * (r + m))) * ℓ := by ring
      _ = 2 * (68 * (340 * b) ^ (d - 1) * (r + m)) * ℓ := by rw [hQeq]
      _ ≤ 272 * (340 * b) ^ (d - 1) * (r + m) * ℓ := by
          have h2le : 2 * (68 * (340 * b) ^ (d - 1) * (r + m)) ≤
              272 * (340 * b) ^ (d - 1) * (r + m) := by ring_nf; omega
          exact Nat.mul_le_mul_right ℓ h2le
      _ ≤ (t + 1) * ℓ := Nat.mul_le_mul_right ℓ ht
  exact sum_fourierCoeff_sq_le_of_withFree (by omega) hℓn
    ((Nat.mul_le_mul_right n h8).trans hkey) ((Nat.mul_le_mul_right n h4s).trans hkey) hbad

end AC0Collapse

/-! ### Part 3: Linear-depth-exponent Braverman fooling and sandwiching -/

section LinearExpFooling

private theorem poly_le_two_pow_five_mul {q : ℕ} (hq : 1 ≤ q) :
    q * (8 * q + 16) + 5 ≤ 2 ^ (5 * q) := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq'
    · decide
    · have ih' := ih hq'
      have hpow : 2 ^ (5 * (q + 1)) = 32 * 2 ^ (5 * q) := by
        rw [mul_add, mul_one, pow_add]; ring
      rw [hpow]
      nlinarith

private theorem add_six_le_two_pow_add_three (d : ℕ) : d + 6 ≤ 2 ^ (d + 3) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 3) + 1 by omega, pow_succ]
    omega

/-- Explicit degree arithmetic for linear-exponent Braverman fooling. -/
private theorem linearExp_degree_bound {q : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    let A := q * (8 * q + 16)
    let r_W := 4 * (q + 1) * A ^ d + d + q + 6
    let t_W := 272 * (340 * (8 * q)) ^ (d + 5) * (r_W + 16 * q)
    2 * (A ^ d + t_W) ≤ (65536 * q) ^ (4 * d + 14) := by
  intro A r_W t_W
  set B := 65536 * q
  have hB : 65536 ≤ B := by omega
  have hA : A ≤ B ^ 2 := by
    have : A = 8 * q ^ 2 + 16 * q := by dsimp only [A]; ring
    dsimp only [B]
    nlinarith
  have hAd : A ^ d ≤ B ^ (2 * d) := pow_mul B 2 d ▸ Nat.pow_le_pow_left hA d
  have hBd : 1 ≤ B ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
  have hdB : d ≤ B ^ (2 * d) :=
    (Nat.lt_two_pow_self.le).trans
      ((Nat.pow_le_pow_left (by omega : 2 ≤ B) d).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr_bound : r_W + 16 * q ≤ 32 * q * B ^ (2 * d) := by
    have h1 : 4 * (q + 1) * A ^ d ≤ 8 * q * B ^ (2 * d) := Nat.mul_le_mul (by omega) hAd
    have h2 : 17 * q + 6 ≤ 23 * q * B ^ (2 * d) :=
      (show 17 * q + 6 ≤ 23 * q by omega).trans (Nat.le_mul_of_pos_right _ hBd)
    have h3 : d ≤ 1 * q * B ^ (2 * d) := hdB.trans (Nat.le_mul_of_pos_left _ (by omega))
    dsimp only [r_W]
    linarith
  have h272 : 272 * (r_W + 16 * q) ≤ B ^ (2 * d + 1) := by
    rw [pow_succ', mul_comm B]
    calc 272 * (r_W + 16 * q) ≤ 272 * (32 * q * B ^ (2 * d)) := Nat.mul_le_mul_left _ hr_bound
      _ = (8704 * q) * B ^ (2 * d) := by ring
      _ ≤ B * B ^ (2 * d) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (2 * d) * B := mul_comm _ _
  have hbase : (340 * (8 * q)) ^ (d + 5) ≤ B ^ (d + 5) :=
    Nat.pow_le_pow_left (by omega) (d + 5)
  have htB : t_W ≤ B ^ (3 * d + 6) := by
    calc t_W = (340 * (8 * q)) ^ (d + 5) * (272 * (r_W + 16 * q)) := by dsimp only [t_W]; ring
      _ ≤ B ^ (d + 5) * B ^ (2 * d + 1) := Nat.mul_le_mul hbase h272
      _ = B ^ (3 * d + 6) := by rw [← pow_add]; congr 1; ring
  have hAd_le : A ^ d ≤ B ^ (3 * d + 6) := hAd.trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc 2 * (A ^ d + t_W) ≤ 4 * B ^ (3 * d + 6) := by omega
    _ ≤ B * B ^ (3 * d + 6) := Nat.mul_le_mul_right _ (by omega)
    _ = B ^ (3 * d + 7) := by rw [← pow_succ']
    _ ≤ B ^ (4 * d + 14) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Linear-depth-exponent Braverman fooling for `AC⁰`** [Braverman2010], [Tal2017]: every
`k`-wise independent distribution with `k ≥ (65536 * q) ^ (4 * d + 14)` fools every `AC⁰` circuit
of depth at most `d`, size at most `2 ^ q`, and fan-in at most `2 ^ q - 1` (`q ≥ 1`) with error
at most `1 / 2 ^ q`. The explicit exponent and constant are our own, and depth counts negations
(`Circuit.depth`). -/
theorem fools_ac0_of_isKWiseIndependent_linearExp {X : PMF (BitString n)} (hq : 1 ≤ q)
    (C : Cslib.Circuits.Circuit signature n 1) (hfan : C.FanInAtMost (2 ^ q - 1))
    (hsize : C.size ≤ 2 ^ q) (hdepth : C.depth ≤ d) (hk : (65536 * q) ^ (4 * d + 14) ≤ k)
    (hX : IsKWiseIndependent k X) :
    Fools X (1 / (2 : ℝ) ^ q) (fun x => bitVal ℝ (C.eval interpretation x 0)) := by
  set s := 8 * q + 16
  set A := q * s
  set M_W := 2 ^ (8 * q)
  set r_W := 4 * (q + 1) * A ^ d + d + q + 6
  set t_W := 272 * (340 * (8 * q)) ^ (d + 5) * (r_W + 16 * q)
  have hq2 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hM_W_size : C.size * ((A + 1) * (2 ^ q - 1 + 1) ^ 2 + 3) + 1 ≤ M_W := by
    rw [Nat.sub_add_cancel hq2]
    have h2q2 : 1 ≤ (2 ^ q) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc C.size * ((A + 1) * (2 ^ q) ^ 2 + 3) + 1
        ≤ 2 ^ q * ((A + 1) * (2 ^ q) ^ 2 + 3) + 1 := by gcongr
      _ ≤ 2 ^ q * ((A + 1) * (2 ^ q) ^ 2 + 3 * (2 ^ q) ^ 2) + 2 ^ q * (2 ^ q) ^ 2 := by nlinarith
      _ = (A + 5) * 2 ^ (3 * q) := by ring
      _ ≤ 2 ^ (5 * q) * 2 ^ (3 * q) := Nat.mul_le_mul_right _ (poly_le_two_pow_five_mul hq)
      _ = 2 ^ (8 * q) := by rw [← pow_add]; congr 1; ring
  have hclog : max 1 (Nat.clog 2 M_W) = 8 * q := by
    rw [show M_W = 2 ^ (8 * q) from rfl, Nat.clog_pow 2 (8 * q) (by norm_num)]
    omega
  have htail (W : Cslib.Circuits.Circuit signature n 1)
      (hWs : W.size ≤ C.size * ((A + 1) * (2 ^ q - 1 + 1) ^ 2 + 3) + 1) (hWd : W.depth ≤ d + 6) :
      ∑ U with t_W < #U,
          fourierCoeff (fun x => signVal (W.eval interpretation x 0)) U ^ 2 ≤
        2 * ((d + 6 : ℕ) : ℝ) / (2 : ℝ) ^ r_W := by
    have ht_cond :
        272 * (340 * max 1 (Nat.clog 2 M_W)) ^ (d + 6 - 1) *
          (r_W + 2 * max 1 (Nat.clog 2 M_W)) ≤ t_W + 1 := by
      rw [hclog, show d + 6 - 1 = d + 5 by omega, show 2 * (8 * q) = 16 * q by ring]
      exact Nat.le_succ t_W
    exact sum_fourierCoeff_sq_le_tal W (by omega)
      ((W.depthWith_le_depth andOrCost_le_one).trans hWd) (hWs.trans hM_W_size) ht_cond
  refine (Braverman.fools_of_isKWiseIndependent_of_tail (ℓ := q) (s := s) (r := 2 ^ q - 1)
    (d := d) (t := t_W) (k := k) (τ := 2 * ((d + 6 : ℕ) : ℝ) / (2 : ℝ) ^ r_W)
    (by dsimp only [s]; nlinarith) (Nat.sub_lt hq2 one_pos) C hfan hdepth htail
    ((linearExp_degree_bound hq d).trans hk) hX).mono ?_
  have h1 : 8 * (41 / 50 : ℝ) ^ s * C.size ≤ 1 / 2 / (2 : ℝ) ^ q := by
    have hp : (41 / 50 : ℝ) ^ s ≤ (1 / 2) ^ (2 * q + 4) := by
      rw [show s = 4 * (2 * q + 4) by dsimp only [s]; ring, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hsplit : (1 / 2 : ℝ) ^ (2 * q + 4) = 1 / 16 / ((2 : ℝ) ^ q * 2 ^ q) := by
      rw [one_div_pow, pow_add, pow_mul']
      ring
    have hC : (C.size : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast hsize
    rw [hsplit] at hp
    calc 8 * (41 / 50 : ℝ) ^ s * C.size
        ≤ 8 * (1 / 16 / ((2 : ℝ) ^ q * 2 ^ q)) * (2 : ℝ) ^ q := by gcongr
      _ = 1 / 2 / (2 : ℝ) ^ q := by field_simp; ring
  set ε := 2 * (q + 1) * (A ^ d - 1)
  have hN : (2 ^ ε + 1) ^ 2 * (d + 6) * 2 ^ (q + 1) ≤ 2 ^ r_W := by
    have h1le : 1 ≤ 2 ^ ε := Nat.one_le_two_pow
    have hE : (2 ^ ε + 1) ^ 2 ≤ 2 ^ (2 * ε + 2) := by
      calc (2 ^ ε + 1) ^ 2 ≤ (2 * 2 ^ ε) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * (2 ^ ε) ^ 2 := by ring
        _ = 2 ^ (2 * ε + 2) := by
          rw [← pow_mul, mul_comm ε 2, pow_add]
          ring
    have hε : 2 * ε ≤ 4 * (q + 1) * A ^ d :=
      calc 2 * ε = 4 * (q + 1) * (A ^ d - 1) := by dsimp only [ε]; ring
        _ ≤ 4 * (q + 1) * A ^ d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc (2 ^ ε + 1) ^ 2 * (d + 6) * 2 ^ (q + 1)
        ≤ 2 ^ (2 * ε + 2) * 2 ^ (d + 3) * 2 ^ (q + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hE (add_six_le_two_pow_add_three d))
      _ = 2 ^ (2 * ε + d + q + 6) := by ring
      _ ≤ 2 ^ r_W := Nat.pow_le_pow_right (by omega) (by dsimp only [r_W]; omega)
  have hR : ((2 : ℝ) ^ ε + 1) ^ 2 * ((d + 6 : ℕ) : ℝ) * 2 ^ (q + 1) ≤ (2 : ℝ) ^ r_W := by
    exact_mod_cast hN
  have h2 :
      ((2 : ℝ) ^ ε + 1) ^ 2 * (2 * ((d + 6 : ℕ) : ℝ) / (2 : ℝ) ^ r_W) / 2 ≤
        1 / 2 / (2 : ℝ) ^ q := by
    have hrpos : (0 : ℝ) < (2 : ℝ) ^ r_W := by positivity
    calc ((2 : ℝ) ^ ε + 1) ^ 2 * (2 * ((d + 6 : ℕ) : ℝ) / (2 : ℝ) ^ r_W) / 2
        = ((2 : ℝ) ^ ε + 1) ^ 2 * ((d + 6 : ℕ) : ℝ) * 2 ^ (q + 1) / (2 : ℝ) ^ r_W *
            (1 / 2 / (2 : ℝ) ^ q) := by field_simp; ring
      _ ≤ 1 / 2 / (2 : ℝ) ^ q :=
          mul_le_of_le_one_left (by positivity) ((div_le_one hrpos).2 hR)
  have hsum : (1 : ℝ) / 2 / (2 : ℝ) ^ q + 1 / 2 / (2 : ℝ) ^ q = 1 / (2 : ℝ) ^ q := by ring
  linarith

/-- **Linear-depth-exponent sandwiching polynomials for `AC⁰`**: every `AC⁰` circuit of depth at
most `d` (counting negations, `Circuit.depth`), size at most `2 ^ q`, and fan-in at most `2 ^ q - 1`
(`q ≥ 1`) is `(1 / 2 ^ q)`-sandwiched by real multilinear polynomials of degree at most
`(65536 * q) ^ (4 * d + 14)` (our own explicit exponent and constant). -/
theorem isSandwiched_ac0_linearExp (hq : 1 ≤ q)
    (C : Cslib.Circuits.Circuit signature n 1) (hfan : C.FanInAtMost (2 ^ q - 1))
    (hsize : C.size ≤ 2 ^ q) (hdepth : C.depth ≤ d) :
    IsSandwiched ((65536 * q) ^ (4 * d + 14)) (1 / (2 : ℝ) ^ q)
      (fun x => bitVal ℝ (C.eval interpretation x 0)) :=
  isSandwiched_iff_forall_fools.2 fun _ hX =>
    fools_ac0_of_isKWiseIndependent_linearExp hq C hfan hsize hdepth le_rfl hX

end LinearExpFooling

end Cslib.Circuits.Boolean.Unbounded

end
