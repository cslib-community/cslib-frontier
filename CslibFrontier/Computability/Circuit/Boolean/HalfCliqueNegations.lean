/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Boolean.MonotoneTest
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Computability.Circuit.Boolean.CliqueMatchings
import CslibFrontier.Computability.Circuit.Boolean.CliquePacking
import CslibFrontier.Computability.Circuit.Boolean.PackedSize
import CslibFrontier.Foundations.Data.Nat.Choose.Lower

/-!
# Conditional HALF-CLIQUE negation transfer from a local-certificate seed

For `m` vertices the input has `N = m.choose 2` bits, one per unordered pair of distinct vertices.
This module formalizes a conditional negation-transfer step (after
[Sheshadri2026Sunflowers, §10, Theorem 17 and §11, Lemma 18], whose signed decomposition also
adapts the Boolean rank cuts of [Nunley2026, §11, p. 18]), combining the induced matchings and
cubic part budget `(l + 1) ^ 3` of `CliqueMatchings.parameters` with `packs_clique` and the finite
circuit-sampling argument of `asymptotic_of_packed`.

Unlike [Sheshadri2026Sunflowers], which establishes a square-root-exponent `2 ^ Ω(√l)` monotone
circuit lower bound, `halfClique_of_seed` assumes an external seed family `g` satisfying:
1. a **linear-exponent** `2 ^ (l / c)` (`2 ^ Ω(l)`) zero-NOT De Morgan circuit size lower bound
   (`¬ IsTest (2 ^ (l / c)) (g l)`) for all sufficiently large `l`; and
2. a bounded-alphabet monotone 2-CSP certificate (`LocalMonotoneCert ((l + 1) ^ 3) C (g l)`) on at
   most `(l + 1) ^ 3` parts over an alphabet of size at most `C`.

Under universal quantification over `c > 0` and `C`, the boundary slices `c = 1` and `C ≤ 1` are
vacuously true (`c ≥ 2` and `C ≥ 2` are required for any seed family to satisfy both premises). An
in-library seed instantiating `halfClique_of_seed` unconditionally remains open in
[issue #19505](https://github.com/cslib-community/cslib-frontier/issues/19505) (an external
Walsh-span instantiation is checked separately in `comparisons/HalfClique`).

## Main definitions

* `Cslib.Circuits.Boolean.Signed.LocalMonotoneCert`: bounded-part, bounded-alphabet monotone 2-CSP
  certificate for an `l`-bit Boolean function.

## Main results

* `Cslib.Circuits.Boolean.Signed.LocalMonotoneCert.monotone`: every Boolean function admitting a
  `LocalMonotoneCert` is monotone.
* `Cslib.Circuits.Boolean.Signed.halfClique_of_seed`: conditional transfer step (after
  [Sheshadri2026Sunflowers] and [Nunley2026]; seed open on `#19505`) from linear-exponent
  `2 ^ (l / c)` zero-NOT hardness with `LocalMonotoneCert ((l + 1) ^ 3) C` certificates to a
  `⌊log₂ N⌋ - ⌊log₂ ⌊log₂ N⌋⌋ - O(1)` negation lower bound for randomized HALF-CLIQUE.

## References

* [J. Nunley, *Monotone clique circuits, oracle wires and limited negations*][Nunley2026]
* [K. Sheshadri, *Derandomized sunflowers with sharp independence and a square-root
  exponent for monotone circuits*][Sheshadri2026Sunflowers]
-/

namespace Cslib.Circuits.Boolean.Signed

open Cslib.BitString.Graph Convexity Filter CliqueMatchings

-- One flag and one certificate part fit exactly at both vertex bounds.
-- The resulting projection distinguishes the two values of the input bit.
private example : Packs (clique 13 6) 1 (fun x : BitString 1 => x 0) := by
  let endpoint (_ : Unit) (_ : Fin 1) := ()
  simpa only [Fintype.card_unit, Nat.mul_one] using packs_clique
    (m := 13) (k := 6) (a := 1) (g := fun x : BitString 1 => x 0)
    (by decide) endpoint endpoint
    (Function.injective_of_subsingleton _)
    (fun _ _ _ h => (h (Subsingleton.elim _ _)).elim)
    (fun (_ _ _ _ : Unit) => True) (fun _ _ _ => True) (by
      intro x
      simp [Fin.forall_fin_succ]) (by simp) (by simp)

/-- A bounded-part, bounded-alphabet monotone 2-CSP certificate for an `l`-bit Boolean function
`f`: finitely many certificate parts `Part` (`Fintype.card Part ≤ maxParts`) over an alphabet
`Alphabet` (`Fintype.card Alphabet ≤ maxAlphabet`), a pairwise symbol-compatibility relation
`pair`, and an input-bit requirement relation `need` such that `f x = true` iff some assignment
`w : Part → Alphabet` satisfies every `pair` constraint and every `need`-selected bit of `x` is
`true`. -/
public structure LocalMonotoneCert {l : ℕ} (maxParts maxAlphabet : ℕ)
    (f : BooleanFunction l) : Type 1 where
  /-- Certificate part index type. -/
  Part : Type
  /-- Certificate symbol alphabet. -/
  Alphabet : Type
  /-- Finiteness of `Part`. -/
  [instPart : Fintype Part]
  /-- Finiteness of `Alphabet`. -/
  [instAlphabet : Fintype Alphabet]
  /-- Upper bound on the number of certificate parts. -/
  card_part_le : @Fintype.card Part instPart ≤ maxParts
  /-- Upper bound on the symbol alphabet size. -/
  card_alphabet_le : @Fintype.card Alphabet instAlphabet ≤ maxAlphabet
  /-- Pairwise symbol compatibility relation between certificate parts. -/
  pair : Part → Alphabet → Part → Alphabet → Prop
  /-- Input-bit requirement relation (`need i a u` requires `x u = true` when part `i` gets `a`). -/
  need : Part → Alphabet → Fin l → Prop
  /-- Exact characterization of `f x = true` by a locally valid, input-supported assignment. -/
  accepts_iff : ∀ x, f x = true ↔ ∃ w : Part → Alphabet,
    (∀ i j, pair i (w i) j (w j)) ∧ ∀ i u, need i (w i) u → x u = true

/-- Every Boolean function admitting a `LocalMonotoneCert` is monotone. -/
public theorem LocalMonotoneCert.monotone {l maxParts maxAlphabet : ℕ} {f : BooleanFunction l}
    (cert : LocalMonotoneCert maxParts maxAlphabet f) : Monotone f := by
  intro x y hxy
  rw [Bool.le_iff_imp, cert.accepts_iff x, cert.accepts_iff y]
  exact fun ⟨w, hpair, hneed⟩ =>
    ⟨w, hpair, fun i u req => Bool.eq_true_of_true_le ((hneed i u req) ▸ hxy u)⟩

-- Non-degenerate finite-`l` witness (`l = 2`, `C = 2`): 2-bit disjunction `x 0 || x 1` admits a
-- 1-part, 2-symbol `LocalMonotoneCert` and is not a 0-gate zero-NOT test (`¬ IsTest 0`), whereas
-- 1-bit negation `!(x 0)` admits no `LocalMonotoneCert` at any part or alphabet budget.
private example :
    Nonempty (LocalMonotoneCert 1 2 (fun x : BitString 2 => x 0 || x 1)) ∧
    ¬ IsTest 0 (fun x : BitString 2 => x 0 || x 1) ∧
    ∀ M C, IsEmpty (LocalMonotoneCert M C (fun x : BitString 1 => !(x 0))) := by
  refine ⟨⟨{ Part := Unit
             Alphabet := Fin 2
             card_part_le := by decide
             card_alphabet_le := by decide
             pair := fun _ _ _ _ => True
             need := fun _ b u => u = b
             accepts_iff := fun x => by
               constructor
               · intro hx
                 rcases Bool.or_eq_true_iff.mp hx with h0 | h1
                 · exact ⟨fun _ => 0, fun _ _ => trivial, fun _ u hu => hu ▸ h0⟩
                 · exact ⟨fun _ => 1, fun _ _ => trivial, fun _ u hu => hu ▸ h1⟩
               · rintro ⟨w, -, hneed⟩
                 have hw := hneed () (w ()) rfl
                 rcases Fin.exists_fin_two.mp ⟨w (), rfl⟩ with hw0 | hw1
                 · rw [hw0] at hw; simp [hw]
                 · rw [hw1] at hw; simp [hw] }⟩, ?_, fun M C => ⟨fun cert => ?_⟩⟩
  · rintro ⟨c, hsize, -, heval⟩
    cases hout : c.outputs 0 with
    | gate g => exact Nat.not_lt_zero g.val (g.isLt.trans_le hsize)
    | input u =>
      rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
      · have h := heval ![false, true]
        simp [Circuit.eval, Program.trace, hout] at h
      · have h := heval ![true, false]
        simp [Circuit.eval, Program.trace, hout] at h
  · have hmono := cert.monotone (a := ![false]) (b := ![true])
      (fun i => by rcases Fin.exists_fin_one.mp ⟨i, rfl⟩ with rfl; decide)
    exact absurd hmono (by decide)

/-- Conditional HALF-CLIQUE negation-transfer step (after
[Sheshadri2026Sunflowers, §10, Theorem 17 and §11, Lemma 18] and [Nunley2026, §11, p. 18]), falling
short of an unconditional HALF-CLIQUE negation lower bound because the seed family `g` is assumed
as a hypothesis rather than constructed in the library (an in-library seed remains open in
[issue #19505](https://github.com/cslib-community/cslib-frontier/issues/19505); `comparisons/HalfClique`
checks an external Walsh-span instantiation).

Hypothesis `hard` requires a linear-exponent `2 ^ (l / c)` (`2 ^ Ω(l)`) zero-NOT De Morgan circuit
size lower bound (`¬ IsTest (2 ^ (l / c)) (g l)`) for all sufficiently large `l` — strictly
stronger than the square-root-exponent `2 ^ Ω(√l)` monotone lower bound of
[Sheshadri2026Sunflowers] — while `cert` requires a `LocalMonotoneCert ((l + 1) ^ 3) C (g l)`
monotone 2-CSP certificate on at most `(l + 1) ^ 3` parts (matching the cubic part budget of
`CliqueMatchings.parameters`) over an alphabet of size at most `C` (both hypotheses can hold
simultaneously only when `2 ≤ c` and `2 ≤ C`; the boundary slices `c = 1` and `C ≤ 1` hold
vacuously under universal quantification).

For every polynomial size budget, randomized circuits with pointwise success
probability at least two thirds eventually need at least
`⌊log₂ N⌋ - ⌊log₂ ⌊log₂ N⌋⌋ - D` negations in their worst coin fixing.
Size counts constant gates. Both budgets apply to every coin outcome, including
outcomes of probability zero. -/
public theorem halfClique_of_seed (k : ℕ → ℕ) (hk : ∀ m, k m = m / 2 ∨ k m = (m + 1) / 2)
    (g : ∀ l, BooleanFunction l) {c : ℕ} (hc : 0 < c) (C : ℕ)
    (hard : ∀ᶠ l in atTop, ¬ IsTest (2 ^ (l / c)) (g l))
    (cert : ∀ᶠ l in atTop, Nonempty (LocalMonotoneCert ((l + 1) ^ 3) C (g l)))
    (A : ℕ) :
    ∃ D : ℕ, ∀ᶠ m in atTop, ∀ {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι)
      (cir : ι → Circuit signature (edgeCount m) 1) (q : ℕ),
      (∀ i, (cir i).size ≤ (edgeCount m) ^ A) →
      (∀ i, (cir i).program.cost notCost ≤ q) →
      (∀ x, (2 : ℝ) / 3 ≤ ∑ j, p.weights j *
        ((decide ((cir j).eval interpretation x 0 = clique m (k m) x)).toNat : ℝ)) →
      Nat.log 2 (edgeCount m) ≤ q + Nat.log 2 (Nat.log 2 (edgeCount m)) + D := by
  have grows : Tendsto edgeCount atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_gt_atTop 2] with m hm
    rw [edgeCount_eq_choose]
    exact ForMathlib.Nat.le_choose_of_pos_of_lt Nat.two_pos hm
  have hard_zero : ∀ᶠ l in atTop, g l 0 = false ∧ ¬ IsTest (2 ^ (l / c)) (g l) := by
    filter_upwards [hard, cert] with l hl ⟨hcert⟩
    refine ⟨?_, hl⟩
    by_contra h
    have hz : g l 0 = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨w, hw, reads⟩ := (hcert.accepts_iff 0).mp hz
    have hall (x : BitString l) : g l x = true :=
      (hcert.accepts_iff x).mpr
        ⟨w, hw, fun i u req => False.elim (Bool.false_ne_true (reads i u req))⟩
    exact hl (show IsTest (2 ^ (l / c)) (g l) from by
      rw [funext hall]
      exact (IsTest.const true).mono (Nat.two_pow_pos _))
  refine asymptotic_of_packed (fun m => clique m (k m)) g hc hard_zero ?_ A
  intro d hd
  obtain ⟨K, hK⟩ := parameters d (C + 1) hd
  obtain ⟨L, hL⟩ := eventually_atTop.mp cert
  refine ⟨K, ?_⟩
  filter_upwards [hK, grows.eventually_ge_atTop (2 ^ L)] with m h hm
  rw [← edgeCount_eq_choose] at h
  obtain ⟨a, hl, _, target, space, count⟩ := h
  let l := d * (Nat.log 2 (edgeCount m) + 1)
  have large : L ≤ l :=
    (Nat.le_log_of_pow_le Nat.one_lt_two hm).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hd))
  obtain ⟨certL⟩ := hL l large
  let _ := certL.instPart
  let _ := certL.instAlphabet
  have parts := certL.card_part_le
  have alphabet := certL.card_alphabet_le
  have half := hk m
  refine ⟨_, count, packs_clique (Nat.zero_lt_of_lt hl) left right
    edge_injective crossed certL.pair certL.need certL.accepts_iff ?_ ?_⟩
  · have size := parts.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos C))
    exact le_trans (by gcongr) (target.trans (by omega))
  · apply Nat.add_le_of_le_sub (by omega)
    exact le_trans (by gcongr; omega) (space.trans (by omega))

end Cslib.Circuits.Boolean.Signed
