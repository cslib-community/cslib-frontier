/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Inverting onto functions

Fenner, Fortnow, Naik and Rogers [FennerFortnowNaikRogers2003] name Proposition Q after the
question of inverting onto functions. A function `f` on words is *honest* when every `x` has
length polynomial in the length of `f x`, so that a preimage of `y` is short enough to be written
down in time polynomial in the length of `y`.

* Q holds exactly when every honest onto function computable in polynomial time has an inverse
  computable in polynomial time: a function `g` with `f (g y) = y` for all `y`
  (`Cslib.Complexity.propositionQ_iff_onto`, [FennerFortnowNaikRogers2003], 1995 version, Theorem 1,
  (1) ⇔ (2)).
* Q′ holds exactly when for every such function the first bit of some preimage is computable in
  polynomial time (`Cslib.Complexity.propositionQ'_iff_onto`, [FennerFortnowNaikRogers2003], 1995
  version, Theorem 3, (1) ⇔ (2)).

All statements are relative to every oracle language `A`: the functions are computed in
polynomial time relative to `A`. The source states them without an oracle, and its statements of
Theorems 1 (2) and 3 (2) do not repeat honesty, which the paper's introduction requires.
Without honesty an onto function can have only long preimages, so that no polynomial-time function
can output one; the statements here assume honesty.

From a total search problem `R`, both proofs build the onto function `f` on words `c :: z` that
maps `c :: delimit x ++ w` to `true :: x` when `w` is a solution of `x` (and, for Q′, `c` is the
first bit of `w`), and every other nonempty word `c :: z` to `false :: z`. Of the two words `c :: z`
with the same `z`, at most one has the first form, so every word `false :: z` has a preimage, and
the preimages of `true :: x` carry solutions of `x`.

Theorem, lemma and proposition numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; in the 2003 journal version, Theorems
1 and 3 are Theorems 2 and 4.

## Main results

* `Cslib.Complexity.propositionQ_iff_onto`, `Cslib.Complexity.propositionQ'_iff_onto`.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {A : Set (List Bool)}

/-- The preimages of the words of length `n` under an honest function have polynomially bounded
length, so the inverse relation of an honest onto function computed in polynomial time relative to
`A` is a total search problem in `TFNP` relative to `A`. -/
private theorem inverse_mem_TFNPWithOracle {f : List Bool → List Bool}
    (hf : ComputableInPolyTimeWithOracle A f encBits encBits) {q : Polynomial ℕ}
    (hq : ∀ x, x.length ≤ q.eval (f x).length) (hfs : Function.Surjective f) :
    (fun y x => f x = y ∧ x.length ≤ q.eval y.length) ∈ TFNPWithOracle A encBits := by
  refine ⟨⟨⟨q, fun y x h => h.2⟩, fun yx => decide (f yx.2 = yx.1) &&
      decide (yx.2.length ≤ q.eval yx.1.length), ?_, fun y x => by simp⟩, fun y => ?_⟩
  · exact (hf.preprocess (input := encProd encBits encBits)
      (g := fun yx : List Bool × List Bool => yx.2) (by fun_prop)).map_with (output := encBool)
      (g := fun yx v => decide (v = yx.1) && decide (yx.2.length ≤ q.eval yx.1.length))
      (by fun_prop)
  · obtain ⟨x, rfl⟩ := hfs y
    exact ⟨x, rfl, hq x⟩

/-- The onto function of a total search problem `R` with decider `V` and balance `p`: the word
`c :: z` with `z = delimit x ++ w` maps to `true :: x` when `w` is a solution of `x` and `ok c w`
holds, and to `false :: z` otherwise; the empty word maps to itself. -/
private def ontoOf (V : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (ok : Bool → List Bool → Bool) (z : List Bool) : List Bool :=
  if z = [] then []
  else if V (undelimit z.tail, dropDelimited z.tail) &&
      decide ((dropDelimited z.tail).length ≤ p.eval (undelimit z.tail).length) &&
      ok (z.headD false) (dropDelimited z.tail)
    then true :: undelimit z.tail else false :: z.tail

private theorem ontoOf_computable {V : List Bool × List Bool → Bool} {p : Polynomial ℕ}
    {ok : Bool → List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle A V (encProd encBits encBits) encBool)
    (hok : ComputableInPolyTime (fun bw : Bool × List Bool => ok bw.1 bw.2)
      (encProd encBool encBits) encBool) :
    ComputableInPolyTimeWithOracle A (ontoOf V p ok) encBits encBits := by
  have hok' : ComputableInPolyTime (fun zb : List Bool × Bool =>
      ok (zb.1.headD false) (dropDelimited zb.1.tail)) (encProd encBits encBool) encBool :=
    hok.comp' (g := fun zb : List Bool × Bool => (zb.1.headD false, dropDelimited zb.1.tail))
      (by fun_prop)
  exact (hV.preprocess (input := encBits)
    (g := fun z : List Bool => (undelimit z.tail, dropDelimited z.tail)) (by fun_prop)).map_with
    (output := encBits) (g := fun z b => if z = [] then [] else if b &&
      decide ((dropDelimited z.tail).length ≤ p.eval (undelimit z.tail).length) &&
      ok (z.headD false) (dropDelimited z.tail) then true :: undelimit z.tail else false :: z.tail)
    (by fun_prop)

/-- A word is at most as long as its framed prefix, read back, framed again, plus the rest. -/
private theorem length_le_undelimit_dropDelimited :
    ∀ z : List Bool, z.length ≤ 2 * (undelimit z).length + 1 + (dropDelimited z).length
  | [] => by simp
  | [true] => by simp
  | true :: b :: v => by
    have := length_le_undelimit_dropDelimited v
    simp only [List.length_cons, undelimit_true_cons_cons, dropDelimited_true_cons_cons]
    omega
  | false :: v => by simp

/-- The onto function of a search problem is honest. -/
private theorem length_le_ontoOf (V : List Bool × List Bool → Bool) (p : Polynomial ℕ)
    (ok : Bool → List Bool → Bool) (z : List Bool) :
    z.length ≤ (2 * Polynomial.X + p + 2).eval (ontoOf V p ok z).length := by
  unfold ontoOf
  split_ifs with h0 h
  · simp [h0]
  · obtain ⟨c, z, rfl⟩ := List.exists_cons_of_ne_nil h0
    simp only [List.tail_cons, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨-, hw⟩, -⟩ := h
    have hw' : (dropDelimited z).length ≤ p.eval (undelimit z).length := of_decide_eq_true hw
    have hz := length_le_undelimit_dropDelimited z
    have hmono := p.eval_mono (Nat.le_add_right (undelimit z).length 1)
    simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X] at hz hmono ⊢
    omega
  · simp only [List.length_cons, List.length_tail, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    omega

/-- A preimage of `true :: x` carries a solution of `x`. -/
private theorem of_ontoOf_eq_true_cons {V : List Bool × List Bool → Bool} {p : Polynomial ℕ}
    {ok : Bool → List Bool → Bool} {z x : List Bool} (h : ontoOf V p ok z = true :: x) :
    ∃ c z', z = c :: z' ∧ undelimit z' = x ∧ V (x, dropDelimited z') = true ∧
      ok c (dropDelimited z') = true := by
  unfold ontoOf at h
  split_ifs at h with h0 hv
  · obtain ⟨c, z', rfl⟩ := List.exists_cons_of_ne_nil h0
    simp only [List.tail_cons, List.headD_cons, Bool.and_eq_true] at hv h
    obtain rfl := (List.cons_eq_cons.1 h).2
    exact ⟨c, z', rfl, rfl, hv.1.1, hv.2⟩
  · exact absurd h (by simp)

/-- The checks of `ontoOf` that the first bit is that of the solution: `c :: z'` with `c` not the
first bit of `dropDelimited z'` maps to `false :: z'`. -/
private def firstBitOk (c : Bool) (w : List Bool) : Bool := c == w.headD false

/-- For every search problem, `ontoOf` with `firstBitOk` is onto. -/
private theorem surjective_ontoOf {R : List Bool → List Bool → Prop}
    {V : List Bool × List Bool → Bool} {p : Polynomial ℕ}
    (hRV : ∀ x w, R x w ↔ V (x, w) = true) (hp : ∀ x w, R x w → w.length ≤ p.eval x.length)
    (htot : IsTotalSearch R) : Function.Surjective (ontoOf V p firstBitOk) := by
  intro y
  rcases y with _ | ⟨_ | _, u⟩
  · exact ⟨[], by simp [ontoOf]⟩
  · refine ⟨(!((dropDelimited u).headD false)) :: u, ?_⟩
    simp [ontoOf, firstBitOk]
  · obtain ⟨w, hw⟩ := htot u
    refine ⟨w.headD false :: (delimit u ++ w), ?_⟩
    simp [ontoOf, firstBitOk, undelimit_delimit_append, dropDelimited_delimit_append,
      (hRV u w).1 hw, hp u w hw]

/-- **Q holds exactly when honest onto functions have inverses computable in polynomial time**,
relative to every oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 1, (1) ⇔ (2)). -/
theorem propositionQ_iff_onto :
    PropositionQ A ↔ ∀ f : List Bool → List Bool,
      ComputableInPolyTimeWithOracle A f encBits encBits →
        (∃ q : Polynomial ℕ, ∀ x, x.length ≤ q.eval (f x).length) → Function.Surjective f →
          ∃ g : List Bool → List Bool, ComputableInPolyTimeWithOracle A g encBits encBits ∧
            ∀ y, f (g y) = y := by
  constructor
  · rintro hQ f hf ⟨q, hq⟩ hfs
    have hT := inverse_mem_TFNPWithOracle hf hq hfs
    obtain ⟨g, hg, hgR⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hT.1 hT.2).1
      (propositionQ_iff_TFNP_subset_FPSearch.1 hQ hT)
    exact ⟨g, hg, fun y => (hgR y).1⟩
  · intro h
    refine propositionQ_iff_TFNP_subset_FPSearch.2 fun R ⟨hR, htot⟩ => ?_
    rw [mem_FPSearchWithOracle_iff_polyTimeSelectable hR htot]
    obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := hR
    obtain ⟨g, hg, hfg⟩ := h (ontoOf V p firstBitOk)
      (ontoOf_computable hV (by unfold firstBitOk; fun_prop))
      ⟨_, length_le_ontoOf V p firstBitOk⟩ (surjective_ontoOf hRV hp htot)
    refine ⟨fun x => dropDelimited (g (true :: x)).tail,
      (hg.preprocess (input := encBits) (g := fun x => true :: x) (by fun_prop)).map
        (g := fun z => dropDelimited z.tail) (by fun_prop), fun x => ?_⟩
    obtain ⟨c, z', hz, rfl, hVz, -⟩ := of_ontoOf_eq_true_cons (hfg (true :: x))
    simp only [hz, List.tail_cons]
    exact (hRV _ _).2 hVz

/-- **Q′ holds exactly when the first bit of a preimage under an honest onto function is
computable in polynomial time**, relative to every oracle ([FennerFortnowNaikRogers2003], 1995
version, Theorem 3, (1) ⇔ (2)). -/
theorem propositionQ'_iff_onto :
    PropositionQ' A ↔ ∀ f : List Bool → List Bool,
      ComputableInPolyTimeWithOracle A f encBits encBits →
        (∃ q : Polynomial ℕ, ∀ x, x.length ≤ q.eval (f x).length) → Function.Surjective f →
          ∃ g : List Bool → List Bool, ComputableInPolyTimeWithOracle A g encBits encBits ∧
            ∀ y, ∃ x, f x = y ∧ x.take 1 = g y := by
  constructor
  · rintro hQ f hf ⟨q, hq⟩ hfs
    obtain ⟨g, hg, hgR⟩ := propositionQ'_iff_TFNP.1 hQ _ (inverse_mem_TFNPWithOracle hf hq hfs)
    exact ⟨g, hg, fun y => (hgR y).imp fun x hx => ⟨hx.1.1, hx.2⟩⟩
  · intro h
    refine propositionQ'_iff_TFNP.2 fun R ⟨⟨⟨p, hp⟩, V, hV, hRV⟩, htot⟩ => ?_
    obtain ⟨g, hg, hfg⟩ := h (ontoOf V p firstBitOk)
      (ontoOf_computable hV (by unfold firstBitOk; fun_prop))
      ⟨_, length_le_ontoOf V p firstBitOk⟩ (surjective_ontoOf hRV hp htot)
    refine ⟨fun x => if V (x, []) then [] else g (true :: x),
      ((hV.preprocess (input := encBits) (g := fun x => (x, ([] : List Bool))) (by fun_prop)).prod
        (hg.preprocess (input := encBits) (g := fun x => true :: x) (by fun_prop))).map
        (g := fun bw : Bool × List Bool => if bw.1 then [] else bw.2) (by fun_prop),
      fun x => ?_⟩
    by_cases hnil : R x []
    · exact ⟨[], hnil, by simp [(hRV x []).1 hnil]⟩
    · have hV' : V (x, []) = false := by simpa [hRV] using hnil
      obtain ⟨z, hz, hzg⟩ := hfg (true :: x)
      obtain ⟨c, z', rfl, rfl, hVz, hok⟩ := of_ontoOf_eq_true_cons hz
      refine ⟨_, (hRV _ _).2 hVz, ?_⟩
      simp only [hV', Bool.false_eq_true, ↓reduceIte, ← hzg, firstBitOk, beq_iff_eq] at hok ⊢
      rcases hw : dropDelimited z' with _ | ⟨b, w⟩
      · exact absurd (hw ▸ (hRV _ _).2 hVz) hnil
      · simp only [hw, List.headD_cons] at hok
        simp [hok]

end Cslib.Complexity
