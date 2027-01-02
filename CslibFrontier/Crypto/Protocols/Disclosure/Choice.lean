/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Disclosure.Contract
public import CslibFrontier.Crypto.Protocols.Disclosure.Evaluate
import CslibFrontier.Probability.StatisticalDistance.BindBad
import Mathlib.Tactic.NormNum

/-!
# Changing the source and offering a public choice

Run a component with coins computed from a larger supply, or let the client choose
one of a family of components. A public branch may depend on the preceding replies.

## Main results

* `compatible_supply` transports a source contract along a deterministic map.
* `compatible_offer` computes the contract of a public choice by intersection.
* `private_seq_offer_iff` reduces adaptive choice to checking each branch separately
  at zero error, for arbitrary joint randomness.
* `offer_gap` shows why the zero-error hypothesis matters. The example uses
  the adaptive matching idea discussed in the statistical simulation workflow.
-/

public section

namespace Cslib.Crypto.Disclosure

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

universe u u' v w

variable {X R V : Type u} {Y T W : Type u'} {H : Type v} {J : Type w}
  {P : Disclosure X R V H} {Q : Disclosure Y T W J}

variable {S I : Type u}

/-- Use a deterministic function of the supplied coins. The simulator still
sees exactly the releases of the original component. -/
@[expose] def supply (P : Disclosure X R V H) (f : S → R) : Disclosure X S V H :=
  { P with view := fun x s => P.view x (f s) }

instance (f : S → R) [TraceComplete P] : TraceComplete (P.supply f) where
  mass_eq := TraceComplete.mass_eq (P := P)
  cover := TraceComplete.cover (P := P)

@[macro_inline] instance (f : S → R) [Evaluator P] : Evaluator (P.supply f) where
  run k := Evaluator.run (P := P) fun h v a => k h v (a ∘ f)
  correct k c n hk := by
    refine Evaluator.correct (P := P) _ (fun h v A => c h v (f ⁻¹' A)) n ?_
    exact fun h v a => hk h v (a ∘ f)

/-- Pull a source requirement back through a deterministic implementation. -/
theorem compatible_supply (f : S → R) (μ ν : PMF S) :
    (P.supply f).Compatible μ ν ↔ P.Compatible (μ.map f) (ν.map f) := by
  simp only [compatible_iff, PMF.map_comp]
  rfl

/-- A public choice. The simulator learns the index before the branch starts.
Every branch has the same input, coin, reply and release types. -/
@[expose] def offer (F : I → Disclosure X R V H) : Disclosure (I × X) R V (I × H) where
  view x := (F x.1).view x.2
  release x v := (x.1, (F x.1).release x.2 v)
  Strategy := ∀ i, (F i).Strategy
  ideal s x := (F x.1).ideal (s x.1) x.2
  congr s := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain ⟨v, _⟩ := ((F i).ideal (s i) x).support_nonempty
    have e : i = j := congrArg Prod.fst (h v)
    subst j
    exact (F i).congr (s i) x y (fun w => congrArg Prod.snd (h w))

variable {F : I → Disclosure X R V H}

/-- A client may pick the most expensive branch before choosing its local plan. -/
-- game-spelling: exempt[ennreal-in-signature] (supremum of unbounded transcript costs)
theorem cost_offer (c : I × H → V → Set R → ℝ≥0∞) :
    (offer F).cost c = ⨆ i, (F i).cost (fun h v A => c (i, h) v A) := by
  simp only [cost, iSup_prod, offer]

instance [∀ i, TraceComplete (F i)] : TraceComplete (offer F) where
  mass_eq s := by
    rintro ⟨i, x⟩ ⟨j, y⟩ v h
    have e : i = j := congrArg Prod.fst h
    subst j
    exact TraceComplete.mass_eq (s i) x y v (congrArg Prod.snd h)
  cover a := by
    choose s hs using fun i => TraceComplete.cover (P := F i) (fun h v => a (i, h) v)
    refine ⟨s, fun b hb hle ⟨i, x⟩ v => ?_⟩
    rw [cost_offer] at hle
    exact hs i b hb (iSup_le_iff.mp hle i) x v

@[macro_inline] instance [Fintype I] [∀ i, Evaluator (F i)] : Evaluator (offer F) where
  run k := Finset.univ.sup fun i =>
    Evaluator.run (P := F i) fun h v a => k (i, h) v a
  correct k c n hk := by
    rw [Internal.cast_sup, cost_offer, ENNReal.iSup_mul]
    exact iSup_congr fun i => Evaluator.correct (P := F i) _ _ _ (fun h v a => hk (i, h) v a)

private theorem checks_offer (k : Set R → Set R → Prop) :
    (offer F).Checks k ↔ ∀ i, (F i).Checks k := by
  constructor
  · intro h i x y v e
    exact h (i, x) (i, y) v (Prod.ext rfl e)
  · rintro h ⟨i, x⟩ ⟨j, y⟩ v e
    have d : i = j := congrArg Prod.fst e
    subst j
    exact h i x y v (congrArg Prod.snd e)

/-- The contract of a public choice is the intersection of its branch contracts. -/
theorem compatible_offer (μ ν : PMF R) :
    (offer F).Compatible μ ν ↔ ∀ i, (F i).Compatible μ ν :=
  checks_offer _

/-- Each public branch receives its own strategy, uniform over the sources. -/
theorem serves_offer (S : Set (PMF R)) :
    (offer F).Serves S ↔ ∀ i, (F i).Serves S := by
  constructor
  · rintro ⟨s, hs⟩ i
    exact ⟨s i, fun p hp x => hs p hp (i, x)⟩
  · intro h
    choose s hs using h
    exact ⟨s, fun p hp x => hs x.1 p hp x.2⟩

/-- After an arbitrary prefix, perfect privacy of each fixed branch suffices
even for adaptive public choices with correlated coins. A nonempty menu
guarantees a prefix strategy even when no branch has any plans. -/
theorem private_seq_offer_iff [Nonempty I] (π : PMF (T × R)) :
    (Q.seq (offer F)).Private π 0 ↔ ∀ i, (Q.seq (F i)).Private π 0 := by
  constructor
  · rintro ⟨s, hs⟩ i
    exact ⟨(s.1, fun j w => s.2 j w i), fun x => hs (x.1, fun w => (i, x.2 w))⟩
  · intro h
    let i := Classical.arbitrary I
    cases isEmpty_or_nonempty X with
    | inl he =>
      choose s _ using h
      refine ⟨((s i).1, fun j w a => (s a).2 j w), fun x => ?_⟩
      obtain ⟨r, _⟩ := π.support_nonempty
      exact isEmptyElim (x.2 (Q.view x.1 r.1)).2
    | inr _ =>
      simp only [private_seq_zero_iff, serves_offer] at h ⊢
      exact ⟨(h i).1, fun j w a => (h a).2 j w⟩

/-- Public choices cannot be distributed through sequential composition at
positive error. Each fixed index is good to 1/n. A client sees the index and
can make the second reply reveal a private bit with certainty. -/
theorem offer_gap {A : Type} [Fintype A] [Nonempty A] [DecidableEq A] :
    let showIndex := round (fun _ : Unit => ()) (fun _ (r : A) => r)
    let branch (i : A) := round (fun _ : Bool => ()) (fun b r => if r = i then b else false)
    let π := (PMF.uniformOfFintype A).map (fun r => (r, r))
    (∀ i, (showIndex.seq (branch i)).Private π (Fintype.card A : ℝ≥0)⁻¹) ∧
      ∀ ε, (showIndex.seq (offer branch)).Private π ε → 1 ≤ ε + ε := by
  intro showIndex branch π
  let u := PMF.uniformOfFintype A
  constructor
  · intro i
    refine ⟨(fun _ => u, fun _ _ _ => PMF.pure false), fun x => ?_⟩
    change CloseTo (π.map _) (u.bind fun v => (PMF.pure false).map (Prod.mk v)) _
    unfold π
    simp only [PMF.map_comp, PMF.pure_map]
    have hi : u.toOuterMeasure {i} = (↑(Fintype.card A : ℝ≥0)⁻¹ : ℝ≥0∞) := by
      rw [PMF.toOuterMeasure_apply_singleton, uniformOfFintype_apply,
        ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
    rw [← hi]
    apply CloseTo.map_of_bad
    intro r _ hr
    simp [seq, showIndex, branch, round, show r ≠ i from hr]
  · rintro ε ⟨s, hs⟩
    let x (b : Bool) : Unit × (A → A × Bool) := ((), fun r => (r, b))
    have e := (showIndex.seq (offer branch)).congr s (x false) (x true) (fun _ => rfl)
    have h := hs (x false)
    rw [e] at h
    have d := (h.trans (hs (x true)).symm).map Prod.snd
    have hc (b : Bool) : u.map (fun _ => b) = PMF.pure b := PMF.map_const _ _
    have hd : CloseTo (PMF.pure false) (PMF.pure true) (ε + ε) := by
      simpa only [π, PMF.map_comp, Function.comp_def, seq, showIndex, branch, x,
        offer, round, ↓reduceIte, hc, u] using d
    exact ENNReal.coe_le_coe.mp (by simpa using hd {false})

-- Four indices give a strict separation at a common nonzero tolerance.
private example :
    let showIndex := round (fun _ : Unit => ()) (fun _ (r : Fin 4) => r)
    let branch (i : Fin 4) := round (fun _ : Bool => ()) (fun b r => if r = i then b else false)
    let π := (PMF.uniformOfFintype (Fin 4)).map (fun r => (r, r))
    let ε := (4 : ℝ≥0)⁻¹
    (∀ i, (showIndex.seq (branch i)).Private π ε) ∧
      ¬ (showIndex.seq (offer branch)).Private π ε := by
  obtain ⟨h, d⟩ := offer_gap (A := Fin 4)
  refine ⟨by simpa using h, fun hbad => ?_⟩
  have he : (1 : ℝ≥0) ≤ 4⁻¹ + 4⁻¹ := d _ hbad
  rw [← NNReal.coe_le_coe] at he
  norm_num at he

end Cslib.Crypto.Disclosure
