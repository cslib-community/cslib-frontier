/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Disclosure.Cost
public import CslibFrontier.Crypto.Protocols.Simulation
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.Zero

/-!
# Perfect simulation as a relation on sources

For trace-complete protocols a pair passes iff a single simulator serves either law. Sequential
composition combines pairs of events by taking rectangles. The relation is
sensitive to correlation with a caller, even when both laws work individually.

## Main results

* `private_seq_zero_iff` extracts the conditional source laws for an arbitrary continuation.
* `serves_iff` reduces a family of laws to pairs for trace-complete components.
* `compatible_iff_common` characterizes pairs by a common perfect simulator.
* `Refines.seq` proves that pair inclusion is preserved under composition.
* `Refines.private_after` and `refines_iff_switch` show that a single binary
  context suffices to test preservation of perfect privacy after every prefix.

## References

For related work on contexts and correlated secrets see Bordenabe, McIver, Morgan and
Rabehaja, [Compositional security and collateral leakage](https://arxiv.org/abs/1604.04983).
The relation here is about shared coin laws and perfect simulation. The binary
context proof is an independent derivation. The XOR example in `standalone_separation`
is classical, see Kawamoto, Chatzikokolakis and Palamidessi,
[On the Compositionality of Quantitative Information Flow, Example 3.15](https://staff.aist.go.jp/yusuke.kawamoto/papers/LMCS2017.pdf#page=12).
-/

public section

namespace Cslib.Crypto.Disclosure

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

universe u u' v w

variable {X R V : Type u} {Y T W : Type u'} {H : Type v} {J : Type w}
  {P : Disclosure X R V H} {Q : Disclosure Y T W J}

/-- Ask a relation about every pair of coin events cut out by a common
transcript and common released history. Compute by `checks_seq` and the definition of `round`. -/
@[expose] def Checks (P : Disclosure X R V H) (k : Set R → Set R → Prop) : Prop :=
  ∀ x y v, P.release x v = P.release y v →
    k {r | P.view x r = v} {r | P.view y r = v}

/-- To test all adaptive plans, it suffices to combine tests of the two stages.
Each reply fixes which branch of each continuation was taken. -/
theorem checks_seq (k : Set (R × T) → Set (R × T) → Prop) :
    (P.seq Q).Checks k ↔ P.Checks fun A B => Q.Checks fun C D => k (A ×ˢ C) (B ×ˢ D) := by
  constructor
  · intro h x x' v e y y' w d
    simpa only [seq_fiber] using h (x, fun _ => y) (x', fun _ => y') (v, w) (Prod.ext e d)
  · rintro h ⟨x, g⟩ ⟨x', g'⟩ ⟨v, w⟩ e
    rw [seq_fiber, seq_fiber]
    exact h x x' v (congrArg Prod.fst e) (g v) (g' v) w (congrArg Prod.snd e)

/-- Cross-source agreement on matching paths. For trace-complete protocols
this tests whether a single perfect simulator can serve both laws. -/
@[expose] def Compatible (P : Disclosure X R V H) (μ ν : PMF R) : Prop :=
  P.Checks fun A B => μ.toOuterMeasure A = ν.toOuterMeasure B

variable {μ ν : PMF R}

/-- Read compatibility directly from point probabilities. -/
theorem compatible_iff : P.Compatible μ ν ↔ ∀ x y v, P.release x v = P.release y v →
    (μ.map (P.view x)) v = (ν.map (P.view y)) v := by
  simp only [Compatible, Checks, map_apply_eq_toOuterMeasure]

/-- Agreement on every pair of matching paths is exactly perfect privacy. -/
theorem private_iff_compatible [TraceComplete P] :
    P.Private μ 0 ↔ P.Compatible μ μ :=
  private_zero_iff.trans compatible_iff.symm

/-- Two source laws admit a common perfect simulator iff they are compatible. -/
theorem compatible_iff_common [TraceComplete P] :
    P.Compatible μ ν ↔ ∃ s : P.Strategy, ∀ x,
      μ.map (P.view x) = P.ideal s x ∧ ν.map (P.view x) = P.ideal s x := by
  rw [compatible_iff]
  constructor
  · intro h
    have e (x : X) : μ.map (P.view x) = ν.map (P.view x) :=
      PMF.ext fun v => h x x v rfl
    have hp : P.Private μ 0 := private_zero_iff.mpr fun x y v hv => by
      rw [h x y v hv, e y]
    obtain ⟨s, hs⟩ := hp
    simp only [ENNReal.coe_zero, closeTo_zero_iff] at hs
    exact ⟨s, fun x => ⟨hs x, (e x).symm.trans (hs x)⟩⟩
  · rintro ⟨s, hs⟩ x y v h
    rw [(hs x).1, (hs y).2, TraceComplete.mass_eq s x y v h]

/-- Factor a slice into its mass and a probability law. At zero mass any law works. -/
private theorem slice (π : PMF (T × R)) (A : Set T) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∃ p : PMF R, ∀ B : Set R,
      π.toOuterMeasure (A ×ˢ B) = c * p.toOuterMeasure B := by
  let S : Set (T × R) := Prod.fst ⁻¹' A
  refine ⟨π.toOuterMeasure S, toOuterMeasure_ne_top π S, ?_⟩
  by_cases h : π.toOuterMeasure S = 0
  · refine ⟨π.map Prod.snd, fun B => ?_⟩
    rw [h, zero_mul]
    exact le_bot_iff.mp ((π.toOuterMeasure.mono (show A ×ˢ B ⊆ S from
      fun _ h' => h'.1)).trans_eq h)
  obtain ⟨r, hr, hs⟩ := Set.not_disjoint_iff.mp
    (mt (π.toOuterMeasure_apply_eq_zero_iff S).mpr h)
  refine ⟨(π.filter S ⟨r, hs, hr⟩).map Prod.snd, fun B => ?_⟩
  rw [PMF.toOuterMeasure_map_apply, mul_comm, toOuterMeasure_filter_mul_eq_inter]
  rfl

/-- Conditional laws of the remaining coins that a simulator may face after
seeing public history j and reply w. Ignore histories of probability zero. -/
@[expose] def residual (Q : Disclosure Y T W J) (π : PMF (T × R)) (j : J) (w : W) :
    Set (PMF R) :=
  {p | ∃ y, Q.release y w = j ∧ ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ B : Set R,
    π.toOuterMeasure ({t | Q.view y t = w} ×ˢ B) = c * p.toOuterMeasure B}

/-- One perfect strategy for a whole family of source laws. The strategy is
chosen before both the source and the client plan. -/
@[expose] def Serves (P : Disclosure X R V H) (laws : Set (PMF R)) : Prop :=
  Simulation.Uniform fun (p : laws) (s : P.Strategy) =>
    ∀ x, p.val.map (P.view x) = P.ideal s x

/-- When a simulator works for two source laws, the real views under those
laws agree on every plan. No trace-completeness assumption is needed. -/
theorem serves_iff_reference {laws : Set (PMF R)} (p : laws) :
    P.Serves laws ↔ ∀ q : laws, ∃ s : P.Strategy,
      (∀ x, p.val.map (P.view x) = P.ideal s x) ∧
      ∀ x, q.val.map (P.view x) = P.ideal s x :=
  Simulation.Difunctional.uniform_iff
    (works := fun (q : laws) (s : P.Strategy) => ∀ x, q.val.map (P.view x) = P.ideal s x)
    (fun ⦃_ _ _ _⦄ hs hy ht x => (hy x).trans ((hs x).symm.trans (ht x))) p

/-- A common simulator for every pair already supplies a common simulator for
the entire family. Empty families are allowed because trace completeness
provides a default strategy. -/
theorem serves_iff [TraceComplete P] {laws : Set (PMF R)} :
    P.Serves laws ↔ ∀ p ∈ laws, ∀ q ∈ laws, P.Compatible p q := by
  constructor
  · rintro ⟨s, hs⟩ p hp q hq
    exact compatible_iff_common.mpr ⟨s, fun x => ⟨hs ⟨p, hp⟩ x, hs ⟨q, hq⟩ x⟩⟩
  · intro h
    rcases laws.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · obtain ⟨s, _⟩ := TraceComplete.cover (P := P) (fun _ _ => 0)
      exact ⟨s, fun q => (Set.notMem_empty q.val q.property).elim⟩
    apply (serves_iff_reference ⟨p, hp⟩).mpr
    rintro ⟨q, hq⟩
    obtain ⟨s, hs⟩ := compatible_iff_common.mp (h p hp q hq)
    exact ⟨s, fun x => (hs x).1, fun x => (hs x).2⟩

private theorem scale_eq {π : PMF (T × R)} {p : PMF R} {A : Set T} {c : ℝ≥0∞}
    (h : ∀ B : Set R, π.toOuterMeasure (A ×ˢ B) = c * p.toOuterMeasure B) :
    c = (π.map Prod.fst).toOuterMeasure A := by
  have he : A ×ˢ (Set.univ : Set R) = Prod.fst ⁻¹' A := by
    ext
    simp
  have hu := (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  simpa only [he, ← PMF.toOuterMeasure_map_apply, hu, mul_one]
    using (h Set.univ).symm

private theorem private_seq_of_serves {π : PMF (T × R)}
    (hp : Q.Private (π.map Prod.fst) 0)
    (ht : ∀ j w, P.Serves (Q.residual π j w)) : (Q.seq P).Private π 0 := by
  obtain ⟨s, hs⟩ := hp
  choose t h using ht
  simp only [ENNReal.coe_zero, closeTo_zero_iff] at hs
  refine ⟨(s, t), fun ⟨y, g⟩ => ?_⟩
  rw [ENNReal.coe_zero, closeTo_zero_iff]
  ext ⟨w, v⟩
  rw [map_apply_eq_toOuterMeasure, seq_fiber]
  obtain ⟨c, _, p, he⟩ := slice π {r | Q.view y r = w}
  have e : c = Q.ideal s y w := by
    rw [scale_eq he, ← map_apply_eq_toOuterMeasure, hs]
  simp only [seq, bind_map_prodMk_apply, he, ← e]
  by_cases hc : c = 0
  · simp [hc]
  · have et := h (Q.release y w) w ⟨p, y, rfl, c, hc, he⟩ (g w)
    rw [← map_apply_eq_toOuterMeasure, et]

/-- At perfect privacy an arbitrary prefix exports exactly a family of remaining
source laws for each public history and reply. Every member of a family must use
the same continuation simulator. Neither component needs trace completeness. -/
theorem private_seq_zero_iff [Nonempty X] {π : PMF (T × R)} :
    (Q.seq P).Private π 0 ↔ Q.Private (π.map Prod.fst) 0 ∧
      ∀ j w, P.Serves (Q.residual π j w) := by
  refine ⟨?_, fun h => private_seq_of_serves h.1 h.2⟩
  rintro ⟨s, hs⟩
  simp only [ENNReal.coe_zero, closeTo_zero_iff] at hs
  have fst (y : Y) : (π.map Prod.fst).map (Q.view y) = Q.ideal s.1 y := by
    have e := congrArg (PMF.map Prod.fst) (hs (y, fun _ => Classical.arbitrary X))
    simpa only [seq, map_fst_bind_pair, PMF.map_comp, Function.comp_def] using e
  refine ⟨⟨s.1, fun y => by rw [fst, ENNReal.coe_zero, closeTo_zero_iff]⟩, ?_⟩
  rintro j w
  refine ⟨s.2 j w, ?_⟩
  rintro ⟨p, y, rfl, c, hc, he⟩ x
  have e : c = Q.ideal s.1 y w := by
    rw [scale_eq he, ← map_apply_eq_toOuterMeasure, fst]
  ext v
  apply (ENNReal.mul_right_inj hc (e ▸ PMF.apply_ne_top _ _)).mp
  have h := congrArg (fun q : PMF (W × V) => q (w, v)) (hs (y, fun _ => x))
  rw [map_apply_eq_toOuterMeasure, ← he]
  simp only [map_apply_eq_toOuterMeasure, seq_fiber] at h
  simpa only [seq, bind_map_prodMk_apply, e] using h

variable {Z U : Type u} {K : Type*} {D : Disclosure Z R U K}

/-- Contract inclusion. For trace-complete components, each pair of sources sharing
one perfect simulator for P must also share one for D. This imposes no correctness
or equality of the two components' observable outputs. -/
@[expose] def Refines (D : Disclosure Z R U K) (P : Disclosure X R V H) : Prop :=
  ∀ ⦃μ ν⦄, P.Compatible μ ν → D.Compatible μ ν

private theorem scale [Nonempty X] (h : D.Refines P) (p q : PMF R)
    {a b : ℝ≥0∞} (ha : a ≠ ⊤)
    (ht : P.Checks fun A B => a * p.toOuterMeasure A = b * q.toOuterMeasure B) :
    D.Checks fun A B => a * p.toOuterMeasure A = b * q.toOuterMeasure B := by
  let x := Classical.arbitrary X
  have e : a = b := by
    have hm (v : V) : a * (p.map (P.view x)) v = b * (q.map (P.view x)) v := by
      rw [map_apply_eq_toOuterMeasure, map_apply_eq_toOuterMeasure]
      exact ht x x v rfl
    simpa only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] using
      (tsum_congr (L := .unconditional V) hm)
  subst b
  by_cases h0 : a = 0
  · simp [Checks, h0]
  have hc : P.Compatible p q :=
    fun x y v e => (ENNReal.mul_right_inj h0 ha).mp (ht x y v e)
  exact fun x y v e => congrArg (a * ·) (h hc x y v e)

/-- A prefix can bias the unused coins in two different ways on matching
histories. Condition separately on both prefix events, then use refinement. -/
theorem Refines.after [Nonempty X] (h : D.Refines P) (Q : Disclosure Y T W J) :
    (Q.seq D).Refines (Q.seq P) := by
  intro π ρ ht
  rw [Compatible, checks_seq] at ht ⊢
  intro x y v hv
  obtain ⟨a, ha, p, hp⟩ := slice π {t | Q.view x t = v}
  obtain ⟨b, _, q, hq⟩ := slice ρ {t | Q.view y t = v}
  have e := ht x y v hv
  simp only [hp, hq] at e ⊢
  exact scale h p q ha e

private theorem compatible_swap {π ρ : PMF (R × T)} :
    (P.seq Q).Compatible π ρ ↔
      (Q.seq P).Compatible (π.map Prod.swap) (ρ.map Prod.swap) := by
  have swap (A : Set R) (B : Set T) : Prod.swap ⁻¹' (B ×ˢ A) = A ×ˢ B := by
    ext
    exact and_comm
  rw [Compatible, Compatible, checks_seq, checks_seq]
  simp only [Checks, PMF.toOuterMeasure_map_apply, swap]
  exact ⟨fun h y y' w e x x' v d => h x x' v d y y' w e,
    fun h x x' v d y y' w e => h y y' w e x x' v d⟩

/-- Perfect privacy refinement is preserved on both sides of adaptive composition.
Only the old components need inhabited plan spaces. -/
theorem Refines.seq {Y' W' : Type u'} {J' : Type*} {E : Disclosure Y' T W' J'}
    [Nonempty X] [Nonempty Y] (h : D.Refines P) (g : E.Refines Q) :
    (D.seq E).Refines (P.seq Q) := by
  intro π ρ ht
  exact g.after D (compatible_swap.mpr (h.after Q (compatible_swap.mp ht)))

/-- A fixed context with one bit of input, one random bit, one reply bit and
no release. On one input it reveals the random bit and on the other its negation. -/
@[expose] def switch : Disclosure Bool Bool Bool Unit :=
  round (fun _ => ()) (fun x b => x ^^ b)

/-- A fair tag selects one of two source laws. The prefix uses the tag as its coin. -/
@[expose] noncomputable def tagged (μ ν : PMF R) : PMF (Bool × R) :=
  (PMF.uniformOfFintype Bool).bind fun b => (if b then ν else μ).map (Prod.mk b)

private theorem tagged_mass (μ ν : PMF R) (x v : Bool) (A : Set R) :
    (tagged μ ν).toOuterMeasure ({b | switch.view x b = v} ×ˢ A) =
      (PMF.uniformOfFintype Bool (x ^^ v)) * (if x ^^ v then ν else μ).toOuterMeasure A := by
  rw [tagged, PMF.toOuterMeasure_bind_apply, tsum_eq_single (x ^^ v)]
  · rw [PMF.toOuterMeasure_map_apply]
    have he : Prod.mk (x ^^ v) ⁻¹' ({b | switch.view x b = v} ×ˢ A) = A := by
      ext r
      cases x <;> cases v <;> simp [switch, round]
    rw [he]
  · intro b hb
    rw [PMF.toOuterMeasure_map_apply]
    have hne : switch.view x b ≠ v := by
      cases x <;> cases b <;> cases v <;> simp_all [switch, round]
    have he : Prod.mk b ⁻¹' ({a | switch.view x a = v} ×ˢ A) = ∅ := by
      ext
      simp [hne]
    rw [he]
    simp

/-- All information needed for shared randomness is observable by one fixed
prefix. No probe on P, restrictions on the two laws or finite alphabets are needed. -/
theorem switch_private_iff [TraceComplete P] :
    (switch.seq P).Private (tagged μ ν) 0 ↔ P.Compatible μ ν := by
  have : TraceComplete switch := by
    unfold switch
    infer_instance
  rw [private_iff_compatible, Compatible, checks_seq]
  have h0 : (↑(Fintype.card Bool) : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  have ht : (↑(Fintype.card Bool) : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  constructor
  · intro h x y v hv
    have e := h false true false rfl x y v hv
    simp only [tagged_mass, uniformOfFintype_apply, ENNReal.mul_right_inj h0 ht] at e
    exact e
  · intro h a b t _ x y v hv
    rw [tagged_mass, tagged_mass, uniformOfFintype_apply, uniformOfFintype_apply]
    congr 1
    split <;> split
    · exact (h x x v rfl).symm.trans (h x y v hv)
    · exact (h y x v hv.symm).symm
    · exact h x y v hv
    · exact (h x y v hv).trans (h y y v rfl).symm

/-- Replacing P by D after any prefix preserves perfect privacy,
even when the prefix and the replacement share randomness. -/
theorem Refines.private_after [Nonempty X] [TraceComplete P] [TraceComplete D]
    (h : D.Refines P) {π : PMF (T × R)}
    (hp : (Q.seq P).Private π 0) : (Q.seq D).Private π 0 := by
  obtain ⟨hpref, tail⟩ := private_seq_zero_iff.mp hp
  exact private_seq_of_serves hpref fun j w => serves_iff.mpr fun p hp q hq =>
    h (serves_iff.mp (tail j w) p hp q hq)

/-- A single context suffices to characterize this preorder.
The context is fixed independently of both components. Vary only the joint source law. -/
theorem refines_iff_switch [Nonempty X] [TraceComplete P] [TraceComplete D] :
    D.Refines P ↔ ∀ π : PMF (Bool × R), (switch.seq P).Private π 0 →
      (switch.seq D).Private π 0 := by
  exact ⟨fun h _ => h.private_after, fun h μ ν hp =>
    switch_private_iff.mp (h (tagged μ ν) (switch_private_iff.mpr hp))⟩

/-- Standalone perfect privacy for every source loses information. A constant
and an echo are both private for every law. Only the constant may follow the
switch when the second source copies the tag. -/
theorem standalone_separation :
    let hide := round (fun _ : Unit => ()) (fun _ (_ : Bool) => false)
    let echo := round (fun _ : Unit => ()) (fun _ (b : Bool) => b)
    let π := tagged (PMF.pure false) (PMF.pure true)
    (∀ p, hide.Private p 0 ∧ echo.Private p 0) ∧
      (switch.seq hide).Private π 0 ∧ ¬ (switch.seq echo).Private π 0 := by
  dsimp only
  simp only [private_iff_compatible (P := round _ _), switch_private_iff, compatible_iff]
  simp [round]

-- An empty input type erases the entire prefix. Replacement by a constant is
-- then a refinement on source pairs but makes the nonprivate prefix reachable.
private example :
    let dead := round (fun _ : Empty => ()) (fun _ (_ : Unit) => ())
    let live := round (fun _ : Unit => ()) (fun _ (_ : Unit) => ())
    let π := PMF.pure (false, ())
    live.Refines dead ∧ (switch.seq dead).Private π 0 ∧ ¬ (switch.seq live).Private π 0 := by
  dsimp only
  have : TraceComplete switch := by
    unfold switch
    infer_instance
  refine ⟨fun p q _ => compatible_iff.mpr ?_, private_zero_iff.mpr ?_, ?_⟩
  · intro x y v _
    have hc (p : PMF Unit) : p.map (fun _ => ()) = PMF.pure () := PMF.map_const _ _
    simp only [round, hc]
  · exact fun x => (x.2 true).elim
  · intro h
    have e := private_zero_iff.mp h (false, fun _ => ()) (true, fun _ => ()) (false, ()) rfl
    simp [seq, switch, round] at e

-- Extensionality of a raw candidate alone cannot guarantee an adequate
-- simulator. Its real answer can be false while the only ideal answer is true.
private example :
    let P : Disclosure Unit Unit Bool Unit :=
      { view := fun _ _ => false
        release := fun _ _ => ()
        Strategy := Unit
        ideal := fun _ _ => PMF.pure true
        congr := fun _ _ _ _ => rfl }
    P.Compatible (PMF.pure ()) (PMF.pure ()) ∧ ¬ P.Private (PMF.pure ()) 0 := by
  dsimp only
  refine ⟨compatible_iff.mpr (fun _ _ _ _ => rfl), ?_⟩
  rintro ⟨s, hs⟩
  simpa using hs () {false}

end Cslib.Crypto.Disclosure
