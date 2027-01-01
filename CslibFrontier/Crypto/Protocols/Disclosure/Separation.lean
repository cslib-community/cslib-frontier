/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Disclosure
import Mathlib.Tactic.NormNum
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.BindBad

/-!
# An unbounded ratio of adaptive to simultaneous simulation errors

The first call displays a random index and a fair bit. The second returns the bit,
flipped only at a requested index. Both calls in isolation perfectly hide their input.
If they use the same coins, a fixed request changes the bit with probability at most
`1 / |I|`. A client who sees the index can always flip it or always leave it alone.
An online simulator must spend at least `1 / 2` error, regardless of `|I|`.

This family separates the two composition rules outside the hypotheses of
`Disclosure.Probe.seq_iff_together`. Both releases are constant in this family.
A second example removes just the perfect reference simulator, retaining a probe.
-/

public section

namespace Cslib.Crypto.Disclosure

open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

variable {I : Type} [DecidableEq I]

/-- A request may name one index where the reply bit is complemented, or abstain. -/
@[expose] def flipAt (x : Option I) (r : I × Bool) : Bool :=
  if x = some r.1 then !r.2 else r.2

variable [Fintype I] [Nonempty I]

/-- Each call separately has a perfect simulator. For any fixed request the
conditional flip permutes the uniform source. -/
theorem flipAt_private :
    (round (fun _ : Unit => ()) (fun _ => id)).Private (PMF.uniformOfFintype (I × Bool)) 0 ∧
    (round (fun _ => ()) (flipAt (I := I))).Private (PMF.uniformOfFintype _) 0 := by
  constructor
  · exact ⟨fun _ => PMF.uniformOfFintype _, fun _ => by
      change CloseTo ((PMF.uniformOfFintype _).map id) _ _
      rw [PMF.map_id]
      exact CloseTo.refl _⟩
  refine ⟨fun _ => PMF.uniformOfFintype Bool, fun x => ?_⟩
  let f (r : I × Bool) := (r.1, flipAt x r)
  have hi : Function.Involutive f := by
    rintro ⟨i, b⟩
    by_cases h : x = some i <;> simp [f, flipAt, h]
  change CloseTo ((PMF.uniformOfFintype _).map (Prod.snd ∘ hi.toPerm)) _ _
  rw [← PMF.map_comp, uniformOfFintype_map_equiv, uniformOfFintype_prod_map_snd]
  exact CloseTo.refl _

/-- Under reuse, the simultaneous simulator always returns the unmodified bit. -/
theorem flipAt_together :
    (together (fun _ : Unit => ()) (fun _ => id) (fun _ => ()) (flipAt (I := I))).Private
      ((PMF.uniformOfFintype (I × Bool)).map fun r => (r, r)) (Fintype.card I : ℝ≥0)⁻¹ := by
  let u := PMF.uniformOfFintype (I × Bool)
  refine ⟨fun _ => u.map (fun r => (r, r.2)), fun x => ?_⟩
  rw [PMF.map_comp]
  change CloseTo (u.map fun r => (r, flipAt x.2 r)) (u.map fun r => (r, r.2)) _
  obtain ⟨i⟩ := ‹Nonempty I›
  let j := x.2.getD i
  have he : u.toOuterMeasure (Prod.fst ⁻¹' {j}) = (Fintype.card I : ℝ≥0)⁻¹ := by
    rw [← PMF.toOuterMeasure_map_apply, uniformOfFintype_prod_map_fst,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  rw [← he]
  apply CloseTo.map_of_bad
  intro r _ hr
  have hn : x.2 ≠ some r.1 := fun h => hr (by simp [j, h])
  simp [flipAt, hn]

/-- Under the same reuse, the two adaptive plans "abstain" and "name the displayed
index" have disjoint real transcripts and identical ideal laws. -/
theorem flipAt_seq_lower {ε : ℝ≥0}
    (h : ((round (fun _ : Unit => ()) (fun _ => id)).seq
        (round (fun _ => ()) (flipAt (I := I)))).Private
          ((PMF.uniformOfFintype (I × Bool)).map fun r => (r, r)) ε) :
    1 ≤ ε + ε := by
  obtain ⟨s, hs⟩ := h
  have hd := (hs ((), fun _ => none)).trans (hs ((), fun r => some r.1)).symm
  have he := hd.map (fun v => v.1.2 ^^ v.2)
  have hpair : CloseTo (PMF.pure false) (PMF.pure true) (ε + ε) := by
    have hc (b : Bool) : (PMF.uniformOfFintype (I × Bool)).map (fun _ => b) = PMF.pure b :=
      PMF.map_const _ _
    simpa only [PMF.map_comp, Function.comp_def, seq, round, flipAt, reduceCtorEq,
      id_eq, ↓reduceIte, Bool.xor_self, Bool.xor_not_self, hc] using he
  apply ENNReal.coe_le_coe.mp
  simpa using hpair {false}

/-- Four indices suffice for a strict separation at error (1/4). -/
theorem flipAt_separation :
    let π := (PMF.uniformOfFintype (Fin 4 × Bool)).map fun r => (r, r)
    let e := (4 : ℝ≥0)⁻¹
    (together (fun _ : Unit => ()) (fun _ => id) (fun _ => ()) flipAt).Private π e ∧
      ¬ ((round (fun _ : Unit => ()) (fun _ => id)).seq
          (round (fun _ => ()) flipAt)).Private π e := by
  refine ⟨by simpa using flipAt_together (I := Fin 4), fun h => ?_⟩
  have he : (1 : ℝ≥0) ≤ 4⁻¹ + 4⁻¹ := flipAt_seq_lower h
  rw [← NNReal.coe_le_coe] at he
  norm_num at he

/-! ## A probe without a perfect reference simulator -/

namespace MissingSimulator

private def tag : Bool ⊕ Option Bool → Bool
  | .inl _ => false
  | .inr _ => true

private def send : Bool ⊕ Option Bool → Bool → Bool
  | .inl a, t => a ^^ t
  | .inr none, _ => false
  | .inr (some b), t => b == t

private def supply (r : Bool × Bool × Bool) : Bool × Bool :=
  (r.1, r.1 ^^ (r.2.1 && r.2.2))

private noncomputable def joint := (PMF.uniformOfFintype _).map supply

private noncomputable def testBit :
    (Disclosure.round tag send).Probe (PMF.uniformOfFintype Bool) where
  Seed := Bool
  draw := PMF.uniformOfFintype _
  ask := Sum.inl
  read a w := a ^^ w
  hidden _ _ _ := rfl
  recover a t := by cases a <;> cases t <;> rfl
  blind w := uniformOfFintype_map_equiv
    (Function.Involutive.toPerm (fun b => b ^^ w) (by intro b; cases b <;> cases w <;> rfl))

-- The first bit is fair. Emit a second independent bit with probability 1/2 or 1/4
-- of being true according to the only information released, the input class.
private def sim (b : Bool) (r : Bool × Bool × Bool) : Bool × Bool :=
  (r.1, if b then r.2.1 && r.2.2 else r.2.1)

end MissingSimulator

open MissingSimulator in
/-- A probe on its own does not justify replacing an adaptive call by a simultaneous
one. The first and second bits agree with probability 3/4. The left input class lets
the client flip the second bit and supports a probe. The right class lets it suppress
the bit or test it against a guess. Always suppressing and guessing the first bit
have identical releases but their final replies differ in law by 3/4. -/
theorem exists_probe_separation :
    ∃ (m : Bool ⊕ Option Bool → Bool) (g : Bool ⊕ Option Bool → Bool → Bool)
      (π : PMF (Bool × Bool)),
      Nonempty ((round m g).Probe (PMF.uniformOfFintype Bool)) ∧
      (together (fun _ : Unit => ()) (fun _ => id) m g).Private π (1 / 4) ∧
      ¬ ((round (fun _ : Unit => ()) (fun _ => id)).seq (round m g)).Private π (1 / 4) := by
  refine ⟨tag, send, joint, ⟨testBit⟩, ?_, ?_⟩
  · refine ⟨fun h => (PMF.uniformOfFintype _).map (sim h.2), fun x => ?_⟩
    change CloseTo (joint.map fun p => (p.1, send x.2 p.2))
      ((PMF.uniformOfFintype _).map (sim (tag x.2))) ↑(1 / 4 : ℝ≥0)
    rw [closeTo_coe_iff_dist_le, PMF.dist_eq, joint, PMF.map_comp]
    rcases x with ⟨_, (a | (_ | a))⟩ <;> try cases a
    all_goals
      simp only [map_apply_toReal]
      norm_num [PMF.uniformOfFintype_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, supply, Function.comp_def, sim, tag, send]
  · rintro ⟨s, hs⟩
    have hd := (hs ((), fun _ => .inr none)).trans (hs ((), fun v => .inr (some v))).symm
    have hm := hd.map Prod.snd
    rw [← ENNReal.coe_add, closeTo_coe_iff_dist_le, PMF.dist_eq] at hm
    simp only [Disclosure.seq, Disclosure.round, joint, PMF.map_comp, map_apply_toReal] at hm
    norm_num [PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      supply, Function.comp_def, send] at hm

end Cslib.Crypto.Disclosure
