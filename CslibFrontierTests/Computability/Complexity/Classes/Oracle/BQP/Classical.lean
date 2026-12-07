/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Classical
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for `BPP^A ⊆ BQP^A` and `P^A ⊆ BQP^A`

Concrete checks for `BPPWithOracle`, `PWithOracle_subset_BPPWithOracle`,
`BPPWithOracle_subset_BQPWithOracle`, and `PWithOracle_subset_BQPWithOracle`, including a
two-sided noisy 2-coin oracle verifier.
-/

public section

namespace CslibFrontierTests.OracleBQPClassical

open Cslib.Complexity Turing.MultiTapeTM

-- Every oracle language `A` lies in `BPP^A` and `BQP^A` via `P^A ⊆ BPP^A ⊆ BQP^A`.
example (A : Set (List Bool)) : A ∈ BPPWithOracle A encBits :=
  PWithOracle_subset_BPPWithOracle A encBits (mem_PWithOracle_self A)

example (A : Set (List Bool)) : A ∈ BQPWithOracle A encBits :=
  PWithOracle_subset_BQPWithOracle A encBits (mem_PWithOracle_self A)

example : ({[true]} : Set (List Bool)) ∈ BQPWithOracle {[true]} encBits :=
  BPPWithOracle_subset_BQPWithOracle {[true]} encBits
    (PWithOracle_subset_BPPWithOracle {[true]} encBits (mem_PWithOracle_self {[true]}))

open Classical in
/-- A 2-coin bounded-error oracle verifier for `A` with exact two-sided error `1 / 4`: on yes
instances it accepts unless both coins are `false`; on no instances it accepts only when both coins
are `true`. -/
noncomputable def noisyQuery (A : Set (List Bool)) (p : List Bool × List Bool) : Bool :=
  let b₀ := p.2.headD false
  let b₁ := (p.2.drop 1).headD false
  if decide (p.1 ∈ A) then b₀ || b₁ else b₀ && b₁

open Classical in
/-- `noisyQuery A` decides `A` with two-sided error `1 / 4` using 2 random bits, witnessing
`A ∈ BPPWithOracle A encBits` directly and hence `A ∈ BQPWithOracle A encBits`. -/
theorem mem_BPPWithOracle_via_noisyQuery (A : Set (List Bool)) :
    A ∈ BPPWithOracle A encBits := by
  refine mem_BPPWithOracle.mpr ⟨Polynomial.C 2, noisyQuery A, ?_,
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have hq : ComputableInPolyTimeWithOracle A (fun p : List Bool × List Bool => decide (p.1 ∈ A))
        (encProd encBits encBits) encBool :=
      (computableInPolyTimeWithOracle_mem A).preprocess (.fst encBits encBits)
    let combine : (List Bool × List Bool) → Bool → Bool := fun p bit =>
      let b₀ := p.2.headD false
      let b₁ := (p.2.drop 1).headD false
      if bit then b₀ || b₁ else b₀ && b₁
    have hpost : ComputableInPolyTime (fun x : (List Bool × List Bool) × Bool => combine x.1 x.2)
        (encProd (encProd encBits encBits) encBool) encBool := by
      have hr : ComputableInPolyTime (fun x : (List Bool × List Bool) × Bool => x.1.2)
          (encProd (encProd encBits encBits) encBool) encBits := by fun_prop
      have hb₀ : ComputableInPolyTime (fun x : (List Bool × List Bool) × Bool => x.1.2.headD false)
          (encProd (encProd encBits encBits) encBool) encBool :=
        (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hr
      have hb₁ : ComputableInPolyTime
          (fun x : (List Bool × List Bool) × Bool => (x.1.2.drop 1).headD false)
          (encProd (encProd encBits encBits) encBool) encBool :=
        (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
          (ComputableInPolyTime.bitsDropWithInput hr (.const 1))
      exact (ComputableInPolyTime.snd _ _).ite
        (ComputableInPolyTime.bool_or.comp (hb₀.prod hb₁))
        (ComputableInPolyTime.bool_and.comp (hb₀.prod hb₁))
    exact hq.map_with (g := combine) hpost
  · rw [BoundedErrorAt, Polynomial.eval_C]
    simp only [noisyQuery, decide_eq_true_eq, ite_eq_left (show a ∈ A from ha)]
    decide
  · rw [BoundedErrorAt, Polynomial.eval_C]
    simp only [noisyQuery, decide_eq_true_eq, ite_eq_right (show a ∉ A from ha)]
    decide

example (A : Set (List Bool)) : A ∈ BQPWithOracle A encBits :=
  BPPWithOracle_subset_BQPWithOracle A encBits (mem_BPPWithOracle_via_noisyQuery A)

end CslibFrontierTests.OracleBQPClassical
