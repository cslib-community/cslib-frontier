/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.Sazonov
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Classes.TFNP.SearchToDecision
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# SAT search with an internally quantified exponent

Apply the countermodel construction of `Sazonov` to the library's CNF verifier. The sentence
uses the projection of a concrete witness relation. On the standard words that projection is
exactly the image of `SAT`. In a substructure its existential quantifier ranges over the
substructure, which is essential to the proof.

## Main definitions

* `satWitnesses` pairs a valid CNF encoding with an accepting certificate of the same length.

## Main results

* `exists_satWitness_iff` identifies the projection, including rejection of malformed inputs.
* `standard_clockedSearch_sat_iff` gives the equivalence with `P = NP` on standard words.
* `not_models_not_clockedSearch_sat` gives semantic non-entailment for this search formulation.
  The countermodel allows a nonstandard exponent and imposes no halting requirement on
  negative instances. The result concerns semantic consequence in the one-sorted language.
  There is no formalization of the syntactic proof system of PV in this file.
-/

public section

namespace Cslib.Logic.BoundedArithmetic.Sazonov

open _root_.Turing.MultiTapeTM Cslib.Complexity FirstOrder.Language

/-- A correctly encoded CNF and a satisfying certificate of the verifier's prescribed length. -/
@[expose] def satWitnesses : Set (List Bool × List Bool) :=
  {p | ∃ φ, encCNF φ = p.1 ∧ p.2.length = p.1.length ∧ SAT.verifier (φ, p.2) = true}

/-- The standard existential projection of the witness relation is exactly encoded SAT. -/
theorem exists_satWitness_iff (x : List Bool) :
    (∃ w, (x, w) ∈ satWitnesses) ↔ x ∈ encCNF '' SAT := by
  constructor
  · rintro ⟨w, φ, rfl, hlen, hv⟩
    exact ⟨φ, (SAT.isVerifier φ).mpr ⟨w, by simpa using hlen, hv⟩, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨w, hlen, hv⟩ := (SAT.isVerifier φ).mp hφ
    exact ⟨w, φ, rfl, by simpa using hlen, hv⟩

/-- Decoding, checking the encoding and length, and running the CNF verifier take
polynomial time in the framed input-certificate pair. -/
theorem satWitnesses_mem_P : satWitnesses ∈ P (encProd encBits encBits) := by
  have hdec := cnfDecoder.computableInPolyTime
  have henc : ComputableInPolyTime (fun φ => encCNF φ) encCNF encBits := .of_eq fun _ => rfl
  have hv := SAT.computableInPolyTime_verifier
  refine mem_P.mpr ⟨fun p => decide (encCNF (cnfDecoder.decode p.1) = p.1) &&
    decide (p.2.length = p.1.length) && SAT.verifier (cnfDecoder.decode p.1, p.2),
    by fun_prop, fun p => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨φ, hφ, hlen, hval⟩
    rw [← hφ, cnfDecoder.decode_enc]
    exact ⟨⟨rfl, hlen.trans (congrArg List.length hφ.symm)⟩, hval⟩
  · rintro ⟨⟨heq, hlen⟩, hval⟩
    exact ⟨cnfDecoder.decode p.1, heq, hlen, hval⟩

/-- Over the standard words, the precise sentence used in the countermodel is equivalent
to `P = NP` on binary inputs. One direction checks the output of the bounded simulation
and applies Cook–Levin. The other uses polynomial-time search to decision for the graph
of the actual SAT certificates. -/
theorem standard_clockedSearch_sat_iff :
    List Bool ⊨ clockedSearch satWitnesses ↔ P encBits = NP encBits := by
  rw [standard_clockedSearch_iff]
  let R := fun x w => (x, w) ∈ satWitnesses
  have hFNP : R ∈ FNP encBits := by
    refine ⟨polyBalanced_of_length_eq (p := Polynomial.X) ?_, satWitnesses_mem_P⟩
    rintro p ⟨φ, _, hlen, _⟩
    simpa using hlen
  have toSAT (h : searchDomain R ∈ P encBits) : SAT ∈ P encCNF := by
    obtain ⟨D, hD, hdec⟩ := mem_P.mp h
    refine ⟨fun φ => D (encCNF φ), hD.comp (.of_eq fun _ => rfl), fun φ => ?_⟩
    rw [← hdec]
    change φ ∈ SAT ↔ ∃ w, (encCNF φ, w) ∈ satWitnesses
    rw [exists_satWitness_iff, encCNF.injective.mem_set_image]
  constructor
  · rintro ⟨f, hf, hfind⟩
    apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P
    apply toSAT
    obtain ⟨V, hV, hmem⟩ := mem_P.mp satWitnesses_mem_P
    refine ⟨fun x => V (x, f x), hV.comp (.prod .id' hf), fun x => ?_⟩
    rw [← hmem]
    exact ⟨fun ⟨w, hw⟩ => hfind x w hw, fun hw => ⟨f x, hw⟩⟩
  · intro h
    have hdom := searchDomain_mem_NP hFNP
    rw [← h] at hdom
    obtain ⟨_, f, hf, hsol⟩ :=
      FNP_subset_FPSearch_iff_SAT_mem_P.mpr (toSAT hdom) encBits hFNP
    refine ⟨_, hf.optionGetDWithInput (.const []), fun x y hy => ?_⟩
    change R x ((f x).getD [])
    cases hx : f x with
    | none => exact (hsol.notMem hx ⟨y, hy⟩).elim
    | some w => exact hsol.rel hx

/-- The true universal theory of words cannot rule out deterministic SAT witness search
by the deadline `(|x|+2)^k` for a single internally quantified binary exponent `k`. -/
theorem not_models_not_clockedSearch_sat :
    ¬ (universalTheory ⊨ᵇ (clockedSearch satWitnesses).not) :=
  not_models_not_clockedSearch satWitnesses_mem_P

end Cslib.Logic.BoundedArithmetic.Sazonov
