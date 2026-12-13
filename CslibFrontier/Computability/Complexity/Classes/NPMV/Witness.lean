/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Tactic.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Witnesses for multivalued NP functions

Pack an output word and an NP certificate for the output graph into one fixed-length guess.
The deterministic computation checks the certificate and tags the output on success.

## Main results

* `Cslib.Complexity.exists_outputVerifier_of_mem_NPMV`
-/

public section

namespace Cslib.Complexity

open Polynomial Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {R : α → List Bool → Prop}

private def checkOutput (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : (α × List Bool) × List Bool → Bool) (aw : α × List Bool) : List Bool :=
  let out := undelimit aw.2
  let cert := undelimit (dropDelimited aw.2)
  let pair := (aw.1, out)
  if decide (cert.length = p.eval (encProd enc encBits pair).length) && V (pair, cert) then
    true :: out
  else []

private theorem checkOutput_polyTime (p : Polynomial ℕ)
    {V : (α × List Bool) × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd (encProd enc encBits) encBits) encBool) :
    ComputableInPolyTime (checkOutput enc p V) (encProd enc encBits) encBits := by
  unfold checkOutput
  polytime

/-- An NPMV graph has a deterministic polynomial-time decoder of fixed-length guesses.
The successful decoder outputs are exactly the graph's values, with an acceptance tag. -/
theorem exists_outputVerifier_of_mem_NPMV (h : R ∈ NPMV enc) :
    ∃ (q : Polynomial ℕ) (f : α × List Bool → List Bool),
      ComputableInPolyTime f (encProd enc encBits) encBits ∧
      ∀ a y, R a y ↔ ∃ w : List Bool, w.length = q.eval (enc a).length ∧ f (a, w) = true :: y := by
  obtain ⟨⟨b, hb⟩, hNP⟩ := h
  obtain ⟨p, V, hV, hspec⟩ := mem_NP.mp hNP
  let q := (2 * b + 1) + (2 * p.comp (2 * X + 1 + b) + 1)
  refine ⟨q, checkOutput enc p V, checkOutput_polyTime p hV, fun a y => ?_⟩
  constructor
  · intro hy
    obtain ⟨cert, hlen, hvalid⟩ := (hspec (a, y)).mp hy
    have hcert : cert.length ≤ p.eval (2 * (enc a).length + 1 + b.eval (enc a).length) := by
      rw [hlen, length_encProd, encBits_apply]
      exact p.eval_mono (Nat.add_le_add_left (hb a y hy) _)
    have hfit : (delimit y ++ delimit cert).length ≤ q.eval (enc a).length := by
      simp only [List.length_append, length_delimit, q, eval_add, eval_mul, eval_comp, eval_X,
        eval_ofNat, eval_one]
      have := hb a y hy
      omega
    let pad := List.replicate (q.eval (enc a).length - (delimit y ++ delimit cert).length) false
    refine ⟨(delimit y ++ delimit cert) ++ pad, ?_, ?_⟩
    · simp only [List.length_append, pad, List.length_replicate]
      exact Nat.add_sub_of_le (by simpa only [List.length_append] using hfit)
    · simp [checkOutput, List.append_assoc, hlen, hvalid]
  · rintro ⟨w, -, hw⟩
    change (if decide ((undelimit (dropDelimited w)).length =
        p.eval (encProd enc encBits (a, undelimit w)).length) &&
        V ((a, undelimit w), undelimit (dropDelimited w)) then true :: undelimit w else []) =
        true :: y at hw
    split at hw
    · rename_i hv
      have hy : undelimit w = y := (List.cons.inj hw).2
      rw [Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [hy] at hv
      exact (hspec (a, y)).mpr ⟨_, hv.1, hv.2⟩
    · contradiction

end Cslib.Complexity
