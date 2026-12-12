/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.NonlinearCost.Basic
public import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Bound
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Binary
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Circuit
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Recovery
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Zhegalkin

/-!
# Eliminating guesses in arbitrary fan-in-two circuits

For a verifier with `n` ordinary bits, any number of witness bits and `k` nonaffine gates,
the projected predicate admits a deterministic De Morgan circuit with at most
`7 * (2*k+1) * (n+1)` gates for the ordinary affine forms and an additional cost of
a polynomial in `k+1` times `2 ^ ⌈3679*k/5462⌉`. The count `k` includes every
nonaffine gate of the verifier. Affine gates and reuse of intermediate values are
unrestricted. The proof compiles from the supplied circuit itself.

`complexity_existsGuess_le_of_binary` gives the decision bound.
`exists_decision_witness_le_of_binary` also recovers a witness on accepting inputs.
The latter pays for the ordinary forms only once across all the prefix tests.

## Main results

* `Cslib.Circuits.Boolean.WitnessProjection.complexity_existsGuess_le_of_binary`:
  deterministic De Morgan circuit size bound for `existsGuess` from nonaffine gate count.
* `Cslib.Circuits.Boolean.WitnessProjection.exists_decision_witness_le_of_binary`:
  joint decision and witness recovery circuit size bound from nonaffine gate count.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

variable {σ : Signature} {n m : ℕ}

/-- Project the last `m` inputs of any fan-in-two Boolean circuit, with the exponential
term governed solely by its number of nonaffine gates. -/
theorem complexity_existsGuess_le_of_binary (I : Interpretation σ Bool)
    (h : ∀ op, σ.Arity op ≤ 2) {f : BooleanFunction (n + m)} (c : Circuit σ (n + m) 1)
    (hc : c.Computes I (single f)) :
    let k := c.program.cost (nonlinearCost I)
    let N := 2 * k + 1
    let t := (3679 * k + 5461) / 5462
    complexity interpretation (single (existsGuess (p := m) f)) ≤
      N * ((n + 1) * 7) + (N * ((N + 1) * 7) + projectionCost N N k t (15 * 2 ^ t)) := by
  obtain ⟨d, hd, hk⟩ := exists_zhegalkin_of_binary I h c
  have hcost := complexity_existsGuess_le_of_zhegalkin (n := n) (m := m) d
    fun x => (congrFun hd x).trans (hc x)
  rw [hk] at hcost
  exact hcost

/-- Output the existential decision followed by `m` witness bits. Whenever the verifier
has a witness, the circuit's output bits after the decision form a valid one. -/
theorem exists_decision_witness_le_of_binary (I : Interpretation σ Bool)
    (h : ∀ op, σ.Arity op ≤ 2) {f : BooleanFunction (n + m)} (c : Circuit σ (n + m) 1)
    (hc : c.Computes I (single f)) :
    let k := c.program.cost (nonlinearCost I)
    let N := 2 * k + 1
    let t := (3679 * k + 5461) / 5462
    let q := projectionCost N N k t (15 * 2 ^ t)
    ∃ w : (Fin n → Bool) → Fin m → Bool,
      complexity interpretation (fun x => Fin.append (single (existsGuess (p := m) f) x) (w x)) ≤
        N * ((n + 1) * 7) + (N * ((N + 1) * 7) + q +
          (N * (N * ((N + N + 1) * 7) + q) + 1)) ∧
      ∀ x, existsGuess (p := m) f x = true → f (Fin.append x (w x)) = true := by
  obtain ⟨d, hd, hk⟩ := exists_zhegalkin_of_binary I h c
  obtain ⟨g, P, M, hg, hf⟩ := exists_offset_of_zhegalkin (n := n) (m := m) d
    fun x => (congrFun hd x).trans (hc x)
  rw [← hk]
  obtain ⟨w, hw, hit⟩ := exists_decision_witness_le_of_products f g P M le_rfl hf
  exact ⟨w, hw.trans (Nat.add_le_add hg le_rfl), hit⟩

-- More nonaffine gates than witness bits, and too many ordinary inputs for the full
-- truth table bound to give this estimate. This charges all ordinary gates as well.
private example (I : Interpretation σ Bool) (h : ∀ op, σ.Arity op ≤ 2)
    {f : BooleanFunction (1024 + 256)} (c : Circuit σ (1024 + 256) 1)
    (hc : c.Computes I (single f)) (hk : c.program.cost (nonlinearCost I) = 310) :
    complexity interpretation (single (existsGuess (p := 256) f)) < 2 ^ 255 := by
  have hcost := complexity_existsGuess_le_of_binary (n := 1024) (m := 256) I h c hc
  rw [hk] at hcost
  exact hcost.trans_lt (by decide +kernel)

end Cslib.Circuits.Boolean.WitnessProjection
