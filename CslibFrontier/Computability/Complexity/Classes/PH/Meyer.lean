/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier.Encoding
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds
import CslibFrontier.Computability.Complexity.Classes.EXP.Assignment
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.List.TakeQuantifiers

/-!
# Meyer's theorem

If every language in `EXP` is in `P/poly`, then `EXP = Σ₂ᵖ`
[Arora and Barak, Theorem 6.14, web draft 2007-01-08][AroraBarak07], a theorem that
[Karp and Lipton][KarpLipton1980] attribute to A. Meyer. The draft leaves the proof as an
exercise (Chapter 6, Exercise 3).

The proof here goes through the succinct tableau of a problem `A ∈ EXP`
(`Cslib.Complexity.nonempty_expTableau_of_mem_EXP`). Under the hypothesis, `a ∈ A` exactly when
the formula decoded by the decoder circuit of `a` has a satisfying assignment computed by a
circuit of size polynomial in `|a|`
(`Cslib.Complexity.ExpTableau.exists_polynomial_mem_iff_exists_circuit`). A `Σ₂` verifier guesses
the description of such a circuit and then checks, for every clause index, that the clause is
satisfied: the circuit that looks for a violated clause
(`Cslib.Circuits.Boolean.SuccinctVerifier.certificateCircuit`) is unsatisfiable. The reverse
inclusion `Σ₂ᵖ ⊆ EXP` holds unconditionally (`Cslib.Complexity.SigmaP_subset_EXP`).

With the time hierarchy theorem this shows that if `P = NP`, then `EXP ⊄ P/poly`
[Arora and Barak, the remark after Theorem 6.14, web draft 2007-01-08][AroraBarak07]. Under
`P = NP` the polynomial hierarchy collapses to `P`, so `EXP ⊆ P/poly` would give `EXP = Σ₂ᵖ ⊆ P`,
against `P ⊂ EXP` (`Cslib.Complexity.P_ssubset_EXP`).

## Main results

* `Cslib.Complexity.EXP_eq_SigmaP_two_of_EXP_subset_PPoly`: **Meyer's theorem**, if every
  language in `EXP` is in `P/poly`, then `EXP = Σ₂ᵖ`.
* `Cslib.Complexity.exists_mem_EXP_notMem_PPoly_of_P_eq_NP`: if `P = NP`, then some language in
  `EXP` is not in `P/poly`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, 2007 web draft][AroraBarak07]
* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SuccinctVerifier
  Turing.MultiTapeTM AlgorithmsToLowerBounds

/-- Small-witness satisfiability of uniformly constructible succinct formulas is in `Σ₂`: guess
the certificate of a circuit with at most `s a` gates, and check that the circuit looking for a
clause violated by its truth table is unsatisfiable, which is a `coNP` condition. -/
private theorem smallWitnessLanguage_mem_SigmaP_two {α : Type} {enc : α ↪ List Bool}
    {q r s : α → ℕ} {D : ∀ a, Circuit signature (q a) (3 * (r a + 1))}
    (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary)
    (hD : ComputableInPolyTime (fun a => (D a).code) enc encCode) :
    smallWitnessLanguage D s ∈ SigmaP 2 enc := by
  have hℓ : ComputableInPolyTime (fun a => certLength (r a) (s a)) enc encUnary := by
    unfold certLength
    fun_prop
  obtain ⟨c, d, hbound⟩ := hℓ.polyBounded_length.exists_le
  -- a guessed word of polynomial length, whose first `certLength` bits are the certificate
  let query : α × List Bool → Σ n, Circuit signature n 1 :=
    fun x => certificateQuery D s (x.1, x.2.take (certLength (r x.1) (s x.1)))
  have hquery : ComputableInPolyTime query (encProd enc encBits) (encCircuit 1) :=
    (computableInPolyTime_certificateQuery hq hr hs hD).comp
      ((ComputableInPolyTime.fst enc encBits).prod
        (ComputableInPolyTime.bitsTakeWithInput (.snd enc encBits) (hℓ.comp (.fst enc encBits))))
  have hB : {x | query x ∉ CircuitSAT} ∈ PiP 1 (encProd enc encBits) := by
    rw [PiP_one_eq_coNP]
    exact PolyTimeReducible.mem_NP ⟨query, hquery, fun _ => not_not⟩ CircuitSAT.mem_NP
  refine mem_SigmaP_succ_iff.2 ⟨.C c * (.X + 1) ^ d, _, hB, Set.ext fun a => ?_⟩
  have hle : certLength (r a) (s a) ≤
      (Polynomial.C c * (.X + 1) ^ d).eval (enc a).length := by
    simpa using hbound a
  exact (exists_not_mem_CircuitSAT_certificateCircuit_iff (D a) (s a)).symm.trans
    (List.exists_length_eq_take_iff (P := fun w => certificateQuery D s (a, w) ∉ CircuitSAT)
      hle).symm

/-- **Meyer's theorem** [Arora and Barak, Theorem 6.14, web draft 2007-01-08][AroraBarak07],
attributed to A. Meyer by [Karp and Lipton][KarpLipton1980]: if every language in `EXP` is in
`P/poly`, then `EXP = Σ₂ᵖ`. Both classes are taken for languages of bit strings (`encBits`). -/
theorem EXP_eq_SigmaP_two_of_EXP_subset_PPoly
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ PPoly) :
    EXP encBits = SigmaP 2 encBits := by
  refine Set.Subset.antisymm (fun A hA => ?_) (SigmaP_subset_EXP 2)
  obtain ⟨E⟩ := nonempty_expTableau_of_mem_EXP hA
  choose c hcode _ hc using E.decoder
  obtain ⟨p, hp⟩ := E.exists_polynomial_mem_iff_exists_circuit h
  -- `a ∈ A` exactly when the decoded formula has a satisfying circuit with at most `p |a|` gates
  have hA' : A = smallWitnessLanguage c fun a => p.eval a.length :=
    Set.ext fun a => hp a (c a) (hc a)
  rw [hA']
  exact smallWitnessLanguage_mem_SigmaP_two E.clauseBits_polyTime E.labelBits_polyTime
    ((ComputableInPolyTime.unary_eval p).comp ComputableInPolyTime.length_bits)
    (E.decoderCode_polyTime.of_enc_eq fun a => congrArg _ (hcode a))

/-- **If `P = NP`, then `EXP ⊄ P/poly`**
[Arora and Barak, the remark after Theorem 6.14, web draft 2007-01-08][AroraBarak07]: some
language of bit strings in `EXP` is not in `P/poly`. Otherwise Meyer's theorem gives
`EXP = Σ₂ᵖ`, and `P = NP` collapses `Σ₂ᵖ` into `P`, against the time hierarchy theorem
(`P_ssubset_EXP`). -/
theorem exists_mem_EXP_notMem_PPoly_of_P_eq_NP (h : P encBits = NP encBits) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits ∧ L ∉ PPoly := by
  by_contra! hc
  refine P_ssubset_EXP.not_subset ?_
  rw [EXP_eq_SigmaP_two_of_EXP_subset_PPoly hc, ← PH_eq_P_of_P_encBits_eq_NP h]
  exact SigmaP_subset_PH 2

end Cslib.Complexity
