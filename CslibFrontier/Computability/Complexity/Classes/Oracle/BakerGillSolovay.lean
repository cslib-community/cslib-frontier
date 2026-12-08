/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Diagonal
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# An oracle relative to which `P` and `NP` differ

For an oracle language `B`, the unary length language `Cslib.Complexity.unaryLengthLanguage B`
consists of the words `1ⁿ` such that `B` has a word of length `n`. Baker, Gill and Solovay
construct an oracle `B` for which this language is not in `P` relative to `B`. For every `B`, its
unary length language is in `NP` relative to that same `B` (a certificate is a word of length `n`
in `B`) [BakerGillSolovay1975]. We follow [Arora and Barak, Theorem 3.7][AroraBarak09].

The oracle diagonalizes against all candidate deciders at once
(`Cslib.Complexity.exists_oracle_diagonal`). The candidates are the fair-coin tables with one
oracle channel and control states `Fin m`, under the clocks `c * (n + 1) ^ d`, run on `1ⁿ` with
every coin fixed to `false`. They are countably many, and each makes at most one request per
instruction, hence fewer than `2 ^ n` requests for all large `n`. Every decider in `P` relative to
`B` is one of them on the instances `1ⁿ`
(`Cslib.Complexity.BakerGillSolovay.Candidate.exists_interpret_outputOn_eq`), so none decides the
unary length language (`Cslib.Complexity.exists_unaryLengthLanguage_notMem_PWithOracle`).

The verifier checks that the instance consists of `true` symbols, by a two-state transducer, and
makes one request: the certificate itself
(`Cslib.Complexity.unaryLengthLanguage_mem_NPWithOracle`).
Relative to the diagonal oracle, `P` is therefore strictly contained in `NP`
(`Cslib.Complexity.exists_PWithOracle_ssubset_NPWithOracle`).

The query argument also applies to reductions into a fixed language. Test the machine's output
for membership in the encoded target after its last oracle query. This test need not be
efficient, since the diagonalization bounds only the oracle queries of the candidate reduction.
Taking 3SAT as the target gives Exercise 3 §6 of the January 2007 draft [AroraBarak07].

## Main definitions

* `Cslib.Complexity.unaryLengthLanguage`: the words `1ⁿ` such that the oracle has a word of
  length `n`.
* `Cslib.Complexity.BakerGillSolovay.Candidate.outputOn`,
  `Cslib.Complexity.BakerGillSolovay.Candidate.acceptOn`: the output of a clocked oracle machine
  on a word, and whether it accepts the word, each with its request bounds.

## Main results

* `Cslib.Complexity.exists_unaryLengthLanguage_not_reducibleWithOracle`: for any fixed target, some
  oracle's unary length language is in relative `NP` and has no polynomial-time oracle reduction
  to that target.
* `Cslib.Complexity.exists_unaryLengthLanguage_notMem_PWithOracle`: for some oracle `B`, the unary
  length language of `B` is not in `P` relative to `B`.
* `Cslib.Complexity.unaryLengthLanguage_mem_NPWithOracle`: the unary length language of every
  oracle is in `NP` relative to it.
* `Cslib.Complexity.exists_PWithOracle_ssubset_NPWithOracle`,
  `Cslib.Complexity.exists_PWithOracle_ne_NPWithOracle`: relative to some oracle, `P ⊊ NP`.

## References

* [T. Baker, J. Gill, R. Solovay, *Relativizations of the P =? NP Question*][BakerGillSolovay1975]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Probability

/-- The words `1ⁿ` such that `B` has a word of length `n`. -/
def unaryLengthLanguage (B : Set (List Bool)) : Set (List Bool) :=
  {x | (∀ b ∈ x, b = true) ∧ ∃ w ∈ B, w.length = x.length}

theorem replicate_mem_unaryLengthLanguage {B : Set (List Bool)} {n : ℕ} :
    List.replicate n true ∈ unaryLengthLanguage B ↔ ∃ w ∈ B, w.length = n := by
  simp only [unaryLengthLanguage, Set.mem_ofPred_eq, List.length_replicate]
  exact and_iff_right fun b hb => (List.eq_of_mem_replicate hb)

namespace BakerGillSolovay

/-- A candidate decider: a fair-coin table with `k` work tapes, control `Fin m` and one oracle
channel, together with the constants `c` and `d` of its clock `c * (n + 1) ^ d`. -/
abbrev Candidate : Type := Σ k m : ℕ, MultiTapePTM k Bool (Fin m) Unit × ℕ × ℕ

/-- The clock `c * (n + 1) ^ d` of a candidate on inputs of length `n`. -/
def Candidate.clock (candidate : Candidate) (n : ℕ) : ℕ :=
  let ⟨_, _, _, c, d⟩ := candidate
  c * (n + 1) ^ d

/-- The output of a candidate on the word `x` after its clocked run with all coins fixed to
false. -/
def Candidate.outputOn (candidate : Candidate) (x : List Bool) : WordQueryComp Unit (List Bool) :=
  let ⟨_, _, machine, _, _⟩ := candidate
  machine.run (pure false)
    (fun op word => OracleComp.query (op, word)) (candidate.clock x.length) x

/-- Whether a candidate accepts the word `x`: whether its output is the single symbol `true`. -/
def Candidate.acceptOn (candidate : Candidate) (x : List Bool) : WordQueryComp Unit Bool :=
  (fun out => decide (out = [true])) <$> candidate.outputOn x

/-- A candidate makes at most one request per instruction. -/
theorem Candidate.length_queriesWith_outputOn_le (candidate : Candidate) (x : List Bool)
    (A : Set (List Bool)) :
    (OracleComp.queriesWith (languageOracle A) (candidate.outputOn x)).length ≤
      candidate.clock x.length := by
  simp only [outputOn, MultiTapePTM.run, MultiTapePTM.runFrom, OracleComp.queriesWith_map]
  exact MultiTapeMachine.length_queriesWith_runConfigFrom_le candidate.2.2.1
    (fun choices => choices false) _ _ _

/-- A candidate writes at most one symbol of a request per instruction, so every word it requests
has at most as many symbols as its clock. -/
theorem Candidate.length_le_of_mem_queriesWith_outputOn (candidate : Candidate) (x : List Bool)
    (A : Set (List Bool)) (q : Unit × List Bool)
    (hq : q ∈ OracleComp.queriesWith (languageOracle A) (candidate.outputOn x)) :
    q.2.length ≤ candidate.clock x.length := by
  simp only [outputOn, MultiTapePTM.run, MultiTapePTM.runFrom, OracleComp.queriesWith_map] at hq
  simpa using MultiTapeMachine.length_le_of_mem_queriesWith_runConfigFrom candidate.2.2.1
    (fun choices => choices false) _ _ _ 0 (by simp [MultiTapeMachine.initialConfig]) q hq

/-- An accepting run makes at most one request per instruction. -/
theorem Candidate.length_queriesWith_acceptOn_le (candidate : Candidate) (x : List Bool)
    (A : Set (List Bool)) :
    (OracleComp.queriesWith (languageOracle A) (candidate.acceptOn x)).length ≤
      candidate.clock x.length := by
  simpa only [acceptOn, OracleComp.queriesWith_map] using
    candidate.length_queriesWith_outputOn_le x A

/-- Every word requested in an accepting run has at most as many symbols as the clock. -/
theorem Candidate.length_le_of_mem_queriesWith_acceptOn (candidate : Candidate) (x : List Bool)
    (A : Set (List Bool)) (q : Unit × List Bool)
    (hq : q ∈ OracleComp.queriesWith (languageOracle A) (candidate.acceptOn x)) :
    q.2.length ≤ candidate.clock x.length :=
  candidate.length_le_of_mem_queriesWith_outputOn x A q
    (by simpa only [acceptOn, OracleComp.queriesWith_map] using hq)

/-- **A function computable relative to `B` is a candidate**: some candidate, run against `B` on the
word of any argument, returns the encoding of the value there. -/
theorem Candidate.exists_interpret_outputOn_eq {α β : Type} {input : α ↪ List Bool}
    {enc : β ↪ List Bool} {B : Set (List Bool)} {f : α → β}
    (hf : ComputableInPolyTimeWithOracle B f input enc) :
    ∃ candidate : Candidate, ∀ a, OracleComp.interpret (m := Id) (languageOracle B)
      (candidate.outputOn (input a)) = enc (f a) := by
  obtain ⟨program, hcertificate, hprogram⟩ := hf
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcertificate.exists_fin_run_pure_false
  refine ⟨⟨k, m, machine, c, d⟩, fun a => ?_⟩
  have houtput := hrun a (languageOracle B)
  simp only [hprogram] at houtput
  exact houtput

/-- **A decider relative to `B` is a candidate**: some candidate, run against `B` on the word of any
argument, accepts exactly when the function is `true` there. -/
theorem Candidate.exists_interpret_acceptOn_eq {α : Type} {input : α ↪ List Bool}
    {B : Set (List Bool)} {f : α → Bool}
    (hf : ComputableInPolyTimeWithOracle B f input encBool) :
    ∃ candidate : Candidate, ∀ a, OracleComp.interpret (m := Id) (languageOracle B)
      (candidate.acceptOn (input a)) = f a := by
  obtain ⟨candidate, h⟩ := exists_interpret_outputOn_eq hf
  refine ⟨candidate, fun a => ?_⟩
  rw [acceptOn, OracleComp.interpret_map, h a]
  change decide (encBool (f a) = [true]) = f a
  cases f a <;> rfl

/-- Every clock is eventually below `2 ^ n`. -/
private theorem Candidate.eventually_clock_lt (candidate : Candidate) :
    ∀ᶠ n in Filter.atTop, candidate.clock n < 2 ^ n :=
  PolynomiallyBounded.eventually_lt_two_pow (f := candidate.clock)
    (by unfold Candidate.clock; fun_prop)

/-- Whether the first word consists of `true` symbols only, beside a Boolean, in polynomial
time. -/
private theorem computableInPolyTime_all_and :
    ComputableInPolyTime
      (fun pair : (List Bool × List Bool) × Bool => pair.1.1.all id && pair.2)
      (encProd (encProd encBits encBits) encBool) encBool :=
  ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bitsAllWithInput (test := fun _ => id)
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _)) (.snd _ _)).prod (.snd _ _))

end BakerGillSolovay

open Classical in
/-- The test for the unary length language, in polynomial time with one request: whether the first
word consists of `true` symbols and the second is in the oracle. -/
theorem computableInPolyTimeWithOracle_all_and_mem (B : Set (List Bool)) :
    ComputableInPolyTimeWithOracle B
      (fun xu : List Bool × List Bool => xu.1.all id && decide (xu.2 ∈ B))
      (encProd encBits encBits) encBool :=
  ((computableInPolyTimeWithOracle_mem B).preprocess (.snd encBits encBits)).map_with
    (g := fun (xu : List Bool × List Bool) b => xu.1.all id && b)
    BakerGillSolovay.computableInPolyTime_all_and

open Classical in
/-- **The unary length language is in `NP` relative to its oracle**: a certificate for `1ⁿ` is a
word of length `n` in the oracle, checked with one request. -/
theorem unaryLengthLanguage_mem_NPWithOracle (B : Set (List Bool)) :
    unaryLengthLanguage B ∈ NPWithOracle B encBits := by
  refine ⟨Polynomial.X, fun xu : List Bool × List Bool => xu.1.all id && decide (xu.2 ∈ B),
    computableInPolyTimeWithOracle_all_and_mem B, fun x => ?_⟩
  · simp only [unaryLengthLanguage, Set.mem_ofPred_eq, Polynomial.eval_X, encBits,
      Function.Embedding.refl_apply, Bool.and_eq_true, List.all_eq_true, id, decide_eq_true_eq]
    exact ⟨fun ⟨hall, w, hw, hlen⟩ => ⟨w, hlen, hall, hw⟩,
      fun ⟨w, hlen, hall, hw⟩ => ⟨hall, w, hw, hlen⟩⟩

open Classical BakerGillSolovay in
/-- For any fixed encoded target `L`, some oracle `B` defeats every polynomial-time many-one
reduction of its unary length language to `L`, even with access to `B`. The source language lies
in `NPWithOracle B encBits`. Taking 3SAT as the target gives Exercise 3 §6 of [AroraBarak07]. -/
theorem exists_unaryLengthLanguage_not_reducibleWithOracle {α : Type}
    (enc : α ↪ List Bool) (L : Set α) :
    ∃ B : Set (List Bool), unaryLengthLanguage B ∈ NPWithOracle B encBits ∧
      ¬ManyOneReducibleBy (ComputableInPolyTimeWithOracle B · encBits enc)
        (unaryLengthLanguage B) L := by
  let test (w : List Bool) := decide (w ∈ enc '' L)
  obtain ⟨B, hB⟩ := exists_oracle_diagonal
    (fun (c : Candidate) n => test <$> c.outputOn (List.replicate n true))
    Candidate.clock Candidate.eventually_clock_lt
    (fun c n A => by
      simpa only [OracleComp.queriesWith_map, List.length_replicate] using
        c.length_queriesWith_outputOn_le (List.replicate n true) A)
  refine ⟨B, unaryLengthLanguage_mem_NPWithOracle B, fun ⟨f, hcomputable, hf⟩ => ?_⟩
  obtain ⟨c, hc⟩ := Candidate.exists_interpret_outputOn_eq hcomputable
  obtain ⟨n, hn⟩ := hB c
  apply hn
  have hcn := hc (List.replicate n true)
  simp only [encBits, Function.Embedding.refl_apply] at hcn
  rw [OracleComp.interpret_map, hcn]
  change decide (enc (f (List.replicate n true)) ∈ enc '' L) = true ↔ _
  rw [decide_eq_true_eq, enc.injective.mem_set_image, ← hf, replicate_mem_unaryLengthLanguage]

/-- **Baker–Gill–Solovay, the lower bound** [Arora and Barak, Theorem 3.7][AroraBarak09]: for some
oracle language `B`, the unary length language of `B` is not decidable in polynomial time relative
to `B`. A decider would be a reduction to the singleton language containing `true`. -/
theorem exists_unaryLengthLanguage_notMem_PWithOracle :
    ∃ B : Set (List Bool), unaryLengthLanguage B ∉ PWithOracle B encBits := by
  obtain ⟨B, hB⟩ := exists_unaryLengthLanguage_not_reducibleWithOracle encBool {true}
  exact ⟨B, fun ⟨f, hf, hcorrect⟩ => hB.2 ⟨f, hf, fun x => by simpa using hcorrect x⟩⟩

/-- **Baker–Gill–Solovay** [BakerGillSolovay1975], [Arora and Barak, Theorem 3.7][AroraBarak09]:
relative to some oracle language, `P` is strictly contained in `NP`. -/
theorem exists_PWithOracle_ssubset_NPWithOracle :
    ∃ B : Set (List Bool), PWithOracle B encBits ⊂ NPWithOracle B encBits := by
  obtain ⟨B, hB⟩ := exists_unaryLengthLanguage_notMem_PWithOracle
  exact ⟨B, Set.ssubset_iff_subset_ne.mpr ⟨PWithOracle_subset_NPWithOracle B encBits,
    fun h => hB (h ▸ unaryLengthLanguage_mem_NPWithOracle B)⟩⟩

/-- **Baker–Gill–Solovay**: relative to some oracle language, `P ≠ NP`. -/
theorem exists_PWithOracle_ne_NPWithOracle :
    ∃ B : Set (List Bool), PWithOracle B encBits ≠ NPWithOracle B encBits :=
  let ⟨B, hB⟩ := exists_PWithOracle_ssubset_NPWithOracle
  ⟨B, hB.ne⟩

end Cslib.Complexity
