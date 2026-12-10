/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.DataStructure.Memory.Record
import CslibFrontier.Computability.WordRAM.Realization.Loop
import CslibFrontierTests.WordRAMGlueNamed

set_option linter.privateModule false
namespace Cslib.WordRAM.Realization.Tests

open Cslib.DataStructure Cslib.WordRAM.Realization

private def identityBody (d : Unit × ℕ) : Memory.Prog ℕ := pure d.2

private theorem identity_iterate (n a : ℕ) : iterate identityBody () n a = pure a := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [iterate, identityBody, pure_bind] using ih

end Cslib.WordRAM.Realization.Tests

/-! ## WordRAMRealizeGraded -/

section WordRAMRealizeGradedSection

/-!
# Local-work propagation through `realize`

Opaque method certificates retain their supplied work functions through argument wiring,
staging, sequencing and selected branches. Query-free loops retain their iteration charges,
including when their bodies are captured computations or other query-free loops. Native halving
and its framing/zero-width witnesses are exercised in
`CslibFrontierTests/WordRAM/RealizationLoops.lean`.
-/


namespace CslibFrontierTests.WordRAMRealizeGraded

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Tests (identityBody)

private abbrev word : ℕ ↪ (Fin 1 → ℕ) := WordEncoding.encode
private abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) := WordEncoding.encode
private abbrev countedWords : (Unit × ℕ) × ℕ ↪ (Fin 2 → ℕ) := WordEncoding.encode
private abbrev tripleWords : (ℕ × ℕ) × ℕ ↪ (Fin 3 → ℕ) := WordEncoding.encode

-- Static wiring retains the actual word- and memory-dependent grade of an opaque method.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (work : ℕ → Memory.State → ℕ) (hm : Realizes .exact m word word P work) :
    Realizes .exact (fun d : ℕ × ℕ => m d.2) pairWords word
      (fun w d s => P w d.2 s) (fun d s => work d.2 s) := by
  realize
  exact h

-- Argument staging does not absorb a method's unbounded grade into a fixed exchange factor.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (work : ℕ → Memory.State → ℕ) (hm : Realizes .exact m word word P work) :
    Realizes .exact (fun n : ℕ => m (n + 1)) word word
      (fun w n s => Fits w (n + 1) ∧ P w (n + 1) s)
      (fun n s => work (n + 1) s) := by
  realize
  · exact h.1
  · exact h.2

-- The continuation's variable grade is evaluated at the first call's reply and reached memory.
example (first : ℕ → Memory.Prog ℕ) (next : ℕ × ℕ → Memory.Prog ℕ)
    (firstWork : ℕ → Memory.State → ℕ) (nextWork : ℕ × ℕ → Memory.State → ℕ)
    (hFirst : Realizes .exact first word word (fun _ _ _ => True) firstWork)
    (hNext : Realizes .exact next pairWords word (fun _ _ _ => True) nextWork) :
    Realizes .exact (fun n : ℕ => do
      let a ← first n
      next (n, a)) word word (fun _ _ _ => True)
      (fun n s => firstWork n s +
        nextWork (n, (Memory.spec 0).clientResult s (first n))
          ((Memory.spec 0).clientState s (first n))) := by
  realize

-- A concrete write changes the memory consulted by the following opaque method's grade.
example (m : ℕ → Memory.Prog ℕ)
    (hm : Realizes .exact m word word (fun _ _ _ => True) (fun n s => n + s.mem 0)) :
    Realizes .exact (fun d : ℕ × ℕ => do
      Memory.write 0 d.2
      m d.1) pairWords word (fun _ _ _ => True) (fun d _ => d.1 + d.2) := by
  realize

-- Only the selected method contributes work; the larger alternate grade is not charged eagerly.
example (m : ℕ → Memory.Prog ℕ) (work : ℕ → Memory.State → ℕ)
    (hm : Realizes .exact m word word (fun _ _ _ => True) work) :
    Realizes .exact (fun d : ℕ × ℕ => if d.1 < d.2 then m d.1 else m d.2)
      pairWords word (fun _ _ _ => True)
      (fun d s => if d.1 < d.2 then work d.1 s else work d.2 s) := by
  realize

-- Both the source choice and its selected work may use whole-condition classical decidability.
example (m : ℕ → Memory.Prog ℕ) (work : ℕ → Memory.State → ℕ)
    (hm : Realizes .exact m word word (fun _ _ _ => True) work) :
    Realizes .exact
      (fun d : ℕ × ℕ => @ite (Memory.Prog ℕ) (d.1 < d.2)
        (Classical.propDecidable _) (m d.1) (m d.2))
      pairWords word (fun _ _ _ => True)
      (fun d s => @ite ℕ (d.1 < d.2) (Classical.propDecidable _)
        (work d.1 s) (work d.2 s)) := by
  realize

-- Staging a computed operand preserves whole-condition decidability even for zero-work choices.
example : Realizes .exact
    (fun d : ℕ × ℕ => @ite (Memory.Prog ℕ) (d.1 + 1 < d.2)
      (Classical.propDecidable _) (pure d.1) (pure d.2)) pairWords word
    (fun w d _ => Fits w (d.1 + 1)) (fun _ _ => 0) := by
  realize
  exact h

-- The same staged comparison retains the selected opaque grade and its source decidability.
example (m : ℕ → Memory.Prog ℕ) (work : ℕ → Memory.State → ℕ)
    (hm : Realizes .exact m word word (fun _ _ _ => True) work) :
    Realizes .exact
      (fun d : ℕ × ℕ => @ite (Memory.Prog ℕ) (d.1 + 1 < d.2)
        (Classical.propDecidable _) (m d.1) (m d.2)) pairWords word
      (fun w d _ => Fits w (d.1 + 1))
      (fun d s => @ite ℕ (d.1 + 1 < d.2) (Classical.propDecidable _)
        (work d.1 s) (work d.2 s)) := by
  realize
  · exact h
  · split_ifs <;> exact le_rfl

-- Normalizing a non-strict guard transports the selected nonzero grade to the source budget.
example (m : ℕ → Memory.Prog ℕ) (work : ℕ → Memory.State → ℕ)
    (hm : Realizes .exact m word word (fun _ _ _ => True) (fun n s => work n s + 1)) :
    Realizes .exact (fun d : ℕ × ℕ => if d.1 ≤ d.2 then m d.1 else m d.2)
      pairWords word (fun _ _ _ => True)
      (fun d s => if d.1 ≤ d.2 then work d.1 s + 1 else work d.2 s + 1) := by
  realize
  split_ifs <;> first | exact le_rfl | omega

-- A query-free counted loop pays one control unit for every iteration, including identity work.
example : Realizes .exact
    (fun d : (Unit × ℕ) × ℕ => iterate identityBody d.1.1 d.2 d.1.2)
    countedWords word (fun _ _ _ => True)
    (fun d s => iterationWork identityBody (fun _ _ => 0) d.1.1 d.2 d.1.2 s) := by
  realize

-- The pointwise work obligation can be discharged by the source grading's actual arithmetic.
/-- A counted identity loop has one control-work unit per iteration and no memory charge. -/
theorem counted_bound_realizes : Realizes .exact
    (fun d : (Unit × ℕ) × ℕ => iterate identityBody d.1.1 d.2 d.1.2)
    (WordEncoding.encode (α := (Unit × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
    (fun _ _ _ => True) (fun d _ => d.2) := by
  realize
  exact (iterationWork_zero identityBody d.1.1 d.2 d.1.2 s).le

-- The safe entry domain may justify a caller's requested budget; it is not a global inequality.
-- Both fuel and budget are encoded words, while zero is the unchanged initial accumulator.
example : Realizes .exact
    (fun d : ℕ × ℕ => iterate identityBody () d.1 0) pairWords word
    (fun _ d _ => d.1 ≤ d.2) (fun d _ => d.2) := by
  realize
  rw [iterationWork_zero]
  exact h

private def nestedBody (d : ℕ × ℕ) : Memory.Prog ℕ :=
  iterate identityBody () d.1 d.2

-- A nested counted loop retains the inner grade as the outer body's variable work.
example : Realizes .exact
    (fun d : ℕ × ℕ => iterate nestedBody d.1 d.2 0) pairWords word
    (fun _ _ _ => True)
    (fun d s => iterationWork nestedBody
      (fun d s => iterationWork identityBody (fun _ _ => 0) () d.1 d.2 s) d.1 d.2 0 s) := by
  realize

-- Captured live words remain available in a query-free loop whose explicit environment is Unit.
example : Realizes .exact
    (fun d : ℕ × ℕ => iterate (fun _ : Unit × ℕ => pure d.1) () d.2 d.1)
    pairWords word (fun _ _ _ => True)
    (fun d s => iterationWork (fun _ : Unit × ℕ => pure d.1)
      (fun _ _ => 0) () d.2 d.1 s) := by
  realize

-- A captured call retains nonzero work depending on its capture, accumulator and reached memory.
example (step : (ℕ × ℕ) × ℕ → Memory.Prog ℕ)
    (hStep : Realizes .exact step tripleWords word (fun _ _ _ => True)
      (fun d s => d.1.1 + d.2 + s.mem d.1.2 + 1)) :
    Realizes .exact
      (fun d : (ℕ × ℕ) × ℕ => iterate
        (fun a : Unit × ℕ => step ((d.1.1, d.1.2), a.2)) () d.2 0)
      tripleWords word (fun _ _ _ => True)
      (fun d s => iterationWork
        (fun a : Unit × ℕ => step ((d.1.1, d.1.2), a.2))
        (fun a s => d.1.1 + a.2 + s.mem d.1.2 + 1) () d.2 0 s) := by
  realize

-- Bounded captured calls retain their domain and grade at the original fixed environment.
example (step : (ℕ × ℕ) × ℕ → Memory.Prog ℕ)
    (P : ℕ → (ℕ × ℕ) × ℕ → Memory.State → Prop)
    (work : (ℕ × ℕ) × ℕ → Memory.State → ℕ)
    (hStep : RealizesBounded .exact step tripleWords word P work) :
    RealizesBounded .exact
      (fun d : (ℕ × ℕ) × ℕ => iterate
        (fun a : Unit × ℕ => step ((d.1.1, d.1.2), a.2)) () d.2 0)
      tripleWords word
      (fun w d s => iterationSafe
        (fun a : Unit × ℕ => step ((d.1.1, d.1.2), a.2))
        (fun w a s => P w ((d.1.1, d.1.2), a.2) s) w () d.2 0 s)
      (fun d s => iterationWork
        (fun a : Unit × ℕ => step ((d.1.1, d.1.2), a.2))
        (fun a s => work ((d.1.1, d.1.2), a.2) s) () d.2 0 s) := by
  realize
  exact h

-- Opaque body grades may depend on every reached accumulator and the changed whole memory.
example (step : ℕ × ℕ → Memory.Prog ℕ) (work : ℕ × ℕ → Memory.State → ℕ)
    (hStep : Realizes .exact step pairWords word (fun _ _ _ => True) work) :
    Realizes .exact
      (fun d : (ℕ × ℕ) × ℕ => iterate step d.1.1 d.2 d.1.2)
      tripleWords word (fun _ _ _ => True)
      (fun d s => iterationWork step work d.1.1 d.2 d.1.2 s) := by
  realize

-- Bounded branch/iterate/bind composition retains the selected loop and following call's grade.
example (m : ℕ → Memory.Prog ℕ) (work : ℕ → Memory.State → ℕ)
    (hm : RealizesBounded .exact m word word (fun _ _ _ => True) work) :
    RealizesBounded .exact (fun d : ℕ × ℕ => if d.1 < d.2 then do
      let a ← iterate identityBody () d.1 d.2
      m a
    else m d.1) pairWords word (fun _ _ _ => True)
      (fun d s => if d.1 < d.2 then
        iterationWork identityBody (fun _ _ => 0) () d.1 d.2 s +
          work ((Memory.spec 0).clientResult s (iterate identityBody () d.1 d.2))
            ((Memory.spec 0).clientState s (iterate identityBody () d.1 d.2))
        else work d.1 s) := by
  realize

private def decrement (d : Unit × ℕ) : Memory.Prog ℕ := pure (d.2 - 1)
private def positive (_ : Unit) (n : ℕ) : Prop := 0 < n
private instance (u : Unit) (n : ℕ) : Decidable (positive u n) :=
  inferInstanceAs (Decidable (0 < n))

-- Query-free early exit retains actual executed iteration work, rather than the ghost cutoff.
example : Realizes .exact
    (fun n : ℕ => boundedWhile positive decrement () (n + 5) n) word word
    (fun _ _ _ => True)
    (fun n s => whileWork positive decrement (fun _ _ => 0) () (n + 5) n s) := by
  realize
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun n _ => n)
    (fun n _ _ hn hg => by change 0 < n at hg; omega)
    (fun n t _ hg _ => ⟨?_, trivial, ?_⟩) trivial (by omega) hv
  · change 1 ≤ n
    change 0 < n at hg
    omega
  · change n - 1 < n
    change 0 < n at hg
    omega

example : Realizes .standard
    (fun n : ℕ => boundedWhile positive decrement () (n + 5) n) word word
    (fun _ _ _ => True)
    (fun n s => whileWork positive decrement (fun _ _ => 0) () (n + 5) n s) := by
  realize
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun n _ => Fits w n) (fun n _ => n)
    (fun n _ _ hn hg => by change 0 < n at hg; omega)
    (fun n t hi hg _ => ⟨?_, ?_, ?_⟩) (hwords 0) (by omega) hv
  · exact hi.of_le (by change 0 < n at hg; omega)
  · exact hi.of_le (Nat.sub_le n 1)
  · change n - 1 < n
    change 0 < n at hg
    omega

example : RealizesBounded .exact
    (fun n : ℕ => boundedWhile positive decrement () (n + 5) n) word word
    (fun _ _ _ => True)
    (fun n s => whileWork positive decrement (fun _ _ => 0) () (n + 5) n s) := by
  realize
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun n _ => n)
    (fun n _ _ hn hg => by change 0 < n at hg; omega)
    (fun n t _ hg _ => ⟨?_, trivial, ?_⟩) trivial (by omega) hv
  · change 1 ≤ n
    change 0 < n at hg
    omega
  · change n - 1 < n
    change 0 < n at hg
    omega

-- A local certificate's variable grade cannot disappear merely because the function is opaque.
example (m : ℕ → Memory.Prog ℕ)
    (_hm : Realizes .exact m word word (fun _ _ _ => True) (fun n _ => n)) : True := by
  fail_if_success
    have _ : Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0) := by
      realize
  trivial

-- Its positive counterpart ensures that the rejection is a budget failure, not call matching.
example (m : ℕ → Memory.Prog ℕ)
    (hm : Realizes .exact m word word (fun _ _ _ => True) (fun n _ => n)) :
    Realizes .exact m word word (fun _ _ _ => True) (fun n _ => n) := by
  realize

-- The counted loop's safety is trivial; a zero target grade fails only on unpaid loop control.
example : True := by
  fail_if_success
    have _ : Realizes .exact
        (fun d : (Unit × ℕ) × ℕ => iterate identityBody d.1.1 d.2 d.1.2)
        countedWords word (fun _ _ _ => True) (fun _ _ => 0) := by
      realize
  trivial

end CslibFrontierTests.WordRAMRealizeGraded

end WordRAMRealizeGradedSection

/-! ## WordRAMRealizeCertificates -/

section WordRAMRealizeCertificatesSection

/-!
# Supplying certificates to `realize`

Opaque methods force use of the supplied proof applications: the hypotheses producing them
are functions, rather than certificates already visible to local lookup. The examples retain
genuine domains and computed-argument fit conditions, and pin ordinary local-certificate
priority, list order and boundedness. Scalar certificates additionally reuse the `fun_prop`
registry, without unfolding their functions or forgetting their domains and value envelopes.
-/


namespace CslibFrontierTests.WordRAMRealizeCertificates

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private abbrev word : ℕ ↪ (Fin 1 → ℕ) := WordEncoding.encode
private abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) := WordEncoding.encode

/-- Its exposed arithmetic has a larger intermediate than its certified implementation. -/
private def cancelAddress (n : ℕ) : ℕ := (100 + n) - (100 + n)

private theorem cancelAddress_glue : GlueComputable .exact
    (fun v : Fin 1 → ℕ => cancelAddress (v 0)) (fun _ => True) (fun _ => 0) := by
  simp only [cancelAddress, Nat.sub_self]
  exact GlueComputable.const 0 (fun _ _ => le_rfl)

-- Interpreting a query preserves the named scalar certificate before normalizing its address.
-- Unfolding the helper instead would unnecessarily demand that `100 + n` fit.
example : Realizes .exact (fun n : ℕ =>
    PFunctor.FreeM.liftM (P := ⟨ℕ, fun _ => ℕ⟩)
      (fun a => Memory.read (cancelAddress a)) (PFunctor.FreeM.lift n))
    word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [cancelAddress_glue]
  exact fits_zero _

-- An imported scalar body is unavailable until its certificate is supplied. Its two arguments
-- are computed from the same live word, then used as a genuine memory address.
example : Realizes .exact
    (fun n : ℕ => Memory.read (WordRAMGlueNamed.weighted ![n + 1, n + n])) word word
    (fun w n _ => 5 * n + 1 ≤ 100 ∧ Fits w 100) (fun _ _ => 0) := by
  fail_if_success realize
  realize [WordRAMGlueNamed.weighted_glue] <;> dsimp [Fits] at * <;> omega

-- Neither the opaque helper's domain nor its internal envelope follows from result fitting.
example : True := by
  fail_if_success
    have _ : Realizes .exact (fun n : ℕ => pure (WordRAMGlueNamed.twice n)) word word
        (fun w _ _ => Fits w 100) (fun _ _ => 0) := by
      realize [WordRAMGlueNamed.twice_glue] <;> omega
  fail_if_success
    have _ : Realizes .exact (fun n : ℕ => pure (WordRAMGlueNamed.twice n)) word word
        (fun w n _ => 2 * n ≤ 100 ∧ Fits w (WordRAMGlueNamed.twice n)) (fun _ _ => 0) := by
      realize [WordRAMGlueNamed.twice_glue] <;> dsimp [Fits] at * <;> omega
  trivial

-- A pointwise family of constant emitters must not turn a runtime argument into a fixed
-- program parameter. There is no uniform certificate for the arbitrary function `f`.
example (f : ℕ → ℕ)
    (_hc : ∀ c, GlueComputable .exact (fun v : Fin 1 → ℕ => f c + v 0)
      (fun _ => True) (fun v => f c + v 0)) : True := by
  fail_if_success
    have _ : Realizes .exact (fun d : ℕ × ℕ => pure (f d.1 + d.2)) pairWords word
        (fun w d _ => Fits w (f d.1 + d.2)) (fun _ _ => 0) := by
      try realize
      all_goals assumption
  trivial

section

attribute [local fun_prop] WordRAMGlueNamed.twice_glue

-- Registered scalar facts are found with no list or local copy, including under arithmetic.
example : Realizes .exact (fun n : ℕ => pure (WordRAMGlueNamed.twice (n + 1) + n)) word word
    (fun w n _ => 2 * (n + 1) ≤ 100 ∧ Fits w 100 ∧
      Fits w (WordRAMGlueNamed.twice (n + 1) + n)) (fun _ _ => 0) := by
  realize <;> dsimp [Fits] at * <;> omega

end

/-- An empty certificate list retains the ordinary realization rules. -/
theorem read_with_empty_certificates : Realizes .exact (fun n : ℕ => Memory.read n)
    (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize []

-- A supplied theorem application is available for static wiring of an opaque method.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : True → Realizes .exact m word word P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ => m d.2) pairWords word
      (fun w d s => P w d.2 s) (fun _ _ => 0) := by
  realize [hm trivial]
  exact h

-- A mapped opaque call keeps its certificate, including its input-dependent work.
-- The mapper also uses the caller's argument and must fit at the actual reply.
example (m : ℕ → Memory.Prog ℕ) (hm : Realizes .exact m word word
    (fun _ n _ => 0 < n) (fun n _ => n)) :
    Realizes .exact (fun n => (fun a => n + a) <$> m n) word word
      (fun w n s => 0 < n ∧ Fits w (n + (Memory.spec 0).clientResult s (m n)))
      (fun n _ => n) := by
  realize [hm]
  all_goals first | exact h.1 | exact h.2

-- The explicit free-monad map also works inside a bind. The selected field is a live word.
example (m : ℕ → Memory.Prog (ℕ × ℕ))
    (hm : RealizesBounded .exact m word pairWords (fun _ _ _ => True) (fun _ _ => 0)) :
    RealizesBounded .exact (fun n => do Memory.read (← (m n).map Prod.snd)) word word
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hm]

-- A map over a `do` block is pushed to its return, so the intermediate answer, whose `Fin 3`
-- component has no word encoding, is never stored.
example : Realizes .exact
    (fun a : ℕ => Prod.snd <$> (do
      let v ← Memory.read a
      pure ((0 : Fin 3), v))) word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- A mapped optional answer is simplified at the return: the proof in the `Fin` handle is erased
-- and the dependent `if` becomes a word comparison.
example : Realizes .exact
    (fun d : ℕ × ℕ => (do
      let v ← Memory.read d.1
      if v = 0 then pure none else pure (if h : v < 3 then some ((⟨v, h⟩ : Fin 3), d.2) else none)
      : Memory.Prog (Option (Fin 3 × ℕ))).map (Option.map fun p => (p.1.val, p.2)))
    pairWords (WordEncoding.encode (α := Option (ℕ × ℕ))) (fun w _ _ => Fits w 3 ∧ Fits w 1)
    (fun _ _ => 0) := by
  realize
  all_goals first | exact h.1 | exact h.2

-- A map of a map of a certified call composes the two maps and keeps the certificate.
example (m : ℕ → Memory.Prog (ℕ × ℕ))
    (hm : Realizes .exact m word pairWords (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun n => (fun a => a) <$> (Prod.snd <$> m n)) word word
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hm]

-- A map over a conditional maps each alternative; only the chosen one must fit.
example : Realizes .exact
    (fun d : ℕ × ℕ => (· + 1) <$> (if d.1 < d.2 then pure d.1 else Memory.read d.2))
    pairWords word (fun w d s => if d.1 < d.2 then Fits w (d.1 + 1) else Fits w (s.mem d.2 + 1))
    (fun _ _ => 0) := by
  realize
  all_goals simpa [hc] using h

-- A map inside a loop body.
example : Realizes .exact
    (fun d : ℕ × ℕ => iterate (fun x : ℕ × ℕ => (fun v => v) <$> Memory.read x.2) d.1 d.2 d.1)
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Record cells at consecutive addresses from `b`, as a linked source for the map tests below.
private def offsetLayout (b : ℕ) : Record.Layout (fun _ : ℕ => True) :=
  ⟨fun i => b + i, fun _ _ _ _ h => by omega⟩

-- A map inside a linked source is pushed into the source, so the source's intermediate answer,
-- whose `Fin 3` component has no word encoding, is never stored.
example : Realizes .exact
    (fun b : ℕ => link ((offsetLayout b).methods 0) (Prod.snd <$> (do
      let v ← Record.read 1
      pure ((0 : Fin 3), v) : Record.Prog ℕ (Fin 3 × ℕ))))
    word word (fun w b _ => Fits w (b + 1)) (fun _ _ => 0) := by
  realize
  exact h

-- A map of a linked client moves into the source and composes with the map there.
example : Realizes .exact
    (fun b : ℕ => (fun a => a) <$> link ((offsetLayout b).methods 0) (Prod.snd <$> (do
      let v ← Record.read 1
      pure ((0 : Fin 3), v) : Record.Prog ℕ (Fin 3 × ℕ))))
    word word (fun w b _ => Fits w (b + 1)) (fun _ _ => 0) := by
  realize
  exact h

-- A map over a source operation moves out of the link and maps the operation's answer.
example : Realizes .exact
    (fun b : ℕ => link ((offsetLayout b).methods 0) ((fun v => v) <$> Record.read 1))
    word word (fun w b _ => Fits w (b + 1)) (fun _ _ => 0) := by
  realize
  exact h

-- A map over a certified linked call moves out of the link and keeps the certificate.
example (src : ℕ → Record.Prog ℕ ℕ)
    (hm : Realizes .exact (fun b => link ((offsetLayout b).methods 0) (src b)) word word
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun b => link ((offsetLayout b).methods 0) ((fun v => v) <$> src b))
      word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hm]

-- A certificate for a whole mapped client is used before the map is traversed: there is none
-- for `p` itself.
example (p : ℕ → Memory.Prog ℕ) (f : ℕ → ℕ)
    (hmap : Realizes .exact (fun n => f <$> p n) word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun n => f <$> p n) word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hmap]

example (p : ℕ → Memory.Prog ℕ) (f : ℕ → ℕ)
    (hmap : Realizes .exact (fun n => f <$> p n) word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun n => do Memory.read (← f <$> p n)) word word
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hmap]

-- The same for a whole mapped linked client, also when its source unfolds to the map.
example (p : ℕ → Record.Prog ℕ ℕ) (f : ℕ → ℕ)
    (hmap : Realizes .exact (fun b => link ((offsetLayout b).methods 0) (f <$> p b)) word word
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun b => do Memory.read (← link ((offsetLayout b).methods 0) (f <$> p b)))
      word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hmap]

private def mappedSource (p : ℕ → Record.Prog ℕ ℕ) (f : ℕ → ℕ) (b : ℕ) : Record.Prog ℕ ℕ :=
  f <$> p b

example (p : ℕ → Record.Prog ℕ ℕ) (f : ℕ → ℕ)
    (hmap : Realizes .exact (fun b => link ((offsetLayout b).methods 0) (f <$> p b)) word word
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun b => link ((offsetLayout b).methods 0) (mappedSource p f b)) word word
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hmap]

-- The client is restated before certification, here by unfolding a definition.
private def readTwice (a : ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read a
  Memory.read a

example : Realizes .exact (fun a => readTwice a) word word (fun _ _ _ => True)
    (fun _ _ => 0) := by
  realize rewriting [readTwice]

-- At address zero an arbitrary fitting word can still overflow when incremented.
example : True := by
  fail_if_success
    have _ : Realizes .exact (fun _ : ℕ => (· + 1) <$> Memory.read 0) word word
        (fun _ _ _ => True) (fun _ _ => 0) := by realize
  trivial

-- Supplying a certificate leaves the actual fit and callee-domain conditions visible.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : True → Realizes .exact m word word P (fun _ _ => 0)) :
    Realizes .exact (fun n : ℕ => m (n + 1)) word word
      (fun w n s => Fits w (n + 1) ∧ P w (n + 1) s) (fun _ _ => 0) := by
  realize [hm trivial]
  · exact h.1
  · exact h.2

-- Standard-basis subtraction can stage the argument without an exact-underflow premise.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : True → Realizes .standard m word word P (fun _ _ => 0)) :
    Realizes .standard (fun d : ℕ × ℕ => m (d.1 - d.2)) pairWords word
      (fun w d s => P w (d.1 - d.2) s) (fun _ _ => 0) := by
  realize [hm trivial]
  exact h

-- Both applications refer to the caller's `hcert`, despite the macro's generated local facts.
-- The first method's reply becomes a live argument of the independently supplied second method.
example (first : ℕ → Memory.Prog ℕ) (next : ℕ × ℕ → Memory.Prog ℕ) (hcert : True)
    (hFirst : True → Realizes .exact first word word (fun _ _ _ => True) (fun _ _ => 0))
    (hNext : True → Realizes .exact next pairWords word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun n : ℕ => do
      let a ← first n
      next (n, a)) word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hFirst hcert, hNext hcert]

-- The first matching supplied certificate has priority, including its genuine domain.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hRestricted : True → Realizes .exact m word word P (fun _ _ => 0))
    (hTotal : True → Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact m word word P (fun _ _ => 0) := by
  realize [hRestricted trivial, hTotal trivial]
  exact h

-- Reversing the list selects the total certificate, rather than the later restricted one.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hRestricted : True → Realizes .exact m word word P (fun _ _ => 0))
    (hTotal : True → Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [hTotal trivial, hRestricted trivial]

-- A certificate already in the local context retains priority over a supplied alternative.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hLocal : Realizes .exact m word word P (fun _ _ => 0))
    (hTotal : True → Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact m word word P (fun _ _ => 0) := by
  realize [hTotal trivial]
  exact h

-- Supplied frontier-bounded certificates use the existing bounded frontend and static wiring.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : True → RealizesBounded .exact m word word P (fun _ _ => 0)) :
    RealizesBounded .exact (fun d : ℕ × ℕ => m d.1) pairWords word
      (fun w d s => P w d.1 s) (fun _ _ => 0) := by
  realize [hm trivial]
  exact h

-- Neither a callee domain nor a computed-argument fit can be discharged by listing a certificate.
example (m : ℕ → Memory.Prog ℕ)
    (_hm : True → Realizes .exact m word word (fun _ n _ => 0 < n) (fun _ _ => 0)) :
    True := by
  fail_if_success
    have _ : Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0) := by
      realize [_hm trivial]
  trivial

example (m : ℕ → Memory.Prog ℕ)
    (_hm : True → Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    True := by
  fail_if_success
    have _ : Realizes .exact (fun n : ℕ => m (n + 1)) word word
        (fun _ _ _ => True) (fun _ _ => 0) := by
      realize [_hm trivial]
  trivial

-- A concrete query-free method pays for every iteration and requires exact subtraction.
private def paidMethod (n : ℕ) : Memory.Prog ℕ :=
  iterate Cslib.WordRAM.Realization.Tests.identityBody () n (n - 1)

private theorem paidMethod_realizes : Realizes .exact paidMethod word word
    (fun _ n _ => 0 < n) (fun n _ => n) := by
  unfold paidMethod
  realize [CslibFrontierTests.WordRAMRealizeGraded.counted_bound_realizes]
  exact h

-- Generalization makes the method opaque; its supplied certificate is proved, not assumed.
-- The caller retains the staged argument's fit, genuine callee domain and paid work comparison.
example : Realizes .exact (fun d : ℕ × ℕ => paidMethod (d.1 + d.1)) pairWords word
    (fun w d _ => Fits w (d.1 + d.1) ∧ 0 < d.1 + d.1 ∧ d.1 + d.1 ≤ d.2)
    (fun d _ => d.2) := by
  generalize heq : paidMethod = m
  have hPaid : True → Realizes .exact m word word
      (fun _ n _ => 0 < n) (fun n _ => n) := by
    intro _
    rw [← heq]
    exact paidMethod_realizes
  fail_if_success realize
  realize [hPaid trivial]
  · exact h.1
  · exact h.2.1
  · exact h.2.2

-- At width two the caller domain is inhabited, and its positive-work method returns one.
example : Fits 2 (1 + 1) ∧ 0 < 1 + 1 ∧ 1 + 1 ≤ 2 ∧ paidMethod (1 + 1) = pure 1 := by
  exact ⟨by decide, by decide, by decide,
    Cslib.WordRAM.Realization.Tests.identity_iterate 2 1⟩

-- Listing a certificate with unpaid local work cannot establish a zero-work contract.
example (m : ℕ → Memory.Prog ℕ)
    (_hm : True → Realizes .exact m word word (fun _ _ _ => True) (fun n _ => n)) :
    True := by
  fail_if_success
    have _ : Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0) := by
      realize [_hm trivial]
  fail_if_success
    have _ : Realizes .exact (fun n => id <$> m n) word word (fun _ _ _ => True)
        (fun _ _ => 0) := by realize [_hm trivial]
  trivial

-- An ordinary certificate supplies no frontier-bounded witness for an opaque method.
example (m : ℕ → Memory.Prog ℕ)
    (_hm : True → Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    True := by
  fail_if_success
    have _ : RealizesBounded .exact m word word (fun _ _ _ => True) (fun _ _ => 0) := by
      realize [_hm trivial]
  trivial

end CslibFrontierTests.WordRAMRealizeCertificates

end WordRAMRealizeCertificatesSection
