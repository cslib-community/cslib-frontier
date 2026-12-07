/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Space.UnambiguousRadix

/-! # Unambiguous space equals nondeterministic space without constructibility

Smoke tests, finite non-vacuity witnesses (including a concrete non-halting cyclic recognizer),
and trace-uniqueness witnesses for `Classes.Space.UnambiguousRadix`.
-/

public section

namespace CslibFrontierTests.Space.UnambiguousRadix

open Cslib.Complexity Turing Turing.MultiTapeTM

private def loopAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := none, state := some false }

private def acceptAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := some true, state := none }

/-- A concrete cyclic (non-halting) 0-work-tape NTM over `Bool` that loops indefinitely on every
input and nondeterministically accepts when the first input bit is `true`. -/
private def cyclicBitRecognizer : MultiTapeNTM 0 Bool Bool where
  q₀ := false
  Tr q bit _ act :=
    (q = false ∧ act = loopAction) ∨ (q = false ∧ bit = some true ∧ act = acceptAction)

private theorem cyclicBitRecognizer_runsInSpace (w : List Bool) :
    cyclicBitRecognizer.RunsInSpace w 0 := by
  intro p
  simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]

private theorem cyclicBitRecognizer_accepts_iff (w : List Bool) :
    cyclicBitRecognizer.Accepts w ↔ w.head? = some true := by
  constructor
  · rintro ⟨p, hhalt, hout⟩
    have hinv : ∀ i : Fin (p.toRunPath.length + 1),
        ((p.toRunPath i).state = some false ∧ (p.toRunPath i).inputPos = 1 ∧
          (p.toRunPath i).output = []) ∨
        ((p.toRunPath i).state = none ∧ w.head? = some true ∧ (p.toRunPath i).output = [true]) := by
      intro i
      induction i using Fin.induction with
      | zero =>
        left
        have hhead : p.toRunPath 0 = Cfg.init cyclicBitRecognizer.q₀ w := p.head_eq
        simp [hhead, Cfg.init, cyclicBitRecognizer]
      | succ j ih =>
        have hstep : cyclicBitRecognizer.Step (p.toRunPath j.castSucc) (p.toRunPath j.succ) :=
          p.toRunPath.step j
        rcases ih with ⟨hq, hpos, hout₀⟩ | ⟨hnone, hw, hout₁⟩
        · simp only [MultiTapeNTM.Step, hq] at hstep
          obtain ⟨act, htr, hnext⟩ := hstep
          simp only [cyclicBitRecognizer] at htr
          rcases htr with ⟨-, rfl⟩ | ⟨-, hbit, rfl⟩
          · left
            refine ⟨?_, ?_, ?_⟩ <;>
              simp [hnext, Action.apply, loopAction, hpos, hout₀]
          · right
            have hw : w.head? = some true := by
              cases w with
              | nil => simp [Cfg.inputSymbol, hpos] at hbit
              | cons b bs => simpa [Cfg.inputSymbol, hpos] using hbit
            refine ⟨?_, hw, ?_⟩ <;>
              simp [hnext, Action.apply, acceptAction, hout₀]
        · right
          simp only [MultiTapeNTM.Step, hnone] at hstep
          exact ⟨hstep ▸ hnone, hw, hstep ▸ hout₁⟩
    rcases hinv (Fin.last p.toRunPath.length) with ⟨hq, -, -⟩ | ⟨-, hw, -⟩
    · have : p.last.state = none := hhalt
      rw [show p.last = p.toRunPath (Fin.last p.toRunPath.length) from rfl, hq] at this
      cases this
    · exact hw
  · intro hw
    cases w with
    | nil => cases hw
    | cons b bs =>
      obtain rfl : b = true := Option.some.inj hw
      let c0 : Cfg 0 Bool Bool (true :: bs) := cyclicBitRecognizer.initCfg (true :: bs)
      let c1 : Cfg 0 Bool Bool (true :: bs) := acceptAction.apply c0
      have hstep : cyclicBitRecognizer.Step c0 c1 :=
        ⟨acceptAction, Or.inr ⟨rfl, rfl, rfl⟩, rfl⟩
      let path : cyclicBitRecognizer.ComputationPath (true :: bs) :=
        ⟨RelSeries.cons (RelSeries.singleton _ c1) c0 hstep, rfl⟩
      exact ⟨path, rfl, rfl⟩

/-- Non-vacuity witness on the infinite binary-word domain `List Bool`: the cyclic non-halting
recognizer decides `{w | w.head? = some true}` unambiguously in `USPACE encBits Nat.log2` via
`mem_USPACE_of_recognizesInSpace`. -/
theorem headTrue_mem_USPACE : {w : List Bool | w.head? = some true} ∈ USPACE encBits Nat.log2 := by
  refine mem_USPACE_of_recognizesInSpace (fun _ => le_rfl)
    (k := 0) (c₁ := 0) (c₂ := 0) (ntm := cyclicBitRecognizer) fun w => ⟨?_, ?_⟩
  · simpa only [zero_mul, Nat.add_zero] using cyclicBitRecognizer_runsInSpace (encBits w)
  · simpa [encBits_apply] using (cyclicBitRecognizer_accepts_iff w).symm

/-- Infinite-domain complement-closure witness: `{w : List Bool | w.head? = some true}ᶜ` lies in
`USPACE encBits Nat.log2` via `compl_mem_USPACE`. -/
example : ({w : List Bool | w.head? = some true}ᶜ : Set (List Bool)) ∈ USPACE encBits Nat.log2 :=
  compl_mem_USPACE (fun _ => le_rfl) headTrue_mem_USPACE

/-- `NSPACE_eq_USPACE` applies on the infinite binary-word domain `List Bool` for arbitrary
non-constructible space bounds `s ≥ Nat.log2`. -/
example (f : ℕ → ℕ) :
    NSPACE encBits (fun n => Nat.log2 n + f n) = USPACE encBits (fun n => Nat.log2 n + f n) :=
  NSPACE_eq_USPACE encBits fun _ => Nat.le_add_right _ _

/-- Explicit call-site test for `unambiguousRadixScheduler_parts_inSpace` on a concrete
non-halting recognizer. -/
example :
    let M := unambiguousRadixScheduler cyclicBitRecognizer
    ComputableInSpace M.query encUnambiguousRadixState encNat
      (fun st => (encUnambiguousRadixState st).length) ∧
    ComputableInSpace M.next
      (encProd encUnambiguousRadixState NondeterministicQueryMachine.encReadChoice)
      encUnambiguousRadixState
      (fun p => (encProd encUnambiguousRadixState
        NondeterministicQueryMachine.encReadChoice p).length) ∧
    ComputableInSpace M.halted encUnambiguousRadixState encBool
      (fun st => (encUnambiguousRadixState st).length) ∧
    ComputableInSpace M.accept encUnambiguousRadixState encBool
      (fun st => (encUnambiguousRadixState st).length) :=
  unambiguousRadixScheduler_parts_inSpace cyclicBitRecognizer

/-- Explicit call-site test for `unambiguousRadixScheduler_firstHalting_prefix_free`. -/
example (w bits₁ bits₂ : List Bool)
    (h₁ : (unambiguousRadixScheduler cyclicBitRecognizer).FirstHalting w bits₁
      (unambiguousRadixScheduler cyclicBitRecognizer).init)
    (h₂ : (unambiguousRadixScheduler cyclicBitRecognizer).FirstHalting w bits₂
      (unambiguousRadixScheduler cyclicBitRecognizer).init)
    (hpre : bits₁ <+: bits₂) : bits₁ = bits₂ :=
  unambiguousRadixScheduler_firstHalting_prefix_free cyclicBitRecognizer w h₁ h₂ hpre

/-- `TargetMode` has distinct `overflow` and `accept` constructors with injective encoding. -/
example : encTargetMode .overflow ≠ encTargetMode .accept := by
  intro h
  exact TargetMode.noConfusion (encTargetMode.injective h)

/-- Concrete scheduler trace uniqueness on the cyclic non-halting recognizer:
round `1` is closed, `[true]` has a unique accepting first-halting trace, and `[false]` has none. -/
example :
    (∃! bits,
      (unambiguousRadixScheduler cyclicBitRecognizer).FirstHalting [true] bits
        (unambiguousRadixScheduler cyclicBitRecognizer).init ∧
      (unambiguousRadixScheduler cyclicBitRecognizer).accept
        ((unambiguousRadixScheduler cyclicBitRecognizer).run [true] bits) = true) ∧
    (∀ bits,
      (unambiguousRadixScheduler cyclicBitRecognizer).FirstHalting [false] bits
        (unambiguousRadixScheduler cyclicBitRecognizer).init →
      (unambiguousRadixScheduler cyclicBitRecognizer).accept
        ((unambiguousRadixScheduler cyclicBitRecognizer).run [false] bits) = false) := by
  have hclT : Turing.InductiveCounting.Closed cyclicBitRecognizer
      (MultiTapeNTM.ConfigurationGraph.roundRadix Bool [true].length 1) [true] :=
    (Turing.InductiveCounting.closed_iff_fits
      (MultiTapeNTM.ConfigurationGraph.card_lt_roundRadix _ _)).mpr fun _ hv =>
      MultiTapeNTM.ConfigurationGraph.fits_roundRadix_of_runsInSpace
        (cyclicBitRecognizer_runsInSpace [true]) le_rfl hv
  have hclF : Turing.InductiveCounting.Closed cyclicBitRecognizer
      (MultiTapeNTM.ConfigurationGraph.roundRadix Bool [false].length 1) [false] :=
    (Turing.InductiveCounting.closed_iff_fits
      (MultiTapeNTM.ConfigurationGraph.card_lt_roundRadix _ _)).mpr fun _ hv =>
      MultiTapeNTM.ConfigurationGraph.fits_roundRadix_of_runsInSpace
        (cyclicBitRecognizer_runsInSpace [false]) le_rfl hv
  obtain ⟨_, hexact⟩ := unambiguousRadixScheduler_exact_trace cyclicBitRecognizer
  refine ⟨?_, ?_⟩
  · exact (hexact [true] hclT).2.2.1
      ((cyclicBitRecognizer_accepts_iff [true]).mpr rfl)
  · exact (hexact [false] hclF).2.2.2
      (fun h => Bool.noConfusion (Option.some.inj ((cyclicBitRecognizer_accepts_iff [false]).mp h)))

/-- Boundary test: `modeLayeredEdgeQuery` rejects steps beyond the ambient layer horizon `N`. -/
example :
    modeLayeredEdgeQuery cyclicBitRecognizer
      { radix := 1, inputLength := 0, mode := .overflow,
        fromLayer := MultiTapeNTM.ConfigurationGraph.vertexBound (k := 0) 1,
        fromLabel := 0,
        toLayer := MultiTapeNTM.ConfigurationGraph.vertexBound (k := 0) 1 + 1,
        toLabel := 0, symbol := none } = false := by
  simp [modeLayeredEdgeQuery]

end CslibFrontierTests.Space.UnambiguousRadix
