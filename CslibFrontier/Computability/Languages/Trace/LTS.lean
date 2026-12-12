/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Foundations.Semantics.FLTS.Basic
public import Cslib.Foundations.Semantics.LTS.TraceEq
public import CslibFrontier.Computability.Distributed.VectorClock.Basic
public import CslibFrontier.Computability.Languages.Trace.Recognizable

/-!
# Trace monoids, commuting labelled transition systems, and causal concurrency

This module connects Mazurkiewicz traces (`Cslib.Language.Trace`) and their canonical dependence
poset (`Trace.Occ`, `Trace.depEdge`) with CSLib's existing transition-system and distributed
concurrency interfaces (Diekert and Métivier, *Handbook of Formal Languages*, Vol. 3, Ch. 8
[DiekertMetivier1997]; Mazurkiewicz [Mazurkiewicz1977]):

* **`Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`, `TraceEq`)**: an `LTS State Label`
  tracks sequential label lists `LTS.traces s : Set (List Label)` without a built-in independence
  relation on `Label`. Imposing the local diamond property `Trace.LTSCommutesOn lts I` on
  independent pairs (`I.Adj a b`) ensures that every state's sequential trace language is
  `I`-trace-closed (`Trace.LTSCommutesOn.isTraceClosed_traces`), lifts `LTS.MTr` to a well-defined
  trace-indexed transition relation `Trace.traceMTr`, and shows that sequential `LTS.TraceEq`
  coincides with equality of Mazurkiewicz trace sets
  (`Trace.LTSCommutesOn.traceEq_iff_mazurkiewiczTraces_eq`).
* **`Cslib.FLTS` and `Cslib.Automata.DA.FinAcc`**: deterministic systems satisfy the functional
  diamond law `Trace.FLTSCommutesOn flts I`, inducing a right monoid action
  `Trace.FLTSCommutesOn.traceMtr` of `Trace I` on `State`. Over finite state spaces,
  diamond-commuting deterministic finite automata (`DA.FinAcc` satisfying `FLTSCommutesOn`)
  characterize recognizable trace languages exactly
  (`Trace.isRecognizable_iff_exists_commuting_da`) [DiekertMetivier1997].
* **`Cslib.Distributed.VectorClock.Execution`**: whereas `Execution P` models dynamic
  message-passing causality (combining same-process program order with per-step send-to-receive
  links), `Trace.Occ` models static alphabet-level dependence. For communication-free internal
  schedules `Execution.ofInternal procs`, the canonical position-to-occurrence bijection
  `Trace.ofInternalOcc procs` identifies `Execution.CausalStep` with `Trace.depEdge`
  (`Trace.ofInternal_causalStep_iff_depEdge`) and Lamport's `HappensBefore` / `HappensBeforeLe`
  with the strict and reflexive dependence order on `Trace.Occ (Trace.ofList (⊤ : SimpleGraph P)
  procs)` (`Trace.ofInternal_happensBefore_iff_occ_lt`,
  `Trace.ofInternal_happensBeforeLe_iff_occ_le`).

## Main definitions

* `Cslib.Language.Trace.LTSCommutesOn`: local diamond commutation of independent labels in an `LTS`.
* `Cslib.Language.Trace.traceMTr`, `Trace.mazurkiewiczTraces`: trace-indexed multistep transitions
  and Mazurkiewicz trace sets of an `LTS`.
* `Cslib.Language.Trace.FLTSCommutesOn`, `Trace.FLTSCommutesOn.traceMtr`: functional diamond
  commutation and right action of `Trace I` on an `FLTS`.
* `Cslib.Language.Trace.ofInternalOcc`: bijection from schedule indices of `Execution.ofInternal`
  to occurrences `Trace.Occ (Trace.ofList (⊤ : SimpleGraph P) procs)`.

## Main results

* `Cslib.Language.Trace.LTSCommutesOn.mTr_iff_of_ofList_eq`,
  `Trace.LTSCommutesOn.isTraceClosed_traces`: diamond commutation implies trace-invariance of
  multistep transitions and trace-closure of `LTS.traces`.
* `Cslib.Language.Trace.LTSCommutesOn.traceEq_iff_mazurkiewiczTraces_eq`: `LTS.TraceEq` coincides
  with Mazurkiewicz trace equivalence on diamond-commuting LTSs.
* `Cslib.Language.Trace.isRecognizable_iff_exists_commuting_da`: characterization of recognizable
  trace languages by finite-state diamond-commuting deterministic automata (`DA.FinAcc`)
  [DiekertMetivier1997].
* `Cslib.Language.Trace.ofInternal_causalStep_iff_depEdge`,
  `Trace.ofInternal_happensBefore_iff_occ_lt`,
  `Trace.ofInternal_happensBeforeLe_iff_occ_le`: exact identification of Lamport causality on
  `Execution.ofInternal` with the dependence poset `Trace.Occ` for `I = ⊤`.

## References

* [V. Diekert and Y. Métivier, *Partial Commutation and Traces*][DiekertMetivier1997]
* [A. Mazurkiewicz, *Concurrent Program Schemes and Their Interpretations*][Mazurkiewicz1977]
-/

public section

namespace Cslib.Language.Trace

universe u v w

/-! ### Local diamond commutation on `Cslib.LTS` -/

section LTSBridge

variable {State : Type u} {Label : Type v}

/-- An `LTS` commutes on an independence graph `I` if any two consecutive independent transitions
complete to a diamond in the opposite order. -/
@[expose] def LTSCommutesOn (lts : Cslib.LTS State Label) (I : SimpleGraph Label) : Prop :=
  ∀ ⦃s s₁ s₂ : State⦄ ⦃a b : Label⦄,
    I.Adj a b → lts.Tr s a s₁ → lts.Tr s₁ b s₂ → ∃ s₁', lts.Tr s b s₁' ∧ lts.Tr s₁' a s₂

private theorem LTSCommutesOn.mTr_of_adjSwap {lts : Cslib.LTS State Label} {I : SimpleGraph Label}
    (hcomm : LTSCommutesOn lts I) {s t : State} {u v : List Label}
    (hswap : AdjSwap I u v) (hmtr : lts.MTr s u t) : lts.MTr s v t := by
  rcases hswap with ⟨p, a, b, q, hab, rfl, rfl⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hmtr ⊢
  obtain ⟨s₁, hp, hrest⟩ := hmtr.split
  obtain ⟨s₂, ha, hrest'⟩ := Cslib.LTS.MTr.cons_iff.mp hrest
  obtain ⟨s₃, hb, hq⟩ := Cslib.LTS.MTr.cons_iff.mp hrest'
  obtain ⟨s₂', hb', ha'⟩ := hcomm hab ha hb
  exact Cslib.LTS.MTr.comp lts hp (.stepL hb' (.stepL ha' hq))

/-- In an `LTS` satisfying `LTSCommutesOn lts I`, multistep reachability depends only on the
Mazurkiewicz trace of the label sequence. -/
theorem LTSCommutesOn.mTr_iff_of_ofList_eq {lts : Cslib.LTS State Label} {I : SimpleGraph Label}
    (hcomm : LTSCommutesOn lts I) {s t : State} {u v : List Label}
    (heq : Trace.ofList I u = Trace.ofList I v) : lts.MTr s u t ↔ lts.MTr s v t := by
  have hdir : ∀ {x y}, Trace.ofList I x = Trace.ofList I y → lts.MTr s x t → lts.MTr s y t := by
    intro x y hxy hx
    have hr := ofList_eq_iff.mp hxy
    clear hxy
    induction hr with
    | refl => exact hx
    | tail _ hstep ih => exact hcomm.mTr_of_adjSwap hstep ih
  exact ⟨hdir heq, hdir heq.symm⟩

/-- Every state of an `I`-commuting `LTS` has an `I`-trace-closed sequential trace language. -/
theorem LTSCommutesOn.isTraceClosed_traces {lts : Cslib.LTS State Label}
    {I : SimpleGraph Label} (hcomm : LTSCommutesOn lts I) (s : State) :
    IsTraceClosed I (lts.traces s) := by
  intro u v huv ⟨t, hmtr⟩
  exact ⟨t, (hcomm.mTr_iff_of_ofList_eq huv).mp hmtr⟩

/-- The trace-indexed multistep transition relation of an `I`-commuting `LTS`. -/
@[expose] def traceMTr (lts : Cslib.LTS State Label) (I : SimpleGraph Label) (s : State)
    (x : Trace I) (t : State) : Prop :=
  ∃ w : List Label, Trace.ofList I w = x ∧ lts.MTr s w t

/-- On an `I`-commuting `LTS`, `traceMTr` on `Trace.ofList I w` agrees with `LTS.MTr` on `w`. -/
theorem LTSCommutesOn.traceMTr_ofList_iff {lts : Cslib.LTS State Label} {I : SimpleGraph Label}
    (hcomm : LTSCommutesOn lts I) (s : State) (w : List Label) (t : State) :
    traceMTr lts I s (Trace.ofList I w) t ↔ lts.MTr s w t := by
  constructor
  · rintro ⟨u, huw, hmtr⟩
    exact (hcomm.mTr_iff_of_ofList_eq huw).mp hmtr
  · intro hmtr
    exact ⟨w, rfl, hmtr⟩

/-- The empty trace `1` relates a state only to itself. -/
theorem traceMTr_one_iff {lts : Cslib.LTS State Label} {I : SimpleGraph Label}
    (s t : State) : traceMTr lts I s 1 t ↔ s = t := by
  constructor
  · rintro ⟨w, hw, hmtr⟩
    have hnil : w = [] := List.eq_nil_of_length_eq_zero <| by
      rw [← length_ofList (I := I), hw, length_one]
    subst hnil
    rwa [Cslib.LTS.MTr.nil_iff] at hmtr
  · rintro rfl
    exact ⟨[], ofList_nil, Cslib.LTS.MTr.refl⟩

/-- Trace-indexed multistep transitions compose along trace multiplication. -/
theorem LTSCommutesOn.traceMTr_mul_iff {lts : Cslib.LTS State Label} {I : SimpleGraph Label}
    (hcomm : LTSCommutesOn lts I) (s t : State) (x y : Trace I) :
    traceMTr lts I s (x * y) t ↔ ∃ m, traceMTr lts I s x m ∧ traceMTr lts I m y t := by
  induction x using Trace.induction_on with | h u =>
  induction y using Trace.induction_on with | h v =>
  rw [← ofList_append, hcomm.traceMTr_ofList_iff, Cslib.LTS.MTr.append_iff]
  exact exists_congr fun m =>
    and_congr (hcomm.traceMTr_ofList_iff s u m).symm (hcomm.traceMTr_ofList_iff m v t).symm

/-- The set of Mazurkiewicz traces executable from state `s` in `lts`. -/
@[expose] def mazurkiewiczTraces (lts : Cslib.LTS State Label) (I : SimpleGraph Label)
    (s : State) : Set (Trace I) :=
  {x | ∃ t, traceMTr lts I s x t}

/-- On `I`-commuting LTSs, CSLib's sequential trace equivalence `LTS.TraceEq` coincides with
equality of Mazurkiewicz trace sets. -/
theorem LTSCommutesOn.traceEq_iff_mazurkiewiczTraces_eq
    {State₁ : Type u} {State₂ : Type w}
    {lts₁ : Cslib.LTS State₁ Label} {lts₂ : Cslib.LTS State₂ Label}
    {I : SimpleGraph Label} (h₁ : LTSCommutesOn lts₁ I) (h₂ : LTSCommutesOn lts₂ I)
    (s₁ : State₁) (s₂ : State₂) :
    Cslib.LTS.TraceEq lts₁ lts₂ s₁ s₂ ↔
      mazurkiewiczTraces lts₁ I s₁ = mazurkiewiczTraces lts₂ I s₂ := by
  constructor
  · intro heq
    ext x
    induction x using Trace.induction_on with | h w =>
    change (∃ t, traceMTr lts₁ I s₁ (Trace.ofList I w) t) ↔
      ∃ t, traceMTr lts₂ I s₂ (Trace.ofList I w) t
    simp only [h₁.traceMTr_ofList_iff, h₂.traceMTr_ofList_iff]
    change w ∈ lts₁.traces s₁ ↔ w ∈ lts₂.traces s₂
    rw [heq]
  · intro heq
    ext w
    change (∃ t, lts₁.MTr s₁ w t) ↔ ∃ t, lts₂.MTr s₂ w t
    rw [← exists_congr fun t => h₁.traceMTr_ofList_iff s₁ w t,
      ← exists_congr fun t => h₂.traceMTr_ofList_iff s₂ w t]
    change Trace.ofList I w ∈ mazurkiewiczTraces lts₁ I s₁ ↔
      Trace.ofList I w ∈ mazurkiewiczTraces lts₂ I s₂
    rw [heq]

private example :
    let I : SimpleGraph Bool := ⊤
    let commLTS : Cslib.LTS (Bool × Bool) Bool :=
      ⟨fun s a s' => (a = false ∧ s' = (!s.1, s.2)) ∨ (a = true ∧ s' = (s.1, !s.2))⟩
    let nonCommLTS : Cslib.LTS (Fin 3) Bool :=
      ⟨fun s a s' => (s = 0 ∧ a = false ∧ s' = 1) ∨ (s = 1 ∧ a = true ∧ s' = 2)⟩
    LTSCommutesOn commLTS I ∧ ¬ LTSCommutesOn nonCommLTS I := by
  intro I commLTS nonCommLTS
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ s₁ s₂ a b hab h₁ h₂
    cases a <;> cases b
    · exact absurd rfl hab
    · simp only [commLTS, Bool.false_eq_true, Bool.true_eq_false, false_and, or_false, true_and,
        false_or] at h₁ h₂
      subst h₁ h₂
      exact ⟨(x, !y), Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [commLTS, Bool.false_eq_true, Bool.true_eq_false, false_and, or_false, true_and,
        false_or] at h₁ h₂
      subst h₁ h₂
      exact ⟨(!x, y), Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hab
  · intro h
    obtain ⟨s', hs', _⟩ := h (s := 0) (s₁ := 1) (s₂ := 2) (a := false) (b := true)
      (by decide) (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)
    simp [nonCommLTS] at hs'

end LTSBridge

/-! ### Functional commutation on `Cslib.FLTS` and trace-automaton recognizability -/

section FLTSBridge

variable {State : Type u} {Label : Type v}

/-- A functional labelled transition system (`FLTS`) commutes on an independence graph `I` if
independent transitions commute on every state. -/
@[expose] def FLTSCommutesOn (flts : Cslib.FLTS State Label) (I : SimpleGraph Label) : Prop :=
  ∀ s a b, I.Adj a b → flts.tr (flts.tr s a) b = flts.tr (flts.tr s b) a

/-- In an `I`-commuting `FLTS`, `mtr` depends only on the Mazurkiewicz trace of the word. -/
theorem FLTSCommutesOn.mtr_eq_of_ofList_eq {flts : Cslib.FLTS State Label} {I : SimpleGraph Label}
    (hcomm : FLTSCommutesOn flts I) (s : State) {u v : List Label}
    (heq : Trace.ofList I u = Trace.ofList I v) : flts.mtr s u = flts.mtr s v := by
  have hr := ofList_eq_iff.mp heq
  clear heq
  induction hr with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih]
    rcases hstep with ⟨p, a, b, q, hab, rfl, rfl⟩
    simp only [Cslib.FLTS.mtr, List.append_assoc, List.cons_append, List.nil_append,
      List.foldl_append, List.foldl_cons]
    rw [hcomm _ _ _ hab]

/-- Right action of `Trace I` on states of an `I`-commuting `FLTS`. -/
def FLTSCommutesOn.traceMtr {flts : Cslib.FLTS State Label} {I : SimpleGraph Label}
    (hcomm : FLTSCommutesOn flts I) (s : State) : Trace I → State :=
  Trace.liftOn I (fun w => flts.mtr s w) fun _ _ h =>
    hcomm.mtr_eq_of_ofList_eq s (ofList_eq_ofList_of_adjSwap h)

/-- `traceMtr` on `Trace.ofList I w` equals `flts.mtr s w`. -/
@[simp]
theorem FLTSCommutesOn.traceMtr_ofList {flts : Cslib.FLTS State Label} {I : SimpleGraph Label}
    (hcomm : FLTSCommutesOn flts I) (s : State) (w : List Label) :
    hcomm.traceMtr s (Trace.ofList I w) = flts.mtr s w :=
  Trace.liftOn_ofList _ _ w

/-- `traceMtr` acts trivially for the identity trace `1`. -/
@[simp]
theorem FLTSCommutesOn.traceMtr_one {flts : Cslib.FLTS State Label} {I : SimpleGraph Label}
    (hcomm : FLTSCommutesOn flts I) (s : State) : hcomm.traceMtr s 1 = s := by
  rw [← ofList_nil, traceMtr_ofList]
  rfl

/-- `traceMtr` satisfies the right monoid-action law for trace multiplication. -/
@[simp]
theorem FLTSCommutesOn.traceMtr_mul {flts : Cslib.FLTS State Label} {I : SimpleGraph Label}
    (hcomm : FLTSCommutesOn flts I) (s : State) (x y : Trace I) :
    hcomm.traceMtr s (x * y) = hcomm.traceMtr (hcomm.traceMtr s x) y := by
  induction x using Trace.induction_on with | h u =>
  induction y using Trace.induction_on with | h v =>
  rw [← ofList_append, traceMtr_ofList, traceMtr_ofList, traceMtr_ofList, Cslib.FLTS.mtr_append_eq]

/-- Diamond-closed deterministic finite automaton characterization of recognizable trace languages
[DiekertMetivier1997]: a trace language `T` is recognizable if and only if its word language is
accepted by a finite-state `Cslib.Automata.DA.FinAcc` whose transition system satisfies
`FLTSCommutesOn _ I`. -/
theorem isRecognizable_iff_exists_commuting_da {α : Type u} (I : SimpleGraph α)
    (T : Set (Trace I)) :
    IsRecognizable I T ↔
      ∃ (State : Type) (_ : Finite State) (da : Cslib.Automata.DA.FinAcc State α),
        FLTSCommutesOn da.toFLTS I ∧ Cslib.Automata.Acceptor.language da = wordLanguage I T := by
  constructor
  · rintro ⟨M, _, hfin, f, P, rfl⟩
    let da : Cslib.Automata.DA.FinAcc M α := {
      tr := fun m a => m * f (Trace.of I a)
      start := 1
      accept := P
    }
    have hcomm : FLTSCommutesOn da.toFLTS I := by
      intro m a b hab
      change m * f (Trace.of I a) * f (Trace.of I b) = m * f (Trace.of I b) * f (Trace.of I a)
      rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, (commute_of I hab).eq]
    have hmtr : ∀ (m : M) (w : List α), da.mtr m w = m * f (Trace.ofList I w) := by
      intro m w
      induction w generalizing m with
      | nil => simp only [Cslib.FLTS.mtr, List.foldl_nil, ofList_nil, map_one, mul_one]
      | cons a w ih =>
        change da.mtr (m * f (Trace.of I a)) w = m * f (Trace.ofList I (a :: w))
        rw [ih, ofList_cons, map_mul, mul_assoc]
    refine ⟨M, hfin, da, hcomm, ?_⟩
    ext w
    change da.mtr da.start w ∈ da.accept ↔ Trace.ofList I w ∈ f ⁻¹' P
    simp only [da, hmtr, one_mul, Set.mem_preimage]
  · rintro ⟨State, hfin, da, _, hlang⟩
    rw [isRecognizable_iff_isRegular_wordLanguage, Cslib.Language.IsRegular.iff_dfa]
    exact ⟨State, hfin, da, hlang⟩

end FLTSBridge

/-! ### Comparison with Lamport causality in `Cslib.Distributed.VectorClock` -/

section VectorClockBridge

variable {P : Type u} [DecidableEq P]

/-- Map a position in a communication-free schedule `procs : List P` to its canonical occurrence in
`Trace.Occ (Trace.ofList (⊤ : SimpleGraph P) procs)`. -/
@[expose] def ofInternalOcc (procs : List P) (i : Fin procs.length) :
    Occ (Trace.ofList (⊤ : SimpleGraph P) procs) :=
  ⟨(wordOcc procs i).letter, (wordOcc procs i).index, by
    simpa only [count_ofList] using wordOcc_index_lt procs i⟩

theorem ofInternalOcc_bijective (procs : List P) : Function.Bijective (ofInternalOcc procs) := by
  constructor
  · intro i j hij
    exact wordOcc_injective procs (congrArg Occ.toOccurrence hij)
  · intro e
    obtain ⟨i, hi⟩ := exists_wordOcc_eq (by simpa only [count_ofList] using e.index_lt)
    exact ⟨i, Occ.toOccurrence_injective hi⟩

/-- On a communication-free schedule `Execution.ofInternal procs`, a direct Lamport `CausalStep`
coincides with a direct dependence edge `Trace.depEdge` for `I = ⊤` (distinct processes commute,
steps at the same process are dependent). -/
theorem ofInternal_causalStep_iff_depEdge (procs : List P) (i j : Fin procs.length) :
    (Cslib.Distributed.VectorClock.Execution.ofInternal procs).CausalStep
        ⟨⟨i.val, by simp [Cslib.Distributed.VectorClock.Execution.ofInternal]⟩⟩
        ⟨⟨j.val, by simp [Cslib.Distributed.VectorClock.Execution.ofInternal]⟩⟩ ↔
      (Trace.ofList (⊤ : SimpleGraph P) procs).depEdge (wordOcc procs i) (wordOcc procs j) := by
  rw [depEdge_ofList, wordDepEdge, wordPrecedes]
  constructor
  · rintro (⟨hact, hlt⟩ | hmsg)
    · have heq : procs[i.val] = procs[j.val] := by
        simpa [Cslib.Distributed.VectorClock.Execution.Event.actor,
          Cslib.Distributed.VectorClock.Execution.Event.step,
          Cslib.Distributed.VectorClock.Execution.ofInternal,
          Cslib.Distributed.VectorClock.Step.actor] using hact
      exact ⟨by simp [wordOcc, heq], i, j, hlt, rfl, rfl⟩
    · exfalso
      simp [Cslib.Distributed.VectorClock.Execution.MessageOrder,
        Cslib.Distributed.VectorClock.Execution.Event.step,
        Cslib.Distributed.VectorClock.Execution.ofInternal] at hmsg
  · rintro ⟨hdep, i', j', hlt, hi', hj'⟩
    rcases wordOcc_injective procs hi' with rfl
    rcases wordOcc_injective procs hj' with rfl
    left
    have heq : procs[i'.val] = procs[j'.val] := by simpa [wordOcc] using hdep
    refine ⟨?_, hlt⟩
    simpa [Cslib.Distributed.VectorClock.Execution.Event.actor,
      Cslib.Distributed.VectorClock.Execution.Event.step,
      Cslib.Distributed.VectorClock.Execution.ofInternal,
      Cslib.Distributed.VectorClock.Step.actor] using heq

/-- On a communication-free schedule `Execution.ofInternal procs`, Lamport's strict `HappensBefore`
order coincides with the strict dependence order `<` on
`Trace.Occ (Trace.ofList (⊤ : SimpleGraph P) procs)`. -/
theorem ofInternal_happensBefore_iff_occ_lt (procs : List P) (i j : Fin procs.length) :
    (Cslib.Distributed.VectorClock.Execution.ofInternal procs).HappensBefore
        ⟨⟨i.val, by simp [Cslib.Distributed.VectorClock.Execution.ofInternal]⟩⟩
        ⟨⟨j.val, by simp [Cslib.Distributed.VectorClock.Execution.ofInternal]⟩⟩ ↔
      ofInternalOcc procs i < ofInternalOcc procs j := by
  let E := Cslib.Distributed.VectorClock.Execution.ofInternal procs
  let toEv : Fin procs.length → E.Event := fun k =>
    ⟨⟨k.val, by simp [E, Cslib.Distributed.VectorClock.Execution.ofInternal]⟩⟩
  let fromEv : E.Event → Fin procs.length := fun e =>
    ⟨e.idx.val, by simpa [E, Cslib.Distributed.VectorClock.Execution.ofInternal] using e.idx.isLt⟩
  rw [Occ.lt_iff_transGen]
  constructor
  · intro h
    have hgen : ∀ e₁ e₂ : E.Event, E.HappensBefore e₁ e₂ →
        Relation.TransGen Occ.Edge (ofInternalOcc procs (fromEv e₁))
          (ofInternalOcc procs (fromEv e₂)) := by
      intro e₁ e₂ hhb
      induction hhb with
      | single hcs =>
        exact Relation.TransGen.single ((ofInternal_causalStep_iff_depEdge procs _ _).mp hcs)
      | tail _ hcs ih =>
        exact ih.tail ((ofInternal_causalStep_iff_depEdge procs _ _).mp hcs)
    exact hgen (toEv i) (toEv j) h
  · intro h
    suffices ∀ e₁ e₂ : Occ (Trace.ofList (⊤ : SimpleGraph P) procs),
        Relation.TransGen Occ.Edge e₁ e₂ →
        ∀ k₁ k₂, ofInternalOcc procs k₁ = e₁ → ofInternalOcc procs k₂ = e₂ →
          E.HappensBefore (toEv k₁) (toEv k₂) from
      this _ _ h i j rfl rfl
    intro e₁ e₂ htg
    induction htg with
    | single hedge =>
      rintro k₁ k₂ rfl rfl
      exact Relation.TransGen.single ((ofInternal_causalStep_iff_depEdge procs k₁ k₂).mpr hedge)
    | @tail b c _ hedge ih =>
      rintro k₁ k₃ rfl rfl
      obtain ⟨k₂, rfl⟩ := (ofInternalOcc_bijective procs).2 b
      exact (ih k₁ k₂ rfl rfl).tail ((ofInternal_causalStep_iff_depEdge procs k₂ k₃).mpr hedge)

/-- Reflexive variant of `ofInternal_happensBefore_iff_occ_lt`: `HappensBeforeLe` coincides with
`≤` in `Trace.Occ (Trace.ofList (⊤ : SimpleGraph P) procs)`. -/
theorem ofInternal_happensBeforeLe_iff_occ_le (procs : List P) (i j : Fin procs.length) :
    (Cslib.Distributed.VectorClock.Execution.ofInternal procs).HappensBeforeLe
        ⟨⟨i.val, by simp [Cslib.Distributed.VectorClock.Execution.ofInternal]⟩⟩
        ⟨⟨j.val, by simp [Cslib.Distributed.VectorClock.Execution.ofInternal]⟩⟩ ↔
      ofInternalOcc procs i ≤ ofInternalOcc procs j := by
  rw [Cslib.Distributed.VectorClock.Execution.HappensBeforeLe,
    Relation.reflTransGen_iff_eq_or_transGen, le_iff_eq_or_lt]
  refine or_congr ?_ (ofInternal_happensBefore_iff_occ_lt procs i j)
  constructor
  · intro h
    have hij : i = j := Fin.ext (congrArg (fun e => e.idx.val) h.symm)
    rw [hij]
  · intro h
    have hij : i = j := (ofInternalOcc_bijective procs).1 h
    subst hij
    rfl

end VectorClockBridge

end Cslib.Language.Trace
