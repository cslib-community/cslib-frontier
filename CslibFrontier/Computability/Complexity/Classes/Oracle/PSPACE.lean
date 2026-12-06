/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Phase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IterateWhile
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Probability.PMF.Uniform

/-!
# Polynomial space relative to an oracle language (`PSPACEWithOracle`)

`Cslib.Complexity.ComputableInPolySpaceWithOracle` and `Cslib.Complexity.PSPACEWithOracle`
relativize `Turing.MultiTapeTM.ComputableInPolySpace` and `Cslib.Complexity.PSPACE` on the canonical
deterministic multi-tape oracle machine (`Turing.MultiTapePTM.answerStep`), charging encoded output
length, every work tape, the pending oracle query buffer, and the answer tape against a polynomial
bound in `|input a|` ([Arora and Barak][AroraBarak09]; unlike the uncharged write-only oracle-tape
model introduced for sublinear space by [Ladner and Lynch][LadnerLynch1976], bounding the query
buffer by `poly(|input a|)` ensures `PSPACE^A = PSPACE` for `A ∈ PSPACE` and `PH^A ⊆ PSPACE^A`):

1. **Two-sided unrelativized and `PSPACE`-oracle validation:**
   * Every unrelativized polynomial-space computation embeds into
     `ComputableInPolySpaceWithOracle A` via `Turing.MultiTapePTM.ofDeterministic`, giving
     `PSPACE enc ⊆ PSPACEWithOracle A enc` (`Cslib.Complexity.PSPACE_subset_PSPACEWithOracle`).
   * Conversely, when `A ∈ PSPACE encBits`, every configuration along an oracle polynomial-space run
     satisfies `Turing.MultiTapeMachine.FiniteConfig.SpaceBound (input a).length (S a) 0`, so its
     encoded configuration has polynomial length `≤ B a`. By the pigeonhole principle on
     `Cslib.BitString.shortWords`, halting occurs within `2 ^ (B a + 1)` instructions, which
     `Turing.MultiTapeTM.ComputableInPolySpace.iterate` simulates within unrelativized polynomial
     space (`Cslib.Complexity.ComputableInPolySpaceWithOracle.computableInPolySpace`,
     `Cslib.Complexity.PSPACEWithOracle_eq_PSPACE`, `Cslib.Complexity.PSPACEWithOracle_empty`).
2. **Binary-counter oracle loops
   (`Cslib.Complexity.computableInPolySpaceWithOracle_of_binary_iterate`):**
   iterating a polynomial-time oracle transition `2 ^ countBits(x)` times on a polynomially sized
   state lies in `ComputableInPolySpaceWithOracle A`, yielding `PWithOracle A enc ⊆
   PSPACEWithOracle A enc` (`Cslib.Complexity.PWithOracle_subset_PSPACEWithOracle`) and powering the
   streaming simulations of `⊕P^A` and `PH^A` in `Oracle.PolynomialHierarchy`.

## Main definitions

* `Cslib.Complexity.ComputableInPolySpaceWithOracle`: polynomial-space oracle computability with
  polynomially bounded output, work tapes, query buffer, and answer tape.
* `Cslib.Complexity.PSPACEWithOracle`: deterministic polynomial space relative to an oracle
  language.

## Main results

* `Turing.MultiTapeTM.ComputableInPolySpace.computableInPolySpaceWithOracle`,
  `Cslib.Complexity.PSPACE_subset_PSPACEWithOracle`: `PSPACE ⊆ PSPACE^A`.
* `Cslib.Complexity.iterate_answerStep_of_halted`, `Cslib.Complexity.input_iterate_answerStep`,
  `Cslib.Complexity.length_output_iterate_answerStep_le`,
  `Cslib.Complexity.iterate_answerStep_halted_of_enc_le`: halting, input-preservation,
  output-monotonicity, and pigeonhole step-bound lemmas for `MultiTapePTM.answerStep`.
* `Cslib.Complexity.ComputableInPolySpaceWithOracle.computableInPolySpace`,
  `Cslib.Complexity.PSPACEWithOracle_subset_PSPACE`,
  `Cslib.Complexity.PSPACEWithOracle_eq_PSPACE`,
  `Cslib.Complexity.PSPACEWithOracle_empty`: `PSPACE^A = PSPACE` for `A ∈ PSPACE`, and
  `PSPACE^∅ = PSPACE`.
* `Cslib.Complexity.computableInPolySpaceWithOracle_of_binary_iterate`: `2 ^ countBits(x)`-round
  oracle iteration in `ComputableInPolySpaceWithOracle`.
* `Cslib.Complexity.PWithOracle_subset_PSPACEWithOracle`: `P^A ⊆ PSPACE^A`.

## References

* [R. E. Ladner, N. A. Lynch, *Relativization of Questions About Log Space
  Computability*][LadnerLynch1976]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Finset _root_.Turing _root_.Turing.MultiTapeTM Probability

variable {α β : Type} {enc : α ↪ List Bool}

/-! ### Polynomial space relative to an oracle (`PSPACEWithOracle`) -/

/-- `f` is computable within polynomial space relative to the oracle language `A`: a single
deterministic finite-control oracle machine halts on every encoded input `input a` with output
`output (f a)` of polynomial length, while keeping every work tape, the oracle query buffer, and the
answer tape bounded by a polynomial in `|input a|` along the entire run
([Arora and Barak][AroraBarak09], contrasting with [Ladner and Lynch][LadnerLynch1976]'s uncharged
query-tape model for sublinear space). -/
@[expose]
def ComputableInPolySpaceWithOracle (A : Set (List Bool)) (f : α → β)
    (input : α ↪ List Bool) (output : β ↪ List Bool) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (machine : MultiTapePTM k Bool State Unit) (S : α → ℕ),
    PolyBounded (fun a => (input a).length) S ∧
    ∀ a,
      (∃ T,
        ((machine.answerStep (languageOracle A))^[T]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.state = none ∧
        ((machine.answerStep (languageOracle A))^[T]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output =
            output (f a)) ∧
      (output (f a)).length ≤ S a ∧
      ∀ t,
        (∀ tape,
          (((machine.answerStep (languageOracle A))^[t]
            (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.workTapes
              tape).spaceUsed ≤ S a) ∧
        (((machine.answerStep (languageOracle A))^[t]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).channels ()).1.length ≤
            S a ∧
        (((machine.answerStep (languageOracle A))^[t]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).channels ()).2.spaceUsed ≤
            S a

/-- Deterministic polynomial space relative to an oracle language `A`, with respect to `enc`. -/
@[expose]
def PSPACEWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInPolySpaceWithOracle A f enc encBool ∧
    ∀ a, a ∈ L ↔ f a = true}

theorem mem_PSPACEWithOracle {A : Set (List Bool)} {L : Set α} :
    L ∈ PSPACEWithOracle A enc ↔
      ∃ f : α → Bool, ComputableInPolySpaceWithOracle A f enc encBool ∧
        ∀ a, a ∈ L ↔ f a = true :=
  Iff.rfl

/-- Helper equivalence for `ComputableInPolySpaceWithOracle` under pointwise function equality. -/
theorem ComputableInPolySpaceWithOracle.of_eq_fun {A : Set (List Bool)} {f g : α → β}
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hf : ComputableInPolySpaceWithOracle A f input output) (hfg : ∀ a, f a = g a) :
    ComputableInPolySpaceWithOracle A g input output := by
  rwa [show g = f from funext fun a => (hfg a).symm]

/-- Precomposing with an input embedding preserves `ComputableInPolySpaceWithOracle` without
changing the underlying oracle machine. -/
theorem ComputableInPolySpaceWithOracle.comp_embedding {A : Set (List Bool)}
    {f : List Bool → β} {output : β ↪ List Bool}
    (hf : ComputableInPolySpaceWithOracle A f encBits output) (enc : α ↪ List Bool) :
    ComputableInPolySpaceWithOracle A (fun a => f (enc a)) enc output := by
  obtain ⟨k, State, hfin, machine, S, hS, hrun⟩ := hf
  obtain ⟨c, d, hS_le⟩ := hS.exists_le
  refine ⟨k, State, hfin, machine, fun a => S (enc a),
    PolyBounded.of_forall_le c d (fun a => hS_le (enc a)), fun a => ?_⟩
  simpa only [encBits, Function.Embedding.refl_apply] using hrun (enc a)

private theorem cptime_congr {α β : Type} {f g : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (hf : ComputableInPolyTime f encIn encOut) (hfg : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  rwa [show g = f from funext fun x => (hfg x).symm]

/-! ### Unrelativized lower bound and `PSPACE`-oracle upper bound -/

private theorem answerStep_ofDeterministic_iterate {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (A : Set (List Bool)) (x : List Bool) (m : ℕ) :
    let finCfg := ((MultiTapePTM.ofDeterministic (Oracle := Unit) tm).answerStep
      (languageOracle A))^[m] (MultiTapeMachine.FiniteConfig.init tm.q₀ x)
    finCfg.tapes.state = (tm.runFrom (tm.initCfg x) m).state ∧
      finCfg.tapes.output = (tm.runFrom (tm.initCfg x) m).output ∧
      (∀ tape, (finCfg.tapes.workTapes tape).Represents
        ((tm.runFrom (tm.initCfg x) m).workTapes tape)
        ((tm.runFrom (tm.initCfg x) m).workTapePos tape)) ∧
      finCfg.channels = fun _ => ([], Cslib.Turing.BiTape.nil) := by
  suffices ∀ m,
      ∃ (finCfg : MultiTapeMachine.FiniteConfig k Bool State Unit) (h : finCfg.tapes.input = x),
        finCfg = ((MultiTapePTM.ofDeterministic (Oracle := Unit) tm).answerStep
          (languageOracle A))^[m] (MultiTapeMachine.FiniteConfig.init tm.q₀ x) ∧
        finCfg.tapes.Represents (h.symm ▸ tm.runFrom (tm.initCfg x) m) ∧
        finCfg.channels = fun _ => ([], Cslib.Turing.BiTape.nil) by
    obtain ⟨finCfg, h, hfeq, hrep, hch⟩ := this m
    subst h
    rw [← hfeq]
    exact ⟨hrep.state, hrep.output, hrep.workTapes, hch⟩
  intro m
  induction m with
  | zero =>
    exact ⟨MultiTapeMachine.FiniteConfig.init tm.q₀ x, rfl, rfl,
      FiniteCfg.represents_init tm.q₀ x, rfl⟩
  | succ m ih =>
    obtain ⟨finCfg, hin, hfin_eq, hrep, hch⟩ := ih
    subst hin
    dsimp only at hrep
    let natCfg := tm.runFrom (tm.initCfg finCfg.tapes.input) m
    have hst : finCfg.tapes.state = natCfg.state := hrep.state
    have hinp : finCfg.tapes.inputSymbol = natCfg.inputSymbol := hrep.inputSymbol
    have hwork : finCfg.tapes.workTapeSymbols = natCfg.workTapeSymbols := hrep.workTapeSymbols
    cases hfs : finCfg.tapes.state with
    | none =>
      have hans_eq : (MultiTapePTM.ofDeterministic (Oracle := Unit) tm).answerStep
          (languageOracle A) finCfg = finCfg := by
        simp only [MultiTapePTM.answerStep, hfs]
      have hhalt : natCfg.Halted := hst.symm.trans hfs
      refine ⟨finCfg, rfl, ?_, ?_, hch⟩
      · rw [Function.iterate_succ_apply', ← hfin_eq, hans_eq]
      · rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_halt hhalt]
        exact hrep
    | some q =>
      let act := tm.tr q finCfg.tapes.inputSymbol finCfg.tapes.workTapeSymbols
      have hans_eq : (MultiTapePTM.ofDeterministic (Oracle := Unit) tm).answerStep
          (languageOracle A) finCfg = finCfg.step act (fun _ => none) (fun _ => 0) := by
        simp only [MultiTapePTM.answerStep, hfs, MultiTapePTM.ofDeterministic, act]
      have hnat_st : natCfg.state = some q := hst.symm.trans hfs
      refine ⟨finCfg.step act (fun _ => none) (fun _ => 0), rfl, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', ← hfin_eq, hans_eq]
      · rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hnat_st, ← hinp, ← hwork]
        exact hrep.step act
      · funext u
        simp only [MultiTapeMachine.FiniteConfig.step, hch, Option.toList, List.append_nil,
          Cslib.Turing.BiTape.step, Option.elim_none]

/-- Unrelativized polynomial-space functions are computable in polynomial space relative to every
oracle language `A`. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolySpace.computableInPolySpaceWithOracle
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hf : ComputableInPolySpace f input output) (A : Set (List Bool)) :
    ComputableInPolySpaceWithOracle A f input output := by
  obtain ⟨t, s, hs_poly, ⟨k, State, hfin, tm, htm⟩, hout_len⟩ := hf
  have hs_pb : PolyBounded (fun a => (input a).length) (fun a => s (input a).length) :=
    PolyBounded.of_polynomiallyBounded _ hs_poly
  refine ⟨k, State, hfin, MultiTapePTM.ofDeterministic tm,
    fun a => 4 * s (input a).length + 1,
    ((PolyBounded.const 4).mul hs_pb).add (.const 1), fun a => ?_⟩
  obtain ⟨⟨u, hhalt, hout⟩, -, hspace⟩ := htm a
  refine ⟨⟨u, ?_⟩, by dsimp only; exact (hout_len a).trans (by omega), fun m => ?_⟩
  · obtain ⟨hst_u, hout_u, -, -⟩ := answerStep_ofDeterministic_iterate tm A (input a) u
    exact ⟨hst_u.trans hhalt, hout_u.trans hout⟩
  · obtain ⟨-, -, hwork_m, hch_m⟩ := answerStep_ofDeterministic_iterate tm A (input a) m
    refine ⟨fun tape => ?_, ?_, ?_⟩
    · let p := MultiTapeNTM.ComputationPath.ofDeterministic tm (input a) m
      have hp_sp : MultiTapeNTM.RunPath.space p.toRunPath ≤ s (input a).length := hspace p
      have hle : MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath tape ≤ s (input a).length :=
        (Finset.single_le_sum (f := fun i => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ tape)).trans hp_sp
      obtain ⟨hhead, hcells⟩ := MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape p.toRunPath
        (fun i z => by rw [p.head_eq]; rfl) (fun i => by rw [p.head_eq]; rfl) tape
      have hlast : p.last = tm.runFrom (tm.initCfg (input a)) m :=
        MultiTapeTM.computationPath_last_eq_runFrom p
      rw [hlast] at hhead hcells
      exact (hwork_m tape).spaceUsed_le (hhead.trans_le hle)
        (fun z hz => (hcells z hz).trans_le hle)
    · have hq0 : (MultiTapePTM.ofDeterministic (Oracle := Unit) tm).initial = tm.q₀ := rfl
      rw [hq0, hch_m]
      exact Nat.zero_le _
    · have hq0 : (MultiTapePTM.ofDeterministic (Oracle := Unit) tm).initial = tm.q₀ := rfl
      rw [hq0, hch_m]
      simp [Cslib.Turing.BiTape.spaceUsed, Cslib.Turing.BiTape.nil]

/-- Unrelativized `PSPACE` lies inside `PSPACE` relative to every oracle. -/
theorem PSPACE_subset_PSPACEWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PSPACE enc ⊆ PSPACEWithOracle A enc := fun _ ⟨f, hf, hL⟩ =>
  ⟨f, hf.computableInPolySpaceWithOracle A, hL⟩

/-- A halted configuration is a fixed point of `MultiTapePTM.answerStep`. -/
private theorem answerStep_of_halted {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (cfg : MultiTapeMachine.FiniteConfig k Bool State Unit) (h : cfg.tapes.state = none) :
    machine.answerStep ans cfg = cfg := by
  simp only [MultiTapePTM.answerStep, h]

/-- Iterating `MultiTapePTM.answerStep` leaves any halted configuration unchanged. -/
theorem iterate_answerStep_of_halted {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (cfg : MultiTapeMachine.FiniteConfig k Bool State Unit) (h : cfg.tapes.state = none) (m : ℕ) :
    (machine.answerStep ans)^[m] cfg = cfg :=
  Function.iterate_fixed (answerStep_of_halted machine ans cfg h) m

/-- Iterating `MultiTapePTM.answerStep` preserves the read-only input tape. -/
theorem input_iterate_answerStep {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (x : List Bool) (m : ℕ) :
    (((machine.answerStep ans)^[m]
      (MultiTapeMachine.FiniteConfig.init machine.initial x)).tapes.input) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    unfold MultiTapePTM.answerStep
    split
    · exact ih
    · split <;> exact ih

/-- A single `MultiTapePTM.answerStep` never decreases the output tape length. -/
private theorem length_output_answerStep_le {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (cfg : MultiTapeMachine.FiniteConfig k Bool State Unit) :
    cfg.tapes.output.length ≤ (machine.answerStep ans cfg).tapes.output.length := by
  unfold MultiTapePTM.answerStep
  split
  · exact le_rfl
  · split
    · simp only [MultiTapeMachine.FiniteConfig.step, FiniteCfg.step, List.length_append,
        Nat.le_add_right]
    · exact le_rfl

/-- Output tape length is monotone along iterates of `MultiTapePTM.answerStep`. -/
theorem length_output_iterate_answerStep_le {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (init : MultiTapeMachine.FiniteConfig k Bool State Unit) {m T : ℕ} (hle : m ≤ T) :
    ((machine.answerStep ans)^[m] init).tapes.output.length ≤
      ((machine.answerStep ans)^[T] init).tapes.output.length := by
  suffices ∀ d,
      ((machine.answerStep ans)^[m] init).tapes.output.length ≤
        ((machine.answerStep ans)^[m + d] init).tapes.output.length by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact this d
  intro d
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (length_output_answerStep_le machine ans _)

private theorem computableInPolySpace_answerStep {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State Unit) {g : List Bool → Bool}
    (hg : ComputableInPolySpace g encBits encBool) :
    ComputableInPolySpace (machine.answerStep fun q => [g q.2])
      encFiniteConfig encFiniteConfig :=
  (ComputableInPolySpace.ite
    (.of_polyTime ((ComputableInPolyTime.of_finite Option.isSome).comp machine.pendingQuery_pt))
    ((ComputableInPolySpace.of_polyTime machine.receiveBit_pt).comp
      (ComputableInPolySpace.id'.prod (hg.comp (.of_polyTime machine.pendingRequest_pt))))
    (.of_polyTime machine.localStep_pt)).congr fun cfg => (machine.answerStep_bit g cfg).symm

private theorem finiteConfig_init_ps {k : ℕ} {State : Type} [Finite State]
    (input : α ↪ List Bool) (q₀ : State) :
    ComputableInPolySpace
      (fun a => MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit) q₀ (input a))
      input encFiniteConfig :=
  .of_polyTime (ComputableInPolyTime.finiteConfig_init
    (ComputableInPolyTime.of_eq (f := input) (encOut := encBits) fun _ => rfl) q₀)

private theorem finiteConfig_output_ps {k : ℕ} {State : Type} [Finite State] :
    ComputableInPolySpace
      (fun cfg : MultiTapeMachine.FiniteConfig k Bool State Unit => cfg.tapes.output)
      encFiniteConfig encBits :=
  .of_polyTime (by fun_prop)

/-- Pigeonhole halting bound: if a `MultiTapePTM.answerStep` run halts at step `T` and every
reachable encoded configuration has length at most `B`, then the state at step `2 ^ (B + 1)`
already equals the halted state at step `T`. -/
theorem iterate_answerStep_halted_of_enc_le {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State Unit) (ans : Unit × List Bool → List Bool)
    (init : MultiTapeMachine.FiniteConfig k Bool State Unit) {T B : ℕ}
    (hT_halt : ((machine.answerStep ans)^[T] init).tapes.state = none)
    (hlen : ∀ m, (encFiniteConfig ((machine.answerStep ans)^[m] init)).length ≤ B) :
    (machine.answerStep ans)^[2 ^ (B + 1)] init = (machine.answerStep ans)^[T] init := by
  classical
  let step := machine.answerStep ans
  have hex : ∃ m, (step^[m] init).tapes.state = none := ⟨T, hT_halt⟩
  set T₀ := Nat.find hex
  have hT₀_halt : (step^[T₀] init).tapes.state = none := Nat.find_spec hex
  have hT₀_le_T : T₀ ≤ T := Nat.find_min' hex hT_halt
  have hT₀_eq_T : step^[T₀] init = step^[T] init := by
    symm
    rw [show T = (T - T₀) + T₀ by omega, Function.iterate_add_apply,
      iterate_answerStep_of_halted machine ans _ hT₀_halt]
  set N := 2 ^ (B + 1)
  have hT₀_le_N : T₀ ≤ N := by
    refine Nat.le_of_not_lt fun hgt => ?_
    have hcard_lt : #(BitString.shortWords B) < #(Finset.univ : Finset (Fin (N + 1))) := by
      have hc1 := BitString.card_shortWords_lt B
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, -, j, -, hij, henc_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt fun idx _ =>
        BitString.mem_shortWords.mpr (hlen idx.val)
    have hcfg_eq : step^[i.val] init = step^[j.val] init :=
      encFiniteConfig.injective henc_eq
    have hex_lt : ∃ u j' : ℕ, u < j' ∧ j' ≤ N ∧ step^[u] init = step^[j'] init := by
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt'
      · exact ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, hcfg_eq⟩
      · exact absurd (Fin.ext heq) hij
      · exact ⟨j.val, i.val, hgt', Nat.le_of_lt_succ i.isLt, hcfg_eq.symm⟩
    obtain ⟨u, j', huj, hjN, huj_eq⟩ := hex_lt
    have hT'_lt : (T₀ - j') + u < T₀ := by omega
    have hT'_eq : step^[(T₀ - j') + u] init = step^[T₀] init := by
      rw [Function.iterate_add_apply, huj_eq, ← Function.iterate_add_apply,
        show (T₀ - j') + j' = T₀ by omega]
    exact Nat.find_min hex hT'_lt (by rw [hT'_eq]; exact hT₀_halt)
  have hpow_eq : step^[N] init = step^[T₀] init := by
    rw [show N = (N - T₀) + T₀ by omega,
      Function.iterate_add_apply, iterate_answerStep_of_halted machine ans _ hT₀_halt]
  exact hpow_eq.trans hT₀_eq_T

/-- **Polynomial space relative to an oracle in `PSPACE` is polynomial space.** Each instruction
of the finite-control oracle machine is simulated in polynomial space using the `PSPACE` decider
for `A`; since every reachable configuration has polynomial encoded length `≤ B a`, halting must
occur within `2 ^ (B a + 1)` steps by the pigeonhole principle on `BitString.shortWords`. -/
theorem ComputableInPolySpaceWithOracle.computableInPolySpace {A : Set (List Bool)}
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (hA : A ∈ PSPACE encBits) (hf : ComputableInPolySpaceWithOracle A f input output) :
    ComputableInPolySpace f input output := by
  obtain ⟨g, hg, hgA⟩ := hA
  have hlA : (languageOracle A : Unit × List Bool → List Bool) = fun q => [g q.2] := by
    classical
    funext q
    rw [languageOracle_apply]
    congr 1
    exact Bool.eq_iff_iff.mpr ⟨fun h => (hgA q.2).mp (of_decide_eq_true h),
      fun h => decide_eq_true ((hgA q.2).mpr h)⟩
  obtain ⟨k, State, hfin, machine, S, hS, hrun⟩ := hf
  simp only [hlA] at hrun
  obtain ⟨c, d, hS_le⟩ := hS.exists_le
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := State) (Oracle := Unit)
  let _ : Inhabited (MultiTapeMachine.FiniteConfig k Bool State Unit) :=
    ⟨MultiTapeMachine.FiniteConfig.init machine.initial []⟩
  set ans : Unit × List Bool → List Bool := fun q => [g q.2]
  set B_poly : α → ℕ := fun a => cf * ((input a).length + c * ((input a).length + 1) ^ d + 1)
  have hB_pb : PolyBounded (fun a => (input a).length) B_poly :=
    (PolyBounded.const cf).mul
      ((PolyBounded.self.add (PolyBounded.of_forall_le c d fun _ => le_rfl)).add (.const 1))
  have hcfg_len (a : α) (m : ℕ) :
      (encFiniteConfig ((machine.answerStep ans)^[m]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a)))).length ≤ B_poly a := by
    obtain ⟨⟨T, hT_halt, hT_out⟩, hout_le, hspace_m⟩ := hrun a
    have hout_m :
        (((machine.answerStep ans)^[m]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output).length ≤
            S a := by
      rcases le_total m T with hle | hge
      · exact (length_output_iterate_answerStep_le machine ans _ hle).trans (hT_out ▸ hout_le)
      · have heq : (machine.answerStep ans)^[m]
            (MultiTapeMachine.FiniteConfig.init machine.initial (input a)) =
            (machine.answerStep ans)^[T]
              (MultiTapeMachine.FiniteConfig.init machine.initial (input a)) := by
          rw [show m = (m - T) + T by omega, Function.iterate_add_apply,
            iterate_answerStep_of_halted machine ans _ hT_halt]
        rw [heq, hT_out]
        exact hout_le
    obtain ⟨hw_m, hq_m, ha_m⟩ := hspace_m m
    have hsb : MultiTapeMachine.FiniteConfig.SpaceBound (input a).length (S a) 0
        ((machine.answerStep ans)^[m]
          (MultiTapeMachine.FiniteConfig.init machine.initial (input a))) := by
      refine ⟨?_, fun tape => (hw_m tape).trans (Nat.le_succ _), hout_m,
        fun ch => by cases ch; exact hq_m,
        fun ch => by cases ch; exact ha_m.trans (by omega)⟩
      rw [input_iterate_answerStep]
    have h1 := hcf (input a).length (S a) 0 _ hsb
    have h2 := hS_le a
    exact h1.trans (Nat.mul_le_mul_left cf (by omega))
  have hfinal_out (a : α) :
      ((machine.answerStep ans)^[2 ^ (B_poly a + 1)]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output =
          output (f a) := by
    obtain ⟨⟨T, hT_halt, hT_out⟩, -, -⟩ := hrun a
    rw [iterate_answerStep_halted_of_enc_le machine ans _ hT_halt (hcfg_len a), hT_out]
  let P : Polynomial ℕ :=
    Polynomial.C cf *
      (Polynomial.X + Polynomial.C c * (Polynomial.X + Polynomial.C 1) ^ d + Polynomial.C 1) +
      Polynomial.C 1
  have hB_unary : ComputableInPolyTime (fun a => B_poly a + 1) input encUnary :=
    cptime_congr
      ((ComputableInPolyTime.unary_eval P).comp (ComputableInPolyTime.encoding_length input))
      fun a => by
        simp only [P, B_poly, Function.comp_apply, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  have hn : ComputableInPolyTime (fun a => 2 ^ (B_poly a + 1)) input encNat :=
    ComputableInPolyTime.binary_two_pow.comp hB_unary
  have hit : ComputableInPolySpace
      (fun a => (machine.answerStep ans)^[2 ^ (B_poly a + 1)]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a)))
      input encFiniteConfig :=
    ComputableInPolySpace.iterate hn (finiteConfig_init_ps input machine.initial)
      (computableInPolySpace_answerStep machine hg) hB_pb fun a m _ => hcfg_len a m
  have hraw : ComputableInPolySpace
      (fun a => ((machine.answerStep ans)^[2 ^ (B_poly a + 1)]
        (MultiTapeMachine.FiniteConfig.init machine.initial (input a))).tapes.output)
      input encBits :=
    finiteConfig_output_ps.comp hit
  obtain ⟨S_raw, hS_raw, hc_raw⟩ := hraw.exists_inSpace
  exact ComputableInPolySpace.of_inSpace hS_raw (hc_raw.of_enc_eq fun a => (hfinal_out a).symm)

/-- **`PSPACE` relative to an oracle in `PSPACE` lies within `PSPACE`.** -/
theorem PSPACEWithOracle_subset_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits)
    (enc : α ↪ List Bool) : PSPACEWithOracle A enc ⊆ PSPACE enc := fun _ ⟨f, hf, hL⟩ =>
  ⟨f, hf.computableInPolySpace hA, hL⟩

/-- **An oracle in `PSPACE` adds nothing to `PSPACE`: `PSPACE^A = PSPACE`.** -/
theorem PSPACEWithOracle_eq_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits)
    (enc : α ↪ List Bool) : PSPACEWithOracle A enc = PSPACE enc :=
  (PSPACEWithOracle_subset_PSPACE hA enc).antisymm (PSPACE_subset_PSPACEWithOracle A enc)

/-- **`PSPACE` relative to the empty oracle is `PSPACE`.** -/
@[simp]
theorem PSPACEWithOracle_empty (enc : α ↪ List Bool) :
    PSPACEWithOracle ∅ enc = PSPACE enc :=
  PSPACEWithOracle_eq_PSPACE (P_subset_PSPACE empty_mem_P) enc

/-! ### Binary-counter oracle loops in `PSPACEWithOracle` -/

namespace PolySpaceOracleLoop

open MultiTapeMachine MultiTapePTM
open MultiTapeTM.IterateWhile (curTape nextTape words words_cur words_next)

/-- One native configuration step of `machine` with coin fixed to `false` against
`languageOracle A`. -/
private noncomputable def nativeStep {k : ℕ} {State : Type} {x : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (cfg : Config k Bool State Unit x) : Config k Bool State Unit x :=
  match cfg.tapes.state with
  | none => cfg
  | some q =>
    match machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols false with
    | .step action symbol move => cfg.step action symbol move
    | .query op next => cfg.receive op next (languageOracle A (op, (cfg.channels op).queryBuffer))

private theorem nativeStep_of_halted {k : ℕ} {State : Type} {x : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (cfg : Config k Bool State Unit x) (h : cfg.tapes.state = none) :
    nativeStep machine A cfg = cfg := by
  simp only [nativeStep, h]

private theorem iterate_nativeStep_of_halted {k : ℕ} {State : Type} {x : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (cfg : Config k Bool State Unit x) (h : cfg.tapes.state = none) (t : ℕ) :
    (nativeStep machine A)^[t] cfg = cfg :=
  Function.iterate_fixed (nativeStep_of_halted machine A cfg h) t

/-- Finite storage `answerStep` represents `nativeStep` at every step from initialization, so
bounds on `nativeStep` transfer directly to `answerStep`. -/
private theorem answerStep_transfer {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (A : Set (List Bool)) (x : List Bool) (t : ℕ) :
    let finCfg := (machine.answerStep (languageOracle A))^[t]
      (FiniteConfig.init machine.initial x)
    let natCfg := (nativeStep machine A)^[t] (machine.initialConfig x)
    finCfg.tapes.state = natCfg.tapes.state ∧
      finCfg.tapes.output = natCfg.tapes.output ∧
      (finCfg.channels ()).1 = (natCfg.channels ()).queryBuffer ∧
      (∀ tape, (finCfg.tapes.workTapes tape).Represents
        (natCfg.tapes.workTapes tape) (natCfg.tapes.workTapePos tape)) ∧
      (finCfg.channels ()).2.Represents
        (fun position =>
          if 0 ≤ position then (natCfg.channels ()).answer[position.toNat]? else none)
        (natCfg.channels ()).answerPos := by
  suffices ∀ t,
      ∃ (finCfg : FiniteConfig k Bool State Unit) (h : finCfg.tapes.input = x),
        finCfg = (machine.answerStep (languageOracle A))^[t]
          (FiniteConfig.init machine.initial x) ∧
        finCfg.Represents (h.symm ▸ (nativeStep machine A)^[t] (machine.initialConfig x)) by
    obtain ⟨finCfg, h, hfeq, hrep⟩ := this t
    subst h
    rw [← hfeq]
    exact ⟨hrep.tapes.state, hrep.tapes.output, hrep.queries (), hrep.tapes.workTapes,
      hrep.answers ()⟩
  intro t
  induction t with
  | zero =>
    exact ⟨FiniteConfig.init machine.initial x, rfl, rfl,
      FiniteConfig.represents_init machine.initial x⟩
  | succ t ih =>
    obtain ⟨finCfg, hin, hfin_eq, hrep⟩ := ih
    subst hin
    dsimp only at hrep
    let natCfg := (nativeStep machine A)^[t] (machine.initialConfig finCfg.tapes.input)
    have hst := hrep.tapes.state
    have hinp := hrep.tapes.inputSymbol
    have hwork := hrep.tapes.workTapeSymbols
    have hans := hrep.answerSymbols
    cases hfs : finCfg.tapes.state with
    | none =>
      have hans_eq : machine.answerStep (languageOracle A) finCfg = finCfg := by
        simp only [MultiTapePTM.answerStep, hfs]
      have hnat_eq : nativeStep machine A natCfg = natCfg := by
        unfold nativeStep
        rw [hfs] at hst
        rw [← hst]
      refine ⟨finCfg, rfl, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', ← hfin_eq, hans_eq]
      · rw [Function.iterate_succ_apply']
        exact hnat_eq.symm ▸ hrep
    | some q =>
      rw [hfs] at hst
      cases htr : machine.tr q finCfg.tapes.inputSymbol finCfg.tapes.workTapeSymbols
          finCfg.answerSymbols false with
      | step action symbol move =>
        have hans_eq : machine.answerStep (languageOracle A) finCfg =
            finCfg.step action symbol move := by
          simp only [MultiTapePTM.answerStep, hfs, htr]
        have hnat_eq : nativeStep machine A natCfg = natCfg.step action symbol move := by
          unfold nativeStep
          rw [← hst]
          dsimp only
          rw [← hinp, ← hwork, ← hans, htr]
        refine ⟨finCfg.step action symbol move, rfl, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', ← hfin_eq, hans_eq]
        · rw [Function.iterate_succ_apply', hnat_eq]
          exact hrep.step action symbol move
      | query op next =>
        have hans_eq : machine.answerStep (languageOracle A) finCfg =
            finCfg.receive op next (languageOracle A (op, (finCfg.channels op).1)) := by
          simp only [MultiTapePTM.answerStep, hfs, htr]
        have hnat_eq : nativeStep machine A natCfg =
            natCfg.receive op next (languageOracle A (op, (finCfg.channels op).1)) := by
          unfold nativeStep
          rw [← hst]
          dsimp only
          rw [← hinp, ← hwork, ← hans, htr]
          dsimp only
          rw [← hrep.queries op]
        refine ⟨finCfg.receive op next (languageOracle A (op, (finCfg.channels op).1)), rfl,
          ?_, ?_⟩
        · rw [Function.iterate_succ_apply', ← hfin_eq, hans_eq]
        · rw [Function.iterate_succ_apply', hnat_eq]
          exact hrep.receive op next _

private noncomputable def statelessOracle (A : Set (List Bool)) :
    Unit × List Bool → StateT Unit PMF (List Bool) :=
  fun q _ => PMF.pure (languageOracle A q, ())

private theorem runWith_statelessOracle_interpret {γ : Type} (A : Set (List Bool))
    (prog : WordQueryComp Unit γ) :
    ProbOracleComp.runWith (statelessOracle A)
      (OracleComp.interpret ProbOracleComp.query prog) () =
      PMF.pure (OracleComp.interpret (m := Id) (languageOracle A) prog, ()) := by
  induction prog using PFunctor.FreeM.induction with
  | pure a => rfl
  | lift_bind q cont ih =>
    change (ProbOracleComp.runWith (statelessOracle A)
      (ProbOracleComp.query q >>= fun ans =>
        OracleComp.interpret ProbOracleComp.query (cont ans)) ()) = _
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    simp only [statelessOracle, PMF.pure_bind]
    exact ih (languageOracle A q)

private theorem nativeStep_mem_support {k : ℕ} {State : Type} {x : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (cfg : Config k Bool State Unit x) (t : ℕ) :
    ((nativeStep machine A)^[t] cfg, ()) ∈
      (ProbOracleComp.runWith (statelessOracle A)
        (machine.runOracleConfigFrom t cfg) ()).support := by
  induction t generalizing cfg with
  | zero =>
    simp only [Function.iterate_zero, id_eq, runOracleConfigFrom, MultiTapePTM.runConfigFrom,
      MultiTapeMachine.runConfigFrom, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff]
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases hs : cfg.tapes.state with
    | none =>
      simp only [nativeStep, hs, runOracleConfigFrom, MultiTapePTM.runConfigFrom,
        MultiTapeMachine.runConfigFrom, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff]
      exact Prod.ext (iterate_nativeStep_of_halted machine A cfg hs t) rfl
    | some q =>
      dsimp only [runOracleConfigFrom, MultiTapePTM.runConfigFrom]
      rw [MultiTapeMachine.runConfigFrom]
      simp only [hs, bind_map_left, ProbOracleComp.runWith_bind,
        MultiTapePTM.run_interpret_sample_uniform_bool, PMF.bind_map, Function.comp_def,
        PMF.mem_support_bind_iff]
      refine ⟨false, Probability.PMF.mem_support_uniformOfFintype false, ?_⟩
      simp only [nativeStep, hs]
      cases machine.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols false with
      | step action symbol move => exact ih (cfg.step action symbol move)
      | query op next =>
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        simp only [statelessOracle, PMF.pure_bind]
        exact ih _

private theorem runsWords_native_completed {k : ℕ} {State : Type} {x : List Bool}
    {ws₀ : Fin k → List Bool} {out₀ : List Bool} {time : ℕ} {γ : Type}
    {prog : ProbOracleComp (fun _ : Unit × List Bool => List Bool) γ}
    {ws₁ : γ → Fin k → List Bool} {emit : γ → List Bool}
    (M : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (h : M.RunsWords x ws₀ out₀ time prog ws₁ emit)
    (cfg : Config k Bool State Unit x)
    (htapes : cfg.tapes = wordsCfg x (some M.initial) ws₀ out₀)
    (hbuf : (cfg.channels ()).queryBuffer = []) :
    ((nativeStep M A)^[time] cfg).tapes.state = none ∧
      ∃ a, (a, ()) ∈ (ProbOracleComp.runWith (statelessOracle A) prog ()).support ∧
        ((nativeStep M A)^[time] cfg).tapes = wordsCfg x none (ws₁ a) (out₀ ++ emit a) ∧
        (((nativeStep M A)^[time] cfg).channels ()).queryBuffer = [] := by
  have hall : ∀ op : Unit, (cfg.channels op).queryBuffer = [] := fun () => hbuf
  have hmem := nativeStep_mem_support M A cfg time
  obtain ⟨⟨a, ha, htap⟩, hq⟩ := h.mem_support (statelessOracle A) () cfg htapes hall hmem
  exact ⟨by rw [htap]; rfl, a, ha, htap, hq ()⟩

private theorem runsWords_native_at_halt {k : ℕ} {State : Type} {x : List Bool}
    {ws₀ : Fin k → List Bool} {out₀ : List Bool} {time : ℕ} {γ : Type}
    {prog : ProbOracleComp (fun _ : Unit × List Bool => List Bool) γ}
    {ws₁ : γ → Fin k → List Bool} {emit : γ → List Bool}
    (M : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (h : M.RunsWords x ws₀ out₀ time prog ws₁ emit)
    (cfg : Config k Bool State Unit x)
    (htapes : cfg.tapes = wordsCfg x (some M.initial) ws₀ out₀)
    (hbuf : (cfg.channels ()).queryBuffer = [])
    {b : ℕ} (hhalt : ((nativeStep M A)^[b] cfg).tapes.state = none) :
    ∃ a, (a, ()) ∈ (ProbOracleComp.runWith (statelessOracle A) prog ()).support ∧
      ((nativeStep M A)^[b] cfg).tapes = wordsCfg x none (ws₁ a) (out₀ ++ emit a) ∧
      (((nativeStep M A)^[b] cfg).channels ()).queryBuffer = [] := by
  obtain ⟨hhalt_t, a, ha, htap, hq⟩ := runsWords_native_completed M A h cfg htapes hbuf
  rcases le_total b time with hle | hge
  · have heq : (nativeStep M A)^[time] cfg = (nativeStep M A)^[b] cfg := by
      rw [show time = (time - b) + b by omega, Function.iterate_add_apply,
        iterate_nativeStep_of_halted M A _ hhalt]
    rw [heq] at htap hq
    exact ⟨a, ha, htap, hq⟩
  · have heq : (nativeStep M A)^[b] cfg = (nativeStep M A)^[time] cfg := by
      rw [show b = (b - time) + time by omega, Function.iterate_add_apply,
        iterate_nativeStep_of_halted M A _ hhalt_t]
    rw [heq]
    exact ⟨a, ha, htap, hq⟩

/-- Clean channel invariant at phase boundaries: empty query buffer, at most a 1-bit reply, and
answer head centered at `0`. -/
private def CleanCh {k : ℕ} {State : Type} {x : List Bool}
    (cfg : Config k Bool State Unit x) : Prop :=
  (cfg.channels ()).queryBuffer = [] ∧
    (cfg.channels ()).answer.length ≤ 1 ∧
    (cfg.channels ()).answerPos = 0

private def BoundedCfg {k : ℕ} {State : Type} {x : List Bool} (R : ℕ)
    (cfg : Config k Bool State Unit x) : Prop :=
  (∀ j, (cfg.tapes.workTapePos j).natAbs < R ∧
    ∀ z, (cfg.tapes.workTapes j) z ≠ none → z.natAbs < R) ∧
  (cfg.channels ()).queryBuffer.length ≤ R ∧
  (cfg.channels ()).answer.length ≤ 1 ∧
  (cfg.channels ()).answerPos.natAbs < R

private theorem boundedCfg_mono {k : ℕ} {State : Type} {x : List Bool} {R R' : ℕ}
    {cfg : Config k Bool State Unit x} (h : BoundedCfg R cfg) (hle : R ≤ R') :
    BoundedCfg R' cfg :=
  ⟨fun j => ⟨(h.1 j).1.trans_le hle, fun z hz => ((h.1 j).2 z hz).trans_le hle⟩,
    h.2.1.trans hle, h.2.2.1, h.2.2.2.trans_le hle⟩

private theorem boundedCfg_step {k : ℕ} {State : Type} {x : List Bool}
    (M : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (cfg : Config k Bool State Unit x) {H C Q : ℕ}
    (hpos : ∀ j, (cfg.tapes.workTapePos j).natAbs ≤ H)
    (hcell : ∀ j z, (cfg.tapes.workTapes j) z ≠ none → z.natAbs < C)
    (hHC : H < C)
    (hq : (cfg.channels ()).queryBuffer.length ≤ Q)
    (ha_len : (cfg.channels ()).answer.length ≤ 1)
    (ha_pos : (cfg.channels ()).answerPos.natAbs ≤ H) :
    let next := nativeStep M A cfg
    (∀ j, (next.tapes.workTapePos j).natAbs ≤ H + 1) ∧
    (∀ j z, (next.tapes.workTapes j) z ≠ none → z.natAbs < C + 1) ∧
    (next.channels ()).queryBuffer.length ≤ Q + 1 ∧
    (next.channels ()).answer.length ≤ 1 ∧
    (next.channels ()).answerPos.natAbs ≤ H + 1 := by
  dsimp only [nativeStep]
  cases hs : cfg.tapes.state with
  | none =>
    exact ⟨fun j => (hpos j).trans (Nat.le_succ _),
      fun j z hz => (hcell j z hz).trans (Nat.lt_succ_self _),
      hq.trans (Nat.le_succ _), ha_len, ha_pos.trans (Nat.le_succ _)⟩
  | some q =>
    dsimp only
    cases M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols false with
    | step action symbol move =>
      refine ⟨fun j => ?_, fun j z hz => ?_, ?_, ha_len, ?_⟩
      · change ((action.apply cfg.tapes).workTapePos j).natAbs ≤ H + 1
        have hm := abs_le.mp (workTapePos_apply_le action cfg.tapes j)
        have hp := hpos j
        omega
      · change (action.apply cfg.tapes).workTapes j z ≠ none at hz
        simp only [Turing.Action.apply] at hz
        cases hw : (action.workTapes j).1 with
        | none =>
          simp only [hw] at hz
          exact (hcell j z hz).trans (Nat.lt_succ_self _)
        | some sym =>
          simp only [hw, Function.update_apply] at hz
          by_cases hzeq : z = cfg.tapes.workTapePos j
          · subst hzeq
            have hp := hpos j
            omega
          · simp only [hzeq, ↓reduceIte] at hz
            exact (hcell j z hz).trans (Nat.lt_succ_self _)
      · simp only [Config.step, List.length_append]
        have hl := (symbol ()).length_toList_le
        omega
      · cases hm : move () <;>
          simp only [Config.step, hm, SignType.cast] at ha_pos ⊢ <;>
          omega
    | query op next =>
      cases op
      refine ⟨fun j => (hpos j).trans (Nat.le_succ _),
        fun j z hz => (hcell j z hz).trans (Nat.lt_succ_self _), ?_, ?_, ?_⟩
      · simp only [Config.receive, Function.update_self, List.length_nil, Nat.zero_le]
      · simp only [Config.receive, Function.update_self, languageOracle, List.length_singleton,
          le_rfl]
      · simp only [Config.receive, Function.update_self, Int.natAbs_zero, Nat.zero_le]

private theorem boundedCfg_iterate_from_wordsCfg {k : ℕ} {State : Type} {x : List Bool}
    (M : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    {ws₀ : Fin k → List Bool} {out₀ : List Bool} {W : ℕ}
    (hW : ∀ j, (ws₀ j).length ≤ W)
    (cfg : Config k Bool State Unit x)
    (htapes : cfg.tapes = wordsCfg x (some M.initial) ws₀ out₀)
    (hch : CleanCh cfg) (s : ℕ) :
    BoundedCfg (W + s + 1) ((nativeStep M A)^[s] cfg) := by
  suffices ∀ s,
      (∀ j, (((nativeStep M A)^[s] cfg).tapes.workTapePos j).natAbs ≤ s) ∧
      (∀ j z, (((nativeStep M A)^[s] cfg).tapes.workTapes j) z ≠ none →
        z.natAbs < W + s + 1) ∧
      (((nativeStep M A)^[s] cfg).channels ()).queryBuffer.length ≤ s ∧
      (((nativeStep M A)^[s] cfg).channels ()).answer.length ≤ 1 ∧
      (((nativeStep M A)^[s] cfg).channels ()).answerPos.natAbs ≤ s by
    obtain ⟨hp, hc, hq, hal, hap⟩ := this s
    exact ⟨fun j => ⟨by have := hp j; omega, hc j⟩, by omega, hal, by omega⟩
  intro s
  induction s with
  | zero =>
    simp only [Function.iterate_zero, id_eq, hch.1, hch.2.2, List.length_nil, Int.natAbs_zero,
      le_refl, hch.2.1, and_self, and_true]
    refine ⟨fun j => by rw [htapes]; simp only [wordsCfg, Int.natAbs_zero, le_refl],
      fun j z hz => ?_⟩
    rw [htapes] at hz
    dsimp only [wordsCfg] at hz
    rw [ne_eq, tapeOfList_eq_none_iff, not_or] at hz
    have hw := hW j
    omega
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hp, hc, hq, hal, hap⟩ := boundedCfg_step M A ((nativeStep M A)^[s] cfg)
      ih.1 ih.2.1 (by omega) ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
    exact ⟨hp, fun j z hz => by have := hc j z hz; omega, hq, hal, hap⟩

private theorem boundedCfg_runsWords {k : ℕ} {State : Type} {x : List Bool}
    {ws₀ : Fin k → List Bool} {out₀ : List Bool} {time W : ℕ} {γ : Type}
    {prog : ProbOracleComp (fun _ : Unit × List Bool => List Bool) γ}
    {ws₁ : γ → Fin k → List Bool} {emit : γ → List Bool}
    (M : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (h : M.RunsWords x ws₀ out₀ time prog ws₁ emit)
    (hW : ∀ j, (ws₀ j).length ≤ W)
    (cfg : Config k Bool State Unit x)
    (htapes : cfg.tapes = wordsCfg x (some M.initial) ws₀ out₀)
    (hch : CleanCh cfg) (t : ℕ) :
    BoundedCfg (W + time + 1) ((nativeStep M A)^[t] cfg) := by
  rcases le_total t time with hle | hge
  · exact boundedCfg_mono (boundedCfg_iterate_from_wordsCfg M A hW cfg htapes hch t) (by omega)
  · obtain ⟨hhalt, -⟩ := runsWords_native_completed M A h cfg htapes hch.1
    have heq : (nativeStep M A)^[t] cfg = (nativeStep M A)^[time] cfg := by
      rw [show t = (t - time) + time by omega, Function.iterate_add_apply,
        iterate_nativeStep_of_halted M A _ hhalt]
    rw [heq]
    exact boundedCfg_iterate_from_wordsCfg M A hW cfg htapes hch time

private theorem nativeStep_seq_left {k : ℕ} {S₀ S₁ : Type} {x : List Bool}
    (first : MultiTapePTM k Bool S₀ Unit) (second : MultiTapePTM k Bool S₁ Unit)
    (A : Set (List Bool)) (cfg : Config k Bool S₀ Unit x) (hlive : cfg.tapes.state ≠ none) :
    nativeStep (first.seq second) A (Sequential.left second cfg) =
      Sequential.left second (nativeStep first A cfg) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hlive
  have hst : (Sequential.left second cfg).tapes.state = some (.inl q) := by
    simp only [Sequential.left, Cfg.mapState, hq, Option.elim_some]
  have hinp : (Sequential.left second cfg).tapes.inputSymbol = cfg.tapes.inputSymbol := rfl
  have hwork : (Sequential.left second cfg).tapes.workTapeSymbols = cfg.tapes.workTapeSymbols := rfl
  have hans : (Sequential.left second cfg).answerSymbols = cfg.answerSymbols := rfl
  unfold nativeStep
  rw [hst, hq, hinp, hwork, hans]
  dsimp only [MultiTapePTM.seq, MultiTapeMachine.seq, Functor.map]
  cases first.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols false with
  | step action symbol move =>
    simp only [Sequential.leftAction, Sequential.left, Config.step, Turing.Action.apply,
      Cfg.mapState]
  | query op next =>
    simp only [Sequential.leftAction, Sequential.left, Config.receive, Cfg.mapState,
      Option.elim_some]

private theorem nativeStep_seq_right {k : ℕ} {S₀ S₁ : Type} {x : List Bool}
    (first : MultiTapePTM k Bool S₀ Unit) (second : MultiTapePTM k Bool S₁ Unit)
    (A : Set (List Bool)) (cfg : Config k Bool S₁ Unit x) :
    nativeStep (first.seq second) A (Sequential.right cfg) =
      Sequential.right (nativeStep second A cfg) := by
  cases hq : cfg.tapes.state with
  | none =>
    have hst : (Sequential.right (State₀ := S₀) cfg).tapes.state = none := by
      simp only [Sequential.right, Cfg.mapState, hq, Option.map_none]
    simp only [nativeStep, hst, hq]
  | some q =>
    have hst : (Sequential.right (State₀ := S₀) cfg).tapes.state = some (.inr q) := by
      simp only [Sequential.right, Cfg.mapState, hq, Option.map_some]
    have hinp : (Sequential.right (State₀ := S₀) cfg).tapes.inputSymbol = cfg.tapes.inputSymbol :=
      rfl
    have hwork :
        (Sequential.right (State₀ := S₀) cfg).tapes.workTapeSymbols = cfg.tapes.workTapeSymbols :=
      rfl
    have hans : (Sequential.right (State₀ := S₀) cfg).answerSymbols = cfg.answerSymbols := rfl
    unfold nativeStep
    rw [hst, hq, hinp, hwork, hans]
    dsimp only [MultiTapePTM.seq, MultiTapeMachine.seq, Functor.map]
    cases second.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols false with
    | step action symbol move =>
      simp only [Sequential.rightAction, Sequential.right, Config.step, Turing.Action.apply,
        Cfg.mapState]
    | query op next =>
      simp only [Sequential.rightAction, Sequential.right, Config.receive, Cfg.mapState,
        Option.map_some]

private theorem iterate_nativeStep_seq_right {k : ℕ} {S₀ S₁ : Type} {x : List Bool}
    (first : MultiTapePTM k Bool S₀ Unit) (second : MultiTapePTM k Bool S₁ Unit)
    (A : Set (List Bool)) (cfg : Config k Bool S₁ Unit x) (t : ℕ) :
    (nativeStep (first.seq second) A)^[t] (Sequential.right cfg) =
      Sequential.right ((nativeStep second A)^[t] cfg) := by
  induction t generalizing cfg with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, nativeStep_seq_right, ih, ← Function.iterate_succ_apply]

private theorem iterate_nativeStep_seq_left_until {k : ℕ} {S₀ S₁ : Type} {x : List Bool}
    (first : MultiTapePTM k Bool S₀ Unit) (second : MultiTapePTM k Bool S₁ Unit)
    (A : Set (List Bool)) (cfg : Config k Bool S₀ Unit x) (b : ℕ)
    (hlive : ∀ j < b, ((nativeStep first A)^[j] cfg).tapes.state ≠ none) :
    (nativeStep (first.seq second) A)^[b] (Sequential.left second cfg) =
      Sequential.left second ((nativeStep first A)^[b] cfg) := by
  induction b generalizing cfg with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply, nativeStep_seq_left first second A cfg (hlive 0 (by omega)),
      ih (nativeStep first A cfg) (fun j hj => by
        simpa only [Function.iterate_succ_apply] using hlive (j + 1) (by omega)),
      ← Function.iterate_succ_apply]

private theorem nativeStep_seq_cases {k : ℕ} {S₀ S₁ : Type} {x : List Bool}
    (first : MultiTapePTM k Bool S₀ Unit) (second : MultiTapePTM k Bool S₁ Unit)
    (A : Set (List Bool)) (cfg : Config k Bool S₀ Unit x) (t : ℕ) :
    (∃ b, (nativeStep (first.seq second) A)^[t] (Sequential.left second cfg) =
      Sequential.left second ((nativeStep first A)^[b] cfg)) ∨
    (∃ b a, ((nativeStep first A)^[b] cfg).tapes.state = none ∧
      (nativeStep (first.seq second) A)^[t] (Sequential.left second cfg) =
        Sequential.right
          ((nativeStep second A)^[a]
            (Sequential.start second ((nativeStep first A)^[b] cfg)))) := by
  induction t generalizing cfg with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ t ih =>
    by_cases hhalt : cfg.tapes.state = none
    · refine Or.inr ⟨0, t + 1, hhalt, ?_⟩
      simp only [Function.iterate_zero, id_eq]
      rw [Sequential.left_halted second cfg hhalt]
      exact iterate_nativeStep_seq_right first second A _ (t + 1)
    · rw [Function.iterate_succ_apply, nativeStep_seq_left first second A cfg hhalt]
      rcases ih (nativeStep first A cfg) with ⟨b, hb⟩ | ⟨b, a, hh, ha⟩
      · exact Or.inl ⟨b + 1, by simpa only [Function.iterate_succ_apply] using hb⟩
      · exact Or.inr ⟨b + 1, a, by simpa only [Function.iterate_succ_apply] using hh,
          by simpa only [Function.iterate_succ_apply] using ha⟩

/-- Two-step machine that submits an empty query on channel `()` and halts without touching any
ordinary tape, recentering `(channels ()).answerPos` to `0` at phase boundaries so that answer-tape
displacement cannot accumulate across `2 ^ countBits(x)` rounds. -/
private def resetAnswerPTM (k : ℕ) : MultiTapePTM k Bool Bool Unit where
  initial := false
  tr
    | false, _, _, _, _ => .query () true
    | true, _, _, _, _ => .step (Turing.Action.idle none) (fun _ => none) (fun _ => 0)

private noncomputable abbrev withReset {k : ℕ} {State : Type}
    (M : MultiTapePTM k Bool State Unit) : MultiTapePTM k Bool (State ⊕ Bool) Unit :=
  M.seq (resetAnswerPTM k)

private theorem resetAnswerPTM_step_one {k : ℕ} {x : List Bool}
    (A : Set (List Bool)) (ws : Fin k → List Bool) (out : List Bool)
    (c : Config k Bool Bool Unit x)
    (hc : c.tapes = wordsCfg x (some false) ws out) :
    nativeStep (resetAnswerPTM k) A c =
      { tapes := wordsCfg x (some true) ws out
        channels := fun _ => ⟨[], languageOracle A ((), (c.channels ()).queryBuffer), 0⟩ } := by
  have hst : c.tapes.state = some false := by rw [hc]; rfl
  unfold nativeStep
  rw [hst]
  dsimp only [resetAnswerPTM, Config.receive]
  ext : 1
  · rw [hc]
    rfl
  · funext u
    cases u
    simp only [Function.update_self]

private theorem resetAnswerPTM_step_two {k : ℕ} {x : List Bool}
    (A : Set (List Bool)) (ws : Fin k → List Bool) (out : List Bool)
    (c : Config k Bool Bool Unit x)
    (hc : c.tapes = wordsCfg x (some false) ws out) :
    (nativeStep (resetAnswerPTM k) A)^[2] c =
      { tapes := wordsCfg x none ws out
        channels := fun _ => ⟨[], languageOracle A ((), (c.channels ()).queryBuffer), 0⟩ } := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, Function.iterate_one,
    resetAnswerPTM_step_one A ws out c hc]
  unfold nativeStep
  dsimp only [wordsCfg, resetAnswerPTM, Config.step]
  ext : 1
  · simp only [Turing.Action.idle, Turing.Action.apply, Option.toList, List.append_nil]
    rfl
  · funext u
    cases u
    simp only [Option.toList, List.append_nil, SignType.cast, add_zero]

private theorem withReset_completed {k : ℕ} {State : Type} {x : List Bool}
    {ws₀ : Fin k → List Bool} {out₀ : List Bool} {time : ℕ} {γ : Type}
    {prog : ProbOracleComp (fun _ : Unit × List Bool => List Bool) γ}
    {ws₁ : γ → Fin k → List Bool} {emit : γ → List Bool}
    (M : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (h : M.RunsWords x ws₀ out₀ time prog ws₁ emit)
    (cfg : Config k Bool (State ⊕ Bool) Unit x)
    (htapes : cfg.tapes = wordsCfg x (some (withReset M).initial) ws₀ out₀)
    (hch : CleanCh cfg) :
    ((nativeStep (withReset M) A)^[time + 2] cfg).tapes.state = none ∧
      ∃ a, (a, ()) ∈ (ProbOracleComp.runWith (statelessOracle A) prog ()).support ∧
        ((nativeStep (withReset M) A)^[time + 2] cfg).tapes =
          wordsCfg x none (ws₁ a) (out₀ ++ emit a) ∧
        CleanCh ((nativeStep (withReset M) A)^[time + 2] cfg) := by
  classical
  let cfg₀ : Config k Bool State Unit x :=
    { tapes := wordsCfg x (some M.initial) ws₀ out₀, channels := cfg.channels }
  have hcfg_eq : cfg = Sequential.left (resetAnswerPTM k) cfg₀ := by
    ext : 1
    · rw [htapes]
      rfl
    · rfl
  obtain ⟨hh_t, -⟩ := runsWords_native_completed M A h cfg₀ rfl hch.1
  have hex : ∃ b, ((nativeStep M A)^[b] cfg₀).tapes.state = none := ⟨time, hh_t⟩
  set b₀ := Nat.find hex
  have hb₀_halt : ((nativeStep M A)^[b₀] cfg₀).tapes.state = none := Nat.find_spec hex
  have hb₀_min : ∀ j < b₀, ((nativeStep M A)^[j] cfg₀).tapes.state ≠ none :=
    fun j hj => Nat.find_min hex hj
  have hb₀_le : b₀ ≤ time := Nat.find_min' hex hh_t
  obtain ⟨a, ha, htap_b₀, hq_b₀⟩ := runsWords_native_at_halt M A h cfg₀ rfl hch.1 hb₀_halt
  let c_start := Sequential.start (resetAnswerPTM k) ((nativeStep M A)^[b₀] cfg₀)
  have hc_start : c_start.tapes = wordsCfg x (some false) (ws₁ a) (out₀ ++ emit a) := by
    simp only [c_start, Sequential.start, htap_b₀, Cfg.withState, wordsCfg]
    rfl
  have hstep2 := resetAnswerPTM_step_two A (ws₁ a) (out₀ ++ emit a) c_start hc_start
  have hh2 : ((nativeStep (resetAnswerPTM k) A)^[2] c_start).tapes.state = none := by
    rw [hstep2]; rfl
  have hrem : (nativeStep (resetAnswerPTM k) A)^[time + 2 - b₀] c_start =
      (nativeStep (resetAnswerPTM k) A)^[2] c_start := by
    rw [show time + 2 - b₀ = (time - b₀) + 2 by omega, Function.iterate_add_apply,
      iterate_nativeStep_of_halted (resetAnswerPTM k) A _ hh2]
  have htot : (nativeStep (withReset M) A)^[time + 2] cfg =
      Sequential.right ((nativeStep (resetAnswerPTM k) A)^[2] c_start) := by
    rw [hcfg_eq, show time + 2 = (time + 2 - b₀) + b₀ by omega, Function.iterate_add_apply,
      iterate_nativeStep_seq_left_until M (resetAnswerPTM k) A cfg₀ b₀ hb₀_min,
      Sequential.left_halted _ _ hb₀_halt,
      iterate_nativeStep_seq_right M (resetAnswerPTM k) A _ _, hrem]
  rw [htot, hstep2]
  refine ⟨rfl, a, ha, ?_, rfl, ?_, rfl⟩
  · simp only [Sequential.right, Cfg.mapState, wordsCfg, Option.map_none]
  · simp only [Sequential.right, languageOracle, List.length_singleton, le_rfl]

private theorem withReset_at_halt {k : ℕ} {State : Type} {x : List Bool}
    {ws₀ : Fin k → List Bool} {out₀ : List Bool} {time : ℕ} {γ : Type}
    {prog : ProbOracleComp (fun _ : Unit × List Bool => List Bool) γ}
    {ws₁ : γ → Fin k → List Bool} {emit : γ → List Bool}
    (M : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (h : M.RunsWords x ws₀ out₀ time prog ws₁ emit)
    (cfg : Config k Bool (State ⊕ Bool) Unit x)
    (htapes : cfg.tapes = wordsCfg x (some (withReset M).initial) ws₀ out₀)
    (hch : CleanCh cfg)
    {b : ℕ} (hhalt : ((nativeStep (withReset M) A)^[b] cfg).tapes.state = none) :
    ∃ a, (a, ()) ∈ (ProbOracleComp.runWith (statelessOracle A) prog ()).support ∧
      ((nativeStep (withReset M) A)^[b] cfg).tapes =
        wordsCfg x none (ws₁ a) (out₀ ++ emit a) ∧
      CleanCh ((nativeStep (withReset M) A)^[b] cfg) := by
  obtain ⟨hhalt_t, a, ha, htap, hclean⟩ := withReset_completed M A h cfg htapes hch
  rcases le_total b (time + 2) with hle | hge
  · have heq : (nativeStep (withReset M) A)^[time + 2] cfg =
        (nativeStep (withReset M) A)^[b] cfg := by
      rw [show time + 2 = (time + 2 - b) + b by omega, Function.iterate_add_apply,
        iterate_nativeStep_of_halted (withReset M) A _ hhalt]
    rw [heq] at htap hclean
    exact ⟨a, ha, htap, hclean⟩
  · have heq : (nativeStep (withReset M) A)^[b] cfg =
        (nativeStep (withReset M) A)^[time + 2] cfg := by
      rw [show b = (b - (time + 2)) + (time + 2) by omega, Function.iterate_add_apply,
        iterate_nativeStep_of_halted (withReset M) A _ hhalt_t]
    rw [heq]
    exact ⟨a, ha, htap, hclean⟩

private theorem boundedCfg_withReset {k : ℕ} {State : Type} {x : List Bool}
    {ws₀ : Fin k → List Bool} {out₀ : List Bool} {time W : ℕ} {γ : Type}
    {prog : ProbOracleComp (fun _ : Unit × List Bool => List Bool) γ}
    {ws₁ : γ → Fin k → List Bool} {emit : γ → List Bool}
    (M : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (h : M.RunsWords x ws₀ out₀ time prog ws₁ emit)
    (hW : ∀ j, (ws₀ j).length ≤ W)
    (cfg : Config k Bool (State ⊕ Bool) Unit x)
    (htapes : cfg.tapes = wordsCfg x (some (withReset M).initial) ws₀ out₀)
    (hch : CleanCh cfg) (t : ℕ) :
    BoundedCfg (W + (time + 2) + 1) ((nativeStep (withReset M) A)^[t] cfg) := by
  let cfg₀ : Config k Bool State Unit x :=
    { tapes := wordsCfg x (some M.initial) ws₀ out₀, channels := cfg.channels }
  have hcfg_eq : cfg = Sequential.left (resetAnswerPTM k) cfg₀ := by
    ext : 1
    · rw [htapes]
      rfl
    · rfl
  rw [hcfg_eq]
  rcases nativeStep_seq_cases M (resetAnswerPTM k) A cfg₀ t with ⟨b, hb⟩ | ⟨b, a, hh, ha⟩
  · rw [hb]
    have hbnd := boundedCfg_runsWords M A h hW cfg₀ rfl hch b
    exact boundedCfg_mono ⟨hbnd.1, hbnd.2⟩ (by omega)
  · rw [ha]
    have hbnd_b := boundedCfg_runsWords M A h hW cfg₀ rfl hch b
    obtain ⟨a₀, -, htap_b, -⟩ := runsWords_native_at_halt M A h cfg₀ rfl hch.1 hh
    let c_start := Sequential.start (resetAnswerPTM k) ((nativeStep M A)^[b] cfg₀)
    have hc_start : c_start.tapes = wordsCfg x (some false) (ws₁ a₀) (out₀ ++ emit a₀) := by
      simp only [c_start, Sequential.start, htap_b, Cfg.withState, wordsCfg]
      rfl
    have hw_cells (j : Fin k) (z : ℤ) (hz : (tapeOfList (ws₁ a₀ j)) z ≠ none) :
        z.natAbs < W + time + 1 := by
      have hwt : (((nativeStep M A)^[b] cfg₀).tapes.workTapes j) z = tapeOfList (ws₁ a₀ j) z := by
        rw [htap_b]; rfl
      exact (hbnd_b.1 j).2 z (by rwa [hwt])
    have hpost_bnd (st : Option Bool) :
        BoundedCfg (W + (time + 2) + 1)
          (Sequential.right (State₀ := State)
            { tapes := wordsCfg x st (ws₁ a₀) (out₀ ++ emit a₀)
              channels := fun _ =>
                ⟨[], languageOracle A ((), (c_start.channels ()).queryBuffer), 0⟩ }) :=
      ⟨fun j =>
        ⟨by
          simp only [Sequential.right, Cfg.mapState, wordsCfg, Int.natAbs_zero]
          omega,
         fun z hz => (hw_cells j z hz).trans (by omega)⟩,
        by simp only [Sequential.right, List.length_nil, Nat.zero_le],
        by simp only [Sequential.right, languageOracle, List.length_singleton, le_rfl],
        by
          simp only [Sequential.right, Int.natAbs_zero]
          omega⟩
    rcases a with _ | _ | a'
    · exact boundedCfg_mono ⟨hbnd_b.1, hbnd_b.2⟩ (by omega)
    · rw [Function.iterate_one, resetAnswerPTM_step_one A _ _ c_start hc_start]
      exact hpost_bnd (some true)
    · have hstep2 := resetAnswerPTM_step_two A (ws₁ a₀) (out₀ ++ emit a₀) c_start hc_start
      have hh2 : ((nativeStep (resetAnswerPTM k) A)^[2] c_start).tapes.state = none := by
        rw [hstep2]; rfl
      have ha_eq : (nativeStep (resetAnswerPTM k) A)^[a' + 2] c_start =
          (nativeStep (resetAnswerPTM k) A)^[2] c_start := by
        rw [Function.iterate_add_apply, iterate_nativeStep_of_halted (resetAnswerPTM k) A _ hh2]
      rw [ha_eq, hstep2]
      exact hpost_bnd none

private theorem nativeStep_repeatUntilBlank_live {k : ℕ} {State : Type} {x : List Bool}
    (i : Fin k) (body : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (c : Config k Bool State Unit x) (hlive : c.tapes.state ≠ none) :
    nativeStep (repeatUntilBlank i body) A (RepeatUntilBlank.runConfig c) =
      RepeatUntilBlank.runConfig (nativeStep body A c) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hlive
  have hst : (RepeatUntilBlank.runConfig c).tapes.state = some (.inl q) := by
    simp only [RepeatUntilBlank.runConfig, Cfg.mapState, hq, handOver, Option.elim_some]
  have hinp : (RepeatUntilBlank.runConfig c).tapes.inputSymbol = c.tapes.inputSymbol := rfl
  have hwork : (RepeatUntilBlank.runConfig c).tapes.workTapeSymbols = c.tapes.workTapeSymbols := rfl
  have hans : (RepeatUntilBlank.runConfig c).answerSymbols = c.answerSymbols := rfl
  unfold nativeStep
  rw [hst, hq, hinp, hwork, hans]
  dsimp only [MultiTapeMachine.repeatUntilBlank, Functor.map]
  cases body.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols false with
  | step action symbol move =>
    simp only [Sequential.leftAction, RepeatUntilBlank.runConfig, Config.step,
      Turing.Action.apply, Cfg.mapState, handOver]
  | query op next =>
    simp only [Sequential.leftAction, RepeatUntilBlank.runConfig, Config.receive,
      Cfg.mapState, handOver, Option.elim_some]

private theorem iterate_nativeStep_repeatUntilBlank_until {k : ℕ} {State : Type} {x : List Bool}
    (i : Fin k) (body : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (c : Config k Bool State Unit x) (b : ℕ)
    (hlive : ∀ j < b, ((nativeStep body A)^[j] c).tapes.state ≠ none) :
    (nativeStep (repeatUntilBlank i body) A)^[b] (RepeatUntilBlank.runConfig c) =
      RepeatUntilBlank.runConfig ((nativeStep body A)^[b] c) := by
  induction b generalizing c with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply,
      nativeStep_repeatUntilBlank_live i body A c (hlive 0 (by omega)),
      ih (nativeStep body A c) (fun j hj => by
        simpa only [Function.iterate_succ_apply] using hlive (j + 1) (by omega)),
      ← Function.iterate_succ_apply]

private theorem nativeStep_repeatUntilBlank_cases {k : ℕ} {State : Type} {x : List Bool}
    (i : Fin k) (body : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (c : Config k Bool State Unit x) (t : ℕ) :
    (∃ b, (nativeStep (repeatUntilBlank i body) A)^[t] (RepeatUntilBlank.runConfig c) =
      RepeatUntilBlank.runConfig ((nativeStep body A)^[b] c)) ∨
    (∃ b a, ((nativeStep body A)^[b] c).tapes.state = none ∧
      (nativeStep (repeatUntilBlank i body) A)^[t] (RepeatUntilBlank.runConfig c) =
        (nativeStep (repeatUntilBlank i body) A)^[a]
          (nativeStep (repeatUntilBlank i body) A
            (RepeatUntilBlank.runConfig ((nativeStep body A)^[b] c)))) := by
  induction t generalizing c with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ t ih =>
    by_cases hhalt : c.tapes.state = none
    · exact Or.inr ⟨0, t, hhalt, rfl⟩
    · rw [Function.iterate_succ_apply, nativeStep_repeatUntilBlank_live i body A c hhalt]
      rcases ih (nativeStep body A c) with ⟨b, hb⟩ | ⟨b, a, hh, ha⟩
      · exact Or.inl ⟨b + 1, by simpa only [Function.iterate_succ_apply] using hb⟩
      · exact Or.inr ⟨b + 1, a, by simpa only [Function.iterate_succ_apply] using hh,
          by simpa only [Function.iterate_succ_apply] using ha⟩

private theorem nativeStep_check_nil {k : ℕ} {State : Type} {x : List Bool}
    (i : Fin k) (body : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (ws : Fin k → List Bool) (out₀ : List Bool) (hi : ws i = [])
    (c : Config k Bool (State ⊕ Unit) Unit x)
    (hc : c.tapes = wordsCfg x (some (.inr ())) ws out₀) :
    nativeStep (repeatUntilBlank i body) A c =
      { c with tapes := wordsCfg x none ws out₀ } := by
  have hsym : c.tapes.workTapeSymbols i = none := by
    simp only [hc, Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero, hi, List.head?_nil]
  have hst : c.tapes.state = some (.inr ()) := by rw [hc]; rfl
  unfold nativeStep
  rw [hst]
  dsimp only [MultiTapeMachine.repeatUntilBlank, RepeatUntilBlank.checkAction, Pure.pure,
    ReaderT.pure]
  rw [hsym]
  dsimp only [Option.map, Config.step, Option.toList]
  ext : 1
  · rw [hc]
    simp only [Turing.Action.idle, Turing.Action.apply, wordsCfg, Option.toList, List.append_nil]
    rfl
  · funext op
    ext <;> simp

private theorem nativeStep_check_ne_nil {k : ℕ} {State : Type} {x : List Bool}
    (i : Fin k) (body : MultiTapePTM k Bool State Unit) (A : Set (List Bool))
    (ws : Fin k → List Bool) (out₀ : List Bool) (hi : ws i ≠ [])
    (c : Config k Bool (State ⊕ Unit) Unit x)
    (hc : c.tapes = wordsCfg x (some (.inr ())) ws out₀) :
    nativeStep (MultiTapeMachine.repeatUntilBlank i body) A c =
      RepeatUntilBlank.runConfig { c with tapes := wordsCfg x (some body.initial) ws out₀ } := by
  obtain ⟨b, _, hb⟩ := List.exists_cons_of_ne_nil hi
  have hsym : c.tapes.workTapeSymbols i = some b := by
    simp only [hc, Cfg.workTapeSymbols, wordsCfg, tapeOfList_zero, hb, List.head?_cons]
  have hst : c.tapes.state = some (.inr ()) := by rw [hc]; rfl
  unfold nativeStep
  rw [hst]
  dsimp only [MultiTapeMachine.repeatUntilBlank, RepeatUntilBlank.checkAction, Pure.pure,
    ReaderT.pure]
  rw [hsym]
  dsimp only [Option.map, Config.step, Option.toList, RepeatUntilBlank.runConfig]
  ext : 1
  · rw [hc]
    simp only [Turing.Action.idle, Turing.Action.apply, wordsCfg, Option.toList, List.append_nil,
      Cfg.mapState, handOver, Option.elim_some]
    rfl
  · funext op
    ext <;> simp

/-- Tagging `(Bool ⊕ (ℕ × σ))` as raw words: `.inl b` becomes `[b]` (`encBool b`, length `1`), and
`.inr (c, s)` becomes `true :: true :: encProd encNat stateEnc (c, s)` (length `≥ 3`). -/
private def loopWordEnc {σ : Type} (stateEnc : σ ↪ List Bool) : (Bool ⊕ (ℕ × σ)) ↪ List Bool where
  toFun
    | .inl b => [b]
    | .inr p => true :: true :: encProd encNat stateEnc p
  inj' := by
    rintro (b₁ | p₁) (b₂ | p₂) h
    · exact congrArg Sum.inl (List.singleton_inj.mp h)
    · exfalso
      have hl := congrArg List.length h
      simp only [List.length_cons, List.length_nil] at hl
      omega
    · exfalso
      have hl := congrArg List.length h
      simp only [List.length_cons, List.length_nil] at hl
      omega
    · exact congrArg Sum.inr ((encProd encNat stateEnc).injective (by simpa using h))

@[simp]
private theorem loopWordEnc_inl {σ : Type} (stateEnc : σ ↪ List Bool) (b : Bool) :
    loopWordEnc stateEnc (.inl b) = [b] := rfl

@[simp]
private theorem loopWordEnc_inr {σ : Type} (stateEnc : σ ↪ List Bool) (p : ℕ × σ) :
    loopWordEnc stateEnc (.inr p) = true :: true :: encProd encNat stateEnc p := rfl

end PolySpaceOracleLoop

/-- **Binary-counter oracle loop in `ComputableInPolySpaceWithOracle`.** Iterating a strict
polynomial-time oracle step `2 ^ countBits(x)` times on a typed state `σ` (`[Inhabited σ]`), while
keeping every reachable deterministic state's encoding polynomially bounded in `|x|`, computes
`finish(finalState)` in `ComputableInPolySpaceWithOracle A`. -/
theorem computableInPolySpaceWithOracle_of_binary_iterate {σ : Type} [Inhabited σ]
    (A : Set (List Bool)) (stateEnc : σ ↪ List Bool)
    {countBits : List Bool → ℕ} {initial : List Bool → σ}
    {step : σ → WordQueryComp Unit σ} {finish : σ → Bool}
    (hcount : ComputableInPolyTime countBits encBits encUnary)
    (hinit : ComputableInPolyTime initial encBits stateEnc)
    (hstep : IsOraclePPTOn stateEnc stateEnc
      (fun s => OracleComp.interpret ProbOracleComp.query (step s)))
    (hfin : ComputableInPolyTime finish stateEnc encBool)
    {size : List Bool → ℕ} (hsize : PolyBounded List.length size)
    (hbound : ∀ x i, i ≤ 2 ^ countBits x →
      (stateEnc (((fun s => OracleComp.interpret (m := Id) (languageOracle A) (step s))^[i])
        (initial x))).length ≤ size x) :
    ComputableInPolySpaceWithOracle A
      (fun x => finish (((fun s => OracleComp.interpret (m := Id) (languageOracle A)
        (step s))^[2 ^ countBits x]) (initial x)))
      encBits encBool := by
  classical
  open PolySpaceOracleLoop MultiTapeMachine MultiTapePTM in
  open MultiTapeTM.IterateWhile (curTape nextTape words words_cur words_next) in
  have hstep_tidy := hstep.oraclePhase
  obtain ⟨cS, dS, hstep_len⟩ := hstep_tidy.length_le
  let wEnc := loopWordEnc stateEnc
  have hisEmptyDrop1 : ComputableInPolyTime
      (fun w : List Bool => (w.drop 1).isEmpty) encBits encBool := by
    have hd : ComputableInPolyTime (fun w : List Bool => w.drop 1) encBits encBits :=
      ComputableInPolyTime.bitsDropWithInput .id' (.const 1)
    refine cptime_congr (ComputableInPolyTime.decide_eq' hd (.const [])) fun w => ?_
    cases w with
    | nil => rfl
    | cons _ tl => cases tl <;> rfl
  have htag_isLeft : ComputableInPolyTime
      (fun v : Bool ⊕ (ℕ × σ) => decide (v.isLeft)) wEnc encBool := by
    refine cptime_congr (hisEmptyDrop1.comp (ComputableInPolyTime.of_eq (f := wEnc)
      (encOut := encBits) fun _ => rfl)) fun v => ?_
    cases v <;> rfl
  have hextractPair : ComputableInPolyTime
      (fun v : Bool ⊕ (ℕ × σ) => match v with | .inl _ => (0, default) | .inr p => p)
      wEnc (encProd encNat stateEnc) := by
    have hdrop2 : ComputableInPolyTime (fun w : List Bool => w.drop 2) encBits encBits :=
      ComputableInPolyTime.bitsDropWithInput .id' (.const 2)
    have hdef : ComputableInPolyTime
        (fun _ : List Bool => encProd encNat stateEnc (0, default)) encBits encBits := .const _
    have hraw := ComputableInPolyTime.ite hisEmptyDrop1 hdef hdrop2
    refine (hraw.comp ((ComputableInPolyTime.id' (encIn := wEnc)).of_enc_eq
      (encD := encBits) fun _ => rfl)).of_enc_eq (encD := encProd encNat stateEnc) fun v => ?_
    cases v <;> rfl
  let pairBody (p : ℕ × σ) : WordOracleComp Unit (List Bool) :=
    if p.1 = 0 then
      pure [finish p.2]
    else
      (fun next => wEnc (.inr (p.1 - 1, next))) <$>
        OracleComp.interpret ProbOracleComp.query (step p.2)
  have hpair_zero : ComputableInPolyTime (fun p : ℕ × σ => decide (p.1 = 0))
      (encProd encNat stateEnc) encBool :=
    ComputableInPolyTime.decide_eq' (.fst encNat stateEnc) (.const 0)
  have hfin_singleton : ComputableInPolyTime (fun p : ℕ × σ => [finish p.2])
      (encProd encNat stateEnc) encBits :=
    (ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits) (f := encBool)
      fun _ => rfl).comp (hfin.comp (.snd encNat stateEnc))
  have hpack_inr : ComputableInPolyTime
      (fun q : (ℕ × σ) × σ => wEnc (.inr (q.1.1 - 1, q.2)))
      (encProd (encProd encNat stateEnc) stateEnc) encBits := by
    have hsub1 : ComputableInPolyTime (fun q : (ℕ × σ) × σ => q.1.1 - 1)
        (encProd (encProd encNat stateEnc) stateEnc) encNat :=
      ComputableInPolyTime.binary_sub.comp
        (((ComputableInPolyTime.fst encNat stateEnc).comp (.fst _ _)).prod (.const 1))
    have hpair_out : ComputableInPolyTime
        (fun q : (ℕ × σ) × σ => encProd encNat stateEnc (q.1.1 - 1, q.2))
        (encProd (encProd encNat stateEnc) stateEnc) encBits :=
      (ComputableInPolyTime.of_eq (encIn := encProd encNat stateEnc) (encOut := encBits)
        (f := encProd encNat stateEnc) fun _ => rfl).comp (hsub1.prod (.snd _ _))
    exact ComputableInPolyTime.bitsAppend (.const [true, true]) hpair_out
  have hpairBody : Internal.Oracle.IsTidyOraclePPTOn (encProd encNat stateEnc) encBits pairBody :=
    Internal.Oracle.IsTidyOraclePPTOn.ite (condition := fun p : ℕ × σ => p.1 = 0)
      hpair_zero
      (Internal.Oracle.IsTidyOraclePPTOn.of_computableInPolyTime hfin_singleton)
      ((hstep_tidy.preprocess (.snd encNat stateEnc)).map_with hpack_inr)
  let fullBody (v : Bool ⊕ (ℕ × σ)) : WordOracleComp Unit (List Bool) :=
    if v.isLeft then
      pure []
    else
      pairBody (match v with | .inl _ => (0, default) | .inr p => p)
  have hfullBody : Internal.Oracle.IsTidyOraclePPTOn wEnc encBits fullBody :=
    Internal.Oracle.IsTidyOraclePPTOn.ite (condition := fun v => v.isLeft = true) htag_isLeft
      (Internal.Oracle.IsTidyOraclePPTOn.of_computableInPolyTime (.const []))
      (hpairBody.preprocess hextractPair)
  obtain ⟨_, kB, BodyState, hfinB, bodyTM, cB, dB, hbodyTM⟩ := hfullBody
  let startWord (x : List Bool) : List Bool := wEnc (.inr (2 ^ countBits x, initial x))
  have hstart_pt : ComputableInPolyTime startWord encBits encBits := by
    have hpow : ComputableInPolyTime (fun x : List Bool => 2 ^ countBits x) encBits encNat :=
      ComputableInPolyTime.binary_two_pow.comp hcount
    have hp : ComputableInPolyTime
        (fun x : List Bool => encProd encNat stateEnc (2 ^ countBits x, initial x))
        encBits encBits :=
      (ComputableInPolyTime.of_eq (encIn := encProd encNat stateEnc) (encOut := encBits)
        (f := encProd encNat stateEnc) fun _ => rfl).comp (hpow.prod hinit)
    exact ComputableInPolyTime.bitsAppend (.const [true, true]) hp
  obtain ⟨_, kp, PrepState, hfinP, prepTM, cp, dp, hprepTM⟩ :=
    Internal.Oracle.IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Unit) hstart_pt
  let K := max kp kB
  let prepExt := prepTM.extendTapes (Fin.castLEEmb (le_max_left kp kB))
  let bodyExt := bodyTM.extendTapes (Fin.castLEEmb (le_max_right kp kB))
  let firstM₀ := prepExt.outputToWord.extendTapes (Fin.castAddEmb 2)
  let firstM := withReset firstM₀
  let roundM₀ :=
    (ofDeterministic (MultiTapeTM.IterateWhile.prepareRound (k := K) true)).seq
      (bodyExt.onWords true)
  let roundM := withReset roundM₀
  let loopM := MultiTapeMachine.repeatUntilBlank (nextTape K) roundM
  let lastM : MultiTapePTM (K + 1 + 2) Bool _ Unit :=
    ofDeterministic (MultiTapeTM.emitWord (MultiTapeTM.IterateWhile.emitEmb K) true)
  let M_all := firstM.seq (loopM.seq lastM)
  let L_any (x : List Bool) : ℕ :=
    2 * (countBits x + 1) + cS * (size x + 1) ^ dS + size x + 5
  have hL_poly : PolyBounded List.length L_any := by
    have hc_poly := hcount.polyBounded
    have hs_out := (PolyBounded.of_forall_le cS dS fun _ => le_rfl).comp hsize
    dsimp only [L_any]
    exact ((((PolyBounded.const 2).mul (hc_poly.add (.const 1))).add hs_out).add hsize).add
      (.const 5)
  let tp (x : List Bool) : ℕ := cp * (x.length + 1) ^ dp
  let tBody (x : List Bool) : ℕ := cB * (L_any x + 1) ^ dB
  let tFirst₀ (x : List Bool) : ℕ := tp x + (L_any x + 2)
  let tRound₀ (x : List Bool) : ℕ := 3 * L_any x + 6 * L_any x + 16 + (tBody x + L_any x + 6)
  let tLast (x : List Bool) : ℕ := 5 * L_any x + 11
  let R_bound (x : List Bool) : ℕ :=
    L_any x + ((tFirst₀ x + 2) + (tRound₀ x + 2) + tLast x) + 1
  have hS_poly : PolyBounded List.length (fun x => 4 * R_bound x + 1) := by
    have htp : PolyBounded List.length tp := PolyBounded.of_forall_le cp dp fun _ => le_rfl
    have htBody : PolyBounded List.length tBody :=
      (PolyBounded.of_forall_le cB dB fun _ => le_rfl).comp hL_poly
    have htFirst₀ : PolyBounded List.length tFirst₀ := htp.add (hL_poly.add (.const 2))
    have htRound₀ : PolyBounded List.length tRound₀ :=
      ((((PolyBounded.const 3).mul hL_poly).add ((PolyBounded.const 6).mul hL_poly)).add
        (.const 16)).add ((htBody.add hL_poly).add (.const 6))
    have htLast : PolyBounded List.length tLast :=
      ((PolyBounded.const 5).mul hL_poly).add (.const 11)
    have hR : PolyBounded List.length R_bound :=
      (hL_poly.add (((htFirst₀.add (.const 2)).add (htRound₀.add (.const 2))).add htLast)).add
        (.const 1)
    exact ((PolyBounded.const 4).mul hR).add (.const 1)
  refine ⟨K + 1 + 2, _, inferInstance, M_all, fun x => 4 * R_bound x + 1, hS_poly, fun x => ?_⟩
  let detStep (s : σ) : σ := OracleComp.interpret (m := Id) (languageOracle A) (step s)
  let r := 2 ^ countBits x
  have hcnt_size (m : ℕ) (hm : m ≤ r) : (encNat m).length ≤ countBits x + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    refine Nat.size_le.mpr ?_
    exact lt_of_le_of_lt hm (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _))
  have hw_len (n : ℕ) (hn : n ≤ r) :
      (wEnc (.inr (r - n, detStep^[n] (initial x)))).length ≤ L_any x := by
    have h1 := hcnt_size (r - n) (Nat.sub_le _ _)
    have h2 : (stateEnc (detStep^[n] (initial x))).length ≤ size x := hbound x n hn
    dsimp only [wEnc, L_any]
    simp only [loopWordEnc_inr, List.length_cons, length_encProd]
    omega
  have hstart_len : (startWord x).length ≤ L_any x := by
    simpa only [startWord, Nat.sub_zero, Function.iterate_zero, id_eq] using
      hw_len 0 (Nat.zero_le r)
  have hfirst_rw : firstM₀.RunsWords x (fun _ => []) [] (tFirst₀ x) (pure ())
      (fun _ => words (k := K) [] (startWord x)) (fun _ => []) := by
    have hp0 : prepExt.ComputesTidily x (tp x) (pure (startWord x)) := by
      simpa only [encBits, Function.Embedding.coe_refl, id_eq, map_pure, Function.comp_apply] using
        (hprepTM x).extendTapes (Fin.castLEEmb (le_max_left kp kB))
    have hhl : ∀ (OS : Type) (ora : Unit × List Bool → StateT OS PMF (List Bool))
        (s : OS) (w : List Bool) (s' : OS),
        (w, s') ∈ (ProbOracleComp.runWith ora (pure (startWord x)) s).support →
        w.length ≤ L_any x := by
      intro _ _ _ w _ hw
      simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw
      exact hw.1 ▸ hstart_len
    have hp1 := (hp0.outputToWord_of_le hhl []).extendTapes
      (ws₀ := fun _ => []) (Fin.castAddEmb 2)
    have hws_eq (a : List Bool) :
        (fun l : Fin (K + 1 + 2) =>
          (MultiTapeTM.partialInv (Fin.castAddEmb 2) l).elim ([] : List Bool)
            (Function.update (fun _ : Fin (K + 1) => []) (Fin.last K) a)) =
        words (k := K) [] a := by
      funext idx
      by_cases hlt : idx.val < K + 1
      · let j : Fin (K + 1) := ⟨idx.val, hlt⟩
        have hj : Fin.castAddEmb 2 j = idx := Fin.ext rfl
        rw [← hj, MultiTapeTM.partialInv_embed]
        simp only [Option.elim_some, words, nextTape, curTape, Function.update_apply, Fin.ext_iff,
          Fin.val_castAdd, Fin.val_last, Fin.val_natAdd]
        by_cases hK : j.val = K <;> simp [hK]
      · rw [MultiTapeTM.partialInv_eq_none (Fin.castAddEmb 2)
          (fun ⟨j, hj⟩ => absurd (hj ▸ j.isLt) hlt)]
        simp only [Option.elim_none, words, nextTape, curTape, Function.update_apply, Fin.ext_iff,
          Fin.val_castAdd, Fin.val_last, Fin.val_natAdd]
        split_ifs with h1 h2 <;> try rfl
        exfalso; exact hlt (by omega)
    dsimp only [K] at hws_eq
    rw [funext hws_eq] at hp1
    have hp2 : firstM₀.RunsWords x (fun _ => []) [] (tFirst₀ x)
        ((fun _ : Unit => startWord x) <$> pure ())
        (fun a => words (k := K) [] a) (fun _ => []) := by
      simpa only [map_pure] using hp1
    exact hp2.of_mapped_program (fun _ : Unit => startWord x)
  let finalBit : Bool := finish (detStep^[r] (initial x))
  let valAt (n : ℕ) : Bool ⊕ (ℕ × σ) :=
    if n ≤ r then .inr (r - n, detStep^[n] (initial x)) else .inl finalBit
  let wordAt (n : ℕ) : List Bool := wEnc (valAt n)
  let prevAt (n : ℕ) : List Bool := if n = 0 then [] else wordAt (n - 1)
  have hwordAt_len (n : ℕ) : (wordAt n).length ≤ L_any x := by
    dsimp only [wordAt, valAt]
    split_ifs with hle
    · exact hw_len n hle
    · dsimp only [wEnc, L_any]
      simp only [loopWordEnc_inl, List.length_cons, List.length_nil]
      omega
  have hprevAt_len (n : ℕ) : (prevAt n).length ≤ L_any x := by
    dsimp only [prevAt]
    split_ifs
    · exact Nat.zero_le _
    · exact hwordAt_len (n - 1)
  have hwords_len (u v : List Bool) (hu : u.length ≤ L_any x) (hv : v.length ≤ L_any x)
      (j : Fin (K + 1 + 2)) : (words (k := K) u v j).length ≤ L_any x := by
    simp only [words, Function.update_apply]
    split_ifs <;> simp [hu, hv]
  have hround_n (n : ℕ) (hn : n ≤ r + 1) :
      roundM₀.RunsWords x (words (prevAt n) (wordAt n)) [] (tRound₀ x)
        (fullBody (valAt n)) (fun w' => words (wordAt n) w') (fun _ => []) := by
    have htm0 := (hbodyTM (valAt n)).extendTapes (Fin.castLEEmb (le_max_right kp kB))
    have htm : bodyExt.ComputesTidily (wordAt n) (tBody x) (fullBody (valAt n)) := by
      refine (htm0.mono ?_).congr fun _ _ _ => by
        simp only [encBits, Function.Embedding.coe_refl, id_map]
      exact Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (Nat.add_le_add_right (hwordAt_len n) 1) dB)
    have hl : ∀ (OS : Type) (ora : Unit × List Bool → StateT OS PMF (List Bool))
        (s : OS) (w' : List Bool) (s' : OS),
        (w', s') ∈ (ProbOracleComp.runWith ora (fullBody (valAt n)) s).support →
        w'.length ≤ L_any x := by
      intro OS ora s w' s' hw'
      by_cases hle : n ≤ r
      · have hval : valAt n = .inr (r - n, detStep^[n] (initial x)) := by
          simp only [valAt, hle, ↓reduceIte]
        rw [hval] at hw'
        dsimp only [fullBody, pairBody, Sum.isLeft] at hw'
        simp only [Bool.false_eq_true, ↓reduceIte] at hw'
        split_ifs at hw' with hrn
        · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw'
          rw [hw'.1, List.length_singleton]
          dsimp only [L_any]; omega
        · simp only [ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hw'
          obtain ⟨⟨nxt, st₁⟩, hnxt, heq⟩ := hw'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hnxt_len := hstep_len (detStep^[n] (initial x)) OS ora s st₁ nxt hnxt
          have hs_len : (stateEnc (detStep^[n] (initial x))).length ≤ size x := hbound x n hle
          have h1 := hcnt_size (r - n - 1) ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
          have hpow_le : cS * ((stateEnc (detStep^[n] (initial x))).length + 1) ^ dS ≤
              cS * (size x + 1) ^ dS :=
            Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (Nat.add_le_add_right hs_len 1) dS)
          dsimp only [wEnc, L_any]
          simp only [loopWordEnc_inr, List.length_cons, length_encProd]
          omega
      · have hval : valAt n = .inl finalBit := by
          simp only [valAt, hle, ↓reduceIte]
        rw [hval] at hw'
        dsimp only [fullBody, Sum.isLeft] at hw'
        simp only [↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hw'
        rw [hw'.1, List.length_nil]
        exact Nat.zero_le _
    have h₁ := RunsWords.of_transformsTapes (Operation := Unit) (x := x) (out₀ := [])
      (MultiTapeTM.IterateWhile.transformsTapes_prepareRound (k := K) true (prevAt n) (wordAt n))
      rfl (ws' := words (wordAt n) []) (emitted := []) (fun _ _ hQ => hQ)
    have h₂ : (bodyExt.onWords true).RunsWords x (words (wordAt n) []) ([] ++ [])
        (tBody x + L_any x + 6) (fullBody (valAt n))
        (fun w' => words (wordAt n) w') (fun _ => []) := by
      rw [MultiTapeTM.IterateWhile.words_nil_next]
      exact htm.onWords_of_le true hl []
    have hrw : roundM₀.RunsWords x (words (prevAt n) (wordAt n)) []
        (3 * (prevAt n).length + 6 * (wordAt n).length + 16 + (tBody x + L_any x + 6))
        (fullBody (valAt n)) (fun w' => words (wordAt n) w') (fun _ => []) :=
      h₁.seq_pure_left h₂
    refine hrw.mono ?_
    have hp := hprevAt_len n
    have hv := hwordAt_len n
    dsimp only [tRound₀]
    omega
  have hfullBody_det (n : ℕ) (hn : n < r + 1) :
      ProbOracleComp.runWith (statelessOracle A) (fullBody (valAt n)) () =
        PMF.pure (wordAt (n + 1), ()) := by
    have hle : n ≤ r := Nat.le_of_lt_succ hn
    have hval : valAt n = .inr (r - n, detStep^[n] (initial x)) := by
      simp only [valAt, hle, ↓reduceIte]
    rw [hval]
    dsimp only [fullBody, pairBody, Sum.isLeft]
    by_cases hrn : r - n = 0
    · have hnr : n = r := by omega
      subst hnr
      have hgt : ¬(r + 1 ≤ r) := by omega
      have hval1 : valAt (r + 1) = .inl finalBit := by
        simp only [valAt, hgt, ↓reduceIte]
      simp only [Bool.false_eq_true, Nat.sub_self, ↓reduceIte, ProbOracleComp.runWith_pure,
        wordAt, hval1]
      rfl
    · have hle' : n + 1 ≤ r := by omega
      have hval1 : valAt (n + 1) = .inr (r - (n + 1), detStep^[n + 1] (initial x)) := by
        simp only [valAt, hle', ↓reduceIte]
      simp only [Bool.false_eq_true, hrn, ↓reduceIte, ProbOracleComp.runWith_map,
        runWith_statelessOracle_interpret, PMF.pure_map, wordAt, hval1]
      have hsub : r - n - 1 = r - (n + 1) := by omega
      have hit : detStep (detStep^[n] (initial x)) = detStep^[n + 1] (initial x) :=
        (Function.iterate_succ_apply' detStep n (initial x)).symm
      change PMF.pure (wEnc (.inr (r - n - 1, detStep (detStep^[n] (initial x)))), ()) = _
      rw [hsub, hit]
  have hfullBody_end :
      ProbOracleComp.runWith (statelessOracle A) (fullBody (valAt (r + 1))) () =
        PMF.pure ([], ()) := by
    have hgt : ¬(r + 1 ≤ r) := by omega
    have hval : valAt (r + 1) = .inl finalBit := by
      simp only [valAt, hgt, ↓reduceIte]
    rw [hval]
    dsimp only [fullBody, Sum.isLeft]
    simp only [↓reduceIte, ProbOracleComp.runWith_pure]
  have hlast_rw : lastM.RunsWords x (words (wordAt (r + 1)) []) [] (tLast x) (pure ())
      (fun _ => words (k := K) [finalBit] []) (fun _ => [finalBit]) := by
    have hw_end : wordAt (r + 1) = [finalBit] := by
      have hgt : ¬(r + 1 ≤ r) := by omega
      have hval : valAt (r + 1) = .inl finalBit := by
        simp only [valAt, hgt, ↓reduceIte]
      dsimp only [wordAt]
      rw [hval]
      rfl
    rw [hw_end]
    have hpre_emit :
        words (k := K) [finalBit] [] (MultiTapeTM.IterateWhile.emitEmb K 0) = [finalBit] ∧
          words (k := K) [finalBit] [] (MultiTapeTM.IterateWhile.emitEmb K 1) = [] := by
      simp only [MultiTapeTM.IterateWhile.emitEmb_zero, MultiTapeTM.IterateWhile.emitEmb_one,
        words_cur, MultiTapeTM.IterateWhile.words_flag, and_self]
    refine (RunsWords.of_transformsTapes (Operation := Unit) (x := x) (out₀ := [])
      (MultiTapeTM.transformsTapes_emitWord (MultiTapeTM.IterateWhile.emitEmb K) true [finalBit])
      hpre_emit (ws' := words [finalBit] []) (emitted := [finalBit]) (fun _ _ h => h)).mono ?_
    simp only [List.length_singleton]
    dsimp only [tLast]
    omega
  have hloop_props :
      ∀ m n (cfg : Config (K + 1 + 2) Bool _ Unit x),
        n + m = r + 1 →
        cfg.tapes = wordsCfg x (some roundM.initial) (words (prevAt n) (wordAt n)) [] →
        CleanCh cfg →
        (∃ T_l,
          ((nativeStep loopM A)^[T_l] (RepeatUntilBlank.runConfig cfg)).tapes =
            wordsCfg x none (words (wordAt (r + 1)) []) [] ∧
          CleanCh ((nativeStep loopM A)^[T_l] (RepeatUntilBlank.runConfig cfg))) ∧
        ∀ st, BoundedCfg (L_any x + (tRound₀ x + 2) + 1)
          ((nativeStep loopM A)^[st] (RepeatUntilBlank.runConfig cfg)) := by
    intro m
    induction m with
    | zero =>
      intro n cfg hnm hcfg hch
      have hnr : n = r + 1 := by omega
      subst hnr
      have hrw := hround_n (r + 1) le_rfl
      obtain ⟨hh_t, -⟩ := withReset_completed roundM₀ A hrw cfg hcfg hch
      let hexHalt : ∃ b, ((nativeStep roundM A)^[b] cfg).tapes.state = none :=
        ⟨tRound₀ x + 2, hh_t⟩
      set b₀ := Nat.find hexHalt
      have hb₀_halt : ((nativeStep roundM A)^[b₀] cfg).tapes.state = none := Nat.find_spec hexHalt
      have hb₀_min : ∀ j < b₀, ((nativeStep roundM A)^[j] cfg).tapes.state ≠ none :=
        fun j hj => Nat.find_min hexHalt hj
      obtain ⟨w', hw'_mem, htap_b₀, hch_b₀⟩ :=
        withReset_at_halt roundM₀ A hrw cfg hcfg hch hb₀_halt
      rw [hfullBody_end, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw'_mem
      obtain ⟨rfl, -⟩ := hw'_mem
      rw [List.append_nil] at htap_b₀
      constructor
      · refine ⟨b₀ + 1, ?_⟩
        rw [Function.iterate_succ_apply',
          iterate_nativeStep_repeatUntilBlank_until (nextTape K) roundM A cfg b₀ hb₀_min]
        have hchk : (RepeatUntilBlank.runConfig ((nativeStep roundM A)^[b₀] cfg)).tapes =
            wordsCfg x (some (.inr ())) (words (wordAt (r + 1)) []) [] := by
          simp only [RepeatUntilBlank.runConfig, roundM, htap_b₀, mapState_wordsCfg, handOver_none]
        rw [nativeStep_check_nil (nextTape K) roundM A _ [] (words_next _ _) _ hchk]
        exact ⟨rfl, hch_b₀⟩
      · intro st
        rcases nativeStep_repeatUntilBlank_cases (nextTape K) roundM A cfg st with
          ⟨b, hb⟩ | ⟨b, a, hh, ha⟩
        · rw [hb]
          have hbnd := boundedCfg_withReset roundM₀ A hrw
            (hwords_len _ _ (hprevAt_len _) (hwordAt_len _)) cfg hcfg hch b
          exact ⟨hbnd.1, hbnd.2⟩
        · rw [ha]
          obtain ⟨w'', hw''_mem, htap_b, hch_b⟩ :=
            withReset_at_halt roundM₀ A hrw cfg hcfg hch hh
          rw [hfullBody_end, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw''_mem
          obtain ⟨rfl, -⟩ := hw''_mem
          rw [List.append_nil] at htap_b
          have hchk : (RepeatUntilBlank.runConfig ((nativeStep roundM A)^[b] cfg)).tapes =
              wordsCfg x (some (.inr ())) (words (wordAt (r + 1)) []) [] := by
            simp only [RepeatUntilBlank.runConfig, roundM, htap_b, mapState_wordsCfg, handOver_none]
          rw [nativeStep_check_nil (nextTape K) roundM A _ [] (words_next _ _) _ hchk,
            iterate_nativeStep_of_halted loopM A _ rfl a]
          have hb0 := boundedCfg_iterate_from_wordsCfg roundM A
            (hwords_len _ _ (hwordAt_len _) (Nat.zero_le _))
            { ((nativeStep roundM A)^[b] cfg) with
                tapes := wordsCfg x (some roundM.initial) (words (wordAt (r + 1)) []) [] }
            rfl hch_b 0
          refine boundedCfg_mono ⟨fun j =>
            ⟨by simp only [wordsCfg, Int.natAbs_zero, Nat.zero_lt_succ], (hb0.1 j).2⟩,
            by dsimp only [RepeatUntilBlank.runConfig, roundM]; rw [hch_b.1]; exact Nat.zero_le _,
            hch_b.2.1,
            by
              dsimp only [RepeatUntilBlank.runConfig, roundM]
              rw [hch_b.2.2]
              simp only [Int.natAbs_zero, Nat.zero_lt_succ]⟩ (by omega)
    | succ m ih =>
      intro n cfg hnm hcfg hch
      have hn : n < r + 1 := by omega
      have hrw := hround_n n hn.le
      obtain ⟨hh_t, -⟩ := withReset_completed roundM₀ A hrw cfg hcfg hch
      let hexHalt : ∃ b, ((nativeStep roundM A)^[b] cfg).tapes.state = none :=
        ⟨tRound₀ x + 2, hh_t⟩
      set b₀ := Nat.find hexHalt
      have hb₀_halt : ((nativeStep roundM A)^[b₀] cfg).tapes.state = none := Nat.find_spec hexHalt
      have hb₀_min : ∀ j < b₀, ((nativeStep roundM A)^[j] cfg).tapes.state ≠ none :=
        fun j hj => Nat.find_min hexHalt hj
      obtain ⟨w', hw'_mem, htap_b₀, hch_b₀⟩ :=
        withReset_at_halt roundM₀ A hrw cfg hcfg hch hb₀_halt
      rw [hfullBody_det n hn, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw'_mem
      obtain ⟨rfl, -⟩ := hw'_mem
      rw [List.append_nil] at htap_b₀
      have hne_next : words (k := K) (wordAt n) (wordAt (n + 1)) (nextTape K) ≠ [] := by
        rw [words_next]
        dsimp only [wordAt, valAt]
        split_ifs <;> simp [wEnc, loopWordEnc]
      have hprev_succ : prevAt (n + 1) = wordAt n := rfl
      constructor
      · let cfgNext : Config (K + 1 + 2) Bool _ Unit x :=
          { RepeatUntilBlank.runConfig ((nativeStep roundM A)^[b₀] cfg) with
              tapes := wordsCfg x (some roundM.initial) (words (prevAt (n + 1)) (wordAt (n + 1)))
                [] }
        obtain ⟨⟨T_rest, hT_tap, hT_ch⟩, -⟩ :=
          ih (n + 1) cfgNext (by omega) rfl hch_b₀
        refine ⟨T_rest + (b₀ + 1), ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_succ_apply',
          iterate_nativeStep_repeatUntilBlank_until (nextTape K) roundM A cfg b₀ hb₀_min]
        have hchk : (RepeatUntilBlank.runConfig ((nativeStep roundM A)^[b₀] cfg)).tapes =
            wordsCfg x (some (.inr ())) (words (wordAt n) (wordAt (n + 1))) [] := by
          simp only [RepeatUntilBlank.runConfig, roundM, htap_b₀, mapState_wordsCfg, handOver_none]
        rw [nativeStep_check_ne_nil (nextTape K) roundM A _ [] hne_next _ hchk]
        exact ⟨hT_tap, hT_ch⟩
      · intro st
        rcases nativeStep_repeatUntilBlank_cases (nextTape K) roundM A cfg st with
          ⟨b, hb⟩ | ⟨b, a, hh, ha⟩
        · rw [hb]
          have hbnd := boundedCfg_withReset roundM₀ A hrw
            (hwords_len _ _ (hprevAt_len _) (hwordAt_len _)) cfg hcfg hch b
          exact ⟨hbnd.1, hbnd.2⟩
        · rw [ha]
          obtain ⟨w'', hw''_mem, htap_b, hch_b⟩ :=
            withReset_at_halt roundM₀ A hrw cfg hcfg hch hh
          rw [hfullBody_det n hn, PMF.mem_support_pure_iff, Prod.mk.injEq] at hw''_mem
          obtain ⟨rfl, -⟩ := hw''_mem
          rw [List.append_nil] at htap_b
          have hchk : (RepeatUntilBlank.runConfig ((nativeStep roundM A)^[b] cfg)).tapes =
              wordsCfg x (some (.inr ())) (words (wordAt n) (wordAt (n + 1))) [] := by
            simp only [RepeatUntilBlank.runConfig, roundM, htap_b, mapState_wordsCfg, handOver_none]
          rw [nativeStep_check_ne_nil (nextTape K) roundM A _ [] hne_next _ hchk]
          let cfgNextB : Config (K + 1 + 2) Bool _ Unit x :=
            { RepeatUntilBlank.runConfig ((nativeStep roundM A)^[b] cfg) with
                tapes := wordsCfg x (some roundM.initial)
                  (words (prevAt (n + 1)) (wordAt (n + 1))) [] }
          exact (ih (n + 1) cfgNextB (by omega) rfl hch_b).2 a
  have hinit_first : (firstM.initialConfig x).tapes =
      wordsCfg x (some firstM.initial) (fun _ => []) [] :=
    Cfg.init_eq_wordsCfg firstM.initial x
  have hinit_ch : CleanCh (firstM.initialConfig x) := ⟨rfl, Nat.zero_le 1, rfl⟩
  have hinit_eq : M_all.initialConfig x = Sequential.left (loopM.seq lastM)
      (firstM.initialConfig x) := by
    simp only [MultiTapeMachine.initialConfig, Sequential.left,
      Cfg.init, Cfg.mapState, Option.elim_some]
    rfl
  let cfgLoop0Of (b₁ : ℕ) : Config (K + 1 + 2) Bool _ Unit x :=
    { ((nativeStep firstM A)^[b₁] (firstM.initialConfig x)) with
        tapes := wordsCfg x (some roundM.initial) (words (prevAt 0) (wordAt 0)) [] }
  have hfirst_handover (b₁ : ℕ)
      (hh₁ : ((nativeStep firstM A)^[b₁] (firstM.initialConfig x)).tapes.state = none) :
      Sequential.start (loopM.seq lastM) ((nativeStep firstM A)^[b₁] (firstM.initialConfig x)) =
        Sequential.left lastM (RepeatUntilBlank.runConfig (cfgLoop0Of b₁)) ∧
      CleanCh (cfgLoop0Of b₁) := by
    obtain ⟨_, -, htap₁, hch₁⟩ := withReset_at_halt firstM₀ A hfirst_rw
      (firstM.initialConfig x) hinit_first hinit_ch hh₁
    rw [List.append_nil] at htap₁
    have hwordAt_zero : wordAt 0 = startWord x := by
      dsimp only [wordAt, valAt, startWord]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Function.iterate_zero, id_eq]
      rfl
    refine ⟨?_, hch₁⟩
    ext : 1
    · simp only [Sequential.start, firstM, htap₁, Cfg.withState, Sequential.left,
        RepeatUntilBlank.runConfig, cfgLoop0Of, prevAt, ↓reduceIte, hwordAt_zero,
        mapState_wordsCfg, handOver, Option.elim_some]
      rfl
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hh₁, -⟩ := withReset_completed firstM₀ A hfirst_rw
      (firstM.initialConfig x) hinit_first hinit_ch
    let hex₁ : ∃ b, ((nativeStep firstM A)^[b] (firstM.initialConfig x)).tapes.state = none :=
      ⟨tFirst₀ x + 2, hh₁⟩
    set b₁ := Nat.find hex₁
    have hb₁_halt : ((nativeStep firstM A)^[b₁] (firstM.initialConfig x)).tapes.state = none :=
      Nat.find_spec hex₁
    have hb₁_min : ∀ j < b₁,
        ((nativeStep firstM A)^[j] (firstM.initialConfig x)).tapes.state ≠ none :=
      fun j hj => Nat.find_min hex₁ hj
    let cfgLoop0 := cfgLoop0Of b₁
    obtain ⟨hstart₁, hch₁⟩ := hfirst_handover b₁ hb₁_halt
    obtain ⟨⟨T_l, hTl_tap, hTl_ch⟩, -⟩ := hloop_props (r + 1) 0 cfgLoop0 (Nat.zero_add _) rfl hch₁
    have hTl_halt : ((nativeStep loopM A)^[T_l] (RepeatUntilBlank.runConfig cfgLoop0)).tapes.state =
        none := by rw [hTl_tap]; rfl
    let hex₂ : ∃ b, ((nativeStep loopM A)^[b] (RepeatUntilBlank.runConfig cfgLoop0)).tapes.state =
        none := ⟨T_l, hTl_halt⟩
    set b₂ := Nat.find hex₂
    have hb₂_halt : ((nativeStep loopM A)^[b₂] (RepeatUntilBlank.runConfig cfgLoop0)).tapes.state =
        none := Nat.find_spec hex₂
    have hb₂_min : ∀ j < b₂,
        ((nativeStep loopM A)^[j] (RepeatUntilBlank.runConfig cfgLoop0)).tapes.state ≠ none :=
      fun j hj => Nat.find_min hex₂ hj
    have hb₂_eq : (nativeStep loopM A)^[b₂] (RepeatUntilBlank.runConfig cfgLoop0) =
        (nativeStep loopM A)^[T_l] (RepeatUntilBlank.runConfig cfgLoop0) := by
      have hle : b₂ ≤ T_l := Nat.find_min' hex₂ hTl_halt
      symm
      rw [show T_l = (T_l - b₂) + b₂ by omega, Function.iterate_add_apply,
        iterate_nativeStep_of_halted loopM A _ hb₂_halt]
    let cfgLast0 := Sequential.start lastM
      ((nativeStep loopM A)^[b₂] (RepeatUntilBlank.runConfig cfgLoop0))
    have hcfgLast_tapes : cfgLast0.tapes =
        wordsCfg x (some lastM.initial) (words (wordAt (r + 1)) []) [] := by
      simp only [cfgLast0, Sequential.start, hb₂_eq, hTl_tap, Cfg.withState, wordsCfg]
    have hcfgLast_q : (cfgLast0.channels ()).queryBuffer = [] := by
      simpa only [cfgLast0, Sequential.start, hb₂_eq] using hTl_ch.1
    obtain ⟨_, _, -, htap₃, -⟩ := runsWords_native_completed lastM A hlast_rw
      cfgLast0 hcfgLast_tapes hcfgLast_q
    rw [List.nil_append] at htap₃
    refine ⟨tLast x + b₂ + b₁, ?_⟩
    simp only [encBits, Function.Embedding.coe_refl, id_eq]
    obtain ⟨hst_tr, hout_tr, -, -, -⟩ := answerStep_transfer M_all A x (tLast x + b₂ + b₁)
    rw [hst_tr, hout_tr, hinit_eq]
    have hstep1 : (nativeStep M_all A)^[tLast x + b₂ + b₁]
        (Sequential.left (loopM.seq lastM) (firstM.initialConfig x)) =
        Sequential.right (Sequential.right ((nativeStep lastM A)^[tLast x] cfgLast0)) := by
      rw [Function.iterate_add_apply,
        iterate_nativeStep_seq_left_until firstM (loopM.seq lastM) A _ b₁ hb₁_min,
        Sequential.left_halted _ _ hb₁_halt,
        iterate_nativeStep_seq_right firstM (loopM.seq lastM) A _ _,
        hstart₁, Function.iterate_add_apply,
        iterate_nativeStep_seq_left_until loopM lastM A _ b₂ hb₂_min,
        Sequential.left_halted _ _ hb₂_halt,
        iterate_nativeStep_seq_right loopM lastM A _ _]
    rw [hstep1]
    simp only [Sequential.right, Cfg.mapState, htap₃, wordsCfg, Option.map_none, encBool_apply]
    exact ⟨trivial, rfl⟩
  · simp only [encBool_apply, List.length_singleton]
    omega
  · intro t
    simp only [encBits, Function.Embedding.coe_refl, id_eq]
    obtain ⟨-, -, hq_tr, hwork_tr, hans_tr⟩ := answerStep_transfer M_all A x t
    suffices hbnd : BoundedCfg (R_bound x) ((nativeStep M_all A)^[t] (M_all.initialConfig x)) by
      refine ⟨fun tape => ?_, ?_, ?_⟩
      · exact (hwork_tr tape).spaceUsed_le (hbnd.1 tape).1 (hbnd.1 tape).2
      · rw [hq_tr]
        exact hbnd.2.1.trans (by omega)
      · refine hans_tr.spaceUsed_le hbnd.2.2.2 fun z hz => ?_
        split_ifs at hz with hz0
        · have hlt : z.toNat <
              (((nativeStep M_all A)^[t] (M_all.initialConfig x)).channels ()).answer.length := by
            by_contra! hge
            exact hz (List.getElem?_eq_none hge)
          have halen := hbnd.2.2.1
          have hz_zero : z = 0 := by omega
          subst hz_zero
          dsimp only [R_bound]
          omega
        · exact absurd rfl hz
    rw [hinit_eq]
    rcases nativeStep_seq_cases firstM (loopM.seq lastM) A (firstM.initialConfig x) t with
      ⟨b₁, hb₁⟩ | ⟨b₁, a₁, hh₁, ha₁⟩
    · rw [hb₁]
      have hb := boundedCfg_withReset firstM₀ A hfirst_rw (fun _ => Nat.zero_le 0)
        (firstM.initialConfig x) hinit_first hinit_ch b₁
      exact boundedCfg_mono ⟨hb.1, hb.2⟩ (by dsimp only [R_bound]; omega)
    · rw [ha₁]
      let cfgLoop0 := cfgLoop0Of b₁
      obtain ⟨hstart₁, hch₁⟩ := hfirst_handover b₁ hh₁
      rw [hstart₁]
      rcases nativeStep_seq_cases loopM lastM A (RepeatUntilBlank.runConfig cfgLoop0) a₁ with
        ⟨b₂, hb₂⟩ | ⟨b₂, a₂, hh₂, ha₂⟩
      · rw [hb₂]
        have hb := (hloop_props (r + 1) 0 cfgLoop0 (Nat.zero_add _) rfl hch₁).2 b₂
        exact boundedCfg_mono ⟨hb.1, hb.2⟩ (by dsimp only [R_bound]; omega)
      · rw [ha₂]
        obtain ⟨⟨T_l, hTl_tap, hTl_ch⟩, -⟩ :=
          hloop_props (r + 1) 0 cfgLoop0 (Nat.zero_add _) rfl hch₁
        have hTl_halt :
            ((nativeStep loopM A)^[T_l] (RepeatUntilBlank.runConfig cfgLoop0)).tapes.state =
              none := by rw [hTl_tap]; rfl
        have hb₂_eq : (nativeStep loopM A)^[b₂] (RepeatUntilBlank.runConfig cfgLoop0) =
            (nativeStep loopM A)^[T_l] (RepeatUntilBlank.runConfig cfgLoop0) := by
          rcases le_total b₂ T_l with hle | hge
          · symm
            rw [show T_l = (T_l - b₂) + b₂ by omega, Function.iterate_add_apply,
              iterate_nativeStep_of_halted loopM A _ hh₂]
          · rw [show b₂ = (b₂ - T_l) + T_l by omega, Function.iterate_add_apply,
              iterate_nativeStep_of_halted loopM A _ hTl_halt]
        let cfgLast0 := Sequential.start lastM
          ((nativeStep loopM A)^[b₂] (RepeatUntilBlank.runConfig cfgLoop0))
        have hcfgLast_tapes : cfgLast0.tapes =
            wordsCfg x (some lastM.initial) (words (wordAt (r + 1)) []) [] := by
          simp only [cfgLast0, Sequential.start, hb₂_eq, hTl_tap, Cfg.withState, wordsCfg]
        have hcfgLast_ch : CleanCh cfgLast0 := by
          simpa only [CleanCh, cfgLast0, Sequential.start, hb₂_eq] using hTl_ch
        have hb := boundedCfg_runsWords lastM A hlast_rw
          (hwords_len _ _ (hwordAt_len _) (Nat.zero_le _))
          cfgLast0 hcfgLast_tapes hcfgLast_ch a₂
        exact boundedCfg_mono ⟨hb.1, hb.2⟩ (by dsimp only [R_bound]; omega)

/-- **`P^A ⊆ PSPACE^A`** for every oracle `A` and instance encoding `enc`. -/
theorem PWithOracle_subset_PSPACEWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ PSPACEWithOracle A enc := by
  rintro L ⟨f, hf, hL⟩
  obtain ⟨g, ⟨prog, hcert, hprog⟩, hg⟩ := hf.exists_bool_extension
  have hps : ComputableInPolySpaceWithOracle A g encBits encBool := by
    have h := computableInPolySpaceWithOracle_of_binary_iterate
      (σ := List Bool × Bool) A (encProd encBits encBool)
      (countBits := fun _ => 0)
      (initial := fun x => (x, false))
      (step := fun s => (fun b => (s.1, b)) <$> prog s.1)
      (finish := Prod.snd)
      (.const 0)
      (ComputableInPolyTime.id'.prod (.const false))
      (by
        simp only [OracleComp.interpret_map]
        exact (hcert.preprocess (.fst encBits encBool)).map_with
          (((ComputableInPolyTime.fst encBits encBool).comp (.fst _ _)).prod (.snd _ _)))
      (.snd encBits encBool)
      (size := fun x => 2 * x.length + 3)
      (((PolyBounded.const 2).mul .self).add (.const 3))
      (fun x i hi => by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [Function.iterate_zero, id_eq, length_encProd, encBits,
            Function.Embedding.refl_apply, encBool_apply, List.length_singleton]
          omega
        · simp only [Function.iterate_one, OracleComp.interpret_map]
          change (encProd encBits encBool
            (x, OracleComp.interpret (m := Id) (languageOracle A) (prog x))).length ≤
              2 * x.length + 3
          simp only [length_encProd, encBits, Function.Embedding.refl_apply, encBool_apply,
            List.length_singleton]
          omega)
    exact h.of_eq_fun fun x => by
      simp only [pow_zero, Function.iterate_one, OracleComp.interpret_map, hprog]
      rfl
  exact ⟨f, (funext hg ▸ hps.comp_embedding enc), hL⟩

end Cslib.Complexity
