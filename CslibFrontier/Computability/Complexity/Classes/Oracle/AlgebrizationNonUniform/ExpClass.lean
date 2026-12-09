/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Extension
import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationCollapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.PolyTime

/-!
# Exponential and nondeterministic exponential oracle classes (`EXP^A` and `NEXP^A`)

We define deterministic `2 ^ poly(n)`-time and nondeterministic `2 ^ poly(n)`-time oracle classes
(`EXPWithOracle` and `NEXPWithOracle`), matching `EWithOracle` and `NPWithOracle`:

* `Cslib.Probability.IsOraclePolyExpTimeOn` generalizes `IsOracleExpTimeOn` from linear-exponential
  clocks `c * 2 ^ (d * n)` (`e = 1`) to polynomial-exponential clocks `c * 2 ^ (d * n ^ e)`,
  underpinning `ComputableInPolyExpTimeWithOracle` and `EXPWithOracle`.
* `Cslib.Complexity.IsExpVerifier` and `Cslib.Complexity.NEXPWithOracle` mirror `IsVerifier` and
  `NPWithOracle` with certificates of length `2 ^ (p.eval |enc a|)` checked by a polynomial-time
  oracle verifier `V` (whose running time on `encProd enc encBits (a, w)` is polynomial in
  `|a| + 2 ^ (p.eval |a|)`, i.e., `2 ^ poly(|a|)`).

## Main definitions

* `Cslib.Probability.IsOraclePolyExpTimeOn`: realization within clock `c * 2 ^ (d * n ^ e)`.
* `Cslib.Complexity.ComputableInPolyExpTimeWithOracle`, `Cslib.Complexity.EXPWithOracle`: `EXP`
  relative to an oracle language.
* `Cslib.Complexity.IsExpVerifier`, `Cslib.Complexity.NEXPWithOracle`: `NEXP` relative to an oracle
  language.

## Main results

* `Cslib.Probability.IsOracleExpTimeOn.isOraclePolyExpTimeOn`,
  `Cslib.Probability.IsOraclePolyExpTimeOn.exists_fin_run_pure_false`.
* `Cslib.Complexity.EWithOracle_subset_EXPWithOracle`,
  `Cslib.Complexity.EXP_subset_EXPWithOracle`,
  `Cslib.Complexity.EXPWithOracle_subset_NEXPWithOracle`,
  `Cslib.Complexity.NPWithOracle_subset_NEXPWithOracle`,
  `Cslib.Complexity.NEXP_subset_NEXPWithOracle`,
  `Cslib.Complexity.NEXPWithOracle_subset_of_mem_PWithOracle`,
  `Cslib.Complexity.ExtensionOracle.NEXPWithOracle_subset_language`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [S. Aaronson, A. Wigderson, *Algebrization: A New Barrier in Complexity
  Theory*][AaronsonWigderson2009]
-/

@[expose] public section

namespace Cslib.Probability

open Complexity _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-- Realization of `program` by one finite-control machine within an exponential clock
`c * 2 ^ (d * (input a).length ^ e)`, generalizing `Cslib.Probability.IsOracleExpTimeOn` (`e = 1`)
from `2 ^ O(n)` to `2 ^ poly(n)`. -/
def IsOraclePolyExpTimeOn {Operation α β : Type} [DecidableEq Operation]
    (input : α ↪ List Bool) (output : β ↪ List Bool)
    (program : α → WordOracleComp Operation β) : Prop :=
  Finite Operation ∧ ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM k Bool Control Operation) (c d e : ℕ),
    ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (output <$> program a) s =
      ProbOracleComp.runWith oracle
        (machine.runOracle (c * 2 ^ (d * (input a).length ^ e)) (input a)) s

/-- Linear-exponential oracle time (`2 ^ O(n)`) is a special case (`e = 1`) of `2 ^ poly(n)` oracle
time. -/
theorem IsOracleExpTimeOn.isOraclePolyExpTimeOn {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordOracleComp Operation β}
    (h : IsOracleExpTimeOn input output program) :
    IsOraclePolyExpTimeOn input output program := by
  obtain ⟨hops, k, Control, hfin, machine, c, d, hrun⟩ := h
  exact ⟨hops, k, Control, hfin, machine, c, d, 1, fun a State oracle s => by
    simpa only [pow_one] using hrun a State oracle s⟩

/-- A deterministic program realized under `IsOraclePolyExpTimeOn` agrees on every answer function
with the coin-fixed run of a finite-control machine with state space `Fin st`. -/
theorem IsOraclePolyExpTimeOn.exists_fin_run_pure_false {Operation α β : Type}
    [DecidableEq Operation] {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → WordQueryComp Operation β}
    (h : IsOraclePolyExpTimeOn input output
      (fun a => OracleComp.interpret ProbOracleComp.query (program a))) :
    ∃ (k st : ℕ) (machine : MultiTapePTM k Bool (Fin st) Operation) (c d e : ℕ),
      ∀ a (answer : Operation × List Bool → List Bool),
        OracleComp.interpret (m := Id) answer (machine.run (pure false)
            (fun op word => OracleComp.query (op, word))
            (c * 2 ^ (d * (input a).length ^ e)) (input a)) =
          output (OracleComp.interpret (m := Id) answer (program a)) := by
  obtain ⟨-, k, Control, hfin, machine, c, d, e, hcert⟩ := h
  have := Fintype.ofFinite Control
  refine ⟨k, Fintype.card Control, machine.relabel (Fintype.equivFin Control), c, d, e,
    fun a answer => ?_⟩
  rw [MultiTapePTM.run, MultiTapePTM.initialConfig_relabel, MultiTapePTM.runFrom_relabel,
    ← MultiTapePTM.run]
  have hlaw := hcert a Unit (fun q s => PMF.pure (answer q, s)) ()
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_map, StateT.run_map,
    IsOraclePPTOn.run_interpret_interpret_query_stateM (fun q s => (answer q, s)),
    PMF.monad_map_eq_map, PMF.pure_map] at hlaw
  have hmem := MultiTapePTM.mem_support_runConfigFrom_pure_stateM machine false
    (fun q s => (answer q, s)) () (c * 2 ^ (d * (input a).length ^ e))
    (machine.initialConfig (input a))
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  have hstate : (OracleComp.interpret (m := StateM Unit)
        (fun q => ((fun s => (answer q, s)) : StateM Unit _))
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (c * 2 ^ (d * (input a).length ^ e)) (input a))).run () =
      (output (OracleComp.interpret (m := Id) answer (program a)), ()) := by
    rw [← PMF.mem_support_pure_iff]
    have hprog_st : (OracleComp.interpret (m := StateM Unit)
          (fun q => ((fun s => (answer q, s)) : StateM Unit _)) (program a)).run () =
        (OracleComp.interpret (m := Id) answer (program a), ()) :=
      OracleComp.run_interpret_stateless (m := Id) answer (program a) ()
    rw [hprog_st] at hlaw
    dsimp only at hlaw
    rw [hlaw]
    simp only [MultiTapePTM.runOracle, MultiTapePTM.run, MultiTapePTM.runFrom,
      OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff]
    exact ⟨_, hmem, rfl⟩
  have hmach_st : (OracleComp.interpret (m := StateM Unit)
        (fun q => ((fun s => (answer q, s)) : StateM Unit _))
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (c * 2 ^ (d * (input a).length ^ e)) (input a))).run () =
      (OracleComp.interpret (m := Id) answer
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (c * 2 ^ (d * (input a).length ^ e)) (input a)), ()) :=
    OracleComp.run_interpret_stateless (m := Id) answer _ ()
  exact congrArg Prod.fst (hmach_st.symm.trans hstate)

end Cslib.Probability

namespace Cslib.Complexity

open Probability _root_.Turing _root_.Turing.MultiTapeTM

variable {α β : Type}

/-- `f` is computable in `2 ^ poly(n)` time relative to the oracle language `A`: a deterministic
word-query program computes `f` against `A`, realized by one finite-control machine under one clock
`c * 2 ^ (d * n ^ e)`. -/
def ComputableInPolyExpTimeWithOracle (A : Set (List Bool)) (f : α → β)
    (input : α ↪ List Bool) (output : β ↪ List Bool) : Prop :=
  ∃ program : α → WordQueryComp Unit β,
    IsOraclePolyExpTimeOn input output
        (fun a => OracleComp.interpret ProbOracleComp.query (program a)) ∧
      ∀ a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a

/-- `2 ^ O(n)` oracle time lies inside `2 ^ poly(n)` oracle time. -/
theorem ComputableInExpTimeWithOracle.computableInPolyExpTimeWithOracle {A : Set (List Bool)}
    {f : α → β} {input : α ↪ List Bool} {output : β ↪ List Bool}
    (h : ComputableInExpTimeWithOracle A f input output) :
    ComputableInPolyExpTimeWithOracle A f input output :=
  let ⟨program, hcert, hf⟩ := h
  ⟨program, hcert.isOraclePolyExpTimeOn, hf⟩

/-- **`EXP` relative to an oracle language `A`**: the problems decidable within time
`O(2 ^ (d * n ^ e))` relative to `A`, with respect to instance encoding `enc`. -/
def EXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, ComputableInPolyExpTimeWithOracle A f enc encBool ∧
    ∀ a, a ∈ L ↔ f a = true}

/-- `E` relative to `A` lies inside `EXP` relative to `A`. -/
theorem EWithOracle_subset_EXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    EWithOracle A enc ⊆ EXPWithOracle A enc := fun _ ⟨f, hf, h⟩ =>
  ⟨f, hf.computableInPolyExpTimeWithOracle, h⟩

/-- Unrelativized `EXP` lies inside `EXP` relative to every oracle `A`. -/
theorem EXP_subset_EXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    EXP enc ⊆ EXPWithOracle A enc := by
  intro L hL
  obtain ⟨e, he⟩ := mem_EXP_iff.mp hL
  have hO := computableInO_indicator_of_mem_DTIME he
  obtain ⟨C, ⟨km, State, hfin, tm, htm⟩, -⟩ := Internal.NormalForm.inO hO
  let ptm : MultiTapePTM km Bool State Unit := MultiTapePTM.ofDeterministic tm
  refine ⟨indicator L, ⟨fun a => pure (indicator L a),
    ⟨inferInstance, km, State, hfin, ptm, 2 * C, 1, e, fun a _ oracle s => ?_⟩,
    fun _ => rfl⟩, fun a => by simp [indicator]⟩
  have htidy : ptm.ComputesTidily (enc a) (C * (2 ^ (enc a).length ^ e + 1))
      (pure (encBool (indicator L a))) :=
    MultiTapePTM.ComputesTidily.of_deterministic (htm a)
  have hle : C * (2 ^ (enc a).length ^ e + 1) ≤ (2 * C) * 2 ^ (1 * (enc a).length ^ e) := by
    have h1 : 1 ≤ 2 ^ (enc a).length ^ e := Nat.one_le_two_pow
    rw [one_mul]
    nlinarith
  simpa only [OracleComp.interpret_pure, map_pure] using
    ((htidy.mono hle).runOracle oracle s).symm

/-- `V` verifies `L` with exponential-length certificates of length `2 ^ (p.eval |enc a|)`. -/
def IsExpVerifier (enc : α ↪ List Bool) (p : Polynomial ℕ) (V : α × List Bool → Bool)
    (L : Set α) : Prop :=
  ∀ a, a ∈ L ↔ ∃ w : List Bool, w.length = 2 ^ p.eval (enc a).length ∧ V (a, w) = true

/-- **`NEXP` relative to an oracle language `A`**: the problems with verifiers computable in
polynomial time relative to `A` (which is exponential time in `|enc a|` when combined with an
exponentially long certificate) and certificates of length `2 ^ (p.eval |enc a|)`. -/
def NEXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧ IsExpVerifier enc p V L}

/-- Running an oracle machine for a polynomial-time unary step count bounded by the padding length
`aw.2.length` is computable in polynomial time with oracle `A`. -/
private theorem computableInPolyTimeWithOracle_clocked_run {km st : ℕ}
    (machine : MultiTapePTM km Bool (Fin st) Unit)
    (A : Set (List Bool)) (enc : α ↪ List Bool) (fuelFn : α × List Bool → ℕ)
    (hfuel : ComputableInPolyTime fuelFn (encProd enc encBits) encUnary)
    (hfuel_le : ∀ aw, fuelFn aw ≤ aw.2.length) :
    ComputableInPolyTimeWithOracle A
      (fun aw : α × List Bool =>
        ((machine.answerStep (languageOracle A))^[fuelFn aw]
          (MultiTapeMachine.FiniteConfig.init machine.initial (enc aw.1))).tapes.output.headD false)
      (encProd enc encBits) encBool := by
  classical
  let encIn := encProd enc encBits
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := km) (State := Fin st) (Oracle := Unit)
  have hinit : ComputableInPolyTime
      (fun aw : α × List Bool =>
        MultiTapeMachine.FiniteConfig.init (k := km) (Oracle := Unit) machine.initial (enc aw.1))
      encIn encFiniteConfig :=
    ComputableInPolyTime.finiteConfig_init
      ((ComputableInPolyTime.of_eq (f := enc) (encOut := encBits) fun _ => rfl).comp
        (.fst enc encBits)) machine.initial
  obtain ⟨progM, hpptM, hgM⟩ := computableInPolyTimeWithOracle_mem A
  let stepProg (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit) :
      WordQueryComp Unit (MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit) :=
    if (machine.pendingQuery cfg).isSome then
      (fun b => machine.receiveBit (cfg, b)) <$> progM (machine.pendingRequest cfg)
    else pure (machine.localStep cfg)
  have hstep_ppt : IsOraclePPTOn encFiniteConfig encFiniteConfig
      (fun cfg => OracleComp.interpret ProbOracleComp.query (stepProg cfg)) := by
    have heq : (fun cfg => OracleComp.interpret ProbOracleComp.query (stepProg cfg)) =
        fun cfg => if (machine.pendingQuery cfg).isSome then
          (fun b => machine.receiveBit (cfg, b)) <$>
            OracleComp.interpret ProbOracleComp.query (progM (machine.pendingRequest cfg))
        else pure (machine.localStep cfg) := funext fun cfg => by
      dsimp only [stepProg]
      split_ifs <;> simp [OracleComp.interpret_map]
    rw [heq]
    exact IsOraclePPTOn.cond ((ComputableInPolyTime.of_finite Option.isSome).comp
        machine.pendingQuery_pt)
      ((hpptM.preprocess machine.pendingRequest_pt).map_with
        (f := fun cfg b => machine.receiveBit (cfg, b)) machine.receiveBit_pt)
      machine.localStep_pt.isOraclePPTOn
  have hsp_step (aw : α × List Bool) (i : ℕ)
      (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit) (_ : i < fuelFn aw)
      (hinv : MultiTapeMachine.FiniteConfig.SpaceBound (enc aw.1).length i 1 cfg)
      (next : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit)
      (hnext : next ∈ OracleComp.support
        (OracleComp.interpret ProbOracleComp.query (stepProg cfg))) :
      MultiTapeMachine.FiniteConfig.SpaceBound (enc aw.1).length (i + 1) 1 next := by
    dsimp only [stepProg] at hnext
    split_ifs at hnext with hq
    · obtain ⟨b, -, rfl⟩ :=
        OracleComp.mem_supportWith_map_iff.mp (by rwa [OracleComp.interpret_map] at hnext)
      simpa [machine.answerStep_bit (fun _ => b), hq] using
        machine.spaceBound_answerStep (fun _ => b) hinv
    · have hnext' :=
        OracleComp.eq_of_mem_supportWith_pure (by rwa [OracleComp.interpret_pure] at hnext)
      rw [hnext']
      simpa [machine.answerStep_bit (fun _ => false), hq] using
        machine.spaceBound_answerStep (fun _ => false) hinv
  have hit := (IsOraclePPTOn.iterate_spec hfuel hinit hstep_ppt
    (fun aw i cfg => MultiTapeMachine.FiniteConfig.SpaceBound (enc aw.1).length i 1 cfg)
    (fun _ => MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _) hsp_step
    (by growth_poly : PolyBounded (fun aw : α × List Bool => (encIn aw).length)
      (fun aw => cf * ((encIn aw).length + 2)))
    (fun aw i cfg hi hinv => by
      have hi_le : i ≤ aw.2.length := hi.trans (hfuel_le aw)
      have hlen_in : (enc aw.1).length + aw.2.length ≤ (encIn aw).length := by
        simp only [encIn, length_encProd, encBits_apply]
        omega
      exact (hcf _ _ _ _ hinv).trans (Nat.mul_le_mul_left cf (by omega)))).1
  refine ⟨fun aw => (fun cfg => cfg.tapes.output.headD false) <$>
    OracleComp.iterate (fuelFn aw) stepProg
      (MultiTapeMachine.FiniteConfig.init machine.initial (enc aw.1)),
    by simpa only [OracleComp.interpret_map, OracleComp.interpret_iterate] using
      hit.map (by fun_prop), fun aw => ?_⟩
  have hid (cfg) : OracleComp.interpret (m := Id) (languageOracle A) (stepProg cfg) =
      machine.answerStep (languageOracle A) cfg := by
    have hans : machine.answerStep (languageOracle A) cfg =
        if (machine.pendingQuery cfg).isSome then
          machine.receiveBit (cfg, decide (machine.pendingRequest cfg ∈ A))
        else machine.localStep cfg :=
      machine.answerStep_bit (fun w => decide (w ∈ A)) cfg
    rw [hans]
    dsimp only [stepProg]
    split_ifs
    · rw [OracleComp.interpret_map, hgM]
      rfl
    · rfl
  simp only [OracleComp.interpret_map, OracleComp.interpret_id_iterate, hid]
  rfl

/-- **`EXP^A ⊆ NEXP^A`**: an `EXP^A` decider running within `c * 2 ^ (d * n ^ e)` steps is
simulated in polynomial time in `|(a, w)|` using any witness `w` of length `2 ^ (d * n ^ e + c)` as
unary fuel padding. -/
theorem EXPWithOracle_subset_NEXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    EXPWithOracle A enc ⊆ NEXPWithOracle A enc := by
  rintro L ⟨f, ⟨program, hcert, hprog⟩, hfL⟩
  obtain ⟨km, st, machine, c, d, e, hrun⟩ := hcert.exists_fin_run_pure_false
  let p : Polynomial ℕ := Polynomial.C d * Polynomial.X ^ e + Polynomial.C c
  let pExp : Polynomial ℕ := Polynomial.C d * Polynomial.X ^ e
  let encIn := encProd enc encBits
  let fuelFn (aw : α × List Bool) : ℕ := min aw.2.length (c * 2 ^ (d * (enc aw.1).length ^ e))
  have hfuel : ComputableInPolyTime fuelFn encIn encUnary := by
    have hpow : ComputableInPolyTime
        (fun aw : α × List Bool => 2 ^ (d * (enc aw.1).length ^ e)) encIn encNat :=
      (ComputableInPolyTime.binary_two_pow.comp
        (by polytime : ComputableInPolyTime (fun aw : α × List Bool => pExp.eval (enc aw.1).length)
          encIn encUnary)).of_enc_eq fun aw => by simp [pExp]
    exact ComputableInPolyTime.binary_min_unary' (by polytime)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c) hpow)
  let V (aw : α × List Bool) : Bool :=
    ((machine.answerStep (languageOracle A))^[fuelFn aw]
      (MultiTapeMachine.FiniteConfig.init machine.initial (enc aw.1))).tapes.output.headD false
  refine ⟨p, V, computableInPolyTimeWithOracle_clocked_run machine A enc fuelFn hfuel
    (fun _ => min_le_left _ _), fun a => ?_⟩
  have hfuel_eq (w : List Bool) (hw : w.length = 2 ^ p.eval (enc a).length) :
      fuelFn (a, w) = c * 2 ^ (d * (enc a).length ^ e) := by
    have hp_eval : p.eval (enc a).length = d * (enc a).length ^ e + c := by simp [p]
    dsimp only [fuelFn]
    rw [hw, hp_eval, add_comm, pow_add]
    exact min_eq_right (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have hout_eq : ((machine.answerStep (languageOracle A))^[c * 2 ^ (d * (enc a).length ^ e)]
      (MultiTapeMachine.FiniteConfig.init machine.initial (enc a))).tapes.output.headD false =
      f a := by
    rw [← machine.interpret_run_pure_false, hrun a (languageOracle A), hprog a]
    simp
  rw [hfL a]
  exact ⟨fun hfa => ⟨List.replicate (2 ^ p.eval (enc a).length) false, List.length_replicate, by
    simpa only [V, hfuel_eq _ List.length_replicate, hout_eq] using hfa⟩,
    fun ⟨w, hw, hVw⟩ => by
      dsimp only [V] at hVw
      rwa [hfuel_eq w hw, hout_eq] at hVw⟩

/-- `NP` relative to `A` lies inside `NEXP` relative to `A`, padding polynomial-length certificates
to exponential length. -/
theorem NPWithOracle_subset_NEXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    NPWithOracle A enc ⊆ NEXPWithOracle A enc := by
  rintro L ⟨p, V, hV, hVer⟩
  let trim (aw : α × List Bool) : α × List Bool :=
    (aw.1, aw.2.take (p.eval (enc aw.1).length))
  have htrim : ComputableInPolyTime trim (encProd enc encBits) (encProd enc encBits) :=
    (ComputableInPolyTime.fst enc encBits).prod
      (ComputableInPolyTime.bitsTakeWithInput (.snd enc encBits)
        ((ComputableInPolyTime.unary_eval p).comp
          ((ComputableInPolyTime.encoding_length enc).comp (.fst enc encBits))))
  refine ⟨p, V ∘ trim, hV.preprocess htrim, fun a => ?_⟩
  rw [hVer a]
  set m := p.eval (enc a).length
  have hm_le : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  constructor
  · rintro ⟨u, hu, hVu⟩
    refine ⟨u ++ List.replicate (2 ^ m - m) false, by
      rw [List.length_append, List.length_replicate, hu, Nat.add_sub_cancel' hm_le], ?_⟩
    simp only [Function.comp_apply, trim]
    have hlen_eq : p.eval (enc a).length = u.length := hu.symm
    rw [hlen_eq, List.take_left]
    exact hVu
  · rintro ⟨w, hw, hVw⟩
    refine ⟨w.take m, by rw [List.length_take, hw, min_eq_left hm_le], hVw⟩

/-- Unrelativized `NEXP` lies inside `NEXP` relative to every oracle `A`. -/
theorem NEXP_subset_NEXPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    NEXP enc ⊆ NEXPWithOracle A enc := by
  intro L hL
  obtain ⟨e, c₁, c₂, km, State, hfin, ntm, hdec⟩ := mem_NEXP_iff.mp hL
  set M := Nat.card (Turing.Action km Bool State)
  set C := M * (c₁ + c₂) + 1
  let p : Polynomial ℕ := Polynomial.X ^ e + Polynomial.C C
  refine ⟨p, ntm.checkChoices enc,
    (ntm.computableInPolyTime_checkChoices).computableInPolyTimeWithOracle A,
    fun a => hdec.mem_iff_exists_checkChoices ?_⟩
  have h1 : 0 < 2 ^ (enc a).length ^ e := pow_pos two_pos _
  have h2 : M * (c₁ + c₂) ≤ 2 ^ C :=
    (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  calc M * (c₁ * 2 ^ (enc a).length ^ e + c₂)
      ≤ M * (c₁ * 2 ^ (enc a).length ^ e + c₂ * 2 ^ (enc a).length ^ e) :=
        Nat.mul_le_mul_left M (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h1) _)
    _ = M * (c₁ + c₂) * 2 ^ (enc a).length ^ e := by ring
    _ ≤ 2 ^ C * 2 ^ (enc a).length ^ e := Nat.mul_le_mul_right _ h2
    _ = 2 ^ p.eval (enc a).length := by simp [p, pow_add, mul_comm]

/-- Oracle substitution for `NEXPWithOracle`: if `O₁ ∈ PWithOracle O₂ encBits`, then
`NEXPWithOracle O₁ enc ⊆ NEXPWithOracle O₂ enc`. -/
theorem NEXPWithOracle_subset_of_mem_PWithOracle {O₁ O₂ : Set (List Bool)}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits) (enc : α ↪ List Bool) :
    NEXPWithOracle O₁ enc ⊆ NEXPWithOracle O₂ enc := fun _ ⟨p, V, hV, hVer⟩ =>
  ⟨p, V, hV.of_mem_PWithOracle hO₁, hVer⟩

/-- For any extension oracle `E` of `A` and naming `ν` of the finite fields,
`NEXPWithOracle A enc ⊆ NEXPWithOracle (E.language ν) enc`. -/
theorem ExtensionOracle.NEXPWithOracle_subset_language {A : Set (List Bool)} {d : ℕ}
    (E : ExtensionOracle A d) (ν : FieldNaming) (enc : α ↪ List Bool) :
    NEXPWithOracle A enc ⊆ NEXPWithOracle (E.language ν) enc :=
  NEXPWithOracle_subset_of_mem_PWithOracle
    ((E.polyTimeReducible_language ν).mem_PWithOracle (mem_PWithOracle_self _)) enc

end Cslib.Complexity
