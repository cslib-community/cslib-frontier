/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Constructive Cryptography and Universal Composability

Maurer and Renner's Abstract and Constructive Cryptography (ICS 2011; TOSCA 2011) over
`Cslib.Crypto.Protocols.UC.Machine` and `Cslib.Crypto.Game`, with a bidirectional functorial bridge
to `Cslib.Crypto.Protocols.UC`, an exact one-time pad confidential-channel construction, and
checked negative witnesses of non-simulatability.

## Main definitions and results

* Core: `Resource`, `Converter`, `Distinguisher`, `distAdvantage`, `Resource.Equiv`,
  `ConstructsWith`, `Constructs`, `attach_{id,comp,par}`, `distAdvantage_{self,comm,triangle}`,
  `distAdvantage_{precomp,liftLeft,liftRight}`, `ConstructsWith.{comp_serial,comp_parallel}`,
  `Constructs.{comp_serial,comp_parallel}`.
* Bidirectional UC bridge (UC-to-CC and CC-to-UC): `distAdvantage_ucToCC`,
  `ucEmulatesWithin_to_ccConstructs`, `ucRealizesWithin_to_ccConstructs`,
  `ucEmulatesDummyWithin_to_ccConstructs`, `ucEmulatesWithin_trans_to_ccConstructs`,
  `ucAdvantage_ccToUC`, `ccConstructs_to_ucEmulatesDummyWithin`,
  `ccConstructs_to_ucEmulatesWithin`.
* Instantiations and negative witnesses: `otp_constructs_confChannel`,
  `otp_parallel_constructs_confChannel`, `nonSimulatable_resource_advantage_one`,
  `not_constructs_deadChannel`, `plaintextChannel_eavesdrop_advantage_ge`,
  `plaintextChannel_not_constructs_confChannel`.

## References

* U. Maurer and R. Renner, *Abstract Cryptography*, ICS 2011; U. Maurer, *Constructive
  Cryptography*, TOSCA 2011.
* [Canetti2020], [BrzuskaDFKK2018], and [BonehShoup2023] Section 3.1.
-/

public section

namespace Cslib.Crypto.Models.ConstructiveCrypto

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open OracleComp (sumHandler)
open scoped NNReal

/-! ### Program and machine lifting primitives -/

section Lifting

variable {ιI ιL ιR ιE ιE₁ ιE₂ ιK : Type}
  {I : ιI → Type} {L : ιL → Type} {R : ιR → Type} {E : ιE → Type}
  {E₁ : ιE₁ → Type} {E₂ : ιE₂ → Type} {K : ιK → Type} {α β : Type}

/-- Lift a program on `L` to `L ⊕ₒ R`, preserving private samples. -/
@[expose] def liftLeftProgram (R : ιR → Type) (p : ProbOracleComp L α) :
    ProbOracleComp (L ⊕ₒ R) α :=
  OracleComp.interpret (sumHandler (fun k => OracleComp.query (.inl k))
    fun q => ProbOracleComp.query (.inl q)) p

/-- Lifting from the left interface commutes with monadic bind. -/
@[simp, scoped grind =] theorem liftLeftProgram_bind (R : ιR → Type) (p : ProbOracleComp L α)
    (next : α → ProbOracleComp L β) :
    liftLeftProgram R (p >>= next) = liftLeftProgram R p >>= fun a => liftLeftProgram R (next a) :=
  OracleComp.interpret_bind _ _ _
/-- Lifting from the left interface commutes with functorial map. -/
@[simp, scoped grind =] theorem liftLeftProgram_map (R : ιR → Type) (f : α → β)
    (p : ProbOracleComp L α) : liftLeftProgram R (f <$> p) = f <$> liftLeftProgram R p :=
  OracleComp.interpret_map _ _ _
/-- A left-port query becomes a query on the left branch of `L ⊕ₒ R`. -/
@[simp, scoped grind =] theorem liftLeftProgram_query (R : ιR → Type) (q : ιL) :
    liftLeftProgram R (ProbOracleComp.query (spec := L) q) =
      ProbOracleComp.query (spec := L ⊕ₒ R) (.inl q) := OracleComp.interpret_query _ _
/-- Private samples are unchanged by lifting from the left interface. -/
@[simp, scoped grind =] theorem liftLeftProgram_sample (R : ιR → Type) (p : ProbComp α) :
    liftLeftProgram R (ProbOracleComp.sample (spec := L) p) = ProbOracleComp.sample p := by
  simp only [liftLeftProgram, ProbOracleComp.interpret_sample]
  exact (OracleComp.substitute_eq_interpret _ _).symm
/-- Embed a closed `ProbOracleComp OracleSpec.empty` program into any interface `E`. -/
@[expose] def liftEmptyProgram (E : ιE → Type) (p : ProbOracleComp OracleSpec.empty α) :
    ProbOracleComp E α := ProbOracleComp.sample (UC.Machine.closeProgram p)
/-- Lifting a closed empty-interface program back into `OracleSpec.empty` is the identity. -/
@[simp, scoped grind =] theorem liftEmptyProgram_empty (p : ProbOracleComp OracleSpec.empty α) :
    liftEmptyProgram OracleSpec.empty p = p := by
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    rcases q with k | e
    · simp only [PFunctor.FreeM.bind_eq_bind, liftEmptyProgram, UC.Machine.closeProgram_bind,
        ProbOracleComp.sample_bind]
      change ProbOracleComp.sample (ProbComp.unifFin k) >>= (fun a => liftEmptyProgram _ (cont a)) =
        OracleComp.query (spec := probOracleSpec OracleSpec.empty) (.inl k) >>= cont
      rw [ProbOracleComp.sample_unifFin]
      exact bind_congr ih
    · exact Empty.elim e
/-- Lift an interactive machine `M : UC.Machine L E` over an arbitrary right interface `R`. -/
@[expose] def liftLeftMachine (M : UC.Machine L E) (R : ιR → Type) :
    UC.Machine (L ⊕ₒ R) (E ⊕ₒ R) where
  State := M.State
  init := M.init
  handle
    | .inl q => fun s => liftLeftProgram R ((M.handle q).run s)
    | .inr r => StateT.lift (ProbOracleComp.query (spec := L ⊕ₒ R) (.inr r))

private theorem runFrom_interpret_map_state (M₁ : UC.Machine I E₁) (M₂ : UC.Machine I E₂)
    (h₁ : (q : ιK) → ProbOracleComp E₁ (K q)) (h₂ : (q : ιK) → ProbOracleComp E₂ (K q))
    (f : M₂.State → M₁.State)
    (hstep : ∀ q s, M₁.runFrom (h₁ q) (f s) = Prod.map _root_.id f <$> M₂.runFrom (h₂ q) s)
    (prog : ProbOracleComp K α) (s : M₂.State) :
    M₁.runFrom (OracleComp.interpret
        (sumHandler (fun k => OracleComp.query (spec := probOracleSpec E₁) (.inl k)) h₁) prog)
        (f s) =
      Prod.map _root_.id f <$> M₂.runFrom (OracleComp.interpret
        (sumHandler (fun k => OracleComp.query (spec := probOracleSpec E₂) (.inl k)) h₂) prog)
        s := by
  have h := UC.Machine.runFrom_interpret_intertwine M₁ M₂ h₁ h₂ (fun _ => True)
    (fun s₁ s₂ => s₁ = f s₂) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (f s) s rfl pure (fun p => pure (Prod.map _root_.id f p)) (fun _ _ _ h => h ▸ rfl)
    (fun q _ s₂' _ _ _ hs hcont => by
      subst hs
      rw [hstep q s₂', bind_map_left]
      exact bind_congr fun ⟨r, s₂''⟩ => hcont r (f s₂'') s₂'' rfl)
  simpa only [bind_pure, map_eq_pure_bind] using h

private theorem runFrom_liftLeftMachine_liftLeftProgram {ιL₁ ιL₂ : Type}
    {L₁ : ιL₁ → Type} {L₂ : ιL₂ → Type} (M : UC.Machine L₂ L₁) (R : ιR → Type)
    (p : ProbOracleComp L₁ α) (s : M.State) :
    (liftLeftMachine M R).runFrom (liftLeftProgram R p) s = liftLeftProgram R (M.runFrom p s) := by
  induction p using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | e
    · have h₁ : liftLeftProgram R (OracleComp.query (spec := probOracleSpec L₁) (.inl k)) =
          ProbOracleComp.sample (ProbComp.unifFin k) :=
        liftLeftProgram_sample R (ProbComp.unifFin k)
      have h₂ : M.runFrom (OracleComp.query (spec := probOracleSpec L₁) (.inl k)) s =
          (fun a => (a, s)) <$> ProbOracleComp.sample (ProbComp.unifFin k) :=
        M.runFrom_sample (ProbComp.unifFin k) s
      rw [liftLeftProgram_bind, h₁, UC.Machine.runFrom_bind, h₂, liftLeftProgram_bind,
        liftLeftProgram_map, liftLeftProgram_sample, bind_map_left]
      erw [UC.Machine.runFrom_bind, UC.Machine.runFrom_sample, bind_map_left]
      exact bind_congr fun a => ih a s
    · rw [liftLeftProgram_bind, UC.Machine.runFrom_bind, liftLeftProgram_bind]
      erw [UC.Machine.runFrom_bind, liftLeftProgram_query, UC.Machine.runFrom_query,
        UC.Machine.runFrom_query]
      exact bind_congr fun x => ih x.1 x.2
/-- Left-lifting the forwarding machine yields the forwarding machine on the sum interface. -/
@[simp, scoped grind =] theorem liftLeftMachine_id (L : ιL → Type) (R : ιR → Type) :
    liftLeftMachine (UC.Machine.id L) R = UC.Machine.id (L ⊕ₒ R) := by
  simp only [liftLeftMachine, UC.Machine.id]
  congr 1 with q s : 2
  rcases q with q | _
  · change liftLeftProgram R ((fun a => (a, s)) <$> ProbOracleComp.query q) = _
    rw [liftLeftProgram_map, liftLeftProgram_query]
    rfl
  · rfl
/-- Left-lifting a sequential composition of machines composes the left-lifted machines. -/
@[scoped grind =] theorem liftLeftMachine_comp {ιJ : Type} {J : ιJ → Type}
    (A : UC.Machine J E) (P : UC.Machine L J) (R : ιR → Type) :
    liftLeftMachine (A.comp P) R = (liftLeftMachine A R).comp (liftLeftMachine P R) := by
  simp only [liftLeftMachine, UC.Machine.comp]
  congr 1 with q s : 2
  rcases q with e | r
  · change liftLeftProgram R (Equiv.prodAssoc _ _ _ <$> P.runFrom ((A.handle e).run s.1) s.2) =
      Equiv.prodAssoc _ _ _ <$> (liftLeftMachine P R).runFrom
        (liftLeftProgram R ((A.handle e).run s.1)) s.2
    rw [runFrom_liftLeftMachine_liftLeftProgram, liftLeftProgram_map]
    rfl
  · simp only [StateT.lift, StateT.run, bind_pure_comp]
    erw [UC.Machine.runFrom_map, UC.Machine.runFrom_query]
    simp only [StateT.lift, StateT.run, bind_pure_comp, Functor.map_map]
    rfl
private theorem eval_run_eq_of_map_state (M₁ M₂ : UC.Machine OracleSpec.empty E)
    (f : M₂.State → M₁.State) (hinit : M₂.init.eval.map f = M₁.init.eval)
    (hhandle : ∀ q s, (M₁.handle q).run (f s) = Prod.map _root_.id f <$> (M₂.handle q).run s)
    (prog : ProbOracleComp E α) : (M₁.run prog).eval = (M₂.run prog).eval := by
  rw [UC.Machine.eval_run_eq_bind_closeEval, UC.Machine.eval_run_eq_bind_closeEval, ← hinit,
    PMF.bind_map]
  refine congrArg (PMF.bind M₂.init.eval) (funext fun s => ?_)
  dsimp only [Function.comp_apply]
  rw [UC.Machine.runFrom_map_state M₁ M₂ f hhandle prog s, UC.Machine.closeEval_map, PMF.map_comp]
  rfl
private theorem closeEval_runFrom_pure_step (M : UC.Machine OracleSpec.empty E) {q : ιE}
    {s s' : M.State} {r : E q} (hstep : (M.handle q).run s = pure (r, s'))
    (cont : E q → ProbOracleComp E α) :
    (UC.Machine.closeEval
      (M.runFrom (OracleComp.query (spec := probOracleSpec E) (.inr q) >>= cont) s)).map Prod.fst =
      (UC.Machine.closeEval (M.runFrom (cont r) s')).map Prod.fst := by
  erw [UC.Machine.runFrom_bind, UC.Machine.runFrom_query, hstep, pure_bind]
private theorem closeEval_runFrom_coin (M : UC.Machine OracleSpec.empty E) (n : ℕ) (s : M.State)
    (cont : probOracleSpec E (.inl n) → ProbOracleComp E α) :
    (UC.Machine.closeEval
      (M.runFrom (OracleComp.query (spec := probOracleSpec E) (.inl n) >>= cont) s)).map Prod.fst =
      (ProbComp.unifFin n).eval.bind fun x =>
        (UC.Machine.closeEval (M.runFrom (cont x) s)).map Prod.fst := by
  erw [UC.Machine.runFrom_bind, UC.Machine.runFrom_query_inl, bind_map_left,
    UC.Machine.closeEval_bind, UC.Machine.closeEval_sample, PMF.map_bind]
private theorem eval_run_eq_bind_fst (M : UC.Machine OracleSpec.empty E) {γ : Type}
    (μ : PMF γ) (g : γ → M.State) (hinit : M.init.eval = μ.bind (fun k => PMF.pure (g k)))
    (p : ProbOracleComp E α) :
    (M.run p).eval = μ.bind fun k => (UC.Machine.closeEval (M.runFrom p (g k))).map Prod.fst := by
  rw [UC.Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_bind]
  exact congrArg (PMF.bind μ) (funext fun _ => PMF.pure_bind _ _)
private theorem init_par_swap {α₁ α₂ β₁ β₂ : Type}
    (p₁ : ProbComp α₁) (p₂ : ProbComp α₂) (q₁ : ProbComp β₁) (q₂ : ProbComp β₂) :
    ((p₁ >>= fun a₁ => q₁ >>= fun b₁ => pure (b₁, a₁)) >>= fun x₁ =>
      (p₂ >>= fun a₂ => q₂ >>= fun b₂ => pure (b₂, a₂)) >>= fun x₂ => pure (x₁, x₂)).eval.map
      (fun ((b₁, a₁), (b₂, a₂)) => ((b₁, b₂), (a₁, a₂))) =
    ((p₁ >>= fun a₁ => p₂ >>= fun a₂ => pure (a₁, a₂)) >>= fun a =>
      (q₁ >>= fun b₁ => q₂ >>= fun b₂ => pure (b₁, b₂)) >>= fun b => pure (b, a)).eval := by
  simp only [pmf_norm]
  pmf_swap

end Lifting

/-! ### Core Constructive Cryptography objects and algebra -/

/-- A probabilistic interactive resource exporting the oracle interface `E`. -/
structure Resource {ιE : Type} (E : ιE → Type) : Type 1 where
  /-- The underlying closed interactive machine implementing the resource. -/
  machine : UC.Machine OracleSpec.empty E
/-- An interface-transforming converter importing `I` and exporting `E`. -/
structure Converter {ιI ιE : Type} (I : ιI → Type) (E : ιE → Type) : Type 1 where
  /-- The underlying interactive machine translating queries of `E` into calls to `I`. -/
  machine : UC.Machine I E
/-- A probabilistic interactive distinguisher interacting with `E` and outputting a decision bit. -/
structure Distinguisher {ιE : Type} (E : ιE → Type) : Type where
  /-- The interactive oracle program run by the distinguisher. -/
  program : ProbOracleComp E Bool

section CoreAlgebra

variable {ιI ιJ ιE ι₁ ι₂ ιI₁ ιI₂ ιE₁ ιE₂ : Type}
  {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}
  {I₁ : ιI₁ → Type} {I₂ : ιI₂ → Type} {O₁ : ιE₁ → Type} {O₂ : ιE₂ → Type}

/-- The identity converter forwarding every query of `E` unchanged. -/
@[expose] def Converter.id (E : ιE → Type) : Converter E E := ⟨UC.Machine.id E⟩
/-- Sequential composition `π₂.comp π₁`: answers `E` by running `π₂` on top of `π₁`. -/
@[expose] def Converter.comp (π₂ : Converter J E) (π₁ : Converter I J) : Converter I E :=
  ⟨π₂.machine.comp π₁.machine⟩
/-- Attach converter `π : Converter I E` to resource `R : Resource I`. -/
@[expose] def Converter.attach (π : Converter I E) (R : Resource I) : Resource E :=
  ⟨π.machine.comp R.machine⟩

/-- Parallel composition of two independent resources `R₁` and `R₂` over `E₁ ⊕ₒ E₂`. -/
@[expose] def Resource.par (R₁ : Resource E₁) (R₂ : Resource E₂) : Resource (E₁ ⊕ₒ E₂) :=
  ⟨{ State := R₁.machine.State × R₂.machine.State
     init := R₁.machine.init >>= fun s₁ => R₂.machine.init >>= fun s₂ => pure (s₁, s₂)
     handle
       | .inl q₁ => fun s => (fun p => (p.1, (p.2, s.2))) <$> (R₁.machine.handle q₁).run s.1
       | .inr q₂ => fun s => (fun p => (p.1, (s.1, p.2))) <$> (R₂.machine.handle q₂).run s.2 }⟩
/-- Parallel composition of two independent converters `π₁` and `π₂` over `I₁ ⊕ₒ I₂`. -/
@[expose] def Converter.par (π₁ : Converter I₁ O₁) (π₂ : Converter I₂ O₂) :
    Converter (I₁ ⊕ₒ I₂) (O₁ ⊕ₒ O₂) :=
  ⟨{ State := π₁.machine.State × π₂.machine.State
     init := π₁.machine.init >>= fun s₁ => π₂.machine.init >>= fun s₂ => pure (s₁, s₂)
     handle
       | .inl q₁ => fun s =>
           (fun p => (p.1, (p.2, s.2))) <$> liftLeftProgram I₂ ((π₁.machine.handle q₁).run s.1)
       | .inr q₂ => fun s => (fun p => (p.1, (s.1, p.2))) <$>
           UC.Machine.liftRightProgram I₁ ((π₂.machine.handle q₂).run s.2) }⟩
/-- Converter attaching an independent side resource `R₂` on the right of interface `E₁`. -/
@[expose] def Converter.withRight (E₁ : ι₁ → Type) (R₂ : Resource E₂) :
    Converter E₁ (E₁ ⊕ₒ E₂) :=
  ⟨{ State := R₂.machine.State, init := R₂.machine.init
     handle | .inl q₁ => StateT.lift (ProbOracleComp.query (spec := E₁) q₁)
            | .inr q₂ => fun s₂ => liftEmptyProgram E₁ ((R₂.machine.handle q₂).run s₂) }⟩
/-- Converter attaching an independent side resource `R₁` on the left of interface `E₂`. -/
@[expose] def Converter.withLeft (R₁ : Resource E₁) (E₂ : ι₂ → Type) :
    Converter E₂ (E₁ ⊕ₒ E₂) :=
  ⟨{ State := R₁.machine.State, init := R₁.machine.init
     handle | .inl q₁ => fun s₁ => liftEmptyProgram E₂ ((R₁.machine.handle q₁).run s₁)
            | .inr q₂ => StateT.lift (ProbOracleComp.query (spec := E₂) q₂) }⟩

/-- Closed Boolean probabilistic program obtained by running distinguisher `D` against `R`. -/
@[expose] def Distinguisher.run (D : Distinguisher E) (R : Resource E) : ProbComp Bool :=
  R.machine.run D.program
/-- Boolean security game (`PMF Bool`) obtained by evaluating distinguisher `D` against `R`. -/
@[expose] noncomputable def Distinguisher.exec (D : Distinguisher E) (R : Resource E) : Game :=
  (D.run R).eval
/-- Distinguishing advantage `|Pr[D(R) = true] - Pr[D(S) = true]|` in `ℝ≥0`. -/
@[expose] noncomputable def distAdvantage (D : Distinguisher E) (R S : Resource E) : ℝ≥0 :=
  Game.advantage (D.exec R) (D.exec S)
/-- Absorb converter `π` into distinguisher `D`, yielding a distinguisher for interface `I`. -/
@[expose] def Distinguisher.precomp (D : Distinguisher E) (π : Converter I E) : Distinguisher I :=
  ⟨π.machine.link D.program⟩
/-- Absorb a parallel right-hand resource `R₂` into distinguisher `D` on `E₁ ⊕ₒ E₂`. -/
@[expose] def Distinguisher.liftLeft (D : Distinguisher (E₁ ⊕ₒ E₂)) (R₂ : Resource E₂) :
    Distinguisher E₁ := D.precomp (Converter.withRight E₁ R₂)
/-- Absorb a parallel left-hand resource `R₁` into distinguisher `D` on `E₁ ⊕ₒ E₂`. -/
@[expose] def Distinguisher.liftRight (R₁ : Resource E₁) (D : Distinguisher (E₁ ⊕ₒ E₂)) :
    Distinguisher E₂ := D.precomp (Converter.withLeft R₁ E₂)
/-- Behavioral equivalence of two resources: every distinguisher induces the same game. -/
@[expose] def Resource.Equiv (R S : Resource E) : Prop := ∀ D : Distinguisher E, D.exec R = D.exec S

/-- Sequential converter composition `π₂ ∘ᶜ π₁`. -/
scoped infixr:90 " ∘ᶜ " => Converter.comp
/-- Parallel resource composition `R₁ ∥ᵣ R₂`. -/
scoped infixr:70 " ∥ᵣ " => Resource.par
/-- Parallel converter composition `π₁ ∥ᶜ π₂`. -/
scoped infixr:70 " ∥ᶜ " => Converter.par

/-! #### Algebraic and pseudometric laws -/

/-- Attaching the identity converter leaves every distinguisher game unchanged. -/
@[simp, scoped grind =] theorem exec_attach_id (D : Distinguisher E) (R : Resource E) :
    D.exec ((Converter.id E).attach R) = D.exec R := by
  simp only [Distinguisher.exec, Distinguisher.run, Converter.attach, Converter.id,
    UC.Machine.run_comp, UC.Machine.link_id]
/-- Attaching a sequential composition preserves every distinguisher game. -/
@[simp, scoped grind =] theorem exec_attach_comp (D : Distinguisher E)
    (π₂ : Converter J E) (π₁ : Converter I J) (R : Resource I) :
    D.exec ((π₂.comp π₁).attach R) = D.exec (π₂.attach (π₁.attach R)) := by
  simp only [Distinguisher.exec, Distinguisher.run, Converter.attach, Converter.comp,
    UC.Machine.run_comp, UC.Machine.link_comp]
/-- Game evaluation of `D.precomp π` against `R` equals evaluation of `D` against `π.attach R`. -/
@[simp, scoped grind =] theorem exec_precomp (D : Distinguisher E)
    (π : Converter I E) (R : Resource I) : (D.precomp π).exec R = D.exec (π.attach R) := by
  simp only [Distinguisher.exec, Distinguisher.run, Distinguisher.precomp, Converter.attach,
    UC.Machine.run_comp]
/-- Absorbing converter `π` into distinguisher `D` preserves distinguishing advantage exactly. -/
@[simp, scoped grind =] theorem distAdvantage_precomp (D : Distinguisher E)
    (π : Converter I E) (R S : Resource I) :
    distAdvantage (D.precomp π) R S = distAdvantage D (π.attach R) (π.attach S) := by
  simp only [distAdvantage, exec_precomp]
/-- A resource has zero distinguishing advantage against itself. -/
@[simp, scoped grind =] theorem distAdvantage_self (D : Distinguisher E) (R : Resource E) :
    distAdvantage D R R = 0 := Game.advantage_self _
/-- Distinguishing advantage is symmetric. -/
@[scoped grind =] theorem distAdvantage_comm (D : Distinguisher E) (R S : Resource E) :
    distAdvantage D R S = distAdvantage D S R := Game.advantage_comm _ _
/-- Distinguishing advantage is at most `1`. -/
theorem distAdvantage_le_one (D : Distinguisher E) (R S : Resource E) :
    distAdvantage D R S ≤ 1 := Game.advantage_le_one _ _
scoped grind_pattern distAdvantage_le_one => distAdvantage D R S
/-- Triangle inequality for distinguishing advantage. -/
theorem distAdvantage_triangle (D : Distinguisher E) (R S T : Resource E) :
    distAdvantage D R T ≤ distAdvantage D R S + distAdvantage D S T :=
  Game.advantage_triangle _ _ _
/-- Equal distinguisher output distributions imply zero distinguishing advantage. -/
@[scoped grind =] theorem distAdvantage_eq_zero_of_exec_eq {D : Distinguisher E} {R S : Resource E}
    (h : D.exec R = D.exec S) : distAdvantage D R S = 0 := by
  rw [distAdvantage, h, Game.advantage_self]

private theorem exec_attach_eq_of_map_state (π₁ π₂ : Converter I E) (R : Resource I)
    (f : π₂.machine.State → π₁.machine.State)
    (hinit : π₂.machine.init.eval.map f = π₁.machine.init.eval)
    (hhandle : ∀ q s,
      (π₁.machine.handle q).run (f s) = Prod.map _root_.id f <$> (π₂.machine.handle q).run s)
    (D : Distinguisher E) : D.exec (π₁.attach R) = D.exec (π₂.attach R) := by
  refine eval_run_eq_of_map_state (π₁.attach R).machine (π₂.attach R).machine
    (Prod.map f _root_.id) ?_ ?_ D.program
  · simp only [Converter.attach, UC.Machine.comp, pmf_norm]
    refine congrArg (PMF.bind R.machine.init.eval) (funext fun _ => ?_)
    rw [← hinit, PMF.bind_map]
    rfl
  · intro q ⟨sπ, sR⟩
    change Equiv.prodAssoc _ _ _ <$> R.machine.runFrom ((π₁.machine.handle q).run (f sπ)) sR =
      Prod.map _root_.id (Prod.map f _root_.id) <$>
        (Equiv.prodAssoc _ _ _ <$> R.machine.runFrom ((π₂.machine.handle q).run sπ) sR)
    rw [hhandle q sπ, UC.Machine.runFrom_map, Functor.map_map, Functor.map_map]
    rfl
private theorem runFrom_par_liftLeftProgram {α : Type} (R₁ : Resource I₁) (R₂ : Resource I₂)
    (prog : ProbOracleComp I₁ α) (s₁ : R₁.machine.State) (s₂ : R₂.machine.State) :
    (R₁.par R₂).machine.runFrom (liftLeftProgram I₂ prog) ((s₁, s₂) : (R₁.par R₂).machine.State) =
      Prod.map _root_.id (fun s => ((s, s₂) : (R₁.par R₂).machine.State)) <$>
        R₁.machine.runFrom prog s₁ := by
  have hsum : sumHandler (fun k => OracleComp.query (spec := probOracleSpec I₁) (.inl k))
      ProbOracleComp.query = OracleComp.query := funext fun q => by cases q <;> rfl
  have h := runFrom_interpret_map_state (R₁.par R₂).machine R₁.machine
    (fun q => ProbOracleComp.query (.inl q)) ProbOracleComp.query (fun s => (s, s₂))
    (fun _ _ => by erw [UC.Machine.runFrom_query, UC.Machine.runFrom_query]
                   rfl) prog s₁
  rwa [hsum, OracleComp.interpret_query_eq_self] at h
private theorem runFrom_par_liftRightProgram {α : Type} (R₁ : Resource I₁) (R₂ : Resource I₂)
    (prog : ProbOracleComp I₂ α) (s₁ : R₁.machine.State) (s₂ : R₂.machine.State) :
    (R₁.par R₂).machine.runFrom (UC.Machine.liftRightProgram I₁ prog)
        ((s₁, s₂) : (R₁.par R₂).machine.State) =
      Prod.map _root_.id (fun s => ((s₁, s) : (R₁.par R₂).machine.State)) <$>
        R₂.machine.runFrom prog s₂ := by
  have hsum : sumHandler (fun k => OracleComp.query (spec := probOracleSpec I₂) (.inl k))
      ProbOracleComp.query = OracleComp.query := funext fun q => by cases q <;> rfl
  have h := runFrom_interpret_map_state (R₁.par R₂).machine R₂.machine
    (fun q => ProbOracleComp.query (.inr q)) ProbOracleComp.query (fun s => (s₁, s))
    (fun _ _ => by erw [UC.Machine.runFrom_query, UC.Machine.runFrom_query]
                   rfl) prog s₂
  rwa [hsum, OracleComp.interpret_query_eq_self] at h
/-- Parallel interchange: `(π₁ ∥ᶜ π₂).attach (R₁ ∥ᵣ R₂)` matches `(π₁ R₁) ∥ᵣ (π₂ R₂)`. -/
@[simp, scoped grind =] theorem exec_attach_par (D : Distinguisher (O₁ ⊕ₒ O₂))
    (π₁ : Converter I₁ O₁) (π₂ : Converter I₂ O₂) (R₁ : Resource I₁) (R₂ : Resource I₂) :
    D.exec ((π₁.par π₂).attach (R₁.par R₂)) = D.exec ((π₁.attach R₁).par (π₂.attach R₂)) := by
  let f : (π₁.machine.State × R₁.machine.State) × (π₂.machine.State × R₂.machine.State) →
      (π₁.machine.State × π₂.machine.State) × (R₁.machine.State × R₂.machine.State) :=
    fun ((sπ₁, sR₁), (sπ₂, sR₂)) => ((sπ₁, sπ₂), (sR₁, sR₂))
  refine eval_run_eq_of_map_state _ _ f (init_par_swap _ _ _ _) ?_ D.program
  intro q ⟨⟨sπ₁, sR₁⟩, ⟨sπ₂, sR₂⟩⟩
  rcases q with q₁ | q₂
  · change Equiv.prodAssoc _ _ _ <$> (R₁.par R₂).machine.runFrom
        ((fun p => (p.1, (p.2, sπ₂))) <$> liftLeftProgram I₂ ((π₁.machine.handle q₁).run sπ₁))
        ((sR₁, sR₂) : (R₁.par R₂).machine.State) = _
    erw [UC.Machine.runFrom_map, runFrom_par_liftLeftProgram, Functor.map_map, Functor.map_map,
      Functor.map_map, Functor.map_map]
    rfl
  · change Equiv.prodAssoc _ _ _ <$> (R₁.par R₂).machine.runFrom
        ((fun p => (p.1, (sπ₁, p.2))) <$>
          UC.Machine.liftRightProgram I₁ ((π₂.machine.handle q₂).run sπ₂))
        ((sR₁, sR₂) : (R₁.par R₂).machine.State) = _
    erw [UC.Machine.runFrom_map, runFrom_par_liftRightProgram, Functor.map_map, Functor.map_map,
      Functor.map_map, Functor.map_map]
    rfl
/-- Evaluating `D.liftLeft R₂` against `R₁` equals evaluating `D` against `R₁ ∥ᵣ R₂`. -/
@[simp, scoped grind =] theorem exec_liftLeft (D : Distinguisher (E₁ ⊕ₒ E₂))
    (R₁ : Resource E₁) (R₂ : Resource E₂) : (D.liftLeft R₂).exec R₁ = D.exec (R₁.par R₂) := by
  rw [Distinguisher.liftLeft, exec_precomp]
  let f : R₁.machine.State × R₂.machine.State → R₂.machine.State × R₁.machine.State := Prod.swap
  refine eval_run_eq_of_map_state _ _ f (by simp only [Resource.par, Converter.attach,
    Converter.withRight, UC.Machine.comp, pmf_norm, f, Prod.swap]) ?_ D.program
  intro q ⟨s₁, s₂⟩
  rcases q with q₁ | q₂
  · change Equiv.prodAssoc _ _ _ <$> R₁.machine.runFrom
        ((StateT.lift (ProbOracleComp.query q₁)).run s₂) s₁ =
      Prod.map _root_.id f <$> ((fun p => (p.1, (p.2, s₂))) <$> (R₁.machine.handle q₁).run s₁)
    rw [StateT.run_lift, bind_pure_comp, UC.Machine.runFrom_map, UC.Machine.runFrom_query,
      Functor.map_map, Functor.map_map]
    rfl
  · change Equiv.prodAssoc _ _ _ <$>
        R₁.machine.runFrom (liftEmptyProgram E₁ ((R₂.machine.handle q₂).run s₂)) s₁ =
      Prod.map _root_.id f <$> ((fun p => (p.1, (s₁, p.2))) <$> (R₂.machine.handle q₂).run s₂)
    simp only [liftEmptyProgram, UC.Machine.runFrom_sample, Functor.map_map]
    change _ = (fun p => (p.1, (p.2, s₁))) <$> (R₂.machine.handle q₂).run s₂
    conv_rhs => rw [← liftEmptyProgram_empty ((R₂.machine.handle q₂).run s₂)]
    rfl
/-- Evaluating `D.liftRight R₁` against `R₂` equals evaluating `D` against `R₁ ∥ᵣ R₂`. -/
@[simp, scoped grind =] theorem exec_liftRight (R₁ : Resource E₁)
    (D : Distinguisher (E₁ ⊕ₒ E₂)) (R₂ : Resource E₂) :
    (D.liftRight R₁).exec R₂ = D.exec (R₁.par R₂) := by
  rw [Distinguisher.liftRight, exec_precomp]
  let f : R₁.machine.State × R₂.machine.State → R₁.machine.State × R₂.machine.State := _root_.id
  refine eval_run_eq_of_map_state _ _ f ?_ ?_ D.program
  · change (R₁.machine.init >>= fun s₁ => R₂.machine.init >>= fun s₂ => pure (s₁, s₂)).eval.map f =
      (R₂.machine.init >>= fun s₂ => R₁.machine.init >>= fun s₁ => pure (s₁, s₂)).eval
    simp only [pmf_norm, f]
    pmf_swap
  · intro q ⟨s₁, s₂⟩
    rcases q with q₁ | q₂
    · change Equiv.prodAssoc _ _ _ <$>
          R₂.machine.runFrom (liftEmptyProgram E₂ ((R₁.machine.handle q₁).run s₁)) s₂ =
        Prod.map _root_.id f <$> ((fun p => (p.1, (p.2, s₂))) <$> (R₁.machine.handle q₁).run s₁)
      simp only [liftEmptyProgram, UC.Machine.runFrom_sample, Functor.map_map]
      change _ = (fun p => (p.1, (p.2, s₂))) <$> (R₁.machine.handle q₁).run s₁
      conv_rhs => rw [← liftEmptyProgram_empty ((R₁.machine.handle q₁).run s₁)]
      rfl
    · change Equiv.prodAssoc _ _ _ <$> R₂.machine.runFrom
          ((StateT.lift (ProbOracleComp.query q₂)).run s₁) s₂ =
        Prod.map _root_.id f <$> ((fun p => (p.1, (s₁, p.2))) <$> (R₂.machine.handle q₂).run s₂)
      rw [StateT.run_lift, bind_pure_comp, UC.Machine.runFrom_map, UC.Machine.runFrom_query,
        Functor.map_map, Functor.map_map]
      rfl
/-- Absorbing a right-hand parallel resource `R₂` into `D` preserves advantage exactly. -/
@[simp, scoped grind =] theorem distAdvantage_liftLeft (D : Distinguisher (E₁ ⊕ₒ E₂))
    (R₁ S₁ : Resource E₁) (R₂ : Resource E₂) :
    distAdvantage (D.liftLeft R₂) R₁ S₁ = distAdvantage D (R₁.par R₂) (S₁.par R₂) := by
  simp only [distAdvantage, exec_liftLeft]
/-- Absorbing a left-hand parallel resource `R₁` into `D` preserves advantage exactly. -/
@[simp, scoped grind =] theorem distAdvantage_liftRight (R₁ : Resource E₁)
    (D : Distinguisher (E₁ ⊕ₒ E₂)) (R₂ S₂ : Resource E₂) :
    distAdvantage (D.liftRight R₁) R₂ S₂ = distAdvantage D (R₁.par R₂) (R₁.par S₂) := by
  simp only [distAdvantage, exec_liftRight]
/-- Attaching the identity converter yields a behaviorally equivalent resource. -/
theorem attach_id (R : Resource E) : Resource.Equiv ((Converter.id E).attach R) R :=
  fun D => exec_attach_id D R
/-- Attaching a sequential composition is behaviorally equivalent to nested attachment. -/
theorem attach_comp (π₂ : Converter J E) (π₁ : Converter I J) (R : Resource I) :
    Resource.Equiv ((π₂.comp π₁).attach R) (π₂.attach (π₁.attach R)) :=
  fun D => exec_attach_comp D π₂ π₁ R
/-- Parallel interchange as behavioral equivalence: `(π₁ ∥ᶜ π₂) (R₁ ∥ᵣ R₂) ≈ (π₁ R₁) ∥ᵣ (π₂ R₂)`. -/
theorem attach_par (π₁ : Converter I₁ O₁) (π₂ : Converter I₂ O₂)
    (R₁ : Resource I₁) (R₂ : Resource I₂) :
    Resource.Equiv ((π₁.par π₂).attach (R₁.par R₂)) ((π₁.attach R₁).par (π₂.attach R₂)) :=
  fun D => exec_attach_par D π₁ π₂ R₁ R₂

end CoreAlgebra

/-! ### Two-interface resources, construction relation, and composition theorems -/

section TwoInterface

variable {ιH₁ ιH₂ ιH₃ ιE₁ ιE₂ ιE₃ ιH₁' ιH₂' ιE₁' ιE₂' : Type}
  {H₁ : ιH₁ → Type} {H₂ : ιH₂ → Type} {H₃ : ιH₃ → Type}
  {E₁ : ιE₁ → Type} {E₂ : ιE₂ → Type} {E₃ : ιE₃ → Type}
  {H₁' : ιH₁' → Type} {H₂' : ιH₂' → Type} {E₁' : ιE₁' → Type} {E₂' : ιE₂' → Type}

/-- Lift a converter `π` on the honest (left) interface past adversarial interface `E`. -/
@[expose] def Converter.liftLeft (π : Converter H₁ H₂) (E : ιE₁ → Type) :
    Converter (H₁ ⊕ₒ E) (H₂ ⊕ₒ E) := ⟨liftLeftMachine π.machine E⟩
/-- Lift a converter `σ` on the adversarial (right) interface past honest interface `H`. -/
@[expose] def Converter.liftRight (H : ιH₁ → Type) (σ : Converter E₁ E₂) :
    Converter (H ⊕ₒ E₁) (H ⊕ₒ E₂) := ⟨UC.Machine.liftRight H σ.machine⟩
/-- Attach protocol converter `π` to the honest (left) interface of `R`. -/
@[expose] def Converter.attachLeft (π : Converter H₁ H₂) (R : Resource (H₁ ⊕ₒ E₁)) :
    Resource (H₂ ⊕ₒ E₁) := (π.liftLeft E₁).attach R
/-- Attach simulator converter `σ` to the adversarial (right) interface of `R`. -/
@[expose] def Converter.attachRight (σ : Converter E₁ E₂) (R : Resource (H₁ ⊕ₒ E₁)) :
    Resource (H₁ ⊕ₒ E₂) := (σ.liftRight H₁).attach R

/-- Wire-reassociation converter `(H₁ ⊕ₒ E₁) ⊕ₒ (H₂ ⊕ₒ E₂) → (H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)`. -/
@[expose] def Converter.reassocTwo :
    Converter ((H₁ ⊕ₒ E₁) ⊕ₒ (H₂ ⊕ₒ E₂)) ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)) :=
  ⟨{ State := PUnit, init := pure PUnit.unit
     handle | .inl (.inl h₁) => StateT.lift (ProbOracleComp.query (Sum.inl (Sum.inl h₁)))
            | .inl (.inr h₂) => StateT.lift (ProbOracleComp.query (Sum.inr (Sum.inl h₂)))
            | .inr (.inl e₁) => StateT.lift (ProbOracleComp.query (Sum.inl (Sum.inr e₁)))
            | .inr (.inr e₂) => StateT.lift (ProbOracleComp.query (Sum.inr (Sum.inr e₂))) }⟩
/-- Parallel composition of two-interface resources, grouping honest and adversarial ports. -/
@[expose] def Resource.parTwo (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂)) :
    Resource ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)) :=
  ⟨{ State := R₁.machine.State × R₂.machine.State
     init := R₁.machine.init >>= fun s₁ => R₂.machine.init >>= fun s₂ => pure (s₁, s₂)
     handle
       | .inl (.inl h₁) => fun s =>
           (fun p => (p.1, (p.2, s.2))) <$> (R₁.machine.handle (.inl h₁)).run s.1
       | .inl (.inr h₂) => fun s =>
           (fun p => (p.1, (s.1, p.2))) <$> (R₂.machine.handle (.inl h₂)).run s.2
       | .inr (.inl e₁) => fun s =>
           (fun p => (p.1, (p.2, s.2))) <$> (R₁.machine.handle (.inr e₁)).run s.1
       | .inr (.inr e₂) => fun s =>
           (fun p => (p.1, (s.1, p.2))) <$> (R₂.machine.handle (.inr e₂)).run s.2 }⟩

/-- Absorb a parallel right-hand two-interface resource `R₂` into distinguisher `D`. -/
@[expose] def Distinguisher.liftLeftTwo (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)))
    (R₂ : Resource (H₂ ⊕ₒ E₂)) : Distinguisher (H₁ ⊕ₒ E₁) :=
  (D.precomp Converter.reassocTwo).liftLeft R₂
/-- Absorb a parallel left-hand two-interface resource `R₁` into distinguisher `D`. -/
@[expose] def Distinguisher.liftRightTwo (R₁ : Resource (H₁ ⊕ₒ E₁))
    (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂))) : Distinguisher (H₂ ⊕ₒ E₂) :=
  (D.precomp Converter.reassocTwo).liftRight R₁
/-- Attaching the identity converter on the honest side preserves `exec`. -/
@[simp, scoped grind =] theorem exec_attachLeft_id (D : Distinguisher (H₁ ⊕ₒ E₁))
    (R : Resource (H₁ ⊕ₒ E₁)) : D.exec ((Converter.id H₁).attachLeft R) = D.exec R := by
  simp only [Converter.attachLeft, Converter.liftLeft, Converter.id, liftLeftMachine_id]
  exact exec_attach_id D R
/-- Attaching the identity converter on the adversarial side preserves `exec`. -/
@[simp, scoped grind =] theorem exec_attachRight_id (D : Distinguisher (H₁ ⊕ₒ E₁))
    (R : Resource (H₁ ⊕ₒ E₁)) : D.exec ((Converter.id E₁).attachRight R) = D.exec R := by
  simp only [Converter.attachRight, Converter.liftRight, Converter.id, UC.Machine.liftRight_id]
  exact exec_attach_id D R
/-- Sequential honest-side attachment associates cleanly. -/
@[simp, scoped grind =] theorem exec_attachLeft_comp (D : Distinguisher (H₃ ⊕ₒ E₁))
    (π₂ : Converter H₂ H₃) (π₁ : Converter H₁ H₂) (R : Resource (H₁ ⊕ₒ E₁)) :
    D.exec ((π₂.comp π₁).attachLeft R) = D.exec (π₂.attachLeft (π₁.attachLeft R)) := by
  simp only [Converter.attachLeft, Converter.liftLeft, Converter.comp, liftLeftMachine_comp]
  exact exec_attach_comp D _ _ R
/-- Sequential adversarial-side attachment associates cleanly. -/
@[simp, scoped grind =] theorem exec_attachRight_comp (D : Distinguisher (H₁ ⊕ₒ E₃))
    (σ₂ : Converter E₂ E₃) (σ₁ : Converter E₁ E₂) (R : Resource (H₁ ⊕ₒ E₁)) :
    D.exec ((σ₂.comp σ₁).attachRight R) = D.exec (σ₂.attachRight (σ₁.attachRight R)) := by
  simp only [Converter.attachRight, Converter.liftRight, Converter.comp, UC.Machine.liftRight_comp]
  exact exec_attach_comp D _ _ R

private theorem exec_reassocTwo_par (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)))
    (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂)) :
    D.exec (Converter.reassocTwo.attach (R₁.par R₂)) = D.exec (R₁.parTwo R₂) := by
  let f : R₁.machine.State × R₂.machine.State → PUnit × (R₁.machine.State × R₂.machine.State) :=
    fun s => (PUnit.unit, s)
  refine eval_run_eq_of_map_state _ _ f (by simp only [Converter.reassocTwo, Converter.attach,
    Resource.par, Resource.parTwo, UC.Machine.comp, pmf_norm, f]) ?_ D.program
  intro q ⟨s₁, s₂⟩
  rcases q with (h₁ | h₂) | (e₁ | e₂) <;>
    · dsimp only [Converter.reassocTwo, Converter.attach, Resource.par, Resource.parTwo,
        UC.Machine.comp, StateT.run, StateT.lift, f]
      erw [bind_pure_comp, UC.Machine.runFrom_map, UC.Machine.runFrom_query,
        Functor.map_map, Functor.map_map]
/-- Absorbing a right-hand two-interface parallel resource preserves advantage exactly. -/
@[simp, scoped grind =] theorem distAdvantage_liftLeftTwo
    (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)))
    (R₁ S₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂)) :
    distAdvantage (D.liftLeftTwo R₂) R₁ S₁ = distAdvantage D (R₁.parTwo R₂) (S₁.parTwo R₂) := by
  simp only [distAdvantage, Distinguisher.liftLeftTwo, exec_liftLeft, exec_precomp,
    exec_reassocTwo_par]
/-- Absorbing a left-hand two-interface parallel resource preserves advantage exactly. -/
@[simp, scoped grind =] theorem distAdvantage_liftRightTwo
    (R₁ : Resource (H₁ ⊕ₒ E₁)) (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)))
    (R₂ S₂ : Resource (H₂ ⊕ₒ E₂)) :
    distAdvantage (D.liftRightTwo R₁) R₂ S₂ = distAdvantage D (R₁.parTwo R₂) (R₁.parTwo S₂) := by
  simp only [distAdvantage, Distinguisher.liftRightTwo, exec_liftRight, exec_precomp,
    exec_reassocTwo_par]

private theorem runFrom_forward_const {ιI ιE₁ ιK α : Type}
    {I : ιI → Type} {E₁ : ιE₁ → Type} {K : ιK → Type} (M : UC.Machine I E₁) (s : M.State)
    (h₁ : (q : ιK) → ProbOracleComp E₁ (K q)) (h₂ : (q : ιK) → ProbOracleComp I (K q))
    (hstep : ∀ q, M.runFrom (h₁ q) s = (fun a => (a, s)) <$> h₂ q) (prog : ProbOracleComp K α) :
    M.runFrom (OracleComp.interpret
        (sumHandler (fun k => OracleComp.query (spec := probOracleSpec E₁) (.inl k)) h₁) prog) s =
      (fun a => (a, s)) <$> OracleComp.interpret
        (sumHandler (fun k => OracleComp.query (spec := probOracleSpec I) (.inl k)) h₂) prog := by
  have h := runFrom_interpret_map_state M (UC.Machine.id I) h₁ h₂ (fun _ => s)
    (fun q _ => by
      erw [hstep q, UC.Machine.runFrom_id, Functor.map_map]
      rfl) prog PUnit.unit
  erw [h, UC.Machine.runFrom_id, Functor.map_map]
  rfl
/-- Left/right commutation: honest protocol attachment and adversarial simulation commute. -/
theorem exec_attachLeft_attachRight (D : Distinguisher (H₂ ⊕ₒ E₂))
    (π : Converter H₁ H₂) (σ : Converter E₁ E₂) (R : Resource (H₁ ⊕ₒ E₁)) :
    D.exec (π.attachLeft (σ.attachRight R)) = D.exec (σ.attachRight (π.attachLeft R)) := by
  rw [Converter.attachLeft, Converter.attachRight, ← exec_attach_comp,
    Converter.attachRight, Converter.attachLeft, ← exec_attach_comp]
  let f : σ.machine.State × π.machine.State → π.machine.State × σ.machine.State := Prod.swap
  refine exec_attach_eq_of_map_state _ _ R f ?_ ?_ D
  · change (π.machine.init >>= fun sπ => σ.machine.init >>= fun sσ => pure (sσ, sπ)).eval.map f =
      (σ.machine.init >>= fun sσ => π.machine.init >>= fun sπ => pure (sπ, sσ)).eval
    simp only [pmf_norm, f, Prod.swap]
    pmf_swap
  · intro q ⟨sσ, sπ⟩
    rcases q with h₂ | e₂
    · have hfwd := runFrom_forward_const (σ.liftRight H₁).machine sσ
        (fun h₁ => ProbOracleComp.query (Sum.inl h₁)) (fun h₁ => ProbOracleComp.query (Sum.inl h₁))
        (fun _ => by erw [UC.Machine.runFrom_query, StateT.run_lift, bind_pure_comp])
        ((π.machine.handle h₂).run sπ)
      change Equiv.prodAssoc _ _ _ <$>
          (σ.liftRight H₁).machine.runFrom (liftLeftProgram E₂ ((π.machine.handle h₂).run sπ)) sσ =
        Prod.map _root_.id f <$> (Equiv.prodAssoc _ _ _ <$> (π.liftLeft E₁).machine.runFrom
            ((StateT.lift (ProbOracleComp.query (.inl h₂))).run sσ) sπ)
      dsimp only [liftLeftProgram] at hfwd ⊢
      erw [hfwd, StateT.run_lift, bind_pure_comp, UC.Machine.runFrom_map, UC.Machine.runFrom_query,
        Functor.map_map, Functor.map_map, Functor.map_map]
      rfl
    · have hfwd := runFrom_forward_const (π.liftLeft E₁).machine sπ
        (fun e₁ => ProbOracleComp.query (Sum.inr e₁)) (fun e₁ => ProbOracleComp.query (Sum.inr e₁))
        (fun _ => by erw [UC.Machine.runFrom_query, StateT.run_lift, bind_pure_comp])
        ((σ.machine.handle e₂).run sσ)
      change Equiv.prodAssoc _ _ _ <$> (σ.liftRight H₁).machine.runFrom
            ((StateT.lift (ProbOracleComp.query (.inr e₂))).run sπ) sσ =
        Prod.map _root_.id f <$> (Equiv.prodAssoc _ _ _ <$> (π.liftLeft E₁).machine.runFrom
            (UC.Machine.liftRightProgram H₂ ((σ.machine.handle e₂).run sσ)) sπ)
      dsimp only [UC.Machine.liftRightProgram] at hfwd ⊢
      erw [hfwd, StateT.run_lift, bind_pure_comp, UC.Machine.runFrom_map, UC.Machine.runFrom_query,
        Functor.map_map, Functor.map_map, Functor.map_map]
      rfl
private theorem runFrom_parTwo_ll {α : Type} (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂))
    (p : ProbOracleComp H₁ α) (s₁ : R₁.machine.State) (s₂ : R₂.machine.State) :
    (R₁.parTwo R₂).machine.runFrom (liftLeftProgram (E₁ ⊕ₒ E₂) (liftLeftProgram H₂ p)) (s₁, s₂) =
      Prod.map _root_.id (fun s => (s, s₂)) <$> R₁.machine.runFrom (liftLeftProgram E₁ p) s₁ := by
  simp only [liftLeftProgram, OracleComp.interpret_interpret, OracleComp.interpret_sumHandler,
    OracleComp.interpret_query]
  exact runFrom_interpret_map_state (R₁.parTwo R₂).machine R₁.machine _ _ (fun s => (s, s₂))
    (fun _ _ => by erw [OracleComp.interpret_query, UC.Machine.runFrom_query,
      UC.Machine.runFrom_query]
                   rfl) p s₁
private theorem runFrom_parTwo_lr {α : Type} (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂))
    (p : ProbOracleComp H₂ α) (s₁ : R₁.machine.State) (s₂ : R₂.machine.State) :
    (R₁.parTwo R₂).machine.runFrom
        (liftLeftProgram (E₁ ⊕ₒ E₂) (UC.Machine.liftRightProgram H₁ p)) (s₁, s₂) =
      Prod.map _root_.id (fun s => (s₁, s)) <$> R₂.machine.runFrom (liftLeftProgram E₂ p) s₂ := by
  simp only [liftLeftProgram, UC.Machine.liftRightProgram, OracleComp.interpret_interpret,
    OracleComp.interpret_sumHandler, OracleComp.interpret_query]
  exact runFrom_interpret_map_state (R₁.parTwo R₂).machine R₂.machine _ _ (fun s => (s₁, s))
    (fun _ _ => by erw [OracleComp.interpret_query, UC.Machine.runFrom_query,
      UC.Machine.runFrom_query]
                   rfl) p s₂
private theorem runFrom_parTwo_rl {α : Type} (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂))
    (p : ProbOracleComp E₁ α) (s₁ : R₁.machine.State) (s₂ : R₂.machine.State) :
    (R₁.parTwo R₂).machine.runFrom
        (UC.Machine.liftRightProgram (H₁ ⊕ₒ H₂) (liftLeftProgram E₂ p)) (s₁, s₂) =
      Prod.map _root_.id (fun s => (s, s₂)) <$>
        R₁.machine.runFrom (UC.Machine.liftRightProgram H₁ p) s₁ := by
  simp only [liftLeftProgram, UC.Machine.liftRightProgram, OracleComp.interpret_interpret,
    OracleComp.interpret_sumHandler, OracleComp.interpret_query]
  exact runFrom_interpret_map_state (R₁.parTwo R₂).machine R₁.machine _ _ (fun s => (s, s₂))
    (fun _ _ => by erw [OracleComp.interpret_query, UC.Machine.runFrom_query,
      UC.Machine.runFrom_query]
                   rfl) p s₁
private theorem runFrom_parTwo_rr {α : Type} (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂))
    (p : ProbOracleComp E₂ α) (s₁ : R₁.machine.State) (s₂ : R₂.machine.State) :
    (R₁.parTwo R₂).machine.runFrom
        (UC.Machine.liftRightProgram (H₁ ⊕ₒ H₂) (UC.Machine.liftRightProgram E₁ p)) (s₁, s₂) =
      Prod.map _root_.id (fun s => (s₁, s)) <$>
        R₂.machine.runFrom (UC.Machine.liftRightProgram H₂ p) s₂ := by
  simp only [UC.Machine.liftRightProgram, OracleComp.interpret_interpret,
    OracleComp.interpret_sumHandler, OracleComp.interpret_query]
  exact runFrom_interpret_map_state (R₁.parTwo R₂).machine R₂.machine _ _ (fun s => (s₁, s))
    (fun _ _ => by erw [OracleComp.interpret_query, UC.Machine.runFrom_query,
      UC.Machine.runFrom_query]
                   rfl) p s₂
/-- Parallel honest-side interchange law for two-interface resources. -/
@[simp, scoped grind =] theorem exec_attachLeft_parTwo
    (D : Distinguisher ((H₁' ⊕ₒ H₂') ⊕ₒ (E₁ ⊕ₒ E₂)))
    (π₁ : Converter H₁ H₁') (π₂ : Converter H₂ H₂')
    (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂)) :
    D.exec ((π₁.par π₂).attachLeft (R₁.parTwo R₂)) =
      D.exec ((π₁.attachLeft R₁).parTwo (π₂.attachLeft R₂)) := by
  let f : (π₁.machine.State × R₁.machine.State) × (π₂.machine.State × R₂.machine.State) →
      (π₁.machine.State × π₂.machine.State) × (R₁.machine.State × R₂.machine.State) :=
    fun ((sπ₁, sR₁), (sπ₂, sR₂)) => ((sπ₁, sπ₂), (sR₁, sR₂))
  refine eval_run_eq_of_map_state _ _ f (init_par_swap _ _ _ _) ?_ D.program
  intro q ⟨⟨sπ₁, sR₁⟩, ⟨sπ₂, sR₂⟩⟩
  rcases q with (h₁ | h₂) | (e₁ | e₂)
  · change Equiv.prodAssoc _ _ _ <$> (R₁.parTwo R₂).machine.runFrom
        (liftLeftProgram (E₁ ⊕ₒ E₂) ((fun p => (p.1, (p.2, sπ₂))) <$>
          liftLeftProgram H₂ ((π₁.machine.handle h₁).run sπ₁))) (sR₁, sR₂) = _
    erw [liftLeftProgram_map, UC.Machine.runFrom_map, runFrom_parTwo_ll, Functor.map_map,
      Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  · change Equiv.prodAssoc _ _ _ <$> (R₁.parTwo R₂).machine.runFrom
        (liftLeftProgram (E₁ ⊕ₒ E₂) ((fun p => (p.1, (sπ₁, p.2))) <$>
          UC.Machine.liftRightProgram H₁ ((π₂.machine.handle h₂).run sπ₂))) (sR₁, sR₂) = _
    erw [liftLeftProgram_map, UC.Machine.runFrom_map, runFrom_parTwo_lr, Functor.map_map,
      Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  · change Equiv.prodAssoc _ _ _ <$> (R₁.parTwo R₂).machine.runFrom
        ((StateT.lift (ProbOracleComp.query (.inr (.inl e₁)))).run (sπ₁, sπ₂)) (sR₁, sR₂) =
      Prod.map _root_.id f <$> ((fun p => (p.1, (p.2, (sπ₂, sR₂)))) <$> (Equiv.prodAssoc _ _ _ <$>
        R₁.machine.runFrom ((StateT.lift (ProbOracleComp.query (.inr e₁))).run sπ₁) sR₁))
    erw [StateT.run_lift, StateT.run_lift, bind_pure_comp, bind_pure_comp, UC.Machine.runFrom_map,
      UC.Machine.runFrom_map, UC.Machine.runFrom_query, UC.Machine.runFrom_query, Functor.map_map,
      Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  · change Equiv.prodAssoc _ _ _ <$> (R₁.parTwo R₂).machine.runFrom
        ((StateT.lift (ProbOracleComp.query (.inr (.inr e₂)))).run (sπ₁, sπ₂)) (sR₁, sR₂) =
      Prod.map _root_.id f <$> ((fun p => (p.1, ((sπ₁, sR₁), p.2))) <$> (Equiv.prodAssoc _ _ _ <$>
        R₂.machine.runFrom ((StateT.lift (ProbOracleComp.query (.inr e₂))).run sπ₂) sR₂))
    erw [StateT.run_lift, StateT.run_lift, bind_pure_comp, bind_pure_comp, UC.Machine.runFrom_map,
      UC.Machine.runFrom_map, UC.Machine.runFrom_query, UC.Machine.runFrom_query, Functor.map_map,
      Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
/-- Parallel adversarial-side interchange law for two-interface resources. -/
@[simp, scoped grind =] theorem exec_attachRight_parTwo
    (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁' ⊕ₒ E₂')))
    (σ₁ : Converter E₁ E₁') (σ₂ : Converter E₂ E₂')
    (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂)) :
    D.exec ((σ₁.par σ₂).attachRight (R₁.parTwo R₂)) =
      D.exec ((σ₁.attachRight R₁).parTwo (σ₂.attachRight R₂)) := by
  let f : (σ₁.machine.State × R₁.machine.State) × (σ₂.machine.State × R₂.machine.State) →
      (σ₁.machine.State × σ₂.machine.State) × (R₁.machine.State × R₂.machine.State) :=
    fun ((sσ₁, sR₁), (sσ₂, sR₂)) => ((sσ₁, sσ₂), (sR₁, sR₂))
  refine eval_run_eq_of_map_state _ _ f (init_par_swap _ _ _ _) ?_ D.program
  intro q ⟨⟨sσ₁, sR₁⟩, ⟨sσ₂, sR₂⟩⟩
  rcases q with (h₁ | h₂) | (e₁ | e₂)
  · change Equiv.prodAssoc _ _ _ <$> (R₁.parTwo R₂).machine.runFrom
        ((StateT.lift (ProbOracleComp.query (.inl (.inl h₁)))).run (sσ₁, sσ₂)) (sR₁, sR₂) =
      Prod.map _root_.id f <$> ((fun p => (p.1, (p.2, (sσ₂, sR₂)))) <$> (Equiv.prodAssoc _ _ _ <$>
        R₁.machine.runFrom ((StateT.lift (ProbOracleComp.query (.inl h₁))).run sσ₁) sR₁))
    erw [StateT.run_lift, StateT.run_lift, bind_pure_comp, bind_pure_comp, UC.Machine.runFrom_map,
      UC.Machine.runFrom_map, UC.Machine.runFrom_query, UC.Machine.runFrom_query, Functor.map_map,
      Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  · change Equiv.prodAssoc _ _ _ <$> (R₁.parTwo R₂).machine.runFrom
        ((StateT.lift (ProbOracleComp.query (.inl (.inr h₂)))).run (sσ₁, sσ₂)) (sR₁, sR₂) =
      Prod.map _root_.id f <$> ((fun p => (p.1, ((sσ₁, sR₁), p.2))) <$> (Equiv.prodAssoc _ _ _ <$>
        R₂.machine.runFrom ((StateT.lift (ProbOracleComp.query (.inl h₂))).run sσ₂) sR₂))
    erw [StateT.run_lift, StateT.run_lift, bind_pure_comp, bind_pure_comp, UC.Machine.runFrom_map,
      UC.Machine.runFrom_map, UC.Machine.runFrom_query, UC.Machine.runFrom_query, Functor.map_map,
      Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  · change Equiv.prodAssoc _ _ _ <$> (R₁.parTwo R₂).machine.runFrom
        (UC.Machine.liftRightProgram (H₁ ⊕ₒ H₂) ((fun p => (p.1, (p.2, sσ₂))) <$>
          liftLeftProgram E₂ ((σ₁.machine.handle e₁).run sσ₁))) (sR₁, sR₂) = _
    erw [UC.Machine.liftRightProgram_map, UC.Machine.runFrom_map, runFrom_parTwo_rl,
      Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  · change Equiv.prodAssoc _ _ _ <$> (R₁.parTwo R₂).machine.runFrom
        (UC.Machine.liftRightProgram (H₁ ⊕ₒ H₂) ((fun p => (p.1, (sσ₁, p.2))) <$>
          UC.Machine.liftRightProgram E₁ ((σ₂.machine.handle e₂).run sσ₂))) (sR₁, sR₂) = _
    erw [UC.Machine.liftRightProgram_map, UC.Machine.runFrom_map, runFrom_parTwo_rr,
      Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map]
    rfl

/-! #### Maurer–Renner resource construction and composition theorems -/

/-- Maurer–Renner security: `π` constructs `S` from `R` within error `ε` via `σ ∈ 𝒮`. -/
@[expose] def ConstructsWith (𝒟 : Distinguisher (H₂ ⊕ₒ E₁) → Prop) (𝒮 : Converter E₂ E₁ → Prop)
    (π : Converter H₁ H₂) (R : Resource (H₁ ⊕ₒ E₁)) (S : Resource (H₂ ⊕ₒ E₂)) (ε : ℝ≥0) : Prop :=
  ∃ σ : Converter E₂ E₁, 𝒮 σ ∧
    ∀ D : Distinguisher (H₂ ⊕ₒ E₁), 𝒟 D → distAdvantage D (π.attachLeft R) (σ.attachRight S) ≤ ε
/-- Unconstrained (information-theoretic) Maurer–Renner resource construction. -/
@[expose] def Constructs (π : Converter H₁ H₂)
    (R : Resource (H₁ ⊕ₒ E₁)) (S : Resource (H₂ ⊕ₒ E₂)) (ε : ℝ≥0) : Prop :=
  ConstructsWith (fun _ => True) (fun _ => True) π R S ε
/-- Every resource constructs itself with zero error whenever `𝒮` contains `Converter.id`. -/
theorem ConstructsWith.refl {𝒟 : Distinguisher (H₁ ⊕ₒ E₁) → Prop} {𝒮 : Converter E₁ E₁ → Prop}
    (R : Resource (H₁ ⊕ₒ E₁)) (hid : 𝒮 (Converter.id E₁)) :
    ConstructsWith 𝒟 𝒮 (Converter.id H₁) R R 0 := by
  refine ⟨Converter.id E₁, hid, fun D _ => ?_⟩
  rw [distAdvantage, exec_attachLeft_id, exec_attachRight_id, Game.advantage_self]
/-- Serial composition of Maurer–Renner resource constructions with additive error `ε₁ + ε₂`. -/
theorem ConstructsWith.comp_serial
    {𝒟₁ : Distinguisher (H₂ ⊕ₒ E₁) → Prop} {𝒟₂ : Distinguisher (H₃ ⊕ₒ E₂) → Prop}
    {𝒟 : Distinguisher (H₃ ⊕ₒ E₁) → Prop} {𝒮₁ : Converter E₂ E₁ → Prop}
    {𝒮₂ : Converter E₃ E₂ → Prop} {𝒮 : Converter E₃ E₁ → Prop}
    {π₁ : Converter H₁ H₂} {π₂ : Converter H₂ H₃}
    {R : Resource (H₁ ⊕ₒ E₁)} {S : Resource (H₂ ⊕ₒ E₂)} {T : Resource (H₃ ⊕ₒ E₃)} {ε₁ ε₂ : ℝ≥0}
    (h₁ : ConstructsWith 𝒟₁ 𝒮₁ π₁ R S ε₁) (h₂ : ConstructsWith 𝒟₂ 𝒮₂ π₂ S T ε₂)
    (h𝒟₁ : ∀ D, 𝒟 D → 𝒟₁ (D.precomp (π₂.liftLeft E₁)))
    (h𝒟₂ : ∀ σ₁, 𝒮₁ σ₁ → ∀ D, 𝒟 D → 𝒟₂ (D.precomp (σ₁.liftRight H₃)))
    (h𝒮 : ∀ σ₁ σ₂, 𝒮₁ σ₁ → 𝒮₂ σ₂ → 𝒮 (σ₁.comp σ₂)) :
    ConstructsWith 𝒟 𝒮 (π₂.comp π₁) R T (ε₁ + ε₂) := by
  obtain ⟨σ₁, hσ₁, hadv₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, hadv₂⟩ := h₂
  refine ⟨σ₁.comp σ₂, h𝒮 σ₁ σ₂ hσ₁ hσ₂, fun D hD => ?_⟩
  have h1 : distAdvantage D (π₂.attachLeft (π₁.attachLeft R))
      (π₂.attachLeft (σ₁.attachRight S)) ≤ ε₁ := by
    change distAdvantage D ((π₂.liftLeft E₁).attach _) ((π₂.liftLeft E₁).attach _) ≤ ε₁
    rw [← distAdvantage_precomp]
    exact hadv₁ _ (h𝒟₁ D hD)
  have h2 : distAdvantage D (π₂.attachLeft (σ₁.attachRight S))
      (σ₁.attachRight (σ₂.attachRight T)) ≤ ε₂ := by
    rw [distAdvantage, exec_attachLeft_attachRight]
    change distAdvantage D ((σ₁.liftRight H₃).attach _) ((σ₁.liftRight H₃).attach _) ≤ ε₂
    rw [← distAdvantage_precomp]
    exact hadv₂ _ (h𝒟₂ σ₁ hσ₁ D hD)
  rw [distAdvantage, exec_attachLeft_comp, exec_attachRight_comp]
  exact (distAdvantage_triangle D _ _ _).trans (add_le_add h1 h2)
/-- Parallel composition of Maurer–Renner resource constructions with additive error `ε₁ + ε₂`. -/
theorem ConstructsWith.comp_parallel
    {𝒟₁ : Distinguisher (H₁' ⊕ₒ E₁) → Prop} {𝒟₂ : Distinguisher (H₂' ⊕ₒ E₂) → Prop}
    {𝒟 : Distinguisher ((H₁' ⊕ₒ H₂') ⊕ₒ (E₁ ⊕ₒ E₂)) → Prop} {𝒮₁ : Converter E₁' E₁ → Prop}
    {𝒮₂ : Converter E₂' E₂ → Prop} {𝒮 : Converter (E₁' ⊕ₒ E₂') (E₁ ⊕ₒ E₂) → Prop}
    {π₁ : Converter H₁ H₁'} {π₂ : Converter H₂ H₂'}
    {R₁ : Resource (H₁ ⊕ₒ E₁)} {S₁ : Resource (H₁' ⊕ₒ E₁')}
    {R₂ : Resource (H₂ ⊕ₒ E₂)} {S₂ : Resource (H₂' ⊕ₒ E₂')} {ε₁ ε₂ : ℝ≥0}
    (h₁ : ConstructsWith 𝒟₁ 𝒮₁ π₁ R₁ S₁ ε₁) (h₂ : ConstructsWith 𝒟₂ 𝒮₂ π₂ R₂ S₂ ε₂)
    (h𝒟₁ : ∀ D, 𝒟 D → 𝒟₁ (D.liftLeftTwo (π₂.attachLeft R₂)))
    (h𝒟₂ : ∀ σ₁, 𝒮₁ σ₁ → ∀ D, 𝒟 D → 𝒟₂ (D.liftRightTwo (σ₁.attachRight S₁)))
    (h𝒮 : ∀ σ₁ σ₂, 𝒮₁ σ₁ → 𝒮₂ σ₂ → 𝒮 (σ₁.par σ₂)) :
    ConstructsWith 𝒟 𝒮 (π₁.par π₂) (R₁.parTwo R₂) (S₁.parTwo S₂) (ε₁ + ε₂) := by
  obtain ⟨σ₁, hσ₁, hadv₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, hadv₂⟩ := h₂
  refine ⟨σ₁.par σ₂, h𝒮 σ₁ σ₂ hσ₁ hσ₂, fun D hD => ?_⟩
  have h1 : distAdvantage D ((π₁.attachLeft R₁).parTwo (π₂.attachLeft R₂))
      ((σ₁.attachRight S₁).parTwo (π₂.attachLeft R₂)) ≤ ε₁ := by
    rw [← distAdvantage_liftLeftTwo]
    exact hadv₁ _ (h𝒟₁ D hD)
  have h2 : distAdvantage D ((σ₁.attachRight S₁).parTwo (π₂.attachLeft R₂))
      ((σ₁.attachRight S₁).parTwo (σ₂.attachRight S₂)) ≤ ε₂ := by
    rw [← distAdvantage_liftRightTwo]
    exact hadv₂ _ (h𝒟₂ σ₁ hσ₁ D hD)
  rw [distAdvantage, exec_attachLeft_parTwo, exec_attachRight_parTwo]
  exact (distAdvantage_triangle D _ _ _).trans (add_le_add h1 h2)
/-- Unconstrained reflexivity: every resource constructs itself with zero error. -/
theorem Constructs.refl (R : Resource (H₁ ⊕ₒ E₁)) : Constructs (Converter.id H₁) R R 0 :=
  ConstructsWith.refl R trivial
/-- Unconstrained serial composition with additive error `ε₁ + ε₂`. -/
theorem Constructs.comp_serial {π₁ : Converter H₁ H₂} {π₂ : Converter H₂ H₃}
    {R : Resource (H₁ ⊕ₒ E₁)} {S : Resource (H₂ ⊕ₒ E₂)} {T : Resource (H₃ ⊕ₒ E₃)} {ε₁ ε₂ : ℝ≥0}
    (h₁ : Constructs π₁ R S ε₁) (h₂ : Constructs π₂ S T ε₂) :
    Constructs (π₂.comp π₁) R T (ε₁ + ε₂) :=
  ConstructsWith.comp_serial h₁ h₂ (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
/-- Unconstrained parallel composition with additive error `ε₁ + ε₂`. -/
theorem Constructs.comp_parallel {π₁ : Converter H₁ H₁'} {π₂ : Converter H₂ H₂'}
    {R₁ : Resource (H₁ ⊕ₒ E₁)} {S₁ : Resource (H₁' ⊕ₒ E₁')}
    {R₂ : Resource (H₂ ⊕ₒ E₂)} {S₂ : Resource (H₂' ⊕ₒ E₂')} {ε₁ ε₂ : ℝ≥0}
    (h₁ : Constructs π₁ R₁ S₁ ε₁) (h₂ : Constructs π₂ R₂ S₂ ε₂) :
    Constructs (π₁.par π₂) (R₁.parTwo R₂) (S₁.parTwo S₂) (ε₁ + ε₂) :=
  ConstructsWith.comp_parallel h₁ h₂ (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)

end TwoInterface

/-! ### Functorial bridge with Universal Composability (`ucToCC` and `ccToUC`) -/

section UCBridge

variable {n : ℕ} {In Out NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ NetQ₃ NetR₃ AdvQ AdvR BackQ BackR : Type}

/-- Embed a statically corruption-routed UC protocol at `(κ, C)` as a two-interface CC resource. -/
@[expose] def ucRoutedProtoToResource (π : UC.Protocol n In Out NetQ NetR)
    (κ : ℕ) (C : Finset (Fin n)) :
    Resource (UC.partySpec n In Out ⊕ₒ
      UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) :=
  ⟨UC.corruptRouter C (π κ C)⟩
/-- Embed a UC adversary or simulator at `(κ, C)` as an adversarial-side CC converter. -/
@[expose] def ucAdvToConverter (A : UC.Adversary n AdvQ AdvR NetQ NetR)
    (κ : ℕ) (C : Finset (Fin n)) : Converter (UC.netSpec NetQ NetR) (UC.netSpec AdvQ AdvR) :=
  ⟨A κ C⟩
/-- Embed a UC protocol paired with an execution adversary at `(C, κ)` as a CC resource. -/
@[expose] def ucProtoToResource (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n)) (κ : ℕ) :
    Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR) :=
  (ucAdvToConverter A κ C).attachRight (ucRoutedProtoToResource π κ C)
/-- Embed a UC environment at `(κ, z)` as a CC distinguisher. -/
@[expose] def ucEnvToDist (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    Distinguisher (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR) := ⟨Z κ z⟩
/-- Call-bounded CC distinguisher class matching `UC.Environment.PolyBounded pZ` at `κ`. -/
@[expose] def ucDistClass (pZ : Polynomial ℕ) (κ : ℕ) :
    Distinguisher (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR) → Prop :=
  fun D => D.program.IsQueryBounded (pZ.eval κ)
/-- Bounded CC simulator class matching `UC.SimPolyBound g pA` at `κ`. -/
@[expose] def ucSimClass (g pA : Polynomial ℕ) (κ : ℕ) :
    Converter (UC.netSpec NetQ NetR) (UC.netSpec AdvQ AdvR) → Prop :=
  fun σ => σ.machine.IsBounded (g.eval (κ + pA.eval κ))
/-- Exact advantage preservation for `ucToCC`. -/
@[simp, scoped grind =] theorem distAdvantage_ucToCC
    (π : UC.Protocol n In Out NetQ₁ NetR₁) (φ : UC.Protocol n In Out NetQ₂ NetR₂)
    (A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : UC.ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    distAdvantage (ucEnvToDist Z κ z) (ucProtoToResource π A C κ) (ucProtoToResource φ S C κ) =
      UC.advantage π φ A S C Z κ z := rfl
/-- Functorial identity: `ucAdvToConverter` maps `UC.dummyAdversary` to `Converter.id`. -/
@[simp, scoped grind =] theorem ucAdvToConverter_dummy (κ : ℕ) (C : Finset (Fin n)) :
    ucAdvToConverter (UC.dummyAdversary n NetQ NetR) κ C = Converter.id (UC.netSpec NetQ NetR) :=
  rfl
/-- Functorial composition: `ucAdvToConverter` maps `UC.compSim` to `Converter.comp`. -/
@[simp, scoped grind =] theorem ucAdvToConverter_compSim
    (S_D : UC.Adversary n NetQ₁ NetR₁ NetQ₂ NetR₂) (A : UC.Adversary n AdvQ AdvR NetQ₁ NetR₁)
    (κ : ℕ) (C : Finset (Fin n)) :
    ucAdvToConverter (UC.compSim S_D A) κ C =
      (ucAdvToConverter A κ C).comp (ucAdvToConverter S_D κ C) := rfl
/-- Functorial precomposition: `ucEnvToDist` maps `UC.absorbAdversary` to `precomp`. -/
@[simp, scoped grind =] theorem ucEnvToDist_absorbAdversary
    (C : Finset (Fin n)) (A : UC.Adversary n AdvQ AdvR NetQ NetR)
    (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    ucEnvToDist (UC.absorbAdversary C A Z) κ z =
      (ucEnvToDist Z κ z).precomp ((ucAdvToConverter A κ C).liftRight (UC.partySpec n In Out)) :=
  rfl

private def singletonEnv (κ : ℕ)
    (D : Distinguisher (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR)) :
    UC.Environment n In Out AdvQ AdvR :=
  fun κ' _ => if κ' = κ then D.program else pure false
private theorem singletonEnv_polyBounded {pZ : Polynomial ℕ} {κ : ℕ}
    {D : Distinguisher (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR)}
    (hD : ucDistClass pZ κ D) : (singletonEnv κ D).PolyBounded pZ := fun κ' _ => by
  dsimp only [singletonEnv]
  split_ifs with hκ
  · subst hκ
    exact hD
  · exact OracleComp.IsCostBounded.pure false _
/-- Step transferring `UC.EmulatesWithin` into a CC `ConstructsWith` witness at `(A, C, κ, pZ)`. -/
theorem ucEmulatesWithin_to_ccConstructs
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.EmulatesWithin π φ g ε) (A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (pA : Polynomial ℕ) (hA : A.PolyBounded pA) (pZ : Polynomial ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    ConstructsWith (ucDistClass pZ κ) (ucSimClass g pA κ) (Converter.id (UC.partySpec n In Out))
      (ucProtoToResource π A C κ) (ucRoutedProtoToResource φ κ C) (ε pA pZ κ) := by
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
  refine ⟨ucAdvToConverter S κ C, (hS κ C).mono (hSg κ), fun D hD => ?_⟩
  have hrun : (ucEnvToDist (singletonEnv κ D) κ []).program = D.program := by
    simp only [ucEnvToDist, singletonEnv, ↓reduceIte]
  have h1 := hadv C (singletonEnv κ D) pZ (singletonEnv_polyBounded hD) κ []
  rw [← distAdvantage_ucToCC] at h1
  rw [distAdvantage, exec_attachLeft_id]
  simpa only [distAdvantage, Distinguisher.exec, Distinguisher.run, ucProtoToResource, hrun]
    using h1
/-- Step transferring `UC.RealizesWithin` into a CC `ConstructsWith` witness. -/
theorem ucRealizesWithin_to_ccConstructs
    {π : UC.Protocol n In Out NetQ NetR} {F : UC.IdealFunctionality n In Out BackQ BackR}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.RealizesWithin π F g ε) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (pA : Polynomial ℕ) (hA : A.PolyBounded pA) (pZ : Polynomial ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    ConstructsWith (ucDistClass pZ κ) (ucSimClass g pA κ) (Converter.id (UC.partySpec n In Out))
      (ucProtoToResource π A C κ) (ucRoutedProtoToResource F.toProtocol κ C) (ε pA pZ κ) :=
  ucEmulatesWithin_to_ccConstructs h A pA hA pZ C κ
/-- Step transferring `UC.EmulatesDummyWithin` into a CC `ConstructsWith` witness. -/
theorem ucEmulatesDummyWithin_to_ccConstructs
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.EmulatesDummyWithin π φ pD ε) (pZ : Polynomial ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    ConstructsWith (ucDistClass pZ κ) (fun σ => σ.machine.IsBounded (pD.eval κ))
      (Converter.id (UC.partySpec n In Out))
      (ucRoutedProtoToResource π κ C) (ucRoutedProtoToResource φ κ C) (ε pZ κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := h
  refine ⟨ucAdvToConverter S_D κ C, hSD κ C, fun D hD => ?_⟩
  have hrun : (ucEnvToDist (singletonEnv κ D) κ []).program = D.program := by
    simp only [ucEnvToDist, singletonEnv, ↓reduceIte]
  have h1 := hadv C (singletonEnv κ D) pZ (singletonEnv_polyBounded hD) κ []
  rw [← distAdvantage_ucToCC] at h1
  rw [distAdvantage, exec_attachLeft_id, ← exec_attachRight_id D (ucRoutedProtoToResource π κ C),
    ← ucAdvToConverter_dummy κ C]
  simpa only [distAdvantage, Distinguisher.exec, Distinguisher.run, ucProtoToResource, hrun]
    using h1
/-- Step transferring `UC.EmulatesWithin.trans` into a CC `ConstructsWith` witness. -/
theorem ucEmulatesWithin_trans_to_ccConstructs
    {π₁ : UC.Protocol n In Out NetQ₁ NetR₁} {π₂ : UC.Protocol n In Out NetQ₂ NetR₂}
    {π₃ : UC.Protocol n In Out NetQ₃ NetR₃} {g₁₂ g₂₃ : Polynomial ℕ}
    {ε₁₂ ε₂₃ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁₂ : UC.EmulatesWithin π₁ π₂ g₁₂ ε₁₂) (h₂₃ : UC.EmulatesWithin π₂ π₃ g₂₃ ε₂₃)
    (A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR) (pA : Polynomial ℕ)
    (hA : A.PolyBounded pA) (pZ : Polynomial ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    ConstructsWith (ucDistClass pZ κ) (ucSimClass (g₂₃.comp (Polynomial.X + g₁₂)) pA κ)
      (Converter.id (UC.partySpec n In Out))
      (ucProtoToResource π₁ A C κ) (ucRoutedProtoToResource π₃ κ C)
      (ε₁₂ pA pZ κ + ε₂₃ (g₁₂.comp (Polynomial.X + pA)) pZ κ) :=
  ucEmulatesWithin_to_ccConstructs (h₁₂.trans h₂₃) A pA hA pZ C κ

/-! #### Reverse embedding (`ccToUC`) -/

/-- Reverse embedding: CC resource family to `UC.Protocol`. -/
@[expose] def ccResourceToUCProto
    (R : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ NetR)) :
    UC.Protocol n In Out NetQ NetR := fun κ C => (R κ C).machine
/-- Reverse embedding: CC converter family to `UC.Adversary`. -/
@[expose] def ccConverterToUCAdv
    (σ : ℕ → Finset (Fin n) → Converter (UC.netSpec NetQ NetR) (UC.netSpec AdvQ AdvR)) :
    UC.Adversary n AdvQ AdvR NetQ NetR := fun κ C => (σ κ C).machine
/-- Reverse embedding: CC distinguisher family to `UC.Environment`. -/
@[expose] def ccDistToUCEnv
    (D : ℕ → List Bool → Distinguisher (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR)) :
    UC.Environment n In Out AdvQ AdvR := fun κ z => (D κ z).program
/-- Functorial composition for `ccConverterToUCAdv`. -/
@[simp] theorem ccConverterToUCAdv_comp
    (σ₁ : ℕ → Finset (Fin n) → Converter (UC.netSpec NetQ₁ NetR₁) (UC.netSpec AdvQ AdvR))
    (σ₂ : ℕ → Finset (Fin n) → Converter (UC.netSpec NetQ₂ NetR₂) (UC.netSpec NetQ₁ NetR₁)) :
    ccConverterToUCAdv (fun κ C => (σ₁ κ C).comp (σ₂ κ C)) =
      UC.compSim (ccConverterToUCAdv σ₂) (ccConverterToUCAdv σ₁) := rfl

/-- Exact advantage preservation for `ccToUC` at every static corruption set `C`. -/
@[simp, scoped grind =] theorem ucAdvantage_ccToUC
    (R₁ : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ₁ NetR₁))
    (R₂ : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ₂ NetR₂))
    (σ₁ : ℕ → Finset (Fin n) → Converter
      (UC.netSpec (UC.RoutedNetQ n In NetQ₁) (UC.RoutedNetR Out NetR₁)) (UC.netSpec AdvQ AdvR))
    (σ₂ : ℕ → Finset (Fin n) → Converter
      (UC.netSpec (UC.RoutedNetQ n In NetQ₂) (UC.RoutedNetR Out NetR₂)) (UC.netSpec AdvQ AdvR))
    (D : ℕ → List Bool → Distinguisher (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR))
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    UC.advantage (ccResourceToUCProto R₁) (ccResourceToUCProto R₂)
        (ccConverterToUCAdv σ₁) (ccConverterToUCAdv σ₂) C (ccDistToUCEnv D) κ z =
      distAdvantage (D κ z)
        ((σ₁ κ C).attachRight (ucRoutedProtoToResource (ccResourceToUCProto R₁) κ C))
        ((σ₂ κ C).attachRight (ucRoutedProtoToResource (ccResourceToUCProto R₂) κ C)) := rfl
/-- Reverse security transfer (dummy adversary): CC simulation induces `UC.EmulatesDummyWithin`. -/
theorem ccConstructs_to_ucEmulatesDummyWithin
    (R₁ : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ₁ NetR₁))
    (R₂ : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ₂ NetR₂))
    (σ : ℕ → Finset (Fin n) → Converter
      (UC.netSpec (UC.RoutedNetQ n In NetQ₂) (UC.RoutedNetR Out NetR₂))
      (UC.netSpec (UC.RoutedNetQ n In NetQ₁) (UC.RoutedNetR Out NetR₁)))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0)
    (hσ : ∀ κ C, (σ κ C).machine.IsBounded (pD.eval κ))
    (hadv : ∀ pZ C κ D, ucDistClass pZ κ D →
      distAdvantage D (ucRoutedProtoToResource (ccResourceToUCProto R₁) κ C)
        ((σ κ C).attachRight (ucRoutedProtoToResource (ccResourceToUCProto R₂) κ C)) ≤ ε pZ κ) :
    UC.EmulatesDummyWithin (ccResourceToUCProto R₁) (ccResourceToUCProto R₂) pD ε := by
  refine ⟨ccConverterToUCAdv σ, hσ, fun C Z pZ hZ κ z => ?_⟩
  have hbound := hadv pZ C κ (ucEnvToDist Z κ z) (hZ κ z)
  rw [distAdvantage, ← exec_attachRight_id (ucEnvToDist Z κ z)
    (ucRoutedProtoToResource (ccResourceToUCProto R₁) κ C), ← ucAdvToConverter_dummy κ C] at hbound
  exact hbound
/-- Reverse security transfer (arbitrary adversaries): CC simulation induces `UC.EmulatesWithin`. -/
theorem ccConstructs_to_ucEmulatesWithin
    (R₁ : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ₁ NetR₁))
    (R₂ : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ₂ NetR₂))
    (σ : ℕ → Finset (Fin n) → Converter
      (UC.netSpec (UC.RoutedNetQ n In NetQ₂) (UC.RoutedNetR Out NetR₂))
      (UC.netSpec (UC.RoutedNetQ n In NetQ₁) (UC.RoutedNetR Out NetR₁)))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0)
    (hσ : ∀ κ C, (σ κ C).machine.IsBounded (pD.eval κ))
    (hadv : ∀ pZ C κ D, ucDistClass pZ κ D →
      distAdvantage D (ucRoutedProtoToResource (ccResourceToUCProto R₁) κ C)
        ((σ κ C).attachRight (ucRoutedProtoToResource (ccResourceToUCProto R₂) κ C)) ≤ ε pZ κ) :
    UC.EmulatesWithin (ccResourceToUCProto R₁) (ccResourceToUCProto R₂)
      (UC.compSimPoly pD) (fun pA pZ => ε (UC.absorbPoly pZ pA)) :=
  (ccConstructs_to_ucEmulatesDummyWithin R₁ R₂ σ pD ε hσ hadv).emulatesWithin

end UCBridge

/-! ### Concrete instantiation: One-Time Pad constructing a confidential channel -/

section OneTimePad

/-- Honest-interface queries to a shared one-time secret key resource. -/
inductive KeyQuery where
  /-- Alice fetches the shared secret key. -/ | alice
  /-- Bob fetches the shared secret key. -/ | bob
  deriving DecidableEq
/-- Honest oracle interface of the shared secret key resource over `G`. -/
abbrev keyHonestSpec (G : Type) : KeyQuery → Type := fun _ => G
/-- Honest-interface queries to a one-shot channel from Alice to Bob over `G`. -/
inductive ChanHonestQ (G : Type) where
  /-- Alice sends a single message `m` (subsequent sends are ignored). -/ | send (m : G)
  /-- Bob reads the channel's pending message, if any. -/ | recv
  deriving DecidableEq
/-- Honest oracle interface of a one-shot channel over `G`. -/
abbrev chanHonestSpec (G : Type) : ChanHonestQ G → Type | .send _ => Unit | .recv => Option G
/-- Adversarial-interface query to an authenticated channel: Eve reads the payload. -/
inductive ChanEveQ where
  /-- Eve reads the payload currently on the channel, if any. -/ | eavesdrop
  deriving DecidableEq
/-- Adversarial oracle interface of an authenticated channel over `G`. -/
abbrev chanEveSpec (G : Type) : ChanEveQ → Type := fun _ => Option G
/-- Adversarial-interface query to an ideal confidential channel. -/
inductive ConfEveQ where
  /-- Eve checks whether Alice has sent a message yet. -/ | hasSent
  deriving DecidableEq
/-- Adversarial oracle interface of an ideal confidential channel (leaking only presence). -/
abbrev confEveSpec : ConfEveQ → Type := fun _ => Bool

/-- Shared uniform secret key resource over a finite additive group `G`, invisible to Eve. -/
@[expose] noncomputable def keyResource (G : Type) [AddCommGroup G] [Fintype G] :
    Resource (keyHonestSpec G ⊕ₒ OracleSpec.empty) :=
  ⟨{ State := G, init := ProbComp.uniform G
     handle | .inl .alice => fun k => pure (k, k) | .inl .bob => fun k => pure (k, k)
            | .inr e => Empty.elim e }⟩
/-- One-shot authenticated channel over `G`: Alice's first message reaches Bob and Eve verbatim. -/
@[expose] def authChannel (G : Type) : Resource (chanHonestSpec G ⊕ₒ chanEveSpec G) :=
  ⟨{ State := Option G, init := pure none
     handle | .inl (.send m) => fun st => pure ((), st.or (some m))
            | .inl .recv => fun st => pure (st, st) | .inr .eavesdrop => fun st => pure (st, st) }⟩
/-- One-shot ideal confidential channel over `G`: delivers to Bob and leaks presence to Eve. -/
@[expose] def confChannel (G : Type) : Resource (chanHonestSpec G ⊕ₒ confEveSpec) :=
  ⟨{ State := Option G, init := pure none
     handle | .inl (.send m) => fun st => pure ((), st.or (some m))
            | .inl .recv => fun st => pure (st, st)
            | .inr .hasSent => fun st => pure (st.isSome, st) }⟩
/-- One-time pad honest protocol converter: Alice sends `m + k`, Bob unmasks `c - k`. -/
@[expose] def otpConverter (G : Type) [AddCommGroup G] :
    Converter (keyHonestSpec G ⊕ₒ chanHonestSpec G) (chanHonestSpec G) :=
  ⟨{ State := PUnit, init := pure PUnit.unit
     handle
       | .send m => fun s => do
           let k ← ProbOracleComp.query (spec := keyHonestSpec G ⊕ₒ chanHonestSpec G) (.inl .alice)
           let _ ← ProbOracleComp.query (spec := keyHonestSpec G ⊕ₒ chanHonestSpec G)
             (.inr (.send (m + k)))
           return ((), s)
       | .recv => fun s => do
           match ← ProbOracleComp.query (spec := keyHonestSpec G ⊕ₒ chanHonestSpec G)
             (.inr .recv) with
           | none => return (none, s)
           | some c =>
               let k ← ProbOracleComp.query (spec := keyHonestSpec G ⊕ₒ chanHonestSpec G)
                 (.inl .bob)
               return (some (c - k), s) }⟩
/-- One-time pad adversarial simulator: samples a fresh uniform dummy ciphertext `cSim ∈ G`. -/
@[expose] noncomputable def otpSimulator (G : Type) [AddCommGroup G] [Fintype G] :
    Converter confEveSpec (OracleSpec.empty ⊕ₒ chanEveSpec G) :=
  ⟨{ State := G, init := ProbComp.uniform G
     handle | .inl e => Empty.elim e
            | .inr .eavesdrop => fun cSim => do
                let sent ← ProbOracleComp.query (spec := confEveSpec) .hasSent
                return (if sent then some cSim else none, cSim) }⟩
private noncomputable def otpLazyMachine (G : Type) [AddCommGroup G] [Fintype G] :
    UC.Machine OracleSpec.empty (chanHonestSpec G ⊕ₒ (OracleSpec.empty ⊕ₒ chanEveSpec G)) :=
  { State := Option (G × G), init := pure none
    handle
      | .inl (.send m) => fun
          | none => ProbOracleComp.sample (ProbComp.uniform G) >>= fun c => pure ((), some (m, c))
          | some mc => pure ((), some mc)
      | .inl .recv => fun st => pure (st.map Prod.fst, st) | .inr (.inl e) => Empty.elim e
      | .inr (.inr .eavesdrop) => fun st => pure (st.map Prod.snd, st) }
private theorem otp_equiv_lazy {G α : Type} [AddCommGroup G] [Fintype G]
    (M : UC.Machine OracleSpec.empty (chanHonestSpec G ⊕ₒ (OracleSpec.empty ⊕ₒ chanEveSpec G)))
    (before : G → M.State) (after : G → G → M.State) (enc : G → G → G)
    (henc : ∀ m, Function.Bijective (enc m))
    (hb_send : ∀ k m, (M.handle (.inl (.send m))).run (before k) = pure ((), after k m))
    (hb_recv : ∀ k, (M.handle (.inl .recv)).run (before k) = pure (none, before k))
    (hb_eav : ∀ k, (M.handle (.inr (.inr .eavesdrop))).run (before k) = pure (none, before k))
    (ha_send : ∀ k m m', (M.handle (.inl (.send m'))).run (after k m) = pure ((), after k m))
    (ha_recv : ∀ k m, (M.handle (.inl .recv)).run (after k m) = pure (some m, after k m))
    (ha_eav : ∀ k m, (M.handle (.inr (.inr .eavesdrop))).run (after k m) =
      pure (some (enc m k), after k m))
    (prog : ProbOracleComp (chanHonestSpec G ⊕ₒ (OracleSpec.empty ⊕ₒ chanEveSpec G)) α) :
    (ProbComp.uniform G).eval.bind (fun k =>
        (UC.Machine.closeEval (M.runFrom prog (before k))).map Prod.fst) =
      (UC.Machine.closeEval
        ((otpLazyMachine G).runFrom prog (none : (otpLazyMachine G).State))).map Prod.fst := by
  let L := otpLazyMachine G
  change _ = (UC.Machine.closeEval (L.runFrom prog (none : L.State))).map Prod.fst
  have hafter : ∀ (p : ProbOracleComp _ α) (k m : G),
      (UC.Machine.closeEval (M.runFrom p (after k m))).map Prod.fst =
        (UC.Machine.closeEval (L.runFrom p (some (m, enc m k) : L.State))).map Prod.fst := by
    intro p k m
    have hinter := UC.Machine.runFrom_intertwine M L (fun _ => True)
      (fun s₁ s₂ => s₁ = after k m ∧ s₂ = (some (m, enc m k) : L.State)) p
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      (after k m) (some (m, enc m k) : L.State) ⟨rfl, rfl⟩
      (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl)
      (fun q _ _ _ _ _ ⟨hs₁, hs₂⟩ hcont => by
        rcases hs₁, hs₂ with ⟨rfl, rfl⟩
        rcases q with (m' | _) | (e | _)
        · erw [ha_send k m m', pure_bind, pure_bind]
          exact hcont () _ _ ⟨rfl, rfl⟩
        · erw [ha_recv k m, pure_bind, pure_bind]
          exact hcont (some m) _ _ ⟨rfl, rfl⟩
        · exact Empty.elim e
        · erw [ha_eav k m, pure_bind, pure_bind]
          exact hcont (some (enc m k)) _ _ ⟨rfl, rfl⟩)
    simpa only [← map_eq_pure_bind, UC.Machine.closeEval_map] using
      congrArg UC.Machine.closeEval hinter
  induction prog using OracleComp.induction with
  | pure a =>
    erw [UC.Machine.runFrom_pure]
    simp only [UC.Machine.runFrom_pure, UC.Machine.closeEval_pure, PMF.pure_map, PMF.bind_const]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with n | ((m | _) | (e | _))
    · rw [congrArg (PMF.bind _) (funext fun k => closeEval_runFrom_coin M n (before k) cont)]
      erw [closeEval_runFrom_coin]
      pmf_swap
      exact ih _
    · have hR : (UC.Machine.closeEval (L.runFrom
            (OracleComp.query (.inr (.inl (.send m))) >>= cont) (none : L.State))).map Prod.fst =
          (ProbComp.uniform G).eval.bind fun c =>
            (UC.Machine.closeEval (L.runFrom (cont ()) (some (m, c) : L.State))).map Prod.fst := by
        have hs : (L.handle (.inl (.send m))).run (none : L.State) =
            (fun c => ((), (some (m, c) : L.State))) <$>
              ProbOracleComp.sample (ProbComp.uniform G) := bind_pure_comp _ _
        erw [UC.Machine.runFrom_bind, UC.Machine.runFrom_query, hs, bind_map_left,
          UC.Machine.closeEval_bind, UC.Machine.closeEval_sample, PMF.map_bind]
      simp only [closeEval_runFrom_pure_step M (hb_send _ m), hafter, hR, ProbComp.eval_uniform]
      exact PMF.uniformOfFintype_bind_bijective (henc m) (fun _ => rfl)
    · have hL : (L.handle (.inl .recv)).run (none : L.State) = pure (none, (none : L.State)) := rfl
      erw [closeEval_runFrom_pure_step L hL]
      simpa only [closeEval_runFrom_pure_step M (hb_recv _)] using ih none
    · exact Empty.elim e
    · have hL : (L.handle (.inr (.inr .eavesdrop))).run (none : L.State) =
          pure (none, (none : L.State)) := rfl
      erw [closeEval_runFrom_pure_step L hL]
      simpa only [closeEval_runFrom_pure_step M (hb_eav _)] using ih none
/-- Exact game equivalence for the one-time pad against any adaptive distinguisher. -/
theorem otp_exec_eq (G : Type) [AddCommGroup G] [Fintype G]
    (D : Distinguisher (chanHonestSpec G ⊕ₒ (OracleSpec.empty ⊕ₒ chanEveSpec G))) :
    D.exec ((otpConverter G).attachLeft ((keyResource G).parTwo (authChannel G))) =
      D.exec ((otpSimulator G).attachRight (confChannel G)) := by
  let Mreal := ((otpConverter G).attachLeft ((keyResource G).parTwo (authChannel G))).machine
  let Mideal := ((otpSimulator G).attachRight (confChannel G)).machine
  have hreal : D.exec ((otpConverter G).attachLeft ((keyResource G).parTwo (authChannel G))) =
      (UC.Machine.closeEval
        ((otpLazyMachine G).runFrom D.program (none : (otpLazyMachine G).State))).map Prod.fst := by
    rw [Distinguisher.exec, Distinguisher.run, eval_run_eq_bind_fst Mreal (ProbComp.uniform G).eval
      (fun k => ((PUnit.unit, (k, (none : Option G))) : Mreal.State)) (by
        simp only [Mreal, otpConverter, keyResource, authChannel, Converter.attachLeft,
          Converter.liftLeft, Converter.attach, Resource.parTwo, liftLeftMachine, UC.Machine.comp,
          pmf_norm])]
    exact otp_equiv_lazy Mreal (fun k => ((PUnit.unit, (k, (none : Option G))) : Mreal.State))
      (fun k m => ((PUnit.unit, (k, some (m + k))) : Mreal.State))
      (fun m k => m + k) (fun m => (Equiv.addLeft m).bijective) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ _ => rfl) (fun k m => by
        change (pure (some (m + k - k), (PUnit.unit, (k, some (m + k)))) :
          ProbOracleComp OracleSpec.empty (Option G × Mreal.State)) = _
        rw [add_sub_cancel_right]) (fun _ _ => rfl) D.program
  have hideal : D.exec ((otpSimulator G).attachRight (confChannel G)) =
      (UC.Machine.closeEval
        ((otpLazyMachine G).runFrom D.program (none : (otpLazyMachine G).State))).map Prod.fst := by
    rw [Distinguisher.exec, Distinguisher.run, eval_run_eq_bind_fst Mideal (ProbComp.uniform G).eval
      (fun c => ((c, (none : Option G)) : Mideal.State)) (by
        simp only [Mideal, otpSimulator, confChannel, Converter.attachRight, Converter.liftRight,
          Converter.attach, UC.Machine.liftRight, UC.Machine.comp, pmf_norm])]
    exact otp_equiv_lazy Mideal (fun c => ((c, (none : Option G)) : Mideal.State))
      (fun c m => ((c, some m) : Mideal.State)) (fun _ c => c) (fun _ => Function.bijective_id)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) D.program
  exact hreal.trans hideal.symm
/-- Maurer–Renner flagship instantiation: OTP constructs `confChannel` with exact error `0`. -/
theorem otp_constructs_confChannel (G : Type) [AddCommGroup G] [Fintype G] :
    Constructs (otpConverter G) ((keyResource G).parTwo (authChannel G)) (confChannel G) 0 := by
  refine ⟨otpSimulator G, trivial, fun D _ => ?_⟩
  rw [distAdvantage_eq_zero_of_exec_eq (otp_exec_eq G D)]
/-- Parallel composition corollary: two independent OTPs construct two confidential channels. -/
theorem otp_parallel_constructs_confChannel
    (G₁ G₂ : Type) [AddCommGroup G₁] [Fintype G₁] [AddCommGroup G₂] [Fintype G₂] :
    Constructs ((otpConverter G₁).par (otpConverter G₂))
      (((keyResource G₁).parTwo (authChannel G₁)).parTwo
        ((keyResource G₂).parTwo (authChannel G₂)))
      ((confChannel G₁).parTwo (confChannel G₂)) 0 := by
  simpa only [add_zero] using
    Constructs.comp_parallel (otp_constructs_confChannel G₁) (otp_constructs_confChannel G₂)

end OneTimePad

/-! ### Checked negative witnesses (non-simulatable resources) -/

section NegativeWitnesses

/-- Broken dead channel dropping every sent message on `recv` and reporting `false` to Eve. -/
@[expose] def deadChannel (G : Type) : Resource (chanHonestSpec G ⊕ₒ confEveSpec) :=
  ⟨{ State := PUnit, init := pure PUnit.unit
     handle | .inl (.send _) => fun s => pure ((), s) | .inl .recv => fun s => pure (none, s)
            | .inr .hasSent => fun s => pure (false, s) }⟩
/-- Concrete two-query honest distinguisher checking whether Alice's message `m` reaches Bob. -/
@[expose] def deliveryDistinguisher {G : Type} [DecidableEq G] (m : G) :
    Distinguisher (chanHonestSpec G ⊕ₒ chanEveSpec G) where
  program := do
    let _ ← ProbOracleComp.query (.inl (.send m))
    let r ← ProbOracleComp.query (.inl .recv)
    return decide (r = some m)
/-- Exact advantage `1` negative witness: no simulator can simulate delivery on `deadChannel`. -/
theorem nonSimulatable_resource_advantage_one {G : Type} [DecidableEq G] (m : G)
    (σ : Converter confEveSpec (chanEveSpec G)) :
    distAdvantage (deliveryDistinguisher m)
      ((Converter.id (chanHonestSpec G)).attachLeft (authChannel G))
      (σ.attachRight (deadChannel G)) = 1 := by
  have hreal : (deliveryDistinguisher m).exec
      ((Converter.id (chanHonestSpec G)).attachLeft (authChannel G)) = PMF.pure true := by
    rw [exec_attachLeft_id, Distinguisher.exec, Distinguisher.run, deliveryDistinguisher,
      UC.Machine.eval_run_of_init_pure _ _
        (ProbComp.eval_pure (none : (authChannel G).machine.State))]
    erw [closeEval_runFrom_pure_step (authChannel G).machine (r := ()) (s' := some m) rfl,
      closeEval_runFrom_pure_step (authChannel G).machine (r := some m) (s' := some m) rfl,
      UC.Machine.runFrom_pure, UC.Machine.closeEval_pure, PMF.pure_map]
    simp only [decide_true]
  have hideal : (deliveryDistinguisher m).exec (σ.attachRight (deadChannel G)) =
      PMF.pure false := by
    let Mid := (σ.attachRight (deadChannel G)).machine
    rw [Distinguisher.exec, Distinguisher.run, deliveryDistinguisher,
      eval_run_eq_bind_fst Mid σ.machine.init.eval (fun sσ => ((sσ, PUnit.unit) : Mid.State)) (by
        simp only [Mid, deadChannel, Converter.attachRight, Converter.liftRight, Converter.attach,
          UC.Machine.liftRight, UC.Machine.comp, pmf_norm])]
    drop_uniform with sσ
    erw [closeEval_runFrom_pure_step Mid (r := ()) (s' := ((sσ, PUnit.unit) : Mid.State)) rfl,
      closeEval_runFrom_pure_step Mid (r := none) (s' := ((sσ, PUnit.unit) : Mid.State)) rfl,
      UC.Machine.runFrom_pure, UC.Machine.closeEval_pure, PMF.pure_map]
    simp only [reduceCtorEq, decide_false]
  rw [distAdvantage, hreal, hideal, Game.advantage_pure_false]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
/-- No construction with error `< 1` can realize `deadChannel` from `authChannel`. -/
theorem not_constructs_deadChannel {G : Type} [Nonempty G] {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Constructs (Converter.id (chanHonestSpec G)) (authChannel G) (deadChannel G) ε := by
  classical
  rintro ⟨σ, -, hadv⟩
  obtain ⟨m⟩ := ‹Nonempty G›
  have hle := hadv (deliveryDistinguisher m) trivial
  rw [nonSimulatable_resource_advantage_one m σ] at hle
  exact not_lt_of_ge hle hε
/-- Concrete eavesdropping distinguisher testing whether Eve recovers a uniform message `m ∈ G`. -/
@[expose] noncomputable def eavesdropDistinguisher (G : Type)
    [Fintype G] [Nonempty G] [DecidableEq G] :
    Distinguisher (chanHonestSpec G ⊕ₒ chanEveSpec G) where
  program := do
    let m ← ProbOracleComp.sample (ProbComp.uniform G)
    let _ ← ProbOracleComp.query (.inl (.send m))
    let e ← ProbOracleComp.query (.inr .eavesdrop)
    return decide (e = some m)
/-- Non-interference of `confChannel`: Eve's view after Alice sends `m` is independent of `m`. -/
theorem confChannel_liftRight_indep_msg {G α : Type} (prog : ProbOracleComp confEveSpec α)
    (m m₀ : G) :
    (confChannel G).machine.runFrom (UC.Machine.liftRightProgram (chanHonestSpec G) prog)
        (some m : (confChannel G).machine.State) =
      Prod.map _root_.id (fun _ => (some m : (confChannel G).machine.State)) <$>
        (confChannel G).machine.runFrom (UC.Machine.liftRightProgram (chanHonestSpec G) prog)
          (some m₀ : (confChannel G).machine.State) := by
  let s₁ : (confChannel G).machine.State := some m
  let s₀ : (confChannel G).machine.State := some m₀
  change (confChannel G).machine.runFrom _ s₁ =
    Prod.map _root_.id (fun _ => s₁) <$> (confChannel G).machine.runFrom _ s₀
  induction prog using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, UC.Machine.liftRightProgram_bind]
    rcases q with k | q
    · have hs : UC.Machine.liftRightProgram (chanHonestSpec G)
          (OracleComp.query (spec := probOracleSpec confEveSpec) (.inl k)) =
          ProbOracleComp.sample (ProbComp.unifFin k) :=
        UC.Machine.liftRightProgram_sample (chanHonestSpec G) (ProbComp.unifFin k)
      rw [hs, UC.Machine.runFrom_bind, UC.Machine.runFrom_bind, UC.Machine.runFrom_sample,
        UC.Machine.runFrom_sample, bind_map_left, bind_map_left, map_eq_pure_bind, bind_assoc]
      exact bind_congr fun x => by rw [ih x, map_eq_pure_bind]
    · cases q
      have hq := UC.Machine.liftRightProgram_query (R := confEveSpec) (chanHonestSpec G)
        ConfEveQ.hasSent
      have h1 : ((confChannel G).machine.handle (.inr .hasSent)).run s₁ = pure (true, s₁) := rfl
      have h0 : ((confChannel G).machine.handle (.inr .hasSent)).run s₀ = pure (true, s₀) := rfl
      erw [hq, UC.Machine.runFrom_bind, UC.Machine.runFrom_bind, UC.Machine.runFrom_query,
        UC.Machine.runFrom_query, h1, h0, pure_bind, pure_bind]
      exact ih true
/-- Confidentiality negative witness: plaintext transmission over `authChannel G` cannot be
simulated on `confChannel G`; every simulator suffers advantage `≥ 1 - (Fintype.card G : ℝ≥0)⁻¹`. -/
theorem plaintextChannel_eavesdrop_advantage_ge
    (G : Type) [Fintype G] [Nonempty G] [DecidableEq G]
    (σ : Converter confEveSpec (chanEveSpec G)) :
    1 - (Fintype.card G : ℝ≥0)⁻¹ ≤
      distAdvantage (eavesdropDistinguisher G)
        ((Converter.id (chanHonestSpec G)).attachLeft (authChannel G))
        (σ.attachRight (confChannel G)) := by
  obtain ⟨m₀⟩ := ‹Nonempty G›
  let Mid := (σ.attachRight (confChannel G)).machine
  have hreal : (eavesdropDistinguisher G).exec
      ((Converter.id (chanHonestSpec G)).attachLeft (authChannel G)) = PMF.pure true := by
    rw [exec_attachLeft_id, Distinguisher.exec, Distinguisher.run, eavesdropDistinguisher]
    erw [UC.Machine.eval_run_sample_bind]
    drop_uniform with m
    rw [UC.Machine.eval_run_of_init_pure _ _
      (ProbComp.eval_pure (none : (authChannel G).machine.State))]
    erw [closeEval_runFrom_pure_step (authChannel G).machine (r := ()) (s' := some m) rfl,
      closeEval_runFrom_pure_step (authChannel G).machine (r := some m) (s' := some m) rfl,
      UC.Machine.runFrom_pure, UC.Machine.closeEval_pure, PMF.pure_map]
    simp only [decide_true]
  let μ : PMF (Option G) := σ.machine.init.eval.bind fun sσ =>
    (UC.Machine.closeEval ((confChannel G).machine.runFrom
      (UC.Machine.liftRightProgram (chanHonestSpec G) ((σ.machine.handle .eavesdrop).run sσ))
      (some m₀ : (confChannel G).machine.State))).map (fun ((e, _), _) => e)
  have hideal : (eavesdropDistinguisher G).exec (σ.attachRight (confChannel G)) =
      μ.bind fun e => (PMF.uniformOfFintype G).map (fun m => decide (e = some m)) := by
    rw [Distinguisher.exec, Distinguisher.run, eavesdropDistinguisher]
    erw [UC.Machine.eval_run_sample_bind, ProbComp.eval_uniform]
    have hpt : ∀ m : G, (Mid.run (ProbOracleComp.query (.inl (.send m)) >>= fun _ =>
        ProbOracleComp.query (.inr .eavesdrop) >>= fun e => pure (decide (e = some m)))).eval =
        μ.bind (fun e => PMF.pure (decide (e = some m))) := fun m => by
      rw [eval_run_eq_bind_fst Mid σ.machine.init.eval (fun sσ => ((sσ, none) : Mid.State)) (by
        simp only [Mid, confChannel, Converter.attachRight, Converter.liftRight, Converter.attach,
          UC.Machine.liftRight, UC.Machine.comp, pmf_norm])]
      simp only [μ, pmf_norm]
      refine congrArg (PMF.bind σ.machine.init.eval) (funext fun sσ => ?_)
      erw [closeEval_runFrom_pure_step Mid (r := ()) (s' := ((sσ, some m) : Mid.State)) rfl]
      have h2 : (Mid.handle (.inr .eavesdrop)).run ((sσ, some m) : Mid.State) = Equiv.prodAssoc _ _
          _ <$> (confChannel G).machine.runFrom (UC.Machine.liftRightProgram (chanHonestSpec G)
            ((σ.machine.handle .eavesdrop).run sσ)) (some m : (confChannel G).machine.State) := rfl
      erw [UC.Machine.runFrom_bind, UC.Machine.runFrom_query, h2,
        confChannel_liftRight_indep_msg _ m m₀, Functor.map_map, bind_map_left,
        UC.Machine.closeEval_bind, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ((e, _), _) => ?_)
      erw [UC.Machine.runFrom_pure, UC.Machine.closeEval_pure, PMF.pure_map]
      rfl
    change (PMF.uniformOfFintype G).bind (fun m => (Mid.run _).eval) = _
    simp only [hpt]
    pmf_swap
  rw [distAdvantage, hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  refine tsub_le_tsub_left ?_ 1
  rw [hideal]
  have hle : (μ.bind fun e => (PMF.uniformOfFintype G).map (fun m => decide (e = some m))) true ≤
      (Fintype.card G : ENNReal)⁻¹ := by
    rw [PMF.bind_apply]
    refine (tsum_le_tsum fun e =>
      mul_le_mul_of_nonneg_left (c := (Fintype.card G : ENNReal)⁻¹) ?_ zero_le).trans_eq ?_
    · rcases e with _ | g
      · simp only [reduceCtorEq, decide_false, PMF.map_apply, tsum_fintype, Bool.true_eq_false,
          ↓reduceIte, Finset.sum_const_zero, zero_le]
      · simp only [PMF.map_apply, PMF.uniformOfFintype_apply, Option.some.injEq, tsum_fintype,
          true_eq_decide_iff, eq_comm (a := g), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          le_rfl]
    · rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  ennreal_to_nnreal [Game.succProbability] using hle
/-- Plaintext over `authChannel G` cannot construct `confChannel G` with error `< 1 - 1 / |G|`. -/
theorem plaintextChannel_not_constructs_confChannel (G : Type) [Fintype G] [Nonempty G] {ε : ℝ≥0}
    (hε : ε < 1 - (Fintype.card G : ℝ≥0)⁻¹) :
    ¬ Constructs (Converter.id (chanHonestSpec G)) (authChannel G) (confChannel G) ε := by
  classical
  rintro ⟨σ, -, hadv⟩
  exact not_lt_of_ge
    ((plaintextChannel_eavesdrop_advantage_ge G σ).trans (hadv (eavesdropDistinguisher G) trivial))
    hε
private theorem one_sub_zmod_inv_eq {k : ℕ} [NeZero k] (q : ℝ≥0)
    (hq : (1 : ℝ) - (k : ℝ)⁻¹ = (q : ℝ)) : (1 : ℝ≥0) - (Fintype.card (ZMod k) : ℝ≥0)⁻¹ = q := by
  rw [ZMod.card k]
  have hle : ((k : ℝ≥0)⁻¹) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_one]
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne k)))
  apply NNReal.eq
  rw [NNReal.coe_sub hle, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast, hq]
/-- Binary specialization (`ZMod 2`): unencrypted plaintext leaks the bit with advantage `≥ 1/2`. -/
theorem plaintextChannel_eavesdrop_advantage_zmod2
    (σ : Converter confEveSpec (chanEveSpec (ZMod 2))) :
    (1 / 2 : ℝ≥0) ≤ distAdvantage (eavesdropDistinguisher (ZMod 2))
      ((Converter.id (chanHonestSpec (ZMod 2))).attachLeft (authChannel (ZMod 2)))
      (σ.attachRight (confChannel (ZMod 2))) := by
  have h := plaintextChannel_eavesdrop_advantage_ge (ZMod 2) σ
  rwa [one_sub_zmod_inv_eq (k := 2) (1 / 2) (by norm_num)] at h
/-- Byte specialization (`ZMod 256`): plaintext leaks the byte with advantage `≥ 255/256`. -/
theorem plaintextChannel_eavesdrop_advantage_zmod256
    (σ : Converter confEveSpec (chanEveSpec (ZMod 256))) :
    (255 / 256 : ℝ≥0) ≤ distAdvantage (eavesdropDistinguisher (ZMod 256))
      ((Converter.id (chanHonestSpec (ZMod 256))).attachLeft (authChannel (ZMod 256)))
      (σ.attachRight (confChannel (ZMod 256))) := by
  have h := plaintextChannel_eavesdrop_advantage_ge (ZMod 256) σ
  rwa [one_sub_zmod_inv_eq (k := 256) (255 / 256) (by norm_num)] at h
/-! #### Checked non-vacuity and negative examples -/
private example :
    Constructs ((Converter.id (chanHonestSpec (ZMod 2))).comp (otpConverter (ZMod 2)))
      ((keyResource (ZMod 2)).parTwo (authChannel (ZMod 2))) (confChannel (ZMod 2)) (0 + 0) :=
  Constructs.comp_serial (otp_constructs_confChannel (ZMod 2)) (Constructs.refl _)
private example :
    ¬ Constructs (Converter.id (chanHonestSpec (ZMod 2)))
      (authChannel (ZMod 2)) (deadChannel (ZMod 2)) 0 :=
  not_constructs_deadChannel (G := ZMod 2) (by norm_num)
private example :
    ¬ Constructs (Converter.id (chanHonestSpec (ZMod 2)))
      (authChannel (ZMod 2)) (confChannel (ZMod 2)) 0 :=
  plaintextChannel_not_constructs_confChannel (ZMod 2) (by
    rw [ZMod.card 2]
    norm_num)

end NegativeWitnesses

end Cslib.Crypto.Models.ConstructiveCrypto
