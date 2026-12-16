/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Classical replacement in quantum execution

Classical machines with the same output law for every classical program also have the same output
law when lifted and used by a quantum program. An ordinary port call only changes the machine's
classical state. A device operation only changes the caller's device state. The proof preserves
classical observational equivalence of the state weights for each reply, and applies it under the
device transition's probability law.
-/

namespace Cslib

open scoped ENNReal

private abbrev Kernel {ι : Type} (E : ι → Type) (S : Type) :=
  (q : ι) → S → PMF (E q × S)

private noncomputable def accept {ι S : Type} {E : ι → Type}
    (kernel : Kernel E S) (program : OracleComp E Bool) (s : S) : ℝ≥0∞ :=
  ((OracleComp.runWith kernel program s).map Prod.fst) true

private noncomputable def weightAfter {S R : Type} (weight : S → ℝ≥0∞)
    (step : S → PMF (R × S)) (r : R) (next : S) : ℝ≥0∞ :=
  ∑' s, weight s * step s (r, next)

private theorem weighted_bind {S R T : Type} (weight : S → ℝ≥0∞)
    (step : S → PMF (R × T)) (value : R × T → ℝ≥0∞) :
    (∑' s, weight s * ∑' x, step s x * value x) =
      ∑' x, (∑' s, weight s * step s x) * value x := by
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]
  exact tsum_comm

private theorem accept_query {ι S : Type} {E : ι → Type} (kernel : Kernel E S)
    (q : ι) (next : E q → OracleComp E Bool) (s : S) :
    accept kernel (PFunctor.FreeM.liftBind q next) s =
      ∑' x, kernel q s x * accept kernel (next x.1) x.2 := by
  unfold accept
  change ((kernel q s).bind (fun x => OracleComp.runWith kernel (next x.1) x.2)).map
    Prod.fst true = _
  rw [PMF.map_bind, PMF.bind_apply]

private def SameTests {ι S T : Type} {E : ι → Type} (first : Kernel E S) (second : Kernel E T)
    (w : S → ℝ≥0∞) (v : T → ℝ≥0∞) : Prop :=
  ∀ probe : OracleComp E Bool, (∑' s, w s * accept first probe s) =
    ∑' t, v t * accept second probe t

private theorem sameTests_after {ι S T : Type} {E : ι → Type} {first : Kernel E S}
    {second : Kernel E T} {w : S → ℝ≥0∞} {v : T → ℝ≥0∞}
    (h : SameTests first second w v) (q : ι) (r : E q) :
    SameTests first second (weightAfter w (first q) r) (weightAfter v (second q) r) := by
  classical
  intro probe
  let next (x : E q) : OracleComp E Bool := if x = r then probe else pure false
  have hr {U : Type} (kernel : Kernel E U) (d : U → ℝ≥0∞) :
      (∑' s, d s * accept kernel (.liftBind q next) s) =
        ∑' t, weightAfter d (kernel q) r t * accept kernel probe t := by
    simp only [accept_query, weighted_bind]
    rw [tsum_prod (f := fun x t => (∑' s, d s * kernel q s (x, t)) * accept kernel (next x) t)]
    rw [tsum_eq_single r]
    · simp [next, weightAfter]
    · intro x hx
      simp [next, hx, accept, OracleComp.runWith_pure, PMF.pure_apply]
  simpa only [hr] using h (.liftBind q next)

private noncomputable def separate {ι η ι' S D : Type} {E : ι → Type} {F : η → Type}
    (port : ι' → ι) (kernel : Kernel E S) (extra : Kernel F D) :
    Kernel (OracleSpec.sum F (E ∘ port)) (S × D)
  | .inl q, (s, d) => (extra q d).map fun (r, d') => (r, s, d')
  | .inr q, (s, d) => (kernel (port q) s).map fun (r, s') => (r, s', d)

private theorem sameTests_separate {ι η ι' S T D : Type} {E : ι → Type} {F : η → Type}
    {first : Kernel E S} {second : Kernel E T} (port : ι' → ι) (extra : Kernel F D)
    (program : OracleComp (OracleSpec.sum F (E ∘ port)) Bool)
    (w : S → ℝ≥0∞) (v : T → ℝ≥0∞)
    (h : SameTests first second w v) (d : D) :
    (∑' s, w s * accept (separate port first extra) program (s, d)) =
      ∑' t, v t * accept (separate port second extra) program (t, d) := by
  induction program generalizing w v d with
  | pure b =>
    change (∑' s, w s * accept (separate port first extra) (pure b) (s, d)) =
      ∑' t, v t * accept (separate port second extra) (pure b) (t, d)
    simpa only [accept, OracleComp.runWith_pure, PMF.pure_map] using h (pure b)
  | liftBind request next ih =>
    cases request with
    | inl q =>
      simp only [accept_query, separate, Probability.PMF.tsum_map_mul]
      have exchange {U R : Type} (weight : U → ℝ≥0∞) (p : PMF R) (f : U → R → ℝ≥0∞) :
          (∑' s, weight s * ∑' x, p x * f s x) = ∑' x, p x * ∑' s, weight s * f s x := by
        simp only [← ENNReal.tsum_mul_left, mul_left_comm (weight _) (p _)]
        exact tsum_comm
      rw [exchange, exchange]
      exact tsum_congr fun x => congrArg (extra q d x * ·) (ih x.1 w v h x.2)
    | inr q =>
      simp only [accept_query, separate, Probability.PMF.tsum_map_mul, weighted_bind]
      rw [tsum_prod (f := fun r s =>
          (∑' u, w u * first (port q) u (r, s)) * accept (separate port first extra)
            (next r) (s, d)),
        tsum_prod (f := fun r t =>
          (∑' u, v u * second (port q) u (r, t)) * accept (separate port second extra)
            (next r) (t, d))]
      exact tsum_congr fun r => ih r _ _ (sameTests_after h (port q) r) d

end Cslib

namespace Cslib.Crypto.Protocols.UC.Quantum

open _root_.Cslib.Quantum

namespace QMachine

variable {ι : Type} {L E : ι → Type}

private noncomputable abbrev deviceKernel (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :
    Kernel (probOracleSpec (QDevice W)) (DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :=
  OracleComp.sumHandler (fun n ρ => (ProbComp.unifOracle n).map (·, ρ))
    (fun (op : QOp W) => closedHandler (W ⊕ Empty) (.inl (op.map Function.Embedding.inl)))

private noncomputable abbrev classicalKernel (M : Machine OracleSpec.empty E) : Kernel E M.State :=
  fun q s => Machine.closeEval ((M.handle q).run s)

private theorem closedCall_ofMachine {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (M : Machine OracleSpec.empty E) (q : ι) (e : L q ↪ W)
    (s : M.State × DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
    closedCall (ofMachine (fun _ => Empty) L M) W Ref (.inr ⟨q, e⟩) s =
      (classicalKernel M q s.1).map fun (r, s') => (r, s', s.2) := by
  rw [closedCall_inr]
  change (ProbOracleComp.runWith _ (ProbOracleComp.simulate (wireMap (resolve e))
    (ProbOracleComp.simulate liftC ((M.handle q).run s.1))) s.2).map _ = _
  rw [simulate_wireMap_liftC, Machine.simulate_closed, ProbOracleComp.runWith_sample, PMF.map_comp]
  rfl

private def reassociate (W : Type) :
    (q : ℕ ⊕ (QOp W ⊕ ((i : ι) × (L i ↪ W)))) →
      OracleComp (OracleSpec.sum (probOracleSpec (QDevice W))
        (QCall W L E)) (probOracleSpec (QPorts W L E) q)
  | .inl n => OracleComp.query (spec := OracleSpec.sum (probOracleSpec (QDevice W))
      (QCall W L E)) (.inl (.inl n))
  | .inr (.inl op) => OracleComp.query (spec := OracleSpec.sum (probOracleSpec (QDevice W))
      (QCall W L E)) (.inl (.inr op))
  | .inr (.inr port) => OracleComp.query (spec := OracleSpec.sum (probOracleSpec (QDevice W))
      (QCall W L E)) (.inr port)

private theorem runWith_ofMachine {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (M : Machine OracleSpec.empty E) (Z : ProbOracleComp (QPorts W L E) α)
    (s : M.State × DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
    ProbOracleComp.runWith (closedCall (ofMachine (fun _ => Empty) L M) W Ref) Z s =
      OracleComp.runWith (separate (fun p : (q : ι) × (L q ↪ W) => p.1)
        (classicalKernel M) (deviceKernel W Ref))
        (OracleComp.substitute (reassociate W) Z) s := by
  rw [OracleComp.runWith_substitute, ProbOracleComp.runWith]
  congr 1
  funext req st
  cases req with
  | inl n =>
    simp only [reassociate, OracleComp.runWith_query, OracleComp.sumHandler, separate,
      deviceKernel, PMF.map_comp]
    rfl
  | inr req =>
    cases req with
    | inl op =>
      simp only [reassociate, OracleComp.runWith_query, OracleComp.sumHandler, closedCall_inl,
        separate, deviceKernel]
    | inr port =>
      obtain ⟨q, e⟩ := port
      simp only [reassociate, OracleComp.runWith_query, OracleComp.sumHandler, closedCall_ofMachine,
        separate]

public section

/-- Agreement for every classical Boolean test implies agreement for any quantum caller of the
lifted closed machines. Each machine ignores the caller's lent wires, and the caller can use
arbitrary device operations and an arbitrary entangled initial state. -/
theorem runEq_ofMachine_of_eval_run_eq (M N : Machine OracleSpec.empty E)
    (h : ∀ Z : ProbOracleComp E Bool, (M.run Z).eval = (N.run Z).eval) :
    RunEq (ofMachine (fun _ => Empty) L M) (ofMachine (fun _ => Empty) L N) := by
  classical
  intro W Ref α _ _ _ Z ρ
  have htests : SameTests (classicalKernel M) (classicalKernel N) M.init.eval N.init.eval := by
    intro test
    have h' := congrArg (fun p : PMF Bool => p true) (h (OracleComp.liftRight test))
    simpa only [Machine.eval_run_eq_bind_closeEval, Machine.closeEval_runFrom,
      ProbOracleComp.runWith_liftRight, PMF.bind_apply, accept] using h'
  rw [run_eq_closedCall, run_eq_closedCall]
  ext a
  simp only [runWith_ofMachine M Z, runWith_ofMachine N Z, PMF.bind_apply]
  let f (x : α) := decide (x = a)
  let program := OracleComp.substitute (reassociate W) Z
  have ht := sameTests_separate (fun p : (q : ι) × (L q ↪ W) => p.1) (deviceKernel W Ref)
    (f <$> program) M.init.eval N.init.eval htests (zeroExtend ρ (Wires.card Empty))
  have observer {j S : Type} {F : j → Type} (kernel : Kernel F S)
      (program : OracleComp F α) (s : S) :
      accept kernel (f <$> program) s = ((OracleComp.runWith kernel program s).map Prod.fst) a := by
    rw [accept, OracleComp.runWith_map, PMF.map_comp,
      show Prod.fst ∘ Prod.map f id = f ∘ Prod.fst from rfl, ← PMF.map_comp]
    exact Cslib.Probability.PMF.map_decide_eq_apply_true _ a
  simpa only [observer] using ht

/-- Composing two lifted classical machines, with no lending at their shared port, has the
same run law as lifting the classical composition. -/
theorem runEq_comp_ofMachine {j : Type} {LJ J : j → Type} [∀ q, IsEmpty (LJ q)]
    (A : Machine J E) (P : Machine OracleSpec.empty J) :
    RunEq ((ofMachine LJ L A).comp (ofMachine (fun _ => Empty) LJ P))
      (ofMachine (fun _ => Empty) L (A.comp P)) := by
  let e : Empty ⊕ Empty ≃ Empty := Equiv.equivOfIsEmpty _ _
  intro W Ref α _ _ _ Z ρ
  refine runEq_of_place (M := (ofMachine LJ L A).comp (ofMachine (fun _ => Empty) LJ P))
    (N := ofMachine (fun _ => Empty) L (A.comp P)) e id ?_ ?_ Z ρ
  · change (A.comp P).init.eval = (A.comp P).init.eval.map id
    exact (PMF.map_id _).symm
  · intro q s
    rcases s with ⟨a, b⟩
    let below := (ofMachine (fun _ => Empty) LJ P).below Empty
      (Function.Embedding.refl ((Empty ⊕ Empty) ⊕ L q))
    have runFrom (Y : ProbOracleComp J (E q × A.State)) :
        below.runFrom (ProbOracleComp.simulate liftC Y) b =
          ProbOracleComp.simulate liftC (P.runFrom Y b) := by
      refine (Machine.runFrom_simulate_left below P _root_.id liftC liftC
        (fun p t => ?_) Y b).trans (id_map _)
      refine (Machine.runFrom_query _ _ _).trans ?_
      exact (simulate_wireMap_liftC
        (innerWires (Function.Embedding.refl ((Empty ⊕ Empty) ⊕ L q))
          (Function.Embedding.ofIsEmpty : LJ p ↪ Empty ⊕ L q)) ((P.handle p).run t)).trans
            (id_map _).symm
    change (fun x => (x.1, id x.2)) <$> ProbOracleComp.simulate
      (wireMap (Equiv.sumCongr e (Equiv.refl (L q))).toEmbedding)
      ((((ofMachine LJ L A).comp (ofMachine (fun _ => Empty) LJ P)).handle q).run (a, b)) =
      ProbOracleComp.simulate liftC (((A.comp P).handle q).run (a, b))
    rw [show (fun x : E q × (A.State × P.State) => (x.1, id x.2)) = id from rfl, id_map,
      comp_handle_run_below]
    change ProbOracleComp.simulate _ (Equiv.prodAssoc _ _ _ <$>
      below.runFrom (ProbOracleComp.simulate liftC ((A.handle q).run a)) b) = _
    rw [runFrom, ProbOracleComp.simulate_map, simulate_wireMap_liftC]
    exact (ProbOracleComp.simulate_map _ _ _).symm
end
end QMachine
end Cslib.Crypto.Protocols.UC.Quantum
