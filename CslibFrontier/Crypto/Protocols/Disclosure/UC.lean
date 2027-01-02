/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

public import CslibFrontier.Crypto.Protocols.Disclosure.Contract
public import CslibFrontier.Crypto.Protocols.UC.Uniform
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.StatisticalDistance.Zero

/-!
# Running a disclosure as a UC service

One activation takes a whole client plan and returns the resulting transcript.
It uses fresh coins each time. An environment may adaptively request more such
runs. Only the choice of the source law persists across activations.

## Main results

* `uniformEmulates_fresh_iff` reduces all UC interactions with two families of
  these services to equality of their one-activation reply laws.
* `serves_iff_uniformEmulates` characterizes a shared disclosure strategy by
  the existence of one ideal reply sampler for the whole family.
* `private_iff_realizes` lets a finite decision proof discharge ordinary `UC.Realizes`
  with a disclosure-constrained ideal reply sampler.

## References

The execution model is Frontier's call-bounded statistical UC. The positive
direction uses `UC.eval_exec_eq_of_kernel`. The negative direction uses a
one-query environment as in `UC.CompositionConcrete`, here with arbitrary
inputs, outputs and Boolean tests. This interface does not expose activations
inside a plan or reuse a draw across requests.
-/

public section

namespace Cslib.Crypto.Disclosure

open Protocols.UC Cslib.Probability

variable {X V R : Type} {W H : Type*}

/-- A one-party service. Each activation runs a fresh copy of the given sampler.
The network port is silent. -/
@[expose] def fresh (p : X → ProbComp V) : IdealFunctionality 1 X V Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ x _ := (fun v => (some v, ())) <$> p x
  onBackdoor _ := pure ()

private def ask {Q T : Type} (x : X) (test : V → Bool) : Environment 1 X V Q T :=
  fun _ _ => (fun v => v.elim false test) <$> queryParty (0 : Fin 1) x

private theorem ask_bounded {Q T : Type} (x : X) (test : V → Bool) :
    (ask (Q := Q) (T := T) x test).PolyBounded 1 := by
  intro k z
  rw [Polynomial.eval_one]
  unfold ask
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private theorem ask_eval {Q T : Type} (p : X → ProbComp V) (x : X) (test : V → Bool)
    (S : ExecAdversary 1 X V Unit Unit Q T) (k : ℕ) :
    (exec (fresh p).toProtocol S ∅ (ask x test) k []).eval = (p x).eval.map test := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have h (s : (execMachine (fresh p).toProtocol S k ∅).State) :
      (Machine.closeEval ((execMachine (fresh p).toProtocol S k ∅).runFrom
        (ask x test k []) s)).map Prod.fst = (p x).eval.map test := by
    simp only [ask, queryParty, Machine.runFrom_map, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0), Machine.closeEval_map]
    simp [IdealFunctionality.toProtocol, fresh, StateT.run, PMF.map_comp, Function.comp_def]
  simp only [h, PMF.bind_const]

private theorem fresh_eval {Q T : Type} (p r : X → ProbComp V) (h : ∀ x, (p x).eval = (r x).eval)
    (A : ExecAdversary 1 X V Unit Unit Q T) (C : Finset (Fin 1))
    (Z : Environment 1 X V Q T) (k : ℕ) (z) :
    (exec (fresh p).toProtocol A C Z k z).eval = (exec (fresh r).toProtocol A C Z k z).eval := by
  refine eval_exec_eq_of_kernel A C Z k z (fun _ => True) PMF.pure ?_
    (by intros; trivial) ?_ (by intros; trivial)
  · exact PMF.bind_pure _
  intro q s _
  rcases q with ⟨i, x⟩ | u
  · simp [IdealFunctionality.toProtocol, fresh, StateT.run, h, PMF.pure_map]
  · erw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map]
    rfl

/-- Fresh stateless services with fixed reply distributions are particularly simple.
A single honest activation detects a difference. Equality lets us use the same
adversary on both sides of every execution, even with static corruptions. -/
theorem uniformEmulates_fresh_iff (p r : W → X → ProbComp V) :
    UniformEmulates (fun w => (fresh (p w)).toProtocol) (fun w => (fresh (r w)).toProtocol) ↔
      ∀ w x, (p w x).eval = (r w x).eval := by
  constructor
  · intro h w x
    have g := h.along (fun _ => w)
    rw [emulates_iff_emulatesDummy] at g
    obtain ⟨s, _, _, hs⟩ := g
    obtain ⟨ν, hn, ht⟩ := hs 1
    have eq (test : V → Bool) : (p w x).eval.map test = (r w x).eval.map test := by
      apply Game.advantage_eq_zero_iff.mp
      by_contra hne
      apply not_negligible_const hne
      apply negligible_of_le hn
      intro k
      have hk := ht ∅ (ask x test) (ask_bounded x test) k []
      change advantage (fresh (p w)).toProtocol (fresh (r w)).toProtocol _ s ∅ _ k [] ≤ ν k at hk
      rwa [advantage, ask_eval, ask_eval] at hk
    classical
    ext v
    have hv := congrArg (fun g : PMF Bool => g true) (eq fun u => decide (u = v))
    simpa [PMF.map_apply] using hv
  · intro h Q T A pA ha
    refine ⟨A, pA, ha, fun w _ => ⟨_, negligible_zero, fun C Z _ k z => ?_⟩⟩
    change advantage (fresh (p (w k))).toProtocol (fresh (r (w k))).toProtocol A A C Z k z ≤ 0
    rw [advantage, fresh_eval _ _ (h (w k)), Game.advantage_self]

/-- With nonempty samplable sources, a disclosure serves a family exactly when a
single legal strategy has a sampler whose fresh UC service is emulated by
all real choices of source. The sampler need not be supplied for every strategy.
A successful one can use any one real source as a representative. -/
theorem serves_iff_uniformEmulates (P : Disclosure X R V H) {laws : Set (PMF R)}
    [Nonempty laws] (draw : laws → ProbComp R) (hd : ∀ w, (draw w).eval = w.val) :
    P.Serves laws ↔ ∃ (s : P.Strategy) (g : X → ProbComp V),
      (∀ x, (g x).eval = P.ideal s x) ∧
        UniformEmulates (fun w => (fresh (fun x => P.view x <$> draw w)).toProtocol)
          (fun _ => (fresh g).toProtocol) := by
  constructor
  · rintro ⟨s, hs⟩
    let a := Classical.arbitrary laws
    refine ⟨s, fun x => P.view x <$> draw a, ?_, (uniformEmulates_fresh_iff _ (fun _ => _)).mpr ?_⟩
    · intro x
      rw [ProbComp.eval_map, hd, hs]
    · intro w x
      rw [ProbComp.eval_map, hd, hs, ProbComp.eval_map, hd, hs]
  · rintro ⟨s, g, hg, hu⟩
    refine ⟨s, fun w x => ?_⟩
    have h := (uniformEmulates_fresh_iff _ (fun _ => g)).mp hu w x
    rwa [ProbComp.eval_map, hd, hg] at h

/-- Perfect privacy of one samplable plan service is exactly realization of some
fresh service implementing a legal simulated reply law on every plan. The
constraint on the ideal sampler is distributional. It need not run online. -/
theorem private_iff_realizes (P : Disclosure X R V H) (draw : ProbComp R) :
    P.Private draw.eval 0 ↔ ∃ (s : P.Strategy) (g : X → ProbComp V),
      (∀ x, (g x).eval = P.ideal s x) ∧
        Realizes (fresh (fun x => P.view x <$> draw)).toProtocol (fresh g) := by
  let laws : Set (PMF R) := {draw.eval}
  let _ : Nonempty laws := ⟨⟨draw.eval, rfl⟩⟩
  have eq : P.Private draw.eval 0 ↔ P.Serves laws := by
    simp only [Private, ENNReal.coe_zero, closeTo_zero_iff]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s, fun w x => ?_⟩
      rw [show w.val = draw.eval from w.property, hs]
    · rintro ⟨s, hs⟩
      exact ⟨s, hs ⟨draw.eval, rfl⟩⟩
  rw [eq, serves_iff_uniformEmulates P (fun _ => draw) (fun w => Eq.symm w.property)]
  simp only [uniformEmulates_const, Realizes]

end Cslib.Crypto.Disclosure
