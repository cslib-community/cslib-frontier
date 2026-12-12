/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Core
public import CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Hints
public import CslibFrontier.Foundations.Algebra.Negacyclic

import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FinCases

/-!
# EpochPIR Security, Modular Composition, and Adaptive Privacy

Formalizes the security and composition theorems for EpochPIR layered on
`CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Hints`,
`CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Core`, and
`CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion`:

1. **Adaptive rotated-secret column privacy** (`NegacyclicRevInvariant`, `SignInvariantCoeffLaw`,
   `negacyclicRevInvariant_uniform`, `negacyclicRevInvariant_of_signInvariant_pi`,
   `adaptivePrefixLoop`, `idealPrefixLoop`, `eval_adaptivePrefixLoop_uniform`,
   `colAdaptiveTranscriptComp`, `colAdaptiveRealGame`, `colAdaptiveIdealGame`,
   `epochPIR_rotatedSecrets_adaptive_privacy_le`,
   `epochPIR_rotatedSecrets_adaptive_privacy_le_of_signInvariant`):
   for any `negacyclicRev`-invariant (in particular, uniform or coordinatewise sign-invariant
   i.i.d.) secret law on `Negacyclic (ZMod q) d` and any adaptive `d`-query column strategy,
   distinguishing two adaptive query streams reduces directly to two explicit rank-`1`, `m`-sample
   `ModuleLWE` distinguishers (`colAdaptiveLWEDist`) with zero `d`-factor security loss.
2. **Modular composition correctness** (`epochPIR_colSelect_phase_and_noise_le`,
   `epochPIR_compose_correct`): composes `CoeffExpansion.expand`, `hintProduct`, `roundHint` /
   `roundAns`, `colSelect`, and any pluggable `RowSelector` satisfying `CorrectWithNoiseBound`,
   retrieving `D bStar lStar jStar` across every epoch query `k : Fin (2 ^ m)`.
3. **Adaptive 3-hybrid composition privacy** (`EpochPIRAdaptiveStrategy`, `rowQueryPrefixLoop`,
   `RowSelector.oracleQueryGame`, `RowSelector.oracleQueryAdv`, `uniformExpandPair`,
   `sampleUniformExpandPair`, `expandCircWithRowGame`, `epochPIRComposeLWEDist`,
   `epochPIRComposeChooseRow`, `epochPIRComposeRowDist`, `epochPIRRealView`,
   `epochPIR_compose_adaptive_privacy_le`):
   bounds the adaptive distinguishing advantage of `EpochPIR[Col, Row]` between any two adaptive
   `d`-query strategies by the sum of explicit `Row.oracleQueryAdv`, two explicit rank-`1`
   `ModuleLWE.advantage` terms, and `circAdv_expand`.
4. **End-to-end CMux instantiation** (`epochPIR_cmux_instantiation_correct_and_private`):
   instantiates `RowSelector` with `cmuxRowSelector` and pairs concrete correctness with the
   adaptive 3-hybrid privacy bound.

## Scope and modeling boundaries

* **Concrete game-hop reductions & explicit circular-security term**: All privacy statements give
  explicit concrete advantage bounds in terms of `ModuleLWE.advantage`, `Row.oracleQueryAdv`, and
  the key-expansion circular-security hybrid `circAdv_expand`; asymptotic strict-PPT adversary
  realizations and machine runtime certificates are outside this module's scope.
* **No primary-source internal locators**: Background references below were not inspected for
  internal PDF theorem/section locators, and no `CslibFrontierResults/` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.NegacyclicRevInvariant`,
  `Cslib.Crypto.Protocols.PIR.Computational.SignInvariantCoeffLaw`: secret-law symmetry predicates.
* `Cslib.Crypto.Protocols.PIR.Computational.adaptivePrefixLoop`,
  `Cslib.Crypto.Protocols.PIR.Computational.idealPrefixLoop`,
  `Cslib.Crypto.Protocols.PIR.Computational.colAdaptiveRealGame`: adaptive column-query
  transcript loops and real column privacy game.
* `Cslib.Crypto.Protocols.PIR.Computational.EpochPIRAdaptiveStrategy`,
  `Cslib.Crypto.Protocols.PIR.Computational.EpochPIRPubCtx`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochPIRPubDist`,
  `Cslib.Crypto.Protocols.PIR.Computational.RowSelector.oracleQueryGame`,
  `Cslib.Crypto.Protocols.PIR.Computational.expandCircWithRowGame`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochPIRComposeLWEDist`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochPIRComposeChooseRow`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochPIRComposeRowDist`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochPIRRealView`: composed adaptive `EpochPIR`
  strategy, row-selector oracle game, explicit reduction distinguishers, and circular-security
  hybrid game.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.epochPIR_rotatedSecrets_adaptive_privacy_le`:
  rank-`1` `ModuleLWE` bound with zero `d`-factor loss for adaptive rotated-secret column queries.
* `Cslib.Crypto.Protocols.PIR.Computational.epochPIR_compose_correct`: end-to-end correctness of
  `EpochPIR[Col, Row]` across all `2 ^ m` epoch queries.
* `Cslib.Crypto.Protocols.PIR.Computational.epochPIR_compose_adaptive_privacy_le`: concrete
  3-hybrid adaptive privacy bound with explicit `Row.oracleQueryAdv`, `ModuleLWE.advantage`, and
  `circAdv_expand` terms.
* `Cslib.Crypto.Protocols.PIR.Computational.epochPIR_cmux_instantiation_correct_and_private`:
  combined correctness and adaptive privacy for `EpochPIR[Col, cmuxRowSelector]`.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *EpochPIR: Low Amortized Communication
  PIR at Near-Optimal Throughput*][AkhavanMahdaviPatelSeoYeo2026EpochPIR], Cryptology ePrint
  Archive, Paper 2026/3025, 2026.
* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

open scoped BigOperators Matrix NNReal

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion
  Cslib.Crypto.RLWE.InspiRING Probability

/-! ## Section 1: Rotated-Secrets Adaptive Privacy -/

/-- Secret-law invariance under the negacyclic coefficient reversal `negacyclicRev`:
holds automatically for uniform secrets and for coordinatewise sign-invariant i.i.d. laws. -/
@[expose] def NegacyclicRevInvariant {d q : ℕ}
    (secretLaw : PMF (Negacyclic (ZMod q) d)) : Prop :=
  secretLaw.map (fun s => negacyclicRev s.coeffs) = secretLaw

/-- Coordinatewise sign-invariance (`μ(-x) = μ(x)`) for a scalar coefficient distribution
over `ZMod q`. -/
@[expose] def SignInvariantCoeffLaw {q : ℕ} (μ : PMF (ZMod q)) : Prop :=
  μ.map Neg.neg = μ

/-- Uniform secrets on `Negacyclic (ZMod q) d` are `negacyclicRev`-invariant. -/
theorem negacyclicRevInvariant_uniform {d q : ℕ} [NeZero q] :
    NegacyclicRevInvariant (PMF.uniformOfFintype (Negacyclic (ZMod q) d)) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv
    (Negacyclic.coeffsEquiv.trans (negacyclicRevEquiv (ZMod q) d))

/-- Coordinatewise sign-invariant i.i.d. coefficient laws induce a `negacyclicRev`-invariant
distribution on `Negacyclic (ZMod q) d`. -/
theorem negacyclicRevInvariant_of_signInvariant_pi {d q : ℕ} [NeZero q] (hd : d ≠ 0)
    {μ : PMF (ZMod q)} (hμ : SignInvariantCoeffLaw μ) :
    NegacyclicRevInvariant
      ((Cslib.Probability.PMF.pi fun _ : Fin d => μ).map Negacyclic.ofCoeffs) := by
  unfold NegacyclicRevInvariant
  rw [PMF.map_comp]
  let revFin := negacyclicRevFinEquiv d hd
  let flipSign : Fin d → ZMod q → ZMod q := fun i x => if i.val = 0 then x else -x
  have hrev_inv : ∀ x : Fin d, revFin (revFin x) = x :=
    fun x => (negacyclicRevFinEquiv d hd).left_inv x
  have hrev0 : ∀ x : Fin d, (revFin x).val = 0 ↔ x.val = 0 := fun x => by
    by_cases hx : x.val = 0
    · simp [revFin, negacyclicRevFinEquiv, hx]
    · have : d - x.val ≠ 0 := Nat.sub_ne_zero_of_lt x.isLt
      simp [revFin, negacyclicRevFinEquiv, hx, this]
  have hfac : (fun f : Fin d → ZMod q => negacyclicRev (Negacyclic.ofCoeffs f).coeffs) =
      Negacyclic.ofCoeffs ∘ (fun f i => flipSign i (f (revFin i))) := by
    funext f
    ext i
    dsimp only [Function.comp_def, flipSign]
    conv_lhs =>
      rw [Negacyclic.coeffs_ofCoeffs, ← hrev_inv i, coeffs_negacyclicRev_revFin hd f (revFin i)]
    by_cases h0 : i.val = 0
    · simp [h0, (hrev0 i).mpr h0]
    · have hne : (revFin i).val ≠ 0 := mt (hrev0 i).mp h0
      simp [h0, hne]
  dsimp only [Function.comp_def]
  rw [hfac, ← PMF.map_comp]
  congr 1
  change ((Cslib.Probability.PMF.pi fun _ : Fin d => μ).map fun f i =>
      flipSign i (f (revFin i))) = _
  rw [show (fun f : Fin d → ZMod q => fun i => flipSign i (f (revFin i))) =
      (fun g : Fin d → ZMod q => fun i => flipSign i (g i)) ∘ (fun f i => f (revFin i)) from rfl,
    ← PMF.map_comp]
  have hperm : (Cslib.Probability.PMF.pi fun _ : Fin d => μ).map (fun f i => f (revFin i)) =
      Cslib.Probability.PMF.pi fun _ : Fin d => μ := by
    ext g
    rw [PMF.map_apply, tsum_eq_single (fun i => g (revFin i))]
    · have heq : g = fun i => g (revFin (revFin i)) :=
        funext fun i => congrArg g (hrev_inv i).symm
      rw [ite_eq_left heq]
      simp only [Cslib.Probability.PMF.pi_apply]
      exact Equiv.prod_comp revFin (fun i => μ (g i))
    · intro f hf
      rw [ite_eq_right]
      intro hgf
      apply hf
      funext i
      have h1 := congrFun hgf (revFin i)
      rw [hrev_inv i] at h1
      exact h1.symm
  rw [hperm, ← Cslib.Probability.PMF.pi_map]
  refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
  dsimp only [flipSign]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    exact PMF.map_id μ
  · simp only [h0, ↓reduceIte]
    exact hμ

private def finSnocEquiv (t : ℕ) (α : Type*) : (Fin t → α) × α ≃ (Fin (t + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last t))
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp [Fin.init_snoc, Fin.snoc_last]
  right_inv f := Fin.snoc_init_self f

private def funSwapEquiv (α β γ : Type*) : (α → β → γ) ≃ (β → α → γ) where
  toFun f b a := f a b
  invFun g a b := g b a
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bind_uniform_addRight {α γ : Type*} [AddCommGroup α] [Fintype α] [Nonempty α]
    (v : α) (F : α → PMF γ) :
    (PMF.uniformOfFintype α).bind (fun x => F (x + v)) = (PMF.uniformOfFintype α).bind F := by
  relabel_uniform ← Equiv.addRight (-v) with x
  simp

private theorem bind_uniform_fin_succ {α γ : Type*} [Fintype α] [Nonempty α] (t : ℕ)
    (F : (Fin (t + 1) → α) → PMF γ) :
    (PMF.uniformOfFintype (Fin (t + 1) → α)).bind F =
      (PMF.uniformOfFintype (Fin t → α)).bind fun f =>
        (PMF.uniformOfFintype α).bind fun a => F (Fin.snoc f a) := by
  relabel_uniform ← finSnocEquiv t α with p

/-- Adaptive `t`-step prefix loop consuming column vectors `B_cols : Fin t → Fin m → ZMod q`
together with randomized auxiliary messages `Aux` (either `Unit` for pure `Col` or `Row.Query`
for full `EpochPIR[Col, Row]`). -/
@[expose] noncomputable def adaptivePrefixLoop {Aux State : Type} {m d q : ℕ} [NeZero q]
    (Δ : ZMod q)
    (stepJ : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → Fin m)
    (sampleAux : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → ProbComp Aux)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (st : State) :
    ∀ (t : ℕ), t ≤ d → (Fin t → Fin m → ZMod q) →
      ProbComp (Fin t → (Fin m → ZMod q) × Aux)
  | 0, _ => fun _ => return Fin.elim0
  | t + 1, ht => fun B_cols => do
      let pref ← adaptivePrefixLoop Δ stepJ sampleAux A st t (Nat.le_of_succ_le ht)
        (Fin.init B_cols)
      let j := stepJ ⟨t, ht⟩ st A pref
      let c : Fin m → ZMod q := B_cols (Fin.last t) + Δ • Pi.single j 1
      let a ← sampleAux ⟨t, ht⟩ st A pref
      return Fin.snoc pref (c, a)

/-- Idealized `t`-step prefix loop where every SimplePIR column query `c_k` is drawn freshly and
uniformly in `Fin m → ZMod q`, independent of `stepJ`. -/
@[expose] noncomputable def idealPrefixLoop {Aux State : Type} {m d q : ℕ} [NeZero q]
    (sampleAux : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → ProbComp Aux)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (st : State) :
    ∀ (t : ℕ), t ≤ d → ProbComp (Fin t → (Fin m → ZMod q) × Aux)
  | 0, _ => return Fin.elim0
  | t + 1, ht => do
      let pref ← idealPrefixLoop sampleAux A st t (Nat.le_of_succ_le ht)
      let c ← ProbComp.uniform (Fin m → ZMod q)
      let a ← sampleAux ⟨t, ht⟩ st A pref
      return Fin.snoc pref (c, a)

/-- Inductive `t + 1` step showing uniform `B_cols` turns `adaptivePrefixLoop` into
`idealPrefixLoop`. -/
theorem eval_adaptivePrefixLoop_step {Aux State : Type} {m d q : ℕ} [NeZero q] (Δ : ZMod q)
    (stepJ : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → Fin m)
    (sampleAux : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → ProbComp Aux)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (st : State) (t : ℕ) (ht : t + 1 ≤ d)
    (ih : (PMF.uniformOfFintype (Fin t → Fin m → ZMod q)).bind
        (fun B_cols => ProbComp.eval
          (adaptivePrefixLoop Δ stepJ sampleAux A st t (Nat.le_of_succ_le ht) B_cols)) =
      ProbComp.eval (idealPrefixLoop sampleAux A st t (Nat.le_of_succ_le ht))) :
    (PMF.uniformOfFintype (Fin (t + 1) → Fin m → ZMod q)).bind
        (fun B_cols =>
          ProbComp.eval (adaptivePrefixLoop Δ stepJ sampleAux A st (t + 1) ht B_cols)) =
      ProbComp.eval (idealPrefixLoop sampleAux A st (t + 1) ht) := by
  rw [bind_uniform_fin_succ]
  simp only [adaptivePrefixLoop, idealPrefixLoop, ProbComp.eval_bind, ProbComp.eval_pure,
    Fin.init_snoc, Fin.snoc_last]
  trans ((PMF.uniformOfFintype (Fin t → Fin m → ZMod q)).bind fun B_0 =>
    (adaptivePrefixLoop Δ stepJ sampleAux A st t (Nat.le_of_succ_le ht) B_0).eval.bind
      fun pref => (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun b_last =>
        (sampleAux ⟨t, ht⟩ st A pref).eval.bind fun a =>
          PMF.pure (Fin.snoc (α := fun _ => (Fin m → ZMod q) × Aux) pref
            (b_last + Δ • Pi.single (stepJ ⟨t, ht⟩ st A pref) 1, a)))
  · pmf_swap
  rw [← PMF.bind_bind, ih]
  refine congrArg (PMF.bind _) (funext fun pref => ?_)
  rw [ProbComp.eval_uniform]
  convert bind_uniform_addRight (α := Fin m → ZMod q)
    (γ := Fin (t + 1) → (Fin m → ZMod q) × Aux)
    (Δ • Pi.single (stepJ ⟨t, ht⟩ st A pref) (1 : ZMod q))
    (fun c => (sampleAux ⟨t, ht⟩ st A pref).eval.bind fun a =>
      PMF.pure (Fin.snoc (α := fun _ => (Fin m → ZMod q) × Aux) pref (c, a)))

/-- Core adaptive uniformity lemma: when the `t` columns `B_cols : Fin t → Fin m → ZMod q`
are uniformly distributed, `adaptivePrefixLoop` matches `idealPrefixLoop` identically. -/
theorem eval_adaptivePrefixLoop_uniform {Aux State : Type} {m d q : ℕ} [NeZero q] (Δ : ZMod q)
    (stepJ : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → Fin m)
    (sampleAux : (k : Fin d) → State → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin k.val → (Fin m → ZMod q) × Aux) → ProbComp Aux)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (st : State) :
    ∀ (t : ℕ) (ht : t ≤ d),
      (PMF.uniformOfFintype (Fin t → Fin m → ZMod q)).bind
          (fun B_cols => ProbComp.eval (adaptivePrefixLoop Δ stepJ sampleAux A st t ht B_cols)) =
        ProbComp.eval (idealPrefixLoop sampleAux A st t ht)
  | 0, _ => by simp only [adaptivePrefixLoop, idealPrefixLoop, ProbComp.eval_pure, PMF.bind_const]
  | t + 1, ht => eval_adaptivePrefixLoop_step Δ stepJ sampleAux A st t ht
      (eval_adaptivePrefixLoop_uniform Δ stepJ sampleAux A st t (Nat.le_of_succ_le ht))

/-- Specialization of `idealPrefixLoop` with `Aux = Unit`: projecting the first components
yields the uniform distribution `PMF.uniformOfFintype (Fin t → Fin m → ZMod q)`. -/
theorem eval_idealPrefixLoop_unit {State : Type} {m d q : ℕ} [NeZero q]
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (st : State) :
    ∀ (t : ℕ) (ht : t ≤ d),
      (ProbComp.eval (idealPrefixLoop
        (fun (_ : Fin d) _ _ _ => (pure () : ProbComp Unit)) A st t ht)).map
          (fun tr i => (tr i).1) =
        PMF.uniformOfFintype (Fin t → Fin m → ZMod q)
  | 0, _ => by
      ext x
      obtain rfl : x = Fin.elim0 := Subsingleton.elim _ _
      simp [idealPrefixLoop, PMF.uniformOfFintype_apply,
        Subsingleton.elim _ (Fin.elim0 : Fin 0 → _)]
  | t + 1, ht => by
      have ih := eval_idealPrefixLoop_unit A st t (Nat.le_of_succ_le ht)
      rw [← PMF.bind_pure (PMF.uniformOfFintype (Fin (t + 1) → Fin m → ZMod q)),
        bind_uniform_fin_succ]
      simp only [idealPrefixLoop, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      have hcomm :
          ((idealPrefixLoop (fun (_ : Fin d) _ _ _ => (pure () : ProbComp Unit)) A st t
            (Nat.le_of_succ_le ht)).eval.bind fun (pref : Fin t → (Fin m → ZMod q) × Unit) =>
              (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun c =>
                (PMF.pure ()).bind fun u =>
                  PMF.pure (Fin.snoc pref (c, u))).map
            (fun (tr : Fin (t + 1) → (Fin m → ZMod q) × Unit) i => (tr i).1) =
          ((idealPrefixLoop (fun (_ : Fin d) _ _ _ => (pure () : ProbComp Unit)) A st t
            (Nat.le_of_succ_le ht)).eval.map
              (fun (tr : Fin t → (Fin m → ZMod q) × Unit) i => (tr i).1)).bind
                fun (pref_c : Fin t → Fin m → ZMod q) =>
                  (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun c =>
                    PMF.pure (Fin.snoc pref_c c) := by
        rw [PMF.map_bind, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun pref => ?_)
        rw [PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun c => ?_)
        simp only [PMF.pure_bind, PMF.map]
        refine congrArg PMF.pure ?_
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_castSucc]
      rw [hcomm, ih]

/-- Adaptive `d`-query column selection strategy: at step `k : Fin d`, inspects `A` and prior
SimplePIR column queries `(c_0, ..., c_{k-1})` and chooses `j_k : Fin m`. -/
abbrev AdaptiveColStrategy (m d q : ℕ) :=
  (k : Fin d) → Matrix (Fin m) (Fin d) (ZMod q) → (Fin k.val → Fin m → ZMod q) → Fin m

/-- `ProbComp` wrapper around `adaptivePrefixLoop` for `Aux = Unit`, producing `d` adaptive
SimplePIR column queries `(c_0, ..., c_{d-1})`. -/
@[expose] noncomputable def colAdaptiveTranscriptComp {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (strat : AdaptiveColStrategy m d q)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) (B : Fin m → Fin d → ZMod q) :
    ProbComp (Fin d → Fin m → ZMod q) := do
  let tr ← adaptivePrefixLoop Δ
    (fun (idx : Fin d) (_ : Unit) mat (tr : Fin idx.val → (Fin m → ZMod q) × Unit) =>
      strat idx mat (fun i => (tr i).1))
    (fun _ _ _ _ => pure ()) A () d le_rfl (fun j r => B r j)
  return fun i => (tr i).1

/-- When `B` is uniform in `Fin m → Fin d → ZMod q`, `colAdaptiveTranscriptComp Δ strat A B`
is uniformly distributed in `Fin d → Fin m → ZMod q`, independent of `strat`. -/
theorem eval_colAdaptiveTranscriptComp_uniform {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (strat : AdaptiveColStrategy m d q)
    (A : Matrix (Fin m) (Fin d) (ZMod q)) :
    (PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).bind
        (fun B => ProbComp.eval (colAdaptiveTranscriptComp Δ strat A B)) =
      PMF.uniformOfFintype (Fin d → Fin m → ZMod q) := by
  let sw := funSwapEquiv (Fin m) (Fin d) (ZMod q)
  have hrelabel :
      (PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).bind
        (fun B => ProbComp.eval (colAdaptiveTranscriptComp Δ strat A B)) =
      (PMF.uniformOfFintype (Fin d → Fin m → ZMod q)).bind
        (fun B_cols => ProbComp.eval (colAdaptiveTranscriptComp Δ strat A (sw.symm B_cols))) := by
    relabel_uniform ← sw.symm with B_cols
  rw [hrelabel]
  simp only [colAdaptiveTranscriptComp, ProbComp.eval_bind, ProbComp.eval_pure]
  let stepJ : (idx : Fin d) → Unit → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin idx.val → (Fin m → ZMod q) × Unit) → Fin m :=
    fun idx _ mat tr => strat idx mat (fun i => (tr i).1)
  let sampleAux : (idx : Fin d) → Unit → Matrix (Fin m) (Fin d) (ZMod q) →
      (Fin idx.val → (Fin m → ZMod q) × Unit) → ProbComp Unit := fun _ _ _ _ => pure ()
  have hcomp :
      (PMF.uniformOfFintype (Fin d → Fin m → ZMod q)).bind (fun B_cols =>
        (adaptivePrefixLoop Δ stepJ sampleAux A () d le_rfl
          (fun j r => sw.symm B_cols r j)).eval.bind (fun tr => PMF.pure (fun i => (tr i).1))) =
      ((PMF.uniformOfFintype (Fin d → Fin m → ZMod q)).bind (fun B_cols =>
        (adaptivePrefixLoop Δ stepJ sampleAux A () d le_rfl B_cols).eval)).map
          (fun tr i => (tr i).1) := by
    rw [PMF.map_bind]
    rfl
  rw [hcomp, eval_adaptivePrefixLoop_uniform, eval_idealPrefixLoop_unit]

/-- The real adaptive `d`-query column experiment using rotated secrets `epochSecret s k`
(`(A *ᵥ epochSecret s k) r + E r k + Δ • u_{j_k}`). -/
@[expose] noncomputable def colAdaptiveRealGame {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errorLaw : PMF (Fin m → Fin d → ZMod q))
    (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) : Game := do
  let s ← secretLaw
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (ZMod q))
  let E ← errorLaw
  let B : Fin m → Fin d → ZMod q := fun r k => (A *ᵥ epochSecret s k) r + E r k
  let c ← ProbComp.eval (colAdaptiveTranscriptComp Δ strat A B)
  ProbComp.eval (D A c)

/-- Idealized uniform column transcript game (independent of the column query strategy). -/
@[expose] noncomputable def colAdaptiveIdealGame {m d q : ℕ} [NeZero q]
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) : Game := do
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (ZMod q))
  let c ← PMF.uniformOfFintype (Fin d → Fin m → ZMod q)
  ProbComp.eval (D A c)

/-- Equivalence between rank-1 `ModuleLWE` public matrices `Matrix (Fin m) (Fin 1) (Fin d → ZMod q)`
and raw matrices `Matrix (Fin m) (Fin d) (ZMod q)`. -/
@[expose] def rankOneMatEquiv (m d q : ℕ) :
    Matrix (Fin m) (Fin 1) (Fin d → ZMod q) ≃ Matrix (Fin m) (Fin d) (ZMod q) where
  toFun A := Matrix.of fun r k => A r 0 k
  invFun A := Matrix.of fun r _ => A r
  left_inv A := Matrix.ext fun r i => by
    fin_cases i
    rfl
  right_inv _ := rfl

/-- Rank-1 `ModuleLWE` distinguisher reducing an adaptive `d`-query column sequence `strat` to
rank-1 `m`-sample `ModuleLWE`. -/
@[expose] noncomputable def colAdaptiveLWEDist {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    Matrix (Fin m) (Fin 1) (Fin d → ZMod q) → (Fin m → Fin d → ZMod q) → ProbComp Bool :=
  fun A_mlwe B => do
    let A := rankOneMatEquiv m d q A_mlwe
    let c ← colAdaptiveTranscriptComp Δ strat A B
    D A c

private theorem colAdaptiveRealGame_eq_moduleLWE {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) {secretLaw : PMF (Negacyclic (ZMod q) d)} (hrev : NegacyclicRevInvariant secretLaw)
    (errorLaw : PMF (Fin m → Fin d → ZMod q)) (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    colAdaptiveRealGame Δ secretLaw errorLaw strat D =
      ModuleLWE.realGame (secretLaw.map fun s _ => s.coeffs) errorLaw
        (colAdaptiveLWEDist Δ strat D) := by
  have hrev_coeff : (secretLaw.map fun s : Negacyclic (ZMod q) d => fun _ : Fin 1 => s.coeffs) =
      secretLaw.map fun s => fun _ : Fin 1 => (negacyclicRev s.coeffs).coeffs := by
    conv_lhs => rw [← hrev]
    rw [PMF.map_comp]
    rfl
  rw [hrev_coeff]
  unfold colAdaptiveRealGame ModuleLWE.realGame
  simp only [ModuleLWE.eval_realExperiment, colAdaptiveLWEDist, pmf_norm]
  pmf_swap with s E
  relabel_uniform ← rankOneMatEquiv m d q with A_mlwe
  have hB : (fun r k =>
      ((rankOneMatEquiv m d q A_mlwe) *ᵥ epochSecret s k) r + E r k) =
      ModuleLWE.sample A_mlwe (fun _ => (negacyclicRev s.coeffs).coeffs) E := by
    funext r k
    rw [mulVec_epochSecret_eq_negacyclicRev, Negacyclic.coeffs_mul, Negacyclic.coeffs_ofCoeffs]
    simp only [ModuleLWE.sample, moduleSISMap, Pi.add_apply, rankOneMatEquiv, Fin.sum_univ_one]
    rfl
  rw [hB]

private theorem colAdaptiveIdealGame_eq_moduleLWE {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    colAdaptiveIdealGame D = ModuleLWE.randomGame (colAdaptiveLWEDist Δ strat D) := by
  unfold colAdaptiveIdealGame ModuleLWE.randomGame
  simp only [ModuleLWE.eval_randomExperiment, colAdaptiveLWEDist, pmf_norm]
  relabel_uniform ← rankOneMatEquiv m d q with A_mlwe
  rw [← eval_colAdaptiveTranscriptComp_uniform Δ strat (rankOneMatEquiv m d q A_mlwe),
    PMF.bind_bind]

/-- Concrete game-hop adaptive rotated-secret privacy bound (non-asymptotic, without PPT machine
realizations): for any `negacyclicRev`-invariant secret law on `Negacyclic (ZMod q) d`, any error
law on `Fin m → Fin d → ZMod q`, and any two adaptive `d`-query column strategies `strat₀, strat₁`,
distinguishing `strat₀` from `strat₁` has advantage bounded by the sum of `ModuleLWE.advantage`
for the two explicit rank-`1`, `m`-sample reductions `colAdaptiveLWEDist Δ strat₀ D` and
`colAdaptiveLWEDist Δ strat₁ D` (zero `d`-factor security loss). -/
theorem epochPIR_rotatedSecrets_adaptive_privacy_le {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) {secretLaw : PMF (Negacyclic (ZMod q) d)} (hrev : NegacyclicRevInvariant secretLaw)
    (errorLaw : PMF (Fin m → Fin d → ZMod q)) (strat₀ strat₁ : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    Game.advantage
        (colAdaptiveRealGame Δ secretLaw errorLaw strat₀ D)
        (colAdaptiveRealGame Δ secretLaw errorLaw strat₁ D) ≤
      ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
          (colAdaptiveLWEDist Δ strat₀ D) +
        ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
          (colAdaptiveLWEDist Δ strat₁ D) := by
  let secCoeff := secretLaw.map fun s : Negacyclic (ZMod q) d => fun _ : Fin 1 => s.coeffs
  have h0 : (colAdaptiveRealGame Δ secretLaw errorLaw strat₀ D).advantage
      (colAdaptiveIdealGame D) ≤
      ModuleLWE.advantage secCoeff errorLaw (colAdaptiveLWEDist Δ strat₀ D) := by
    rw [colAdaptiveRealGame_eq_moduleLWE Δ hrev, colAdaptiveIdealGame_eq_moduleLWE Δ strat₀]
    rfl
  have h1 : (colAdaptiveIdealGame D).advantage
      (colAdaptiveRealGame Δ secretLaw errorLaw strat₁ D) ≤
      ModuleLWE.advantage secCoeff errorLaw (colAdaptiveLWEDist Δ strat₁ D) := by
    rw [Game.advantage_comm, colAdaptiveRealGame_eq_moduleLWE Δ hrev,
      colAdaptiveIdealGame_eq_moduleLWE Δ strat₁]
    rfl
  game_trans [colAdaptiveIdealGame D] using [h0, h1]

/-- Concrete game-hop specialization of `epochPIR_rotatedSecrets_adaptive_privacy_le`
(non-asymptotic, without PPT machine realizations) to coordinatewise sign-invariant i.i.d. secret
laws on `Negacyclic (ZMod q) d`. -/
theorem epochPIR_rotatedSecrets_adaptive_privacy_le_of_signInvariant {m d q : ℕ} [NeZero q]
    (hd : d ≠ 0) (Δ : ZMod q) {μ : PMF (ZMod q)} (hμ : SignInvariantCoeffLaw μ)
    (errorLaw : PMF (Fin m → Fin d → ZMod q))
    (strat₀ strat₁ : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    let secretLaw := (Cslib.Probability.PMF.pi fun _ : Fin d => μ).map Negacyclic.ofCoeffs
    Game.advantage
        (colAdaptiveRealGame Δ secretLaw errorLaw strat₀ D)
        (colAdaptiveRealGame Δ secretLaw errorLaw strat₁ D) ≤
      ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
          (colAdaptiveLWEDist Δ strat₀ D) +
        ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
          (colAdaptiveLWEDist Δ strat₁ D) :=
  epochPIR_rotatedSecrets_adaptive_privacy_le Δ
    (negacyclicRevInvariant_of_signInvariant_pi hd hμ) errorLaw strat₀ strat₁ D

/-! ## Section 2: Modular Composition Correctness -/

/-- Phase identity and `colSelectNoiseBound` bound for the composed `expand → hintProduct →
roundHint / roundAns → colSelect` stage on every block `b : Fin (2 ^ v)`. -/
theorem epochPIR_colSelect_phase_and_noise_le
    {m m' v Q q r p b_dec ℓ B_ksk B_0 B_s B_De : ℕ}
    (hm : m ≤ m') [NeZero Q] [NeZero q] [NeZero p]
    (hQ_odd : Odd Q) (hQ_dec : Q ≤ 2 ^ (ℓ * b_dec))
    (hr_dvd : 2 ^ r ∣ q) (hp2 : 2 ≤ p) (hp_dvd : p ∣ q / 2 ^ r) [NeZero (q / 2 ^ r)]
    (hQ_rem : Q % (q / 2 ^ r) < p) (z : Negacyclic (ZMod Q) (2 ^ m'))
    (s_int : Negacyclic ℤ (2 ^ m)) (hs_bd : ∀ j : Fin (2 ^ m), |s_int.coeffs j| ≤ B_s)
    (s_pad : Negacyclic (ZMod (q / 2 ^ r)) (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s_pad.coeffs i = 0)
    (hs_match : ∀ j : Fin (2 ^ m),
      ((castPoly (q := Q) (BFV.plainLift s_pad)).coeffs (Fin.castLE (Nat.pow_le_pow_right
        (by decide) hm) j) : ZMod Q) = (s_int.coeffs j : ZMod Q))
    (ksks : ExpandKey m m' Q ℓ) (hksk : IsExpandKey hm b_dec z ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hct_s : ct_s.phase z =
      queryScale (q / 2 ^ r) Q m • castPoly (q := Q) (BFV.plainLift s_pad) + castPoly e_0)
    (he0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (D : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod p)
    (H : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod q)
    (k jStar : Fin (2 ^ m)) (e_k : Fin (2 ^ m) → ℤ)
    (he_De : ∀ (b : Fin (2 ^ v)) (i : Fin (2 ^ m')),
      |∑ t : Fin (2 ^ m), ((D b i t).val : ℤ) * e_k t| ≤ B_De)
    (hη_le : hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs) ≤
      (q / 2 ^ r) / p) :
    let hd := pow_ne_zero m (by decide)
    let K := expand hm b_dec ksks ct_s
    let W := fun b : Fin (2 ^ v) => hintProduct hd K (roundHint r q H) b k
    let ans' := roundAns r q fun b i =>
      H b i ⬝ᵥ epochSecret (castPoly (q := q) s_int) k +
        ∑ t : Fin (2 ^ m), ((D b i t).val : ZMod q) * (e_k t : ZMod q) +
        ((q / p : ℕ) : ZMod q) * ((D b i jStar).val : ZMod q)
    ∀ b : Fin (2 ^ v), ∃ e_Col : Negacyclic ℤ (2 ^ m'),
      (colSelect (ans' b) (W b)).phase z =
        (BFV.delta Q p : ZMod Q) •
          castPoly (q := Q) (BFV.plainLift (Negacyclic.ofCoeffs fun i => D b i jStar)) +
          castPoly e_Col ∧
      ∀ i : Fin (2 ^ m'), |e_Col.coeffs i| ≤ colSelectNoiseBound (q / 2 ^ r) Q
        (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
        (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
          (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk))) := by
  dsimp only
  let q' := q / 2 ^ r
  have hd : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
  have hs_cast_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val →
      (castPoly (q := Q) (BFV.plainLift s_pad)).coeffs i = 0 := fun i hi => by
    simp only [coeffs_mapPoly, Int.coe_castRingHom, BFV.coeffs_plainLift, hs_supp i hi,
      ZMod.val_zero, Nat.cast_zero, Int.cast_zero]
  have hK_ex : ∀ j : Fin (2 ^ m), ∃ ϵ_j : Negacyclic ℤ (2 ^ m'),
      (expand hm b_dec ksks ct_s j).phase z =
        (BFV.delta Q q' : ZMod Q) •
          algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m')) (s_int.coeffs j : ZMod Q) +
          castPoly ϵ_j ∧
      ∀ i : Fin (2 ^ m'), |ϵ_j.coeffs i| ≤
        ((2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk) : ℕ) : ℤ) :=
        fun j => by
    obtain ⟨ϵ_j, hph, hbd⟩ := expand_phase_and_noise_le (m := m) (m' := m') (q := q') (Q := Q)
      (ℓ := ℓ) (B_ksk := B_ksk) (B_0 := B_0) hm hQ_odd b_dec hQ_dec z ksks hksk ct_s
      (castPoly (q := Q) (BFV.plainLift s_pad)) e_0 hs_cast_supp hct_s he0 j
    exact ⟨ϵ_j, by rwa [hs_match j] at hph, hbd⟩
  choose ϵ hK_ph hK_bd using hK_ex
  have hW_ex : ∀ b : Fin (2 ^ v), ∃ ϵ_W : Negacyclic ℤ (2 ^ m'),
      (hintProduct hd (expand hm b_dec ksks ct_s) (roundHint r q H) b k).phase z =
        (BFV.delta Q q' : ZMod Q) • castPoly (q := Q) (BFV.plainLift (Negacyclic.ofCoeffs fun i =>
          roundHint r q H b i ⬝ᵥ epochSecret (castPoly (q := q') s_int) k)) +
          castPoly ϵ_W ∧
      ∀ i : Fin (2 ^ m'), |ϵ_W.coeffs i| ≤ hintProductNoiseBound (2 ^ m) (2 ^ m') q' Q B_s
        (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk)) := fun b =>
    hintProduct_phase_and_noise_le hd z s_int hs_bd (expand hm b_dec ksks ct_s) ϵ hK_ph
      (fun j i => hK_bd j i) (roundHint r q H) b k
  choose ϵ_W hW_ph hW_bd using hW_ex
  obtain ⟨η, hη_mod, _, hη_bd⟩ := hintRounding_error_le hr_dvd hp_dvd s_int D H e_k he_De jStar k
  intro b
  exact colSelect_phase_and_noise_le (q' := q') hp2 hp_dvd hQ_rem z
    (hintProduct hd (expand hm b_dec ksks ct_s) (roundHint r q H) b k)
    (fun i => roundHint r q H b i ⬝ᵥ epochSecret (castPoly (q := q') s_int) k)
    (ϵ_W b) (hW_ph b) (hW_bd b) _ (fun i => D b i jStar) (η b) (hη_mod b) (hη_bd b) hη_le

/-- Modular composition correctness: composes `CoeffExpansion.expand`, `hintProduct`,
`roundHint` / `roundAns`, `colSelect`, and any pluggable `RowSelector` satisfying
`CorrectWithNoiseBound B_in`. Whenever `colSelectNoiseBound q' Q B_η B_W ≤ B_in`, every supported
key and query across all `k : Fin (2 ^ m)` retrieves `D bStar lStar jStar` exactly. -/
theorem epochPIR_compose_correct
    {m m' v Q q r p b_dec ℓ B_ksk B_0 B_s B_De B_in : ℕ}
    (hm : m ≤ m') [NeZero Q] [NeZero q] [NeZero p]
    (hQ_odd : Odd Q) (hQ_dec : Q ≤ 2 ^ (ℓ * b_dec))
    (hr_dvd : 2 ^ r ∣ q) (hp2 : 2 ≤ p) (hp_dvd : p ∣ q / 2 ^ r) [NeZero (q / 2 ^ r)]
    (hQ_rem : Q % (q / 2 ^ r) < p)
    (Row : RowSelector (2 ^ m') Q p (2 ^ v)) (hRow : Row.CorrectWithNoiseBound B_in)
    (sk_row : Row.SecretKey) (ek_row : Row.EvalKey)
    (hsk : (sk_row, ek_row) ∈ (ProbComp.eval Row.keyGen).support)
    (s_int : Negacyclic ℤ (2 ^ m)) (hs_bd : ∀ j : Fin (2 ^ m), |s_int.coeffs j| ≤ B_s)
    (s_pad : Negacyclic (ZMod (q / 2 ^ r)) (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s_pad.coeffs i = 0)
    (hs_match : ∀ j : Fin (2 ^ m),
      ((castPoly (q := Q) (BFV.plainLift s_pad)).coeffs (Fin.castLE (Nat.pow_le_pow_right
        (by decide) hm) j) : ZMod Q) = (s_int.coeffs j : ZMod Q))
    (ksks : ExpandKey m m' Q ℓ)
    (hksk : IsExpandKey hm b_dec (Row.rlweSecret sk_row) ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hct_s : ct_s.phase (Row.rlweSecret sk_row) =
      queryScale (q / 2 ^ r) Q m • castPoly (q := Q) (BFV.plainLift s_pad) + castPoly e_0)
    (he0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (D : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod p)
    (H : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod q)
    (k : Fin (2 ^ m)) (bStar : Fin (2 ^ v)) (lStar : Fin (2 ^ m')) (jStar : Fin (2 ^ m))
    (e_k : Fin (2 ^ m) → ℤ)
    (he_De : ∀ (b : Fin (2 ^ v)) (i : Fin (2 ^ m')),
      |∑ t : Fin (2 ^ m), ((D b i t).val : ℤ) * e_k t| ≤ B_De)
    (hη_le : hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs) ≤
      (q / 2 ^ r) / p)
    (hB_in : colSelectNoiseBound (q / 2 ^ r) Q
      (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
      (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
        (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk))) ≤ B_in)
    (q_row : Row.Query)
    (hq_row : q_row ∈ (ProbComp.eval (Row.query sk_row ek_row (bStar, lStar))).support) :
    let hd := pow_ne_zero m (by decide)
    let K := expand hm b_dec ksks ct_s
    let W := fun b : Fin (2 ^ v) => hintProduct hd K (roundHint r q H) b k
    let ans' := roundAns r q fun b i =>
      H b i ⬝ᵥ epochSecret (castPoly (q := q) s_int) k +
        ∑ t : Fin (2 ^ m), ((D b i t).val : ZMod q) * (e_k t : ZMod q) +
        ((q / p : ℕ) : ZMod q) * ((D b i jStar).val : ZMod q)
    Row.decode sk_row (bStar, lStar) (Row.select ek_row q_row fun b => colSelect (ans' b) (W b)) =
      D bStar lStar jStar := by
  have hC := epochPIR_colSelect_phase_and_noise_le hm hQ_odd hQ_dec hr_dvd hp2 hp_dvd hQ_rem
    (Row.rlweSecret sk_row) s_int hs_bd s_pad hs_supp hs_match ksks hksk ct_s e_0 hct_s he0
    D H k jStar e_k he_De hη_le
  choose e_Col hC_ph hC_bd using hC
  have hres := hRow sk_row ek_row hsk bStar lStar q_row hq_row
    (fun b => Negacyclic.ofCoeffs (fun i => D b i jStar)) _ e_Col hC_ph
    (fun b i => (hC_bd b i).trans (Int.ofNat_le.mpr hB_in))
  simpa using hres

/-! ## Section 3: Adaptive Composition Privacy -/

/-- Adaptive `EpochPIR` query strategy choosing both the row index `(bStar, lStar)` and the
column index `jStar` at each step `k : Fin d`, given `(ek_row, ksks, ct_s, A)` and all prior
`(c_0, rq_0), ..., (c_{k-1}, rq_{k-1})`. -/
structure EpochPIRAdaptiveStrategy (d' Q p q m_col d B : ℕ)
    (Row : RowSelector d' Q p B) (m m' ℓ : ℕ) where
  /-- Select `(bStar, lStar)` and `jStar` at step `k`. -/
  choose : (k : Fin d) →
    (Row.EvalKey × ExpandKey m m' Q ℓ × Ciphertext d' Q × Matrix (Fin m_col) (Fin d) (ZMod q)) →
    (Fin k.val → (Fin m_col → ZMod q) × Row.Query) →
    (Fin B × Fin d') × Fin m_col

/-- Prefix loop running `Row.query` sequentially given fixed column queries
`cs_t : Fin t → Fin m_col → ZMod q`. -/
@[expose] noncomputable def rowQueryPrefixLoop {d' Q p B m_col q d : ℕ}
    (Row : RowSelector d' Q p B) (sk : Row.SecretKey) (ek : Row.EvalKey)
    (chooseRow : (k : Fin d) → Row.EvalKey →
      (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin B × Fin d') :
    ∀ (t : ℕ), t ≤ d → (Fin t → Fin m_col → ZMod q) → ProbComp (Fin t → Row.Query)
  | 0, _ => fun _ => return Fin.elim0
  | t + 1, ht => fun cs_t => do
      let rqs ← rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) (Fin.init cs_t)
      let cs0 := Fin.init cs_t
      let pref : Fin t → (Fin m_col → ZMod q) × Row.Query := fun i => (cs0 i, rqs i)
      let rq ← Row.query sk ek (chooseRow ⟨t, ht⟩ ek pref)
      return Fin.snoc rqs rq

private theorem eval_idealPrefixLoop_eq_rowQueryPrefixLoop_succ
    {d' Q p B m_col q d : ℕ} [NeZero q] (Row : RowSelector d' Q p B) (sk : Row.SecretKey)
    (ek : Row.EvalKey) (PubSt : Type) (pubSt : PubSt) (A : Matrix (Fin m_col) (Fin d) (ZMod q))
    (chooseRow : (k : Fin d) → Row.EvalKey →
      (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin B × Fin d')
    (t : ℕ) (ht : t + 1 ≤ d)
    (ih : ProbComp.eval (idealPrefixLoop (m := m_col) (d := d) (q := q)
        (fun k _ _ pref => Row.query sk ek (chooseRow k ek pref)) A pubSt t
          (Nat.le_of_succ_le ht)) =
      (PMF.uniformOfFintype (Fin t → Fin m_col → ZMod q)).bind fun cs_t =>
        (ProbComp.eval (rowQueryPrefixLoop Row sk ek chooseRow t
          (Nat.le_of_succ_le ht) cs_t)).map fun rqs i => (cs_t i, rqs i)) :
    ProbComp.eval (idealPrefixLoop (m := m_col) (d := d) (q := q)
        (fun k _ _ pref => Row.query sk ek (chooseRow k ek pref)) A pubSt (t + 1) ht) =
      (PMF.uniformOfFintype (Fin (t + 1) → Fin m_col → ZMod q)).bind fun cs_t =>
        (ProbComp.eval (rowQueryPrefixLoop Row sk ek chooseRow (t + 1) ht cs_t)).map
          fun rqs i => (cs_t i, rqs i) := by
  rw [bind_uniform_fin_succ]
  simp only [idealPrefixLoop, rowQueryPrefixLoop, ProbComp.eval_bind, ProbComp.eval_pure,
    Fin.init_snoc]
  have hmap_lhs (cs0 : Fin t → Fin m_col → ZMod q) (c_last : Fin m_col → ZMod q) :
      ((rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) cs0).eval.bind
        fun rqs => (Row.query sk ek (chooseRow ⟨t, ht⟩ ek fun i => (cs0 i, rqs i))).eval.bind
          fun rq => PMF.pure (Fin.snoc (α := fun _ => Row.Query) rqs rq)).map
        (fun rqs' i => (Fin.snoc (α := fun _ => Fin m_col → ZMod q) cs0 c_last i, rqs' i)) =
      (rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) cs0).eval.bind
        fun rqs => (Row.query sk ek (chooseRow ⟨t, ht⟩ ek fun i => (cs0 i, rqs i))).eval.bind
          fun rq => PMF.pure fun i =>
            (Fin.snoc (α := fun _ => Fin m_col → ZMod q) cs0 c_last i,
              Fin.snoc (α := fun _ => Row.Query) rqs rq i) := by
    rw [PMF.map]
    simp only [pmf_norm]
  simp_rw [hmap_lhs]
  have hswap (cs0 : Fin t → Fin m_col → ZMod q) :
      (PMF.uniformOfFintype (Fin m_col → ZMod q)).bind (fun c_last =>
        (rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) cs0).eval.bind
          fun rqs => (Row.query sk ek (chooseRow ⟨t, ht⟩ ek fun i => (cs0 i, rqs i))).eval.bind
            fun rq => PMF.pure fun i =>
              (Fin.snoc (α := fun _ => Fin m_col → ZMod q) cs0 c_last i,
                Fin.snoc (α := fun _ => Row.Query) rqs rq i)) =
      (rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) cs0).eval.bind
        fun rqs => (PMF.uniformOfFintype (Fin m_col → ZMod q)).bind fun c_last =>
          (Row.query sk ek (chooseRow ⟨t, ht⟩ ek fun i => (cs0 i, rqs i))).eval.bind
            fun rq => PMF.pure fun i =>
              (Fin.snoc (α := fun _ => Fin m_col → ZMod q) cs0 c_last i,
                Fin.snoc (α := fun _ => Row.Query) rqs rq i) := by
    pmf_swap
  simp_rw [hswap]
  rw [ih, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun cs0 => ?_)
  rw [PMF.map, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun rqs => ?_)
  simp only [Function.comp_def, PMF.pure_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun c_last =>
    congrArg (PMF.bind _) (funext fun rq => congrArg PMF.pure ?_))
  ext i <;> refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_castSucc]

/-- Equivalence between `idealPrefixLoop` with `Row.query` and sampling uniform columns `cs`
alongside `rowQueryPrefixLoop`. -/
theorem eval_idealPrefixLoop_eq_rowQueryPrefixLoop {d' Q p B m_col q d : ℕ} [NeZero q]
    (Row : RowSelector d' Q p B) (sk : Row.SecretKey) (ek : Row.EvalKey)
    (PubSt : Type) (pubSt : PubSt) (A : Matrix (Fin m_col) (Fin d) (ZMod q))
    (chooseRow : (k : Fin d) → Row.EvalKey →
      (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin B × Fin d') :
    ∀ (t : ℕ) (ht : t ≤ d),
      ProbComp.eval (idealPrefixLoop (m := m_col) (d := d) (q := q)
        (fun k _ _ pref => Row.query sk ek (chooseRow k ek pref)) A pubSt t ht) =
      (PMF.uniformOfFintype (Fin t → Fin m_col → ZMod q)).bind fun cs_t =>
        (ProbComp.eval (rowQueryPrefixLoop Row sk ek chooseRow t ht cs_t)).map
          fun rqs i => (cs_t i, rqs i)
  | 0, _ => by
      ext x
      obtain rfl : x = Fin.elim0 := Subsingleton.elim _ _
      simp [idealPrefixLoop, rowQueryPrefixLoop, PMF.map, PMF.pure_bind,
        Subsingleton.elim _ (Fin.elim0 : Fin 0 → _)]
  | t + 1, ht => eval_idealPrefixLoop_eq_rowQueryPrefixLoop_succ Row sk ek PubSt pubSt A chooseRow
      t ht (eval_idealPrefixLoop_eq_rowQueryPrefixLoop Row sk ek PubSt pubSt A chooseRow t
        (Nat.le_of_succ_le ht))

/-- Adaptive `RowSelector` oracle-privacy game: given `ek`, public context `PubCtx`, and oracle
access to `Row.query sk ek`, distinguish two adaptive row-query streams `chooseRow₀` vs
`chooseRow₁`. -/
@[expose] noncomputable def RowSelector.oracleQueryGame {d' Q p B m_col q d : ℕ}
    (Row : RowSelector d' Q p B) {PubCtx : Type} (pubDist : PMF PubCtx)
    (getCols : PubCtx → Fin d → Fin m_col → ZMod q)
    (chooseRow : (k : Fin d) → Row.EvalKey → PubCtx → (Fin k.val → Row.Query) → Fin B × Fin d')
    (D_row : Row.EvalKey → PubCtx → (Fin d → Row.Query) → ProbComp Bool) : Game := do
  let (sk, ek) ← ProbComp.eval Row.keyGen
  let ctx ← pubDist
  let rqs ← ProbComp.eval (rowQueryPrefixLoop Row sk ek
    (fun k ek' pref => chooseRow k ek' ctx (fun i => (pref i).2))
    d le_rfl (getCols ctx))
  ProbComp.eval (D_row ek ctx rqs)

/-- Adaptive `Row` oracle distinguishing advantage between two row-index streams. -/
@[expose] noncomputable def RowSelector.oracleQueryAdv {d' Q p B m_col q d : ℕ}
    (Row : RowSelector d' Q p B) {PubCtx : Type} (pubDist : PMF PubCtx)
    (getCols : PubCtx → Fin d → Fin m_col → ZMod q)
    (chooseRow₀ chooseRow₁ :
      (k : Fin d) → Row.EvalKey → PubCtx → (Fin k.val → Row.Query) → Fin B × Fin d')
    (D_row : Row.EvalKey → PubCtx → (Fin d → Row.Query) → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (Row.oracleQueryGame pubDist getCols chooseRow₀ D_row)
    (Row.oracleQueryGame pubDist getCols chooseRow₁ D_row)

/-- Uniform distribution over `(ExpandKey m m' Q ℓ × Ciphertext (2 ^ m') Q)`. -/
@[expose] noncomputable def uniformExpandPair (m m' Q ℓ : ℕ) [NeZero Q] :
    PMF (ExpandKey m m' Q ℓ × Ciphertext (2 ^ m') Q) :=
  (uniformExpandKey m m' Q ℓ).bind fun ksks =>
    (uniformCiphertext (2 ^ m') Q).bind fun ct_s => PMF.pure (ksks, ct_s)

/-- `ProbComp` sampler realizing `uniformExpandPair m m' Q ℓ` via `RawExpandKey` and uniform
ciphertext polynomial pairs. -/
@[expose] noncomputable def sampleUniformExpandPair (m m' Q ℓ : ℕ) [NeZero Q] :
    ProbComp (ExpandKey m m' Q ℓ × Ciphertext (2 ^ m') Q) := do
  let rawKsk ← ProbComp.uniform (RawExpandKey m m' Q ℓ)
  let rawCt ← ProbComp.uniform (Negacyclic (ZMod Q) (2 ^ m') × Negacyclic (ZMod Q) (2 ^ m'))
  return (ExpandKey.ofRaw rawKsk, ⟨rawCt.1, rawCt.2⟩)

/-- `sampleUniformExpandPair` evaluates to `uniformExpandPair`. -/
theorem eval_sampleUniformExpandPair (m m' Q ℓ : ℕ) [NeZero Q] :
    ProbComp.eval (sampleUniformExpandPair m m' Q ℓ) = uniformExpandPair m m' Q ℓ := by
  simp only [sampleUniformExpandPair, uniformExpandPair, uniformExpandKey, uniformCiphertext,
    pmf_norm, ProbComp.eval_uniform]

/-- Circular-security game for `(ksks, ct_s)` with chosen message `s` under `Row.rlweSecret sk`
and simultaneous `Row.query sk ek` oracle access. -/
@[expose] noncomputable def expandCircWithRowGame {m m' Q p B m_col q ℓ : ℕ}
    [NeZero Q] [NeZero q] (Row : RowSelector (2 ^ m') Q p B)
    (kskAndCtSamp : Negacyclic (ZMod Q) (2 ^ m') → Negacyclic (ZMod q) (2 ^ m) →
      ProbComp (ExpandKey m m' Q ℓ × Ciphertext (2 ^ m') Q))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod q)) (Δ : ZMod q) (useRealExpand : Bool)
    (strat : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ)
    (D : Row.EvalKey → ExpandKey m m' Q ℓ → Ciphertext (2 ^ m') Q →
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) : Game := do
  let (sk, ek) ← ProbComp.eval Row.keyGen
  let s ← secretLaw
  let (ksks, ct_s) ← if useRealExpand then
      ProbComp.eval (kskAndCtSamp (Row.rlweSecret sk) s)
    else
      uniformExpandPair m m' Q ℓ
  let A ← PMF.uniformOfFintype (Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q))
  let E ← errorLaw
  let B_mat : Fin m_col → Fin (2 ^ m) → ZMod q := fun r k => (A *ᵥ epochSecret s k) r + E r k
  let tr ← ProbComp.eval (adaptivePrefixLoop Δ
    (fun k (_ : Unit) _ pref => (strat.choose k (ek, ksks, ct_s, A) pref).2)
    (fun k (_ : Unit) _ pref => Row.query sk ek (strat.choose k (ek, ksks, ct_s, A) pref).1)
    A () (2 ^ m) le_rfl (fun j r => B_mat r j))
  ProbComp.eval (D ek ksks ct_s A tr)

/-- Real adaptive `EpochPIR[Col, Row]` experiment view for strategy `strat`. -/
@[expose] noncomputable def epochPIRRealView {m m' Q p B m_col q ℓ : ℕ} [NeZero Q] [NeZero q]
    (Row : RowSelector (2 ^ m') Q p B)
    (kskAndCtSamp : Negacyclic (ZMod Q) (2 ^ m') → Negacyclic (ZMod q) (2 ^ m) →
      ProbComp (ExpandKey m m' Q ℓ × Ciphertext (2 ^ m') Q))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod q)) (Δ : ZMod q)
    (strat : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ)
    (D : Row.EvalKey → ExpandKey m m' Q ℓ → Ciphertext (2 ^ m') Q →
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) : Game :=
  expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat D

/-- Prefix congruence for `rowQueryPrefixLoop` when two selection functions agree on the
fixed prefix columns `cs`. -/
theorem rowQueryPrefixLoop_eq_on_prefix {d' Q p B m_col q d : ℕ}
    (Row : RowSelector d' Q p B) (sk : Row.SecretKey) (ek : Row.EvalKey)
    (cs : Fin d → Fin m_col → ZMod q)
    (choose₀ choose₁ : (k : Fin d) → Row.EvalKey →
      (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin B × Fin d')
    (heq : ∀ (k : Fin d) (rqs : Fin k.val → Row.Query),
      choose₀ k ek (fun i => (cs (Fin.castLT i (lt_trans i.isLt k.isLt)), rqs i)) =
        choose₁ k ek (fun i => (cs (Fin.castLT i (lt_trans i.isLt k.isLt)), rqs i))) :
    ∀ (t : ℕ) (ht : t ≤ d),
      rowQueryPrefixLoop Row sk ek choose₀ t ht (fun i => cs (Fin.castLE ht i)) =
        rowQueryPrefixLoop Row sk ek choose₁ t ht (fun i => cs (Fin.castLE ht i))
  | 0, _ => rfl
  | t + 1, ht => by
      simp only [rowQueryPrefixLoop]
      have hinit : Fin.init (fun i : Fin (t + 1) => cs (Fin.castLE ht i)) =
          fun i : Fin t => cs (Fin.castLE (Nat.le_of_succ_le ht) i) := rfl
      rw [hinit, rowQueryPrefixLoop_eq_on_prefix Row sk ek cs choose₀ choose₁ heq t
        (Nat.le_of_succ_le ht)]
      congr 1
      funext rqs
      exact congrArg (fun q =>
        ((Row.query sk ek q).bind fun rq => pure (Fin.snoc (α := fun _ => Row.Query) rqs rq) :
          ProbComp _))
        (heq ⟨t, ht⟩ rqs)

/-- Rank-1 `ModuleLWE` distinguisher for the composed adaptive `EpochPIR` security reduction. -/
@[expose] noncomputable def epochPIRComposeLWEDist {m m' Q p B m_col q ℓ : ℕ} [NeZero Q] [NeZero q]
    (Row : RowSelector (2 ^ m') Q p B) (Δ : ZMod q)
    (st : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ)
    (D : Row.EvalKey → ExpandKey m m' Q ℓ → Ciphertext (2 ^ m') Q →
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) :
    Matrix (Fin m_col) (Fin 1) (Fin (2 ^ m) → ZMod q) →
      (Fin m_col → Fin (2 ^ m) → ZMod q) → ProbComp Bool := fun A_mlwe B_mat => do
  let A := rankOneMatEquiv m_col (2 ^ m) q A_mlwe
  let (sk, ek) ← Row.keyGen
  let (ksks, ct_s) ← sampleUniformExpandPair m m' Q ℓ
  let tr ← adaptivePrefixLoop Δ
    (fun k (_ : Unit) _ pref => (st.choose k (ek, ksks, ct_s, A) pref).2)
    (fun k (_ : Unit) _ pref => Row.query sk ek (st.choose k (ek, ksks, ct_s, A) pref).1)
    A () (2 ^ m) le_rfl (fun j r => B_mat r j)
  D ek ksks ct_s A tr

private theorem expandCircWithRow_false_eq_moduleLWE {m m' Q p B m_col q ℓ : ℕ}
    [NeZero Q] [NeZero q] (Row : RowSelector (2 ^ m') Q p B)
    (kskAndCtSamp : Negacyclic (ZMod Q) (2 ^ m') → Negacyclic (ZMod q) (2 ^ m) →
      ProbComp (ExpandKey m m' Q ℓ × Ciphertext (2 ^ m') Q))
    {secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m))} (hrev : NegacyclicRevInvariant secretLaw)
    (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod q)) (Δ : ZMod q)
    (st : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ)
    (D : Row.EvalKey → ExpandKey m m' Q ℓ → Ciphertext (2 ^ m') Q →
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) :
    expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false st D =
      ModuleLWE.realGame (secretLaw.map fun s _ => s.coeffs) errorLaw
        (epochPIRComposeLWEDist Row Δ st D) := by
  have hsec_eq : (secretLaw.map fun s : Negacyclic (ZMod q) (2 ^ m) => fun _ : Fin 1 => s.coeffs) =
      secretLaw.map fun s => fun _ : Fin 1 => (negacyclicRev s.coeffs).coeffs := by
    conv_lhs => rw [← hrev]
    rw [PMF.map_comp]
    rfl
  rw [hsec_eq]
  unfold expandCircWithRowGame ModuleLWE.realGame
  simp only [Bool.false_eq_true, ↓reduceIte, ModuleLWE.eval_realExperiment, epochPIRComposeLWEDist,
    eval_sampleUniformExpandPair, pmf_norm]
  pmf_swap with s E
  pmf_hoist (PMF.uniformOfFintype (Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q)))
  relabel_uniform ← rankOneMatEquiv m_col (2 ^ m) q with A_mlwe
  pmf_swap with r kc
  have hB : (fun j r_i =>
      ((rankOneMatEquiv m_col (2 ^ m) q A_mlwe) *ᵥ epochSecret s j) r_i + E r_i j) =
      fun j r_i => ModuleLWE.sample A_mlwe (fun _ => (negacyclicRev s.coeffs).coeffs) E r_i j := by
    funext j r_i
    rw [mulVec_epochSecret_eq_negacyclicRev, Negacyclic.coeffs_mul, Negacyclic.coeffs_ofCoeffs]
    simp only [ModuleLWE.sample, moduleSISMap, Pi.add_apply, rankOneMatEquiv, Fin.sum_univ_one]
    rfl
  rw [hB]

/-- Public oracle context exposed to the adaptive `RowSelector` distinguisher in the composed
`EpochPIR` security reduction. -/
structure EpochPIRPubCtx (m m' Q m_col d q ℓ : ℕ) where
  /-- Expansion keys `ksks`. -/
  ksks : ExpandKey m m' Q ℓ
  /-- Compressed query ciphertext `ctS`. -/
  ctS : Ciphertext (2 ^ m') Q
  /-- Public SimplePIR matrix `A`. -/
  A : Matrix (Fin m_col) (Fin d) (ZMod q)
  /-- Uniformly sampled SimplePIR column queries `cs`. -/
  cols : Fin d → Fin m_col → ZMod q

/-- Public-context distribution pairing uniform `(ksks, ct_s)`, public matrix `A`, and column
queries `cs`. -/
@[expose] noncomputable def epochPIRPubDist (m m' Q m_col d q ℓ : ℕ) [NeZero Q] [NeZero q] :
    PMF (EpochPIRPubCtx m m' Q m_col d q ℓ) := do
  let kc ← uniformExpandPair m m' Q ℓ
  let A ← PMF.uniformOfFintype (Matrix (Fin m_col) (Fin d) (ZMod q))
  let cs ← PMF.uniformOfFintype (Fin d → Fin m_col → ZMod q)
  return ⟨kc.1, kc.2, A, cs⟩

private theorem rowOracleQueryGame_eq_moduleLWE_random_inner
    {m m' Q p B m_col q ℓ : ℕ} [NeZero Q] [NeZero q]
    (Row : RowSelector (2 ^ m') Q p B) (Δ : ZMod q)
    (st : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ)
    (D : Row.EvalKey → ExpandKey m m' Q ℓ → Ciphertext (2 ^ m') Q →
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool)
    (A : Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q)) :
    let chooseRow : (k : Fin (2 ^ m)) → Row.EvalKey →
        EpochPIRPubCtx m m' Q m_col (2 ^ m) q ℓ → (Fin k.val → Row.Query) → Fin B × Fin (2 ^ m') :=
      fun k ek ctx prev =>
        (st.choose k (ek, ctx.ksks, ctx.ctS, ctx.A)
          (fun i => (ctx.cols (Fin.castLT i (lt_trans i.isLt k.isLt)), prev i))).1
    let D_row : Row.EvalKey → EpochPIRPubCtx m m' Q m_col (2 ^ m) q ℓ →
        (Fin (2 ^ m) → Row.Query) → ProbComp Bool :=
      fun ek ctx rqs => D ek ctx.ksks ctx.ctS ctx.A (fun i => (ctx.cols i, rqs i))
    ((PMF.uniformOfFintype (Fin m_col → Fin (2 ^ m) → ZMod q)).bind fun B_mat =>
      (ProbComp.eval Row.keyGen).bind fun r => (uniformExpandPair m m' Q ℓ).bind fun kc =>
        ((adaptivePrefixLoop Δ
            (fun k (_ : Unit) _ pref => (st.choose k (r.2, kc.1, kc.2, A) pref).2)
            (fun k (_ : Unit) _ pref => Row.query r.1 r.2
              (st.choose k (r.2, kc.1, kc.2, A) pref).1)
            A () (2 ^ m) le_rfl (fun j r_i => B_mat r_i j)).eval.bind
          fun tr => (D r.2 kc.1 kc.2 A tr).eval)) =
    (ProbComp.eval Row.keyGen).bind fun r => (uniformExpandPair m m' Q ℓ).bind fun kc =>
      (PMF.uniformOfFintype (Fin (2 ^ m) → Fin m_col → ZMod q)).bind fun cs =>
        ((rowQueryPrefixLoop Row r.1 r.2 (fun k ek' pref =>
            chooseRow k ek' ⟨kc.1, kc.2, A, cs⟩ (fun i => (pref i).2)) (2 ^ m) le_rfl cs).eval.bind
          fun rqs => (D_row r.2 ⟨kc.1, kc.2, A, cs⟩ rqs).eval) := by
  dsimp only
  pmf_swap with r kc
  let sw := funSwapEquiv (Fin m_col) (Fin (2 ^ m)) (ZMod q)
  have hrelabel :
      ((PMF.uniformOfFintype (Fin m_col → Fin (2 ^ m) → ZMod q)).bind fun B_mat =>
        (adaptivePrefixLoop Δ
            (fun k (_ : Unit) _ pref => (st.choose k (r.2, kc.1, kc.2, A) pref).2)
            (fun k (_ : Unit) _ pref => Row.query r.1 r.2
              (st.choose k (r.2, kc.1, kc.2, A) pref).1)
            A () (2 ^ m) le_rfl (fun j r_i => B_mat r_i j)).eval.bind
          fun tr => (D r.2 kc.1 kc.2 A tr).eval) =
      (PMF.uniformOfFintype (Fin (2 ^ m) → Fin m_col → ZMod q)).bind fun cs =>
        (adaptivePrefixLoop Δ
            (fun k (_ : Unit) _ pref => (st.choose k (r.2, kc.1, kc.2, A) pref).2)
            (fun k (_ : Unit) _ pref => Row.query r.1 r.2
              (st.choose k (r.2, kc.1, kc.2, A) pref).1)
            A () (2 ^ m) le_rfl cs).eval.bind
          fun tr => (D r.2 kc.1 kc.2 A tr).eval := by
    relabel_uniform ← sw.symm with cs
  rw [hrelabel, ← PMF.bind_bind, eval_adaptivePrefixLoop_uniform Δ _ _ A () (2 ^ m) le_rfl]
  rw [eval_idealPrefixLoop_eq_rowQueryPrefixLoop Row r.1 r.2 Unit () A
    (fun k ek' pref => (st.choose k (ek', kc.1, kc.2, A) pref).1) (2 ^ m) le_rfl, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun cs' => ?_)
  have hrq : rowQueryPrefixLoop Row r.1 r.2
      (fun k ek' pref => (st.choose k (ek', kc.1, kc.2, A) pref).1) (2 ^ m) le_rfl cs' =
    rowQueryPrefixLoop Row r.1 r.2
      (fun k ek' pref => (st.choose k (ek', kc.1, kc.2, A) fun i =>
        (cs' (Fin.castLT i (lt_trans i.isLt k.isLt)), (pref i).2)).1) (2 ^ m) le_rfl cs' := by
    refine rowQueryPrefixLoop_eq_on_prefix Row r.1 r.2 cs' _ _ ?_ (2 ^ m) le_rfl
    intro _ _
    rfl
  rw [hrq]
  simp only [pmf_norm]

private theorem rowOracleQueryGame_eq_moduleLWE_random {m m' Q p B m_col q ℓ : ℕ}
    [NeZero Q] [NeZero q] (Row : RowSelector (2 ^ m') Q p B) (Δ : ZMod q)
    (st : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ)
    (D : Row.EvalKey → ExpandKey m m' Q ℓ → Ciphertext (2 ^ m') Q →
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) :
    let chooseRow : (k : Fin (2 ^ m)) → Row.EvalKey →
        EpochPIRPubCtx m m' Q m_col (2 ^ m) q ℓ → (Fin k.val → Row.Query) → Fin B × Fin (2 ^ m') :=
      fun k ek ctx prev =>
        (st.choose k (ek, ctx.ksks, ctx.ctS, ctx.A)
          (fun i => (ctx.cols (Fin.castLT i (lt_trans i.isLt k.isLt)), prev i))).1
    let D_row : Row.EvalKey → EpochPIRPubCtx m m' Q m_col (2 ^ m) q ℓ →
        (Fin (2 ^ m) → Row.Query) → ProbComp Bool :=
      fun ek ctx rqs => D ek ctx.ksks ctx.ctS ctx.A (fun i => (ctx.cols i, rqs i))
    Row.oracleQueryGame (epochPIRPubDist m m' Q m_col (2 ^ m) q ℓ) EpochPIRPubCtx.cols
        chooseRow D_row =
      ModuleLWE.randomGame (epochPIRComposeLWEDist Row Δ st D) := by
  dsimp only
  unfold RowSelector.oracleQueryGame ModuleLWE.randomGame epochPIRPubDist
  simp only [ModuleLWE.eval_randomExperiment, epochPIRComposeLWEDist, eval_sampleUniformExpandPair,
    pmf_norm]
  pmf_hoist (PMF.uniformOfFintype (Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q)))
  relabel_uniform ← rankOneMatEquiv m_col (2 ^ m) q with A_mlwe
  exact (rowOracleQueryGame_eq_moduleLWE_random_inner Row Δ st D
    (rankOneMatEquiv m_col (2 ^ m) q A_mlwe)).symm

/-- Adaptive row-selection query strategy induced by an `EpochPIRAdaptiveStrategy` under public
context `EpochPIRPubCtx`, used as the explicit row-oracle strategy in
`epochPIR_compose_adaptive_privacy_le`. -/
@[expose] def epochPIRComposeChooseRow {m m' Q p B m_col q ℓ : ℕ}
    (Row : RowSelector (2 ^ m') Q p B)
    (st : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ)
    (k : Fin (2 ^ m)) (ek : Row.EvalKey) (ctx : EpochPIRPubCtx m m' Q m_col (2 ^ m) q ℓ)
    (prev : Fin k.val → Row.Query) : Fin B × Fin (2 ^ m') :=
  (st.choose k (ek, ctx.ksks, ctx.ctS, ctx.A)
    (fun i => (ctx.cols (Fin.castLT i (lt_trans i.isLt k.isLt)), prev i))).1

/-- Row-selector distinguisher induced by an `EpochPIR` distinguisher `D` under public context
`EpochPIRPubCtx`, used as the explicit row-oracle distinguisher in
`epochPIR_compose_adaptive_privacy_le`. -/
@[expose] def epochPIRComposeRowDist {m m' Q p B m_col q ℓ : ℕ}
    (Row : RowSelector (2 ^ m') Q p B)
    (D : Row.EvalKey → ExpandKey m m' Q ℓ → Ciphertext (2 ^ m') Q →
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool)
    (ek : Row.EvalKey) (ctx : EpochPIRPubCtx m m' Q m_col (2 ^ m) q ℓ)
    (rqs : Fin (2 ^ m) → Row.Query) : ProbComp Bool :=
  D ek ctx.ksks ctx.ctS ctx.A (fun i => (ctx.cols i, rqs i))

/-- Concrete 3-hybrid game-hop adaptive composition privacy bound (non-asymptotic, without PPT
machine realizations, with explicit circular-security hybrid term `circAdv_expand`): bounds the
adaptive distinguishing advantage of `EpochPIR[Col, Row]` between any two adaptive `d`-query
strategies `strat₀, strat₁` by the sum of explicit `Row.oracleQueryAdv`, two explicit rank-`1`
`ModuleLWE.advantage` reductions (`epochPIRComposeLWEDist`), and `circAdv_expand`. -/
theorem epochPIR_compose_adaptive_privacy_le
    {m m' Q p B m_col q ℓ : ℕ} [NeZero Q] [NeZero q] (Row : RowSelector (2 ^ m') Q p B)
    (kskAndCtSamp : Negacyclic (ZMod Q) (2 ^ m') → Negacyclic (ZMod q) (2 ^ m) →
      ProbComp (ExpandKey m m' Q ℓ × Ciphertext (2 ^ m') Q))
    {secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m))} (hrev : NegacyclicRevInvariant secretLaw)
    (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod q)) (Δ : ZMod q)
    (strat₀ strat₁ : EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) B Row m m' ℓ)
    (D : Row.EvalKey → ExpandKey m m' Q ℓ → Ciphertext (2 ^ m') Q →
      Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) :
    let circAdv_expand :=
      Game.advantage
        (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₀ D)
        (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₀ D) +
      Game.advantage
        (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₁ D)
        (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₁ D)
    Game.advantage
        (epochPIRRealView Row kskAndCtSamp secretLaw errorLaw Δ strat₀ D)
        (epochPIRRealView Row kskAndCtSamp secretLaw errorLaw Δ strat₁ D) ≤
      Row.oracleQueryAdv (epochPIRPubDist m m' Q m_col (2 ^ m) q ℓ) EpochPIRPubCtx.cols
          (epochPIRComposeChooseRow Row strat₀) (epochPIRComposeChooseRow Row strat₁)
          (epochPIRComposeRowDist Row D) +
        (ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
            (epochPIRComposeLWEDist Row Δ strat₀ D) +
          ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
            (epochPIRComposeLWEDist Row Δ strat₁ D)) +
        circAdv_expand := by
  dsimp only
  let pubDist := epochPIRPubDist m m' Q m_col (2 ^ m) q ℓ
  let H1 := expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₀ D
  let H2 := Row.oracleQueryGame pubDist EpochPIRPubCtx.cols
    (epochPIRComposeChooseRow Row strat₀) (epochPIRComposeRowDist Row D)
  let H3 := Row.oracleQueryGame pubDist EpochPIRPubCtx.cols
    (epochPIRComposeChooseRow Row strat₁) (epochPIRComposeRowDist Row D)
  let H4 := expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₁ D
  let secCoeff := secretLaw.map fun s : Negacyclic (ZMod q) (2 ^ m) => fun _ : Fin 1 => s.coeffs
  have h01 : Game.advantage (epochPIRRealView Row kskAndCtSamp secretLaw errorLaw Δ strat₀ D) H1 ≤
      Game.advantage (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₀ D)
        H1 := le_rfl
  have h12 : H1.advantage H2 ≤
      ModuleLWE.advantage secCoeff errorLaw (epochPIRComposeLWEDist Row Δ strat₀ D) := by
    dsimp only [H1, H2, pubDist]
    rw [expandCircWithRow_false_eq_moduleLWE Row kskAndCtSamp hrev]
    exact (congrArg (Game.advantage _) (rowOracleQueryGame_eq_moduleLWE_random Row Δ strat₀ D)).le
  have h23 : H2.advantage H3 ≤
      Row.oracleQueryAdv pubDist EpochPIRPubCtx.cols
        (epochPIRComposeChooseRow Row strat₀) (epochPIRComposeChooseRow Row strat₁)
        (epochPIRComposeRowDist Row D) := le_rfl
  have h43 : H4.advantage H3 ≤
      ModuleLWE.advantage secCoeff errorLaw (epochPIRComposeLWEDist Row Δ strat₁ D) := by
    dsimp only [H3, H4, pubDist]
    rw [expandCircWithRow_false_eq_moduleLWE Row kskAndCtSamp hrev]
    exact (congrArg (Game.advantage _) (rowOracleQueryGame_eq_moduleLWE_random Row Δ strat₁ D)).le
  have h45 : H4.advantage (epochPIRRealView Row kskAndCtSamp secretLaw errorLaw Δ strat₁ D) ≤
      Game.advantage H4
        (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₁ D) := le_rfl
  game_trans [H1, H2, H3, H4] using [h01, h12, h23, h43, h45]

/-! ## Section 4: End-to-End CMux Instantiation -/

/-- Concrete non-asymptotic `EpochPIR[Col, cmuxRowSelector]` instantiation corollary (deterministic
worst-case correctness across all `2^m` epoch queries via `epochPIR_compose_correct`, paired with
the concrete 3-hybrid game-hop adaptive privacy bound `epochPIR_compose_adaptive_privacy_le`
without PPT machine realizations, both over the same column-query modulus `q`). -/
theorem epochPIR_cmux_instantiation_correct_and_private
    {m m' v Q q r p b_dec ℓ qA qB B_z B_rgsw B_ksk B_0 B_s B_De m_col : ℕ}
    (hm : m ≤ m') [NeZero Q] [NeZero q] [NeZero p]
    (hQ_odd : Odd Q) (hQ_dec : Q ≤ 2 ^ (ℓ * b_dec))
    (hr_dvd : 2 ^ r ∣ q) (hp2 : 2 ≤ p) (hp_dvd : p ∣ q / 2 ^ r)
    [NeZero (q / 2 ^ r)] (hQ_rem : Q % (q / 2 ^ r) < p) (hqA : 0 < qA) (hqB : 0 < qB)
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m')))
    (hz : ∀ z_int ∈ (ProbComp.eval zSamp).support, ∀ i : Fin (2 ^ m'), |z_int.coeffs i| ≤ B_z)
    (he : ∀ e_int ∈ (ProbComp.eval eSamp).support, ∀ i : Fin (2 ^ m'), |e_int.coeffs i| ≤ B_rgsw)
    (s_int : Negacyclic ℤ (2 ^ m)) (hs_bd : ∀ j : Fin (2 ^ m), |s_int.coeffs j| ≤ B_s)
    (s_pad : Negacyclic (ZMod (q / 2 ^ r)) (2 ^ m'))
    (hs_supp : ∀ i : Fin (2 ^ m'), 2 ^ m ≤ i.val → s_pad.coeffs i = 0)
    (hs_match : ∀ j : Fin (2 ^ m),
      ((castPoly (q := Q) (BFV.plainLift s_pad)).coeffs (Fin.castLE (Nat.pow_le_pow_right
        (by decide) hm) j) : ZMod Q) = (s_int.coeffs j : ZMod Q))
    (hη_le : hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs) ≤
      (q / 2 ^ r) / p)
    (hnoise :
      2 * p * (colSelectNoiseBound (q / 2 ^ r) Q
          (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
          (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
            (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk))) +
        cmuxRowNoiseBound (2 ^ m') v b_dec ℓ B_rgsw Q qA qB B_z) + 2 * (p - 1) * (Q % p) < Q) :
    let Row := cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp
    let B_in := colSelectNoiseBound (q / 2 ^ r) Q
      (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
      (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
        (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk)))
    (Row.CorrectWithNoiseBound B_in ∧
      ∀ (z_int : Negacyclic ℤ (2 ^ m')),
        (z_int, ()) ∈ (ProbComp.eval Row.keyGen).support →
        ∀ (ksks : ExpandKey m m' Q ℓ),
        IsExpandKey hm b_dec (castPoly (q := Q) z_int) ksks B_ksk →
        ∀ (ct_s : Ciphertext (2 ^ m') Q) (e_0 : Negacyclic ℤ (2 ^ m')),
        ct_s.phase (castPoly (q := Q) z_int) =
          queryScale (q / 2 ^ r) Q m • castPoly (q := Q) (BFV.plainLift s_pad) +
            castPoly e_0 →
        (∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0) →
        ∀ (D : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod p)
          (H : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod q)
          (k : Fin (2 ^ m)) (bStar : Fin (2 ^ v)) (lStar : Fin (2 ^ m')) (jStar : Fin (2 ^ m))
          (e_k : Fin (2 ^ m) → ℤ),
        (∀ (b : Fin (2 ^ v)) (i : Fin (2 ^ m')),
          |∑ t : Fin (2 ^ m), ((D b i t).val : ℤ) * e_k t| ≤ B_De) →
        ∀ (q_row : Row.Query),
        q_row ∈ (ProbComp.eval (Row.query z_int () (bStar, lStar))).support →
        Row.decode z_int (bStar, lStar)
          (Row.select () q_row fun b =>
            colSelect (roundAns r q (fun b' i =>
              H b' i ⬝ᵥ epochSecret (castPoly (q := q) s_int) k +
                ∑ t : Fin (2 ^ m), ((D b' i t).val : ZMod q) * (e_k t : ZMod q) +
                ((q / p : ℕ) : ZMod q) * ((D b' i jStar).val : ZMod q)) b)
              (hintProduct (pow_ne_zero m (by decide)) (expand hm b_dec ksks ct_s)
                (roundHint r q H) b k)) =
          D bStar lStar jStar) ∧
    (∀ (kskAndCtSamp : Negacyclic (ZMod Q) (2 ^ m') →
          Negacyclic (ZMod q) (2 ^ m) →
          ProbComp (ExpandKey m m' Q ℓ × Ciphertext (2 ^ m') Q))
        (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m))),
        NegacyclicRevInvariant secretLaw →
        ∀ (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod q))
          (Δ : ZMod q)
          (strat₀ strat₁ :
            EpochPIRAdaptiveStrategy (2 ^ m') Q p q m_col (2 ^ m) (2 ^ v) Row m m' ℓ)
          (AdvD : Row.EvalKey → ExpandKey m m' Q ℓ → Ciphertext (2 ^ m') Q →
            Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q) →
            (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool),
      let circAdv_expand :=
        Game.advantage
          (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₀ AdvD)
          (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₀ AdvD) +
        Game.advantage
          (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ false strat₁ AdvD)
          (expandCircWithRowGame Row kskAndCtSamp secretLaw errorLaw Δ true strat₁ AdvD)
      Game.advantage
          (epochPIRRealView Row kskAndCtSamp secretLaw errorLaw Δ strat₀ AdvD)
          (epochPIRRealView Row kskAndCtSamp secretLaw errorLaw Δ strat₁ AdvD) ≤
        Row.oracleQueryAdv (epochPIRPubDist m m' Q m_col (2 ^ m) q ℓ)
            EpochPIRPubCtx.cols (epochPIRComposeChooseRow Row strat₀)
            (epochPIRComposeChooseRow Row strat₁) (epochPIRComposeRowDist Row AdvD) +
          (ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
              (epochPIRComposeLWEDist Row Δ strat₀ AdvD) +
            ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
              (epochPIRComposeLWEDist Row Δ strat₁ AdvD)) +
          circAdv_expand) := by
  dsimp only
  let Row := cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp
  let B_in := colSelectNoiseBound (q / 2 ^ r) Q
    (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
    (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
      (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk)))
  have hRow : Row.CorrectWithNoiseBound B_in :=
    cmuxRowSelector_correct m' v Q p b_dec ℓ qA qB B_z B_rgsw B_in hQ_dec hqA hqB
      zSamp eSamp hz he hnoise
  refine ⟨⟨hRow, fun z_int hz_supp ksks hksk ct_s e_0 hct_s he0 D H k bStar lStar jStar
      e_k he_De q_row hq_row =>
    epochPIR_compose_correct hm hQ_odd hQ_dec hr_dvd hp2 hp_dvd hQ_rem Row hRow
      z_int () hz_supp s_int hs_bd s_pad hs_supp hs_match ksks hksk ct_s e_0 hct_s he0
      D H k bStar lStar jStar e_k he_De hη_le le_rfl q_row hq_row⟩,
    fun kskAndCtSamp secretLaw hrev errorLaw Δ strat₀ strat₁ AdvD =>
      epochPIR_compose_adaptive_privacy_le Row kskAndCtSamp hrev errorLaw Δ strat₀ strat₁ AdvD⟩

end Cslib.Crypto.Protocols.PIR.Computational
