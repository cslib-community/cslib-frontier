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
public import CslibFrontier.Foundations.Algebra.Negacyclic

import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# EpochPIR Composition Correctness and Concrete Adaptive Advantage Bounds

Composes the EpochPIR layers of `EpochPIR.Hints` and `EpochPIR.Core` with
`RLWE.CoeffExpansion` and proves concrete (non-asymptotic) game-hop advantage bounds:

1. **Rotated-secret column queries** (`NegacyclicRevInvariant`, `adaptivePrefixLoop`,
   `colAdaptiveTranscriptComp`, `colAdaptiveRealGame`, `colAdaptiveLWEDist`,
   `epochPIR_rotatedSecrets_adaptive_advantage_le`): for a `negacyclicRev`-invariant secret law
   (uniform, or i.i.d. with a sign-symmetric coefficient law) and two deterministic adaptive
   `d`-query column strategies, the advantage of distinguishing the two query streams is at most the
   sum of two rank-`1`, `m`-sample `ModuleLWE.advantage` terms of explicit reductions, with no
   `d`-factor loss.
2. **Composition correctness** (`padSecret`, `epochPIR_colSelect_phase_and_noise_le`,
   `epochPIR_compose_correct`, `epochPIR_cmux_correct`): composes `CoeffExpansion.expand`,
   `hintProduct`, `roundHint` / `roundAns`, `colSelect`, and any `RowSelector` satisfying
   `RowSelector.CorrectWithNoiseBound` (in particular `cmuxRowSelector`) for signed secrets, and
   retrieves `D bStar lStar jStar` for every epoch query `k`.
3. **Composed adaptive advantage** (`EpochPIRSetup`, `EpochPIRAdaptiveStrategy`,
   `rowQueryPrefixLoop`, `RowSelector.oracleQueryGame`, `RowSelector.oracleQueryAdvantage`,
   `epochPIRSetupGame`, `epochPIRComposeLWEDist`, `EpochPIRPubCtx`, `epochPIRPubDist`,
   `epochPIRComposeChooseRow`, `epochPIRComposeRowDist`,
   `epochPIR_compose_adaptive_advantage_le`): bounds the advantage between two deterministic
   adaptive strategies against `EpochPIR[Col, Row]` by a row-selector oracle advantage, two rank-`1`
   `ModuleLWE.advantage` terms, and the gap of the setup hybrid that replaces the expansion keys and
   the compressed secret ciphertext by uniform values.

## Scope and modeling boundaries

* **Concrete steps, no efficiency certificates**: all privacy statements are concrete
  `Adv(D) ≤ f(Adv(B_D))` bounds. The reductions `colAdaptiveLWEDist`, `epochPIRComposeLWEDist`, and
  `epochPIRComposeRowDist` carry no `IsPPT` witnesses and no asymptotic theorem from
  `DecisionModuleLWEWith` is stated; they are recorded as `gap` entries of
  `scripts/reduction_witnesses_baseline.json` and tracked in #5293.
* **Unreduced hybrid terms**: the row-selector oracle advantage
  (`RowSelector.oracleQueryAdvantage`) and the setup-hybrid gap of `epochPIRSetupGame` (which swaps
  both the expansion keys and the compressed secret ciphertext for uniform values while keeping
  `Row.query` access under the same row-selector key) remain explicit terms of the bound.
* **Deterministic strategies**: `AdaptiveColStrategy` and `EpochPIRAdaptiveStrategy` are
  deterministic adaptive strategies with no private random tape shared with the distinguisher.
* **No primary-source internal locators**: Background references below were not inspected for
  internal PDF theorem/section locators, and no `CslibFrontierResults/` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.NegacyclicRevInvariant`: secret-law symmetry.
* `Cslib.Crypto.Protocols.PIR.Computational.adaptivePrefixLoop`,
  `Cslib.Crypto.Protocols.PIR.Computational.colAdaptiveTranscriptComp`,
  `Cslib.Crypto.Protocols.PIR.Computational.colAdaptiveRealGame`,
  `Cslib.Crypto.Protocols.PIR.Computational.colAdaptiveLWEDist`: adaptive column queries, their
  real game, and the rank-`1` `ModuleLWE` reduction.
* `Cslib.Crypto.Protocols.PIR.Computational.padSecret`: zero-padding of a signed secret.
* `Cslib.Crypto.Protocols.PIR.Computational.EpochPIRAdaptiveStrategy`,
  `Cslib.Crypto.Protocols.PIR.Computational.RowSelector.oracleQueryGame`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochPIRSetupGame`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochPIRComposeLWEDist`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochPIRComposeRowDist`: composed strategies, the
  row-selector oracle game, the setup hybrid, and the explicit reductions.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.epochPIR_rotatedSecrets_adaptive_advantage_le`:
  rank-`1` `ModuleLWE` advantage bound for adaptive rotated-secret column queries.
* `Cslib.Crypto.Protocols.PIR.Computational.epochPIR_compose_correct`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochPIR_cmux_correct`: correctness of
  `EpochPIR[Col, Row]` and of `EpochPIR[Col, cmuxRowSelector]` for signed secrets.
* `Cslib.Crypto.Protocols.PIR.Computational.epochPIR_compose_adaptive_advantage_le`: concrete
  3-hybrid advantage bound for adaptive `EpochPIR[Col, Row]` query strategies.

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

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion
  Cslib.Crypto.RLWE.InspiRING Probability

/-! ## Section 1: Rotated-Secret Column Queries -/

/-- Secret-law invariance under the negacyclic coefficient reversal `negacyclicRev`:
holds for uniform secrets and for i.i.d. laws with a sign-symmetric coefficient law. -/
@[expose] def NegacyclicRevInvariant {d q : ℕ}
    (secretLaw : PMF (Negacyclic (ZMod q) d)) : Prop :=
  secretLaw.map (fun s => negacyclicRev s.coeffs) = secretLaw

/-- Uniform secrets on `Negacyclic (ZMod q) d` are `negacyclicRev`-invariant. -/
theorem negacyclicRevInvariant_uniform {d q : ℕ} [NeZero q] :
    NegacyclicRevInvariant (PMF.uniformOfFintype (Negacyclic (ZMod q) d)) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv
    (Negacyclic.coeffsEquiv.trans (negacyclicRevEquiv (ZMod q) d))

/-- An i.i.d. coefficient law `μ` with `μ.map Neg.neg = μ` induces a `negacyclicRev`-invariant
distribution on `Negacyclic (ZMod q) d`. -/
theorem negacyclicRevInvariant_of_signInvariant_pi {d q : ℕ} [NeZero q] {μ : PMF (ZMod q)}
    (hμ : μ.map Neg.neg = μ) :
    NegacyclicRevInvariant
      ((Cslib.Probability.PMF.pi fun _ : Fin d => μ).map Negacyclic.ofCoeffs) := by
  let flip : Fin d → ZMod q → ZMod q := fun i x => if i.val = 0 then x else -x
  have hσ0 (j : Fin d) : (negacyclicRevFinEquiv d j).val = 0 ↔ j.val = 0 := by
    by_cases h : j.val = 0
    · simp [h]
    · rw [negacyclicRevFinEquiv_val_ne_zero h]
      omega
  have hinv (x : Fin d) : negacyclicRevFinEquiv d (negacyclicRevFinEquiv d x) = x := by
    by_cases h : x.val = 0
    · rw [negacyclicRevFinEquiv_val_zero h, negacyclicRevFinEquiv_val_zero h]
    · have h' : (negacyclicRevFinEquiv d x).val ≠ 0 := mt (hσ0 x).mp h
      exact Fin.ext (by
        rw [negacyclicRevFinEquiv_val_ne_zero h', negacyclicRevFinEquiv_val_ne_zero h]
        omega)
  have hfac : (fun f : Fin d → ZMod q => negacyclicRev (Negacyclic.ofCoeffs f).coeffs) =
      Negacyclic.ofCoeffs ∘ (fun g i => flip i (g i)) ∘
        (fun f i => f (negacyclicRevFinEquiv d i)) := by
    funext f
    ext j
    conv_lhs =>
      rw [Negacyclic.coeffs_ofCoeffs, ← hinv j,
        coeffs_negacyclicRev_revFin f (negacyclicRevFinEquiv d j)]
    simp only [Function.comp_apply, Negacyclic.coeffs_ofCoeffs, flip, hσ0]
  unfold NegacyclicRevInvariant
  rw [PMF.map_comp]
  dsimp only [Function.comp_def]
  rw [hfac, ← PMF.map_comp, ← PMF.map_comp,
    Cslib.Probability.PMF.pi_map_comp_equiv μ (negacyclicRevFinEquiv d),
    ← Cslib.Probability.PMF.pi_map]
  refine congrArg (PMF.map _) (congrArg Cslib.Probability.PMF.pi (funext fun i => ?_))
  by_cases h0 : i.val = 0
  · simp only [flip, h0, ↓reduceIte]
    exact PMF.map_id μ
  · simp only [flip, h0, ↓reduceIte]
    exact hμ

/-- Adaptive `t`-step prefix loop: at step `k` the selector `stepJ` reads the transcript so far and
picks `j_k`, the query `c_k = B_cols k + Δ • e_{j_k}` is released, and an auxiliary message drawn by
`sampleAux` (`Unit` for `Col` alone, `Row.Query` for `EpochPIR[Col, Row]`) is appended. -/
@[expose] noncomputable def adaptivePrefixLoop {Aux : Type} {m d q : ℕ} (Δ : ZMod q)
    (stepJ : (k : Fin d) → (Fin k.val → (Fin m → ZMod q) × Aux) → Fin m)
    (sampleAux : (k : Fin d) → (Fin k.val → (Fin m → ZMod q) × Aux) → ProbComp Aux) :
    ∀ (t : ℕ), t ≤ d → (Fin t → Fin m → ZMod q) → ProbComp (Fin t → (Fin m → ZMod q) × Aux)
  | 0, _ => fun _ => return Fin.elim0
  | t + 1, ht => fun B_cols => do
      let pref ← adaptivePrefixLoop Δ stepJ sampleAux t (Nat.le_of_succ_le ht) (Fin.init B_cols)
      let c : Fin m → ZMod q := B_cols (Fin.last t) + Δ • Pi.single (stepJ ⟨t, ht⟩ pref) 1
      let a ← sampleAux ⟨t, ht⟩ pref
      return Fin.snoc pref (c, a)

/-- Idealized prefix loop in which every column query is a fresh uniform vector. -/
private noncomputable def idealPrefixLoop {Aux : Type} {m d q : ℕ} [NeZero q]
    (sampleAux : (k : Fin d) → (Fin k.val → (Fin m → ZMod q) × Aux) → ProbComp Aux) :
    ∀ (t : ℕ), t ≤ d → ProbComp (Fin t → (Fin m → ZMod q) × Aux)
  | 0, _ => return Fin.elim0
  | t + 1, ht => do
      let pref ← idealPrefixLoop sampleAux t (Nat.le_of_succ_le ht)
      let c ← ProbComp.uniform (Fin m → ZMod q)
      let a ← sampleAux ⟨t, ht⟩ pref
      return Fin.snoc pref (c, a)

private theorem bind_uniform_fin_succ {α γ : Type*} [Fintype α] [Nonempty α] (t : ℕ)
    (F : (Fin (t + 1) → α) → PMF γ) :
    (PMF.uniformOfFintype (Fin (t + 1) → α)).bind F =
      (PMF.uniformOfFintype (Fin t → α)).bind fun f =>
        (PMF.uniformOfFintype α).bind fun a => F (Fin.snoc f a) :=
  (Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv
    ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => α)) F).symm

/-- When the column offsets `B_cols` are uniform, `adaptivePrefixLoop` is `idealPrefixLoop`. -/
private theorem eval_adaptivePrefixLoop_uniform {Aux : Type} {m d q : ℕ} [NeZero q] (Δ : ZMod q)
    (stepJ : (k : Fin d) → (Fin k.val → (Fin m → ZMod q) × Aux) → Fin m)
    (sampleAux : (k : Fin d) → (Fin k.val → (Fin m → ZMod q) × Aux) → ProbComp Aux) :
    ∀ (t : ℕ) (ht : t ≤ d),
      (PMF.uniformOfFintype (Fin t → Fin m → ZMod q)).bind
          (fun B_cols => ProbComp.eval (adaptivePrefixLoop Δ stepJ sampleAux t ht B_cols)) =
        ProbComp.eval (idealPrefixLoop sampleAux t ht)
  | 0, _ => by simp only [adaptivePrefixLoop, idealPrefixLoop, ProbComp.eval_pure, PMF.bind_const]
  | t + 1, ht => by
      have ih := eval_adaptivePrefixLoop_uniform Δ stepJ sampleAux t (Nat.le_of_succ_le ht)
      rw [bind_uniform_fin_succ]
      simp only [adaptivePrefixLoop, idealPrefixLoop, ProbComp.eval_bind, ProbComp.eval_pure,
        Fin.init_snoc, Fin.snoc_last]
      trans ((PMF.uniformOfFintype (Fin t → Fin m → ZMod q)).bind fun B_0 =>
        (adaptivePrefixLoop Δ stepJ sampleAux t (Nat.le_of_succ_le ht) B_0).eval.bind
          fun pref => (PMF.uniformOfFintype (Fin m → ZMod q)).bind fun b_last =>
            (sampleAux ⟨t, ht⟩ pref).eval.bind fun a =>
              PMF.pure (Fin.snoc (α := fun _ => (Fin m → ZMod q) × Aux) pref
                (b_last + Δ • Pi.single (stepJ ⟨t, ht⟩ pref) 1, a)))
      · pmf_swap
      rw [← PMF.bind_bind, ih]
      refine congrArg (PMF.bind _) (funext fun pref => ?_)
      rw [ProbComp.eval_uniform]
      have key := Cslib.Probability.PMF.uniformOfFintype_bind_equiv
        (Equiv.addRight (Δ • Pi.single (stepJ ⟨t, ht⟩ pref) (1 : ZMod q))) (fun c =>
          (sampleAux ⟨t, ht⟩ pref).eval.bind fun a =>
            PMF.pure (Fin.snoc (α := fun _ => (Fin m → ZMod q) × Aux) pref (c, a)))
      simp only [Equiv.coe_addRight] at key
      exact key

/-- With `Aux = Unit`, the column queries of `idealPrefixLoop` are uniform. -/
private theorem eval_idealPrefixLoop_unit {m d q : ℕ} [NeZero q] :
    ∀ (t : ℕ) (ht : t ≤ d),
      (ProbComp.eval (idealPrefixLoop (m := m) (q := q)
        (fun (_ : Fin d) _ => (pure () : ProbComp Unit)) t ht)).map (fun tr i => (tr i).1) =
        PMF.uniformOfFintype (Fin t → Fin m → ZMod q)
  | 0, _ => by
      ext x
      obtain rfl : x = Fin.elim0 := Subsingleton.elim _ _
      simp [idealPrefixLoop, PMF.uniformOfFintype_apply,
        Subsingleton.elim _ (Fin.elim0 : Fin 0 → _)]
  | t + 1, ht => by
      have ih := eval_idealPrefixLoop_unit (m := m) (q := q) t (Nat.le_of_succ_le ht)
      rw [← PMF.bind_pure (PMF.uniformOfFintype (Fin (t + 1) → Fin m → ZMod q)),
        bind_uniform_fin_succ, ← ih]
      simp only [idealPrefixLoop, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
        PMF.map_bind, PMF.bind_map, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun pref => congrArg (PMF.bind _) (funext fun c => ?_))
      simp only [PMF.pure_map]
      refine congrArg PMF.pure ?_
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_castSucc]

/-- Deterministic adaptive `d`-query column strategy: at step `k : Fin d` it reads the public matrix
`A` and the prior column queries `(c_0, ..., c_{k-1})` and picks `j_k : Fin m`. -/
abbrev AdaptiveColStrategy (m d q : ℕ) :=
  (k : Fin d) → Matrix (Fin m) (Fin d) (ZMod q) → (Fin k.val → Fin m → ZMod q) → Fin m

/-- The `d` adaptive column queries `(c_0, ..., c_{d-1})` of `strat` against offsets `B`. -/
@[expose] noncomputable def colAdaptiveTranscriptComp {m d q : ℕ} (Δ : ZMod q)
    (strat : AdaptiveColStrategy m d q) (A : Matrix (Fin m) (Fin d) (ZMod q))
    (B : Fin m → Fin d → ZMod q) : ProbComp (Fin d → Fin m → ZMod q) := do
  let tr ← adaptivePrefixLoop (Aux := Unit) Δ (fun k tr => strat k A fun i => (tr i).1)
    (fun _ _ => pure ()) d le_rfl (fun j r => B r j)
  return fun i => (tr i).1

/-- For uniform offsets `B`, the transcript of `colAdaptiveTranscriptComp` is uniform. -/
private theorem eval_colAdaptiveTranscriptComp_uniform {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (strat : AdaptiveColStrategy m d q) (A : Matrix (Fin m) (Fin d) (ZMod q)) :
    (PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).bind
        (fun B => ProbComp.eval (colAdaptiveTranscriptComp Δ strat A B)) =
      PMF.uniformOfFintype (Fin d → Fin m → ZMod q) := by
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_bijective
    (Equiv.piComm fun (_ : Fin m) (_ : Fin d) => ZMod q).bijective
    (k := fun cs => (ProbComp.eval (adaptivePrefixLoop (Aux := Unit) Δ
      (fun k tr => strat k A fun i => (tr i).1) (fun _ _ => pure ()) d le_rfl cs)).map
        fun tr i => (tr i).1)
    fun B => by
      simp only [colAdaptiveTranscriptComp, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl,
    ← PMF.map_bind, eval_adaptivePrefixLoop_uniform, eval_idealPrefixLoop_unit]

/-- The real adaptive `d`-query column game with rotated secrets `epochSecret s k`: the offsets
are `B r k = (A *ᵥ epochSecret s k) r + E r k`. -/
@[expose] noncomputable def colAdaptiveRealGame {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (secretLaw : PMF (Negacyclic (ZMod q) d))
    (errorLaw : PMF (Fin m → Fin d → ZMod q)) (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) : Game := do
  let s ← secretLaw
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (ZMod q))
  let E ← errorLaw
  let c ← ProbComp.eval (colAdaptiveTranscriptComp Δ strat A
    fun r k => (A *ᵥ epochSecret s k) r + E r k)
  ProbComp.eval (D A c)

/-- Idealized column game with a uniform transcript, independent of the strategy. -/
private noncomputable def colAdaptiveIdealGame {m d q : ℕ} [NeZero q]
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) : Game := do
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (ZMod q))
  let c ← PMF.uniformOfFintype (Fin d → Fin m → ZMod q)
  ProbComp.eval (D A c)

/-- Rank-`1`, `m`-sample `ModuleLWE` distinguisher that runs the adaptive column strategy `strat`
on the sample and hands the transcript to `D`. -/
@[expose] noncomputable def colAdaptiveLWEDist {m d q : ℕ} (Δ : ZMod q)
    (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    Matrix (Fin m) (Fin 1) (Fin d → ZMod q) → (Fin m → Fin d → ZMod q) → ProbComp Bool :=
  fun A_mlwe B => do
    let c ← colAdaptiveTranscriptComp Δ strat (rankOneMatEquiv m d q A_mlwe) B
    D (rankOneMatEquiv m d q A_mlwe) c

private theorem map_coeffs_eq_map_negacyclicRev {d q : ℕ} {secretLaw : PMF (Negacyclic (ZMod q) d)}
    (hrev : NegacyclicRevInvariant secretLaw) :
    (secretLaw.map fun s => fun _ : Fin 1 => s.coeffs) =
      secretLaw.map fun s => fun _ : Fin 1 => (negacyclicRev s.coeffs).coeffs := by
  conv_lhs => rw [← hrev]
  rw [PMF.map_comp]
  rfl

private theorem offsets_eq_moduleLWE_sample {m d q : ℕ}
    (A_mlwe : Matrix (Fin m) (Fin 1) (Fin d → ZMod q)) (s : Negacyclic (ZMod q) d)
    (E : Fin m → Fin d → ZMod q) :
    (fun r k => (rankOneMatEquiv m d q A_mlwe *ᵥ epochSecret s k) r + E r k) =
      ModuleLWE.sample A_mlwe (fun _ => (negacyclicRev s.coeffs).coeffs) E := by
  funext r k
  rw [mulVec_epochSecret_eq_negacyclicRev, Negacyclic.coeffs_mul, Negacyclic.coeffs_ofCoeffs]
  simp only [ModuleLWE.sample, moduleSISMap, Pi.add_apply, Fin.sum_univ_one]
  rfl

private theorem colAdaptiveRealGame_eq_moduleLWE {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) {secretLaw : PMF (Negacyclic (ZMod q) d)} (hrev : NegacyclicRevInvariant secretLaw)
    (errorLaw : PMF (Fin m → Fin d → ZMod q)) (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    colAdaptiveRealGame Δ secretLaw errorLaw strat D =
      ModuleLWE.realGame (secretLaw.map fun s _ => s.coeffs) errorLaw
        (colAdaptiveLWEDist Δ strat D) := by
  rw [map_coeffs_eq_map_negacyclicRev hrev]
  unfold colAdaptiveRealGame ModuleLWE.realGame
  simp only [ModuleLWE.eval_realExperiment, colAdaptiveLWEDist, pmf_norm]
  pmf_swap with s E
  relabel_uniform ← rankOneMatEquiv m d q with A_mlwe
  rw [offsets_eq_moduleLWE_sample]

private theorem colAdaptiveIdealGame_eq_moduleLWE {m d q : ℕ} [NeZero q]
    (Δ : ZMod q) (strat : AdaptiveColStrategy m d q)
    (D : Matrix (Fin m) (Fin d) (ZMod q) → (Fin d → Fin m → ZMod q) → ProbComp Bool) :
    colAdaptiveIdealGame D = ModuleLWE.randomGame (colAdaptiveLWEDist Δ strat D) := by
  unfold colAdaptiveIdealGame ModuleLWE.randomGame
  simp only [ModuleLWE.eval_randomExperiment, colAdaptiveLWEDist, pmf_norm]
  relabel_uniform ← rankOneMatEquiv m d q with A_mlwe
  rw [← eval_colAdaptiveTranscriptComp_uniform Δ strat (rankOneMatEquiv m d q A_mlwe),
    PMF.bind_bind]

/-- Concrete game-hop advantage bound for adaptive rotated-secret column queries (a step without
efficiency certificates, see #5293): for a `negacyclicRev`-invariant secret law on
`Negacyclic (ZMod q) d`, any error law, and two deterministic adaptive `d`-query column
strategies, the advantage of `D` between the two query streams is at most the sum of the
`ModuleLWE.advantage` of the two rank-`1`, `m`-sample reductions `colAdaptiveLWEDist Δ strat D`,
with no `d`-factor loss. -/
theorem epochPIR_rotatedSecrets_adaptive_advantage_le {m d q : ℕ} [NeZero q]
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
  have h0 : (colAdaptiveRealGame Δ secretLaw errorLaw strat₀ D).advantage
      (colAdaptiveIdealGame D) ≤ ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
        (colAdaptiveLWEDist Δ strat₀ D) := by
    rw [colAdaptiveRealGame_eq_moduleLWE Δ hrev, colAdaptiveIdealGame_eq_moduleLWE Δ strat₀]
    rfl
  have h1 : (colAdaptiveIdealGame D).advantage
      (colAdaptiveRealGame Δ secretLaw errorLaw strat₁ D) ≤
        ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
          (colAdaptiveLWEDist Δ strat₁ D) := by
    rw [Game.advantage_comm, colAdaptiveRealGame_eq_moduleLWE Δ hrev,
      colAdaptiveIdealGame_eq_moduleLWE Δ strat₁]
    rfl
  game_trans [colAdaptiveIdealGame D] using [h0, h1]

/-! ## Section 2: Composition Correctness -/

/-- Zero-padding of a signed secret `s ∈ ℤ[X]/(X^{2^m} + 1)` to `2^{m'}` coefficients: coefficient
`i` is `s_i` for `i < 2^m` and `0` otherwise. The packed query ciphertext `ct_s` encrypts it. -/
@[expose] def padSecret {m m' : ℕ} (s : Negacyclic ℤ (2 ^ m)) : Negacyclic ℤ (2 ^ m') :=
  Negacyclic.ofCoeffs fun i => if h : i.val < 2 ^ m then s.coeffs ⟨i.val, h⟩ else 0

/-- Phase identity and `colSelectNoiseBound` bound for the composed `expand → hintProduct →
roundHint / roundAns → colSelect` stage on every block `b : Fin B`, for a signed secret `s_int`
packed into `ct_s` by `padSecret` and a database with `m_col` columns. -/
theorem epochPIR_colSelect_phase_and_noise_le
    {B m m' m_col Q q r p b_dec ℓ B_ksk B_0 B_s B_De : ℕ} (hm : m ≤ m') [NeZero q]
    (hQ_odd : Odd Q) (hQ_dec : Q ≤ 2 ^ (ℓ * b_dec)) (hr_dvd : 2 ^ r ∣ q) (hp_dvd : p ∣ q / 2 ^ r)
    (z : Negacyclic (ZMod Q) (2 ^ m'))
    (s_int : Negacyclic ℤ (2 ^ m)) (hs_bd : ∀ j : Fin (2 ^ m), |s_int.coeffs j| ≤ B_s)
    (ksks : ExpandKey m m' Q ℓ) (hksk : IsExpandKey hm b_dec z ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hct_s : ct_s.phase z =
      queryScale (q / 2 ^ r) Q m • castPoly (q := Q) (padSecret (m' := m') s_int) + castPoly e_0)
    (he0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (D : Fin B → Fin (2 ^ m') → Fin m_col → ZMod p)
    (H : Fin B → Fin (2 ^ m') → Fin (2 ^ m) → ZMod q)
    (k : Fin (2 ^ m)) (jStar : Fin m_col) (e_k : Fin m_col → ℤ)
    (he_De : ∀ (b : Fin B) (i : Fin (2 ^ m')),
      |∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c| ≤ B_De)
    (hη_le : hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs) ≤
      (q / 2 ^ r) / p) :
    let W := fun b : Fin B => hintProduct (expand hm b_dec ksks ct_s) (roundHint r q H) b k
    let ans' := roundAns r q (epochAnswer q p s_int D H e_k jStar k)
    ∀ b : Fin B, ∃ e_Col : Negacyclic ℤ (2 ^ m'),
      (colSelect (ans' b) (W b)).phase z =
        (BFV.delta Q p : ZMod Q) •
          castPoly (q := Q) (BFV.plainLift (Negacyclic.ofCoeffs fun i => D b i jStar)) +
          castPoly e_Col ∧
      ∀ i : Fin (2 ^ m'), |e_Col.coeffs i| ≤ colSelectNoiseBound (q / 2 ^ r) Q
        (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
        (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
          (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk))) := by
  intro W ans' b
  have hq' : 0 < q / 2 ^ r := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hr_dvd) (by positivity)
  let : NeZero (q / 2 ^ r) := ⟨hq'.ne'⟩
  let : NeZero Q := ⟨fun h => by simp [h] at hQ_odd⟩
  have hK_ex : ∀ j : Fin (2 ^ m), ∃ ϵ_j : Negacyclic ℤ (2 ^ m'),
      (expand hm b_dec ksks ct_s j).phase z =
        (BFV.delta Q (q / 2 ^ r) : ZMod Q) •
          algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m')) (s_int.coeffs j : ZMod Q) +
          castPoly ϵ_j ∧
      ∀ i : Fin (2 ^ m'), |ϵ_j.coeffs i| ≤
        ((2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk) : ℕ) : ℤ) := by
    intro j
    obtain ⟨ϵ_j, hph, hbd⟩ := expand_phase_and_noise_le (q := q / 2 ^ r) hm hQ_odd b_dec hQ_dec z
      ksks hksk ct_s (castPoly (q := Q) (padSecret (m' := m') s_int)) e_0
      (fun i hi => by simp [padSecret, not_lt.mpr hi]) hct_s he0 j
    refine ⟨ϵ_j, ?_, hbd⟩
    simpa [padSecret] using hph
  choose ϵ hK_ph hK_bd using hK_ex
  obtain ⟨ϵ_W, hW_ph, hW_bd⟩ := hintProduct_phase_and_noise_le z s_int hs_bd
    (expand hm b_dec ksks ct_s) ϵ hK_ph hK_bd (roundHint r q H) b k
  obtain ⟨η, hη_mod, -, hη_bd⟩ := hintRounding_error_le hr_dvd hp_dvd s_int D H e_k he_De jStar k
  exact colSelect_phase_and_noise_le hp_dvd z (W b)
    (fun i => roundHint r q H b i ⬝ᵥ epochSecret (castPoly (q := q / 2 ^ r) s_int) k)
    ϵ_W hW_ph hW_bd (ans' b) (fun i => D b i jStar) (η b) (hη_mod b) (hη_bd b) hη_le

/-- Composition correctness of `EpochPIR[Col, Row]`: composes `CoeffExpansion.expand`,
`hintProduct`, `roundHint` / `roundAns`, `colSelect`, and any `RowSelector` satisfying
`CorrectWithNoiseBound B_in`. For a signed secret packed by `padSecret`, whenever the column
selector noise `colSelectNoiseBound` is at most `B_in`, every supported row-selector key and query
retrieves `D bStar lStar jStar` at every epoch query `k`. -/
theorem epochPIR_compose_correct
    {B m m' m_col Q q r p b_dec ℓ B_ksk B_0 B_s B_De B_in : ℕ} (hm : m ≤ m') [NeZero q]
    (hQ_odd : Odd Q) (hQ_dec : Q ≤ 2 ^ (ℓ * b_dec)) (hr_dvd : 2 ^ r ∣ q) (hp_dvd : p ∣ q / 2 ^ r)
    (Row : RowSelector (2 ^ m') Q p B) (hRow : Row.CorrectWithNoiseBound B_in)
    (sk_row : Row.SecretKey) (ek_row : Row.EvalKey)
    (hsk : (sk_row, ek_row) ∈ (ProbComp.eval Row.keyGen).support)
    (s_int : Negacyclic ℤ (2 ^ m)) (hs_bd : ∀ j : Fin (2 ^ m), |s_int.coeffs j| ≤ B_s)
    (ksks : ExpandKey m m' Q ℓ) (hksk : IsExpandKey hm b_dec (Row.rlweSecret sk_row) ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hct_s : ct_s.phase (Row.rlweSecret sk_row) =
      queryScale (q / 2 ^ r) Q m • castPoly (q := Q) (padSecret (m' := m') s_int) + castPoly e_0)
    (he0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (D : Fin B → Fin (2 ^ m') → Fin m_col → ZMod p)
    (H : Fin B → Fin (2 ^ m') → Fin (2 ^ m) → ZMod q)
    (k : Fin (2 ^ m)) (bStar : Fin B) (lStar : Fin (2 ^ m')) (jStar : Fin m_col)
    (e_k : Fin m_col → ℤ)
    (he_De : ∀ (b : Fin B) (i : Fin (2 ^ m')),
      |∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c| ≤ B_De)
    (hη_le : hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs) ≤
      (q / 2 ^ r) / p)
    (hB_in : colSelectNoiseBound (q / 2 ^ r) Q
      (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
      (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
        (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk))) ≤ B_in)
    (q_row : Row.Query)
    (hq_row : q_row ∈ (ProbComp.eval (Row.query sk_row ek_row (bStar, lStar))).support) :
    let W := fun b : Fin B => hintProduct (expand hm b_dec ksks ct_s) (roundHint r q H) b k
    let ans' := roundAns r q (epochAnswer q p s_int D H e_k jStar k)
    Row.decode sk_row (bStar, lStar) (Row.select ek_row q_row fun b => colSelect (ans' b) (W b)) =
      D bStar lStar jStar := by
  intro W ans'
  have hC := epochPIR_colSelect_phase_and_noise_le hm hQ_odd hQ_dec hr_dvd hp_dvd
    (Row.rlweSecret sk_row) s_int hs_bd ksks hksk ct_s e_0 hct_s he0 D H k jStar e_k he_De hη_le
  choose e_Col hC_ph hC_bd using hC
  simpa using hRow sk_row ek_row hsk bStar lStar q_row hq_row
    (fun b => Negacyclic.ofCoeffs fun i => D b i jStar) _ e_Col hC_ph
    (fun b i => (hC_bd b i).trans (Int.ofNat_le.mpr hB_in))

/-- Correctness of `EpochPIR[Col, cmuxRowSelector]`: `epochPIR_compose_correct` instantiated with
`cmuxRowSelector`, whose `CorrectWithNoiseBound` is `cmuxRowSelector_correct`. -/
theorem epochPIR_cmux_correct
    {m m' v m_col Q q r p b_dec ℓ qA qB B_rgsw B_z B_ksk B_0 B_s B_De : ℕ} (hm : m ≤ m')
    [NeZero Q] [NeZero q] [NeZero p] (hQ_odd : Odd Q) (hQ_dec : Q ≤ 2 ^ (ℓ * b_dec))
    (hr_dvd : 2 ^ r ∣ q) (hp_dvd : p ∣ q / 2 ^ r) (hqA : 0 < qA) (hqB : 0 < qB)
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m')))
    (hz : ∀ z_int ∈ (ProbComp.eval zSamp).support, ∀ i : Fin (2 ^ m'), |z_int.coeffs i| ≤ B_z)
    (he : ∀ e_int ∈ (ProbComp.eval eSamp).support, ∀ i : Fin (2 ^ m'), |e_int.coeffs i| ≤ B_rgsw)
    (s_int : Negacyclic ℤ (2 ^ m)) (hs_bd : ∀ j : Fin (2 ^ m), |s_int.coeffs j| ≤ B_s)
    (hη_le : hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs) ≤
      (q / 2 ^ r) / p)
    (hnoise :
      2 * p * (colSelectNoiseBound (q / 2 ^ r) Q
          (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
          (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
            (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk))) +
        cmuxRowNoiseBound (2 ^ m') v b_dec ℓ B_rgsw Q qA qB B_z) + 2 * (p - 1) * (Q % p) < Q)
    (z_int : Negacyclic ℤ (2 ^ m'))
    (hsk : (z_int, ()) ∈
      (ProbComp.eval (cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp).keyGen).support)
    (ksks : ExpandKey m m' Q ℓ) (hksk : IsExpandKey hm b_dec (castPoly (q := Q) z_int) ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hct_s : ct_s.phase (castPoly (q := Q) z_int) =
      queryScale (q / 2 ^ r) Q m • castPoly (q := Q) (padSecret (m' := m') s_int) + castPoly e_0)
    (he0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (D : Fin (2 ^ v) → Fin (2 ^ m') → Fin m_col → ZMod p)
    (H : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod q)
    (k : Fin (2 ^ m)) (bStar : Fin (2 ^ v)) (lStar : Fin (2 ^ m')) (jStar : Fin m_col)
    (e_k : Fin m_col → ℤ)
    (he_De : ∀ (b : Fin (2 ^ v)) (i : Fin (2 ^ m')),
      |∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c| ≤ B_De)
    (q_row : (cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp).Query)
    (hq_row : q_row ∈ (ProbComp.eval
      ((cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp).query z_int ()
        (bStar, lStar))).support) :
    let Row := cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp
    let W := fun b : Fin (2 ^ v) => hintProduct (expand hm b_dec ksks ct_s) (roundHint r q H) b k
    let ans' := roundAns r q (epochAnswer q p s_int D H e_k jStar k)
    Row.decode z_int (bStar, lStar) (Row.select () q_row fun b => colSelect (ans' b) (W b)) =
      D bStar lStar jStar :=
  epochPIR_compose_correct hm hQ_odd hQ_dec hr_dvd hp_dvd _
    (cmuxRowSelector_correct m' v Q p b_dec ℓ qA qB B_rgsw B_z _ hQ_dec hqA hqB zSamp eSamp hz he
      hnoise)
    z_int () hsk s_int hs_bd ksks hksk ct_s e_0 hct_s he0 D H k bStar lStar jStar e_k he_De hη_le
    le_rfl q_row hq_row

/-! ## Section 3: Composed Adaptive Advantage -/

/-- Public setup seen by an adaptive `EpochPIR` query strategy: the row-selector evaluation key,
the expansion keys, the packed secret ciphertext, and the SimplePIR matrix. -/
structure EpochPIRSetup (EvalKey : Type) (m m' Q m_col d q ℓ : ℕ) where
  /-- Row-selector evaluation key. -/
  ek : EvalKey
  /-- Expansion keys `ksks`. -/
  ksks : ExpandKey m m' Q ℓ
  /-- Packed secret ciphertext `ct_s`. -/
  ctS : Ciphertext (2 ^ m') Q
  /-- SimplePIR matrix `A`. -/
  A : Matrix (Fin m_col) (Fin d) (ZMod q)

/-- Deterministic adaptive `EpochPIR` query strategy: at step `k` it reads the public setup and all
prior `(c_0, rq_0), ..., (c_{k-1}, rq_{k-1})` and picks the row `(bStar, lStar)` and the column
`jStar`. -/
structure EpochPIRAdaptiveStrategy {m' Q p B : ℕ} (Row : RowSelector (2 ^ m') Q p B)
    (m ℓ m_col q : ℕ) where
  /-- Row and column chosen at step `k`. -/
  choose : (k : Fin (2 ^ m)) → EpochPIRSetup Row.EvalKey m m' Q m_col (2 ^ m) q ℓ →
    (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → (Fin B × Fin (2 ^ m')) × Fin m_col

/-- Prefix loop issuing `Row.query sk ek` for the rows picked adaptively by `chooseRow` from the
prior row queries. -/
@[expose] noncomputable def rowQueryPrefixLoop {d' Q p B d : ℕ}
    (Row : RowSelector d' Q p B) (sk : Row.SecretKey) (ek : Row.EvalKey)
    (chooseRow : (k : Fin d) → (Fin k.val → Row.Query) → Fin B × Fin d') :
    ∀ (t : ℕ), t ≤ d → ProbComp (Fin t → Row.Query)
  | 0, _ => return Fin.elim0
  | t + 1, ht => do
      let rqs ← rowQueryPrefixLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht)
      let rq ← Row.query sk ek (chooseRow ⟨t, ht⟩ rqs)
      return Fin.snoc rqs rq

/-- Adaptive `RowSelector` oracle game: given `ek`, a public context drawn from `pubDist`, and
`Row.query sk ek` answers for the rows picked adaptively by `chooseRow`, the distinguisher `D_row`
outputs a bit. -/
@[expose] noncomputable def RowSelector.oracleQueryGame {d' Q p B d : ℕ}
    (Row : RowSelector d' Q p B) {PubCtx : Type} (pubDist : PMF PubCtx)
    (chooseRow : (k : Fin d) → Row.EvalKey → PubCtx → (Fin k.val → Row.Query) → Fin B × Fin d')
    (D_row : Row.EvalKey → PubCtx → (Fin d → Row.Query) → ProbComp Bool) : Game := do
  let (sk, ek) ← ProbComp.eval Row.keyGen
  let ctx ← pubDist
  let rqs ← ProbComp.eval (rowQueryPrefixLoop Row sk ek (fun k => chooseRow k ek ctx) d le_rfl)
  ProbComp.eval (D_row ek ctx rqs)

/-- Advantage of `D_row` between two adaptive row-query streams in `RowSelector.oracleQueryGame`. -/
@[expose] noncomputable def RowSelector.oracleQueryAdvantage {d' Q p B d : ℕ}
    (Row : RowSelector d' Q p B) {PubCtx : Type} (pubDist : PMF PubCtx)
    (chooseRow₀ chooseRow₁ :
      (k : Fin d) → Row.EvalKey → PubCtx → (Fin k.val → Row.Query) → Fin B × Fin d')
    (D_row : Row.EvalKey → PubCtx → (Fin d → Row.Query) → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (Row.oracleQueryGame pubDist chooseRow₀ D_row)
    (Row.oracleQueryGame pubDist chooseRow₁ D_row)

/-- Setup hybrid of the adaptive `EpochPIR[Col, Row]` game: with `useRealSetup` the packed secret
ciphertext and the expansion keys come from `ctAndKskSamp` under `Row.rlweSecret sk`; otherwise both
are replaced by uniform values (`CoeffExpansion.uniformLaw`), while the strategy keeps
`Row.query sk ek` access under the same `sk`. -/
@[expose] noncomputable def epochPIRSetupGame {m m' Q p B m_col q ℓ : ℕ} [NeZero Q] [NeZero q]
    (Row : RowSelector (2 ^ m') Q p B)
    (ctAndKskSamp : Negacyclic (ZMod Q) (2 ^ m') → Negacyclic (ZMod q) (2 ^ m) →
      ProbComp (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ))
    (secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod q)) (Δ : ZMod q) (useRealSetup : Bool)
    (strat : EpochPIRAdaptiveStrategy Row m ℓ m_col q)
    (D : EpochPIRSetup Row.EvalKey m m' Q m_col (2 ^ m) q ℓ →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) : Game := do
  let (sk, ek) ← ProbComp.eval Row.keyGen
  let s ← secretLaw
  let (ct_s, ksks) ← if useRealSetup then
      ProbComp.eval (ctAndKskSamp (Row.rlweSecret sk) s)
    else
      uniformLaw m m' Q ℓ
  let A ← PMF.uniformOfFintype (Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q))
  let E ← errorLaw
  let tr ← ProbComp.eval (adaptivePrefixLoop Δ
    (fun k pref => (strat.choose k ⟨ek, ksks, ct_s, A⟩ pref).2)
    (fun k pref => Row.query sk ek (strat.choose k ⟨ek, ksks, ct_s, A⟩ pref).1) (2 ^ m) le_rfl
    (fun j r => (A *ᵥ epochSecret s j) r + E r j))
  ProbComp.eval (D ⟨ek, ksks, ct_s, A⟩ tr)

/-- Rank-`1` `ModuleLWE` distinguisher for the composed adaptive `EpochPIR[Col, Row]` reduction:
it samples the row-selector keys and a uniform setup, runs `strat` on the sample, and hands the
transcript to `D`. -/
@[expose] noncomputable def epochPIRComposeLWEDist {m m' Q p B m_col q ℓ : ℕ} [NeZero Q]
    (Row : RowSelector (2 ^ m') Q p B) (Δ : ZMod q)
    (strat : EpochPIRAdaptiveStrategy Row m ℓ m_col q)
    (D : EpochPIRSetup Row.EvalKey m m' Q m_col (2 ^ m) q ℓ →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) :
    Matrix (Fin m_col) (Fin 1) (Fin (2 ^ m) → ZMod q) →
      (Fin m_col → Fin (2 ^ m) → ZMod q) → ProbComp Bool := fun A_mlwe B_mat => do
  let A := rankOneMatEquiv m_col (2 ^ m) q A_mlwe
  let (sk, ek) ← Row.keyGen
  let (ct_s, ksks) ← sampleUniformLaw m m' Q ℓ
  let tr ← adaptivePrefixLoop Δ (fun k pref => (strat.choose k ⟨ek, ksks, ct_s, A⟩ pref).2)
    (fun k pref => Row.query sk ek (strat.choose k ⟨ek, ksks, ct_s, A⟩ pref).1) (2 ^ m) le_rfl
    (fun j r => B_mat r j)
  D ⟨ek, ksks, ct_s, A⟩ tr

/-- Public context of the row-selector reduction: uniform expansion keys, packed ciphertext, and
SimplePIR matrix, plus uniform column queries. -/
structure EpochPIRPubCtx (m m' Q m_col d q ℓ : ℕ) where
  /-- Expansion keys `ksks`. -/
  ksks : ExpandKey m m' Q ℓ
  /-- Packed secret ciphertext `ct_s`. -/
  ctS : Ciphertext (2 ^ m') Q
  /-- SimplePIR matrix `A`. -/
  A : Matrix (Fin m_col) (Fin d) (ZMod q)
  /-- Uniform column queries. -/
  cols : Fin d → Fin m_col → ZMod q

/-- Law of the public context `EpochPIRPubCtx`: all components independent and uniform. -/
@[expose] noncomputable def epochPIRPubDist (m m' Q m_col d q ℓ : ℕ) [NeZero Q] [NeZero q] :
    PMF (EpochPIRPubCtx m m' Q m_col d q ℓ) := do
  let kc ← uniformLaw m m' Q ℓ
  let A ← PMF.uniformOfFintype (Matrix (Fin m_col) (Fin d) (ZMod q))
  let cs ← PMF.uniformOfFintype (Fin d → Fin m_col → ZMod q)
  return ⟨kc.2, kc.1, A, cs⟩

/-- Row strategy of the row-selector reduction: `strat` run on the public context, with the
context's column queries in place of the real ones. -/
@[expose] def epochPIRComposeChooseRow {m m' Q p B m_col q ℓ : ℕ}
    (Row : RowSelector (2 ^ m') Q p B) (strat : EpochPIRAdaptiveStrategy Row m ℓ m_col q)
    (k : Fin (2 ^ m)) (ek : Row.EvalKey) (ctx : EpochPIRPubCtx m m' Q m_col (2 ^ m) q ℓ)
    (prev : Fin k.val → Row.Query) : Fin B × Fin (2 ^ m') :=
  (strat.choose k ⟨ek, ctx.ksks, ctx.ctS, ctx.A⟩
    (fun i => (ctx.cols (Fin.castLT i (lt_trans i.isLt k.isLt)), prev i))).1

/-- Row-selector distinguisher of the row-selector reduction: `D` run on the public context and
the row queries paired with the context's column queries. -/
@[expose] def epochPIRComposeRowDist {m m' Q p B m_col q ℓ : ℕ}
    (Row : RowSelector (2 ^ m') Q p B)
    (D : EpochPIRSetup Row.EvalKey m m' Q m_col (2 ^ m) q ℓ →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool)
    (ek : Row.EvalKey) (ctx : EpochPIRPubCtx m m' Q m_col (2 ^ m) q ℓ)
    (rqs : Fin (2 ^ m) → Row.Query) : ProbComp Bool :=
  D ⟨ek, ctx.ksks, ctx.ctS, ctx.A⟩ (fun i => (ctx.cols i, rqs i))

/-- Column-carrying version of `rowQueryPrefixLoop` used to match the idealized prefix loop. -/
private noncomputable def rowQueryColLoop {d' Q p B m_col q d : ℕ}
    (Row : RowSelector d' Q p B) (sk : Row.SecretKey) (ek : Row.EvalKey)
    (chooseRow : (k : Fin d) → (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin B × Fin d') :
    ∀ (t : ℕ), t ≤ d → (Fin t → Fin m_col → ZMod q) → ProbComp (Fin t → Row.Query)
  | 0, _ => fun _ => return Fin.elim0
  | t + 1, ht => fun cs => do
      let rqs ← rowQueryColLoop Row sk ek chooseRow t (Nat.le_of_succ_le ht) (Fin.init cs)
      let rq ← Row.query sk ek (chooseRow ⟨t, ht⟩ fun i => (Fin.init cs i, rqs i))
      return Fin.snoc rqs rq

private theorem rowQueryColLoop_eq_prefixLoop {d' Q p B m_col q d : ℕ}
    (Row : RowSelector d' Q p B) (sk : Row.SecretKey) (ek : Row.EvalKey)
    (chooseRow : (k : Fin d) → (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin B × Fin d')
    (cs : Fin d → Fin m_col → ZMod q) :
    ∀ (t : ℕ) (ht : t ≤ d),
      rowQueryColLoop Row sk ek chooseRow t ht (fun i => cs (Fin.castLE ht i)) =
        rowQueryPrefixLoop Row sk ek (fun k prev =>
          chooseRow k fun i => (cs (Fin.castLT i (lt_trans i.isLt k.isLt)), prev i)) t ht
  | 0, _ => rfl
  | t + 1, ht => by
      simp only [rowQueryColLoop, rowQueryPrefixLoop]
      rw [show Fin.init (fun i : Fin (t + 1) => cs (Fin.castLE ht i)) =
          fun i : Fin t => cs (Fin.castLE (Nat.le_of_succ_le ht) i) from rfl,
        rowQueryColLoop_eq_prefixLoop Row sk ek chooseRow cs t (Nat.le_of_succ_le ht)]
      rfl

private theorem eval_idealPrefixLoop_eq_rowQueryColLoop {d' Q p B m_col q d : ℕ} [NeZero q]
    (Row : RowSelector d' Q p B) (sk : Row.SecretKey) (ek : Row.EvalKey)
    (chooseRow : (k : Fin d) → (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin B × Fin d') :
    ∀ (t : ℕ) (ht : t ≤ d),
      ProbComp.eval (idealPrefixLoop (m := m_col)
        (fun k pref => Row.query sk ek (chooseRow k pref)) t ht) =
      (PMF.uniformOfFintype (Fin t → Fin m_col → ZMod q)).bind fun cs =>
        (ProbComp.eval (rowQueryColLoop Row sk ek chooseRow t ht cs)).map
          fun rqs i => (cs i, rqs i)
  | 0, _ => by
      ext x
      obtain rfl : x = Fin.elim0 := Subsingleton.elim _ _
      simp [idealPrefixLoop, rowQueryColLoop, PMF.map, PMF.pure_bind,
        Subsingleton.elim _ (Fin.elim0 : Fin 0 → _)]
  | t + 1, ht => by
      have ih := eval_idealPrefixLoop_eq_rowQueryColLoop Row sk ek chooseRow t
        (Nat.le_of_succ_le ht)
      rw [bind_uniform_fin_succ]
      simp only [idealPrefixLoop, rowQueryColLoop, ProbComp.eval_bind, ProbComp.eval_pure,
        Fin.init_snoc, ih, PMF.bind_bind, PMF.map_bind, ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun cs0 => ?_)
      simp only [PMF.bind_map, Function.comp_def, PMF.pure_map]
      pmf_swap
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_castSucc]

/-- Against uniform column offsets, the adaptive prefix loop with `Row.query` messages is uniform
column queries followed by `rowQueryPrefixLoop`. -/
private theorem eval_uniformCols_adaptivePrefixLoop {d' Q p B m_col q d : ℕ} [NeZero q]
    (Row : RowSelector d' Q p B) (sk : Row.SecretKey) (ek : Row.EvalKey) (Δ : ZMod q)
    (stepJ : (k : Fin d) → (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin m_col)
    (chooseRow : (k : Fin d) → (Fin k.val → (Fin m_col → ZMod q) × Row.Query) → Fin B × Fin d')
    {γ : Type} (K : (Fin d → (Fin m_col → ZMod q) × Row.Query) → PMF γ) :
    ((PMF.uniformOfFintype (Fin m_col → Fin d → ZMod q)).bind fun B_mat =>
      (ProbComp.eval (adaptivePrefixLoop Δ stepJ (fun k pref => Row.query sk ek (chooseRow k pref))
        d le_rfl fun j r => B_mat r j)).bind K) =
    (PMF.uniformOfFintype (Fin d → Fin m_col → ZMod q)).bind fun cs =>
      (ProbComp.eval (rowQueryPrefixLoop Row sk ek (fun k prev =>
        chooseRow k fun i => (cs (Fin.castLT i (lt_trans i.isLt k.isLt)), prev i)) d le_rfl)).bind
          fun rqs => K fun i => (cs i, rqs i) := by
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_bijective
    (Equiv.piComm fun (_ : Fin m_col) (_ : Fin d) => ZMod q).bijective
    (k := fun cs => (ProbComp.eval (adaptivePrefixLoop Δ stepJ
      (fun k pref => Row.query sk ek (chooseRow k pref)) d le_rfl cs)).bind K)
    (k' := fun B_mat => (ProbComp.eval (adaptivePrefixLoop Δ stepJ
      (fun k pref => Row.query sk ek (chooseRow k pref)) d le_rfl fun j r => B_mat r j)).bind K)
    fun _ => rfl,
    ← PMF.bind_bind, eval_adaptivePrefixLoop_uniform, eval_idealPrefixLoop_eq_rowQueryColLoop,
    PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun cs => ?_)
  rw [PMF.bind_map]
  exact congrArg (fun x => (ProbComp.eval x).bind fun rqs => K fun i => (cs i, rqs i))
    (rowQueryColLoop_eq_prefixLoop Row sk ek chooseRow cs d le_rfl)

private theorem epochPIRSetupGame_false_eq_moduleLWE {m m' Q p B m_col q ℓ : ℕ}
    [NeZero Q] [NeZero q] (Row : RowSelector (2 ^ m') Q p B)
    (ctAndKskSamp : Negacyclic (ZMod Q) (2 ^ m') → Negacyclic (ZMod q) (2 ^ m) →
      ProbComp (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ))
    {secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m))} (hrev : NegacyclicRevInvariant secretLaw)
    (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod q)) (Δ : ZMod q)
    (strat : EpochPIRAdaptiveStrategy Row m ℓ m_col q)
    (D : EpochPIRSetup Row.EvalKey m m' Q m_col (2 ^ m) q ℓ →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) :
    epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ false strat D =
      ModuleLWE.realGame (secretLaw.map fun s _ => s.coeffs) errorLaw
        (epochPIRComposeLWEDist Row Δ strat D) := by
  rw [map_coeffs_eq_map_negacyclicRev hrev]
  unfold epochPIRSetupGame ModuleLWE.realGame
  simp only [Bool.false_eq_true, ↓reduceIte, ModuleLWE.eval_realExperiment, epochPIRComposeLWEDist,
    eval_sampleUniformLaw, pmf_norm]
  pmf_swap with s E
  pmf_hoist (PMF.uniformOfFintype (Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q)))
  relabel_uniform ← rankOneMatEquiv m_col (2 ^ m) q with A_mlwe
  pmf_swap with r kc
  have hB : (fun j r => (rankOneMatEquiv m_col (2 ^ m) q A_mlwe *ᵥ epochSecret s j) r + E r j) =
      fun j r => ModuleLWE.sample A_mlwe (fun _ => (negacyclicRev s.coeffs).coeffs) E r j := by
    funext j r
    exact congrFun (congrFun (offsets_eq_moduleLWE_sample A_mlwe s E) r) j
  rw [hB]

private theorem rowOracleQueryGame_eq_moduleLWE_random {m m' Q p B m_col q ℓ : ℕ}
    [NeZero Q] [NeZero q] (Row : RowSelector (2 ^ m') Q p B) (Δ : ZMod q)
    (strat : EpochPIRAdaptiveStrategy Row m ℓ m_col q)
    (D : EpochPIRSetup Row.EvalKey m m' Q m_col (2 ^ m) q ℓ →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) :
    Row.oracleQueryGame (epochPIRPubDist m m' Q m_col (2 ^ m) q ℓ)
        (epochPIRComposeChooseRow Row strat) (epochPIRComposeRowDist Row D) =
      ModuleLWE.randomGame (epochPIRComposeLWEDist Row Δ strat D) := by
  unfold RowSelector.oracleQueryGame ModuleLWE.randomGame epochPIRPubDist
  simp only [ModuleLWE.eval_randomExperiment, epochPIRComposeLWEDist, eval_sampleUniformLaw,
    pmf_norm]
  pmf_hoist (PMF.uniformOfFintype (Matrix (Fin m_col) (Fin (2 ^ m)) (ZMod q)))
  relabel_uniform ← rankOneMatEquiv m_col (2 ^ m) q with A_mlwe
  pmf_swap with r kc
  simp only [eval_uniformCols_adaptivePrefixLoop]
  rfl

/-- Concrete 3-hybrid game-hop advantage bound for adaptive `EpochPIR[Col, Row]` strategies (a
step without efficiency certificates, see #5293): the advantage of `D` between two deterministic
adaptive strategies is at most the row-selector oracle advantage of `epochPIRComposeChooseRow` and
`epochPIRComposeRowDist`, two rank-`1` `ModuleLWE.advantage` terms of `epochPIRComposeLWEDist`,
and the two setup-hybrid gaps of `epochPIRSetupGame`. -/
theorem epochPIR_compose_adaptive_advantage_le
    {m m' Q p B m_col q ℓ : ℕ} [NeZero Q] [NeZero q] (Row : RowSelector (2 ^ m') Q p B)
    (ctAndKskSamp : Negacyclic (ZMod Q) (2 ^ m') → Negacyclic (ZMod q) (2 ^ m) →
      ProbComp (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ))
    {secretLaw : PMF (Negacyclic (ZMod q) (2 ^ m))} (hrev : NegacyclicRevInvariant secretLaw)
    (errorLaw : PMF (Fin m_col → Fin (2 ^ m) → ZMod q)) (Δ : ZMod q)
    (strat₀ strat₁ : EpochPIRAdaptiveStrategy Row m ℓ m_col q)
    (D : EpochPIRSetup Row.EvalKey m m' Q m_col (2 ^ m) q ℓ →
      (Fin (2 ^ m) → (Fin m_col → ZMod q) × Row.Query) → ProbComp Bool) :
    Game.advantage
        (epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ true strat₀ D)
        (epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ true strat₁ D) ≤
      Row.oracleQueryAdvantage (epochPIRPubDist m m' Q m_col (2 ^ m) q ℓ)
          (epochPIRComposeChooseRow Row strat₀) (epochPIRComposeChooseRow Row strat₁)
          (epochPIRComposeRowDist Row D) +
        (ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
            (epochPIRComposeLWEDist Row Δ strat₀ D) +
          ModuleLWE.advantage (secretLaw.map fun s _ => s.coeffs) errorLaw
            (epochPIRComposeLWEDist Row Δ strat₁ D)) +
        (Game.advantage
            (epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ true strat₀ D)
            (epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ false strat₀ D) +
          Game.advantage
            (epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ false strat₁ D)
            (epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ true strat₁ D)) := by
  let pubDist := epochPIRPubDist m m' Q m_col (2 ^ m) q ℓ
  let H1 := epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ false strat₀ D
  let H2 := Row.oracleQueryGame pubDist (epochPIRComposeChooseRow Row strat₀)
    (epochPIRComposeRowDist Row D)
  let H3 := Row.oracleQueryGame pubDist (epochPIRComposeChooseRow Row strat₁)
    (epochPIRComposeRowDist Row D)
  let H4 := epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ false strat₁ D
  let secCoeff := secretLaw.map fun s : Negacyclic (ZMod q) (2 ^ m) => fun _ : Fin 1 => s.coeffs
  have h01 : Game.advantage
      (epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ true strat₀ D) H1 ≤
      Game.advantage
        (epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ true strat₀ D) H1 := le_rfl
  have h12 : H1.advantage H2 ≤
      ModuleLWE.advantage secCoeff errorLaw (epochPIRComposeLWEDist Row Δ strat₀ D) := by
    dsimp only [H1, H2, pubDist]
    rw [epochPIRSetupGame_false_eq_moduleLWE Row ctAndKskSamp hrev,
      rowOracleQueryGame_eq_moduleLWE_random Row Δ strat₀ D]
    rfl
  have h43 : H4.advantage H3 ≤
      ModuleLWE.advantage secCoeff errorLaw (epochPIRComposeLWEDist Row Δ strat₁ D) := by
    dsimp only [H3, H4, pubDist]
    rw [epochPIRSetupGame_false_eq_moduleLWE Row ctAndKskSamp hrev,
      rowOracleQueryGame_eq_moduleLWE_random Row Δ strat₁ D]
    rfl
  have h23 : H2.advantage H3 ≤
      Row.oracleQueryAdvantage pubDist (epochPIRComposeChooseRow Row strat₀)
        (epochPIRComposeChooseRow Row strat₁) (epochPIRComposeRowDist Row D) := le_rfl
  have h45 : H4.advantage
      (epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ true strat₁ D) ≤
      Game.advantage H4
        (epochPIRSetupGame Row ctAndKskSamp secretLaw errorLaw Δ true strat₁ D) := le_rfl
  game_trans [H1, H2, H3, H4] using [h01, h12, h23, h43, h45]

end Cslib.Crypto.Protocols.PIR.Computational
