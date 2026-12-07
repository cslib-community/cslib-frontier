/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.TwoStageControl
public import CslibFrontier.Crypto.Primitives.Garbling.Adaptive
public import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Reduction
public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Reduction
public import CslibFrontier.Crypto.Primitives.Garbling.OutputSimulatable
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Reduction

/-!
# Conditional concrete garbling transfers and query-count certificates

This module packages fixed-parameter garbling reductions into conditional resource-indexed
transfer steps (`…_of_reduction_le`) over `Game.IndistinguishableWithin` and `Game.SuccWithin`,
finite-control asymptotic recovery (`prvIndSecure_of_prvSimWithinControl`) from
`CslibFrontier.Crypto.Game.TwoStageControl`, adapted reduction query-count certificates
(alongside `CCR.IsTweakUnique.isQueryBounded` in
`CslibFrontier.Crypto.Primitives.Garbling.CircularCorrelationRobust`), and the concrete
authenticity refutation `PointPermute.not_autWithin_flipForger`.

Every `…_of_reduction_le` theorem here is a **conditional reduction step** parameterized by a
caller-supplied source resource predicate (`WithinSrc`, `WithinPRF`, or `WithinCCR`), **not** a
standalone concrete security endpoint of [BellareHoangRogaway2012], [BellareHoangRogaway2012b], or
[ZahurRosulekEvans2015] (`#4088`, `#5285`, `#11047`):

* No theorem here constructs a finite-control or description-size certificate for `PointPermute`,
  `HalfGates`, or `FreeXOR` reductions (`#5285`). Computational instantiations must supply a
  non-uniformity-blocking resource class (such as `TwoStageControlWithin` or explicit
  description-size caps) rather than unbounded-time query-only bounds.
* Query-count certificates (`HalfGates.isQueryBounded_adapt_prvSimReduction`,
  `FreeXOR.isQueryBounded_adapt_prvSimReduction_of_gateCap`,
  `FreeXOR.isQueryBounded_adapt_prvSimReduction`) certify oracle query counts unconditionally.

## Main results

* `Cslib.Crypto.Garbling.prvIndWithin_of_prvSimWithin_of_reduction_le`,
  `Cslib.Crypto.Garbling.prvSimWithin_of_prvIndWithin_of_reduction_le`,
  `Cslib.Crypto.Garbling.obvIndWithin_of_obvSimWithin_of_reduction_le`,
  `Cslib.Crypto.Garbling.obvSimWithin_of_obvIndWithin_of_reduction_le`,
  `Cslib.Crypto.Garbling.prvSimWithin_of_prv1Within_of_reduction_le`,
  `Cslib.Crypto.Garbling.prvIndWithin_of_prv1Within_of_reduction_le`: conditional BHR12 and
  adaptive `prv1` transfer steps.
* `Cslib.Crypto.Garbling.prvIndSecure_of_prvSimWithinControl`: asymptotic `Scheme.PrvIndSecure`
  recovery from `TwoStageControlWithin`-indexed `prv.sim` security.
* `Cslib.Crypto.Garbling.HalfGates.isQueryBounded_adapt_prvSimReduction`,
  `Cslib.Crypto.Garbling.FreeXOR.isQueryBounded_adapt_prvSimReduction_of_gateCap`,
  `Cslib.Crypto.Garbling.FreeXOR.isQueryBounded_adapt_prvSimReduction`: concrete query-count
  certificates for adapted reductions.
* `Cslib.Crypto.Garbling.PointPermute.prvSimWithin_of_reduction_le`,
  `Cslib.Crypto.Garbling.PointPermute.prvIndWithin_of_reduction_le`,
  `Cslib.Crypto.Garbling.HalfGates.prvSimWithin_of_reduction_le`,
  `Cslib.Crypto.Garbling.FreeXOR.prvSimWithin_of_reduction_le`: conditional scheme transfer steps.
* `Cslib.Crypto.Garbling.PointPermute.not_autWithin_flipForger`: concrete authenticity refutation.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Adaptively Secure Garbling with Applications to
  One-Time Programs and Secure Outsourcing*][BellareHoangRogaway2012b]
* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
-/

public section

namespace Cslib.Crypto.Garbling

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ## Conditional BHR12 and adaptive transfer steps -/

section FoundationsConcrete

variable {Fn Λ σ ρ : Type}

/-- Conditional concrete transfer step after [BellareHoangRogaway2012] Proposition 2(1)
(`prv.sim → prv.ind`, not the cited security theorem; tracking issues #4088, #5285, #11047):
given concrete `prv.sim` security against `S` under `WithinSrc` and a reduction-admission premise
`hwithin` mapping target `A` into `prvIndToSim G Φ ∘ A`, `G` achieves concrete `prv.ind` security
with advantage `2 * ε k (mapRes k r)`. Computational instantiations of `WithinSrc` / `WithinTgt`
must enforce description-size bounds (#5285). -/
theorem prvIndWithin_of_prvSimWithin_of_reduction_le [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} (hCompat : Φ.Compatible G) (S : ℕ → PrvSimulator Λ)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → PrvSimAdversary Fn (IndToSimState Fn σ)) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvIndAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hsim : Game.IndistinguishableWithin
      (prvSimGame G Φ S false) (prvSimGame G Φ S true) WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, WithinTgt k r A →
      WithinSrc k (mapRes k r) fun j => prvIndToSim G Φ (A j)) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) true))
      WithinTgt (fun k r => 2 * ε k (mapRes k r)) := by
  intro k r A hA
  change prvIndAdvantage G Φ k (A k) ≤ 2 * ε k (mapRes k r)
  rw [prvIndAdvantage_eq_two_mul_prvSimAdvantage_prvIndToSim G Φ hCompat k (S k) (A k)]
  exact mul_le_mul_of_nonneg_left (hsim k (mapRes k r) _ (hwithin k r A hA)) zero_le

/-- Finite-control asymptotic recovery for [BellareHoangRogaway2012] Proposition 2(1): if `G` has
concrete `prv.sim` security over `TwoStageControlWithin` with error negligible on every
polynomial `TwoStageControlBudget` schedule, and `G` and `Φ.phi` are efficient, then `G`
achieves asymptotic `Scheme.PrvIndSecure`. -/
theorem prvIndSecure_of_prvSimWithinControl [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    (hCompat : Φ.Compatible G) (heff : G.IsEfficient encFn)
    (hphi : ComputableInPolyTime Φ.phi encFn encΛ) (S : ℕ → PrvSimulator Λ)
    {ε : ℕ → TwoStageControlBudget → ℝ≥0}
    (hsim : ∀ {τ : Type} (encτ : τ ↪ List Bool),
      Game.IndistinguishableWithin
        (prvSimGame G Φ S false) (prvSimGame G Φ S true)
        (TwoStageControlWithin encUnit (encQuery Fn encFn) (encSilentOption encPrvView)
          encBool encτ)
        ε)
    (hneg : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      Negligible fun k => ε k (budget k)) :
    G.PrvIndSecure Φ encFn := by
  intro τ encτ A hA
  have hnegSim : Negligible fun k => prvSimAdvantage G Φ k (S k) (prvIndToSim G Φ (A k)) :=
    twoStage_indistinguishable_of_controlWithin
      (hsim (encIndToSimState Fn τ encFn encτ)) hneg _ (isPPT_prvIndToSim heff hphi hA)
  rw [show (fun k => prvIndAdvantage G Φ k (A k)) =
      fun k => ((2 : ℕ) : ℝ≥0) * prvSimAdvantage G Φ k (S k) (prvIndToSim G Φ (A k)) from
    funext fun k => by
      rw [Nat.cast_ofNat]
      exact prvIndAdvantage_eq_two_mul_prvSimAdvantage_prvIndToSim G Φ hCompat k (S k) (A k)]
  exact hnegSim.polynomiallyBounded_mul (.const 2)

/-- Conditional concrete transfer step after [BellareHoangRogaway2012] Proposition 2(2)
(`prv.ind → prv.sim`, not the cited security theorem; tracking issues #4088, #5285, #11047):
given an `ev`-inverter `M`, concrete `prv.ind` security under `WithinSrc`, and reduction admission
`hwithin` mapping `B` into `prvSimToInd G Φ M ∘ B`, `G` achieves concrete `prv.sim` security
against `prvSimFromInverter G · M` with bound `ε k (mapRes k r)`. Computational instantiations of
`WithinSrc` / `WithinTgt` must enforce description-size bounds (#5285). -/
theorem prvSimWithin_of_prvIndWithin_of_reduction_le [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} (hCompat : Φ.Compatible G) {M : Λ → List Bool → Query Fn}
    (hInv : Φ.IsEvInverter G M)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → PrvIndAdversary Fn σ) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinSrc k (mapRes k r) fun j => prvSimToInd G Φ M (B j)) :
    Game.IndistinguishableWithin
      (prvSimGame G Φ (fun k => prvSimFromInverter G k M) false)
      (prvSimGame G Φ (fun k => prvSimFromInverter G k M) true)
      WithinTgt (fun k r => ε k (mapRes k r)) := by
  intro k r B hB
  change prvSimAdvantage G Φ k (prvSimFromInverter G k M) (B k) ≤ ε k (mapRes k r)
  rw [prvSimAdvantage_prvSimFromInverter_eq G Φ hCompat hInv k (B k)]
  exact hind k (mapRes k r) _ (hwithin k r B hB)

/-- Conditional concrete transfer step after [BellareHoangRogaway2012] Proposition 3(1)
(`obv.sim → obv.ind` with loss `2`, not the cited security theorem; tracking issues #4088, #5285,
#11047). Computational instantiations must enforce description-size bounds (#5285). -/
theorem obvIndWithin_of_obvSimWithin_of_reduction_le [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} (hCompat : Φ.Compatible G) (S : ℕ → ObvSimulator Λ)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → ObvSimAdversary Fn (IndToSimState Fn σ)) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → ObvIndAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hsim : Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (obvSimExperiment G Φ k (S k) (B k) false))
      (fun B k => ProbComp.eval (obvSimExperiment G Φ k (S k) (B k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, WithinTgt k r A →
      WithinSrc k (mapRes k r) fun j => obvIndToSim G Φ (A j)) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (obvIndExperiment G Φ k (A k) false))
      (fun A k => ProbComp.eval (obvIndExperiment G Φ k (A k) true))
      WithinTgt (fun k r => 2 * ε k (mapRes k r)) := by
  intro k r A hA
  change obvIndAdvantage G Φ k (A k) ≤ 2 * ε k (mapRes k r)
  rw [obvIndAdvantage_eq_two_mul_obvSimAdvantage_obvIndToSim G Φ hCompat k (S k) (A k)]
  exact mul_le_mul_of_nonneg_left (hsim k (mapRes k r) _ (hwithin k r A hA)) zero_le

/-- Conditional concrete transfer step after [BellareHoangRogaway2012] Proposition 3(2)
(`obv.ind → obv.sim` via inverter `M` with loss `1`, not the cited security theorem; tracking
issues #4088, #5285, #11047). Computational instantiations must enforce description-size bounds
(#5285). -/
theorem obvSimWithin_of_obvIndWithin_of_reduction_le [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} (hCompat : Φ.Compatible G) {M : Λ → Fn}
    (hInv : Φ.IsInverter M)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes → (ℕ → ObvIndAdversary Fn σ) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → ObvSimAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hind : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (obvIndExperiment G Φ k (A k) false))
      (fun A k => ProbComp.eval (obvIndExperiment G Φ k (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinSrc k (mapRes k r) fun j => obvSimToInd G Φ M (B j)) :
    Game.IndistinguishableWithin
      (fun B k => ProbComp.eval (obvSimExperiment G Φ k (obvSimFromInverter G k M) (B k) false))
      (fun B k => ProbComp.eval (obvSimExperiment G Φ k (obvSimFromInverter G k M) (B k) true))
      WithinTgt (fun k r => ε k (mapRes k r)) := by
  intro k r B hB
  change obvSimAdvantage G Φ k (obvSimFromInverter G k M) (B k) ≤ ε k (mapRes k r)
  rw [obvSimAdvantage_obvSimFromInverter_eq G Φ hCompat hInv k (B k)]
  exact hind k (mapRes k r) _ (hwithin k r B hB)

/-- Conditional concrete transfer step (`prv1 → prv.sim`, not the cited Theorem/security endpoint
of [BellareHoangRogaway2012b]; tracking issues #4088, #5285, #11047): given concrete adaptive
`prv1` security against `S`, non-adaptive `prvSimToPrv1` reduction admission `hwithin` yields
concrete `prv.sim` security against `prv1SimulatorToPrv ∘ S`. Computational instantiations must
enforce description-size bounds (#5285). -/
theorem prvSimWithin_of_prv1Within_of_reduction_le {G : Scheme Fn} {Φ : SideInfo Fn Λ}
    (S : ℕ → Prv1Simulator Λ ρ) {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes →
      (ℕ → Prv1Adversary Fn (List Bool × σ) (PrvSimToPrv1State σ)) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hprv1 : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prv1Experiment G Φ k (S k) (A k) false))
      (fun A k => ProbComp.eval (prv1Experiment G Φ k (S k) (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r B, WithinTgt k r B → WithinSrc k (mapRes k r) fun j => prvSimToPrv1 (B j)) :
    Game.IndistinguishableWithin
      (prvSimGame G Φ (fun k => prv1SimulatorToPrv (S k)) false)
      (prvSimGame G Φ (fun k => prv1SimulatorToPrv (S k)) true)
      WithinTgt (fun k r => ε k (mapRes k r)) := by
  intro k r B hB
  change prvSimAdvantage G Φ k (prv1SimulatorToPrv (S k)) (B k) ≤ ε k (mapRes k r)
  rw [prvSimAdvantage_prv1SimulatorToPrv_eq G Φ k (S k) (B k)]
  exact hprv1 k (mapRes k r) _ (hwithin k r B hB)

/-- Conditional concrete transfer step (`prv1 → prv.ind` with loss `2`, not the cited security
endpoint of [BellareHoangRogaway2012b]; tracking issues #4088, #5285, #11047). Computational
instantiations must enforce description-size bounds (#5285). -/
theorem prvIndWithin_of_prv1Within_of_reduction_le [DecidableEq Λ]
    {G : Scheme Fn} {Φ : SideInfo Fn Λ} (hCompat : Φ.Compatible G) (S : ℕ → Prv1Simulator Λ ρ)
    {SourceRes TargetRes : Type*}
    {WithinSrc : ℕ → SourceRes →
      (ℕ → Prv1Adversary Fn (List Bool × IndToSimState Fn σ)
        (PrvSimToPrv1State (IndToSimState Fn σ))) → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvIndAdversary Fn σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hprv1 : Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prv1Experiment G Φ k (S k) (A k) false))
      (fun A k => ProbComp.eval (prv1Experiment G Φ k (S k) (A k) true))
      WithinSrc ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hwithin : ∀ k r A, WithinTgt k r A →
      WithinSrc k (mapRes k r) fun j => prvSimToPrv1 (prvIndToSim G Φ (A j))) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) false))
      (fun A k => ProbComp.eval (prvIndExperiment G Φ k (A k) true))
      WithinTgt (fun k r => 2 * ε k (mapRes k r)) := by
  intro k r A hA
  change prvIndAdvantage G Φ k (A k) ≤ 2 * ε k (mapRes k r)
  rw [prvIndAdvantage_eq_two_mul_prv1Advantage G Φ hCompat k (S k) (A k)]
  have hk : prv1Advantage G Φ k (S k) (prvSimToPrv1 (prvIndToSim G Φ (A k))) ≤ ε k (mapRes k r) :=
    hprv1 k (mapRes k r) (fun j => prvSimToPrv1 (prvIndToSim G Φ (A j))) (hwithin k r A hA)
  exact mul_le_mul_of_nonneg_left hk zero_le

end FoundationsConcrete

/-! ## Concrete query-count certificates and conditional scheme transfer steps -/

section Instantiations

/-- Conditional concrete transfer step after [BellareHoangRogaway2012] §5 for
`PointPermute.scheme family` (not the cited security theorem; tracking issues #4088, #5285,
#11047): transfers an arbitrary caller-supplied finite label-PRF bound `WithinPRF` along
`PointPermute.prvSimReduction` whenever `WithinTgt` guarantees `n + q ≤ wireCap k r` and
`8 * wireCap k r ≤ 2 ^ k`. Computational instantiations of `WithinPRF` / `WithinTgt` must enforce
description-size bounds (#5285). -/
theorem PointPermute.prvSimWithin_of_reduction_le {σ : Type}
    (family : List Bool → List Bool → List Bool) {SourceRes TargetRes : Type*}
    {WithinPRF : ℕ → SourceRes → OracleDistinguisher → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary ValidCircuit σ) → Prop}
    (wireCap : ℕ → TargetRes → ℕ) {ε : ℕ → SourceRes → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun W k => ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (k + 1)))
        ((labelCodec k).adapt (W k []))))
      (fun W k => ProbComp.eval (PRF.idealExperiment ((labelCodec k).adapt (W k []))))
      WithinPRF ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hbound : ∀ k r B, WithinTgt k r B →
      (∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
        query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ wireCap k r) ∧
      8 * wireCap k r ≤ 2 ^ k)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinPRF k (mapRes k r) (PointPermute.prvSimReduction family B (fun j => wireCap j r))) :
    Game.IndistinguishableWithin
      (prvSimGame (PointPermute.scheme family) phiTopo (PointPermute.simWord family) false)
      (prvSimGame (PointPermute.scheme family) phiTopo (PointPermute.simWord family) true)
      WithinTgt (fun k r => Probability.dyadicSize (wireCap k r) * ε k (mapRes k r)) := by
  intro k r B hB
  obtain ⟨hcap, hk⟩ := hbound k r B hB
  change prvSimAdvantage (PointPermute.scheme family) phiTopo k
    (PointPermute.simWord family k) (B k) ≤
    Probability.dyadicSize (wireCap k r) * ε k (mapRes k r)
  rw [PointPermute.prvSimAdvantage_simWord_eq family B (fun j => wireCap j r) k hcap hk]
  exact mul_le_mul_of_nonneg_left
    (hprf k (mapRes k r) (PointPermute.prvSimReduction family B (fun j => wireCap j r))
      (hwithin k r B hB))
    zero_le

/-- Conditional concrete `prv.ind` transfer step for `PointPermute.scheme family` (not the cited
security theorem of [BellareHoangRogaway2012]; tracking issues #4088, #5285, #11047): transfers an
arbitrary caller-supplied finite label-PRF bound `WithinPRF`, losing a factor
`2 * dyadicSize (wireCap k r)`. Computational instantiations of `WithinPRF` / `WithinTgt` must
enforce description-size bounds (#5285). -/
theorem PointPermute.prvIndWithin_of_reduction_le {σ : Type}
    (family : List Bool → List Bool → List Bool) {SourceRes TargetRes : Type*}
    {WithinPRF : ℕ → SourceRes → OracleDistinguisher → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvIndAdversary ValidCircuit σ) → Prop}
    (wireCap : ℕ → TargetRes → ℕ) {ε : ℕ → SourceRes → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun W k => ProbComp.eval (PRF.realExperiment (PRF.label (PRF.atLevel family (k + 1)))
        ((labelCodec k).adapt (W k []))))
      (fun W k => ProbComp.eval (PRF.idealExperiment ((labelCodec k).adapt (W k []))))
      WithinPRF ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hbound : ∀ k r A, WithinTgt k r A →
      (∀ pair st, (pair, st) ∈ (ProbComp.eval ((A k).choose ())).support →
        (pair.msg₀.input.length = pair.msg₀.fn.val.n →
          pair.msg₀.fn.val.n + pair.msg₀.fn.val.q ≤ wireCap k r) ∧
        (pair.msg₁.input.length = pair.msg₁.fn.val.n →
          pair.msg₁.fn.val.n + pair.msg₁.fn.val.q ≤ wireCap k r)) ∧
      8 * wireCap k r ≤ 2 ^ k)
    (hwithin : ∀ k r A, WithinTgt k r A →
      WithinPRF k (mapRes k r) (PointPermute.prvSimReduction family
        (fun j => prvIndToSim (PointPermute.scheme family) phiTopo (A j))
        (fun j => wireCap j r))) :
    Game.IndistinguishableWithin
      (fun A k => ProbComp.eval
        (prvIndExperiment (PointPermute.scheme family) phiTopo k (A k) false))
      (fun A k => ProbComp.eval
        (prvIndExperiment (PointPermute.scheme family) phiTopo k (A k) true))
      WithinTgt (fun k r => 2 * (Probability.dyadicSize (wireCap k r) * ε k (mapRes k r))) := by
  intro k r A hA
  obtain ⟨hpair, hk⟩ := hbound k r A hA
  have hcap : ∀ query state, (query, state) ∈ (ProbComp.eval
      ((prvIndToSim (PointPermute.scheme family) phiTopo (A k)).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ wireCap k r := by
    intro query state hmem hx
    simp only [prvIndToSim, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨pair, st⟩, hp, c, _, hq⟩
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hq
    obtain ⟨rfl, _⟩ := hq
    split_ifs at hx ⊢
    · cases c
      · exact (hpair pair st hp).1 hx
      · exact (hpair pair st hp).2 hx
    · exact (hpair pair st hp).1 hx
  change prvIndAdvantage (PointPermute.scheme family) phiTopo k (A k) ≤
    2 * (Probability.dyadicSize (wireCap k r) * ε k (mapRes k r))
  rw [prvIndAdvantage_eq_two_mul_prvSimAdvantage_prvIndToSim _ _
    (phiTopo_compatible (PointPermute.scheme_isCircuitScheme family)) k
    (PointPermute.simWord family k) (A k),
    PointPermute.prvSimAdvantage_simWord_eq family
      (fun j => prvIndToSim (PointPermute.scheme family) phiTopo (A j))
      (fun j => wireCap j r) k hcap hk]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (hprf k (mapRes k r)
        (PointPermute.prvSimReduction family
          (fun j => prvIndToSim (PointPermute.scheme family) phiTopo (A j))
          (fun j => wireCap j r))
        (hwithin k r A hA))
      zero_le)
    zero_le

/-- Half-gates adapted CCR reduction makes at most `2 ^ k` queries at level `k`. -/
theorem HalfGates.isQueryBounded_adapt_prvSimReduction {σ : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary XorAndCircuit σ)
    (k : ℕ) :
    ((CCR.codec k).adapt (HalfGates.prvSimReduction hash B k [])).IsQueryBounded (2 ^ k) := by
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    (HalfGates.isTweakUnique_prvSimReduction hash B k).isQueryBounded

/-- Conditional concrete transfer step for `HalfGates.scheme hash` (not the cited Theorem 1
endpoint of [ZahurRosulekEvans2015]; tracking issues #4088, #5285, #11047): transfers a
caller-supplied CCR indistinguishability hypothesis `hccr` restricted to tweak-unique reductions
under `WithinCCR` along `HalfGates.prvSimReduction` whenever `WithinTgt` guarantees
`2 * q ≤ 2 ^ k` on valid queries. Computational instantiations of `WithinCCR` / `WithinTgt` must
enforce description-size bounds (#5285). -/
theorem HalfGates.prvSimWithin_of_reduction_le {σ : Type}
    (hash : List Bool → List Bool → List Bool) {SourceRes TargetRes : Type*}
    {WithinCCR : ℕ → SourceRes → OracleDistinguisher → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary XorAndCircuit σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hccr : Game.IndistinguishableWithin
      (fun W k => ProbComp.eval
        (PRF.realExperiment (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
          ((CCR.codec k).adapt (W k []))))
      (fun W k => ProbComp.eval (PRF.idealExperiment ((CCR.codec k).adapt (W k []))))
      (fun k r W => WithinCCR k r W ∧ CCR.IsTweakUnique ((CCR.codec k).adapt (W k []))) ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hbound : ∀ k r B, WithinTgt k r B →
      ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
        query.input.length = query.fn.circuit.n → 2 * query.fn.circuit.q ≤ 2 ^ k)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinCCR k (mapRes k r) (HalfGates.prvSimReduction hash B)) :
    Game.IndistinguishableWithin
      (prvSimGame (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash))
        (HalfGates.simWord hash) false)
      (prvSimGame (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash))
        (HalfGates.simWord hash) true)
      WithinTgt (fun k r => ε k (mapRes k r)) := by
  intro k r B hB
  change prvSimAdvantage (HalfGates.scheme hash) (SideInfo.circ (HalfGates.scheme hash)) k
    (HalfGates.simWord hash k) (B k) ≤ ε k (mapRes k r)
  rw [HalfGates.prvSimAdvantage_simWord_eq hash B k (hbound k r B hB)]
  exact hccr k (mapRes k r) (HalfGates.prvSimReduction hash B)
    ⟨hwithin k r B hB, HalfGates.isTweakUnique_prvSimReduction hash B k⟩

/-- Free-XOR adapted CCR reduction makes at most `8 * gateCap` queries when valid chosen circuits
satisfy `q ≤ gateCap`. -/
theorem FreeXOR.isQueryBounded_adapt_prvSimReduction_of_gateCap {σ : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (k gateCap : ℕ)
    (hgate : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.q ≤ gateCap) :
    ((CCR.codec k).adapt (FreeXOR.prvSimReduction hash B k [])).IsQueryBounded (8 * gateCap) := by
  refine (CCR.codec k).isCostBounded_adapt (wordCost := fun _ => 1) (fun _ => le_rfl) ?_
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le
    fun State oracle s s' result transcript hmem => ?_
  obtain ⟨q, st, hqmem, hlen⟩ := FreeXOR.exists_of_mem_support_runWith_prvSimReduction hash B k
    oracle hmem
  rw [hlen]
  split_ifs with hguard
  · have hcount : (FreeXOR.phiXor.phi q.fn).free.count false ≤ q.fn.val.q := by
      have hc := List.count_le_length (a := false) (l := (FreeXOR.phiXor.phi q.fn).free)
      simpa [FreeXOR.phiXor] using hc
    have hqle := hgate q st hqmem hguard.1
    omega
  · exact Nat.zero_le _

/-- Free-XOR adapted CCR reduction unconditionally makes at most `2 ^ k` queries at level `k`. -/
theorem FreeXOR.isQueryBounded_adapt_prvSimReduction {σ : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (k : ℕ) :
    ((CCR.codec k).adapt (FreeXOR.prvSimReduction hash B k [])).IsQueryBounded (2 ^ k) := by
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    (FreeXOR.isTweakUnique_prvSimReduction hash B k).isQueryBounded

/-- Conditional concrete transfer step for `FreeXOR.scheme hash` (not a cited Free-XOR security
theorem; tracking issues #4088, #5285, #11047): transfers a caller-supplied CCR
indistinguishability hypothesis `hccr` restricted to tweak-unique reductions under
`WithinCCR` along `FreeXOR.prvSimReduction` whenever `WithinTgt` guarantees `8 * q ≤ 2 ^ k`
on valid queries.
Computational instantiations of `WithinCCR` / `WithinTgt` must enforce description-size bounds
(#5285). -/
theorem FreeXOR.prvSimWithin_of_reduction_le {σ : Type}
    (hash : List Bool → List Bool → List Bool) {SourceRes TargetRes : Type*}
    {WithinCCR : ℕ → SourceRes → OracleDistinguisher → Prop}
    {WithinTgt : ℕ → TargetRes → (ℕ → PrvSimAdversary ValidCircuit σ) → Prop}
    {ε : ℕ → SourceRes → ℝ≥0}
    (hccr : Game.IndistinguishableWithin
      (fun W k => ProbComp.eval
        (PRF.realExperiment (CCR.keyed (CCR.atLevel hash k) CCR.offset CCR.offset)
          ((CCR.codec k).adapt (W k []))))
      (fun W k => ProbComp.eval (PRF.idealExperiment ((CCR.codec k).adapt (W k []))))
      (fun k r W => WithinCCR k r W ∧ CCR.IsTweakUnique ((CCR.codec k).adapt (W k []))) ε)
    (mapRes : ℕ → TargetRes → SourceRes)
    (hbound : ∀ k r B, WithinTgt k r B →
      ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
        query.input.length = query.fn.val.n → 8 * query.fn.val.q ≤ 2 ^ k)
    (hwithin : ∀ k r B, WithinTgt k r B →
      WithinCCR k (mapRes k r) (FreeXOR.prvSimReduction hash B)) :
    Game.IndistinguishableWithin
      (prvSimGame (FreeXOR.scheme hash) FreeXOR.phiXor (FreeXOR.simWord hash) false)
      (prvSimGame (FreeXOR.scheme hash) FreeXOR.phiXor (FreeXOR.simWord hash) true)
      WithinTgt (fun k r => ε k (mapRes k r)) := by
  intro k r B hB
  change prvSimAdvantage (FreeXOR.scheme hash) FreeXOR.phiXor k (FreeXOR.simWord hash k) (B k) ≤
    ε k (mapRes k r)
  rw [FreeXOR.prvSimAdvantage_simWord_eq hash B k (hbound k r B hB)]
  exact hccr k (mapRes k r) (FreeXOR.prvSimReduction hash B)
    ⟨hwithin k r B hB, FreeXOR.isTweakUnique_prvSimReduction hash B k⟩

end Instantiations

/-! ## Concrete witness refutation -/

section Refutations

/-- Built-in concrete non-vacuity for authenticity: `PointPermute.scheme family` breaks concrete
authenticity at every bound `ε k r < 1` whenever `PointPermute.flipForger` is admitted. -/
theorem PointPermute.not_autWithin_flipForger {family : List Bool → List Bool → List Bool}
    {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → AutAdversary ValidCircuit Unit) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {k : ℕ} {r : Resource}
    (hw : Within k r fun _ => PointPermute.flipForger family) (hlt : ε k r < 1) :
    ¬ Game.SuccWithin
        (fun A k => ProbComp.eval (autExperiment (PointPermute.scheme family) k (A k)))
        Within ε := by
  intro haut
  have h1 : autAdvantage (PointPermute.scheme family) k (PointPermute.flipForger family) = 1 :=
    PointPermute.autAdvantage_flipForger family k
  rw [← h1, autAdvantage, Experiment.succProbability] at hlt
  exact not_lt_of_ge (haut k r _ hw) hlt

end Refutations

end Cslib.Crypto.Garbling
