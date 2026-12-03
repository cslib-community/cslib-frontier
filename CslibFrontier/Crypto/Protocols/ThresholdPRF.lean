/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Probability.PMF.Uniform

/-!
# Naor–Pinkas–Reingold Distributed Threshold DDH-PRF Core

This module formalizes the threshold combination, Chaum–Pedersen partial-evaluation robustness and
zero-knowledge transcript simulation, exponent-space Shamir share simulation, and finite-group
random-oracle DDH-PRF reduction for distributed DDH-based pseudorandom functions
`F_k(x) = k • H(x)` (attributed to [NaorPinkasReingold1999]; intermediate building blocks tracked
in `#5829`, `#5739`, `#5293`, not a registered headline in `CslibFrontierResults/`).

Working additively in a `ZMod q`-module `G` (`[Fact q.Prime]`) over `Shamir.Params (ZMod q) Party`
with base element `g : G`:
* `combine params S partials` computes the Lagrange-in-the-exponent reconstruction across `S`,
  summing `Shamir.Polynomial.lagrangeWeightAtZero` scalar multiples (`combine_update_ne`,
  `combine_eq_eval_of_verified_forks`).
* `simShareInExp params L target shareElems` interpolates in the exponent from any `L` of size at
  least `params.threshold` (`[BonehShoup2023]`, Section 22.5.2, Lemma 22.1 / Corollary 22.2,
  pp. 928–929, 977–978, via `Shamir.share_smul_eq_eval_basis_smul_add_sum`), enabling exact `PMF`
  simulation of all verification keys `share_i • g`, partial evaluations `share_i • H(x)`, and
  Chaum–Pedersen transcripts (`eval_map_thresholdView_eq_sim`, `chaumPedersen_simTranscript_eq`).
* `thresholdPRFRealExperiment`, `thresholdPRFIdealExperiment`, `thresholdPRFAdvantage`, and
  `thresholdToDDH` prove a tight `ddhAdvantage + 1 / q` reduction in the finite-group random-oracle
  model against adaptive adversaries seeing corrupt shares `σ : L → ZMod q`, all public
  verification keys `vk : Party → G`, random-oracle queries `H : X → G`, and partial-evaluation
  queries `(i, x)` (`thresholdPRFAdvantage_le_ddhAdvantage_add`).

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdPRF.combine`: Lagrange-in-the-exponent combination across `S`.
* `Cslib.Crypto.Protocols.ThresholdPRF.simShareInExp`: exponent-space share simulator from
  `target : G` and subset elements `shareElems : L → G`.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdView`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdSim`: real and simulated joint `(σ, vk, partials)`
  views across a finite query batch.
* `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdPRFAdversary`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFRealExperiment`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFIdealExperiment`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFAdvantage`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdToDDH`: finite-group ROM threshold DDH-PRF game
  and explicit DDH reduction.

## Main results

* `Cslib.Crypto.Protocols.ThresholdPRF.combine_update_ne`: modifying any single `j ∈ S` in any
  partial-evaluation vector `partials` by `δ ≠ 0` strictly changes `combine params S partials`.
* `Cslib.Crypto.Protocols.ThresholdPRF.combine_eq_eval_of_verified_forks`: accepting
  Chaum–Pedersen forks against `Shamir.share params r k i • g` (`g ≠ 0`) force
  `combine params S partials = k • h`.
* `Cslib.Crypto.Protocols.ThresholdPRF.simShareInExp_eq_share_smul`,
  `Cslib.Crypto.Protocols.ThresholdPRF.simShareInExp_apply_mem`,
  `Cslib.Crypto.Protocols.ThresholdPRF.combine_simShareInExp`: exponent interpolation agrees with
  `Shamir.share • h`, preserves coalition coordinates `L`, and reconstructs `target` over every
  authorized `S`.
* `Cslib.Crypto.Protocols.ThresholdPRF.eval_map_thresholdView_eq_sim`,
  `Cslib.Crypto.Protocols.ThresholdPRF.eval_map_thresholdView_eq_sim_of_le`: exact `PMF`
  simulation of `(U-shares, all vk, all partial evaluations)` from `(L-shares, k • g, k • hs x)`.
* `Cslib.Crypto.Protocols.ThresholdPRF.chaumPedersen_simTranscript_eq`: honest Chaum–Pedersen
  completeness and zero-knowledge transcript matching against simulated `(vk, partial)`.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFAdvantage_le_ddhAdvantage_add`: adaptive ROM
  threshold DDH-PRF advantage is bounded by `ddhAdvantage q g (thresholdToDDH ...) + 1 / q`.

## Scope

* Intermediate formalization (`#5829`, `#5739`, `#5293`) without raw PDF verification of
  [NaorPinkasReingold1999] (cited as bibliographic attribution only; no `CslibFrontierResults/`
  registration).
* `combine_eq_eval_of_verified_forks` takes Chaum–Pedersen rewinding forks as proof inputs rather
  than modeling interactive rewinding or Fiat–Shamir NIZK DLEQ proofs (`#5739`).
* `thresholdPRFAdvantage_le_ddhAdvantage_add` works in a fixed finite prime-order `ZMod q`-module
  (`Cslib.Crypto.ddhAdvantage`) with random-oracle table `H : X → G` and unbounded `ProbOracleComp`
  adversaries rather than asymptotic `PrimeOrderGroupFamily` strict-PPT encodings (`#5293`).
  Proactive resharing / DKG setup and degenerate zero generators (`g = 0`) are excluded where
  explicitly hypothesized.
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdPRF

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal

section Combination

variable {q : ℕ} {Party G : Type*} [Fact q.Prime] [Fintype Party]
  [AddCommGroup G] [Module (ZMod q) G]

/-- Lagrange-in-the-exponent combination across coalition `S : Finset Party`: sums
`lagrangeWeightAtZero (fun i : S => params.point i) i • partials i`. -/
@[expose] noncomputable def combine (params : Shamir.Params (ZMod q) Party)
    (S : Finset Party) (partials : Party → G) : G :=
  ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) i • partials i

/-- Any nonzero perturbation `δ ≠ 0` of one coordinate `j ∈ S` strictly alters
`combine params S partials`, because every Lagrange weight at `0` on `S` is nonzero. -/
theorem combine_update_ne [DecidableEq Party] (params : Shamir.Params (ZMod q) Party)
    (S : Finset Party) (partials : Party → G) {j : Party} (hj : j ∈ S) {δ : G} (hδ : δ ≠ 0) :
    combine params S (Function.update partials j (partials j + δ)) ≠
      combine params S partials := by
  have hupd :
      Function.update partials j (partials j + δ) = partials + (Pi.single j δ : Party → G) := by
    ext i
    by_cases hi : i = j <;> simp [hi]
  have hinj : Function.Injective (fun i : S => params.point i) := fun a b h =>
    Subtype.ext (params.point_injective h)
  have hnz : Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) ⟨j, hj⟩ ≠ 0 :=
    Shamir.Polynomial.lagrangeWeightAtZero_ne_zero hinj (fun i => params.point_nonzero i.val)
      ⟨j, hj⟩
  intro heq
  rw [hupd] at heq
  simp only [combine, Pi.add_apply, smul_add, Finset.sum_add_distrib] at heq
  have hsingle :
      ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) i •
          (Pi.single j δ : Party → G) i.val =
        Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) ⟨j, hj⟩ • δ := by
    rw [Finset.sum_eq_single_of_mem (⟨j, hj⟩ : S) (Finset.mem_univ _) fun i _ hi => by
      simp [show i.val ≠ j from fun h => hi (Subtype.ext h)]]
    simp
  have hzero' :
      ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) i •
          (Pi.single j δ : Party → G) i.val = 0 :=
    add_eq_left.mp heq
  exact (smul_eq_zero.mp (hsingle.symm.trans hzero')).elim hnz hδ

end Combination

section Verification

variable {q : ℕ} {G C : Type} [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G] (ι : C ↪ ZMod q)

private theorem smul_eq_of_chaumPedersen_fork {g : G} (hg : g ≠ 0) (h : G) (skShare : ZMod q)
    {y : G} {t : G × G} {c₁ c₂ : C} {z₁ z₂ : ZMod q} (hc : c₁ ≠ c₂)
    (hacc₁ : (SigmaProtocol.chaumPedersen ι g).Accepts (h, skShare • g, y) t c₁ z₁)
    (hacc₂ : (SigmaProtocol.chaumPedersen ι g).Accepts (h, skShare • g, y) t c₂ z₂) :
    y = skShare • h := by
  obtain ⟨hvk, hy⟩ := SigmaProtocol.chaumPedersen_specialSoundness (ι := ι) (g := g)
    (h, skShare • g, y) t c₁ z₁ c₂ z₂ hc hacc₁ hacc₂
  rw [← hy, smul_left_injective (ZMod q) hg hvk]

/-- Robust combination from verified Chaum–Pedersen rewinding forks: given an authorized
coalition `S` and an accepting distinct-challenge fork on `partials i` against honest
verification keys `Shamir.share params r k i • g` (`g ≠ 0`) for every `i ∈ S`, combining
`partials` across `S` recovers `k • h`. -/
theorem combine_eq_eval_of_verified_forks {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod q) Party) (r : Shamir.Randomness params) (k : ZMod q)
    {g : G} (hg : g ≠ 0) (h : G) {S : Finset Party} (hs : Shamir.authorized params S)
    (partials : Party → G)
    (hforks : ∀ i ∈ S, ∃ (t : G × G) (c₁ c₂ : C) (z₁ z₂ : ZMod q), c₁ ≠ c₂ ∧
      (SigmaProtocol.chaumPedersen ι g).Accepts
        (h, Shamir.share params r k i • g, partials i) t c₁ z₁ ∧
      (SigmaProtocol.chaumPedersen ι g).Accepts
        (h, Shamir.share params r k i • g, partials i) t c₂ z₂) :
    combine params S partials = k • h := by
  have hsum : combine params S partials =
      combine params S (fun i => Shamir.share params r k i • h) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, c₁, c₂, z₁, z₂, hc, hacc₁, hacc₂⟩ := hforks i.val i.property
    rw [smul_eq_of_chaumPedersen_fork ι hg h _ hc hacc₁ hacc₂]
  rw [hsum]
  exact Shamir.sum_lagrangeWeightAtZero_smul_share_smul params r k hs h

end Verification

section Simulation

variable {q : ℕ} {Party G : Type*} [Fact q.Prime] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module (ZMod q) G]

/-- Exponent-space Lagrange interpolation at party `i`: reconstructs `share_i • h` from a secret
target element `target = a • h` at point `0` and subset elements `shareElems l = share_l • h` on
`L` (`params.threshold ≤ L.card`, [BonehShoup2023], Corollary 22.2). -/
@[expose] noncomputable def simShareInExp (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (target : G) (shareElems : L → G) (i : Party) : G :=
  open scoped Classical in
  (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval (params.point i) • target +
    ∑ l : L, (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l.val)).eval
      (params.point i) • shareElems l

/-- When `params.threshold ≤ L.card`, `simShareInExp` applied to `(a • h, fun l => share_l • h)`
equals `share_i • h` for every `i : Party`. -/
theorem simShareInExp_eq_share_smul (params : Shamir.Params (ZMod q) Party)
    (r : Shamir.Randomness params) (a : ZMod q) {L : Finset Party} (hL : params.threshold ≤ L.card)
    (h : G) (i : Party) :
    simShareInExp params L (a • h) (fun l => Shamir.share params r a l.val • h) i =
      Shamir.share params r a i • h := by
  classical
  have hsh := (Shamir.share_smul_eq_eval_basis_smul_add_sum params r a hL i h).symm
  rw [← Finset.sum_coe_sort L
    (fun l => (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l)).eval
      (params.point i) • Shamir.share params r a l • h)] at hsh
  exact hsh

private theorem simShareInExp_eq_sum_interpCoeffs (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) (target : G) (shareElems : L → G)
    (i : Party) :
    simShareInExp params L target shareElems i =
      Shamir.share params (Shamir.interpCoeffs params L hL.le 1 0) 1 i • target +
        ∑ l : L, Shamir.share params (Shamir.interpCoeffs params L hL.le 0 (Pi.single l 1)) 0 i •
          shareElems l := by
  classical
  have h1 := Shamir.share_eq_eval_basis_mul_add_sum params
    (Shamir.interpCoeffs params L hL.le 1 0) 1 hL.ge i
  rw [← Finset.sum_coe_sort L] at h1
  simp only [mul_one, Shamir.share_interpCoeffs, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero] at h1
  have h2 (l : L) :
      Shamir.share params (Shamir.interpCoeffs params L hL.le 0 (Pi.single l 1)) 0 i =
        (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l.val)).eval
          (params.point i) := by
    have hs := Shamir.share_eq_eval_basis_mul_add_sum params
      (Shamir.interpCoeffs params L hL.le 0 (Pi.single l 1)) 0 hL.ge i
    rw [← Finset.sum_coe_sort L] at hs
    simp only [mul_zero, zero_add, Shamir.share_interpCoeffs] at hs
    rw [hs]
    exact (Finset.sum_eq_single l
      (fun l' _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)).trans
      (by simp)
  simp [simShareInExp, h1, h2]

/-- On every coordinate `l₀ : L`, `simShareInExp` returns `shareElems l₀` when
`L.card = params.threshold`. -/
theorem simShareInExp_apply_mem (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) (target : G) (shareElems : L → G)
    (l₀ : L) :
    simShareInExp params L target shareElems l₀.val = shareElems l₀ := by
  rw [simShareInExp_eq_sum_interpCoeffs params hL]
  simp only [Shamir.share_interpCoeffs, Pi.zero_apply, zero_smul, zero_add]
  rw [Finset.sum_eq_single l₀ (fun l _ hne => by simp [hne.symm])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- Combining `simShareInExp` over any authorized coalition `S` always reconstructs `target` when
`L.card = params.threshold`. -/
theorem combine_simShareInExp (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) {S : Finset Party}
    (hs : Shamir.authorized params S) (target : G) (shareElems : L → G) :
    combine params S (simShareInExp params L target shareElems) = target := by
  have hrec1 :
      ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) i *
          Shamir.share params (Shamir.interpCoeffs params L hL.le 1 0) 1 i.val = 1 := by
    have h :=
      Shamir.reconstruct_share_eq_secret params (Shamir.interpCoeffs params L hL.le 1 0) 1 hs
    rw [Shamir.reconstruct, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at h
    simpa only [mul_comm] using h
  have hrec0 (l : L) :
      ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) i *
          Shamir.share params (Shamir.interpCoeffs params L hL.le 0 (Pi.single l 1)) 0 i.val =
        0 := by
    have h := Shamir.reconstruct_share_eq_secret params
      (Shamir.interpCoeffs params L hL.le 0 (Pi.single l 1)) 0 hs
    rw [Shamir.reconstruct, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at h
    simpa only [mul_comm] using h
  simp only [combine, simShareInExp_eq_sum_interpCoeffs params hL, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul, ← Finset.sum_smul, hrec1, one_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hrec0, zero_smul, Finset.sum_const_zero, add_zero]

/-- Real threshold-PRF view `(L-shares, all verification keys, all query partial evaluations)`
induced by `(k, r)`. -/
@[expose] noncomputable def thresholdView {Q : Type*} (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (hs : Q → G) (k : ZMod q) (r : Shamir.Randomness params) :
    (L → ZMod q) × (Party → G) × (Q → Party → G) :=
  (fun l => Shamir.share params r k l.val,
   fun i => Shamir.share params r k i • g,
   fun x i => Shamir.share params r k i • hs x)

/-- Threshold-PRF view simulator taking `(σ : L → ZMod q)`, target key `pk`, and target query
outputs `ys : Q → G` without knowing `k` or `r`. -/
@[expose] noncomputable def thresholdSim {Q : Type*} (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (hs : Q → G) (σ : L → ZMod q) (pk : G) (ys : Q → G) :
    (L → ZMod q) × (Party → G) × (Q → Party → G) :=
  (σ,
   fun i => simShareInExp params L pk (fun l => σ l • g) i,
   fun x i => simShareInExp params L (ys x) (fun l => σ l • hs x) i)

/-- **Exact joint threshold-view simulation**: for any subset `L` of size `params.threshold`,
sampling uniform `(k, r)` produces the identical joint distribution on `(L-shares, all vk, all
partial evaluations)` as sampling uniform `(k, σ)` independently and applying `thresholdSim` to
`(σ, k • g, fun x => k • hs x)`. -/
theorem eval_map_thresholdView_eq_sim {Q : Type*} (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) (g : G) (hs : Q → G) :
    (PMF.uniformOfFintype (ZMod q × Shamir.Randomness params)).map
        (fun ⟨k, r⟩ => thresholdView params L g hs k r) =
      (PMF.uniformOfFintype (ZMod q × (L → ZMod q))).map
        (fun ⟨k, σ⟩ => thresholdSim params L g hs σ (k • g) (fun x => k • hs x)) := by
  have heq (k : ZMod q) (r : Shamir.Randomness params) :
      thresholdView params L g hs k r =
        thresholdSim params L g hs (fun l => Shamir.share params r k l.val)
          (k • g) (fun x => k • hs x) := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun x => funext fun i => ?_))
    · exact (simShareInExp_eq_share_smul params r k hL.ge g i).symm
    · exact (simShareInExp_eq_share_smul params r k hL.ge (hs x) i).symm
  rw [← PMF.uniformOfFintype_prod (α := ZMod q) (β := Shamir.Randomness params), PMF.map_bind,
    ← PMF.uniformOfFintype_prod (α := ZMod q) (β := L → ZMod q), PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun k => ?_)
  simp_rw [heq k]
  rw [show (fun r : Shamir.Randomness params =>
        thresholdSim params L g hs (fun l => Shamir.share params r k l.val)
          (k • g) (fun x => k • hs x)) =
      (fun σ : L → ZMod q => thresholdSim params L g hs σ (k • g) (fun x => k • hs x)) ∘
        (fun r l => Shamir.share params r k l.val) from rfl,
    ← PMF.map_comp, Shamir.uniformOfFintype_map_restrict_share params L hL.le k]

/-- Corollary for any unauthorized coalition `U` (`U.card ≤ params.threshold`): embedding `U` into
some `t`-subset `L` (`Finset.exists_superset_card_eq`), the joint distribution `(U-shares, all vk,
all partial evaluations)` equals the restriction of `thresholdSim` over `L`. -/
theorem eval_map_thresholdView_eq_sim_of_le {Q : Type*} (params : Shamir.Params (ZMod q) Party)
    (U : Finset Party) (hU : U.card ≤ params.threshold) (g : G) (hs : Q → G) :
    ∃ (L : Finset Party) (hUL : U ⊆ L) (_ : L.card = params.threshold),
      (PMF.uniformOfFintype (ZMod q × Shamir.Randomness params)).map
          (fun ⟨k, r⟩ =>
            (fun u : U => Shamir.share params r k u.val,
             fun i => Shamir.share params r k i • g,
             fun x i => Shamir.share params r k i • hs x)) =
        (PMF.uniformOfFintype (ZMod q × (L → ZMod q))).map
          (fun ⟨k, σ⟩ =>
            let (σ', vk, part) := thresholdSim params L g hs σ (k • g) (fun x => k • hs x)
            (fun u : U => σ' ⟨u.val, hUL u.property⟩, vk, part)) := by
  obtain ⟨L, hUL, hL⟩ := Finset.exists_superset_card_eq hU params.threshold_lt_card.le
  refine ⟨L, hUL, hL, ?_⟩
  have hmap := congrArg (PMF.map fun (p : (L → ZMod q) × (Party → G) × (Q → Party → G)) =>
      let (σ', vk, part) := p
      (fun u : U => σ' ⟨u.val, hUL u.property⟩, vk, part))
    (eval_map_thresholdView_eq_sim params hL g hs)
  simpa only [PMF.map_comp, Function.comp_def, thresholdView] using hmap

/-- Honest verification completeness and zero-knowledge transcript matching for Chaum–Pedersen
proofs against exponent-simulated `(vk_i, partial_i)`: every honest transcript accepts, and the
HVZK simulator `linearSimulate` applied purely to simulated group elements produces the exact
honest transcript law for every party `i` and challenge `c`. -/
theorem chaumPedersen_simTranscript_eq {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    {C : Type} [DecidableEq G] (ι : C ↪ ZMod q)
    (params : Shamir.Params (ZMod q) Party) (r : Shamir.Randomness params) (k : ZMod q)
    {L : Finset Party} (hL : params.threshold ≤ L.card) (g h : G) (i : Party) (c : C) :
    let vk := simShareInExp params L (k • g) (fun l => Shamir.share params r k l.val • g) i
    let part := simShareInExp params L (k • h) (fun l => Shamir.share params r k l.val • h) i
    (SigmaProtocol.linearSimulate
        (fun s : G × G × G => (LinearMap.toSpanSingleton (ZMod q) G g).prod
          (LinearMap.toSpanSingleton (ZMod q) G s.fst)) Prod.snd ι (h, vk, part) c =
      (SigmaProtocol.chaumPedersen ι g).transcript (Shamir.share params r k i)
        (h, Shamir.share params r k i • g, Shamir.share params r k i • h) c) ∧
      (∀ tz ∈ ((SigmaProtocol.chaumPedersen ι g).transcript (Shamir.share params r k i)
        (h, Shamir.share params r k i • g, Shamir.share params r k i • h) c).support,
        (SigmaProtocol.chaumPedersen ι g).Accepts
          (h, Shamir.share params r k i • g, Shamir.share params r k i • h) tz.fst c tz.snd) := by
  have hvk :
      simShareInExp params L (k • g) (fun l => Shamir.share params r k l.val • g) i =
        Shamir.share params r k i • g :=
    simShareInExp_eq_share_smul params r k hL g i
  have hpart :
      simShareInExp params L (k • h) (fun l => Shamir.share params r k l.val • h) i =
        Shamir.share params r k i • h :=
    simShareInExp_eq_share_smul params r k hL h i
  refine ⟨?_, SigmaProtocol.chaumPedersen_complete (ι := ι) (g := g)
    (Shamir.share params r k i) _ ⟨rfl, rfl⟩ c⟩
  rw [hvk, hpart]
  exact (SigmaProtocol.chaumPedersen_specialHVZK (ι := ι) (g := g)).transcript_eq
    (Shamir.share params r k i) _ ⟨rfl, rfl⟩ c

end Simulation

section ComputationalSecurity

variable {q : ℕ} {Party X G : Type} [Fact q.Prime] [Fintype Party] [DecidableEq Party]
  [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [Module (ZMod q) G]

/-- An adaptive finite-group ROM threshold-PRF adversary seeing corrupt shares `σ : L → ZMod q`
and all party verification keys `vk : Party → G`, with oracle access to `Sum.inl x` (random
oracle `H(x)`) and `Sum.inr (i, x)` (party `i`'s partial PRF evaluation at `x`). -/
abbrev ThresholdPRFAdversary (L : Finset Party) (Party X G : Type)
    [AddCommGroup G] [Module (ZMod q) G] :=
  (L → ZMod q) → (Party → G) → ProbOracleComp (fun _ : Sum X (Party × X) => G) Bool

/-- Real threshold DDH-PRF game in the finite-group random-oracle model: samples uniform key `k`,
Shamir randomness `r`, and random oracle `H : X → G`, exposes `L`-shares and all `vk_i`, and
answers queries with `H x` and `Shamir.share params r k i • H x`. -/
@[expose] noncomputable def thresholdPRFRealExperiment (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (A : ThresholdPRFAdversary (q := q) L Party X G) :
    Experiment := do
  let k ← $ᵗ ZMod q
  let r ← $ᵗ Shamir.Randomness params
  let H ← $ᵗ (X → G)
  let σ : L → ZMod q := fun l => Shamir.share params r k l.val
  let vk : Party → G := fun i => Shamir.share params r k i • g
  (A σ vk).run fun
    | .inl x => pure (H x)
    | .inr (i, x) => pure (Shamir.share params r k i • H x)

/-- Ideal threshold DDH-PRF game in the finite-group random-oracle model: keeps real Shamir
`(σ, vk)` for `(k, r)` and random oracle `H`, but answers partial-evaluation queries `.inr (i, x)`
via `simShareInExp` matching an independent uniform random function `F : X → G` (`combine` over
any authorized `S` yields `F x` by `combine_simShareInExp`). -/
@[expose] noncomputable def thresholdPRFIdealExperiment (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (A : ThresholdPRFAdversary (q := q) L Party X G) :
    Experiment := do
  let k ← $ᵗ ZMod q
  let r ← $ᵗ Shamir.Randomness params
  let H ← $ᵗ (X → G)
  let F ← $ᵗ (X → G)
  let σ : L → ZMod q := fun l => Shamir.share params r k l.val
  let vk : Party → G := fun i => Shamir.share params r k i • g
  (A σ vk).run fun
    | .inl x => pure (H x)
    | .inr (i, x) => pure (simShareInExp params L (F x) (fun l => σ l • H x) i)

/-- Threshold DDH-PRF distinguishing advantage of `A` in the finite-group random-oracle model. -/
@[expose] noncomputable def thresholdPRFAdvantage (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (A : ThresholdPRFAdversary (q := q) L Party X G) : ℝ≥0 :=
  Experiment.advantage (thresholdPRFRealExperiment params L g A)
    (thresholdPRFIdealExperiment params L g A)

/-- Explicit DDH reduction from `ThresholdPRFAdversary`: on input `(u, v, w)`, samples corrupt
shares `σ : L → ZMod q` and independent per-input rerandomizers `st : X → ZMod q × ZMod q`,
simulates all `vk_i` from `(u, σ)` via `simShareInExp`, programs `H x = s₁ • g + s₂ • v` and
target outputs `y x = s₁ • u + s₂ • w`, and answers partial queries via `simShareInExp`. -/
@[expose] noncomputable def thresholdToDDH (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (A : ThresholdPRFAdversary (q := q) L Party X G)
    (u v w : G) : ProbComp Bool := do
  let σ ← $ᵗ (L → ZMod q)
  let st ← $ᵗ (X → ZMod q × ZMod q)
  let H : X → G := fun x => (st x).fst • g + (st x).snd • v
  let y : X → G := fun x => (st x).fst • u + (st x).snd • w
  let vk : Party → G := fun i => simShareInExp params L u (fun l => σ l • g) i
  (A σ vk).run fun
    | .inl x => pure (H x)
    | .inr (i, x) => pure (simShareInExp params L (y x) (fun l => σ l • H x) i)

private noncomputable def simThresholdGame (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (A : ThresholdPRFAdversary (q := q) L Party X G)
    (a : ZMod q) (σ : L → ZMod q) (H F : X → G) : Game :=
  ProbComp.eval ((A σ (fun i => simShareInExp params L (a • g) (fun l => σ l • g) i)).run fun
    | .inl x => pure (H x)
    | .inr (i, x) => pure (simShareInExp params L (F x) (fun l => σ l • H x) i))

private theorem eval_thresholdPRFReal_eq_sim (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) (g : G)
    (A : ThresholdPRFAdversary (q := q) L Party X G) :
    ProbComp.eval (thresholdPRFRealExperiment params L g A) =
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (L → ZMod q)).bind fun σ =>
          (PMF.uniformOfFintype (X → G)).bind fun H =>
            simThresholdGame params L g A a σ H (fun x => a • H x) := by
  have heq (a : ZMod q) (r : Shamir.Randomness params) (H : X → G) :
      ProbComp.eval ((A (fun l => Shamir.share params r a l.val)
            (fun i => Shamir.share params r a i • g)).run fun
          | .inl x => pure (H x)
          | .inr (i, x) => pure (Shamir.share params r a i • H x)) =
        simThresholdGame params L g A a (fun l => Shamir.share params r a l.val) H
          (fun x => a • H x) := by
    have hvk : (fun i => Shamir.share params r a i • g) =
        fun i => simShareInExp params L (a • g) (fun l => Shamir.share params r a l.val • g) i :=
      funext fun i => (simShareInExp_eq_share_smul params r a hL.ge g i).symm
    have hpart :
        (fun q : Sum X (Party × X) => match q with
          | .inl x => (pure (H x) : ProbComp G)
          | .inr (i, x) => pure (Shamir.share params r a i • H x)) =
        fun q => match q with
          | .inl x => pure (H x)
          | .inr (i, x) => pure (simShareInExp params L (a • H x)
              (fun l => Shamir.share params r a l.val • H x) i) :=
      funext fun q => match q with
        | .inl _ => rfl
        | .inr (i, x) => congrArg pure (simShareInExp_eq_share_smul params r a hL.ge (H x) i).symm
    rw [hvk, hpart]; rfl
  simp only [thresholdPRFRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun a => ?_)
  simp_rw [heq a]
  rw [show (fun r : Shamir.Randomness params =>
        (PMF.uniformOfFintype (X → G)).bind fun H =>
          simThresholdGame params L g A a (fun l => Shamir.share params r a l.val) H
            (fun x => a • H x)) =
      (fun σ : L → ZMod q => (PMF.uniformOfFintype (X → G)).bind fun H =>
          simThresholdGame params L g A a σ H (fun x => a • H x)) ∘
        (fun r l => Shamir.share params r a l.val) from rfl,
    ← PMF.bind_map, Shamir.uniformOfFintype_map_restrict_share params L hL.le a]

private theorem eval_thresholdPRFIdeal_eq_sim (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) (g : G)
    (A : ThresholdPRFAdversary (q := q) L Party X G) :
    ProbComp.eval (thresholdPRFIdealExperiment params L g A) =
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (L → ZMod q)).bind fun σ =>
          (PMF.uniformOfFintype (X → G)).bind fun H =>
            (PMF.uniformOfFintype (X → G)).bind fun F =>
              simThresholdGame params L g A a σ H F := by
  have heq (a : ZMod q) (r : Shamir.Randomness params) (H F : X → G) :
      ProbComp.eval ((A (fun l => Shamir.share params r a l.val)
            (fun i => Shamir.share params r a i • g)).run fun
          | .inl x => pure (H x)
          | .inr (i, x) =>
            pure (simShareInExp params L (F x) (fun l => Shamir.share params r a l.val • H x) i)) =
        simThresholdGame params L g A a (fun l => Shamir.share params r a l.val) H F := by
    have hvk : (fun i => Shamir.share params r a i • g) =
        fun i => simShareInExp params L (a • g) (fun l => Shamir.share params r a l.val • g) i :=
      funext fun i => (simShareInExp_eq_share_smul params r a hL.ge g i).symm
    rw [hvk]; rfl
  simp only [thresholdPRFIdealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun a => ?_)
  simp_rw [heq a]
  rw [show (fun r : Shamir.Randomness params =>
        (PMF.uniformOfFintype (X → G)).bind fun H =>
          (PMF.uniformOfFintype (X → G)).bind fun F =>
            simThresholdGame params L g A a (fun l => Shamir.share params r a l.val) H F) =
      (fun σ : L → ZMod q => (PMF.uniformOfFintype (X → G)).bind fun H =>
          (PMF.uniformOfFintype (X → G)).bind fun F =>
            simThresholdGame params L g A a σ H F) ∘
        (fun r l => Shamir.share params r a l.val) from rfl,
    ← PMF.bind_map, Shamir.uniformOfFintype_map_restrict_share params L hL.le a]

private theorem eval_ddhReal_thresholdToDDH (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) {g : G}
    (hbij : Function.Bijective fun c : ZMod q => c • g)
    (A : ThresholdPRFAdversary (q := q) L Party X G) :
    ProbComp.eval (ddhRealExperiment q g (thresholdToDDH params L g A)) =
      ProbComp.eval (thresholdPRFRealExperiment params L g A) := by
  have : Nonempty G := ⟨g⟩
  rw [eval_ddhRealExperiment, eval_thresholdPRFReal_eq_sim params hL g A]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun a => ?_)
  simp only [thresholdToDDH, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (L → ZMod q))) (funext fun σ => ?_)
  have hinner (b : ZMod q) :
      (PMF.uniformOfFintype (X → ZMod q × ZMod q)).bind (fun st =>
          simThresholdGame params L g A a σ
            (fun x => (st x).fst • g + (st x).snd • (b • g))
            (fun x => (st x).fst • (a • g) + (st x).snd • ((a * b) • g))) =
        (PMF.uniformOfFintype (X → G)).bind fun H =>
          simThresholdGame params L g A a σ H (fun x => a • H x) := by
    have hsim (st : X → ZMod q × ZMod q) :
        (fun x => (st x).fst • g + (st x).snd • (b • g)) =
          (fun x => ((st x).fst + (st x).snd * b) • g) ∧
        (fun x => (st x).fst • (a • g) + (st x).snd • ((a * b) • g)) =
          fun x => a • (((st x).fst + (st x).snd * b) • g) := by
      refine ⟨funext fun x => ?_, funext fun x => ?_⟩
      · simp [add_smul, smul_smul]
      · simp only [smul_smul, ← add_smul]
        exact congrArg (· • g) (by ring)
    simp_rw [fun st => (hsim st).left, fun st => (hsim st).right]
    have hrelabel :
        (PMF.uniformOfFintype (X → ZMod q × ZMod q)).bind (fun st =>
            simThresholdGame params L g A a σ
              (fun x => ((st x).fst + (st x).snd * b) • g)
              (fun x => a • (((st x).fst + (st x).snd * b) • g))) =
          (PMF.uniformOfFintype (X → ZMod q)).bind fun s =>
            simThresholdGame params L g A a σ (fun x => s x • g) (fun x => a • (s x • g)) := by
      rw [← PMF.uniformOfFintype_prod_map_fst (α := X → ZMod q) (β := X → ZMod q), PMF.bind_map]
      let eShift : (X → ZMod q × ZMod q) ≃ (X → ZMod q) × (X → ZMod q) :=
        { toFun := fun st => (fun x => (st x).fst + (st x).snd * b, fun x => (st x).snd)
          invFun := fun p x => (p.fst x - p.snd x * b, p.snd x)
          left_inv := fun st => funext fun x => by simp
          right_inv := fun p => Prod.ext (funext fun x => by simp) rfl }
      exact PMF.uniformOfFintype_bind_bijective eShift.bijective fun _ => rfl
    rw [hrelabel]
    exact PMF.uniformOfFintype_bind_bijective
      (Equiv.piCongrRight fun _ => Equiv.ofBijective _ hbij).bijective fun _ => rfl
  change (PMF.uniformOfFintype (ZMod q)).bind (fun b =>
      (PMF.uniformOfFintype (X → ZMod q × ZMod q)).bind fun st =>
        simThresholdGame params L g A a σ
          (fun x => (st x).fst • g + (st x).snd • (b • g))
          (fun x => (st x).fst • (a • g) + (st x).snd • ((a * b) • g))) = _
  simp_rw [hinner]
  exact PMF.bind_const _ _

private theorem eval_ddhRandom_inner_eq_ideal (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) {g : G} (hbij : Function.Bijective fun c : ZMod q => c • g)
    (A : ThresholdPRFAdversary (q := q) L Party X G) (a b : ZMod q)
    {c : ZMod q} (hc : c ≠ a * b) :
    (PMF.uniformOfFintype (L → ZMod q)).bind (fun σ =>
      (PMF.uniformOfFintype (X → ZMod q × ZMod q)).bind fun st =>
        simThresholdGame params L g A a σ
          (fun x => (st x).fst • g + (st x).snd • (b • g))
          (fun x => (st x).fst • (a • g) + (st x).snd • (c • g))) =
      (PMF.uniformOfFintype (L → ZMod q)).bind fun σ =>
        (PMF.uniformOfFintype (X → G)).bind fun H =>
          (PMF.uniformOfFintype (X → G)).bind fun F =>
            simThresholdGame params L g A a σ H F := by
  have : Nonempty G := ⟨g⟩
  refine congrArg (PMF.bind (PMF.uniformOfFintype (L → ZMod q))) (funext fun σ => ?_)
  have hsl (st : X → ZMod q × ZMod q) :
      (fun x => (st x).fst • g + (st x).snd • (b • g)) =
        (fun x => ((st x).fst + (st x).snd * b) • g) ∧
      (fun x => (st x).fst • (a • g) + (st x).snd • (c • g)) =
        (fun x => (a * ((st x).fst + (st x).snd * b) + (st x).snd * (c - a * b)) • g) := by
    refine ⟨funext fun x => ?_, funext fun x => ?_⟩
    · simp [add_smul, smul_smul]
    · simp only [smul_smul, ← add_smul]
      exact congrArg (· • g) (by ring)
  simp_rw [fun st => (hsl st).left, fun st => (hsl st).right]
  let eG := Equiv.ofBijective _ hbij
  have hcardG : Fintype.card G = q := by
    simpa [ZMod.card] using (Fintype.card_congr eG).symm
  have hrelabel :
      (PMF.uniformOfFintype (X → ZMod q × ZMod q)).bind (fun st =>
          simThresholdGame params L g A a σ
            (fun x => ((st x).fst + (st x).snd * b) • g)
            (fun x => (a * ((st x).fst + (st x).snd * b) + (st x).snd * (c - a * b)) • g)) =
        (PMF.uniformOfFintype (X → G × G)).bind fun HF =>
          simThresholdGame params L g A a σ (fun x => (HF x).fst) (fun x => (HF x).snd) := by
    refine PMF.uniformOfFintype_bind_bijective (f := fun st x =>
        (eG ((st x).fst + (st x).snd * b),
         eG (a * ((st x).fst + (st x).snd * b) + (st x).snd * (c - a * b)))) ?_ fun _ => rfl
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun st₁ st₂ h => funext fun x => ?_, by simp [Fintype.card_pi, ZMod.card, hcardG]⟩
    have hx := Prod.mk.inj (congr_fun h x)
    have hx1 := eG.injective hx.left
    have hx2 := eG.injective hx.right
    have hsnd : (st₁ x).snd = (st₂ x).snd := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hc)
      linear_combination -a * hx1 + hx2
    exact Prod.ext (add_right_cancel (by rw [hsnd] at hx1; exact hx1)) hsnd
  let eProd : (X → G × G) ≃ (X → G) × (X → G) :=
    { toFun := fun f => (fun x => (f x).fst, fun x => (f x).snd)
      invFun := fun p x => (p.fst x, p.snd x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hrelabel, ← PMF.uniformOfFintype_map_equiv eProd.symm, PMF.bind_map,
    ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rfl

/-- **Random-oracle threshold DDH-PRF security reduction**: for any finite `ZMod q`-module `G` of
prime order `q` generated by `g ≠ 0` (`Fintype.card G = q`) and any subset `L` of size
`params.threshold`, the adaptive threshold DDH-PRF advantage of `A` (given corrupt shares `σ`, all
verification keys `vk`, random oracle `H : X → G`, and partial evaluation queries `(i, x)`) is at
most `ddhAdvantage q g (thresholdToDDH params L g A) + 1 / q`. -/
theorem thresholdPRFAdvantage_le_ddhAdvantage_add (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) {g : G} (hg : g ≠ 0)
    (hcard : Fintype.card G = q) (A : ThresholdPRFAdversary (q := q) L Party X G) :
    thresholdPRFAdvantage params L g A ≤
      ddhAdvantage q g (thresholdToDDH params L g A) + 1 / (q : ℝ≥0) := by
  have hbij : Function.Bijective fun c : ZMod q => c • g :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨smul_left_injective (ZMod q) hg, by rw [ZMod.card, hcard]⟩
  have hreal :
      ProbComp.eval (ddhRealExperiment q g (thresholdToDDH params L g A)) =
        ProbComp.eval (thresholdPRFRealExperiment params L g A) :=
    eval_ddhReal_thresholdToDDH params hL hbij A
  have hrand :
      Game.advantage
          (ProbComp.eval (ddhRandomExperiment q g (thresholdToDDH params L g A)))
          (ProbComp.eval (thresholdPRFIdealExperiment params L g A)) ≤ 1 / (q : ℝ≥0) := by
    rw [eval_ddhRandomExperiment, eval_thresholdPRFIdeal_eq_sim params hL g A]
    refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_
    rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod q))
      ((PMF.uniformOfFintype (L → ZMod q)).bind _)]
    refine Game.advantage_bind_le_nnreal _ _ _ fun b => ?_
    have hpt :
        Game.advantage
            ((PMF.uniformOfFintype (ZMod q)).bind fun c =>
              (PMF.uniformOfFintype (L → ZMod q)).bind fun σ =>
                (PMF.uniformOfFintype (X → ZMod q × ZMod q)).bind fun st =>
                  simThresholdGame params L g A a σ
                    (fun x => (st x).fst • g + (st x).snd • (b • g))
                    (fun x => (st x).fst • (a • g) + (st x).snd • (c • g)))
            ((PMF.uniformOfFintype (L → ZMod q)).bind fun σ =>
              (PMF.uniformOfFintype (X → G)).bind fun H =>
                (PMF.uniformOfFintype (X → G)).bind fun F =>
                  simThresholdGame params L g A a σ H F) ≤ 1 / (q : ℝ≥0) := by
      simpa only [ZMod.card, one_div] using Game.advantage_bind_uniformOfFintype_of_ne_le (a * b)
        (fun c => (PMF.uniformOfFintype (L → ZMod q)).bind fun σ =>
          (PMF.uniformOfFintype (X → ZMod q × ZMod q)).bind fun st =>
            simThresholdGame params L g A a σ
              (fun x => (st x).fst • g + (st x).snd • (b • g))
              (fun x => (st x).fst • (a • g) + (st x).snd • (c • g)))
        _ (fun c hc => eval_ddhRandom_inner_eq_ideal params L hbij A a b hc)
    simpa only [thresholdToDDH, ProbComp.eval_bind, ProbComp.eval_uniform, simThresholdGame]
      using hpt
  calc thresholdPRFAdvantage params L g A
      = Game.advantage (ProbComp.eval (ddhRealExperiment q g (thresholdToDDH params L g A)))
          (ProbComp.eval (thresholdPRFIdealExperiment params L g A)) := by
        rw [thresholdPRFAdvantage, Experiment.advantage, hreal]
    _ ≤ ddhAdvantage q g (thresholdToDDH params L g A) +
          Game.advantage
            (ProbComp.eval (ddhRandomExperiment q g (thresholdToDDH params L g A)))
            (ProbComp.eval (thresholdPRFIdealExperiment params L g A)) :=
        Game.advantage_triangle _ _ _
    _ ≤ ddhAdvantage q g (thresholdToDDH params L g A) + 1 / (q : ℝ≥0) :=
        add_le_add le_rfl hrand

end ComputationalSecurity

end Cslib.Crypto.Protocols.ThresholdPRF
