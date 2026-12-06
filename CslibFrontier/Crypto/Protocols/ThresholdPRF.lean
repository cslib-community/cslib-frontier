/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.DiffieHellman.FiniteMultiDDH
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Naor–Pinkas–Reingold Distributed Threshold DDH-PRF Core

This module formalizes Chaum–Pedersen partial-evaluation robustness, exponent-space Shamir share
simulation, and a fixed-group random-oracle DDH-PRF reduction for distributed DDH-based
pseudorandom functions `F_k(x) = k • H(x)` (attributed to [NaorPinkasReingold1999];
intermediate building blocks tracked in `#5684`, `#5770`, and `#5293`, with no
`CslibFrontierResults/` registration).

Working additively in a module `M` over a field `F` with `Shamir.Params F Party`:
* `combine_eq_eval_of_verified_forks` certifies `Shamir.combine params S partials = k • h`
  from Chaum–Pedersen rewinding forks against `Shamir.share params r k i • g` (`g ≠ 0`).
* `simShareInExp params L target shareElems` interpolates in the exponent from `target : M` at `0`
  and `shareElems : L → M` via `Lagrange.basis` (`[BonehShoup2023]`, Section 22.5.2, Lemma 22.1 /
  Corollary 22.2, pp. 928–929, 977–978), supporting subset consistency
  (`simShareInExp_apply_mem`), authorized-subset reconstruction (`combine_simShareInExp`), and exact
  `PMF` simulation of `ThresholdView` (`eval_map_thresholdView_eq_sim`,
  `eval_map_thresholdView_eq_sim_of_le`).
* `thresholdPRFRealExperiment`, `thresholdPRFIdealExperiment`, `thresholdPRFAdvantage`, and
  `thresholdToDDH` prove the concrete fixed-group reduction lemma
  `thresholdPRFAdvantage_le_ddhAdvantage_add` (`≤ ddhAdvantage + 1 / q`) under **static
  corruption** of `L` (`L.card = params.threshold`), full random-oracle table sampling `H : X → G`,
  and adaptive oracle queries `(H(x), partial(i, x))` without Chaum–Pedersen DLEQ proofs on partial
  replies (and without an asymptotic PPT witness for `thresholdToDDH`, tracked in `#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdPRF.simShareInExp`: exponent-space share simulator from
  `target : M` and subset elements `shareElems : L → M`.
* `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdView`: structured record of corrupt shares,
  public verification keys, and query partial evaluations.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdView`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdSim`: real and simulated `ThresholdView` over a
  query index `Q`.
* `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdPRFAdversary`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFRealExperiment`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFIdealExperiment`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFAdvantage`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdToDDH`: static-corruption finite-group ROM
  threshold DDH-PRF game and concrete DDH reduction.

## Main results

* `Cslib.Crypto.Protocols.ThresholdPRF.combine_eq_eval_of_verified_forks`: accepting
  Chaum–Pedersen forks against `Shamir.share params r k i • g` (`g ≠ 0`) force
  `Shamir.combine params S partials = k • h`.
* `Cslib.Crypto.Protocols.ThresholdPRF.simShareInExp_eq_share_smul`,
  `Cslib.Crypto.Protocols.ThresholdPRF.simShareInExp_apply_mem`,
  `Cslib.Crypto.Protocols.ThresholdPRF.combine_simShareInExp`: exponent interpolation agrees with
  `Shamir.share • h`, preserves coordinates in `L` for any `L`, and reconstructs `target` whenever
  `L.card < S.card`.
* `Cslib.Crypto.Protocols.ThresholdPRF.eval_map_thresholdView_eq_sim`,
  `Cslib.Crypto.Protocols.ThresholdPRF.eval_map_thresholdView_eq_sim_of_le`: pointwise-in-`k`
  exact `PMF` simulation of `ThresholdView` from `(σ, k • g, fun x => k • hs x)`.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFAdvantage_le_ddhAdvantage_add`: concrete
  fixed-group ROM threshold DDH-PRF reduction bound (`≤ ddhAdvantage + 1 / q`).

## Scope

* Intermediate building block (`#5684`, `#5770`, `#5293`) without direct PDF verification of
  [NaorPinkasReingold1999] (cited for bibliographic attribution; no `CslibFrontierResults/`
  claim).
* `combine_eq_eval_of_verified_forks` takes Chaum–Pedersen rewinding forks as proof inputs rather
  than modeling interactive rewinding or Fiat–Shamir NIZK DLEQ proofs (`#5770`).
* `thresholdPRFAdvantage_le_ddhAdvantage_add` targets a fixed finite prime-order `ZMod q`-module
  (`Cslib.Crypto.ddhAdvantage`) with statically corrupt `L`, full random-oracle table `H : X → G`,
  no DLEQ proofs on partial oracle replies, and unbounded `ProbOracleComp` adversaries without an
  asymptotic PPT witness for `thresholdToDDH` (`#5293`), nor distributed key generation (`#5684`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.11 (pp. 425–426) and Section 22.5.2, Lemma 22.1 /
  Corollary 22.2 (pp. 928–929, 977–978).
* [M. Naor, B. Pinkas, O. Reingold, *Distributed Pseudo-Random Functions and KDCs*,
  EUROCRYPT 1999][NaorPinkasReingold1999].
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdPRF

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal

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
`partials` across `S` via `Shamir.combine` recovers `k • h`. -/
theorem combine_eq_eval_of_verified_forks {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod q) Party) (r : Shamir.Randomness params) (k : ZMod q)
    {g : G} (hg : g ≠ 0) (h : G) {S : Finset Party} (hs : Shamir.authorized params S)
    (partials : Party → G)
    (hforks : ∀ i ∈ S, ∃ (t : G × G) (c₁ c₂ : C) (z₁ z₂ : ZMod q), c₁ ≠ c₂ ∧
      (SigmaProtocol.chaumPedersen ι g).Accepts
        (h, Shamir.share params r k i • g, partials i) t c₁ z₁ ∧
      (SigmaProtocol.chaumPedersen ι g).Accepts
        (h, Shamir.share params r k i • g, partials i) t c₂ z₂) :
    Shamir.combine params S partials = k • h := by
  have hsum : Shamir.combine params S partials =
      Shamir.combine params S (fun i => Shamir.share params r k i • h) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, c₁, c₂, z₁, z₂, hc, hacc₁, hacc₂⟩ := hforks i.val i.property
    rw [smul_eq_of_chaumPedersen_fork ι hg h _ hc hacc₁ hacc₂]
  rw [hsum]
  exact Shamir.sum_lagrangeWeightAtZero_smul_share_smul params r k hs h

end Verification

section Simulation

variable {F Party M : Type*} [Field F] [Fintype Party] [DecidableEq Party]
  [AddCommMonoid M] [Module F M]

/-- Exponent-space Lagrange interpolation at party `i`: reconstructs `share_i • h` from a secret
target element `target = a • h` at point `0` and subset elements `shareElems l = share_l • h` on
`L` (`[BonehShoup2023]`, Corollary 22.2, p. 929). -/
@[expose] noncomputable def simShareInExp (params : Shamir.Params F Party)
    (L : Finset Party) (target : M) (shareElems : L → M) (i : Party) : M :=
  open scoped Classical in
  (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval (params.point i) • target +
    ∑ l : L, (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l.val)).eval
      (params.point i) • shareElems l

/-- When `params.threshold ≤ L.card`, `simShareInExp` applied to `(a • h, fun l => share_l • h)`
equals `share_i • h` for every `i : Party`. -/
theorem simShareInExp_eq_share_smul (params : Shamir.Params F Party)
    (r : Shamir.Randomness params) (a : F) {L : Finset Party} (hL : params.threshold ≤ L.card)
    (h : M) (i : Party) :
    simShareInExp params L (a • h) (fun l => Shamir.share params r a l.val • h) i =
      Shamir.share params r a i • h := by
  classical
  have hsh := (Shamir.share_smul_eq_eval_basis_smul_add_sum params r a hL i h).symm
  rw [← Finset.sum_coe_sort L
    (fun l => (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l)).eval
      (params.point i) • Shamir.share params r a l • h)] at hsh
  exact hsh

/-- For any `L : Finset Party`, `simShareInExp` evaluates to `shareElems l₀` at every coordinate
`l₀ : L`. -/
theorem simShareInExp_apply_mem (params : Shamir.Params F Party)
    (L : Finset Party) (target : M) (shareElems : L → M) (l₀ : L) :
    simShareInExp params L target shareElems l₀.val = shareElems l₀ := by
  classical
  have hinj : Set.InjOn params.pointOrZero ↑(Finset.insertNone L) :=
    params.pointOrZero_injective.injOn
  have hmem : (some l₀.val : Option Party) ∈ Finset.insertNone L :=
    Finset.some_mem_insertNone.mpr l₀.property
  simp only [simShareInExp, ← params.pointOrZero_some l₀.val]
  rw [Lagrange.eval_basis_of_ne (Option.some_ne_none _).symm hmem, zero_smul, zero_add]
  rw [Finset.sum_eq_single l₀
    (fun l _ hne => by
      rw [Lagrange.eval_basis_of_ne (fun h => hne (Subtype.ext (Option.some.inj h))) hmem,
        zero_smul])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Lagrange.eval_basis_self hinj hmem, one_smul]

/-- Combining `simShareInExp` over any coalition `S` with `L.card < S.card` reconstructs
`target` directly from `Lagrange.degree_basis` (`≤ L.card < S.card`) and Lagrange interpolation
on `S`. -/
theorem combine_simShareInExp (params : Shamir.Params F Party)
    {L S : Finset Party} (hLS : L.card < S.card) (target : M) (shareElems : L → M) :
    Shamir.combine params S (simShareInExp params L target shareElems) = target := by
  classical
  have hinjS : Set.InjOn (fun i : S => params.point i) ↑(Finset.univ : Finset S) :=
    fun a _ b _ h => Subtype.ext (params.point_injective h)
  have hinjL : Set.InjOn params.pointOrZero ↑(Finset.insertNone L) :=
    params.pointOrZero_injective.injOn
  have hpoly (o : Option Party) (ho : o ∈ Finset.insertNone L) :
      ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i *
          (Lagrange.basis (Finset.insertNone L) params.pointOrZero o).eval (params.point i) =
        (Lagrange.basis (Finset.insertNone L) params.pointOrZero o).eval 0 := by
    have hdeg :
        (Lagrange.basis (Finset.insertNone L) params.pointOrZero o).degree <
          ((Finset.univ : Finset S).card : WithBot ℕ) := by
      rw [Lagrange.degree_basis hinjL ho, Finset.card_insertNone, Nat.add_sub_cancel,
        Finset.card_univ, Fintype.card_coe]
      exact WithBot.coe_lt_coe.mpr hLS
    have hev := (Lagrange.eval_eq_sum_eval_basis_mul_eval hinjS hdeg 0).symm
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hev
    rw [← Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis (fun j : S => params.point j) i]
  have h0 :
      (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval 0 = 1 := by
    rw [← params.pointOrZero_none]
    exact Lagrange.eval_basis_self hinjL Finset.none_mem_insertNone
  have hl (l : L) :
      (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l.val)).eval 0 = 0 := by
    conv_lhs => rw [← params.pointOrZero_none]
    exact Lagrange.eval_basis_of_ne (Option.some_ne_none l.val) Finset.none_mem_insertNone
  simp only [Shamir.combine, simShareInExp, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
    smul_smul, ← Finset.sum_smul, hpoly none Finset.none_mem_insertNone, h0, one_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, fun l : L =>
    hpoly (some l.val) (Finset.some_mem_insertNone.mpr l.property), hl, zero_smul,
    Finset.sum_const_zero, add_zero]

/-- Structured view observed by a threshold-PRF adversary with statically corrupt coalition `L`
across query index `Q`. -/
@[ext] structure ThresholdView (F : Type*) {Party : Type*} (L : Finset Party) (Q M : Type*) where
  /-- Shamir shares held by corrupt parties `L`. -/
  corruptShares : L → F
  /-- Public verification keys of all parties `Party`. -/
  vk : Party → M
  /-- Partial evaluation responses for each party `i` and query `x : Q`. -/
  partials : Q → Party → M

/-- Real threshold-PRF `ThresholdView` induced by secret `k` and Shamir randomness `r`. -/
@[expose] noncomputable def thresholdView {Q : Type*} (params : Shamir.Params F Party)
    (L : Finset Party) (g : M) (hs : Q → M) (k : F) (r : Shamir.Randomness params) :
    ThresholdView F L Q M where
  corruptShares := fun l => Shamir.share params r k l.val
  vk := fun i => Shamir.share params r k i • g
  partials := fun x i => Shamir.share params r k i • hs x

/-- Simulated threshold-PRF `ThresholdView` from corrupt shares `σ : L → F`, target public key
`pk`, and target query outputs `ys : Q → M` without knowing `k` or `r`. -/
@[expose] noncomputable def thresholdSim {Q : Type*} (params : Shamir.Params F Party)
    (L : Finset Party) (g : M) (hs : Q → M) (σ : L → F) (pk : M) (ys : Q → M) :
    ThresholdView F L Q M where
  corruptShares := σ
  vk := fun i => simShareInExp params L pk (fun l => σ l • g) i
  partials := fun x i => simShareInExp params L (ys x) (fun l => σ l • hs x) i

/-- **Exact pointwise threshold-view simulation**: for any fixed `k : F` and any subset `L` of
size `params.threshold`, sampling Shamir randomness `r` produces the identical `PMF` on
`ThresholdView` as sampling uniform corrupt shares `σ : L → F` and applying `thresholdSim` to
`(σ, k • g, fun x => k • hs x)`. -/
theorem eval_map_thresholdView_eq_sim {Q : Type*} [Fintype F]
    (params : Shamir.Params F Party) {L : Finset Party} (hL : L.card = params.threshold)
    (g : M) (hs : Q → M) (k : F) :
    (PMF.uniformOfFintype (Shamir.Randomness params)).map
        (fun r => thresholdView params L g hs k r) =
      (PMF.uniformOfFintype (L → F)).map
        (fun σ => thresholdSim params L g hs σ (k • g) (fun x => k • hs x)) := by
  have heq (r : Shamir.Randomness params) :
      thresholdView params L g hs k r =
        thresholdSim params L g hs (fun l => Shamir.share params r k l.val)
          (k • g) (fun x => k • hs x) := by
    refine ThresholdView.ext rfl (funext fun i => ?_) (funext fun x => funext fun i => ?_)
    · exact (simShareInExp_eq_share_smul params r k hL.ge g i).symm
    · exact (simShareInExp_eq_share_smul params r k hL.ge (hs x) i).symm
  simp_rw [heq]
  rw [show (fun r : Shamir.Randomness params =>
        thresholdSim params L g hs (fun l => Shamir.share params r k l.val)
          (k • g) (fun x => k • hs x)) =
      (fun σ : L → F => thresholdSim params L g hs σ (k • g) (fun x => k • hs x)) ∘
        (fun r l => Shamir.share params r k l.val) from rfl,
    ← PMF.map_comp, Shamir.uniformOfFintype_map_restrict_share params L hL.le k]

/-- Corollary for any unauthorized coalition `U` (`U.card ≤ params.threshold`) and fixed `k : F`:
embedding `U` into some `t`-subset `L`, `thresholdView params U` matches restricting `thresholdSim`
over `L` to `U`. -/
theorem eval_map_thresholdView_eq_sim_of_le {Q : Type*} [Fintype F]
    (params : Shamir.Params F Party) (U : Finset Party) (hU : U.card ≤ params.threshold)
    (g : M) (hs : Q → M) (k : F) :
    ∃ (L : Finset Party) (hUL : U ⊆ L) (_ : L.card = params.threshold),
      (PMF.uniformOfFintype (Shamir.Randomness params)).map
          (fun r => thresholdView params U g hs k r) =
        (PMF.uniformOfFintype (L → F)).map
          (fun σ =>
            let v := thresholdSim params L g hs σ (k • g) (fun x => k • hs x)
            ⟨fun u => v.corruptShares ⟨u.val, hUL u.property⟩, v.vk, v.partials⟩) := by
  obtain ⟨L, hUL, hL⟩ := Finset.exists_superset_card_eq hU params.threshold_lt_card.le
  refine ⟨L, hUL, hL, ?_⟩
  have hmap := congrArg (PMF.map fun v : ThresholdView F L Q M =>
      ({ corruptShares := fun u : U => v.corruptShares ⟨u.val, hUL u.property⟩
         vk := v.vk
         partials := v.partials } : ThresholdView F U Q M))
    (eval_map_thresholdView_eq_sim params hL g hs k)
  simpa only [PMF.map_comp, Function.comp_def, thresholdView] using hmap

end Simulation

section ComputationalSecurity

variable {q : ℕ} {Party X G : Type} [Fact q.Prime] [Fintype Party] [DecidableEq Party]
  [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [Module (ZMod q) G]

/-- A finite-group ROM threshold-PRF adversary under **static corruption** of `L`: `A` receives
fixed corrupt shares `σ : L → ZMod q` and all public verification keys `vk : Party → G`, and may
adaptively query `Sum.inl x` (random oracle `H(x)`) and `Sum.inr (i, x)` (party `i`'s partial
evaluation at `x`, without DLEQ proofs). -/
abbrev ThresholdPRFAdversary (L : Finset Party) (X G : Type) :=
  (L → ZMod q) → (Party → G) → ProbOracleComp (fun _ : Sum X (Party × X) => G) Bool

/-- Real threshold DDH-PRF game in the finite-group random-oracle model under static corruption
of `L`: samples uniform secret `k`, Shamir randomness `r`, and full random-oracle table `H : X → G`,
gives `A` its static corrupt shares `σ` and all `vk_i`, and answers queries with `H x` and
`Shamir.share params r k i • H x` (no Chaum–Pedersen proofs on partial replies). -/
@[expose] noncomputable def thresholdPRFRealExperiment (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (A : ThresholdPRFAdversary (q := q) L X G) :
    Experiment := do
  let k ← $ᵗ ZMod q
  let r ← $ᵗ Shamir.Randomness params
  let H ← $ᵗ (X → G)
  let σ : L → ZMod q := fun l => Shamir.share params r k l.val
  let vk : Party → G := fun i => Shamir.share params r k i • g
  (A σ vk).run fun
    | .inl x => pure (H x)
    | .inr (i, x) => pure (Shamir.share params r k i • H x)

/-- Ideal threshold DDH-PRF game in the finite-group random-oracle model: samples Shamir `(σ, vk)`
for `(k, r)`, random oracle `H : X → G`, and independent ideal table `F : X → G`, answering
`.inr (i, x)` via `simShareInExp` matching `F x`. Only when `L.card = params.threshold` does
`simShareInExp params L` interpolate a degree-`params.threshold` polynomial. -/
@[expose] noncomputable def thresholdPRFIdealExperiment (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (A : ThresholdPRFAdversary (q := q) L X G) :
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
    (L : Finset Party) (g : G) (A : ThresholdPRFAdversary (q := q) L X G) : ℝ≥0 :=
  Experiment.advantage (thresholdPRFRealExperiment params L g A)
    (thresholdPRFIdealExperiment params L g A)

/-- Explicit concrete DDH reduction from `ThresholdPRFAdversary` (no asymptotic PPT witness, tracked
in `#5293`): on input `(u, v, w)`, samples corrupt shares `σ : L → ZMod q` and independent
per-input rerandomizers `st : X → ZMod q × ZMod q` upfront, sets `(H x, y x) = ddhFixedURerandomize
q g u v w (st x).1 (st x).2`, and answers verification keys and partial queries via
`simShareInExp`. -/
@[expose] noncomputable def thresholdToDDH (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (A : ThresholdPRFAdversary (q := q) L X G)
    (u v w : G) : ProbComp Bool := do
  let σ ← $ᵗ (L → ZMod q)
  let st ← $ᵗ (X → ZMod q × ZMod q)
  let hy := fun x => ddhFixedURerandomize q g u v w (st x).1 (st x).2
  let vk : Party → G := fun i => simShareInExp params L u (fun l => σ l • g) i
  (A σ vk).run fun
    | .inl x => pure (hy x).1
    | .inr (i, x) => pure (simShareInExp params L (hy x).2 (fun l => σ l • (hy x).1) i)

private noncomputable def runSimView {L : Finset Party}
    (A : ThresholdPRFAdversary (q := q) L X G) (H : X → G)
    (v : ThresholdView (ZMod q) L X G) : Game :=
  ProbComp.eval ((A v.corruptShares v.vk).run fun
    | .inl x => pure (H x)
    | .inr (i, x) => pure (v.partials x i))

private noncomputable def simThresholdGame (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (A : ThresholdPRFAdversary (q := q) L X G)
    (u : G) (σ : L → ZMod q) (H F : X → G) : Game :=
  runSimView A H (thresholdSim params L g H σ u F)

private theorem eval_thresholdPRFReal_eq_sim (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) (g : G)
    (A : ThresholdPRFAdversary (q := q) L X G) :
    ProbComp.eval (thresholdPRFRealExperiment params L g A) =
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (L → ZMod q)).bind fun σ =>
          (PMF.uniformOfFintype (X → G)).bind fun H =>
            simThresholdGame params L g A (a • g) σ H (fun x => a • H x) := by
  simp only [thresholdPRFRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  pmf_swap with a H
  calc
    (PMF.uniformOfFintype (Shamir.Randomness params)).bind
        (fun r => runSimView A H (thresholdView params L g H a r))
      = ((PMF.uniformOfFintype (Shamir.Randomness params)).map
          (thresholdView params L g H a)).bind (runSimView A H) := by
          rw [PMF.bind_map]; rfl
    _ = ((PMF.uniformOfFintype (L → ZMod q)).map
          (fun σ => thresholdSim params L g H σ (a • g) fun x => a • H x)).bind
          (runSimView A H) := by
          rw [eval_map_thresholdView_eq_sim params hL g H a]
    _ = (PMF.uniformOfFintype (L → ZMod q)).bind
          (fun σ => simThresholdGame params L g A (a • g) σ H (fun x => a • H x)) := by
          rw [PMF.bind_map]; rfl

private theorem eval_thresholdPRFIdeal_eq_sim (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) (g : G)
    (A : ThresholdPRFAdversary (q := q) L X G) :
    ProbComp.eval (thresholdPRFIdealExperiment params L g A) =
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (L → ZMod q)).bind fun σ =>
          (PMF.uniformOfFintype (X → G)).bind fun H =>
            (PMF.uniformOfFintype (X → G)).bind fun F =>
              simThresholdGame params L g A (a • g) σ H F := by
  simp only [thresholdPRFIdealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun a => ?_)
  pmf_hoist (occ := 1) (PMF.uniformOfFintype (X → G))
  pmf_hoist (occ := 3) (PMF.uniformOfFintype (X → G))
  refine congrArg (PMF.bind (PMF.uniformOfFintype (X → G))) (funext fun H => ?_)
  have hvk (r : Shamir.Randomness params) :
      (fun i => Shamir.share params r a i • g) =
        fun i => simShareInExp params L (a • g) (fun l => Shamir.share params r a l.val • g) i :=
    funext fun i => (simShareInExp_eq_share_smul params r a hL.ge g i).symm
  have hv (r : Shamir.Randomness params) (F : X → G) :
      ProbComp.eval ((A (fun l => Shamir.share params r a l.val)
            (fun i => Shamir.share params r a i • g)).run fun
          | .inl x => pure (H x)
          | .inr (i, x) => pure (simShareInExp params L (F x)
              (fun l => Shamir.share params r a l.val • H x) i)) =
        simThresholdGame params L g A (a • g) (fun l => Shamir.share params r a l.val) H F := by
    simp only [simThresholdGame, runSimView, thresholdSim, hvk r]
  simp_rw [hv]
  change (PMF.uniformOfFintype (Shamir.Randomness params)).bind
      (fun r => (PMF.uniformOfFintype (X → G)).bind fun F =>
        simThresholdGame params L g A (a • g) (fun l => Shamir.share params r a l.val) H F) = _
  rw [show (fun r : Shamir.Randomness params =>
        (PMF.uniformOfFintype (X → G)).bind fun F =>
          simThresholdGame params L g A (a • g) (fun l => Shamir.share params r a l.val) H F) =
      (fun σ : L → ZMod q => (PMF.uniformOfFintype (X → G)).bind fun F =>
        simThresholdGame params L g A (a • g) σ H F) ∘
        (fun r l => Shamir.share params r a l.val) from rfl,
    ← PMF.bind_map, Shamir.uniformOfFintype_map_restrict_share params L hL.le a]

omit [Fintype G] in
private theorem eval_thresholdToDDH_eq_rerandomize (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) (g : G) (A : ThresholdPRFAdversary (q := q) L X G) (u v w : G) :
    ProbComp.eval (thresholdToDDH params L g A u v w) =
      (PMF.uniformOfFintype (L → ZMod q)).bind fun σ =>
        (finiteMultiDDHRerandomizeLaw q g X u v w).bind fun HF =>
          simThresholdGame params L g A u σ (fun x => (HF x).1) (fun x => (HF x).2) := by
  simp only [thresholdToDDH, finiteMultiDDHRerandomizeLaw, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.bind_map]
  rfl

private theorem eval_ddhReal_thresholdToDDH (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) {g : G}
    (hbij : Function.Bijective fun c : ZMod q => c • g)
    (A : ThresholdPRFAdversary (q := q) L X G) :
    ProbComp.eval (ddhRealExperiment q g (thresholdToDDH params L g A)) =
      ProbComp.eval (thresholdPRFRealExperiment params L g A) := by
  have : Nonempty G := ⟨g⟩
  rw [eval_ddhRealExperiment, eval_thresholdPRFReal_eq_sim params hL g A]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun a => ?_)
  simp_rw [eval_thresholdToDDH_eq_rerandomize, finiteMultiDDHRerandomizeLaw_real,
    finiteMultiDDHRealTupleLaw, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_const]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (L → ZMod q))) (funext fun σ => ?_)
  exact PMF.uniformOfFintype_bind_bijective
    (Equiv.piCongrRight fun _ => Equiv.ofBijective _ hbij).bijective
    fun _ => by simp only [mul_smul]; rfl

private theorem eval_ddhRandom_inner_eq_ideal (params : Shamir.Params (ZMod q) Party)
    (L : Finset Party) {g : G} (hbij : Function.Bijective fun c : ZMod q => c • g)
    (A : ThresholdPRFAdversary (q := q) L X G) (a b : ZMod q)
    {c : ZMod q} (hc : c ≠ a * b) :
    (PMF.uniformOfFintype (L → ZMod q)).bind (fun σ =>
      (finiteMultiDDHRerandomizeLaw q g X (a • g) (b • g) (c • g)).bind fun HF =>
        simThresholdGame params L g A (a • g) σ (fun x => (HF x).1) (fun x => (HF x).2)) =
      (PMF.uniformOfFintype (L → ZMod q)).bind fun σ =>
        (PMF.uniformOfFintype (X → G)).bind fun H =>
          (PMF.uniformOfFintype (X → G)).bind fun F =>
            simThresholdGame params L g A (a • g) σ H F := by
  have : Nonempty G := ⟨g⟩
  refine congrArg (PMF.bind (PMF.uniformOfFintype (L → ZMod q))) (funext fun σ => ?_)
  rw [finiteMultiDDHRerandomizeLaw_random q g X hc, finiteMultiDDHRandomTupleLaw, PMF.bind_map]
  dsimp only [Function.comp_def]
  let eG := Equiv.ofBijective _ hbij
  have hbijProd :
      Function.Bijective
        (fun B : X → ZMod q × ZMod q => fun x => (eG (B x).1, eG (B x).2)) :=
    (Equiv.piCongrRight fun _ => Equiv.prodCongr eG eG).bijective
  have heq :
      (PMF.uniformOfFintype (X → ZMod q × ZMod q)).bind (fun B =>
          simThresholdGame params L g A (a • g) σ (fun x => (B x).1 • g) (fun x => (B x).2 • g)) =
        (PMF.uniformOfFintype (X → G × G)).bind fun HF =>
          simThresholdGame params L g A (a • g) σ (fun x => (HF x).1) (fun x => (HF x).2) :=
    PMF.uniformOfFintype_bind_bijective hbijProd fun _ => rfl
  rw [heq, ← PMF.uniformOfFintype_map_equiv (Equiv.arrowProdEquivProdArrow X (fun _ => G)
    (fun _ => G)).symm, PMF.bind_map, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map]
  rfl

/-- **Concrete fixed-group ROM threshold DDH-PRF reduction lemma** (without an asymptotic PPT
efficiency witness for `thresholdToDDH`, tracked under `#5293`): for any finite `ZMod q`-module
`G` of prime order `q` generated by `g ≠ 0` (`Fintype.card G = q`) and statically corrupt subset `L`
of size `params.threshold`, the adaptive-oracle advantage of `A` is at most
`ddhAdvantage q g (thresholdToDDH params L g A) + 1 / q`. -/
theorem thresholdPRFAdvantage_le_ddhAdvantage_add (params : Shamir.Params (ZMod q) Party)
    {L : Finset Party} (hL : L.card = params.threshold) {g : G} (hg : g ≠ 0)
    (hcard : Fintype.card G = q) (A : ThresholdPRFAdversary (q := q) L X G) :
    thresholdPRFAdvantage params L g A ≤
      ddhAdvantage q g (thresholdToDDH params L g A) + 1 / (q : ℝ≥0) := by
  have hbij : Function.Bijective fun c : ZMod q => c • g :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨smul_left_injective (ZMod q) hg, by rw [ZMod.card, hcard]⟩
  have hreal := eval_ddhReal_thresholdToDDH params hL hbij A
  have hrand :
      Game.advantage
          (ProbComp.eval (ddhRandomExperiment q g (thresholdToDDH params L g A)))
          (ProbComp.eval (thresholdPRFIdealExperiment params L g A)) ≤ 1 / (q : ℝ≥0) := by
    rw [eval_ddhRandomExperiment, eval_thresholdPRFIdeal_eq_sim params hL g A]
    simp_rw [eval_thresholdToDDH_eq_rerandomize]
    refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_
    rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod q))
      ((PMF.uniformOfFintype (L → ZMod q)).bind _)]
    refine Game.advantage_bind_le_nnreal _ _ _ fun b => ?_
    simpa only [ZMod.card, one_div] using Game.advantage_bind_uniformOfFintype_of_ne_le (a * b)
      (fun c => (PMF.uniformOfFintype (L → ZMod q)).bind fun σ =>
        (finiteMultiDDHRerandomizeLaw q g X (a • g) (b • g) (c • g)).bind fun HF =>
          simThresholdGame params L g A (a • g) σ (fun x => (HF x).1) (fun x => (HF x).2))
      _ (fun c hc => eval_ddhRandom_inner_eq_ideal params L hbij A a b hc)
  unfold thresholdPRFAdvantage ddhAdvantage Experiment.advantage
  rw [← hreal]
  game_trans [ProbComp.eval (ddhRandomExperiment q g (thresholdToDDH params L g A))]
    using [le_rfl, hrand]

end ComputationalSecurity

end Cslib.Crypto.Protocols.ThresholdPRF
