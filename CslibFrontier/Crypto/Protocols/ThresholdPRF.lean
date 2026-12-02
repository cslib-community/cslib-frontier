/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Probability.PMF.Bind

/-!
# Naor–Pinkas–Reingold Distributed Threshold DDH-PRF Core

This module formalizes the algebraic combination, Chaum–Pedersen partial-evaluation verification,
key-additive homomorphism, and unauthorized-coalition secrecy core of the `(t + 1)`-out-of-`n`
distributed DDH-based pseudorandom function `F_k(x) = k • H(x)` of Moni Naor, Benny Pinkas, and
Omer Reingold (*Distributed Pseudo-Random Functions and KDCs*, EUROCRYPT 1999).

Working additively in a `ZMod q`-module `G` (`[Fact q.Prime]` where field operations are used) over
`Shamir.Params (ZMod q) Party`:
* `eval q k H x := k • H x` evaluates the PRF on input `x` under secret key `k`;
* `vkShare q g skShare := skShare • g` commits to a server's Shamir key share against base `g`;
* `partialEval q skShare H x := skShare • H x` computes party `i`'s partial evaluation;
* `combine params S partials` interpolates partials in the exponent using
  `Shamir.Polynomial.lagrangeWeightAtZero`.

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdPRF.eval`: target PRF evaluation `k • H x`.
* `Cslib.Crypto.Protocols.ThresholdPRF.vkShare`: verification key share `skShare • g`.
* `Cslib.Crypto.Protocols.ThresholdPRF.partialEval`: party partial PRF evaluation `skShare • H x`.
* `Cslib.Crypto.Protocols.ThresholdPRF.combine`: Lagrange-in-the-exponent combination across a
  coalition `S : Finset Party`.

## Main results

* `Cslib.Crypto.Protocols.ThresholdPRF.combine_partialEval_eq_eval`,
  `Cslib.Crypto.Protocols.ThresholdPRF.combine_eq_eval_of_eqOn`,
  `Cslib.Crypto.Protocols.ThresholdPRF.combine_quorum_independent`: every authorized coalition
  (`params.threshold + 1 ≤ S.card`) recovers `eval k H x` independently of quorum choice or
  external shares.
* `Cslib.Crypto.Protocols.ThresholdPRF.combine_update_eq_add`,
  `Cslib.Crypto.Protocols.ThresholdPRF.combine_corrupted_shift`: corrupting a single member
  `j ∈ S` by `δ ≠ 0` strictly shifts `combine` away from `eval k H x`.
* `Cslib.Crypto.Protocols.ThresholdPRF.partialEval_eq_of_chaumPedersen_fork`,
  `Cslib.Crypto.Protocols.ThresholdPRF.combine_eq_eval_of_verified_forks`: reusing
  `SigmaProtocol.chaumPedersen`, accepting rewinding forks against honest verification keys
  `vkShare g skShare` (`g ≠ 0`) certify partial evaluations and yield `eval k H x`.
* `Cslib.Crypto.Protocols.ThresholdPRF.eval_add`,
  `Cslib.Crypto.Protocols.ThresholdPRF.combine_add`,
  `Cslib.Crypto.Protocols.ThresholdPRF.combine_partialEval_add_eq_eval_add`: key-additive
  homomorphism across independent dealers.
* `Cslib.Crypto.Protocols.ThresholdPRF.map_coalitionShares_eval_eq`,
  `Cslib.Crypto.Protocols.ThresholdPRF.map_coalitionShares_eval_uniform`: for any unauthorized
  coalition `U` (`U.card ≤ params.threshold`) and uniform `(k, r)`, `eval k H x` is independent of
  `U`'s Shamir shares (and jointly uniform on `(U → ZMod q) × G` when `H x ≠ 0` and
  `Fintype.card G = q`).

## Scope

* This module covers the algebraic threshold-combination, interactive Chaum–Pedersen verification,
  and finite-type unauthorized-coalition `PMF` secrecy properties of Naor, Pinkas, and Reingold
  (EUROCRYPT 1999).
* `combine_eq_eval_of_verified_forks` accepts Chaum–Pedersen rewinding forks on `S` as proof inputs
  rather than formalizing an interactive adversary or non-interactive Fiat–Shamir DLEQ proof.
* Computational DDH pseudorandomness, random-oracle modeling of `H`, proactive resharing / DKG
  setup, and polynomial-time encodings are out of scope. Degenerate cases (`g = 0` making
  `vkShare = 0` match every scalar, and `H x = 0` collapsing `eval = 0`) are excluded only where
  explicitly hypothesized (`g ≠ 0`, `H x ≠ 0`).
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdPRF

open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability

section Definitions

variable {Party X G : Type*} [AddCommGroup G]

/-- Threshold DDH-PRF evaluation `eval q k H x = k • H x` (Naor–Pinkas–Reingold, written
additively). -/
@[expose] def eval (q : ℕ) [Module (ZMod q) G] (k : ZMod q) (H : X → G) (x : X) : G :=
  k • H x

/-- Party verification-key share `vkShare q g skShare = skShare • g` committed against generator
`g`. -/
@[expose] def vkShare (q : ℕ) [Module (ZMod q) G] (g : G) (skShare : ZMod q) : G :=
  skShare • g

/-- Party partial PRF evaluation `partialEval q skShare H x = skShare • H x`. -/
@[expose] def partialEval (q : ℕ) [Module (ZMod q) G] (skShare : ZMod q) (H : X → G) (x : X) :
    G :=
  skShare • H x

/-- Lagrange-in-the-exponent combination across coalition `S : Finset Party`: sums
`lagrangeWeightAtZero (fun i : S => params.point i) i • partials i`. -/
@[expose] noncomputable def combine {q : ℕ} [Fact q.Prime] [Fintype Party] [Module (ZMod q) G]
    (params : Shamir.Params (ZMod q) Party) (S : Finset Party) (partials : Party → G) : G :=
  ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) i • partials i

end Definitions

section Combination

variable {q : ℕ} {Party X G : Type*} [Fact q.Prime] [Fintype Party]
  [AddCommGroup G] [Module (ZMod q) G]

/-- Exact threshold combination: any authorized coalition `S` (`params.threshold + 1 ≤ S.card`)
combining honest partial evaluations under `Shamir.share params r k` recovers `eval q k H x`. -/
theorem combine_partialEval_eq_eval (params : Shamir.Params (ZMod q) Party)
    (r : Shamir.Randomness params) (k : ZMod q) {S : Finset Party}
    (hs : Shamir.authorized params S) (H : X → G) (x : X) :
    combine params S (fun i => partialEval q (Shamir.share params r k i) H x) = eval q k H x :=
  Shamir.sum_lagrangeWeightAtZero_smul_share_smul params r k hs (H x)

/-- Consistent-subspace extension: `combine params S partials` recovers `eval q k H x` whenever
`partials` agrees with honest partial evaluations on an authorized subset `S`, regardless of values
outside `S`. -/
theorem combine_eq_eval_of_eqOn (params : Shamir.Params (ZMod q) Party)
    (r : Shamir.Randomness params) (k : ZMod q) {S : Finset Party}
    (hs : Shamir.authorized params S) (H : X → G) (x : X) {partials : Party → G}
    (hagree : ∀ i ∈ S, partials i = partialEval q (Shamir.share params r k i) H x) :
    combine params S partials = eval q k H x := by
  have hsum :
      combine params S partials =
        combine params S (fun i => partialEval q (Shamir.share params r k i) H x) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hagree i.val i.property]
  rw [hsum, combine_partialEval_eq_eval params r k hs H x]

/-- Quorum independence: any two authorized subsets `S₁` and `S₂` produce the exact same combined
PRF evaluation on honest partial evaluations. -/
theorem combine_quorum_independent (params : Shamir.Params (ZMod q) Party)
    (r : Shamir.Randomness params) (k : ZMod q) {S₁ S₂ : Finset Party}
    (hs₁ : Shamir.authorized params S₁) (hs₂ : Shamir.authorized params S₂)
    (H : X → G) (x : X) :
    combine params S₁ (fun i => partialEval q (Shamir.share params r k i) H x) =
      combine params S₂ (fun i => partialEval q (Shamir.share params r k i) H x) := by
  rw [combine_partialEval_eq_eval params r k hs₁ H x,
    combine_partialEval_eq_eval params r k hs₂ H x]

/-- Shifting party `j ∈ S`'s partial evaluation by `δ` shifts `combine params S` by the
corresponding Lagrange-weighted offset. -/
theorem combine_update_eq_add [DecidableEq Party] (params : Shamir.Params (ZMod q) Party)
    (S : Finset Party) (partials : Party → G) {j : Party} (hj : j ∈ S) (δ : G) :
    combine params S (Function.update partials j (partials j + δ)) =
      combine params S partials +
        Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) ⟨j, hj⟩ • δ := by
  classical
  unfold combine
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨j, hj⟩ : S)),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨j, hj⟩ : S))]
  simp only [Function.update_self, smul_add]
  have hrest :
      ∑ i ∈ Finset.univ.erase (⟨j, hj⟩ : S),
          Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) i •
            Function.update partials j (partials j + δ) i.val =
        ∑ i ∈ Finset.univ.erase (⟨j, hj⟩ : S),
          Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) i •
            partials i.val := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i.val ≠ j := fun h =>
      (Finset.ne_of_mem_erase hi) (Subtype.ext h)
    rw [Function.update_of_ne hne]
  rw [hrest]
  abel

/-- Any nonzero corruption `δ ≠ 0` of a single partial evaluation inside an authorized coalition
`S` strictly changes the combined output away from `eval q k H x`, because every Shamir Lagrange
weight at `0` on `S` is nonzero. -/
theorem combine_corrupted_shift [DecidableEq Party] (params : Shamir.Params (ZMod q) Party)
    (r : Shamir.Randomness params) (k : ZMod q) {S : Finset Party}
    (hs : Shamir.authorized params S) (H : X → G) (x : X) {j : Party} (hj : j ∈ S)
    {δ : G} (hδ : δ ≠ 0) :
    combine params S
        (Function.update (fun i => partialEval q (Shamir.share params r k i) H x) j
          (partialEval q (Shamir.share params r k j) H x + δ)) ≠
      eval q k H x := by
  rw [combine_update_eq_add params S _ hj, combine_partialEval_eq_eval params r k hs H x]
  intro heq
  have hzero :
      Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) ⟨j, hj⟩ • δ = 0 := by
    simpa using congrArg (· - eval q k H x) heq
  have hinj : Function.Injective (fun i : S => params.point i) := fun a b h =>
    Subtype.ext (params.point_injective h)
  have hnz : Shamir.Polynomial.lagrangeWeightAtZero (fun i : S => params.point i) ⟨j, hj⟩ ≠ 0 :=
    Shamir.Polynomial.lagrangeWeightAtZero_ne_zero hinj (fun i => params.point_nonzero i.val)
      ⟨j, hj⟩
  rcases smul_eq_zero.mp hzero with hw | hδ0
  · exact hnz hw
  · exact hδ hδ0

end Combination

section Verification

variable {q : ℕ} {G X C : Type} [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G] (ι : C ↪ ZMod q)

/-- Chaum–Pedersen fork soundness for a partial PRF evaluation: when `g ≠ 0` and
`vk = vkShare q g skShare`, any two accepting `SigmaProtocol.chaumPedersen ι g` conversations on
`(H x, vk, y)` sharing a commitment with distinct challenges `c₁ ≠ c₂` force
`y = partialEval q skShare H x`. -/
theorem partialEval_eq_of_chaumPedersen_fork {g : G} (hg : g ≠ 0) (H : X → G) (x : X)
    (skShare : ZMod q) {y : G} {t : G × G} {c₁ c₂ : C} {z₁ z₂ : ZMod q}
    (hc : c₁ ≠ c₂)
    (hacc₁ : (SigmaProtocol.chaumPedersen ι g).Accepts (H x, vkShare q g skShare, y) t c₁ z₁)
    (hacc₂ : (SigmaProtocol.chaumPedersen ι g).Accepts (H x, vkShare q g skShare, y) t c₂ z₂) :
    y = partialEval q skShare H x := by
  obtain ⟨hvk, hy⟩ := SigmaProtocol.chaumPedersen_specialSoundness (ι := ι) (g := g)
    (H x, vkShare q g skShare, y) t c₁ z₁ c₂ z₂ hc hacc₁ hacc₂
  have hsub : (SigmaProtocol.linearExtract ι (H x, vkShare q g skShare, y) t c₁ z₁ c₂ z₂ -
      skShare) • g = 0 := by
    rw [sub_smul, hvk, vkShare, sub_self]
  have hβ :
      SigmaProtocol.linearExtract ι (H x, vkShare q g skShare, y) t c₁ z₁ c₂ z₂ = skShare := by
    rcases smul_eq_zero.mp hsub with h0 | hg0
    · exact sub_eq_zero.mp h0
    · exact absurd hg0 hg
  rw [← hy, hβ, partialEval]

/-- Robust combination from verified Chaum–Pedersen rewinding forks: given an authorized
coalition `S` and an accepting distinct-challenge fork on `partials i` against honest
verification keys `vkShare q g (Shamir.share params r k i)` (`g ≠ 0`) for every `i ∈ S`, combining
`partials` across `S` recovers `eval q k H x`. -/
theorem combine_eq_eval_of_verified_forks {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod q) Party) (r : Shamir.Randomness params) (k : ZMod q)
    {g : G} (hg : g ≠ 0) (H : X → G) (x : X) {S : Finset Party}
    (hs : Shamir.authorized params S) (partials : Party → G)
    (hforks : ∀ i ∈ S, ∃ (t : G × G) (c₁ c₂ : C) (z₁ z₂ : ZMod q), c₁ ≠ c₂ ∧
      (SigmaProtocol.chaumPedersen ι g).Accepts
        (H x, vkShare q g (Shamir.share params r k i), partials i) t c₁ z₁ ∧
      (SigmaProtocol.chaumPedersen ι g).Accepts
        (H x, vkShare q g (Shamir.share params r k i), partials i) t c₂ z₂) :
    combine params S partials = eval q k H x := by
  refine combine_eq_eval_of_eqOn params r k hs H x fun i hi => ?_
  obtain ⟨t, c₁, c₂, z₁, z₂, hc, hacc₁, hacc₂⟩ := hforks i hi
  exact partialEval_eq_of_chaumPedersen_fork ι hg H x (Shamir.share params r k i) hc hacc₁ hacc₂

end Verification

section HomomorphismAndPrivacy

variable {q : ℕ} {Party X G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Key-additive homomorphism of `eval`: adding two PRF keys adds their evaluations pointwise. -/
theorem eval_add (k₁ k₂ : ZMod q) (H : X → G) (x : X) :
    eval q (k₁ + k₂) H x = eval q k₁ H x + eval q k₂ H x :=
  add_smul k₁ k₂ (H x)

/-- Pointwise additivity of `combine` over arbitrary partial-evaluation vectors. -/
theorem combine_add [Fact q.Prime] [Fintype Party] (params : Shamir.Params (ZMod q) Party)
    (S : Finset Party) (partials₁ partials₂ : Party → G) :
    combine params S (partials₁ + partials₂) =
      combine params S partials₁ + combine params S partials₂ := by
  simp only [combine, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Distributed key-additive combination: combining pointwise-summed partial evaluations of two
independent Shamir sharings `(r₁, k₁)` and `(r₂, k₂)` over any authorized coalition `S` equals
`eval q (k₁ + k₂) H x = eval q k₁ H x + eval q k₂ H x`. -/
theorem combine_partialEval_add_eq_eval_add [Fact q.Prime] [Fintype Party]
    (params : Shamir.Params (ZMod q) Party) (r₁ r₂ : Shamir.Randomness params)
    (k₁ k₂ : ZMod q) {S : Finset Party} (hs : Shamir.authorized params S)
    (H : X → G) (x : X) :
    combine params S
        (fun i =>
          partialEval q (Shamir.share params r₁ k₁ i) H x +
            partialEval q (Shamir.share params r₂ k₂ i) H x) =
      eval q (k₁ + k₂) H x := by
  have hsum :
      (fun i =>
          partialEval q (Shamir.share params r₁ k₁ i) H x +
            partialEval q (Shamir.share params r₂ k₂ i) H x) =
        (fun i => partialEval q (Shamir.share params r₁ k₁ i) H x) +
          (fun i => partialEval q (Shamir.share params r₂ k₂ i) H x) := rfl
  rw [hsum, combine_add, combine_partialEval_eq_eval params r₁ k₁ hs H x,
    combine_partialEval_eq_eval params r₂ k₂ hs H x, eval_add]

/-- **Joint unauthorized-coalition secrecy**: for any coalition `U` of size at most
`params.threshold` (`[Fact q.Prime]`) and uniformly chosen `(k, r)`, the joint distribution of
`(U's Shamir shares, eval q k H x)` factors as independent `PMF.uniformOfFintype (U → ZMod q)` and
`(PMF.uniformOfFintype (ZMod q)).map (fun k => eval q k H x)`. -/
theorem map_coalitionShares_eval_eq [Fact q.Prime] [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) (U : Finset Party)
    (hU : U.card ≤ params.threshold) (H : X → G) (x : X) :
    (PMF.uniformOfFintype (ZMod q × Shamir.Randomness params)).map
        (fun ⟨k, r⟩ => (fun i : U => Shamir.share params r k i, eval q k H x)) =
      (PMF.uniformOfFintype (U → ZMod q)).bind fun σ =>
        ((PMF.uniformOfFintype (ZMod q)).map fun k => eval q k H x).map fun y => (σ, y) := by
  have hbind :
      (PMF.uniformOfFintype (ZMod q × Shamir.Randomness params)).map
          (fun ⟨k, r⟩ => (fun i : U => Shamir.share params r k i, eval q k H x)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun k =>
          (PMF.uniformOfFintype (Shamir.Randomness params)).map
            fun r => (fun i : U => Shamir.share params r k i, eval q k H x) := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod, _root_.PMF.map_bind]
    congr 1
    funext k
    rw [_root_.PMF.map_comp]
    rfl
  rw [hbind]
  have hinner : ∀ k : ZMod q,
      (PMF.uniformOfFintype (Shamir.Randomness params)).map
          (fun r => (fun i : U => Shamir.share params r k i, eval q k H x)) =
        (PMF.uniformOfFintype (U → ZMod q)).map fun σ => (σ, eval q k H x) := by
    intro k
    have hcomp :
        (fun r : Shamir.Randomness params =>
            (fun i : U => Shamir.share params r k i, eval q k H x)) =
          (fun σ : U → ZMod q => (σ, eval q k H x)) ∘
            (fun r (i : U) => Shamir.share params r k i) := rfl
    rw [hcomp, ← _root_.PMF.map_comp,
      Shamir.uniformOfFintype_map_restrict_share params U hU k]
  simp_rw [hinner, ← _root_.PMF.bind_pure_comp, Function.comp_def]
  rw [_root_.PMF.bind_comm]
  congr 1
  funext σ
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind]

/-- **Joint unauthorized-coalition uniformity** when `H x ≠ 0` and `Fintype.card G = q`: under
uniform `(k, r)`, `(U's Shamir shares, eval q k H x)` is jointly uniform over `(U → ZMod q) × G`. -/
theorem map_coalitionShares_eval_uniform [Fact q.Prime] [Fintype Party] [DecidableEq Party]
    [Fintype G] (params : Shamir.Params (ZMod q) Party) (U : Finset Party)
    (hU : U.card ≤ params.threshold) (H : X → G) (x : X)
    (hx : H x ≠ 0) (hcard : Fintype.card G = q) :
    (PMF.uniformOfFintype (ZMod q × Shamir.Randomness params)).map
        (fun ⟨k, r⟩ => (fun i : U => Shamir.share params r k i, eval q k H x)) =
      PMF.uniformOfFintype ((U → ZMod q) × G) := by
  have hinj : Function.Injective (fun k : ZMod q => eval q k H x) := by
    intro a b hab
    have h0 : (a - b) • H x = 0 := by
      dsimp only [eval] at hab
      rw [sub_smul, hab, sub_self]
    rcases smul_eq_zero.mp h0 with hab0 | hx0
    · exact sub_eq_zero.mp hab0
    · exact absurd hx0 hx
  have hbij : Function.Bijective (fun k : ZMod q => eval q k H x) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [ZMod.card, hcard]⟩
  have heval_unif :
      (PMF.uniformOfFintype (ZMod q)).map (fun k => eval q k H x) =
        PMF.uniformOfFintype G :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)
  have hnonempty : Nonempty G := ⟨H x⟩
  rw [map_coalitionShares_eval_eq params U hU H x, heval_unif]
  exact Cslib.Probability.PMF.uniformOfFintype_prod _ _

end HomomorphismAndPrivacy

end Cslib.Crypto.Protocols.ThresholdPRF
