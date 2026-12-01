/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Beaver
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.FieldTheory.Finite.Basic

/-!
# Beaver Squaring Triples, One-Opening Squaring, SPDZ Lifting, and Odd-Prime Random Bits

This module formalizes Beaver squaring preprocessing pairs `(r, r²)` and their online MPC and
random-bit applications over `ZMod p` ([Beaver1991]; [DamgardPastroSmartZakarias2012]):

1. **Squaring Triple Share Structure and Ideal Preprocessing (`SquareShare`, `sampleSquareShares`,
   `squareTripleFunctionality`, `squareTripleSpec`, `squareTripleWorld`):** per-party additive
   shares `(r_i, s_i)` over `ZMod p` conditioned on `∑ i, s_i = (∑ i, r_i) * (∑ i, r_i)`, with
   proper-coalition marginal uniformity (`eval_restrict_sampleSquareShares`).
2. **One-Opening Online Squaring (`localMaskedSquareOpening`, `beaverSquareShare`,
   `sum_beaverSquareShare_eq_sq`, `eval_maskedSquareOpening_eq_uniform`):** opening the single
   masked difference `d = x - r` (half the broadcast cost of general multiplication triples) lets
   each party locally compute an additive share of `x² = d² + 2 * d * r + r²`. We prove exact
   correctness over any `[CommRing R]` and exact marginal uniformity of `d` over `ZMod p`.
3. **Synchronous `m`-Party Online Squaring Protocol (`beaverSquareProtocol`,
   `sharedSquareFunctionality`, `beaverSquareSim`, `perfectSemiHonestPrivateProper_beaverSquare`):**
   protocol over `CslibFrontier.Crypto.Protocols.MPC.Basic` in the `squareTripleSpec`-hybrid
   model, proved `PerfectSemiHonestPrivateProper` against every proper static coalition
   `I ≠ Finset.univ`.
4. **SPDZ Authenticated Squaring and Sacrifice Checks (`AuthSquare`, `authSquareOnline`,
   `authSquareSacrificePair`, `authSquareSacrificeTriple`):** lifting
   [DamgardPastroSmartZakarias2012] `AuthShare` linearity to one-opening squaring (preserving
   `AuthShare.Valid`), plus pair-against-pair (`≤ 2 / q`) and pair-against-triple (`= 1 / q`)
   fields `ZMod q` ([DamgardKellerLarraiaPastroSchollSmart2013]).
5. **Odd-Prime Random-Bit Generation (`canonicalSqrt`, `randBitOfSquare`, `randBitShare`,
   `randBitAuthShare`, `eval_unitSquare_and_randBit_eq`):** given nonzero `r ∈ (ZMod q)ˣ` and
   opened `s = r²` in an odd prime field `ZMod q`, choosing a square root `c` with `c² = s` yields
   `b = (c⁻¹ * r + 1) * 2⁻¹ ∈ {0, 1}` whose joint distribution with `s` factors as an exact
   product `(SquareRooted q) × Bool`, so `b` is uniform in `{0, 1}` even conditioned on `s = r²`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.SquareShare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.sampleSquareShares`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.squareTripleFunctionality`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.squareTripleSpec`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.squareTripleWorld`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.localMaskedSquareOpening`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.beaverSquareShare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.sharedSquareFunctionality`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.beaverSquareProtocol`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.beaverSquareSim`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.AuthSquare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.authSquareOnline`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.authSquareSacrificePair`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.squareSacrificePairGame`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.authSquareSacrificeTriple`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.squareSacrificeTripleGame`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.canonicalSqrt`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.randBitOfSquare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.SquareRooted`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.randBitShare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.randBitAuthShare`

## Main results

* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.eval_restrict_sampleSquareShares`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.sum_beaverSquareShare_eq_sq`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.eval_maskedSquareOpening_eq_uniform`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.sum_output_beaverSquareProtocol`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.perfectSemiHonestPrivateProper_beaverSquare`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.Valid.authSquareOnline`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.secret_authSquareOnline_eq_sq`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.probability_squareSacrificePairGame_le`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.probability_squareSacrificeTripleGame_eq`
* `Cslib.Crypto.Protocols.MPC.BeaverSquaring.randBitOfSquare_mem_zero_one`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.eval_unitSquare_and_randBit_eq`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.eval_randBitOfSquare_uniform`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.Valid.randBitAuthShare`,
  `Cslib.Crypto.Protocols.MPC.BeaverSquaring.secret_randBitAuthShare_eq`

## References

* [D. Beaver, *Efficient Multiparty Protocols Using Circuit Randomization*][Beaver1991].
* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
* [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical Covertly
  Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.BeaverSquaring

open Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped ENNReal NNReal

/-! ### 1. Squaring share structure and ideal preprocessing -/

/-- One party's additive share `(r, s)` of a Beaver squaring pair `s = r * r` over `R`. -/
@[ext] structure SquareShare (R : Type) where
  /-- Additive share of the random mask `r`. -/
  r : R
  /-- Additive share of the squared mask `s = r * r`. -/
  s : R
  deriving DecidableEq, Fintype, Inhabited, Repr

/-- Sample `m`-party additive shares `([r], [r²])` over `ZMod p`. -/
noncomputable def sampleSquareShares (p m : ℕ) [NeZero p] :
    ProbComp (Fin m → SquareShare (ZMod p)) := do
  let r ← ProbComp.uniform (Fin m → ZMod p)
  let s ← ProbComp.sampleAdditiveShares m ((∑ i : Fin m, r i) * (∑ i : Fin m, r i))
  return fun i => ⟨r i, s i⟩

/-- Randomized `m`-party Beaver squaring pair preprocessing functionality over `ZMod p`. -/
noncomputable def squareTripleFunctionality (p m : ℕ) [NeZero p] :
    Functionality m (fun _ => Unit) (fun _ => SquareShare (ZMod p)) := fun _ =>
  sampleSquareShares p m

/-- `m`-ary oracle specification for Beaver squaring preprocessing over `ZMod p`. -/
@[expose, reducible] def squareTripleSpec (p m : ℕ) : MultiOracleSpec where
  Op := Unit
  arity _ := m
  Query _ _ := Unit
  Answer _ _ := SquareShare (ZMod p)

/-- Ideal memoryless world for `squareTripleSpec p m` backed by `squareTripleFunctionality p m`. -/
noncomputable def squareTripleWorld (p m : ℕ) [NeZero p] :
    MultiOracleWorld (squareTripleSpec p m) :=
  fun _ q => squareTripleFunctionality p m q

/-- Support characterization for `sampleSquareShares`: an `m`-tuple lies in the support if and
only if `∑ i, (t i).s = (∑ i, (t i).r) * (∑ i, (t i).r)`. -/
theorem mem_support_sampleSquareShares_iff {p m : ℕ} [NeZero p] [NeZero m]
    (t : Fin m → SquareShare (ZMod p)) :
    t ∈ (ProbComp.eval (sampleSquareShares p m)).support ↔
      (∑ i : Fin m, (t i).s) = (∑ i : Fin m, (t i).r) * (∑ i : Fin m, (t i).r) := by
  simp only [sampleSquareShares, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    ProbComp.mem_support_sampleAdditiveShares_iff]
  constructor
  · rintro ⟨r, _, s, hs, rfl⟩
    exact hs
  · intro hs
    refine ⟨fun i => (t i).r, by simp [PMF.mem_support_iff], fun i => (t i).s, hs, ?_⟩
    ext i <;> rfl

/-- Every tuple in the support of `sampleSquareShares p m` satisfies `∑ i, s_i = (∑ i, r_i)²`. -/
theorem sum_s_of_mem_support_sampleSquareShares {p m : ℕ} [NeZero p] [NeZero m]
    {t : Fin m → SquareShare (ZMod p)}
    (ht : t ∈ (ProbComp.eval (sampleSquareShares p m)).support) :
    (∑ i : Fin m, (t i).s) = (∑ i : Fin m, (t i).r) * (∑ i : Fin m, (t i).r) :=
  (mem_support_sampleSquareShares_iff t).mp ht

/-- For every proper coalition `I ≠ Finset.univ`, the marginal distribution of `I`'s squaring
shares in `sampleSquareShares p m` is uniform on `(i : I) → SquareShare (ZMod p)`. -/
theorem eval_restrict_sampleSquareShares {p m : ℕ} [NeZero p]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) :
    (ProbComp.eval (sampleSquareShares p m)).map I.restrict =
      PMF.uniformOfFintype ((i : I) → SquareShare (ZMod p)) := by
  obtain ⟨j₀, _⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hI)
  have : NeZero m := ⟨Nat.ne_of_gt j₀.pos⟩
  simp only [sampleSquareShares, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_uniform, PMF.map_bind, PMF.map_comp]
  have hs : ∀ (r : Fin m → ZMod p),
      (ProbComp.eval
        (ProbComp.sampleAdditiveShares m ((∑ i : Fin m, r i) * (∑ i : Fin m, r i)))).map
        (I.restrict ∘ fun (s : Fin m → ZMod p) (i : Fin m) =>
          (⟨r i, s i⟩ : SquareShare (ZMod p))) =
      (PMF.uniformOfFintype ((i : I) → ZMod p)).map
        (fun sI (i : I) => (⟨I.restrict r i, sI i⟩ : SquareShare (ZMod p))) := by
    intro r
    rw [← ProbComp.eval_restrict_sampleAdditiveShares I hI
      ((∑ i : Fin m, r i) * (∑ i : Fin m, r i)), PMF.map_comp]
    rfl
  simp_rw [hs]
  rw [PMF.uniformOfFintype_pi_bind_restrict (π := fun _ => ZMod p) I (fun rI =>
    (PMF.uniformOfFintype ((i : I) → ZMod p)).map fun sI (i : I) =>
      (⟨rI i, sI i⟩ : SquareShare (ZMod p)))]
  rw [PMF.uniformOfFintype_bind_map]
  let e : (((i : I) → ZMod p) × ((i : I) → ZMod p)) ≃
      ((i : I) → SquareShare (ZMod p)) :=
    { toFun := fun ⟨rI, sI⟩ i => ⟨rI i, sI i⟩
      invFun := fun t => (fun i => (t i).r, fun i => (t i).s)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun t => by ext i <;> rfl }
  exact PMF.uniformOfFintype_map_equiv e

/-! ### 2. One-opening Beaver squaring formula and opening uniformity -/

/-- Party `i`'s single masked opening share `x_i - r_i` for Beaver squaring. -/
@[expose] def localMaskedSquareOpening {R : Type} [Sub R] (x : R) (t : SquareShare R) : R :=
  x - t.r

/-- Party `i`'s local Beaver squaring output share given the single public reconstructed opening
`d = ∑ j, (x_j - r_j)` and party `i`'s squaring share `t = (r_i, s_i)`: party `0` adds `d * d`
to `2 * d * r_i + s_i`. -/
@[expose] def beaverSquareShare {R : Type} [CommRing R] {m : ℕ}
    (i : Fin m) (d : R) (t : SquareShare R) : R :=
  (if i.val = 0 then d * d else 0) + 2 * d * t.r + t.s

/-- Sum of `beaverSquareShare` across all `m` parties (`m > 0`). -/
theorem sum_beaverSquareShare {R : Type} [CommRing R] {m : ℕ} [NeZero m]
    (d : R) (t : Fin m → SquareShare R) :
    (∑ i : Fin m, beaverSquareShare i d (t i)) =
      d * d + 2 * d * (∑ i : Fin m, (t i).r) + ∑ i : Fin m, (t i).s := by
  have hsum : (∑ i : Fin m, 2 * d * (t i).r) = 2 * d * ∑ i : Fin m, (t i).r := by
    rw [← Finset.mul_sum]
  simp only [beaverSquareShare, Fin.val_eq_zero_iff, Finset.sum_add_distrib, hsum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact one-opening squaring correctness over any commutative ring `R`: when
`d = ∑ j, localMaskedSquareOpening (x j) (t j)` and
`∑ i, (t i).s = (∑ i, (t i).r) * (∑ i, (t i).r)`, the output shares sum to
`(∑ i, x i) * (∑ i, x i)`. -/
theorem sum_beaverSquareShare_eq_sq {R : Type} [CommRing R] {m : ℕ} [NeZero m]
    (x : Fin m → R) (t : Fin m → SquareShare R)
    (hs : (∑ i : Fin m, (t i).s) = (∑ i : Fin m, (t i).r) * (∑ i : Fin m, (t i).r)) :
    (∑ i : Fin m, beaverSquareShare i (∑ j : Fin m, localMaskedSquareOpening (x j) (t j)) (t i)) =
      (∑ i : Fin m, x i) * (∑ i : Fin m, x i) := by
  rw [sum_beaverSquareShare, hs]
  simp only [localMaskedSquareOpening, Finset.sum_sub_distrib]
  ring

/-- Exact uniformity of the public masked opening `d = ∑ j, (x_j - r_j)` over `ZMod p` for any
input vector `x : Fin m → ZMod p` (`m > 0`, `p > 0`). -/
theorem eval_maskedSquareOpening_eq_uniform {p m : ℕ} [NeZero p] [NeZero m]
    (x : Fin m → ZMod p) :
    (ProbComp.eval do
      let t ← sampleSquareShares p m
      pure (∑ j : Fin m, localMaskedSquareOpening (x j) (t j))) =
      PMF.uniformOfFintype (ZMod p) := by
  classical
  have hbind_eq :
      (ProbComp.eval do
        let t ← sampleSquareShares p m
        pure (∑ j : Fin m, localMaskedSquareOpening (x j) (t j))) =
      (PMF.uniformOfFintype (Fin m → ZMod p)).map
        (fun r => (∑ j : Fin m, x j) - ∑ j : Fin m, r j) := by
    simp only [sampleSquareShares, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    change (PMF.uniformOfFintype (Fin m → ZMod p)).bind _ = _
    rw [PMF.map]
    congr 1 with r : 1
    dsimp only [localMaskedSquareOpening, Function.comp_def]
    simp only [Finset.sum_sub_distrib, PMF.bind_const]
  let E : Finset (Fin m) := Finset.univ.erase (0 : Fin m)
  let eqv : (Fin m → ZMod p) ≃ ZMod p × ((k : E) → ZMod p) :=
    { toFun := fun r => ((∑ j : Fin m, x j) - ∑ j : Fin m, r j, fun k => r k.val)
      invFun := fun ⟨d, rE⟩ j =>
        if hj : j = 0 then (∑ i : Fin m, x i) - d - ∑ k : E, rE k
        else rE ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
      left_inv := fun r => by
        ext j
        by_cases hj : j = 0
        · subst hj
          have hsum_split : (∑ i : Fin m, r i) = r 0 + ∑ k : E, r k.val := by
            rw [← Finset.add_sum_erase Finset.univ r (Finset.mem_univ (0 : Fin m)),
              ← Finset.sum_attach E r]
            rfl
          dsimp only
          simp only [↓reduceDIte, hsum_split]
          ring
        · dsimp only
          simp [hj]
      right_inv := fun ⟨d, rE⟩ => by
        refine Prod.ext ?_ ?_
        · dsimp only
          have hsum_split :
              (∑ j : Fin m,
                if hj : j = 0 then (∑ i : Fin m, x i) - d - ∑ k : E, rE k
                else rE ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩) =
              ((∑ i : Fin m, x i) - d - ∑ k : E, rE k) + ∑ k : E, rE k := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
            simp only [↓reduceDIte]
            congr 1
            rw [← Finset.sum_attach E]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk : k.val ≠ 0 := (Finset.mem_erase.mp k.property).left
            simp [hk]
          rw [hsum_split]
          ring
        · ext ⟨k, hk⟩
          have hne : k ≠ 0 := (Finset.mem_erase.mp hk).left
          simp [hne] }
  have hcomp :
      (fun r : Fin m → ZMod p => (∑ j : Fin m, x j) - ∑ j : Fin m, r j) = Prod.fst ∘ eqv :=
    rfl
  rw [hbind_eq, hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv eqv,
    PMF.uniformOfFintype_prod_map_fst]

/-! ### 3. Synchronous $m$-party online squaring protocol and coalition privacy -/

/-- Randomized `m`-party shared-squaring functionality over `R`: outputs uniform additive shares
summing to `(∑ i, x i) * (∑ i, x i)`. -/
noncomputable def sharedSquareFunctionality (m : ℕ) {R : Type} [CommRing R] [Fintype R] :
    Functionality m (fun _ => R) (fun _ => R) := fun x =>
  ProbComp.sampleAdditiveShares m ((∑ i : Fin m, x i) * (∑ i : Fin m, x i))

/-- Schedule for `beaverSquareProtocol p m`: one joint `squareTripleSpec p m` preprocessing call
followed by an all-to-all broadcast of `ZMod p`. -/
@[expose, reducible] def beaverSquareSchedule (p m : ℕ) : Schedule m (squareTripleSpec p m) :=
  .oracle () (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := squareTripleSpec p m) (ZMod p)

/-- Synchronous `m`-party Beaver online squaring protocol in the `squareTripleSpec p m`-hybrid
model:
1. All `m` parties invoke `squareTripleSpec p m` to receive `t_i = (r_i, s_i)`.
2. Each party `i` broadcasts the single scalar `localMaskedSquareOpening x_i t_i = x_i - r_i`.
3. Each party `i` sums `d = ∑ j, msgs j` and outputs `beaverSquareShare i d t_i`. -/
def beaverSquareProtocol (p m : ℕ) :
    Protocol m (squareTripleSpec p m) (beaverSquareSchedule p m)
      (fun _ => ZMod p) (fun _ => Unit) (fun _ => ZMod p) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := squareTripleSpec p m)
      (State := fun _ => ZMod p × Unit)
      (Out := fun _ => ZMod p)
      (op := ()) (parties := Function.Embedding.refl (Fin m))
      (sc := allToAllSchedule m (spec := squareTripleSpec p m) (ZMod p))
      (fun _ _ => ())
      (broadcastSteps m (spec := squareTripleSpec p m)
        (Msg := ZMod p)
        (State := fun i => (ZMod p × Unit) ×
          (Round.oracle (spec := squareTripleSpec p m) ()
            (Function.Embedding.refl (Fin m))).Received i)
        (Out := fun _ => ZMod p)
        (fun i ((x_i, _), recv) => localMaskedSquareOpening x_i (recv i rfl))
        (fun i (_, recv) msgs => beaverSquareShare i (∑ j : Fin m, msgs j) (recv i rfl)))

private def receivedSquareTriple {p m : ℕ} (i : Fin m) (ti : SquareShare (ZMod p)) :
    (Round.oracle (spec := squareTripleSpec p m) ()
      (Function.Embedding.refl (Fin m))).Received i :=
  fun _ _ => ti

private theorem deliverOracle_refl_eq_receivedSquareTriple {p m : ℕ}
    (t : Fin m → SquareShare (ZMod p)) (i : Fin m) :
    Round.deliverOracle (spec := squareTripleSpec p m) (op := ())
      (Function.Embedding.refl (Fin m)) t i = receivedSquareTriple i (t i) :=
  Round.received_oracle_ext fun _ hs => congrArg t hs

private def beaverSquareViewOf {p m : ℕ} (i : Fin m) (x_i : ZMod p)
    (t_i : SquareShare (ZMod p)) (msgs : Fin m → ZMod p) :
    PartyView (fun _ => ZMod p) (fun _ => Unit) (beaverSquareSchedule p m) i where
  input := x_i
  coins := ()
  received := (receivedSquareTriple i t_i,
    receivedScheduleOfInbox (spec := squareTripleSpec p m) i msgs (allPairs m))

private theorem evalWith_beaverSquareProtocol {p m : ℕ} [NeZero p]
    (x : Fin m → ZMod p) :
    (beaverSquareProtocol p m).evalWith (squareTripleWorld p m) x =
      (ProbComp.eval (squareTripleFunctionality p m (fun _ => ()))).map fun t =>
        let msgs : Fin m → ZMod p := fun j => localMaskedSquareOpening (x j) (t j)
        let d : ZMod p := ∑ j : Fin m, msgs j
        (fun i => beaverSquareViewOf i (x i) (t i) msgs,
         fun i => beaverSquareShare i d (t i)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin m => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [beaverSquareProtocol, squareTripleWorld, Steps.evalWith_oracle,
    evalWith_broadcastSteps, PMF.map_bind, PMF.pure_map]
  rw [PMF.map]
  refine congrArg (PMF.bind (ProbComp.eval (squareTripleFunctionality p m (fun _ => ()))))
    (funext fun t => congrArg PMF.pure ?_)
  have hdeliv : ∀ i : Fin m,
      Round.deliverOracle (spec := squareTripleSpec p m) (op := ())
        (Function.Embedding.refl (Fin m)) t i = receivedSquareTriple i (t i) :=
    deliverOracle_refl_eq_receivedSquareTriple t
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine PartyView.ext rfl rfl (Prod.ext (hdeliv i) rfl)
  · simp only [Protocol.outputOfView, Steps.outputAt, outputAt_broadcastSteps]
    rfl

/-- Output correctness of `beaverSquareProtocol` (`m > 0`): on every execution in the support of
`squareTripleWorld p m`, the parties' outputs sum to `(∑ i, x i) * (∑ i, x i)`. -/
theorem sum_output_beaverSquareProtocol {p m : ℕ} [NeZero p] [NeZero m]
    (x : Fin m → ZMod p)
    {res : ((i : Fin m) → PartyView (fun _ => ZMod p) (fun _ => Unit)
        (beaverSquareSchedule p m) i) × ((i : Fin m) → ZMod p)}
    (hres : res ∈ ((beaverSquareProtocol p m).evalWith (squareTripleWorld p m) x).support) :
    (∑ i : Fin m, res.snd i) = (∑ i : Fin m, x i) * (∑ i : Fin m, x i) := by
  rw [evalWith_beaverSquareProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨t, ht, rfl⟩ := hres
  exact sum_beaverSquareShare_eq_sq x t (sum_s_of_mem_support_sampleSquareShares ht)

/-- Proper-coalition simulator for `beaverSquareProtocol p m`: samples uniform masks `rI` for
corrupted parties `i ∈ I` and independent uniform masked openings `msgsCompl` for honest parties
`j ∈ Iᶜ`, computes the public opening `d = ∑ j, msgs j`, and reconstructs each corrupted party's
`s_i` share so that `beaverSquareShare i d t_i = zI i`. -/
noncomputable def beaverSquareSim (p m : ℕ) [NeZero p] (I : Finset (Fin m)) :
    CoalitionSimulator (beaverSquareSchedule p m)
      (fun _ => ZMod p) (fun _ => Unit) (fun _ => ZMod p) I :=
  fun xI zI => do
    let rI ← ProbComp.uniform ((i : I) → ZMod p)
    let msgsCompl ← ProbComp.uniform ((j : (Iᶜ : Finset (Fin m))) → ZMod p)
    let msgs : Fin m → ZMod p := fun j =>
      if hj : j ∈ I then xI ⟨j, hj⟩ - rI ⟨j, hj⟩
      else msgsCompl ⟨j, Finset.mem_compl.mpr hj⟩
    let d : ZMod p := ∑ j : Fin m, msgs j
    return fun i =>
      beaverSquareViewOf i.val (xI i)
        { r := rI i
          s := zI i - ((if i.val.val = 0 then d * d else 0) + 2 * d * rI i) }
        msgs

/-- Perfect semi-honest privacy of `beaverSquareProtocol p m` in `squareTripleWorld p m` against
every proper static coalition `I ≠ Finset.univ`, realizing `sharedSquareFunctionality m` over
`ZMod p`. -/
theorem perfectSemiHonestPrivateProper_beaverSquare (p m : ℕ) [NeZero p] :
    PerfectSemiHonestPrivateProper (beaverSquareProtocol p m) (squareTripleWorld p m)
      (sharedSquareFunctionality m) (beaverSquareSim p m) := by
  classical
  intro I hI x
  obtain ⟨j₀, hj₀⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hI)
  have : NeZero m := ⟨Nat.ne_of_gt j₀.pos⟩
  let E : Finset (Fin m) := Finset.univ.erase j₀
  let target : ZMod p := (∑ i : Fin m, x i) * (∑ i : Fin m, x i)
  let baseTerm (i : Fin m) (d ri : ZMod p) : ZMod p :=
    (if i.val = 0 then d * d else 0) + 2 * d * ri
  let equiv :
      ((Fin m → ZMod p) × ((k : E) → ZMod p)) ≃
      (((k : E) → ZMod p) × ((i : I) → ZMod p) × ((j : (Iᶜ : Finset (Fin m))) → ZMod p)) :=
    { toFun := fun ⟨r, sE⟩ =>
        let msgs : Fin m → ZMod p := fun j => x j - r j
        let d : ZMod p := ∑ j : Fin m, msgs j
        (fun k => baseTerm k.val d (r k.val) + sE k, I.restrict r, Iᶜ.restrict msgs)
      invFun := fun ⟨zE, rI, msgsC⟩ =>
        let r : Fin m → ZMod p := fun j =>
          if hj : j ∈ I then rI ⟨j, hj⟩ else x j - msgsC ⟨j, Finset.mem_compl.mpr hj⟩
        let msgs : Fin m → ZMod p := fun j => x j - r j
        let d : ZMod p := ∑ j : Fin m, msgs j
        (r, fun k => zE k - baseTerm k.val d (r k.val))
      left_inv := fun ⟨r, sE⟩ => by
        have hr : (fun j => if hj : j ∈ I then r j else x j - (x j - r j)) = r := by
          ext j; by_cases hj : j ∈ I <;> simp [hj]
        refine Prod.ext hr ?_
        ext k
        let fr : Fin m → ZMod p := fun j => if hj : j ∈ I then r j else x j - (x j - r j)
        change baseTerm k.val (∑ j : Fin m, (x j - r j)) (r k.val) + sE k -
          baseTerm k.val (∑ j : Fin m, (x j - fr j)) (fr k.val) = sE k
        have hfr : fr = r := hr
        rw [hfr]
        exact add_sub_cancel_left _ _
      right_inv := fun ⟨zE, rI, msgsC⟩ => by
        dsimp only
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext k
          exact add_sub_cancel _ _
        · ext ⟨i, hi⟩
          simp [Finset.restrict, hi]
        · ext ⟨j, hj⟩
          simp [Finset.restrict, Finset.mem_compl.mp hj] }
  have hreal :
      (beaverSquareProtocol p m).realJoint (squareTripleWorld p m) I x =
        (PMF.uniformOfFintype ((Fin m → ZMod p) × ((k : E) → ZMod p))).map fun ⟨r, sE⟩ =>
          let s := ProbComp.completeSharesErase j₀ ((∑ i : Fin m, r i) * (∑ i : Fin m, r i)) sE
          let t : Fin m → SquareShare (ZMod p) := fun i => ⟨r i, s i⟩
          let msgs : Fin m → ZMod p := fun j => localMaskedSquareOpening (x j) (t j)
          let d : ZMod p := ∑ j : Fin m, msgs j
          (fun i : I => beaverSquareViewOf i.val (x i.val) (t i.val) msgs,
           fun i : Fin m => beaverSquareShare i d (t i)) := by
    simp only [pmf_norm, Protocol.realJoint, evalWith_beaverSquareProtocol,
      squareTripleFunctionality, sampleSquareShares, bind_pure_comp, ProbComp.eval_uniform,
      ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀,
      PMF.uniformOfFintype_bind_map]
    refine congrArg (PMF.map · _) (funext fun ⟨r, sE⟩ => rfl)
  have hideal :
      ProbComp.eval (idealJoint (sharedSquareFunctionality m) I (beaverSquareSim p m I) x) =
        (PMF.uniformOfFintype
          (((k : E) → ZMod p) × ((i : I) → ZMod p) × ((j : (Iᶜ : Finset (Fin m))) → ZMod p))).map
          fun ⟨zE, rI, msgsC⟩ =>
            let z := ProbComp.completeSharesErase j₀ target zE
            let msgs : Fin m → ZMod p := fun j =>
              if hj : j ∈ I then x j - rI ⟨j, hj⟩ else msgsC ⟨j, Finset.mem_compl.mpr hj⟩
            let d : ZMod p := ∑ j : Fin m, msgs j
            (fun i : I =>
              beaverSquareViewOf i.val (x i.val)
                { r := rI i
                  s := z i.val - baseTerm i.val d (rI i) }
                msgs,
             z) := by
    simp only [pmf_norm, idealJoint, sharedSquareFunctionality, beaverSquareSim, bind_pure_comp,
      ProbComp.eval_uniform, ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀,
      PMF.uniformOfFintype_bind_map]
    refine congrArg (PMF.map · _) (funext fun ⟨zE, rI, msgsC⟩ => rfl)
  rw [hideal, hreal, ← PMF.uniformOfFintype_map_equiv equiv, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ⟨r, sE⟩ => ?_)
  dsimp only [Function.comp_def, equiv]
  simp only [Equiv.coe_fn_mk]
  dsimp only [Finset.restrict]
  simp only [dite_eq_ite, ite_self]
  let s := ProbComp.completeSharesErase j₀ ((∑ i : Fin m, r i) * (∑ i : Fin m, r i)) sE
  let t : Fin m → SquareShare (ZMod p) := fun i => ⟨r i, s i⟩
  let msgs : Fin m → ZMod p := fun j => localMaskedSquareOpening (x j) (t j)
  let d : ZMod p := ∑ j : Fin m, msgs j
  let z : Fin m → ZMod p := fun i => beaverSquareShare i d (t i)
  have hs_sum : (∑ i : Fin m, (t i).s) = (∑ i : Fin m, (t i).r) * (∑ i : Fin m, (t i).r) :=
    ProbComp.sum_completeSharesErase j₀ _ sE
  have hz_sum : ∑ i : Fin m, z i = target :=
    sum_beaverSquareShare_eq_sq x t hs_sum
  have hzE : (fun k : E => baseTerm k.val d (r k.val) + sE k) = E.restrict z := by
    ext ⟨k, hk⟩
    have hne : k ≠ j₀ := (Finset.mem_erase.mp hk).left
    have hsk : s k = sE ⟨k, hk⟩ := by simp [s, ProbComp.completeSharesErase, hne]
    simp [Finset.restrict, z, beaverSquareShare, baseTerm, t, hsk, add_assoc]
  have hz_eq :
      ProbComp.completeSharesErase j₀ target
          (fun k : E => baseTerm k.val d (r k.val) + sE k) = z := by
    rw [hzE]
    exact ProbComp.completeSharesErase_restrict_erase j₀ hz_sum
  change (fun i : I =>
      beaverSquareViewOf i.val (x i.val)
        { r := r i.val
          s := ProbComp.completeSharesErase j₀ target
              (fun k : E => baseTerm k.val d (r k.val) + sE k) i.val -
            baseTerm i.val d (r i.val) }
        msgs,
    ProbComp.completeSharesErase j₀ target (fun k : E => baseTerm k.val d (r k.val) + sE k)) =
    (fun i : I => beaverSquareViewOf i.val (x i.val) (t i.val) msgs, z)
  rw [hz_eq]
  refine Prod.ext (funext fun i => ?_) rfl
  dsimp only
  have hs_i : z i.val - baseTerm i.val d (r i.val) = (t i.val).s := by
    simp [z, beaverSquareShare, baseTerm, t]
  rw [hs_i]

/-! ### 4. SPDZ authenticated squaring and sacrifice checks -/

/-- SPDZ authenticated Beaver squaring pair `(⟨r⟩, ⟨s⟩)` over `ZMod p` among `n` parties
([DamgardPastroSmartZakarias2012]). -/
@[ext] structure AuthSquare (p n : ℕ) where
  /-- Authenticated share `⟨r⟩` of the random mask `r`. -/
  r : AuthShare p n
  /-- Authenticated share `⟨s⟩` of the squared mask `s = r * r`. -/
  s : AuthShare p n
  deriving DecidableEq, Inhabited

/-- Both `sq.r` and `sq.s` satisfy the SPDZ MAC relation `AuthShare.Valid alpha`. -/
@[expose] def AuthSquare.Valid {p n : ℕ} (alpha : ZMod p) (sq : AuthSquare p n) : Prop :=
  sq.r.Valid alpha ∧ sq.s.Valid alpha

/-- Algebraic squaring invariant `sq.s.secret = sq.r.secret * sq.r.secret`. -/
@[expose] def AuthSquare.IsSquare {p n : ℕ} (sq : AuthSquare p n) : Prop :=
  sq.s.secret = sq.r.secret * sq.r.secret

/-- SPDZ one-opening online squaring ([DamgardPastroSmartZakarias2012]): given authenticated
squaring pair `sq = (⟨r⟩, ⟨s⟩)` and public masked difference `d` (claimed `x - r`), computes
`⟨x²⟩ = (2 * d) • ⟨r⟩ + ⟨s⟩ + d * d`. -/
@[expose] def authSquareOnline {p n : ℕ} (sq : AuthSquare p n) (d : ZMod p) : AuthShare p n :=
  AuthShare.addConst (d * d) ((2 * d) • sq.r + sq.s)

/-- `AuthShare.Valid alpha` is preserved by `authSquareOnline` (`n > 0`) for any `d : ZMod p`. -/
theorem Valid.authSquareOnline {p n : ℕ} [NeZero n] {alpha : ZMod p}
    {sq : AuthSquare p n} (d : ZMod p) (hsq : sq.Valid alpha) :
    (authSquareOnline sq d).Valid alpha :=
  AuthShare.Valid.addConst (d * d) ((AuthShare.Valid.smul (2 * d) hsq.left).add hsq.right)

/-- Each party `i`'s value share in `authSquareOnline` agrees with `beaverSquareShare` applied to
`⟨sq.r.valShares i, sq.s.valShares i⟩`. -/
theorem valShares_authSquareOnline_eq_beaverSquareShare {p n : ℕ}
    (sq : AuthSquare p n) (d : ZMod p) (i : Fin n) :
    (authSquareOnline sq d).valShares i =
      beaverSquareShare i d ⟨sq.r.valShares i, sq.s.valShares i⟩ := by
  change (if i.val = 0 then (2 * d * sq.r.valShares i + sq.s.valShares i) + d * d
      else 2 * d * sq.r.valShares i + sq.s.valShares i) =
    (if i.val = 0 then d * d else 0) + 2 * d * sq.r.valShares i + sq.s.valShares i
  split_ifs <;> ring

/-- Exact secret reconstruction for `authSquareOnline`: when `d = sx.secret - sq.r.secret` and
`sq.IsSquare`, `(authSquareOnline sq d).secret = sx.secret * sx.secret`. -/
theorem secret_authSquareOnline_eq_sq {p n : ℕ} [NeZero n]
    (sx : AuthShare p n) (sq : AuthSquare p n) (d : ZMod p)
    (hd : d = sx.secret - sq.r.secret) (hsq : sq.IsSquare) :
    (authSquareOnline sq d).secret = sx.secret * sx.secret := by
  have hsec : (authSquareOnline sq d).secret =
      (2 * d) * sq.r.secret + sq.s.secret + d * d := by
    simp only [authSquareOnline, AuthShare.secret_addConst, AuthShare.secret_add,
      AuthShare.secret_smul]
  rw [hsec, hd, hsq]
  ring

/-- Authenticated squaring check linear combination sacrificing an auxiliary `AuthSquare`
`sqAux = (⟨a⟩, ⟨b⟩)` against `sq = (⟨r⟩, ⟨s⟩)` under random challenge `t` and opened difference
`rho` (claimed `t * r - a`): computes `(t * t) • ⟨s⟩ - ⟨b⟩ - (2 * rho) • ⟨a⟩ - rho²`. -/
@[expose] def authSquareSacrificePair {p n : ℕ}
    (sq sqAux : AuthSquare p n) (t rho : ZMod p) : AuthShare p n :=
  AuthShare.addConst (-(rho * rho)) ((t * t) • sq.s - sqAux.s - (2 * rho) • sqAux.r)

/-- `authSquareSacrificePair` preserves `AuthShare.Valid alpha` (`n > 0`). -/
theorem Valid.authSquareSacrificePair {p n : ℕ} [NeZero n] {alpha : ZMod p}
    {sq sqAux : AuthSquare p n} (t rho : ZMod p)
    (hsq : sq.Valid alpha) (haux : sqAux.Valid alpha) :
    (authSquareSacrificePair sq sqAux t rho).Valid alpha :=
  AuthShare.Valid.addConst (-(rho * rho))
    (((AuthShare.Valid.smul (t * t) hsq.right).sub haux.right).sub
      (AuthShare.Valid.smul (2 * rho) haux.left))

/-- Exact secret algebraic identity for `authSquareSacrificePair`: when
`rho = t * sq.r.secret - sqAux.r.secret`, the reconstructed secret equals
`t² * (sq.s.secret - sq.r.secret²) - (sqAux.s.secret - sqAux.r.secret²)`. -/
theorem secret_authSquareSacrificePair_eq {p n : ℕ} [NeZero n]
    (sq sqAux : AuthSquare p n) (t rho : ZMod p)
    (hrho : rho = t * sq.r.secret - sqAux.r.secret) :
    (authSquareSacrificePair sq sqAux t rho).secret =
      t * t * (sq.s.secret - sq.r.secret * sq.r.secret) -
        (sqAux.s.secret - sqAux.r.secret * sqAux.r.secret) := by
  have hsec : (authSquareSacrificePair sq sqAux t rho).secret =
      (t * t) * sq.s.secret - sqAux.s.secret - (2 * rho) * sqAux.r.secret + -(rho * rho) := by
    simp only [authSquareSacrificePair, AuthShare.secret_addConst, AuthShare.secret_sub,
      AuthShare.secret_smul]
  rw [hsec, hrho]
  ring

/-- Standalone cheating game for `authSquareSacrificePair` with errors
`Δ₁ = s - r²` and `Δ₂ = b - a²` under uniform `t : ZMod q`. -/
noncomputable def squareSacrificePairGame (q : ℕ) [NeZero q] (Δ₁ Δ₂ : ZMod q) :
    ProbComp Bool := do
  let t ← ProbComp.uniform (ZMod q)
  pure (decide (t * t * Δ₁ = Δ₂))

/-- Concrete `≤ 2 / q` soundness bound in `ℝ≥0∞` for sacrificing a squaring pair against an
auxiliary squaring pair over prime `q` when `Δ₁ ≠ 0`. -/
theorem eval_squareSacrificePairGame_le {q : ℕ} [Fact (Nat.Prime q)]
    {Δ₁ : ZMod q} (hΔ : Δ₁ ≠ 0) (Δ₂ : ZMod q) :
    (ProbComp.eval (squareSacrificePairGame q Δ₁ Δ₂)) true ≤ 2 / (q : ℝ≥0∞) := by
  classical
  let S : Finset (ZMod q) := Finset.univ.filter fun t : ZMod q => t * t * Δ₁ = Δ₂
  have hcard : S.card ≤ 2 := by
    by_cases hne : S.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have ht₀eq : t₀ * t₀ * Δ₁ = Δ₂ := (Finset.mem_filter.mp ht₀).right
      have hsub : S ⊆ ({t₀, -t₀} : Finset (ZMod q)) := by
        intro t ht
        have hteq : t * t * Δ₁ = t₀ * t₀ * Δ₁ := ((Finset.mem_filter.mp ht).right).trans ht₀eq.symm
        have hsq : t * t = t₀ * t₀ := mul_right_cancel₀ hΔ hteq
        have hdiff : (t - t₀) * (t + t₀) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
        · exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le 2
  have heval :
      (ProbComp.eval (squareSacrificePairGame q Δ₁ Δ₂)) true =
        (S.card : ℝ≥0∞) / (q : ℝ≥0∞) := by
    simp only [squareSacrificePairGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, ZMod.card]
    rw [tsum_fintype, show (∑ t : ZMod q, _) = ∑ t : ZMod q, if t ∈ S then (q : ℝ≥0∞)⁻¹ else 0
      from Finset.sum_congr rfl fun t _ => by by_cases ht : t * t * Δ₁ = Δ₂ <;> simp [S, ht]]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [heval]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _

/-- Real-valued `≤ 2 / q` soundness bound for `squareSacrificePairGame` when `Δ₁ ≠ 0`. -/
theorem probability_squareSacrificePairGame_le {q : ℕ} [Fact (Nat.Prime q)]
    {Δ₁ : ZMod q} (hΔ : Δ₁ ≠ 0) (Δ₂ : ZMod q) :
    Pr[squareSacrificePairGame q Δ₁ Δ₂] ≤ 2 / (q : ℝ) := by
  have hp0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  have h1 := ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) hp0)
    (eval_squareSacrificePairGame_le hΔ Δ₂)
  simpa [ENNReal.toReal_div] using h1

/-- Authenticated squaring check sacrificing an auxiliary multiplication triple `(sa, sb, sc)`
against candidate `sq = (⟨r⟩, ⟨s⟩)` under random challenge `t` and opened differences
`rho = t * r - a`, `tau = r - b`: computes `t • ⟨s⟩ - ⟨c⟩ - rho • ⟨b⟩ - tau • ⟨a⟩ - rho * tau`. -/
@[expose] def authSquareSacrificeTriple {p n : ℕ}
    (sq : AuthSquare p n) (sa sb sc : AuthShare p n) (t rho tau : ZMod p) : AuthShare p n :=
  AuthShare.addConst (-(rho * tau)) (t • sq.s - sc - rho • sb - tau • sa)

/-- `authSquareSacrificeTriple` preserves `AuthShare.Valid alpha` (`n > 0`). -/
theorem Valid.authSquareSacrificeTriple {p n : ℕ} [NeZero n] {alpha : ZMod p}
    {sq : AuthSquare p n} {sa sb sc : AuthShare p n} (t rho tau : ZMod p)
    (hsq : sq.Valid alpha) (ha : sa.Valid alpha) (hb : sb.Valid alpha) (hc : sc.Valid alpha) :
    (authSquareSacrificeTriple sq sa sb sc t rho tau).Valid alpha :=
  AuthShare.Valid.addConst (-(rho * tau))
    ((((AuthShare.Valid.smul t hsq.right).sub hc).sub (AuthShare.Valid.smul rho hb)).sub
      (AuthShare.Valid.smul tau ha))

/-- Exact secret algebraic identity for `authSquareSacrificeTriple`: when
`rho = t * sq.r.secret - sa.secret` and `tau = sq.r.secret - sb.secret`, the reconstructed
secret equals `t * (sq.s.secret - sq.r.secret²) - (sc.secret - sa.secret * sb.secret)`. -/
theorem secret_authSquareSacrificeTriple_eq {p n : ℕ} [NeZero n]
    (sq : AuthSquare p n) (sa sb sc : AuthShare p n) (t rho tau : ZMod p)
    (hrho : rho = t * sq.r.secret - sa.secret) (htau : tau = sq.r.secret - sb.secret) :
    (authSquareSacrificeTriple sq sa sb sc t rho tau).secret =
      t * (sq.s.secret - sq.r.secret * sq.r.secret) - (sc.secret - sa.secret * sb.secret) := by
  have hsec : (authSquareSacrificeTriple sq sa sb sc t rho tau).secret =
      t * sq.s.secret - sc.secret - rho * sb.secret - tau * sa.secret + -(rho * tau) := by
    simp only [authSquareSacrificeTriple, AuthShare.secret_addConst, AuthShare.secret_sub,
      AuthShare.secret_smul]
  rw [hsec, hrho, htau]
  ring

/-- Standalone cheating game for `authSquareSacrificeTriple` with errors
`Δ₁ = s - r²` and `Δ₂ = c - a * b` under uniform challenge `t : ZMod q`. -/
noncomputable def squareSacrificeTripleGame (q : ℕ) [NeZero q] (Δ₁ Δ₂ : ZMod q) :
    ProbComp Bool := do
  let t ← ProbComp.uniform (ZMod q)
  pure (decide (t * Δ₁ = Δ₂))

/-- Exact `1 / q` soundness probability in `ℝ≥0∞` for `squareSacrificeTripleGame` over prime `q`
whenever `Δ₁ ≠ 0` (via `toOuterMeasure_uniform_linearComb_eq`). -/
theorem eval_squareSacrificeTripleGame_eq {q : ℕ} [Fact (Nat.Prime q)]
    {Δ₁ : ZMod q} (hΔ : Δ₁ ≠ 0) (Δ₂ : ZMod q) :
    (ProbComp.eval (squareSacrificeTripleGame q Δ₁ Δ₂)) true = 1 / (q : ℝ≥0∞) := by
  simp only [squareSacrificeTripleGame, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    ← Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.funUnique Unit (ZMod q))]
  have hpre :
      (Equiv.funUnique Unit (ZMod q) ⁻¹'
        ((fun t : ZMod q => decide (t * Δ₁ = Δ₂)) ⁻¹' {true})) =
      {u : Unit → ZMod q | ∑ _ : Unit, u () * Δ₁ = Δ₂} := by
    ext u
    simp
  rw [hpre, toOuterMeasure_uniform_linearComb_eq (d := fun _ => Δ₁) (i₀ := ()) hΔ Δ₂, ZMod.card]

/-- Real-valued exact `1 / q` soundness probability for `squareSacrificeTripleGame` when
`Δ₁ ≠ 0`. -/
theorem probability_squareSacrificeTripleGame_eq {q : ℕ} [Fact (Nat.Prime q)]
    {Δ₁ : ZMod q} (hΔ : Δ₁ ≠ 0) (Δ₂ : ZMod q) :
    Pr[squareSacrificeTripleGame q Δ₁ Δ₂] = 1 / (q : ℝ) := by
  rw [eval_squareSacrificeTripleGame_eq hΔ Δ₂, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_natCast]

/-! ### 5. Exact odd-prime random-bit generation from `(r, r²)` -/

/-- Computable canonical square root finder in `ZMod q`: returns the least residue `x : Fin q`
satisfying `x² = s`, or `0` if `s` has no square root. -/
@[expose] def canonicalSqrt (q : ℕ) (s : ZMod q) : ZMod q :=
  match (List.finRange q).find?
      (fun x : Fin q => decide ((x.val : ZMod q) * (x.val : ZMod q) = s)) with
  | some x => (x.val : ZMod q)
  | none => 0

/-- Whenever `s : ZMod q` has a square root (`q > 0`), `canonicalSqrt q s` satisfies
`(canonicalSqrt q s)² = s`. -/
theorem canonicalSqrt_sq {q : ℕ} [NeZero q] {s : ZMod q}
    (hs : ∃ x : ZMod q, x * x = s) :
    canonicalSqrt q s * canonicalSqrt q s = s := by
  obtain ⟨x, hx⟩ := hs
  have hex : ∃ y ∈ List.finRange q,
      decide ((y.val : ZMod q) * (y.val : ZMod q) = s) = true := by
    refine ⟨⟨x.val, ZMod.val_lt x⟩, List.mem_finRange _, decide_eq_true ?_⟩
    simpa [ZMod.natCast_zmod_val] using hx
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hpred := of_decide_eq_true (List.find?_some
    (p := fun x : Fin q => decide ((x.val : ZMod q) * (x.val : ZMod q) = s)) hy)
  simp only [canonicalSqrt, hy]
  exact hpred

private theorem two_ne_zero_of_odd_prime {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (2 : ZMod q) ≠ 0 := by
  intro h0
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
  · exact (Fact.out : Nat.Prime 1).ne_one rfl
  · exact hq rfl

/-- Random-bit extraction formula `b = (c⁻¹ * r + 1) * 2⁻¹` from nonzero `r : ZMod q` and a
square root `c` satisfying `c² = r²`. -/
@[expose] def randBitOfSquare (q : ℕ) (c r : ZMod q) : ZMod q :=
  (c⁻¹ * r + 1) * (2 : ZMod q)⁻¹

/-- Over an odd prime field `ZMod q` (`q ≠ 2`), if `r ≠ 0` and `c * c = r * r`, then
`randBitOfSquare q c r ∈ {0, 1}`. -/
theorem randBitOfSquare_mem_zero_one {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    {c r : ZMod q} (hr : r ≠ 0) (hc : c * c = r * r) :
    randBitOfSquare q c r = 0 ∨ randBitOfSquare q c r = 1 := by
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_odd_prime hq
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc
    exact hr (mul_self_eq_zero.mp hc.symm)
  have hdiff : (c - r) * (c + r) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp hdiff with h1 | h2'
  · right
    have hcr : c = r := sub_eq_zero.mp h1
    simp only [randBitOfSquare, hcr, inv_mul_cancel₀ hr]
    rw [one_add_one_eq_two, mul_inv_cancel₀ h2]
  · left
    have hcr : c = -r := eq_neg_of_add_eq_zero_left h2'
    simp only [randBitOfSquare, hcr, inv_neg, neg_mul, inv_mul_cancel₀ hr, neg_add_cancel,
      zero_mul]

/-- Flipping `r ↦ -r` complements `randBitOfSquare q c r` to `1 - randBitOfSquare q c r`. -/
theorem randBitOfSquare_neg {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) (c r : ZMod q) :
    randBitOfSquare q c (-r) = 1 - randBitOfSquare q c r := by
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_odd_prime hq
  have hmul : (1 + 1 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := by
    rw [one_add_one_eq_two, mul_inv_cancel₀ h2]
  dsimp only [randBitOfSquare]
  linear_combination hmul

/-- Over an odd prime field `ZMod q`, `randBitOfSquare q c r = 1 ↔ c = r`. -/
theorem randBitOfSquare_eq_one_iff {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    {c r : ZMod q} (hr : r ≠ 0) (hc : c * c = r * r) :
    randBitOfSquare q c r = 1 ↔ c = r := by
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_odd_prime hq
  constructor
  · intro hb
    have hdiff : (c - r) * (c + r) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp hdiff with h1 | h2'
    · exact sub_eq_zero.mp h1
    · have hcr : c = -r := eq_neg_of_add_eq_zero_left h2'
      simp only [randBitOfSquare, hcr, inv_neg, neg_mul, inv_mul_cancel₀ hr, neg_add_cancel,
        zero_mul] at hb
      exact False.elim (zero_ne_one hb)
  · intro hcr
    subst hcr
    simp only [randBitOfSquare, inv_mul_cancel₀ hr, one_add_one_eq_two, mul_inv_cancel₀ h2]

/-- Over an odd prime field `ZMod q`, `randBitOfSquare q c r = 0 ↔ c = -r`. -/
theorem randBitOfSquare_eq_zero_iff {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    {c r : ZMod q} (hr : r ≠ 0) (hc : c * c = r * r) :
    randBitOfSquare q c r = 0 ↔ c = -r := by
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_of_odd_prime hq
  constructor
  · intro hb
    have hdiff : (c - r) * (c + r) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp hdiff with h1 | h2'
    · have hcr : c = r := sub_eq_zero.mp h1
      simp only [randBitOfSquare, hcr, inv_mul_cancel₀ hr, one_add_one_eq_two,
        mul_inv_cancel₀ h2] at hb
      exact False.elim (one_ne_zero hb)
    · exact eq_neg_of_add_eq_zero_left h2'
  · intro hcr
    simp only [randBitOfSquare, hcr, inv_neg, neg_mul, inv_mul_cancel₀ hr, neg_add_cancel,
      zero_mul]

/-- Nonzero quadratic residues `{ s : ZMod q // ∃ u : (ZMod q)ˣ, (u : ZMod q) * u = s }`. -/
abbrev SquareRooted (q : ℕ) :=
  { s : ZMod q // ∃ u : (ZMod q)ˣ, (u : ZMod q) * u = s }

instance {q : ℕ} [Fact (Nat.Prime q)] : Nonempty (SquareRooted q) :=
  ⟨⟨1, 1, mul_one 1⟩⟩

private noncomputable def unitSquareRootEquiv {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (ZMod q)ˣ ≃ SquareRooted q × Bool :=
  letI : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  { toFun := fun u =>
      (⟨(u : ZMod q) * u, u, rfl⟩,
       decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1))
    invFun := fun p =>
      let c : ZMod q := canonicalSqrt q p.fst.val
      have hc2 : c * c = p.fst.val := canonicalSqrt_sq (by
        obtain ⟨u, hu⟩ := p.fst.property
        exact ⟨u, hu⟩)
      have hc0 : c ≠ 0 := by
        obtain ⟨u, hu⟩ := p.fst.property
        intro h0
        rw [h0, zero_mul, ← hu] at hc2
        exact u.ne_zero (mul_self_eq_zero.mp hc2.symm)
      Units.mk0 (if p.snd then c else -c) (by split_ifs <;> simp [hc0])
    left_inv := fun u => by
      have hu2 : canonicalSqrt q ((u : ZMod q) * u) * canonicalSqrt q ((u : ZMod q) * u) =
          (u : ZMod q) * u :=
        canonicalSqrt_sq ⟨u, rfl⟩
      have hiff := randBitOfSquare_eq_one_iff hq u.ne_zero hu2
      ext
      by_cases h : randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1
      · simp only [h, decide_true, ↓reduceIte, Units.val_mk0]
        exact hiff.mp h
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Units.val_mk0]
        rcases randBitOfSquare_mem_zero_one hq u.ne_zero hu2 with h0 | h1
        · have hneg := (randBitOfSquare_eq_zero_iff hq u.ne_zero hu2).mp h0
          rw [hneg, neg_neg]
        · exact absurd h1 h
    right_inv := fun p => by
      rcases p with ⟨⟨s, hs⟩, b⟩
      let c : ZMod q := canonicalSqrt q s
      have hc2 : c * c = s := canonicalSqrt_sq (by
        obtain ⟨u, hu⟩ := hs
        exact ⟨u, hu⟩)
      have hc0 : c ≠ 0 := by
        obtain ⟨u, hu⟩ := hs
        intro h0
        rw [h0, zero_mul, ← hu] at hc2
        exact u.ne_zero (mul_self_eq_zero.mp hc2.symm)
      cases b
      · have hmul : (-c) * (-c) = s := by rw [neg_mul_neg, hc2]
        have hbit : randBitOfSquare q (canonicalSqrt q s) (-c) = 0 :=
          (randBitOfSquare_eq_zero_iff hq (neg_ne_zero.mpr hc0) (hc2.trans hmul.symm)).mpr
            (neg_neg c).symm
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp only [Units.val_mk0, Bool.false_eq_true, ↓reduceIte]
          exact hmul
        · simp only [Units.val_mk0, Bool.false_eq_true, ↓reduceIte]
          change decide (randBitOfSquare q (canonicalSqrt q ((-c) * (-c))) (-c) = 1) = false
          rw [hmul, hbit, decide_eq_false_iff_not]
          exact zero_ne_one
      · have hbit : randBitOfSquare q (canonicalSqrt q s) c = 1 :=
          (randBitOfSquare_eq_one_iff hq hc0 rfl).mpr rfl
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp only [Units.val_mk0, ↓reduceIte]
          exact hc2
        · simp only [Units.val_mk0, ↓reduceIte]
          change decide (randBitOfSquare q (canonicalSqrt q (c * c)) c = 1) = true
          rw [hc2, hbit]
          exact decide_eq_true rfl }

/-- Exact joint product uniformity for odd-prime random-bit generation: when `r` is uniform in
`(ZMod q)ˣ` (`q` odd prime), the pair `(s = r², b)` has exact distribution
`PMF.uniformOfFintype (SquareRooted q × Bool)`. Consequently `b` is independent of `s` and
uniform over `{false, true}` conditioned on every `s = r²`. -/
theorem eval_unitSquare_and_randBit_eq {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (PMF.uniformOfFintype (ZMod q)ˣ).map (fun u : (ZMod q)ˣ =>
      (⟨(u : ZMod q) * u, u, rfl⟩,
       decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1))) =
      PMF.uniformOfFintype (SquareRooted q × Bool) :=
  PMF.uniformOfFintype_map_equiv (unitSquareRootEquiv hq)

/-- Exact conditional fiber probability: for every nonzero square `s₀ : SquareRooted q` and every
target bit `b₀ : Bool`, the probability that a uniform `r ∈ (ZMod q)ˣ` satisfies `r² = s₀` and
`randBitOfSquare ... = b₀` is `(Fintype.card (SquareRooted q) * 2)⁻¹ = (q - 1)⁻¹` (so
conditioning on `r² = s₀` yields exact `1 / 2` for each bit). -/
theorem eval_unitSquare_and_randBit_apply {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    (s₀ : SquareRooted q) (b₀ : Bool) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).map (fun u : (ZMod q)ˣ =>
      (⟨(u : ZMod q) * u, u, rfl⟩,
       decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1)))) (s₀, b₀) =
      (q - 1 : ℝ≥0∞)⁻¹ := by
  rw [eval_unitSquare_and_randBit_eq hq, PMF.uniformOfFintype_apply,
    ← Fintype.card_congr (unitSquareRootEquiv hq), ZMod.card_units]
  congr 1
  rcases Nat.exists_eq_add_of_le' (Fact.out : Nat.Prime q).one_le with ⟨k, rfl⟩
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  exact (ENNReal.add_sub_cancel_right ENNReal.one_ne_top).symm

/-- Marginal uniformity of the extracted field bit `randBitOfSquare q (canonicalSqrt q (r²)) r`
over `{0, 1} ⊆ ZMod q` when `r ← uniform (ZMod q)ˣ` (`q` odd prime). -/
theorem eval_randBitOfSquare_uniform {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (PMF.uniformOfFintype (ZMod q)ˣ).map
      (fun u : (ZMod q)ˣ => randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u) =
      (PMF.uniformOfFintype Bool).map fun b => if b then (1 : ZMod q) else 0 := by
  let f : SquareRooted q × Bool → ZMod q := fun p => if p.snd then 1 else 0
  have hcomp :
      (fun u : (ZMod q)ˣ => randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u) =
        f ∘ fun u : (ZMod q)ˣ =>
          (⟨(u : ZMod q) * u, u, rfl⟩,
           decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1)) := by
    ext u
    have hu2 : canonicalSqrt q ((u : ZMod q) * u) * canonicalSqrt q ((u : ZMod q) * u) =
        (u : ZMod q) * u :=
      canonicalSqrt_sq ⟨u, rfl⟩
    dsimp only [Function.comp_def, f]
    by_cases hb : randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1
    · simp only [hb, decide_true, ↓reduceIte]
    · rcases randBitOfSquare_mem_zero_one hq u.ne_zero hu2 with h0 | h1
      · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
      · exact absurd h1 hb
  rw [hcomp, ← PMF.map_comp, eval_unitSquare_and_randBit_eq hq,
    ← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp_rw [PMF.map_comp]
  have hf :
      (fun s : SquareRooted q => PMF.map (f ∘ Prod.mk s) (PMF.uniformOfFintype Bool)) =
        fun _ => (PMF.uniformOfFintype Bool).map fun b => if b then (1 : ZMod q) else 0 :=
    funext fun _ => rfl
  rw [hf]
  exact PMF.bind_const _ _

/-- Party `i`'s local additive share of the extracted random bit `b = (c⁻¹ * r + 1) * 2⁻¹`. -/
@[expose] def randBitShare {q m : ℕ} (i : Fin m) (c r_i : ZMod q) : ZMod q :=
  (if i.val = 0 then (2 : ZMod q)⁻¹ else 0) + (c⁻¹ * (2 : ZMod q)⁻¹) * r_i

/-- Additive reconstruction of `randBitShare` (`m > 0`, `q` odd prime, `c ≠ 0`): the shares sum
to `randBitOfSquare q c (∑ i, r i)`. -/
theorem sum_randBitShare_eq {q m : ℕ} [NeZero m] [Fact (Nat.Prime q)]
    (c : ZMod q) (r : Fin m → ZMod q) :
    (∑ i : Fin m, randBitShare i c (r i)) = randBitOfSquare q c (∑ i : Fin m, r i) := by
  have hsum :
      (∑ i : Fin m, (c⁻¹ * (2 : ZMod q)⁻¹) * r i) =
        c⁻¹ * (2 : ZMod q)⁻¹ * ∑ i : Fin m, r i := by
    rw [← Finset.mul_sum]
  simp only [randBitShare, randBitOfSquare, Fin.val_eq_zero_iff, Finset.sum_add_distrib,
    hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- SPDZ authenticated share lifting of random-bit extraction: given `⟨r⟩` and canonical square
root `c` of `r²`, computes `⟨b⟩ = (c⁻¹ * 2⁻¹) • ⟨r⟩ + 2⁻¹`. -/
@[expose] def randBitAuthShare {q n : ℕ} (c : ZMod q) (sr : AuthShare q n) : AuthShare q n :=
  AuthShare.addConst (2 : ZMod q)⁻¹ ((c⁻¹ * (2 : ZMod q)⁻¹) • sr)

/-- `randBitAuthShare` preserves `AuthShare.Valid alpha` (`n > 0`). -/
theorem Valid.randBitAuthShare {q n : ℕ} [NeZero n] {alpha : ZMod q}
    (c : ZMod q) {sr : AuthShare q n} (hsr : sr.Valid alpha) :
    (randBitAuthShare c sr).Valid alpha :=
  AuthShare.Valid.addConst (2 : ZMod q)⁻¹ (AuthShare.Valid.smul (c⁻¹ * (2 : ZMod q)⁻¹) hsr)

/-- Reconstructed secret of `randBitAuthShare c sr` equals `randBitOfSquare q c sr.secret`. -/
theorem secret_randBitAuthShare_eq {q n : ℕ} [NeZero n]
    (c : ZMod q) (sr : AuthShare q n) :
    (randBitAuthShare c sr).secret = randBitOfSquare q c sr.secret := by
  simp only [randBitAuthShare, randBitOfSquare, AuthShare.secret_addConst, AuthShare.secret_smul]
  ring

end Cslib.Crypto.Protocols.MPC.BeaverSquaring
