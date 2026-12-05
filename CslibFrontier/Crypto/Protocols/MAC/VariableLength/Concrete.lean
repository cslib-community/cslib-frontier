/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MAC.VariableLength
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.InversePolynomial

/-!
# Concrete security for blockwise variable-length MACs

This module adds concrete `Game.SuccWithin` security reductions, query-bounded resource
predicates, concrete-to-asymptotic recovery, and certified PPT attack refutations on top of
`CslibFrontier.Crypto.Protocols.MAC.VariableLength`.

* `Cslib.Crypto.BlockwiseMACForger.WithinQueries`: concrete `(q, maxLen)` query-count and
  message-length budget for blockwise word-oracle forgers (`q` signing queries, each on a
  message of bit length at most `maxLen`).
* `Cslib.Crypto.MACScheme.succWithin_blockwiseGame_of_reduction`: concrete `Game.SuccWithin`
  security transfer from fixed-length `eufCmaGame` to `blockwiseGame BlockwiseMAC.fullEncoder`
  over arbitrary source/target resource predicates.
* `Cslib.Crypto.MACScheme.blockwiseEUFCMA_of_succWithin_withinQueries` and
  `Cslib.Crypto.MACScheme.blockwiseEUFCMA_of_succWithin_withinTimeAndQueries`:
  concrete-to-asymptotic recovery of `BlockwiseEUFCMA` from concrete fixed-length security
  (`Game.WithinQueries` or `Game.WithinTimeAndQueries`).
* Concrete `= 1` certified PPT breaks and `Game.SuccWithin` refutations for the three flawed
  encoders `noIndexEncoder`, `noLengthEncoder`, and `noIdentifierEncoder`.

No explicit step-count or clock formula is claimed for `blockwiseBoundedReduction` or
`toForger`: both live in `VariableLength` behind `IsOraclePPT` certificates and arbitrary
`SourceWithin` resource transfer hypotheses (`hwithin` in `succWithin_blockwiseGame_of_reduction`).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete `(q, maxLen)` query-and-length resource predicate for a word-oracle blockwise MAC
forger at security parameter `n`: the forger issues at most `q` signing queries and every queried
message has length at most `maxLen`. -/
def BlockwiseMACForger.WithinQueries (n : ℕ) (r : ℕ × ℕ) (F : BlockwiseMACForger) : Prop :=
  (F n []).IsQueryBounded r.1 ∧ (F n []).QueriesSatisfy fun req => req.2.length ≤ r.2

/-- Every strict oracle-PPT blockwise MAC forger satisfies `BlockwiseMACForger.WithinQueries` along
a polynomially bounded `(q, maxLen)` schedule. -/
theorem BlockwiseMACForger.WithinQueries.exists_polynomiallyBounded {F : BlockwiseMACForger}
    (hF : IsOraclePPT BlockwiseMAC.encForgerOutput F) :
    ∃ r : ℕ → ℕ × ℕ, PolynomiallyBounded (fun n => (r n).1) ∧
      PolynomiallyBounded (fun n => (r n).2) ∧
      ∀ n, BlockwiseMACForger.WithinQueries n (r n) F := by
  obtain ⟨c, d, hbounds⟩ := hF.query_bounds
  refine ⟨fun n => (c * (n + 2) ^ d, c * (n + 2) ^ d), by fun_prop, by fun_prop, fun n => ?_⟩
  obtain ⟨h1, h2⟩ := hbounds n []
  simp only [List.length_nil, add_zero] at h1 h2
  exact ⟨h1, h2⟩

namespace MACScheme

open BlockwiseMAC

/-- Concrete paired query resource for `blockwiseBoundedReduction fullEncoder tagBound`: at
security parameter `n` with budget `(qF, qR)`, the blockwise forger `F` makes at most `qF` queries
and its compiled fixed-length reduction makes at most `qR` queries. -/
def WithinReductionQueries (M : MACScheme) (tagBound : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ)
    (F : BlockwiseMACForger) : Prop :=
  (F n []).IsQueryBounded r.1 ∧
    ((M.blockwiseBoundedReduction fullEncoder tagBound F) n []).IsQueryBounded r.2

/-- **General concrete `SuccWithin` reduction for variable-length blockwise MACs.** Any concrete
fixed-length EUF-CMA bound `ε` against `SourceWithin` yields a concrete blockwise EUF-CMA bound
against `TargetWithin` whenever `blockwiseBoundedReduction` preserves admissibility (`hwithin`)
and target forgers satisfy the query bound `queryBound` (`hqueries`). -/
theorem succWithin_blockwiseGame_of_reduction (M : MACScheme)
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → Forger → Prop}
    {TargetWithin : ℕ → TargetResource → BlockwiseMACForger → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsrc : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n)) SourceWithin ε)
    (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg,
      msg.length = M.msgLen n → ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support,
        tag.length ≤ tagBound n)
    (mapRes : ℕ → TargetResource → SourceResource)
    (queryBound : ℕ → TargetResource → ℕ)
    (hwithin : ∀ n r F, TargetWithin n r F →
      SourceWithin n (mapRes n r) (M.blockwiseBoundedReduction fullEncoder tagBound F))
    (hqueries : ∀ n r F, TargetWithin n r F → (F n []).IsQueryBounded (queryBound n r)) :
    Game.SuccWithin
      (fun F n => ProbComp.eval (M.blockwiseGame fullEncoder F.toAdversary n))
      TargetWithin
      (fun n r => ε n (mapRes n r) +
        ((∑ i ∈ Finset.range (queryBound n r), i : ℕ) : ℝ≥0) /
          2 ^ fieldWidth (M.msgLen n)) := by
  refine (Game.SuccWithin.of_reduction hsrc
    (M.blockwiseBoundedReduction fullEncoder tagBound) mapRes
    (fun _ _ => 1)
    (fun n r => ((∑ i ∈ Finset.range (queryBound n r), i : ℕ) : ℝ≥0) /
      2 ^ fieldWidth (M.msgLen n))
    hwithin fun n r F hF => ?_).mono fun n r => by simp
  simpa only [one_mul] using
    M.succProbability_blockwiseGame_le F tagBound n (queryBound n r)
      (hqueries n r F hF) (htagBound n)

/-- Concrete `(qF, qR)` query reduction specializing `succWithin_blockwiseGame_of_reduction` to
`Game.WithinQueries` on `M.eufCmaGame`. -/
theorem succWithin_blockwiseGame_withinReduction (M : MACScheme) {ε : ℕ → ℕ → ℝ≥0}
    (hsrc : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n))
      Game.WithinQueries ε)
    (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg,
      msg.length = M.msgLen n → ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support,
        tag.length ≤ tagBound n) :
    Game.SuccWithin
      (fun F n => ProbComp.eval (M.blockwiseGame fullEncoder F.toAdversary n))
      (M.WithinReductionQueries tagBound)
      (fun n r => ε n r.2 +
        ((∑ i ∈ Finset.range r.1, i : ℕ) : ℝ≥0) / 2 ^ fieldWidth (M.msgLen n)) :=
  M.succWithin_blockwiseGame_of_reduction (TargetResource := ℕ × ℕ) hsrc tagBound htagBound
    (fun _ r => r.2) (fun _ r => r.1) (fun _ _ _ hF => hF.2) (fun _ _ _ hF => hF.1)

/-- **Concrete-to-asymptotic recovery of `BlockwiseEUFCMA` from `Game.WithinQueries`.** Concrete
`Game.WithinQueries` security of the fixed-length MAC `M` together with polynomial lower
boundedness of `M.msgLen` implies full asymptotic `M.BlockwiseEUFCMA fullEncoder`, provided
`n ↦ ε n (Q n)` is negligible for every polynomially bounded query schedule `Q`. -/
theorem blockwiseEUFCMA_of_succWithin_withinQueries (M : MACScheme) {ε : ℕ → ℕ → ℝ≥0}
    (hsrc : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n))
      Game.WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible fun n => ε n (Q n))
    (hmsgLen : PolynomiallyLowerBounded M.msgLen) :
    M.BlockwiseEUFCMA fullEncoder := by
  obtain ⟨tagBound, htagBoundPoly, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  refine Game.SuccWithin.indistinguishable_pure_false (Resource := ℕ × ℕ)
    (PolyResource := fun r =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    (M.succWithin_blockwiseGame_withinReduction hsrc tagBound htagBound)
    (fun F hF => ?_) ?_
  · obtain ⟨cF, dF, hFb⟩ := hF.query_bounds
    have hR := M.isOraclePPT_blockwiseBoundedReduction isPolyTimeEncoder_fullEncoder
      htagBoundPoly hF
    obtain ⟨cR, dR, hRb⟩ := hR.query_bounds
    refine ⟨fun n => (cF * (n + 2) ^ dF, cR * (n + 2) ^ dR),
      ⟨by fun_prop, by fun_prop⟩, fun n => ?_⟩
    have h1 := (hFb n []).1
    have h2 := (hRb n []).1
    simp only [List.length_nil, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · rintro r ⟨hQF, hQR⟩
    have hcol : Negligible fun n =>
        ((∑ i ∈ Finset.range (r n).1, i : ℕ) : ℝ≥0) / 2 ^ fieldWidth (M.msgLen n) :=
      negligible_of_le (Negligible.polynomiallyBounded_div (hQF.mul hQF)
        (negligible_inv_two_pow_of_polynomiallyLowerBounded (hmsgLen.div_const (by decide))))
        fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr
          ((Finset.sum_le_sum fun _ hx => (Finset.mem_range.mp hx).le).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]))) (by positivity)
    exact (hneg _ hQR).add hcol

/-- **Concrete-to-asymptotic recovery of `BlockwiseEUFCMA` from `Game.WithinTimeAndQueries`.**
Specializes concrete `(t, q)` fixed-length security cleanly via `Game.WithinTimeAndQueries`. -/
theorem blockwiseEUFCMA_of_succWithin_withinTimeAndQueries (M : MACScheme)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hsrc : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n))
      (Game.WithinTimeAndQueries (encProd encBits encBits)) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n))
    (hmsgLen : PolynomiallyLowerBounded M.msgLen) :
    M.BlockwiseEUFCMA fullEncoder := by
  obtain ⟨tagBound, htagBoundPoly, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  refine Game.Indistinguishable.of_negligible_succProbability fun F hF => ?_
  obtain ⟨cF, dF, hFb⟩ := hF.query_bounds
  have hQ : PolynomiallyBounded fun n => cF * (n + 2) ^ dF := by fun_prop
  have hR := M.isOraclePPT_blockwiseBoundedReduction isPolyTimeEncoder_fullEncoder
    htagBoundPoly hF
  obtain ⟨t, htPoly, ht⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hR
  obtain ⟨cR, dR, hcR⟩ := htPoly.exists_le
  let tBound : ℕ → ℕ := fun n => cR * (n + 1) ^ dR
  have htBoundPoly : PolynomiallyBounded tBound := by dsimp only [tBound]; fun_prop
  have ht0 : ∀ n, t n 0 ≤ tBound n := fun n => by
    simpa [tBound] using hcR (n, 0)
  have ht' : ComputesOracleInTime (encProd encBits encBits) (fun n m => tBound n + t n m)
      (M.blockwiseBoundedReduction fullEncoder tagBound F) :=
    ht.mono fun _ _ => Nat.le_add_left _ _
  have hsrcNeg : Negligible fun n =>
      Game.succProbability
        (ProbComp.eval (M.eufCmaGame (M.blockwiseBoundedReduction fullEncoder tagBound F) n)) :=
    negligible_of_le (hneg tBound tBound htBoundPoly htBoundPoly) fun n =>
      hsrc n (tBound n, tBound n) (M.blockwiseBoundedReduction fullEncoder tagBound F)
        ⟨Game.withinOracleTime_iff.mpr
          ⟨fun n' m' => if m' = 0 then tBound n' else t n' m',
            by simp,
            ht.mono fun n' m' => by
              split_ifs with hm
              · subst hm; exact ht0 n'
              · exact le_rfl⟩,
          (ht.isQueryBounded n []).mono (ht0 n)⟩
  have hcol : Negligible fun n =>
      ((∑ i ∈ Finset.range (cF * (n + 2) ^ dF), i : ℕ) : ℝ≥0) /
        2 ^ fieldWidth (M.msgLen n) :=
    negligible_of_le (Negligible.polynomiallyBounded_div (hQ.mul hQ)
      (negligible_inv_two_pow_of_polynomiallyLowerBounded (hmsgLen.div_const (by decide))))
      fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr
        ((Finset.sum_le_sum fun _ hx => (Finset.mem_range.mp hx).le).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]))) (by positivity)
  refine negligible_of_le (hsrcNeg.add hcol) fun n => ?_
  have hq : (F n []).IsQueryBounded (cF * (n + 2) ^ dF) := by
    simpa [List.length_nil, add_zero] using (hFb n []).1
  exact M.succProbability_blockwiseGame_le F tagBound n _ hq (htagBound n)

/-! ### Certified PPT `= 1` breaks and concrete refutations for flawed encoders -/

private theorem succProbability_blockwiseGame_toForger_eq_one (M : MACScheme) (E : Encoder)
    (A : BlockwiseMACAdversary) (hE : IsPolyTimeEncoder E)
    (hPPT : ∀ {replyBound : ℕ → ℕ → ℕ},
      ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
        (encProd encUnary encUnary) encUnary →
      IsOraclePPT encForgerOutput (A.toForger replyBound))
    (hone : ∀ n, 3 ≤ fieldWidth (M.msgLen n) →
      ProbComp.eval (M.blockwiseGame E A n) true = 1) :
    ∃ F : BlockwiseMACForger, IsOraclePPT encForgerOutput F ∧
      ∀ n, 3 ≤ fieldWidth (M.msgLen n) →
        Game.succProbability (ProbComp.eval (M.blockwiseGame E F.toAdversary n)) = 1 := by
  obtain ⟨replyBound, hpoly, hbound⟩ := M.exists_blockwiseSign_length_bound hE
  refine ⟨A.toForger replyBound, hPPT hpoly, fun n hw => ?_⟩
  rw [Game.succProbability, M.eval_blockwiseGame_toForger E A replyBound n (hbound n), hone n hw]
  simp

private theorem not_succWithin_blockwiseGame_of_adversary (M : MACScheme) (E : Encoder)
    (A : BlockwiseMACAdversary) (hE : IsPolyTimeEncoder E)
    (hPPT : ∀ {replyBound : ℕ → ℕ → ℕ},
      ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
        (encProd encUnary encUnary) encUnary →
      IsOraclePPT encForgerOutput (A.toForger replyBound))
    (hone : ∀ n, 3 ≤ fieldWidth (M.msgLen n) →
      ProbComp.eval (M.blockwiseGame E A n) true = 1)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hbreak : ∀ q maxLen : ℕ → ℕ, PolynomiallyBounded q → PolynomiallyBounded maxLen →
      ∃ n, 3 ≤ fieldWidth (M.msgLen n) ∧ ε n (q n, maxLen n) < 1) :
    ¬ Game.SuccWithin
      (fun F n => ProbComp.eval (M.blockwiseGame E F.toAdversary n))
      BlockwiseMACForger.WithinQueries ε := by
  intro hsec
  obtain ⟨F, hFPPT, hFwin⟩ :=
    M.succProbability_blockwiseGame_toForger_eq_one E A hE hPPT hone
  obtain ⟨r, hqPoly, hLPoly, hwithin⟩ :=
    BlockwiseMACForger.WithinQueries.exists_polynomiallyBounded hFPPT
  obtain ⟨n, hw, hlt⟩ := hbreak (fun n => (r n).1) (fun n => (r n).2) hqPoly hLPoly
  have hle := hsec n (r n) F (hwithin n)
  rw [hFwin n hw] at hle
  exact (not_le_of_gt hlt) hle

/-- Certified PPT `= 1` forgery witness for `noIndexEncoder`. -/
theorem succProbability_blockwiseGame_noIndex_toForger (M : MACScheme) :
    ∃ F : BlockwiseMACForger, IsOraclePPT encForgerOutput F ∧
      ∀ n, 3 ≤ fieldWidth (M.msgLen n) →
        Game.succProbability
          (ProbComp.eval (M.blockwiseGame noIndexEncoder F.toAdversary n)) = 1 :=
  M.succProbability_blockwiseGame_toForger_eq_one noIndexEncoder M.swapBlocksAdversary
    isPolyTimeEncoder_noIndexEncoder (fun h => M.isOraclePPT_toForger_swapBlocksAdversary h)
    fun n hw => M.blockwiseGame_noIndex n hw

/-- Certified PPT `= 1` forgery witness for `noLengthEncoder`. -/
theorem succProbability_blockwiseGame_noLength_toForger (M : MACScheme) :
    ∃ F : BlockwiseMACForger, IsOraclePPT encForgerOutput F ∧
      ∀ n, 3 ≤ fieldWidth (M.msgLen n) →
        Game.succProbability
          (ProbComp.eval (M.blockwiseGame noLengthEncoder F.toAdversary n)) = 1 :=
  M.succProbability_blockwiseGame_toForger_eq_one noLengthEncoder M.truncateAdversary
    isPolyTimeEncoder_noLengthEncoder (fun h => M.isOraclePPT_toForger_truncateAdversary h)
    fun n hw => M.blockwiseGame_noLength n hw

/-- Certified PPT `= 1` forgery witness for `noIdentifierEncoder`. -/
theorem succProbability_blockwiseGame_noIdentifier_toForger (M : MACScheme) :
    ∃ F : BlockwiseMACForger, IsOraclePPT encForgerOutput F ∧
      ∀ n, 3 ≤ fieldWidth (M.msgLen n) →
        Game.succProbability
          (ProbComp.eval (M.blockwiseGame noIdentifierEncoder F.toAdversary n)) = 1 :=
  M.succProbability_blockwiseGame_toForger_eq_one noIdentifierEncoder M.mixBlocksAdversary
    isPolyTimeEncoder_noIdentifierEncoder (fun h => M.isOraclePPT_toForger_mixBlocksAdversary h)
    fun n hw => M.blockwiseGame_noIdentifier n hw

/-- Omitting block indices allows a certified PPT break of `noIndexEncoder`, refuting any concrete
`WithinQueries` bound `ε` that falls below `1` on polynomial `(q, maxLen)` schedules. -/
theorem not_succWithin_blockwiseGame_noIndex (M : MACScheme) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hbreak : ∀ q maxLen : ℕ → ℕ, PolynomiallyBounded q → PolynomiallyBounded maxLen →
      ∃ n, 3 ≤ fieldWidth (M.msgLen n) ∧ ε n (q n, maxLen n) < 1) :
    ¬ Game.SuccWithin
      (fun F n => ProbComp.eval (M.blockwiseGame noIndexEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries ε :=
  M.not_succWithin_blockwiseGame_of_adversary noIndexEncoder M.swapBlocksAdversary
    isPolyTimeEncoder_noIndexEncoder (fun h => M.isOraclePPT_toForger_swapBlocksAdversary h)
    (fun n hw => M.blockwiseGame_noIndex n hw) hbreak

/-- Omitting message lengths allows a certified PPT break of `noLengthEncoder`, refuting any
concrete `WithinQueries` bound `ε` that falls below `1` on polynomial `(q, maxLen)` schedules. -/
theorem not_succWithin_blockwiseGame_noLength (M : MACScheme) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hbreak : ∀ q maxLen : ℕ → ℕ, PolynomiallyBounded q → PolynomiallyBounded maxLen →
      ∃ n, 3 ≤ fieldWidth (M.msgLen n) ∧ ε n (q n, maxLen n) < 1) :
    ¬ Game.SuccWithin
      (fun F n => ProbComp.eval (M.blockwiseGame noLengthEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries ε :=
  M.not_succWithin_blockwiseGame_of_adversary noLengthEncoder M.truncateAdversary
    isPolyTimeEncoder_noLengthEncoder (fun h => M.isOraclePPT_toForger_truncateAdversary h)
    (fun n hw => M.blockwiseGame_noLength n hw) hbreak

/-- Omitting per-message identifiers allows a certified PPT break of `noIdentifierEncoder`, refuting
any concrete `WithinQueries` bound `ε` that falls below `1` on polynomial `(q, maxLen)`
schedules. -/
theorem not_succWithin_blockwiseGame_noIdentifier (M : MACScheme) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hbreak : ∀ q maxLen : ℕ → ℕ, PolynomiallyBounded q → PolynomiallyBounded maxLen →
      ∃ n, 3 ≤ fieldWidth (M.msgLen n) ∧ ε n (q n, maxLen n) < 1) :
    ¬ Game.SuccWithin
      (fun F n => ProbComp.eval (M.blockwiseGame noIdentifierEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries ε :=
  M.not_succWithin_blockwiseGame_of_adversary noIdentifierEncoder M.mixBlocksAdversary
    isPolyTimeEncoder_noIdentifierEncoder (fun h => M.isOraclePPT_toForger_mixBlocksAdversary h)
    (fun n hw => M.blockwiseGame_noIdentifier n hw) hbreak

end MACScheme

end Cslib.Crypto
