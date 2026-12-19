/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.Plookup.KZG
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.LinearCombination

/-!
# Fiat–Shamir Random-Oracle Compilation for KZG-Compiled Plookup

Original formalization (advancing `#13158` Item 3) compiling the interactive KZG-Plookup protocol
(`CslibFrontier.Crypto.Protocols.Plookup.KZG`, motivated by [GabizonWilliamson2020],
[KateZaveruchaGoldberg2010], and [FiatShamir1986]) into a non-interactive argument in the lazy
list-memoized random-oracle model:

1. **Domain-separated sequential transcript derivation (`FSPlookupQuery`, `FSPlookupProof`,
   `fsPlookupKZGVerifyROM`, `fsPlookupKZGProveROM`)**:
   derives challenges `(β, γ) ← H(.round1 commT c₁)`, `v ← H(.round2 commT c₁ β γ c₂).1`, and
   `ζ ← H(.round3 commT c₁ β γ c₂ v c₃).1` sequentially with explicit domain separation and full
   commitment-transcript chaining from the public table commitment `commT` and the prover's
   commitments `c₁ = (commF, commH₁, commH₂)`, `c₂ = commZ`, `c₃ = commQ`.
2. **Completeness (`fsPlookupKZG_complete_rom_of_cache`,
   `fsPlookupKZG_complete_rom_advantage_le`)**:
   proves zero-error completeness conditioned on nonzero round-1 grand-product denominators, and
   unconditional statistical completeness in `Game.advantage` against `PMF.pure true` within
   `(2 * (d + 1) + 1) / q` starting from the empty RO cache.
3. **`Q`-query algebraic / known-polynomial ROM soundness (`DegBoundPoly`, `FSPlookupAlgQuery`,
   `FSPlookupAlgProof`, `FSPlookupAlgRecord`, `fsPlookupAlgHandler`,
   `fsPlookupAlgHandler_strip_eq_memoize`, `exists_kzgCommit_collision_of_hasProofCommitCollision`,
   `exists_trapdoor_annihilator_of_hasProofCommitCollision`, `fsPlookupKZGEscapeGame_advantage_le`,
   `fsPlookupKZGCheatGame_advantage_le`)**:
   models a `Q`-query algebraic ROM prover whose RO queries and output proofs carry polynomials
   structurally degree-bounded by `≤ tSrs` (`DegBoundPoly tSrs F`), stripped down to KZG commitments
   `kzgCommit srs` before memoized lookup (identical in output and commitment-cache law to
   commitment-keyed `memoize`). Because degree `≤ tSrs` is enforced on every query, any
   `HasProofCommitCollision` yields two distinct degree-`≤ tSrs` polynomials with equal KZG
   commitments and therefore a nonzero degree-`≤ tSrs` polynomial annihilating the SRS trapdoor `τ`.
   Proves that for every `Q`-query prover, the non-interactive soundness escape probability
   (accepting an invalid lookup without extracting a shifted trapdoor via `plookupKZGExtract` or
   witnessing a degree-`≤ tSrs` KZG commitment collision) is at most
   `(Q + 3) * max (4 * d + 4) (3 * tSrs + 1) / q` in canonical `Game.advantage` (`ℝ≥0`), and
   decomposes total cheating advantage into this ROM escape bound plus the
   trapdoor-extraction-or-commitment-collision advantage.
4. **Checked weak-Fiat–Shamir soundness-failure witness (`WeakFSPlookupQuery`, `WeakFSChallenges`,
   `weakFSPlookupKZGChalROM`, `weakFSPlookupKZGVerifyROM`, `weakFSForgeProver`,
   `weakFSPlookupKZG_forge_advantage_eq_one`)**:
   when the prover commitments `(c₁, c₂, c₃)` are omitted from the Fiat–Shamir transcript deriving
   `(β, γ, v, ζ)`, constructs an explicit 3-query degree-`≤ 1` forging prover that passes all 10
   honest KZG openings and `plookupCheckEq` on an out-of-table witness while `plookupKZGExtract`
   returns `none`, giving exact `Game.advantage = 1` in `weakFSPlookupKZGCheatGame`.

## Scope

* This module is an algebraic / known-polynomial `Q`-query lazy-ROM compilation step toward
  `#13158` Item 3; it does not claim a computational PPT `q`-SDH reduction for arbitrary
  non-algebraic bit-string provers (cf. `CslibFrontier.Crypto.Protocols.Plookup.AGM` for the
  interactive strict-PPT AGM-to-`QSDHHard` reduction).
* In `fsPlookupAlgHandler`, queries carry explicit `DegBoundPoly tSrs F` polynomials whose KZG
  commitments serve as the sole memoization lookup key (`fsPlookupAlgHandler_strip_eq_memoize`); a
  query that hits an existing commitment key with a different polynomial triggers
  `HasProofCommitCollision`, which yields distinct degree-`≤ tSrs` polynomials with equal KZG
  commitments (`exists_kzgCommit_collision_of_hasProofCommitCollision`) and a nonzero
  degree-`≤ tSrs` polynomial vanishing at the SRS trapdoor `τ`
  (`exists_trapdoor_annihilator_of_hasProofCommitCollision`).
* Zero-knowledge blinding and multi-point KZG batching are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.FSPlookupQuery`, `Cslib.Crypto.Protocols.Plookup.FSPlookupProof`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGVerifyROM`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGProveROM`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGCompleteGame`: commitment-keyed Fiat–Shamir ROM
  queries, non-interactive proof, verifier, honest prover, and completeness game.
* `Cslib.Crypto.Protocols.Plookup.DegBoundPoly`,
  `Cslib.Crypto.Protocols.Plookup.FSPlookupAlgQuery`,
  `Cslib.Crypto.Protocols.Plookup.FSPlookupAlgProof`,
  `Cslib.Crypto.Protocols.Plookup.FSPlookupAlgRecord`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupAlgHandler`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGCheatGame`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGEscapeGame`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGExtractOrCollGame`: degree-bounded algebraic
  `Q`-query ROM interface and soundness / escape / extraction-or-collision games.
* `Cslib.Crypto.Protocols.Plookup.WeakFSPlookupQuery`,
  `Cslib.Crypto.Protocols.Plookup.WeakFSChallenges`,
  `Cslib.Crypto.Protocols.Plookup.weakFSPlookupKZGChalROM`,
  `Cslib.Crypto.Protocols.Plookup.weakFSPlookupKZGVerifyROM`,
  `Cslib.Crypto.Protocols.Plookup.weakFSForgeProver`,
  `Cslib.Crypto.Protocols.Plookup.weakFSPlookupKZGCheatGame`: weak Fiat–Shamir verifier and
  explicit forging prover.

## Main results

* `Cslib.Crypto.Protocols.Plookup.fsPlookupKZG_complete_rom_of_cache`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZG_complete_rom_advantage_le`: zero-error
  denominator-guarded completeness and statistical `Game.advantage` completeness bound.
* `Cslib.Crypto.Protocols.Plookup.fsPlookupAlgHandler_strip_eq_memoize`,
  `Cslib.Crypto.Protocols.Plookup.exists_kzgCommit_collision_of_hasProofCommitCollision`,
  `Cslib.Crypto.Protocols.Plookup.exists_trapdoor_annihilator_of_hasProofCommitCollision`:
  commitment-only RO equivalence, degree-bounded commitment-collision extraction, and SRS trapdoor
  annihilator extraction.
* `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGEscapeGame_advantage_le`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGCheatGame_advantage_le`: concrete `Q`-query
  algebraic ROM Fiat–Shamir soundness bounds in canonical `Game.advantage`.
* `Cslib.Crypto.Protocols.Plookup.weakFSPlookupKZG_forge_advantage_eq_one`: exact
  `Game.advantage = 1` soundness failure (with `plookupKZGExtract = none`) under weak Fiat–Shamir.

## References

* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems*][FiatShamir1986], CRYPTO 1986.
* [A. Gabizon, Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010], ASIACRYPT 2010.
-/

public section

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Finset Cslib Cslib.Crypto Cslib.Crypto.Protocols.KZG Cslib.ProbComp
open Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Part 1: Domain-Separated Sequential RO Transcript and Non-Interactive Verifier/Prover -/

section CoreFS

/-- Domain-separated sequential random-oracle query type for Fiat–Shamir KZG-Plookup:
`round1` hashes `(commT, commF, commH₁, commH₂)` to derive `(β, γ)`;
`round2` chains `(β, γ, commZ)` to derive `v`;
`round3` chains `(v, commQ)` to derive `ζ`. -/
inductive FSPlookupQuery (G₀ F : Type) where
  /-- Round-1 query deriving `(β, γ)` from `(commT, commF, commH₁, commH₂)`. -/
  | round1 (commT commF commH₁ commH₂ : G₀)
  /-- Round-2 query deriving `v` from `(commT, commF, commH₁, commH₂, β, γ, commZ)`. -/
  | round2 (commT commF commH₁ commH₂ : G₀) (β γ : F) (commZ : G₀)
  /-- Round-3 query deriving `ζ` from `(commT, commF, commH₁, commH₂, β, γ, commZ, v, commQ)`. -/
  | round3 (commT commF commH₁ commH₂ : G₀) (β γ : F) (commZ : G₀) (v : F) (commQ : G₀)
  deriving DecidableEq

/-- Non-interactive Fiat–Shamir KZG-Plookup proof (5 prover commitments, 10 scalar evaluations, and
10 KZG opening proofs; challenges `(β, γ, v, ζ)` are derived from the RO). -/
structure FSPlookupProof (F G₀ : Type) where
  /-- Commitment to witness polynomial `f`. -/
  commF : G₀
  /-- Commitment to first merged half `h₁`. -/
  commH₁ : G₀
  /-- Commitment to second merged half `h₂`. -/
  commH₂ : G₀
  /-- Commitment to grand-product accumulator `Z`. -/
  commZ : G₀
  /-- Commitment to subgroup quotient `Q`. -/
  commQ : G₀
  /-- Claimed evaluations at `ζ` and `ω * ζ`. -/
  evals : PlookupEvaluations F
  /-- KZG opening proofs for all 10 evaluations. -/
  opens : PlookupOpenings G₀

/-- Random-oracle specification returning uniform field pairs `F × F` for every domain-separated
`FSPlookupQuery G₀ F` (`round1` consumes `(β, γ)`, while `round2` and `round3` consume `.1`). -/
abbrev FSPlookupROSpec (G₀ F : Type) : FSPlookupQuery G₀ F → Type :=
  fun _ => F × F

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}

/-- Non-interactive Fiat–Shamir KZG-Plookup verifier in the random-oracle model: sequentially
derives `(β, γ)`, `v`, and `ζ` from `(commT, pf)` via domain-separated RO queries and runs
`plookupKZGVerify`. -/
@[expose] noncomputable def fsPlookupKZGVerifyROM (srs : KZGSRS P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (commT : P.G₀.Carrier desc)
    (pf : FSPlookupProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) :
    ProbOracleComp (FSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc))) Bool := do
  let bg ← ProbOracleComp.query (.round1 commT pf.commF pf.commH₁ pf.commH₂)
  let vPair ← ProbOracleComp.query
    (.round2 commT pf.commF pf.commH₁ pf.commH₂ bg.1 bg.2 pf.commZ)
  let zPair ← ProbOracleComp.query
    (.round3 commT pf.commF pf.commH₁ pf.commH₂ bg.1 bg.2 pf.commZ vPair.1 pf.commQ)
  let comms : PlookupCommitments (P.G₀.Carrier desc) :=
    ⟨pf.commF, commT, pf.commH₁, pf.commH₂, pf.commZ, pf.commQ⟩
  return plookupKZGVerify srs d ω bg.1 bg.2 vPair.1 zPair.1 comms pf.evals pf.opens

/-- Honest non-interactive Fiat–Shamir KZG-Plookup prover given witness `f`, public table `t`, and
merged sorted vector `s`. -/
@[expose] noncomputable def fsPlookupKZGProveROM (srs : KZGSRS P desc tSrs) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (f : Fin (d + 1) → ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)) :
    ProbOracleComp (FSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)))
      (FSPlookupProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) := do
  let fPoly := plookupInterp d ω (Fin.snoc f 0)
  let tPoly := plookupInterp d ω t
  let h₁Poly := plookupInterp d ω (plookupSplitH₁ s)
  let h₂Poly := plookupInterp d ω (plookupSplitH₂ s)
  let commT := kzgCommit srs tPoly
  let commF := kzgCommit srs fPoly
  let commH₁ := kzgCommit srs h₁Poly
  let commH₂ := kzgCommit srs h₂Poly
  let bg ← ProbOracleComp.query (.round1 commT commF commH₁ commH₂)
  let zPoly := plookupInterp d ω
    (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) bg.1 bg.2)
  let commZ := kzgCommit srs zPoly
  let vPair ← ProbOracleComp.query (.round2 commT commF commH₁ commH₂ bg.1 bg.2 commZ)
  let qPoly := plookupQuotPoly d ω bg.1 bg.2 vPair.1 fPoly tPoly h₁Poly h₂Poly zPoly
  let commQ := kzgCommit srs qPoly
  let zPair ← ProbOracleComp.query
    (.round3 commT commF commH₁ commH₂ bg.1 bg.2 commZ vPair.1 commQ)
  return {
    commF := commF
    commH₁ := commH₁
    commH₂ := commH₂
    commZ := commZ
    commQ := commQ
    evals := plookupKZGEvals ω zPair.1 fPoly tPoly h₁Poly h₂Poly zPoly qPoly
    opens := plookupKZGOpen srs ω zPair.1 fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  }

/-- Completeness `Game` for non-interactive Fiat–Shamir KZG-Plookup starting from initial RO cache
`cache`: runs `fsPlookupKZGProveROM` followed by `fsPlookupKZGVerifyROM` under lazy memoized
uniform random oracle answers. -/
@[expose] noncomputable def fsPlookupKZGCompleteGame (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (f : Fin (d + 1) → ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc))
    (cache : List (FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) ×
      (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)))) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let commT := kzgCommit srs (plookupInterp d ω t)
  (ProbOracleComp.runWith
    (memoize fun _ : FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) =>
      PMF.uniformOfFintype (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)))
    (do
      let pf ← fsPlookupKZGProveROM srs ω f t s
      fsPlookupKZGVerifyROM srs d ω commT pf) cache).map Prod.fst

private theorem fsPlookup_denBad_measure_le {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (h₁ h₂ : Fin (d + 2) → F) :
    (PMF.uniformOfFintype (F × F)).toOuterMeasure
        {bg : F × F | ¬ ∀ k : Fin (d + 1), plookupDen h₁ h₂ bg.1 bg.2 k ≠ 0} ≤
      ((2 * (d + 1) + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  let S_bad : Finset (F × F) :=
    Finset.univ.filter fun bg : F × F => ¬ ∀ k : Fin (d + 1), plookupDen h₁ h₂ bg.1 bg.2 k ≠ 0
  let S_neg1 : Finset (F × F) := Finset.univ.image fun γ : F => ((-1 : F), γ)
  let φ₁ : F × Fin (d + 1) → F × F := fun ⟨β, k⟩ =>
    (β, -((h₁ k.castSucc + β * h₁ k.succ) * (1 + β)⁻¹))
  let φ₂ : F × Fin (d + 1) → F × F := fun ⟨β, k⟩ =>
    (β, -((h₂ k.castSucc + β * h₂ k.succ) * (1 + β)⁻¹))
  have hsub : S_bad ⊆ S_neg1 ∪ (Finset.univ.image φ₁ ∪ Finset.univ.image φ₂) := by
    intro ⟨β, γ⟩ hmem
    simp only [S_bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hmem
    rcases hmem with ⟨k, hk⟩
    by_cases hβ : β = -1
    · subst hβ
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨γ, Finset.mem_univ _, rfl⟩)
    · have h1β : 1 + β ≠ 0 := fun h0 => hβ (by linear_combination h0)
      rcases mul_eq_zero.mp hk with h1 | h2
      · refine Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(β, k), Finset.mem_univ _, ?_⟩))
        simp only [φ₁, Prod.mk.injEq, true_and]
        have hγ : γ * (1 + β) = -(h₁ k.castSucc + β * h₁ k.succ) := by linear_combination h1
        calc -((h₁ k.castSucc + β * h₁ k.succ) * (1 + β)⁻¹)
            = (-(h₁ k.castSucc + β * h₁ k.succ)) * (1 + β)⁻¹ := by ring
          _ = (γ * (1 + β)) * (1 + β)⁻¹ := by rw [hγ]
          _ = γ := by rw [mul_assoc, mul_inv_cancel₀ h1β, mul_one]
      · refine Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(β, k), Finset.mem_univ _, ?_⟩))
        simp only [φ₂, Prod.mk.injEq, true_and]
        have hγ : γ * (1 + β) = -(h₂ k.castSucc + β * h₂ k.succ) := by linear_combination h2
        calc -((h₂ k.castSucc + β * h₂ k.succ) * (1 + β)⁻¹)
            = (-(h₂ k.castSucc + β * h₂ k.succ)) * (1 + β)⁻¹ := by ring
          _ = (γ * (1 + β)) * (1 + β)⁻¹ := by rw [hγ]
          _ = γ := by rw [mul_assoc, mul_inv_cancel₀ h1β, mul_one]
  have hcard : S_bad.card ≤ (2 * (d + 1) + 1) * Fintype.card F := by
    calc S_bad.card
        ≤ (S_neg1 ∪ (Finset.univ.image φ₁ ∪ Finset.univ.image φ₂)).card := Finset.card_le_card hsub
      _ ≤ S_neg1.card + (Finset.univ.image φ₁ ∪ Finset.univ.image φ₂).card :=
          Finset.card_union_le _ _
      _ ≤ S_neg1.card + ((Finset.univ.image φ₁).card + (Finset.univ.image φ₂).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ Fintype.card F + (Fintype.card F * (d + 1) + Fintype.card F * (d + 1)) := by
          refine Nat.add_le_add (Finset.card_image_le.trans (by simp))
            (Nat.add_le_add (Finset.card_image_le.trans (by simp [Fintype.card_prod]))
              (Finset.card_image_le.trans (by simp [Fintype.card_prod])))
      _ = (2 * (d + 1) + 1) * Fintype.card F := by ring
  refine PMF.toOuterMeasure_uniformOfFintype_le_div Fintype.card_pos ?_
  rw [Fintype.card_prod]
  calc Fintype.card F *
        (Finset.univ.filter fun bg : F × F =>
          bg ∈ {bg : F × F | ¬ ∀ k : Fin (d + 1), plookupDen h₁ h₂ bg.1 bg.2 k ≠ 0}).card
      ≤ Fintype.card F * ((2 * (d + 1) + 1) * Fintype.card F) :=
        Nat.mul_le_mul_left _ (by simpa [S_bad, Set.mem_ofPred_eq] using hcard)
    _ = (2 * (d + 1) + 1) * (Fintype.card F * Fintype.card F) := by ring

private theorem pmf_eq_pure_true_of_support {g : Game} (hsupp : ∀ r ∈ g.support, r = true) :
    g = PMF.pure true := by
  have h0 : g false = 0 := by
    by_contra hne
    exact Bool.false_ne_true (hsupp false ((PMF.mem_support_iff _ _).mpr hne))
  have h1 : g true = 1 := by
    have hsum := g.tsum_coe
    rw [tsum_bool, h0] at hsum
    simpa using hsum
  ext b
  cases b <;> simp [h0, h1]

private theorem memoize_lookup_self_of_support {Q α : Type} [DecidableEq Q] {f : Q → PMF α}
    {q : Q} {a : α} {ca cb : List (Q × α)}
    (hm : (a, cb) ∈ (memoize (m := PMF) f q ca).support) :
    cb.lookup q = some a := by
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hm with ⟨hl, hc⟩ | ⟨_, _, hc⟩
  · dsimp only at hl hc
    rw [hc]
    exact hl
  · dsimp only at hc
    rw [hc]
    exact List.lookup_cons_self

private theorem memoize_lookup_preserved {Q α : Type} [DecidableEq Q] {f : Q → PMF α}
    {q₁ q₂ : Q} {a v : α} {ca cb : List (Q × α)} (hne : q₁ ≠ q₂) (hca : ca.lookup q₁ = some a)
    (hm : (v, cb) ∈ (memoize (m := PMF) f q₂ ca).support) : cb.lookup q₁ = some a := by
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hm with ⟨_, hc⟩ | ⟨_, _, hc⟩
  · dsimp only at hc
    rw [hc]
    exact hca
  · dsimp only at hc
    rw [hc]
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hca]

private theorem memoize_hit_of_lookup {Q α : Type} [DecidableEq Q] {f : Q → PMF α}
    {q : Q} {a b : α} {ca cb : List (Q × α)} (hlu : ca.lookup q = some a)
    (hm : (b, cb) ∈ (memoize (m := PMF) f q ca).support) : b = a ∧ cb = ca := by
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hm with ⟨hl, hc⟩ | ⟨hl, _, _⟩
  · dsimp only at hl hc
    rw [hlu] at hl
    exact ⟨Option.some.inj hl.symm, hc⟩
  · exact absurd hl (by simp [hlu])

private theorem fsPlookup_prove_verify_eval_of_den {τ : ZMod (P.G₀.order desc)} {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} {f : Fin (d + 1) → ZMod (P.G₀.order desc)}
    {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    {s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)}
    (hs : ∀ (β γ v ζ : ZMod (P.G₀.order desc)),
      (∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) →
      let srs := KZGSRS.setup P desc tSrs τ
      let fPoly := plookupInterp d ω (Fin.snoc f 0)
      let tPoly := plookupInterp d ω t
      let h₁Poly := plookupInterp d ω (plookupSplitH₁ s)
      let h₂Poly := plookupInterp d ω (plookupSplitH₂ s)
      let zPoly := plookupInterp d ω
        (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
      let qPoly := plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly
      plookupKZGVerify srs d ω β γ v ζ
        (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
        (plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
        (plookupKZGOpen srs ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true)
    (cache : List (FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) ×
      (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc))))
    (hres : ∀ bg,
      let srs := KZGSRS.setup P desc tSrs τ
      let q1 : FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) :=
        .round1 (kzgCommit srs (plookupInterp d ω t))
          (kzgCommit srs (plookupInterp d ω (Fin.snoc f 0)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₁ s)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₂ s)))
      cache.lookup q1 = some bg →
      ∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) bg.1 bg.2 k ≠ 0)
    (hmiss :
      let srs := KZGSRS.setup P desc tSrs τ
      let q1 : FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) :=
        .round1 (kzgCommit srs (plookupInterp d ω t))
          (kzgCommit srs (plookupInterp d ω (Fin.snoc f 0)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₁ s)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₂ s)))
      cache.lookup q1 ≠ none) :
    fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s cache = PMF.pure true := by
  let srs := KZGSRS.setup P desc tSrs τ
  let q1 : FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) :=
    .round1 (kzgCommit srs (plookupInterp d ω t))
      (kzgCommit srs (plookupInterp d ω (Fin.snoc f 0)))
      (kzgCommit srs (plookupInterp d ω (plookupSplitH₁ s)))
      (kzgCommit srs (plookupInterp d ω (plookupSplitH₂ s)))
  obtain ⟨bg, hlu1⟩ := Option.ne_none_iff_exists'.mp hmiss
  have hden := hres bg hlu1
  refine pmf_eq_pure_true_of_support fun r hr => ?_
  rw [fsPlookupKZGCompleteGame, PMF.mem_support_map_iff] at hr
  obtain ⟨⟨b, cEnd⟩, hrun, rfl⟩ := hr
  simp only [fsPlookupKZGProveROM, fsPlookupKZGVerifyROM, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at hrun
  supp_cases hrun with ⟨⟨pf, cP⟩, hP, hV⟩
  rcases hP with ⟨⟨bg1, c1⟩, hm1, ⟨v1, c2⟩, hm2, ⟨z1, c3⟩, hm3, hpf⟩
  rcases Prod.mk.inj hpf with ⟨rfl, rfl⟩
  rcases hV with ⟨⟨bg2, c4⟩, hm4, ⟨v2, c5⟩, hm5, ⟨z2, c6⟩, hm6, hok⟩
  rcases hok with ⟨rfl, rfl⟩
  dsimp only at hm1 hm2 hm3 hm4 hm5 hm6 ⊢
  rcases memoize_hit_of_lookup hlu1 hm1 with ⟨rfl, rfl⟩
  have hlu2 := memoize_lookup_self_of_support hm2
  have hlu3 := memoize_lookup_self_of_support hm3
  have hlu1_c3 := memoize_lookup_preserved (by simp)
    (memoize_lookup_preserved (by simp) hlu1 hm2) hm3
  have hlu2_c3 := memoize_lookup_preserved (by simp) hlu2 hm3
  obtain ⟨hbg2, hc4⟩ := memoize_hit_of_lookup hlu1_c3 hm4
  rw [hbg2] at hm5 hm6 ⊢
  rw [hc4] at hm5
  obtain ⟨hv2, hc5⟩ := memoize_hit_of_lookup hlu2_c3 hm5
  rw [hv2] at hm6 ⊢
  rw [hc5] at hm6
  obtain ⟨hz2, _⟩ := memoize_hit_of_lookup hlu3 hm6
  rw [hz2]
  exact hs bg1.1 bg1.2 v1.1 z1.1 hden

/-- **Zero-error completeness of Fiat–Shamir KZG-Plookup** given nonzero round-1 denominators:
whenever `∀ i, f i ∈ Set.range t`, `IsPrimitiveRoot ω (d + 2)`, and `2 * d + 2 ≤ tSrs`, there
exists a merged sorted vector `s` such that for any RO cache whose round-1 query maps to a
denominator-valid `(β, γ)`, `fsPlookupKZGCompleteGame` has `0` advantage against `PMF.pure true`.
-/
theorem fsPlookupKZG_complete_rom_of_cache (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) :
    ∃ s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc),
      ∀ (cache : List (FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) ×
          (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)))) (bg),
        let srs := KZGSRS.setup P desc tSrs τ
        let q1 := FSPlookupQuery.round1 (kzgCommit srs (plookupInterp d ω t))
          (kzgCommit srs (plookupInterp d ω (Fin.snoc f 0)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₁ s)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₂ s)))
        cache.lookup q1 = some bg →
        (∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) bg.1 bg.2 k ≠ 0) →
        Game.advantage (fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s cache)
          (PMF.pure true) = 0 := by
  obtain ⟨s, hs⟩ := plookupKZG_complete (P := P) (desc := desc) (tSrs := tSrs) τ hω htSrs hf
  refine ⟨s, fun cache bg hlu hden => ?_⟩
  have hpure := fsPlookup_prove_verify_eval_of_den hs cache
    (fun bg' hlu' => by
      have : bg' = bg := Option.some.inj (hlu'.symm.trans hlu)
      exact this ▸ hden)
    (by simp [hlu])
  rw [hpure, Game.advantage_self]

/-- **Statistical completeness of Fiat–Shamir KZG-Plookup from the empty RO cache**: starting from
`[]`, the honest non-interactive prover is accepted except when the fresh uniform round-1 sample
`(β, γ)` hits a zero grand-product denominator, giving `Game.advantage` at most
`(2 * (d + 1) + 1) / q` against `PMF.pure true`. -/
theorem fsPlookupKZG_complete_rom_advantage_le (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) :
    ∃ s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc),
      Game.advantage (fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s []) (PMF.pure true) ≤
        ((2 * (d + 1) + 1 : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) := by
  obtain ⟨s, hs⟩ := plookupKZG_complete (P := P) (desc := desc) (tSrs := tSrs) τ hω htSrs hf
  refine ⟨s, ?_⟩
  let q := P.G₀.order desc
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order desc).ne_zero
  rw [Game.advantage_pure_true, Game.failProbability_le_iff_apply_false_le, ENNReal.coe_div hq0,
    ENNReal.coe_natCast, ENNReal.coe_natCast]
  have hstep : fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s [] =
      (PMF.uniformOfFintype (ZMod q × ZMod q)).bind fun bg =>
        let srs := KZGSRS.setup P desc tSrs τ
        let q1 : FSPlookupQuery (P.G₀.Carrier desc) (ZMod q) :=
          .round1 (kzgCommit srs (plookupInterp d ω t))
            (kzgCommit srs (plookupInterp d ω (Fin.snoc f 0)))
            (kzgCommit srs (plookupInterp d ω (plookupSplitH₁ s)))
            (kzgCommit srs (plookupInterp d ω (plookupSplitH₂ s)))
        fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s [(q1, bg)] := by
    unfold fsPlookupKZGCompleteGame fsPlookupKZGProveROM
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      PMF.bind_bind, PMF.map_bind]
    conv_lhs =>
      rw [memoize]
      simp only [List.lookup_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
        PMF.pure_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q × ZMod q))) (funext fun bg => ?_)
    conv_rhs =>
      rw [memoize]
      simp only [List.lookup_cons_self, PMF.monad_pure_eq_pure, PMF.pure_bind]
  rw [hstep, PMF.bind_apply]
  have hle : ∑' bg : ZMod q × ZMod q, (PMF.uniformOfFintype (ZMod q × ZMod q)) bg *
      (fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s
        [(FSPlookupQuery.round1 (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω t))
          (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω (Fin.snoc f 0)))
          (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω (plookupSplitH₁ s)))
          (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω (plookupSplitH₂ s))),
          bg)]) false ≤
      (PMF.uniformOfFintype (ZMod q × ZMod q)).toOuterMeasure
        {bg : ZMod q × ZMod q |
          ¬ ∀ k : Fin (d + 1),
            plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) bg.1 bg.2 k ≠ 0} := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun bg => ?_
    by_cases hden : ∀ k : Fin (d + 1),
        plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) bg.1 bg.2 k ≠ 0
    · have hpure := fsPlookup_prove_verify_eval_of_den hs
        [(FSPlookupQuery.round1 (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω t))
          (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω (Fin.snoc f 0)))
          (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω (plookupSplitH₁ s)))
          (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω (plookupSplitH₂ s))), bg)]
        (fun bg' hlu' => by
          rw [List.lookup_cons_self] at hlu'
          exact Option.some.inj hlu'.symm ▸ hden)
        (by simp)
      rw [hpure]
      simp
    · simp only [Set.mem_ofPred_eq, hden, not_false_eq_true, Set.indicator_of_mem]
      exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
  refine hle.trans ?_
  simpa only [q, ZMod.card (P.G₀.order desc)] using
    fsPlookup_denBad_measure_le (plookupSplitH₁ s) (plookupSplitH₂ s)

end CoreFS

/-! ### Part 2: `Q`-Query Algebraic / Known-Polynomial Fiat–Shamir ROM Soundness -/

section AlgebraicROM

/-- Polynomial over `F` structurally bounded to degree `≤ tSrs` (matching the KZG SRS degree
bound so `kzgCommit srs` never silently truncates higher-degree terms). -/
abbrev DegBoundPoly (tSrs : ℕ) (F : Type) [Semiring F] : Type :=
  {p : Polynomial F // p.natDegree ≤ tSrs}

/-- Algebraic random-oracle query for Fiat–Shamir KZG-Plookup: carries explicit polynomials
structurally degree-bounded by `≤ tSrs` alongside transcript challenges. The lazy ROM handler
`fsPlookupAlgHandler` strips polynomials down to their KZG commitments `kzgCommit srs` before cache
lookup, so oracle answers depend solely on the commitment tuple `FSPlookupQuery`. -/
inductive FSPlookupAlgQuery (tSrs : ℕ) (F : Type) [Semiring F] where
  /-- Algebraic round-1 query for `(fPoly, h₁Poly, h₂Poly)`. -/
  | algRound1 (fPoly h₁Poly h₂Poly : DegBoundPoly tSrs F)
  /-- Algebraic round-2 query for `(fPoly, h₁Poly, h₂Poly, β, γ, zPoly)`. -/
  | algRound2 (fPoly h₁Poly h₂Poly : DegBoundPoly tSrs F) (β γ : F)
      (zPoly : DegBoundPoly tSrs F)
  /-- Algebraic round-3 query for `(fPoly, h₁Poly, h₂Poly, β, γ, zPoly, v, qPoly)`. -/
  | algRound3 (fPoly h₁Poly h₂Poly : DegBoundPoly tSrs F) (β γ : F)
      (zPoly : DegBoundPoly tSrs F) (v : F) (qPoly : DegBoundPoly tSrs F)

/-- Algebraic non-interactive Fiat–Shamir KZG-Plookup proof carrying five degree-`≤ tSrs` prover
polynomials together with evaluations and opening proofs. -/
structure FSPlookupAlgProof (tSrs : ℕ) (F G₀ : Type) [Semiring F] where
  /-- Degree-`≤ tSrs` witness polynomial `f`. -/
  fPoly : DegBoundPoly tSrs F
  /-- Degree-`≤ tSrs` first merged-half polynomial `h₁`. -/
  h₁Poly : DegBoundPoly tSrs F
  /-- Degree-`≤ tSrs` second merged-half polynomial `h₂`. -/
  h₂Poly : DegBoundPoly tSrs F
  /-- Degree-`≤ tSrs` grand-product polynomial `Z`. -/
  zPoly : DegBoundPoly tSrs F
  /-- Degree-`≤ tSrs` subgroup quotient polynomial `Q`. -/
  qPoly : DegBoundPoly tSrs F
  /-- Claimed evaluations at `ζ` and `ω * ζ`. -/
  evals : PlookupEvaluations F
  /-- Claimed KZG opening proofs. -/
  opens : PlookupOpenings G₀

/-- Random-oracle specification for degree-bounded algebraic queries returning uniform `F × F`. -/
abbrev FSPlookupAlgROSpec (tSrs : ℕ) (F : Type) [Semiring F] : FSPlookupAlgQuery tSrs F → Type :=
  fun _ => F × F

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}

/-- Project an algebraic proof to its commitment-only `FSPlookupProof` via `kzgCommit srs`. -/
@[expose] def FSPlookupAlgProof.toFSPlookupProof (srs : KZGSRS P desc tSrs)
    (pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) :
    FSPlookupProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc) where
  commF := kzgCommit srs pf.fPoly.val
  commH₁ := kzgCommit srs pf.h₁Poly.val
  commH₂ := kzgCommit srs pf.h₂Poly.val
  commZ := kzgCommit srs pf.zPoly.val
  commQ := kzgCommit srs pf.qPoly.val
  evals := pf.evals
  opens := pf.opens

/-- Commit all polynomials in a degree-bounded algebraic RO query to obtain its commitment-only
`FSPlookupQuery`. -/
@[expose] def commitAlgQuery (srs : KZGSRS P desc tSrs) (commT : P.G₀.Carrier desc) :
    FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc)) →
      FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc))
  | .algRound1 fP h1P h2P =>
      .round1 commT (kzgCommit srs fP.val) (kzgCommit srs h1P.val) (kzgCommit srs h2P.val)
  | .algRound2 fP h1P h2P β γ zP =>
      .round2 commT (kzgCommit srs fP.val) (kzgCommit srs h1P.val) (kzgCommit srs h2P.val) β γ
        (kzgCommit srs zP.val)
  | .algRound3 fP h1P h2P β γ zP v qP =>
      .round3 commT (kzgCommit srs fP.val) (kzgCommit srs h1P.val) (kzgCommit srs h2P.val) β γ
        (kzgCommit srs zP.val) v (kzgCommit srs qP.val)

/-- Algebraic cache entry pairing the first recorded degree-bounded algebraic query with its
sampled random-oracle response. -/
structure FSPlookupAlgRecord (tSrs : ℕ) (F : Type) [Semiring F] where
  /-- First degree-bounded algebraic query recorded at this commitment key. -/
  algQuery : FSPlookupAlgQuery tSrs F
  /-- Uniform random-oracle response sampled for this commitment key. -/
  response : F × F

/-- Cache type for `fsPlookupAlgHandler`: maps commitment keys `FSPlookupQuery` to
`FSPlookupAlgRecord` entries. -/
abbrev FSPlookupAlgCache (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ) : Type :=
  List (FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) ×
    FSPlookupAlgRecord tSrs (ZMod (P.G₀.order desc)))

/-- Commitment-keyed lazy ROM handler with algebraic trace: lookups match ONLY on the commitment
tuple `commitAlgQuery srs commT algQ`; fresh queries sample uniform `(ZMod q × ZMod q)` and record
the accompanying degree-bounded algebraic query as ghost state. -/
@[expose] noncomputable def fsPlookupAlgHandler (srs : KZGSRS P desc tSrs)
    (commT : P.G₀.Carrier desc) (algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))) :
    StateT (FSPlookupAlgCache P desc tSrs) PMF
      (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)) := fun cache =>
  let key := commitAlgQuery srs commT algQ
  match cache.lookup key with
  | some rec => pure (rec.response, cache)
  | none => do
      let resp ← PMF.uniformOfFintype (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc))
      pure (resp, (key, ⟨algQ, resp⟩) :: cache)

/-- Strip the ghost algebraic queries from an `FSPlookupAlgCache`, leaving the raw commitment-keyed
RO cache. -/
@[expose] def stripAlgCache (cache : FSPlookupAlgCache P desc tSrs) :
    List (FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) ×
      (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc))) :=
  cache.map fun (key, rec) => (key, rec.response)

private theorem lookup_stripAlgCache (cache : FSPlookupAlgCache P desc tSrs)
    (key : FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc))) :
    (stripAlgCache cache).lookup key = (cache.lookup key).map FSPlookupAlgRecord.response := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, rec⟩
    simp only [stripAlgCache, List.map_cons, List.lookup_cons]
    cases (key == k)
    · exact ih
    · rfl

/-- **Commitment-only RO equivalence**: dropping ghost algebraic queries from `fsPlookupAlgHandler`
produces the exact same response-and-cache distribution as standard commitment-keyed `memoize`. -/
theorem fsPlookupAlgHandler_strip_eq_memoize (srs : KZGSRS P desc tSrs)
    (commT : P.G₀.Carrier desc) (algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc)))
    (cache : FSPlookupAlgCache P desc tSrs) :
    (fsPlookupAlgHandler srs commT algQ cache).map (fun r => (r.1, stripAlgCache r.2)) =
      memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)))
        (commitAlgQuery srs commT algQ) (stripAlgCache cache) := by
  simp only [fsPlookupAlgHandler, memoize, lookup_stripAlgCache]
  cases h : cache.lookup (commitAlgQuery srs commT algQ) with
  | none =>
    simp [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, stripAlgCache]
  | some v =>
    simp [PMF.monad_pure_eq_pure]

/-- Predicate that a proof's commitment-keyed RO lookup matched an earlier query carrying a
different degree-`≤ tSrs` polynomial tuple (`rec.algQuery ≠ algQ`). -/
@[expose] def HasProofCommitCollision (srs : KZGSRS P desc tSrs) (commT : P.G₀.Carrier desc)
    (cache : FSPlookupAlgCache P desc tSrs)
    (pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))
    (β γ v : ZMod (P.G₀.order desc)) : Prop :=
  let q1 := FSPlookupAlgQuery.algRound1 pf.fPoly pf.h₁Poly pf.h₂Poly
  let q2 := FSPlookupAlgQuery.algRound2 pf.fPoly pf.h₁Poly pf.h₂Poly β γ pf.zPoly
  let q3 := FSPlookupAlgQuery.algRound3 pf.fPoly pf.h₁Poly pf.h₂Poly β γ pf.zPoly v pf.qPoly
  (∃ rec, cache.lookup (commitAlgQuery srs commT q1) = some rec ∧ rec.algQuery ≠ q1) ∨
  (∃ rec, cache.lookup (commitAlgQuery srs commT q2) = some rec ∧ rec.algQuery ≠ q2) ∨
  (∃ rec, cache.lookup (commitAlgQuery srs commT q3) = some rec ∧ rec.algQuery ≠ q3)

private theorem exists_kzgCommit_collision_of_algQuery_ne {srs : KZGSRS P desc tSrs}
    {commT : P.G₀.Carrier desc}
    {q₁ q₂ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))}
    (hne : q₁ ≠ q₂) (hcomm : commitAlgQuery srs commT q₁ = commitAlgQuery srs commT q₂) :
    ∃ p₁ p₂ : Polynomial (ZMod (P.G₀.order desc)),
      p₁.natDegree ≤ tSrs ∧ p₂.natDegree ≤ tSrs ∧ p₁ ≠ p₂ ∧
      kzgCommit srs p₁ = kzgCommit srs p₂ := by
  by_contra hno
  have hinj : ∀ p₁ p₂ : DegBoundPoly tSrs (ZMod (P.G₀.order desc)),
      kzgCommit srs p₁.val = kzgCommit srs p₂.val → p₁ = p₂ := fun p₁ p₂ hc =>
    Subtype.ext (by_contra fun h => hno ⟨p₁.val, p₂.val, p₁.property, p₂.property, h, hc⟩)
  cases q₁ <;> cases q₂ <;> simp only [commitAlgQuery, FSPlookupQuery.round1.injEq,
    FSPlookupQuery.round2.injEq, FSPlookupQuery.round3.injEq, reduceCtorEq] at hcomm
  · rcases hcomm with ⟨_, hF, h1, h2⟩
    exact hne (by rw [hinj _ _ hF, hinj _ _ h1, hinj _ _ h2])
  · rcases hcomm with ⟨_, hF, h1, h2, rfl, rfl, hZ⟩
    exact hne (by rw [hinj _ _ hF, hinj _ _ h1, hinj _ _ h2, hinj _ _ hZ])
  · rcases hcomm with ⟨_, hF, h1, h2, rfl, rfl, hZ, rfl, hQ⟩
    exact hne (by rw [hinj _ _ hF, hinj _ _ h1, hinj _ _ h2, hinj _ _ hZ, hinj _ _ hQ])

/-- Any `HasProofCommitCollision` on a well-formed cache yields two distinct degree-`≤ tSrs`
polynomials with equal KZG commitments. -/
theorem exists_kzgCommit_collision_of_hasProofCommitCollision {srs : KZGSRS P desc tSrs}
    {commT : P.G₀.Carrier desc} {cache : FSPlookupAlgCache P desc tSrs}
    (hvalid : ∀ key rec, (key, rec) ∈ cache → key = commitAlgQuery srs commT rec.algQuery)
    {pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)}
    {β γ v : ZMod (P.G₀.order desc)}
    (hcoll : HasProofCommitCollision srs commT cache pf β γ v) :
    ∃ p₁ p₂ : Polynomial (ZMod (P.G₀.order desc)),
      p₁.natDegree ≤ tSrs ∧ p₂.natDegree ≤ tSrs ∧ p₁ ≠ p₂ ∧
      kzgCommit srs p₁ = kzgCommit srs p₂ := by
  have hfrom : ∀ {algQ} {rec : FSPlookupAlgRecord tSrs (ZMod (P.G₀.order desc))},
      cache.lookup (commitAlgQuery srs commT algQ) = some rec → rec.algQuery ≠ algQ →
      ∃ p₁ p₂ : Polynomial (ZMod (P.G₀.order desc)),
        p₁.natDegree ≤ tSrs ∧ p₂.natDegree ≤ tSrs ∧ p₁ ≠ p₂ ∧
        kzgCommit srs p₁ = kzgCommit srs p₂ := by
    intro algQ rec hlu hne
    obtain ⟨before, after, hlist, _⟩ := List.lookup_eq_some_iff.mp hlu
    have hmem : (commitAlgQuery srs commT algQ, rec) ∈ cache := by simp [hlist]
    exact exists_kzgCommit_collision_of_algQuery_ne hne (hvalid _ _ hmem).symm
  rcases hcoll with ⟨rec, hlu, hne⟩ | ⟨rec, hlu, hne⟩ | ⟨rec, hlu, hne⟩
  · exact hfrom hlu hne
  · exact hfrom hlu hne
  · exact hfrom hlu hne

/-- Any `HasProofCommitCollision` on a well-formed cache under `KZGSRS.setup P desc tSrs τ` yields
an explicit nonzero degree-`≤ tSrs` polynomial vanishing at the SRS trapdoor `τ`. -/
theorem exists_trapdoor_annihilator_of_hasProofCommitCollision {τ : ZMod (P.G₀.order desc)}
    {commT : P.G₀.Carrier desc} {cache : FSPlookupAlgCache P desc tSrs}
    (hvalid : ∀ key rec, (key, rec) ∈ cache →
      key = commitAlgQuery (KZGSRS.setup P desc tSrs τ) commT rec.algQuery)
    {pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)}
    {β γ v : ZMod (P.G₀.order desc)}
    (hcoll : HasProofCommitCollision (KZGSRS.setup P desc tSrs τ) commT cache pf β γ v) :
    ∃ r : Polynomial (ZMod (P.G₀.order desc)),
      r ≠ 0 ∧ r.natDegree ≤ tSrs ∧ r.eval τ = 0 := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, hcomm⟩ :=
    exists_kzgCommit_collision_of_hasProofCommitCollision hvalid hcoll
  rw [kzgCommit_setup hp₁, kzgCommit_setup hp₂] at hcomm
  have heval : p₁.eval τ = p₂.eval τ := (P.G₀.smul_generator_bijective desc).1 hcomm
  refine ⟨p₁ - p₂, sub_ne_zero.mpr hne,
    (Polynomial.natDegree_sub_le p₁ p₂).trans (max_le hp₁ hp₂), ?_⟩
  rw [Polynomial.eval_sub, heval, sub_self]

/-- Shifted-trapdoor extraction witness predicate for a degree-bounded algebraic Fiat–Shamir
proof. -/
@[expose] def IsValidFSPlookupTrapdoor (τ : ZMod (P.G₀.order desc)) (d : ℕ)
    (ω ζ : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) : Prop :=
  let srs := KZGSRS.setup P desc tSrs τ
  ∃ z w, plookupKZGExtract srs ω ζ pf.fPoly.val (plookupInterp d ω t) pf.h₁Poly.val pf.h₂Poly.val
      pf.zPoly.val pf.qPoly.val pf.evals pf.opens = some (z, w) ∧
    τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc ∧
    P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc

/-- Outcome record of running an algebraic ROM prover followed by the 3 verifier RO queries. -/
structure FSPlookupRunResult (tSrs : ℕ) (F G₀ : Type) [Semiring F] where
  /-- Prover's degree-bounded algebraic proof. -/
  proof : FSPlookupAlgProof tSrs F G₀
  /-- Derived round-1 challenge `β`. -/
  β : F
  /-- Derived round-1 challenge `γ`. -/
  γ : F
  /-- Derived round-2 challenge `v`. -/
  v : F
  /-- Derived round-3 challenge `ζ`. -/
  ζ : F

/-- Execute a degree-bounded algebraic ROM prover `prover` and then derive the verifier's three
Fiat–Shamir challenges `(β, γ)`, `v`, `ζ` via the RO. -/
@[expose] noncomputable def fsPlookupAlgRunProg
    (prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) :
    ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupRunResult tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) := do
  let pf ← prover
  let bg ← ProbOracleComp.query (.algRound1 pf.fPoly pf.h₁Poly pf.h₂Poly)
  let vPair ← ProbOracleComp.query (.algRound2 pf.fPoly pf.h₁Poly pf.h₂Poly bg.1 bg.2 pf.zPoly)
  let zPair ← ProbOracleComp.query
    (.algRound3 pf.fPoly pf.h₁Poly pf.h₂Poly bg.1 bg.2 pf.zPoly vPair.1 pf.qPoly)
  return ⟨pf, bg.1, bg.2, vPair.1, zPair.1⟩

/-- Joint execution distribution of `fsPlookupAlgRunProg prover` under `fsPlookupAlgHandler` from
the empty cache `[]`. -/
@[expose] noncomputable def fsPlookupAlgRunPMF (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) :
    PMF (FSPlookupRunResult tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc) ×
      FSPlookupAlgCache P desc tSrs) :=
  let srs := KZGSRS.setup P desc tSrs τ
  let commT := kzgCommit srs (plookupInterp d ω t)
  ProbOracleComp.runWith (fsPlookupAlgHandler srs commT) (fsPlookupAlgRunProg prover) []

/-- Cheating `Game` for Fiat–Shamir KZG-Plookup against a degree-bounded algebraic ROM prover:
accepts iff `plookupKZGVerify` accepts against the derived Fiat–Shamir challenges and some witness
node `fPoly(ω^i)` lies outside `Set.range t`. -/
@[expose] noncomputable def fsPlookupKZGCheatGame (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let tPoly := plookupInterp d ω t
  (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).map fun ⟨res, _⟩ =>
    let pf := res.proof
    let comms := plookupKZGCommit srs pf.fPoly.val tPoly pf.h₁Poly.val pf.h₂Poly.val pf.zPoly.val
      pf.qPoly.val
    @decide (plookupKZGVerify srs d ω res.β res.γ res.v res.ζ comms pf.evals pf.opens = true ∧
      ∃ i : Fin (d + 1), pf.fPoly.val.eval (ω ^ i.val) ∉ Set.range t) (Classical.propDecidable _)

/-- Escape `Game` for Fiat–Shamir KZG-Plookup against a degree-bounded algebraic ROM prover: the
prover wins `fsPlookupKZGCheatGame` while neither `plookupKZGExtract` returns a valid shifted
trapdoor nor a degree-`≤ tSrs` commitment collision occurred on any of the three proof queries. -/
@[expose] noncomputable def fsPlookupKZGEscapeGame (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let tPoly := plookupInterp d ω t
  let commT := kzgCommit srs tPoly
  (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).map fun ⟨res, cache⟩ =>
    let pf := res.proof
    let comms := plookupKZGCommit srs pf.fPoly.val tPoly pf.h₁Poly.val pf.h₂Poly.val pf.zPoly.val
      pf.qPoly.val
    @decide (plookupKZGVerify srs d ω res.β res.γ res.v res.ζ comms pf.evals pf.opens = true ∧
      (∃ i : Fin (d + 1), pf.fPoly.val.eval (ω ^ i.val) ∉ Set.range t) ∧
      ¬ IsValidFSPlookupTrapdoor (tSrs := tSrs) τ d ω res.ζ t pf ∧
      ¬ HasProofCommitCollision srs commT cache pf res.β res.γ res.v) (Classical.propDecidable _)

/-- Trapdoor-extraction or degree-bounded commitment-collision `Game` for Fiat–Shamir KZG-Plookup.
-/
@[expose] noncomputable def fsPlookupKZGExtractOrCollGame (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let commT := kzgCommit srs (plookupInterp d ω t)
  (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).map fun ⟨res, cache⟩ =>
    @decide (IsValidFSPlookupTrapdoor (tSrs := tSrs) τ d ω res.ζ t res.proof ∨
      HasProofCommitCollision srs commT cache res.proof res.β res.γ res.v)
      (Classical.propDecidable _)

/-- Single-entry ROM soundness-escape bad event across all three domain-separated query types. -/
private def fsPlookupBadEntry {d : ℕ} (ω : ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc)))
    (resp : ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)) : Prop :=
  match algQ with
  | .algRound1 fPoly h₁Poly h₂Poly =>
      (∃ i : Fin (d + 1), fPoly.val.eval (ω ^ i.val) ∉ Set.range t) ∧
        plookupEvalLHS (fun k : Fin (d + 1) => fPoly.val.eval (ω ^ k.val)) t resp.1 resp.2 =
          plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => h₁Poly.val.eval (ω ^ k.val))
            (fun k : Fin (d + 2) => h₂Poly.val.eval (ω ^ k.val))) resp.1 resp.2
  | .algRound2 fPoly h₁Poly h₂Poly β γ zPoly =>
      ¬ PlookupSubgroupCheck d ω β γ fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
          zPoly.val ∧
        X ^ (d + 2) - 1 ∣
          plookupAggPoly d ω β γ resp.1 fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
            zPoly.val
  | .algRound3 fPoly h₁Poly h₂Poly β γ zPoly v qPoly =>
      ¬ (X ^ (d + 2) - 1 ∣
        plookupAggPoly d ω β γ v fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
          zPoly.val) ∧
      (plookupAggPoly d ω β γ v fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
          zPoly.val).eval resp.1 =
        qPoly.val.eval resp.1 * (resp.1 ^ (d + 2) - 1)

/-- Monotone bad-cache predicate: some fresh RO sample in `cache` triggered `fsPlookupBadEntry`. -/
private def fsPlookupBadCache {d : ℕ} (ω : ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc)) (cache : FSPlookupAlgCache P desc tSrs) : Prop :=
  ∃ key rec, (key, rec) ∈ cache ∧ fsPlookupBadEntry ω t rec.algQuery rec.response

private theorem toOuterMeasure_fst_prod_le {F : Type*} [Fintype F] [Nonempty F]
    (S : Set F) (B : ℝ≥0∞) (hS : (PMF.uniformOfFintype F).toOuterMeasure S ≤ B) :
    (PMF.uniformOfFintype (F × F)).toOuterMeasure {p : F × F | p.1 ∈ S} ≤ B := by
  have hmap : (PMF.uniformOfFintype (F × F)).map Prod.fst = PMF.uniformOfFintype F := by
    classical
    ext x
    rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
    have hsum : (∑ b : F × F, if x = b.1 then (PMF.uniformOfFintype (F × F)) b else 0) =
        ∑ _b : F, (Fintype.card (F × F) : ℝ≥0∞)⁻¹ := by
      rw [Fintype.sum_prod_type]
      simp
    convert hsum.trans _ using 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)),
      ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
  rw [← hmap, PMF.toOuterMeasure_map_apply] at hS
  exact hS

private theorem fsPlookupBadEntry_round3_measure_le {d : ℕ} {ω : ZMod (P.G₀.order desc)}
    (htSrs : d + 1 ≤ tSrs) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (fPoly h₁Poly h₂Poly : DegBoundPoly tSrs (ZMod (P.G₀.order desc)))
    (β γ : ZMod (P.G₀.order desc)) (zPoly : DegBoundPoly tSrs (ZMod (P.G₀.order desc)))
    (v : ZMod (P.G₀.order desc)) (qPoly : DegBoundPoly tSrs (ZMod (P.G₀.order desc))) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc))).toOuterMeasure
        {resp | fsPlookupBadEntry ω t (.algRound3 fPoly h₁Poly h₂Poly β γ zPoly v qPoly) resp} ≤
      ((max (4 * d + 4) (3 * tSrs + 1) : ℕ) : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞) := by
  let q := P.G₀.order desc
  by_cases hndvd : ¬ (X ^ (d + 2) - 1 ∣
      plookupAggPoly d ω β γ v fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val zPoly.val)
  · have ht_deg : (plookupInterp d ω t).natDegree ≤ tSrs :=
      (natDegree_plookupInterp_le t).trans htSrs
    have hq_deg : qPoly.val.natDegree + (d + 2) ≤ 3 * tSrs + 1 := by
      have hq := qPoly.property
      omega
    have hU := toOuterMeasure_plookupQuot_eval_eq_le (qPoly := qPoly.val) hndvd htSrs
      fPoly.property ht_deg h₁Poly.property h₂Poly.property zPoly.property hq_deg
    rw [ZMod.card q] at hU
    have hsub : {resp : ZMod q × ZMod q |
        fsPlookupBadEntry ω t (.algRound3 fPoly h₁Poly h₂Poly β γ zPoly v qPoly) resp} ⊆
        {p : ZMod q × ZMod q |
          (plookupAggPoly d ω β γ v fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
              zPoly.val).eval p.1 =
            qPoly.val.eval p.1 * (p.1 ^ (d + 2) - 1)} := fun _ h => h.2
    refine (MeasureTheory.measure_mono hsub).trans ?_
    exact toOuterMeasure_fst_prod_le _ _ (hU.trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (le_max_right _ _)) _))
  · have hemp : {resp : ZMod q × ZMod q |
        fsPlookupBadEntry ω t (.algRound3 fPoly h₁Poly h₂Poly β γ zPoly v qPoly) resp} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, fsPlookupBadEntry]
      rintro ⟨hnd, _⟩
      exact hndvd hnd
    rw [hemp]
    simp

private theorem fsPlookupBadEntry_measure_le {d : ℕ} {ω : ZMod (P.G₀.order desc)}
    (htSrs : d + 1 ≤ tSrs) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc))).toOuterMeasure
        {resp | fsPlookupBadEntry ω t algQ resp} ≤
      ((max (4 * d + 4) (3 * tSrs + 1) : ℕ) : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞) := by
  let q := P.G₀.order desc
  cases algQ with
  | algRound1 fPoly h₁Poly h₂Poly =>
    by_cases hbad : ∃ i : Fin (d + 1), fPoly.val.eval (ω ^ i.val) ∉ Set.range t
    · have hsub : {resp : ZMod q × ZMod q |
          fsPlookupBadEntry ω t (.algRound1 fPoly h₁Poly h₂Poly) resp} ⊆
          {resp : ZMod q × ZMod q |
            plookupEvalLHS (fun k : Fin (d + 1) => fPoly.val.eval (ω ^ k.val)) t resp.1 resp.2 =
              plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => h₁Poly.val.eval (ω ^ k.val))
                (fun k : Fin (d + 2) => h₂Poly.val.eval (ω ^ k.val))) resp.1 resp.2} :=
        fun _ h => h.2
      have hU := toOuterMeasure_plookupEval_eq_le hbad
        (plookupGlueS (fun k : Fin (d + 2) => h₁Poly.val.eval (ω ^ k.val))
          (fun k : Fin (d + 2) => h₂Poly.val.eval (ω ^ k.val)))
      rw [ZMod.card q] at hU
      refine (MeasureTheory.measure_mono hsub).trans (hU.trans ?_)
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
    · have hemp : {resp : ZMod q × ZMod q |
          fsPlookupBadEntry ω t (.algRound1 fPoly h₁Poly h₂Poly) resp} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, fsPlookupBadEntry]
        rintro ⟨h1, _⟩
        exact hbad h1
      rw [hemp]
      simp
  | algRound2 fPoly h₁Poly h₂Poly β γ zPoly =>
    by_cases hchk :
        PlookupSubgroupCheck d ω β γ fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
          zPoly.val
    · have hemp : {resp : ZMod q × ZMod q |
          fsPlookupBadEntry ω t (.algRound2 fPoly h₁Poly h₂Poly β γ zPoly) resp} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, fsPlookupBadEntry]
        rintro ⟨h1, _⟩
        exact h1 hchk
      rw [hemp]
      simp
    · have hsub : {resp : ZMod q × ZMod q |
          fsPlookupBadEntry ω t (.algRound2 fPoly h₁Poly h₂Poly β γ zPoly) resp} ⊆
          {p : ZMod q × ZMod q | p.1 ∈ {v : ZMod q | X ^ (d + 2) - 1 ∣
            plookupAggPoly d ω β γ v fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
              zPoly.val}} :=
        fun _ h => h.2
      refine (MeasureTheory.measure_mono hsub).trans (toOuterMeasure_fst_prod_le _ _ ?_)
      have hU := toOuterMeasure_plookupAgg_dvd_le hchk
      rw [ZMod.card q] at hU
      exact hU.trans (ENNReal.div_le_div_right
        (by exact_mod_cast (by omega : 3 ≤ max (4 * d + 4) (3 * tSrs + 1))) _)
  | algRound3 fPoly h₁Poly h₂Poly β γ zPoly v qPoly =>
    exact fsPlookupBadEntry_round3_measure_le htSrs t fPoly h₁Poly h₂Poly β γ zPoly v qPoly

private theorem mem_cache_of_algHandler_support {srs : KZGSRS P desc tSrs}
    {commT : P.G₀.Carrier desc} {algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))}
    {cache cache' : FSPlookupAlgCache P desc tSrs}
    {resp : ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)}
    (hmem : (resp, cache') ∈ (fsPlookupAlgHandler srs commT algQ cache).support) :
    ∃ rec, cache'.lookup (commitAlgQuery srs commT algQ) = some rec ∧
      rec.response = resp ∧
      (commitAlgQuery srs commT algQ, rec) ∈ cache' := by
  simp only [fsPlookupAlgHandler] at hmem
  cases hlu : cache.lookup (commitAlgQuery srs commT algQ) with
  | some rec =>
    simp only [hlu, PMF.monad_pure_eq_pure] at hmem
    supp_cases hmem with ⟨rfl, rfl⟩
    obtain ⟨before, after, hlist, _⟩ := List.lookup_eq_some_iff.mp hlu
    exact ⟨rec, hlu, rfl, by simp [hlist]⟩
  | none =>
    simp only [hlu, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hmem
    supp_cases hmem with ⟨r', rfl, rfl⟩
    exact ⟨⟨algQ, resp⟩, by simp, rfl, List.mem_cons_self⟩

private theorem lookup_preserved_of_algHandler_support {srs : KZGSRS P desc tSrs}
    {commT : P.G₀.Carrier desc} {algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))}
    {cache cache' : FSPlookupAlgCache P desc tSrs}
    {key : FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc))}
    {rec : FSPlookupAlgRecord tSrs (ZMod (P.G₀.order desc))}
    {resp : ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)}
    (hne : key ≠ commitAlgQuery srs commT algQ)
    (hlu : cache.lookup key = some rec)
    (hmem : (resp, cache') ∈ (fsPlookupAlgHandler srs commT algQ cache).support) :
    cache'.lookup key = some rec ∧ (key, rec) ∈ cache' := by
  simp only [fsPlookupAlgHandler] at hmem
  cases hlu2 : cache.lookup (commitAlgQuery srs commT algQ) with
  | some p =>
    simp only [hlu2, PMF.monad_pure_eq_pure] at hmem
    supp_cases hmem with ⟨_, rfl⟩
    obtain ⟨before, after, hlist, _⟩ := List.lookup_eq_some_iff.mp hlu
    exact ⟨hlu, by simp [hlist]⟩
  | none =>
    simp only [hlu2, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hmem
    supp_cases hmem with ⟨r', _, rfl⟩
    obtain ⟨before, after, hlist, _⟩ := List.lookup_eq_some_iff.mp hlu
    refine ⟨?_, List.mem_cons_of_mem _ (by simp [hlist])⟩
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hlu]

private theorem fsPlookupBadCache_of_escape {τ : ZMod (P.G₀.order desc)} {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : d + 1 ≤ tSrs)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    {prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))}
    {res : FSPlookupRunResult tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)}
    {cache' : FSPlookupAlgCache P desc tSrs}
    (hsupp : (res, cache') ∈ (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).support)
    (hver : plookupKZGVerify (KZGSRS.setup P desc tSrs τ) d ω res.β res.γ res.v res.ζ
      (plookupKZGCommit (KZGSRS.setup P desc tSrs τ) res.proof.fPoly.val (plookupInterp d ω t)
        res.proof.h₁Poly.val res.proof.h₂Poly.val res.proof.zPoly.val res.proof.qPoly.val)
      res.proof.evals res.proof.opens = true)
    (hbad : ∃ i : Fin (d + 1), res.proof.fPoly.val.eval (ω ^ i.val) ∉ Set.range t)
    (hno_trap : ¬ IsValidFSPlookupTrapdoor (tSrs := tSrs) τ d ω res.ζ t res.proof)
    (hno_coll : ¬ HasProofCommitCollision (KZGSRS.setup P desc tSrs τ)
      (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω t))
      cache' res.proof res.β res.γ res.v) :
    fsPlookupBadCache ω t cache' := by
  let srs := KZGSRS.setup P desc tSrs τ
  let commT := kzgCommit srs (plookupInterp d ω t)
  simp only [fsPlookupAlgRunPMF, fsPlookupAlgRunProg, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at hsupp
  supp_cases hsupp with ⟨⟨pf, c0⟩, _, ⟨bg, c1⟩, hm1, ⟨vPair, c2⟩, hm2, ⟨zPair, c3⟩, hm3, rfl, rfl⟩
  let q1 := FSPlookupAlgQuery.algRound1 pf.fPoly pf.h₁Poly pf.h₂Poly
  let q2 := FSPlookupAlgQuery.algRound2 pf.fPoly pf.h₁Poly pf.h₂Poly bg.1 bg.2 pf.zPoly
  let q3 := FSPlookupAlgQuery.algRound3 pf.fPoly pf.h₁Poly pf.h₂Poly bg.1 bg.2 pf.zPoly vPair.1
    pf.qPoly
  obtain ⟨rec1, hlu1, hresp1, _⟩ := mem_cache_of_algHandler_support hm1
  obtain ⟨rec2, hlu2, hresp2, _⟩ := mem_cache_of_algHandler_support hm2
  obtain ⟨rec3, hlu3, hresp3, hmem3⟩ := mem_cache_of_algHandler_support hm3
  have ⟨hlu1_c2, _⟩ := lookup_preserved_of_algHandler_support (by simp [commitAlgQuery]) hlu1 hm2
  have ⟨hlu1_c3, hmem1⟩ :=
    lookup_preserved_of_algHandler_support (by simp [commitAlgQuery]) hlu1_c2 hm3
  have ⟨hlu2_c3, hmem2⟩ :=
    lookup_preserved_of_algHandler_support (by simp [commitAlgQuery]) hlu2 hm3
  have hprev1 : rec1.algQuery = q1 := by_contra fun hne => hno_coll (Or.inl ⟨rec1, hlu1_c3, hne⟩)
  have hprev2 : rec2.algQuery = q2 :=
    by_contra fun hne => hno_coll (Or.inr (Or.inl ⟨rec2, hlu2_c3, hne⟩))
  have hprev3 : rec3.algQuery = q3 :=
    by_contra fun hne => hno_coll (Or.inr (Or.inr ⟨rec3, hlu3, hne⟩))
  have ht_deg : (plookupInterp d ω t).natDegree ≤ tSrs :=
    (natDegree_plookupInterp_le t).trans htSrs
  have hpoly_id : (plookupAggPoly d ω bg.1 bg.2 vPair.1 pf.fPoly.val (plookupInterp d ω t)
      pf.h₁Poly.val pf.h₂Poly.val pf.zPoly.val).eval zPair.1 =
      pf.qPoly.val.eval zPair.1 * (zPair.1 ^ (d + 2) - 1) := by
    rcases plookupKZGVerify_evalCheck_or_extractTrapdoor τ d ω bg.1 bg.2 vPair.1 zPair.1
      pf.fPoly.property ht_deg pf.h₁Poly.property pf.h₂Poly.property pf.zPoly.property
      pf.qPoly.property hver with hid | ⟨z, w, hext, htrap⟩
    · exact hid
    · exact absurd ⟨z, w, hext, htrap⟩ hno_trap
  by_cases hev :
      plookupEvalLHS (fun k : Fin (d + 1) => pf.fPoly.val.eval (ω ^ k.val)) t bg.1 bg.2 =
        plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => pf.h₁Poly.val.eval (ω ^ k.val))
          (fun k : Fin (d + 2) => pf.h₂Poly.val.eval (ω ^ k.val))) bg.1 bg.2
  · refine ⟨_, rec1, hmem1, ?_⟩
    rw [hprev1, hresp1]
    exact ⟨hbad, hev⟩
  · have hchk : ¬ PlookupSubgroupCheck d ω bg.1 bg.2 pf.fPoly.val (plookupInterp d ω t)
        pf.h₁Poly.val pf.h₂Poly.val pf.zPoly.val := fun h => by
      have he := plookupIOP_evalEq_of_subgroupCheck hω h
      have ht_eval : (fun k : Fin (d + 2) => (plookupInterp d ω t).eval (ω ^ k.val)) = t :=
        funext fun k => eval_plookupInterp hω t k
      rw [ht_eval] at he
      exact hev he
    by_cases hdvd : X ^ (d + 2) - 1 ∣
        plookupAggPoly d ω bg.1 bg.2 vPair.1 pf.fPoly.val (plookupInterp d ω t)
          pf.h₁Poly.val pf.h₂Poly.val pf.zPoly.val
    · refine ⟨_, rec2, hmem2, ?_⟩
      rw [hprev2, hresp2]
      exact ⟨hchk, hdvd⟩
    · refine ⟨_, rec3, hmem3, ?_⟩
      rw [hprev3, hresp3]
      exact ⟨hdvd, hpoly_id⟩

private theorem fsPlookupAlgHandler_bad_step_le {d : ℕ} {ω : ZMod (P.G₀.order desc)}
    (srs : KZGSRS P desc tSrs) (commT : P.G₀.Carrier desc) (htSrs : d + 1 ≤ tSrs)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc)))
    (cache : FSPlookupAlgCache P desc tSrs)
    (hgood : ¬ fsPlookupBadCache ω t cache) :
    (fsPlookupAlgHandler srs commT algQ cache).toOuterMeasure
        {x | fsPlookupBadCache ω t x.2} ≤
      ((fun _ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc)) => 1) algQ : ℕ) *
        (((max (4 * d + 4) (3 * tSrs + 1) : ℕ) : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞)) := by
  simp only [Nat.cast_one, one_mul, fsPlookupAlgHandler]
  cases hlu : cache.lookup (commitAlgQuery srs commT algQ) with
  | some p =>
    simp [PMF.monad_pure_eq_pure, PMF.toOuterMeasure_pure_apply, hgood]
  | none =>
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    refine (le_of_eq ?_).trans (fsPlookupBadEntry_measure_le (ω := ω) htSrs t algQ)
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun resp => ?_
    have hiff : fsPlookupBadCache ω t
        ((commitAlgQuery srs commT algQ, ⟨algQ, resp⟩) :: cache) ↔
        fsPlookupBadEntry ω t algQ resp := by
      constructor
      · rintro ⟨k, r, he, hbe⟩
        rcases List.mem_cons.mp he with hhead | hrest
        · rcases Prod.mk.inj hhead with ⟨_, rfl⟩
          exact hbe
        · exact absurd ⟨k, r, hrest, hbe⟩ hgood
      · intro hbe
        exact ⟨_, _, List.mem_cons_self, hbe⟩
    by_cases hb : fsPlookupBadEntry ω t algQ resp <;> simp [hiff, hb]

/-- **Fiat–Shamir Plookup-KZG `Q`-query algebraic ROM escape soundness** in canonical
`Game.advantage` (`ℝ≥0`, advancing `#13158` Item 3): for any `Q`-query degree-`≤ tSrs` algebraic
ROM prover `prover`, primitive `(d + 2)`-th root of unity `ω`, and `d + 1 ≤ tSrs`,
`Game.advantage (fsPlookupKZGEscapeGame τ ω t prover) (PMF.pure false) ≤
(Q + 3) * max (4 * d + 4) (3 * tSrs + 1) / q`. -/
theorem fsPlookupKZGEscapeGame_advantage_le (τ : ZMod (P.G₀.order desc)) {d Q : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : d + 1 ≤ tSrs)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    {prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))}
    (hQ : prover.IsQueryBounded Q) :
    Game.advantage (fsPlookupKZGEscapeGame (tSrs := tSrs) τ ω t prover) (PMF.pure false) ≤
      ((Q + 3 : ℕ) : ℝ≥0) * ((max (4 * d + 4) (3 * tSrs + 1) : ℕ) : ℝ≥0) /
        (P.G₀.order desc : ℝ≥0) := by
  let q := P.G₀.order desc
  let srs := KZGSRS.setup P desc tSrs τ
  let commT := kzgCommit srs (plookupInterp d ω t)
  let ε : ℝ≥0∞ := ((max (4 * d + 4) (3 * tSrs + 1) : ℕ) : ℝ≥0∞) / q
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order desc).ne_zero
  rw [Game.advantage_pure_false, fsPlookupKZGEscapeGame,
    Game.succProbability_map_le_iff_toOuterMeasure_le, ENNReal.coe_div hq0, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.coe_natCast, mul_div_assoc]
  have hQ_run : (fsPlookupAlgRunProg (P := P) (desc := desc) prover).IsQueryBounded (Q + 3) := by
    have hq1 : ∀ (algQ : FSPlookupAlgQuery tSrs (ZMod q)),
        (ProbOracleComp.query (spec := FSPlookupAlgROSpec tSrs (ZMod q)) algQ).IsQueryBounded 1 :=
      fun algQ => OracleComp.IsCostBounded.query (spec := _)
        (cost := Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inr algQ)
    exact hQ.bind fun pf =>
      (hq1 _).bind fun bg => (hq1 _).bind fun vPair => (hq1 _).bind fun zPair => .pure _ 0
  have hle_bad : (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).toOuterMeasure
      {r | @decide (
        plookupKZGVerify srs d ω r.1.β r.1.γ r.1.v r.1.ζ
          (plookupKZGCommit srs r.1.proof.fPoly.val (plookupInterp d ω t) r.1.proof.h₁Poly.val
            r.1.proof.h₂Poly.val r.1.proof.zPoly.val r.1.proof.qPoly.val)
          r.1.proof.evals r.1.proof.opens = true ∧
        (∃ i : Fin (d + 1), r.1.proof.fPoly.val.eval (ω ^ i.val) ∉ Set.range t) ∧
        ¬ IsValidFSPlookupTrapdoor (tSrs := tSrs) τ d ω r.1.ζ t r.1.proof ∧
        ¬ HasProofCommitCollision srs commT r.2 r.1.proof r.1.β r.1.γ r.1.v)
        (Classical.propDecidable _) = true} ≤
      (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).toOuterMeasure
        {r | fsPlookupBadCache ω t r.2} := by
    refine (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).toOuterMeasure_mono
      fun ⟨res, cache'⟩ h => ?_
    rcases h with ⟨hdec, hmem⟩
    rcases (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hdec with
      ⟨hver, hbad, hnt, hnc⟩
    exact fsPlookupBadCache_of_escape hω htSrs t hmem hver hbad hnt hnc
  have hbound := ProbOracleComp.toOuterMeasure_bad_le (bad := fsPlookupBadCache ω t) (s := [])
    (fun _ => 1) (fun _ => ε) 0
    (fun algQ cache hg => fsPlookupAlgHandler_bad_step_le srs commT htSrs t algQ cache hg)
    (fun _ _ _ _ _ _ => by simp) hQ_run hQ_run (by simp [fsPlookupBadCache])
  exact hle_bad.trans (by simpa only [fsPlookupAlgRunPMF, mul_zero, add_zero, ε] using hbound)

/-- **Fiat–Shamir Plookup-KZG `Q`-query algebraic ROM cheating decomposition** in canonical
`Game.advantage`: cheating advantage is bounded by
`(Q + 3) * max (4 * d + 4) (3 * tSrs + 1) / q` plus the probability of either extracting a valid
shifted trapdoor via `plookupKZGExtract` or triggering a degree-`≤ tSrs` KZG commitment collision
(which yields a nonzero degree-`≤ tSrs` polynomial annihilating `τ`). -/
theorem fsPlookupKZGCheatGame_advantage_le (τ : ZMod (P.G₀.order desc)) {d Q : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : d + 1 ≤ tSrs)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    {prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))}
    (hQ : prover.IsQueryBounded Q) :
    Game.advantage (fsPlookupKZGCheatGame (tSrs := tSrs) τ ω t prover) (PMF.pure false) ≤
      ((Q + 3 : ℕ) : ℝ≥0) * ((max (4 * d + 4) (3 * tSrs + 1) : ℕ) : ℝ≥0) /
        (P.G₀.order desc : ℝ≥0) +
      Game.advantage (fsPlookupKZGExtractOrCollGame (tSrs := tSrs) τ ω t prover)
        (PMF.pure false) := by
  have hsplit : Game.succProbability (fsPlookupKZGCheatGame (tSrs := tSrs) τ ω t prover) ≤
      Game.succProbability (fsPlookupKZGEscapeGame (tSrs := tSrs) τ ω t prover) +
        Game.succProbability (fsPlookupKZGExtractOrCollGame (tSrs := tSrs) τ ω t prover) := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.succProbability, Game.succProbability,
      Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      fsPlookupKZGCheatGame, fsPlookupKZGEscapeGame, fsPlookupKZGExtractOrCollGame,
      PMF.map_apply, PMF.map_apply, PMF.map_apply, ← tsum_add]
    refine tsum_le_tsum fun ⟨res, cache⟩ => ?_
    dsimp only
    simp only [eq_comm (a := true), decide_eq_true_eq]
    split_ifs
    · exact le_add_of_nonneg_right zero_le
    · exact le_add_of_nonneg_right zero_le
    · exact le_add_of_nonneg_left zero_le
    · exfalso
      rename_i hch hesc htc
      rw [eq_comm, @decide_eq_true_eq _ (Classical.propDecidable _)] at hesc htc
      rw [not_or] at htc
      exact hesc ⟨hch.1, hch.2, htc.1, htc.2⟩
    · exact zero_le
    · exact zero_le
    · exact zero_le
    · exact zero_le
  rw [Game.advantage_pure_false, Game.advantage_pure_false]
  have hesc := fsPlookupKZGEscapeGame_advantage_le (tSrs := tSrs) τ hω htSrs t hQ
  rw [Game.advantage_pure_false] at hesc
  exact hsplit.trans (add_le_add hesc le_rfl)

end AlgebraicROM

/-! ### Part 3: Checked Weak-Fiat–Shamir Soundness-Failure Witness -/

section WeakFiatShamirAttack

/-- Weak Fiat–Shamir query type omitting all prover commitments `(c₁, c₂, c₃)` from the transcript
hash (deriving `(β, γ)`, `v`, and `ζ` solely from the public table commitment `commT` and previous
challenges). -/
inductive WeakFSPlookupQuery (G₀ F : Type) where
  /-- Weak round-1 query omitting `c₁ = (commF, commH₁, commH₂)`. -/
  | round1 (commT : G₀)
  /-- Weak round-2 query omitting `c₁, c₂`. -/
  | round2 (commT : G₀) (β γ : F)
  /-- Weak round-3 query omitting `c₁, c₂, c₃`. -/
  | round3 (commT : G₀) (β γ v : F)
  deriving DecidableEq

/-- Random-oracle specification for weak Fiat–Shamir queries returning uniform `F × F`. -/
abbrev WeakFSPlookupROSpec (G₀ F : Type) : WeakFSPlookupQuery G₀ F → Type :=
  fun _ => F × F

/-- Challenges `(β, γ, v, ζ)` derived from the public table commitment under weak Fiat–Shamir. -/
structure WeakFSChallenges (F : Type) where
  /-- Round-1 grand-product challenge `β`. -/
  β : F
  /-- Round-1 grand-product challenge `γ`. -/
  γ : F
  /-- Round-2 aggregation challenge `v`. -/
  v : F
  /-- Round-3 KZG evaluation challenge `ζ`. -/
  ζ : F

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}

/-- Weak Fiat–Shamir challenge derivation omitting all prover commitments `(c₁, c₂, c₃)`:
derives `(β, γ, v, ζ)` solely from `commT`. -/
@[expose] noncomputable def weakFSPlookupKZGChalROM (commT : P.G₀.Carrier desc) :
    ProbOracleComp (WeakFSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)))
      (WeakFSChallenges (ZMod (P.G₀.order desc))) := do
  let bg ← ProbOracleComp.query (.round1 commT)
  let vPair ← ProbOracleComp.query (.round2 commT bg.1 bg.2)
  let zPair ← ProbOracleComp.query (.round3 commT bg.1 bg.2 vPair.1)
  return ⟨bg.1, bg.2, vPair.1, zPair.1⟩

/-- Weak Fiat–Shamir KZG-Plookup verifier omitting `(c₁, c₂, c₃)` from all RO queries. -/
@[expose] noncomputable def weakFSPlookupKZGVerifyROM (srs : KZGSRS P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (commT : P.G₀.Carrier desc)
    (pf : FSPlookupProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) :
    ProbOracleComp (WeakFSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc))) Bool := do
  let chal ← weakFSPlookupKZGChalROM commT
  let comms : PlookupCommitments (P.G₀.Carrier desc) :=
    ⟨pf.commF, commT, pf.commH₁, pf.commH₂, pf.commZ, pf.commQ⟩
  return plookupKZGVerify srs d ω chal.β chal.γ chal.v chal.ζ comms pf.evals pf.opens

/-- Explicit 3-query weak-Fiat–Shamir forging prover: queries `(β, γ, v, ζ)` from `commT` before
committing to any polynomial, then builds a degree-`≤ 1` witness `fPoly` satisfying
`fPoly(ζ) = -γ` and `fPoly(ω ^ i₁) = yBad ∉ Set.range t`, paired with `h₁ = h₂ = -γ`, `Z = 1`,
`Q = 0`, and honest KZG commitments/openings. -/
@[expose] noncomputable def weakFSForgeProver (srs : KZGSRS P desc tSrs) {d : ℕ} (hd : 1 ≤ d)
    (htSrs : d + 1 ≤ tSrs) (ω : ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc)) (yBad : ZMod (P.G₀.order desc)) :
    ProbOracleComp (WeakFSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) := do
  let tPoly := plookupInterp d ω t
  let commT := kzgCommit srs tPoly
  let chal ← weakFSPlookupKZGChalROM commT
  let γ := chal.γ
  let ζ := chal.ζ
  let i₁ : Fin (d + 1) := if ζ = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let fPoly : Polynomial (ZMod (P.G₀.order desc)) :=
    C (-γ) + C ((yBad + γ) * (ω ^ i₁.val - ζ)⁻¹) * (X - C ζ)
  let h₁Poly : Polynomial (ZMod (P.G₀.order desc)) := C (-γ)
  let h₂Poly : Polynomial (ZMod (P.G₀.order desc)) := C (-γ)
  let zPoly : Polynomial (ZMod (P.G₀.order desc)) := 1
  let qPoly : Polynomial (ZMod (P.G₀.order desc)) := 0
  have hf_deg : fPoly.natDegree ≤ tSrs := by
    have h1 : fPoly.natDegree ≤ 1 := by
      unfold fPoly
      nat_degree
    omega
  return {
    fPoly := ⟨fPoly, hf_deg⟩
    h₁Poly := ⟨h₁Poly, by simp [h₁Poly]⟩
    h₂Poly := ⟨h₂Poly, by simp [h₂Poly]⟩
    zPoly := ⟨zPoly, by simp [zPoly]⟩
    qPoly := ⟨qPoly, by simp [qPoly]⟩
    evals := plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
    opens := plookupKZGOpen srs ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  }

/-- Cheating `Game` for weak Fiat–Shamir KZG-Plookup: runs `pf ← prover`, derives weak
Fiat–Shamir challenges via `weakFSPlookupKZGChalROM`, checks `plookupKZGVerify` on the committed
proof, checks that `pf.fPoly` evaluates outside `Set.range t` at some witness node, and checks that
`plookupKZGExtract` returns `none` (zero trapdoor extraction). -/
@[expose] noncomputable def weakFSPlookupKZGCheatGame (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (prover : ProbOracleComp (WeakFSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let tPoly := plookupInterp d ω t
  let commT := kzgCommit srs tPoly
  (ProbOracleComp.runWith
    (memoize fun _ : WeakFSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) =>
      PMF.uniformOfFintype (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)))
    (do
      let pf ← prover
      let chal ← weakFSPlookupKZGChalROM commT
      let comms := plookupKZGCommit srs pf.fPoly.val tPoly pf.h₁Poly.val pf.h₂Poly.val
        pf.zPoly.val pf.qPoly.val
      let ok := plookupKZGVerify srs d ω chal.β chal.γ chal.v chal.ζ comms pf.evals pf.opens
      return @decide (ok = true ∧
        (∃ i : Fin (d + 1), pf.fPoly.val.eval (ω ^ i.val) ∉ Set.range t) ∧
        plookupKZGExtract srs ω chal.ζ pf.fPoly.val tPoly pf.h₁Poly.val pf.h₂Poly.val pf.zPoly.val
          pf.qPoly.val pf.evals pf.opens = none) (Classical.propDecidable _))
    []).map Prod.fst

private theorem weakFS_forged_verify (τ : ZMod (P.G₀.order desc)) {d : ℕ} (hd : 1 ≤ d)
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : d + 1 ≤ tSrs)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc)) {yBad : ZMod (P.G₀.order desc)}
    (hyBad : yBad ∉ Set.range t) (β γ v ζ : ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc tSrs τ
    let i₁ : Fin (d + 1) := if ζ = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let fPoly : Polynomial (ZMod (P.G₀.order desc)) :=
      C (-γ) + C ((yBad + γ) * (ω ^ i₁.val - ζ)⁻¹) * (X - C ζ)
    plookupKZGVerify srs d ω β γ v ζ
        (plookupKZGCommit srs fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0)
        (plookupKZGEvals ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0)
        (plookupKZGOpen srs ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0) = true ∧
      (∃ i : Fin (d + 1), fPoly.eval (ω ^ i.val) ∉ Set.range t) ∧
      plookupKZGExtract srs ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0
        (plookupKZGEvals ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0)
        (plookupKZGOpen srs ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0) = none := by
  intro srs i₁ fPoly
  have hi₁_ne : ω ^ i₁.val ≠ ζ := by
    dsimp only [i₁]
    split_ifs with hζ1
    · subst hζ1
      intro h1
      have h01 := hω.pow_inj (by omega : 1 < d + 2) (by omega : 0 < d + 2) (by simpa using h1)
      omega
    · simpa using Ne.symm hζ1
  have hf_deg : fPoly.natDegree ≤ tSrs := by
    have h1 : fPoly.natDegree ≤ 1 := by
      unfold fPoly
      nat_degree
    omega
  have ht_deg : (plookupInterp d ω t).natDegree ≤ tSrs :=
    (natDegree_plookupInterp_le t).trans htSrs
  have hh_deg : (C (-γ) : Polynomial (ZMod (P.G₀.order desc))).natDegree ≤ tSrs := by simp
  have hz_deg : (1 : Polynomial (ZMod (P.G₀.order desc))).natDegree ≤ tSrs := by simp
  have hq_deg : (0 : Polynomial (ZMod (P.G₀.order desc))).natDegree ≤ tSrs := by simp
  have hf_eval_ζ : fPoly.eval ζ = -γ := by simp [fPoly]
  have hf_eval_i₁ : fPoly.eval (ω ^ i₁.val) = yBad := by
    simp only [fPoly, eval_add, eval_mul, eval_C, eval_sub, eval_X]
    rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hi₁_ne), mul_one]
    ring
  have hver : plookupKZGVerify srs d ω β γ v ζ
      (plookupKZGCommit srs fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0)
      (plookupKZGEvals ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0)
      (plookupKZGOpen srs ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0) = true := by
    rw [plookupKZGVerify_honest_iff τ d ω β γ v ζ hf_deg ht_deg hh_deg hh_deg hz_deg
      hq_deg, eval_plookupAggPoly]
    simp only [hf_eval_ζ, eval_C, eval_one, eval_zero, zero_mul, sub_self, mul_zero, add_zero,
      zero_add, add_neg_cancel]
    have hrhs : γ * (1 + β) + -γ + β * -γ = 0 := by ring
    rw [hrhs]
    ring
  have hext : plookupKZGExtract srs ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0
      (plookupKZGEvals ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0)
      (plookupKZGOpen srs ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0) = none := by
    simp [plookupKZGExtract, plookupForgedSlotExtract, plookupKZGEvals]
  exact ⟨hver, ⟨i₁, hf_eval_i₁ ▸ hyBad⟩, hext⟩

/-- **Weak Fiat–Shamir soundness failure (`Game.advantage = 1`)**: when prover commitments
`(c₁, c₂, c₃)` are omitted from the Fiat–Shamir hash deriving `(β, γ, v, ζ)`, for any `1 ≤ d`,
`d + 1 ≤ tSrs`, primitive `(d + 2)`-th root `ω`, and any out-of-table value `yBad ∉ Set.range t`,
the explicit 3-query prover `weakFSForgeProver` produces a degree-`≤ 1` invalid witness that
verifies with `plookupKZGExtract = none` and exact `Game.advantage = 1` in
`weakFSPlookupKZGCheatGame`. -/
theorem weakFSPlookupKZG_forge_advantage_eq_one (τ : ZMod (P.G₀.order desc)) {d : ℕ} (hd : 1 ≤ d)
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : d + 1 ≤ tSrs)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc)) {yBad : ZMod (P.G₀.order desc)}
    (hyBad : yBad ∉ Set.range t) :
    let srs := KZGSRS.setup P desc tSrs τ
    (weakFSForgeProver srs hd htSrs ω t yBad).IsQueryBounded 3 ∧
      Game.advantage
        (weakFSPlookupKZGCheatGame (tSrs := tSrs) τ ω t
          (weakFSForgeProver srs hd htSrs ω t yBad))
        (PMF.pure false) = 1 := by
  intro srs
  have hQ3 : (weakFSForgeProver srs hd htSrs ω t yBad).IsQueryBounded 3 := by
    have hq1 : ∀ (wq : WeakFSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc))),
        (ProbOracleComp.query
          (spec := WeakFSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)))
            wq).IsQueryBounded 1 := fun wq =>
      OracleComp.IsCostBounded.query (spec := _)
        (cost := Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inr wq)
    have hchal : ∀ commT, (weakFSPlookupKZGChalROM commT).IsQueryBounded 3 := fun commT =>
      (hq1 _).bind fun _ => (hq1 _).bind fun _ => (hq1 _).bind fun _ => .pure _ 0
    exact (hchal _).bind fun _ => .pure _ 0
  refine ⟨hQ3, ?_⟩
  rw [Game.advantage_pure_false, Game.succProbability_eq_one_iff]
  refine pmf_eq_pure_true_of_support fun r hr => ?_
  rw [weakFSPlookupKZGCheatGame, PMF.mem_support_map_iff] at hr
  obtain ⟨⟨b, cEnd⟩, hrun, rfl⟩ := hr
  simp only [weakFSForgeProver, weakFSPlookupKZGChalROM, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at hrun
  supp_cases hrun with ⟨⟨pf, cP⟩, hP, ⟨chal, cV⟩, hV, rfl, rfl⟩
  rcases hP with ⟨⟨chal1, c3⟩, hC1, hpf⟩
  rcases Prod.mk.inj hpf with ⟨rfl, rfl⟩
  rcases hC1 with ⟨⟨bg1, c1⟩, hm1, ⟨v1, c2⟩, hm2, ⟨z1, c3'⟩, hm3, hch1⟩
  rcases Prod.mk.inj hch1 with ⟨rfl, rfl⟩
  rcases hV with ⟨⟨bg2, c4⟩, hm4, ⟨v2, c5⟩, hm5, ⟨z2, c6⟩, hm6, hch2⟩
  rcases Prod.mk.inj hch2 with ⟨rfl, rfl⟩
  have hlu1 := memoize_lookup_self_of_support hm1
  have hlu2 := memoize_lookup_self_of_support hm2
  have hlu3 := memoize_lookup_self_of_support hm3
  have hlu1_c3 := memoize_lookup_preserved (by simp)
    (memoize_lookup_preserved (by simp) hlu1 hm2) hm3
  have hlu2_c3 := memoize_lookup_preserved (by simp) hlu2 hm3
  rcases memoize_hit_of_lookup hlu1_c3 hm4 with ⟨rfl, rfl⟩
  rcases memoize_hit_of_lookup hlu2_c3 hm5 with ⟨rfl, rfl⟩
  rcases memoize_hit_of_lookup hlu3 hm6 with ⟨rfl, rfl⟩
  exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr
    (weakFS_forged_verify τ hd hω htSrs t hyBad bg2.1 bg2.2 v2.1 z2.1)

end WeakFiatShamirAttack

end Cslib.Crypto.Protocols.Plookup
