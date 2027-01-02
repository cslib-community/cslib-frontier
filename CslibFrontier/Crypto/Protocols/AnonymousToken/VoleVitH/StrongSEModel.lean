/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.TranscriptBinding
public import CslibFrontier.Crypto.Protocols.VOLE.ICMExtractor
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete `VoleVitH` Strong SE Model, Simulator, and Straight-Line Extractor

This module defines the concrete ROM + bidirectional-ICM strong simulation extractability (SE)
experiment, witness-free single-point `H_11`-programming simulator `stepSim`, straight-line trace
witness extractor `extractWitnessStrongSE`, and quantitative error bound `epsStrongSE` for
`vole-mole-rs`'s FAEST v3 VOLE-in-the-Head (`VoleVitH`) construction (audited at commit `653e0e88`,
`src/voleith/{mod,bavc,vole,kos,qs,hash,params}.rs`), closing part of
https://github.com/cslib-community/cslib-frontier/issues/24661.

## Main definitions

* `VoleVitHStrongSEConfig`, `StrongSEChan`, `StrongSEQuery`, `StrongSESpec`, `strongSEQueryChan`,
  `strongSEChanCost`, `StrongSEBudget`, `StrongSEState`: concrete ROM + bidirectional-ICM model.
* `icmTwoBlock`, `oraclesOfState`, `icmTwoBlockCached`, `icmExtractLeafTable`,
  `icmAllNonHiddenPresent`, `extractWitnessStrongSE`, `vithKosOpenings`: trace-backed verifier
  oracles and straight-line witness extractor.
* `stepIcm`, `stepH08`, `stepH04`, `stepH01`, `lookupH09Pre`, `stepH09`, `stepH10`, `stepH11`,
  `allBavcLeaves`, `warmBavcIcm`, `warmTranscriptPrefix`, `stepSim`, `strongSEHandler`,
  `warmVerifyProof`, `warmVerifyOutputs`, `strongSEExperiment`, `epsStrongSE`: stateful oracle
  handlers, simulator, strong SE experiment, and explicit error bound in `ℝ`.

## Main results

* `vithKosOpenings_length_le`, `vithKosOpenings_graph`: cardinality and functional-graph bounds
  for the KOS opening list fixed at `H_09` query time.
* `allBavcLeaves_length`, `mem_allBavcLeaves`: leaf-enumeration cardinality and completeness.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], BAVC, small-VOLE
  conversion, KOS check, and QuickSilver polynomial verification.
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026], background C++ VOLEitH reference
  (`cloudflareresearch/vole-mole`, pinned at `87af6871`).
* `Moderation-of-unLinkable-Endorsements/vole-mole-rs` (Rust implementation audited at commit
  `653e0e88`, `src/voleith/{mod,bavc,vole,kos,qs,hash,params}.rs`), which provides the concrete
  Rust verifier contracts modeled here beyond the pinned [VoleMole2026] (`87af6871`) revision.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleVitH

open Finset Cslib Cslib.Crypto.FAEST Cslib.Crypto.Protocols.VOLE
open Cslib.OracleComp Cslib.Probability Cslib.RandomPermutation
open scoped BigOperators Polynomial

/-! ### 1. Concrete `VoleVitH` ROM + Bidirectional-ICM Model, Simulator, and Extractor -/

section ConcreteStrongSEModel

/-- Complete concrete configuration for `vole-mole-rs` `VoleVitH` strong SE. -/
structure VoleVitHStrongSEConfig
    (F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type)
    [Field F] [CharP F 2] [Module (ZMod 2) F] where
  /-- Multi-tree FAEST BAVC parameters `(λ, τ, w_grind, T_open)`. -/
  p : FaestBavcParams
  /-- Number of binary witness wires. -/
  n : ℕ
  /-- Number of multivariate polynomial constraints. -/
  M : ℕ
  /-- Maximum constraint degree (`1 ≤ D`). -/
  D : ℕ
  /-- Non-grinding challenge width is at least `1` (at least one tree has `≥ 2` leaves). -/
  hnDelta : 1 ≤ p.nDelta
  /-- Degree lower bound `1 ≤ D`. -/
  hD : 1 ≤ D
  /-- Injection of 64-bit hash keys into `F`. -/
  emb64 : K64 ↪ F
  /-- Canonical all-zero seed checked by `bavc.rs:244`. -/
  zeroSeed : Block
  /-- AES-CTR tweak block schedule `ctr_block(iv, ctr, tweak)` (`aes.rs:40-42`). -/
  ctrBlock : Block → Bool → ℕ → Block
  /-- Injectivity of `ctrBlock` in `iv` for each fixed `(ctr, tweak)` (holds for `add32`). -/
  ctrBlock_inj_iv : ∀ b t, Function.Injective (fun iv => ctrBlock iv b t)
  /-- Statement encoder (`Relation::hash_instance`). -/
  encodeStmt : Stmt → EncStmt
  /-- Injectivity contract on `Relation::hash_instance`. -/
  encodeStmt_inj : Function.Injective encodeStmt
  /-- Injective `ZMod 2`-linear challenge-packing map into `F`. -/
  W : (∀ i : Fin p.tau, Fin (p.treeDepth i.val) → ZMod 2) →ₗ[ZMod 2] F
  /-- Injectivity of `W`. -/
  hWinj : Function.Injective W
  /-- Deterministic PRG expanding a leaf seed into `n` small-VOLE witness bits. -/
  expandWit : Block → BitString n
  /-- Deterministic reconstruction of the `D - 1` QuickSilver mask tags from non-hidden leaves. -/
  reconstructQMask : Block → BAVCLeafTable p Block → CMult →
    (∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) → (Fin (D - 1) → F)
  /-- Non-hidden leaf dependence of `reconstructQMask`. -/
  reconstructQMask_congr : ∀ iv s₁ s₂ cm iDelta,
    (∀ i j, j ≠ iDelta i → s₁ i j = s₂ i j) →
    reconstructQMask iv s₁ cm iDelta = reconstructQMask iv s₂ cm iDelta
  /-- Deterministic reconstruction of the 4 KOS consistency tags from non-hidden leaves. -/
  reconstructQTag : Block → BAVCLeafTable p Block → CMult →
    (∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) → (Fin 4 → F)
  /-- Non-hidden leaf dependence of `reconstructQTag`. -/
  reconstructQTag_congr : ∀ iv s₁ s₂ cm iDelta,
    (∀ i j, j ≠ iDelta i → s₁ i j = s₂ i j) →
    reconstructQTag iv s₁ cm iDelta = reconstructQTag iv s₂ cm iDelta
  /-- Statement-indexed multivariate polynomial constraint system. -/
  C : Stmt → Fin M → MvPolynomial (Fin n) F
  /-- Degree bound `totalDegree ≤ D` for all constraints. -/
  hdeg : ∀ x r, (C x r).totalDegree ≤ D
  /-- Explicit bitness-constraint hypothesis (`add_bit_constraints` in `vole-mole-rs`). -/
  hbit : ∀ x, HasBitnessConstraints (C x)
  /-- Nonemptiness of the accepted challenge space (`decodeAllChallenge` and `tOpenAccepted`). -/
  hasAcceptedChal : ∃ (d : BitString p.lambdaBits)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)),
    decodeAllChallenge p.chal d = some iDelta ∧ tOpenAccepted p iDelta = true

namespace VoleVitHStrongSEConfig

variable {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
variable [Field F] [CharP F 2] [Module (ZMod 2) F]

/-- Concrete witness relation induced by `cfg.C` on binary witnesses `w : Fin cfg.n → ZMod 2`. -/
@[expose] def rel (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)
    (x : Stmt) (w : Fin cfg.n → ZMod 2) : Prop :=
  ∀ r : Fin cfg.M, MvPolynomial.eval (fun j => zmod2ToField (w j)) (cfg.C x r) = 0

/-- Concrete 9-field `VoleVitHProof` type for `cfg`. -/
abbrev Proof (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre) :=
  VoleVitHProof cfg.p (Fin cfg.p.tau → Fin cfg.n → ZMod 2) CMult (Fin 4 → F)
    (Fin cfg.n → ZMod 2) (Fin (cfg.D - 1) → F) Block (Block × Block) IVPre

/-- Concrete `H_09` input type for `cfg`. -/
abbrev H09In (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre) :=
  H09Input MuDig CheckDig (Fin cfg.p.tau → Fin cfg.n → ZMod 2) CMult IVPre

/-- Concrete `H_10` input type for `cfg`. -/
abbrev H10In (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre) :=
  H10Input (VithKosKey F K64) (Fin 4 → F) (Fin 4 → F) (Fin cfg.n → ZMod 2)

/-- Concrete `H_11` input type for `cfg`. -/
abbrev H11In (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre) :=
  H11Input (VithQsKey F K64) F (Fin (cfg.D - 1) → F)

/-- Concrete KOS receiver tag computation (`kos::receiver`) for `cfg`. -/
@[expose] def kosTag
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)
    (chal1 : VithKosKey F K64) (iv : Block) (delta : BitString cfg.p.lambdaBits)
    (seeds : BAVCLeafTable cfg.p Block) (corrs : Fin cfg.p.tau → Fin cfg.n → ZMod 2)
    (cmult : CMult) (voleCheck : Fin 4 → F) : Fin 4 → F :=
  match decodeAllChallenge cfg.p.chal delta with
  | none => 0
  | some iDelta =>
    let qWit := vithReconstructQWit cfg.p cfg.W cfg.expandWit seeds corrs iDelta
    let qMask := cfg.reconstructQMask iv seeds cmult iDelta
    let qTag := cfg.reconstructQTag iv seeds cmult iDelta
    qTag + vithKosHashLinear cfg.emb64 chal1 (cfg.n + (cfg.D - 1)) (vithJoinVec qWit qMask) +
      vithChalField cfg.p cfg.W iDelta • voleCheck

/-- Concrete QuickSilver verifier check (`qs::Verifier::verify`) for `cfg`. -/
@[expose] noncomputable def qsCheck
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)
    (x : Stmt) (chal2 : VithQsKey F K64) (iv : Block) (delta : BitString cfg.p.lambdaBits)
    (seeds : BAVCLeafTable cfg.p Block) (corrs : Fin cfg.p.tau → Fin cfg.n → ZMod 2)
    (cmult : CMult) (witCorr : Fin cfg.n → ZMod 2) (qsProof : Fin (cfg.D - 1) → F) : F :=
  match decodeAllChallenge cfg.p.chal delta with
  | none => 0
  | some iDelta =>
    let qWit := vithReconstructQWit cfg.p cfg.W cfg.expandWit seeds corrs iDelta
    let qMask := cfg.reconstructQMask iv seeds cmult iDelta
    vithQsVerifierCheck cfg.D (cfg.C x) cfg.emb64 chal2 (vithChalField cfg.p cfg.W iDelta)
      qWit qMask witCorr qsProof

/-- Accepted grinding challenge subtype (`decodeAllChallenge = some` and `tOpenAccepted = true`). -/
abbrev AcceptedChal
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre) :=
  {d : BitString cfg.p.lambdaBits //
    ∃ iDelta, decodeAllChallenge cfg.p.chal d = some iDelta ∧ tOpenAccepted cfg.p iDelta = true}

instance instNonemptyAcceptedChal
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre) :
    Nonempty cfg.AcceptedChal :=
  let ⟨d, iDelta, hdec, hacc⟩ := cfg.hasAcceptedChal
  ⟨⟨d, iDelta, hdec, hacc⟩⟩

end VoleVitHStrongSEConfig

/-- The 8 oracle channels available to the adaptive strong SE adversary. -/
inductive StrongSEChan where
  /-- Bidirectional ideal cipher `E / E⁻¹`. -/
  | icm
  /-- Statement hash `H_08`. -/
  | h08
  /-- IV derivation `H_04`. -/
  | h04
  /-- BAVC root hash `H_01`. -/
  | h01
  /-- First challenge `H_09`. -/
  | h09
  /-- Second challenge `H_10`. -/
  | h10
  /-- Grinding challenge `H_11`. -/
  | h11
  /-- Witness-free proof simulator `Sim_P`. -/
  | sim
  deriving DecidableEq

/-- Combined oracle query type for the strong SE experiment. -/
inductive StrongSEQuery {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
    [Field F] [CharP F 2] [Module (ZMod 2) F]
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre) where
  /-- Bidirectional ideal cipher query `(key, forward/inverse block)`. -/
  | icm (q : IdealCipher.Query Block Block)
  /-- Statement hash oracle `H_08`. -/
  | h08 (m : EncStmt)
  /-- IV derivation oracle `H_04`. -/
  | h04 (p : IVPre × MuDig)
  /-- BAVC commitment root oracle `H_01`. -/
  | h01 (digs : BAVCLeafTable cfg.p (Block × Block))
  /-- First challenge oracle `H_09`. -/
  | h09 (q : cfg.H09In)
  /-- Second challenge oracle `H_10`. -/
  | h10 (q : cfg.H10In)
  /-- Grinding challenge oracle `H_11`. -/
  | h11 (q : cfg.H11In)
  /-- Witness-free proof simulator `Sim_P(x)`. -/
  | sim (x : Stmt)

/-- Response type family for `StrongSEQuery`. -/
@[expose] def StrongSESpec {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
    [Field F] [CharP F 2] [Module (ZMod 2) F]
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre) :
    OracleSpec (StrongSEQuery cfg)
  | .icm _ => Block
  | .h08 _ => MuDig
  | .h04 _ => Block
  | .h01 _ => CheckDig
  | .h09 _ => VithKosKey F K64
  | .h10 _ => VithQsKey F K64
  | .h11 _ => BitString cfg.p.lambdaBits
  | .sim _ => Option cfg.Proof

/-- Channel tag of a `StrongSEQuery`. -/
@[expose] def strongSEQueryChan {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
    [Field F] [CharP F 2] [Module (ZMod 2) F]
    {cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre} :
    StrongSEQuery cfg → StrongSEChan
  | .icm _ => .icm
  | .h08 _ => .h08
  | .h04 _ => .h04
  | .h01 _ => .h01
  | .h09 _ => .h09
  | .h10 _ => .h10
  | .h11 _ => .h11
  | .sim _ => .sim

/-- Unit query cost indicator for a single channel `ch : StrongSEChan`. -/
@[expose] def strongSEChanCost {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
    [Field F] [CharP F 2] [Module (ZMod 2) F]
    {cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre}
    (ch : StrongSEChan) (q : StrongSEQuery cfg) : ℕ :=
  if strongSEQueryChan q = ch then 1 else 0

/-- Per-channel adversary query budgets for the strong SE experiment. -/
structure StrongSEBudget where
  /-- Direct bidirectional ICM query budget. -/
  qIcm : ℕ
  /-- Direct `H_08` query budget. -/
  q08 : ℕ
  /-- Direct `H_04` query budget. -/
  q04 : ℕ
  /-- Direct `H_01` query budget. -/
  q01 : ℕ
  /-- Direct `H_09` query budget. -/
  q09 : ℕ
  /-- Direct `H_10` query budget. -/
  q10 : ℕ
  /-- Direct `H_11` query budget. -/
  q11 : ℕ
  /-- Witness-free `Sim_P` query budget. -/
  qSim : ℕ
  /-- Maximum number of output statement-proof pairs verified at the end of the experiment. -/
  qOut : ℕ

/-- Per-channel budget lookup on `StrongSEBudget`. -/
@[expose] def StrongSEBudget.chanBudget (B : StrongSEBudget) : StrongSEChan → ℕ
  | .icm => B.qIcm
  | .h08 => B.q08
  | .h04 => B.q04
  | .h01 => B.q01
  | .h09 => B.q09
  | .h10 => B.q10
  | .h11 => B.q11
  | .sim => B.qSim

/-- Stateful world of the strong SE experiment, storing the bidirectional ICM trace, lazy RO tables
with ghost snapshots for causal analysis, and the exact simulated query log `simRecs` (`Q_sim`). -/
structure StrongSEState {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
    [Field F] [CharP F 2] [Module (ZMod 2) F]
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre) where
  /-- Bidirectional lazy ICM trace (newest first). -/
  icm : ICMState Block Block
  /-- Lazy `H_08` table. -/
  h08 : List (EncStmt × MuDig)
  /-- Lazy `H_04` table. -/
  h04 : List ((IVPre × MuDig) × Block)
  /-- Lazy `H_01` table paired with the ICM trace snapshot at `H_01` query time. -/
  h01 : List (BAVCLeafTable cfg.p (Block × Block) × CheckDig × ICMState Block Block)
  /-- Lazy `H_09` table paired with the `(x, iv, digs, snapIcm)` preimage snapshot at query time. -/
  h09 : List (cfg.H09In × VithKosKey F K64 ×
    Option (Stmt × Block × BAVCLeafTable cfg.p (Block × Block) × ICMState Block Block))
  /-- Lazy `H_10` table paired with the unique `H_09` preimage snapshot at query time. -/
  h10 : List (cfg.H10In × VithQsKey F K64 ×
    Option (cfg.H09In ×
      Option (Stmt × Block × BAVCLeafTable cfg.p (Block × Block) × ICMState Block Block)))
  /-- Programmable `H_11` table: `(q11, delta, isProgrammed, hasChal2AtQuery)`. -/
  h11 : List (cfg.H11In × BitString cfg.p.lambdaBits × Bool × Bool)
  /-- Exact statement-proof pairs `(x, prf)` returned by `Sim_P` (`Q_sim`). -/
  simRecs : List (Stmt × cfg.Proof)

/-- Empty initial state of the strong SE experiment. -/
@[expose] def StrongSEState.empty {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
    [Field F] [CharP F 2] [Module (ZMod 2) F]
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre) :
    StrongSEState cfg :=
  ⟨[], [], [], [], [], [], [], []⟩

section OraclesAndExtraction

variable {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
variable [Field F] [CharP F 2] [Module (ZMod 2) F]
variable [DecidableEq F] [DecidableEq K64] [DecidableEq Block] [DecidableEq Stmt]
variable [DecidableEq EncStmt] [DecidableEq MuDig] [DecidableEq CheckDig]
variable [DecidableEq CMult] [DecidableEq IVPre]
variable [Nonempty MuDig] [Nonempty CheckDig] [Nonempty K64]
variable (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)

/-- Read the 2-block forward ICM output `(E_s(ctrBlock iv 0 tweak), E_s(ctrBlock iv 1 tweak))`. -/
@[expose] def icmTwoBlock (t : ICMState Block Block) (iv s : Block) (tweak : ℕ) : Block × Block :=
  ((icmTable t s).lookup (cfg.ctrBlock iv false tweak) |>.getD cfg.zeroSeed,
   (icmTable t s).lookup (cfg.ctrBlock iv true tweak) |>.getD cfg.zeroSeed)

/-- Trace-backed deterministic oracle bundle induced by `st : StrongSEState cfg`. -/
@[expose] noncomputable def oraclesOfState (st : StrongSEState cfg) :
    VoleVitHTranscriptOracles cfg.p Stmt EncStmt MuDig Block CheckDig
      (VithKosKey F K64) (VithQsKey F K64) (Fin 4 → F) F
      (Fin cfg.p.tau → Fin cfg.n → ZMod 2) CMult (Fin 4 → F) (Fin cfg.n → ZMod 2)
      (Fin (cfg.D - 1) → F) Block (Block × Block) IVPre where
  zeroSeed := cfg.zeroSeed
  encodeStmt := cfg.encodeStmt
  h08 m := (st.h08.lookup m).getD (Classical.arbitrary MuDig)
  h04 p := (st.h04.lookup p).getD cfg.zeroSeed
  expandNode iv s u := icmTwoBlock cfg st.icm iv s u
  leafHash iv i s := icmTwoBlock cfg st.icm iv s (cfg.p.totalLeavesL - 1 + i.val)
  h01 digs := ((st.h01.lookup digs).map Prod.fst).getD (Classical.arbitrary CheckDig)
  h09 q := ((st.h09.lookup q).map Prod.fst).getD (Classical.arbitrary (VithKosKey F K64))
  kosTag := cfg.kosTag
  h10 q := ((st.h10.lookup q).map Prod.fst).getD (Classical.arbitrary (VithQsKey F K64))
  qsCheck := cfg.qsCheck
  h11 q := ((st.h11.lookup q).map Prod.fst).getD (fun _ => false)

/-- Predicate checking that both forward ICM blocks of `icmTwoBlock` are cached in trace `t`. -/
@[expose] def icmTwoBlockCached (t : ICMState Block Block) (iv s : Block) (tweak : ℕ) : Bool :=
  ((icmTable t s).lookup (cfg.ctrBlock iv false tweak)).isSome &&
  ((icmTable t s).lookup (cfg.ctrBlock iv true tweak)).isSome

/-- Reconstruct leaf seeds from the ICM trace `t` for a fixed `(iv, digs)` table. -/
@[expose] def icmExtractLeafTable (t : ICMState Block Block) (iv : Block)
    (digs : BAVCLeafTable cfg.p (Block × Block)) : BAVCLeafTable cfg.p Block :=
  fun i j =>
    (extractKeyFromICMTrace t
      (cfg.ctrBlock iv false (cfg.p.totalLeavesL - 1 + i.val))
      (cfg.ctrBlock iv true (cfg.p.totalLeavesL - 1 + i.val))
      (digs i j)).getD cfg.zeroSeed

/-- Predicate checking that every non-hidden leaf of `digs` has a 2-block ICM preimage in `t`. -/
@[expose] def icmAllNonHiddenPresent (t : ICMState Block Block) (iv : Block)
    (digs : BAVCLeafTable cfg.p (Block × Block))
    (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val)) : Bool :=
  decide (∀ (i : Fin cfg.p.tau) (j : Fin (2 ^ cfg.p.treeDepth i.val)), j ≠ iDelta i →
    (extractKeyFromICMTrace t
      (cfg.ctrBlock iv false (cfg.p.totalLeavesL - 1 + i.val))
      (cfg.ctrBlock iv true (cfg.p.totalLeavesL - 1 + i.val))
      (digs i j)).isSome)

/-- **Straight-line strong SE witness extractor (zero rewinding)**: extracts leaf keys from
`st.icm`, computes `u_i` via `FAEST.convertExpandedRows`, and returns the first candidate witness
`vithCandidateWitness prf.witCorr u prf.corrections i` satisfying `cfg.rel x w`. -/
@[expose] noncomputable def extractWitnessStrongSE (st : StrongSEState cfg)
    (x : Stmt) (prf : cfg.Proof) : Option (Fin cfg.n → ZMod 2) :=
  let O := oraclesOfState cfg st
  match decodeAllChallenge cfg.p.chal prf.delta with
  | none => none
  | some iDelta =>
    let mu := O.h08 (cfg.encodeStmt x)
    let iv := O.h04 (prf.ivPre, mu)
    let digs := bavcReconstructLeafDigests cfg.zeroSeed cfg.p (O.expandNode iv) (O.leafHash iv)
      iDelta prf.openHidden prf.openSeeds
    let rows := icmExtractLeafTable cfg st.icm iv digs
    let u := vithTreeU cfg.p cfg.expandWit rows
    open scoped Classical in
    ((List.finRange cfg.p.tau).map fun i =>
      vithCandidateWitness prf.witCorr u prf.corrections i).find? fun w => decide (cfg.rel x w)

end OraclesAndExtraction

section KosOpenings

variable {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
variable [Field F] [CharP F 2] [Module (ZMod 2) F] [DecidableEq Block]
variable (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)

/-- KOS opening list fixed at `H_09` query time (length `≤ 2^{n_Δ}`). -/
@[expose] noncomputable def vithKosOpenings (iv : Block)
    (digs : BAVCLeafTable cfg.p (Block × Block)) (snapIcm : ICMState Block Block)
    (corrs : Fin cfg.p.tau → Fin cfg.n → ZMod 2) (cmult : CMult) :
    List (VithKosOpening F (cfg.n + (cfg.D - 1))) :=
  let rows := icmExtractLeafTable cfg snapIcm iv digs
  ((Finset.univ : Finset (BitString cfg.p.nDelta)).toList.filter fun b =>
    icmAllNonHiddenPresent cfg snapIcm iv digs (decodeNonGrinding cfg.p b)).map fun b =>
      let iDelta := decodeNonGrinding cfg.p b
      let qWit := vithReconstructQWit cfg.p cfg.W cfg.expandWit rows corrs iDelta
      let qMask := cfg.reconstructQMask iv rows cmult iDelta
      let qTag := cfg.reconstructQTag iv rows cmult iDelta
      ⟨vithChalField cfg.p cfg.W iDelta, vithJoinVec qWit qMask, qTag⟩

/-- Cardinality bound `(vithKosOpenings ...).length ≤ 2 ^ n_Δ`. -/
theorem vithKosOpenings_length_le (iv : Block)
    (digs : BAVCLeafTable cfg.p (Block × Block)) (snapIcm : ICMState Block Block)
    (corrs : Fin cfg.p.tau → Fin cfg.n → ZMod 2) (cmult : CMult) :
    (vithKosOpenings cfg iv digs snapIcm corrs cmult).length ≤ 2 ^ cfg.p.nDelta := by
  rw [vithKosOpenings, List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [Finset.length_toList, Finset.card_univ, BitString.card]

/-- Functional graph property on `vithKosOpenings`: equal challenges imply equal responses. -/
theorem vithKosOpenings_graph (iv : Block)
    (digs : BAVCLeafTable cfg.p (Block × Block)) (snapIcm : ICMState Block Block)
    (corrs : Fin cfg.p.tau → Fin cfg.n → ZMod 2) (cmult : CMult) :
    ∀ op₁ ∈ vithKosOpenings cfg iv digs snapIcm corrs cmult,
      ∀ op₂ ∈ vithKosOpenings cfg iv digs snapIcm corrs cmult,
        op₁.chal = op₂.chal → op₁.resp = op₂.resp := by
  intro op₁ h₁ op₂ h₂ hchal
  simp only [vithKosOpenings, List.mem_map, List.mem_filter] at h₁ h₂
  obtain ⟨b₁, _, rfl⟩ := h₁
  obtain ⟨b₂, _, rfl⟩ := h₂
  have hbeq : b₁ = b₂ := (vithNonGrindingToField cfg.p cfg.W cfg.hWinj).injective hchal
  subst hbeq
  rfl

end KosOpenings

section HandlersAndExperiment

variable {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
variable [Field F] [CharP F 2] [Module (ZMod 2) F]
variable [Fintype F] [Fintype K64] [Nonempty K64] [Fintype Block] [Nonempty Block]
variable [Fintype MuDig] [Nonempty MuDig] [Fintype CheckDig] [Nonempty CheckDig]
variable [Fintype CMult] [Nonempty CMult] [Fintype IVPre] [Nonempty IVPre]
variable [DecidableEq F] [DecidableEq K64] [DecidableEq Block] [DecidableEq Stmt]
variable [DecidableEq EncStmt] [DecidableEq MuDig] [DecidableEq CheckDig]
variable [DecidableEq CMult] [DecidableEq IVPre]
variable (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)

/-- Single bidirectional ICM step via `VOLE.icmMemoizeProg`. -/
@[expose] noncomputable def stepIcm (q : IdealCipher.Query Block Block) :
    StateT (StrongSEState cfg) PMF Block := fun st =>
  (icmMemoizeProg q st.icm).map fun (ans, icm') => (ans, { st with icm := icm' })

/-- Single lazy `H_08` query step. -/
@[expose] noncomputable def stepH08 (m : EncStmt) : StateT (StrongSEState cfg) PMF MuDig :=
  fun st => match st.h08.lookup m with
    | some mu => PMF.pure (mu, st)
    | none => (PMF.uniformOfFintype MuDig).map fun mu => (mu, { st with h08 := (m, mu) :: st.h08 })

/-- Single lazy `H_04` query step. -/
@[expose] noncomputable def stepH04 (p : IVPre × MuDig) : StateT (StrongSEState cfg) PMF Block :=
  fun st => match st.h04.lookup p with
    | some iv => PMF.pure (iv, st)
    | none => (PMF.uniformOfFintype Block).map fun iv => (iv, { st with h04 := (p, iv) :: st.h04 })

/-- Single lazy `H_01` query step (recording `st.icm` snapshot for causal analysis). -/
@[expose] noncomputable def stepH01 (digs : BAVCLeafTable cfg.p (Block × Block)) :
    StateT (StrongSEState cfg) PMF CheckDig := fun st =>
  match st.h01.lookup digs with
  | some (chk, _) => PMF.pure (chk, st)
  | none => (PMF.uniformOfFintype CheckDig).map fun chk =>
      (chk, { st with h01 := (digs, chk, st.icm) :: st.h01 })

/-- Snapshot lookup of `(x, iv, digs, snapIcm)` at `H_09` query time (ghost data only). -/
@[expose] noncomputable def lookupH09Pre (st : StrongSEState cfg) (q : cfg.H09In) :
    Option (Stmt × Block × BAVCLeafTable cfg.p (Block × Block) × ICMState Block Block) :=
  match st.h08.find? (fun e => decide (e.2 = q.mu)),
        st.h04.lookup (q.ivPre, q.mu),
        st.h01.find? (fun (_, chk, _) => decide (chk = q.check)) with
  | some (enc, _), some iv, some (digs, _, snapIcm) =>
    open scoped Classical in
    Function.extend cfg.encodeStmt (fun x => some (x, iv, digs, snapIcm)) (fun _ => none) enc
  | _, _, _ => none

/-- Single lazy `H_09` query step. -/
@[expose] noncomputable def stepH09 (q : cfg.H09In) :
    StateT (StrongSEState cfg) PMF (VithKosKey F K64) := fun st =>
  match st.h09.lookup q with
  | some (c1, _) => PMF.pure (c1, st)
  | none => (PMF.uniformOfFintype (VithKosKey F K64)).map fun c1 =>
      (c1, { st with h09 := (q, c1, lookupH09Pre cfg st q) :: st.h09 })

/-- Single lazy `H_10` query step. -/
@[expose] noncomputable def stepH10 (q : cfg.H10In) :
    StateT (StrongSEState cfg) PMF (VithQsKey F K64) := fun st =>
  match st.h10.lookup q with
  | some (c2, _) => PMF.pure (c2, st)
  | none =>
    let pre09 :=
      (st.h09.find? (fun (_, c1, _) => decide (c1 = q.chal1))).map fun (q09, _, pre) => (q09, pre)
    (PMF.uniformOfFintype (VithQsKey F K64)).map fun c2 =>
      (c2, { st with h10 := (q, c2, pre09) :: st.h10 })

/-- Single unprogrammed `H_11` query step (reads programmed entries verbatim). -/
@[expose] noncomputable def stepH11 (q : cfg.H11In) :
    StateT (StrongSEState cfg) PMF (BitString cfg.p.lambdaBits) := fun st =>
  match st.h11.lookup q with
  | some (delta, _) => PMF.pure (delta, st)
  | none =>
    let hasChal2 := st.h10.any (fun (_, c2, _) => decide (c2 = q.chal2))
    (PMF.uniformOfFintype (BitString cfg.p.lambdaBits)).map fun delta =>
      (delta, { st with h11 := (q, delta, false, hasChal2) :: st.h11 })

/-- Flat enumeration of all `L = ∑_{i < τ} 2 ^ d_i` BAVC leaf indices `(i, j)`. -/
@[expose] def allBavcLeaves (p : FaestBavcParams) :
    List (Σ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :=
  (List.finRange p.tau).flatMap fun i =>
    (List.finRange (2 ^ p.treeDepth i.val)).map fun j => ⟨i, j⟩

/-- `allBavcLeaves p` has length `p.totalLeavesL`. -/
theorem allBavcLeaves_length (p : FaestBavcParams) :
    (allBavcLeaves p).length = p.totalLeavesL := by
  rw [allBavcLeaves, List.length_flatMap]
  have hsum : ((List.finRange p.tau).map fun i =>
      ((List.finRange (2 ^ p.treeDepth i.val)).map fun j =>
        (⟨i, j⟩ : Σ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))).length).sum =
      ∑ i : Fin p.tau, 2 ^ p.treeDepth i.val := by
    rw [← Fin.sum_univ_def]
    congr 1
    funext i
    simp
  rw [hsum, sum_treeLeaves_eq_totalLeavesL]

/-- Every leaf pair `(i, j)` belongs to `allBavcLeaves p`. -/
theorem mem_allBavcLeaves (p : FaestBavcParams) (i : Fin p.tau)
    (j : Fin (2 ^ p.treeDepth i.val)) : ⟨i, j⟩ ∈ allBavcLeaves p :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

/-- Warm the bidirectional ICM for all unmarked internal nodes and non-hidden leaves of a OneTree
BAVC opening (at most `4 * L` forward ICM calls). -/
@[expose] noncomputable def warmBavcIcm (iv : Block)
    (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val))
    (openSeeds : Fin cfg.p.tOpen → Block) : StateT (StrongSEState cfg) PMF Unit :=
  let M := markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta)
  let warmInternal : StateT (StrongSEState cfg) PMF Unit :=
    (List.finRange (cfg.p.totalLeavesL - 1)).foldlM (fun _ u => fun st =>
      let uFin : Fin (2 * cfg.p.totalLeavesL - 1) := ⟨u.val, by
        have := u.isLt
        have := cfg.p.totalLeavesL_pos
        omega⟩
      if uFin ∈ M then PMF.pure ((), st)
      else
        let s := reconstructOneTreeSeed ((oraclesOfState cfg st).expandNode iv) M
          (copathSeedMap cfg.zeroSeed cfg.p iDelta openSeeds) uFin
        (stepIcm cfg (s, .forward (cfg.ctrBlock iv false u.val)) st).bind fun (_, st₁) =>
          (stepIcm cfg (s, .forward (cfg.ctrBlock iv true u.val)) st₁).map fun (_, st₂) =>
            ((), st₂)) ()
  let warmLeaves : StateT (StrongSEState cfg) PMF Unit :=
    (allBavcLeaves cfg.p).foldlM (fun _ ij => fun st =>
      if ij.snd = iDelta ij.fst then PMF.pure ((), st)
      else
        let s := bavcReconstructLeafSeeds cfg.zeroSeed cfg.p
          ((oraclesOfState cfg st).expandNode iv) iDelta openSeeds ij.fst ij.snd
        let tw := cfg.p.totalLeavesL - 1 + ij.fst.val
        (stepIcm cfg (s, .forward (cfg.ctrBlock iv false tw)) st).bind fun (_, st₁) =>
          (stepIcm cfg (s, .forward (cfg.ctrBlock iv true tw)) st₁).map fun (_, st₂) =>
            ((), st₂)) ()
  fun st => (warmInternal st).bind fun (_, st₁) => warmLeaves st₁

/-- Shared real-oracle transcript prefix evaluation (`H_08, H_04, BAVC ICM, H_01, H_09, H_10`),
returning `q11` (used identically by `stepSim` and `warmVerifyProof`). -/
@[expose] noncomputable def warmTranscriptPrefix (x : Stmt) (prf : cfg.Proof)
    (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val)) :
    StateT (StrongSEState cfg) PMF cfg.H11In := fun st =>
  (stepH08 cfg (cfg.encodeStmt x) st).bind fun (mu, st1) =>
  (stepH04 cfg (prf.ivPre, mu) st1).bind fun (iv, st2) =>
  (warmBavcIcm cfg iv iDelta prf.openSeeds st2).bind fun (_, st3) =>
    let O3 := oraclesOfState cfg st3
    let digs := bavcReconstructLeafDigests cfg.zeroSeed cfg.p (O3.expandNode iv) (O3.leafHash iv)
      iDelta prf.openHidden prf.openSeeds
    (stepH01 cfg digs st3).bind fun (chk, st4) =>
    (stepH09 cfg ⟨mu, chk, prf.corrections, prf.cmult, prf.ivPre⟩ st4).bind fun (chal1, st5) =>
      let O5 := oraclesOfState cfg st5
      let seeds := bavcReconstructLeafSeeds cfg.zeroSeed cfg.p (O5.expandNode iv)
        iDelta prf.openSeeds
      let hq := cfg.kosTag chal1 iv prf.delta seeds prf.corrections prf.cmult prf.voleCheck
      (stepH10 cfg ⟨chal1, prf.voleCheck, hq, prf.witCorr⟩ st5).map fun (chal2, st6) =>
        let qsChk := cfg.qsCheck x chal2 iv prf.delta seeds prf.corrections prf.cmult
          prf.witCorr prf.qsProof
        (⟨chal2, qsChk, prf.qsProof, prf.ctr⟩, st6)

/-- **Witness-free single-point `H_11`-programming simulator `Sim_P(x)`**: samples fresh transcript
components and an accepted challenge `delta`, evaluates all prior real oracles via
`warmTranscriptPrefix`, and programs `H_11` at the single fresh point `q11 ↦ delta` (aborting
cleanly with `none` if `q11` was already queried). Note that `stepSim` samples `ctr` uniformly from
`BitString 32` (rather than geometrically as in a real grinding prover), which is sufficient for
proving strong SE with respect to `stepSim` without claiming zero-knowledge indistinguishability of
`stepSim` from a real grinding prover. -/
@[expose] noncomputable def stepSim (x : Stmt) :
    StateT (StrongSEState cfg) PMF (Option cfg.Proof) := fun st =>
  (PMF.uniformOfFintype (Fin cfg.p.tau → Block × Block)).bind fun openHidden =>
  (PMF.uniformOfFintype cfg.AcceptedChal).bind fun accDelta =>
  (PMF.uniformOfFintype IVPre).bind fun ivPre =>
  (PMF.uniformOfFintype (Fin cfg.p.tOpen → Block)).bind fun rawSeeds =>
  (PMF.uniformOfFintype (Fin cfg.p.tau → Fin cfg.n → ZMod 2)).bind fun corrs =>
  (PMF.uniformOfFintype CMult).bind fun cmult =>
  (PMF.uniformOfFintype (Fin 4 → F)).bind fun voleCheck =>
  (PMF.uniformOfFintype (Fin cfg.n → ZMod 2)).bind fun witCorr =>
  (PMF.uniformOfFintype (Fin (cfg.D - 1) → F)).bind fun qsProof =>
  (PMF.uniformOfFintype (BitString 32)).bind fun ctr =>
    let iDelta := Classical.choose accDelta.property
    let openSeeds : Fin cfg.p.tOpen → Block := fun k =>
      if k.val < (copathNodesList cfg.p iDelta).length then rawSeeds k else cfg.zeroSeed
    let prf : cfg.Proof :=
      ⟨corrs, cmult, voleCheck, witCorr, qsProof, openHidden, openSeeds, accDelta.val, ivPre, ctr⟩
    (warmTranscriptPrefix cfg x prf iDelta st).bind fun (q11, st6) =>
      match st6.h11.lookup q11 with
      | some _ => PMF.pure (none, st6)
      | none =>
        let st7 :=
          { st6 with
            h11 := (q11, accDelta.val, true, true) :: st6.h11
            simRecs := (x, prf) :: st6.simRecs }
        PMF.pure (some prf, st7)

/-- Combined strong SE oracle handler servicing all 8 channels of `StrongSEQuery`. -/
@[expose] noncomputable def strongSEHandler :
    (q : StrongSEQuery cfg) → StateT (StrongSEState cfg) PMF (StrongSESpec cfg q)
  | .icm q => stepIcm cfg q
  | .h08 m => stepH08 cfg m
  | .h04 p => stepH04 cfg p
  | .h01 d => stepH01 cfg d
  | .h09 q => stepH09 cfg q
  | .h10 q => stepH10 cfg q
  | .h11 q => stepH11 cfg q
  | .sim x => stepSim cfg x

/-- Warm all lazy oracle queries evaluated by `voleVitHVerifyDet` on `(x, prf)`. -/
@[expose] noncomputable def warmVerifyProof (x : Stmt) (prf : cfg.Proof) :
    StateT (StrongSEState cfg) PMF Unit := fun st =>
  match decodeAllChallenge cfg.p.chal prf.delta with
  | none => PMF.pure ((), st)
  | some iDelta =>
    (warmTranscriptPrefix cfg x prf iDelta st).bind fun (q11, st6) =>
      (stepH11 cfg q11 st6).map fun (_, st7) => ((), st7)

/-- Warm verification oracle queries for every output pair `(x, prf)` in `outputs`. -/
@[expose] noncomputable def warmVerifyOutputs (outputs : List (Stmt × cfg.Proof)) :
    StateT (StrongSEState cfg) PMF Unit :=
  outputs.foldlM (fun _ p => warmVerifyProof cfg p.1 p.2) ()

/-- **Strong SE experiment distribution**: runs the adaptive adversary `adv` (producing at most
`qOut` statement-proof pairs) against `strongSEHandler cfg` from `StrongSEState.empty cfg`, then
warms all real verifier oracle queries on the output pairs. -/
@[expose] noncomputable def strongSEExperiment (qOut : ℕ)
    (adv : ProbOracleComp (StrongSESpec cfg)
      {l : List (Stmt × cfg.Proof) // l.length ≤ qOut}) :
    PMF (List (Stmt × cfg.Proof) × StrongSEState cfg) :=
  (ProbOracleComp.runWith (strongSEHandler cfg) adv (StrongSEState.empty cfg)).bind
    fun (outputs, st) =>
      (warmVerifyOutputs cfg outputs.val st).map fun (_, st') => (outputs.val, st')

/-- Concrete adaptive strong SE error bound `epsStrongSE` in `ℝ` across effective query counts
(including internal queries of `Sim_P` and final verifier warming). -/
@[expose] noncomputable def epsStrongSE (B : StrongSEBudget) : ℝ :=
  let L := cfg.p.totalLeavesL
  let τ := cfg.p.tau
  let nIcm := B.qIcm + 4 * L * (B.qSim + B.qOut)
  let n08 := B.q08 + B.qSim + B.qOut
  let n04 := B.q04 + B.qSim + B.qOut
  let n01 := B.q01 + B.qSim + B.qOut
  let n09 := B.q09 + B.qSim + B.qOut
  let n10 := B.q10 + B.qSim + B.qOut
  let n11 := B.q11 + B.qSim + B.qOut
  let cBlk := (Fintype.card Block : ℝ)
  let cMu := (Fintype.card MuDig : ℝ)
  let cChk := (Fintype.card CheckDig : ℝ)
  let cKos := (Fintype.card (VithKosKey F K64) : ℝ)
  let cQs := (Fintype.card (VithQsKey F K64) : ℝ)
  let cF := (Fintype.card F : ℝ)
  let cLam := (2 ^ cfg.p.lambdaBits : ℝ)
  ((nIcm : ℝ) * ((nIcm + 2 * L * n01 + 2 * (L - 1 + τ) * n04 : ℕ) : ℝ)) /
      ((Fintype.card Block - nIcm : ℕ) : ℝ) +
    ((n08 : ℝ) * ((n08 + n09 : ℕ) : ℝ)) / cMu +
    ((n04 : ℝ) * ((2 * (L - 1 + τ) * nIcm : ℕ) : ℝ)) / cBlk +
    ((n01 : ℝ) * ((n01 + n09 : ℕ) : ℝ)) / cChk +
    (n09 : ℝ) * (((n09 + n10 : ℕ) : ℝ) / cKos +
      ((2 ^ cfg.p.nDelta).choose 3 : ℝ) *
        vithKosEta (Fintype.card F) (cfg.n + (cfg.D - 1)) (Fintype.card K64)) +
    (n10 : ℝ) * (((n10 + n11 : ℕ) : ℝ) / cQs + (cfg.M : ℝ) / cF) +
    (((B.q11 + B.qOut : ℕ) : ℝ) * (cfg.D : ℝ)) / cLam

end HandlersAndExperiment

/-- Concrete `FAEST-EM-128f` specialization of `VoleVitHStrongSEConfig`, discharging both
`hnDelta` and `hasAcceptedChal` via `em128f_exists_acceptedChallenge`. -/
@[expose] noncomputable def em128fStrongSEConfig
    {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
    [Field F] [CharP F 2] [Module (ZMod 2) F] {n M D : ℕ} (hD : 1 ≤ D)
    (emb64 : K64 ↪ F) (zeroSeed : Block) (ctrBlock : Block → Bool → ℕ → Block)
    (ctrBlock_inj_iv : ∀ b t, Function.Injective (fun iv => ctrBlock iv b t))
    (encodeStmt : Stmt → EncStmt) (encodeStmt_inj : Function.Injective encodeStmt)
    (W : (∀ i : Fin em128fBavcParams.tau,
      Fin (em128fBavcParams.treeDepth i.val) → ZMod 2) →ₗ[ZMod 2] F)
    (hWinj : Function.Injective W) (expandWit : Block → BitString n)
    (reconstructQMask : Block → BAVCLeafTable em128fBavcParams Block → CMult →
      (∀ i : Fin em128fBavcParams.tau, Fin (2 ^ em128fBavcParams.treeDepth i.val)) →
        (Fin (D - 1) → F))
    (reconstructQMask_congr : ∀ iv s₁ s₂ cm iDelta, (∀ i j, j ≠ iDelta i → s₁ i j = s₂ i j) →
      reconstructQMask iv s₁ cm iDelta = reconstructQMask iv s₂ cm iDelta)
    (reconstructQTag : Block → BAVCLeafTable em128fBavcParams Block → CMult →
      (∀ i : Fin em128fBavcParams.tau, Fin (2 ^ em128fBavcParams.treeDepth i.val)) → (Fin 4 → F))
    (reconstructQTag_congr : ∀ iv s₁ s₂ cm iDelta, (∀ i j, j ≠ iDelta i → s₁ i j = s₂ i j) →
      reconstructQTag iv s₁ cm iDelta = reconstructQTag iv s₂ cm iDelta)
    (C : Stmt → Fin M → MvPolynomial (Fin n) F)
    (hdeg : ∀ x r, (C x r).totalDegree ≤ D) (hbit : ∀ x, HasBitnessConstraints (C x)) :
    VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre where
  p := em128fBavcParams
  n := n
  M := M
  D := D
  hnDelta := by decide
  hD := hD
  emb64 := emb64
  zeroSeed := zeroSeed
  ctrBlock := ctrBlock
  ctrBlock_inj_iv := ctrBlock_inj_iv
  encodeStmt := encodeStmt
  encodeStmt_inj := encodeStmt_inj
  W := W
  hWinj := hWinj
  expandWit := expandWit
  reconstructQMask := reconstructQMask
  reconstructQMask_congr := reconstructQMask_congr
  reconstructQTag := reconstructQTag
  reconstructQTag_congr := reconstructQTag_congr
  C := C
  hdeg := hdeg
  hbit := hbit
  hasAcceptedChal := em128f_exists_acceptedChallenge

end ConcreteStrongSEModel

/-! ### 2. Concrete Non-Vacuity, Cheating Negative Witness, and `< 1` Bound Check -/

section NonVacuityWitness

open scoped ENNReal

private theorem em128f_treeDepth_pos {i : ℕ} (hi : 0 < i) :
    em128fBavcParams.treeDepth i = 7 := by
  have hnot : ¬ i < 1 := by omega
  simp [FaestBavcParams.treeDepth, ChallengeParams.blockWidth, em128fBavcParams,
    em128fChalParams, ChallengeParams.largeCount, ChallengeParams.nonGrindingBits,
    ChallengeParams.largeWidth, hnot]

private noncomputable def em128fConcreteW :
    (∀ i : Fin em128fBavcParams.tau,
      Fin (em128fBavcParams.treeDepth i.val) → ZMod 2) →ₗ[ZMod 2] BinaryField 128 :=
  let pack : (∀ i : Fin em128fBavcParams.tau,
      Fin (em128fBavcParams.treeDepth i.val) → ZMod 2) →ₗ[ZMod 2] (Fin 128 → ZMod 2) :=
    { toFun := fun f k =>
        if h8 : k.val < 8 then
          f ⟨0, by decide⟩ ⟨k.val, (by decide : em128fBavcParams.treeDepth 0 = 8).symm ▸ h8⟩
        else if h120 : k.val < 120 then
          let q := (k.val - 8) / 7
          f ⟨q + 1, by rw [em128fBavcParams_tau]; omega⟩
            ⟨(k.val - 8) % 7,
              (em128f_treeDepth_pos (Nat.succ_pos q)).symm ▸
                Nat.mod_lt (k.val - 8) (by decide : 0 < 7)⟩
        else 0
      map_add' := fun _ _ => funext fun _ => by
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun _ _ => funext fun _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  (BinaryField.basis (by decide : 128 ≠ 0)).equivFun.symm.toLinearMap.comp pack

private theorem em128fConcreteW_injective : Function.Injective em128fConcreteW := by
  intro f g h
  dsimp only [em128fConcreteW, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  have hfun := (BinaryField.basis (by decide : 128 ≠ 0)).equivFun.symm.injective h
  funext i lvl
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, by decide⟩ := Fin.ext hi
    subst hi0
    have hlt : lvl.val < 8 := (by decide : em128fBavcParams.treeDepth 0 = 8) ▸ lvl.isLt
    have hk := congrFun hfun ⟨lvl.val, by omega⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceDIte] at hk
    exact hk
  · have htd := em128f_treeDepth_pos (Nat.pos_of_ne_zero hi)
    have hlvl : lvl.val < 7 := htd ▸ lvl.isLt
    have hi17 : i.val < 17 := i.isLt
    let k : Fin 128 := ⟨8 + (i.val - 1) * 7 + lvl.val, by omega⟩
    have hnot8 : ¬ k.val < 8 := by
      dsimp only [k]
      omega
    have hk120 : k.val < 120 := by
      dsimp only [k]
      omega
    have hk := congrFun hfun k
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hnot8, hk120, ↓reduceDIte] at hk
    have hcast : ∀ (i' : Fin em128fBavcParams.tau) (l' : Fin (em128fBavcParams.treeDepth i'.val)),
        i'.val = i.val → l'.val = lvl.val → f i' l' = g i' l' → f i lvl = g i lvl := by
      intro i' l' hi' hl' heq
      cases Fin.ext hi'
      exact (Fin.ext hl' : l' = lvl) ▸ heq
    have hq : (k.val - 8) / 7 + 1 = i.val := by
      dsimp only [k]
      omega
    have hr : (k.val - 8) % 7 = lvl.val := by
      dsimp only [k]
      omega
    exact hcast _ _ hq hr hk

private noncomputable def em128fConcreteC :
    Bool → Fin 2 → MvPolynomial (Fin 1) (BinaryField 128)
  | true, ⟨0, _⟩ => MvPolynomial.X 0 * (MvPolynomial.X 0 + 1)
  | true, ⟨1, _⟩ => MvPolynomial.X 0
  | false, ⟨0, _⟩ => MvPolynomial.X 0 * (MvPolynomial.X 0 + 1)
  | false, ⟨1, _⟩ => 1

private theorem em128fConcreteC_deg (x : Bool) (r : Fin 2) :
    (em128fConcreteC x r).totalDegree ≤ 2 := by
  fin_cases r <;> cases x <;> dsimp only [em128fConcreteC] <;> total_degree

private noncomputable def em128fConcreteConfig :
    VoleVitHStrongSEConfig (BinaryField 128) (BitString 64) (BitString 128) Bool Bool
      (BitString 256) (BitString 256) Unit (BitString 128) :=
  em128fStrongSEConfig (D := 2) (by decide)
    (BinaryField.embed (by decide : 128 ≠ 0) (by decide : 64 ≤ 128))
    (fun _ => false)
    (fun iv b t k => xor (iv k) (if k.val = 0 then b else t.testBit k.val))
    (fun _ _ _ _ h => funext fun k => Bool.xor_left_inj.mp (congrFun h k))
    id Function.injective_id
    em128fConcreteW em128fConcreteW_injective
    (fun s _ => s ⟨0, by decide⟩)
    (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ _ => rfl)
    em128fConcreteC em128fConcreteC_deg
    (fun x => hasBitnessConstraints_of_bitPolys _ fun j =>
      ⟨0, by fin_cases j; cases x <;> rfl⟩)

private theorem foldlM_stateT_preserves {α σ : Type} (l : List α)
    (f : Unit → α → StateT σ PMF Unit) (P : σ → Prop)
    (hstep : ∀ a st st', P st → ((), st') ∈ (f () a st).support → P st')
    {st st' : σ} (hP : P st) (h : ((), st') ∈ (l.foldlM f () st).support) : P st' := by
  induction l generalizing st with
  | nil =>
    have : st' = st := by simpa [StateT.pure, pure] using h
    exact this ▸ hP
  | cons a tl ih =>
    supp_cases h [List.foldlM_cons, bind, StateT.bind] with ⟨⟨_, st₁⟩, h1, h2⟩
    exact ih (hstep a st st₁ hP h1) h2

private theorem warmBavcIcm_tables {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
    [Field F] [CharP F 2] [Module (ZMod 2) F] [Fintype Block] [Nonempty Block] [DecidableEq Block]
    [DecidableEq F] [DecidableEq K64] [DecidableEq EncStmt] [DecidableEq MuDig]
    [DecidableEq CheckDig] [DecidableEq CMult] [DecidableEq IVPre] [Nonempty MuDig]
    [Nonempty CheckDig] [Nonempty K64]
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)
    (iv : Block) (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val))
    (openSeeds : Fin cfg.p.tOpen → Block) {st st' : StrongSEState cfg}
    (h : ((), st') ∈ (warmBavcIcm cfg iv iDelta openSeeds st).support) :
    st'.h08 = st.h08 ∧ st'.h04 = st.h04 ∧ st'.h01 = st.h01 ∧ st'.h09 = st.h09 ∧
    st'.h10 = st.h10 ∧ st'.h11 = st.h11 ∧ st'.simRecs = st.simRecs := by
  let P (s : StrongSEState cfg) : Prop :=
    s.h08 = st.h08 ∧ s.h04 = st.h04 ∧ s.h01 = st.h01 ∧ s.h09 = st.h09 ∧
    s.h10 = st.h10 ∧ s.h11 = st.h11 ∧ s.simRecs = st.simRecs
  have hIcm : ∀ q s s' a, P s → (a, s') ∈ (stepIcm cfg q s).support → P s' := by
    intro q s s' a hs hm
    supp_cases hm [stepIcm]
    exact hs
  have hbranch : ∀ (c : Prop) [Decidable c] q₁ q₂ s s', P s →
      ((), s') ∈ (if c then PMF.pure ((), s) else (stepIcm cfg q₁ s).bind fun (_, s₁) =>
        (stepIcm cfg q₂ s₁).map fun (_, s₂) => ((), s₂)).support → P s' := by
    intro c _ q₁ q₂ s s' hs hm
    supp_cases hm with ⟨_, rfl⟩ | ⟨_, ⟨_, s₁⟩, ha, ⟨_, s₂⟩, hb, rfl⟩
    · exact hs
    · exact hIcm _ _ _ _ (hIcm _ _ _ _ hs ha) hb
  supp_cases h [warmBavcIcm] with ⟨⟨_, st₁⟩, h1, h2⟩
  exact foldlM_stateT_preserves _ _ P (fun _ _ _ => hbranch _ _ _ _ _)
    (foldlM_stateT_preserves _ _ P (fun _ _ _ => hbranch _ _ _ _ _)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h1) h2

private theorem strongSEExperiment_single_unsat_prob
    {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
    [Field F] [CharP F 2] [Module (ZMod 2) F] [Fintype F] [Fintype K64] [Nonempty K64]
    [Fintype Block] [Nonempty Block] [Fintype MuDig] [Nonempty MuDig] [Fintype CheckDig]
    [Nonempty CheckDig] [Fintype CMult] [Nonempty CMult] [Fintype IVPre] [Nonempty IVPre]
    [DecidableEq F] [DecidableEq K64] [DecidableEq Block] [DecidableEq EncStmt]
    [DecidableEq MuDig] [DecidableEq CheckDig] [DecidableEq CMult] [DecidableEq IVPre]
    (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)
    (x : Stmt) (hunsat : ∀ w, ¬ cfg.rel x w) (prf : cfg.Proof)
    (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val))
    (hdec : decodeAllChallenge cfg.p.chal prf.delta = some iDelta)
    (hpad : bavcOpenPaddingOk cfg.zeroSeed cfg.p iDelta prf.openSeeds = true) :
    let adv : ProbOracleComp (StrongSESpec cfg) {l : List (Stmt × cfg.Proof) // l.length ≤ 1} :=
      pure ⟨[(x, prf)], by simp⟩
    ((strongSEExperiment cfg 1 adv).toOuterMeasure
        {r | StrongSimExtWin cfg.rel (voleVitHVerifyDet (oraclesOfState cfg r.2))
          (extractWitnessStrongSE cfg r.2) r.2.simRecs r.1}).toReal =
      (2 ^ cfg.p.lambdaBits : ℝ)⁻¹ := by
  intro adv
  have hrun : strongSEExperiment cfg 1 adv =
      (warmTranscriptPrefix cfg x prf iDelta (StrongSEState.empty cfg)).bind fun p =>
        (stepH11 cfg p.1 p.2).map fun r => ([(x, prf)], r.2) := by
    rw [strongSEExperiment, ProbOracleComp.runWith_pure, PMF.pure_bind]
    simp only [warmVerifyOutputs, List.foldlM_cons, List.foldlM_nil, bind, StateT.bind, pure,
      StateT.pure, Prod.mk.eta, PMF.bind_pure, warmVerifyProof, hdec, PMF.map_bind, PMF.map_comp]
    rfl
  have hpref_ok : ∀ p ∈ (warmTranscriptPrefix cfg x prf iDelta (StrongSEState.empty cfg)).support,
      p.2.h11 = [] ∧ p.2.simRecs = [] ∧
        voleVitHH11Query (oraclesOfState cfg p.2) x prf iDelta = p.1 := by
    rintro ⟨q11, st6⟩ hmem
    supp_cases hmem [warmTranscriptPrefix] with
      ⟨⟨mu, st1⟩, h1, ⟨iv, st2⟩, h2, ⟨_, st3⟩, h3, ⟨chk, st4⟩, h4, ⟨chal1, st5⟩, h5,
        ⟨chal2, st6'⟩, h6, rfl, rfl⟩
    supp_cases h1 [stepH08, StrongSEState.empty, List.lookup_nil]
    supp_cases h2 [stepH04, List.lookup_nil]
    obtain ⟨h38, h34, h31, h39, h310, h311, h3s⟩ :=
      warmBavcIcm_tables cfg iv iDelta prf.openSeeds h3
    supp_cases h4 [stepH01, h31, List.lookup_nil]
    supp_cases h5 [stepH09, h39, List.lookup_nil]
    supp_cases h6 [stepH10, h310, List.lookup_nil]
    exact ⟨h311, h3s, by
      simp [voleVitHH11Query, voleVitHH10Query, voleVitHH09Query, oraclesOfState, h38, h34, h31]⟩
  have henn : (strongSEExperiment cfg 1 adv).toOuterMeasure
      {r | StrongSimExtWin cfg.rel (voleVitHVerifyDet (oraclesOfState cfg r.2))
        (extractWitnessStrongSE cfg r.2) r.2.simRecs r.1} = (2 ^ cfg.p.lambdaBits : ℝ≥0∞)⁻¹ := by
    rw [hrun, PMF.toOuterMeasure_bind_apply]
    trans ∑' p, warmTranscriptPrefix cfg x prf iDelta (StrongSEState.empty cfg) p *
        (2 ^ cfg.p.lambdaBits : ℝ≥0∞)⁻¹
    · refine tsum_congr fun p => ?_
      by_cases hp : p ∈ (warmTranscriptPrefix cfg x prf iDelta (StrongSEState.empty cfg)).support
      · obtain ⟨hh11, hsim, hq11⟩ := hpref_ok p hp
        congr 1
        rw [stepH11, hh11, List.lookup_nil, PMF.map_comp, PMF.toOuterMeasure_map_apply]
        have hset : ((fun r : BitString cfg.p.lambdaBits × StrongSEState cfg => ([(x, prf)], r.2)) ∘
            fun d : BitString cfg.p.lambdaBits =>
              (d, { p.2 with h11 := [(p.1, d, false,
                p.2.h10.any (fun (_, c2, _) => decide (c2 = p.1.chal2)))] })) ⁻¹'
            {r | StrongSimExtWin cfg.rel (voleVitHVerifyDet (oraclesOfState cfg r.2))
              (extractWitnessStrongSE cfg r.2) r.2.simRecs r.1} = {prf.delta} := by
          ext d
          let st7 : StrongSEState cfg :=
            { p.2 with h11 := [(p.1, d, false,
                p.2.h10.any (fun (_, c2, _) => decide (c2 = p.1.chal2)))] }
          change StrongSimExtWin cfg.rel (voleVitHVerifyDet (oraclesOfState cfg st7))
              (extractWitnessStrongSE cfg st7) st7.simRecs [(x, prf)] ↔ d = prf.delta
          simp only [StrongSimExtWin, List.mem_singleton, exists_eq_left,
            show st7.simRecs = [] from hsim, List.not_mem_nil, not_false_eq_true, true_and,
            voleVitHVerifyDet, hdec, show (oraclesOfState cfg st7).zeroSeed = cfg.zeroSeed from rfl,
            hpad, Bool.true_and, decide_eq_true_eq,
            show voleVitHH11Query (oraclesOfState cfg st7) x prf iDelta = p.1 from hq11,
            show (oraclesOfState cfg st7).h11 p.1 = d by simp [oraclesOfState, st7]]
          exact ⟨fun h => h.1, fun hd => ⟨hd, fun ⟨w, _, hw⟩ => hunsat w hw⟩⟩
        rw [hset, PMF.toOuterMeasure_uniformOfFintype]
        simp [Finset.filter_eq']
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hp]
    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  ennreal_to_real at henn
  exact henn

/-- Concrete non-vacuity and negative-witness check for `VoleVitHStrongSEConfig` and
`strongSEExperiment` on `FAEST-EM-128f` parameters: instantiates `em128fStrongSEConfig` with both
a satisfiable (`true`) and an unsatisfiable (`false`) statement, and proves a concrete 0-query
adversary achieves strictly positive (`= 2⁻¹²⁸ > 0`) `StrongSimExtWin` probability in
`strongSEExperiment`. -/
private example :
    let cfg := em128fConcreteConfig
    let d0 := Classical.choose em128f_exists_acceptedChallenge
    let prf0 : cfg.Proof :=
      ⟨0, (), 0, 0, 0, fun _ => (cfg.zeroSeed, cfg.zeroSeed), fun _ => cfg.zeroSeed,
        d0, cfg.zeroSeed, fun _ => false⟩
    let adv : ProbOracleComp (StrongSESpec cfg)
        {l : List (Bool × cfg.Proof) // l.length ≤ 1} :=
      pure ⟨[(false, prf0)], by decide⟩
    (∃ w, cfg.rel true w) ∧
    (∀ w, ¬ cfg.rel false w) ∧
    (0 : ℝ) < ((strongSEExperiment cfg 1 adv).toOuterMeasure
        {r | StrongSimExtWin cfg.rel (voleVitHVerifyDet (oraclesOfState cfg r.2))
          (extractWitnessStrongSE cfg r.2) r.2.simRecs r.1}).toReal := by
  intro cfg d0 prf0 adv
  have hsat : ∃ w, cfg.rel true w := by
    change ∃ w : Fin 1 → ZMod 2, ∀ r : Fin 2,
      MvPolynomial.eval (fun j => zmod2ToField (w j)) (em128fConcreteC true r) = 0
    refine ⟨fun _ => 0, fun r => ?_⟩
    fin_cases r
    · dsimp only [em128fConcreteC]
      rw [map_mul, map_add, MvPolynomial.eval_X, map_zero, zero_mul]
    · dsimp only [em128fConcreteC]
      rw [MvPolynomial.eval_X, map_zero]
  have hunsat : ∀ w, ¬ cfg.rel false w := by
    change ∀ w : Fin 1 → ZMod 2, ¬ ∀ r : Fin 2,
      MvPolynomial.eval (fun j => zmod2ToField (w j)) (em128fConcreteC false r) = 0
    intro w hw
    have h1 := hw 1
    dsimp only [em128fConcreteC] at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨iDelta0, hdec0, hacc0⟩ := Classical.choose_spec em128f_exists_acceptedChallenge
  have hpad0 : bavcOpenPaddingOk cfg.zeroSeed cfg.p iDelta0 prf0.openSeeds = true := by
    simp [bavcOpenPaddingOk, cfg, em128fConcreteConfig, em128fStrongSEConfig, hacc0, prf0]
  have hprob : ((strongSEExperiment cfg 1 adv).toOuterMeasure
      {r | StrongSimExtWin cfg.rel (voleVitHVerifyDet (oraclesOfState cfg r.2))
        (extractWitnessStrongSE cfg r.2) r.2.simRecs r.1}).toReal = (2 ^ 128 : ℝ)⁻¹ :=
    strongSEExperiment_single_unsat_prob cfg false hunsat prf0 iDelta0 hdec0 hpad0
  refine ⟨hsat, hunsat, ?_⟩
  rw [hprob]
  positivity

/-- Concrete non-vacuity evaluation of `epsStrongSE < 1` and the ICM denominator guard `hIcm` on
`em128fConcreteConfig` at admitted non-zero budgets `B.q* = 1`. -/
private example :
    let cfg := em128fConcreteConfig
    let B : StrongSEBudget := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩
    (B.qIcm + 4 * cfg.p.totalLeavesL * (B.qSim + B.qOut) < Fintype.card (BitString 128)) ∧
    epsStrongSE cfg B < 1 := by
  intro cfg B
  have hL : em128fBavcParams.totalLeavesL = 2304 := by decide
  have hIcm : B.qIcm + 4 * cfg.p.totalLeavesL * (B.qSim + B.qOut) <
      Fintype.card (BitString 128) := by
    change B.qIcm + 4 * em128fBavcParams.totalLeavesL * (B.qSim + B.qOut) < _
    rw [hL, BitString.card]
    norm_num [B]
  refine ⟨hIcm, ?_⟩
  have hF : Fintype.card (BinaryField 128) = 2 ^ 128 := BinaryField.card (by decide)
  have hKos : Fintype.card (VithKosKey (BinaryField 128) (BitString 64)) =
      (2 ^ 128) ^ 8 * 2 ^ 64 := by
    rw [Fintype.card_congr (vithKosKeyEquiv _ _)]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hF]
    ring
  have hQs : Fintype.card (VithQsKey (BinaryField 128) (BitString 64)) =
      (2 ^ 128) ^ 3 * 2 ^ 64 := by
    rw [Fintype.card_congr (vithQsKeyEquiv _ _)]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hF]
    ring
  have hterm5 : ((2 ^ 120 : ℕ).choose 3 : ℝ) * vithKosEta (2 ^ 128) (1 + (2 - 1)) (2 ^ 64) ≤
      2 / 2 ^ 128 := by
    have hch : (((2 ^ 120 : ℕ).choose 3 : ℕ) : ℝ) ≤ (2 ^ 120 : ℝ) ^ 3 := by
      exact_mod_cast (Nat.choose_eq_descFactorial_div_factorial _ _).le.trans <|
        (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
    have heta : vithKosEta (2 ^ 128) 2 (2 ^ 64) ≤ 2 / (2 ^ 128 : ℝ) ^ 4 := by
      unfold vithKosEta
      have hmin : min (1 : ℝ) (((2 - 1 : ℕ) : ℝ) / (2 ^ 64 : ℕ)) ≤ 1 := min_le_left _ _
      calc (((2 ^ 128 : ℕ) : ℝ) ^ 4)⁻¹ +
            (((2 - 1 : ℕ) : ℝ) / (2 ^ 128 : ℕ)) ^ 4 * min 1 (((2 - 1 : ℕ) : ℝ) / (2 ^ 64 : ℕ))
          ≤ (((2 ^ 128 : ℕ) : ℝ) ^ 4)⁻¹ + (((2 - 1 : ℕ) : ℝ) / (2 ^ 128 : ℕ)) ^ 4 * 1 := by
            gcongr
        _ = 2 / (2 ^ 128 : ℝ) ^ 4 := by
            push_cast
            ring
    have hnn : 0 ≤ vithKosEta (2 ^ 128) 2 (2 ^ 64) := by
      unfold vithKosEta
      positivity
    exact (mul_le_mul hch heta hnn (by positivity)).trans (by norm_num)
  have htau : em128fBavcParams.tau = 17 := rfl
  have hnd : em128fBavcParams.nDelta = 120 := by decide
  have hlam : em128fBavcParams.lambdaBits = 128 := rfl
  have hkos : (6 : ℝ) / ((2 ^ 128 : ℝ) ^ 8 * 2 ^ 64) ≤ 6 / 2 ^ 128 := by
    gcongr
    norm_num
  have hqs : (6 : ℝ) / ((2 ^ 128 : ℝ) ^ 3 * 2 ^ 64) ≤ 6 / 2 ^ 128 := by
    gcongr
    norm_num
  have hmu : (3 : ℝ) * 6 / 2 ^ 256 ≤ 18 / 2 ^ 128 := by norm_num
  have hicm_lt : ((18433 : ℝ) * 46177) / ((2 ^ 128 - 18433 : ℕ) : ℝ) < 1 / 2 := by norm_num
  have hrest_lt : (18 : ℝ) / 2 ^ 128 + 3 * (2 * 2320 * 18433) / 2 ^ 128 + 18 / 2 ^ 128 +
      3 * (6 / 2 ^ 128 + 2 / 2 ^ 128) + 3 * (6 / 2 ^ 128 + 2 / 2 ^ 128) + 4 / 2 ^ 128 < 1 / 2 := by
    norm_num
  unfold epsStrongSE
  dsimp only [B, cfg, em128fConcreteConfig, em128fStrongSEConfig]
  rw [hL, htau, hnd, hlam, hF, hKos, hQs, BitString.card, BitString.card, BitString.card,
    show (2 ^ 128 - (1 + 4 * 2304 * (1 + 1)) : ℕ) = 2 ^ 128 - 18433 by norm_num]
  push_cast
  linarith

end NonVacuityWitness

end Cslib.Crypto.AnonymousToken.VoleVitH
