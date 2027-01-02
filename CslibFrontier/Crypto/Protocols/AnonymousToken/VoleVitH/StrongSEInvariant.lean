/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.StrongSEModel
import Mathlib.Tactic.Ring

/-!
# Good-State Invariant, Caching Monotonicity, and Deterministic Soundness for `VoleVitH` Strong SE

This module defines the global good-state invariant `StrongSEGoodState`, proves transcript-caching
monotonicity under `StateExtends`, and establishes deterministic strong simulation extractability
soundness `strongSE_sound_of_goodState` for the concrete `vole-mole-rs` `VoleVitH` model in
`StrongSEModel.lean` (closing part of
https://github.com/cslib-community/cslib-frontier/issues/24661).

## Main definitions

* `VoleVitHPrefixCached`, `VoleVitHCached`, `voleVitHTranscriptVerify`, `isCtrInput`,
  `accKosOpenings`, `accKosLineOpt`, `lineErrorVec`, `StrongSEGoodState`, `StateExtends`:
  transcript-caching predicates and the good-state invariant.

## Main results

* `prefixCached_mono`, `transcriptVerify_mono`: monotonicity of cached verifier transcripts under
  `StateExtends`.
* `eq_of_h11_match_on_good`, `accKosOpening_of_good`, `extractWitness_of_kosLine_zero`,
  `lineErrorVec_eq_zero_of_unprog`, `strongSE_sound_of_goodState`: deterministic strong SE
  soundness on any `StrongSEGoodState`.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026], commit `653e0e88`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleVitH

open Finset Cslib Cslib.Crypto.FAEST Cslib.Crypto.Protocols.VOLE
open Cslib.OracleComp Cslib.Probability Cslib.RandomPermutation
open scoped BigOperators Polynomial Cslib.Crypto.AnonymousToken.VoleVitH

/-! ### 2. Good-State Invariant, Caching Monotonicity, and Deterministic Soundness -/

section InvariantAndSoundness

variable {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
variable [Field F] [CharP F 2] [Module (ZMod 2) F]
variable [Nonempty K64] [Nonempty MuDig] [Nonempty CheckDig]
variable [DecidableEq F] [DecidableEq K64] [DecidableEq Block]
variable [DecidableEq EncStmt] [DecidableEq MuDig] [DecidableEq CheckDig]
variable [DecidableEq CMult] [DecidableEq IVPre]
variable (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)

/-- Predicate asserting that every prefix oracle query (`H_08` through `H_10`, plus all OneTree
BAVC internal/leaf ICM calls) for `(x, prf, iDelta)` is cached in `st`. -/
structure VoleVitHPrefixCached (st : StrongSEState cfg) (x : Stmt) (prf : cfg.Proof)
    (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val)) : Prop where
  /-- `H_08` query cached. -/
  h08 : (st.h08.lookup (cfg.encodeStmt x)).isSome
  /-- `H_04` query cached. -/
  h04 : (st.h04.lookup (prf.ivPre, (oraclesOfState cfg st).h08 (cfg.encodeStmt x))).isSome
  /-- Unmarked OneTree internal expansions cached. -/
  hint : ∀ u : Fin (2 * cfg.p.totalLeavesL - 1), u.val < cfg.p.totalLeavesL - 1 →
    u ∉ markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta) →
    let iv := (oraclesOfState cfg st).h04
      (prf.ivPre, (oraclesOfState cfg st).h08 (cfg.encodeStmt x))
    icmTwoBlockCached cfg st.icm iv
      (reconstructOneTreeSeed ((oraclesOfState cfg st).expandNode iv)
        (markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta))
        (copathSeedMap cfg.zeroSeed cfg.p iDelta prf.openSeeds) u) u.val = true
  /-- Non-hidden leaf hashes cached. -/
  hlf : ∀ (i : Fin cfg.p.tau) (j : Fin (2 ^ cfg.p.treeDepth i.val)), j ≠ iDelta i →
    let iv := (oraclesOfState cfg st).h04
      (prf.ivPre, (oraclesOfState cfg st).h08 (cfg.encodeStmt x))
    icmTwoBlockCached cfg st.icm iv
      (bavcReconstructLeafSeeds cfg.zeroSeed cfg.p ((oraclesOfState cfg st).expandNode iv)
        iDelta prf.openSeeds i j) (cfg.p.totalLeavesL - 1 + i.val) = true
  /-- `H_01` query cached. -/
  h01 :
    let iv := (oraclesOfState cfg st).h04
      (prf.ivPre, (oraclesOfState cfg st).h08 (cfg.encodeStmt x))
    (st.h01.lookup (bavcReconstructLeafDigests cfg.zeroSeed cfg.p
      ((oraclesOfState cfg st).expandNode iv) ((oraclesOfState cfg st).leafHash iv)
      iDelta prf.openHidden prf.openSeeds)).isSome
  /-- `H_09` query cached. -/
  h09 : (st.h09.lookup (voleVitHH09Query (oraclesOfState cfg st) x prf iDelta)).isSome
  /-- `H_10` query cached. -/
  h10 : (st.h10.lookup (voleVitHH10Query (oraclesOfState cfg st) x prf iDelta)).isSome

/-- Full transcript caching predicate: prefix cached plus `H_11` query cached. -/
@[expose] def VoleVitHCached (st : StrongSEState cfg) (x : Stmt) (prf : cfg.Proof)
    (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val)) : Prop :=
  VoleVitHPrefixCached cfg st x prf iDelta ∧
  (st.h11.lookup (voleVitHH11Query (oraclesOfState cfg st) x prf iDelta)).isSome

/-- Cached deterministic verification predicate on `st`. -/
@[expose] def voleVitHTranscriptVerify (st : StrongSEState cfg) (x : Stmt) (prf : cfg.Proof) :
    Prop :=
  voleVitHVerifyDet (oraclesOfState cfg st) x prf = true ∧
  ∃ iDelta, decodeAllChallenge cfg.p.chal prf.delta = some iDelta ∧
    VoleVitHCached cfg st x prf iDelta

/-- Predicate asserting `x` is a CTR input derived from some `H_04` entry in `st`. -/
@[expose] def isCtrInput (st : StrongSEState cfg) (x : Block) : Prop :=
  ∃ e ∈ st.h04, ∃ (b : Bool) (t : Fin (cfg.p.totalLeavesL - 1 + cfg.p.tau)),
    x = cfg.ctrBlock e.2 b t.val

/-- KOS openings in `vithKosOpenings` accepted by `(q09, q10)`. -/
@[expose] noncomputable def accKosOpenings (iv : Block)
    (digs : BAVCLeafTable cfg.p (Block × Block)) (snapIcm : ICMState Block Block)
    (q09 : cfg.H09In) (q10 : cfg.H10In) :
    List (VithKosOpening F (cfg.n + (cfg.D - 1))) :=
  (vithKosOpenings cfg iv digs snapIcm q09.corrections q09.cmult).filter fun op =>
    decide (op.tag + vithKosHashLinear cfg.emb64 q10.chal1 (cfg.n + (cfg.D - 1)) op.resp =
      q10.hq + op.chal • q10.voleCheck)

/-- Unique affine KOS line fixed at `H_10` query time whenever `accKosOpenings` has at least two
distinct challenges and admits a unique interpolating line. -/
@[expose] noncomputable def accKosLineOpt (iv : Block)
    (digs : BAVCLeafTable cfg.p (Block × Block)) (snapIcm : ICMState Block Block)
    (q09 : cfg.H09In) (q10 : cfg.H10In) :
    Option (KOSLine (Fin (cfg.n + (cfg.D - 1)) → F)) :=
  let acc := accKosOpenings cfg iv digs snapIcm q09 q10
  open scoped Classical in
  if h : ∃ op₀ ∈ acc, ∃ op₁ ∈ acc, op₀.chal ≠ op₁.chal ∧
      ∃! line : KOSLine (Fin (cfg.n + (cfg.D - 1)) → F),
        ∀ op ∈ acc, line.eval op.chal = op.resp then
    some (Classical.choose (Classical.choose_spec (Classical.choose_spec h).2).2.2)
  else none

/-- Constraint-error vector of the candidate witness extracted from `line.slope` and `witCorr`. -/
@[expose] noncomputable def lineErrorVec (x : Stmt) (witCorr : Fin cfg.n → ZMod 2)
    (line : KOSLine (Fin (cfg.n + (cfg.D - 1)) → F)) : Fin cfg.M → F :=
  fun r => MvPolynomial.eval
    (fun j => line.slope (Fin.castAdd (cfg.D - 1) j) + zmod2ToField (witCorr j)) (cfg.C x r)

/-- Global good-state invariant maintained across all 8 channels of the strong SE experiment. -/
structure StrongSEGoodState (st : StrongSEState cfg) : Prop where
  /-- Bidirectional ICM partial-bijection invariant. -/
  icmInv : icmStateInv st.icm
  /-- No duplicate keys in `H_08`. -/
  nodup08 : (st.h08.map Prod.fst).Nodup
  /-- No duplicate keys in `H_04`. -/
  nodup04 : (st.h04.map Prod.fst).Nodup
  /-- No duplicate keys in `H_01`. -/
  nodup01 : (st.h01.map Prod.fst).Nodup
  /-- No duplicate keys in `H_09`. -/
  nodup09 : (st.h09.map Prod.fst).Nodup
  /-- No duplicate keys in `H_10`. -/
  nodup10 : (st.h10.map Prod.fst).Nodup
  /-- No duplicate keys in `H_11`. -/
  nodup11 : (st.h11.map Prod.fst).Nodup
  /-- Collision-freeness of `H_08`. -/
  coll08 : ∀ a b, a ∈ st.h08 → b ∈ st.h08 → a.2 = b.2 → a.1 = b.1
  /-- Collision-freeness of `H_01`. -/
  coll01 : ∀ {d₁ c₁ s₁ d₂ c₂ s₂},
    (d₁, c₁, s₁) ∈ st.h01 → (d₂, c₂, s₂) ∈ st.h01 → c₁ = c₂ → d₁ = d₂
  /-- Collision-freeness of `H_09`. -/
  coll09 : ∀ {q₁ c₁ p₁ q₂ c₂ p₂},
    (q₁, c₁, p₁) ∈ st.h09 → (q₂, c₂, p₂) ∈ st.h09 → c₁ = c₂ → q₁ = q₂
  /-- Collision-freeness of `H_10`. -/
  coll10 : ∀ {q₁ c₁ p₁ q₂ c₂ p₂},
    (q₁, c₁, p₁) ∈ st.h10 → (q₂, c₂, p₂) ∈ st.h10 → c₁ = c₂ → q₁ = q₂
  /-- Uniqueness of forward ICM preimages for CTR inputs. -/
  fwdUnique : ∀ {k₁ x₁ k₂ x₂ y},
    (k₁, x₁, y) ∈ st.icm → (k₂, x₂, y) ∈ st.icm →
    isCtrInput cfg st x₁ → isCtrInput cfg st x₂ → k₁ = k₂ ∧ x₁ = x₂
  /-- Freezing of BAVC leaf ICM records at `H_01` query snapshots. -/
  leafFrozen : ∀ {digs chk snap}, (digs, chk, snap) ∈ st.h01 → ∀ {p04 iv}, (p04, iv) ∈ st.h04 →
    ∀ (i : Fin cfg.p.tau) (j : Fin (2 ^ cfg.p.treeDepth i.val)) (k : Block),
      ((k, cfg.ctrBlock iv false (cfg.p.totalLeavesL - 1 + i.val), (digs i j).1) ∈ st.icm →
       (k, cfg.ctrBlock iv false (cfg.p.totalLeavesL - 1 + i.val), (digs i j).1) ∈ snap) ∧
      ((k, cfg.ctrBlock iv true (cfg.p.totalLeavesL - 1 + i.val), (digs i j).2) ∈ st.icm →
       (k, cfg.ctrBlock iv true (cfg.p.totalLeavesL - 1 + i.val), (digs i j).2) ∈ snap)
  /-- Every `H_01` ICM snapshot is a subset of `st.icm`. -/
  snapSub : ∀ {digs chk snap}, (digs, chk, snap) ∈ st.h01 → ∀ z ∈ snap, z ∈ st.icm
  /-- Every simulated record in `simRecs` verifies with a cached programmed `H_11` entry. -/
  simRecsOk : ∀ r ∈ st.simRecs,
    voleVitHTranscriptVerify cfg st r.1 r.2 ∧
    ∃ iDelta, decodeAllChallenge cfg.p.chal r.2.delta = some iDelta ∧
      st.h11.lookup (voleVitHH11Query (oraclesOfState cfg st) r.1 r.2 iDelta) =
        some (r.2.delta, true, true)
  /-- Every programmed `H_11` entry comes from a record in `simRecs`. -/
  progComesFromSim : ∀ {q11 delta isProg hasC2}, (q11, delta, isProg, hasC2) ∈ st.h11 →
    isProg = true →
    ∃ r ∈ st.simRecs, ∃ iDelta, decodeAllChallenge cfg.p.chal r.2.delta = some iDelta ∧
      voleVitHH11Query (oraclesOfState cfg st) r.1 r.2 iDelta = q11
  /-- Causal preimage and no-bad-KOS-triple invariant on `H_09`. -/
  h09PreOk : ∀ {q09 c1 pre09}, (q09, c1, pre09) ∈ st.h09 →
    match pre09 with
    | none =>
      (∀ x : Stmt, (cfg.encodeStmt x, q09.mu) ∉ st.h08) ∨
      (∀ digs snapIcm, (digs, q09.check, snapIcm) ∉ st.h01) ∨
      (∀ iv digs snapIcm, ((q09.ivPre, q09.mu), iv) ∈ st.h04 →
        (digs, q09.check, snapIcm) ∈ st.h01 →
        ∀ (i : Fin cfg.p.tau) (j : Fin (2 ^ cfg.p.treeDepth i.val)) (k : Block),
          (k, cfg.ctrBlock iv false (cfg.p.totalLeavesL - 1 + i.val), (digs i j).1) ∉ st.icm)
    | some (x, iv, digs, snapIcm) =>
      (cfg.encodeStmt x, q09.mu) ∈ st.h08 ∧
      ((q09.ivPre, q09.mu), iv) ∈ st.h04 ∧
      (digs, q09.check, snapIcm) ∈ st.h01 ∧
      ¬ HasKOSBadTriple
        (vithKosCheckLinear cfg.emb64 c1 (cfg.n + (cfg.D - 1)))
        ((vithKosOpenings cfg iv digs snapIcm q09.corrections q09.cmult).map
          VithKosOpening.toPair)
  /-- Causal preimage and non-vanishing QuickSilver leading-coefficient invariant on `H_10`. -/
  h10PreOk : ∀ {q10 c2 pre10}, (q10, c2, pre10) ∈ st.h10 →
    match pre10 with
    | none => ∀ q09 c1 pre09, (q09, c1, pre09) ∈ st.h09 → c1 ≠ q10.chal1
    | some (q09, pre09) =>
      (q09, q10.chal1, pre09) ∈ st.h09 ∧
      match pre09 with
      | none => True
      | some (x, iv, digs, snapIcm) =>
        match accKosLineOpt cfg iv digs snapIcm q09 q10 with
        | none => True
        | some line =>
          lineErrorVec cfg x q10.witCorr line ≠ 0 →
            vithQsLeadCoeff cfg.emb64 c2 (lineErrorVec cfg x q10.witCorr line) ≠ 0
  /-- Causal ordering and QuickSilver / singleton-KOS exclusion on unprogrammed `H_11` entries. -/
  h11UnprogOk : ∀ {q11 delta isProg hasC2}, (q11, delta, isProg, hasC2) ∈ st.h11 →
    isProg = false →
    if hasC2 = false then
      ∀ q10 c2 pre10, (q10, c2, pre10) ∈ st.h10 → c2 ≠ q11.chal2
    else
      ∀ q10 c2 pre10, (q10, c2, pre10) ∈ st.h10 → c2 = q11.chal2 →
        match pre10 with
        | none => True
        | some (q09, pre09) =>
          match pre09 with
          | none => True
          | some (x, iv, digs, snapIcm) =>
            ∀ iDelta, decodeAllChallenge cfg.p.chal delta = some iDelta →
              match accKosLineOpt cfg iv digs snapIcm q09 q10 with
              | none =>
                ∀ op ∈ accKosOpenings cfg iv digs snapIcm q09 q10,
                  op.chal ≠ vithChalField cfg.p cfg.W iDelta
              | some line =>
                lineErrorVec cfg x q10.witCorr line ≠ 0 →
                  let s_w := fun j => line.slope (Fin.castAdd (cfg.D - 1) j)
                  let v_w := fun j => line.intercept (Fin.castAdd (cfg.D - 1) j)
                  let s_m := fun k => line.slope (Fin.natAdd cfg.n k)
                  let v_m := fun k => line.intercept (Fin.natAdd cfg.n k)
                  (vithQsBatchPoly cfg.D (cfg.C x) cfg.emb64 q11.chal2
                      (fun j => s_w j + zmod2ToField (q10.witCorr j)) v_w).eval
                      (vithChalField cfg.p cfg.W iDelta) ≠
                    qsPolySum cfg.D
                      (fun j => vithQsFullReply cfg.D q11.qsCheck q11.qsProof j +
                        qsMaskCoeff cfg.D s_m v_m j)
                      (vithChalField cfg.p cfg.W iDelta)

/-- Monotone extension relation between strong SE states. -/
structure StateExtends (st st' : StrongSEState cfg) : Prop where
  /-- ICM trace grows monotonically. -/
  icmSub : ∀ z ∈ st.icm, z ∈ st'.icm
  /-- Existing ICM lookups are preserved. -/
  icmLookup : ∀ k x y, (icmTable st.icm k).lookup x = some y →
    (icmTable st'.icm k).lookup x = some y
  /-- Existing `H_08` lookups are preserved. -/
  h08Sub : ∀ a b, st.h08.lookup a = some b → st'.h08.lookup a = some b
  /-- Existing `H_04` lookups are preserved. -/
  h04Sub : ∀ a b, st.h04.lookup a = some b → st'.h04.lookup a = some b
  /-- Existing `H_01` lookups are preserved. -/
  h01Sub : ∀ a b, st.h01.lookup a = some b → st'.h01.lookup a = some b
  /-- Existing `H_09` lookups are preserved. -/
  h09Sub : ∀ a b, st.h09.lookup a = some b → st'.h09.lookup a = some b
  /-- Existing `H_10` lookups are preserved. -/
  h10Sub : ∀ a b, st.h10.lookup a = some b → st'.h10.lookup a = some b
  /-- Existing `H_11` lookups are preserved. -/
  h11Sub : ∀ a b, st.h11.lookup a = some b → st'.h11.lookup a = some b

/-! #### 2.1 Lookup, Extension, and Monotonicity Helpers -/

private theorem oraclesOfState_encodeStmt (st : StrongSEState cfg) :
    (oraclesOfState cfg st).encodeStmt = cfg.encodeStmt := rfl

private theorem oraclesOfState_zeroSeed (st : StrongSEState cfg) :
    (oraclesOfState cfg st).zeroSeed = cfg.zeroSeed := rfl

private theorem oraclesOfState_expandNode (st : StrongSEState cfg) (iv s : Block) (t : ℕ) :
    (oraclesOfState cfg st).expandNode iv s t = icmTwoBlock cfg st.icm iv s t := rfl

private theorem oraclesOfState_leafHash (st : StrongSEState cfg) (iv : Block)
    (i : Fin cfg.p.tau) (s : Block) :
    (oraclesOfState cfg st).leafHash iv i s =
      icmTwoBlock cfg st.icm iv s (cfg.p.totalLeavesL - 1 + i.val) := rfl

/-- Evaluating `oraclesOfState.h08` on a cached key returns its table value. -/
theorem oraclesOfState_h08_eq {st : StrongSEState cfg} {m : EncStmt} {mu : MuDig}
    (h : st.h08.lookup m = some mu) : (oraclesOfState cfg st).h08 m = mu := by
  simp [oraclesOfState, h]

/-- Evaluating `oraclesOfState.h04` on a cached key returns its table value. -/
theorem oraclesOfState_h04_eq {st : StrongSEState cfg} {p : IVPre × MuDig} {iv : Block}
    (h : st.h04.lookup p = some iv) : (oraclesOfState cfg st).h04 p = iv := by
  simp [oraclesOfState, h]

/-- Evaluating `oraclesOfState.h01` on a cached key returns its table digest. -/
theorem oraclesOfState_h01_eq {st : StrongSEState cfg}
    {d : BAVCLeafTable cfg.p (Block × Block)} {v : CheckDig × ICMState Block Block}
    (h : st.h01.lookup d = some v) : (oraclesOfState cfg st).h01 d = v.1 := by
  simp [oraclesOfState, h]

/-- Evaluating `oraclesOfState.h09` on a cached key returns its table key. -/
theorem oraclesOfState_h09_eq {st : StrongSEState cfg} {q : cfg.H09In}
    {v : VithKosKey F K64 ×
      Option (Stmt × Block × BAVCLeafTable cfg.p (Block × Block) × ICMState Block Block)}
    (h : st.h09.lookup q = some v) : (oraclesOfState cfg st).h09 q = v.1 := by
  simp [oraclesOfState, h]

/-- Evaluating `oraclesOfState.h10` on a cached key returns its table key. -/
theorem oraclesOfState_h10_eq {st : StrongSEState cfg} {q : cfg.H10In}
    {v : VithQsKey F K64 × Option (cfg.H09In ×
      Option (Stmt × Block × BAVCLeafTable cfg.p (Block × Block) × ICMState Block Block))}
    (h : st.h10.lookup q = some v) : (oraclesOfState cfg st).h10 q = v.1 := by
  simp [oraclesOfState, h]

/-- Evaluating `oraclesOfState.h11` on a cached key returns its table challenge. -/
theorem oraclesOfState_h11_eq {st : StrongSEState cfg} {q : cfg.H11In}
    {v : BitString cfg.p.lambdaBits × Bool × Bool}
    (h : st.h11.lookup q = some v) : (oraclesOfState cfg st).h11 q = v.1 := by
  simp [oraclesOfState, h]

/-- Membership implied by `List.lookup a = some b`. -/
theorem mem_of_lookup_eq_some {α β : Type*} [DecidableEq α] {l : List (α × β)}
    {a : α} {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨_, _, hl, _⟩ := List.lookup_eq_some_iff.mp h
  simp [hl]

/-- `List.lookup` recovers any pair in a key-nodup association list. -/
theorem lookup_eq_some_of_nodup {α β : Type*} [DecidableEq α] {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {a : α} {b : β} (hm : (a, b) ∈ l) : l.lookup a = some b := by
  induction l with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.lookup_cons]
    rcases List.mem_cons.mp hm with hhead | htl
    · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
      simp
    · have hne : (a == k) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun heq => hnd.1 ⟨(a, b), htl, heq⟩
      rw [hne]
      exact ih hnd.2 htl

/-- Prepending an absent key preserves key-nodup. -/
theorem nodup_cons_of_lookup_none {α β : Type*} [DecidableEq α] {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {a : α} {b : β} (h : l.lookup a = none) :
    (((a, b) :: l).map Prod.fst).Nodup := by
  simp only [List.map_cons, List.nodup_cons, List.mem_map]
  refine ⟨?_, hnd⟩
  rintro ⟨⟨a', b'⟩, hmem, rfl⟩
  have hsome := lookup_eq_some_of_nodup hnd hmem
  rw [h] at hsome
  cases hsome

/-- Collision-freeness preserved under prepending a 2-tuple entry with a fresh output value. -/
theorem coll_cons {α β : Type*} {l : List (α × β)}
    (hc : ∀ a b, a ∈ l → b ∈ l → a.2 = b.2 → a.1 = b.1) {x : α × β}
    (hnew : ∀ e ∈ l, e.2 ≠ x.2) :
    ∀ a b, a ∈ x :: l → b ∈ x :: l → a.2 = b.2 → a.1 = b.1 := fun a b ha hb heq => by
  rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with hb | hb
  · exact congrArg Prod.fst hb.symm
  · exact (hnew b hb heq.symm).elim
  · exact (hnew a ha (hb ▸ heq)).elim
  · exact hc a b ha hb heq

/-- Collision-freeness preserved under prepending a 3-tuple entry with a fresh middle output. -/
theorem coll3_cons {α β γ : Type*} {l : List (α × β × γ)} {k : α} {v : β} {g : γ}
    (hc : ∀ {k₁ v₁ g₁ k₂ v₂ g₂},
      (k₁, v₁, g₁) ∈ l → (k₂, v₂, g₂) ∈ l → v₁ = v₂ → k₁ = k₂)
    (hnew : ∀ k' v' g', (k', v', g') ∈ l → v' ≠ v) :
    ∀ {k₁ v₁ g₁ k₂ v₂ g₂},
      (k₁, v₁, g₁) ∈ (k, v, g) :: l → (k₂, v₂, g₂) ∈ (k, v, g) :: l → v₁ = v₂ → k₁ = k₂ :=
  fun ha hb heq => by
    rcases List.mem_cons.mp ha with h1 | ha <;> rcases List.mem_cons.mp hb with h2 | hb
    · exact (Prod.mk.inj (h1.trans h2.symm)).1
    · obtain ⟨_, hv1⟩ := Prod.mk.inj h1
      exact (hnew _ _ _ hb (heq.symm.trans (Prod.mk.inj hv1).1)).elim
    · obtain ⟨_, hv2⟩ := Prod.mk.inj h2
      exact (hnew _ _ _ ha (heq.trans (Prod.mk.inj hv2).1)).elim
    · exact hc ha hb heq

/-- Lookup in `icmTable t k` yields membership in `t`. -/
theorem icmTable_mem_of_lookup {t : ICMState Block Block} {k x y : Block}
    (h : (icmTable t k).lookup x = some y) : (k, x, y) ∈ t := by
  have hm := mem_of_lookup_eq_some h
  simp only [icmTable, List.mem_filterMap] at hm
  obtain ⟨⟨k', e⟩, hmem, hif⟩ := hm
  split_ifs at hif with hk
  · subst hk
    cases Option.some.inj hif
    exact hmem

omit [Nonempty K64] [Nonempty MuDig] [Nonempty CheckDig] [DecidableEq F] [DecidableEq K64]
  [DecidableEq EncStmt] [DecidableEq MuDig] [DecidableEq CheckDig] [DecidableEq CMult]
  [DecidableEq IVPre] in
/-- Both forward records of a cached `icmTwoBlock` belong to `t`. -/
theorem icm_mem_of_twoBlockCached {t : ICMState Block Block} {iv s : Block} {tw : ℕ}
    (h : icmTwoBlockCached cfg t iv s tw = true) :
    (s, cfg.ctrBlock iv false tw, (icmTwoBlock cfg t iv s tw).1) ∈ t ∧
    (s, cfg.ctrBlock iv true tw, (icmTwoBlock cfg t iv s tw).2) ∈ t := by
  simp only [icmTwoBlockCached, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨y0, hy0⟩, ⟨y1, hy1⟩⟩ := h
  simp only [icmTwoBlock, hy0, hy1, Option.getD_some]
  exact ⟨icmTable_mem_of_lookup hy0, icmTable_mem_of_lookup hy1⟩

omit [Nonempty K64] [Nonempty MuDig] [Nonempty CheckDig] in
/-- Reflexivity of `StateExtends`. -/
theorem stateExtends_refl (st : StrongSEState cfg) : StateExtends cfg st st :=
  ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

omit [Nonempty K64] [Nonempty MuDig] [Nonempty CheckDig] in
/-- Transitivity of `StateExtends`. -/
theorem stateExtends_trans {s₁ s₂ s₃ : StrongSEState cfg}
    (h12 : StateExtends cfg s₁ s₂) (h23 : StateExtends cfg s₂ s₃) : StateExtends cfg s₁ s₃ :=
  ⟨fun _ h => h23.icmSub _ (h12.icmSub _ h),
    fun _ _ _ h => h23.icmLookup _ _ _ (h12.icmLookup _ _ _ h),
    fun _ _ h => h23.h08Sub _ _ (h12.h08Sub _ _ h),
    fun _ _ h => h23.h04Sub _ _ (h12.h04Sub _ _ h),
    fun _ _ h => h23.h01Sub _ _ (h12.h01Sub _ _ h),
    fun _ _ h => h23.h09Sub _ _ (h12.h09Sub _ _ h),
    fun _ _ h => h23.h10Sub _ _ (h12.h10Sub _ _ h),
    fun _ _ h => h23.h11Sub _ _ (h12.h11Sub _ _ h)⟩

omit [Nonempty K64] [Nonempty MuDig] [Nonempty CheckDig] in
/-- Cached 2-block ICM outputs remain cached and invariant under `StateExtends`. -/
theorem icmTwoBlock_eq_of_extends {s₁ s₂ : StrongSEState cfg}
    (hext : StateExtends cfg s₁ s₂) {iv s : Block} {tw : ℕ}
    (hc : icmTwoBlockCached cfg s₁.icm iv s tw = true) :
    icmTwoBlockCached cfg s₂.icm iv s tw = true ∧
    icmTwoBlock cfg s₂.icm iv s tw = icmTwoBlock cfg s₁.icm iv s tw := by
  simp only [icmTwoBlockCached, Bool.and_eq_true, Option.isSome_iff_exists] at hc ⊢
  obtain ⟨⟨y0, hy0⟩, ⟨y1, hy1⟩⟩ := hc
  have hy0' := hext.icmLookup s _ y0 hy0
  have hy1' := hext.icmLookup s _ y1 hy1
  exact ⟨⟨⟨y0, hy0'⟩, ⟨y1, hy1'⟩⟩, by simp [icmTwoBlock, hy0, hy1, hy0', hy1']⟩

/-- OneTree seed reconstruction below `bound` (or everywhere when `bound = L - 1`) is invariant
under `StateExtends`. -/
theorem reconstructOneTreeSeed_eq_of_extends_lt {s₁ s₂ : StrongSEState cfg}
    (hext : StateExtends cfg s₁ s₂) (iv : Block)
    (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val))
    (openSeeds : Fin cfg.p.tOpen → Block) (bound : ℕ)
    (hc : ∀ u : Fin (2 * cfg.p.totalLeavesL - 1), u.val < bound →
      u ∉ markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta) →
      icmTwoBlockCached cfg s₁.icm iv
        (reconstructOneTreeSeed ((oraclesOfState cfg s₁).expandNode iv)
          (markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta))
          (copathSeedMap cfg.zeroSeed cfg.p iDelta openSeeds) u) u.val = true) :
    ∀ u : Fin (2 * cfg.p.totalLeavesL - 1),
      (u.val ≤ bound ∨ bound = cfg.p.totalLeavesL - 1) →
      u ∉ markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta) →
      reconstructOneTreeSeed ((oraclesOfState cfg s₂).expandNode iv)
        (markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta))
        (copathSeedMap cfg.zeroSeed cfg.p iDelta openSeeds) u =
      reconstructOneTreeSeed ((oraclesOfState cfg s₁).expandNode iv)
        (markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta))
        (copathSeedMap cfg.zeroSeed cfg.p iDelta openSeeds) u := by
  intro u₀
  let M := markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta)
  let c := copathSeedMap cfg.zeroSeed cfg.p iDelta openSeeds
  refine (measure Fin.val).wf.induction
    (C := fun u => (u.val ≤ bound ∨ bound = cfg.p.totalLeavesL - 1) → u ∉ M →
      reconstructOneTreeSeed ((oraclesOfState cfg s₂).expandNode iv) M c u =
      reconstructOneTreeSeed ((oraclesOfState cfg s₁).expandNode iv) M c u) u₀
    fun u ih hbd hunm => ?_
  rw [reconstructOneTreeSeed, reconstructOneTreeSeed]
  by_cases h0 : u.val = 0
  · simp [h0]
  · by_cases hpm : oneTreeParent u ∈ M
    · simp [h0, hpm]
    · have hp_lt : (oneTreeParent u).val < u.val := by
        rw [oneTreeParent_val]
        omega
      have hp_bd : (oneTreeParent u).val < bound := by
        rw [oneTreeParent_val]
        have := u.isLt
        rcases hbd with hle | rfl <;> omega
      have hrec_p := ih (oneTreeParent u) hp_lt (Or.inl (Nat.le_of_lt hp_bd)) hpm
      have hblk := (icmTwoBlock_eq_of_extends cfg hext (hc (oneTreeParent u) hp_bd hpm)).2
      simp only [h0, hpm, ↓reduceIte, hrec_p]
      change (if u.val % 2 == 1 then (icmTwoBlock cfg s₂.icm iv _ _).1
          else (icmTwoBlock cfg s₂.icm iv _ _).2) =
        (if u.val % 2 == 1 then (icmTwoBlock cfg s₁.icm iv _ _).1
          else (icmTwoBlock cfg s₁.icm iv _ _).2)
      rw [hblk]

/-- Reconstructed BAVC leaf seeds are preserved under `StateExtends` once all unmarked internal
tree expansions are cached. -/
theorem bavcLeafSeeds_eq_of_extends {s₁ s₂ : StrongSEState cfg} (hext : StateExtends cfg s₁ s₂)
    (iv : Block) (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val))
    (openSeeds : Fin cfg.p.tOpen → Block)
    (hint : ∀ u : Fin (2 * cfg.p.totalLeavesL - 1), u.val < cfg.p.totalLeavesL - 1 →
      u ∉ markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta) →
      icmTwoBlockCached cfg s₁.icm iv
        (reconstructOneTreeSeed ((oraclesOfState cfg s₁).expandNode iv)
          (markedSet cfg.p.totalLeavesL (challengedLeafSet cfg.p iDelta))
          (copathSeedMap cfg.zeroSeed cfg.p iDelta openSeeds) u) u.val = true) :
    bavcReconstructLeafSeeds cfg.zeroSeed cfg.p ((oraclesOfState cfg s₂).expandNode iv)
        iDelta openSeeds =
      bavcReconstructLeafSeeds cfg.zeroSeed cfg.p ((oraclesOfState cfg s₁).expandNode iv)
        iDelta openSeeds := by
  have hrec := reconstructOneTreeSeed_eq_of_extends_lt cfg hext iv iDelta openSeeds
    (cfg.p.totalLeavesL - 1) hint
  funext i j
  simp only [bavcReconstructLeafSeeds]
  split_ifs with hji
  · rfl
  · exact hrec _ (Or.inr rfl) (posInTreeFin_not_mem_markedSet cfg.p iDelta hji)

/-- Reconstructed BAVC leaf digests are preserved under `StateExtends` once internal and
non-hidden leaf ICM calls are cached. -/
theorem bavcLeafDigests_eq_of_extends {s₁ s₂ : StrongSEState cfg} (hext : StateExtends cfg s₁ s₂)
    (iv : Block) (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val))
    (openHidden : Fin cfg.p.tau → (Block × Block)) (openSeeds : Fin cfg.p.tOpen → Block)
    (hseeds : bavcReconstructLeafSeeds cfg.zeroSeed cfg.p ((oraclesOfState cfg s₂).expandNode iv)
        iDelta openSeeds =
      bavcReconstructLeafSeeds cfg.zeroSeed cfg.p ((oraclesOfState cfg s₁).expandNode iv)
        iDelta openSeeds)
    (hlf : ∀ (i : Fin cfg.p.tau) (j : Fin (2 ^ cfg.p.treeDepth i.val)), j ≠ iDelta i →
      icmTwoBlockCached cfg s₁.icm iv
        (bavcReconstructLeafSeeds cfg.zeroSeed cfg.p ((oraclesOfState cfg s₁).expandNode iv)
          iDelta openSeeds i j) (cfg.p.totalLeavesL - 1 + i.val) = true) :
    bavcReconstructLeafDigests cfg.zeroSeed cfg.p ((oraclesOfState cfg s₂).expandNode iv)
        ((oraclesOfState cfg s₂).leafHash iv) iDelta openHidden openSeeds =
      bavcReconstructLeafDigests cfg.zeroSeed cfg.p ((oraclesOfState cfg s₁).expandNode iv)
        ((oraclesOfState cfg s₁).leafHash iv) iDelta openHidden openSeeds := by
  funext i j
  simp only [bavcReconstructLeafDigests]
  split_ifs with hji
  · rfl
  · rw [congrFun (congrFun hseeds i) j]
    exact (icmTwoBlock_eq_of_extends cfg hext (hlf i j hji)).2

/-- Monotonicity of `VoleVitHPrefixCached` and invariance of `voleVitHH11Query` under
`StateExtends`. -/
theorem prefixCached_mono {s₁ s₂ : StrongSEState cfg}
    (hext : StateExtends cfg s₁ s₂) {x : Stmt} {prf : cfg.Proof}
    {iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val)}
    (hp : VoleVitHPrefixCached cfg s₁ x prf iDelta) :
    VoleVitHPrefixCached cfg s₂ x prf iDelta ∧
    voleVitHH11Query (oraclesOfState cfg s₂) x prf iDelta =
      voleVitHH11Query (oraclesOfState cfg s₁) x prf iDelta := by
  obtain ⟨mu, hmu⟩ := Option.isSome_iff_exists.mp hp.h08
  obtain ⟨iv, hiv⟩ := Option.isSome_iff_exists.mp hp.h04
  obtain ⟨v01, hc01⟩ := Option.isSome_iff_exists.mp hp.h01
  obtain ⟨v09, hc09⟩ := Option.isSome_iff_exists.mp hp.h09
  obtain ⟨v10, hc10⟩ := Option.isSome_iff_exists.mp hp.h10
  have hO08 : (oraclesOfState cfg s₂).h08 (cfg.encodeStmt x) =
      (oraclesOfState cfg s₁).h08 (cfg.encodeStmt x) :=
    (oraclesOfState_h08_eq cfg (hext.h08Sub _ _ hmu)).trans (oraclesOfState_h08_eq cfg hmu).symm
  have hiv2 : s₂.h04.lookup (prf.ivPre, (oraclesOfState cfg s₂).h08 (cfg.encodeStmt x)) =
      some iv := hO08 ▸ hext.h04Sub _ _ hiv
  have hO04_1 : (oraclesOfState cfg s₁).h04
      (prf.ivPre, (oraclesOfState cfg s₁).h08 (cfg.encodeStmt x)) = iv :=
    oraclesOfState_h04_eq cfg hiv
  have hO04_2 : (oraclesOfState cfg s₂).h04
      (prf.ivPre, (oraclesOfState cfg s₂).h08 (cfg.encodeStmt x)) = iv :=
    oraclesOfState_h04_eq cfg hiv2
  have hrec := reconstructOneTreeSeed_eq_of_extends_lt cfg hext iv iDelta prf.openSeeds
    (cfg.p.totalLeavesL - 1) (by simpa [hO04_1] using hp.hint)
  have hseeds := bavcLeafSeeds_eq_of_extends cfg hext iv iDelta prf.openSeeds
    (by simpa [hO04_1] using hp.hint)
  have hdigs := bavcLeafDigests_eq_of_extends cfg hext iv iDelta prf.openHidden prf.openSeeds
    hseeds (by simpa [hO04_1] using hp.hlf)
  have hc01_iv : s₁.h01.lookup (bavcReconstructLeafDigests cfg.zeroSeed cfg.p
      ((oraclesOfState cfg s₁).expandNode iv) ((oraclesOfState cfg s₁).leafHash iv)
      iDelta prf.openHidden prf.openSeeds) = some v01 := by
    simpa [hO04_1] using hc01
  have hc01' : s₂.h01.lookup (bavcReconstructLeafDigests cfg.zeroSeed cfg.p
      ((oraclesOfState cfg s₂).expandNode
        ((oraclesOfState cfg s₂).h04 (prf.ivPre, (oraclesOfState cfg s₂).h08 (cfg.encodeStmt x))))
      ((oraclesOfState cfg s₂).leafHash
        ((oraclesOfState cfg s₂).h04 (prf.ivPre, (oraclesOfState cfg s₂).h08 (cfg.encodeStmt x))))
      iDelta prf.openHidden prf.openSeeds) = some v01 := by
    rw [hO04_2, hdigs]
    exact hext.h01Sub _ _ hc01_iv
  have hq09 : voleVitHH09Query (oraclesOfState cfg s₂) x prf iDelta =
      voleVitHH09Query (oraclesOfState cfg s₁) x prf iDelta := by
    unfold voleVitHH09Query
    dsimp only
    simp only [oraclesOfState_encodeStmt, oraclesOfState_zeroSeed]
    rw [hO04_2, hO04_1, hO08, hdigs]
    congr 1
    exact (oraclesOfState_h01_eq cfg (hext.h01Sub _ _ hc01_iv)).trans
      (oraclesOfState_h01_eq cfg hc01_iv).symm
  have hq10 : voleVitHH10Query (oraclesOfState cfg s₂) x prf iDelta =
      voleVitHH10Query (oraclesOfState cfg s₁) x prf iDelta := by
    unfold voleVitHH10Query
    dsimp only
    simp only [oraclesOfState_encodeStmt, oraclesOfState_zeroSeed]
    rw [hO04_2, hO04_1, hseeds, hq09,
      (oraclesOfState_h09_eq cfg (hext.h09Sub _ _ hc09)).trans
        (oraclesOfState_h09_eq cfg hc09).symm]
    rfl
  have hq11 : voleVitHH11Query (oraclesOfState cfg s₂) x prf iDelta =
      voleVitHH11Query (oraclesOfState cfg s₁) x prf iDelta := by
    unfold voleVitHH11Query
    dsimp only
    simp only [oraclesOfState_encodeStmt, oraclesOfState_zeroSeed]
    rw [hO04_2, hO04_1, hseeds, hq10,
      (oraclesOfState_h10_eq cfg (hext.h10Sub _ _ hc10)).trans
        (oraclesOfState_h10_eq cfg hc10).symm]
    rfl
  refine ⟨⟨by simp [hext.h08Sub _ _ hmu], by simp [hiv2], fun u hult hunm => ?_,
      fun i j hji => ?_, by simp [hc01'], by simp [hq09, hext.h09Sub _ _ hc09],
      by simp [hq10, hext.h10Sub _ _ hc10]⟩, hq11⟩
  · dsimp only
    rw [hO04_2, hrec u (Or.inr rfl) hunm]
    exact (icmTwoBlock_eq_of_extends cfg hext (by simpa [hO04_1] using hp.hint u hult hunm)).1
  · dsimp only
    rw [hO04_2, congrFun (congrFun hseeds i) j]
    exact (icmTwoBlock_eq_of_extends cfg hext (by simpa [hO04_1] using hp.hlf i j hji)).1

/-- Monotonicity of `voleVitHTranscriptVerify` under `StateExtends`. -/
theorem transcriptVerify_mono {s₁ s₂ : StrongSEState cfg}
    (hext : StateExtends cfg s₁ s₂) {x : Stmt} {prf : cfg.Proof}
    (hv : voleVitHTranscriptVerify cfg s₁ x prf) :
    voleVitHTranscriptVerify cfg s₂ x prf ∧
    ∀ iDelta, decodeAllChallenge cfg.p.chal prf.delta = some iDelta →
      voleVitHH11Query (oraclesOfState cfg s₂) x prf iDelta =
      voleVitHH11Query (oraclesOfState cfg s₁) x prf iDelta := by
  obtain ⟨hdet, iDelta, hdec, hpref, hh11⟩ := hv
  obtain ⟨hpref₂, hq11⟩ := prefixCached_mono cfg hext hpref
  obtain ⟨v11, hc11⟩ := Option.isSome_iff_exists.mp hh11
  have hc11' : s₂.h11.lookup (voleVitHH11Query (oraclesOfState cfg s₂) x prf iDelta) = some v11 :=
    hq11 ▸ hext.h11Sub _ _ hc11
  have hdet₂ : voleVitHVerifyDet (oraclesOfState cfg s₂) x prf = true := by
    unfold voleVitHVerifyDet at hdet ⊢
    simp only [hdec, Bool.and_eq_true, decide_eq_true_eq] at hdet ⊢
    refine ⟨hdet.1, ?_⟩
    have hO11_2 := oraclesOfState_h11_eq cfg (hext.h11Sub _ _ hc11)
    have hO11_1 := oraclesOfState_h11_eq cfg hc11
    rw [hq11, hO11_2, ← hO11_1]
    exact hdet.2
  refine ⟨⟨hdet₂, iDelta, hdec, hpref₂, by simp [hc11']⟩, fun iD hiD => ?_⟩
  cases Option.some.inj (hdec.symm.trans hiD)
  exact hq11

/-- Preservation of `simRecsOk` under `StateExtends` when `simRecs` is unchanged. -/
theorem simRecsOk_of_extends {st st' : StrongSEState cfg} (hg : StrongSEGoodState cfg st)
    (hext : StateExtends cfg st st') (hsim : st'.simRecs = st.simRecs) :
    ∀ r ∈ st'.simRecs, voleVitHTranscriptVerify cfg st' r.1 r.2 ∧
      ∃ iDelta, decodeAllChallenge cfg.p.chal r.2.delta = some iDelta ∧
        st'.h11.lookup (voleVitHH11Query (oraclesOfState cfg st') r.1 r.2 iDelta) =
          some (r.2.delta, true, true) := by
  intro r hr
  rw [hsim] at hr
  obtain ⟨hv, iD, hdec, hlk⟩ := hg.simRecsOk r hr
  obtain ⟨hv', hq11⟩ := transcriptVerify_mono cfg hext hv
  exact ⟨hv', iD, hdec, by
    rw [hq11 iD hdec]
    exact hext.h11Sub _ _ hlk⟩

/-- Preservation of `progComesFromSim` under `StateExtends` when `h11` and `simRecs` are unchanged.
-/
theorem progComesFromSim_of_extends {st st' : StrongSEState cfg}
    (hg : StrongSEGoodState cfg st) (hext : StateExtends cfg st st')
    (hh11 : st'.h11 = st.h11) (hsim : st'.simRecs = st.simRecs) :
    ∀ {q11 delta isProg hasC2}, (q11, delta, isProg, hasC2) ∈ st'.h11 → isProg = true →
      ∃ r ∈ st'.simRecs, ∃ iDelta, decodeAllChallenge cfg.p.chal r.2.delta = some iDelta ∧
        voleVitHH11Query (oraclesOfState cfg st') r.1 r.2 iDelta = q11 := by
  intro q11 delta isProg hasC2 he11 hp
  rw [hh11] at he11
  rw [hsim]
  obtain ⟨r, hr, iD, hdec, hq11⟩ := hg.progComesFromSim he11 hp
  exact ⟨r, hr, iD, hdec,
    ((transcriptVerify_mono cfg hext (hg.simRecsOk r hr).1).2 iD hdec).trans hq11⟩

/-- The empty state satisfies `StrongSEGoodState`. -/
theorem strongSEGoodState_empty : StrongSEGoodState cfg (StrongSEState.empty cfg) where
  icmInv := icmStateInv_nil
  nodup08 := List.nodup_nil
  nodup04 := List.nodup_nil
  nodup01 := List.nodup_nil
  nodup09 := List.nodup_nil
  nodup10 := List.nodup_nil
  nodup11 := List.nodup_nil
  coll08 _ _ h := by cases h
  coll01 h := by cases h
  coll09 h := by cases h
  coll10 h := by cases h
  fwdUnique h := by cases h
  leafFrozen h := by cases h
  snapSub h := by cases h
  simRecsOk _ h := by cases h
  progComesFromSim h := by cases h
  h09PreOk h := by cases h
  h10PreOk h := by cases h
  h11UnprogOk h := by cases h

/-- Specification of `lookupH09Pre` on any `StrongSEGoodState`. -/
theorem lookupH09Pre_spec (st : StrongSEState cfg) (hg : StrongSEGoodState cfg st)
    (q : cfg.H09In) :
    match lookupH09Pre cfg st q with
    | none =>
      (∀ x : Stmt, (cfg.encodeStmt x, q.mu) ∉ st.h08) ∨
      (∀ digs snapIcm, (digs, q.check, snapIcm) ∉ st.h01) ∨
      (∀ iv digs snapIcm, ((q.ivPre, q.mu), iv) ∈ st.h04 →
        (digs, q.check, snapIcm) ∈ st.h01 →
        ∀ (i : Fin cfg.p.tau) (j : Fin (2 ^ cfg.p.treeDepth i.val)) (k : Block),
          (k, cfg.ctrBlock iv false (cfg.p.totalLeavesL - 1 + i.val), (digs i j).1) ∉ st.icm)
    | some (x, iv, digs, snapIcm) =>
      (cfg.encodeStmt x, q.mu) ∈ st.h08 ∧ ((q.ivPre, q.mu), iv) ∈ st.h04 ∧
      (digs, q.check, snapIcm) ∈ st.h01 := by
  unfold lookupH09Pre
  cases h08 : st.h08.find? (fun e => decide (e.2 = q.mu)) with
  | none => exact Or.inl fun x hx => (List.find?_eq_none.mp h08 _ hx) (by simp)
  | some e08 =>
    rcases e08 with ⟨enc, mu'⟩
    have hm08 := List.mem_of_find?_eq_some h08
    have hmu' : mu' = q.mu := by simpa using List.find?_some h08
    subst hmu'
    cases h04 : st.h04.lookup (q.ivPre, q.mu) with
    | none =>
      refine Or.inr (Or.inr fun iv _ _ hm04 => ?_)
      have hs := lookup_eq_some_of_nodup hg.nodup04 hm04
      rw [h04] at hs
      cases hs
    | some iv =>
      cases h01 : st.h01.find? (fun (_, chk, _) => decide (chk = q.check)) with
      | none => exact Or.inr (Or.inl fun d snap hm => (List.find?_eq_none.mp h01 _ hm) (by simp))
      | some e01 =>
        rcases e01 with ⟨digs, chk', snapIcm⟩
        have hm01 := List.mem_of_find?_eq_some h01
        have hchk' : chk' = q.check := by simpa using List.find?_some h01
        subst hchk'
        dsimp only
        by_cases hex : ∃ x : Stmt, cfg.encodeStmt x = enc
        · obtain ⟨x, rfl⟩ := hex
          rw [cfg.encodeStmt_inj.extend_apply]
          exact ⟨hm08, mem_of_lookup_eq_some h04, hm01⟩
        · rw [Function.extend_apply' _ _ _ hex]
          exact Or.inl fun x hx => hex ⟨x, hg.coll08 _ _ hx hm08 rfl⟩

/-! #### 2.2 Deterministic Soundness on `StrongSEGoodState` -/

omit [Nonempty K64] [Nonempty MuDig] [Nonempty CheckDig] [DecidableEq F] [DecidableEq K64]
  [DecidableEq Block] [DecidableEq EncStmt] [DecidableEq MuDig] [DecidableEq CheckDig]
  [DecidableEq CMult] [DecidableEq IVPre] in
private theorem exists_nonHidden_leaf_of_hnDelta
    (iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val)) :
    ∃ (i : Fin cfg.p.tau) (j : Fin (2 ^ cfg.p.treeDepth i.val)), j ≠ iDelta i := by
  have hsum : 1 ≤ ∑ i : Fin cfg.p.tau, cfg.p.treeDepth i.val := by
    rw [sum_treeDepth_eq_nDelta]
    exact cfg.hnDelta
  have hex : ∃ i : Fin cfg.p.tau, 1 ≤ cfg.p.treeDepth i.val := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin cfg.p.tau, cfg.p.treeDepth i.val = 0 :=
      Finset.sum_eq_zero fun i _ => Nat.lt_one_iff.mp (hall i)
    omega
  obtain ⟨i, hi⟩ := hex
  have h2 : 2 ≤ 2 ^ cfg.p.treeDepth i.val :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  by_cases h0 : (iDelta i).val = 0
  · refine ⟨i, ⟨1, by omega⟩, fun heq => ?_⟩
    have hv := congrArg Fin.val heq
    simp only at hv
    omega
  · refine ⟨i, ⟨0, by omega⟩, fun heq => ?_⟩
    have hv := congrArg Fin.val heq
    simp only at hv
    omega

/-- Key extraction from an `H_01` ICM snapshot agrees with any forward leaf pair in `st.icm`. -/
theorem extractKey_snap_eq_of_good {st : StrongSEState cfg} (hg : StrongSEGoodState cfg st)
    {digs : BAVCLeafTable cfg.p (Block × Block)} {chk : CheckDig} {snapIcm : ICMState Block Block}
    (he01 : (digs, chk, snapIcm) ∈ st.h01) {p04 : IVPre × MuDig} {iv : Block}
    (he04 : (p04, iv) ∈ st.h04) {i : Fin cfg.p.tau} {j : Fin (2 ^ cfg.p.treeDepth i.val)}
    {s : Block}
    (h0 : (s, cfg.ctrBlock iv false (cfg.p.totalLeavesL - 1 + i.val), (digs i j).1) ∈ st.icm)
    (h1 : (s, cfg.ctrBlock iv true (cfg.p.totalLeavesL - 1 + i.val), (digs i j).2) ∈ st.icm) :
    extractKeyFromICMTrace snapIcm
      (cfg.ctrBlock iv false (cfg.p.totalLeavesL - 1 + i.val))
      (cfg.ctrBlock iv true (cfg.p.totalLeavesL - 1 + i.val)) (digs i j) = some s := by
  have h0' := (hg.leafFrozen he01 he04 i j s).1 h0
  have h1' := (hg.leafFrozen he01 he04 i j s).2 h1
  unfold extractKeyFromICMTrace
  generalize hp : List.find? _ snapIcm = opt
  cases opt with
  | none => exact False.elim ((List.find?_eq_none.mp hp _ h0') (by simpa using h1'))
  | some p =>
    obtain ⟨k, e⟩ := p
    have hh := List.find?_some hp
    simp only [decide_eq_true_eq] at hh
    obtain ⟨rfl, _⟩ := hh
    have hctr : isCtrInput cfg st (cfg.ctrBlock iv false (cfg.p.totalLeavesL - 1 + i.val)) :=
      ⟨(p04, iv), he04, false, ⟨cfg.p.totalLeavesL - 1 + i.val, by omega⟩, rfl⟩
    have hk := (hg.fwdUnique (hg.snapSub he01 _ (List.mem_of_find?_eq_some hp)) h0 hctr hctr).1
    simp [hk]

/-- On `StrongSEGoodState`, matching `H_11` queries for two cached verifying transcripts force
exact equality `(x₁, prf₁) = (x₂, prf₂)`. -/
theorem eq_of_h11_match_on_good {st : StrongSEState cfg} (hg : StrongSEGoodState cfg st)
    {x₁ x₂ : Stmt} {prf₁ prf₂ : cfg.Proof}
    {i₁ i₂ : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val)}
    (hdec₁ : decodeAllChallenge cfg.p.chal prf₁.delta = some i₁)
    (hdec₂ : decodeAllChallenge cfg.p.chal prf₂.delta = some i₂)
    (hv₁ : voleVitHTranscriptVerify cfg st x₁ prf₁)
    (hv₂ : voleVitHTranscriptVerify cfg st x₂ prf₂)
    (hq11 : voleVitHH11Query (oraclesOfState cfg st) x₁ prf₁ i₁ =
            voleVitHH11Query (oraclesOfState cfg st) x₂ prf₂ i₂) :
    x₁ = x₂ ∧ prf₁ = prf₂ := by
  let O := oraclesOfState cfg st
  rcases voleVitH_h11_match_eq_or_collision O cfg.encodeStmt_inj hdec₁ hdec₂ hv₁.1 hv₂.1 hq11 with
    heq | hcol
  · exact heq
  · exfalso
    obtain ⟨_, i₁', hd₁', hp₁, _⟩ := hv₁
    obtain ⟨_, i₂', hd₂', hp₂, _⟩ := hv₂
    cases Option.some.inj (hdec₁.symm.trans hd₁')
    cases Option.some.inj (hdec₂.symm.trans hd₂')
    obtain ⟨mu₁, hmu₁⟩ := Option.isSome_iff_exists.mp hp₁.h08
    obtain ⟨mu₂, hmu₂⟩ := Option.isSome_iff_exists.mp hp₂.h08
    obtain ⟨iv₁, hiv₁⟩ := Option.isSome_iff_exists.mp hp₁.h04
    obtain ⟨iv₂, hiv₂⟩ := Option.isSome_iff_exists.mp hp₂.h04
    obtain ⟨⟨c01₁, s01₁⟩, hc01₁⟩ := Option.isSome_iff_exists.mp hp₁.h01
    obtain ⟨⟨c01₂, s01₂⟩, hc01₂⟩ := Option.isSome_iff_exists.mp hp₂.h01
    obtain ⟨⟨c09₁, p09₁⟩, hc09₁⟩ := Option.isSome_iff_exists.mp hp₁.h09
    obtain ⟨⟨c09₂, p09₂⟩, hc09₂⟩ := Option.isSome_iff_exists.mp hp₂.h09
    obtain ⟨⟨c10₁, p10₁⟩, hc10₁⟩ := Option.isSome_iff_exists.mp hp₁.h10
    obtain ⟨⟨c10₂, p10₂⟩, hc10₂⟩ := Option.isSome_iff_exists.mp hp₂.h10
    have hO08₁ := oraclesOfState_h08_eq cfg hmu₁
    have hO08₂ := oraclesOfState_h08_eq cfg hmu₂
    have hO04₁ := oraclesOfState_h04_eq cfg (hO08₁ ▸ hiv₁)
    have hO04₂ := oraclesOfState_h04_eq cfg (hO08₂ ▸ hiv₂)
    rcases hcol with ⟨hne, heq⟩ | ⟨hne, heq⟩ | ⟨hne, heq⟩ | ⟨hne, heq⟩ |
        ⟨hiv, hi, u, hult, hunm, hsne, hsexp⟩ | ⟨hiv, hi, i, j, hji, hsne, hslf⟩
    · exact hne (hg.coll10 (mem_of_lookup_eq_some hc10₁) (mem_of_lookup_eq_some hc10₂)
        ((oraclesOfState_h10_eq cfg hc10₁).symm.trans
          (heq.trans (oraclesOfState_h10_eq cfg hc10₂))))
    · exact hne (hg.coll09 (mem_of_lookup_eq_some hc09₁) (mem_of_lookup_eq_some hc09₂)
        ((oraclesOfState_h09_eq cfg hc09₁).symm.trans
          (heq.trans (oraclesOfState_h09_eq cfg hc09₂))))
    · exact hne (hg.coll08 _ _ (mem_of_lookup_eq_some hmu₁) (mem_of_lookup_eq_some hmu₂)
        (hO08₁.symm.trans (heq.trans hO08₂)))
    · exact hne (hg.coll01 (mem_of_lookup_eq_some hc01₁) (mem_of_lookup_eq_some hc01₂)
        ((oraclesOfState_h01_eq cfg hc01₁).symm.trans
          (heq.trans (oraclesOfState_h01_eq cfg hc01₂))))
    · subst hi
      have hm₁ := (icm_mem_of_twoBlockCached cfg (hp₁.hint u hult hunm)).1
      have hm₂ := (icm_mem_of_twoBlockCached cfg (hp₂.hint u hult hunm)).1
      have hctr : isCtrInput cfg st (cfg.ctrBlock iv₁ false u.val) :=
        ⟨_, mem_of_lookup_eq_some hiv₁, false, ⟨u.val, by omega⟩, rfl⟩
      have hiv_eq : iv₁ = iv₂ := by
        simpa [O, oraclesOfState_encodeStmt, hO08₁, hO08₂, hO04₁, hO04₂] using hiv
      have hy := congrArg Prod.fst hsexp
      simp only [O, oraclesOfState_encodeStmt, oraclesOfState_zeroSeed, oraclesOfState_expandNode,
        hO08₁, hO08₂, hO04₁, hO04₂] at hy hm₁ hm₂ hsne
      rw [← hiv_eq] at hm₂
      rw [← hy] at hm₂
      exact hsne (hg.fwdUnique hm₁ hm₂ hctr hctr).1
    · subst hi
      have hm₁ := (icm_mem_of_twoBlockCached cfg (hp₁.hlf i j hji)).1
      have hm₂ := (icm_mem_of_twoBlockCached cfg (hp₂.hlf i j hji)).1
      have hctr : isCtrInput cfg st (cfg.ctrBlock iv₁ false (cfg.p.totalLeavesL - 1 + i.val)) :=
        ⟨_, mem_of_lookup_eq_some hiv₁, false, ⟨cfg.p.totalLeavesL - 1 + i.val, by omega⟩, rfl⟩
      have hiv_eq : iv₁ = iv₂ := by
        simpa [O, oraclesOfState_encodeStmt, hO08₁, hO08₂, hO04₁, hO04₂] using hiv
      have hy := congrArg Prod.fst hslf
      simp only [O, oraclesOfState_encodeStmt, oraclesOfState_zeroSeed, oraclesOfState_leafHash,
        hO08₁, hO08₂, hO04₁, hO04₂] at hy hm₁ hm₂ hsne
      rw [← hiv_eq] at hm₂
      rw [← hy] at hm₂
      exact hsne (hg.fwdUnique hm₁ hm₂ hctr hctr).1

omit [Nonempty K64] [Nonempty MuDig] [Nonempty CheckDig] [DecidableEq K64] [DecidableEq EncStmt]
  [DecidableEq MuDig] [DecidableEq CheckDig] [DecidableEq CMult] [DecidableEq IVPre] in
/-- Unpacking `accKosLineOpt = some line`: gives two distinct-challenge openings and interpolation
on all accepted openings. -/
theorem accKosLineOpt_spec {iv : Block} {digs : BAVCLeafTable cfg.p (Block × Block)}
    {snapIcm : ICMState Block Block} {q09 : cfg.H09In} {q10 : cfg.H10In}
    {line : KOSLine (Fin (cfg.n + (cfg.D - 1)) → F)}
    (h : accKosLineOpt cfg iv digs snapIcm q09 q10 = some line) :
    ∃ op₀ ∈ accKosOpenings cfg iv digs snapIcm q09 q10,
      ∃ op₁ ∈ accKosOpenings cfg iv digs snapIcm q09 q10,
        op₀.chal ≠ op₁.chal ∧
        ∀ op ∈ accKosOpenings cfg iv digs snapIcm q09 q10, line.eval op.chal = op.resp := by
  unfold accKosLineOpt at h
  dsimp only at h
  split_ifs at h with hex
  · cases Option.some.inj h
    have h₁ := Classical.choose_spec hex
    have h₂ := Classical.choose_spec h₁.2
    exact ⟨_, h₁.1, _, h₂.1, h₂.2.1, (Classical.choose_spec h₂.2.2).1⟩

/-- Leaf-table extraction from `st.icm` agrees with extraction from the `H_01` snapshot `snapIcm`.
-/
theorem icmExtractLeafTable_snap_eq {st : StrongSEState cfg} (hg : StrongSEGoodState cfg st)
    {iv : Block} {digs : BAVCLeafTable cfg.p (Block × Block)} {chk : CheckDig}
    {snapIcm : ICMState Block Block} {e04 : (IVPre × MuDig) × Block}
    (he04 : e04 ∈ st.h04) (hiv : e04.2 = iv) (he01 : (digs, chk, snapIcm) ∈ st.h01) :
    icmExtractLeafTable cfg st.icm iv digs = icmExtractLeafTable cfg snapIcm iv digs := by
  subst hiv
  funext i j
  simp only [icmExtractLeafTable]
  congr 1
  cases hex : extractKeyFromICMTrace st.icm
      (cfg.ctrBlock e04.2 false (cfg.p.totalLeavesL - 1 + i.val))
      (cfg.ctrBlock e04.2 true (cfg.p.totalLeavesL - 1 + i.val)) (digs i j) with
  | none =>
    symm
    unfold extractKeyFromICMTrace at hex ⊢
    rw [Option.map_eq_none_iff, List.find?_eq_none] at hex ⊢
    intro ⟨k, e⟩ hk
    simp only [decide_eq_true_eq]
    rintro ⟨he0, h1⟩
    exact hex (k, e) (hg.snapSub he01 _ hk) (by simp [he0, hg.snapSub he01 _ h1])
  | some k =>
    unfold extractKeyFromICMTrace at hex
    obtain ⟨⟨k', e'⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp hex
    have hspec := List.find?_some hfind
    simp only [decide_eq_true_eq] at hspec
    obtain ⟨rfl, h1m⟩ := hspec
    exact (extractKey_snap_eq_of_good cfg hg he01 he04
      (List.mem_of_find?_eq_some hfind) h1m).symm

/-- On `StrongSEGoodState`, the current proof's reconstructed opening belongs to `accKosOpenings`
at the `H_01` ICM snapshot. -/
theorem accKosOpening_of_good {st : StrongSEState cfg} (hg : StrongSEGoodState cfg st)
    {x : Stmt} {prf : cfg.Proof} {iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val)}
    {mu : MuDig} {iv : Block} {chk : CheckDig} {snapIcm : ICMState Block Block}
    {chal1 : VithKosKey F K64} {digs : BAVCLeafTable cfg.p (Block × Block)}
    (hdec : decodeAllChallenge cfg.p.chal prf.delta = some iDelta)
    (hO08 : (oraclesOfState cfg st).h08 (cfg.encodeStmt x) = mu)
    (hO04 : (oraclesOfState cfg st).h04 (prf.ivPre, mu) = iv)
    (hO09 : (oraclesOfState cfg st).h09
      (voleVitHH09Query (oraclesOfState cfg st) x prf iDelta) = chal1)
    (hdigs : digs = bavcReconstructLeafDigests cfg.zeroSeed cfg.p
      ((oraclesOfState cfg st).expandNode iv) ((oraclesOfState cfg st).leafHash iv)
      iDelta prf.openHidden prf.openSeeds)
    (he04 : ((prf.ivPre, mu), iv) ∈ st.h04) (he01 : (digs, chk, snapIcm) ∈ st.h01)
    (hlf : ∀ (i : Fin cfg.p.tau) (j : Fin (2 ^ cfg.p.treeDepth i.val)), j ≠ iDelta i →
      icmTwoBlockCached cfg st.icm iv
        (bavcReconstructLeafSeeds cfg.zeroSeed cfg.p ((oraclesOfState cfg st).expandNode iv)
          iDelta prf.openSeeds i j) (cfg.p.totalLeavesL - 1 + i.val) = true) :
    let O := oraclesOfState cfg st
    let rows := icmExtractLeafTable cfg snapIcm iv digs
    (∀ i j, j ≠ iDelta i →
      bavcReconstructLeafSeeds cfg.zeroSeed cfg.p (O.expandNode iv) iDelta prf.openSeeds i j =
        rows i j) ∧
    (⟨vithChalField cfg.p cfg.W iDelta,
      vithJoinVec (vithReconstructQWit cfg.p cfg.W cfg.expandWit rows prf.corrections iDelta)
        (cfg.reconstructQMask iv rows prf.cmult iDelta),
      cfg.reconstructQTag iv rows prf.cmult iDelta⟩ : VithKosOpening F (cfg.n + (cfg.D - 1))) ∈
      accKosOpenings cfg iv digs snapIcm (voleVitHH09Query O x prf iDelta)
        (voleVitHH10Query O x prf iDelta) := by
  intro O rows
  have hnonhid : ∀ (i : Fin cfg.p.tau) (j : Fin (2 ^ cfg.p.treeDepth i.val)), j ≠ iDelta i →
      extractKeyFromICMTrace snapIcm
        (cfg.ctrBlock iv false (cfg.p.totalLeavesL - 1 + i.val))
        (cfg.ctrBlock iv true (cfg.p.totalLeavesL - 1 + i.val)) (digs i j) =
      some (bavcReconstructLeafSeeds cfg.zeroSeed cfg.p (O.expandNode iv)
        iDelta prf.openSeeds i j) := fun i j hji => by
    have hm := icm_mem_of_twoBlockCached cfg (hlf i j hji)
    have hcell : digs i j = icmTwoBlock cfg st.icm iv
        (bavcReconstructLeafSeeds cfg.zeroSeed cfg.p (O.expandNode iv) iDelta prf.openSeeds i j)
        (cfg.p.totalLeavesL - 1 + i.val) := by
      simp [hdigs, bavcReconstructLeafDigests, hji, O, oraclesOfState]
    exact extractKey_snap_eq_of_good cfg hg he01 he04
      (by simpa [hcell] using hm.1) (by simpa [hcell] using hm.2)
  have hagree : ∀ i j, j ≠ iDelta i →
      bavcReconstructLeafSeeds cfg.zeroSeed cfg.p (O.expandNode iv) iDelta prf.openSeeds i j =
        rows i j := fun i j hji => by simp [rows, icmExtractLeafTable, hnonhid i j hji]
  refine ⟨hagree, ?_⟩
  have hgrind : grindingAccepted cfg.p.chal prf.delta = true := by
    simpa only [hdec, Option.isSome_some] using
      (decodeAllChallenge_isSome_iff cfg.p.chal prf.delta).symm
  let bCur := grindingAcceptedEquiv cfg.p.chal ⟨prf.delta, hgrind⟩
  have hdec_bCur : decodeNonGrinding cfg.p bCur = iDelta :=
    decodeNonGrinding_grindingAcceptedEquiv cfg.p prf.delta hgrind iDelta hdec
  simp only [accKosOpenings, List.mem_filter, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp only [vithKosOpenings, List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
      true_and]
    refine ⟨bCur, ?_, by simp [hdec_bCur, rows, voleVitHH09Query]⟩
    simp only [hdec_bCur, icmAllNonHiddenPresent, decide_eq_true_eq]
    intro i j hji
    simp [hnonhid i j hji]
  · have hqw_eq : vithReconstructQWit cfg.p cfg.W cfg.expandWit
        (bavcReconstructLeafSeeds cfg.zeroSeed cfg.p (O.expandNode iv) iDelta prf.openSeeds)
        prf.corrections iDelta =
        vithReconstructQWit cfg.p cfg.W cfg.expandWit rows prf.corrections iDelta :=
      funext fun j => congrArg cfg.W (funext fun i => funext fun lvl => by
        rw [vithVerifierTreeRows_congr cfg.p cfg.expandWit iDelta hagree i])
    have hqm_eq := cfg.reconstructQMask_congr iv _ rows prf.cmult iDelta hagree
    have hqt_eq := cfg.reconstructQTag_congr iv _ rows prf.cmult iDelta hagree
    have h2F : ∀ v : Fin 4 → F, v + v = 0 := fun v => funext fun _ => CharTwo.add_self_eq_zero _
    have hhq : (voleVitHH10Query O x prf iDelta).hq =
        cfg.reconstructQTag iv rows prf.cmult iDelta +
          vithKosHashLinear cfg.emb64 chal1 (cfg.n + (cfg.D - 1))
            (vithJoinVec (vithReconstructQWit cfg.p cfg.W cfg.expandWit rows prf.corrections iDelta)
              (cfg.reconstructQMask iv rows prf.cmult iDelta)) +
          vithChalField cfg.p cfg.W iDelta • prf.voleCheck := by
      unfold voleVitHH10Query
      dsimp only [O] at hqw_eq hqm_eq hqt_eq ⊢
      rw [oraclesOfState_encodeStmt, oraclesOfState_zeroSeed, hO08, hO04, hO09]
      change cfg.kosTag chal1 iv prf.delta _ prf.corrections prf.cmult prf.voleCheck = _
      simp only [VoleVitHStrongSEConfig.kosTag, hdec, hqw_eq, hqm_eq, hqt_eq]
    rw [hhq]
    have hch1 : (voleVitHH10Query O x prf iDelta).chal1 = chal1 := by
      unfold voleVitHH10Query
      dsimp only [O]
      exact hO09
    have hvchk : (voleVitHH10Query O x prf iDelta).voleCheck = prf.voleCheck := rfl
    rw [hch1, hvchk]
    calc cfg.reconstructQTag iv rows prf.cmult iDelta +
          vithKosHashLinear cfg.emb64 chal1 (cfg.n + (cfg.D - 1)) _
        = (cfg.reconstructQTag iv rows prf.cmult iDelta +
            vithKosHashLinear cfg.emb64 chal1 (cfg.n + (cfg.D - 1)) _) +
            (vithChalField cfg.p cfg.W iDelta • prf.voleCheck +
             vithChalField cfg.p cfg.W iDelta • prf.voleCheck) := by rw [h2F, add_zero]
      _ = _ := by abel

/-- Witness extraction succeeds whenever the unique KOS line has zero constraint error
`lineErrorVec = 0` under `HasBitnessConstraints`. -/
theorem extractWitness_of_kosLine_zero {st : StrongSEState cfg}
    (hg : StrongSEGoodState cfg st) {x : Stmt} {prf : cfg.Proof}
    {iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val)}
    {mu : MuDig} {iv : Block} {chk : CheckDig} {snapIcm : ICMState Block Block}
    {digs : BAVCLeafTable cfg.p (Block × Block)}
    (hdec : decodeAllChallenge cfg.p.chal prf.delta = some iDelta)
    (hO08 : (oraclesOfState cfg st).h08 (cfg.encodeStmt x) = mu)
    (hO04 : (oraclesOfState cfg st).h04 (prf.ivPre, mu) = iv)
    (hdigs : digs = bavcReconstructLeafDigests cfg.zeroSeed cfg.p
      ((oraclesOfState cfg st).expandNode iv) ((oraclesOfState cfg st).leafHash iv)
      iDelta prf.openHidden prf.openSeeds)
    (he04 : ((prf.ivPre, mu), iv) ∈ st.h04) (he01 : (digs, chk, snapIcm) ∈ st.h01)
    {line : KOSLine (Fin (cfg.n + (cfg.D - 1)) → F)}
    (hlineOpt : accKosLineOpt cfg iv digs snapIcm
      (voleVitHH09Query (oraclesOfState cfg st) x prf iDelta)
      (voleVitHH10Query (oraclesOfState cfg st) x prf iDelta) = some line)
    (herr0 : lineErrorVec cfg x prf.witCorr line = 0) :
    ∃ w, extractWitnessStrongSE cfg st x prf = some w ∧ cfg.rel x w := by
  let O := oraclesOfState cfg st
  let rows := icmExtractLeafTable cfg snapIcm iv digs
  obtain ⟨op₀, hop₀, op₁, hop₁, hne_ch, hline_eval⟩ := accKosLineOpt_spec cfg hlineOpt
  have hop_dec (op : VithKosOpening F (cfg.n + (cfg.D - 1)))
      (hop : op ∈ accKosOpenings cfg iv digs snapIcm
        (voleVitHH09Query O x prf iDelta) (voleVitHH10Query O x prf iDelta)) :
      ∃ iD : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val),
        op.chal = vithChalField cfg.p cfg.W iD ∧
        ∀ j : Fin cfg.n, op.resp (Fin.castAdd (cfg.D - 1) j) =
          vithReconstructQWit cfg.p cfg.W cfg.expandWit rows prf.corrections iD j := by
    have hmem := (List.mem_filter.mp hop).1
    simp only [vithKosOpenings, List.mem_map, List.mem_filter] at hmem
    obtain ⟨b, _, rfl⟩ := hmem
    exact ⟨decodeNonGrinding cfg.p b, rfl, fun j => vithJoinVec_castAdd _ _ j⟩
  obtain ⟨iD₀, hch₀, hr₀⟩ := hop_dec op₀ hop₀
  obtain ⟨iD₁, hch₁, hr₁⟩ := hop_dec op₁ hop₁
  have hne_bits : vithChalBits cfg.p iD₀ ≠ vithChalBits cfg.p iD₁ := fun h =>
    hne_ch (by rw [hch₀, hch₁, vithChalField, vithChalField, h])
  have hsmall : ∀ j : Fin cfg.n,
      line.slope (Fin.castAdd (cfg.D - 1) j) *
        cfg.W (vithChalBits cfg.p iD₀ + vithChalBits cfg.p iD₁) =
      cfg.W (fun i => (vithTreeU cfg.p cfg.expandWit rows i j + prf.corrections i j) •
        (vithChalBits cfg.p iD₀ i + vithChalBits cfg.p iD₁ i)) := fun j => by
    have hsum_q := vithReconstructQWit_add_eq cfg.p cfg.W cfg.expandWit rows rows rows
      prf.corrections iD₀ iD₁ (fun _ _ _ => rfl) (fun _ _ _ => rfl) j
    rw [← hsum_q, ← hr₀ j, ← hr₁ j, ← hline_eval op₀ hop₀, ← hline_eval op₁ hop₁,
      hch₀, hch₁, cfg.W.map_add]
    simp only [KOSLine.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vithChalField]
    have h2 := CharTwo.add_self_eq_zero (line.intercept (Fin.castAdd (cfg.D - 1) j))
    calc line.slope (Fin.castAdd (cfg.D - 1) j) *
            (cfg.W (vithChalBits cfg.p iD₀) + cfg.W (vithChalBits cfg.p iD₁))
        = (cfg.W (vithChalBits cfg.p iD₀) * line.slope (Fin.castAdd (cfg.D - 1) j) +
           cfg.W (vithChalBits cfg.p iD₁) * line.slope (Fin.castAdd (cfg.D - 1) j)) +
          (line.intercept (Fin.castAdd (cfg.D - 1) j) +
           line.intercept (Fin.castAdd (cfg.D - 1) j)) := by
            rw [h2, add_zero]
            ring
      _ = _ := by ring
  have hsat : ∀ r : Fin cfg.M, MvPolynomial.eval
      (fun j => line.slope (Fin.castAdd (cfg.D - 1) j) + zmod2ToField (prf.witCorr j))
      (cfg.C x r) = 0 := fun r => congrFun herr0 r
  obtain ⟨i₀, hi₀⟩ := extract_binary_smallVole_of_bitness cfg.W cfg.hWinj (cfg.C x) (cfg.hbit x)
    prf.witCorr (vithTreeU cfg.p cfg.expandWit rows) prf.corrections
    (fun j => line.slope (Fin.castAdd (cfg.D - 1) j)) hsat
    (vithChalBits cfg.p iD₀) (vithChalBits cfg.p iD₁) hne_bits hsmall
  have hrows_eq := icmExtractLeafTable_snap_eq cfg hg he04 rfl he01
  have hcand_rel : cfg.rel x
      (vithCandidateWitness prf.witCorr (vithTreeU cfg.p cfg.expandWit rows) prf.corrections i₀) :=
    fun r => by
      have hfun : (fun j => zmod2ToField (vithCandidateWitness prf.witCorr
          (vithTreeU cfg.p cfg.expandWit rows) prf.corrections i₀ j)) =
          (fun j => line.slope (Fin.castAdd (cfg.D - 1) j) + zmod2ToField (prf.witCorr j)) :=
        funext fun j => (hi₀ j).symm
      rw [hfun]
      exact hsat r
  unfold extractWitnessStrongSE
  simp only [hdec, hO08, hO04, ← hdigs]
  rw [hrows_eq]
  generalize hfind : List.find? _ _ = opt
  cases opt with
  | some w =>
    have hw := List.find?_some hfind
    simp only [decide_eq_true_eq] at hw
    exact ⟨w, rfl, hw⟩
  | none =>
    have hmem := List.mem_map_of_mem
      (f := fun i => vithCandidateWitness prf.witCorr
        (vithTreeU cfg.p cfg.expandWit (icmExtractLeafTable cfg snapIcm iv digs))
        prf.corrections i)
      (List.mem_finRange i₀)
    exact False.elim ((List.find?_eq_none.mp hfind _ hmem) (by simpa using hcand_rel))

/-- Unprogrammed `H_11` exclusion forces `lineErrorVec = 0` on any unique KOS line. -/
private theorem lineErrorVec_eq_zero_of_unprog {st : StrongSEState cfg}
    {x : Stmt} {prf : cfg.Proof} {iDelta : ∀ i : Fin cfg.p.tau, Fin (2 ^ cfg.p.treeDepth i.val)}
    {mu : MuDig} {iv : Block} {snapIcm : ICMState Block Block} {chal2 : VithQsKey F K64}
    {digs : BAVCLeafTable cfg.p (Block × Block)} {rows : BAVCLeafTable cfg.p Block}
    {line : KOSLine (Fin (cfg.n + (cfg.D - 1)) → F)}
    (hdec : decodeAllChallenge cfg.p.chal prf.delta = some iDelta)
    (hO08 : (oraclesOfState cfg st).h08 (cfg.encodeStmt x) = mu)
    (hO04 : (oraclesOfState cfg st).h04 (prf.ivPre, mu) = iv)
    (hO10 : (oraclesOfState cfg st).h10
      (voleVitHH10Query (oraclesOfState cfg st) x prf iDelta) = chal2)
    (hagree : ∀ i j, j ≠ iDelta i →
      bavcReconstructLeafSeeds cfg.zeroSeed cfg.p ((oraclesOfState cfg st).expandNode iv)
        iDelta prf.openSeeds i j = rows i j)
    (hopCur : (⟨vithChalField cfg.p cfg.W iDelta,
      vithJoinVec (vithReconstructQWit cfg.p cfg.W cfg.expandWit rows prf.corrections iDelta)
        (cfg.reconstructQMask iv rows prf.cmult iDelta),
      cfg.reconstructQTag iv rows prf.cmult iDelta⟩ :
        VithKosOpening F (cfg.n + (cfg.D - 1))) ∈
      accKosOpenings cfg iv digs snapIcm (voleVitHH09Query (oraclesOfState cfg st) x prf iDelta)
        (voleVitHH10Query (oraclesOfState cfg st) x prf iDelta))
    (hlineOpt : accKosLineOpt cfg iv digs snapIcm
      (voleVitHH09Query (oraclesOfState cfg st) x prf iDelta)
      (voleVitHH10Query (oraclesOfState cfg st) x prf iDelta) = some line)
    (hunp : lineErrorVec cfg x prf.witCorr line ≠ 0 →
      let s_w := fun j => line.slope (Fin.castAdd (cfg.D - 1) j)
      let v_w := fun j => line.intercept (Fin.castAdd (cfg.D - 1) j)
      let s_m := fun k => line.slope (Fin.natAdd cfg.n k)
      let v_m := fun k => line.intercept (Fin.natAdd cfg.n k)
      (vithQsBatchPoly cfg.D (cfg.C x) cfg.emb64 chal2
          (fun j => s_w j + zmod2ToField (prf.witCorr j)) v_w).eval
          (vithChalField cfg.p cfg.W iDelta) ≠
        qsPolySum cfg.D
          (fun j => vithQsFullReply cfg.D
            (voleVitHH11Query (oraclesOfState cfg st) x prf iDelta).qsCheck prf.qsProof j +
            qsMaskCoeff cfg.D s_m v_m j)
          (vithChalField cfg.p cfg.W iDelta)) :
    lineErrorVec cfg x prf.witCorr line = 0 := by
  by_contra herr_ne
  obtain ⟨_, _, _, _, _, hline_eval⟩ := accKosLineOpt_spec cfg hlineOpt
  have hcur_eval := hline_eval _ hopCur
  have hqw_line : ∀ j : Fin cfg.n,
      vithReconstructQWit cfg.p cfg.W cfg.expandWit rows prf.corrections iDelta j =
      line.slope (Fin.castAdd (cfg.D - 1) j) * vithChalField cfg.p cfg.W iDelta +
        line.intercept (Fin.castAdd (cfg.D - 1) j) := fun j => by
    have hj := congrFun hcur_eval (Fin.castAdd (cfg.D - 1) j)
    simp only [KOSLine.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    grind
  have hqm_line : ∀ k : Fin (cfg.D - 1),
      cfg.reconstructQMask iv rows prf.cmult iDelta k =
      line.slope (Fin.natAdd cfg.n k) * vithChalField cfg.p cfg.W iDelta +
        line.intercept (Fin.natAdd cfg.n k) := fun k => by
    have hk := congrFun hcur_eval (Fin.natAdd cfg.n k)
    simp only [KOSLine.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    grind
  have hqw_eq : vithReconstructQWit cfg.p cfg.W cfg.expandWit
      (bavcReconstructLeafSeeds cfg.zeroSeed cfg.p ((oraclesOfState cfg st).expandNode iv)
        iDelta prf.openSeeds) prf.corrections iDelta =
      vithReconstructQWit cfg.p cfg.W cfg.expandWit rows prf.corrections iDelta :=
    funext fun j => congrArg cfg.W (funext fun i => funext fun lvl => by
      rw [vithVerifierTreeRows_congr cfg.p cfg.expandWit iDelta hagree i])
  have hqm_eq := cfg.reconstructQMask_congr iv _ _ prf.cmult iDelta hagree
  let qWit := vithReconstructQWit cfg.p cfg.W cfg.expandWit rows prf.corrections iDelta
  let qMask := cfg.reconstructQMask iv rows prf.cmult iDelta
  have hchk_eq : vithQsVerifierCheck cfg.D (cfg.C x) cfg.emb64 chal2
      (vithChalField cfg.p cfg.W iDelta) qWit qMask prf.witCorr prf.qsProof =
      (voleVitHH11Query (oraclesOfState cfg st) x prf iDelta).qsCheck := by
    unfold voleVitHH11Query
    dsimp only
    rw [oraclesOfState_encodeStmt, oraclesOfState_zeroSeed, hO10, hO08, hO04]
    change _ = cfg.qsCheck x chal2 iv prf.delta _ prf.corrections prf.cmult prf.witCorr prf.qsProof
    simp only [VoleVitHStrongSEConfig.qsCheck, hdec, hqw_eq, hqm_eq, qWit, qMask]
  exact hunp herr_ne ((vithQsVerifierCheck_eq_iff_eval_eq_qsPolySum cfg.hD (cfg.C x)
    cfg.emb64 chal2 (vithChalField cfg.p cfg.W iDelta) qWit _ _ qMask _ _ prf.witCorr
    prf.qsProof _ hqw_line hqm_line).mp hchk_eq)

/-- **Deterministic strong SE soundness on `StrongSEGoodState`**: every fresh cached verifying
transcript `(x, prf) ∉ st.simRecs` yields a valid witness from `extractWitnessStrongSE`. -/
theorem strongSE_sound_of_goodState {st : StrongSEState cfg}
    (hg : StrongSEGoodState cfg st) {x : Stmt} {prf : cfg.Proof}
    (hv : voleVitHTranscriptVerify cfg st x prf) (hfresh : (x, prf) ∉ st.simRecs) :
    ∃ w, extractWitnessStrongSE cfg st x prf = some w ∧ cfg.rel x w := by
  let O := oraclesOfState cfg st
  obtain ⟨hdet, iDelta, hdec, hpref, hh11⟩ := hv
  obtain ⟨mu, hmu⟩ := Option.isSome_iff_exists.mp hpref.h08
  obtain ⟨iv, hiv⟩ := Option.isSome_iff_exists.mp hpref.h04
  obtain ⟨⟨chk, snapIcm⟩, hc01⟩ := Option.isSome_iff_exists.mp hpref.h01
  obtain ⟨⟨chal1, pre09⟩, hc09⟩ := Option.isSome_iff_exists.mp hpref.h09
  obtain ⟨⟨chal2, pre10⟩, hc10⟩ := Option.isSome_iff_exists.mp hpref.h10
  obtain ⟨⟨d11, isProg, hasC2⟩, hc11⟩ := Option.isSome_iff_exists.mp hh11
  have hO08 := oraclesOfState_h08_eq cfg hmu
  have hiv_mu : st.h04.lookup (prf.ivPre, mu) = some iv := hO08 ▸ hiv
  have hO04 := oraclesOfState_h04_eq cfg hiv_mu
  let digs := bavcReconstructLeafDigests cfg.zeroSeed cfg.p (O.expandNode iv) (O.leafHash iv)
    iDelta prf.openHidden prf.openSeeds
  have hc01' : st.h01.lookup digs = some (chk, snapIcm) := by simpa [digs, O, hO08, hO04] using hc01
  have hO01 := oraclesOfState_h01_eq cfg hc01'
  have hO09 := oraclesOfState_h09_eq cfg hc09
  have hO10 := oraclesOfState_h10_eq cfg hc10
  have hd_eq : d11 = prf.delta := by
    unfold voleVitHVerifyDet at hdet
    simp only [hdec, Bool.and_eq_true, decide_eq_true_eq] at hdet
    exact (oraclesOfState_h11_eq cfg hc11).symm.trans hdet.2
  by_cases hprog : isProg = true
  · obtain ⟨r, hr_mem, iR, hdecR, hq11R⟩ :=
      hg.progComesFromSim (mem_of_lookup_eq_some hc11) hprog
    obtain ⟨hx_eq, hprf_eq⟩ := eq_of_h11_match_on_good cfg hg hdec hdecR
      ⟨hdet, iDelta, hdec, hpref, hh11⟩ (hg.simRecsOk r hr_mem).1 hq11R.symm
    exact (hfresh (by simpa [hx_eq, hprf_eq] using hr_mem)).elim
  · have hunp := hg.h11UnprogOk (mem_of_lookup_eq_some hc11) (Bool.eq_false_iff.mpr hprog)
    cases hasC2 with
    | false =>
      simp only [↓reduceIte] at hunp
      exact (hunp _ _ _ (mem_of_lookup_eq_some hc10) hO10.symm).elim
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte] at hunp
      have hunp10 := hunp _ _ _ (mem_of_lookup_eq_some hc10) hO10.symm
      have h10ok := hg.h10PreOk (mem_of_lookup_eq_some hc10)
      rcases pre10 with _ | ⟨q09', pre09'⟩
      · exact (h10ok _ _ _ (mem_of_lookup_eq_some hc09) hO09.symm).elim
      · have hq09_eq : q09' = voleVitHH09Query O x prf iDelta :=
          hg.coll09 h10ok.1 (mem_of_lookup_eq_some hc09) hO09
        subst hq09_eq
        have hpre09_eq : pre09' = pre09 := congrArg Prod.snd <| Option.some.inj <|
          (lookup_eq_some_of_nodup hg.nodup09 h10ok.1).symm.trans hc09
        subst hpre09_eq
        have h09ok := hg.h09PreOk (mem_of_lookup_eq_some hc09)
        have hq09_mu : (voleVitHH09Query O x prf iDelta).mu = mu := hO08
        have hq09_chk : (voleVitHH09Query O x prf iDelta).check = chk := by
          unfold voleVitHH09Query
          dsimp only [O]
          rw [oraclesOfState_encodeStmt, oraclesOfState_zeroSeed, hO08, hO04, hO01]
        rcases pre09' with _ | ⟨x', iv', digs', snapIcm'⟩
        · rcases h09ok with hno08 | hno01 | hnoIcm
          · exact (hno08 x (hq09_mu.symm ▸ mem_of_lookup_eq_some hmu)).elim
          · exact (hno01 _ snapIcm (hq09_chk.symm ▸ mem_of_lookup_eq_some hc01')).elim
          · obtain ⟨i, j, hji⟩ := exists_nonHidden_leaf_of_hnDelta cfg iDelta
            have hm := (icm_mem_of_twoBlockCached cfg (hpref.hlf i j hji)).1
            let s := bavcReconstructLeafSeeds cfg.zeroSeed cfg.p (O.expandNode iv) iDelta
              prf.openSeeds i j
            have hcell : (digs i j).1 =
                (icmTwoBlock cfg st.icm iv s (cfg.p.totalLeavesL - 1 + i.val)).1 := by
              simp [digs, s, bavcReconstructLeafDigests, hji, O, oraclesOfState_leafHash]
            have hforb := hnoIcm iv digs snapIcm (hq09_mu.symm ▸ mem_of_lookup_eq_some hiv_mu)
              (hq09_chk.symm ▸ mem_of_lookup_eq_some hc01') i j s
            rw [hcell] at hforb
            exact (hforb (by simpa [s, O, hO08, hO04] using hm)).elim
        · have hx'_eq : x' = x := cfg.encodeStmt_inj <|
            hg.coll08 _ _ h09ok.1 (mem_of_lookup_eq_some hmu) hq09_mu
          subst x'
          have hiv'_eq : iv' = iv := Option.some.inj <|
            (lookup_eq_some_of_nodup hg.nodup04 h09ok.2.1).symm.trans (hq09_mu.symm ▸ hiv_mu)
          subst iv'
          have hdigs'_eq : digs' = digs :=
            hg.coll01 h09ok.2.2.1 (mem_of_lookup_eq_some hc01') hq09_chk
          subst digs'
          have hsnap'_eq : snapIcm' = snapIcm := congrArg Prod.snd <| Option.some.inj <|
            (lookup_eq_some_of_nodup hg.nodup01 h09ok.2.2.1).symm.trans hc01'
          subst snapIcm'
          obtain ⟨hagree, hopCur_acc⟩ := accKosOpening_of_good cfg hg hdec hO08 hO04 hO09 rfl
            (mem_of_lookup_eq_some hiv_mu) (mem_of_lookup_eq_some hc01')
            (by simpa [O, hO08, hO04] using hpref.hlf)
          have hunp_cur := hunp10 iDelta (hd_eq ▸ hdec)
          cases hlineOpt : accKosLineOpt cfg iv digs snapIcm (voleVitHH09Query O x prf iDelta)
              (voleVitHH10Query O x prf iDelta) with
          | none =>
            rw [hlineOpt] at hunp_cur
            exact (hunp_cur _ hopCur_acc rfl).elim
          | some line =>
            rw [hlineOpt] at hunp_cur
            have herr0 := lineErrorVec_eq_zero_of_unprog cfg hdec hO08 hO04 hO10 hagree hopCur_acc
              hlineOpt (by
                simpa only [show (voleVitHH11Query (oraclesOfState cfg st) x prf iDelta).chal2 =
                    chal2 from hO10,
                  show (voleVitHH10Query (oraclesOfState cfg st) x prf iDelta).witCorr =
                    prf.witCorr from rfl,
                  show (voleVitHH11Query (oraclesOfState cfg st) x prf iDelta).qsProof =
                    prf.qsProof from rfl] using hunp_cur)
            exact extractWitness_of_kosLine_zero cfg hg hdec hO08 hO04 rfl
              (mem_of_lookup_eq_some hiv_mu) (mem_of_lookup_eq_some hc01') hlineOpt herr0

end InvariantAndSoundness

/-! ### 3. Table-Length Vectors, ICM Target Lists, and Step Support Helpers -/

section SupportAndCaps

variable {F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre : Type}
variable [Field F] [CharP F 2] [Module (ZMod 2) F]
variable (cfg : VoleVitHStrongSEConfig F K64 Block Stmt EncStmt MuDig CheckDig CMult IVPre)

/-- Index of the 7 oracle tables tracked in `StrongSEState`. -/
inductive CapIdx where
  | icm | h08 | h04 | h01 | h09 | h10 | h11
  deriving DecidableEq

/-- Vector of table-length capacities indexed by `CapIdx`. -/
abbrev CapVec := CapIdx → ℕ

/-- Current table lengths of a `StrongSEState`. -/
@[expose] def stateCaps (st : StrongSEState cfg) : CapVec
  | .icm => st.icm.length | .h08 => st.h08.length | .h04 => st.h04.length | .h01 => st.h01.length
  | .h09 => st.h09.length | .h10 => st.h10.length | .h11 => st.h11.length

/-- Basis capacity vector with value `k` at coordinate `i` and `0` elsewhere. -/
@[expose] def singleCap (i : CapIdx) (k : ℕ) : CapVec := fun j => if j = i then k else 0

/-- Per-channel capacity increment of one query to `strongSEHandler`. -/
@[expose] def chanCapDelta : StrongSEChan → CapVec
  | .icm => singleCap .icm 1 | .h08 => singleCap .h08 1 | .h04 => singleCap .h04 1
  | .h01 => singleCap .h01 1 | .h09 => singleCap .h09 1 | .h10 => singleCap .h10 1
  | .h11 => singleCap .h11 1 | .sim => fun | .icm => 4 * cfg.p.totalLeavesL | _ => 1

/-- Capacity increment of `warmTranscriptPrefix`. -/
@[expose] def prefixCapDelta : CapVec
  | .icm => 4 * cfg.p.totalLeavesL | .h11 => 0 | _ => 1

/-- Embedding of table indices into oracle channels. -/
@[expose] def capIdxToChan : CapIdx → StrongSEChan
  | .icm => .icm | .h08 => .h08 | .h04 => .h04 | .h01 => .h01
  | .h09 => .h09 | .h10 => .h10 | .h11 => .h11

/-- Remaining table-length budget consumed by a remaining per-channel query budget `rem`. -/
@[expose] def remCapUsage (rem : StrongSEChan → ℕ) : CapVec
  | .icm => rem .icm + 4 * cfg.p.totalLeavesL * rem .sim
  | i => rem (capIdxToChan i) + rem .sim

/-- Total table-length cap across the adversary, simulator, and final verifier warming. -/
@[expose] def budgetCap (B : StrongSEBudget) : CapVec
  | .icm => B.qIcm + 4 * cfg.p.totalLeavesL * (B.qSim + B.qOut)
  | i => B.chanBudget (capIdxToChan i) + B.qSim + B.qOut

/-- Bad target list for a fresh ICM query, preventing forward collisions, `H_01` leaf preimage
collisions, and inverse hits on `H_04` counter blocks. -/
@[expose] def icmTargets (st : StrongSEState cfg) : PermQuery Block → List Block
  | .forward _ =>
    st.icm.map (fun (_, _, y) => y) ++
    st.h01.flatMap fun e =>
      (List.finRange cfg.p.tau).flatMap fun i =>
        (List.finRange (2 ^ cfg.p.treeDepth i.val)).flatMap fun j => [(e.1 i j).1, (e.1 i j).2]
  | .inverse _ =>
    st.h04.flatMap fun e =>
      [false, true].flatMap fun b =>
        (List.finRange (cfg.p.totalLeavesL - 1 + cfg.p.tau)).map fun t => cfg.ctrBlock e.2 b t.val

/-- Upper bound on the length of `icmTargets`. -/
theorem icmTargets_length_le (st : StrongSEState cfg) (q : PermQuery Block) :
    (icmTargets cfg st q).length ≤
      st.icm.length + 2 * cfg.p.totalLeavesL * st.h01.length +
        2 * (cfg.p.totalLeavesL - 1 + cfg.p.tau) * st.h04.length := by
  cases q with
  | forward =>
    simp only [icmTargets, List.length_append, List.length_map]
    have htree (e : BAVCLeafTable cfg.p (Block × Block) × CheckDig × ICMState Block Block) :
        ((List.finRange cfg.p.tau).flatMap fun i =>
          (List.finRange (2 ^ cfg.p.treeDepth i.val)).flatMap fun j =>
            [(e.1 i j).1, (e.1 i j).2]).length = 2 * cfg.p.totalLeavesL := by
      rw [List.length_flatMap]
      have hsum : ((List.finRange cfg.p.tau).map fun i =>
          ((List.finRange (2 ^ cfg.p.treeDepth i.val)).flatMap fun j =>
            [(e.1 i j).1, (e.1 i j).2]).length).sum =
          ∑ i : Fin cfg.p.tau, 2 * 2 ^ cfg.p.treeDepth i.val := by
        rw [← Fin.sum_univ_def]
        congr 1
        funext i
        rw [List.length_flatMap]
        simp [List.map_const', mul_comm]
      rw [hsum, ← Finset.mul_sum, sum_treeLeaves_eq_totalLeavesL]
    have hflat : (st.h01.flatMap fun e => (List.finRange cfg.p.tau).flatMap fun i =>
        (List.finRange (2 ^ cfg.p.treeDepth i.val)).flatMap fun j =>
          [(e.1 i j).1, (e.1 i j).2]).length = 2 * cfg.p.totalLeavesL * st.h01.length := by
      induction st.h01 with
      | nil => simp
      | cons hd tl ih =>
        rw [List.flatMap_cons, List.length_append, htree hd, ih, List.length_cons]
        ring
    rw [hflat]
    omega
  | inverse =>
    simp only [icmTargets]
    have hinv : (st.h04.flatMap fun e => [false, true].flatMap fun b =>
        (List.finRange (cfg.p.totalLeavesL - 1 + cfg.p.tau)).map fun t =>
          cfg.ctrBlock e.2 b t.val).length =
        2 * (cfg.p.totalLeavesL - 1 + cfg.p.tau) * st.h04.length := by
      induction st.h04 with
      | nil => simp
      | cons hd tl ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_map,
          List.length_finRange, List.length_nil, add_zero]
        ring
    rw [hinv]
    omega

/-- Prepending a fresh ICM entry preserves all prior per-key lookups under `icmStateInv`. -/
theorem icmTable_cons_lookup [DecidableEq Block]
    {t : ICMState Block Block} {k : Block} {e : Block × Block}
    (hinv : icmStateInv ((k, e) :: t)) {k' x y : Block}
    (h : (icmTable t k').lookup x = some y) :
    (icmTable ((k, e) :: t) k').lookup x = some y := by
  by_cases hk : k = k'
  · subst hk
    rcases e with ⟨a, b⟩
    obtain ⟨π, hπ⟩ := hinv k
    simp only [icmTable, List.filterMap_cons, ↓reduceIte, List.lookup_cons]
    cases hx : (x == a) with
    | true =>
      have h1 := hπ (a, b) (by simp [icmTable])
      have h2 := hπ (x, y) (by
        simp only [icmTable, List.filterMap_cons, ↓reduceIte, List.mem_cons]
        exact Or.inr (mem_of_lookup_eq_some h))
      rw [beq_iff_eq.mp hx] at h2
      exact congrArg some (h1.symm.trans h2)
    | false => exact h
  · simpa [icmTable, hk] using h

/-- Support characterization for a single lazy random-oracle step. -/
theorem lazyRoStep_support {α β γ σ : Type} [DecidableEq β] [Fintype α] [Nonempty α]
    {l : List (β × γ)} {k : β} {proj : γ → α} {st : σ} {mk : α → σ} {a : α} {st' : σ}
    (h : (a, st') ∈ (match l.lookup k with
      | some v => PMF.pure (proj v, st)
      | none => (PMF.uniformOfFintype α).map fun x => (x, mk x)).support) :
    (st' = st ∧ ∃ v, l.lookup k = some v ∧ proj v = a) ∨
    (l.lookup k = none ∧ st' = mk a) := by
  cases hl : l.lookup k with
  | some v =>
    rw [hl] at h
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    exact Or.inl ⟨h.2, v, rfl, h.1.symm⟩
  | none =>
    rw [hl, PMF.mem_support_map_iff] at h
    obtain ⟨x, _, hx⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    exact Or.inr ⟨rfl, rfl⟩

/-- Support characterization for `stepIcm`: capacity bound, monotonicity, and forward cache hit. -/
theorem stepIcm_support [Fintype Block] [Nonempty Block] [DecidableEq Block]
    [DecidableEq F] [DecidableEq K64] [DecidableEq EncStmt] [DecidableEq MuDig]
    [DecidableEq CheckDig] [DecidableEq CMult] [DecidableEq IVPre]
    (st : StrongSEState cfg) (q : IdealCipher.Query Block Block)
    {a : Block} {st' : StrongSEState cfg} (h : (a, st') ∈ (stepIcm cfg q st).support) :
    stateCaps cfg st' ≤ stateCaps cfg st + chanCapDelta cfg .icm ∧
    (icmStateInv st.icm → StateExtends cfg st st' ∧
      (∀ x, q.2 = .forward x → (icmTable st'.icm q.1).lookup x = some a)) := by
  simp only [stepIcm, icmMemoizeProg, PMF.mem_support_map_iff, Prod.mk.injEq] at h
  obtain ⟨⟨a', t'⟩, ⟨⟨b, c⟩, hb, rfl, rfl⟩, rfl, rfl⟩ := h
  refine ⟨fun i => by
      cases i <;> simp only [stateCaps, Pi.add_apply, chanCapDelta, singleCap, ↓reduceIte,
        reduceCtorEq, add_zero] <;> (try split_ifs) <;> simp,
    fun hinv => ?_⟩
  have hmem_icm : (b, if (cachedAnswer (icmTable st.icm q.1) q.2).isSome then st.icm
      else (q.1, PermQuery.toCacheEntry ⟨q.2, b⟩) :: st.icm) ∈
      (icmMemoizeProg q st.icm).support := by
    simp only [icmMemoizeProg, PMF.mem_support_map_iff]
    exact ⟨(b, c), hb, rfl⟩
  have hinv' := icmMemoizeProg_preserves hinv hmem_icm
  have hext : StateExtends cfg st
      { st with icm := if (cachedAnswer (icmTable st.icm q.1) q.2).isSome then st.icm
        else (q.1, PermQuery.toCacheEntry ⟨q.2, b⟩) :: st.icm } := by
    split_ifs with hc
    · exact stateExtends_refl cfg st
    · exact { stateExtends_refl cfg st with
        icmSub := fun _ hz => List.mem_cons_of_mem _ hz
        icmLookup := fun _ _ _ hl => icmTable_cons_lookup (by simpa [hc] using hinv') hl }
  refine ⟨hext, fun x hq2 => ?_⟩
  cases hh : cachedAnswer (icmTable st.icm q.1) (.forward x) with
  | some v =>
    rw [hq2, answer_of_cachedAnswer_eq_some hh] at hb
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hb
    obtain ⟨rfl, _⟩ := hb
    rw [hq2, hh]
    simpa [cachedAnswer] using hh
  | none =>
    rw [hq2, hh]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      PermQuery.toCacheEntry, icmTable, List.filterMap_cons, List.lookup_cons, beq_self_eq_true]

end SupportAndCaps

end Cslib.Crypto.AnonymousToken.VoleVitH
