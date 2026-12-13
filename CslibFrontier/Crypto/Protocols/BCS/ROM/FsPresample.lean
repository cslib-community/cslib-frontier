/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.ROM.UnindexedLeaf
import CslibFrontier.Tactic.UniformRelabel

/-!
# Fiat–Shamir pre-sampling and batched Merkle-key queries for lazy-ROM BCS

Supporting identities for the two-channel lazy random-oracle BCS model
(`CslibFrontier.Crypto.Protocols.BCS.ROM.Protocol`), used when factoring an honest BCS prover
execution into pre-sampled Fiat–Shamir challenges and a Merkle-only computation (such as the
un-indexed salted-leaf overlay lift in `CslibFrontier.Crypto.Protocols.Ligero.UnindexedLeafBCS`):

1. **Left-channel framing (`runWith_bcs_liftLeft`)**: running a `MerkleHashSpec` program lifted via
   `OracleComp.liftLeft` under `bcsOracleDist` leaves the Fiat–Shamir cache untouched.
2. **Exact Fiat–Shamir pre-sampling (`runWith_bcsFsLoop_presample`)**: from an empty initial
   Fiat–Shamir cache, an `s`-round interleaved root-and-challenge loop `bcsFsLoop` is identically
   distributed to sampling `cs : Fin s → Chal` uniformly upfront, running the Merkle-only
   `bcsRootsLoop`, and programming `bcsProgramFS` into the Fiat–Shamir cache.
3. **Batched distinct Merkle queries (`runWith_queryFinProg_eq`)**: querying `r` pairwise-distinct
   keys from an empty Merkle cache yields `r` independent uniform `BitString σ` digests and
   populates `idxCache`.

These are original supporting identities for lazy-ROM BCS compilation (motivated by
[BenSassonChiesaSpooner2016] and [ChiesaYogev2024]; no internal theorem or chapter locators are
attributed).

## Main definitions

* `Cslib.Crypto.Protocols.BCS.bcsProgramFS`: partial Fiat–Shamir cache programming the `r`
  transcript-chained entries `(x, rts_{≤j}, cs_{<j}) ↦ cs_j`.
* `Cslib.Crypto.Protocols.BCS.bcsRootsLoop`: Merkle-only sequential root loop for a pre-sampled
  challenge vector.
* `Cslib.Crypto.Protocols.BCS.bcsFsLoop`: interleaved `s`-round root-and-Fiat–Shamir loop in
  `BCSROMSpec`.
* `Cslib.Crypto.Protocols.BCS.queryFinProg`: sequential query of a `Fin r`-indexed family of
  Merkle-hash keys.

## Main results

* `Cslib.Crypto.Protocols.BCS.runWith_bcs_liftLeft`: `liftLeft` leaves the Fiat–Shamir cache intact.
* `Cslib.Crypto.Protocols.BCS.lengthSafeMT_bcsRootsLoop`,
  `Cslib.Crypto.Protocols.BCS.bcsRootsLoop_congr`: `LengthSafeMT` lift and prefix congruence for
  `bcsRootsLoop`.
* `Cslib.Crypto.Protocols.BCS.evalPure_bcsFsLoop_eq`: pure-oracle semantics of `bcsFsLoop` against
  chained Fiat–Shamir challenges.
* `Cslib.Crypto.Protocols.BCS.runWith_bcsFsLoop_presample`: exact Fiat–Shamir pre-sampling from an
  empty initial Fiat–Shamir cache.
* `Cslib.Crypto.Protocols.BCS.evalPure_queryFinProg`,
  `Cslib.Crypto.Protocols.BCS.runWith_queryFinProg_eq`: pure semantics and uniform-digest /
  `idxCache` law for `queryFinProg` on injective keys.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016],
  TCC 2016 (locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
  (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.OracleComp Cslib.RandomOracle

/-- Express `bcsOracleDist` as `sumHandler` of the Merkle and Fiat–Shamir channel distributions. -/
private theorem bcsOracleDist_eq_sum {Stmt Chal : Type} [Fintype Chal] [Nonempty Chal] (σ : ℕ) :
    bcsOracleDist Stmt Chal σ = sumHandler (fun _ : List Bool => BitString.uniformList σ)
      (fun _ : BCSFSQuery Stmt Chal => PMF.uniformOfFintype Chal) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

/-- Running a `liftLeft` Merkle-channel program under `bcsOracleDist` leaves the Fiat–Shamir cache
untouched. -/
theorem runWith_bcs_liftLeft {Stmt Chal α : Type} [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (σ : ℕ) (P : OracleComp MerkleHashSpec α)
    (cMT : Cache MerkleHashSpec) (cFS : Cache (BCSFSSpec Stmt Chal)) :
    runWith (answer (bcsOracleDist Stmt Chal σ)) (liftLeft (spec₂ := BCSFSSpec Stmt Chal) P)
        (Cache.sum cMT cFS) =
      (runWith (answer (fun _ => BitString.uniformList σ)) P cMT).map
        fun p => (p.1, Cache.sum p.2 cFS) := by
  induction P using OracleComp.induction generalizing cMT with
  | pure _ => simp only [liftLeft_pure, runWith_pure, PMF.pure_map]
  | query_bind q cont ih =>
    rw [liftLeft_freeMBind, liftLeft_query, runWith_freeMBind, runWith_query,
      runWith_freeMBind, runWith_query, bcsOracleDist_eq_sum, answer_sum_inl,
      PMF.bind_map, PMF.map_bind]
    congr 1
    funext p
    dsimp only [Function.comp_apply]
    rw [← bcsOracleDist_eq_sum]
    exact ih p.1 p.2

/-- Program the `r` transcript-chained Fiat–Shamir entries `(x, rts_{≤j}, cs_{<j}) ↦ cs_j`. -/
@[expose] def bcsProgramFS {Stmt Chal : Type} [DecidableEq Stmt] [DecidableEq Chal] (x : Stmt) :
    ∀ {r : ℕ}, (Fin r → List Bool) → (Fin r → Chal) → Cache (BCSFSSpec Stmt Chal)
  | 0, _, _ => fun _ => none
  | _ + 1, rts, cs =>
    Function.update (bcsProgramFS x (Fin.init rts) (Fin.init cs))
      (x, List.ofFn rts, List.ofFn (Fin.init cs)) (some (cs (Fin.last _)))

/-- `bcsProgramFS` is empty on every query whose root-prefix length strictly exceeds `r`. -/
private theorem bcsProgramFS_none_of_lt {Stmt Chal : Type} [DecidableEq Stmt] [DecidableEq Chal]
    (x : Stmt) : ∀ {r : ℕ} (rts : Fin r → List Bool) (cs : Fin r → Chal)
      (x' : Stmt) (rl : List (List Bool)) (cl : List Chal),
      r < rl.length → bcsProgramFS x rts cs (x', rl, cl) = none
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, rts, cs, x', rl, cl, hlt => by
    dsimp only [bcsProgramFS]
    have hne : (x', rl, cl) ≠ (x, List.ofFn rts, List.ofFn (Fin.init cs)) := fun h => by
      rcases Prod.mk.inj h with ⟨_, h2⟩
      rcases Prod.mk.inj h2 with ⟨hl, _⟩
      rw [hl, List.length_ofFn] at hlt
      exact lt_irrefl _ hlt
    rw [Function.update_of_ne hne]
    exact bcsProgramFS_none_of_lt x (Fin.init rts) (Fin.init cs) x' rl cl (by omega)

/-- Sequentially compute the first `s ≤ r` Merkle roots for a pre-sampled challenge vector `cs`. -/
@[expose] def bcsRootsLoop {r : ℕ} {Chal : Type}
    (mkRt : (j : Fin r) → (Fin j.val → Chal) → OracleComp MerkleHashSpec (List Bool)) :
    (s : ℕ) → s ≤ r → (Fin s → Chal) → OracleComp MerkleHashSpec (Fin s → List Bool)
  | 0, _, _ => pure Fin.elim0
  | s + 1, hs, cs => do
    let rts ← bcsRootsLoop mkRt s (Nat.le_of_succ_le hs) (Fin.init cs)
    let rt ← mkRt ⟨s, hs⟩ (Fin.init cs)
    pure (Fin.snoc rts rt)

/-- `bcsRootsLoop` satisfies `LengthSafeMT` whenever every round's root program does. -/
theorem lengthSafeMT_bcsRootsLoop {r σ leafLen : ℕ} {Chal : Type}
    (mkRt : (j : Fin r) → (Fin j.val → Chal) → OracleComp MerkleHashSpec (List Bool))
    (hmk : ∀ j prev, LengthSafeMT σ leafLen (mkRt j prev) (fun _ => True)) :
    ∀ s (hs : s ≤ r) cs, LengthSafeMT σ leafLen (bcsRootsLoop mkRt s hs cs) (fun _ => True)
  | 0, _, _ => lengthSafeMT_pure trivial
  | s + 1, hs, cs =>
    lengthSafeMT_bind (lengthSafeMT_bcsRootsLoop mkRt hmk s (Nat.le_of_succ_le hs) (Fin.init cs))
      fun _ _ => lengthSafeMT_bind (hmk ⟨s, hs⟩ (Fin.init cs)) fun _ _ => lengthSafeMT_pure trivial

/-- `bcsRootsLoop` depends only on the values of `mkRt` along the prefixes of `cs`. -/
theorem bcsRootsLoop_congr {r : ℕ} {Chal : Type}
    {mkRt₁ mkRt₂ : (j : Fin r) → (Fin j.val → Chal) → OracleComp MerkleHashSpec (List Bool)}
    (cs : Fin r → Chal)
    (h : ∀ j : Fin r, mkRt₁ j (prefixChallenges cs j) = mkRt₂ j (prefixChallenges cs j)) :
    ∀ s (hs : s ≤ r),
      bcsRootsLoop mkRt₁ s hs (fun i => cs ⟨i.val, lt_of_lt_of_le i.isLt hs⟩) =
        bcsRootsLoop mkRt₂ s hs (fun i => cs ⟨i.val, lt_of_lt_of_le i.isLt hs⟩)
  | 0, _ => rfl
  | s + 1, hs => by
    dsimp only [bcsRootsLoop]
    change bcsRootsLoop mkRt₁ s (Nat.le_of_succ_le hs)
        (fun i => cs ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hs)⟩) >>= _ =
      bcsRootsLoop mkRt₂ s (Nat.le_of_succ_le hs)
        (fun i => cs ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hs)⟩) >>= _
    rw [bcsRootsLoop_congr cs h s (Nat.le_of_succ_le hs)]
    exact congrArg _ (funext fun _ => by
      change mkRt₁ ⟨s, hs⟩ (prefixChallenges cs ⟨s, hs⟩) >>= _ =
        mkRt₂ ⟨s, hs⟩ (prefixChallenges cs ⟨s, hs⟩) >>= _
      rw [h ⟨s, hs⟩])

/-- Interactive `s`-round BCS root-and-Fiat–Shamir loop in the two-channel ROM. -/
@[expose] def bcsFsLoop {r : ℕ} {Stmt Chal : Type} (x : Stmt)
    (mkRt : (j : Fin r) → (Fin j.val → Chal) → OracleComp MerkleHashSpec (List Bool)) :
    (s : ℕ) → s ≤ r → OracleComp (BCSROMSpec Stmt Chal) ((Fin s → List Bool) × (Fin s → Chal))
  | 0, _ => pure (Fin.elim0, Fin.elim0)
  | s + 1, hs => do
    let rc ← bcsFsLoop x mkRt s (Nat.le_of_succ_le hs)
    let rt ← liftLeft (spec₂ := BCSFSSpec Stmt Chal) (mkRt ⟨s, hs⟩ rc.2)
    let rts' : Fin (s + 1) → List Bool := Fin.snoc rc.1 rt
    let c ← liftRight (spec₁ := MerkleHashSpec)
      (OracleComp.query (spec := BCSFSSpec Stmt Chal) (x, List.ofFn rts', List.ofFn rc.2))
    pure (rts', Fin.snoc rc.2 c)

/-- Pure-oracle semantics of `bcsFsLoop`: if each round's `mkRt j` evaluates to `rts j` on the
prefix of chained Fiat–Shamir challenges `bcsChallenge (chainedFS f) x rts`, then `bcsFsLoop`
returns the `s`-prefixes of `rts` and those chained challenges. -/
theorem evalPure_bcsFsLoop_eq {r : ℕ} {Stmt Chal : Type}
    (hTree : List Bool → List Bool) (f : BCSFSQuery Stmt Chal → Chal) (x : Stmt)
    (mkRt : (j : Fin r) → (Fin j.val → Chal) → OracleComp MerkleHashSpec (List Bool))
    (rts : Fin r → List Bool)
    (hmk : ∀ j : Fin r,
      evalPure hTree (mkRt j (prefixChallenges (bcsChallenge (chainedFS f) x rts) j)) = rts j) :
    ∀ s (hs : s ≤ r),
      let out := evalPure (bcsOracle hTree f) (bcsFsLoop x mkRt s hs)
      (∀ i : Fin s, out.1 i = rts ⟨i.val, lt_of_lt_of_le i.isLt hs⟩) ∧
      (∀ i : Fin s, out.2 i = bcsChallenge (chainedFS f) x rts ⟨i.val, lt_of_lt_of_le i.isLt hs⟩) ∧
      List.ofFn out.2 = chainedFSChallenges f x ((List.ofFn rts).take s)
  | 0, _ => ⟨fun i => i.elim0, fun i => i.elim0, by
      simp only [List.ofFn_zero, List.take_zero, chainedFSChallenges_nil]⟩
  | s + 1, hs => by
    rcases evalPure_bcsFsLoop_eq hTree f x mkRt rts hmk s (Nat.le_of_succ_le hs) with
      ⟨hrtI, hcsI, hlistI⟩
    set prev := evalPure (bcsOracle hTree f) (bcsFsLoop x mkRt s (Nat.le_of_succ_le hs))
    have hrt : evalPure hTree (mkRt ⟨s, hs⟩ prev.2) = rts ⟨s, hs⟩ := by
      rw [show prev.2 = prefixChallenges (bcsChallenge (chainedFS f) x rts) ⟨s, hs⟩ from
        funext hcsI]
      exact hmk ⟨s, hs⟩
    have hofFn : List.ofFn (Fin.snoc (α := fun _ => List Bool) prev.1 (rts ⟨s, hs⟩)) =
        rootPrefix rts ⟨s, hs⟩ := congrArg List.ofFn (funext fun i =>
      Fin.lastCases (by simp only [Fin.snoc_last, Fin.val_last])
        (fun j => by simp only [Fin.snoc_castSucc, Fin.val_castSucc, hrtI j]) i)
    have htake : rootPrefix rts ⟨s, hs⟩ = (List.ofFn rts).take s ++ [rts ⟨s, hs⟩] := by
      rw [rootPrefix_eq_take_ofFn, List.take_succ_eq_append_getElem (by
        rw [List.length_ofFn]; exact hs), List.getElem_ofFn]
    have hc : f (x, List.ofFn (Fin.snoc (α := fun _ => List Bool) prev.1 (rts ⟨s, hs⟩)),
        List.ofFn prev.2) = bcsChallenge (chainedFS f) x rts ⟨s, hs⟩ := by
      rw [hofFn, hlistI]
      dsimp only [bcsChallenge, chainedFS]
      rw [htake, List.dropLast_concat]
    dsimp only [bcsFsLoop]
    simp only [evalPure_bind, evalPure_liftLeft, evalPure_liftRight, evalPure_query, evalPure_pure]
    change (∀ i, Fin.snoc (α := fun _ => List Bool) prev.1 _ i = _) ∧
      (∀ i, Fin.snoc (α := fun _ => _) prev.2 _ i = _) ∧ _
    rw [hrt, hc]
    refine ⟨fun i => Fin.lastCases (by simp only [Fin.snoc_last, Fin.val_last])
        (fun j => by simp only [Fin.snoc_castSucc, Fin.val_castSucc, hrtI j]) i,
      fun i => Fin.lastCases (by simp only [Fin.snoc_last, Fin.val_last])
        (fun j => by simp only [Fin.snoc_castSucc, Fin.val_castSucc, hcsI j]) i, ?_⟩
    rw [List.ofFn_succ_last, Fin.snoc_last, ← rootPrefix_eq_take_ofFn rts ⟨s, hs⟩, htake,
      chainedFSChallenges_concat, ← htake]
    simp only [Fin.snoc_castSucc]
    exact congrArg (· ++ [bcsChallenge (chainedFS f) x rts ⟨s, hs⟩]) hlistI

/-- Single-round Fiat–Shamir pre-sampling step for `runWith_bcsFsLoop_presample`. -/
private theorem runWith_bcsFsLoop_step {s : ℕ} {Stmt Chal : Type} [DecidableEq Stmt]
    [DecidableEq Chal] [Fintype Chal] [Nonempty Chal] (σ : ℕ) (x : Stmt)
    (rtProg : OracleComp MerkleHashSpec (List Bool)) (prev : Fin s → Chal)
    (p₁ : (Fin s → List Bool) × Cache MerkleHashSpec) :
    runWith (answer (bcsOracleDist Stmt Chal σ))
      (do let rt ← liftLeft (spec₂ := BCSFSSpec Stmt Chal) rtProg
          let rts' : Fin (s + 1) → List Bool := Fin.snoc p₁.1 rt
          let c ← liftRight (spec₁ := MerkleHashSpec) (OracleComp.query
            (spec := BCSFSSpec Stmt Chal) (x, List.ofFn rts', List.ofFn prev))
          pure (rts', Fin.snoc prev c)) (Cache.sum p₁.2 (bcsProgramFS x p₁.1 prev)) =
    (PMF.uniformOfFintype Chal).bind fun c =>
      (runWith (answer (fun _ => BitString.uniformList σ)) rtProg p₁.2).map
        fun p₂ => ((Fin.snoc (α := fun _ => List Bool) p₁.1 p₂.1,
            Fin.snoc (α := fun _ => Chal) prev c),
          Cache.sum p₂.2 (bcsProgramFS x (Fin.snoc (α := fun _ => List Bool) p₁.1 p₂.1)
            (Fin.snoc (α := fun _ => Chal) prev c))) := by
  rcases p₁ with ⟨rts, c₁⟩
  rw [runWith_bind, runWith_bcs_liftLeft, PMF.bind_map]
  dsimp only [Function.comp_def]
  have hstep (p₂ : List Bool × Cache MerkleHashSpec) :
      runWith (answer (bcsOracleDist Stmt Chal σ))
        (liftRight (spec₁ := MerkleHashSpec) (OracleComp.query (spec := BCSFSSpec Stmt Chal)
          (x, List.ofFn (Fin.snoc (α := fun _ => List Bool) rts p₂.1), List.ofFn prev)) >>=
          fun c => pure (Fin.snoc rts p₂.1, Fin.snoc prev c))
        (Cache.sum p₂.2 (bcsProgramFS x rts prev)) =
      (PMF.uniformOfFintype Chal).bind fun c => PMF.pure
        ((Fin.snoc (α := fun _ => List Bool) rts p₂.1,
            Fin.snoc (α := fun _ => Chal) prev c),
          Cache.sum p₂.2 (bcsProgramFS x (Fin.snoc (α := fun _ => List Bool) rts p₂.1)
            (Fin.snoc (α := fun _ => Chal) prev c))) := by
    rw [runWith_bind, liftRight_query, runWith_query, bcsOracleDist_eq_sum, answer_sum_inr,
      answer_of_none _ _ _ (bcsProgramFS_none_of_lt x rts prev _ _ _ (by
        rw [List.length_ofFn]; omega)), PMF.bind_map, PMF.bind_map]
    congr 1
    funext c
    dsimp only [Function.comp_apply, bcsProgramFS]
    rw [runWith_pure, Fin.init_snoc, Fin.init_snoc, Fin.snoc_last]
  simp_rw [hstep]
  rw [PMF.bind_comm]
  rfl

/-- Exact Fiat–Shamir pre-sampling from an empty initial Fiat–Shamir cache (no pre-proof
Fiat–Shamir queries): `bcsFsLoop` is identically distributed to sampling `cs : Fin s → Chal`
uniformly upfront, running `bcsRootsLoop`, and programming `bcsProgramFS`. -/
theorem runWith_bcsFsLoop_presample {r : ℕ} {Stmt Chal : Type} [DecidableEq Stmt]
    [DecidableEq Chal] [Fintype Chal] [Nonempty Chal] (σ : ℕ) (x : Stmt)
    (mkRt : (j : Fin r) → (Fin j.val → Chal) → OracleComp MerkleHashSpec (List Bool))
    (cMT : Cache MerkleHashSpec) :
    ∀ (s : ℕ) (hs : s ≤ r),
      runWith (answer (bcsOracleDist Stmt Chal σ)) (bcsFsLoop x mkRt s hs)
          (Cache.sum cMT (fun _ => none)) =
        (PMF.uniformOfFintype (Fin s → Chal)).bind fun cs =>
          (runWith (answer (fun _ => BitString.uniformList σ)) (bcsRootsLoop mkRt s hs cs) cMT).map
            fun p => ((p.1, cs), Cache.sum p.2 (bcsProgramFS x p.1 cs))
  | 0, _ => by
    simp only [bcsFsLoop, bcsRootsLoop, runWith_pure, PMF.pure_map, bcsProgramFS]
    have hc : (fun cs : Fin 0 → Chal =>
        PMF.pure (((Fin.elim0 : Fin 0 → List Bool), cs),
          Cache.sum cMT (fun _ : BCSFSQuery Stmt Chal => (none : Option Chal)))) =
        fun _ => PMF.pure ((Fin.elim0, Fin.elim0), Cache.sum cMT (fun _ => none)) :=
      funext fun cs => by rw [show cs = Fin.elim0 from Subsingleton.elim _ _]
    rw [hc, PMF.bind_const]
  | s + 1, hs => by
    let eSnoc : (Fin s → Chal) × Chal ≃ (Fin (s + 1) → Chal) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Chal)
    have hsnoc : (PMF.uniformOfFintype ((Fin s → Chal) × Chal)).map eSnoc =
        PMF.uniformOfFintype (Fin (s + 1) → Chal) := by relabel_uniform eSnoc
    rw [← hsnoc, PMF.bind_map, ← uniformOfFintype_prod, PMF.bind_bind]
    dsimp only [bcsFsLoop, bcsRootsLoop]
    rw [runWith_bind, runWith_bcsFsLoop_presample σ x mkRt cMT s (Nat.le_of_succ_le hs),
      PMF.bind_bind]
    congr 1
    funext prev
    rw [PMF.bind_map, PMF.bind_map]
    dsimp only [Function.comp_def]
    have he : ∀ c : Chal, eSnoc (prev, c) = Fin.snoc prev c := fun _ => rfl
    simp_rw [he, Fin.init_snoc, runWith_bcsFsLoop_step σ x (mkRt ⟨s, hs⟩ prev) prev,
      runWith_bind, PMF.map_bind, runWith_pure, PMF.pure_map]
    rw [PMF.bind_comm]
    rfl

/-- Sequentially query a `Fin r`-indexed family of Merkle-hash keys. -/
@[expose] def queryFinProg : (r : ℕ) → (Fin r → List Bool) →
    OracleComp MerkleHashSpec (Fin r → List Bool)
  | 0, _ => pure Fin.elim0
  | r + 1, ks => do
    let prev ← queryFinProg r (Fin.init ks)
    let v ← OracleComp.query (ks (Fin.last r))
    pure (Fin.snoc prev v)

/-- Pure-oracle semantics of `queryFinProg`. -/
theorem evalPure_queryFinProg (h : List Bool → List Bool) :
    ∀ r (ks : Fin r → List Bool), evalPure h (queryFinProg r ks) = fun i => h (ks i)
  | 0, _ => funext fun i => i.elim0
  | r + 1, ks => by
    simp only [queryFinProg, evalPure_bind, evalPure_queryFinProg h r, evalPure_query,
      evalPure_pure]
    funext i
    refine Fin.lastCases (by simp only [Fin.snoc_last]) (fun j => ?_) i
    simp only [Fin.snoc_castSucc, Fin.init_def]

/-- Querying `r` pairwise-distinct keys from an empty Merkle cache yields uniform `BitString σ`
digests and populates `idxCache`. -/
theorem runWith_queryFinProg_eq (σ : ℕ) :
    ∀ r (ks : Fin r → List Bool), Function.Injective ks →
      runWith (answer (fun _ => BitString.uniformList σ)) (queryFinProg r ks) (fun _ => none) =
        (PMF.uniformOfFintype (Fin r → BitString σ)).map fun y =>
          ((fun i => List.ofFn (y i)), idxCache ks (fun i => List.ofFn (y i)))
  | 0, ks, _ => by
    simp only [queryFinProg, runWith_pure]
    have hc : (fun y : Fin 0 → BitString σ =>
        ((fun i : Fin 0 => List.ofFn (y i)), idxCache ks (fun i => List.ofFn (y i)))) =
        Function.const _ (Fin.elim0, fun _ => none) := funext fun _ =>
      Prod.ext (funext fun i => i.elim0) (funext fun _ => idxCache_eq_none fun ⟨i, _⟩ => i.elim0)
    rw [hc, PMF.map_const]
  | r + 1, ks, hinj => by
    have hinj' : Function.Injective (Fin.init ks) := fun _ _ h =>
      Fin.castSucc_injective r (hinj h)
    let eSnoc : (Fin r → BitString σ) × BitString σ ≃ (Fin (r + 1) → BitString σ) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => BitString σ)
    have hsnoc : (PMF.uniformOfFintype ((Fin r → BitString σ) × BitString σ)).map eSnoc =
        PMF.uniformOfFintype (Fin (r + 1) → BitString σ) := by relabel_uniform eSnoc
    rw [← hsnoc, PMF.map_comp, ← uniformOfFintype_prod, PMF.map_bind]
    simp only [queryFinProg, runWith_bind, runWith_queryFinProg_eq σ r (Fin.init ks) hinj',
      PMF.bind_map, Function.comp_def, runWith_query]
    congr 1
    funext yPrev
    have hnone : idxCache (Fin.init ks) (fun i => List.ofFn (yPrev i))
        (ks (Fin.last r)) = none :=
      idxCache_eq_none fun ⟨i, hi⟩ => Fin.castSucc_ne_last i (hinj hi)
    rw [answer_of_none _ _ _ hnone, BitString.uniformList, PMF.bind_map, PMF.bind_map,
      PMF.map_comp]
    simp only [Function.comp_def, runWith_pure, PMF.map]
    congr 1
    funext yLast
    congr 1
    have hfn : Fin.snoc (α := fun _ => List Bool) (fun i => List.ofFn (yPrev i))
        (List.ofFn yLast) = fun i => List.ofFn (Fin.snoc (α := fun _ => BitString σ)
          yPrev yLast i) := funext fun i =>
      Fin.lastCases (by simp only [Fin.snoc_last]) (fun _ => by simp only [Fin.snoc_castSucc]) i
    change (Fin.snoc _ _, _) =
      ((fun i => List.ofFn (Fin.snoc (α := fun _ => BitString σ) yPrev yLast i)),
        idxCache ks (fun i => List.ofFn (Fin.snoc (α := fun _ => BitString σ) yPrev yLast i)))
    refine Prod.ext hfn (funext fun q => ?_)
    dsimp only
    rcases eq_or_ne q (ks (Fin.last r)) with rfl | hq
    · rw [Function.update_self, idxCache_self hinj, Fin.snoc_last]
    · rw [Function.update_of_ne hq]
      by_cases hex : ∃ i : Fin r, Fin.init ks i = q
      · rcases hex with ⟨i, rfl⟩
        rw [idxCache_self hinj' i]
        dsimp only [Fin.init_def]
        rw [idxCache_self hinj i.castSucc, Fin.snoc_castSucc]
      · rw [idxCache_eq_none hex, idxCache_eq_none]
        rintro ⟨j, hj⟩
        cases j using Fin.lastCases with
        | last => exact hq hj.symm
        | cast i => exact hex ⟨i, hj⟩

end Cslib.Crypto.Protocols.BCS
