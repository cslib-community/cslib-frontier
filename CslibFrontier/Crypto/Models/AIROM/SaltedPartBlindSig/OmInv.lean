/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event

/-!
# Tag-Isolated Lazy-Challenge One-More Inversion (`OM-INV`) Games

This module defines the tight lazy-challenge tag-isolated one-more inversion (`OM-INV`) games in
both `BF-ROM` (`saltedPbsOmInvGame`, `saltedPbsZeroSignInvGame`) and pure `ROM` (`S = 0`:
`saltedPbsPureRomOmInvGame`, `saltedPbsPureRomZeroSignInvGame`), together with:

* `saltedPbsOmInvCheck_sound`: winning acceptance certifies `signedTags.count info + 1` pairwise
  distinct inverted challenge indices in `Fin N` under `fwd pk info`.
* `saltedPbsOmInvGame_zero_queries`, `saltedPbsZeroSignInvGame_zero_queries`: at `T = 0`, the
  inversion game returns `PMF.pure false`.
* `saltedPbsOmInvGame_empty_eq_pureRom`: on an empty bit-fixing oracle (`P = 0`), `BF-ROM`
  `saltedPbsOmInvGame` coincides with `saltedPbsPureRomOmInvGame`.
* `oneQueryConstOnline`, `succProbability_saltedPbsOmInvGame_oneQueryConst`: a genuine 1-RO-query
  sanity and `T = 1` non-vacuity witness succeeding with exact probability `1 / |G|`.
-/

namespace Cslib.Crypto.AIROM.SaltedPartBlindSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Lazy-Challenge Oracle, Acceptance Check, and Soundness -/

/-- Stateful lazy-challenge RO handler for tag-isolated one-more inversion: off-salt queries
(`q.salt != a`) are answered from `H0`, while distinct salt-`a` queries `(q.info, q.msg)` are
assigned sequential indices `0, 1, ..., N - 1` into the uniform challenge vector `y : Fin N -> G`.
-/
@[expose] public def saltedPbsOmInvOracle {Salt Info M G : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq M]
    (a : Salt) (H0 : SaltedPBSDomain Salt Info M → G) {N : ℕ} (y : Fin N → G) :
    SaltedPBSDomain Salt Info M → StateT (List (Info × M)) ProbComp G :=
  fun q roList =>
    if q.salt ≠ a then pure (H0 q, roList)
    else
      let key := (q.info, q.msg)
      if key ∈ roList then
        let idx := roList.idxOf key
        if hN : idx < N then pure (y ⟨idx, hN⟩, roList) else pure (0, roList)
      else
        if hN : roList.length < N then
          pure (y ⟨roList.length, hN⟩, roList ++ [key])
        else
          pure (0, roList)

/-- Tag-isolated one-more inversion acceptance check: requires `signedTags.count info + 1` pairwise
distinct messages, every `(info, msg)` present in `roList` with index `< N`, and every `sig.elem`
inverting `fwd pk info` on `y idx`. -/
@[expose] public def saltedPbsOmInvCheck {PK Salt Info M G : Type}
    [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    (fwd : PK → Info → G → G) (pk : PK) (a : Salt) {N : ℕ} (y : Fin N → G)
    (signedTags : List Info) (roList : List (Info × M))
    (info : Info) (items : List (SaltedPBSForgeItem M Salt Info G)) : Bool :=
  decide (items.length = signedTags.count info + 1 ∧
      (items.map SaltedPBSForgeItem.msg).Nodup) &&
    items.all fun ⟨msg, sig⟩ =>
      let key := (info, msg)
      if key ∈ roList then
        let idx := roList.idxOf key
        if hN : idx < N then
          saltedPbsSigMatches fwd pk a info (y ⟨idx, hN⟩) sig
        else false
      else false

/-- Soundness of `saltedPbsOmInvCheck`: acceptance certifies `signedTags.count info + 1` pairwise
distinct challenge indices in `Fin N` inverted under `fwd pk info`. -/
public theorem saltedPbsOmInvCheck_sound {PK Salt Info M G : Type}
    [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    (fwd : PK → Info → G → G) (pk : PK) (a : Salt) {N : ℕ} (y : Fin N → G)
    (signedTags : List Info) (roList : List (Info × M))
    (info : Info) (items : List (SaltedPBSForgeItem M Salt Info G))
    (hwin : saltedPbsOmInvCheck fwd pk a y signedTags roList info items = true) :
    items.length = signedTags.count info + 1 ∧
      (items.map fun item => roList.idxOf (info, item.msg)).Nodup ∧
      ∀ msg sig, ⟨msg, sig⟩ ∈ items → ∃ hN : roList.idxOf (info, msg) < N,
        sig.salt = a ∧ sig.info = info ∧
          fwd pk info sig.elem = y ⟨roList.idxOf (info, msg), hN⟩ := by
  simp only [saltedPbsOmInvCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwin
  obtain ⟨⟨hlen, hndMsg⟩, hall⟩ := hwin
  have hitem : ∀ msg sig, ⟨msg, sig⟩ ∈ items → (info, msg) ∈ roList ∧
      ∃ hN : roList.idxOf (info, msg) < N,
        sig.salt = a ∧ sig.info = info ∧
          fwd pk info sig.elem = y ⟨roList.idxOf (info, msg), hN⟩ := by
    intro msg sig hmem
    have h := hall ⟨msg, sig⟩ hmem
    split_ifs at h with hk hN
    · simp only [saltedPbsSigMatches, decide_eq_true_eq] at h
      exact ⟨hk, hN, h⟩
  refine ⟨hlen, ?_, fun msg sig hmem => (hitem msg sig hmem).2⟩
  have hpair : (items.map fun item => (info, item.msg)).Nodup := by
    have heq : (items.map fun item => (info, item.msg)) =
        (items.map SaltedPBSForgeItem.msg).map (info, ·) := by simp [List.map_map]
    rw [heq]
    exact hndMsg.map fun _ _ h => (Prod.mk.inj h).2
  have hmap : (items.map fun item => roList.idxOf (info, item.msg)) =
      (items.map fun item => (info, item.msg)).map roList.idxOf := by simp [List.map_map]
  rw [hmap, List.nodup_map_iff_inj_on hpair]
  intro p₁ hp₁ p₂ hp₂ hidx
  obtain ⟨⟨msg₁, sig₁⟩, hmem₁, rfl⟩ := List.mem_map.mp hp₁
  obtain ⟨⟨msg₂, sig₂⟩, hmem₂, rfl⟩ := List.mem_map.mp hp₂
  have hl₁ := List.idxOf_lt_length_iff.mpr (hitem msg₁ sig₁ hmem₁).1
  have hl₂ := List.idxOf_lt_length_iff.mpr (hitem msg₂ sig₂ hmem₂).1
  have he₁ := List.getElem_idxOf hl₁
  have he₂ := List.getElem_idxOf hl₂
  rw [← he₁, ← he₂]
  simp only [hidx]

/-! ### `OM-INV` Loop and `BF-ROM` / Pure-`ROM` Games -/

/-- Lazy-challenge tag-isolated one-more inversion loop: answers `.sign info blinded` via
`inv pk info blinded` (incrementing `signedTags` for `info`) and verifies `.forge info items`
against `y` via `saltedPbsOmInvCheck` using only `fwd`. -/
@[expose] public def saltedPbsOmInvLoop {PK Salt Info M G State : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    (fwd inv : PK → Info → G → G) (pk : PK) (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) {N : ℕ} (y : Fin N → G)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ℕ → List Info → List (Info × M) → Option (State × G) → ProbComp Bool
  | rem, signedTags, roList, st => do
    let (resp, roList') ←
      (ProbOracleComp.runState (B ⟨pk, a, st⟩) (saltedPbsOmInvOracle a H0 y)).run roList
    match resp with
    | .forge info items =>
      return saltedPbsOmInvCheck fwd pk a y signedTags roList' info items
    | .sign info blinded st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        saltedPbsOmInvLoop fwd inv pk a H0 y B rem' (info :: signedTags) roList'
          (some (st', inv pk info blinded))

/-- `BF-ROM` tag-isolated one-more inversion game: wraps the tight lazy-challenge inverter against
`P`-bit-fixing base oracle `O`, uniform `(pk, a)`, and `N = (q + 1) * T` uniform challenges in `G`.
Carries no adversary efficiency class or inverter efficiency witness, so bounding it directly is a
reduction step rather than a standalone computational one-more inversion assumption. -/
@[expose] public noncomputable def saltedPbsOmInvGame {PK Salt Info M G State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {P : ℕ} (fwd inv : PK → Info → G → G) (q T : ℕ)
    (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
    (B : SaltedPBSOnline PK Salt Info M G State) : Game :=
  (PMF.uniformOfFintype PK).bind fun pk =>
    (PMF.uniformOfFintype Salt).bind fun a =>
      O.toPMF.bind fun H0 =>
        (uniformOracle (Fin ((q + 1) * T)) G).bind fun y =>
          ProbComp.eval (saltedPbsOmInvLoop fwd inv pk a H0 y B q [] [] none)

/-- Pure-ROM (`S = 0`) tag-isolated one-more inversion game with uniform base oracle `H0` and no
bit-fixing budget `P`. -/
@[expose] public noncomputable def saltedPbsPureRomOmInvGame {PK Salt Info M G State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (fwd inv : PK → Info → G → G) (q T : ℕ)
    (A : SaltedPBSAdversary PK Salt Info M G State 0) : Game :=
  (PMF.uniformOfFintype PK).bind fun pk =>
    (PMF.uniformOfFintype Salt).bind fun a =>
      (uniformOracle (SaltedPBSDomain Salt Info M) G).bind fun H0 =>
        (uniformOracle (Fin ((q + 1) * T)) G).bind fun y =>
          ProbComp.eval
            (saltedPbsOmInvLoop fwd inv pk a H0 y (A.online fun _ => false) q [] [] none)

/-- Forward-only key-only (`q = 0`) target-inversion game in `BF-ROM` using only `fwd` (never any
inversion oracle). -/
@[expose] public noncomputable def saltedPbsZeroSignInvGame {PK Salt Info M G : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {P : ℕ} (fwd : PK → Info → G → G) (T : ℕ)
    (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
    (B : SaltedPBSKoaOnline PK Salt Info M G) : Game :=
  saltedPbsOmInvGame (State := Unit) fwd (fun _ _ _ => 0) 0 T O
    fun c => B (c.pk, c.salt) >>= fun out => pure (.forge out.info [⟨out.msg, out.sig⟩])

/-- Pure-ROM (`S = 0`) forward-only key-only (`q = 0`) target-inversion game. -/
@[expose] public noncomputable def saltedPbsPureRomZeroSignInvGame {PK Salt Info M G : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (fwd : PK → Info → G → G) (T : ℕ)
    (A : SaltedPBSKoaAdversary PK Salt Info M G 0) : Game :=
  (PMF.uniformOfFintype PK).bind fun pk =>
    (PMF.uniformOfFintype Salt).bind fun a =>
      (uniformOracle (SaltedPBSDomain Salt Info M) G).bind fun H0 =>
        (uniformOracle (Fin ((0 + 1) * T)) G).bind fun y =>
          ProbComp.eval (saltedPbsOmInvLoop (State := Unit) fwd (fun _ _ _ => 0) pk a H0 y
            (fun c => A.online (fun _ => false) (c.pk, c.salt) >>=
              fun out => pure (.forge out.info [⟨out.msg, out.sig⟩])) 0 [] [] none)

/-! ### Zero-Query, Pure-ROM, and 1-Query Sanity Properties -/

private theorem saltedPbsOmInvCheck_zero {PK Salt Info M G : Type}
    [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    (fwd : PK → Info → G → G) (pk : PK) (a : Salt) (y : Fin 0 → G)
    (signedTags : List Info) (roList : List (Info × M))
    (info : Info) (items : List (SaltedPBSForgeItem M Salt Info G)) :
    saltedPbsOmInvCheck fwd pk a y signedTags roList info items = false := by
  cases items with
  | nil => simp [saltedPbsOmInvCheck]
  | cons item rest => simp [saltedPbsOmInvCheck]

private theorem eval_saltedPbsOmInvLoop_zero {PK Salt Info M G State : Type}
    [AddCommGroup G] [DecidableEq Salt] [DecidableEq Info] [DecidableEq M] [DecidableEq G]
    (fwd inv : PK → Info → G → G) (pk : PK) (a : Salt)
    (H0 : SaltedPBSDomain Salt Info M → G) (y : Fin 0 → G)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    ∀ (rem : ℕ) (signedTags : List Info) (roList : List (Info × M)) (st : Option (State × G)),
      ProbComp.eval (saltedPbsOmInvLoop fwd inv pk a H0 y B rem signedTags roList st) =
        PMF.pure false
  | rem, signedTags, roList, st => by
    rw [saltedPbsOmInvLoop, ProbComp.eval_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun p _ => ?_).trans
      (PMF.bind_const _ _)
    rcases p with ⟨resp, roList'⟩
    cases resp with
    | forge info items =>
      simp only [saltedPbsOmInvCheck_zero, ProbComp.eval_pure]
    | sign info blinded st' =>
      cases rem with
      | zero => simp [ProbComp.eval_pure]
      | succ rem' =>
        exact eval_saltedPbsOmInvLoop_zero fwd inv pk a H0 y B rem' (info :: signedTags) roList'
          (some (st', inv pk info blinded))

/-- When `T = 0`, `saltedPbsOmInvGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedPbsOmInvGame_zero_queries {PK Salt Info M G State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {P : ℕ} (fwd inv : PK → Info → G → G) (q : ℕ)
    (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
    (B : SaltedPBSOnline PK Salt Info M G State) :
    saltedPbsOmInvGame fwd inv q 0 O B = PMF.pure false := by
  unfold saltedPbsOmInvGame
  have h0 : (q + 1) * 0 = 0 := Nat.mul_zero (q + 1)
  cases h0
  simp_rw [eval_saltedPbsOmInvLoop_zero, PMF.bind_const]

/-- When `T = 0`, `saltedPbsZeroSignInvGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedPbsZeroSignInvGame_zero_queries {PK Salt Info M G : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {P : ℕ} (fwd : PK → Info → G → G)
    (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
    (B : SaltedPBSKoaOnline PK Salt Info M G) :
    saltedPbsZeroSignInvGame fwd 0 O B = PMF.pure false :=
  saltedPbsOmInvGame_zero_queries fwd (fun _ _ _ => 0) 0 O _

/-- When `O` has no fixed points, `saltedPbsOmInvGame` equals `saltedPbsPureRomOmInvGame`. -/
public theorem saltedPbsOmInvGame_empty_eq_pureRom {PK Salt Info M G State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {P : ℕ} (fwd inv : PK → Info → G → G) (q T : ℕ) (v₀ : SaltedPBSDomain Salt Info M → G)
    (A : SaltedPBSAdversary PK Salt Info M G State 0) :
    saltedPbsOmInvGame fwd inv q T
        (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
        (A.online fun _ => false) =
      saltedPbsPureRomOmInvGame fwd inv q T A := by
  unfold saltedPbsOmInvGame saltedPbsPureRomOmInvGame
  simp_rw [BitFixingOracle.toPMF_empty_eq_uniformOracle]

/-- When `O` has no fixed points, `saltedPbsZeroSignInvGame` equals
`saltedPbsPureRomZeroSignInvGame`. -/
public theorem saltedPbsZeroSignInvGame_empty_eq_pureRom {PK Salt Info M G : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {P : ℕ} (fwd : PK → Info → G → G) (T : ℕ) (v₀ : SaltedPBSDomain Salt Info M → G)
    (A : SaltedPBSKoaAdversary PK Salt Info M G 0) :
    saltedPbsZeroSignInvGame fwd T
        (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
        (A.online fun _ => false) =
      saltedPbsPureRomZeroSignInvGame fwd T A := by
  unfold saltedPbsZeroSignInvGame saltedPbsOmInvGame saltedPbsPureRomZeroSignInvGame
  simp_rw [BitFixingOracle.toPMF_empty_eq_uniformOracle]

/-- Genuine 1-RO-query constant-guess online adversary: queries `<salt, info0, m0>` once and
submits `<m0, <salt, info0, x0>>` as a single forgery item. -/
@[expose] public noncomputable def oneQueryConstOnline {PK Salt Info M G State : Type}
    (info₀ : Info) (m₀ : M) (x₀ : G) : SaltedPBSOnline PK Salt Info M G State :=
  fun c => do
    let _ ← ProbOracleComp.query ⟨c.salt, info₀, m₀⟩
    return .forge info₀ [⟨m₀, ⟨c.salt, info₀, x₀⟩⟩]

/-- `oneQueryConstOnline` makes at most `1` random-oracle query per round. -/
@[simp] public theorem isQueryBounded_oneQueryConstOnline {PK Salt Info M G State : Type}
    (info₀ : Info) (m₀ : M) (x₀ : G) (c : SaltedPBSChallenge PK Salt Info G State) :
    (oneQueryConstOnline (State := State) info₀ m₀ x₀ c).IsQueryBounded 1 :=
  (IsQueryBounded.query (spec := fun _ : SaltedPBSDomain Salt Info M => G)
    ⟨c.salt, info₀, m₀⟩).bind (m := 0) fun _ => .pure _ 0

/-- Sanity and `T = 1` non-vacuity witness: `oneQueryConstOnline` succeeds in `saltedPbsOmInvGame`
with exact probability `1 / |G|` for every `T >= 1`, `q`, `P`, `O`, `fwd`, `inv`. -/
public theorem succProbability_saltedPbsOmInvGame_oneQueryConst {PK Salt Info M G State : Type}
    [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {P q T : ℕ} (hT : 0 < T) (fwd inv : PK → Info → G → G)
    (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P)
    (info₀ : Info) (m₀ : M) (x₀ : G) :
    (Game.succProbability (saltedPbsOmInvGame (State := State) fwd inv q T O
      (oneQueryConstOnline info₀ m₀ x₀)) : ℝ) = 1 / (Fintype.card G : ℝ) := by
  have hN : 0 < (q + 1) * T := Nat.mul_pos (Nat.succ_pos q) hT
  have hloop (pk : PK) (a : Salt) (H0 : SaltedPBSDomain Salt Info M → G)
      (y : Fin ((q + 1) * T) → G) :
      ProbComp.eval (saltedPbsOmInvLoop (State := State) fwd inv pk a H0 y
        (oneQueryConstOnline info₀ m₀ x₀) q [] [] none) =
        PMF.pure (decide (fwd pk info₀ x₀ = y ⟨0, hN⟩)) := by
    have hor : (saltedPbsOmInvOracle a H0 y ⟨a, info₀, m₀⟩).run [] =
        pure (y ⟨0, hN⟩, [(info₀, m₀)]) := by
      simp [saltedPbsOmInvOracle, StateT.run, hN]
    rw [saltedPbsOmInvLoop]
    simp only [oneQueryConstOnline, runState_bind, runState_query, runState_pure, StateT.run_bind,
      StateT.run_pure, hor, pure_bind, saltedPbsOmInvCheck, saltedPbsSigMatches, List.length_cons,
      List.length_nil, List.count_nil, List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_self, decide_true, Bool.true_and, List.all_cons,
      List.all_nil, Bool.and_true, List.mem_cons, true_or, ↓reduceIte, List.idxOf_cons_self, hN,
      ↓reduceDIte, true_and, ProbComp.eval_pure]
  have hy (pk : PK) :
      (∑ y : Fin ((q + 1) * T) → G, (uniformOracle (Fin ((q + 1) * T)) G y).toReal *
        (PMF.pure (decide (fwd pk info₀ x₀ = y ⟨0, hN⟩)) true).toReal) =
        1 / (Fintype.card G : ℝ) := by
    have hcyl := uniformOracle_cylinder_toReal (D := Fin ((q + 1) * T)) (R := G)
      {⟨0, hN⟩} (fun _ => fwd pk info₀ x₀)
    rw [Probability.PMF.toOuterMeasure_apply_toReal] at hcyl
    simp only [Finset.card_singleton, pow_one, Finset.mem_singleton, forall_eq] at hcyl
    rw [← hcyl]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y ⟨0, hN⟩ = fwd pk info₀ x₀
    · have hm : y ∈ {f : Fin ((q + 1) * T) → G | f ⟨0, hN⟩ = fwd pk info₀ x₀} := h
      rw [ite_eq_left hm, h]
      simp
    · have hm : y ∉ {f : Fin ((q + 1) * T) → G | f ⟨0, hN⟩ = fwd pk info₀ x₀} := h
      rw [ite_eq_right hm]
      simp [Ne.symm h]
  rw [Game.coe_succProbability, saltedPbsOmInvGame]
  simp_rw [hloop, Probability.PMF.bind_apply_toReal, hy, ← Finset.sum_mul,
    Probability.PMF.sum_toReal, one_mul]

end Cslib.Crypto.AIROM.SaltedPartBlindSig
