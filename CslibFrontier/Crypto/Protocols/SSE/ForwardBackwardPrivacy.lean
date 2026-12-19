/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.Concrete
public import CslibFrontier.Crypto.Protocols.SSE.CounterConstruction

import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.LinarithCast

/-!
# Forward/Backward-Private SSE Witnesses and Unified ORAM Access Obliviousness

Top-level hub for dynamic forward- and backward-private Searchable Symmetric Encryption
(re-exporting `CslibFrontier.Crypto.Protocols.SSE.Core` and
`CslibFrontier.Crypto.Protocols.SSE.CounterConstruction`), paired with:
1. Checked file-injection attack separation against naive deterministic-token dynamic SSE
   (`naiveDetSSE`, `fileInjectionSameAdv`, `fileInjectionDiffAdv`; [ZhangKatzPapamanthou2016],
   [Bost2016]) and a checked non-vacuity witness for `counterIdealSSE`.
2. A unified scheme-parametric `ORAMAccessScheme` access-pattern obliviousness framework
   (`AdaptiveSchedule`, `ORAMAdversary`, `oramAccessGameLeft`, `oramAccessGameRight`,
   `AccessPatternOblivious`) connecting directly to `Cslib.Crypto.Protocols.ORAM.PathORAM`
   ([StefanovEtAl2013], [StefanovEtAl2018]), together with a checked advantage-`1` negative attack
   witness on direct-access RAM (`directAccessRAMScheme`) and a checked non-vacuity witness for
   Path ORAM.

## Main definitions

* `Cslib.Crypto.Protocols.SSE.NaiveDetUpdateMsg`, `NaiveDetSearchMsg`, `NaiveDetServerState`,
  `naiveDetSSE`, `fileInjectionAdversary`, `fileInjectionSameAdv`, `fileInjectionDiffAdv`:
  deterministic-token dynamic SSE and concrete file-injection adversaries.
* `Cslib.Crypto.Protocols.ORAM.AdaptiveSchedule`, `ORAMStepOut`, `ORAMRunOut`, `ORAMAccessScheme`,
  `evalMemAdaptive`, `ORAMAccessScheme.IsCorrect`, `ORAMAdversary`, `oramAccessGameLeft`,
  `oramAccessGameRight`, `AccessPatternObliviousWithError`, `AccessPatternOblivious`: unified
  scheme-level ORAM correctness and adaptive/non-adaptive access-pattern obliviousness.
* `Cslib.Crypto.Protocols.ORAM.pathORAMAccessScheme`: `PathORAM` wrapped into `ORAMAccessScheme`.
* `Cslib.Crypto.Protocols.ORAM.directAccessRAMScheme`, `directAccessAdversary`: naive direct-access
  RAM and its single-step distinguisher.

## Main results

* `Cslib.Crypto.Protocols.SSE.naiveDetSSE_correct`: `naiveDetSSE` is 100% functionally correct.
* `Cslib.Crypto.Protocols.SSE.naiveDetSSE_fileInjection_real_advantage`,
  `Cslib.Crypto.Protocols.SSE.naiveDetSSE_fileInjection_sum_advantage`,
  `Cslib.Crypto.Protocols.SSE.naiveDetSSE_fileInjection_max_advantage`,
  `Cslib.Crypto.Protocols.SSE.not_forwardPrivate_naiveDetSSE`,
  `Cslib.Crypto.Protocols.SSE.not_lAdaptiveSecureWithError_naiveDetSSE`: exact advantage-`1`
  real-world file-injection separation, exact sum `= 1` / max `≥ 1/2` against every forward-private
  simulator, and refutations of `ForwardPrivate` and `LAdaptiveSecureWithError` for `naiveDetSSE`.
* `Cslib.Crypto.Protocols.SSE.deletedDocAdversary`,
  `Cslib.Crypto.Protocols.SSE.counterIdealSSE_deletedDoc_real_advantage`,
  `Cslib.Crypto.Protocols.SSE.counterIdealSSE_bpIII_sum_advantage`,
  `Cslib.Crypto.Protocols.SSE.not_lAdaptiveSecure_bpIII_counterIdealSSE`: game-level separation
  showing forward-private `counterIdealSSE` is not even Type-III backward-private.
* `Cslib.Crypto.Protocols.SSE.counterIdealSSE_nonvacuity_witness`,
  `Cslib.Crypto.Protocols.SSE.counterPRFSSE_nonvacuity_witness`: concrete checked non-vacuity
  witnesses for ideal and PRF-instantiated counter dynamic SSE.
* `Cslib.Crypto.Protocols.ORAM.pathORAMAccessScheme_correct`,
  `Cslib.Crypto.Protocols.ORAM.pathORAMAccessScheme_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.ORAM.pathORAMAccessScheme_accessPatternOblivious`,
  `Cslib.Crypto.Protocols.ORAM.pathORAMAccessScheme_stash_overflow_bound`: exact correctness, exact
  `Game.advantage = 0` adaptive/non-adaptive access-pattern obliviousness, and stash-overflow bound
  `42 * (3 / 5) ^ R` for Path ORAM in the unified framework.
* `Cslib.Crypto.Protocols.ORAM.directAccessRAMScheme_correct`,
  `Cslib.Crypto.Protocols.ORAM.directAccessRAM_advantage_eq_one`,
  `Cslib.Crypto.Protocols.ORAM.not_accessPatternOblivious_directAccessRAM`,
  `Cslib.Crypto.Protocols.ORAM.pathORAMAccessScheme_nonvacuity_witness`: checked advantage-`1`
  negative attack witness for direct-access RAM and concrete Path ORAM non-vacuity witness.

## Scope

* `pathORAMAccessScheme` wraps the pre-populated leaf-index-only Path ORAM model of
  `Cslib.Crypto.Protocols.ORAM.PathORAM` (unencrypted, unpadded buckets; pre-populated
  `initPathORAMState`) and exposes accessed leaf indices in `Fin (2 ^ L)`.

## References

* [CurtmolaGarayKamaraOstrovsky2006] Reza Curtmola, Juan Garay, Seny Kamara, and Rafail Ostrovsky,
  *Searchable Symmetric Encryption: Improved Definitions and Efficient Constructions*, ACM CCS 2006.
* [Bost2016] Raphaël Bost, *Σoφoς: Forward Secure Searchable Encryption*, ACM CCS 2016.
* [BostMinaudOhrimenko2017] Raphaël Bost, Brice Minaud, and Olga Ohrimenko, *Forward and Backward
  Private Searchable Encryption from Constrained Cryptographic Primitives*, ACM CCS 2017.
* [ZhangKatzPapamanthou2016] Yupeng Zhang, Jonathan Katz, and Charalampos Papamanthou, *All Your
  Queries Are Belong to Us: The Power of File-Injection Attacks on Searchable Encryption*, USENIX
  Security 2016.
* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher, Ling Ren,
  Xiangyao Yu, and Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM Protocol*, ACM
  CCS 2013.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan, Christopher W.
  Fletcher, Ling Ren, Xiangyao Yu, and Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious
  RAM Protocol*, J. ACM 65(4), 2018.
-/

public section

namespace Cslib.Crypto.Protocols.SSE

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Checked File-Injection Attack Witness and Non-Vacuity Witness -/

/-- Server-visible update message of the naive deterministic-token SSE: leaks the deterministic
keyword token `token` alongside `(kind, docId)`. -/
@[ext]
structure NaiveDetUpdateMsg (Tag Id : Type) where
  /-- Deterministic keyword token reused across updates and searches. -/
  token : Tag
  /-- Update kind (`add` or `del`). -/
  kind : UpdateKind
  /-- Updated document identifier. -/
  docId : Id
  deriving DecidableEq, Repr

/-- Server-visible search message of the naive deterministic-token SSE: leaks the deterministic
keyword token `token`. -/
@[ext]
structure NaiveDetSearchMsg (Tag : Type) where
  /-- Deterministic keyword token queried at the server. -/
  token : Tag
  deriving DecidableEq, Repr

/-- Server state of the naive deterministic-token SSE: inverted index keyed directly by
deterministic keyword tokens `Tag`. -/
structure NaiveDetServerState (Tag Id : Type) where
  /-- Map from deterministic keyword tokens to matching document sets. -/
  index : Tag → Finset Id

/-- **Naive deterministic-token dynamic SSE (`naiveDetSSE`)**: derives a fixed deterministic token
`tok w` (for an injective token map `tok : W ↪ Tag`) and reuses `tok w` on both `update` and
`search`. Functionally exact on every initial database, yet trivially broken by file injection. -/
@[expose] noncomputable def naiveDetSSE {W Id Tag : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag) :
    DynamicSSEScheme W Id Unit (NaiveDetUpdateMsg Tag Id) (NaiveDetSearchMsg Tag) where
  ClientState := Unit
  ServerState := NaiveDetServerState Tag Id
  setup db₀ :=
    let idx : Tag → Finset Id := fun t =>
      (db₀.entries.filter fun p => tok p.1 = t).image Prod.snd
    PMF.pure ⟨(), ⟨idx⟩, ()⟩
  update _ sSt kind w ind :=
    let t := tok w
    let updated := match kind with
      | .add => insert ind (sSt.index t)
      | .del => (sSt.index t).erase ind
    PMF.pure ⟨(), ⟨Function.update sSt.index t updated⟩, ⟨t, kind, ind⟩⟩
  search _ sSt w :=
    let t := tok w
    PMF.pure ⟨sSt.index t, (), sSt, ⟨t⟩⟩

private lemma naiveDetSSE_evalOps_eq {W Id Tag : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag)
    (db : Database W Id) (sSt : NaiveDetServerState Tag Id)
    (hinv : ∀ w, sSt.index (tok w) = db.docs w) (ops : List (SSEOp W Id)) :
    (naiveDetSSE tok).evalOps () sSt ops = PMF.pure (db.evalResults ops) := by
  induction ops generalizing db sSt with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | search w =>
      have hstep : (naiveDetSSE tok).search () sSt w =
          PMF.pure ⟨sSt.index (tok w), (), sSt, ⟨tok w⟩⟩ := rfl
      simp only [DynamicSSEScheme.evalOps, hstep, PMF.pure_bind, hinv w,
        ih db sSt hinv, PMF.pure_map, Database.evalResults_cons_search]
    | update kind w ind =>
      let sSt' : NaiveDetServerState Tag Id :=
        ⟨Function.update sSt.index (tok w)
          (match kind with
            | .add => insert ind (sSt.index (tok w))
            | .del => (sSt.index (tok w)).erase ind)⟩
      have hinv' : ∀ w', sSt'.index (tok w') = (db.applyOp (.update kind w ind)).docs w' :=
        fun w' => by
          by_cases hw : w' = w
          · subst hw
            cases kind <;> simp [sSt', Function.update, hinv w']
          · have htne : tok w' ≠ tok w := fun h => hw (tok.injective h)
            cases kind <;> simp [sSt', Function.update, htne, hw, hinv w']
      have hstep : (naiveDetSSE tok).update () sSt kind w ind =
          PMF.pure ⟨(), sSt', ⟨tok w, kind, ind⟩⟩ := rfl
      simp only [DynamicSSEScheme.evalOps, hstep, PMF.pure_bind,
        ih (db.applyOp (.update kind w ind)) sSt' hinv', PMF.pure_map,
        Database.evalResults_cons_update]

/-- `naiveDetSSE` is 100% functionally correct on every initial database `db₀`. -/
theorem naiveDetSSE_correct {W Id Tag : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag) (db₀ : Database W Id) :
    (naiveDetSSE (Id := Id) tok).IsCorrectOn db₀ := by
  intro ops res hres
  have hinit : ∀ w, ((db₀.entries.filter fun p => tok p.1 = tok w).image Prod.snd) =
      db₀.docs w := fun w => by
    ext x
    simp [tok.injective.eq_iff]
  have hrun : (naiveDetSSE tok).runResults db₀ ops = PMF.pure (db₀.evalResults ops) := by
    simp only [DynamicSSEScheme.runResults, naiveDetSSE, PMF.pure_bind]
    exact naiveDetSSE_evalOps_eq tok db₀ _ hinit ops
  rw [hrun, PMF.mem_support_pure_iff] at hres
  exact hres

/-- File-injection attack adversary ([ZhangKatzPapamanthou2016], [Bost2016]): searches keyword
`wSearch`, then injects document `ind₀` under keyword `wInject`, and outputs `true` iff the update
token matches the prior search token. -/
@[expose] def fileInjectionAdversary {W Id Tag : Type} [DecidableEq Tag]
    (wSearch wInject : W) (ind₀ : Id) :
    SSEAdversary W Id Unit (NaiveDetUpdateMsg Tag Id) (NaiveDetSearchMsg Tag) where
  initDB := Database.empty
  numSteps := 2
  nextOp _ views :=
    if views.length = 0 then .search wSearch else .add wInject ind₀
  distinguish tr :=
    pure <| match tr.stepViews with
      | [.search sMsg, .update uMsg] => decide (uMsg.token = sMsg.token)
      | _ => false

/-- File-injection adversary injecting under the same keyword `w₀` that was previously searched. -/
abbrev fileInjectionSameAdv {W Id Tag : Type} [DecidableEq Tag] (w₀ : W) (ind₀ : Id) :
    SSEAdversary W Id Unit (NaiveDetUpdateMsg Tag Id) (NaiveDetSearchMsg Tag) :=
  fileInjectionAdversary w₀ w₀ ind₀

/-- File-injection adversary injecting under a distinct keyword `w₁ ≠ w₀` after searching `w₀`. -/
abbrev fileInjectionDiffAdv {W Id Tag : Type} [DecidableEq Tag] (w₀ w₁ : W) (ind₀ : Id) :
    SSEAdversary W Id Unit (NaiveDetUpdateMsg Tag Id) (NaiveDetSearchMsg Tag) :=
  fileInjectionAdversary w₀ w₁ ind₀

/-- In `naiveDetSSE`, searching `w₀` then injecting under `w₀` always matches (`PMF.pure true`). -/
theorem sseRealGame_naiveDetSSE_same {W Id Tag : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag) (w₀ : W) (ind₀ : Id) :
    sseRealGame (naiveDetSSE tok) (fileInjectionSameAdv w₀ ind₀) = PMF.pure true := by
  simp [sseRealGame, sseRealTranscript, sseRealSteps, naiveDetSSE, fileInjectionSameAdv,
    fileInjectionAdversary]

/-- In `naiveDetSSE`, searching `w₀` then injecting under `w₁ ≠ w₀` never matches
(`PMF.pure false`). -/
theorem sseRealGame_naiveDetSSE_diff {W Id Tag : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag)
    {w₀ w₁ : W} (hne : w₀ ≠ w₁) (ind₀ : Id) :
    sseRealGame (naiveDetSSE tok) (fileInjectionDiffAdv w₀ w₁ ind₀) = PMF.pure false := by
  have htne : tok w₁ ≠ tok w₀ := fun h => hne (tok.injective h).symm
  simp [sseRealGame, sseRealTranscript, sseRealSteps, naiveDetSSE, fileInjectionDiffAdv,
    fileInjectionAdversary, htne]

/-- **Checked file-injection real-world separation (`Game.advantage = 1`)**: `naiveDetSSE` allows
the file-injection adversary to distinguish injecting under `w₀` vs `w₁ ≠ w₀` with exact advantage
`1`. -/
theorem naiveDetSSE_fileInjection_real_advantage {W Id Tag : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag)
    {w₀ w₁ : W} (hne : w₀ ≠ w₁) (ind₀ : Id) :
    Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionSameAdv w₀ ind₀))
      (sseRealGame (naiveDetSSE tok) (fileInjectionDiffAdv w₀ w₁ ind₀)) = 1 := by
  rw [sseRealGame_naiveDetSSE_same, sseRealGame_naiveDetSSE_diff tok hne]
  simp [Game.succProbability]

/-- Under ANY forward-private leakage profile `L` and ANY simulator `S`, the ideal games for
`fileInjectionSameAdv w₀ ind₀` and `fileInjectionDiffAdv w₀ w₁ ind₀` are identically distributed
(because `L.lUpdate` is independent of the injected keyword). -/
theorem sseIdealGame_fileInjection_eq_of_forwardPrivate
    {W Id Tag LSetup LSearch LUpdate : Type} [DecidableEq Tag]
    {L : LeakageProfile W Id LSetup LSearch LUpdate} (hfp : IsForwardPrivateLeakage L)
    (S : SSESimulator LSetup LSearch LUpdate Unit (NaiveDetUpdateMsg Tag Id)
      (NaiveDetSearchMsg Tag))
    (w₀ w₁ : W) (ind₀ : Id) :
    sseIdealGame L S (fileInjectionSameAdv w₀ ind₀) =
      sseIdealGame L S (fileInjectionDiffAdv w₀ w₁ ind₀) := by
  have hlu : L.lUpdate Database.empty [.search w₀] .add w₀ ind₀ =
      L.lUpdate Database.empty [.search w₀] .add w₁ ind₀ :=
    hfp Database.empty Database.empty [.search w₀] [.search w₀] .add w₀ w₁ ind₀
  simp only [sseIdealGame, sseIdealTranscript, sseIdealSteps, fileInjectionSameAdv,
    fileInjectionDiffAdv, fileInjectionAdversary, List.length_nil, ↓reduceIte,
    List.nil_append, List.length_singleton, Nat.one_ne_zero, hlu]

/-- **Exact simulation-advantage sum `= 1` against EVERY forward-private simulator**: for any
forward-private leakage profile `L` and any simulator `S`, the real-vs-ideal advantages on
`fileInjectionSameAdv` and `fileInjectionDiffAdv` sum to exactly `1` (hence at least one achieves
advantage `≥ 1 / 2`). -/
theorem naiveDetSSE_fileInjection_sum_advantage
    {W Id Tag LSetup LSearch LUpdate : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag)
    {L : LeakageProfile W Id LSetup LSearch LUpdate} (hfp : IsForwardPrivateLeakage L)
    (S : SSESimulator LSetup LSearch LUpdate Unit (NaiveDetUpdateMsg Tag Id)
      (NaiveDetSearchMsg Tag))
    {w₀ w₁ : W} (hne : w₀ ≠ w₁) (ind₀ : Id) :
    Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionSameAdv w₀ ind₀))
        (sseIdealGame L S (fileInjectionSameAdv w₀ ind₀)) +
      Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionDiffAdv w₀ w₁ ind₀))
        (sseIdealGame L S (fileInjectionDiffAdv w₀ w₁ ind₀)) = 1 := by
  rw [sseRealGame_naiveDetSSE_same, sseRealGame_naiveDetSSE_diff tok hne,
    ← sseIdealGame_fileInjection_eq_of_forwardPrivate hfp S w₀ w₁ ind₀,
    Game.advantage_pure_true_left, Game.advantage_pure_false_left, add_comm,
    Game.succProbability_add_failProbability]

/-- **Sharp `≥ 1 / 2` max-advantage lower bound against EVERY forward-private simulator**. -/
theorem naiveDetSSE_fileInjection_max_advantage
    {W Id Tag LSetup LSearch LUpdate : Type}
    [DecidableEq Id] [DecidableEq Tag] (tok : W ↪ Tag)
    {L : LeakageProfile W Id LSetup LSearch LUpdate} (hfp : IsForwardPrivateLeakage L)
    (S : SSESimulator LSetup LSearch LUpdate Unit (NaiveDetUpdateMsg Tag Id)
      (NaiveDetSearchMsg Tag))
    {w₀ w₁ : W} (hne : w₀ ≠ w₁) (ind₀ : Id) :
    (1 / 2 : ℝ≥0) ≤
      max (Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionSameAdv w₀ ind₀))
            (sseIdealGame L S (fileInjectionSameAdv w₀ ind₀)))
          (Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionDiffAdv w₀ w₁ ind₀))
            (sseIdealGame L S (fileInjectionDiffAdv w₀ w₁ ind₀))) := by
  let a := Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionSameAdv w₀ ind₀))
    (sseIdealGame L S (fileInjectionSameAdv w₀ ind₀))
  let b := Game.advantage (sseRealGame (naiveDetSSE tok) (fileInjectionDiffAdv w₀ w₁ ind₀))
    (sseIdealGame L S (fileInjectionDiffAdv w₀ w₁ ind₀))
  have hsum : a + b = 1 := naiveDetSSE_fileInjection_sum_advantage tok hfp S hne ind₀
  rw [← NNReal.coe_le_coe]
  change ((1 / 2 : ℝ≥0) : ℝ) ≤ (max a b : ℝ)
  cast_linarith [hsum, le_max_left a b, le_max_right a b]

/-- **Refutation of `ForwardPrivate` for `naiveDetSSE`**: no forward-private leakage profile `L`
makes `naiveDetSSE` `L`-adaptively secure against any adversary class admitting the two constant
file-injection adversary families `fileInjectionSameAdv` and `fileInjectionDiffAdv`. -/
theorem not_forwardPrivate_naiveDetSSE
    {W Id Tag LSetup LSearch LUpdate : ℕ → Type}
    [∀ n, DecidableEq (Id n)] [∀ n, DecidableEq (Tag n)]
    (tok : ∀ n, W n ↪ Tag n)
    (L : ∀ n, LeakageProfile (W n) (Id n) (LSetup n) (LSearch n) (LUpdate n))
    (w₀ w₁ : ∀ n, W n) (hne : ∀ n, w₀ n ≠ w₁ n) (ind₀ : ∀ n, Id n)
    {Admissible : (∀ n, SSEAdversary (W n) (Id n) Unit
      (NaiveDetUpdateMsg (Tag n) (Id n)) (NaiveDetSearchMsg (Tag n))) → Prop}
    (hSame : Admissible fun n => fileInjectionSameAdv (w₀ n) (ind₀ n))
    (hDiff : Admissible fun n => fileInjectionDiffAdv (w₀ n) (w₁ n) (ind₀ n)) :
    ¬ ForwardPrivate (fun n => naiveDetSSE (tok n)) L Admissible := by
  rintro ⟨hfp, S, hS⟩
  have hneg : Negligible (fun n =>
      Game.advantage (sseRealGame (naiveDetSSE (tok n)) (fileInjectionSameAdv (w₀ n) (ind₀ n)))
        (sseIdealGame (L n) (S n) (fileInjectionSameAdv (w₀ n) (ind₀ n))) +
      Game.advantage (sseRealGame (naiveDetSSE (tok n))
        (fileInjectionDiffAdv (w₀ n) (w₁ n) (ind₀ n)))
        (sseIdealGame (L n) (S n) (fileInjectionDiffAdv (w₀ n) (w₁ n) (ind₀ n)))) :=
    (hS _ hSame).add (hS _ hDiff)
  have hone : Negligible (fun _ : ℕ => (1 : ℝ≥0)) :=
    hneg.congr fun n =>
      naiveDetSSE_fileInjection_sum_advantage (tok n) (hfp n) (S n) (hne n) (ind₀ n)
  exact not_negligible_const one_ne_zero hone

/-- **Refutation of concrete `LAdaptiveSecureWithError` for `naiveDetSSE`**: for any forward-private
leakage profile family `L` and error schedule `ε` falling strictly below `1 / 2` at some parameter,
`naiveDetSSE` cannot satisfy `LAdaptiveSecureWithError`. -/
theorem not_lAdaptiveSecureWithError_naiveDetSSE
    {W Id Tag LSetup LSearch LUpdate : ℕ → Type}
    [∀ n, DecidableEq (Id n)] [∀ n, DecidableEq (Tag n)]
    (tok : ∀ n, W n ↪ Tag n)
    (L : ∀ n, LeakageProfile (W n) (Id n) (LSetup n) (LSearch n) (LUpdate n))
    (hfp : ∀ n, IsForwardPrivateLeakage (L n))
    (w₀ w₁ : ∀ n, W n) (hne : ∀ n, w₀ n ≠ w₁ n) (ind₀ : ∀ n, Id n)
    {Admissible : (∀ n, SSEAdversary (W n) (Id n) Unit
      (NaiveDetUpdateMsg (Tag n) (Id n)) (NaiveDetSearchMsg (Tag n))) → Prop}
    (hSame : Admissible fun n => fileInjectionSameAdv (w₀ n) (ind₀ n))
    (hDiff : Admissible fun n => fileInjectionDiffAdv (w₀ n) (w₁ n) (ind₀ n))
    {ε : ℕ → ℝ≥0} (hε : ∃ n, ε n < 1 / 2) :
    ¬ LAdaptiveSecureWithError (fun n => naiveDetSSE (tok n)) L Admissible ε := by
  rintro ⟨S, hS⟩
  rcases hε with ⟨n, hn⟩
  have hmax := naiveDetSSE_fileInjection_max_advantage (tok n) (hfp n) (S n) (hne n) (ind₀ n)
  exact not_lt_of_ge (hmax.trans (max_le (hS _ hSame n) (hS _ hDiff n))) hn

/-! ### Game-Level Separation: Forward-Private `counterIdealSSE` Is Not Backward-Private -/

/-- Three-step backward-privacy attack adversary against counter-based SSE: inserts `indTarget`
under `w₀`, immediately deletes `indTarget` under `w₀`, searches `w₀`, and unmasks the first update
entry using the first revealed search token to test whether the deleted document was `indProbe`. -/
@[expose] def deletedDocAdversary {W Id Tag Mask : Type}
    [DecidableEq Id] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (w₀ : W) (indTarget indProbe : Id) :
    SSEAdversary W Id Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask)) where
  initDB := Database.empty
  numSteps := 3
  nextOp _ views :=
    if views.length = 0 then .add w₀ indTarget
    else if views.length = 1 then .del w₀ indTarget
    else .search w₀
  distinguish tr :=
    pure <| match tr.stepViews with
      | [.update e₀, .update _, .search (tok₀ :: _)] =>
        decide (codec.decode (e₀.ciphertext - tok₀.mask) = (.add, indProbe))
      | _ => false

/-- In `counterIdealSSE`, searching after inserting and deleting `ind₀` reveals `ind₀` with
probability `1` (regardless of tag collisions). -/
theorem sseRealGame_counterIdealSSE_deletedDoc_match {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (w₀ : W) (ind₀ : Id) :
    sseRealGame (counterIdealSSE (Tag := Tag) codec) (deletedDocAdversary codec w₀ ind₀ ind₀) =
      PMF.pure true := by
  simp [sseRealGame, sseRealTranscript, sseRealSteps, counterIdealSSE, deletedDocAdversary,
    codec.decode_encode]

/-- In `counterIdealSSE`, inserting and deleting `ind₁ ≠ ind₀` yields `PMF.pure false` when probing
for `ind₀`. -/
theorem sseRealGame_counterIdealSSE_deletedDoc_mismatch {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (w₀ : W)
    {ind₀ ind₁ : Id} (hne : ind₀ ≠ ind₁) :
    sseRealGame (counterIdealSSE (Tag := Tag) codec) (deletedDocAdversary codec w₀ ind₁ ind₀) =
      PMF.pure false := by
  simp [sseRealGame, sseRealTranscript, sseRealSteps, counterIdealSSE, deletedDocAdversary,
    codec.decode_encode, hne.symm]

/-- **Checked backward-privacy real-world separation (`Game.advantage = 1`)**: `deletedDocAdversary`
recovers deleted document identifiers in `counterIdealSSE` with exact advantage `1`. -/
theorem counterIdealSSE_deletedDoc_real_advantage {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (w₀ : W)
    {ind₀ ind₁ : Id} (hne : ind₀ ≠ ind₁) :
    Game.advantage
        (sseRealGame (counterIdealSSE (Tag := Tag) codec)
          (deletedDocAdversary codec w₀ ind₀ ind₀))
        (sseRealGame (counterIdealSSE (Tag := Tag) codec)
          (deletedDocAdversary codec w₀ ind₁ ind₀)) = 1 := by
  rw [sseRealGame_counterIdealSSE_deletedDoc_match,
    sseRealGame_counterIdealSSE_deletedDoc_mismatch codec w₀ hne]
  simp [Game.succProbability]

/-- Under Type-III backward-private leakage `bpIIILeakage`, inserting and deleting `ind₀` vs.
`ind₁` under `w₀` followed by searching `w₀` produces the exact same `(lSetup, lUpdate, lSearch)`
leakage stream, so every stateful simulator `S` yields identical ideal games. -/
theorem sseIdealGame_bpIII_deletedDoc_eq {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask)
    (S : SSESimulator ℕ (BPLeakageIII Id) UpdateKind Unit (CounterEntry Tag Mask)
      (List (CounterToken Tag Mask)))
    (w₀ : W) (ind₀ ind₁ : Id) :
    sseIdealGame (bpIIILeakage W Id) S (deletedDocAdversary codec w₀ ind₀ ind₀) =
      sseIdealGame (bpIIILeakage W Id) S (deletedDocAdversary codec w₀ ind₁ ind₀) := by
  have hls : (bpIIILeakage W Id).lSearch Database.empty [.add w₀ ind₀, .del w₀ ind₀] w₀ =
      (bpIIILeakage W Id).lSearch Database.empty [.add w₀ ind₁, .del w₀ ind₁] w₀ := by
    simp [bpIIILeakage, timeDB, updatesOn, delHist, trackHistory, histUpdateRecords,
      histUpdateRecordsAux, HistoryTrack.step]
  simp only [sseIdealGame, sseIdealTranscript, sseIdealSteps, deletedDocAdversary,
    List.length_nil, ↓reduceIte, List.nil_append, List.singleton_append, List.length_cons,
    Nat.reduceEqDiff, hls]
  rfl

/-- **Exact Type-III simulation-advantage sum `= 1` for `counterIdealSSE`**: against EVERY
Type-III backward-privacy simulator `S`, the real-vs-ideal advantages on `deletedDocAdversary`
for `ind₀` and `ind₁ ≠ ind₀` sum to exactly `1`. -/
theorem counterIdealSSE_bpIII_sum_advantage {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (S : SSESimulator ℕ (BPLeakageIII Id) UpdateKind Unit (CounterEntry Tag Mask)
      (List (CounterToken Tag Mask)))
    (w₀ : W) {ind₀ ind₁ : Id} (hne : ind₀ ≠ ind₁) :
    Game.advantage
        (sseRealGame (counterIdealSSE (Tag := Tag) codec)
          (deletedDocAdversary codec w₀ ind₀ ind₀))
        (sseIdealGame (bpIIILeakage W Id) S (deletedDocAdversary codec w₀ ind₀ ind₀)) +
      Game.advantage
        (sseRealGame (counterIdealSSE (Tag := Tag) codec)
          (deletedDocAdversary codec w₀ ind₁ ind₀))
        (sseIdealGame (bpIIILeakage W Id) S (deletedDocAdversary codec w₀ ind₁ ind₀)) = 1 := by
  rw [sseRealGame_counterIdealSSE_deletedDoc_match,
    sseRealGame_counterIdealSSE_deletedDoc_mismatch codec w₀ hne,
    ← sseIdealGame_bpIII_deletedDoc_eq codec S w₀ ind₀ ind₁,
    Game.advantage_pure_true_left, Game.advantage_pure_false_left, add_comm,
    Game.succProbability_add_failProbability]

/-- **Game-level refutation of Type-III backward privacy for `counterIdealSSE`**: although
`counterIdealSSE` is forward-private (`counterIdealSSE_forwardPrivate`), it is not
`bpIIILeakage`-adaptively secure (and hence by `LAdaptiveSecure.of_refines` not Type-II or Type-I
backward-private either) whenever `Admissible` admits the two deleted-document adversaries. -/
theorem not_lAdaptiveSecure_bpIII_counterIdealSSE {W Id Tag Mask : ℕ → Type}
    [∀ n, DecidableEq (W n)] [∀ n, DecidableEq (Id n)] [∀ n, DecidableEq (Tag n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)]
    [∀ n, AddCommGroup (Mask n)] [∀ n, Fintype (Mask n)]
    (codec : ∀ n, PayloadCodec (Id n) (Mask n))
    (w₀ : ∀ n, W n) (ind₀ ind₁ : ∀ n, Id n) (hne : ∀ n, ind₀ n ≠ ind₁ n)
    {Admissible : (∀ n, SSEAdversary (W n) (Id n) Unit
      (CounterEntry (Tag n) (Mask n)) (List (CounterToken (Tag n) (Mask n)))) → Prop}
    (hMatch : Admissible fun n => deletedDocAdversary (codec n) (w₀ n) (ind₀ n) (ind₀ n))
    (hMis : Admissible fun n => deletedDocAdversary (codec n) (w₀ n) (ind₁ n) (ind₀ n)) :
    ¬ LAdaptiveSecure (fun n => counterIdealSSE (Tag := Tag n) (codec n))
        (fun n => bpIIILeakage (W n) (Id n)) Admissible := by
  rintro ⟨S, hS⟩
  have hneg : Negligible (fun n =>
      Game.advantage
          (sseRealGame (counterIdealSSE (Tag := Tag n) (codec n))
            (deletedDocAdversary (codec n) (w₀ n) (ind₀ n) (ind₀ n)))
          (sseIdealGame (bpIIILeakage (W n) (Id n)) (S n)
            (deletedDocAdversary (codec n) (w₀ n) (ind₀ n) (ind₀ n))) +
        Game.advantage
          (sseRealGame (counterIdealSSE (Tag := Tag n) (codec n))
            (deletedDocAdversary (codec n) (w₀ n) (ind₁ n) (ind₀ n)))
          (sseIdealGame (bpIIILeakage (W n) (Id n)) (S n)
            (deletedDocAdversary (codec n) (w₀ n) (ind₁ n) (ind₀ n)))) :=
    (hS _ hMatch).add (hS _ hMis)
  have hone : Negligible (fun _ : ℕ => (1 : ℝ≥0)) :=
    hneg.congr fun n =>
      counterIdealSSE_bpIII_sum_advantage (codec n) (S n) (w₀ n) (hne n)
  exact not_negligible_const one_ne_zero hone

/-- **Checked non-vacuity witness for dynamic SSE forward privacy**: the concrete `counterIdealSSE`
instance over `W = Bool`, `Id = ZMod 2`, `Tag = Fin 16`, `Mask = ZMod 2 × ZMod 2` achieves
probability-`1` correctness on single-update workloads and exact `Game.advantage = 0 < 1` against
every adaptive adversary, satisfying `ForwardPrivate`. -/
theorem counterIdealSSE_nonvacuity_witness :
    ForwardPrivate
      (fun _ : ℕ => counterIdealSSE (W := Bool) (Tag := Fin 16) (zmodPayloadCodec 2))
      (fun _ : ℕ => counterForwardLeakage Bool (ZMod 2))
      (fun _ => True) ∧
    (∀ A, Game.advantage
      (sseRealGame (counterIdealSSE (W := Bool) (Tag := Fin 16) (zmodPayloadCodec 2)) A)
      (sseIdealGame (counterForwardLeakage Bool (ZMod 2))
        (counterSSESimulator (Tag := Fin 16) (zmodPayloadCodec 2)) A) < 1) ∧
    Pr[(counterIdealSSE (W := Bool) (Tag := Fin 16) (zmodPayloadCodec 2)).correctnessGame
      Database.empty [.add false 0, .search false]] = 1 :=
  ⟨counterIdealSSE_forwardPrivate (fun _ => zmodPayloadCodec 2) (fun _ => True),
    fun A => by simp [counterIdealSSE_advantage_eq_zero],
    counterIdealSSE_correct_of_numUpdates_le_one (W := Bool) (Tag := Fin 16) (zmodPayloadCodec 2)
      (by simp)⟩

/-- **Checked non-vacuity witness for `counterPRFSSE`**: instantiating the PRF key space with all
functions `F := id : ((Bool × Fin 4) → Fin 16 × (ZMod 2 × ZMod 2)) → _` (exact PRF error `ε = 0`)
yields both `Game.advantage < 1` via `counterPRFSSE_advantage_le_of_prf_queryBound` and correctness
failure probability `< 1` via `counterPRFSSE_correctness_failure_le_of_prf_queryBound`. -/
theorem counterPRFSSE_nonvacuity_witness :
    let F : ((Bool × Fin 4) → Fin 16 × (ZMod 2 × ZMod 2)) →
        (Bool × Fin 4) → Fin 16 × (ZMod 2 × ZMod 2) := id
    (∀ A, A.numSteps ≤ 4 →
      Game.advantage
        (sseRealGame (counterPRFSSE (zmodPayloadCodec 2) 4 F) A)
        (sseIdealGame (counterForwardLeakage Bool (ZMod 2))
          (counterSSESimulator (Tag := Fin 16) (zmodPayloadCodec 2)) A) < 1) ∧
    Pr[((counterPRFSSE (zmodPayloadCodec 2) 4 F).correctnessGame Database.empty
        [.add false 0, .add true 1, .search false]).map Bool.not] < 1 := by
  intro F
  have hprf : ∀ B : PRF.Adversary (Bool × Fin 4) (Fin 16 × (ZMod 2 × ZMod 2)),
      PRF.advantage F B ≤ 0 := fun B => by
    simp [PRF.advantage, PRF.realExperiment, PRF.idealExperiment, F]
  refine ⟨fun A hA => ?_, ?_⟩
  · have hle := counterPRFSSE_advantage_le_of_prf_queryBound (zmodPayloadCodec 2) 4 F A hA
      (fun B _ => hprf B)
    exact lt_of_le_of_lt hle (by norm_num)
  · have hle := counterPRFSSE_correctness_failure_le_of_prf_queryBound (zmodPayloadCodec 2) 4 F
      [.add false 0, .add true 1, .search false] (by simp) (fun B _ => hprf B)
    exact lt_of_le_of_lt hle (by norm_num [numUpdates])

end Cslib.Crypto.Protocols.SSE

/-! ### Unified ORAM Access-Pattern Obliviousness Game Connecting Path ORAM -/

namespace Cslib.Crypto.Protocols.ORAM

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.ORAM.PathORAM
open scoped NNReal

/-- Deterministic adaptive `q`-step logical ORAM operation schedule over `N` logical blocks and
arbitrary physical access alphabet `Phys`: step `k` chooses the next logical read/write operation
from the `k` prior physical accesses and `k` prior logical return values. -/
abbrev AdaptiveSchedule (N q : ℕ) (Val Phys : Type*) :=
  (k : Fin q) → (Fin k.val → Phys) → (Fin k.val → Val) → ORAMOp N Val

/-- Residual `q`-step adaptive schedule after observing physical access `p₀` and logical return
value `out₀`. -/
@[expose] def AdaptiveSchedule.tail {N q : ℕ} {Val Phys : Type*}
    (sched : AdaptiveSchedule N (q + 1) Val Phys) (p₀ : Phys) (out₀ : Val) :
    AdaptiveSchedule N q Val Phys :=
  fun j ps outs => sched j.succ (Fin.cons p₀ ps) (Fin.cons out₀ outs)

/-- Evaluation equation for `AdaptiveSchedule.tail`. -/
@[simp, scoped grind =]
theorem AdaptiveSchedule.tail_apply {N q : ℕ} {Val Phys : Type*}
    (sched : AdaptiveSchedule N (q + 1) Val Phys) (p₀ : Phys) (out₀ : Val)
    (j : Fin q) (ps : Fin j.val → Phys) (outs : Fin j.val → Val) :
    sched.tail p₀ out₀ j ps outs = sched j.succ (Fin.cons p₀ ps) (Fin.cons out₀ outs) := rfl

/-- Embed a fixed non-adaptive operation sequence `ops` into `AdaptiveSchedule`. -/
@[expose] def AdaptiveSchedule.ofNonAdaptive {N q : ℕ} {Val Phys : Type*}
    (ops : Fin q → ORAMOp N Val) : AdaptiveSchedule N q Val Phys :=
  fun k _ _ => ops k

/-- Evaluation equation for `AdaptiveSchedule.ofNonAdaptive`. -/
@[simp, scoped grind =]
theorem AdaptiveSchedule.ofNonAdaptive_apply {N q : ℕ} {Val Phys : Type*}
    (ops : Fin q → ORAMOp N Val) (k : Fin q) (ps : Fin k.val → Phys) (outs : Fin k.val → Val) :
    AdaptiveSchedule.ofNonAdaptive ops k ps outs = ops k := rfl

/-- Single-step output of an `ORAMAccessScheme`: server-visible physical access, client logical
return value, and next internal state. -/
structure ORAMStepOut (State Val Phys : Type*) where
  /-- Physical access observed by the server at this step. -/
  physAccess : Phys
  /-- Logical block value returned to the client before any write takes effect. -/
  outVal : Val
  /-- Updated internal ORAM state. -/
  nextState : State

/-- Multi-step execution output of an `ORAMAccessScheme`: physical access transcript and logical
return values. -/
@[ext]
structure ORAMRunOut (q : ℕ) (Val Phys : Type*) where
  /-- Physical access observed by the server at each step. -/
  accesses : Fin q → Phys
  /-- Logical value returned to the client at each step. -/
  outputs : Fin q → Val

/-- Generic stateful ORAM access scheme over `N` logical blocks of type `Val` with server-visible
physical access alphabet `Phys`. -/
structure ORAMAccessScheme (N : ℕ) (Val Phys : Type*) where
  /-- Combined client and server internal state type. -/
  State : Type*
  /-- Randomized initialization from an initial logical memory `mem₀ : Fin N → Val`. -/
  init : (Fin N → Val) → PMF State
  /-- Randomized single-step execution of a logical read/write operation. -/
  step : State → ORAMOp N Val → PMF (ORAMStepOut State Val Phys)

/-- Run `q` adaptive ORAM steps starting from internal state `st`. -/
@[expose] noncomputable def ORAMAccessScheme.runAdaptiveFrom {N : ℕ} {Val Phys : Type*}
    (S : ORAMAccessScheme N Val Phys) :
    ∀ {q : ℕ}, S.State → AdaptiveSchedule N q Val Phys → PMF (ORAMRunOut q Val Phys)
  | 0, _, _ => PMF.pure ⟨Fin.elim0, Fin.elim0⟩
  | _ + 1, st, sched =>
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    (S.step st op₀).bind fun out₀ =>
      (S.runAdaptiveFrom out₀.nextState (sched.tail out₀.physAccess out₀.outVal)).map fun rest =>
        ⟨Fin.cons out₀.physAccess rest.accesses, Fin.cons out₀.outVal rest.outputs⟩

/-- Run `q` adaptive ORAM steps from initial logical memory `mem₀`. -/
@[expose] noncomputable def ORAMAccessScheme.runAdaptive {N q : ℕ} {Val Phys : Type*}
    (S : ORAMAccessScheme N Val Phys) (mem₀ : Fin N → Val)
    (sched : AdaptiveSchedule N q Val Phys) : PMF (ORAMRunOut q Val Phys) :=
  (S.init mem₀).bind fun st₀ => S.runAdaptiveFrom st₀ sched

/-- Run `q` non-adaptive ORAM steps from initial logical memory `mem₀`. -/
@[expose] noncomputable def ORAMAccessScheme.runNonAdaptive {N q : ℕ} {Val Phys : Type*}
    (S : ORAMAccessScheme N Val Phys) (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) :
    PMF (ORAMRunOut q Val Phys) :=
  S.runAdaptive mem₀ (AdaptiveSchedule.ofNonAdaptive ops)

/-- Distribution of the `q`-step physical access transcript under an adaptive schedule. -/
@[expose] noncomputable def ORAMAccessScheme.accessDistAdaptive {N q : ℕ} {Val Phys : Type*}
    (S : ORAMAccessScheme N Val Phys) (mem₀ : Fin N → Val)
    (sched : AdaptiveSchedule N q Val Phys) : PMF (Fin q → Phys) :=
  (S.runAdaptive mem₀ sched).map ORAMRunOut.accesses

/-- Distribution of the `q`-step physical access transcript under a fixed non-adaptive operation
sequence. -/
@[expose] noncomputable def ORAMAccessScheme.accessDistNonAdaptive {N q : ℕ} {Val Phys : Type*}
    (S : ORAMAccessScheme N Val Phys) (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) :
    PMF (Fin q → Phys) :=
  (S.runNonAdaptive mem₀ ops).map ORAMRunOut.accesses

/-- Sequential logical memory evaluation of an adaptive schedule conditioned on a physical access
transcript `ps`. -/
@[expose] def evalMemAdaptive {N : ℕ} {Val Phys : Type*} :
    ∀ {q : ℕ}, (Fin N → Val) → AdaptiveSchedule N q Val Phys → (Fin q → Phys) → EvalResult N q Val
  | 0, mem, _, _ => ⟨Fin.elim0, mem⟩
  | _ + 1, mem, sched, ps =>
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let out₀ := mem op₀.addr
    let mem₁ := Function.update mem op₀.addr (op₀.writeVal.getD out₀)
    let rest := evalMemAdaptive mem₁ (sched.tail (ps 0) out₀) (fun i => ps i.succ)
    ⟨Fin.cons out₀ rest.outputs, rest.finalMem⟩

/-- On a non-adaptive schedule, `evalMemAdaptive` coincides with `PathORAM.evalMem`. -/
@[simp, scoped grind =]
theorem evalMemAdaptive_ofNonAdaptive {N q : ℕ} {Val Phys : Type*}
    (mem : Fin N → Val) (ops : Fin q → ORAMOp N Val) (ps : Fin q → Phys) :
    evalMemAdaptive mem (AdaptiveSchedule.ofNonAdaptive ops) ps = evalMem mem ops := by
  induction q generalizing mem with
  | zero => rfl
  | succ q ih =>
    simp only [evalMemAdaptive, evalMem, AdaptiveSchedule.ofNonAdaptive]
    have htail : AdaptiveSchedule.tail (AdaptiveSchedule.ofNonAdaptive (Phys := Phys) ops)
        (ps 0) (mem (ops 0).addr) =
        AdaptiveSchedule.ofNonAdaptive (fun i => ops i.succ) := rfl
    rw [htail, ih]

/-- Adaptive functional correctness of an `ORAMAccessScheme`: every execution in the support of
`S.runAdaptive mem₀ sched` returns the exact sequential memory outputs of `evalMemAdaptive`. -/
@[expose] def ORAMAccessScheme.IsCorrect {N : ℕ} {Val Phys : Type*}
    (S : ORAMAccessScheme N Val Phys) : Prop :=
  ∀ {q : ℕ} (mem₀ : Fin N → Val) (sched : AdaptiveSchedule N q Val Phys),
    ∀ out ∈ (S.runAdaptive mem₀ sched).support,
      out.outputs = (evalMemAdaptive mem₀ sched out.accesses).outputs

/-- Adaptive correctness specializes to exact non-adaptive correctness against
`PathORAM.evalMem`. -/
theorem ORAMAccessScheme.IsCorrect.nonAdaptive {N q : ℕ} {Val Phys : Type*}
    {S : ORAMAccessScheme N Val Phys} (hcorr : S.IsCorrect) (mem₀ : Fin N → Val)
    (ops : Fin q → ORAMOp N Val) {out : ORAMRunOut q Val Phys}
    (hout : out ∈ (S.runNonAdaptive mem₀ ops).support) :
    out.outputs = (evalMem mem₀ ops).outputs := by
  simpa using hcorr mem₀ (AdaptiveSchedule.ofNonAdaptive ops) out hout

/-- Unified ORAM access-pattern obliviousness adversary choosing two initial memories, two
equal-length adaptive operation schedules, and a randomized Boolean distinguisher on the `q`-step
physical access transcript. -/
structure ORAMAdversary (N q : ℕ) (Val Phys : Type*) where
  /-- Initial logical memory in the left experiment. -/
  mem₀ : Fin N → Val
  /-- Initial logical memory in the right experiment. -/
  mem₁ : Fin N → Val
  /-- Adaptive `q`-step logical operation schedule in the left experiment. -/
  sched₀ : AdaptiveSchedule N q Val Phys
  /-- Adaptive `q`-step logical operation schedule in the right experiment. -/
  sched₁ : AdaptiveSchedule N q Val Phys
  /-- Randomized Boolean distinguisher observing only the `q`-step physical access transcript. -/
  distinguish : (Fin q → Phys) → Game

/-- Construct a non-adaptive `ORAMAdversary` from two equal-length operation sequences `ops₀`,
`ops₁`. -/
@[expose] def ORAMAdversary.ofNonAdaptive {N q : ℕ} {Val Phys : Type*}
    (mem₀ mem₁ : Fin N → Val) (ops₀ ops₁ : Fin q → ORAMOp N Val)
    (distinguish : (Fin q → Phys) → Game) : ORAMAdversary N q Val Phys where
  mem₀ := mem₀
  mem₁ := mem₁
  sched₀ := AdaptiveSchedule.ofNonAdaptive ops₀
  sched₁ := AdaptiveSchedule.ofNonAdaptive ops₁
  distinguish := distinguish

/-- Left experiment of the unified ORAM access-pattern obliviousness game. -/
@[expose] noncomputable def oramAccessGameLeft {N q : ℕ} {Val Phys : Type*}
    (S : ORAMAccessScheme N Val Phys) (A : ORAMAdversary N q Val Phys) : Game :=
  (S.accessDistAdaptive A.mem₀ A.sched₀).bind A.distinguish

/-- Right experiment of the unified ORAM access-pattern obliviousness game. -/
@[expose] noncomputable def oramAccessGameRight {N q : ℕ} {Val Phys : Type*}
    (S : ORAMAccessScheme N Val Phys) (A : ORAMAdversary N q Val Phys) : Game :=
  (S.accessDistAdaptive A.mem₁ A.sched₁).bind A.distinguish

/-- Concrete access-pattern obliviousness with error schedule `ε : ℕ → ℝ≥0`. -/
@[expose] def AccessPatternObliviousWithError {N q : ℕ → ℕ} {Val : Type*} {Phys : ℕ → Type*}
    (S : ∀ n, ORAMAccessScheme (N n) Val (Phys n))
    (Admissible : (∀ n, ORAMAdversary (N n) (q n) Val (Phys n)) → Prop)
    (ε : ℕ → ℝ≥0) : Prop :=
  Game.IndistinguishableWithError
    (fun A n => oramAccessGameLeft (S n) (A n))
    (fun A n => oramAccessGameRight (S n) (A n))
    Admissible ε

/-- Asymptotic access-pattern obliviousness: left and right physical-access games are
`Game.Indistinguishable` against every admissible adversary family. -/
@[expose] def AccessPatternOblivious {N q : ℕ → ℕ} {Val : Type*} {Phys : ℕ → Type*}
    (S : ∀ n, ORAMAccessScheme (N n) Val (Phys n))
    (Admissible : (∀ n, ORAMAdversary (N n) (q n) Val (Phys n)) → Prop) : Prop :=
  Game.Indistinguishable
    (fun A n => oramAccessGameLeft (S n) (A n))
    (fun A n => oramAccessGameRight (S n) (A n))
    Admissible

/-! ### Path ORAM Instantiation of `ORAMAccessScheme` -/

/-- Wrap capacity-`Z`, depth-`L`, `N`-block `PathORAM` (`initPathORAMState`, `pathORAMStep`) into
the unified `ORAMAccessScheme` interface with physical access alphabet `Fin (2 ^ L)`. -/
@[expose] noncomputable def pathORAMAccessScheme (L N Z : ℕ) {Val : Type*} [Inhabited Val] :
    ORAMAccessScheme N Val (Fin (2 ^ L)) where
  State := PathORAMState L N Val
  init mem₀ :=
    (PMF.uniformOfFintype (Fin N → Fin (2 ^ L))).map fun pm₀ => initPathORAMState Z pm₀ mem₀
  step st op :=
    (PMF.uniformOfFintype (Fin (2 ^ L))).map fun newLeaf =>
      let res := pathORAMStep Z st op newLeaf
      ⟨st.posMap op.addr, res.outVal, res.state⟩

private lemma evalMemAdaptive_eq_adaptiveEvalMem {L N q : ℕ} {Val : Type*}
    (mem : Fin N → Val) (sched : AdaptiveSchedule N q Val (Fin (2 ^ L)))
    (ps : Fin q → Fin (2 ^ L)) :
    evalMemAdaptive mem sched ps = adaptiveEvalMem mem sched ps := by
  induction q generalizing mem with
  | zero => rfl
  | succ q ih =>
    simp only [evalMemAdaptive, adaptiveEvalMem]
    have htail : sched.tail (ps 0) (mem (sched 0 Fin.elim0 Fin.elim0).addr) =
        AdaptiveORAMSchedule.tail sched (ps 0) (mem (sched 0 Fin.elim0 Fin.elim0).addr) := rfl
    rw [htail, ih]

private lemma pathORAMAccessScheme_runAdaptiveFrom_eq {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (st : PathORAMState L N Val) (sched : AdaptiveSchedule N q Val (Fin (2 ^ L))) :
    (pathORAMAccessScheme L N Z).runAdaptiveFrom st sched =
      (PMF.uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
        let res := adaptiveORAMRun (some Z) st sched fresh
        ⟨res.accesses, res.outputs⟩ := by
  induction q generalizing st with
  | zero =>
    dsimp only [ORAMAccessScheme.runAdaptiveFrom]
    exact (PMF.map_const _ _).symm
  | succ q ih =>
    have hstep : ∀ op, (pathORAMAccessScheme L N Z).step st op =
        (PMF.uniformOfFintype (Fin (2 ^ L))).map fun newLeaf =>
          let res := pathORAMStep Z st op newLeaf
          ⟨st.posMap op.addr, res.outVal, res.state⟩ := fun _ => rfl
    simp only [ORAMAccessScheme.runAdaptiveFrom, hstep, PMF.bind_map]
    rw [Probability.PMF.uniformOfFintype_fin_succ, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun newLeaf => ?_)
    dsimp only [Function.comp_def]
    rw [ih, PMF.map_comp, PMF.map_comp]
    refine congrArg (fun g => PMF.map g _) (funext fun fresh => ?_)
    simp only [Function.comp_apply, ORAMRunOut.mk.injEq]
    exact ⟨rfl, rfl⟩

/-- `pathORAMAccessScheme.runAdaptive` matches `adaptiveORAMRun` over a uniform initial position
map and independent uniform fresh leaves. -/
theorem pathORAMAccessScheme_runAdaptive_eq {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (mem₀ : Fin N → Val) (sched : AdaptiveSchedule N q Val (Fin (2 ^ L))) :
    (pathORAMAccessScheme L N Z).runAdaptive mem₀ sched =
      (PMF.uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
        (PMF.uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
          let res := adaptiveORAMRun (some Z) (initPathORAMState Z pm₀ mem₀) sched fresh
          ⟨res.accesses, res.outputs⟩ := by
  simp only [ORAMAccessScheme.runAdaptive, pathORAMAccessScheme, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun pm₀ => ?_)
  exact pathORAMAccessScheme_runAdaptiveFrom_eq (initPathORAMState Z pm₀ mem₀) sched

/-- **Exact functional correctness of `pathORAMAccessScheme`**: derived directly from
`adaptiveORAMRun_correct_and_posMap` (and `pathORAM_correct` for non-adaptive schedules). -/
theorem pathORAMAccessScheme_correct (L N Z : ℕ) {Val : Type*} [Inhabited Val] :
    (pathORAMAccessScheme L N Z (Val := Val)).IsCorrect := by
  intro q mem₀ sched out hout
  rw [pathORAMAccessScheme_runAdaptive_eq, PMF.support_bind] at hout
  simp only [Set.mem_iUnion, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨pm₀, -, fresh, -, rfl⟩
  rw [evalMemAdaptive_eq_adaptiveEvalMem]
  exact (adaptiveORAMRun_correct_and_posMap (initPathORAMState_invariant Z pm₀ mem₀) sched fresh).1

/-- The adaptive physical access distribution of `pathORAMAccessScheme` is exact uniform on
`Fin q → Fin (2 ^ L)`, connecting directly to `PathORAM.adaptiveAccessDist_eq_uniform` (and
`adaptivePosMapTrace_pmf_eq`). -/
theorem pathORAMAccessScheme_accessDistAdaptive_eq_uniform {L N Z q : ℕ} {Val : Type*}
    [Inhabited Val] (mem₀ : Fin N → Val) (sched : AdaptiveSchedule N q Val (Fin (2 ^ L))) :
    (pathORAMAccessScheme L N Z).accessDistAdaptive mem₀ sched =
      PMF.uniformOfFintype (Fin q → Fin (2 ^ L)) := by
  have heq : (pathORAMAccessScheme L N Z).accessDistAdaptive mem₀ sched =
      adaptiveAccessDist Z mem₀ sched := by
    simp only [ORAMAccessScheme.accessDistAdaptive, pathORAMAccessScheme_runAdaptive_eq,
      adaptiveAccessDist, PMF.map_bind, PMF.map_comp]
    rfl
  rw [heq]
  exact adaptiveAccessDist_eq_uniform Z mem₀ sched

/-- **Exact `Game.advantage = 0` for Path ORAM in the unified access-pattern obliviousness game**
(covering both adaptive and non-adaptive schedules). -/
theorem pathORAMAccessScheme_advantage_eq_zero {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (A : ORAMAdversary N q Val (Fin (2 ^ L))) :
    Game.advantage (oramAccessGameLeft (pathORAMAccessScheme L N Z) A)
      (oramAccessGameRight (pathORAMAccessScheme L N Z) A) = 0 := by
  simp [oramAccessGameLeft, oramAccessGameRight, pathORAMAccessScheme_accessDistAdaptive_eq_uniform]

/-- **Concrete `0`-error access-pattern obliviousness of Path ORAM** in the unified framework. -/
theorem pathORAMAccessScheme_accessPatternObliviousWithError {L N Z q : ℕ → ℕ} {Val : Type*}
    [Inhabited Val]
    (Admissible : (∀ n, ORAMAdversary (N n) (q n) Val (Fin (2 ^ L n))) → Prop) :
    AccessPatternObliviousWithError
      (fun n => pathORAMAccessScheme (L n) (N n) (Z n) (Val := Val)) Admissible (fun _ => 0) :=
  fun A _ n => by simp [pathORAMAccessScheme_advantage_eq_zero]

/-- **Asymptotic access-pattern obliviousness of Path ORAM** (`Game.Indistinguishable`) across
arbitrary parameter families `L, N, Z, q : ℕ → ℕ` and any admissibility predicate. -/
theorem pathORAMAccessScheme_accessPatternOblivious {L N Z q : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    (Admissible : (∀ n, ORAMAdversary (N n) (q n) Val (Fin (2 ^ L n))) → Prop) :
    AccessPatternOblivious
      (fun n => pathORAMAccessScheme (L n) (N n) (Z n) (Val := Val)) Admissible :=
  (pathORAMAccessScheme_accessPatternObliviousWithError Admissible).indistinguishable
    negligible_zero

/-- Final state distribution after running `q` non-adaptive operations on an `ORAMAccessScheme`. -/
@[expose] noncomputable def ORAMAccessScheme.finalStateDistFrom {N : ℕ} {Val Phys : Type*}
    (S : ORAMAccessScheme N Val Phys) :
    ∀ {q : ℕ}, S.State → (Fin q → ORAMOp N Val) → PMF S.State
  | 0, st, _ => PMF.pure st
  | _ + 1, st, ops =>
    (S.step st (ops 0)).bind fun out => S.finalStateDistFrom out.nextState (fun i => ops i.succ)

/-- Final state distribution after initializing `S` on `mem₀` and executing `ops`. -/
@[expose] noncomputable def ORAMAccessScheme.finalStateDist {N q : ℕ} {Val Phys : Type*}
    (S : ORAMAccessScheme N Val Phys) (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) :
    PMF S.State :=
  (S.init mem₀).bind fun st₀ => S.finalStateDistFrom st₀ ops

private lemma pathORAMAccessScheme_finalStateDistFrom_eq {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (st : PathORAMState L N Val) (ops : Fin q → ORAMOp N Val) :
    (pathORAMAccessScheme L N Z).finalStateDistFrom st ops =
      (PMF.uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
        (oramRun (some Z) st ops fresh).finalState := by
  induction q generalizing st with
  | zero =>
    dsimp only [ORAMAccessScheme.finalStateDistFrom]
    exact (PMF.map_const _ _).symm
  | succ q ih =>
    have hstep : ∀ op, (pathORAMAccessScheme L N Z).step st op =
        (PMF.uniformOfFintype (Fin (2 ^ L))).map fun newLeaf =>
          let res := pathORAMStep Z st op newLeaf
          ⟨st.posMap op.addr, res.outVal, res.state⟩ := fun _ => rfl
    simp only [ORAMAccessScheme.finalStateDistFrom, hstep, PMF.bind_map]
    rw [Probability.PMF.uniformOfFintype_fin_succ, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun newLeaf => ?_)
    dsimp only [Function.comp_def]
    rw [ih, PMF.map_comp]
    refine congrArg (fun g => PMF.map g _) (funext fun fresh => ?_)
    simp [oramRun, pathORAMStep]

/-- The final state distribution of `pathORAMAccessScheme` coincides identically with
`PathORAM.pathORAMRunDist`. -/
theorem pathORAMAccessScheme_finalStateDist_eq_pathORAMRunDist {L N Z q : ℕ} {Val : Type*}
    [Inhabited Val] (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) :
    (pathORAMAccessScheme L N Z).finalStateDist mem₀ ops =
      pathORAMRunDist (L := L) Z mem₀ ops := by
  simp only [ORAMAccessScheme.finalStateDist, pathORAMAccessScheme, pathORAMRunDist, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun pm₀ => ?_)
  exact pathORAMAccessScheme_finalStateDistFrom_eq (initPathORAMState Z pm₀ mem₀) ops

/-- **Stash-overflow reliability bound for `pathORAMAccessScheme`**: for `N ≤ 2 ^ L` and `5 ≤ Z`,
after any sequence of `q` operations from `mem₀`, the final stash length exceeds `R` with real
probability at most `42 * (3 / 5) ^ R` (connecting directly to `pathORAM_stash_overflow_bound`). -/
theorem pathORAMAccessScheme_stash_overflow_bound {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (hN : N ≤ 2 ^ L) (hZ : 5 ≤ Z) (mem₀ : Fin N → Val)
    (ops : Fin q → ORAMOp N Val) (R : ℕ) :
    Pr[(pathORAMAccessScheme L N Z).finalStateDist mem₀ ops, {st | st.stash.length > R}] ≤
      42 * (3 / 5 : ℝ) ^ R := by
  rw [pathORAMAccessScheme_finalStateDist_eq_pathORAMRunDist]
  exact pathORAM_stash_overflow_bound hN hZ mem₀ ops R

/-! ### Checked ORAM Negative Attack Witness (Direct-Access RAM) and Non-Vacuity Witness -/

/-- **Naive direct-access (non-oblivious) RAM**: stores logical memory directly and exposes the
requested logical address `op.addr` as the physical access at every step. -/
@[expose] noncomputable def directAccessRAMScheme (N : ℕ) (Val : Type*) :
    ORAMAccessScheme N Val (Fin N) where
  State := Fin N → Val
  init mem₀ := PMF.pure mem₀
  step mem op :=
    let v := mem op.addr
    PMF.pure ⟨op.addr, v, Function.update mem op.addr (op.writeVal.getD v)⟩

private lemma directAccessRAMScheme_runAdaptiveFrom_eq {N q : ℕ} {Val : Type*}
    (mem : Fin N → Val) (sched : AdaptiveSchedule N q Val (Fin N)) :
    ∃ acc : Fin q → Fin N,
      (directAccessRAMScheme N Val).runAdaptiveFrom mem sched =
        PMF.pure ⟨acc, (evalMemAdaptive mem sched acc).outputs⟩ := by
  induction q generalizing mem with
  | zero => exact ⟨Fin.elim0, rfl⟩
  | succ q ih =>
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let out₀ := mem op₀.addr
    let mem₁ := Function.update mem op₀.addr (op₀.writeVal.getD out₀)
    obtain ⟨acc, hacc⟩ := ih mem₁ (sched.tail op₀.addr out₀)
    refine ⟨Fin.cons op₀.addr acc, ?_⟩
    change (PMF.pure (⟨op₀.addr, out₀, mem₁⟩ : ORAMStepOut (Fin N → Val) Val (Fin N))).bind
      (fun out => ((directAccessRAMScheme N Val).runAdaptiveFrom out.nextState
        (sched.tail out.physAccess out.outVal)).map fun rest =>
          ORAMRunOut.mk (Fin.cons out.physAccess rest.accesses)
            (Fin.cons out.outVal rest.outputs)) = _
    rw [PMF.pure_bind, hacc, PMF.pure_map]
    rfl

/-- `directAccessRAMScheme` is 100% functionally correct (both adaptively and non-adaptively). -/
theorem directAccessRAMScheme_correct (N : ℕ) (Val : Type*) :
    (directAccessRAMScheme N Val).IsCorrect := by
  intro q mem₀ sched out hout
  obtain ⟨acc, hacc⟩ := directAccessRAMScheme_runAdaptiveFrom_eq mem₀ sched
  have hrun : (directAccessRAMScheme N Val).runAdaptive mem₀ sched =
      PMF.pure ⟨acc, (evalMemAdaptive mem₀ sched acc).outputs⟩ := by
    change (PMF.pure mem₀).bind (fun st₀ : Fin N → Val =>
      (directAccessRAMScheme N Val).runAdaptiveFrom st₀ sched) = _
    rw [PMF.pure_bind]
    exact hacc
  rw [hrun, PMF.mem_support_pure_iff] at hout
  subst hout
  rfl

private lemma directAccessRAMScheme_runNonAdaptiveFrom_eq {N q : ℕ} {Val : Type*}
    (mem : Fin N → Val) (ops : Fin q → ORAMOp N Val) :
    (directAccessRAMScheme N Val).runAdaptiveFrom mem (AdaptiveSchedule.ofNonAdaptive ops) =
      PMF.pure ⟨fun i => (ops i).addr, (evalMem mem ops).outputs⟩ := by
  induction q generalizing mem with
  | zero =>
    refine congrArg PMF.pure ?_
    ext i <;> exact Fin.elim0 i
  | succ q ih =>
    let op₀ := ops 0
    let out₀ := mem op₀.addr
    let mem₁ := Function.update mem op₀.addr (op₀.writeVal.getD out₀)
    change (PMF.pure (⟨op₀.addr, out₀, mem₁⟩ : ORAMStepOut (Fin N → Val) Val (Fin N))).bind
      (fun out => ((directAccessRAMScheme N Val).runAdaptiveFrom out.nextState
        (AdaptiveSchedule.ofNonAdaptive (fun i => ops i.succ))).map fun rest =>
          ORAMRunOut.mk (Fin.cons out.physAccess rest.accesses)
            (Fin.cons out.outVal rest.outputs)) = _
    rw [PMF.pure_bind, ih mem₁ (fun i => ops i.succ), PMF.pure_map]
    refine congrArg PMF.pure ?_
    ext i
    · cases i using Fin.cases <;> rfl
    · cases i using Fin.cases <;> rfl

/-- For any fixed non-adaptive operation sequence `ops`, `directAccessRAMScheme` emits the exact
logical address sequence `fun i => (ops i).addr` with probability `1`. -/
@[simp, scoped grind =]
theorem directAccessRAMScheme_accessDistNonAdaptive_eq {N q : ℕ} {Val : Type*}
    (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) :
    (directAccessRAMScheme N Val).accessDistNonAdaptive mem₀ ops =
      PMF.pure (fun i => (ops i).addr) := by
  change ((PMF.pure mem₀).bind fun st₀ : Fin N → Val =>
      (directAccessRAMScheme N Val).runAdaptiveFrom st₀ (AdaptiveSchedule.ofNonAdaptive ops)).map
    ORAMRunOut.accesses = _
  rw [PMF.pure_bind, directAccessRAMScheme_runNonAdaptiveFrom_eq, PMF.pure_map]

/-- Explicit single-step distinguisher against `directAccessRAMScheme` (`2 ≤ N`): compares a read
of address `0` against a read of address `1` and tests whether the observed physical access is
`0`. -/
@[expose] noncomputable def directAccessAdversary {N : ℕ} {Val : Type*} [Inhabited Val]
    (hN : 2 ≤ N) : ORAMAdversary N 1 Val (Fin N) :=
  ORAMAdversary.ofNonAdaptive
    (fun _ => default) (fun _ => default)
    (fun _ => ⟨⟨0, by omega⟩, none⟩)
    (fun _ => ⟨⟨1, hN⟩, none⟩)
    (fun ps => PMF.pure (decide (ps 0 = ⟨0, by omega⟩)))

/-- **Checked ORAM negative attack witness (`Game.advantage = 1`)**: `directAccessAdversary`
distinguishes two equal-length single-read sequences on `directAccessRAMScheme` with exact
advantage `1`. -/
theorem directAccessRAM_advantage_eq_one {N : ℕ} {Val : Type*} [Inhabited Val] (hN : 2 ≤ N) :
    Game.advantage
      (oramAccessGameLeft (directAccessRAMScheme N Val) (directAccessAdversary hN))
      (oramAccessGameRight (directAccessRAMScheme N Val) (directAccessAdversary hN)) = 1 := by
  have hne : (⟨1, hN⟩ : Fin N) ≠ ⟨0, by omega⟩ := by
    simp [Fin.ext_iff]
  change Game.advantage
    (((directAccessRAMScheme N Val).accessDistNonAdaptive _ _).bind _)
    (((directAccessRAMScheme N Val).accessDistNonAdaptive _ _).bind _) = 1
  simp [directAccessRAMScheme_accessDistNonAdaptive_eq, directAccessAdversary,
    ORAMAdversary.ofNonAdaptive, hne, Game.succProbability]

/-- **Refutation of `AccessPatternOblivious` for `directAccessRAMScheme`**: whenever `2 ≤ N n` for
all `n` and `Admissible` admits the constant `directAccessAdversary` family, direct-access RAM is
not `AccessPatternOblivious`. -/
theorem not_accessPatternOblivious_directAccessRAM {N : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    (hN : ∀ n, 2 ≤ N n)
    {Admissible : (∀ n, ORAMAdversary (N n) 1 Val (Fin (N n))) → Prop}
    (hA : Admissible fun n => directAccessAdversary (hN n)) :
    ¬ AccessPatternOblivious (fun n => directAccessRAMScheme (N n) Val) Admissible := by
  intro hobl
  have hone : Negligible (fun _ : ℕ => (1 : ℝ≥0)) :=
    (hobl _ hA).congr fun n => directAccessRAM_advantage_eq_one (hN n)
  exact not_negligible_const one_ne_zero hone

/-- **Checked non-vacuity witness for unified ORAM obliviousness**: concrete Path ORAM at
`(L = 2, N = 4, Z = 5)` is functionally correct, satisfies `AccessPatternOblivious` with exact
advantage `0 < 1` against every adversary, and has stash-overflow bound `≤ 42 * (3 / 5) ^ 8 < 1`
at stash threshold `R = 8`. -/
theorem pathORAMAccessScheme_nonvacuity_witness :
    (pathORAMAccessScheme 2 4 5 (Val := Bool)).IsCorrect ∧
    AccessPatternOblivious (q := fun _ => 2)
      (fun _ : ℕ => pathORAMAccessScheme 2 4 5 (Val := Bool)) (fun _ => True) ∧
    (∀ A : ORAMAdversary 4 2 Bool (Fin (2 ^ 2)),
      Game.advantage (oramAccessGameLeft (pathORAMAccessScheme 2 4 5) A)
        (oramAccessGameRight (pathORAMAccessScheme 2 4 5) A) < 1) ∧
    Pr[(pathORAMAccessScheme 2 4 5 (Val := Bool)).finalStateDist (fun _ => false)
        (fun _ : Fin 2 => ⟨⟨0, by decide⟩, none⟩), {st | st.stash.length > 8}] < 1 := by
  refine ⟨pathORAMAccessScheme_correct 2 4 5,
    pathORAMAccessScheme_accessPatternOblivious (fun _ => True),
    fun A => by rw [pathORAMAccessScheme_advantage_eq_zero A]; norm_num, ?_⟩
  have hle := pathORAMAccessScheme_stash_overflow_bound (L := 2) (N := 4) (Z := 5) (q := 2)
    (Val := Bool) (by norm_num) (by norm_num) (fun _ => false)
    (fun _ : Fin 2 => ⟨⟨0, by decide⟩, none⟩) 8
  exact hle.trans_lt (by norm_num)

end Cslib.Crypto.Protocols.ORAM
