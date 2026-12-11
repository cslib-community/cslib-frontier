/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Map

/-!
# Concrete call budgets, game transport, and truncation sharpness for UC port codecs

This module develops concrete-security bounds, `Game.IndistinguishableWithin` transfers, and
minimal-query / minimal-bitwidth sharpness separations for the binary word-interface infrastructure
in `CslibFrontier/Crypto/Protocols/UC/PortCodec.lean`,
`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`, and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean` (toward #11047, #6043, and #8377; all definitions
and bounds are library infrastructure rather than a cited theorem).

The concrete UC game transfers (`ucLoweredGame_eq_ucGame` and
`ucLoweredGame_indistinguishableWithin_of_ucGame`) operate in the statistical,
unbounded-local-computation, fixed-`n`-party, static-corruption, pull-only UC port model (matching
`CslibFrontier/Crypto/Protocols/UC/ConcreteCalls.lean`), while isolating wire-clamping, reply
truncation, query threshold, and off-image failure modes independent of local Turing runtime.

## Main definitions

* `Cslib.Crypto.Protocols.UC.wordTypedGame`,
  `Cslib.Crypto.Protocols.UC.wordOracleGame`,
  `Cslib.Crypto.Protocols.UC.wordCodecOracleGame`: concrete `Game` adapters for typed oracles,
  total word oracles (`I.encodeOracle`), and partial canonical-only word oracles
  (`I.toOracleCodec.wordOracle`).
* `Cslib.Crypto.Protocols.UC.clampWordOracleGame`: bitstring oracle `Game` adapter applying a
  post-oracle word filter (such as `id` or `clampWord (bound κ)`).
* `Cslib.Crypto.Protocols.UC.ucLoweredGame`: `Game` adapter lowering a UC environment via
  `ProbOracleComp.lowerWith (WordInterface.exec party adv)` against
  `(WordInterface.exec party adv).encodeOracle`.

## Main results

* `Cslib.Crypto.Protocols.UC.clampWord_eq_self_iff`: exact wire-length clamping round-trip
  characterization.
* `Cslib.Crypto.Protocols.UC.WordInterface.isQueryBounded_lowerWith`,
  `Cslib.Crypto.Protocols.UC.WordInterface.isQueryBounded_normalizeRequests_total`,
  `Cslib.OracleCodec.isQueryBounded_adapt_total`,
  `Cslib.Crypto.Protocols.UC.WordInterface.isQueryBounded_wordHandle`,
  `Cslib.Crypto.Protocols.UC.WordInterface.isQueryBounded_wordStep`: pointwise call- and
  query-budget preservation across lowering, request normalization, `OracleCodec.adapt`,
  `wordHandle`, and `IdealFunctionality.wordStep`.
* `Cslib.Crypto.Protocols.UC.WordInterface.eval_wordOracleGame_lowerWith_eq`,
  `Cslib.Crypto.Protocols.UC.WordInterface.indistinguishableWithin_lowerWith`,
  `Cslib.Crypto.Protocols.UC.WordInterface.indistinguishableWithin_clampWord_of_le`,
  `Cslib.Crypto.Protocols.UC.ucLoweredGame_eq_ucGame`,
  `Cslib.Crypto.Protocols.UC.ucLoweredGame_indistinguishableWithin_of_ucGame`: `0`-error and
  `{Resource : Type*}`-general concrete game and UC lowering transfers.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_zeroQuery_encodeOracle`,
  `Cslib.Crypto.Protocols.UC.exists_clampWord_exceed_advantage_one`,
  `Cslib.Crypto.Protocols.UC.exists_truncOracle_lowerWith_collapse_and_separation`,
  `Cslib.Crypto.Protocols.UC.exists_oneQuery_wordOracle_advantage_one`,
  `Cslib.Crypto.Protocols.UC.exists_offImage_encodeOracle_vs_wordCodec_advantage_one`: `0`-query
  upper bound across distinct state spaces and exact `= 1` vs `= 0` sharpness separations for
  `(bound + 1)`-bit clamping/truncation, `0`-vs-`1` query thresholds, and un-normalized off-image
  queries.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Turing.MultiTapeTM Cslib.Probability
open scoped NNReal

/-! ### Clamping invariants -/

/-- Clamping fixes a word `w` if and only if `w.length ≤ bound`. -/
theorem clampWord_eq_self_iff (bound : ℕ) (w : List Bool) :
    clampWord bound w = w ↔ w.length ≤ bound := by
  constructor
  · intro h
    by_contra hlt
    have hgt : bound < w.length := Nat.lt_of_not_ge hlt
    have hne : w ≠ [] := by
      intro hw
      simp [hw] at hgt
    have hcl : clampWord bound w = [] := by simp [clampWord, hlt]
    exact hne (h.symm.trans hcl)
  · exact clampWord_of_le

/-! ### Pointwise query and total-call budgets for word lowering and certificates -/

namespace WordInterface

/-- A single lowered query `I.lowerQuery limit q` makes at most `1` total oracle call (and `0`
private samples). -/
theorem isQueryBounded_lowerQuery {ι : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) (q : ι) :
    OracleComp.IsQueryBounded (I.lowerQuery limit q) 1 := by
  dsimp only [lowerQuery, OracleComp.IsQueryBounded]
  rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.query
    (Sum.inr (I.channel q, I.request q) : ℕ ⊕ (I.Channel × List Bool))

/-- A single lowered query `I.lowerQuery limit q` makes at most `1` external query. -/
theorem isQueryBounded_lowerQuery_ext {ι : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) (q : ι) :
    ProbOracleComp.IsQueryBounded (I.lowerQuery limit q) 1 := by
  dsimp only [lowerQuery, ProbOracleComp.IsQueryBounded]
  rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.isCostBounded_query (fun _ => 1) (I.channel q, I.request q)

/-- Pointwise total-call cost preservation under `ProbOracleComp.lowerWith`: private sample costs
are preserved unchanged, and every lowered external query incurs at most the cost of the typed
query it replaces. -/
theorem isCostBounded_lowerWith {ι α : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) {coinCost : ℕ → ℕ} {cost : ι → ℕ} {cost' : I.Channel × List Bool → ℕ}
    (hcost : ∀ q, cost' (I.channel q, I.request q) ≤ cost q)
    {program : ProbOracleComp E α} {n : ℕ}
    (h : OracleComp.IsCostBounded (Sum.elim coinCost cost) program n) :
    OracleComp.IsCostBounded (Sum.elim coinCost cost') (program.lowerWith I limit) n := by
  refine ProbOracleComp.isCostBounded_simulate (fun q => ?_) h
  dsimp only [lowerQuery]
  rw [OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
  exact (OracleComp.IsCostBounded.query
    (Sum.inr (I.channel q, I.request q) : ℕ ⊕ (I.Channel × List Bool))).mono (hcost q)

/-- Lowering preserves total call budgets `OracleComp.IsQueryBounded` (counting external queries
and private random samples together). -/
theorem isQueryBounded_lowerWith {ι α : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) {program : ProbOracleComp E α} {n : ℕ}
    (h : OracleComp.IsQueryBounded program n) :
    OracleComp.IsQueryBounded (program.lowerWith I limit) n := by
  have h' : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 1)) program n :=
    h.of_le fun q => by cases q <;> rfl
  exact (I.isCostBounded_lowerWith limit (coinCost := fun _ => 1) (cost := fun _ => 1)
    (cost' := fun _ => 1) (fun _ => le_rfl) h').of_le fun q => by cases q <;> rfl

/-- Canonical-request normalization preserves total call budgets `OracleComp.IsQueryBounded`. -/
theorem isQueryBounded_normalizeRequests_total {ι α : Type} {E : ι → Type}
    (I : WordInterface E) {program : WordOracleComp I.Channel α} {n : ℕ}
    (h : OracleComp.IsQueryBounded program n) :
    OracleComp.IsQueryBounded (I.normalizeRequests program) n := by
  have h' : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 1)) program n :=
    h.of_le fun q => by cases q <;> rfl
  exact (ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 1) (cost := fun _ => 1)
    (cost' := fun _ => 1) (fun cw => OracleComp.IsCostBounded.query
      (Sum.inr (cw.1, I.requestNormalize cw.1 cw.2) : ℕ ⊕ (I.Channel × List Bool)))
    h').of_le fun q => by cases q <;> rfl

/-- Word-level machine activation `wordHandle` preserves a machine family's pointwise activation
call budget `Machine.IsBounded`. -/
theorem isQueryBounded_wordHandle {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (codec : StateCodec M) {κ replyBound t : ℕ} {C : Finset (Fin n)}
    (hM : (M κ C).IsBounded t) (request : iE.Channel × List Bool) (state : List Bool) :
    OracleComp.IsQueryBounded (wordHandle M iI iE codec ⟨κ, replyBound, C⟩ request state) t := by
  dsimp only [wordHandle, OracleComp.IsQueryBounded]
  rw [OracleComp.isCostBounded_map_iff]
  exact iI.isQueryBounded_lowerWith replyBound
    (hM.2 (iE.decodeQuery request.1 request.2) ((codec κ C).decode state))

/-- Word-level ideal functionality transition `IdealFunctionality.wordStep` preserves a pointwise
call budget on each `step q` transition. -/
theorem isQueryBounded_wordStep {Q R S : Type} (port : WordPort Q R) (codec : WordCodec S)
    {step : Q → StateT S ProbComp R} {t : ℕ}
    (hstep : ∀ q s, ((step q).run s).IsQueryBounded t) (p : List Bool × List Bool) :
    (IdealFunctionality.wordStep port codec step p).IsQueryBounded t := by
  dsimp only [IdealFunctionality.wordStep, OracleComp.IsQueryBounded]
  rw [OracleComp.isCostBounded_map_iff]
  exact hstep (port.queryDecoder.decode p.1) (codec.decode p.2)

end WordInterface

end Cslib.Crypto.Protocols.UC

namespace Cslib.OracleCodec

/-- Adapting an arbitrary word program along any `OracleCodec` preserves total call budgets
`OracleComp.IsQueryBounded` (counting external oracle queries and private random samples together),
without requiring request normalization. -/
theorem isQueryBounded_adapt_total {Op Q α : Type} {spec : Q → Type} (c : OracleCodec Op Q spec)
    {program : ProbOracleComp (fun _ : Op × List Bool => List Bool) α} {n : ℕ}
    (h : OracleComp.IsQueryBounded program n) :
    OracleComp.IsQueryBounded (c.adapt program) n := by
  have h' : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 1)) program n :=
    h.of_le fun q => by cases q <;> rfl
  dsimp only [OracleCodec.adapt]
  refine (ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 1)
    (cost := fun _ => 1) (cost' := fun _ => 1) (fun cw => ?_) h').of_le
      (fun q => by cases q <;> rfl)
  dsimp only [OracleCodec.wordOracle]
  cases c.decodeQuery cw with
  | none =>
    exact (OracleComp.IsCostBounded.pure [] 0).mono (Nat.zero_le _)
  | some q =>
    rw [OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query (Sum.inr q : ℕ ⊕ Q)

end Cslib.OracleCodec

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Turing.MultiTapeTM Cslib.Probability
open scoped NNReal

/-! ### Concrete `{Resource : Type*}`-general game and UC lowering transport -/

/-- `Game` adapter evaluating a typed adversary against `oracle` from `s₀`. -/
@[expose] noncomputable def wordTypedGame {ι σ Adversary : Type} {E : ι → Type}
    (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (prog : Adversary → ℕ → ProbOracleComp E Bool)
    (s₀ : ℕ → σ) (adv : Adversary) (κ : ℕ) : Game :=
  (ProbOracleComp.runWith (oracle κ) (prog adv κ) (s₀ κ)).map Prod.fst

/-- `Game` adapter evaluating a word adversary against `I.encodeOracle oracle` from `s₀`. -/
@[expose] noncomputable def wordOracleGame {ι σ Adversary : Type} {E : ι → Type}
    (I : WordInterface E)
    (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (prog : Adversary → ℕ → WordOracleComp I.Channel Bool)
    (s₀ : ℕ → σ) (adv : Adversary) (κ : ℕ) : Game :=
  wordTypedGame (fun k => I.encodeOracle (oracle k)) prog s₀ adv κ

/-- `Game` adapter evaluating a word adversary against the partial canonical-only oracle
`I.toOracleCodec.wordOracle (oracle κ)` from `s₀`. -/
@[expose] noncomputable def wordCodecOracleGame {ι σ Adversary : Type} {E : ι → Type}
    (I : WordInterface E)
    (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (prog : Adversary → ℕ → WordOracleComp I.Channel Bool)
    (s₀ : ℕ → σ) (adv : Adversary) (κ : ℕ) : Game :=
  wordTypedGame (fun k => I.toOracleCodec.wordOracle (oracle k)) prog s₀ adv κ

/-- `Game` adapter evaluating a single-channel bitstring oracle with post-filter `filter` applied
to each returned word. -/
@[expose] noncomputable def clampWordOracleGame {Op σ Adversary : Type}
    (filter : ℕ → List Bool → List Bool)
    (oracle : ℕ → (q : Op) → StateT σ PMF (List Bool))
    (prog : Adversary → ℕ → ProbOracleComp (fun _ : Op => List Bool) Bool)
    (s₀ : ℕ → σ) (adv : Adversary) (κ : ℕ) : Game :=
  wordTypedGame (fun k q s => (oracle k q s).map fun x => (filter k x.1, x.2)) prog s₀ adv κ

/-- `Game` adapter running a lowered UC environment `ProbOracleComp.lowerWith (WordInterface.exec
party adv) (limit κ)` against the encoded execution-machine oracle of `execMachine π A`. -/
@[expose] noncomputable def ucLoweredGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (party : WordPort (Fin n × In) (Option Out))
    (adv : WordPort AdvQ AdvR) (limit : ℕ → ℕ)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine π A κ test.corrupted
  let iE := WordInterface.exec party adv
  M.init.eval.bind fun s₀ =>
    (ProbOracleComp.runWith
      (iE.encodeOracle (fun q s => Machine.closeEval ((M.handle q).run s)))
      (ProbOracleComp.lowerWith iE (limit κ) (test.env κ test.aux)) s₀).map Prod.fst

namespace WordInterface

/-- When every supported reply of `oracle κ` encodes in at most `limit κ` bits, `wordOracleGame` on
`prog.lowerWith I limit` equals `wordTypedGame` on `prog`. -/
theorem eval_wordOracleGame_lowerWith_eq {ι σ Adversary : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (prog : Adversary → ℕ → ProbOracleComp E Bool) (s₀ : ℕ → σ) (limit : ℕ → ℕ)
    {adv : Adversary} {κ : ℕ}
    (hfit : ∀ q s, ∀ x ∈ (oracle κ q s).support, (I.reply q x.1).length ≤ limit κ) :
    wordOracleGame I oracle (fun a k => (prog a k).lowerWith I (limit k)) s₀ adv κ =
      wordTypedGame oracle prog s₀ adv κ := by
  dsimp only [wordOracleGame, wordTypedGame]
  rw [ProbOracleComp.runWith_lowerWith I (oracle κ) hfit (prog adv κ) (s₀ κ)]

/-- `{Resource : Type*}`-general concrete indistinguishability transfer from `wordTypedGame` to
`wordOracleGame` on lowered adversaries whenever all supported replies fit within `limit κ` bits. -/
theorem indistinguishableWithin_lowerWith {ι σ₁ σ₂ Adversary : Type} {Resource : Type*}
    {E : ι → Type} (I : WordInterface E)
    (oracle₁ : ℕ → (q : ι) → StateT σ₁ PMF (E q))
    (oracle₂ : ℕ → (q : ι) → StateT σ₂ PMF (E q))
    (prog : Adversary → ℕ → ProbOracleComp E Bool)
    (s₁ : ℕ → σ₁) (s₂ : ℕ → σ₂) (limit : ℕ → ℕ)
    (hfit₁ : ∀ κ q s, ∀ x ∈ (oracle₁ κ q s).support, (I.reply q x.1).length ≤ limit κ)
    (hfit₂ : ∀ κ q s, ∀ x ∈ (oracle₂ κ q s).support, (I.reply q x.1).length ≤ limit κ)
    {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (wordTypedGame oracle₁ prog s₁) (wordTypedGame oracle₂ prog s₂) Within ε) :
    Game.IndistinguishableWithin
      (wordOracleGame I oracle₁ (fun a κ => (prog a κ).lowerWith I (limit κ)) s₁)
      (wordOracleGame I oracle₂ (fun a κ => (prog a κ).lowerWith I (limit κ)) s₂)
      Within ε := by
  intro κ r adv hw
  rw [I.eval_wordOracleGame_lowerWith_eq oracle₁ prog s₁ limit (hfit₁ κ),
    I.eval_wordOracleGame_lowerWith_eq oracle₂ prog s₂ limit (hfit₂ κ)]
  exact h κ r adv hw

/-- Filtering bitstring oracle replies with `clampWord (bound κ)` incurs zero distinguishing
advantage over arbitrary `{Resource : Type*}` and `Within` whenever every supported reply has
length at most `bound κ`. -/
theorem indistinguishableWithin_clampWord_of_le
    {Op σ Adversary : Type} {Resource : Type*}
    (oracle : ℕ → (q : Op) → StateT σ PMF (List Bool))
    (prog : Adversary → ℕ → ProbOracleComp (fun _ : Op => List Bool) Bool)
    (s₀ : ℕ → σ) (bound : ℕ → ℕ)
    (hfit : ∀ κ q s, ∀ x ∈ (oracle κ q s).support, x.1.length ≤ bound κ)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin
      (clampWordOracleGame (fun _ => id) oracle prog s₀)
      (clampWordOracleGame (fun κ => clampWord (bound κ)) oracle prog s₀)
      Within (fun _ _ => 0) := by
  intro κ r adv _
  dsimp only [clampWordOracleGame, wordTypedGame, id_eq]
  have horacle : (fun q s => (oracle κ q s).map fun x => (x.1, x.2)) =
      (fun q s => (oracle κ q s).map fun x =>
        (clampWord (bound κ) x.1, x.2)) := by
    funext q s
    exact Cslib.Probability.PMF.map_congr_on_support (oracle κ q s) _ _ fun x hx => by
      simp only [clampWord_of_le (hfit κ q s x hx)]
  rw [horacle, Game.advantage_self]

end WordInterface

/-- Exact `PMF Bool` equality between `ucLoweredGame` and `ucGame` when every supported execution
machine reply encodes in at most `limit κ` bits. -/
theorem ucLoweredGame_eq_ucGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (limit : ℕ → ℕ) (test : UCTest n In Out AdvQ AdvR) (κ : ℕ)
    (hfit : ∀ q s,
      ∀ x ∈ (Machine.closeEval (((execMachine π A κ test.corrupted).handle q).run s)).support,
        ((WordInterface.exec party adv).reply q x.1).length ≤ limit κ) :
    ucLoweredGame π A party adv limit test κ = ucGame π A test κ := by
  let M := execMachine π A κ test.corrupted
  let iE := WordInterface.exec party adv
  dsimp only [ucLoweredGame, ucGame, exec]
  rw [Machine.eval_run_eq_bind_closeEval]
  congr 1
  funext s₀
  rw [ProbOracleComp.runWith_lowerWith iE _ hfit (test.env κ test.aux) s₀,
    ← Machine.closeEval_runFrom M (test.env κ test.aux) s₀]

/-- Lowering an admissible UC test environment achieves the exact `ucGame` concrete emulation bound
between `ucLoweredGame π A` and `ucLoweredGame φ S` whenever both execution machines fit within
`limit κ` bits. -/
theorem ucLoweredGame_indistinguishableWithin_of_ucGame
    {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type} {Resource : Type*}
    {π : Protocol n In Out NetQ₁ NetR₁} {φ : Protocol n In Out NetQ₂ NetR₂}
    {A : ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR}
    {S : ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR}
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (limit : ℕ → ℕ) {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hfitπ : ∀ κ r test, Within κ r test → ∀ q s,
      ∀ x ∈ (Machine.closeEval (((execMachine π A κ test.corrupted).handle q).run s)).support,
        ((WordInterface.exec party adv).reply q x.1).length ≤ limit κ)
    (hfitφ : ∀ κ r test, Within κ r test → ∀ q s,
      ∀ x ∈ (Machine.closeEval (((execMachine φ S κ test.corrupted).handle q).run s)).support,
        ((WordInterface.exec party adv).reply q x.1).length ≤ limit κ)
    (hReal : Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) Within ε) :
    Game.IndistinguishableWithin (ucLoweredGame π A party adv limit)
      (ucLoweredGame φ S party adv limit) Within ε := by
  intro κ r test hw
  rw [ucLoweredGame_eq_ucGame π A party adv limit test κ (hfitπ κ r test hw),
    ucLoweredGame_eq_ucGame φ S party adv limit test κ (hfitφ κ r test hw)]
  exact hReal κ r test hw

/-! ### Exact `0`-query upper bound and `0`-vs-`1` / bitwidth / off-image separations -/

private def clampWordSepWord (bound : ℕ) : List Bool :=
  List.replicate (bound + 1) true

private theorem isQueryBounded_singleQueryBind {ι : Type} (spec : ι → Type) {α : Type}
    (q : ι) (f : spec q → α) :
    ProbOracleComp.IsQueryBounded (ProbOracleComp.query q >>= fun r => pure (f r)) 1 :=
  (ProbOracleComp.isCostBounded_query (fun _ => 1) q).bind (m := 0) fun r =>
    OracleComp.IsCostBounded.pure (f r) 0

private noncomputable def constWordOracle (w : List Bool) (_ : Unit) (_ : Unit) :
    PMF (List Bool × Unit) :=
  PMF.pure (w, ())

private def clampWordSepDist (bound : ℕ) : ProbOracleComp (fun _ : Unit => List Bool) Bool := do
  let reply ← ProbOracleComp.query ()
  return reply == clampWordSepWord bound

/-- Sharp `bound + 1` clamping break: there exist a deterministic bitstring oracle whose replies
have length `bound + 1` and a `1`-query distinguisher achieving exact distinguishing advantage `1`
between the unclamped oracle and the `clampWord bound` oracle. -/
theorem exists_clampWord_exceed_advantage_one (bound : ℕ) :
    ∃ (oracle : ℕ → Unit → StateT Unit PMF (List Bool))
      (dist : ProbOracleComp (fun _ : Unit => List Bool) Bool),
      (∀ κ q s, ∀ x ∈ (oracle κ q s).support, x.1.length = bound + 1) ∧
      dist.IsQueryBounded 1 ∧
      Game.advantage
        (clampWordOracleGame (fun _ => id) oracle (fun _ _ => dist) (fun _ => ()) () bound)
        (clampWordOracleGame clampWord oracle (fun _ _ => dist) (fun _ => ()) () bound) = 1 := by
  refine ⟨fun _ => constWordOracle (clampWordSepWord bound), clampWordSepDist bound, ?_,
    isQueryBounded_singleQueryBind (fun _ : Unit => List Bool) ()
      (fun r => r == clampWordSepWord bound), ?_⟩
  · intro _ _ _ x hx
    dsimp only [constWordOracle] at hx
    rw [PMF.mem_support_pure_iff] at hx
    simp [hx, clampWordSepWord]
  · have hL : clampWordOracleGame (fun _ => id) (fun _ => constWordOracle (clampWordSepWord bound))
        (fun _ _ => clampWordSepDist bound) (fun _ => ()) () bound = PMF.pure true := by
      dsimp only [clampWordOracleGame, wordTypedGame, clampWordSepDist, constWordOracle]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      simp only [PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure, id_eq,
        beq_self_eq_true]
    have hR : clampWordOracleGame clampWord (fun _ => constWordOracle (clampWordSepWord bound))
        (fun _ _ => clampWordSepDist bound) (fun _ => ()) () bound = PMF.pure false := by
      have hlen : ¬ (clampWordSepWord bound).length ≤ bound := by simp [clampWordSepWord]
      have hcl : clampWord bound (clampWordSepWord bound) = [] := by
        simp only [clampWord, hlen, ↓reduceIte]
      have hne : ([] == clampWordSepWord bound) = false := by simp [clampWordSepWord]
      dsimp only [clampWordOracleGame, wordTypedGame, clampWordSepDist, constWordOracle]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      simp only [PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure, hcl, hne]
    rw [hL, hR]
    exact Game.advantage_pure_of_ne (by decide)

private def bitWordPort : WordPort Unit (List Bool) :=
  WordPort.ofDecoder Decoder.unit Decoder.bits

private def bitWordInterface : WordInterface (netSpec Unit (List Bool)) :=
  WordInterface.net bitWordPort

private def truncWord0 (limit : ℕ) : List Bool :=
  List.replicate limit false ++ [false]

private def truncWord1 (limit : ℕ) : List Bool :=
  List.replicate limit false ++ [true]

private def truncTypedDist (limit : ℕ) : ProbOracleComp (netSpec Unit (List Bool)) Bool := do
  let reply ← queryNet ()
  return reply == truncWord1 limit

private theorem eval_lowerWith_bitWord_const {Adversary : Type} (w : List Bool)
    (distLim lowerLim : ℕ) (adv : Adversary) (κ : ℕ) :
    wordOracleGame bitWordInterface (fun _ => constWordOracle w)
        (fun _ _ => (truncTypedDist distLim).lowerWith bitWordInterface lowerLim)
        (fun _ => ()) adv κ =
      PMF.pure (List.take lowerLim w == truncWord1 distLim) := by
  dsimp only [wordOracleGame, wordTypedGame, truncTypedDist, queryNet]
  rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    WordInterface.encodeOracle_apply]
  simp only [bitWordInterface, bitWordPort, WordInterface.net, WordPort.ofDecoder, Decoder.unit,
    Decoder.bits, constWordOracle, PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq,
    encBits_apply, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]

/-- Sharp `limit` vs `limit + 1` reply-truncation collapse and separation: there exist a `Unit /
List Bool` `WordInterface`, two deterministic `(limit + 1)`-bit oracles `oracle₀`, `oracle₁`, and
a `1`-query typed distinguisher `dist` such that:
1. every supported reply of `oracle₀` and `oracle₁` encodes in `limit + 1` bits (so
   `lowerWith ... (limit + 1)` preserves `wordTypedGame` by `eval_wordOracleGame_lowerWith_eq`);
2. after lowering with reply cap `limit`, both oracles induce the exact same `wordOracleGame` law
   (`0` distinguishing advantage);
3. `dist` achieves exact distinguishing advantage `1` between the typed game on `oracle₁` and the
   `limit`-truncated lowered game. -/
theorem exists_truncOracle_lowerWith_collapse_and_separation (limit κ : ℕ) :
    ∃ (iface : WordInterface (netSpec Unit (List Bool)))
      (oracle₀ oracle₁ : ℕ → Unit → StateT Unit PMF (List Bool))
      (dist : ProbOracleComp (netSpec Unit (List Bool)) Bool),
      dist.IsQueryBounded 1 ∧
      (∀ q s, ∀ x ∈ (oracle₀ κ q s).support, (iface.reply q x.1).length ≤ limit + 1) ∧
      (∀ q s, ∀ x ∈ (oracle₁ κ q s).support, (iface.reply q x.1).length ≤ limit + 1) ∧
      wordOracleGame iface oracle₀ (fun _ _ => dist.lowerWith iface limit) (fun _ => ()) () κ =
        wordOracleGame iface oracle₁ (fun _ _ => dist.lowerWith iface limit) (fun _ => ()) () κ ∧
      Game.advantage
        (wordTypedGame oracle₁ (fun _ _ => dist) (fun _ => ()) () κ)
        (wordOracleGame iface oracle₁ (fun _ _ => dist.lowerWith iface limit)
          (fun _ => ()) () κ) = 1 := by
  refine ⟨bitWordInterface, fun _ => constWordOracle (truncWord0 limit),
    fun _ => constWordOracle (truncWord1 limit), truncTypedDist limit,
    isQueryBounded_singleQueryBind (netSpec Unit (List Bool)) ()
      (fun r => r == truncWord1 limit), ?_, ?_, ?_, ?_⟩
  · intro _ _ x hx
    dsimp only [constWordOracle] at hx
    rw [PMF.mem_support_pure_iff] at hx
    simp [hx, bitWordInterface, bitWordPort, WordInterface.net, WordPort.ofDecoder,
      Decoder.bits, encBits_apply, truncWord0]
  · intro _ _ x hx
    dsimp only [constWordOracle] at hx
    rw [PMF.mem_support_pure_iff] at hx
    simp [hx, bitWordInterface, bitWordPort, WordInterface.net, WordPort.ofDecoder,
      Decoder.bits, encBits_apply, truncWord1]
  · rw [eval_lowerWith_bitWord_const, eval_lowerWith_bitWord_const]
    have ht0 : List.take limit (truncWord0 limit) = List.replicate limit false := by
      simp [truncWord0]
    have ht1 : List.take limit (truncWord1 limit) = List.replicate limit false := by
      simp [truncWord1]
    rw [ht0, ht1]
  · have hL : wordTypedGame (fun _ => constWordOracle (truncWord1 limit))
        (fun _ _ => truncTypedDist limit) (fun _ => ()) () κ = PMF.pure true := by
      dsimp only [wordTypedGame, truncTypedDist, queryNet]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      dsimp only [constWordOracle]
      simp only [PMF.pure_bind, beq_self_eq_true, ProbOracleComp.runWith_pure, PMF.pure_map]
    have hR : wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord1 limit))
        (fun _ _ => (truncTypedDist limit).lowerWith bitWordInterface limit)
        (fun _ => ()) () κ = PMF.pure false := by
      rw [eval_lowerWith_bitWord_const]
      have hneq : (List.take limit (truncWord1 limit) == truncWord1 limit) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have hlen := congrArg List.length h
        simp [truncWord1] at hlen
      rw [hneq]
    rw [hL, hR]
    exact Game.advantage_pure_of_ne (by decide)

/-- Minimal-query `q = 0` bound: every adversary making `0` external queries (with arbitrary private
randomness) achieves `0` distinguishing advantage between any two `wordOracleGame` oracles over
arbitrary (possibly distinct) state spaces `σ₁`, `σ₂` and initial states `s₁`, `s₂`, over
arbitrary `{Resource : Type*}` and `Within`. -/
theorem indistinguishableWithin_zeroQuery_encodeOracle
    {ι σ₁ σ₂ Adversary : Type} {Resource : Type*} {E : ι → Type} (I : WordInterface E)
    (oracle₁ : ℕ → (q : ι) → StateT σ₁ PMF (E q))
    (oracle₂ : ℕ → (q : ι) → StateT σ₂ PMF (E q))
    (prog : Adversary → ℕ → WordOracleComp I.Channel Bool)
    (s₁ : ℕ → σ₁) (s₂ : ℕ → σ₂)
    {Within : ℕ → Resource → Adversary → Prop}
    (hzero : ∀ κ r adv, Within κ r adv → (prog adv κ).IsQueryBounded 0) :
    Game.IndistinguishableWithin
      (wordOracleGame I oracle₁ prog s₁)
      (wordOracleGame I oracle₂ prog s₂) Within (fun _ _ => 0) := by
  intro κ r adv hw
  dsimp only [wordOracleGame, wordTypedGame]
  rw [ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero (I.encodeOracle (oracle₁ κ))
    (I.encodeOracle (oracle₂ κ)) (hzero κ r adv hw) (s₁ κ) (s₂ κ), Game.advantage_self]

/-- Matching `q = 1` separation: there exist a `Unit / List Bool` `WordInterface`, two `1`-bit
oracles, and a `1`-query typed distinguisher `dist` (lowered with cap `1`) achieving exact
distinguishing advantage `1` (contrasting `0` at `q = 0` by
`indistinguishableWithin_zeroQuery_encodeOracle`). -/
theorem exists_oneQuery_wordOracle_advantage_one (κ : ℕ) :
    ∃ (iface : WordInterface (netSpec Unit (List Bool)))
      (oracle₀ oracle₁ : ℕ → Unit → StateT Unit PMF (List Bool))
      (dist : ProbOracleComp (netSpec Unit (List Bool)) Bool),
      dist.IsQueryBounded 1 ∧
      Game.advantage
        (wordOracleGame iface oracle₀ (fun _ _ => dist.lowerWith iface 1) (fun _ => ()) () κ)
        (wordOracleGame iface oracle₁ (fun _ _ => dist.lowerWith iface 1) (fun _ => ()) () κ) =
        1 := by
  refine ⟨bitWordInterface, fun _ => constWordOracle (truncWord0 0),
    fun _ => constWordOracle (truncWord1 0), truncTypedDist 0,
    isQueryBounded_singleQueryBind (netSpec Unit (List Bool)) ()
      (fun r => r == truncWord1 0), ?_⟩
  rw [eval_lowerWith_bitWord_const, eval_lowerWith_bitWord_const]
  have hL : (List.take 1 (truncWord0 0) == truncWord1 0) = false := by decide
  have hR : (List.take 1 (truncWord1 0) == truncWord1 0) = true := by decide
  rw [hL, hR]
  exact Game.advantage_pure_of_ne (by decide)

/-- Off-image sharpness (`encodeOracle` vs `toOracleCodec.wordOracle` without `normalizeRequests`):
for a constant `true` typed oracle on a `ℕ / Bool` `WordInterface`, there exists a `1`-query
off-image distinguisher achieving exact distinguishing advantage `1` when request normalization is
omitted (vs `0` after `normalizeRequests`). -/
theorem exists_offImage_encodeOracle_vs_wordCodec_advantage_one (κ : ℕ) :
    ∃ (iface : WordInterface (netSpec ℕ Bool))
      (dist : WordOracleComp iface.Channel Bool),
      dist.IsQueryBounded 1 ∧
      Game.advantage
        (wordOracleGame iface (fun _ _ s => PMF.pure (true, s)) (fun _ _ => dist) (fun _ => ())
          () κ)
        (wordCodecOracleGame iface (fun _ _ s => PMF.pure (true, s)) (fun _ _ => dist)
          (fun _ => ()) () κ) = 1 := by
  let iface : WordInterface (netSpec ℕ Bool) :=
    WordInterface.net (WordPort.ofDecoder Decoder.unary Decoder.bool)
  let dist : WordOracleComp iface.Channel Bool := do
    let reply : List Bool ← ProbOracleComp.query (((), [false]) : iface.Channel × List Bool)
    return reply.headD false
  refine ⟨iface, dist,
    isQueryBounded_singleQueryBind (fun _ : iface.Channel × List Bool => List Bool)
      (((), [false]) : iface.Channel × List Bool) (fun r => r.headD false), ?_⟩
  have hdec :
      iface.toOracleCodec.decodeQuery (((), [false]) : iface.Channel × List Bool) = none := by
    have hnot : (iface.channel (iface.decodeQuery () [false]),
        iface.request (iface.decodeQuery () [false])) ≠
        (((), [false]) : iface.Channel × List Bool) := by
      intro h
      have hreq : iface.request (iface.decodeQuery () [false]) = [false] := congrArg Prod.snd h
      have hfalse : false ∈ ([false] : List Bool) := by simp
      rw [← hreq] at hfalse
      simp only [iface, WordInterface.net, WordPort.ofDecoder, Decoder.unary,
        List.length_singleton, encUnary_apply, List.mem_replicate] at hfalse
      exact Bool.false_ne_true hfalse.2
    dsimp only [WordInterface.toOracleCodec]
    split_ifs with heq
    · exact False.elim (hnot heq)
    · rfl
  have hL : wordOracleGame iface (fun _ _ s => PMF.pure (true, s))
      (fun _ _ => dist) (fun _ => ()) () κ = PMF.pure true := by
    have hstep :
        iface.encodeOracle (fun _ s => PMF.pure (true, s))
          (((), [false]) : iface.Channel × List Bool) () =
          PMF.pure ([true], ()) := by
      simpa [iface, WordInterface.net, WordPort.ofDecoder, Decoder.bool, encBool_apply] using
        WordInterface.encodeOracle_apply iface (fun _ s => PMF.pure (true, s))
          (iface.channel 0) [false] ()
    dsimp only [wordOracleGame, wordTypedGame, dist]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep]
    simp only [PMF.pure_bind, List.headD_cons, ProbOracleComp.runWith_pure, PMF.pure_map]
  have hR : wordCodecOracleGame iface (fun _ _ s => PMF.pure (true, s))
      (fun _ _ => dist) (fun _ => ()) () κ = PMF.pure false := by
    dsimp only [wordCodecOracleGame, wordTypedGame, dist]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      OracleCodec.wordOracle_of_decodeQuery_eq_none _ _ hdec]
    have hpure : ((pure ([] : List Bool) : StateT Unit PMF (List Bool)) ()) = PMF.pure ([], ()) :=
      rfl
    rw [hpure]
    simp only [PMF.pure_bind, List.headD_nil, ProbOracleComp.runWith_pure, PMF.pure_map]
  rw [hL, hR]
  exact Game.advantage_pure_of_ne (by decide)

end Cslib.Crypto.Protocols.UC
