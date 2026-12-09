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
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Map

/-!
# Concrete call budgets, game transport, and truncation sharpness for UC port codecs

This module develops concrete-security bounds, `Game.IndistinguishableWithin` transfers, and
minimal-query / minimal-bitwidth sharpness separations for the binary word-interface infrastructure
in `CslibFrontier/Crypto/Protocols/UC/PortCodec.lean`,
`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`, and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean` (toward #11047, #6043, and #8377; all definitions
and bounds are library infrastructure rather than a cited theorem).

## Main definitions

* `Cslib.Crypto.Protocols.UC.wordOracleGame`,
  `Cslib.Crypto.Protocols.UC.wordTypedGame`,
  `Cslib.Crypto.Protocols.UC.wordCodecOracleGame`: concrete `Game` adapters for word oracles
  (`I.encodeOracle`), typed oracles, and partial canonical-only word oracles
  (`I.toOracleCodec.wordOracle`).
* `Cslib.Crypto.Protocols.UC.clampWordOracleGame`: bitstring oracle `Game` adapter applying a
  post-oracle word filter (such as `id` or `clampWord (bound κ)`).
* `Cslib.Crypto.Protocols.UC.ucLoweredGame`: `Game` adapter lowering a UC environment via
  `ProbOracleComp.lowerWith (WordInterface.exec party adv)` against
  `(WordInterface.exec party adv).encodeOracle`.
* `Cslib.Crypto.Protocols.UC.clampWordSepWord`, `Cslib.Crypto.Protocols.UC.clampWordSepDist`,
  `Cslib.Crypto.Protocols.UC.bitWordPort`, `Cslib.Crypto.Protocols.UC.truncTypedDist`,
  `Cslib.Crypto.Protocols.UC.offImageWordDist`: minimal `1`-query distinguishers and codecs for
  exact `= 1` truncation, `0`-vs-`1` query, and off-image normalization separations.

## Main results

* `Cslib.Crypto.Protocols.UC.clampWord_eq_self_iff`,
  `Cslib.Crypto.Protocols.UC.WordPort.decode_clampWord_query_eq`,
  `Cslib.Crypto.Protocols.UC.WordPort.decode_clampWord_reply_eq`: exact wire-length clamping
  round-trip characterization and decoder correctness.
* `Cslib.Crypto.Protocols.UC.WordInterface.isQueryBounded_lowerWith`,
  `Cslib.Crypto.Protocols.UC.WordInterface.isQueryBounded_lowerWith_ext`,
  `Cslib.Crypto.Protocols.UC.WordInterface.isQueryBounded_normalizeRequests_total`,
  `Cslib.Crypto.Protocols.UC.WordInterface.isQueryBounded_adapt_normalizeRequests`,
  `Cslib.Crypto.Protocols.UC.WordInterface.isQueryBounded_wordHandle`,
  `Cslib.Crypto.Protocols.UC.WordInterface.isQueryBounded_wordStep`: pointwise call- and
  query-budget preservation across lowering, request normalization, `wordHandle`, and
  `IdealFunctionality.wordStep`.
* `Cslib.Crypto.Protocols.UC.WordInterface.indistinguishableWithin_lowerWith`,
  `Cslib.Crypto.Protocols.UC.WordInterface.indistinguishableWithin_lowerWith_vs_typed`,
  `Cslib.Crypto.Protocols.UC.WordInterface.indistinguishableWithin_encodeOracle_normalizeRequests`,
  `Cslib.Crypto.Protocols.UC.WordInterface.indistinguishableWithin_clampWord_of_le`,
  `Cslib.Crypto.Protocols.UC.ucLoweredGame_indistinguishableWithin`: `0`-error `{Resource : Type*}`
  game and UC lowering transfers.
* `Cslib.Crypto.Protocols.UC.advantage_clampWord_exceed_eq_one`,
  `Cslib.Crypto.Protocols.UC.eval_lowerWith_truncOracle_eq`,
  `Cslib.Crypto.Protocols.UC.advantage_truncOracle_lowerWith_eq_one`,
  `Cslib.Crypto.Protocols.UC.indistinguishableWithin_zeroQuery_encodeOracle`,
  `Cslib.Crypto.Protocols.UC.advantage_oneQuery_bitWord_eq_one`,
  `Cslib.Crypto.Protocols.UC.advantage_offImage_encodeOracle_vs_wordCodec_eq_one`: exact `= 1` vs
  `= 0` sharpness separations for `(bound + 1)`-bit clamping/truncation, `0`-vs-`1` query
  thresholds, and un-normalized off-image queries.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Turing.MultiTapeTM Cslib.Probability
open scoped NNReal

/-! ### Clamping invariants and decoder round-trips -/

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

/-- Clamping strictly changes any word longer than `bound`. -/
theorem clampWord_ne_self_of_lt {bound : ℕ} {w : List Bool} (h : bound < w.length) :
    clampWord bound w ≠ w :=
  fun heq => Nat.not_le_of_gt h ((clampWord_eq_self_iff bound w).mp heq)

/-- Clamping an encoded value whose encoding fits in `bound` bits preserves `WordCodec.decode`. -/
theorem WordCodec.decode_clampWord_eq {α : Type} (codec : WordCodec α) {bound : ℕ} {a : α}
    (h : (codec.enc a).length ≤ bound) :
    codec.decode (clampWord bound (codec.enc a)) = a := by
  rw [clampWord_of_le h, codec.decode_enc]

/-- Clamping an encoded `WordPort` query fitting in `bound` bits preserves `queryDecoder.decode`.
-/
theorem WordPort.decode_clampWord_query_eq {Q R : Type} (port : WordPort Q R) {bound : ℕ} {q : Q}
    (h : (port.query q).length ≤ bound) :
    port.queryDecoder.decode (clampWord bound (port.query q)) = q := by
  rw [clampWord_of_le h, port.queryDecoder.decode_enc]

/-- Clamping an encoded `WordPort` reply fitting in `bound` bits preserves `replyDecoder.decode`.
-/
theorem WordPort.decode_clampWord_reply_eq {Q R : Type} (port : WordPort Q R) {bound : ℕ} {r : R}
    (h : (port.reply r).length ≤ bound) :
    port.replyDecoder.decode (clampWord bound (port.reply r)) = r := by
  rw [clampWord_of_le h, port.replyDecoder.decode_enc]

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

/-- Lowering preserves external query budgets `ProbOracleComp.IsQueryBounded` (private random
samples cost `0`). -/
theorem isQueryBounded_lowerWith_ext {ι α : Type} {E : ι → Type} (I : WordInterface E)
    (limit : ℕ) {program : ProbOracleComp E α} {n : ℕ}
    (h : program.IsQueryBounded n) :
    (program.lowerWith I limit).IsQueryBounded n :=
  I.isCostBounded_lowerWith limit (fun _ => le_rfl) h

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

/-- Adapting a normalized word program via `I.toOracleCodec.adapt` preserves total call budgets
`OracleComp.IsQueryBounded`. -/
theorem isQueryBounded_adapt_normalizeRequests {ι α : Type} {E : ι → Type}
    (I : WordInterface E) {program : WordOracleComp I.Channel α} {n : ℕ}
    (h : OracleComp.IsQueryBounded program n) :
    OracleComp.IsQueryBounded (I.toOracleCodec.adapt (I.normalizeRequests program)) n := by
  have h' : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 1))
      (I.normalizeRequests program) n :=
    (I.isQueryBounded_normalizeRequests_total h).of_le fun q => by cases q <;> rfl
  dsimp only [OracleCodec.adapt]
  refine (ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 1)
    (cost := fun _ => 1) (cost' := fun _ => 1) (fun cw => ?_) h').of_le
      (fun q => by cases q <;> rfl)
  dsimp only [OracleCodec.wordOracle]
  cases I.toOracleCodec.decodeQuery cw with
  | none =>
    exact (OracleComp.IsCostBounded.pure [] 0).mono (Nat.zero_le _)
  | some q =>
    rw [OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query (Sum.inr q : ℕ ⊕ ι)

/-- Lowering a single `queryNet` call over `WordInterface.net port` uses at most `1` total call
(and at most `1` external query). -/
theorem isQueryBounded_netCall {Q R : Type} (port : WordPort Q R) (limit : ℕ) (q : Q) :
    OracleComp.IsQueryBounded
        (ProbOracleComp.lowerWith (WordInterface.net port) limit (queryNet q)) 1 ∧
      (ProbOracleComp.lowerWith (WordInterface.net port) limit (queryNet q)).IsQueryBounded 1 := by
  have h1 : OracleComp.IsQueryBounded (queryNet (NetQ := Q) (NetR := R) q) 1 :=
    OracleComp.IsCostBounded.query (Sum.inr q : ℕ ⊕ Q)
  have h2 : (queryNet (NetQ := Q) (NetR := R) q).IsQueryBounded 1 :=
    ProbOracleComp.isCostBounded_query (fun _ => 1) q
  exact ⟨(WordInterface.net port).isQueryBounded_lowerWith limit h1,
    (WordInterface.net port).isQueryBounded_lowerWith_ext limit h2⟩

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

/-! ### Concrete `{Resource : Type*}`-general game and UC lowering transport -/

/-- `Game` adapter evaluating a word adversary against `I.encodeOracle oracle` from `s₀`. -/
@[expose] noncomputable def wordOracleGame {ι σ Adversary : Type} {E : ι → Type}
    (I : WordInterface E)
    (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (prog : Adversary → ℕ → WordOracleComp I.Channel Bool)
    (s₀ : ℕ → σ) (adv : Adversary) (κ : ℕ) : Game :=
  (ProbOracleComp.runWith (I.encodeOracle (oracle κ)) (prog adv κ) (s₀ κ)).map Prod.fst

/-- `Game` adapter evaluating a typed adversary against `oracle` from `s₀`. -/
@[expose] noncomputable def wordTypedGame {ι σ Adversary : Type} {E : ι → Type}
    (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (prog : Adversary → ℕ → ProbOracleComp E Bool)
    (s₀ : ℕ → σ) (adv : Adversary) (κ : ℕ) : Game :=
  (ProbOracleComp.runWith (oracle κ) (prog adv κ) (s₀ κ)).map Prod.fst

/-- `Game` adapter evaluating a word adversary against the partial canonical-only oracle
`I.toOracleCodec.wordOracle (oracle κ)` from `s₀`. -/
@[expose] noncomputable def wordCodecOracleGame {ι σ Adversary : Type} {E : ι → Type}
    (I : WordInterface E)
    (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (prog : Adversary → ℕ → WordOracleComp I.Channel Bool)
    (s₀ : ℕ → σ) (adv : Adversary) (κ : ℕ) : Game :=
  (ProbOracleComp.runWith (I.toOracleCodec.wordOracle (oracle κ)) (prog adv κ) (s₀ κ)).map
    Prod.fst

/-- `Game` adapter evaluating a single-channel bitstring oracle with post-filter `filter` applied
to each returned word. -/
@[expose] noncomputable def clampWordOracleGame {Op σ Adversary : Type}
    (filter : ℕ → List Bool → List Bool)
    (oracle : ℕ → (q : Op) → StateT σ PMF (List Bool))
    (prog : Adversary → ℕ → ProbOracleComp (fun _ : Op => List Bool) Bool)
    (s₀ : ℕ → σ) (adv : Adversary) (κ : ℕ) : Game :=
  (ProbOracleComp.runWith (fun q s => (oracle κ q s).map fun x => (filter κ x.1, x.2))
    (prog adv κ) (s₀ κ)).map Prod.fst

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

/-- When every supported reply of `oracle` encodes in at most `limit` bits, `wordOracleGame` on
`prog.lowerWith I limit` equals `wordTypedGame` on `prog`. -/
theorem eval_wordOracleGame_lowerWith_eq {ι σ Adversary : Type} {E : ι → Type}
    (I : WordInterface E) (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (prog : Adversary → ℕ → ProbOracleComp E Bool) (s₀ : ℕ → σ) (limit : ℕ → ℕ)
    (hfit : ∀ κ q s, ∀ x ∈ (oracle κ q s).support, (I.reply q x.1).length ≤ limit κ)
    (adv : Adversary) (κ : ℕ) :
    wordOracleGame I oracle (fun a k => (prog a k).lowerWith I (limit k)) s₀ adv κ =
      wordTypedGame oracle prog s₀ adv κ := by
  dsimp only [wordOracleGame, wordTypedGame]
  rw [ProbOracleComp.runWith_lowerWith I (oracle κ) (hfit κ) (prog adv κ) (s₀ κ)]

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
  rw [I.eval_wordOracleGame_lowerWith_eq oracle₁ prog s₁ limit hfit₁ adv κ,
    I.eval_wordOracleGame_lowerWith_eq oracle₂ prog s₂ limit hfit₂ adv κ]
  exact h κ r adv hw

/-- Zero distinguishing advantage between the lowered `wordOracleGame` and the original typed
`wordTypedGame` over arbitrary `{Resource : Type*}` and `Within` when replies fit in `limit κ` bits.
-/
theorem indistinguishableWithin_lowerWith_vs_typed {ι σ Adversary : Type} {Resource : Type*}
    {E : ι → Type} (I : WordInterface E)
    (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (prog : Adversary → ℕ → ProbOracleComp E Bool)
    (s₀ : ℕ → σ) (limit : ℕ → ℕ)
    (hfit : ∀ κ q s, ∀ x ∈ (oracle κ q s).support, (I.reply q x.1).length ≤ limit κ)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin
      (wordOracleGame I oracle (fun a κ => (prog a κ).lowerWith I (limit κ)) s₀)
      (wordTypedGame oracle prog s₀) Within (fun _ _ => 0) := by
  intro κ r adv _
  rw [I.eval_wordOracleGame_lowerWith_eq oracle prog s₀ limit hfit adv κ, Game.advantage_self]

/-- Zero distinguishing advantage between `wordOracleGame` (`I.encodeOracle`) on `prog` and
`wordCodecOracleGame` (`I.toOracleCodec.wordOracle`) on `I.normalizeRequests prog`, over
arbitrary `{Resource : Type*}` and `Within`, with no reply-length condition. -/
theorem indistinguishableWithin_encodeOracle_normalizeRequests
    {ι σ Adversary : Type} {Resource : Type*} {E : ι → Type} (I : WordInterface E)
    (oracle : ℕ → (q : ι) → StateT σ PMF (E q))
    (prog : Adversary → ℕ → WordOracleComp I.Channel Bool) (s₀ : ℕ → σ)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin
      (wordOracleGame I oracle prog s₀)
      (wordCodecOracleGame I oracle (fun a κ => I.normalizeRequests (prog a κ)) s₀)
      Within (fun _ _ => 0) := by
  intro κ r adv _
  dsimp only [wordOracleGame, wordCodecOracleGame]
  rw [I.runWith_encodeOracle_eq_wordOracle_normalizeRequests (oracle κ) (prog adv κ) (s₀ κ),
    Game.advantage_self]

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
  dsimp only [clampWordOracleGame, id_eq]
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

/-- Zero distinguishing advantage between `ucLoweredGame` and `ucGame` over arbitrary
`{Resource : Type*}` and `Within` whenever execution-machine replies fit within `limit κ` bits. -/
theorem ucLoweredGame_indistinguishableWithin {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {Resource : Type*} (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (limit : ℕ → ℕ)
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop)
    (hfit : ∀ κ r test, Within κ r test → ∀ q s,
      ∀ x ∈ (Machine.closeEval (((execMachine π A κ test.corrupted).handle q).run s)).support,
        ((WordInterface.exec party adv).reply q x.1).length ≤ limit κ) :
    Game.IndistinguishableWithin (ucLoweredGame π A party adv limit) (ucGame π A)
      Within (fun _ _ => 0) := by
  intro κ r test hw
  rw [ucLoweredGame_eq_ucGame π A party adv limit test κ (hfit κ r test hw), Game.advantage_self]

/-- Lowering an admissible `ucWithinCalls` test environment preserves its total call budget
`OracleComp.IsQueryBounded` while achieving the exact `ucGame` concrete emulation bound against a
target simulator `S`. -/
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
    (∀ κ qZ test, ucWithinCalls κ qZ test →
      OracleComp.IsQueryBounded
        (ProbOracleComp.lowerWith (WordInterface.exec party adv) (limit κ)
          (test.env κ test.aux)) qZ) ∧
      Game.IndistinguishableWithin (ucLoweredGame π A party adv limit)
        (ucLoweredGame φ S party adv limit) Within ε := by
  refine ⟨fun κ _ test hZ => (WordInterface.exec party adv).isQueryBounded_lowerWith (limit κ) hZ,
    fun κ r test hw => ?_⟩
  rw [ucLoweredGame_eq_ucGame π A party adv limit test κ (hfitπ κ r test hw),
    ucLoweredGame_eq_ucGame φ S party adv limit test κ (hfitφ κ r test hw)]
  exact hReal κ r test hw

/-! ### Exact truncation, minimal-query, and off-image sharpness separations -/

/-- Constant `(bound + 1)`-bit witness word used to break `clampWord bound`. -/
@[expose] def clampWordSepWord (bound : ℕ) : List Bool :=
  List.replicate (bound + 1) true

private theorem isQueryBounded_singleQueryBind {ι : Type} (spec : ι → Type) {α : Type}
    (q : ι) (f : spec q → α) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= fun r => pure (f r)) 1 ∧
      ProbOracleComp.IsQueryBounded (ProbOracleComp.query q >>= fun r => pure (f r)) 1 := by
  refine ⟨?_, ?_⟩
  · dsimp only [OracleComp.IsQueryBounded, ProbOracleComp.query]
    exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec spec)
      (cost := fun _ => 1) (Sum.inr q)).bind (m := 0) fun r =>
      OracleComp.IsCostBounded.pure (f r) 0).mono (Nat.add_zero 1).le
  · exact (ProbOracleComp.isCostBounded_query (fun _ => 1) q).bind (m := 0) fun r =>
      OracleComp.IsCostBounded.pure (f r) 0

/-- Deterministic stateless bitstring oracle returning `w`. -/
@[expose] noncomputable def constWordOracle (w : List Bool) (_ : Unit) (_ : Unit) :
    PMF (List Bool × Unit) :=
  PMF.pure (w, ())

/-- `1`-query bitstring distinguisher checking whether the oracle returns `clampWordSepWord bound`.
-/
@[expose] def clampWordSepDist (bound : ℕ) : ProbOracleComp (fun _ : Unit => List Bool) Bool := do
  let reply ← ProbOracleComp.query ()
  return reply == clampWordSepWord bound

/-- `clampWordSepDist` makes exactly `1` total call (and `1` external query). -/
theorem isQueryBounded_clampWordSepDist (bound : ℕ) :
    OracleComp.IsQueryBounded (clampWordSepDist bound) 1 ∧
      (clampWordSepDist bound).IsQueryBounded 1 :=
  isQueryBounded_singleQueryBind (fun _ : Unit => List Bool) ()
    (fun r => r == clampWordSepWord bound)

/-- Sharp `bound + 1` clamping break: on a `(bound + 1)`-bit reply, `clampWordSepDist bound`
achieves exact distinguishing advantage `1` between the unclamped oracle and the `clampWord bound`
oracle. -/
theorem advantage_clampWord_exceed_eq_one (bound : ℕ) :
    Game.advantage
      (clampWordOracleGame (fun _ => id) (fun _ => constWordOracle (clampWordSepWord bound))
        (fun _ _ => clampWordSepDist bound) (fun _ => ()) () bound)
      (clampWordOracleGame clampWord (fun _ => constWordOracle (clampWordSepWord bound))
        (fun _ _ => clampWordSepDist bound) (fun _ => ()) () bound) = 1 := by
  have hL : clampWordOracleGame (fun _ => id) (fun _ => constWordOracle (clampWordSepWord bound))
      (fun _ _ => clampWordSepDist bound) (fun _ => ()) () bound = PMF.pure true := by
    dsimp only [clampWordOracleGame, clampWordSepDist, constWordOracle]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    simp only [PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure, id_eq, beq_self_eq_true]
  have hR : clampWordOracleGame clampWord (fun _ => constWordOracle (clampWordSepWord bound))
      (fun _ _ => clampWordSepDist bound) (fun _ => ()) () bound = PMF.pure false := by
    have hlen : ¬ (clampWordSepWord bound).length ≤ bound := by
      simp [clampWordSepWord]
    have hcl : clampWord bound (clampWordSepWord bound) = [] := by
      simp only [clampWord, hlen, ↓reduceIte]
    have hne : ([] == clampWordSepWord bound) = false := by
      simp [clampWordSepWord]
    dsimp only [clampWordOracleGame, clampWordSepDist, constWordOracle]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    simp only [PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure, hcl, hne]
  rw [hL, hR]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

/-- Concrete `WordPort` carrying `Unit` queries and raw bitstring replies via `Decoder.bits`. -/
@[expose] def bitWordPort : WordPort Unit (List Bool) :=
  WordPort.ofDecoder Decoder.unit Decoder.bits

/-- Concrete `WordInterface` wrapping `bitWordPort`. -/
@[expose] def bitWordInterface : WordInterface (netSpec Unit (List Bool)) :=
  WordInterface.net bitWordPort

/-- `(limit + 1)`-bit witness ending in `false` (agrees with `truncWord1 limit` on prefix `limit`).
-/
@[expose] def truncWord0 (limit : ℕ) : List Bool :=
  List.replicate limit false ++ [false]

/-- `(limit + 1)`-bit witness ending in `true` (differs from `truncWord0 limit` at bit `limit`).
-/
@[expose] def truncWord1 (limit : ℕ) : List Bool :=
  List.replicate limit false ++ [true]

/-- `1`-query typed distinguisher calling `queryNet ()` and comparing against `truncWord1 limit`. -/
@[expose] def truncTypedDist (limit : ℕ) : ProbOracleComp (netSpec Unit (List Bool)) Bool := do
  let reply ← queryNet ()
  return reply == truncWord1 limit

/-- `truncTypedDist` makes at most `1` total call and `1` external query. -/
theorem isQueryBounded_truncTypedDist (limit : ℕ) :
    OracleComp.IsQueryBounded (truncTypedDist limit) 1 ∧
      (truncTypedDist limit).IsQueryBounded 1 :=
  isQueryBounded_singleQueryBind (netSpec Unit (List Bool)) ()
    (fun r => r == truncWord1 limit)

private theorem eval_lowerWith_bitWord_const {Adversary : Type} (w : List Bool)
    (distLim lowerLim : ℕ) (adv : Adversary) (κ : ℕ) :
    wordOracleGame bitWordInterface (fun _ => constWordOracle w)
        (fun _ _ => (truncTypedDist distLim).lowerWith bitWordInterface lowerLim)
        (fun _ => ()) adv κ =
      PMF.pure (List.take lowerLim w == truncWord1 distLim) := by
  dsimp only [wordOracleGame, truncTypedDist, queryNet]
  rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    WordInterface.encodeOracle_apply]
  simp only [bitWordInterface, bitWordPort, WordInterface.net, WordPort.ofDecoder, Decoder.unit,
    Decoder.bits, constWordOracle, PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq,
    encBits_apply, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]

/-- Reply-truncation collapse at bound `limit`: lowering with reply cap `limit` makes
`truncWord0 limit` and `truncWord1 limit` (`limit + 1` bits) distributionally identical (`0`
advantage) because `List.take limit` drops the `(limit + 1)`-st bit. -/
theorem eval_lowerWith_truncOracle_eq (limit : ℕ) (κ : ℕ) :
    wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord0 limit))
        (fun _ _ => (truncTypedDist limit).lowerWith bitWordInterface limit)
        (fun _ => ()) () κ =
      wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord1 limit))
        (fun _ _ => (truncTypedDist limit).lowerWith bitWordInterface limit)
        (fun _ => ()) () κ := by
  rw [eval_lowerWith_bitWord_const, eval_lowerWith_bitWord_const]
  have ht0 : List.take limit (truncWord0 limit) = List.replicate limit false := by
    simp [truncWord0]
  have ht1 : List.take limit (truncWord1 limit) = List.replicate limit false := by
    simp [truncWord1]
  rw [ht0, ht1]

/-- Sharp `limit` vs `limit + 1` lowering break: when replies have `limit + 1` bits (`truncWord1
limit`), `truncTypedDist limit` achieves exact distinguishing advantage `1` between the typed
game (equivalently `lowerWith ... (limit + 1)`) and the `limit`-truncated lowered game. -/
theorem advantage_truncOracle_lowerWith_eq_one (limit κ : ℕ) :
    Game.advantage
      (wordTypedGame (fun _ => constWordOracle (truncWord1 limit))
        (fun _ _ => truncTypedDist limit) (fun _ => ()) () κ)
      (wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord1 limit))
        (fun _ _ => (truncTypedDist limit).lowerWith bitWordInterface limit)
        (fun _ => ()) () κ) = 1 := by
  have hL : wordTypedGame (fun _ => constWordOracle (truncWord1 limit))
      (fun _ _ => truncTypedDist limit) (fun _ => ()) () κ = PMF.pure true := by
    dsimp only [wordTypedGame, truncTypedDist, queryNet]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    simp only [constWordOracle, PMF.pure_bind, beq_self_eq_true]
    erw [ProbOracleComp.runWith_pure]
    simp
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
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

private theorem runWith_congr_of_isQueryBounded_zero {ι σ α : Type} {spec : ι → Type}
    (o₁ o₂ : (q : ι) → StateT σ PMF (spec q)) {program : ProbOracleComp spec α}
    (h : program.IsQueryBounded 0) (s : σ) :
    ProbOracleComp.runWith o₁ program s = ProbOracleComp.runWith o₂ program s := by
  induction program using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q cont ih =>
    rcases q with k | q
    · have hq := OracleComp.IsCostBounded.liftBind_iff.mp h
      have hcont : ∀ a, ProbOracleComp.IsQueryBounded (cont a) 0 := hq.2
      change ProbOracleComp.runWith o₁ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s =
        ProbOracleComp.runWith o₂ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample]
      congr 1
      funext ⟨a, s'⟩
      exact ih a (hcont a) s'
    · have hq := OracleComp.IsCostBounded.liftBind_iff.mp h
      simp only [Sum.elim_inr] at hq
      omega

/-- Minimal-query `q = 0` bound: every adversary making `0` external queries (with arbitrary private
randomness) achieves `0` distinguishing advantage between any two `wordOracleGame` oracles sharing
`s₀`, over arbitrary `{Resource : Type*}` and `Within`. -/
theorem indistinguishableWithin_zeroQuery_encodeOracle
    {ι σ Adversary : Type} {Resource : Type*} {E : ι → Type} (I : WordInterface E)
    (oracle₁ oracle₂ : ℕ → (q : ι) → StateT σ PMF (E q))
    (prog : Adversary → ℕ → WordOracleComp I.Channel Bool) (s₀ : ℕ → σ)
    {Within : ℕ → Resource → Adversary → Prop}
    (hzero : ∀ κ r adv, Within κ r adv → (prog adv κ).IsQueryBounded 0) :
    Game.IndistinguishableWithin
      (wordOracleGame I oracle₁ prog s₀)
      (wordOracleGame I oracle₂ prog s₀) Within (fun _ _ => 0) := by
  intro κ r adv hw
  dsimp only [wordOracleGame]
  rw [runWith_congr_of_isQueryBounded_zero (I.encodeOracle (oracle₁ κ))
    (I.encodeOracle (oracle₂ κ)) (hzero κ r adv hw) (s₀ κ), Game.advantage_self]

/-- Matching `q = 1` separation: at `1` query, `truncTypedDist 0` (via `lowerWith ... 1`)
separates `truncWord0 0 = [false]` from `truncWord1 0 = [true]` with exact advantage `1`. -/
theorem advantage_oneQuery_bitWord_eq_one (κ : ℕ) :
    Game.advantage
      (wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord0 0))
        (fun _ _ => (truncTypedDist 0).lowerWith bitWordInterface 1) (fun _ => ()) () κ)
      (wordOracleGame bitWordInterface (fun _ => constWordOracle (truncWord1 0))
        (fun _ _ => (truncTypedDist 0).lowerWith bitWordInterface 1) (fun _ => ()) () κ) = 1 := by
  rw [eval_lowerWith_bitWord_const, eval_lowerWith_bitWord_const]
  have hL : (List.take 1 (truncWord0 0) == truncWord1 0) = false := by decide
  have hR : (List.take 1 (truncWord1 0) == truncWord1 0) = true := by decide
  rw [hL, hR]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

/-- Concrete `WordPort ℕ Bool` using unary queries (`encUnary`) and boolean replies (`encBool`).
-/
@[expose] def unaryBoolPort : WordPort ℕ Bool :=
  WordPort.ofDecoder Decoder.unary Decoder.bool

/-- Concrete `WordInterface` wrapping `unaryBoolPort`; `[false]` is off-image for `encUnary`. -/
@[expose] def unaryBoolInterface : WordInterface (netSpec ℕ Bool) :=
  WordInterface.net unaryBoolPort

/-- `1`-query off-image word distinguisher querying `((), [false])` and returning the reply head
bit. -/
@[expose] def offImageWordDist : WordOracleComp unaryBoolInterface.Channel Bool := do
  let reply : List Bool ← ProbOracleComp.query ((), [false])
  return reply.headD false

/-- `offImageWordDist` makes at most `1` total call and `1` external query. -/
theorem isQueryBounded_offImageWordDist :
    OracleComp.IsQueryBounded offImageWordDist 1 ∧ offImageWordDist.IsQueryBounded 1 :=
  isQueryBounded_singleQueryBind (fun _ : unaryBoolInterface.Channel × List Bool => List Bool)
    ((), [false]) (fun r => r.headD false)

/-- Off-image sharpness (`encodeOracle` vs `toOracleCodec.wordOracle` without `normalizeRequests`):
for a constant `true` typed oracle on `unaryBoolInterface`, the `1`-query off-image distinguisher
`offImageWordDist` achieves exact distinguishing advantage `1` when normalization is omitted (vs
`0` after `normalizeRequests` by `indistinguishableWithin_encodeOracle_normalizeRequests`). -/
theorem advantage_offImage_encodeOracle_vs_wordCodec_eq_one (κ : ℕ) :
    Game.advantage
      (wordOracleGame unaryBoolInterface
        (fun _ _ s => PMF.pure (true, s)) (fun _ _ => offImageWordDist) (fun _ => ()) () κ)
      (wordCodecOracleGame unaryBoolInterface
        (fun _ _ s => PMF.pure (true, s)) (fun _ _ => offImageWordDist) (fun _ => ()) () κ) =
      1 := by
  have hdec : unaryBoolInterface.toOracleCodec.decodeQuery ((), [false]) = none := by
    have hnot : (unaryBoolInterface.channel
        (unaryBoolInterface.decodeQuery () [false]),
        unaryBoolInterface.request (unaryBoolInterface.decodeQuery () [false])) ≠
        ((), [false]) := by
      intro h
      have hreq : unaryBoolInterface.request (unaryBoolInterface.decodeQuery () [false]) =
          [false] := congrArg Prod.snd h
      have hfalse : false ∈ ([false] : List Bool) := by simp
      rw [← hreq] at hfalse
      simp only [unaryBoolInterface, unaryBoolPort, WordInterface.net,
        WordPort.ofDecoder, Decoder.unary, List.length_singleton, encUnary_apply,
        List.mem_replicate] at hfalse
      exact Bool.false_ne_true hfalse.2
    dsimp only [WordInterface.toOracleCodec]
    split_ifs with heq
    · exact False.elim (hnot heq)
    · rfl
  have hL : wordOracleGame unaryBoolInterface (fun _ _ s => PMF.pure (true, s))
      (fun _ _ => offImageWordDist) (fun _ => ()) () κ = PMF.pure true := by
    dsimp only [wordOracleGame, offImageWordDist]
    erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      WordInterface.encodeOracle_apply]
    simp only [unaryBoolInterface, unaryBoolPort, WordInterface.net, WordPort.ofDecoder,
      Decoder.bool, PMF.pure_map, PMF.pure_bind, encBool_apply, List.headD_cons]
    erw [ProbOracleComp.runWith_pure]
    simp
  have hR : wordCodecOracleGame unaryBoolInterface (fun _ _ s => PMF.pure (true, s))
      (fun _ _ => offImageWordDist) (fun _ => ()) () κ = PMF.pure false := by
    dsimp only [wordCodecOracleGame, offImageWordDist]
    erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      OracleCodec.wordOracle_of_decodeQuery_eq_none _ _ hdec]
    erw [show ((pure ([] : List Bool) : StateT Unit PMF (List Bool)) ()) = PMF.pure ([], ())
      from rfl]
    simp only [PMF.pure_bind]
    erw [ProbOracleComp.runWith_pure]
    simp
  rw [hL, hR]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

end Cslib.Crypto.Protocols.UC
