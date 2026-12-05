/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Query budgets across the typed-to-word lowering

A `WordInterface` presents a typed stateful oracle on word channels (`WordInterface.encodeOracle`).
This module transfers concrete indistinguishability of two such word presentations, against word
programs with a query budget, to the typed oracles and typed programs with the same budget and the
same error.

Two transfers are given, because two lowerings of a typed program are in use.

* **Queries only.** A typed query can be answered with one word query whose whole reply is decoded.
  That lowering has the law of the typed program against every typed oracle, by
  `WordInterface.encodeOracle_apply` and `WordInterface.decodeReply_reply`, with no bound on the
  length of replies. `indistinguishableWithin_of_encodeOracle` uses it; the two oracles may have
  different state types and starting states.
* **Queries and a second word-level resource, at a fixed reply cap.** `ProbOracleComp.lowerWith`
  truncates each reply to `limit` bits before decoding. It is the lowering for which the library
  has running-time certificates (`WordInterface.isOraclePPTOn_lowerWith_query`), and it has the
  law of the typed program when the replies of the oracle fit the cap
  (`ProbOracleComp.runWith_lowerWith`). `indistinguishableWithin_of_lowerWith` carries any
  resource predicate on word programs, such as a running-time bound, next to the query budget:
  the typed program is charged that resource on its capped lowering, and its query budget is
  preserved by `IsQueryBounded.lowerWith`.

All budgets here count queries to the oracle; private samples of a program are free. Running time
is not measured in this module.

## Main results

* `Cslib.ProbOracleComp.indistinguishableWithin_of_encodeOracle`: the query-only transfer.
* `Cslib.ProbOracleComp.IsQueryBounded.lowerWith`: capped lowering preserves query budgets.
* `Cslib.ProbOracleComp.indistinguishableWithin_of_lowerWith`: the transfer at a fixed reply cap,
  with a second word-level resource.

## Planned use

The word-level statements about UC executions tracked in #11047 bound word environments; these
transfers bring such a bound back to the typed environments of `UC.Execution`. No module of the
library calls them yet.

## References

These statements are original infrastructure for `UC.WordInterface` (#11047).
-/

public section

namespace Cslib.ProbOracleComp

open Crypto Crypto.Protocols.UC Probability
open scoped NNReal

variable {ι : Type} {E : ι → Type} {α : Type}

/-- The word program for one typed query that decodes the whole reply word. -/
private def wholeReplyQuery (I : WordInterface E) (q : ι) : WordOracleComp I.Channel (E q) :=
  I.decodeReply q <$> ProbOracleComp.query (I.channel q, I.request q)

/-- Against the word presentation of a typed oracle, `wholeReplyQuery` is the typed query. -/
private theorem runWith_wholeReplyQuery (I : WordInterface E) {σ : Type}
    (oracle : (q : ι) → StateT σ PMF (E q)) (q : ι) (s : σ) :
    runWith (I.encodeOracle oracle) (wholeReplyQuery I q) s = oracle q s := by
  rw [wholeReplyQuery, runWith_map, runWith_query, WordInterface.encodeOracle_apply]
  generalize hq : I.decodeQuery (I.channel q) (I.request q) = q'
  rw [I.decodeQuery_request] at hq
  subst hq
  simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq, I.decodeReply_reply,
    Prod.mk.eta]
  exact PMF.map_id _

/-- **Query-only transfer from word programs to typed programs.** Let `o₁ κ` and `o₂ κ` be typed
stateful oracles, with any state types and starting states. If word programs making at most `N`
queries distinguish their word presentations with advantage at most `ε κ N`, then typed programs
making at most `N` queries distinguish the typed oracles with advantage at most `ε κ N`. No bound
on the length of replies is needed: the proof answers each typed query with one word query and
decodes the whole reply. -/
theorem indistinguishableWithin_of_encodeOracle (I : WordInterface E) {σ₁ σ₂ : ℕ → Type}
    (o₁ : ∀ κ, (q : ι) → StateT (σ₁ κ) PMF (E q)) (o₂ : ∀ κ, (q : ι) → StateT (σ₂ κ) PMF (E q))
    (init₁ : ∀ κ, σ₁ κ) (init₂ : ∀ κ, σ₂ κ) {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun (D : ℕ → WordOracleComp I.Channel Bool) κ =>
        (runWith (I.encodeOracle (o₁ κ)) (D κ) (init₁ κ)).map Prod.fst)
      (fun D κ => (runWith (I.encodeOracle (o₂ κ)) (D κ) (init₂ κ)).map Prod.fst)
      (fun κ N D => (D κ).IsQueryBounded N) ε) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp E Bool) κ => (runWith (o₁ κ) (D κ) (init₁ κ)).map Prod.fst)
      (fun D κ => (runWith (o₂ κ) (D κ) (init₂ κ)).map Prod.fst)
      (fun κ N D => (D κ).IsQueryBounded N) ε := fun κ N D hD => by
  have h' := h κ N (fun κ => simulate (wholeReplyQuery I) (D κ))
    (IsQueryBounded.simulate (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (IsQueryBounded.query _)) hD)
  have e : ∀ {σ : Type} (o : (q : ι) → StateT σ PMF (E q)),
      runWith (I.encodeOracle o) (simulate (wholeReplyQuery I) (D κ)) = runWith o (D κ) :=
    fun o => funext fun s => by
      rw [runWith_simulate]
      exact congrArg (fun f => runWith f (D κ) s)
        (funext fun q => funext fun t => runWith_wholeReplyQuery I o q t)
  simpa only [e] using h'

/-- Capped lowering makes one word query per typed query: a typed program with at most `N`
queries lowers to a word program with at most `N` queries, whatever the reply cap. -/
theorem IsQueryBounded.lowerWith (I : WordInterface E) (limit : ℕ)
    {program : ProbOracleComp E α} {N : ℕ} (h : program.IsQueryBounded N) :
    (program.lowerWith I limit).IsQueryBounded N :=
  IsQueryBounded.simulate (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (IsQueryBounded.query _))) h

/-- **Transfer at a fixed reply cap, with a second word-level resource.** Let `o₁ κ` and `o₂ κ`
be typed stateful oracles whose encoded replies have length at most `limit κ`, and let `Within`
be any resource predicate on word programs, such as a bound on running time. If word programs
within `Within κ r` that make at most `N` queries distinguish the word presentations with
advantage at most `ε κ (r, N)`, then so do typed programs that make at most `N` queries and whose
lowering at cap `limit κ` is within `Within κ r`. -/
theorem indistinguishableWithin_of_lowerWith (I : WordInterface E) {σ₁ σ₂ : ℕ → Type}
    (o₁ : ∀ κ, (q : ι) → StateT (σ₁ κ) PMF (E q)) (o₂ : ∀ κ, (q : ι) → StateT (σ₂ κ) PMF (E q))
    (init₁ : ∀ κ, σ₁ κ) (init₂ : ∀ κ, σ₂ κ) (limit : ℕ → ℕ)
    (hfit₁ : ∀ κ q s, ∀ x ∈ (o₁ κ q s).support, (I.reply q x.1).length ≤ limit κ)
    (hfit₂ : ∀ κ q s, ∀ x ∈ (o₂ κ q s).support, (I.reply q x.1).length ≤ limit κ)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → WordOracleComp I.Channel Bool) → Prop)
    {ε : ℕ → Resource × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun (D : ℕ → WordOracleComp I.Channel Bool) κ =>
        (runWith (I.encodeOracle (o₁ κ)) (D κ) (init₁ κ)).map Prod.fst)
      (fun D κ => (runWith (I.encodeOracle (o₂ κ)) (D κ) (init₂ κ)).map Prod.fst)
      (fun κ r D => Within κ r.1 D ∧ (D κ).IsQueryBounded r.2) ε) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp E Bool) κ => (runWith (o₁ κ) (D κ) (init₁ κ)).map Prod.fst)
      (fun D κ => (runWith (o₂ κ) (D κ) (init₂ κ)).map Prod.fst)
      (fun κ r D => Within κ r.1 (fun κ => (D κ).lowerWith I (limit κ)) ∧
        (D κ).IsQueryBounded r.2) ε := fun κ r D hD => by
  have h' := h κ r (fun κ => (D κ).lowerWith I (limit κ))
    ⟨hD.1, IsQueryBounded.lowerWith I (limit κ) hD.2⟩
  simpa only [runWith_lowerWith I (o₁ κ) (hfit₁ κ), runWith_lowerWith I (o₂ κ) (hfit₂ κ)]
    using h'

end Cslib.ProbOracleComp
