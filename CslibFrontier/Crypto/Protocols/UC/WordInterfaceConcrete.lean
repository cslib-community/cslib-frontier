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

/-!
# Query budgets across the typed-to-word lowering

`ProbOracleComp.lowerWith` turns a program over a typed interface into a program over the word
channels of a `WordInterface`. It makes one word query for each typed query, so query
budgets are preserved, and by `ProbOracleComp.runWith_lowerWith` the lowered program has the law of
the typed program against every typed oracle whose encoded replies fit the reply bound.

Together these give a concrete transfer with no loss: if two typed oracles, presented through the
word interface, cannot be told apart by word programs making `N` queries except with advantage
`ε κ N`, then typed programs making `N` queries cannot tell the typed oracles apart except with
the same advantage.

Only query counts are treated. The running time of encoding requests and decoding replies is not
measured here.

## Main results

* `Cslib.ProbOracleComp.IsQueryBounded.lowerWith`: lowering preserves query budgets.
* `Cslib.ProbOracleComp.indistinguishableWithin_of_lowerWith`: concrete indistinguishability
  against word programs gives the same bound against typed programs.

## References

These statements are original infrastructure for `UC.WordInterface` (#11047).
-/

public section

namespace Cslib.ProbOracleComp

open Crypto Crypto.Protocols.UC Probability
open scoped NNReal

variable {ι : Type} {E : ι → Type} {α : Type}

/-- Lowering makes one word query per typed query: a typed program with at most `N` queries
lowers to a word program with at most `N` queries, whatever the reply bound. -/
theorem IsQueryBounded.lowerWith (I : WordInterface E) (limit : ℕ)
    {program : ProbOracleComp E α} {N : ℕ} (h : program.IsQueryBounded N) :
    (program.lowerWith I limit).IsQueryBounded N :=
  IsQueryBounded.simulate (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (IsQueryBounded.query _))) h

/-- **Concrete transfer from word programs to typed programs.** Let `o₁ κ` and `o₂ κ` be typed
stateful oracles whose encoded replies have length at most `limit κ`. If word programs making at
most `N` queries distinguish their word presentations with advantage at most `ε κ N`, then typed
programs making at most `N` queries distinguish the typed oracles with advantage at most
`ε κ N`. -/
theorem indistinguishableWithin_of_lowerWith (I : WordInterface E) {σ : Type}
    (o₁ o₂ : ℕ → (q : ι) → StateT σ PMF (E q)) (init : ℕ → σ) (limit : ℕ → ℕ)
    (hfit₁ : ∀ κ q s, ∀ x ∈ (o₁ κ q s).support, (I.reply q x.1).length ≤ limit κ)
    (hfit₂ : ∀ κ q s, ∀ x ∈ (o₂ κ q s).support, (I.reply q x.1).length ≤ limit κ)
    {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun (D : ℕ → WordOracleComp I.Channel Bool) κ =>
        (runWith (I.encodeOracle (o₁ κ)) (D κ) (init κ)).map Prod.fst)
      (fun D κ => (runWith (I.encodeOracle (o₂ κ)) (D κ) (init κ)).map Prod.fst)
      (fun κ N D => (D κ).IsQueryBounded N) ε) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp E Bool) κ => (runWith (o₁ κ) (D κ) (init κ)).map Prod.fst)
      (fun D κ => (runWith (o₂ κ) (D κ) (init κ)).map Prod.fst)
      (fun κ N D => (D κ).IsQueryBounded N) ε := fun κ N D hD => by
  have h' := h κ N (fun κ => (D κ).lowerWith I (limit κ))
    (IsQueryBounded.lowerWith I (limit κ) hD)
  simpa only [runWith_lowerWith I (o₁ κ) (hfit₁ κ), runWith_lowerWith I (o₂ κ) (hfit₂ κ)]
    using h'

end Cslib.ProbOracleComp
