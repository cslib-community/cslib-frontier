/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.TargetGames
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.ZeroQuery
import Mathlib.Tactic.Ring

/-!
# Concrete `(P, T)`-`BF-ROM` Reductions for Salted FROST

Combines the unconditional zero-query bounds (`ZeroQuery.lean`) for `T = 0` with the
positive-query trapdoor-free forking reduction bridges (`TargetGames.lean`) for `T >= 1` to prove
`bfrom_frost_le` and `bfrom_frostKoa_le`.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing

/-! ### `BF-ROM` Reductions -/

section BFROM

variable {F Party G Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- **Concrete `(P, T)`-`BF-ROM` Adaptive `EUF-CMA` Bound for Salted FROST.**
When `T = 0`, gives the unconditional bound `P / |Salt| + 1 / |F|` (no discrete-log term).
When `T >= 1`, gives `P / |Salt| + q * (q * (T + |Party| + 1)) / |F| + Q / |F| +
sqrt(Q * Pr[frostDLogGame])` with `Q = (q + 1) * T + 1`. -/
public theorem bfrom_frost_le {P q T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (frostExp params I g q) Badv) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        if T = 0 then 1 / (Fintype.card F : ℝ)
        else
          let Q : ℕ := (q + 1) * T + 1
          ((q * (q * (T + Fintype.card Party + 1))) : ℝ) / (Fintype.card F : ℝ) +
            (Q : ℝ) / (Fintype.card F : ℝ) +
            Real.sqrt ((Q : ℝ) *
              (Game.succProbability (frostDLogGame params I J hIJ g q T O Badv) : ℝ)) := by
  by_cases hT0 : T = 0
  · subst hT0
    simpa only [↓reduceIte] using bfrom_frost_zero_le params I hg O hB
  simp only [hT0, ↓reduceIte]
  refine (bfrom_frost_pos_le (Nat.pos_of_ne_zero hT0) params I J hIJ hJ hg O hB).trans_eq ?_
  ring

/-- **Concrete `(P, T)`-`BF-ROM` Key-Only (`EUF-KOA`) Bound for Salted FROST.**
When `T = 0`, gives `P / |Salt| + 1 / |F|`. When `T >= 1`, gives
`P / |Salt| + (T + 1) / |F| + sqrt((T + 1) * Pr[frostKoaDLogGame])` (zero signing-simulation
loss). -/
public theorem bfrom_frostKoa_le {P T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    {Badv : SaltedFrostKoaOnline F Party G Salt M params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (frostKoaExp params I g) Badv) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        if T = 0 then 1 / (Fintype.card F : ℝ)
        else
          ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
            Real.sqrt (((T + 1 : ℕ) : ℝ) *
              (Game.succProbability (frostKoaDLogGame params I J hIJ g T O Badv) : ℝ)) := by
  by_cases hT0 : T = 0
  · subst hT0
    simpa only [↓reduceIte] using bfrom_frostKoa_zero_le params I hg O hB
  simp only [hT0, ↓reduceIte]
  refine (bfrom_frostKoa_pos_le (Nat.pos_of_ne_zero hT0) params I J hIJ hJ g O hB).trans_eq ?_
  ring

end BFROM

end Cslib.Crypto.AIROM.SaltedFROST
