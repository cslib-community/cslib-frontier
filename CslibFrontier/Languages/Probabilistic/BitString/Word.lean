/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Probability.BitString
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.PMF.Uniform

/-!
# Single-call uniform bit-string sampling

`BitString.sampleWord n` draws a uniform `n`-bit word in a single `ProbComp.unifFin` query, unlike
`BitString.sampleList n` (`CslibFrontier/Languages/Probabilistic/BitString.lean`), which makes `n`
sequential fair-bit draws.

## Main definitions

* `Cslib.BitString.sampleWord`: single-call uniform `n`-bit word sampler.

## Main results

* `Cslib.BitString.sampleWord_isQueryBounded`: `sampleWord n` makes at most `1` query for every `n`.
* `Cslib.BitString.eval_sampleWord`: `ProbComp.eval (sampleWord n) = uniformList n`.
-/

@[expose] public section

namespace Cslib.BitString

open Probability

/-- Single-call uniform `n`-bit word sampler using one `ProbComp.unifFin` query. Unlike
`BitString.sampleList n` (which makes `n` sequential fair-bit draws), this uses `1` draw regardless
of `n`. -/
def sampleWord (n : ℕ) : ProbComp (List Bool) :=
  (fun k : Fin (2 ^ n - 1 + 1) => List.ofFn fun i : Fin n => (k : ℕ).testBit i) <$>
    ProbComp.unifFin (2 ^ n - 1)

/-- `sampleWord n` makes at most `1` uniform draw for every word length `n`. -/
theorem sampleWord_isQueryBounded (n : ℕ) : (sampleWord n).IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- `sampleWord n` has the exact uniform distribution `BitString.uniformList n` on `n`-bit
words. -/
@[simp] theorem eval_sampleWord (n : ℕ) : ProbComp.eval (sampleWord n) = uniformList n := by
  have hcard : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
  let e : Fin (2 ^ n - 1 + 1) ≃ (Fin n → Bool) := (finCongr hcard).trans (equivFin n).symm
  have hfun :
      (fun k : Fin (2 ^ n - 1 + 1) => List.ofFn fun i : Fin n => (k : ℕ).testBit i) =
        List.ofFn ∘ e := by
    funext k
    congr 1
    funext i
    exact (equivFin_symm_apply (finCongr hcard k) i).symm
  rw [sampleWord, ProbComp.eval_map, ProbComp.eval_unifFin, hfun, ← PMF.map_comp,
    PMF.uniformOfFintype_map_equiv e]
  rfl

end Cslib.BitString
