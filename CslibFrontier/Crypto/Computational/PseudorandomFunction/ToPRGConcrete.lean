/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Tactic.EncLen

/-!
# Concrete resource transfers and conditional reduction steps for PRF-to-PRG

Provides exact query-budget and machine-independent halting-runtime transfer certificates for
`Cslib.Crypto.prgFromPRFReduction`, together with a caller-parameterized conditional
`Game.IndistinguishableWithin` reduction step lifting concrete PRF security to
`Cslib.Crypto.prgFromPRF` (a step toward [BonehShoup2023], §4.4.4, Theorem 4.8, p. 138).

Because `prgFromPRFReduction` evaluates `ℓ n` distinct domain points and pads/concatenates their
`outLen n`-bit replies **before** invoking the target PRG distinguisher once via
`Cslib.Probability.ComputesOracleInTimeOn.bind_sample_right`, the halting step overhead `overhead`
depends only on the public point-list and width schedules (`x` and `outLen`), never on the
adversary's machine state space or tape count, and the oracle query count is bounded by `ℓ n`
(`isQueryBounded_prgFromPRFReduction`, `exists_computesOracleInTime_prgFromPRFReduction`).

`indistinguishableWithin_prgFromPRF_of_reduction_within` is a conditional algebraic reduction
step—not the cited endpoint—taking caller-supplied resource predicates `PRGWithin`, `PRFWithin`, and
admissibility transfer `hwithin` without a `#5285` description-size certificate (`#4088`, `#5285`,
`#5293`). Instantiating `PRFWithin` or `PRGWithin` with unbounded-description computational classes
(`IsOraclePPT`, `Game.WithinOracleTime`, `Game.WithinTimeUpTo`, `Game.WithinTimeAndQueries`)
collapses computational security under pointwise `Game.IndistinguishableWithin`. Uniform
asymptotic PRG security from `IsOraclePPT` adversaries is proven in
`CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG`.

## Main results

* `Cslib.Crypto.isQueryBounded_prgFromPRFReduction`: exact `ℓ n` query bound on
  `prgFromPRFReduction`.
* `Cslib.Crypto.exists_computesOracleInTime_prgFromPRFReduction`: explicit halting runtime transfer
  `overhead (n + m) + TA n (ℓ n * outLen n)`.
* `Cslib.Crypto.indistinguishableWithin_prgFromPRF_of_reduction_within`: conditional
  `Game.IndistinguishableWithin` transfer step over arbitrary `{PRGWithin, PRFWithin}`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §4.4.4 (Theorem 4.8, p. 138).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

section Concrete

/-- Every execution path of `prgFromPRFReduction ℓ inLen outLen x A n aux` makes at most `ℓ n`
external oracle queries. -/
theorem isQueryBounded_prgFromPRFReduction (ℓ inLen outLen : ℕ → ℕ)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (A : Distinguisher) (n : ℕ) (aux : List Bool) :
    (prgFromPRFReduction ℓ inLen outLen x A n aux).IsQueryBounded (ℓ n) :=
  (PRF.isQueryBounded_prgReduction (x n) _).simulate fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- There is a polynomially bounded additive runtime overhead depending only on `x` and `outLen`
(never on the adversary's machine state space) such that any halting `A` yields a halting
oracle realization of `prgFromPRFReduction`. -/
theorem exists_computesOracleInTime_prgFromPRFReduction {ℓ inLen outLen : ℕ → ℕ}
    {x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)}
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    ∃ overhead : ℕ → ℕ, PolynomiallyBounded overhead ∧
      ∀ (A : Distinguisher) (TA : ℕ → ℕ → ℕ), ComputesInTime encBool TA A →
        ComputesOracleInTime encBool (fun n m => overhead (n + m) + TA n (ℓ n * outLen n))
          (prgFromPRFReduction ℓ inLen outLen x A) := by
  obtain ⟨tp, htp, hcomp⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp
    (isOraclePPTOn_prgFromPRFReductionPrefix hx hout)
  obtain ⟨c, d, hle⟩ := htp.exists_le
  let overhead : ℕ → ℕ := fun u => 2 * (c * (2 * u + 4) ^ d) + 4
  have hover : PolynomiallyBounded overhead := by dsimp only [overhead]; fun_prop
  refine ⟨overhead, hover, fun A TA hA => ?_⟩
  have hcomb := hcomp.bind_sample_right
    (t₂' := fun p : ℕ × List Bool => TA p.1 (ℓ p.1 * outLen p.1))
    hA.on fun a _ oracle s s' b hb => by
      obtain ⟨hb1, hlen⟩ := length_mem_runWith_prgFromPRFReductionPrefix x oracle s s' hb
      simp [hb1, hlen]
  have hcongr :
      ComputesOracleInTimeOn (encProd encUnary encBits) encBool
        (fun p => 2 * tp p + TA p.1 (ℓ p.1 * outLen p.1) + 4)
        (fun p => prgFromPRFReduction ℓ inLen outLen x A p.1 p.2) :=
    hcomb.congr fun input State oracle s =>
      congrArg (fun c => ProbOracleComp.runWith oracle c s)
        (prgFromPRFReduction_eq_bind ℓ inLen outLen x A input.1 input.2).symm
  refine hcongr.mono fun p => ?_
  have hlen : (encProd encUnary encBits p).length + 1 ≤ 2 * (p.1 + p.2.length) + 4 := by enc_len
  have hle' := (hle p).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d))
  dsimp only [overhead]
  omega

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): wraps
`advantage_prgFromPRF_eq` (a step toward [BonehShoup2023], §4.4.4, Theorem 4.8, p. 138) given
caller-supplied reduction admissibility `hwithin`. Instantiating `PRFWithin` or `PRGWithin` with
unbounded-description computational classes (`IsOraclePPT`, `Game.WithinOracleTime`,
`Game.WithinTimeUpTo`, `Game.WithinTimeAndQueries`) collapses computational security under
pointwise `Game.IndistinguishableWithin`. -/
theorem indistinguishableWithin_prgFromPRF_of_reduction_within
    {family : List Bool → List Bool → List Bool} {ℓ inLen outLen : ℕ → ℕ}
    (hlength : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    {PRGResource PRFResource : Type*}
    {PRGWithin : ℕ → PRGResource → Distinguisher → Prop}
    {PRFWithin : ℕ → PRFResource → OracleDistinguisher → Prop}
    {εPRF : ℕ → PRFResource → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame inLen family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame inLen outLen adversary n))
      PRFWithin εPRF)
    (mapRes : ℕ → PRGResource → PRFResource)
    (hwithin : ∀ n r A, PRGWithin n r A →
      PRFWithin n (mapRes n r) (prgFromPRFReduction ℓ inLen outLen x A)) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prgRealGame (prgFromPRF family ℓ inLen x) adversary n))
      (fun adversary n => ProbComp.eval (prgIdealGame (fun n => ℓ n * outLen n) adversary n))
      PRGWithin (fun n r => εPRF n (mapRes n r)) :=
  hPRF.of_reduction (prgFromPRFReduction ℓ inLen outLen x) mapRes (fun _ _ => 1) (fun _ _ => 0)
    hwithin (fun n _ A _ => by simpa using (advantage_prgFromPRF_eq hlength x A n).le)
    |>.mono fun _ _ => by simp

end Concrete

end Cslib.Crypto
