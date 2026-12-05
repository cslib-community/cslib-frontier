/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security of the PRF-to-PRG construction

Quantitative `(t, ε)` reduction from concrete `(t_PRF, q_PRF, ε_PRF)` pseudorandom function
security to concrete `(t, ε)` pseudorandom generator security for `Cslib.Crypto.prgFromPRF`
([BonehShoup2023], §4.4.4, Theorem 4.8, p. 138).

Because the PRF-to-PRG reduction `Cslib.Crypto.prgFromPRFReduction` evaluates `ℓ n` distinct
domain points and pads/concatenates their `outLen n`-bit replies **before** invoking the target PRG
distinguisher once via `Cslib.Probability.ComputesOracleInTimeOn.bind_sample_right`, the halting
step overhead `overhead n` depends only on the public point-list and width schedules (`x` and
`outLen`), never on the adversary's machine state space or tape count, and the query budget is
exact (`q_PRF = ℓ n`).

In accordance with the concrete-security resource convention, `Game.WithinTimeUpTo` and
`Game.WithinTimeAndQueries` quantify over per-parameter probabilistic Turing machines with no
bound on finite-control cardinality (`codeSize`). Therefore
`exists_indistinguishableWithin_prgFromPRF` is an honest finite conditional reduction rather than
a transition-only premise for asymptotic recovery; asymptotic PRG security from uniform
`IsOraclePPT` adversaries is proven in
`CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG`.

## Main results

* `Cslib.Crypto.isQueryBounded_prgFromPRFReduction`: exact `ℓ n` query bound on
  `prgFromPRFReduction`.
* `Cslib.Crypto.exists_computesOracleInTime_prgFromPRFReduction`: explicit halting runtime transfer
  `overhead (n + m) + TA n (ℓ n * outLen n)`.
* `Cslib.Crypto.exists_indistinguishableWithin_prgFromPRF`: concrete `Game.IndistinguishableWithin`
  (`Game.WithinTimeUpTo`) PRG security from concrete `Game.WithinTimeAndQueries` PRF security.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §4.4.4 (Theorem 4.8, p. 138).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

section Concrete

private def prgFromPRFReductionPrefix (ℓ inLen outLen : ℕ → ℕ)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) :
    ℕ × List Bool → WordOracleComp Unit (ℕ × List Bool) := fun p => do
  let replies ← (List.ofFn fun i : Fin (ℓ p.1) => List.ofFn (x p.1 i)).mapM fun q =>
    List.take (outLen p.1) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)
  pure (p.1, replies.flatMap fun r => (r ++ List.replicate (outLen p.1) false).take (outLen p.1))

private theorem prgFromPRFReduction_eq_bind (ℓ inLen outLen : ℕ → ℕ)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (A : Distinguisher) (n : ℕ) (aux : List Bool) :
    prgFromPRFReduction ℓ inLen outLen x A n aux =
      (do
        let p ← prgFromPRFReductionPrefix ℓ inLen outLen x (n, aux)
        ProbOracleComp.sample (A p.1 p.2)) := by
  have hflat (y : Fin (ℓ n) → BitString (outLen n)) :
      (List.ofFn fun i => List.ofFn (y i)).flatten = (List.ofFn y).flatMap List.ofFn := by
    rw [List.flatMap, List.map_ofFn]; rfl
  have hreplies : ((List.finRange (ℓ n)).mapM fun i => BitString.ofList (outLen n) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), List.ofFn (x n i))) =
      List.map (BitString.ofList (outLen n)) <$> (List.finRange (ℓ n)).mapM fun i =>
        List.take (outLen n) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), List.ofFn (x n i)) := by
    rw [List.map_mapM]
    congr 1 with i
    simp only [Functor.map_map, BitString.ofList_take]
  simp only [prgFromPRFReductionPrefix, prgFromPRFReduction, PRF.prgReduction, PRF.queryPoints,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pi, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_sample, hflat, bind_assoc, pure_bind]
  rw [← bind_map_left List.ofFn _ fun ys => ProbOracleComp.sample (A n (ys.flatMap List.ofFn)),
    OracleComp.map_ofFn_pi, hreplies, bind_map_left, List.ofFn_eq_map, List.mapM_map]
  simp only [List.flatMap_map, BitString.ofFn_ofList_eq_take, Function.comp_def]

private theorem isQueryBounded_mapM_queryTake {α : Type} (xs : List α)
    (f : α → WordOracleComp Unit (List Bool)) (hf : ∀ a, (f a).IsQueryBounded 1) :
    (xs.mapM f).IsQueryBounded xs.length := by
  induction xs with
  | nil => simpa using OracleComp.IsCostBounded.pure ([] : List (List Bool)) 0
  | cons a xs ih =>
    simp only [List.mapM_cons, List.length_cons]
    rw [Nat.add_comm xs.length 1]
    exact (hf a).bind fun _ => ih.bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem length_mem_runWith_mapM_queryTake {α State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (xs : List α) (f : α → WordOracleComp Unit (List Bool))
    (s s' : State) (ys : List (List Bool))
    (h : (ys, s') ∈ (ProbOracleComp.runWith oracle (xs.mapM f) s).support) :
    ys.length = xs.length := by
  induction xs generalizing s s' ys with
  | nil =>
    simp only [List.mapM_nil, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at h
    simp [h.1]
  | cons a xs ih =>
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff,
      ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨r, s₁⟩, _, ⟨rs, s₂⟩, hrs, rfl, -⟩
    simp [ih s₁ s₂ rs hrs]

/-- Every execution path of `prgFromPRFReduction ℓ inLen outLen x A n aux` makes at most `ℓ n`
external oracle queries. -/
theorem isQueryBounded_prgFromPRFReduction (ℓ inLen outLen : ℕ → ℕ)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (A : Distinguisher) (n : ℕ) (aux : List Bool) :
    (prgFromPRFReduction ℓ inLen outLen x A n aux).IsQueryBounded (ℓ n) := by
  rw [prgFromPRFReduction_eq_bind]
  have hp : (prgFromPRFReductionPrefix ℓ inLen outLen x (n, aux)).IsQueryBounded (ℓ n) := by
    have hq : ∀ q : List Bool, (List.take (outLen n) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), q)).IsQueryBounded 1 := fun q =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    simpa only [prgFromPRFReductionPrefix, List.length_ofFn, Nat.add_zero] using
      (isQueryBounded_mapM_queryTake
        (List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) _ hq).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
  simpa only [Nat.add_zero] using hp.bind fun _ => ProbOracleComp.IsQueryBounded.sample _

private theorem length_mem_runWith_prgFromPRFReductionPrefix {ℓ inLen outLen : ℕ → ℕ}
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) {n : ℕ} {aux : List Bool}
    {State : Type} (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
    {out : ℕ × List Bool}
    (hout : (out, s') ∈ (ProbOracleComp.runWith oracle
      (prgFromPRFReductionPrefix ℓ inLen outLen x (n, aux)) s).support) :
    out.1 = n ∧ out.2.length = ℓ n * outLen n := by
  simp only [prgFromPRFReductionPrefix, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hout
  rcases hout with ⟨⟨replies, s₁⟩, hrep, rfl, -⟩
  have hlen := length_mem_runWith_mapM_queryTake oracle _ _ s s₁ replies hrep
  simp only [List.length_ofFn] at hlen
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [List.length_flatMap]
  have hconst :
      replies.map (fun r => ((r ++ List.replicate (outLen n) false).take (outLen n)).length) =
        List.replicate replies.length (outLen n) := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < replies.length
    · simp [hi, List.length_take, List.length_append, List.length_replicate]
    · simp [hi]
  rw [hconst, List.sum_replicate, smul_eq_mul, hlen]

private theorem isOraclePPTOn_prgFromPRFReductionPrefix {ℓ inLen outLen : ℕ → ℕ}
    {x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)}
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary encBits) (encProd encUnary encBits)
      (prgFromPRFReductionPrefix ℓ inLen outLen x) := by
  have hfst := ComputableInPolyTime.fst encUnary encBits
  have hreplies := IsOraclePPTOn.mapM_query_take () (hx.comp hfst) (hout.comp hfst)
  have hfirst : ComputableInPolyTime (fun p : (ℕ × List Bool) × List (List Bool) => p.1.1)
      (encProd (encProd encUnary encBits) (encList encBits)) encUnary := by fun_prop
  let fpad : ℕ × List Bool → List (List Bool) → ℕ × List Bool := fun a bs =>
    (a.1, bs.flatMap fun r => (r ++ List.replicate (outLen a.1) false).take (outLen a.1))
  have hpad : ComputableInPolyTime (fun p : (ℕ × List Bool) × List (List Bool) => fpad p.1 p.2)
      (encProd (encProd encUnary encBits) (encList encBits)) (encProd encUnary encBits) := by
    have hw : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List (List Bool)) × List Bool => outLen q.1.1.1)
        (encProd (encProd (encProd encUnary encBits) (encList encBits)) encBits) encUnary :=
      hout.comp ((ComputableInPolyTime.fst _ _).fst'.fst')
    have hflat : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List (List Bool) => (fpad p.1 p.2).2)
        (encProd (encProd encUnary encBits) (encList encBits)) encBits :=
      ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.snd _ _)
        (((ComputableInPolyTime.snd _ _).bitsAppend
          ((ComputableInPolyTime.bitsReplicate false).comp hw)).bitsTakeWithInput hw)
    exact hfirst.prod hflat
  have heq : (fun a : ℕ × List Bool => fpad a <$> List.mapM
      (fun q => List.take ((outLen ∘ fun p => p.1) a) <$> ProbOracleComp.query ((), q))
      ((fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) a.1)) =
      prgFromPRFReductionPrefix ℓ inLen outLen x := by
    funext a
    simp [prgFromPRFReductionPrefix, fpad, bind_pure_comp]
  exact heq ▸ hreplies.map_with hpad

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

/-- Concrete `(t, q, ε_PRF)` PRF security yields concrete `(t, ε)` PRG security for
`prgFromPRF family ℓ inLen x` against adversaries bounded up to `ℓ n * outLen n` bits, with a
polynomially bounded additive step overhead depending only on `x` and `outLen`. -/
theorem exists_indistinguishableWithin_prgFromPRF {family : List Bool → List Bool → List Bool}
    {ℓ inLen outLen : ℕ → ℕ}
    (hlength : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n))
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits))
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    {εPRF : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame inLen family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame inLen outLen adversary n))
      (Game.WithinTimeAndQueries encBool) εPRF) :
    ∃ overhead : ℕ → ℕ, PolynomiallyBounded overhead ∧
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame (prgFromPRF family ℓ inLen x) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (fun n => ℓ n * outLen n) adversary n))
        (Game.WithinTimeUpTo encBool (fun n => ℓ n * outLen n))
        (fun n t => εPRF n (overhead n + t, ℓ n)) := by
  obtain ⟨overhead, hover, hcomp⟩ := exists_computesOracleInTime_prgFromPRFReduction hx hout
  refine ⟨overhead, hover, ?_⟩
  refine hPRF.of_reduction (prgFromPRFReduction ℓ inLen outLen x)
    (fun n t => (overhead n + t, ℓ n)) (fun _ _ => 1) (fun _ _ => 0) ?_ ?_ |>.mono
    fun _ _ => by simp
  · intro n t A ht
    obtain ⟨TA, hTA_le, hTA⟩ := ht
    refine ⟨Game.withinOracleTime_iff.mpr ⟨_, ?_, hcomp A TA hTA⟩,
      isQueryBounded_prgFromPRFReduction ℓ inLen outLen x A n []⟩
    simpa using Nat.add_le_add_left (hTA_le (ℓ n * outLen n) le_rfl) (overhead n)
  · intro n t A _
    rw [advantage_prgFromPRF_eq hlength x A n]
    simp

end Concrete

end Cslib.Crypto
