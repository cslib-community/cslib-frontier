/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.PuncturablePRF.Scheme
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Selective punctured-point pseudorandomness for word-level GGM PPRFs

This module formalizes uniform strict-PPT **selective punctured-point pseudorandomness** for the
word-level GGM puncturable PRF (`Cslib.Crypto.GGM.ggmPunctureWord`, `GGM.eval`), proved by a
certified strict-PPT hybrid reduction to `Cslib.Crypto.PseudorandomGenerator` (cf. [GGM1986],
extended with co-path puncturing as in Sahai–Waters 2014 / Boneh–Waters 2013 / KPTZ 2013).

## Security game and scope

An adversary `A : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ` runs in two uniform
strict-PPT stages:

1. **Challenge selection:** given `1ⁿ`, `A.choose ()` outputs a punctured point `x*` and saved
   state. If `x*.length ≠ inLen n`, both experiments immediately output `false` (`0` advantage).
2. **Distinguishing:** given the saved state and `⟨ggmPunctureWord generator key x*, y⟩`, where
   `key` is drawn uniformly from `BitString.sampleList n`, the real experiment sets
   `y = GGM.eval generator key x*` and the ideal experiment draws `y ← BitString.sampleList n`
   independently.

**Selective vs. adaptive scope:** `x*` is committed in stage 1 before the secret key or any PRF
evaluations are revealed (selective single-point security); adaptive puncturing is not claimed here.

## Main definitions

* `Cslib.Crypto.GGM.PuncturedChallenge`, `Cslib.Crypto.GGM.encPuncturedChallenge`: challenge pair
  `(key, value)` for selective punctured-point distinguishing.
* `Cslib.Crypto.GGM.pprfSelectiveRealGame`, `Cslib.Crypto.GGM.pprfSelectiveIdealGame`: real and
  ideal selective punctured-point experiments.
* `Cslib.Crypto.GGM.SelectivePuncturedSecure`: uniform strict-PPT selective punctured-point
  pseudorandomness predicate.
* `Cslib.Crypto.GGM.pprfHopDistinguisher`: explicit single-hop PRG distinguisher parameterized by
  `idealLeaf : Bool`.

## Main results

* `Cslib.Crypto.GGM.isPPT_pprfHopDistinguisher`: uniform strict-PPT certificate for
  `pprfHopDistinguisher`.
* `Cslib.Crypto.GGM.advantage_pprfSelective_le`: concrete `(2 * dyadicSize (inLen n))`-loss hybrid
  bound against `pprfHopDistinguisher` (`idealLeaf = false` and `true`).
* `Cslib.Crypto.GGM.selectivePuncturedSecure_of_indistinguishable`: selective security from any
  efficient, length-doubling indistinguishable generator.
* `Cslib.Crypto.PseudorandomGenerator.ggmSelectivePuncturedSecure`: selective punctured-point
  pseudorandomness from any `PseudorandomGenerator` with `∀ n, 2 * n ≤ length n` (surplus bits
  are truncated to `2 * seed.length`, matching `PseudorandomGenerator.ggm`).

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986],
  Section 3.2.
-/

public section

namespace Cslib.Crypto.GGM

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Selective punctured-point challenge: the punctured key `key` and challenge output `value` at
`key.puncturedPoint`. -/
@[ext] structure PuncturedChallenge where
  /-- Key punctured at `key.puncturedPoint`. -/
  key : PuncturedKeyWord
  /-- Challenge evaluation at `key.puncturedPoint` (real `GGM.eval` or uniform random word). -/
  value : List Bool
  deriving DecidableEq

/-- Encoding of `PuncturedChallenge`: `key` (`encPuncturedKeyWord`, framed) followed by `value`
(`encBits`). -/
enc_structure encPuncturedChallenge : PuncturedChallenge where
  key : encPuncturedKeyWord,
  value : encBits

/-- Real selective punctured-point PRF experiment: stage 1 chooses `x*`; if `x*.length = inLen n`,
sample `key ← BitString.sampleList n` and give stage 2 `(ggmPunctureWord generator key x*,
eval generator key x*)`. Out-of-domain targets reject (`false`). -/
@[expose] noncomputable def pprfSelectiveRealGame {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let (xStar, state) ← (adversary n).choose ()
  if xStar.length = inLen n then
    let key ← BitString.sampleList n
    (adversary n).guess state ⟨ggmPunctureWord generator key xStar, eval generator key xStar⟩
  else
    pure false

/-- Ideal selective punctured-point PRF experiment: stage 1 chooses `x*`; if `x*.length = inLen n`,
sample independent `key, y ← BitString.sampleList n` and give stage 2
`(ggmPunctureWord generator key x*, y)`. Out-of-domain targets reject (`false`). -/
@[expose] noncomputable def pprfSelectiveIdealGame {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let (xStar, state) ← (adversary n).choose ()
  if xStar.length = inLen n then
    let key ← BitString.sampleList n
    let y ← BitString.sampleList n
    (adversary n).guess state ⟨ggmPunctureWord generator key xStar, y⟩
  else
    pure false

@[simp] theorem pprfSelectiveRealGame_truncate {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    pprfSelectiveRealGame (fun seed => (generator seed).take (2 * seed.length)) inLen
        adversary n =
      pprfSelectiveRealGame generator inLen adversary n := by
  simp only [pprfSelectiveRealGame, ggmPunctureWord_truncate, eval_truncate]

@[simp] theorem pprfSelectiveIdealGame_truncate {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    pprfSelectiveIdealGame (fun seed => (generator seed).take (2 * seed.length)) inLen
        adversary n =
      pprfSelectiveIdealGame generator inLen adversary n := by
  simp only [pprfSelectiveIdealGame, ggmPunctureWord_truncate]

/-- **Uniform strict-PPT selective punctured-point pseudorandomness** for GGM with target input
length `inLen`: every uniform strict-PPT two-stage adversary choosing `x*` before seeing keys or
evaluations has negligible advantage distinguishing `(ggmPunctureWord generator key x*,
eval generator key x*)` from `(ggmPunctureWord generator key x*, u)` for uniform `n`-bit `u`.
Targets of length other than `inLen n` reject on both sides.

**Scope (selective vs. adaptive):** `x*` is committed before any PRF key or evaluation is revealed;
adaptive puncturing is not claimed. -/
@[expose] def SelectivePuncturedSecure (generator : List Bool → List Bool) (inLen : ℕ → ℕ) : Prop :=
  ∀ {σ : Type} (encσ : σ ↪ List Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ),
    TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encσ adversary →
      Negligible fun n =>
        Game.advantage
          (ProbComp.eval (pprfSelectiveRealGame generator inLen adversary n))
          (ProbComp.eval (pprfSelectiveIdealGame generator inLen adversary n))

/-! ### Explicit PRG hybrid games and certified hop reduction -/

private noncomputable def pprfHybridAt {σ : Type} (generator : List Bool → List Bool)
    (idealLeaf : Bool) (A : TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n : ℕ) (xStar : List Bool) (state : σ) (depth : ℕ) : ProbComp Bool := do
  let front ← OracleComp.replicate depth (BitString.sampleList n)
  let seed ← BitString.sampleList n
  let pk : PuncturedKeyWord :=
    ⟨xStar, front ++ (ggmPunctureWord generator seed (xStar.drop depth)).copath⟩
  let y ← if idealLeaf then BitString.sampleList n
          else pure (eval generator seed (xStar.drop depth))
  A.guess state ⟨pk, y⟩

private noncomputable def pprfHybridGame {σ : Type} (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) : ProbComp Bool := do
  let (xStar, state) ← (adversary n).choose ()
  if xStar.length = inLen n then
    pprfHybridAt generator idealLeaf (adversary n) n xStar state depth
  else
    pure false

private noncomputable def pprfFromPair {σ : Type} (generator : List Bool → List Bool)
    (idealLeaf : Bool) (A : TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n : ℕ) (xStar : List Bool) (state : σ) (depth : ℕ)
    (front : List (List Bool)) (sib next : List Bool) : ProbComp Bool := do
  let back := ggmPunctureWord generator next (xStar.drop (depth + 1))
  let pk : PuncturedKeyWord := ⟨xStar, front ++ sib :: back.copath⟩
  let y ← if idealLeaf then BitString.sampleList n
          else pure (eval generator next (xStar.drop (depth + 1)))
  A.guess state ⟨pk, y⟩

private noncomputable def pprfHopAt {σ : Type} (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) (challenge : List Bool) : ProbComp Bool := do
  let (xStar, state) ← (adversary n).choose ()
  if xStar.length = inLen n then
    let front ← OracleComp.replicate depth (BitString.sampleList n)
    let bit := xStar.getD depth false
    let sib := selectChild n challenge (!bit)
    let next := selectChild n challenge bit
    pprfFromPair generator idealLeaf (adversary n) n xStar state depth front sib next
  else
    pure false

/-- Single-hop PRG distinguisher behind selective punctured-point security. Draws a padded
uniform depth `depth ← sampleDyadicIndex (inLen n)`, runs stage 1 of `adversary`, simulates the
top `depth` co-path sibling seeds uniformly, embeds the PRG `challenge` at `x*[depth]`, completes
the subtree below, and runs stage 2. Out-of-range depths and invalid `x*` lengths reject. -/
noncomputable def pprfHopDistinguisher {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) :
    Distinguisher := fun n challenge => do
  let depth ← ProbComp.sampleDyadicIndex (inLen n)
  if depth < inLen n then
    pprfHopAt generator inLen idealLeaf adversary n depth challenge
  else
    pure false

private structure PprfFromPairInput (σ : Type) where
  n : ℕ
  depth : ℕ
  xStar : List Bool
  state : σ
  front : List (List Bool)
  sib : List Bool
  next : List Bool

private enc_structure encPprfFromPairInput (σ : Type) (encσ : σ ↪ List Bool) :
    PprfFromPairInput σ where
  n : encUnary,
  depth : encUnary,
  xStar : encBits,
  state : encσ,
  front : (encList encBits),
  sib : encBits,
  next : encBits

private structure PprfHopState (σ : Type) where
  n : ℕ
  challenge : List Bool
  depth : ℕ
  xStar : List Bool
  state : σ

private enc_structure encPprfHopState (σ : Type) (encσ : σ ↪ List Bool) :
    PprfHopState σ where
  n : encUnary,
  challenge : encBits,
  depth : encUnary,
  xStar : encBits,
  state : encσ

private structure PprfHopInput where
  n : ℕ
  challenge : List Bool
  depth : ℕ

private enc_structure encPprfHopInput : PprfHopInput where
  n : encUnary,
  challenge : encBits,
  depth : encUnary

private structure PprfHopQuery where
  n : ℕ
  challenge : List Bool

private enc_structure encPprfHopQuery : PprfHopQuery where
  n : encUnary,
  challenge : encBits

private theorem isPPTOn_pprfFromPair {σ : Type} {encσ : σ ↪ List Bool}
    {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    {adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ}
    (hA : TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encσ adversary)
    (idealLeaf : Bool) :
    IsPPTOn (encPprfFromPairInput σ encσ) encBool
      (fun q => pprfFromPair generator idealLeaf (adversary q.n) q.n
        q.xStar q.state q.depth q.front q.sib q.next) := by
  have hguess : IsPPTOn (encProd (encPprfFromPairInput σ encσ) encBits) encBool
      (fun p => (adversary p.1.n).guess p.1.state
        ⟨PuncturedKeyWord.mk p.1.xStar (p.1.front ++ p.1.sib ::
          (ggmPunctureWord generator p.1.next (p.1.xStar.drop (p.1.depth + 1))).copath),
          p.2⟩) :=
    hA.guess.preprocess
      (prepare := fun p : PprfFromPairInput σ × List Bool =>
        (p.1.n, (p.1.state, ⟨PuncturedKeyWord.mk p.1.xStar (p.1.front ++ p.1.sib ::
          (ggmPunctureWord generator p.1.next (p.1.xStar.drop (p.1.depth + 1))).copath),
          p.2⟩)))
      (by fun_prop)
  cases idealLeaf
  · simpa only [pprfFromPair, Bool.false_eq_true, ↓reduceIte, pure_bind] using
      hguess.preprocess
        (prepare := fun q : PprfFromPairInput σ =>
          (q, eval generator q.next (q.xStar.drop (q.depth + 1))))
        (by have := computableInPolyTime_eval hgenerator; fun_prop)
  · have hy : IsPPTOn (encPprfFromPairInput σ encσ) encBits
        (fun q => BitString.sampleList q.n) :=
      isPPTOn_sampleList.preprocess
        (prepare := fun q : PprfFromPairInput σ => q.n) (by fun_prop)
    simpa only [pprfFromPair, ↓reduceIte] using hy.bind_with hguess

private theorem isPPTOn_pprfHopStep {σ : Type} {encσ : σ ↪ List Bool}
    {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ}
    (hA : TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encσ adversary)
    (idealLeaf : Bool) :
    IsPPTOn (encPprfHopState σ encσ) encBool
      (fun s =>
        if s.xStar.length = inLen s.n then do
          let front ← OracleComp.replicate s.depth (BitString.sampleList s.n)
          let bit := s.xStar.getD s.depth false
          pprfFromPair generator idealLeaf (adversary s.n) s.n s.xStar s.state s.depth front
            (selectChild s.n s.challenge (!bit)) (selectChild s.n s.challenge bit)
        else
          pure false) := by
  have hfront : IsPPTOn (encPprfHopState σ encσ) (encList encBits)
      (fun s => OracleComp.replicate s.depth (BitString.sampleList s.n)) :=
    (isPPTOn_sampleList.preprocess
      (prepare := fun s : PprfHopState σ => s.n) (by fun_prop)).replicate
      (hcount := show ComputableInPolyTime
          (fun s : PprfHopState σ => s.depth) _ encUnary by fun_prop)
  have hpost := (isPPTOn_pprfFromPair hgenerator hA idealLeaf).preprocess
    (input := encProd (encPprfHopState σ encσ) (encList encBits))
    (prepare := fun p : PprfHopState σ × List (List Bool) =>
      PprfFromPairInput.mk p.1.n p.1.depth p.1.xStar p.1.state p.2
        (selectChild p.1.n p.1.challenge (!(p.1.xStar.getD p.1.depth false)))
        (selectChild p.1.n p.1.challenge (p.1.xStar.getD p.1.depth false)))
    (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun s : PprfHopState σ => decide (s.xStar.length = inLen s.n))
      (encPprfHopState σ encσ) encBool := by fun_prop
  simpa only [Function.comp_def] using IsPPTOn.ite hcond (hfront.bind_with hpost)
    (ComputableInPolyTime.const (encIn := encPprfHopState σ encσ) false).isPPTOn

private theorem isPPTOn_pprfHopAt {σ : Type} {encσ : σ ↪ List Bool}
    {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ}
    (hA : TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encσ adversary)
    (idealLeaf : Bool) :
    IsPPTOn encPprfHopInput encBool
      (fun r => pprfHopAt generator inLen idealLeaf adversary r.n r.depth r.challenge) := by
  have hchoose : IsPPTOn encPprfHopInput (encProd encBits encσ)
      (fun r => (adversary r.n).choose ()) :=
    hA.choose.preprocess (prepare := fun r : PprfHopInput => (r.n, ())) (by fun_prop)
  have hcont := (isPPTOn_pprfHopStep hgenerator hinLen hA idealLeaf).preprocess
    (input := encProd encPprfHopInput (encProd encBits encσ))
    (prepare := fun p : PprfHopInput × (List Bool × σ) =>
      PprfHopState.mk p.1.n p.1.challenge p.1.depth p.2.1 p.2.2)
    (by fun_prop)
  simpa only [pprfHopAt, Function.comp_def] using hchoose.bind_with hcont

/-- `pprfHopDistinguisher` is uniform strict PPT whenever `generator` and `inLen` are
deterministic polynomial time and `adversary` is a uniform strict-PPT two-stage adversary. -/
@[program_certificate]
theorem isPPT_pprfHopDistinguisher {σ : Type} {encσ : σ ↪ List Bool}
    {generator : List Bool → List Bool} {inLen : ℕ → ℕ}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (idealLeaf : Bool)
    {adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ}
    (hA : TwoStage.IsPPT encUnit encBits encPuncturedChallenge encBool encσ adversary) :
    IsPPT encBool (pprfHopDistinguisher generator inLen idealLeaf adversary) := by
  have hdepth : IsPPTOn encPprfHopQuery encUnary
      (fun q : PprfHopQuery => ProbComp.sampleDyadicIndex (inLen q.n)) :=
    Probability.isPPTOn_sampleDyadicIndex (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun p : PprfHopQuery × ℕ => decide (p.2 < inLen p.1.n))
      (encProd encPprfHopQuery encUnary) encBool := by fun_prop
  have hhop := (isPPTOn_pprfHopAt hgenerator hinLen hA idealLeaf).preprocess
    (input := encProd encPprfHopQuery encUnary)
    (prepare := fun p : PprfHopQuery × ℕ => PprfHopInput.mk p.1.n p.1.challenge p.2)
    (by fun_prop)
  have hbranch := IsPPTOn.ite hcond hhop
    (ComputableInPolyTime.const (encIn := encProd encPprfHopQuery encUnary) false).isPPTOn
  have hd : IsPPTOn encPprfHopQuery encBool
      (fun q => pprfHopDistinguisher generator inLen idealLeaf adversary q.n q.challenge) := by
    simpa only [pprfHopDistinguisher, Function.comp_def] using hdepth.bind_with hbranch
  change IsPPTOn (encProd encUnary encBits) encBool
    (fun p => pprfHopDistinguisher generator inLen idealLeaf adversary p.1 p.2)
  exact hd.preprocess (prepare := fun p : ℕ × List Bool => PprfHopQuery.mk p.1 p.2) (by fun_prop)

/-! ### Hybrid endpoint and single-hop equivalence proofs -/

private theorem eval_pprfHybridGame_false_zero {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    ProbComp.eval (pprfHybridGame generator inLen false adversary n 0) =
      ProbComp.eval (pprfSelectiveRealGame generator inLen adversary n) := by
  simp only [pprfHybridGame, pprfHybridAt, pprfSelectiveRealGame, OracleComp.replicate_zero,
    pure_bind, List.nil_append, List.drop_zero, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem eval_pprfHybridGame_true_zero {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    ProbComp.eval (pprfHybridGame generator inLen true adversary n 0) =
      ProbComp.eval (pprfSelectiveIdealGame generator inLen adversary n) := by
  simp only [pprfHybridGame, pprfHybridAt, pprfSelectiveIdealGame, OracleComp.replicate_zero,
    pure_bind, List.nil_append, List.drop_zero, ↓reduceIte]
  rfl

private theorem eval_pprfHybridGame_false_self {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    ProbComp.eval (pprfHybridGame generator inLen false adversary n (inLen n)) =
      ProbComp.eval (pprfHybridGame generator inLen true adversary n (inLen n)) := by
  simp only [pprfHybridGame, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨xStar, state⟩ => ?_)
  by_cases hlen : xStar.length = inLen n
  · have hdrop : xStar.drop (inLen n) = [] := List.drop_eq_nil_of_le hlen.le
    simp only [hlen, ↓reduceIte, pprfHybridAt, hdrop, ggmPunctureWord_nil, eval_nil,
      Bool.false_eq_true, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun front => ?_)
    rw [PMF.bind_const]
  · simp [hlen]

private theorem eval_pprfFromPair_generated {σ : Type} {generator : List Bool → List Bool}
    (idealLeaf : Bool) (A : TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) (xStar : List Bool) (hdepth : depth < xStar.length)
    (state : σ) (front : List (List Bool)) :
    (BitString.uniformList n).bind (fun seed =>
      ProbComp.eval (pprfFromPair generator idealLeaf A n xStar state depth front
        (selectChild n (generator seed) (!(xStar.getD depth false)))
        (selectChild n (generator seed) (xStar.getD depth false)))) =
      (BitString.uniformList n).bind (fun seed =>
        ProbComp.eval (do
          let pk : PuncturedKeyWord :=
            ⟨xStar, front ++ (ggmPunctureWord generator seed (xStar.drop depth)).copath⟩
          let y ← if idealLeaf then BitString.sampleList n
                  else pure (eval generator seed (xStar.drop depth))
          A.guess state ⟨pk, y⟩)) := by
  refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
  have hs : seed.length = n := BitString.length_of_mem_support_uniformList hseed
  have hc (bit : Bool) : selectChild n (generator seed) bit = child generator seed bit := by
    simp [child, hs]
  have hbit : xStar.getD depth false = xStar[depth] := by
    simp [List.getD_eq_getElem?_getD, hdepth]
  have hdrop : xStar.drop depth = xStar[depth] :: xStar.drop (depth + 1) :=
    List.drop_eq_getElem_cons hdepth
  simp only [pprfFromPair, hbit, hc, ggmPunctureWord_cons, eval_cons, hdrop]

private theorem eval_uniformList_selectChild_pair (n : ℕ) (bit : Bool)
    (f : List Bool → List Bool → PMF Bool) :
    (BitString.uniformList (2 * n)).bind (fun ch =>
      f (selectChild n ch (!bit)) (selectChild n ch bit)) =
      (BitString.uniformList n).bind fun sib =>
        (BitString.uniformList n).bind fun next => f sib next := by
  rw [show 2 * n = n + n by omega, BitString.uniformList_add n n, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  have hsplit : ∀ u ∈ (BitString.uniformList n).support, ∀ v ∈ (BitString.uniformList n).support,
      selectChild n (u ++ v) false = u ∧ selectChild n (u ++ v) true = v := by
    intro u hu v hv
    have hulen := BitString.length_of_mem_support_uniformList hu
    have hvlen := BitString.length_of_mem_support_uniformList hv
    simp [selectChild, List.take_append_of_le_length hulen.symm.le, hulen, hvlen]
  cases bit
  · rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    simp [(hsplit u hu v hv).1, (hsplit u hu v hv).2]
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    simp [(hsplit u hu v hv).1, (hsplit u hu v hv).2]

private theorem eval_pprfFromPair_uniform {σ : Type}
    (generator : List Bool → List Bool) (idealLeaf : Bool)
    (A : TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) (xStar : List Bool) (state : σ) :
    (BitString.uniformList (2 * n)).bind (fun ch =>
      ProbComp.eval (do
        let front ← OracleComp.replicate depth (BitString.sampleList n)
        let bit := xStar.getD depth false
        pprfFromPair generator idealLeaf A n xStar state depth front
          (selectChild n ch (!bit)) (selectChild n ch bit))) =
      ProbComp.eval (pprfHybridAt generator idealLeaf A n xStar state (depth + 1)) := by
  simp only [ProbComp.eval_bind, pprfHybridAt, OracleComp.replicate_snoc, ProbComp.eval_map,
    BitString.eval_sampleList, PMF.bind_bind, PMF.bind_map, Function.comp_def,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun front => ?_)
  rw [eval_uniformList_selectChild_pair n (xStar.getD depth false)
    (fun sib next => ProbComp.eval
      (pprfFromPair generator idealLeaf A n xStar state depth front sib next))]
  simp only [pprfFromPair]

private theorem eval_prgReal_pprfHopAt {σ : Type}
    (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) (hdepth : depth < inLen n) :
    ProbComp.eval ((generator <$> BitString.sampleList n) >>=
        pprfHopAt generator inLen idealLeaf adversary n depth) =
      ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n depth) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_map, BitString.eval_sampleList, PMF.bind_map,
    Function.comp_def, pprfHopAt]
  rw [PMF.bind_comm]
  simp only [pprfHybridGame, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨xStar, state⟩ => ?_)
  by_cases hlen : xStar.length = inLen n
  · simp only [hlen, ↓reduceIte, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    have hd := hlen.symm ▸ hdepth
    simp only [pprfHybridAt, ProbComp.eval_bind, BitString.eval_sampleList]
    exact congrArg _ (funext fun front =>
      eval_pprfFromPair_generated idealLeaf (adversary n) n depth xStar hd state front)
  · simp [hlen, PMF.bind_const]

private theorem eval_prgIdeal_pprfHopAt {σ : Type}
    (generator : List Bool → List Bool) (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ)
    (n depth : ℕ) :
    ProbComp.eval (BitString.sampleList (2 * n) >>=
        pprfHopAt generator inLen idealLeaf adversary n depth) =
      ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n (depth + 1)) := by
  simp only [ProbComp.eval_bind, BitString.eval_sampleList, pprfHopAt]
  rw [PMF.bind_comm]
  simp only [pprfHybridGame, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨xStar, state⟩ => ?_)
  by_cases hlen : xStar.length = inLen n
  · simp only [hlen, ↓reduceIte]
    exact eval_pprfFromPair_uniform generator idealLeaf (adversary n) n depth xStar state
  · simp [hlen, PMF.bind_const]

/-- Single-chain hybrid advantage identity: for both `idealLeaf = false` (real vs. fully simulated)
and `idealLeaf = true` (ideal vs. fully simulated), the endpoint advantage is
`dyadicSize (inLen n)` times the PRG distinguishing advantage of `pprfHopDistinguisher`. -/
private theorem advantage_pprfHybridGame_eq {σ : Type}
    (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ) (idealLeaf : Bool)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n 0))
        (ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n (inLen n))) =
      dyadicSize (inLen n) *
        Game.advantage
          (ProbComp.eval (prgRealGame generator
            (pprfHopDistinguisher generator inLen idealLeaf adversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher generator inLen idealLeaf adversary) n)) := by
  let red := pprfHopDistinguisher generator inLen idealLeaf adversary
  have hreal :
      ProbComp.eval (prgRealGame generator red n) =
        (PMF.uniformOfFintype (Fin (dyadicSize (inLen n)))).bind fun i =>
          if i.val < inLen n then
            ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n i.val)
          else
            PMF.pure false := by
    have hprg : prgRealGame generator red n =
        (generator <$> BitString.sampleList n) >>= red n := by
      simp [prgRealGame]
    rw [hprg]
    have hguard := ProbComp.eval_bind_sampleDyadicIndex_guard (generator <$> BitString.sampleList n)
      (inLen n) (fun d ch => pprfHopAt generator inLen idealLeaf adversary n d ch) false
    change ProbComp.eval ((generator <$> BitString.sampleList n) >>= fun ch => do
        let depth ← ProbComp.sampleDyadicIndex (inLen n)
        if depth < inLen n then pprfHopAt generator inLen idealLeaf adversary n depth ch
        else pure false) = _
    rw [hguard]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : i.val < inLen n
    · simp only [hi, ↓reduceIte,
        eval_prgReal_pprfHopAt generator inLen idealLeaf adversary n i.val hi]
    · simp [hi]
  have hideal :
      ProbComp.eval (prgIdealGame (fun m => 2 * m) red n) =
        (PMF.uniformOfFintype (Fin (dyadicSize (inLen n)))).bind fun i =>
          if i.val < inLen n then
            ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n (i.val + 1))
          else
            PMF.pure false := by
    have hguard := ProbComp.eval_bind_sampleDyadicIndex_guard (BitString.sampleList (2 * n))
      (inLen n) (fun d ch => pprfHopAt generator inLen idealLeaf adversary n d ch) false
    simp only [prgIdealGame]
    change ProbComp.eval (BitString.sampleList (2 * n) >>= fun ch => do
        let depth ← ProbComp.sampleDyadicIndex (inLen n)
        if depth < inLen n then pprfHopAt generator inLen idealLeaf adversary n depth ch
        else pure false) = _
    rw [hguard]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : i.val < inLen n
    · simp only [hi, ↓reduceIte,
        eval_prgIdeal_pprfHopAt generator inLen idealLeaf adversary n i.val]
    · simp [hi]
  rw [hreal, hideal]
  exact Game.advantage_hybrid_average
    (fun d => ProbComp.eval (pprfHybridGame generator inLen idealLeaf adversary n d))
    (inLen n) (dyadicSize (inLen n)) (lt_dyadicSize (inLen n)).le

/-- **Concrete selective punctured-point PRG hybrid bound**: for any two-stage adversary `A`, the
selective punctured-point distinguishing advantage at security parameter `n` is at most
`dyadicSize (inLen n)` times the sum of the PRG advantages of `pprfHopDistinguisher ... false`
and `pprfHopDistinguisher ... true`. -/
theorem advantage_pprfSelective_le {σ : Type}
    (generator : List Bool → List Bool)
    (inLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit (List Bool) PuncturedChallenge Bool σ) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (pprfSelectiveRealGame generator inLen adversary n))
        (ProbComp.eval (pprfSelectiveIdealGame generator inLen adversary n)) ≤
      dyadicSize (inLen n) *
        (Game.advantage
          (ProbComp.eval (prgRealGame generator
            (pprfHopDistinguisher generator inLen false adversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher generator inLen false adversary) n)) +
         Game.advantage
          (ProbComp.eval (prgRealGame generator
            (pprfHopDistinguisher generator inLen true adversary) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (pprfHopDistinguisher generator inLen true adversary) n))) := by
  have h0 := advantage_pprfHybridGame_eq generator inLen false adversary n
  have h1 := advantage_pprfHybridGame_eq generator inLen true adversary n
  rw [eval_pprfHybridGame_false_zero] at h0
  rw [eval_pprfHybridGame_true_zero] at h1
  rw [mul_add, ← h0, ← h1]
  refine (Game.advantage_triangle _
    (ProbComp.eval (pprfHybridGame generator inLen false adversary n (inLen n))) _).trans ?_
  rw [eval_pprfHybridGame_false_self, Game.advantage_comm
    (ProbComp.eval (pprfHybridGame generator inLen true adversary n (inLen n)))]

/-- Word-level GGM puncturable PRF achieves uniform strict-PPT selective punctured-point
pseudorandomness whenever `generator` is deterministic polynomial time, its ensemble is
computationally indistinguishable from uniform words of length `2 * n`, and `inLen` is computable
in unary polynomial time. -/
theorem selectivePuncturedSecure_of_indistinguishable {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    (hsecure : ComputationallyIndistinguishable (generatorEnsemble generator)
      (fun n => BitString.uniformList (2 * n)))
    {inLen : ℕ → ℕ} (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    SelectivePuncturedSecure generator inLen := by
  intro σ encσ adversary hA
  have hloss : PolynomiallyBounded fun n => dyadicSize (inLen n) :=
    dyadicSize_polynomiallyBounded.comp hinLen.polynomiallyBounded
  have hadv (idealLeaf : Bool) : Negligible fun n =>
      Game.advantage
        (ProbComp.eval (prgRealGame generator
          (pprfHopDistinguisher generator inLen idealLeaf adversary) n))
        (ProbComp.eval (prgIdealGame (fun m => 2 * m)
          (pprfHopDistinguisher generator inLen idealLeaf adversary) n)) := by
    have hD := isPPT_pprfHopDistinguisher hgenerator hinLen idealLeaf hA
    simpa only [eval_prgRealGame, eval_prgIdealGame] using hsecure _ hD
  exact negligible_of_le (((hadv false).add (hadv true)).polynomiallyBounded_mul hloss)
    (advantage_pprfSelective_le generator inLen adversary)

end Cslib.Crypto.GGM

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- **Selective punctured-point pseudorandomness of GGM PPRF from any PRG**: every uniform
strict-PPT `PseudorandomGenerator` supplying at least two full `n`-bit child labels
(`2 * n ≤ length n`) yields uniform strict-PPT selective punctured-point pseudorandomness
(`GGM.SelectivePuncturedSecure`) for any unary polynomial-time input-length schedule `inLen`.
Surplus bits beyond `2 * seed.length` are truncated identically in tree evaluation, puncturing,
and the underlying generator reduction (matching `PseudorandomGenerator.ggm`). -/
theorem PseudorandomGenerator.ggmSelectivePuncturedSecure
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hgenerator : PseudorandomGenerator generator length) (hdouble : ∀ n, 2 * n ≤ length n)
    {inLen : ℕ → ℕ} (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    GGM.SelectivePuncturedSecure generator inLen := by
  have hpoly := hgenerator.polyTime
  have hsecure := hgenerator.indistinguishable.map
    (f := fun n word => word.take (2 * n)) (by fun_prop)
  have htruncated : ComputationallyIndistinguishable
      (generatorEnsemble (fun seed => (generator seed).take (2 * seed.length)))
      (fun n => BitString.uniformList (2 * n)) := by
    simpa only [← generatorEnsemble_postprocess generator (fun n word => word.take (2 * n)),
      BitString.uniformList_take (hdouble _)] using hsecure
  have hsec :
      GGM.SelectivePuncturedSecure (fun seed => (generator seed).take (2 * seed.length)) inLen :=
    GGM.selectivePuncturedSecure_of_indistinguishable (by fun_prop) htruncated hinLen
  intro σ encσ adversary hA
  simpa only [GGM.pprfSelectiveRealGame_truncate, GGM.pprfSelectiveIdealGame_truncate] using
    hsec encσ adversary hA

end Cslib.Crypto
