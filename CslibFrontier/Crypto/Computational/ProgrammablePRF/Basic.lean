/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.RealizePPT

/-!
# Programmable PRFs and functional programming privacy

Definitions of Section 4 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025] (ePrint 2025/300,
Eurocrypt 2025), stated for uniform strict-PPT adversaries on bit words.

* `Cslib.Crypto.ProgrammablePRF`: the syntax `(Gen, Eval, Prog, PEval)` of Section 4.1, with an
  explicit input domain `valid n` (the paper's `{0,1}^ℓin`, or a subset of it such as the
  `{0, …, 2^ℓin − 2}` of Figure 2) and output length `outLen n`. Every algorithm receives the
  security parameter `n` (the paper's `1^λ`). `Prog` returns `some sk` or, when programming
  fails, `none`, the paper's `⊥` (Figure 2 outputs `⊥` when the chosen bin has no ball). Evaluation
  under a master key that `gen` can output returns `outLen n` bits at valid points
  (`eval_length`). Programmed evaluation returns `outLen n` bits at valid points under every
  programmed key (`peval_length`), including keys that `Prog` did not output, such as a
  simulator's, which the proof of Theorem 5.3 evaluates (Appendix B.2).
* `Cslib.Crypto.ProgrammablePRF.ProgrammingCorrect`: programming correctness of Section 4.1:
  there is one negligible `ν` such that for every `n`, every valid `x` and every `v` of
  `outLen n` bits, `Prog` returns a key `sk` with `PEval(sk, x) = v` and
  `PEval(sk, x') = Eval(msk, x')` for all valid `x' ≠ x`, except with probability `ν n`. A failure
  `⊥` is an error.
* `Cslib.Crypto.FunctionFamily`: a family of possibly randomized functions on words, indexed by a
  type `Index` and evaluated by one uniform program `apply n i v`. The paper's adversary "outputs a
  PPT function `f ∈ F`"; here it outputs an index, so admissibility (`f ∈ F` with probability one)
  holds by construction, and `FunctionFamily.IsPPT` says one strict-PPT machine evaluates every
  member from its index.
* `Cslib.Crypto.FunctionFamily.PreservesLength`: every member maps `outLen n`-bit words to
  `outLen n`-bit words, as the paper's families map `{0,1}^ℓout` to `{0,1}^ℓout`.
* `Cslib.Crypto.FunctionFamily.RandomToRandom`: δ-random-to-random families (Definition 4.1), in
  the chosen-member form.
* `Cslib.Crypto.xorFamily`: the XOR family `f_Δ(v) = v ⊕ Δ` of Definition 4.2, indexed by `Δ`;
  it is a family of PPT functions when `outLen` is computable in polynomial time
  (`xorFamily_isPPT`), preserves length (`xorFamily_preservesLength`) and is
  `0`-random-to-random (`xorFamily_randomToRandom`).
* `Cslib.Crypto.ProgrammablePRF.FunctionalProgPrivate`: functional programming privacy
  (Definition 4.2 and Figure 1) with a total error `ε`; the paper's δ-privacy with respect to a
  δ′-random-to-random family is the case `ε = δ + δ′`. The adversary receives `Prog`'s output,
  `⊥` included, as in Figure 1. `FunctionalProgPrivateWith` is the distinguishing bound for a
  given sampler `sim`; `FunctionalProgPrivate` adds that `sim` is strict PPT. A result that names
  its simulator, such as Corollaries 5.2 and 5.4, claims privacy only together with a strict-PPT
  certificate for that simulator.
* `Cslib.Crypto.ProgrammablePRF.XorFunctionalProgPrivate`,
  `Cslib.Crypto.ProgrammablePRF.GeneralFunctionalProgPrivate`: the XOR and general special cases of
  Definition 4.2.

## Error terms

Definition 3.1 (δ-computational indistinguishability) bounds a distinguisher's advantage by
`δ(λ) + negl(λ)` for sufficiently large `λ`, with the negligible function chosen after the
distinguisher. Every definition here states this form directly as
`∃ ν, Negligible ν ∧ ∀ n, advantage ≤ δ n + ν n`; the bound for all `n` is equivalent to the
bound for sufficiently large `n`, because an advantage is at most one and `ν` may be changed at
finitely many parameters. The case `δ = 0` is the library's `Game.Indistinguishable`.

## Key size

Like Section 4.1, these definitions bound neither the size of keys nor running times beyond strict
PPT, so they are met by the *truth-table scheme* whenever the valid points can be listed in
polynomial time and `outLen n` is polynomial: the master key is a uniform table of `outLen n`-bit
values, one per valid point, `eval` and `peval` read the table, and `prog` replaces entry `x` by
`v` and never fails. It is strict PPT and perfectly correct, and the simulator
that outputs a fresh uniform table makes it XOR-private with error `0` and generally private with
total error `δ′` against a δ′-random-to-random family. What makes a construction such as Figure 2
interesting is the size of its keys, which `Cslib.Crypto.ProgrammablePRF.KeySizeBounded`
(in `CslibFrontier.Crypto.Computational.ProgrammablePRF.KeySize`) bounds; results about such
constructions should state a key-size bound together with privacy.

## Deviations from the paper

* **Uniform adversaries.** The paper's distinguishers are non-uniform PPT; here they are uniform
  strict PPT (`TwoStage.IsPPT`), as everywhere in this library.
* **Random-to-random families (Definition 4.1).** The paper calls `F` δ-random-to-random when
  `f(U) ≈_δ U` for every `f ∈ F`. Here the distinguisher first chooses the index of `f` (a two-stage
  adversary, with state), then receives `f(u)` for uniform `u` or a fresh uniform word. This is the
  form in which the proof of Theorem 5.3 uses the property (its hybrid `Hyb4 → Hyb5` replaces
  `f(v)` by a uniform word for the `f` the privacy adversary chose). It implies the per-member
  condition against uniform strict-PPT distinguishers for every sequence of members that a uniform
  strict-PPT machine computes from `1ⁿ`. Against uniform distinguishers it is a stronger
  hypothesis on a family than the per-member condition. The
  per-member condition against the paper's non-uniform distinguishers implies it, since the best
  member and state can be hardwired: `FunctionFamily.NonuniformRandomToRandom` (in
  `CslibFrontier.Crypto.Computational.Nonuniform.RandomToRandom`) states Definition 4.1 for
  sequences of members, one per parameter, whose indices have polynomially bounded length,
  against distinguishers with polynomially bounded advice, and
  `FunctionFamily.NonuniformRandomToRandom.randomToRandom` derives this notion from it with the
  same `δ`, for every family.
* **Invalid points.** If the adversary's programming point is outside `valid n`, both privacy
  experiments output `false`, the library's convention for malformed challenges.
* **Deterministic evaluation.** `eval` and `peval` are functions; the paper's syntax allows
  possibly randomized `Eval` and `PEval`, but all its constructions evaluate deterministically.
* **Lengths per scheme.** `ℓin` and `ℓout` are part of a scheme (`valid n`, `outLen n`) rather than
  inputs of `Gen`; a scheme for each choice of lengths is a family of `ProgrammablePRF`s. In
  Definition 4.2 one simulator, which receives `ℓin` and `ℓout`, works for all polynomial lengths;
  here the lengths are fixed first and the simulator may depend on them, so a result stated for
  every choice of lengths gives a simulator for each choice.
* **Parameter ranges.** The paper's lengths `ℓin` and `ℓout` are polynomial in `λ` and its error
  terms lie in `[0, 1)`. The predicates here admit any `valid`, `outLen` and error functions, and
  some of their instances hold for trivial reasons. If the shortest valid point at parameter `n`
  outgrows every polynomial (for instance, has `2^n` bits), the point that a strict-PPT adversary
  chooses is eventually invalid, so both privacy experiments eventually output `false` and every
  privacy bound holds. A bound whose error at `n` is at least one holds at `n`, since an advantage
  is at most one. The general definitions keep these ranges; results about constructions should
  state their length schedules and errors, and the paper's statements are the cases of polynomial
  lengths and errors below one.
* **Families of PPT functions.** `FunctionFamily.IsPPT` asks one strict-PPT machine, with one
  polynomial bound, to evaluate every member from its index, where the paper says "a family of
  PPT functions"; the proof of Theorem 5.3 evaluates the chosen member inside a reduction, which
  needs such a uniform evaluator.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Sections 3.1 and 4.1,
  Definitions 3.1, 4.1 and 4.2, Figure 1.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- The syntax of a programmable PRF ([GhoshalZhouShiPeng2025], Section 4.1): key generation
`gen n` (the paper's `Gen(1^λ, ℓin, ℓout)`), evaluation `eval n msk x`, programming
`prog n msk x v`, which returns a programmed key or `none` (the paper's `⊥`), and programmed
evaluation `peval n sk x`. The input domain at parameter `n` is `valid n`, and `eval_length` and
`peval_length` make both evaluations return `outLen n` bits there. -/
structure ProgrammablePRF (MasterKey ProgKey : Type) where
  /-- The input domain at security parameter `n`. -/
  valid : ℕ → List Bool → Bool
  /-- The output length `ℓout` at security parameter `n`. -/
  outLen : ℕ → ℕ
  /-- Sample a master secret key. -/
  gen : ℕ → ProbComp MasterKey
  /-- Evaluate under the master secret key. -/
  eval : ℕ → MasterKey → List Bool → List Bool
  /-- Program the master secret key at a point to a value, returning a programmed key, or `none`
  (the paper's `⊥`) when programming fails. -/
  prog : ℕ → MasterKey → List Bool → List Bool → ProbComp (Option ProgKey)
  /-- Evaluate under a programmed key. -/
  peval : ℕ → ProgKey → List Bool → List Bool
  /-- Evaluation returns `outLen n` bits at every valid point, under every master key that
  `gen n` can output (Section 4.1: `Eval(msk, x) ∈ {0,1}^ℓout`). -/
  eval_length : ∀ n, ∀ msk ∈ (ProbComp.eval (gen n)).support, ∀ x, valid n x = true →
    (eval n msk x).length = outLen n
  /-- Programmed evaluation returns `outLen n` bits at every valid point under every programmed
  key (Section 4.1: `PEval(sk, x) ∈ {0,1}^ℓout`), including keys that `prog` did not output, such
  as a simulator's. -/
  peval_length : ∀ n sk x, valid n x = true → (peval n sk x).length = outLen n

namespace ProgrammablePRF

variable {MasterKey ProgKey : Type}

/-- The four algorithms of a programmable PRF run in uniform polynomial time: key generation and
programming are strict PPT, evaluation, programmed evaluation and domain membership are
deterministic polynomial time. The security parameter is read in unary. -/
structure IsPPT (encMasterKey : MasterKey ↪ List Bool) (encProgKey : ProgKey ↪ List Bool)
    (P : ProgrammablePRF MasterKey ProgKey) : Prop where
  /-- Domain membership is decidable in polynomial time. -/
  valid : ComputableInPolyTime (fun input : ℕ × List Bool => P.valid input.1 input.2)
    (encProd encUnary encBits) encBool
  /-- Key generation is strict PPT. -/
  gen : IsPPTOn encUnary encMasterKey P.gen
  /-- Evaluation is deterministic polynomial time. -/
  eval : ComputableInPolyTime (fun ⟨n, msk, x⟩ => P.eval n msk x)
    (encProd encUnary (encProd encMasterKey encBits)) encBits
  /-- Programming is strict PPT. -/
  prog : IsPPTOn (encProd encUnary (encProd encMasterKey (encProd encBits encBits)))
    (encOption encProgKey) fun ⟨n, msk, x, v⟩ => P.prog n msk x v
  /-- Programmed evaluation is deterministic polynomial time. -/
  peval : ComputableInPolyTime (fun ⟨n, sk, x⟩ => P.peval n sk x)
    (encProd encUnary (encProd encProgKey encBits)) encBits

open scoped Classical in
/-- The programming-correctness experiment at a point `x` and value `v`: sample `msk`, run
`Prog(msk, x, v)`, and succeed when it returns a key `sk` with `PEval(sk, x) = v` and
`PEval(sk, x') = Eval(msk, x')` at every other valid point `x'` ([GhoshalZhouShiPeng2025],
Section 4.1). A failure `none` (the paper's `⊥`) loses. -/
noncomputable def correctnessGame (P : ProgrammablePRF MasterKey ProgKey) (n : ℕ)
    (x v : List Bool) : ProbComp Bool := do
  let msk ← P.gen n
  let sk? ← P.prog n msk x v
  pure (match sk? with
    | none => false
    | some sk => decide (P.peval n sk x = v ∧
        ∀ x', P.valid n x' = true → x' ≠ x → P.peval n sk x' = P.eval n msk x'))

/-- **Programming correctness** ([GhoshalZhouShiPeng2025], Section 4.1): one negligible function
bounds, at every parameter `n`, the failure probability of `correctnessGame` at every valid point
and every value of `outLen n` bits. -/
def ProgrammingCorrect (P : ProgrammablePRF MasterKey ProgKey) : Prop :=
  ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n x v, P.valid n x = true → v.length = P.outLen n →
    Game.failProbability (ProbComp.eval (P.correctnessGame n x v)) ≤ ν n

end ProgrammablePRF

/-- A family of possibly randomized functions on words, indexed by `Index`: member `i` at
security parameter `n` maps `v` to `apply n i v`. The paper's adversaries output "a PPT function
`f ∈ F`" ([GhoshalZhouShiPeng2025], Definition 4.2); here they output an index. -/
structure FunctionFamily (Index : Type) where
  /-- Evaluate member `i` of the family at security parameter `n`. -/
  apply : ℕ → Index → List Bool → ProbComp (List Bool)

namespace FunctionFamily

variable {Index : Type}

/-- A function family is a family of PPT functions: one strict-PPT machine evaluates every member
from its index, the unary security parameter and the argument. -/
def IsPPT (encIndex : Index ↪ List Bool) (F : FunctionFamily Index) : Prop :=
  IsPPTOn (encProd encUnary (encProd encIndex encBits)) encBits fun ⟨n, i, v⟩ => F.apply n i v

/-- Every member maps `outLen n`-bit words to `outLen n`-bit words: on an argument of `outLen n`
bits, every output that `apply n i` can return has `outLen n` bits ([GhoshalZhouShiPeng2025],
Definition 4.1: `f : {0,1}^ℓout → {0,1}^ℓout`). -/
def PreservesLength (F : FunctionFamily Index) (outLen : ℕ → ℕ) : Prop :=
  ∀ n i v, v.length = outLen n → ∀ w ∈ (ProbComp.eval (F.apply n i v)).support,
    w.length = outLen n

/-- The random-to-random experiment with the function applied: the adversary chooses a member
`i`, receives `f_i(u)` for a uniform `u` of `outLen n` bits, and guesses. -/
noncomputable def randomToRandomRealGame {σ : Type} (F : FunctionFamily Index)
    (outLen : ℕ → ℕ) (adversary : ℕ → TwoStage Unit Index (List Bool) Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let (i, state) ← (adversary n).choose ()
  let u ← BitString.sampleList (outLen n)
  let y ← F.apply n i u
  (adversary n).guess state y

/-- The random-to-random experiment without the function: the adversary chooses a member `i`,
which is ignored, and receives a uniform word of `outLen n` bits. -/
noncomputable def randomToRandomIdealGame {σ : Type} (outLen : ℕ → ℕ)
    (adversary : ℕ → TwoStage Unit Index (List Bool) Bool σ) (n : ℕ) : ProbComp Bool := do
  let (_, state) ← (adversary n).choose ()
  let y ← BitString.sampleList (outLen n)
  (adversary n).guess state y

/-- **δ-random-to-random family** ([GhoshalZhouShiPeng2025], Definition 4.1, read for the member
chosen by the distinguisher): for every uniform strict-PPT two-stage adversary that first chooses a
member `f` and then distinguishes `f(U)` from `U` on `outLen n`-bit words, the advantage is at most
`δ n` plus a negligible function. The paper asks `f(U) ≈_δ U` for each member separately; letting
the distinguisher choose the member is what the proof of Theorem 5.3 uses (module docstring). The
per-member form against distinguishers with advice implies this one
(`FunctionFamily.NonuniformRandomToRandom.randomToRandom`). -/
def RandomToRandom (encIndex : Index ↪ List Bool) (F : FunctionFamily Index) (outLen : ℕ → ℕ)
    (δ : ℕ → ℝ≥0) : Prop :=
  ∀ {σ : Type} (encσ : σ ↪ List Bool) (adversary : ℕ → TwoStage Unit Index (List Bool) Bool σ),
    TwoStage.IsPPT encUnit encIndex encBits encBool encσ adversary →
      ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
        Game.advantage (ProbComp.eval (F.randomToRandomRealGame outLen adversary n))
          (ProbComp.eval (randomToRandomIdealGame outLen adversary n)) ≤ δ n + ν n

end FunctionFamily

/-- The XOR family `F_xor = {f_Δ}` of [GhoshalZhouShiPeng2025], Definition 4.2, with
`f_Δ(v) = v ⊕ Δ` at width `outLen n`. The index `Δ` is any word; it is read at width `outLen n`
(missing bits are `false`, surplus bits are ignored), so every index denotes a member
`f_Δ'` with `Δ' ∈ {0,1}^outLen n` and every such member has an index. -/
def xorFamily (outLen : ℕ → ℕ) : FunctionFamily (List Bool) where
  apply n Δ v := pure (BitString.listXor (outLen n) [v, Δ])

/-- The XOR family is a family of PPT functions ([GhoshalZhouShiPeng2025], Definition 4.2) when its
width is computable in polynomial time from the unary security parameter: one strict-PPT machine
evaluates every member `f_Δ` from its index `Δ`. -/
theorem xorFamily_isPPT {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    (xorFamily outLen).IsPPT encBits := by
  realize_ppt [FunctionFamily.IsPPT, xorFamily]

/-- Every member of the XOR family returns `outLen n` bits. -/
theorem xorFamily_preservesLength (outLen : ℕ → ℕ) : (xorFamily outLen).PreservesLength outLen := by
  intro n Δ v _ w hw
  simp only [xorFamily, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hw
  simp [hw]

/-- The XOR family is random-to-random with error `0`: `v ⊕ Δ` is uniform when `v` is. -/
theorem xorFamily_randomToRandom (outLen : ℕ → ℕ) :
    (xorFamily outLen).RandomToRandom encBits outLen 0 := by
  intro σ encσ adversary _
  refine ⟨0, negligible_zero, fun n => le_of_eq ?_⟩
  have h : ProbComp.eval ((xorFamily outLen).randomToRandomRealGame outLen adversary n) =
      ProbComp.eval (FunctionFamily.randomToRandomIdealGame outLen adversary n) := by
    simp only [FunctionFamily.randomToRandomRealGame, FunctionFamily.randomToRandomIdealGame,
      xorFamily, pure_bind, ProbComp.eval_bind]
    congr 1
    funext ⟨i, state⟩
    conv_rhs => rw [BitString.eval_sampleList, ← BitString.uniformList_map_listXor (outLen n) i]
    rw [BitString.eval_sampleList, PMF.bind_map]
    rfl
  rw [h, Game.advantage_self]
  simp

namespace ProgrammablePRF

variable {MasterKey ProgKey Index : Type}

/-- The real functional-programming-privacy experiment `RealProgPriv`
([GhoshalZhouShiPeng2025], Figure 1): the adversary chooses a point `x` and a member `i` of the
family; if `x` is valid, sample `msk`, compute `v ← f_i(Eval(msk, x))` and give the adversary
the output of `Prog(msk, x, v)`, which is `none` if programming fails. An invalid point makes the
experiment output `false`. -/
noncomputable def progPrivRealGame {σ : Type} (P : ProgrammablePRF MasterKey ProgKey)
    (F : FunctionFamily Index)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option ProgKey) Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let ((x, i), state) ← (adversary n).choose ()
  if P.valid n x then
    let msk ← P.gen n
    let v ← F.apply n i (P.eval n msk x)
    let sk ← P.prog n msk x v
    (adversary n).guess state sk
  else
    pure false

/-- The ideal functional-programming-privacy experiment `IdealProgPriv`
([GhoshalZhouShiPeng2025], Figure 1): the adversary chooses a point `x` and a member of the family;
if `x` is valid it receives a key sampled by the simulator `sim n`, which sees neither. An invalid
point makes the experiment output `false`. As in Figure 1, the simulator outputs a key, never
`⊥`. -/
noncomputable def progPrivIdealGame {σ : Type} (P : ProgrammablePRF MasterKey ProgKey)
    (sim : ℕ → ProbComp ProgKey)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option ProgKey) Bool σ) (n : ℕ) :
    ProbComp Bool := do
  let ((x, _), state) ← (adversary n).choose ()
  if P.valid n x then
    let sk ← sim n
    (adversary n).guess state (some sk)
  else
    pure false

/-- **The distinguishing bound of functional programming privacy for a given sampler `sim`**
([GhoshalZhouShiPeng2025], Definition 4.2 and Figure 1, without the requirement that the
simulator be PPT): every uniform strict-PPT two-stage adversary, which chooses a point and a
member of `F` and then receives a programmed key, distinguishes `progPrivRealGame` from
`progPrivIdealGame sim` with advantage at most `ε n` plus a negligible function. It says nothing
about the cost of `sim`; functional programming privacy (`FunctionalProgPrivate`) also asks `sim`
to be strict PPT, so a result stated with this predicate for a named simulator claims privacy
only together with a strict-PPT certificate for that simulator. -/
def FunctionalProgPrivateWith (encProgKey : ProgKey ↪ List Bool)
    (P : ProgrammablePRF MasterKey ProgKey) (encIndex : Index ↪ List Bool)
    (F : FunctionFamily Index) (sim : ℕ → ProbComp ProgKey) (ε : ℕ → ℝ≥0) : Prop :=
  ∀ {σ : Type} (encσ : σ ↪ List Bool)
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option ProgKey) Bool σ),
    TwoStage.IsPPT encUnit (encProd encBits encIndex) (encOption encProgKey) encBool encσ
      adversary →
      ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
        Game.advantage (ProbComp.eval (P.progPrivRealGame F adversary n))
          (ProbComp.eval (P.progPrivIdealGame sim adversary n)) ≤ ε n + ν n

/-- **Functional programming privacy with total error `ε`** ([GhoshalZhouShiPeng2025],
Definition 4.2 and Figure 1): there is a strict-PPT simulator `sim` such that every uniform
strict-PPT two-stage adversary, which chooses a point and a member of `F` and then receives a
programmed key, distinguishes `progPrivRealGame` from `progPrivIdealGame` with advantage at most
`ε n` plus a negligible function (`FunctionalProgPrivateWith`). The paper's δ-functional
programming privacy with respect to a δ′-random-to-random family `F` is the case `ε = δ + δ′`. -/
def FunctionalProgPrivate (encProgKey : ProgKey ↪ List Bool)
    (P : ProgrammablePRF MasterKey ProgKey) (encIndex : Index ↪ List Bool)
    (F : FunctionFamily Index) (ε : ℕ → ℝ≥0) : Prop :=
  ∃ sim : ℕ → ProbComp ProgKey, IsPPTOn encUnary encProgKey sim ∧
    P.FunctionalProgPrivateWith encProgKey encIndex F sim ε

/-- **δ-XOR functional programming privacy** ([GhoshalZhouShiPeng2025], Definition 4.2): functional
programming privacy with respect to the XOR family `xorFamily P.outLen`, which is
`0`-random-to-random (`xorFamily_randomToRandom`), so the total error is `δ`. When the valid points
can be listed in polynomial time and `outLen` is polynomial, the truth-table scheme of the module
docstring satisfies this with `δ = 0`, so a result about a construction is informative together
with a key-size bound (`KeySizeBounded`). -/
def XorFunctionalProgPrivate (encProgKey : ProgKey ↪ List Bool)
    (P : ProgrammablePRF MasterKey ProgKey) (δ : ℕ → ℝ≥0) : Prop :=
  P.FunctionalProgPrivate encProgKey encBits (xorFamily P.outLen) δ

/-- **δ-general functional programming privacy** ([GhoshalZhouShiPeng2025], Definition 4.2): for
every `δ′` and every δ′-random-to-random family of PPT functions from `outLen n`-bit words to
`outLen n`-bit words, functional programming privacy with total error `δ + δ′`. As in
Definition 4.2, the simulator may depend on the family. When the valid points can be listed in
polynomial time and `outLen` is polynomial, the truth-table scheme of the module docstring
satisfies this with `δ = 0`, so a result about a construction is informative together with a
key-size bound (`KeySizeBounded`). -/
def GeneralFunctionalProgPrivate (encProgKey : ProgKey ↪ List Bool)
    (P : ProgrammablePRF MasterKey ProgKey) (δ : ℕ → ℝ≥0) : Prop :=
  ∀ {Index : Type} (encIndex : Index ↪ List Bool) (F : FunctionFamily Index) (δ' : ℕ → ℝ≥0),
    F.IsPPT encIndex → F.PreservesLength P.outLen → F.RandomToRandom encIndex P.outLen δ' →
      P.FunctionalProgPrivate encProgKey encIndex F (δ + δ')

end ProgrammablePRF

end Cslib.Crypto
