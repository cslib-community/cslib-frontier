/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.PPT.Cases
public import CslibFrontier.Crypto.Primitives.Garbling.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.Rerandomizable
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.PPT

/-!
# Asymptotic rerandomizable garbling and uniform PPT explainability reductions

Uniform strict-PPT word-level rerandomizable garbling scheme families
(`WordRerandomizableGarbling`) and uniform two-stage (`TwoStage.IsPPT`) counterparts of the
single-instance explainability reductions of
`CslibFrontier.Crypto.Primitives.Garbling.Rerandomizable`, motivated by
[AcharyaHazayKolesnikovPrabhakaran2024], Definition 3 (ePrint 2024/383).

## Formal setting and relation to `Rerandomizable.lean`

At each security parameter `k` and function `f : Fn` with `m = W.inLen f` input wires, garbling
coins are uniform bit strings of length `W.coinLen k f` and rerandomization coins are uniform bit
strings of length `W.rerandCoinLen k f`. The typed projection `W.toFinite k f` packages level `k`
at function `f` as a `RerandomizableGarbling Unit (W.inLen f)`, and
`WordRerandomizableGarbling.RandomnessComposition` (`WordInvertible`) lifts via `toFiniteRC`
(`toFiniteInvertible`) to the finite randomness-composition and inverse structures of
`CslibFrontier.Crypto.Primitives.Garbling.Rerandomizable`.

Security games use two-stage uniform strict-PPT distinguishers (`TwoStage.IsPPT`) that choose a
query `q = (f, x)` and saved state `σ` in stage 1 and distinguish real from ideal views (or `⊥`
when `q.input.length ≠ W.inLen q.fn`) in stage 2, matching the uniform two-stage model of
`CslibFrontier.Crypto.Primitives.Garbling.Asymptotic` and
`CslibFrontier.Crypto.Primitives.Garbling.FoundationsAsymptotic`. Indistinguishability between
the real and ideal experiments is expressed directly via `Game.Indistinguishable`.

## Main definitions

* `Cslib.Crypto.Garbling.WordRerandView`, `Cslib.Crypto.Garbling.WordExplainGbView`,
  `Cslib.Crypto.Garbling.WordExplainRerandView`: word-level views and their encodings
  `encWordRerandView`, `encWordExplainGbView`, `encWordExplainRerandView`.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling`: word-level rerandomizable garbling family,
  with efficiency predicate `WordRerandomizableGarbling.IsEfficient`, composition data
  `WordRerandomizableGarbling.RandomnessComposition`, inverse data `WordInvertible`, and finite
  bridge `WordRerandomizableGarbling.toFinite`.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.rerandWordExperiment`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainGbWordExperiment`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainRerandWordExperiment`: uniform
  two-stage experiments.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainGbReductionWord`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainRerandReductionLeftWord`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainRerandReductionRightWord`: certified
  uniform strict-PPT word reductions.

## Main results

* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.isPPT_explainGbReductionWord`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.isPPT_explainRerandReductionLeftWord`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.isPPT_explainRerandReductionRightWord`:
  uniform strict-PPT certificates for all three reductions.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.eval_rerandWordExperiment_*`:
  distributional bridges equating the word experiments on the certified word reductions to the
  finite reductions of `CslibFrontier.Crypto.Primitives.Garbling.Rerandomizable` at
  `W.toFinite k q.fn`.
* `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainGbSecure_of_rerandPrivacy`,
  `Cslib.Crypto.Garbling.WordRerandomizableGarbling.explainRerandSecure_of_rerandPrivacy`:
  asymptotic explainable garbling and explainable rerandomization from rerandomization privacy.

## References

* [A. Acharya, C. Hazay, V. Kolesnikov, M. Prabhakaran, *Malicious Security for SCALES:
  Outsourced Computation with Ephemeral Servers*][AcharyaHazayKolesnikovPrabhakaran2024];
  see `CslibFrontier.Crypto.Primitives.Garbling.Rerandomizable`.
-/

public section

namespace Cslib.Crypto.Garbling

open Probability Turing.MultiTapeTM

/-! ### Word views and encodings -/

/-- Word-level rerandomization-privacy view: base coins, challenge circuit, and input wire
labels. -/
@[ext]
structure WordRerandView where
  /-- Base garbling coins. -/
  coins : List Bool
  /-- Challenge garbled circuit. -/
  circuit : List Bool
  /-- Input wire labels for the challenge circuit. -/
  input : List (List Bool)
  deriving DecidableEq

/-- Framed encoding of `WordRerandView`. -/
enc_structure encWordRerandView : WordRerandView where
  coins : encBits, circuit : encBits, input : (encList encBits)

/-- Word-level explainable-garbling view: base input labels, base circuit, candidate circuit, and
explanation coins. -/
@[ext]
structure WordExplainGbView where
  /-- Input wire labels for the base circuit. -/
  input : List (List Bool)
  /-- Base garbled circuit. -/
  base : List Bool
  /-- Challenge garbled circuit. -/
  candidate : List Bool
  /-- Garbling coins claimed to produce `candidate`. -/
  coins : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordExplainGbView`. -/
enc_structure encWordExplainGbView : WordExplainGbView where
  input : (encList encBits), base : encBits, candidate : encBits, coins : encBits

/-- Word-level explainable-rerandomization view: base circuit, input labels for the first
rerandomization, both rerandomized circuits, and explanation coins. -/
@[ext]
structure WordExplainRerandView where
  /-- Base garbled circuit. -/
  base : List Bool
  /-- Input wire labels for the first rerandomized circuit. -/
  input : List (List Bool)
  /-- First rerandomized circuit. -/
  rerandomized : List Bool
  /-- Challenge garbled circuit. -/
  candidate : List Bool
  /-- Rerandomization coins claimed to map `base` to `candidate`. -/
  coins : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordExplainRerandView`. -/
enc_structure encWordExplainRerandView : WordExplainRerandView where
  base : encBits, input : (encList encBits), rerandomized : encBits,
  candidate : encBits, coins : encBits

/-- Saved state of the explainability-to-rerandomization reductions: the underlying distinguisher's
state and its chosen query. -/
structure RerandReductionState (Fn σ : Type) where
  /-- Saved state of the explainability distinguisher. -/
  state : σ
  /-- Chosen query `(f, x)` from stage 1. -/
  query : Query Fn

/-- Framed encoding of `RerandReductionState`. -/
enc_structure encRerandReductionState (Fn : Type) (σ : Type) (encFn : Fn ↪ List Bool)
    (encσ : σ ↪ List Bool) : RerandReductionState Fn σ where
  state : encσ, query : (encQuery Fn encFn)

/-! ### Word-level scheme family -/

/-- A word-level projective rerandomizable garbling scheme family over function descriptions `Fn`,
parameterized by security parameter `k : ℕ`. Coins at level `k` and function `f` are uniform bit
strings of length `coinLen k f` and `rerandCoinLen k f`. -/
structure WordRerandomizableGarbling (Fn : Type) where
  /-- Input length `f.n` of a function description. -/
  inLen : Fn → ℕ
  /-- Bit-length of garbling coins at `(k, f)`. -/
  coinLen : ℕ → Fn → ℕ
  /-- Bit-length of rerandomization coins at `(k, f)`. -/
  rerandCoinLen : ℕ → Fn → ℕ
  /-- Domain invariant on well-formed garbled circuits at `(k, f)`. -/
  ValidGC : ℕ → Fn → List Bool → Prop := fun _ _ _ => True
  /-- Domain invariant on well-formed wire labels at `(k, f)`. -/
  ValidLabel : ℕ → Fn → List Bool → Prop := fun _ _ _ => True
  /-- Domain invariant on well-formed wire permutations at `(k, f)`. -/
  ValidPerm : ℕ → Fn → List Bool → Prop := fun _ _ _ => True
  /-- Plaintext semantics `ev(f, x)`. -/
  evalFn : Fn → List Bool → List Bool
  /-- Deterministic garbling map `(k, f, coins) ↦ (circuit, labels)`. -/
  gb : ℕ → Fn → List Bool → List Bool × List (List Bool × List Bool)
  /-- Deterministic rerandomization map `(k, gc, coins') ↦ (circuit', perms)`. -/
  rerand : ℕ → List Bool → List Bool → List Bool × List (List Bool)
  /-- Wire-permutation action on a wire label. -/
  act : ℕ → List Bool → List Bool → List Bool
  /-- Composition of two wire permutations, `p` followed by `q`. -/
  comp : ℕ → List Bool → List Bool → List Bool
  /-- Evaluation of a garbled circuit on encoded wire labels. -/
  evaluate : ℕ → List Bool → List (List Bool) → List Bool
  /-- Garbling outputs a valid garbled circuit. -/
  validGC_gb : ∀ k f r, r.length = coinLen k f → ValidGC k f (gb k f r).1
  /-- Garbling outputs one label pair per input wire. -/
  labels_length_gb : ∀ k f r, r.length = coinLen k f → (gb k f r).2.length = inLen f
  /-- Every label emitted by garbling is well-formed. -/
  validLabel_gb : ∀ k f r, r.length = coinLen k f →
    ∀ p ∈ (gb k f r).2, ValidLabel k f p.1 ∧ ValidLabel k f p.2
  /-- Rerandomizing a valid circuit outputs a valid circuit. -/
  validGC_rerand : ∀ k f gc r', ValidGC k f gc → r'.length = rerandCoinLen k f →
    ValidGC k f (rerand k gc r').1
  /-- Rerandomizing a valid circuit outputs one permutation per input wire. -/
  perm_length_rerand : ∀ k f gc r', ValidGC k f gc → r'.length = rerandCoinLen k f →
    (rerand k gc r').2.length = inLen f
  /-- Every permutation emitted by rerandomization is well-formed. -/
  validPerm_rerand : ∀ k f gc r', ValidGC k f gc → r'.length = rerandCoinLen k f →
    ∀ π ∈ (rerand k gc r').2, ValidPerm k f π
  /-- Acting on a valid label by a valid permutation preserves label well-formedness. -/
  validLabel_act : ∀ k f π L, ValidPerm k f π → ValidLabel k f L →
    ValidLabel k f (act k π L)
  /-- Composing valid permutations preserves permutation well-formedness. -/
  validPerm_comp : ∀ k f p q, ValidPerm k f p → ValidPerm k f q →
    ValidPerm k f (comp k p q)

namespace WordRerandomizableGarbling

/-- Encode Boolean input list `x` using projective wire label pairs `labels`. -/
@[expose] def encodeWords (labels : List (List Bool × List Bool)) (x : List Bool) :
    List (List Bool) :=
  (labels.zip x).map fun ((l₀, l₁), b) => if b then l₁ else l₀

variable {Fn σ : Type} (W : WordRerandomizableGarbling Fn)

/-- Apply per-wire permutations `perms` to encoded wire labels `input`. -/
@[expose] def permInputWords (k : ℕ) (perms input : List (List Bool)) : List (List Bool) :=
  (perms.zip input).map fun p => W.act k p.1 p.2

/-- Apply per-wire permutations `perms` to both labels of each pair in `labels`. -/
@[expose] def permEncodingWords (k : ℕ) (perms : List (List Bool))
    (labels : List (List Bool × List Bool)) : List (List Bool × List Bool) :=
  (perms.zip labels).map fun (π, (l₀, l₁)) => (W.act k π l₀, W.act k π l₁)

/-- Correctness of fresh garblings in the word-level family. -/
@[expose] def Correct : Prop :=
  ∀ k f x r, x.length = W.inLen f → r.length = W.coinLen k f →
    let g := W.gb k f r
    W.evaluate k g.1 (encodeWords g.2 x) = W.evalFn f x

/-- Correctness of rerandomized garblings in the word-level family. -/
@[expose] def RerandCorrect : Prop :=
  ∀ k f x r r', x.length = W.inLen f → r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    let g := W.gb k f r
    let q := W.rerand k g.1 r'
    W.evaluate k q.1 (encodeWords (W.permEncodingWords k q.2 g.2) x) = W.evalFn f x

/-- Encoding of `(k, a, b) : ℕ × List Bool × List Bool` with unary security parameter `k`. -/
abbrev encParamBitsPair : (ℕ × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Uniform polynomial-time efficiency of all word-level algorithms of `W`. -/
structure IsEfficient (encFn : Fn ↪ List Bool) : Prop where
  /-- Input length reader is polynomial time in unary. -/
  inLen : ComputableInPolyTime W.inLen encFn encUnary
  /-- Garbling coin length is polynomial time in unary. -/
  coinLen : ComputableInPolyTime (fun p : ℕ × Fn => W.coinLen p.1 p.2)
    (encProd encUnary encFn) encUnary
  /-- Rerandomization coin length is polynomial time in unary. -/
  rerandCoinLen : ComputableInPolyTime (fun p : ℕ × Fn => W.rerandCoinLen p.1 p.2)
    (encProd encUnary encFn) encUnary
  /-- Deterministic garbling is polynomial time. -/
  gb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => W.gb p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encFn encBits)) (encProd encBits (encList (encProd encBits encBits)))
  /-- Deterministic rerandomization is polynomial time. -/
  rerand : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => W.rerand p.1 p.2.1 p.2.2)
    encParamBitsPair (encProd encBits (encList encBits))
  /-- Permutation action on labels is polynomial time. -/
  act : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => W.act p.1 p.2.1 p.2.2)
    encParamBitsPair encBits
  /-- Permutation composition is polynomial time. -/
  comp : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => W.comp p.1 p.2.1 p.2.2)
    encParamBitsPair encBits
  /-- Garbled evaluation is polynomial time. -/
  evaluate : ComputableInPolyTime
    (fun p : ℕ × List Bool × List (List Bool) => W.evaluate p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encBits (encList encBits))) encBits
  /-- Plaintext evaluation is polynomial time. -/
  evalFn : ComputableInPolyTime (fun p : Fn × List Bool => W.evalFn p.1 p.2)
    (encProd encFn encBits) encBits

/-- Word-level randomness composition for `W`. -/
structure RandomnessComposition where
  /-- Garbling coins explaining a rerandomization step. -/
  explainGb : ℕ → Fn → List Bool → List Bool → List Bool
  /-- Rerandomization coins explaining two sequential rerandomization steps. -/
  explainRerand : ℕ → Fn → List Bool → List Bool → List Bool
  /-- `explainGb` preserves garbling coin length. -/
  explainGb_length : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    (explainGb k f r r').length = W.coinLen k f
  /-- `explainRerand` preserves rerandomization coin length. -/
  explainRerand_length : ∀ k f r₁ r₂, r₁.length = W.rerandCoinLen k f →
    r₂.length = W.rerandCoinLen k f → (explainRerand k f r₁ r₂).length = W.rerandCoinLen k f
  /-- Garbling with `explainGb r r'` produces the same circuit as rerandomizing `gb f r` with
  `r'`. -/
  gb_explainGb_circuit : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    (W.gb k f (explainGb k f r r')).1 = (W.rerand k (W.gb k f r).1 r').1
  /-- Garbling with `explainGb r r'` produces the permuted labels of `gb f r`. -/
  gb_explainGb_labels : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    (W.gb k f (explainGb k f r r')).2 =
      W.permEncodingWords k (W.rerand k (W.gb k f r).1 r').2 (W.gb k f r).2
  /-- Rerandomizing with `explainRerand r₁ r₂` produces the same circuit as two steps. -/
  rerand_explainRerand_circuit : ∀ k f r r₁ r₂, r.length = W.coinLen k f →
    r₁.length = W.rerandCoinLen k f → r₂.length = W.rerandCoinLen k f →
    (W.rerand k (W.gb k f r).1 (explainRerand k f r₁ r₂)).1 =
      (W.rerand k (W.rerand k (W.gb k f r).1 r₁).1 r₂).1
  /-- Rerandomizing with `explainRerand r₁ r₂` produces the composed wire permutations. -/
  rerand_explainRerand_perm : ∀ k f r r₁ r₂, r.length = W.coinLen k f →
    r₁.length = W.rerandCoinLen k f → r₂.length = W.rerandCoinLen k f →
    let q₁ := W.rerand k (W.gb k f r).1 r₁
    let q₂ := W.rerand k q₁.1 r₂
    (W.rerand k (W.gb k f r).1 (explainRerand k f r₁ r₂)).2 =
      (q₁.2.zip q₂.2).map fun p => W.comp k p.1 p.2

/-- Word-level inverse data for randomness composition. -/
structure WordInvertible (rc : W.RandomnessComposition) where
  /-- Inverse of `explainGb k f · r'` on exact-length coin strings. -/
  unexplainGb : ℕ → Fn → List Bool → List Bool → List Bool
  /-- `unexplainGb` preserves garbling coin length. -/
  unexplainGb_length : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    (unexplainGb k f r r').length = W.coinLen k f
  /-- Left inverse law for `unexplainGb`. -/
  unexplainGb_explainGb : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    unexplainGb k f (rc.explainGb k f r r') r' = r
  /-- Right inverse law for `unexplainGb`. -/
  explainGb_unexplainGb : ∀ k f r r', r.length = W.coinLen k f → r'.length = W.rerandCoinLen k f →
    rc.explainGb k f (unexplainGb k f r r') r' = r
  /-- `explainRerand` is injective in its first argument on exact-length coin strings. -/
  explainRerand_inj : ∀ k f r₁ r₁' r₂, r₁.length = W.rerandCoinLen k f →
    r₁'.length = W.rerandCoinLen k f → r₂.length = W.rerandCoinLen k f →
    rc.explainRerand k f r₁ r₂ = rc.explainRerand k f r₁' r₂ → r₁ = r₁'
  /-- Coins undoing a rerandomization step. -/
  invRerand : ℕ → Fn → List Bool → List Bool
  /-- `invRerand` preserves rerandomization coin length. -/
  invRerand_length : ∀ k f r', r'.length = W.rerandCoinLen k f →
    (invRerand k f r').length = W.rerandCoinLen k f
  /-- `invRerand` is injective on exact-length coin strings. -/
  invRerand_inj : ∀ k f r₁ r₂, r₁.length = W.rerandCoinLen k f →
    r₂.length = W.rerandCoinLen k f → invRerand k f r₁ = invRerand k f r₂ → r₁ = r₂
  /-- Undoing a rerandomization step restores the original circuit. -/
  rerand_invRerand : ∀ k f gc r', W.ValidGC k f gc → r'.length = W.rerandCoinLen k f →
    (W.rerand k (W.rerand k gc r').1 (invRerand k f r')).1 = gc
  /-- Undoing a rerandomization step restores every valid label on every wire. -/
  act_invRerand : ∀ k f gc r' (i : Fin (W.inLen f)) L,
    (hgc : W.ValidGC k f gc) → (hr' : r'.length = W.rerandCoinLen k f) → W.ValidLabel k f L →
    let q₁ := W.rerand k gc r'
    let hgc₁ := W.validGC_rerand k f gc r' hgc hr'
    let q₂ := W.rerand k q₁.1 (invRerand k f r')
    let hlen₁ := W.perm_length_rerand k f gc r' hgc hr'
    let hlen₂ := W.perm_length_rerand k f q₁.1 (invRerand k f r') hgc₁ (invRerand_length k f r' hr')
    W.act k (q₂.2[i.val]'(by rw [hlen₂]; exact i.isLt))
      (W.act k (q₁.2[i.val]'(by rw [hlen₁]; exact i.isLt)) L) = L

/-! ### Finite projection `toFinite` -/

/-- Package level `k` and function `f` of `W` as a single-instance `RerandomizableGarbling`
scheme over finite `BitString` coin spaces and well-formed word subtypes. -/
@[expose] def toFinite (k : ℕ) (f : Fn) : RerandomizableGarbling Unit (W.inLen f) where
  GC := { w : List Bool // W.ValidGC k f w }
  Label := { w : List Bool // W.ValidLabel k f w }
  Perm := { w : List Bool // W.ValidPerm k f w }
  Coins := BitString (W.coinLen k f)
  RerandCoins := BitString (W.rerandCoinLen k f)
  Out := List Bool
  evalFn _ x := W.evalFn f (List.ofFn x)
  garble _ r :=
    let res := W.gb k f (List.ofFn r)
    { circuit := ⟨res.1, W.validGC_gb k f (List.ofFn r) List.length_ofFn⟩
      labels := fun i =>
        let hlen := W.labels_length_gb k f (List.ofFn r) List.length_ofFn
        let pair := res.2[i.val]'(by rw [hlen]; exact i.isLt)
        have hp := W.validLabel_gb k f (List.ofFn r) List.length_ofFn pair (List.getElem_mem _)
        (⟨pair.1, hp.1⟩, ⟨pair.2, hp.2⟩) }
  rerand gc r' :=
    let res := W.rerand k gc.val (List.ofFn r')
    { circuit := ⟨res.1, W.validGC_rerand k f gc.val (List.ofFn r') gc.property List.length_ofFn⟩
      perm := fun i =>
        let hlen := W.perm_length_rerand k f gc.val (List.ofFn r') gc.property List.length_ofFn
        let π := res.2[i.val]'(by rw [hlen]; exact i.isLt)
        ⟨π, W.validPerm_rerand k f gc.val (List.ofFn r') gc.property List.length_ofFn π
          (List.getElem_mem _)⟩ }
  act π L := ⟨W.act k π.val L.val, W.validLabel_act k f π.val L.val π.property L.property⟩
  comp p q := ⟨W.comp k p.val q.val, W.validPerm_comp k f p.val q.val p.property q.property⟩
  evaluate gc X := W.evaluate k gc.val (List.ofFn fun i => (X i).val)

private theorem getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i] = l₂[i] := by
  subst h
  rfl

private theorem encodeWords_ofFn_labels {m : ℕ}
    (labels : List (List Bool × List Bool)) (hl : labels.length = m)
    (x : Fin m → Bool) :
    encodeWords labels (List.ofFn x) =
      List.ofFn fun i : Fin m =>
        let pair := labels[i.val]'(by rw [hl]; exact i.isLt)
        if x i then pair.2 else pair.1 := by
  apply List.ext_getElem
  · simp [encodeWords, hl]
  · intro i hi _
    simp only [encodeWords, List.getElem_map, List.getElem_zip, List.getElem_ofFn]

private theorem permEncodingWords_eq_ofFn (k m : ℕ)
    (perms : List (List Bool)) (labels : List (List Bool × List Bool))
    (hp : perms.length = m) (hl : labels.length = m) :
    W.permEncodingWords k perms labels =
      List.ofFn fun i : Fin m =>
        let π := perms[i.val]'(by rw [hp]; exact i.isLt)
        let pair := labels[i.val]'(by rw [hl]; exact i.isLt)
        (W.act k π pair.1, W.act k π pair.2) := by
  apply List.ext_getElem
  · simp [permEncodingWords, hp, hl]
  · intro i hi _
    simp only [permEncodingWords, List.getElem_map, List.getElem_zip, List.getElem_ofFn]

private theorem permInputWords_eq_ofFn (k m : ℕ)
    (perms input : List (List Bool)) (hp : perms.length = m) (hi : input.length = m) :
    W.permInputWords k perms input =
      List.ofFn fun i : Fin m =>
        W.act k (perms[i.val]'(by rw [hp]; exact i.isLt))
          (input[i.val]'(by rw [hi]; exact i.isLt)) := by
  apply List.ext_getElem
  · simp [permInputWords, hp, hi]
  · intro i hi' _
    simp only [permInputWords, List.getElem_map, List.getElem_zip, List.getElem_ofFn]

/-- Under word-level correctness `W.Correct`, each finite slice `W.toFinite k f` satisfies
`RerandomizableGarbling.Correct`. -/
theorem toFinite_correct (hc : W.Correct) (k : ℕ) (f : Fn) :
    (W.toFinite k f).Correct := by
  intro _ x r
  dsimp only [RerandomizableGarbling.evalGarbled, RerandomizableGarbling.encode, toFinite]
  have hlen := W.labels_length_gb k f (List.ofFn r) List.length_ofFn
  simp only [apply_ite Subtype.val]
  rw [← encodeWords_ofFn_labels _ hlen x]
  exact hc k f (List.ofFn x) (List.ofFn r) List.length_ofFn List.length_ofFn

/-- Project word-level randomness composition `rc` onto the finite slice `W.toFinite k f`. -/
def toFiniteRC (rc : W.RandomnessComposition) (k : ℕ) (f : Fn) :
    (W.toFinite k f).RandomnessComposition where
  explainGb r r' := BitString.ofList (W.coinLen k f) (rc.explainGb k f (List.ofFn r) (List.ofFn r'))
  explainRerand r₁ r₂ :=
    BitString.ofList (W.rerandCoinLen k f) (rc.explainRerand k f (List.ofFn r₁) (List.ofFn r₂))
  garble_explainGb _ r r' := by
    have he := BitString.ofFn_ofList
      (rc.explainGb_length k f (List.ofFn r) (List.ofFn r') List.length_ofFn List.length_ofFn)
    refine RerandomizableGarbling.Garbled.ext (Subtype.ext ?_) (funext fun i => Prod.ext ?_ ?_)
    · change (W.gb k f _).1 = (W.rerand k (W.gb k f (List.ofFn r)).1 (List.ofFn r')).1
      rw [he, rc.gb_explainGb_circuit k f (List.ofFn r) (List.ofFn r')
        List.length_ofFn List.length_ofFn]
    all_goals
      apply Subtype.ext
      have hlab := rc.gb_explainGb_labels k f (List.ofFn r) (List.ofFn r')
        List.length_ofFn List.length_ofFn
      have hlen1 := W.labels_length_gb k f
        (rc.explainGb k f (List.ofFn r) (List.ofFn r'))
        (rc.explainGb_length k f (List.ofFn r) (List.ofFn r') List.length_ofFn List.length_ofFn)
      have hlenq := W.perm_length_rerand k f (W.gb k f (List.ofFn r)).1 (List.ofFn r')
        (W.validGC_gb k f (List.ofFn r) List.length_ofFn) List.length_ofFn
      have hlen2 := W.labels_length_gb k f (List.ofFn r) List.length_ofFn
      have hgb : (W.gb k f (List.ofFn (BitString.ofList (W.coinLen k f)
          (rc.explainGb k f (List.ofFn r) (List.ofFn r'))))).2 =
          (W.gb k f (rc.explainGb k f (List.ofFn r) (List.ofFn r'))).2 :=
        congrArg Prod.snd (congrArg (W.gb k f) he)
      have h1 := getElem_eq_of_list_eq hgb i.val
        (by rw [W.labels_length_gb k f _ List.length_ofFn]; exact i.isLt)
        (by rw [hlen1]; exact i.isLt)
      have h2 := getElem_eq_of_list_eq hlab i.val
        (by rw [hlen1]; exact i.isLt)
        (by simp [permEncodingWords, hlenq, hlen2])
      simp only [permEncodingWords, List.getElem_map, List.getElem_zip] at h2
      dsimp only [toFinite, RerandomizableGarbling.rerandGarbled,
        RerandomizableGarbling.permEncoding]
      first | exact congrArg Prod.fst (h1.trans h2) | exact congrArg Prod.snd (h1.trans h2)
  rerand_explainRerand _ r r₁ r₂ := by
    have he := BitString.ofFn_ofList
      (rc.explainRerand_length k f (List.ofFn r₁) (List.ofFn r₂)
        List.length_ofFn List.length_ofFn)
    refine RerandomizableGarbling.Rerandomized.ext (Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
    · dsimp only [toFinite, RerandomizableGarbling.rerandTwice]
      rw [he, rc.rerand_explainRerand_circuit k f (List.ofFn r) (List.ofFn r₁) (List.ofFn r₂)
        List.length_ofFn List.length_ofFn List.length_ofFn]
    · have hperm := rc.rerand_explainRerand_perm k f (List.ofFn r) (List.ofFn r₁) (List.ofFn r₂)
        List.length_ofFn List.length_ofFn List.length_ofFn
      have hl0 : (W.rerand k (W.gb k f (List.ofFn r)).1
          (rc.explainRerand k f (List.ofFn r₁) (List.ofFn r₂))).2.length = W.inLen f :=
        W.perm_length_rerand k f _ _ (W.validGC_gb k f (List.ofFn r) List.length_ofFn)
          (rc.explainRerand_length k f (List.ofFn r₁) (List.ofFn r₂)
            List.length_ofFn List.length_ofFn)
      have hl1 : (W.rerand k (W.gb k f (List.ofFn r)).1 (List.ofFn r₁)).2.length = W.inLen f :=
        W.perm_length_rerand k f _ _ (W.validGC_gb k f (List.ofFn r) List.length_ofFn)
          List.length_ofFn
      have hl2 : (W.rerand k (W.rerand k (W.gb k f (List.ofFn r)).1 (List.ofFn r₁)).1
          (List.ofFn r₂)).2.length = W.inLen f :=
        W.perm_length_rerand k f _ _ (W.validGC_rerand k f _ _
          (W.validGC_gb k f (List.ofFn r) List.length_ofFn) List.length_ofFn) List.length_ofFn
      have hrer : (W.rerand k (W.gb k f (List.ofFn r)).1 (List.ofFn (BitString.ofList
          (W.rerandCoinLen k f) (rc.explainRerand k f (List.ofFn r₁) (List.ofFn r₂))))).2 =
          (W.rerand k (W.gb k f (List.ofFn r)).1
            (rc.explainRerand k f (List.ofFn r₁) (List.ofFn r₂))).2 :=
        congrArg Prod.snd (congrArg (W.rerand k (W.gb k f (List.ofFn r)).1) he)
      have h1 := getElem_eq_of_list_eq hrer i.val
        (by rw [W.perm_length_rerand k f _ _ (W.validGC_gb k f (List.ofFn r) List.length_ofFn)
          List.length_ofFn]; exact i.isLt)
        (by rw [hl0]; exact i.isLt)
      have h2 := getElem_eq_of_list_eq hperm i.val
        (by rw [hl0]; exact i.isLt) (by simp [hl1, hl2])
      simp only [List.getElem_map, List.getElem_zip] at h2
      dsimp only [toFinite, RerandomizableGarbling.rerandTwice]
      exact h1.trans h2

private theorem bitString_bijective_of_inj {n : ℕ} (g : List Bool → List Bool)
    (hlen : ∀ w, w.length = n → (g w).length = n)
    (hinj : ∀ w₁ w₂, w₁.length = n → w₂.length = n → g w₁ = g w₂ → w₁ = w₂) :
    Function.Bijective (fun r : BitString n => BitString.ofList n (g (List.ofFn r))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h => ?_, rfl⟩
  have hof := congrArg List.ofFn h
  rw [BitString.ofFn_ofList (hlen _ List.length_ofFn),
    BitString.ofFn_ofList (hlen _ List.length_ofFn)] at hof
  exact List.ofFn_injective (hinj _ _ List.length_ofFn List.length_ofFn hof)

/-- Project word-level inverse data `hinv` onto the finite slice `W.toFinite k f`. -/
noncomputable def toFiniteInvertible {rc : W.RandomnessComposition}
    (hinv : W.WordInvertible rc) (k : ℕ) (f : Fn) : (W.toFiniteRC rc k f).Invertible where
  unexplainGb r r' :=
    BitString.ofList (W.coinLen k f) (hinv.unexplainGb k f (List.ofFn r) (List.ofFn r'))
  unexplainGb_explainGb r r' := by
    dsimp only [toFiniteRC, toFinite] at r r' ⊢
    rw [BitString.ofFn_ofList (rc.explainGb_length k f (List.ofFn r) (List.ofFn r')
        List.length_ofFn List.length_ofFn),
      hinv.unexplainGb_explainGb k f (List.ofFn r) (List.ofFn r') List.length_ofFn List.length_ofFn,
      BitString.ofList_ofFn]
  explainGb_unexplainGb r r' := by
    dsimp only [toFiniteRC, toFinite] at r r' ⊢
    rw [BitString.ofFn_ofList (hinv.unexplainGb_length k f (List.ofFn r) (List.ofFn r')
        List.length_ofFn List.length_ofFn),
      hinv.explainGb_unexplainGb k f (List.ofFn r) (List.ofFn r') List.length_ofFn List.length_ofFn,
      BitString.ofList_ofFn]
  explainRerand_bijective r₂ :=
    bitString_bijective_of_inj (fun r₁ => rc.explainRerand k f r₁ (List.ofFn r₂))
      (fun r₁ hr₁ => rc.explainRerand_length k f r₁ (List.ofFn r₂) hr₁ List.length_ofFn)
      (fun r₁ r₁' hr₁ hr₁' => hinv.explainRerand_inj k f r₁ r₁' (List.ofFn r₂)
        hr₁ hr₁' List.length_ofFn)
  invRerand :=
    Equiv.ofBijective
      (fun r' => BitString.ofList (W.rerandCoinLen k f) (hinv.invRerand k f (List.ofFn r')))
      (bitString_bijective_of_inj (hinv.invRerand k f)
        (hinv.invRerand_length k f) (hinv.invRerand_inj k f))
  rerand_invRerand gc r' := by
    apply Subtype.ext
    dsimp only [toFinite] at gc r' ⊢
    change (W.rerand k (W.rerand k gc.val (List.ofFn r')).1
      (List.ofFn (BitString.ofList (W.rerandCoinLen k f)
        (hinv.invRerand k f (List.ofFn r'))))).1 = gc.val
    rw [BitString.ofFn_ofList (hinv.invRerand_length k f (List.ofFn r') List.length_ofFn)]
    exact hinv.rerand_invRerand k f gc.val (List.ofFn r') gc.property List.length_ofFn
  act_invRerand gc r' i L := by
    apply Subtype.ext
    dsimp only [toFinite] at gc r' L ⊢
    have hinvLen := hinv.invRerand_length k f (List.ofFn r') List.length_ofFn
    have hc₂ :
        List.ofFn ((Equiv.ofBijective
          (fun x : BitString (W.rerandCoinLen k f) =>
            BitString.ofList (W.rerandCoinLen k f) (hinv.invRerand k f (List.ofFn x)))
          (bitString_bijective_of_inj (hinv.invRerand k f)
            (hinv.invRerand_length k f) (hinv.invRerand_inj k f))) r') =
          hinv.invRerand k f (List.ofFn r') :=
      BitString.ofFn_ofList hinvLen
    have hq₂ := congrArg (fun c => (W.rerand k (W.rerand k gc.val (List.ofFn r')).1 c).2) hc₂
    have hgc₁ := W.validGC_rerand k f gc.val (List.ofFn r') gc.property List.length_ofFn
    have hlen₂' := W.perm_length_rerand k f (W.rerand k gc.val (List.ofFn r')).1
      (hinv.invRerand k f (List.ofFn r')) hgc₁ hinvLen
    have hperm₂ := getElem_eq_of_list_eq hq₂ i.val
      (by rw [W.perm_length_rerand k f _ _ hgc₁ List.length_ofFn]; exact i.isLt)
      (by rw [hlen₂']; exact i.isLt)
    have hbase := hinv.act_invRerand k f gc.val (List.ofFn r') i L.val
      gc.property List.length_ofFn L.property
    dsimp only at hbase
    exact (congrArg (fun π => W.act k π _) hperm₂).trans hbase

/-- Under randomness composition `rc`, word-level correctness implies rerandomization correctness
via `RerandomizableGarbling.rerandCorrect_of_correct`. -/
theorem rerandCorrect_of_correct (rc : W.RandomnessComposition) (hc : W.Correct) :
    W.RerandCorrect := by
  intro k f x r r' hx hr hr'
  let xFin : Fin (W.inLen f) → Bool := BitString.ofList (W.inLen f) x
  let rFin : BitString (W.coinLen k f) := BitString.ofList (W.coinLen k f) r
  let r'Fin : BitString (W.rerandCoinLen k f) := BitString.ofList (W.rerandCoinLen k f) r'
  have hrc := RerandomizableGarbling.rerandCorrect_of_correct (W.toFiniteRC rc k f)
    (W.toFinite_correct hc k f) () xFin rFin r'Fin
  dsimp only [RerandomizableGarbling.evalGarbled, RerandomizableGarbling.rerandGarbled,
    RerandomizableGarbling.encode, RerandomizableGarbling.permEncoding, toFinite] at hrc
  have hrFin : List.ofFn rFin = r := BitString.ofFn_ofList hr
  have hr'Fin : List.ofFn r'Fin = r' := BitString.ofFn_ofList hr'
  have hxFin : List.ofFn xFin = x := BitString.ofFn_ofList hx
  have hlenl := W.labels_length_gb k f r hr
  have hlenp := W.perm_length_rerand k f (W.gb k f r).1 r' (W.validGC_gb k f r hr) hr'
  have hpe := W.permEncodingWords_eq_ofFn k (W.inLen f) (W.rerand k (W.gb k f r).1 r').2
    (W.gb k f r).2 hlenp hlenl
  have hlenpe : (W.permEncodingWords k (W.rerand k (W.gb k f r).1 r').2 (W.gb k f r).2).length =
      W.inLen f := by
    simp [permEncodingWords, hlenp, hlenl]
  have henc := encodeWords_ofFn_labels _ hlenpe xFin
  simp only [hrFin, hr'Fin, hxFin, apply_ite Subtype.val] at hrc henc ⊢
  rw [henc]
  convert hrc using 2
  simp [hpe]

/-! ### Word experiments -/

/-- The word-level rerandomization-privacy view sampler at parameter `k` and query `q`.
`b = true` yields the real rerandomized view; `b = false` yields the ideal view with independent
coins `r` and fresh garbling coins `s`. -/
@[expose] noncomputable def rerandWordView (k : ℕ) (q : Query Fn) (b : Bool) :
    ProbComp WordRerandView := do
  if b then
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let r' ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let g := W.gb k q.fn r
    let qr := W.rerand k g.1 r'
    return {
      coins := r
      circuit := qr.1
      input := W.permInputWords k qr.2 (encodeWords g.2 q.input) }
  else
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let s ← BitString.sampleList (W.coinLen k q.fn)
    let g := W.gb k q.fn s
    return { coins := r, circuit := g.1, input := encodeWords g.2 q.input }

/-- The word-level explainable-garbling view sampler at parameter `k` and query `q`. -/
@[expose] noncomputable def explainGbWordView (rc : W.RandomnessComposition) (k : ℕ)
    (q : Query Fn) (b : Bool) : ProbComp WordExplainGbView := do
  if b then
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let r' ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let g := W.gb k q.fn r
    return {
      input := encodeWords g.2 q.input
      base := g.1
      candidate := (W.rerand k g.1 r').1
      coins := rc.explainGb k q.fn r r' }
  else
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let s ← BitString.sampleList (W.coinLen k q.fn)
    let g := W.gb k q.fn r
    return {
      input := encodeWords g.2 q.input
      base := g.1
      candidate := (W.gb k q.fn s).1
      coins := s }

/-- The word-level explainable-rerandomization view sampler at parameter `k` and query `q`. -/
@[expose] noncomputable def explainRerandWordView (rc : W.RandomnessComposition) (k : ℕ)
    (q : Query Fn) (b : Bool) : ProbComp WordExplainRerandView := do
  if b then
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let r₁ ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let r₂ ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let g := W.gb k q.fn r
    let qr := W.rerand k g.1 r₁
    return {
      base := g.1
      input := W.permInputWords k qr.2 (encodeWords g.2 q.input)
      rerandomized := qr.1
      candidate := (W.rerand k qr.1 r₂).1
      coins := rc.explainRerand k q.fn r₁ r₂ }
  else
    let r ← BitString.sampleList (W.coinLen k q.fn)
    let r₁ ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let s ← BitString.sampleList (W.rerandCoinLen k q.fn)
    let g := W.gb k q.fn r
    let qr := W.rerand k g.1 r₁
    return {
      base := g.1
      input := W.permInputWords k qr.2 (encodeWords g.2 q.input)
      rerandomized := qr.1
      candidate := (W.rerand k g.1 s).1
      coins := s }

/-- The word-level two-stage rerandomization-privacy experiment. -/
@[expose] noncomputable def rerandWordExperiment (k : ℕ)
    (A : TwoStage Unit (Query Fn) (Option WordRerandView) Bool σ) (b : Bool) : Experiment := do
  let (q, st) ← A.choose ()
  if q.input.length = W.inLen q.fn then
    let view ← W.rerandWordView k q b
    A.guess st (some view)
  else
    A.guess st none

/-- The word-level two-stage explainable-garbling experiment. -/
@[expose] noncomputable def explainGbWordExperiment (rc : W.RandomnessComposition) (k : ℕ)
    (A : TwoStage Unit (Query Fn) (Option WordExplainGbView) Bool σ) (b : Bool) : Experiment := do
  let (q, st) ← A.choose ()
  if q.input.length = W.inLen q.fn then
    let view ← W.explainGbWordView rc k q b
    A.guess st (some view)
  else
    A.guess st none

/-- The word-level two-stage explainable-rerandomization experiment. -/
@[expose] noncomputable def explainRerandWordExperiment (rc : W.RandomnessComposition) (k : ℕ)
    (A : TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) (b : Bool) :
    Experiment := do
  let (q, st) ← A.choose ()
  if q.input.length = W.inLen q.fn then
    let view ← W.explainRerandWordView rc k q b
    A.guess st (some view)
  else
    A.guess st none

/-! ### Uniform strict-PPT word reductions -/

/-- Word-level reduction from explainable garbling to rerandomization privacy, mirroring
`RerandomizableGarbling.explainGbReduction`. -/
@[expose] noncomputable def explainGbReductionWord
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainGbView) Bool σ) :
    ℕ → TwoStage Unit (Query Fn) (Option WordRerandView) Bool (RerandReductionState Fn σ) :=
  fun k =>
    { choose := fun _ => do
        let (q, st) ← (D k).choose ()
        pure (q, ⟨st, q⟩)
      guess := fun s optView =>
        optView.elim ((D k).guess s.state none) fun v =>
          (D k).guess s.state (some {
            input := v.input
            base := v.circuit
            candidate := (W.gb k s.query.fn v.coins).1
            coins := v.coins }) }

/-- First word-level reduction from explainable rerandomization to rerandomization privacy,
mirroring `RerandomizableGarbling.explainRerandReductionLeft`. -/
@[expose] noncomputable def explainRerandReductionLeftWord
    (unexplainGb : ℕ → Fn → List Bool → List Bool → List Bool)
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) :
    ℕ → TwoStage Unit (Query Fn) (Option WordRerandView) Bool (RerandReductionState Fn σ) :=
  fun k =>
    { choose := fun _ => do
        let (q, st) ← (D k).choose ()
        pure (q, ⟨st, q⟩)
      guess := fun s optView =>
        optView.elim ((D k).guess s.state none) fun v => do
          let coins ← BitString.sampleList (W.rerandCoinLen k s.query.fn)
          let base := (W.gb k s.query.fn (unexplainGb k s.query.fn v.coins coins)).1
          (D k).guess s.state (some {
            base := base
            input := v.input
            rerandomized := v.circuit
            candidate := (W.rerand k base coins).1
            coins := coins }) }

/-- Second word-level reduction from explainable rerandomization to rerandomization privacy,
mirroring `RerandomizableGarbling.explainRerandReductionRight`. -/
@[expose] noncomputable def explainRerandReductionRightWord
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) :
    ℕ → TwoStage Unit (Query Fn) (Option WordRerandView) Bool (RerandReductionState Fn σ) :=
  fun k =>
    { choose := fun _ => do
        let (q, st) ← (D k).choose ()
        pure (q, ⟨st, q⟩)
      guess := fun s optView =>
        optView.elim ((D k).guess s.state none) fun v => do
          let coins ← BitString.sampleList (W.rerandCoinLen k s.query.fn)
          let base := (W.gb k s.query.fn v.coins).1
          (D k).guess s.state (some {
            base := base
            input := v.input
            rerandomized := v.circuit
            candidate := (W.rerand k base coins).1
            coins := coins }) }

/-! ### Uniform strict-PPT certificates -/

private theorem isPPTOn_choose_reduction {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    {V : Type} {encV : V ↪ List Bool}
    {D : ℕ → TwoStage Unit (Query Fn) (Option V) Bool σ}
    (hD : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encV) encBool encσ D) :
    IsPPTOn (encProd encUnary encUnit)
      (encProd (encQuery Fn encFn) (encRerandReductionState Fn σ encFn encσ))
      (fun p : ℕ × Unit => do
        let (q, st) ← (D p.1).choose p.2
        pure (q, ⟨st, q⟩)) := by
  have := hD.choose
  ppt

/-- **PPT certificate for `explainGbReductionWord`.** When `W` is efficient and `D` is uniform
strict two-stage PPT, `W.explainGbReductionWord D` is uniform strict two-stage PPT. -/
theorem isPPT_explainGbReductionWord {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    {D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainGbView) Bool σ}
    (heff : W.IsEfficient encFn)
    (hD : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordExplainGbView)
      encBool encσ D) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordRerandView)
      encBool (encRerandReductionState Fn σ encFn encσ) (W.explainGbReductionWord D) where
  choose := isPPTOn_choose_reduction hD
  guess := by
    let EIn := encProd encUnary (encProd (encRerandReductionState Fn σ encFn encσ)
      (encSilentOption encWordRerandView))
    have hOpt : ComputableInPolyTime
        (fun x : ℕ × RerandReductionState Fn σ × Option WordRerandView => x.2.2)
        EIn (encSilentOption encWordRerandView) := by
      fun_prop
    have hDguess := hD.guess
    have hNone : IsPPTOn EIn encBool (fun x => (D x.1).guess x.2.1.state none) := by
      ppt
    have hgb := heff.gb
    let onSome : ℕ × RerandReductionState Fn σ × Option WordRerandView →
        WordRerandView → ProbComp Bool := fun x v =>
      (D x.1).guess x.2.1.state (some {
        input := v.input
        base := v.circuit
        candidate := (W.gb x.1 x.2.1.query.fn v.coins).1
        coins := v.coins })
    have hSome : IsPPTOn (encProd EIn encWordRerandView) encBool
        (fun p => onSome p.1 p.2) := by
      dsimp only [onSome]
      ppt
    refine (IsPPTOn.optionElim hOpt hNone hSome).congr fun x => ?_
    rcases x with ⟨_, _, _ | _⟩ <;> rfl

private theorem isPPTOn_guess_explainRerandReduction
    {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    {D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ}
    (heff : W.IsEfficient encFn)
    (hD : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordExplainRerandView)
      encBool encσ D)
    {mkCoins : ℕ → Fn → List Bool → List Bool → List Bool}
    (hmk : ComputableInPolyTime
      (fun p : ℕ × Fn × List Bool × List Bool => mkCoins p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encFn (encProd encBits encBits))) encBits) :
    IsPPTOn
      (encProd encUnary
        (encProd (encRerandReductionState Fn σ encFn encσ) (encSilentOption encWordRerandView)))
      encBool
      (fun x =>
        x.2.2.elim ((D x.1).guess x.2.1.state none) fun v => do
          let coins ← BitString.sampleList (W.rerandCoinLen x.1 x.2.1.query.fn)
          let base := (W.gb x.1 x.2.1.query.fn (mkCoins x.1 x.2.1.query.fn v.coins coins)).1
          (D x.1).guess x.2.1.state (some {
            base := base
            input := v.input
            rerandomized := v.circuit
            candidate := (W.rerand x.1 base coins).1
            coins := coins })) := by
  let EIn := encProd encUnary (encProd (encRerandReductionState Fn σ encFn encσ)
    (encSilentOption encWordRerandView))
  have hOpt : ComputableInPolyTime
      (fun x : ℕ × RerandReductionState Fn σ × Option WordRerandView => x.2.2)
      EIn (encSilentOption encWordRerandView) := by
    fun_prop
  have hDguess := hD.guess
  have hNone : IsPPTOn EIn encBool (fun x => (D x.1).guess x.2.1.state none) := by
    ppt
  have hrc := heff.rerandCoinLen
  have hgb := heff.gb
  have hrer := heff.rerand
  let onSome : ℕ × RerandReductionState Fn σ × Option WordRerandView →
      WordRerandView → ProbComp Bool := fun x v => do
    let coins ← BitString.sampleList (W.rerandCoinLen x.1 x.2.1.query.fn)
    let base := (W.gb x.1 x.2.1.query.fn (mkCoins x.1 x.2.1.query.fn v.coins coins)).1
    (D x.1).guess x.2.1.state (some {
      base := base
      input := v.input
      rerandomized := v.circuit
      candidate := (W.rerand x.1 base coins).1
      coins := coins })
  have hSome : IsPPTOn (encProd EIn encWordRerandView) encBool
      (fun p => onSome p.1 p.2) := by
    dsimp only [onSome]
    ppt
  refine (IsPPTOn.optionElim hOpt hNone hSome).congr fun x => ?_
  rcases x with ⟨_, _, _ | _⟩ <;> rfl

/-- **PPT certificate for `explainRerandReductionLeftWord`.** When `W` is efficient,
`unexplainGb` is polynomial-time computable, and `D` is uniform strict two-stage PPT,
`W.explainRerandReductionLeftWord unexplainGb D` is uniform strict two-stage PPT. -/
theorem isPPT_explainRerandReductionLeftWord {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    {unexplainGb : ℕ → Fn → List Bool → List Bool → List Bool}
    {D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ}
    (heff : W.IsEfficient encFn)
    (hunexplain : ComputableInPolyTime
      (fun p : ℕ × Fn × List Bool × List Bool => unexplainGb p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encFn (encProd encBits encBits))) encBits)
    (hD : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordExplainRerandView)
      encBool encσ D) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordRerandView)
      encBool (encRerandReductionState Fn σ encFn encσ)
      (W.explainRerandReductionLeftWord unexplainGb D) where
  choose := isPPTOn_choose_reduction hD
  guess := isPPTOn_guess_explainRerandReduction W heff hD hunexplain

/-- **PPT certificate for `explainRerandReductionRightWord`.** When `W` is efficient and `D` is
uniform strict two-stage PPT, `W.explainRerandReductionRightWord D` is uniform strict two-stage
PPT. -/
theorem isPPT_explainRerandReductionRightWord {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    {D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ}
    (heff : W.IsEfficient encFn)
    (hD : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordExplainRerandView)
      encBool encσ D) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordRerandView)
      encBool (encRerandReductionState Fn σ encFn encσ)
      (W.explainRerandReductionRightWord D) where
  choose := isPPTOn_choose_reduction hD
  guess := isPPTOn_guess_explainRerandReduction W heff hD
    (mkCoins := fun _ _ c' _ => c') (by fun_prop)

/-! ### Bridges to `RerandomizableGarbling` -/

/-- Project a finite `RerandView` onto a `WordRerandView`. -/
@[expose] def toWordRerandView {k : ℕ} {f : Fn} (v : (W.toFinite k f).RerandView) :
    WordRerandView :=
  { coins := List.ofFn v.coins
    circuit := v.circuit.val
    input := List.ofFn fun i => (v.input i).val }

/-- Project a finite `ExplainGbView` onto a `WordExplainGbView`. -/
@[expose] def toWordExplainGbView {k : ℕ} {f : Fn} (v : (W.toFinite k f).ExplainGbView) :
    WordExplainGbView :=
  { input := List.ofFn fun i => (v.input i).val
    base := v.base.val
    candidate := v.candidate.val
    coins := List.ofFn v.coins }

/-- Project a finite `ExplainRerandView` onto a `WordExplainRerandView`. -/
@[expose] def toWordExplainRerandView {k : ℕ} {f : Fn} (v : (W.toFinite k f).ExplainRerandView) :
    WordExplainRerandView :=
  { base := v.base.val
    input := List.ofFn fun i => (v.input i).val
    rerandomized := v.rerandomized.val
    candidate := v.candidate.val
    coins := List.ofFn v.coins }

private theorem encodeWords_ofFn_val_ite {m : ℕ} (labs : List (List Bool × List Bool))
    (hl : labs.length = m) (x : List Bool) (hx : x.length = m) (P : List Bool → Prop)
    (h1 : ∀ i : Fin m, P (labs[i.val]'(by rw [hl]; exact i.isLt)).1)
    (h2 : ∀ i : Fin m, P (labs[i.val]'(by rw [hl]; exact i.isLt)).2) :
    encodeWords labs x =
      List.ofFn fun i : Fin m =>
        (if BitString.ofList m x i = true then
          (⟨(labs[i.val]'(by rw [hl]; exact i.isLt)).2, h2 i⟩ : { w // P w })
        else
          (⟨(labs[i.val]'(by rw [hl]; exact i.isLt)).1, h1 i⟩ : { w // P w })).val := by
  have henc := encodeWords_ofFn_labels labs hl (BitString.ofList m x)
  rw [BitString.ofFn_ofList hx] at henc
  rw [henc]
  refine congrArg List.ofFn (funext fun i => ?_)
  split_ifs <;> rfl

private theorem permInputWords_encodeWords_ofFn_val_ite (k : ℕ) (f : Fn)
    (r : BitString (W.coinLen k f)) (r' : BitString (W.rerandCoinLen k f))
    (x : List Bool) (hx : x.length = W.inLen f) :
    W.permInputWords k (W.rerand k (W.gb k f (List.ofFn r)).1 (List.ofFn r')).2
        (encodeWords (W.gb k f (List.ofFn r)).2 x) =
      List.ofFn fun i : Fin (W.inLen f) =>
        W.act k ((W.rerand k (W.gb k f (List.ofFn r)).1 (List.ofFn r')).2[i.val]'(by
          rw [W.perm_length_rerand k f _ _ (W.validGC_gb k f (List.ofFn r) List.length_ofFn)
            List.length_ofFn]; exact i.isLt))
          (if BitString.ofList (W.inLen f) x i = true then
            (⟨((W.gb k f (List.ofFn r)).2[i.val]'(by
              rw [W.labels_length_gb k f (List.ofFn r) List.length_ofFn]; exact i.isLt)).2,
              (W.validLabel_gb k f (List.ofFn r) List.length_ofFn _
                (List.getElem_mem _)).2⟩ : { w // W.ValidLabel k f w })
          else
            (⟨((W.gb k f (List.ofFn r)).2[i.val]'(by
              rw [W.labels_length_gb k f (List.ofFn r) List.length_ofFn]; exact i.isLt)).1,
              (W.validLabel_gb k f (List.ofFn r) List.length_ofFn _
                (List.getElem_mem _)).1⟩ : { w // W.ValidLabel k f w })).val := by
  have hl := W.labels_length_gb k f (List.ofFn r) List.length_ofFn
  have hp := W.perm_length_rerand k f (W.gb k f (List.ofFn r)).1 (List.ofFn r')
    (W.validGC_gb k f (List.ofFn r) List.length_ofFn) List.length_ofFn
  rw [encodeWords_ofFn_val_ite _ hl x hx (W.ValidLabel k f)
    (fun i => (W.validLabel_gb k f (List.ofFn r) List.length_ofFn _ (List.getElem_mem _)).1)
    (fun i => (W.validLabel_gb k f (List.ofFn r) List.length_ofFn _ (List.getElem_mem _)).2),
    W.permInputWords_eq_ofFn k (W.inLen f) _ _ hp List.length_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [List.getElem_ofFn]

private theorem rerandWordView_eq_map (k : ℕ) (q : Query Fn) (hx : q.input.length = W.inLen q.fn)
    (b : Bool) :
    ProbComp.eval (W.rerandWordView k q b) =
      (ProbComp.eval (if b then
          (W.toFinite k q.fn).rerandRealView () (BitString.ofList (W.inLen q.fn) q.input)
        else
          (W.toFinite k q.fn).rerandIdealView () (BitString.ofList (W.inLen q.fn) q.input))).map
        (W.toWordRerandView) := by
  cases b with
  | true =>
    dsimp only [rerandWordView, RerandomizableGarbling.rerandRealView]
    simp only [↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      ProbComp.eval_uniform, BitString.uniformList, PMF.bind_map]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    dsimp only [toWordRerandView, RerandomizableGarbling.permInput,
      RerandomizableGarbling.encode, toFinite]
    refine congrArg _ (funext fun r => congrArg _ (funext fun r' => congrArg PMF.pure ?_))
    exact WordRerandView.ext rfl rfl
      (W.permInputWords_encodeWords_ofFn_val_ite k q.fn r r' q.input hx)
  | false =>
    dsimp only [rerandWordView, RerandomizableGarbling.rerandIdealView]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, ProbComp.eval_uniform, BitString.uniformList, PMF.bind_map]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    dsimp only [toWordRerandView, RerandomizableGarbling.encode, toFinite]
    refine congrArg _ (funext fun r => congrArg _ (funext fun s => congrArg PMF.pure ?_))
    exact WordRerandView.ext rfl rfl (encodeWords_ofFn_val_ite _
      (W.labels_length_gb k q.fn (List.ofFn s) List.length_ofFn) q.input hx (W.ValidLabel k q.fn)
      (fun i => (W.validLabel_gb k q.fn (List.ofFn s) List.length_ofFn _ (List.getElem_mem _)).1)
      (fun i => (W.validLabel_gb k q.fn (List.ofFn s) List.length_ofFn _ (List.getElem_mem _)).2))

private theorem explainGbWordView_eq_map (rc : W.RandomnessComposition) (k : ℕ) (q : Query Fn)
    (hx : q.input.length = W.inLen q.fn) (b : Bool) :
    ProbComp.eval (W.explainGbWordView rc k q b) =
      (ProbComp.eval (if b then
          (W.toFinite k q.fn).explainGbRealView (W.toFiniteRC rc k q.fn) ()
            (BitString.ofList (W.inLen q.fn) q.input)
        else
          (W.toFinite k q.fn).explainGbIdealView ()
            (BitString.ofList (W.inLen q.fn) q.input))).map
        (W.toWordExplainGbView) := by
  cases b with
  | true =>
    dsimp only [explainGbWordView, RerandomizableGarbling.explainGbRealView,
      RerandomizableGarbling.explainGbFixedRealView]
    simp only [↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      ProbComp.eval_uniform, BitString.uniformList, PMF.bind_map]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    dsimp only [toWordExplainGbView, RerandomizableGarbling.encode, toFinite, toFiniteRC]
    refine congrArg _ (funext fun r => congrArg _ (funext fun r' => congrArg PMF.pure ?_))
    have hec := BitString.ofFn_ofList (rc.explainGb_length k q.fn (List.ofFn r) (List.ofFn r')
      List.length_ofFn List.length_ofFn)
    exact WordExplainGbView.ext (encodeWords_ofFn_val_ite _
      (W.labels_length_gb k q.fn (List.ofFn r) List.length_ofFn) q.input hx (W.ValidLabel k q.fn)
      (fun i => (W.validLabel_gb k q.fn (List.ofFn r) List.length_ofFn _ (List.getElem_mem _)).1)
      (fun i => (W.validLabel_gb k q.fn (List.ofFn r) List.length_ofFn _ (List.getElem_mem _)).2))
      rfl rfl hec.symm
  | false =>
    dsimp only [explainGbWordView, RerandomizableGarbling.explainGbIdealView,
      RerandomizableGarbling.explainGbFixedIdealView]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, ProbComp.eval_uniform, BitString.uniformList, PMF.bind_map]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    dsimp only [toWordExplainGbView, RerandomizableGarbling.encode, toFinite]
    refine congrArg _ (funext fun r => congrArg _ (funext fun s => congrArg PMF.pure ?_))
    exact WordExplainGbView.ext (encodeWords_ofFn_val_ite _
      (W.labels_length_gb k q.fn (List.ofFn r) List.length_ofFn) q.input hx (W.ValidLabel k q.fn)
      (fun i => (W.validLabel_gb k q.fn (List.ofFn r) List.length_ofFn _ (List.getElem_mem _)).1)
      (fun i => (W.validLabel_gb k q.fn (List.ofFn r) List.length_ofFn _ (List.getElem_mem _)).2))
      rfl rfl rfl

private theorem explainRerandWordView_eq_map (rc : W.RandomnessComposition) (k : ℕ) (q : Query Fn)
    (hx : q.input.length = W.inLen q.fn) (b : Bool) :
    ProbComp.eval (W.explainRerandWordView rc k q b) =
      (ProbComp.eval (if b then
          (W.toFinite k q.fn).explainRerandRealView (W.toFiniteRC rc k q.fn) ()
            (BitString.ofList (W.inLen q.fn) q.input)
        else
          (W.toFinite k q.fn).explainRerandIdealView ()
            (BitString.ofList (W.inLen q.fn) q.input))).map
        (W.toWordExplainRerandView) := by
  cases b with
  | true =>
    dsimp only [explainRerandWordView, RerandomizableGarbling.explainRerandRealView,
      RerandomizableGarbling.explainRerandFixedRealView]
    simp only [↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      ProbComp.eval_uniform, BitString.uniformList, PMF.bind_map]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    dsimp only [toWordExplainRerandView, RerandomizableGarbling.permInput,
      RerandomizableGarbling.encode, toFinite, toFiniteRC]
    refine congrArg _ (funext fun r => congrArg _ (funext fun r₁ =>
      congrArg _ (funext fun r₂ => congrArg PMF.pure ?_)))
    have hec := BitString.ofFn_ofList (rc.explainRerand_length k q.fn (List.ofFn r₁) (List.ofFn r₂)
      List.length_ofFn List.length_ofFn)
    exact WordExplainRerandView.ext rfl
      (W.permInputWords_encodeWords_ofFn_val_ite k q.fn r r₁ q.input hx) rfl rfl hec.symm
  | false =>
    dsimp only [explainRerandWordView, RerandomizableGarbling.explainRerandIdealView,
      RerandomizableGarbling.explainRerandFixedIdealView]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, ProbComp.eval_uniform, BitString.uniformList, PMF.bind_map]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    dsimp only [toWordExplainRerandView, RerandomizableGarbling.permInput,
      RerandomizableGarbling.encode, toFinite]
    refine congrArg _ (funext fun r => congrArg _ (funext fun r₁ =>
      congrArg _ (funext fun s => congrArg PMF.pure ?_)))
    exact WordExplainRerandView.ext rfl
      (W.permInputWords_encodeWords_ofFn_val_ite k q.fn r r₁ q.input hx) rfl rfl rfl

/-- Equality bridging `explainGbReductionWord` to `RerandomizableGarbling.explainGbReduction`
across both the real (`b = true`) and ideal (`b = false`) rerandomization-privacy experiments. -/
theorem eval_rerandWordExperiment_explainGbReductionWord
    (k : ℕ) (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainGbView) Bool σ) (b : Bool) :
    ProbComp.eval (W.rerandWordExperiment k (W.explainGbReductionWord D k) b) =
      (ProbComp.eval ((D k).choose ())).bind fun p =>
        if p.1.input.length = W.inLen p.1.fn then
          let G := W.toFinite k p.1.fn
          let x := BitString.ofList (W.inLen p.1.fn) p.1.input
          let D' := fun view => (D k).guess p.2 (some (W.toWordExplainGbView view))
          if b then ProbComp.eval (G.rerandRealExperiment () x (G.explainGbReduction () D'))
          else ProbComp.eval (G.rerandIdealExperiment () x (G.explainGbReduction () D'))
        else ProbComp.eval ((D k).guess p.2 none) := by
  simp only [rerandWordExperiment, explainGbReductionWord, ProbComp.eval_bind,
    bind_assoc, pure_bind, Option.elim]
  refine congrArg _ (funext fun p => ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hv
    · dsimp only [RerandomizableGarbling.rerandIdealExperiment,
        RerandomizableGarbling.explainGbReduction]
      simp only [ProbComp.eval_bind, W.rerandWordView_eq_map k p.1 hv false,
        Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
      rfl
    · rfl
  · simp only [↓reduceIte]
    split_ifs with hv
    · dsimp only [RerandomizableGarbling.rerandRealExperiment,
        RerandomizableGarbling.explainGbReduction]
      simp only [ProbComp.eval_bind, W.rerandWordView_eq_map k p.1 hv true,
        ↓reduceIte, PMF.bind_map]
      rfl
    · rfl

/-- Equality bridging `explainRerandReductionLeftWord` to
`RerandomizableGarbling.explainRerandReductionLeft` across both the real (`b = true`) and ideal
(`b = false`) rerandomization-privacy experiments. -/
theorem eval_rerandWordExperiment_explainRerandReductionLeftWord
    (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc) (k : ℕ)
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) (b : Bool) :
    ProbComp.eval
        (W.rerandWordExperiment k (W.explainRerandReductionLeftWord hinv.unexplainGb D k) b) =
      (ProbComp.eval ((D k).choose ())).bind fun p =>
        if p.1.input.length = W.inLen p.1.fn then
          let G := W.toFinite k p.1.fn
          let hinvF := W.toFiniteInvertible hinv k p.1.fn
          let x := BitString.ofList (W.inLen p.1.fn) p.1.input
          let D' := fun view => (D k).guess p.2 (some (W.toWordExplainRerandView view))
          if b then
            ProbComp.eval (G.rerandRealExperiment () x (G.explainRerandReductionLeft hinvF () D'))
          else
            ProbComp.eval (G.rerandIdealExperiment () x (G.explainRerandReductionLeft hinvF () D'))
        else ProbComp.eval ((D k).guess p.2 none) := by
  simp only [rerandWordExperiment, explainRerandReductionLeftWord, ProbComp.eval_bind,
    bind_assoc, pure_bind, Option.elim]
  refine congrArg _ (funext fun p => ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hv
    · simp only [ProbComp.eval_bind, W.rerandWordView_eq_map k p.1 hv false,
        Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def]
      dsimp only [RerandomizableGarbling.rerandIdealExperiment,
        RerandomizableGarbling.explainRerandReductionLeft, toWordRerandView,
        toWordExplainRerandView, toFinite, toFiniteInvertible]
      simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_uniform,
        BitString.uniformList, PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun v => congrArg _ (funext fun s => ?_))
      rw [BitString.ofFn_ofList (hinv.unexplainGb_length k p.1.fn (List.ofFn v.coins)
        (List.ofFn s) List.length_ofFn List.length_ofFn)]
    · rfl
  · simp only [↓reduceIte]
    split_ifs with hv
    · simp only [ProbComp.eval_bind, W.rerandWordView_eq_map k p.1 hv true,
        ↓reduceIte, PMF.bind_map, Function.comp_def]
      dsimp only [RerandomizableGarbling.rerandRealExperiment,
        RerandomizableGarbling.explainRerandReductionLeft, toWordRerandView,
        toWordExplainRerandView, toFinite, toFiniteInvertible]
      simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_uniform,
        BitString.uniformList, PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun v => congrArg _ (funext fun s => ?_))
      rw [BitString.ofFn_ofList (hinv.unexplainGb_length k p.1.fn (List.ofFn v.coins)
        (List.ofFn s) List.length_ofFn List.length_ofFn)]
    · rfl

/-- Equality bridging `explainRerandReductionRightWord` to
`RerandomizableGarbling.explainRerandReductionRight` across both the real (`b = true`) and ideal
(`b = false`) rerandomization-privacy experiments. -/
theorem eval_rerandWordExperiment_explainRerandReductionRightWord
    (k : ℕ) (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) (b : Bool) :
    ProbComp.eval (W.rerandWordExperiment k (W.explainRerandReductionRightWord D k) b) =
      (ProbComp.eval ((D k).choose ())).bind fun p =>
        if p.1.input.length = W.inLen p.1.fn then
          let G := W.toFinite k p.1.fn
          let x := BitString.ofList (W.inLen p.1.fn) p.1.input
          let D' := fun view => (D k).guess p.2 (some (W.toWordExplainRerandView view))
          if b then
            ProbComp.eval (G.rerandRealExperiment () x (G.explainRerandReductionRight () D'))
          else
            ProbComp.eval (G.rerandIdealExperiment () x (G.explainRerandReductionRight () D'))
        else ProbComp.eval ((D k).guess p.2 none) := by
  simp only [rerandWordExperiment, explainRerandReductionRightWord, ProbComp.eval_bind,
    bind_assoc, pure_bind, Option.elim]
  refine congrArg _ (funext fun p => ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hv
    · simp only [ProbComp.eval_bind, W.rerandWordView_eq_map k p.1 hv false,
        Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def]
      dsimp only [RerandomizableGarbling.rerandIdealExperiment,
        RerandomizableGarbling.explainRerandReductionRight, toWordRerandView,
        toWordExplainRerandView, toFinite]
      simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_uniform,
        BitString.uniformList, PMF.bind_map, Function.comp_def]
    · rfl
  · simp only [↓reduceIte]
    split_ifs with hv
    · simp only [ProbComp.eval_bind, W.rerandWordView_eq_map k p.1 hv true,
        ↓reduceIte, PMF.bind_map, Function.comp_def]
      dsimp only [RerandomizableGarbling.rerandRealExperiment,
        RerandomizableGarbling.explainRerandReductionRight, toWordRerandView,
        toWordExplainRerandView, toFinite]
      simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_uniform,
        BitString.uniformList, PMF.bind_map, Function.comp_def]
    · rfl

/-! ### Asymptotic explainability security from rerandomization privacy -/

private theorem eval_explainGbWordExperiment_eq_reduction
    (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc) (k : ℕ)
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainGbView) Bool σ) (b : Bool) :
    ProbComp.eval (W.explainGbWordExperiment rc k (D k) b) =
      ProbComp.eval (W.rerandWordExperiment k (W.explainGbReductionWord D k) b) := by
  rw [W.eval_rerandWordExperiment_explainGbReductionWord k D b]
  simp only [explainGbWordExperiment, ProbComp.eval_bind]
  refine congrArg _ (funext fun p => ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hv
    · simp only [ProbComp.eval_bind, W.explainGbWordView_eq_map rc k p.1 hv false,
        Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
      exact (ProbComp.eval_bind _ _).symm.trans
        (RerandomizableGarbling.eval_explainGbIdealExperiment ()
          (BitString.ofList (W.inLen p.1.fn) p.1.input)
          (fun view => (D k).guess p.2 (some (W.toWordExplainGbView view))))
    · rfl
  · simp only [↓reduceIte]
    split_ifs with hv
    · simp only [ProbComp.eval_bind, W.explainGbWordView_eq_map rc k p.1 hv true,
        ↓reduceIte, PMF.bind_map]
      exact (ProbComp.eval_bind _ _).symm.trans
        (RerandomizableGarbling.eval_explainGbRealExperiment (W.toFiniteRC rc k p.1.fn)
          (W.toFiniteInvertible hinv k p.1.fn) () (BitString.ofList (W.inLen p.1.fn) p.1.input)
          (fun view => (D k).guess p.2 (some (W.toWordExplainGbView view))))
    · rfl

private theorem eval_explainRerandWordExperiment_true_eq_left
    (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc)
    (hcomp : ∀ k f p q L, W.ValidPerm k f p → W.ValidPerm k f q → W.ValidLabel k f L →
      W.act k (W.comp k p q) L = W.act k q (W.act k p L))
    (k : ℕ) (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) :
    ProbComp.eval (W.explainRerandWordExperiment rc k (D k) true) =
      ProbComp.eval (W.rerandWordExperiment k
        (W.explainRerandReductionLeftWord hinv.unexplainGb D k) true) := by
  rw [W.eval_rerandWordExperiment_explainRerandReductionLeftWord rc hinv k D true]
  simp only [explainRerandWordExperiment, ProbComp.eval_bind, ↓reduceIte]
  refine congrArg _ (funext fun p => ?_)
  split_ifs with hv
  · simp only [ProbComp.eval_bind, W.explainRerandWordView_eq_map rc k p.1 hv true,
      ↓reduceIte, PMF.bind_map]
    exact (ProbComp.eval_bind _ _).symm.trans
      (RerandomizableGarbling.eval_explainRerandRealExperiment (W.toFiniteRC rc k p.1.fn)
        (W.toFiniteInvertible hinv k p.1.fn)
        (fun a b L =>
          Subtype.ext (hcomp k p.1.fn a.val b.val L.val a.property b.property L.property))
        () (BitString.ofList (W.inLen p.1.fn) p.1.input)
        (fun view => (D k).guess p.2 (some (W.toWordExplainRerandView view))))
  · rfl

private theorem eval_explainRerandWordExperiment_false_eq_right
    (rc : W.RandomnessComposition) (k : ℕ)
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) :
    ProbComp.eval (W.rerandWordExperiment k (W.explainRerandReductionRightWord D k) true) =
      ProbComp.eval (W.explainRerandWordExperiment rc k (D k) false) := by
  rw [W.eval_rerandWordExperiment_explainRerandReductionRightWord k D true]
  simp only [explainRerandWordExperiment, ProbComp.eval_bind, ↓reduceIte]
  refine congrArg _ (funext fun p => ?_)
  split_ifs with hv
  · simp only [ProbComp.eval_bind, W.explainRerandWordView_eq_map rc k p.1 hv false,
      Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
    exact (congrArg ProbComp.eval
      (RerandomizableGarbling.rerandRealExperiment_explainRerandReductionRight ()
        (BitString.ofList (W.inLen p.1.fn) p.1.input)
        (fun view => (D k).guess p.2 (some (W.toWordExplainRerandView view))))).trans
      (ProbComp.eval_bind _ _)
  · rfl

private theorem eval_rerandWordExperiment_right_false_eq_left_false
    (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc) (k : ℕ)
    (D : ℕ → TwoStage Unit (Query Fn) (Option WordExplainRerandView) Bool σ) :
    ProbComp.eval (W.rerandWordExperiment k (W.explainRerandReductionRightWord D k) false) =
      ProbComp.eval (W.rerandWordExperiment k
        (W.explainRerandReductionLeftWord hinv.unexplainGb D k) false) := by
  rw [W.eval_rerandWordExperiment_explainRerandReductionRightWord k D false,
    W.eval_rerandWordExperiment_explainRerandReductionLeftWord rc hinv k D false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine congrArg _ (funext fun p => ?_)
  split_ifs with hv
  · exact RerandomizableGarbling.eval_rerandIdealExperiment_explainRerandReductionRight
      (W.toFiniteRC rc k p.1.fn) (W.toFiniteInvertible hinv k p.1.fn)
      () (BitString.ofList (W.inLen p.1.fn) p.1.input)
      (fun view => (D k).guess p.2 (some (W.toWordExplainRerandView view)))
  · rfl

/-- **Asymptotic explainable garbling from rerandomization privacy.** For an efficient
word-level rerandomizable garbling family `W` with invertible randomness composition `(rc, hinv)`,
if `W` satisfies rerandomization privacy against every uniform strict two-stage PPT adversary,
then `W` satisfies explainable garbling against every uniform strict two-stage PPT adversary. -/
theorem explainGbSecure_of_rerandPrivacy
    (encFn : Fn ↪ List Bool) (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc)
    (heff : W.IsEfficient encFn)
    (hRerand : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A k => ProbComp.eval (W.rerandWordExperiment k (A k) true))
        (fun A k => ProbComp.eval (W.rerandWordExperiment k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordRerandView)
          encBool encσ)) :
    ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A k => ProbComp.eval (W.explainGbWordExperiment rc k (A k) true))
        (fun A k => ProbComp.eval (W.explainGbWordExperiment rc k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordExplainGbView)
          encBool encσ) := by
  intro σ encσ D hD
  have hneg := hRerand (encRerandReductionState Fn σ encFn encσ) (W.explainGbReductionWord D)
    (W.isPPT_explainGbReductionWord heff hD)
  refine hneg.congr fun k => ?_
  simp only [Game.advantage, W.eval_explainGbWordExperiment_eq_reduction rc hinv k D]

/-- **Asymptotic explainable rerandomization from rerandomization privacy.** For an efficient
word-level rerandomizable garbling family `W` with invertible randomness composition `(rc, hinv)`
whose permutation action respects `comp` and whose `unexplainGb` runs in polynomial time,
rerandomization privacy against uniform strict two-stage PPT adversaries implies explainable
rerandomization against uniform strict two-stage PPT adversaries. -/
theorem explainRerandSecure_of_rerandPrivacy
    (encFn : Fn ↪ List Bool) (rc : W.RandomnessComposition) (hinv : W.WordInvertible rc)
    (heff : W.IsEfficient encFn)
    (hunexplain : ComputableInPolyTime
      (fun p : ℕ × Fn × List Bool × List Bool => hinv.unexplainGb p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encFn (encProd encBits encBits))) encBits)
    (hcomp : ∀ k f p q L, W.ValidPerm k f p → W.ValidPerm k f q → W.ValidLabel k f L →
      W.act k (W.comp k p q) L = W.act k q (W.act k p L))
    (hRerand : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A k => ProbComp.eval (W.rerandWordExperiment k (A k) true))
        (fun A k => ProbComp.eval (W.rerandWordExperiment k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordRerandView)
          encBool encσ)) :
    ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.Indistinguishable
        (fun A k => ProbComp.eval (W.explainRerandWordExperiment rc k (A k) true))
        (fun A k => ProbComp.eval (W.explainRerandWordExperiment rc k (A k) false))
        (TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encWordExplainRerandView)
          encBool encσ) := by
  intro σ encσ D hD
  have hL := hRerand (encRerandReductionState Fn σ encFn encσ)
    (W.explainRerandReductionLeftWord hinv.unexplainGb D)
    (W.isPPT_explainRerandReductionLeftWord heff hunexplain hD)
  have hR := hRerand (encRerandReductionState Fn σ encFn encσ)
    (W.explainRerandReductionRightWord D)
    (W.isPPT_explainRerandReductionRightWord heff hD)
  refine negligible_of_le (hL.add hR) fun k => ?_
  have h1 :
      Game.advantage (ProbComp.eval (W.explainRerandWordExperiment rc k (D k) true))
        (ProbComp.eval (W.rerandWordExperiment k
          (W.explainRerandReductionLeftWord hinv.unexplainGb D k) false)) =
      Game.advantage
        (ProbComp.eval (W.rerandWordExperiment k
          (W.explainRerandReductionLeftWord hinv.unexplainGb D k) true))
        (ProbComp.eval (W.rerandWordExperiment k
          (W.explainRerandReductionLeftWord hinv.unexplainGb D k) false)) := by
    rw [W.eval_explainRerandWordExperiment_true_eq_left rc hinv hcomp k D]
  have h2 :
      Game.advantage
        (ProbComp.eval (W.rerandWordExperiment k
          (W.explainRerandReductionLeftWord hinv.unexplainGb D k) false))
        (ProbComp.eval (W.explainRerandWordExperiment rc k (D k) false)) =
      Game.advantage
        (ProbComp.eval (W.rerandWordExperiment k (W.explainRerandReductionRightWord D k) true))
        (ProbComp.eval
          (W.rerandWordExperiment k (W.explainRerandReductionRightWord D k) false)) := by
    rw [← W.eval_rerandWordExperiment_right_false_eq_left_false rc hinv k D,
      ← W.eval_explainRerandWordExperiment_false_eq_right rc k D,
      Game.advantage_comm]
  calc Game.advantage (ProbComp.eval (W.explainRerandWordExperiment rc k (D k) true))
        (ProbComp.eval (W.explainRerandWordExperiment rc k (D k) false))
      ≤ _ := Game.advantage_triangle _
          (ProbComp.eval (W.rerandWordExperiment k
            (W.explainRerandReductionLeftWord hinv.unexplainGb D k) false)) _
    _ = _ := congrArg₂ (· + ·) h1 h2

end WordRerandomizableGarbling

end Cslib.Crypto.Garbling
