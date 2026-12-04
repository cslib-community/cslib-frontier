/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Computational Soundness and 1-Round Tree-Forking Extraction for Bulletproofs IPA

This module reduces computational soundness of a single Bulletproofs inner-product argument (IPA)
halving step (`2 ^ (k + 1) → 2 ^ k`) and 4-fork extraction of the 1-round (`2 → 1`) interactive
protocol to the discrete-logarithm assumption `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`:

1. **Generator embedding (`ipaEmbedExps`, `ipaEmbedGensFromExps`, `ipaDLFromRelWord`):**
   A single discrete-log challenge `h = α • g` is embedded into `2 * len + 1` Pedersen vector
   generators as `c_j • h + β_j • g` for independent uniform `c, β : Fin (2 * len + 1) → ZMod q`.
   Any non-trivial `DLRelation` extracted among the embedded generators gives `(c ⋅ δ) * α +
   (β ⋅ δ) = 0`, revealing `α` whenever `c ⋅ δ ≠ 0` (probability `1 - 1 / q`).
2. **Single-step 4-transcript soundness (`IPAStepAdversary`, `ipaStepSoundGame`,
   `ipaStepToDLAdversary`):**
   Every uniform strict PPT step adversary wins `ipaStepSoundGame` (producing four verified
   distinct-square folded transcripts for a valid target without a consistent folded preimage
   witness) with probability bounded concretely by the discrete-logarithm advantage of
   `ipaStepToDLAdversary` plus `1 / m + 3 * (2 * 2 ^ (k n + 1) + 1) / 2 ^ n`, hence negligibly
   under `DiscreteLog`.
3. **1-round (`2 → 1`) interactive prover and tree-forking extractor (`IPARound1Prover`,
   `ipaRound1AcceptGame`, `ipaTreeExtract`, `ipaTreeExtractFailGame`, `proverToStepAdversary`):**
   Forking a two-stage prover on four fair-coin challenges recovers a valid witness whenever all
   four branches accept with nonzero distinct-square challenges, up to `ipaTreeExtractFailGame`,
   which reduces directly to `ipaStepSoundGame` (`DiscreteLog.negligible_ipaTreeExtractFailGame`).
   By repeated Jensen (`(E[g])^4 ≤ E[g^4]`), the single-run acceptance probability `ε` satisfies
   `ε^4 ≤ succProbability(ipaTreeExtractSuccGame) + succProbability(ipaTreeExtractFailGame) +
   12 / (m - 1) + 4 / m + 4 / 2 ^ n`, while `honestRound1Prover_completeness` verifies acceptance
   `1`, zero extractor failure, and this extraction lower bound on an honest length-`2` prover.

## Scope

The reductions proved here cover arbitrary-dimension **single-step** 4-transcript soundness
(`2 ^ (k + 1) → 2 ^ k`) and **1-round** (`2 → 1`, `k = 1`) interactive tree-forking knowledge
extraction with polynomial witness length `2 ^ (k n)`. Multi-round recursive tree-forking
extraction across multiple interactive challenge rounds is outside this module.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ipaEmbedExps`, `ipaEmbedGensFromExps`, `ipaDLFromRelWord`:
  generator-basis discrete-log embedding and linear-relation solver.
* `Cslib.Crypto.PrimeOrderGroupFamily.IPAStepTranscriptWord`, `IPAStepAdversary`,
  `ipaStepSoundGame`, `ipaStepToDLAdversary`: 4-transcript single-step soundness game and reduction.
* `Cslib.Crypto.PrimeOrderGroupFamily.IPARound1Prover`, `ipaRound1AcceptGame`, `ipaRun4Forks`,
  `ipaTreeExtract`, `ipaTreeExtractSuccGame`, `ipaTreeExtractFailGame`,
  `proverToStepAdversary`, `honestRound1Prover`: 1-round (`2 → 1`) prover, 4-fork extractor, and
  honest-prover instance.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_ipaStepToDLAdversary`,
  `succProbability_ipaStepSoundGame_le`, `DiscreteLog.negligible_ipaStepSoundGame`:
  strict-PPT single-step soundness reduction to `DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_ipaTreeExtract`, `isPPTOn_proverToStepAdversary`,
  `DiscreteLog.negligible_ipaTreeExtractFailGame`,
  `pow_four_succProbability_ipaRound1AcceptGame_le`,
  `DiscreteLog.succProbability_ipaRound1AcceptGame_pow_four_le`,
  `honestRound1Prover_completeness`: 1-round (`2 → 1`) tree-forking extractor efficiency, failure
  negligibility under `DiscreteLog`, 4th-power knowledge-soundness bounds, and honest completeness.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped ENNReal NNReal BigOperators

section GeneratorEmbedding

variable (F : PrimeOrderGroupFamily)

/-- Embed a discrete-log element `h` into `2 * len + 1` IPA generators using scalar pairs
`(c, β)`: slot `j` receives `c j • h + β j • g`. -/
@[expose] def ipaEmbedExps (d : F.Desc) (h : F.Carrier d) (len : ℕ)
    (c β : Fin (2 * len + 1) → ZMod (F.order d)) :
    IPAGens (ZMod (F.order d)) (F.Carrier d) len where
  g i := c ⟨i.val, by omega⟩ • h + β ⟨i.val, by omega⟩ • F.generator d
  h i := c ⟨len + i.val, by omega⟩ • h + β ⟨len + i.val, by omega⟩ • F.generator d
  u := c ⟨2 * len, by omega⟩ • h + β ⟨2 * len, by omega⟩ • F.generator d

private theorem ipaEmbedExps_smul_generator (d : F.Desc) (α : ZMod (F.order d)) (len : ℕ)
    (c β : Fin (2 * len + 1) → ZMod (F.order d)) :
    F.ipaEmbedExps d (α • F.generator d) len c β =
      F.ipaGensOfExps d len (fun j => c j * α + β j) := by
  simp only [ipaEmbedExps, ipaGensOfExps, IPAGens.mk.injEq]
  refine ⟨funext fun i => ?_, funext fun i => ?_, ?_⟩ <;> simp [smul_smul, add_smul]

/-- Word-level generator embedding `c_j • hWord + β_j • gWord` from exponent lists of length
`2 * len + 1`. -/
@[expose] def ipaEmbedGensFromExps (d : F.Desc) (len : ℕ) (hWord : List Bool)
    (cExps βExps : List ℕ) : IPAGensWord :=
  let gWord := F.encode d (F.generator d)
  let mk (cs bs : List ℕ) :=
    (cs.zip bs).map fun p => F.add (d, F.smul (d, p.1, hWord), F.smul (d, p.2, gWord))
  ⟨mk (cExps.take len) (βExps.take len),
    mk ((cExps.drop len).take len) ((βExps.drop len).take len),
    F.add (d, F.smul (d, cExps.getD (2 * len) 0, hWord),
      F.smul (d, βExps.getD (2 * len) 0, gWord))⟩

private theorem ipaEmbedGensFromExps_ofFn (d : F.Desc) (len : ℕ) (h : F.Carrier d)
    (c β : Fin (2 * len + 1) → ℕ) :
    F.ipaEmbedGensFromExps d len (F.encode d h) (List.ofFn c) (List.ofFn β) =
      (F.ipaEmbedExps d h len (fun j => (c j : ZMod (F.order d)))
        (fun j => (β j : ZMod (F.order d)))).toWord F d := by
  have h1 : ∀ l₁ l₂ : List ℕ,
      (l₁.zip l₂).map (fun p => F.add (d, F.smul (d, p.1, F.encode d h),
        F.smul (d, p.2, F.encode d (F.generator d)))) =
      (l₁.zip l₂).map fun p => F.encode d ((p.1 : ZMod (F.order d)) • h +
        (p.2 : ZMod (F.order d)) • F.generator d) := by
    intro l₁ l₂; apply List.map_congr_left
    intro p _; simp [F.smul_encode, F.add_encode]
  simp only [ipaEmbedGensFromExps, IPAGens.toWord, ipaEmbedExps]
  refine IPAGensWord.ext ?_ ?_ ?_
  · apply List.ext_getElem
    · simp only [List.length_map, List.length_zip, List.length_take, List.length_ofFn]; omega
    · intro i hi _
      simp only [h1, List.getElem_map, List.getElem_zip, List.getElem_take, List.getElem_ofFn]
  · apply List.ext_getElem
    · simp only [List.length_map, List.length_zip, List.length_take, List.length_drop,
        List.length_ofFn]
      omega
    · intro i hi _
      simp only [h1, List.getElem_map, List.getElem_zip, List.getElem_take, List.getElem_drop,
        List.getElem_ofFn]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (by omega : 2 * len < 2 * len + 1), Option.getD_some, F.smul_encode,
      F.add_encode]

private theorem computableInPolyTime_ipaEmbedGensFromExps {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len : α → ℕ} {hWord : α → List Bool} {cExps βExps : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hh : ComputableInPolyTime hWord enc encBits)
    (hc : ComputableInPolyTime cExps enc (encList encNat))
    (hβ : ComputableInPolyTime βExps enc (encList encNat)) :
    ComputableInPolyTime (fun a => F.ipaEmbedGensFromExps (d a) (len a) (hWord a)
        (cExps a) (βExps a))
      enc encIPAGensWord := by
  let E := enc
  have hf : ComputableInPolyTime
      (fun q : α × ℕ × ℕ => F.add (d q.1, F.smul (d q.1, q.2.1, hWord q.1),
        F.smul (d q.1, q.2.2, F.encode (d q.1) (F.generator (d q.1)))))
      (encProd E (encProd encNat encNat)) encBits := by fun_prop
  have hz1 := (ComputableInPolyTime.zip encNat encNat).comp
    ((ComputableInPolyTime.listTakeWithInput hc hlen).prod
      (ComputableInPolyTime.listTakeWithInput hβ hlen))
  have hz2 := (ComputableInPolyTime.zip encNat encNat).comp
    ((ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.listDropWithInput hc hlen)
      hlen).prod
      (ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.listDropWithInput hβ hlen)
        hlen))
  have hg := ComputableInPolyTime.mapWith hf .id' hz1
  have hh' := ComputableInPolyTime.mapWith hf .id' hz2
  have h2l : ComputableInPolyTime (fun a => 2 * len a) enc encUnary :=
    (ComputableInPolyTime.unary_add.comp (hlen.prod hlen)).of_enc_eq fun _ => by simp [Nat.two_mul]
  have hcLast := ComputableInPolyTime.listGetDWithInput (fallback := 0) hc h2l
  have hβLast := ComputableInPolyTime.listGetDWithInput (fallback := 0) hβ h2l
  have hu : ComputableInPolyTime
      (fun a => F.add (d a, F.smul (d a, (cExps a).getD (2 * len a) 0, hWord a),
        F.smul (d a, (βExps a).getD (2 * len a) 0, F.encode (d a) (F.generator (d a)))))
      enc encBits := by fun_prop
  exact (encIPAGensWord_mk_polyTime hg hh' hu).of_enc_eq fun _ => rfl

private def ipaDecompFlat {q : ℕ} (len : ℕ) (δ : IPABasisDecomp (ZMod q) len) :
    Fin (2 * len + 1) → ZMod q := fun j =>
  if h1 : j.val < len then δ.a ⟨j.val, h1⟩
  else if h2 : j.val < 2 * len then δ.b ⟨j.val - len, by omega⟩
  else δ.z

private theorem ipaDecompFlat_ne_zero {q len : ℕ} {δ : IPABasisDecomp (ZMod q) len}
    (hnt : (∃ i, δ.a i ≠ 0) ∨ (∃ i, δ.b i ≠ 0) ∨ δ.z ≠ 0) :
    ∃ j₀ : Fin (2 * len + 1), ipaDecompFlat len δ j₀ ≠ 0 := by
  rcases hnt with ⟨i, hi⟩ | ⟨i, hi⟩ | hz
  · refine ⟨⟨i.val, by omega⟩, ?_⟩
    simpa [ipaDecompFlat, i.isLt] using hi
  · refine ⟨⟨len + i.val, by omega⟩, ?_⟩
    have hn : ¬ (len + i.val < len) := by omega
    have h2 : len + i.val < 2 * len := by omega
    simpa [ipaDecompFlat, hn, h2, Nat.add_sub_cancel_left] using hi
  · refine ⟨⟨2 * len, by omega⟩, ?_⟩
    have hn1 : ¬ (2 * len < len) := by omega
    have hn2 : ¬ (2 * len < 2 * len) := Nat.lt_irrefl _
    simpa [ipaDecompFlat, hn1, hn2] using hz

private theorem ipaDecompFlat_sum_split {q : ℕ} [CommSemiring (ZMod q)] (len : ℕ)
    (f : Fin (2 * len + 1) → ZMod q) (δ : IPABasisDecomp (ZMod q) len) :
    ∑ j : Fin (2 * len + 1), f j * ipaDecompFlat len δ j =
      (∑ i : Fin len, f ⟨i.val, by omega⟩ * δ.a i) +
      (∑ i : Fin len, f ⟨len + i.val, by omega⟩ * δ.b i) + f ⟨2 * len, by omega⟩ * δ.z := by
  rw [Fin.sum_univ_castSucc]
  have h2 : ∀ g : Fin (2 * len) → ZMod q,
      ∑ j : Fin (2 * len), g j =
        (∑ i : Fin len, g ⟨i.val, by omega⟩) + ∑ i : Fin len, g ⟨len + i.val, by omega⟩ := by
    intro g
    let e : Fin len ⊕ Fin len ≃ Fin (2 * len) :=
      { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨len + i.val, by omega⟩)
        invFun := fun j => if h : j.val < len then .inl ⟨j.val, h⟩
          else .inr ⟨j.val - len, by omega⟩
        left_inv := by rintro (i | i) <;> simp [i.isLt, Nat.not_lt.mpr (Nat.le_add_right _ _)]
        right_inv := fun j => by
          by_cases h : j.val < len
          · simp [h]
          · simp [h, Nat.add_sub_of_le (Nat.not_lt.mp h)] }
    rw [← Fintype.sum_equiv e (fun x => g (e x)) g (fun _ => rfl), Fintype.sum_sum_type]
    rfl
  rw [h2]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_; simp [ipaDecompFlat, i.isLt]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hn : ¬ (len + i.val < len) := by omega
      have hlt : len + i.val < 2 * len := by omega
      simp [ipaDecompFlat, hn, hlt]
  · have hn1 : ¬ (2 * len < len) := by omega
    simp only [ipaDecompFlat, hn1, Fin.val_last, lt_irrefl]
    rfl

private theorem ipaBasisCommit_ipaEmbedExps (d : F.Desc) (α : ZMod (F.order d)) (len : ℕ)
    (c β : Fin (2 * len + 1) → ZMod (F.order d)) (δ : IPABasisDecomp (ZMod (F.order d)) len) :
    ipaBasisCommit (F.ipaEmbedExps d (α • F.generator d) len c β) δ =
      ((∑ j : Fin (2 * len + 1), c j * ipaDecompFlat len δ j) * α +
        ∑ j : Fin (2 * len + 1), β j * ipaDecompFlat len δ j) • F.generator d := by
  simp only [ipaBasisCommit, ipaEmbedExps, smul_add, smul_smul, Finset.sum_add_distrib]
  simp_rw [← Finset.sum_smul]
  simp only [← add_smul]
  rw [ipaDecompFlat_sum_split, ipaDecompFlat_sum_split]
  congr 1
  have hs1 : (∑ x : Fin len, δ.a x * (c ⟨x.val, by omega⟩ * α)) =
      (∑ i : Fin len, c ⟨i.val, by omega⟩ * δ.a i) * α := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs2 : (∑ x : Fin len, δ.b x * (c ⟨len + x.val, by omega⟩ * α)) =
      (∑ i : Fin len, c ⟨len + i.val, by omega⟩ * δ.b i) * α := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs3 : (∑ x : Fin len, δ.a x * β ⟨x.val, by omega⟩) =
      ∑ i : Fin len, β ⟨i.val, by omega⟩ * δ.a i :=
    Finset.sum_congr rfl fun i _ => by ring
  have hs4 : (∑ x : Fin len, δ.b x * β ⟨len + x.val, by omega⟩) =
      ∑ i : Fin len, β ⟨len + i.val, by omega⟩ * δ.b i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hs1, hs2, hs3, hs4]
  ring

/-- Modular dot product between natural-number vector `exps` and a flattened
`IPABasisDecompWord`. -/
@[expose] def ipaRelDotWord (q len : ℕ) (exps : List ℕ) (rel : IPABasisDecompWord) : ℕ :=
  let d1 := dotProductNat q (exps.take len) rel.a
  let d2 := dotProductNat q ((exps.drop len).take len) rel.b
  let d3 := (exps.getD (2 * len) 0 % q) * (rel.z % q) % q
  (d1 + d2 + d3) % q

private theorem dotProductNat_mod_cast {q : ℕ} (u v : List ℕ) :
    (dotProductNat q u v : ZMod q) =
      ((u.zip v).map fun p => (p.1 : ZMod q) * p.2).sum := by
  have aux (l : List (ℕ × ℕ)) (init : ℕ) :
      ((l.foldl (fun acc p => (acc + p.1 * p.2) % q) init : ℕ) : ZMod q) =
        (init : ZMod q) + (l.map fun p => (p.1 : ZMod q) * p.2).sum := by
    induction l generalizing init with
    | nil => simp
    | cons p l ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add,
        Nat.cast_mul, add_assoc]
  simpa only [dotProductNat, Nat.cast_zero, zero_add] using aux (u.zip v) 0

private theorem ipaRelDotWord_ofFn_cast {q len : ℕ} [NeZero q] (exps : Fin (2 * len + 1) → ℕ)
    (δ : IPABasisDecomp (ZMod q) len) :
    (ipaRelDotWord q len (List.ofFn exps) δ.toWord : ZMod q) =
      ∑ j : Fin (2 * len + 1), (exps j : ZMod q) * ipaDecompFlat len δ j := by
  have h1 : (dotProductNat q ((List.ofFn exps).take len) δ.toWord.a : ZMod q) =
      ∑ i : Fin len, (exps ⟨i.val, by omega⟩ : ZMod q) * δ.a i := by
    rw [dotProductNat_mod_cast]
    have hzip : ((List.ofFn exps).take len).zip δ.toWord.a =
        List.ofFn fun i : Fin len => (exps ⟨i.val, by omega⟩, (δ.a i).val) := by
      apply List.ext_getElem
      · simp [IPABasisDecomp.toWord]; omega
      · intro i hi _; simp [IPABasisDecomp.toWord, -List.ofFn_succ]
    rw [hzip, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only [Function.comp_def]; simp only [ZMod.natCast_zmod_val]
  have h2 : (dotProductNat q (((List.ofFn exps).drop len).take len) δ.toWord.b : ZMod q) =
      ∑ i : Fin len, (exps ⟨len + i.val, by omega⟩ : ZMod q) * δ.b i := by
    rw [dotProductNat_mod_cast]
    have hzip : (((List.ofFn exps).drop len).take len).zip δ.toWord.b =
        List.ofFn fun i : Fin len => (exps ⟨len + i.val, by omega⟩, (δ.b i).val) := by
      apply List.ext_getElem
      · simp [IPABasisDecomp.toWord]; omega
      · intro i hi _; simp [IPABasisDecomp.toWord, -List.ofFn_succ]
    rw [hzip, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only [Function.comp_def]; simp only [ZMod.natCast_zmod_val]
  have h3 : (((List.ofFn exps).getD (2 * len) 0 % q) * (δ.toWord.z % q) % q : ZMod q) =
      (exps ⟨2 * len, by omega⟩ : ZMod q) * δ.z := by
    simp only [IPABasisDecomp.toWord, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (by omega : 2 * len < 2 * len + 1), Option.getD_some,
      ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  simp only [ipaRelDotWord, ZMod.natCast_mod, Nat.cast_add, h1, h2, h3]
  exact (ipaDecompFlat_sum_split len (fun j => (exps j : ZMod q)) δ).symm

private theorem computableInPolyTime_ipaRelDotWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len : α → ℕ} {exps : α → List ℕ} {rel : α → IPABasisDecompWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hexps : ComputableInPolyTime exps enc (encList encNat))
    (hrel : ComputableInPolyTime rel enc encIPABasisDecompWord) :
    ComputableInPolyTime (fun a => ipaRelDotWord (F.order (d a)) (len a) (exps a) (rel a))
      enc encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hd1 := F.computableInPolyTime_dotProductNat hd
    (ComputableInPolyTime.listTakeWithInput hexps hlen) (encIPABasisDecompWord_a_polyTime hrel)
  have hd2 := F.computableInPolyTime_dotProductNat hd
    (ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listDropWithInput hexps hlen) hlen)
    (encIPABasisDecompWord_b_polyTime hrel)
  have h2l : ComputableInPolyTime (fun a => 2 * len a) enc encUnary :=
    (ComputableInPolyTime.unary_add.comp (hlen.prod hlen)).of_enc_eq fun _ => by simp [Nat.two_mul]
  have hget := ComputableInPolyTime.listGetDWithInput (fallback := 0) hexps h2l
  have hz := encIPABasisDecompWord_z_polyTime hrel
  have hd3 := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mod' hget hq)
      (ComputableInPolyTime.binary_mod' hz hq)) hq
  exact (ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hd1 hd2) hd3)
    hq).of_enc_eq fun _ => rfl

/-- Recover the embedded discrete logarithm `α` from a generator-basis relation `rel` under
`(cExps, βExps)`: computes `-(β ⋅ rel) / (c ⋅ rel) mod q` as a binary word. -/
@[expose] def ipaDLFromRelWord (d : F.Desc) (len : ℕ) (cExps βExps : List ℕ)
    (rel : IPABasisDecompWord) : List Bool :=
  let q := F.order d
  let denom := ipaRelDotWord q len cExps rel
  let numer := negModNat q (ipaRelDotWord q len βExps rel)
  if denom % q = 0 then [] else ((numer * invModNat q denom) % q).bits

private theorem computableInPolyTime_ipaDLFromRelWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len : α → ℕ} {cExps βExps : α → List ℕ} {rel : α → IPABasisDecompWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hc : ComputableInPolyTime cExps enc (encList encNat))
    (hβ : ComputableInPolyTime βExps enc (encList encNat))
    (hrel : ComputableInPolyTime rel enc encIPABasisDecompWord) :
    ComputableInPolyTime
      (fun a => F.ipaDLFromRelWord (d a) (len a) (cExps a) (βExps a) (rel a)) enc encBits := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hden := F.computableInPolyTime_ipaRelDotWord hd hlen hc hrel
  have hbdot := F.computableInPolyTime_ipaRelDotWord hd hlen hβ hrel
  have hnum : ComputableInPolyTime
      (fun a => negModNat (F.order (d a)) (ipaRelDotWord (F.order (d a)) (len a) (βExps a)
        (rel a))) enc encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' hbdot hq)) hq
  have hcond : ComputableInPolyTime
      (fun a => decide (ipaRelDotWord (F.order (d a)) (len a) (cExps a) (rel a) %
        F.order (d a) = 0)) enc encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_pos.comp
        (ComputableInPolyTime.binary_mod' hden hq))).of_enc_eq fun a => by
      dsimp only [Function.comp_apply]
      rcases hv : ipaRelDotWord (F.order (d a)) (len a) (cExps a) (rel a) % F.order (d a) with
        _ | m <;> simp
  have hinv := F.computableInPolyTime_invModNat hd hden
  have hres : ComputableInPolyTime
      (fun a => ((negModNat (F.order (d a)) (ipaRelDotWord (F.order (d a)) (len a) (βExps a)
        (rel a)) * invModNat (F.order (d a)) (ipaRelDotWord (F.order (d a)) (len a) (cExps a)
          (rel a))) % F.order (d a)).bits) enc encBits :=
    ComputableInPolyTime.natBits.comp
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hnum hinv) hq)
  exact (ComputableInPolyTime.ite' hcond (.const []) hres).of_enc_eq fun _ => by
    simp only [ipaDLFromRelWord, decide_eq_true_eq]

private theorem ipaDLFromRelWord_spec (d : F.Desc) (α : ZMod (F.order d)) (len : ℕ)
    (cExps βExps : Fin (2 * len + 1) → ℕ)
    {δ : IPABasisDecomp (ZMod (F.order d)) len}
    (hzero : ipaBasisCommit (F.ipaEmbedExps d (α • F.generator d) len
      (fun j => (cExps j : ZMod (F.order d))) (fun j => (βExps j : ZMod (F.order d)))) δ = 0)
    (hcne : ∑ j : Fin (2 * len + 1), (cExps j : ZMod (F.order d)) * ipaDecompFlat len δ j ≠ 0) :
    (ofBits (F.ipaDLFromRelWord d len (List.ofFn cExps) (List.ofFn βExps) δ.toWord) :
      ZMod (F.order d)) = α := by
  have hcd : (ipaRelDotWord (F.order d) len (List.ofFn cExps) δ.toWord :
      ZMod (F.order d)) ≠ 0 := by
    rwa [ipaRelDotWord_ofFn_cast]
  have hcond : ¬ (ipaRelDotWord (F.order d) len (List.ofFn cExps) δ.toWord % F.order d = 0) := by
    intro h0; apply hcd
    rw [← ZMod.natCast_mod, h0, Nat.cast_zero]
  have hlin : (∑ j : Fin (2 * len + 1), (cExps j : ZMod (F.order d)) * ipaDecompFlat len δ j) * α +
      ∑ j : Fin (2 * len + 1), (βExps j : ZMod (F.order d)) * ipaDecompFlat len δ j = 0 := by
    have hsm : ((∑ j : Fin (2 * len + 1), (cExps j : ZMod (F.order d)) *
        ipaDecompFlat len δ j) * α + ∑ j : Fin (2 * len + 1), (βExps j : ZMod (F.order d)) *
        ipaDecompFlat len δ j) • F.generator d = (0 : ZMod (F.order d)) • F.generator d := by
      rw [← ipaBasisCommit_ipaEmbedExps, hzero, zero_smul]
    exact F.smul_generator_injective d hsm
  have hneg : (negModNat (F.order d) (ipaRelDotWord (F.order d) len (List.ofFn βExps)
      δ.toWord) : ZMod (F.order d)) =
      -(∑ j : Fin (2 * len + 1), (βExps j : ZMod (F.order d)) * ipaDecompFlat len δ j) := by
    have hle : ipaRelDotWord (F.order d) len (List.ofFn βExps) δ.toWord % F.order d ≤
        F.order d := (Nat.mod_lt _ (F.prime_order d).pos).le
    simp only [negModNat, ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub,
      ipaRelDotWord_ofFn_cast]
  simp only [ipaDLFromRelWord, hcond, ↓reduceIte, ofBits_bits, ZMod.natCast_mod, Nat.cast_mul,
    hneg, invModNat_cast hcd, ipaRelDotWord_ofFn_cast]
  have ha : α = -(∑ j : Fin (2 * len + 1), (βExps j : ZMod (F.order d)) *
      ipaDecompFlat len δ j) *
      (∑ j : Fin (2 * len + 1), (cExps j : ZMod (F.order d)) * ipaDecompFlat len δ j)⁻¹ := by
    field_simp [hcne]
    linear_combination hlin
  exact ha.symm

private theorem prob_dot_eq_zero {q m : ℕ} [Fact q.Prime] {v : Fin m → ZMod q}
    (hne : ∃ j₀ : Fin m, v j₀ ≠ 0) :
    ((PMF.uniformOfFintype (Fin m → ZMod q)).bind fun c =>
      PMF.pure (decide (∑ j : Fin m, c j * v j = 0))) true = (q : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨j₀, hj₀⟩ := hne
  let F0 := {f : Fin m → ZMod q // f j₀ = 0}
  have : Nonempty F0 := ⟨⟨0, rfl⟩⟩
  let e : (Fin m → ZMod q) ≃ F0 × ZMod q :=
    { toFun := fun c => (⟨Function.update c j₀ 0, Function.update_self _ _ _⟩, c j₀)
      invFun := fun p => Function.update p.1.val j₀ p.2
      left_inv := fun c => by ext j; by_cases hj : j = j₀ <;> simp [hj]
      right_inv := fun ⟨⟨f, hf⟩, x⟩ => by
        ext1
        · ext j; by_cases hj : j = j₀ <;> simp [hj, hf]
        · simp }
  rw [← Probability.PMF.uniformOfFintype_bind_bijective (α := F0 × ZMod q) (β := Fin m → ZMod q)
    e.symm.bijective (fun _ => rfl)]
  rw [← Probability.PMF.uniformOfFintype_prod F0 (ZMod q), PMF.bind_bind]
  simp_rw [PMF.bind_map, Function.comp_def]
  have hsum (f : F0) (x : ZMod q) :
      (∑ j : Fin m, e.symm (f, x) j * v j) =
        x * v j₀ + ∑ j ∈ Finset.univ.erase j₀, f.val j * v j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => e.symm (f, x) j * v j) (Finset.mem_univ j₀)]
    congr 1
    · simp [e]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [e, Finset.ne_of_mem_erase hj]
  simp only [hsum]
  have hinner (S : ZMod q) :
      ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
        PMF.pure (decide (x * v j₀ + S = 0))) true = (q : ℝ≥0∞)⁻¹ := by
    simp only [PMF.bind_apply, PMF.pure_apply, true_eq_decide_iff, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_single (-S * (v j₀)⁻¹)]
    · simp [hj₀, Probability.PMF.uniformOfFintype_apply, ZMod.card]
    · intro x hx
      have hne0 : x * v j₀ + S ≠ 0 := by
        intro h0; apply hx
        have h1 : x * v j₀ = -S := eq_neg_of_add_eq_zero_left h0
        calc x = (x * v j₀) * (v j₀)⁻¹ := by field_simp [hj₀]
          _ = -S * (v j₀)⁻¹ := by rw [h1]
      simp [hne0]
  simp only [PMF.bind_apply, hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end GeneratorEmbedding

section StepSoundness

variable (F : PrimeOrderGroupFamily)

/-- Word-level transcript tuple for one IPA halving step from dimension `2 ^ (k + 1)` to `2 ^ k`
evaluated at four challenges: target `P`, cross-terms `(L, R)`, four challenges, and four folded
witnesses. -/
@[ext] structure IPAStepTranscriptWord where
  /-- Encoded commitment target `P`. -/
  target : List Bool
  /-- Encoded cross-term pair `(L, R)`. -/
  round : IPARoundWord
  /-- Four natural-number challenges. -/
  challenges : List ℕ
  /-- Four folded word witnesses. -/
  witnesses : List IPAWitnessWord
  deriving DecidableEq

/-- Bit-string encoding of `IPAStepTranscriptWord`. -/
enc_structure encIPAStepTranscriptWord : IPAStepTranscriptWord where
  target : encBits,
  round : encIPARoundWord,
  challenges : (encList encNat),
  witnesses : (encList encIPAWitnessWord)

/-- A single-step 4-transcript IPA adversary: given `(n, d, gensWord)`, outputs an
`IPAStepTranscriptWord`. -/
abbrev IPAStepAdversary : Type :=
  ℕ → F.Desc × IPAGensWord → ProbComp IPAStepTranscriptWord

/-- Uniform strict PPT predicate for a single-step 4-transcript IPA adversary. -/
@[expose] def IPAStepAdversary.IsPPT (A : F.IPAStepAdversary) : Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAStepTranscriptWord
    (fun input => A input.1 input.2)

/-- Decode a word witness `w` into `IPAWitness (ZMod q) m` by reading its entries modulo `q`. -/
@[expose] def wordToWitness (q m : ℕ) (w : IPAWitnessWord) : IPAWitness (ZMod q) m where
  a i := (w.a.getD i.val 0 : ZMod q)
  b i := (w.b.getD i.val 0 : ZMod q)

private theorem foldDecompWord_wordToWitness (d : F.Desc) {k : ℕ}
    (x : (ZMod (F.order d))ˣ) (xv : ℕ) (hx : (xv : ZMod (F.order d)) = x.val)
    (w : IPAWitnessWord) (ha : w.a.length = 2 ^ k) (hb : w.b.length = 2 ^ k) :
    F.foldDecompWord d xv w =
      F.foldDecompWord d x.val.val (wordToWitness (F.order d) (2 ^ k) w).toWord := by
  have hxm : xv % F.order d = x.val.val := by
    have := congrArg ZMod.val hx
    simpa [ZMod.val_natCast] using this
  have hxi : invModNat (F.order d) xv = invModNat (F.order d) x.val.val := by
    simp only [invModNat, hxm, Nat.mod_eq_of_lt (ZMod.val_lt x.val)]
  have hmap (s : ℕ) (l : List ℕ) (hl : l.length = 2 ^ k) :
      (l.map fun v => (s * v) % F.order d) =
        ((List.ofFn fun i : Fin (2 ^ k) => ((l.getD i.val 0 : ZMod (F.order d)).val)).map
          fun v => (s * v) % F.order d) := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi _; simp [hl] at hi
      simp only [List.getElem_map, List.getElem_ofFn, ZMod.val_natCast,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl.symm ▸ hi), Option.getD_some,
        Nat.mul_mod_mod]
  have hdot : dotProductNat (F.order d) w.a w.b =
      dotProductNat (F.order d) (wordToWitness (F.order d) (2 ^ k) w).toWord.a
        (wordToWitness (F.order d) (2 ^ k) w).toWord.b := by
    have hlt1 : dotProductNat (F.order d) w.a w.b < F.order d := by
      unfold dotProductNat
      have aux : ∀ p : List (ℕ × ℕ), ∀ acc, acc < F.order d →
          p.foldl (fun acc u => (acc + u.1 * u.2) % F.order d) acc < F.order d := by
        intro p; induction p with
        | nil => intro acc hacc; exact hacc
        | cons _ p ih => intro acc _; exact ih _ (Nat.mod_lt _ (F.prime_order d).pos)
      exact aux _ 0 (F.prime_order d).pos
    have hlt2 : dotProductNat (F.order d) (wordToWitness (F.order d) (2 ^ k) w).toWord.a
        (wordToWitness (F.order d) (2 ^ k) w).toWord.b < F.order d := by
      unfold dotProductNat
      have aux : ∀ p : List (ℕ × ℕ), ∀ acc, acc < F.order d →
          p.foldl (fun acc u => (acc + u.1 * u.2) % F.order d) acc < F.order d := by
        intro p; induction p with
        | nil => intro acc hacc; exact hacc
        | cons _ p ih => intro acc _; exact ih _ (Nat.mod_lt _ (F.prime_order d).pos)
      exact aux _ 0 (F.prime_order d).pos
    have hc : (dotProductNat (F.order d) w.a w.b : ZMod (F.order d)) =
        (dotProductNat (F.order d) (wordToWitness (F.order d) (2 ^ k) w).toWord.a
          (wordToWitness (F.order d) (2 ^ k) w).toWord.b : ZMod (F.order d)) := by
      dsimp only [IPAWitness.toWord]
      rw [dotProductNat_mod_cast, dotProductNat_ofFn]
      have hzip : w.a.zip w.b =
          List.ofFn fun i : Fin (2 ^ k) => (w.a.getD i.val 0, w.b.getD i.val 0) := by
        apply List.ext_getElem
        · simp [ha, hb]
        · intro i hi _; simp [ha, hb] at hi
          simp only [List.getElem_zip, List.getElem_ofFn, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (ha.symm ▸ hi), List.getElem?_eq_getElem (hb.symm ▸ hi),
            Option.getD_some]
      rw [hzip, List.map_ofFn, List.sum_ofFn]
      rfl
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  simp only [foldDecompWord, hxm, hxi, IPAWitness.toWord, wordToWitness, hmap _ w.a ha,
    hmap _ w.b hb, hdot, Nat.mod_eq_of_lt (ZMod.val_lt x.val)]

private theorem ipaExtractStepWord_wordToWitness (d : F.Desc) {k : ℕ}
    (x : Fin 4 → (ZMod (F.order d))ˣ) (xs : Fin 4 → ℕ)
    (hx : ∀ j : Fin 4, (xs j : ZMod (F.order d)) = (x j).val)
    (ws : Fin 4 → IPAWitnessWord)
    (hws : ∀ j : Fin 4, (ws j).a.length = 2 ^ k ∧ (ws j).b.length = 2 ^ k) :
    F.ipaExtractStepWord d (xs 0) (xs 1) (xs 2) (xs 3) (ws 0) (ws 1) (ws 2) (ws 3) =
      F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (wordToWitness (F.order d) (2 ^ k) (ws 0)).toWord
        (wordToWitness (F.order d) (2 ^ k) (ws 1)).toWord
        (wordToWitness (F.order d) (2 ^ k) (ws 2)).toWord
        (wordToWitness (F.order d) (2 ^ k) (ws 3)).toWord := by
  have hxm (j : Fin 4) : xs j % F.order d = (x j).val.val := by
    have := congrArg ZMod.val (hx j)
    simpa [ZMod.val_natCast] using this
  have hxi (j : Fin 4) : invModNat (F.order d) (xs j) = invModNat (F.order d) (x j).val.val := by
    simp only [invModNat, hxm j, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hf (j : Fin 4) := F.foldDecompWord_wordToWitness d (x j) (xs j) (hx j) (ws j)
    (hws j).1 (hws j).2
  unfold ipaExtractStepWord ipaExtract3Word stepDiscrepancyWord
  simp only [hxm 0, hxm 1, hxm 2, hxm 3, hxi 0, hxi 1, hxi 2, hxi 3, hf 0, hf 1, hf 2, hf 3]
  have hxmv (j : Fin 4) : (x j).val.val % F.order d = (x j).val.val :=
    Nat.mod_eq_of_lt (ZMod.val_lt _)
  simp only [hxmv 0, hxmv 1, hxmv 2, hxmv 3]

/-- Verification predicate for a 4-transcript IPA halving step `tr` from dimension `2 ^ (k + 1)` to
`2 ^ k` relative to generator vector `gens`. -/
@[expose] noncomputable def ipaStepTranscriptsProp (d : F.Desc) (k : ℕ)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (tr : IPAStepTranscriptWord) : Prop :=
  ∃ (P : F.Carrier d) (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ),
    Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) ∧
    tr.target = F.encode d P ∧
    tr.round = round.toWord F d ∧
    tr.challenges.length = 4 ∧
    tr.witnesses.length = 4 ∧
    (∀ j : Fin 4, (tr.challenges.getD j.val 0 : ZMod (F.order d)) = (x j).val) ∧
    (∀ j : Fin 4,
      (tr.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ k ∧
      (tr.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ k) ∧
    ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators gens (x j))
          (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩)) =
        ipaFoldTarget P round (x j)

/-- Single-step 4-transcript computational soundness game for Bulletproofs IPA at dimension
`2 ^ (k n + 1)`: sample generators with `ipaSampleGensWord n d (2 ^ (k n + 1))`, run `A`, and
accept when `A` outputs four verified distinct-square folded transcripts whose `ipaExtractStepWord`
result is `.relation` (equivalently, no consistent preimage witness exists). -/
@[expose] noncomputable def ipaStepSoundGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d (2 ^ (k n + 1)))
  let tr ← ProbComp.eval (A n (d, gensWord))
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k n + 1)),
      gens.toWord F d = gensWord ∧
      F.ipaStepTranscriptsProp d (k n) gens tr ∧
      (F.ipaExtractStepWord d
        (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome)

private lemma ipaExtractStepWord_wordToWitness_tr (d : F.Desc) {k : ℕ}
    (x : Fin 4 → (ZMod (F.order d))ˣ) (tr : IPAStepTranscriptWord)
    (hch : ∀ j : Fin 4, (tr.challenges.getD j.val 0 : ZMod (F.order d)) = (x j).val)
    (hws : ∀ j : Fin 4,
      (tr.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ k ∧
      (tr.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ k) :
    F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩) =
      F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 0 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 1 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 2 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 3 ⟨[], []⟩)).toWord := by
  simpa using F.ipaExtractStepWord_wordToWitness d x (fun j => tr.challenges.getD j.val 0) hch
    (fun j => tr.witnesses.getD j.val ⟨[], []⟩) hws

/-- On valid verified transcripts `(P, round, x, w')`, `ipaExtractStepWord` returns `.relation`
if and only if no common witness `w` for `P` folds to every `w' j`. -/
theorem ipaStepSound_relation_iff_not_exists_witness (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (P : F.Carrier d) (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (tr : IPAStepTranscriptWord)
    (hch : ∀ j : Fin 4, (tr.challenges.getD j.val 0 : ZMod (F.order d)) = (x j).val)
    (hws : ∀ j : Fin 4,
      (tr.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ k ∧
      (tr.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ k)
    (hver : ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators gens (x j))
          (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩)) =
        ipaFoldTarget P round (x j)) :
    (F.ipaExtractStepWord d
        (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome = true ↔
      ¬ ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1)),
        ipaCommit gens w = P ∧
        ∀ j : Fin 4,
          wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩) =
            ipaFoldWitness w (x j) := by
  rw [F.ipaExtractStepWord_wordToWitness_tr d x tr hch hws]
  constructor
  · rintro hrel ⟨w, _, hw⟩
    have hfw := F.ipaExtractStepWord_of_foldWitness d x hx w
      (fun j => wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩)) hw
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hfw
    rw [show (3 : Fin 4).val = 3 from rfl] at hfw
    rw [hfw] at hrel
    simp [IPAExtractResultWord.relation?] at hrel
  · intro hno
    cases hext : F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val
        (x 3).val.val _ _ _ _ with
    | witness wWord =>
      obtain ⟨w, _, hP, hw⟩ :=
        F.ipaExtractStepWord_witness_spec d gens P round x hx _ hver hext
      exact absurd ⟨w, hP, hw⟩ hno
    | relation relWord =>
      simp [IPAExtractResultWord.relation?]

/-- Extract the optional linear-relation decomposition word from `tr`. -/
@[expose] def ipaStepRelWord? (d : F.Desc) (tr : IPAStepTranscriptWord) :
    Option IPABasisDecompWord :=
  (F.ipaExtractStepWord d
    (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
    (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
    (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
    (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?

/-- Compute a discrete-logarithm candidate word from `tr` when `ipaStepRelWord?` yields `.some`. -/
@[expose] def ipaStepGuessWord (d : F.Desc) (len : ℕ) (cExps βExps : List ℕ)
    (tr : IPAStepTranscriptWord) : List Bool :=
  (F.ipaStepRelWord? d tr).elim [] fun relWord => F.ipaDLFromRelWord d len cExps βExps relWord

private lemma computableInPolyTime_tr_extractStepWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {tr : α → IPAStepTranscriptWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (htr : ComputableInPolyTime tr enc encIPAStepTranscriptWord) :
    ComputableInPolyTime (fun a => F.ipaExtractStepWord (d a)
        ((tr a).challenges.getD 0 0) ((tr a).challenges.getD 1 0)
        ((tr a).challenges.getD 2 0) ((tr a).challenges.getD 3 0)
        ((tr a).witnesses.getD 0 ⟨[], []⟩) ((tr a).witnesses.getD 1 ⟨[], []⟩)
        ((tr a).witnesses.getD 2 ⟨[], []⟩) ((tr a).witnesses.getD 3 ⟨[], []⟩))
      enc encIPAExtractResultWord := by
  have hch := encIPAStepTranscriptWord_challenges_polyTime htr
  have hws := encIPAStepTranscriptWord_witnesses_polyTime htr
  exact F.computableInPolyTime_ipaExtractStepWord hd
    (ComputableInPolyTime.listGetDWithInput (fallback := 0) hch (.const 0))
    (ComputableInPolyTime.listGetDWithInput (fallback := 0) hch (.const 1))
    (ComputableInPolyTime.listGetDWithInput (fallback := 0) hch (.const 2))
    (ComputableInPolyTime.listGetDWithInput (fallback := 0) hch (.const 3))
    (ComputableInPolyTime.listGetDWithInput (fallback := ⟨[], []⟩) hws (.const 0))
    (ComputableInPolyTime.listGetDWithInput (fallback := ⟨[], []⟩) hws (.const 1))
    (ComputableInPolyTime.listGetDWithInput (fallback := ⟨[], []⟩) hws (.const 2))
    (ComputableInPolyTime.listGetDWithInput (fallback := ⟨[], []⟩) hws (.const 3))

private theorem computableInPolyTime_ipaStepGuessWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len : α → ℕ} {cExps βExps : α → List ℕ} {tr : α → IPAStepTranscriptWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hc : ComputableInPolyTime cExps enc (encList encNat))
    (hβ : ComputableInPolyTime βExps enc (encList encNat))
    (htr : ComputableInPolyTime tr enc encIPAStepTranscriptWord) :
    ComputableInPolyTime
      (fun a => F.ipaStepGuessWord (d a) (len a) (cExps a) (βExps a) (tr a)) enc encBits := by
  have hrelOpt := computableInPolyTime_ipaExtractRelation?
    (F.computableInPolyTime_tr_extractStepWord hd htr)
  have hfst := ComputableInPolyTime.fst enc encIPABasisDecompWord
  have hsnd := ComputableInPolyTime.snd enc encIPABasisDecompWord
  have hbody := F.computableInPolyTime_ipaDLFromRelWord
    (enc := encProd enc encIPABasisDecompWord)
    (hd.comp hfst) (hlen.comp hfst) (hc.comp hfst) (hβ.comp hfst) hsnd
  exact ComputableInPolyTime.optionElimWithInput hrelOpt (.const []) hbody

/-- Discrete-logarithm adversary constructed from a single-step IPA adversary `A`: embeds `h` via
`(c, β)` into `2 * 2 ^ (k n + 1) + 1` IPA generators and, when `A` causes `ipaExtractStepWord` to
output `.relation relWord`, solves the linear equation `(c ⋅ relWord) * α + (β ⋅ relWord) = 0`. -/
@[expose] noncomputable def ipaStepToDLAdversary (k : ℕ → ℕ) (A : F.IPAStepAdversary)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let len := 2 ^ (k n + 1)
  let q := F.order input.1
  let cRaw ← OracleComp.replicate (2 * len + 1) (F.sampleExp n input.1)
  let βRaw ← OracleComp.replicate (2 * len + 1) (F.sampleExp n input.1)
  let cExps := cRaw.map (· % q)
  let βExps := βRaw.map (· % q)
  let gensWord := F.ipaEmbedGensFromExps input.1 len input.2 cExps βExps
  let tr ← A n (input.1, gensWord)
  return F.ipaStepGuessWord input.1 len cExps βExps tr

private theorem computableInPolyTime_len_step {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary :=
  (ComputableInPolyTime.unary_add.comp (hk.prod hk)).of_enc_eq fun n => by
    simp [Nat.pow_succ, Nat.mul_two]

/-- `ipaStepToDLAdversary k A` is uniform strict PPT whenever `A` is uniform strict PPT and
`n ↦ 2 ^ (k n)` is computable in unary polynomial time. -/
theorem isPPTOn_ipaStepToDLAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.ipaStepToDLAdversary k A input.1 input.2) := by
  let E0 := encProd encUnary (encProd F.encDesc encBits)
  let E1 := encProd E0 (encList encNat)
  let E2 := encProd E1 (encList encNat)
  let E3 := encProd E2 encIPAStepTranscriptWord
  have hk1 := computableInPolyTime_len_step hk
  have hcnt {γ : Type} {eg : γ ↪ List Bool} {nFn : γ → ℕ}
      (hn : ComputableInPolyTime nFn eg encUnary) :
      ComputableInPolyTime (fun p => 2 * 2 ^ (k (nFn p) + 1) + 1) eg encUnary :=
    have hl := hk1.comp hn
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (hl.prod hl)).of_enc_eq (fun _ => by
        simp [Nat.two_mul]) |>.prod (.const 1))
  have hc : IsPPTOn E0 (encList encNat)
      (fun p => OracleComp.replicate (2 * 2 ^ (k p.1 + 1) + 1) (F.sampleExp p.1 p.2.1)) :=
    (F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary _)
      ((ComputableInPolyTime.fst F.encDesc encBits).comp
        (ComputableInPolyTime.snd encUnary _))).replicate
      (hcnt (ComputableInPolyTime.fst encUnary _))
  have hβ : IsPPTOn E1 (encList encNat)
      (fun p => OracleComp.replicate (2 * 2 ^ (k p.1.1 + 1) + 1) (F.sampleExp p.1.1 p.1.2.1)) :=
    have hE1_0 := ComputableInPolyTime.fst E0 (encList encNat)
    have hE1_n := (ComputableInPolyTime.fst encUnary _).comp hE1_0
    have hE1_d := (ComputableInPolyTime.fst F.encDesc encBits).comp
      ((ComputableInPolyTime.snd encUnary _).comp hE1_0)
    (F.isPPTOn_sampleExp hE1_n hE1_d).replicate (hcnt hE1_n)
  have h2_1 := ComputableInPolyTime.fst E1 (encList encNat)
  have h2_0 := (ComputableInPolyTime.fst E0 (encList encNat)).comp h2_1
  have h2_n := (ComputableInPolyTime.fst encUnary _).comp h2_0
  have h2_d := (ComputableInPolyTime.fst F.encDesc encBits).comp
    ((ComputableInPolyTime.snd encUnary _).comp h2_0)
  have h2_h := (ComputableInPolyTime.snd F.encDesc encBits).comp
    ((ComputableInPolyTime.snd encUnary _).comp h2_0)
  have h2_q : ComputableInPolyTime (fun p => F.order p.1.1.2.1) E2 encNat :=
    F.computableInPolyTime_order.comp h2_d
  have hcRaw2 : ComputableInPolyTime (fun p => p.1.2) E2 (encList encNat) :=
    (ComputableInPolyTime.snd E0 (encList encNat)).comp h2_1
  have hβRaw2 : ComputableInPolyTime (fun p => p.2) E2 (encList encNat) :=
    ComputableInPolyTime.snd E1 (encList encNat)
  have hmodMap2 : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 % q.1)
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd encNat encNat)
      (ComputableInPolyTime.fst encNat encNat)
  have hc2 := ComputableInPolyTime.mapWith hmodMap2 h2_q hcRaw2
  have hβ2 := ComputableInPolyTime.mapWith hmodMap2 h2_q hβRaw2
  have hgens := F.computableInPolyTime_ipaEmbedGensFromExps h2_d (hk1.comp h2_n) h2_h hc2 hβ2
  have hAdv : IsPPTOn E2 encIPAStepTranscriptWord
      (fun p => A p.1.1.1 (p.1.1.2.1, F.ipaEmbedGensFromExps p.1.1.2.1 (2 ^ (k p.1.1.1 + 1))
        p.1.1.2.2 (p.1.2.map (· % F.order p.1.1.2.1))
        (p.2.map (· % F.order p.1.1.2.1)))) :=
    hA.preprocess (h2_n.prod (h2_d.prod hgens))
  have h3_2 := ComputableInPolyTime.fst E2 encIPAStepTranscriptWord
  have hfin := F.computableInPolyTime_ipaStepGuessWord (h2_d.comp h3_2)
    (hk1.comp (h2_n.comp h3_2)) (hc2.comp h3_2) (hβ2.comp h3_2)
    (ComputableInPolyTime.snd E2 encIPAStepTranscriptWord)
  have hprog := (hc.keep_input.bind (hβ.keep_input.bind hAdv.keep_input)).map hfin
  refine hprog.congr fun input => ?_
  dsimp only [ipaStepToDLAdversary]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind,
    PMF.bind_map]
  simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private noncomputable def ipaStepSoundIdealGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gens ← F.ipaIdealGensLaw d (2 ^ (k n + 1))
  let tr ← ProbComp.eval (A n (d, gens.toWord F d))
  return open Classical in
    decide (F.ipaStepTranscriptsProp d (k n) gens tr ∧ (F.ipaStepRelWord? d tr).isSome)

private noncomputable def ipaStepToDLIdealGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let len := 2 ^ (k n + 1)
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let c ← PMF.uniformOfFintype (Fin (2 * len + 1) → ZMod (F.order d))
  let β ← PMF.uniformOfFintype (Fin (2 * len + 1) → ZMod (F.order d))
  let gens := F.ipaEmbedExps d (α • F.generator d) len c β
  let tr ← ProbComp.eval (A n (d, gens.toWord F d))
  let guess := F.ipaStepGuessWord d len (List.ofFn fun j => (c j).val)
    (List.ofFn fun j => (β j).val) tr
  return decide ((ofBits guess : ZMod (F.order d)) = α)

private lemma pmf_bind_mono_add_const_on_support {α : Type*} (μ : PMF α) {f g : α → Game}
    {c : ℝ≥0∞} (hle : ∀ a ∈ μ.support, f a true ≤ g a true + c) :
    (μ.bind f) true ≤ (μ.bind g) true + c := by
  have hc : c = (μ.bind fun _ => PMF.pure true) true * c := by
    rw [PMF.bind_apply]
    simp only [PMF.pure_apply_self, mul_one]
    rw [PMF.tsum_coe, one_mul]
  rw [hc, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply]
  simp only [PMF.pure_apply_self, mul_one]
  rw [← ENNReal.tsum_mul_right, ← tsum_add]
  simp_rw [← mul_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (hle a ha) zero_le
  · simp only [(PMF.apply_eq_zero_iff μ a).mpr ha, zero_mul, zero_le]

private lemma pmf_bind_mono_add_const {α : Type*} (μ : PMF α) {f g : α → Game} {c : ℝ≥0∞}
    (hle : ∀ a, f a true ≤ g a true + c) :
    (μ.bind f) true ≤ (μ.bind g) true + c :=
  pmf_bind_mono_add_const_on_support μ fun a _ => hle a

private theorem advantage_ipaStepSoundGame_ideal_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) :
    Game.advantage (F.ipaStepSoundGame setup k A n) (F.ipaStepSoundIdealGame setup k A n) ≤
      (2 * 2 ^ (k n + 1) + 1 : ℝ≥0) / 2 ^ n := by
  classical
  dsimp only [ipaStepSoundGame, ipaStepSoundIdealGame]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  have hrew : ((F.ipaIdealGensLaw d (2 ^ (k n + 1))).map (fun gens => gens.toWord F d)).bind
      (fun gensWord => (ProbComp.eval (A n (d, gensWord))).bind fun tr =>
        PMF.pure (open Classical in decide
          (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k n + 1)),
            gens.toWord F d = gensWord ∧ F.ipaStepTranscriptsProp d (k n) gens tr ∧
            (F.ipaExtractStepWord d
              (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
              (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
              (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
              (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome))) =
      (F.ipaIdealGensLaw d (2 ^ (k n + 1))).bind fun gens =>
        (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
          PMF.pure (open Classical in decide (F.ipaStepTranscriptsProp d (k n) gens tr ∧
            (F.ipaStepRelWord? d tr).isSome)) := by
    rw [PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun gens _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun tr _ => ?_
    congr 1
    by_cases hQ : F.ipaStepTranscriptsProp d (k n) gens tr ∧ (F.ipaStepRelWord? d tr).isSome
    · have hQ' : F.ipaStepTranscriptsProp d (k n) gens tr ∧
          (F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
            (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
            (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
            (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome := by
        simpa only [ipaStepRelWord?] using hQ
      have hP : ∃ g : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k n + 1)),
          g.toWord F d = gens.toWord F d ∧ F.ipaStepTranscriptsProp d (k n) g tr ∧
          (F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
            (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
            (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
            (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome :=
        ⟨gens, rfl, hQ'⟩
      rw [decide_eq_true hP, decide_eq_true hQ]
    · have hnP : ¬ ∃ g : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k n + 1)),
          g.toWord F d = gens.toWord F d ∧ F.ipaStepTranscriptsProp d (k n) g tr ∧
          (F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
            (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
            (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
            (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome := by
        rintro ⟨g, hg, htr, hr⟩
        exact hQ ((F.toWord_injective d _ hg) ▸ ⟨htr, by simpa only [ipaStepRelWord?] using hr⟩)
      rw [decide_eq_false hnP, decide_eq_false hQ]
  change Game.advantage ((ProbComp.eval (F.ipaSampleGensWord n d (2 ^ (k n + 1)))).bind _) _ ≤ _
  rw [← hrew]
  exact (Game.closeTo_iff_advantage_le.mp ((F.closeTo_ipaSampleGensWord n d
    (2 ^ (k n + 1))).symm.bind_left _)).trans_eq (by push_cast; rfl)

private noncomputable def dlStepCont (d : F.Desc) (k n : ℕ) (A : F.IPAStepAdversary)
    (α : ZMod (F.order d)) (c β : Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d)) : Game := do
  let len := 2 ^ (k + 1)
  let cExps := List.ofFn fun j => (c j).val
  let βExps := List.ofFn fun j => (β j).val
  let gensWord := F.ipaEmbedGensFromExps d len (F.encode d (α • F.generator d)) cExps βExps
  let tr ← ProbComp.eval (A n (d, gensWord))
  return decide ((ofBits (F.ipaStepGuessWord d len cExps βExps tr) : ZMod (F.order d)) = α)

private theorem dlStepCont_ideal_eq (d : F.Desc) (k n : ℕ) (A : F.IPAStepAdversary)
    (α : ZMod (F.order d)) :
    ((PMF.uniformOfFintype (Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d))).bind fun c =>
      (PMF.uniformOfFintype (Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d))).bind fun β =>
        let gens := F.ipaEmbedExps d (α • F.generator d) (2 ^ (k + 1)) c β
        (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
          PMF.pure (decide ((ofBits (F.ipaStepGuessWord d (2 ^ (k + 1))
            (List.ofFn fun j => (c j).val) (List.ofFn fun j => (β j).val) tr) :
            ZMod (F.order d)) = α))) =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (2 * 2 ^ (k + 1) + 1)).bind fun c =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (2 * 2 ^ (k + 1) + 1)).bind fun β =>
          F.dlStepCont d k n A α c β := by
  simp only [PMF.iid_uniformOfFintype]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun β _ => ?_
  simp only [dlStepCont, F.ipaEmbedGensFromExps_ofFn, ZMod.natCast_zmod_val,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]

private theorem dlStepCont_prob_eq (d : F.Desc) (k : ℕ → ℕ) (A : F.IPAStepAdversary) (n : ℕ)
    (α : ZMod (F.order d)) :
    ((ProbComp.eval (F.ipaStepToDLAdversary k A n (d, F.encode d (α • F.generator d)))).bind
      fun guess => PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = α))) =
      (PMF.iid (ProbComp.eval (F.sampleExp n d)) (2 * 2 ^ (k n + 1) + 1)).bind fun c =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) (2 * 2 ^ (k n + 1) + 1)).bind fun β =>
          F.dlStepCont d (k n) n A α (fun j => (c j : ZMod (F.order d)))
            (fun j => (β j : ZMod (F.order d))) := by
  simp only [ipaStepToDLAdversary, dlStepCont, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_replicate_iid, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, List.map_ofFn, Function.comp_def]
  simp_rw [← ZMod.val_natCast]

private theorem advantage_dl_ipaStep_ideal_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) :
    Game.advantage (F.ipaStepToDLIdealGame setup k A n)
        (F.discreteLogGame setup (F.ipaStepToDLAdversary k A) n) ≤
      2 * (2 * 2 ^ (k n + 1) + 1 : ℝ≥0) / 2 ^ n := by
  classical
  dsimp only [ipaStepToDLIdealGame, discreteLogGame]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
    Game.advantage_bind_le_nnreal _ _ _ fun α => ?_
  set len := 2 * 2 ^ (k n + 1) + 1
  let hmid := (PMF.iid (ProbComp.eval (F.sampleExp n d)) len).bind fun c =>
    (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) len).bind fun β =>
      F.dlStepCont d (k n) n A α (fun j => (c j : ZMod (F.order d))) β
  have hb1 : Game.advantage
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) len).bind fun c =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) len).bind fun β =>
          F.dlStepCont d (k n) n A α c β)
      hmid ≤ (len : ℝ≥0) / 2 ^ n := by
    rw [Game.advantage_comm]
    exact F.advantage_bind_iid_sampleExp_le n d len fun c =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) len).bind fun β =>
        F.dlStepCont d (k n) n A α c β
  have hb2 : Game.advantage hmid
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) len).bind fun c =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) len).bind fun β =>
          F.dlStepCont d (k n) n A α (fun j => (c j : ZMod (F.order d)))
            (fun j => (β j : ZMod (F.order d)))) ≤ (len : ℝ≥0) / 2 ^ n :=
    Game.advantage_bind_le_nnreal _ _ _ fun c => by
      rw [Game.advantage_comm]
      exact F.advantage_bind_iid_sampleExp_le n d len fun β =>
        F.dlStepCont d (k n) n A α (fun j => (c j : ZMod (F.order d))) β
  change Game.advantage _ _ ≤ _
  rw [F.dlStepCont_ideal_eq d (k n) n A α, F.dlStepCont_prob_eq d k A n α]
  calc _ ≤ (len : ℝ≥0) / 2 ^ n + (len : ℝ≥0) / 2 ^ n :=
        (Game.advantage_triangle _ hmid _).trans (add_le_add hb1 hb2)
    _ = 2 * (2 * 2 ^ (k n + 1) + 1 : ℝ≥0) / 2 ^ n := by dsimp only [len]; push_cast; ring

private theorem ipaStepIdeal_embed_rew (d : F.Desc) (k n : ℕ) (A : F.IPAStepAdversary)
    (α : ZMod (F.order d)) :
    let U := PMF.uniformOfFintype (Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d))
    (U.bind fun c => U.bind fun β =>
      let gens := F.ipaEmbedExps d (α • F.generator d) (2 ^ (k + 1)) c β
      (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
        PMF.pure (decide ((ofBits (F.ipaStepGuessWord d (2 ^ (k + 1))
          (List.ofFn fun j => (c j).val) (List.ofFn fun j => (β j).val) tr) :
          ZMod (F.order d)) = α))) =
    (U.bind fun r =>
      let gens := F.ipaGensOfExps d (2 ^ (k + 1)) r
      (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
        U.bind fun c =>
          PMF.pure (decide ((ofBits (F.ipaStepGuessWord d (2 ^ (k + 1))
            (List.ofFn fun j => (c j).val) (List.ofFn fun j => (r j - c j * α).val) tr) :
            ZMod (F.order d)) = α))) := by
  intro U
  dsimp only [U]
  have hshift : ∀ c : Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d),
      ((PMF.uniformOfFintype (Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d))).bind fun β =>
        let gens := F.ipaEmbedExps d (α • F.generator d) (2 ^ (k + 1)) c β
        (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
          PMF.pure (decide ((ofBits (F.ipaStepGuessWord d (2 ^ (k + 1))
            (List.ofFn fun j => (c j).val) (List.ofFn fun j => (β j).val) tr) :
            ZMod (F.order d)) = α))) =
      ((PMF.uniformOfFintype (Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d))).bind fun r =>
        let gens := F.ipaGensOfExps d (2 ^ (k + 1)) r
        (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
          PMF.pure (decide ((ofBits (F.ipaStepGuessWord d (2 ^ (k + 1))
            (List.ofFn fun j => (c j).val) (List.ofFn fun j => (r j - c j * α).val) tr) :
            ZMod (F.order d)) = α))) := by
    intro c
    let ec : (Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d)) ≃
        (Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d)) :=
      { toFun := fun r j => r j - c j * α
        invFun := fun β j => c j * α + β j
        left_inv := fun r => funext fun j => by ring
        right_inv := fun β => funext fun j => by ring }
    rw [← Probability.PMF.uniformOfFintype_bind_equiv ec]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    have hsm : F.ipaEmbedExps d (α • F.generator d) (2 ^ (k + 1)) c (ec r) =
        F.ipaGensOfExps d (2 ^ (k + 1)) r := by
      rw [F.ipaEmbedExps_smul_generator]; congr 1; funext j; dsimp [ec]; ring
    rw [hsm]; rfl
  simp_rw [hshift]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  exact PMF.bind_comm _ _ _

open Classical in
private theorem ipaStepIdeal_point_le (d : F.Desc) (k : ℕ)
    (α : ZMod (F.order d)) (r : Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d))
    (tr : IPAStepTranscriptWord) :
    let len := 2 ^ (k + 1)
    let U := PMF.uniformOfFintype (Fin (2 * len + 1) → ZMod (F.order d))
    PMF.pure (decide (F.ipaStepTranscriptsProp d k (F.ipaGensOfExps d len r) tr ∧
        (F.ipaStepRelWord? d tr).isSome)) true ≤
      (U.bind fun c =>
        PMF.pure (decide ((ofBits (F.ipaStepGuessWord d len (List.ofFn fun j => (c j).val)
          (List.ofFn fun j => (r j - c j * α).val) tr) : ZMod (F.order d)) = α))) true +
      (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  intro len U
  by_cases hwin : F.ipaStepTranscriptsProp d k (F.ipaGensOfExps d len r) tr ∧
      (F.ipaStepRelWord? d tr).isSome
  · rw [decide_eq_true hwin, PMF.pure_apply_self]
    obtain ⟨⟨P, rnd, x, hx, _, _, _, _, hch, hws, hver⟩, hrel⟩ := hwin
    have hrw := F.ipaExtractStepWord_wordToWitness_tr d x tr hch hws
    dsimp only [ipaStepRelWord?, ipaStepGuessWord] at hrel ⊢
    simp_rw [hrw] at hrel ⊢
    cases hext : F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val
        (x 3).val.val (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 0 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 1 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 2 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 3 ⟨[], []⟩)).toWord with
    | witness _ =>
      rw [hext] at hrel
      simp only [IPAExtractResultWord.relation?, Option.isSome_none, Bool.false_eq_true] at hrel
    | relation relWord =>
      obtain ⟨rel, rfl⟩ := F.ipaExtractStepWord_relation_spec d (F.ipaGensOfExps d len r)
        P rnd x hx _ hver hext
      have hbad := prob_dot_eq_zero (ipaDecompFlat_ne_zero rel.nontrivial)
      have h1 : (1 : ℝ≥0∞) =
          (U.bind fun c => PMF.pure (decide (∑ j, c j * ipaDecompFlat len rel.coeffs j ≠ 0)))
            true +
          (U.bind fun c => PMF.pure (decide (∑ j, c j * ipaDecompFlat len rel.coeffs j = 0)))
            true := by
        simp only [PMF.bind_apply, PMF.pure_apply, true_eq_decide_iff]
        rw [← tsum_add]
        conv_lhs => rw [← PMF.tsum_coe U]
        refine tsum_congr fun c => ?_
        by_cases hc : ∑ j, c j * ipaDecompFlat len rel.coeffs j = 0 <;> simp [hc]
      rw [h1, hbad]
      gcongr
      refine Probability.PMF.bind_apply_mono_on_support _ _ fun c _ => ?_
      by_cases hc : ∑ j, c j * ipaDecompFlat len rel.coeffs j = 0
      · simp [hc]
      · have hcne : ∑ j : Fin (2 * len + 1), (((c j).val : ℕ) : ZMod (F.order d)) *
            ipaDecompFlat len rel.coeffs j ≠ 0 := by simpa [ZMod.natCast_zmod_val] using hc
        have hz : ipaBasisCommit (F.ipaEmbedExps d (α • F.generator d) len
            (fun j => ((c j).val : ZMod (F.order d)))
            (fun j => (((r j - c j * α).val : ℕ) : ZMod (F.order d)))) rel.coeffs = 0 := by
          rw [F.ipaEmbedExps_smul_generator]
          have hr : (fun j => (((c j).val : ℕ) : ZMod (F.order d)) * α +
              (((r j - c j * α).val : ℕ) : ZMod (F.order d))) = r := by funext j; simp
          rw [hr]; exact rel.sum_eq_zero
        have hdl := F.ipaDLFromRelWord_spec d α len (fun j => (c j).val)
          (fun j => (r j - c j * α).val) hz hcne
        have hdl' : ((IPAExtractResultWord.relation rel.coeffs.toWord).relation?.elim []
            fun relWord => F.ipaDLFromRelWord d len (List.ofFn fun j => (c j).val)
              (List.ofFn fun j => (r j - c j * α).val) relWord) =
            F.ipaDLFromRelWord d len (List.ofFn fun j => (c j).val)
              (List.ofFn fun j => (r j - c j * α).val) rel.coeffs.toWord := rfl
        rw [hdl', decide_eq_true hdl, PMF.pure_apply_self]
        exact PMF.coe_le_one _ true
  · simp [hwin]

open Classical in
private theorem ipaStepSoundIdeal_le_dlIdeal_d (d : F.Desc) (k : ℕ) (A : F.IPAStepAdversary)
    (n : ℕ) :
    ((F.ipaIdealGensLaw d (2 ^ (k + 1))).bind fun gens =>
        (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
          PMF.pure (decide (F.ipaStepTranscriptsProp d k gens tr ∧
            (F.ipaStepRelWord? d tr).isSome))) true ≤
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d))).bind fun c =>
          (PMF.uniformOfFintype (Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d))).bind fun β =>
            let gens := F.ipaEmbedExps d (α • F.generator d) (2 ^ (k + 1)) c β
            (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
              PMF.pure (decide ((ofBits (F.ipaStepGuessWord d (2 ^ (k + 1))
                (List.ofFn fun j => (c j).val) (List.ofFn fun j => (β j).val) tr) :
                ZMod (F.order d)) = α))) true +
      (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  set len := 2 ^ (k + 1)
  let U := PMF.uniformOfFintype (Fin (2 * len + 1) → ZMod (F.order d))
  have hfix (α : ZMod (F.order d)) :
      ((F.ipaIdealGensLaw d len).bind fun gens =>
        (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
          PMF.pure (decide (F.ipaStepTranscriptsProp d k gens tr ∧
            (F.ipaStepRelWord? d tr).isSome))) true ≤
      (U.bind fun r =>
        let gens := F.ipaGensOfExps d len r
        (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
          U.bind fun c =>
            PMF.pure (decide ((ofBits (F.ipaStepGuessWord d len (List.ofFn fun j => (c j).val)
              (List.ofFn fun j => (r j - c j * α).val) tr) : ZMod (F.order d)) = α))) true +
      (F.order d : ℝ≥0∞)⁻¹ := by
    simp only [ipaIdealGensLaw, PMF.bind_map]
    exact pmf_bind_mono_add_const U fun r =>
      pmf_bind_mono_add_const _ fun tr => F.ipaStepIdeal_point_le d k α r tr
  let p := ((F.ipaIdealGensLaw d len).bind fun gens =>
    (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
      PMF.pure (decide (F.ipaStepTranscriptsProp d k gens tr ∧
        (F.ipaStepRelWord? d tr).isSome))) true
  let rhs := ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    U.bind fun c => U.bind fun β =>
      let gens := F.ipaEmbedExps d (α • F.generator d) len c β
      (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
        PMF.pure (decide ((ofBits (F.ipaStepGuessWord d len (List.ofFn fun j => (c j).val)
          (List.ofFn fun j => (β j).val) tr) : ZMod (F.order d)) = α))) true +
    (F.order d : ℝ≥0∞)⁻¹
  calc p = ∑' α : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) α * p := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' α, PMF.uniformOfFintype (ZMod (F.order d)) α * ((U.bind fun c => U.bind fun β =>
          let gens := F.ipaEmbedExps d (α • F.generator d) len c β
          (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
            PMF.pure (decide ((ofBits (F.ipaStepGuessWord d len (List.ofFn fun j => (c j).val)
              (List.ofFn fun j => (β j).val) tr) : ZMod (F.order d)) = α))) true +
          (F.order d : ℝ≥0∞)⁻¹) := by
        refine tsum_le_tsum fun α => mul_le_mul_of_nonneg_left ?_ zero_le
        have hemb := congrArg (fun p : Game => p true) (F.ipaStepIdeal_embed_rew d k n A α).symm
        dsimp only at hemb
        exact (hfix α).trans_eq (congrArg (· + (F.order d : ℝ≥0∞)⁻¹) hemb)
    _ = rhs := by
        simp only [rhs, mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
          PMF.bind_apply]

/-- Concrete single-step 4-transcript computational soundness bound: `succProbability` of
`ipaStepSoundGame setup k A n` is at most the discrete-log success probability of
`ipaStepToDLAdversary k A` plus `1 / m + 3 * (2 * 2 ^ (k n + 1) + 1) / 2 ^ n` whenever every
supported group at `n` has order at least `m > 0`. -/
theorem succProbability_ipaStepSoundGame_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.ipaStepSoundGame setup k A n) : ℝ) ≤
      Game.succProbability (F.discreteLogGame setup (F.ipaStepToDLAdversary k A) n) +
        1 / m + 3 * (2 * 2 ^ (k n + 1) + 1 : ℝ) / 2 ^ n := by
  have h1 := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (F.advantage_ipaStepSoundGame_ideal_le setup k A n))
  have h3 := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (F.advantage_dl_ipaStep_ideal_le setup k A n))
  have h2_enn : F.ipaStepSoundIdealGame setup k A n true ≤
      F.ipaStepToDLIdealGame setup k A n true + (m : ℝ≥0∞)⁻¹ := by
    simp only [ipaStepSoundIdealGame, ipaStepToDLIdealGame, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_apply]
    have hinv : (m : ℝ≥0∞)⁻¹ = ∑' d, setup n d * (m : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hinv, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    by_cases hd : d ∈ (setup n).support
    · rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hle := F.ipaStepSoundIdeal_le_dlIdeal_d d (k n) A n
      exact hle.trans (add_le_add le_rfl (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hm d hd))))
    · simp [(PMF.apply_eq_zero_iff (setup n) d).mpr hd]
  have h2 : (Game.succProbability (F.ipaStepSoundIdealGame setup k A n) : ℝ) ≤
      Game.succProbability (F.ipaStepToDLIdealGame setup k A n) + 1 / m := by
    have hnn := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ true, ENNReal.inv_ne_top.mpr (by positivity)⟩)
      h2_enn
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ true) (ENNReal.inv_ne_top.mpr (by positivity)),
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at hnn
    simpa [Game.coe_succProbability] using hnn
  have hcalc : (Game.succProbability (F.ipaStepSoundGame setup k A n) : ℝ) ≤
      (Game.succProbability (F.discreteLogGame setup (F.ipaStepToDLAdversary k A) n) +
        (2 * (2 * 2 ^ (k n + 1) + 1 : ℝ≥0) / 2 ^ n : ℝ≥0)) + 1 / m +
      ((2 * 2 ^ (k n + 1) + 1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    linarith
  refine hcalc.trans_eq ?_
  push_cast; ring

/-- **Single-step 4-transcript soundness under `DiscreteLog`**: when every group in
`(setup n).support` has order at least `m n > 0` with `1 / m n` negligible and `n ↦ 2 ^ (k n)` is
computable in unary polynomial time, every uniform strict PPT adversary succeeds in
`ipaStepSoundGame` with negligible probability under `F.DiscreteLog setup`. -/
theorem DiscreteLog.negligible_ipaStepSoundGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0))
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaStepSoundGame setup k A n) := by
  have hdl := hDL _ (F.isPPTOn_ipaStepToDLAdversary hk hA)
  have hpk1 : Cslib.PolynomiallyBounded (fun n => 2 ^ (k n + 1)) := by
    simpa only [Nat.pow_succ, Nat.mul_comm] using
      (Cslib.PolynomiallyBounded.const 2).mul hk.polynomiallyBounded
  have hp : Cslib.PolynomiallyBounded (fun n => 3 * (2 * 2 ^ (k n + 1) + 1)) :=
    (Cslib.PolynomiallyBounded.const 3).mul
      (((Cslib.PolynomiallyBounded.const 2).mul hpk1).add (.const 1))
  have herr : Negligible fun n => ((3 * (2 * 2 ^ (k n + 1) + 1) : ℕ) : ℝ≥0) / 2 ^ n :=
    hp.negligible_div_two_pow
  have hbd (n : ℕ) : (Game.succProbability (F.ipaStepSoundGame setup k A n) : ℝ) ≤
      (Game.succProbability (F.discreteLogGame setup (F.ipaStepToDLAdversary k A) n) : ℝ) +
      ((1 / m n : ℝ≥0) : ℝ) +
      (((3 * (2 * 2 ^ (k n + 1) + 1) : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    have hle := F.succProbability_ipaStepSoundGame_le setup k A n (m n) (hm0 n) (hm n)
    refine hle.trans_eq ?_
    push_cast; ring
  negligible using hbd

end StepSoundness

section Round1TreeForking

variable (F : PrimeOrderGroupFamily)

/-- Two-stage malicious prover for the 1-round (`2 → 1`) Bulletproofs IPA protocol: `commit` sends
the claimed commitment word `P`, cross-terms `(L, R)`, and prover state, and `respond` answers a
scalar challenge with a length-`1` folded witness. -/
structure IPARound1Prover where
  /-- First-stage commitment `P`, cross-terms `(L, R)`, and saved state. -/
  commit : ℕ → F.Desc × IPAGensWord → ProbComp (List Bool × IPARoundWord × List Bool)
  /-- Second-stage response on saved state and challenge. -/
  respond : ℕ → F.Desc × IPAGensWord → List Bool → ℕ → ProbComp IPAWitnessWord

/-- Uniform strict PPT predicate for a 1-round malicious IPA prover. -/
@[expose] def IPARound1Prover.IsPPT {F : PrimeOrderGroupFamily} (P : F.IPARound1Prover) : Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord))
    (encProd encBits (encProd encIPARoundWord encBits)) (fun input => P.commit input.1 input.2) ∧
  IsPPTOn (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encProd encBits encNat))
    encIPAWitnessWord (fun input => P.respond input.1.1 input.1.2 input.2.1 input.2.2)

/-- Verification predicate asserting a valid 1-round (`2 → 1`) IPA opening transcript
`(targetWord, roundWord, x, wWord)` relative to length-`2` generator vector `gens`. -/
@[expose] noncomputable def ipaRound1AcceptProp (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (targetWord : List Bool) (roundWord : IPARoundWord)
    (x : (ZMod (F.order d))ˣ) (wWord : IPAWitnessWord) : Prop :=
  ∃ (target : F.Carrier d) (round : IPARound (F.Carrier d)),
    targetWord = F.encode d target ∧
    roundWord = round.toWord F d ∧
    wWord.a.length = 1 ∧
    wWord.b.length = 1 ∧
    ipaCommit (ipaFoldGenerators (k := 0) gens x) (wordToWitness (F.order d) 1 wWord) =
      ipaFoldTarget target round x

/-- A 1-round accepted transcript under `ipaRound1AcceptProp` satisfies the recursive 1-round
`ipaVerify` check and its word realization `ipaVerifyWord`. -/
theorem ipaRound1AcceptProp_iff_ipaVerify (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (target : F.Carrier d) (round : IPARound (F.Carrier d))
    (x : (ZMod (F.order d))ˣ) (wWord : IPAWitnessWord) :
    let w1 := wordToWitness (F.order d) 1 wWord
    let pf : IPAProof (ZMod (F.order d)) (F.Carrier d) 1 :=
      ⟨fun _ => round, w1.a 0, w1.b 0⟩
    ipaCommit (ipaFoldGenerators (k := 0) gens x) w1 = ipaFoldTarget target round x ↔
      ipaVerify gens target ![x] pf = true ∧
      F.ipaVerifyWord d (gens.toWord F d) (F.encode d target) [x.val.val]
        (pf.toWord F d) = true := by
  intro w1 pf
  have h1 : ipaCommit (ipaFoldGenerators (k := 0) gens x) w1 = ipaFoldTarget target round x ↔
      ipaVerify gens target ![x] pf = true := by
    have hgens : ipaFinalGens (k := 1) gens ![x] = ipaFoldGenerators (k := 0) gens x := rfl
    have htrg : ipaFinalTarget target pf.rounds ![x] = ipaFoldTarget target round x := rfl
    have hw : (⟨fun _ => pf.finalA, fun _ => pf.finalB⟩ : IPAWitness (ZMod (F.order d)) 1) =
        w1 := by
      ext i <;> fin_cases i <;> rfl
    simp only [ipaVerify, decide_eq_true_eq, hgens, htrg, hw]
  refine ⟨fun h => ?_, fun h => h1.mpr h.1⟩
  have hveq := F.ipaVerifyWord_toWord d gens target ![x] pf
  have hch : (List.ofFn fun i : Fin 1 => ((![x] i).val.val)) = [x.val.val] := rfl
  rw [hch] at hveq
  have hv := h1.mp h
  exact ⟨hv, hveq.trans hv⟩

/-- 1-round (`2 → 1`) interactive acceptance game: sample generators via `ipaSampleGensWord n d 2`,
run `P.commit`, draw a uniform nonzero challenge `x`, run `P.respond`, and accept under
`ipaRound1AcceptProp`. -/
@[expose] noncomputable def ipaRound1AcceptGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let (targetWord, roundWord, st) ← ProbComp.eval (P.commit n (d, gensWord))
  let x ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let wWord ← ProbComp.eval (P.respond n (d, gensWord) st x.val.val)
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      F.ipaRound1AcceptProp d gens targetWord roundWord x wWord)

/-- Run `P.commit` once and fork `P.respond` across four canonicalized fair-coin challenges
sampled with `F.sampleExp`. -/
@[expose] noncomputable def ipaRun4Forks (P : F.IPARound1Prover) (n : ℕ)
    (input : F.Desc × IPAGensWord) : ProbComp IPAStepTranscriptWord := do
  let (targetWord, roundWord, st) ← P.commit n input
  let xs ← OracleComp.replicate 4 (F.sampleExp n input.1)
  let q := F.order input.1
  let x0 := xs.getD 0 0 % q
  let x1 := xs.getD 1 0 % q
  let x2 := xs.getD 2 0 % q
  let x3 := xs.getD 3 0 % q
  let w0 ← P.respond n input st x0
  let w1 ← P.respond n input st x1
  let w2 ← P.respond n input st x2
  let w3 ← P.respond n input st x3
  return ⟨targetWord, roundWord, [x0, x1, x2, x3], [w0, w1, w2, w3]⟩

/-- Single-step adversary obtained by running `ipaRun4Forks P`. -/
@[expose] noncomputable def proverToStepAdversary (P : F.IPARound1Prover) : F.IPAStepAdversary :=
  F.ipaRun4Forks P

private theorem computableInPolyTime_ipaRun4Forks_fin :
    let S0 := ℕ × F.Desc × IPAGensWord
    let T0 := List Bool × IPARoundWord × List Bool
    let E0 := encProd encUnary (encProd F.encDesc encIPAGensWord)
    let encT0 := encProd encBits (encProd encIPARoundWord encBits)
    let E1 := encProd E0 encT0
    let E2 := encProd E1 (encList encNat)
    let E3 := encProd E2 encIPAWitnessWord
    let E4 := encProd E3 encIPAWitnessWord
    let E5 := encProd E4 encIPAWitnessWord
    let E6 := encProd E5 encIPAWitnessWord
    ComputableInPolyTime
      (fun q : (((((S0 × T0) × List ℕ) × IPAWitnessWord) × IPAWitnessWord) ×
          IPAWitnessWord) × IPAWitnessWord =>
        let s2 := q.1.1.1.1
        let xs := s2.2
        let s1 := s2.1
        let ord := F.order s1.1.2.1
        ⟨s1.2.1, s1.2.2.1,
          [xs.getD 0 0 % ord, xs.getD 1 0 % ord, xs.getD 2 0 % ord, xs.getD 3 0 % ord],
          [q.1.1.1.2, q.1.1.2, q.1.2, q.2]⟩)
      E6 encIPAStepTranscriptWord := by
  intro S0 T0 E0 encT0 E1 E2 E3 E4 E5 E6
  let S1 := S0 × T0
  let S2 := S1 × List ℕ
  let S3 := S2 × IPAWitnessWord
  let S4 := S3 × IPAWitnessWord
  let S5 := S4 × IPAWitnessWord
  have hs5 := ComputableInPolyTime.fst E5 encIPAWitnessWord
  have hw3 := ComputableInPolyTime.snd E5 encIPAWitnessWord
  have hs4 := (ComputableInPolyTime.fst E4 encIPAWitnessWord).comp hs5
  have hw2 := (ComputableInPolyTime.snd E4 encIPAWitnessWord).comp hs5
  have hs3 := (ComputableInPolyTime.fst E3 encIPAWitnessWord).comp hs4
  have hw1 := (ComputableInPolyTime.snd E3 encIPAWitnessWord).comp hs4
  have hs2 := (ComputableInPolyTime.fst E2 encIPAWitnessWord).comp hs3
  have hw0 := (ComputableInPolyTime.snd E2 encIPAWitnessWord).comp hs3
  have hxs := (ComputableInPolyTime.snd E1 (encList encNat)).comp hs2
  have hs1 := (ComputableInPolyTime.fst E1 (encList encNat)).comp hs2
  have hs0 := (ComputableInPolyTime.fst E0 encT0).comp hs1
  have ht0 := (ComputableInPolyTime.snd E0 encT0).comp hs1
  have htw := (ComputableInPolyTime.fst encBits (encProd encIPARoundWord encBits)).comp ht0
  have hrw := (ComputableInPolyTime.fst encIPARoundWord encBits).comp
    ((ComputableInPolyTime.snd encBits (encProd encIPARoundWord encBits)).comp ht0)
  have hd := (ComputableInPolyTime.fst F.encDesc encIPAGensWord).comp
    ((ComputableInPolyTime.snd encUnary (encProd F.encDesc encIPAGensWord)).comp hs0)
  have hq := F.computableInPolyTime_order.comp hd
  have hg (j : ℕ) := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.listGetDWithInput (fallback := 0) hxs (.const j)) hq
  have hc : ComputableInPolyTime (fun q : S5 × IPAWitnessWord =>
      [q.1.1.1.1.2.getD 0 0 % F.order q.1.1.1.1.1.1.2.1,
       q.1.1.1.1.2.getD 1 0 % F.order q.1.1.1.1.1.1.2.1,
       q.1.1.1.1.2.getD 2 0 % F.order q.1.1.1.1.1.1.2.1,
       q.1.1.1.1.2.getD 3 0 % F.order q.1.1.1.1.1.1.2.1]) E6 (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp ((hg 0).prod
      ((ComputableInPolyTime.cons encNat).comp ((hg 1).prod
        ((ComputableInPolyTime.cons encNat).comp ((hg 2).prod
          ((ComputableInPolyTime.cons encNat).comp ((hg 3).prod (.const []))))))))
  have hw : ComputableInPolyTime (fun q : S5 × IPAWitnessWord =>
      [q.1.1.1.2, q.1.1.2, q.1.2, q.2]) E6 (encList encIPAWitnessWord) :=
    (ComputableInPolyTime.cons encIPAWitnessWord).comp (hw0.prod
      ((ComputableInPolyTime.cons encIPAWitnessWord).comp (hw1.prod
        ((ComputableInPolyTime.cons encIPAWitnessWord).comp (hw2.prod
          ((ComputableInPolyTime.cons encIPAWitnessWord).comp (hw3.prod (.const []))))))))
  exact (encIPAStepTranscriptWord_mk_polyTime htw hrw hc hw).of_enc_eq fun _ => rfl

private theorem isPPTOn_ipaRun4Forks {P : F.IPARound1Prover} (hP : P.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAStepTranscriptWord
      (fun input => F.ipaRun4Forks P input.1 input.2) := by
  let E0 := encProd encUnary (encProd F.encDesc encIPAGensWord)
  let encT0 := encProd encBits (encProd encIPARoundWord encBits)
  let E1 := encProd E0 encT0
  let E2 := encProd E1 (encList encNat)
  let E3 := encProd E2 encIPAWitnessWord
  let E4 := encProd E3 encIPAWitnessWord
  have h1_0 := ComputableInPolyTime.fst E0 encT0
  have h1_n := (ComputableInPolyTime.fst encUnary (encProd F.encDesc encIPAGensWord)).comp h1_0
  have h1_d := (ComputableInPolyTime.fst F.encDesc encIPAGensWord).comp
    ((ComputableInPolyTime.snd encUnary (encProd F.encDesc encIPAGensWord)).comp h1_0)
  have hrep : IsPPTOn E1 (encList encNat)
      (fun p => OracleComp.replicate 4 (F.sampleExp p.1.1 p.1.2.1)) :=
    (F.isPPTOn_sampleExp h1_n h1_d).replicate (.const 4)
  have h2_1 := ComputableInPolyTime.fst E1 (encList encNat)
  have h2_0 := h1_0.comp h2_1
  have h2_t := (ComputableInPolyTime.snd E0 encT0).comp h2_1
  have h2_st := (ComputableInPolyTime.snd encIPARoundWord encBits).comp
    ((ComputableInPolyTime.snd encBits (encProd encIPARoundWord encBits)).comp h2_t)
  have h2_d := h1_d.comp h2_1
  have h2_q : ComputableInPolyTime (fun p : ((ℕ × F.Desc × IPAGensWord) ×
      (List Bool × IPARoundWord × List Bool)) × List ℕ => F.order p.1.1.2.1) E2 encNat :=
    F.computableInPolyTime_order.comp h2_d
  have h2_xs := ComputableInPolyTime.snd E1 (encList encNat)
  have hr (j : ℕ) : IsPPTOn E2 encIPAWitnessWord (fun p =>
      P.respond p.1.1.1 p.1.1.2 p.1.2.2.2 (p.2.getD j 0 % F.order p.1.1.2.1)) :=
    hP.2.preprocess (h2_0.prod (h2_st.prod
      (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.listGetDWithInput (fallback := 0) h2_xs (.const j)) h2_q)))
  have h01234 := hP.1.keep_input.bind (hrep.keep_input.bind ((hr 0).keep_input.bind
    (((hr 1).preprocess (ComputableInPolyTime.fst E2 encIPAWitnessWord)).keep_input.bind
      (((hr 2).preprocess ((ComputableInPolyTime.fst E2 encIPAWitnessWord).comp
        (ComputableInPolyTime.fst E3 encIPAWitnessWord))).keep_input.bind
          ((hr 3).preprocess ((ComputableInPolyTime.fst E2 encIPAWitnessWord).comp
            ((ComputableInPolyTime.fst E3 encIPAWitnessWord).comp
              (ComputableInPolyTime.fst E4 encIPAWitnessWord)))).keep_input))))
  have hmap := h01234.map F.computableInPolyTime_ipaRun4Forks_fin
  refine hmap.congr fun input => ?_
  dsimp only [ipaRun4Forks]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind,
    PMF.bind_map]
  simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- `proverToStepAdversary P` is uniform strict PPT whenever `P` is. -/
theorem isPPTOn_proverToStepAdversary {P : F.IPARound1Prover} (hP : P.IsPPT) :
    (F.proverToStepAdversary P).IsPPT :=
  F.isPPTOn_ipaRun4Forks hP

/-- Decidable check that `xs` consists of four challenges nonzero modulo `q` whose squares modulo
`q` are pairwise distinct. -/
@[expose] def ipaValid4ChallengesWord (q : ℕ) (xs : List ℕ) : Bool :=
  let m := xs.map fun x => x % q
  let sq := m.map fun x => (x * x) % q
  decide (xs.length = 4) &&
  m.all (fun x => decide (x ≠ 0)) &&
  decide (sq.getD 0 0 ≠ sq.getD 1 0) && decide (sq.getD 0 0 ≠ sq.getD 2 0) &&
  decide (sq.getD 0 0 ≠ sq.getD 3 0) && decide (sq.getD 1 0 ≠ sq.getD 2 0) &&
  decide (sq.getD 1 0 ≠ sq.getD 3 0) && decide (sq.getD 2 0 ≠ sq.getD 3 0)

private theorem computableInPolyTime_ipaValid4ChallengesWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {xs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => ipaValid4ChallengesWord (F.order (d a)) (xs a)) enc encBool := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hm := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd enc encNat)
      (hq.comp (ComputableInPolyTime.fst enc encNat)))
    ComputableInPolyTime.id' hxs
  have hsq := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.snd enc encNat)
        (ComputableInPolyTime.snd enc encNat))
      (hq.comp (ComputableInPolyTime.fst enc encNat)))
    ComputableInPolyTime.id' hm
  have hlen_xs := (ComputableInPolyTime.length encNat).comp hxs
  have hlen : ComputableInPolyTime (fun a => decide ((xs a).length = 4)) enc encBool :=
    (ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.unary_le' hlen_xs (.const 4)).prod
        (ComputableInPolyTime.unary_le' (.const 4) hlen_xs))).of_enc_eq fun a => by
      simp [Nat.le_antisymm_iff]
  have hall : ComputableInPolyTime (fun a =>
      (xs a |>.map fun x => x % F.order (d a)).all fun x => decide (x ≠ 0)) enc encBool :=
    (ComputableInPolyTime.allWith
      (ComputableInPolyTime.binary_pos.comp (ComputableInPolyTime.snd encBool encNat))
      (.const true) hm).of_enc_eq fun a => by
        congr 2; ext x; simp [Nat.pos_iff_ne_zero]
  have hg (j : ℕ) := ComputableInPolyTime.listGetDWithInput (fallback := 0) hsq (.const j)
  have hne (i j : ℕ) : ComputableInPolyTime
      (fun a => decide (((xs a |>.map fun x => x % F.order (d a)).map
        fun x => (x * x) % F.order (d a)).getD i 0 ≠
        ((xs a |>.map fun x => x % F.order (d a)).map
        fun x => (x * x) % F.order (d a)).getD j 0)) enc encBool :=
    (ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.binary_lt' (hg i) (hg j)).prod
        (ComputableInPolyTime.binary_lt' (hg j) (hg i)))).of_enc_eq fun a => by
      dsimp only [Function.comp_def]
      congr 1
      simp only [Nat.ne_iff_lt_or_gt, Bool.decide_or]
  let band {f g : α → Bool} (hf : ComputableInPolyTime f enc encBool)
      (hg : ComputableInPolyTime g enc encBool) :=
    ComputableInPolyTime.bool_and.comp (hf.prod hg)
  dsimp only [ipaValid4ChallengesWord]
  exact band (band (band (band (band (band (band hlen hall) (hne 0 1)) (hne 0 2)) (hne 0 3))
    (hne 1 2)) (hne 1 3)) (hne 2 3)

private theorem ipaValid4ChallengesWord_ofFn (q : ℕ) [NeZero q] (x : Fin 4 → (ZMod q)ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)) (xs : List ℕ) (hlen : xs.length = 4)
    (hch : ∀ j : Fin 4, (xs.getD j.val 0 : ZMod q) = (x j).val) :
    ipaValid4ChallengesWord q xs = true := by
  have hq1 : 1 < q := by
    have hpos := NeZero.pos q
    by_contra hle
    have hqeq : q = 1 := by omega
    subst hqeq
    exact hx (by decide : (0 : Fin 4) ≠ 1) (Subsingleton.elim _ _)
  have h10 : (1 : ZMod q) ≠ 0 := fun h => by
    have hv : ((1 : ℕ) : ZMod q).val = 0 := by
      simpa only [Nat.cast_one, ZMod.val_zero] using congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hq1] at hv
    exact Nat.one_ne_zero hv
  have hsq (j : Fin 4) : ((xs.getD j.val 0 % q) * (xs.getD j.val 0 % q)) % q =
      ((x j).val ^ 2).val := by
    have hv : (xs.getD j.val 0 % q : ℕ) = (x j).val.val := by
      have := congrArg ZMod.val (hch j)
      simpa [ZMod.val_natCast] using this
    rw [hv, ← ZMod.val_mul, sq]
  have hnz : (xs.map fun v => v % q).all (fun v => decide (v ≠ 0)) = true := by
    rw [List.all_eq_true]
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [List.mem_iff_getElem] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    have hi4 : i < 4 := hi.trans_eq hlen
    have h0 : (xs[i] : ZMod q) = (x ⟨i, hi4⟩).val := by
      have hch' := hch ⟨i, hi4⟩
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hch'
    simp only [decide_eq_true_eq]
    intro hmod
    have hz : ((x ⟨i, hi4⟩).val : ZMod q) = 0 := by
      rw [← h0, ← ZMod.natCast_mod, hmod, Nat.cast_zero]
    exact h10 (by simpa [hz] using (x ⟨i, hi4⟩).val_inv.symm)
  have hget : ∀ j : Fin 4, (((xs.map fun v => v % q).map fun v => (v * v) % q).getD j.val 0) =
      ((x j).val ^ 2).val := by
    intro j
    have hj : j.val < xs.length := j.isLt.trans_eq hlen.symm
    have hsqj := hsq j
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hsqj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some]
    exact hsqj
  have hp {i j : Fin 4} (hij : i ≠ j) : ((x i).val ^ 2).val ≠ ((x j).val ^ 2).val := by
    intro h; exact hx hij (ZMod.val_injective q h)
  have hget0 : (((xs.map fun v => v % q).map fun v => (v * v) % q).getD 0 0) =
      ((x 0).val ^ 2).val := hget 0
  have hget1 : (((xs.map fun v => v % q).map fun v => (v * v) % q).getD 1 0) =
      ((x 1).val ^ 2).val := hget 1
  have hget2 : (((xs.map fun v => v % q).map fun v => (v * v) % q).getD 2 0) =
      ((x 2).val ^ 2).val := hget 2
  have hget3 : (((xs.map fun v => v % q).map fun v => (v * v) % q).getD 3 0) =
      ((x 3).val ^ 2).val := hget 3
  simp only [ipaValid4ChallengesWord, hlen, decide_true, hnz, hget0, hget1, hget2, hget3,
    Bool.and_eq_true, decide_eq_true_eq, Bool.true_and, ne_eq]
  exact ⟨⟨⟨⟨⟨hp (i := 0) (j := 1) (by decide), hp (i := 0) (j := 2) (by decide)⟩,
    hp (i := 0) (j := 3) (by decide)⟩, hp (i := 1) (j := 2) (by decide)⟩,
    hp (i := 1) (j := 3) (by decide)⟩, hp (i := 2) (j := 3) (by decide)⟩

/-- 4-transcript tree-forking witness extractor for a 1-round (`2 → 1`) IPA prover: forks `P`
across four fair-coin challenges, checks `ipaValid4ChallengesWord`, and returns
`some (targetWord, wWord)` when `ipaExtractStepWord` outputs `.witness wWord`. -/
@[expose] noncomputable def ipaTreeExtract (P : F.IPARound1Prover) (n : ℕ)
    (input : F.Desc × IPAGensWord) : ProbComp (Option (List Bool × IPAWitnessWord)) := do
  let tr ← F.ipaRun4Forks P n input
  return if ipaValid4ChallengesWord (F.order input.1) tr.challenges then
    (F.ipaExtractStepWord input.1
      (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
      (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
      (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
      (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).witness?.map
      (fun wWord => (tr.target, wWord))
  else none

/-- `ipaTreeExtract P` is uniform strict PPT whenever `P` is. -/
theorem isPPTOn_ipaTreeExtract {P : F.IPARound1Prover} (hP : P.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encSilentOption (encProd encBits encIPAWitnessWord))
      (fun input => F.ipaTreeExtract P input.1 input.2) := by
  let E0 := encProd encUnary (encProd F.encDesc encIPAGensWord)
  let E1 := encProd E0 encIPAStepTranscriptWord
  have h1_0 := ComputableInPolyTime.fst E0 encIPAStepTranscriptWord
  have h1_tr := ComputableInPolyTime.snd E0 encIPAStepTranscriptWord
  have hd := (ComputableInPolyTime.fst F.encDesc encIPAGensWord).comp
    ((ComputableInPolyTime.snd encUnary (encProd F.encDesc encIPAGensWord)).comp h1_0)
  have hch := encIPAStepTranscriptWord_challenges_polyTime h1_tr
  have hws := encIPAStepTranscriptWord_witnesses_polyTime h1_tr
  have hvalid := F.computableInPolyTime_ipaValid4ChallengesWord hd hch
  have hwit := computableInPolyTime_ipaExtractWitness?
    (F.computableInPolyTime_tr_extractStepWord hd h1_tr)
  have hmap : ComputableInPolyTime (fun q : (ℕ × F.Desc × IPAGensWord) × IPAStepTranscriptWord =>
      (F.ipaExtractStepWord q.1.2.1
        (q.2.challenges.getD 0 0) (q.2.challenges.getD 1 0)
        (q.2.challenges.getD 2 0) (q.2.challenges.getD 3 0)
        (q.2.witnesses.getD 0 ⟨[], []⟩) (q.2.witnesses.getD 1 ⟨[], []⟩)
        (q.2.witnesses.getD 2 ⟨[], []⟩) (q.2.witnesses.getD 3 ⟨[], []⟩)).witness?.map
        (fun wWord => (q.2.target, wWord)))
      E1 (encSilentOption (encProd encBits encIPAWitnessWord)) :=
    ComputableInPolyTime.optionMapWithInput hwit
      ((encIPAStepTranscriptWord_target_polyTime
        (h1_tr.comp (ComputableInPolyTime.fst E1 encIPAWitnessWord))).prod
        (ComputableInPolyTime.snd E1 encIPAWitnessWord))
  have hfin := ComputableInPolyTime.ite' hvalid hmap (.const none)
  exact ((F.isPPTOn_ipaRun4Forks hP).map_with hfin).congr fun input => by
    dsimp only [ipaTreeExtract]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    rfl

/-- Extraction success game for `ipaTreeExtract`: runs `ipaTreeExtract P` on fresh length-`2`
generators and accepts when it returns `some (targetWord, wWord)` encoding a valid opening `w` for
`target`. -/
@[expose] noncomputable def ipaTreeExtractSuccGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let res ← ProbComp.eval (F.ipaTreeExtract P n (d, gensWord))
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      ∃ (targetWord : List Bool) (wWord : IPAWitnessWord),
        res = some (targetWord, wWord) ∧
        ∃ (target : F.Carrier d) (w : IPAWitness (ZMod (F.order d)) 2),
          F.encode d target = targetWord ∧ w.toWord = wWord ∧ ipaCommit gens w = target)

/-- Tree-extraction failure game for `ipaTreeExtract`: runs `ipaRun4Forks P` on fresh length-`2`
generators and accepts when all four forked transcripts pass verification with valid distinct-square
challenges yet `ipaExtractStepWord` returns `.relation` instead of a valid witness. -/
@[expose] noncomputable def ipaTreeExtractFailGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let tr ← ProbComp.eval (F.ipaRun4Forks P n (d, gensWord))
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      F.ipaStepTranscriptsProp d 0 gens tr ∧
      (F.ipaExtractStepWord d
        (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome)

/-- `ipaTreeExtractFailGame` is definitionally `ipaStepSoundGame` played by
`proverToStepAdversary P` at depth `0` (vector length `2`). -/
theorem ipaTreeExtractFailGame_eq_ipaStepSoundGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) :
    F.ipaTreeExtractFailGame setup P n =
      F.ipaStepSoundGame setup (fun _ => 0) (F.proverToStepAdversary P) n := rfl

/-- **1-round tree-extraction failure negligibility under `DiscreteLog`**: when every group in
`(setup n).support` has order at least `m n > 0` with `1 / m n` negligible, any uniform strict
PPT 1-round prover causes `ipaTreeExtractFailGame` with negligible probability under
`F.DiscreteLog setup`. -/
theorem DiscreteLog.negligible_ipaTreeExtractFailGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0))
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
  simp_rw [F.ipaTreeExtractFailGame_eq_ipaStepSoundGame]
  exact hDL.negligible_ipaStepSoundGame (k := fun _ => 0) (.const 1) hm0 hm hinv
    (F.isPPTOn_proverToStepAdversary hP)

private noncomputable def forkIdealGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let (targetWord, roundWord, st) ← ProbComp.eval (P.commit n (d, gensWord))
  let x0 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x1 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x2 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x3 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let w0 ← ProbComp.eval (P.respond n (d, gensWord) st x0.val.val)
  let w1 ← ProbComp.eval (P.respond n (d, gensWord) st x1.val.val)
  let w2 ← ProbComp.eval (P.respond n (d, gensWord) st x2.val.val)
  let w3 ← ProbComp.eval (P.respond n (d, gensWord) st x3.val.val)
  let xs : Fin 4 → (ZMod (F.order d))ˣ := ![x0, x1, x2, x3]
  let ws : Fin 4 → IPAWitnessWord := ![w0, w1, w2, w3]
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      Pairwise (fun i j => (xs i).val ^ 2 ≠ (xs j).val ^ 2) ∧
      ∀ j : Fin 4, F.ipaRound1AcceptProp d gens targetWord roundWord (xs j) (ws j))

private noncomputable def forkAllAcceptGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let (targetWord, roundWord, st) ← ProbComp.eval (P.commit n (d, gensWord))
  let x0 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x1 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x2 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x3 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let w0 ← ProbComp.eval (P.respond n (d, gensWord) st x0.val.val)
  let w1 ← ProbComp.eval (P.respond n (d, gensWord) st x1.val.val)
  let w2 ← ProbComp.eval (P.respond n (d, gensWord) st x2.val.val)
  let w3 ← ProbComp.eval (P.respond n (d, gensWord) st x3.val.val)
  let xs : Fin 4 → (ZMod (F.order d))ˣ := ![x0, x1, x2, x3]
  let ws : Fin 4 → IPAWitnessWord := ![w0, w1, w2, w3]
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      ∀ j : Fin 4, F.ipaRound1AcceptProp d gens targetWord roundWord (xs j) (ws j))

private noncomputable def forkProbGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let tr ← ProbComp.eval (F.ipaRun4Forks P n (d, gensWord))
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧ F.ipaStepTranscriptsProp d 0 gens tr)

private theorem pow_four_tsum_le {α : Type*} (μ : PMF α) {g : α → ℝ}
    (h0 : ∀ a, 0 ≤ g a) (h1 : ∀ a, g a ≤ 1) :
    (∑' a, (μ a).toReal * g a) ^ 4 ≤ ∑' a, (μ a).toReal * g a ^ 4 := by
  have hg0 : 0 ≤ ∑' a, (μ a).toReal * g a :=
    tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (h0 a)
  have hsq1 := Probability.PMF.sq_tsum_le_tsum_sq μ h0 h1
  have hsq2 := Probability.PMF.sq_tsum_le_tsum_sq μ
    (fun a => sq_nonneg (g a)) (fun a => pow_le_one₀ (h0 a) (h1 a))
  calc (∑' a, (μ a).toReal * g a) ^ 4
      = ((∑' a, (μ a).toReal * g a) ^ 2) ^ 2 := by ring
    _ ≤ (∑' a, (μ a).toReal * g a ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq1 2
    _ ≤ ∑' a, (μ a).toReal * (g a ^ 2) ^ 2 := hsq2
    _ = ∑' a, (μ a).toReal * g a ^ 4 := tsum_congr fun a => by ring

private lemma tsum_pmf_pull {α : Type*} (μ : PMF α) (a b : ℝ≥0∞) (f : α → ℝ≥0∞) :
    (∑' x, μ x * (a * f x * b)) = a * (∑' x, μ x * f x) * b := by
  calc _ = ∑' x, (a * b) * (μ x * f x) := tsum_congr fun x => by ring
    _ = (a * b) * ∑' x, μ x * f x := ENNReal.tsum_mul_left
    _ = a * (∑' x, μ x * f x) * b := by ring

private lemma pmf_bind_mono_add2 {α : Type*} (μ : PMF α) {f g h : α → Game}
    (hle : ∀ a, f a true ≤ g a true + h a true) :
    (μ.bind f) true ≤ (μ.bind g) true + (μ.bind h) true := by
  simp only [PMF.bind_apply, ← tsum_add, ← mul_add]
  exact tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (hle a) zero_le

private lemma pmf_bind_le_add6 {α : Type*} (μ : PMF α) {f g1 g2 g3 g4 g5 g6 : α → Game}
    (hle : ∀ a, f a true ≤
      g1 a true + g2 a true + g3 a true + g4 a true + g5 a true + g6 a true) :
    (μ.bind f) true ≤ (μ.bind g1) true + (μ.bind g2) true + (μ.bind g3) true +
      (μ.bind g4) true + (μ.bind g5) true + (μ.bind g6) true := by
  simp only [PMF.bind_apply, ← tsum_add, ← mul_add]
  exact tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (hle a) zero_le

private lemma pmf_bind_dite_false {α β : Type*} (μ : PMF α) (ν : PMF β)
    (P : α → Prop) [DecidablePred P] (k : (a : α) → ¬ P a → β → Game) :
    (μ.bind fun a => if h : P a then PMF.pure false else ν.bind (k a h)) =
      μ.bind fun a => ν.bind fun b => if h : P a then PMF.pure false else k a h b := by
  refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  by_cases ha : P a
  · simp [ha, PMF.bind_const]
  · simp [ha]

private lemma forkAllAccept_point_split
    (s : F.Desc × IPAGensWord × List Bool × IPARoundWord × List Bool)
    (x0 x1 x2 x3 : (ZMod (F.order s.1))ˣ) (w0 w1 w2 w3 : IPAWitnessWord) :
    let p (x : (ZMod (F.order s.1))ˣ) (w : IPAWitnessWord) : ℝ≥0∞ := open Classical in
      PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
        gens.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 x w)) true
    (PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
      gens.toWord F s.1 = s.2.1 ∧
      ∀ j : Fin 4, F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 (![x0, x1, x2, x3] j)
        (![w0, w1, w2, w3] j)))) true =
      p x0 w0 * p x1 w1 * p x2 w2 * p x3 w3 := by
  classical
  intro p
  have heq : (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
        gens.toWord F s.1 = s.2.1 ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 (![x0, x1, x2, x3] j)
          (![w0, w1, w2, w3] j)) ↔
      (∃ g0, g0.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 g0 s.2.2.1 s.2.2.2.1 x0 w0) ∧
      (∃ g1, g1.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 g1 s.2.2.1 s.2.2.2.1 x1 w1) ∧
      (∃ g2, g2.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 g2 s.2.2.1 s.2.2.2.1 x2 w2) ∧
      (∃ g3, g3.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 g3 s.2.2.1 s.2.2.2.1 x3 w3) := by
    constructor
    · rintro ⟨g0, hg0, hall⟩; exact ⟨⟨g0, hg0, hall 0⟩, ⟨g0, hg0, hall 1⟩, ⟨g0, hg0, hall 2⟩,
        ⟨g0, hg0, hall 3⟩⟩
    · rintro ⟨⟨g0, hg0, h0⟩, ⟨g1, hg1, h1'⟩, ⟨g2, hg2, h2'⟩, ⟨g3, hg3, h3'⟩⟩
      refine ⟨g0, hg0, fun j => ?_⟩
      fin_cases j
      · exact h0
      · rwa [F.toWord_injective s.1 2 (hg1.trans hg0.symm)] at h1'
      · rwa [F.toWord_injective s.1 2 (hg2.trans hg0.symm)] at h2'
      · rwa [F.toWord_injective s.1 2 (hg3.trans hg0.symm)] at h3'
  by_cases q0 : ∃ g0, g0.toWord F s.1 = s.2.1 ∧
      F.ipaRound1AcceptProp s.1 g0 s.2.2.1 s.2.2.2.1 x0 w0 <;>
    by_cases q1 : ∃ g1, g1.toWord F s.1 = s.2.1 ∧
      F.ipaRound1AcceptProp s.1 g1 s.2.2.1 s.2.2.2.1 x1 w1 <;>
    by_cases q2 : ∃ g2, g2.toWord F s.1 = s.2.1 ∧
      F.ipaRound1AcceptProp s.1 g2 s.2.2.1 s.2.2.2.1 x2 w2 <;>
    by_cases q3 : ∃ g3, g3.toWord F s.1 = s.2.1 ∧
      F.ipaRound1AcceptProp s.1 g3 s.2.2.1 s.2.2.2.1 x3 w3 <;>
    simp [p, heq, q0, q1, q2, q3]

private lemma forkAllAccept_tsum_pow_four {α : Type*} (U : PMF α) (f : α → ℝ≥0∞) :
    (∑' x0, U x0 * ∑' x1, U x1 * ∑' x2, U x2 * ∑' x3, U x3 * (f x0 * f x1 * f x2 * f x3)) =
      (∑' x, U x * f x) ^ 4 := by
  have u3 (x0 x1 x2 : α) :
      (∑' x3, U x3 * (f x0 * f x1 * f x2 * f x3)) = f x0 * f x1 * f x2 * ∑' x, U x * f x := by
    simpa only [mul_one] using tsum_pmf_pull U (f x0 * f x1 * f x2) 1 f
  have u2 (x0 x1 : α) :
      (∑' x2, U x2 * (f x0 * f x1 * f x2 * ∑' x, U x * f x)) =
        f x0 * f x1 * (∑' x, U x * f x) * ∑' x, U x * f x := by
    simpa only [mul_assoc] using tsum_pmf_pull U (f x0 * f x1) (∑' x, U x * f x) f
  have u1 (x0 : α) :
      (∑' x1, U x1 * (f x0 * f x1 * (∑' x, U x * f x) * ∑' x, U x * f x)) =
        f x0 * (∑' x, U x * f x) * (∑' x, U x * f x) * ∑' x, U x * f x := by
    simpa only [mul_assoc] using tsum_pmf_pull U (f x0) ((∑' x, U x * f x) * ∑' x, U x * f x) f
  simp_rw [u3, u2, u1]
  have u0 := tsum_pmf_pull U 1 ((∑' x, U x * f x) * (∑' x, U x * f x) * ∑' x, U x * f x) f
  calc _ = (∑' x, U x * f x) * ((∑' x, U x * f x) * (∑' x, U x * f x) * ∑' x, U x * f x) := by
        simpa only [one_mul, mul_assoc] using u0
    _ = (∑' x, U x * f x) ^ 4 := by ring

private theorem forkAllAccept_inner_eq_pow_four (P : F.IPARound1Prover) (n : ℕ)
    (s : F.Desc × IPAGensWord × List Bool × IPARoundWord × List Bool) :
    let acc (x : (ZMod (F.order s.1))ˣ) : Game := do
      let wWord ← ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x.val.val)
      return open Classical in decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
        gens.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 x wWord)
    ((PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x3 =>
      (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x0.val.val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x1.val.val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x2.val.val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x3.val.val)).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
        gens.toWord F s.1 = s.2.1 ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 (![x0, x1, x2, x3] j)
          (![w0, w1, w2, w3] j)))) true =
    (((PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind acc) true) ^ 4 := by
  classical
  intro acc
  let R := fun x : (ZMod (F.order s.1))ˣ =>
    ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x.val.val)
  let p (x : (ZMod (F.order s.1))ˣ) (w : IPAWitnessWord) : ℝ≥0∞ :=
    PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
      gens.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 x w)) true
  let f (x : (ZMod (F.order s.1))ˣ) : ℝ≥0∞ := ∑' w, R x w * p x w
  have hw (x0 x1 x2 x3 : (ZMod (F.order s.1))ˣ) :
      (∑' w0, R x0 w0 * ∑' w1, R x1 w1 * ∑' w2, R x2 w2 * ∑' w3, R x3 w3 *
        (p x0 w0 * p x1 w1 * p x2 w2 * p x3 w3)) = f x0 * f x1 * f x2 * f x3 := by
    have t3 : ∀ w0 w1 w2, (∑' w3, R x3 w3 * (p x0 w0 * p x1 w1 * p x2 w2 * p x3 w3)) =
        p x0 w0 * p x1 w1 * p x2 w2 * f x3 := fun w0 w1 w2 => by
      simpa only [mul_one] using tsum_pmf_pull (R x3) (p x0 w0 * p x1 w1 * p x2 w2) 1 (p x3)
    have t2 : ∀ w0 w1, (∑' w2, R x2 w2 * (p x0 w0 * p x1 w1 * p x2 w2 * f x3)) =
        p x0 w0 * p x1 w1 * f x2 * f x3 := fun w0 w1 => by
      simpa only [mul_assoc] using tsum_pmf_pull (R x2) (p x0 w0 * p x1 w1) (f x3) (p x2)
    have t1 : ∀ w0, (∑' w1, R x1 w1 * (p x0 w0 * p x1 w1 * f x2 * f x3)) =
        p x0 w0 * f x1 * f x2 * f x3 := fun w0 => by
      simpa only [mul_assoc] using tsum_pmf_pull (R x1) (p x0 w0) (f x2 * f x3) (p x1)
    simp_rw [t3, t2, t1]
    simpa only [one_mul, mul_assoc] using tsum_pmf_pull (R x0) 1 (f x1 * f x2 * f x3) (p x0)
  have hacc : ∀ x, (acc x) true = f x := fun x => by
    simp only [acc, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_apply, R, f, p]
  dsimp only [R, p] at hw
  simp only [PMF.bind_apply, F.forkAllAccept_point_split s]
  simp_rw [hw]
  rw [forkAllAccept_tsum_pow_four (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ) f]
  exact congrArg (· ^ 4) (tsum_congr fun x => congrArg (_ * ·) (hacc x).symm)

private theorem pow_four_ipaRound1AcceptGame_le_forkAll (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) :
    (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
      Game.succProbability (F.forkAllAcceptGame setup P n) := by
  classical
  let fst : PMF (F.Desc × IPAGensWord × List Bool × IPARoundWord × List Bool) := do
    let d ← setup n
    let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
    let (targetWord, roundWord, st) ← ProbComp.eval (P.commit n (d, gensWord))
    return (d, gensWord, targetWord, roundWord, st)
  let acc (s : F.Desc × IPAGensWord × List Bool × IPARoundWord × List Bool)
      (x : (ZMod (F.order s.1))ˣ) : Game := do
    let wWord ← ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x.val.val)
    return decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
      gens.toWord F s.1 = s.2.1 ∧
      F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 x wWord)
  let g (s : F.Desc × IPAGensWord × List Bool × IPARoundWord × List Bool) : ℝ :=
    (((PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind (acc s)) true).toReal
  have h1 : F.ipaRound1AcceptGame setup P n true =
      (fst.bind fun s => (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind (acc s)) true := by
    simp only [ipaRound1AcceptGame, fst, acc, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
  have hfork : (F.forkAllAcceptGame setup P n true).toReal =
      ∑' s, (fst s).toReal * g s ^ 4 := by
    have hf : F.forkAllAcceptGame setup P n =
        fst.bind fun s =>
          (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x0 =>
          (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x1 =>
          (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x2 =>
          (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x3 =>
          (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x0.val.val)).bind fun w0 =>
          (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x1.val.val)).bind fun w1 =>
          (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x2.val.val)).bind fun w2 =>
          (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x3.val.val)).bind fun w3 =>
          PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
            gens.toWord F s.1 = s.2.1 ∧
            ∀ j : Fin 4, F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1
              (![x0, x1, x2, x3] j) (![w0, w1, w2, w3] j))) := by
      simp only [forkAllAcceptGame, fst, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind]
    have hrew : F.forkAllAcceptGame setup P n true =
        ∑' s, fst s * ((((PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind (acc s)) true) ^ 4) := by
      rw [hf, PMF.bind_apply]
      exact tsum_congr fun s => congrArg (fst s * ·) (F.forkAllAccept_inner_eq_pow_four P n s)
    rw [hrew, ENNReal.tsum_toReal_eq]
    · simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]; rfl
    · intro s
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.pow_ne_top (PMF.apply_ne_top _ _))
  have hrhs1 : (F.ipaRound1AcceptGame setup P n true).toReal = ∑' s, (fst s).toReal * g s := by
    rw [h1, PMF.bind_apply, ENNReal.tsum_toReal_eq]
    · simp only [ENNReal.toReal_mul]; rfl
    · intro s; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp only [Game.coe_succProbability, hrhs1, hfork]
  exact pow_four_tsum_le fst (fun _ => ENNReal.toReal_nonneg)
    fun s => ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((PMF.coe_le_one _ true).trans_eq ENNReal.ofReal_one.symm)

private theorem badPair_uniformUnits_le (q : ℕ) [Fact q.Prime] (a : (ZMod q)ˣ) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun b =>
      PMF.pure (decide (a.val ^ 2 = b.val ^ 2))) true ≤
      (2 : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞) := by
  classical
  have hset : ∀ b : (ZMod q)ˣ, a.val ^ 2 = b.val ^ 2 → b = a ∨ b = -a := by
    intro b hb
    have hmul : (a.val - b.val) * (a.val + b.val) = 0 := by linear_combination hb
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (Units.ext (sub_eq_zero.mp h1).symm)
    · exact Or.inr (Units.ext (by simp only [Units.val_neg]; linear_combination h2))
  simp only [PMF.bind_apply, PMF.pure_apply, true_eq_decide_iff,
    Probability.PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient,
    Nat.totient_prime Fact.out, mul_ite, mul_one, mul_zero]
  have hcard : (Finset.univ.filter fun b : (ZMod q)ˣ => b = a ∨ b = -a).card ≤ 2 := by
    have hsub : (Finset.univ.filter fun b : (ZMod q)ˣ => b = a ∨ b = -a) ⊆ {a, -a} := by
      intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hb ⊢; exact hb
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hfin : (∑' b : (ZMod q)ˣ, if a.val ^ 2 = b.val ^ 2 then ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) ≤
      (2 : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype]
    calc ∑ b : (ZMod q)ˣ, (if a.val ^ 2 = b.val ^ 2 then ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0)
        ≤ ∑ b : (ZMod q)ˣ, (if b = a ∨ b = -a then ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases h : a.val ^ 2 = b.val ^ 2
          · simp [h, hset b h]
          · simp [h]
      _ = ((Finset.univ.filter fun b : (ZMod q)ˣ => b = a ∨ b = -a).card : ℝ≥0∞) *
            ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
      _ ≤ (2 : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le
  rwa [div_eq_mul_inv]

private theorem bind_pure_le_const {α : Type*} (μ : PMF α) {p : α → Game} {c : ℝ≥0∞}
    (h : ∀ a, p a true ≤ c) : (μ.bind p) true ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, μ a * p a true ≤ ∑' a, μ a * c :=
        tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

open Classical in
private lemma badFourPairs_pointwise {q : ℕ} (x0 x1 x2 x3 : (ZMod q)ˣ) :
    PMF.pure (decide (¬ Pairwise fun i j : Fin 4 =>
      ((![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2))) true ≤
      PMF.pure (decide (x0.val ^ 2 = x1.val ^ 2)) true +
      PMF.pure (decide (x0.val ^ 2 = x2.val ^ 2)) true +
      PMF.pure (decide (x0.val ^ 2 = x3.val ^ 2)) true +
      PMF.pure (decide (x1.val ^ 2 = x2.val ^ 2)) true +
      PMF.pure (decide (x1.val ^ 2 = x3.val ^ 2)) true +
      PMF.pure (decide (x2.val ^ 2 = x3.val ^ 2)) true := by
  have hsum6 (a b c d e f : ℝ≥0∞)
      (h : a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 ∨ e = 1 ∨ f = 1) : 1 ≤ a + b + c + d + e + f := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_self_add.trans (le_self_add.trans (le_self_add.trans
        (le_self_add.trans le_self_add)))
    · exact le_add_self.trans (le_self_add.trans (le_self_add.trans
        (le_self_add.trans le_self_add)))
    · exact le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
    · exact le_add_self.trans (le_self_add.trans le_self_add)
    · exact le_add_self.trans le_self_add
    · exact le_add_self
  by_cases h01 : x0.val ^ 2 = x1.val ^ 2
  · exact (PMF.coe_le_one _ true).trans (hsum6 _ _ _ _ _ _ (Or.inl (by simp [h01])))
  by_cases h02 : x0.val ^ 2 = x2.val ^ 2
  · exact (PMF.coe_le_one _ true).trans (hsum6 _ _ _ _ _ _ (Or.inr (Or.inl (by simp [h02]))))
  by_cases h03 : x0.val ^ 2 = x3.val ^ 2
  · exact (PMF.coe_le_one _ true).trans
      (hsum6 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by simp [h03])))))
  by_cases h12 : x1.val ^ 2 = x2.val ^ 2
  · exact (PMF.coe_le_one _ true).trans
      (hsum6 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h12]))))))
  by_cases h13 : x1.val ^ 2 = x3.val ^ 2
  · exact (PMF.coe_le_one _ true).trans
      (hsum6 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h13])))))))
  by_cases h23 : x2.val ^ 2 = x3.val ^ 2
  · exact (PMF.coe_le_one _ true).trans
      (hsum6 _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [h23])))))))
  have hp : Pairwise fun i j : Fin 4 =>
      (![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [h01, h02, h03, h12, h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03,
        Ne.symm h12, Ne.symm h13, Ne.symm h23] at hij ⊢
  simp [hp]

private lemma badFourPairs_pair_sums (q m : ℕ) [Fact q.Prime] (hm : m ≤ q) :
    let U := PMF.uniformOfFintype (ZMod q)ˣ
    ((U.bind fun x0 => U.bind fun x1 => U.bind fun _ => U.bind fun _ =>
        PMF.pure (decide (x0.val ^ 2 = x1.val ^ 2))) true +
      (U.bind fun x0 => U.bind fun _ => U.bind fun x2 => U.bind fun _ =>
        PMF.pure (decide (x0.val ^ 2 = x2.val ^ 2))) true +
      (U.bind fun x0 => U.bind fun _ => U.bind fun _ => U.bind fun x3 =>
        PMF.pure (decide (x0.val ^ 2 = x3.val ^ 2))) true +
      (U.bind fun _ => U.bind fun x1 => U.bind fun x2 => U.bind fun _ =>
        PMF.pure (decide (x1.val ^ 2 = x2.val ^ 2))) true +
      (U.bind fun _ => U.bind fun x1 => U.bind fun _ => U.bind fun x3 =>
        PMF.pure (decide (x1.val ^ 2 = x3.val ^ 2))) true +
      (U.bind fun _ => U.bind fun _ => U.bind fun x2 => U.bind fun x3 =>
        PMF.pure (decide (x2.val ^ 2 = x3.val ^ 2))) true) ≤
      (12 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) := by
  intro U
  have hq_ge : (2 : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) := by
    gcongr
  have h2 (a : (ZMod q)ˣ) : (U.bind fun b => PMF.pure (decide (a.val ^ 2 = b.val ^ 2))) true ≤
      (2 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) :=
    (badPair_uniformUnits_le q a).trans hq_ge
  have hp01 : (U.bind fun x0 => U.bind fun x1 => U.bind fun _ => U.bind fun _ =>
      PMF.pure (decide (x0.val ^ 2 = x1.val ^ 2))) true ≤ (2 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) :=
    bind_pure_le_const U fun x0 => by simpa [PMF.bind_const] using h2 x0
  have hp02 : (U.bind fun x0 => U.bind fun _ => U.bind fun x2 => U.bind fun _ =>
      PMF.pure (decide (x0.val ^ 2 = x2.val ^ 2))) true ≤ (2 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) :=
    bind_pure_le_const U fun x0 => bind_pure_le_const U fun _ => by
      simpa [PMF.bind_const] using h2 x0
  have hp03 : (U.bind fun x0 => U.bind fun _ => U.bind fun _ => U.bind fun x3 =>
      PMF.pure (decide (x0.val ^ 2 = x3.val ^ 2))) true ≤ (2 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) :=
    bind_pure_le_const U fun x0 => bind_pure_le_const U fun _ =>
      bind_pure_le_const U fun _ => h2 x0
  have hp12 : (U.bind fun _ => U.bind fun x1 => U.bind fun x2 => U.bind fun _ =>
      PMF.pure (decide (x1.val ^ 2 = x2.val ^ 2))) true ≤ (2 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) :=
    bind_pure_le_const U fun _ => bind_pure_le_const U fun x1 => by
      simpa [PMF.bind_const] using h2 x1
  have hp13 : (U.bind fun _ => U.bind fun x1 => U.bind fun _ => U.bind fun x3 =>
      PMF.pure (decide (x1.val ^ 2 = x3.val ^ 2))) true ≤ (2 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) :=
    bind_pure_le_const U fun _ => bind_pure_le_const U fun x1 =>
      bind_pure_le_const U fun _ => h2 x1
  have hp23 : (U.bind fun _ => U.bind fun _ => U.bind fun x2 => U.bind fun x3 =>
      PMF.pure (decide (x2.val ^ 2 = x3.val ^ 2))) true ≤ (2 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) :=
    bind_pure_le_const U fun _ => bind_pure_le_const U fun _ =>
      bind_pure_le_const U fun x2 => h2 x2
  calc _ ≤ 6 * ((2 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞)) := by
        have := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hp01 hp02) hp03) hp12)
          hp13) hp23
        refine this.trans_eq ?_; ring
    _ = (12 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) := by rw [mul_div_assoc']; norm_num

open Classical in
private theorem badFourPairs_units_le (q : ℕ) [Fact q.Prime] (m : ℕ) (hm : m ≤ q) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x3 =>
      PMF.pure (decide (¬ Pairwise fun i j : Fin 4 =>
        ((![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2)))) true ≤
      (12 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) := by
  classical
  let U := PMF.uniformOfFintype (ZMod q)ˣ
  refine le_trans ?_ (badFourPairs_pair_sums q m hm)
  exact pmf_bind_le_add6 U fun x0 => pmf_bind_le_add6 U fun x1 =>
    pmf_bind_le_add6 U fun x2 => pmf_bind_le_add6 U fun x3 =>
      badFourPairs_pointwise x0 x1 x2 x3

private theorem forkAll_le_forkIdeal_inner (P : F.IPARound1Prover) (n m : ℕ)
    (d : F.Desc) (hm : m ≤ F.order d) (gw : IPAGensWord) (targetWord : List Bool)
    (roundWord : IPARoundWord) (st : List Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x3 =>
      (ProbComp.eval (P.respond n (d, gw) st x0.val.val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st x1.val.val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st x2.val.val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st x3.val.val)).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp d gens targetWord roundWord (![x0, x1, x2, x3] j)
          (![w0, w1, w2, w3] j)))) true ≤
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x3 =>
      (ProbComp.eval (P.respond n (d, gw) st x0.val.val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st x1.val.val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st x2.val.val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st x3.val.val)).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        Pairwise (fun i j => (![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2) ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp d gens targetWord roundWord (![x0, x1, x2, x3] j)
          (![w0, w1, w2, w3] j)))) true +
    (12 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) := by
  classical
  have hbad := badFourPairs_units_le (F.order d) m hm
  refine le_trans ?_ (add_le_add le_rfl hbad)
  refine pmf_bind_mono_add2 _ fun x0 => ?_
  refine pmf_bind_mono_add2 _ fun x1 => ?_
  refine pmf_bind_mono_add2 _ fun x2 => ?_
  refine pmf_bind_mono_add2 _ fun x3 => ?_
  have hconst1 : PMF.pure (decide (¬ Pairwise fun i j : Fin 4 =>
      ((![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2))) true =
      ((ProbComp.eval (P.respond n (d, gw) st x0.val.val)).bind fun _ =>
        (ProbComp.eval (P.respond n (d, gw) st x1.val.val)).bind fun _ =>
        (ProbComp.eval (P.respond n (d, gw) st x2.val.val)).bind fun _ =>
        (ProbComp.eval (P.respond n (d, gw) st x3.val.val)).bind fun _ =>
        PMF.pure (decide (¬ Pairwise fun i j : Fin 4 =>
          ((![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2)))) true := by
    simp [PMF.bind_const]
  rw [hconst1]
  refine pmf_bind_mono_add2 _ fun w0 => ?_
  refine pmf_bind_mono_add2 _ fun w1 => ?_
  refine pmf_bind_mono_add2 _ fun w2 => ?_
  refine pmf_bind_mono_add2 _ fun w3 => ?_
  by_cases hp : Pairwise fun i j : Fin 4 =>
      (![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2
  · simp only [hp, true_and, not_true_eq_false, decide_false, PMF.pure_apply,
      Bool.true_eq_false, ↓reduceIte, add_zero, le_rfl]
  · simp only [hp, false_and, and_false, exists_false, decide_false, not_false_eq_true,
      decide_true, PMF.pure_apply_self, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
    split_ifs <;> norm_num

private theorem forkAll_le_forkIdeal_add (setup : ℕ → PMF F.Desc) (P : F.IPARound1Prover)
    (n m : ℕ) (hm1 : 1 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.forkAllAcceptGame setup P n) : ℝ) ≤
      Game.succProbability (F.forkIdealGame setup P n) + 12 / ((m : ℝ) - 1) := by
  classical
  have henn : F.forkAllAcceptGame setup P n true ≤
      F.forkIdealGame setup P n true + (12 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) := by
    dsimp only [forkAllAcceptGame, forkIdealGame]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine pmf_bind_mono_add_const_on_support (setup n) fun d hd =>
      pmf_bind_mono_add_const _ fun gw => pmf_bind_mono_add_const _ fun p => ?_
    rcases p with ⟨tw, rw, st⟩
    exact F.forkAll_le_forkIdeal_inner P n m d (hm d hd) gw tw rw st
  have hne : ((12 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofNat_ne_top (Nat.cast_ne_zero.mpr (by omega))
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ true, hne⟩) henn
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ true) hne, ENNReal.toReal_div,
    ENNReal.toReal_ofNat, ENNReal.toReal_natCast, Nat.cast_sub hm1.le, Nat.cast_one] at htr
  simpa [Game.coe_succProbability] using htr

private lemma ennreal_inv_sub_one_mul_le (q : ℕ) (hq2 : 2 ≤ q) (S : ℝ≥0∞)
    (hSle : S ≤ ((q - 1 : ℕ) : ℝ≥0∞)) :
    ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ * S ≤ (q : ℝ≥0∞)⁻¹ * S + (q : ℝ≥0∞)⁻¹ := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1_0 : ((q - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul_ne0 : (q : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞) ≠ 0 := mul_ne_zero hq0 hq1_0
  have hmul_netop : (q : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) (ENNReal.natCast_ne_top _)
  have hqsum : (q : ℝ≥0∞) = ((q - 1 : ℕ) : ℝ≥0∞) + 1 := by
    rw [show (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) from Nat.cast_one.symm, ← Nat.cast_add,
      Nat.sub_add_cancel (by omega)]
  have hL : (q : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞) * (((q - 1 : ℕ) : ℝ≥0∞)⁻¹ * S) =
      ((q - 1 : ℕ) : ℝ≥0∞) * S + S := by
    calc _ = (q : ℝ≥0∞) * (((q - 1 : ℕ) : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ * S) := by ring
      _ = (q : ℝ≥0∞) * S := by
          rw [ENNReal.mul_inv_cancel hq1_0 (ENNReal.natCast_ne_top _), one_mul]
      _ = (((q - 1 : ℕ) : ℝ≥0∞) + 1) * S := by rw [hqsum]
      _ = ((q - 1 : ℕ) : ℝ≥0∞) * S + S := by ring
  have hR : (q : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * S + (q : ℝ≥0∞)⁻¹) =
      ((q - 1 : ℕ) : ℝ≥0∞) * S + ((q - 1 : ℕ) : ℝ≥0∞) := by
    calc _ = ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ * S) +
          ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹) := by ring
      _ = ((q - 1 : ℕ) : ℝ≥0∞) * S + ((q - 1 : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.mul_inv_cancel hq0 (ENNReal.natCast_ne_top q), one_mul, mul_one]
  have hmul : (q : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞) * (((q - 1 : ℕ) : ℝ≥0∞)⁻¹ * S) ≤
      (q : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * S + (q : ℝ≥0∞)⁻¹) :=
    (hL.trans_le (add_le_add le_rfl hSle)).trans_eq hR.symm
  have hinv := mul_le_mul_of_nonneg_left hmul
    (zero_le : (0 : ℝ≥0∞) ≤ ((q : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞))⁻¹)
  have hcancel : ∀ x : ℝ≥0∞, ((q : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞))⁻¹ *
      ((q : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞) * x) = x := fun x => by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hmul_ne0 hmul_netop, one_mul]
  exact ((hcancel _).symm.trans_le hinv).trans_eq (hcancel _)

private theorem units_le_zmod_add_inv (q : ℕ) [Fact q.Prime] (k : (ZMod q)ˣ → Game) :
    (PMF.uniformOfFintype (ZMod q)ˣ).bind k true ≤
      (PMF.uniformOfFintype (ZMod q)).bind (fun x =>
        if hx : x = 0 then PMF.pure false else k (Units.mk0 x hx)) true +
      (q : ℝ≥0∞)⁻¹ := by
  classical
  set S : ℝ≥0∞ := ∑ u : (ZMod q)ˣ, k u true
  have hlhs : (PMF.uniformOfFintype (ZMod q)ˣ).bind k true = ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ * S := by
    simp only [PMF.bind_apply, Probability.PMF.uniformOfFintype_apply,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, tsum_fintype, ← Finset.mul_sum, S]
  have hsum_zmod : (∑ x : ZMod q,
      (if hx : x = 0 then PMF.pure false else k (Units.mk0 x hx)) true) = S := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod q)) _ (Finset.mem_univ 0)]
    have hz0 : (if hx : (0 : ZMod q) = 0 then PMF.pure false else k (Units.mk0 0 hx)) true = 0 :=
      by simp
    rw [hz0, add_zero]
    refine Finset.sum_bij (fun x hx => Units.mk0 x (Finset.ne_of_mem_erase hx))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Units.val h)
      (fun u _ => ⟨u.val, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
      fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hrhs : (PMF.uniformOfFintype (ZMod q)).bind (fun x =>
      if hx : x = 0 then PMF.pure false else k (Units.mk0 x hx)) true = (q : ℝ≥0∞)⁻¹ * S := by
    simp only [PMF.bind_apply, Probability.PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype,
      ← Finset.mul_sum, hsum_zmod]
  have hSle : S ≤ ((q - 1 : ℕ) : ℝ≥0∞) := by
    calc S ≤ ∑ _ : (ZMod q)ˣ, (1 : ℝ≥0∞) := Finset.sum_le_sum fun u _ => PMF.coe_le_one _ _
      _ = ((q - 1 : ℕ) : ℝ≥0∞) := by simp [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  rw [hlhs, hrhs]
  exact ennreal_inv_sub_one_mul_le q (Fact.out : q.Prime).two_le S hSle

private theorem units_four_le_zmod_four (q : ℕ) [Fact q.Prime]
    (k : (ZMod q)ˣ → (ZMod q)ˣ → (ZMod q)ˣ → (ZMod q)ˣ → Game) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x3 => k x0 x1 x2 x3) true ≤
    ((PMF.uniformOfFintype (ZMod q)).bind fun y0 =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y1 =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y2 =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y3 =>
      if h0 : y0 = 0 then PMF.pure false
      else if h1 : y1 = 0 then PMF.pure false
      else if h2 : y2 = 0 then PMF.pure false
      else if h3 : y3 = 0 then PMF.pure false
      else k (Units.mk0 y0 h0) (Units.mk0 y1 h1) (Units.mk0 y2 h2) (Units.mk0 y3 h3)) true +
    4 * (q : ℝ≥0∞)⁻¹ := by
  have step1 (u0 u1 u2 : (ZMod q)ˣ) := units_le_zmod_add_inv q (fun u3 => k u0 u1 u2 u3)
  have step2 (u0 u1 : (ZMod q)ˣ) :
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun x2 =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x3 => k u0 u1 x2 x3) true ≤
      ((PMF.uniformOfFintype (ZMod q)).bind fun y2 =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y3 =>
        if h2 : y2 = 0 then PMF.pure false else if h3 : y3 = 0 then PMF.pure false
        else k u0 u1 (Units.mk0 y2 h2) (Units.mk0 y3 h3)) true + 2 * (q : ℝ≥0∞)⁻¹ := by
    have s := units_le_zmod_add_inv q (fun u2 =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y3 =>
        if h3 : y3 = 0 then PMF.pure false else k u0 u1 u2 (Units.mk0 y3 h3))
    have s0 := pmf_bind_mono_add_const (PMF.uniformOfFintype (ZMod q)ˣ) fun x2 => step1 u0 u1 x2
    refine s0.trans ((add_le_add s le_rfl).trans_eq ?_)
    rw [pmf_bind_dite_false]; ring
  have step3 (u0 : (ZMod q)ˣ) :
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun x1 =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x2 =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x3 => k u0 x1 x2 x3) true ≤
      ((PMF.uniformOfFintype (ZMod q)).bind fun y1 =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y2 =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y3 =>
        if h1 : y1 = 0 then PMF.pure false else if h2 : y2 = 0 then PMF.pure false
        else if h3 : y3 = 0 then PMF.pure false
        else k u0 (Units.mk0 y1 h1) (Units.mk0 y2 h2) (Units.mk0 y3 h3)) true +
        3 * (q : ℝ≥0∞)⁻¹ := by
    have s := units_le_zmod_add_inv q (fun u1 =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y2 =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y3 =>
          if h2 : y2 = 0 then PMF.pure false else if h3 : y3 = 0 then PMF.pure false
          else k u0 u1 (Units.mk0 y2 h2) (Units.mk0 y3 h3))
    have s0 := pmf_bind_mono_add_const (PMF.uniformOfFintype (ZMod q)ˣ) fun x1 => step2 u0 x1
    refine s0.trans ((add_le_add s le_rfl).trans_eq ?_)
    simp_rw [pmf_bind_dite_false]; ring
  have s := units_le_zmod_add_inv q (fun u0 =>
    (PMF.uniformOfFintype (ZMod q)).bind fun y1 =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y2 =>
        (PMF.uniformOfFintype (ZMod q)).bind fun y3 =>
          if h1 : y1 = 0 then PMF.pure false else if h2 : y2 = 0 then PMF.pure false
          else if h3 : y3 = 0 then PMF.pure false
          else k u0 (Units.mk0 y1 h1) (Units.mk0 y2 h2) (Units.mk0 y3 h3))
  have s0 := pmf_bind_mono_add_const (PMF.uniformOfFintype (ZMod q)ˣ) fun x0 => step3 x0
  refine s0.trans ((add_le_add s le_rfl).trans_eq ?_)
  simp_rw [pmf_bind_dite_false]; ring

private theorem zmod_four_le_sampleExp_four (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun y0 =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y1 =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y2 =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y3 => k y0 y1 y2 y3) true ≤
    ((ProbComp.eval (F.sampleExp n d)).bind fun r0 =>
      (ProbComp.eval (F.sampleExp n d)).bind fun r1 =>
      (ProbComp.eval (F.sampleExp n d)).bind fun r2 =>
      (ProbComp.eval (F.sampleExp n d)).bind fun r3 =>
      k (r0 : ZMod (F.order d)) (r1 : ZMod (F.order d)) (r2 : ZMod (F.order d))
        (r3 : ZMod (F.order d))) true + (((4 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let U := PMF.uniformOfFintype (ZMod (F.order d))
  let S := ProbComp.eval (F.sampleExp n d)
  let G0 : Game := U.bind fun y0 => U.bind fun y1 => U.bind fun y2 => U.bind fun y3 =>
    k y0 y1 y2 y3
  let G1 : Game := S.bind fun r0 => U.bind fun y1 => U.bind fun y2 => U.bind fun y3 =>
    k (r0 : ZMod (F.order d)) y1 y2 y3
  let G2 : Game := S.bind fun r0 => S.bind fun r1 => U.bind fun y2 => U.bind fun y3 =>
    k (r0 : ZMod (F.order d)) (r1 : ZMod (F.order d)) y2 y3
  let G3 : Game := S.bind fun r0 => S.bind fun r1 => S.bind fun r2 => U.bind fun y3 =>
    k (r0 : ZMod (F.order d)) (r1 : ZMod (F.order d)) (r2 : ZMod (F.order d)) y3
  let G4 : Game := S.bind fun r0 => S.bind fun r1 => S.bind fun r2 => S.bind fun r3 =>
    k (r0 : ZMod (F.order d)) (r1 : ZMod (F.order d)) (r2 : ZMod (F.order d))
      (r3 : ZMod (F.order d))
  have h01 : Game.advantage G0 G1 ≤ (1 : ℝ≥0) / 2 ^ n := by
    rw [Game.advantage_comm]
    exact F.advantage_bind_sampleExp_le n d fun y0 =>
      U.bind fun y1 => U.bind fun y2 => U.bind fun y3 => k y0 y1 y2 y3
  have h12 : Game.advantage G1 G2 ≤ (1 : ℝ≥0) / 2 ^ n :=
    Game.advantage_bind_le_nnreal S _ _ fun r0 => by
      rw [Game.advantage_comm]
      exact F.advantage_bind_sampleExp_le n d fun y1 =>
        U.bind fun y2 => U.bind fun y3 => k (r0 : ZMod (F.order d)) y1 y2 y3
  have h23 : Game.advantage G2 G3 ≤ (1 : ℝ≥0) / 2 ^ n :=
    Game.advantage_bind_le_nnreal S _ _ fun r0 =>
      Game.advantage_bind_le_nnreal S _ _ fun r1 => by
        rw [Game.advantage_comm]
        exact F.advantage_bind_sampleExp_le n d fun y2 =>
          U.bind fun y3 => k (r0 : ZMod (F.order d)) (r1 : ZMod (F.order d)) y2 y3
  have h34 : Game.advantage G3 G4 ≤ (1 : ℝ≥0) / 2 ^ n :=
    Game.advantage_bind_le_nnreal S _ _ fun r0 =>
      Game.advantage_bind_le_nnreal S _ _ fun r1 =>
        Game.advantage_bind_le_nnreal S _ _ fun r2 => by
          rw [Game.advantage_comm]
          exact F.advantage_bind_sampleExp_le n d fun y3 =>
            k (r0 : ZMod (F.order d)) (r1 : ZMod (F.order d)) (r2 : ZMod (F.order d)) y3
  have hadv : Game.advantage G0 G4 ≤ (4 : ℝ≥0) / 2 ^ n := by
    calc Game.advantage G0 G4
        ≤ Game.advantage G0 G1 + Game.advantage G1 G4 := Game.advantage_triangle G0 G1 G4
      _ ≤ Game.advantage G0 G1 + (Game.advantage G1 G2 + Game.advantage G2 G4) :=
          add_le_add le_rfl (Game.advantage_triangle G1 G2 G4)
      _ ≤ Game.advantage G0 G1 + (Game.advantage G1 G2 +
            (Game.advantage G2 G3 + Game.advantage G3 G4)) :=
          add_le_add le_rfl (add_le_add le_rfl (Game.advantage_triangle G2 G3 G4))
      _ ≤ (1 : ℝ≥0) / 2 ^ n + ((1 : ℝ≥0) / 2 ^ n +
            ((1 : ℝ≥0) / 2 ^ n + (1 : ℝ≥0) / 2 ^ n)) :=
          add_le_add h01 (add_le_add h12 (add_le_add h23 h34))
      _ = (4 : ℝ≥0) / 2 ^ n := by ring
  exact (Game.apply_true_le_of_advantage_le hadv).1

private theorem forkIdeal_le_forkProb_inner (P : F.IPARound1Prover) (n : ℕ)
    (d : F.Desc) (gw : IPAGensWord) (tw : List Bool) (rw : IPARoundWord) (st : List Bool)
    (y0 y1 y2 y3 : ℕ) (h0 : (y0 : ZMod (F.order d)) ≠ 0) (h1 : (y1 : ZMod (F.order d)) ≠ 0)
    (h2 : (y2 : ZMod (F.order d)) ≠ 0) (h3 : (y3 : ZMod (F.order d)) ≠ 0) :
    let u0 := Units.mk0 (y0 : ZMod (F.order d)) h0
    let u1 := Units.mk0 (y1 : ZMod (F.order d)) h1
    let u2 := Units.mk0 (y2 : ZMod (F.order d)) h2
    let u3 := Units.mk0 (y3 : ZMod (F.order d)) h3
    ((ProbComp.eval (P.respond n (d, gw) st u0.val.val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st u1.val.val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st u2.val.val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st u3.val.val)).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        Pairwise (fun i j => (![u0, u1, u2, u3] i).val ^ 2 ≠ (![u0, u1, u2, u3] j).val ^ 2) ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw (![u0, u1, u2, u3] j)
          (![w0, w1, w2, w3] j)))) true ≤
    ((ProbComp.eval (P.respond n (d, gw) st (y0 % F.order d))).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st (y1 % F.order d))).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st (y2 % F.order d))).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st (y3 % F.order d))).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        F.ipaStepTranscriptsProp d 0 gens
          ⟨tw, rw, [y0 % F.order d, y1 % F.order d, y2 % F.order d, y3 % F.order d],
            [w0, w1, w2, w3]⟩))) true := by
  classical
  have hval (y : ℕ) (hy : (y : ZMod (F.order d)) ≠ 0) :
      (Units.mk0 (y : ZMod (F.order d)) hy).val.val = y % F.order d := by
    simp [ZMod.val_natCast]
  simp only [hval]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun w0 _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun w1 _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun w2 _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun w3 _ => ?_
  by_cases hpre : ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gw ∧
      Pairwise (fun i j => (![Units.mk0 (y0 : ZMod (F.order d)) h0,
        Units.mk0 (y1 : ZMod (F.order d)) h1, Units.mk0 (y2 : ZMod (F.order d)) h2,
        Units.mk0 (y3 : ZMod (F.order d)) h3] i).val ^ 2 ≠
        (![Units.mk0 (y0 : ZMod (F.order d)) h0, Units.mk0 (y1 : ZMod (F.order d)) h1,
          Units.mk0 (y2 : ZMod (F.order d)) h2,
          Units.mk0 (y3 : ZMod (F.order d)) h3] j).val ^ 2) ∧
      ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw
        (![Units.mk0 (y0 : ZMod (F.order d)) h0, Units.mk0 (y1 : ZMod (F.order d)) h1,
          Units.mk0 (y2 : ZMod (F.order d)) h2,
          Units.mk0 (y3 : ZMod (F.order d)) h3] j) (![w0, w1, w2, w3] j)
  · rw [decide_eq_true hpre, PMF.pure_apply_self]
    obtain ⟨gens, hgens, hx, hall⟩ := hpre
    obtain ⟨t0, r0, ht0, hr0, ha0, hb0, hv0⟩ := hall 0
    obtain ⟨t1, r1, ht1, hr1, ha1, hb1, hv1⟩ := hall 1
    obtain ⟨t2, r2, ht2, hr2, ha2, hb2, hv2⟩ := hall 2
    obtain ⟨t3, r3, ht3, hr3, ha3, hb3, hv3⟩ := hall 3
    have hteq : t1 = t0 ∧ t2 = t0 ∧ t3 = t0 :=
      ⟨F.encode_injective d (ht1.symm.trans ht0), F.encode_injective d (ht2.symm.trans ht0),
       F.encode_injective d (ht3.symm.trans ht0)⟩
    have hreq : r1 = r0 ∧ r2 = r0 ∧ r3 = r0 := by
      have inj : ∀ a b : IPARound (F.Carrier d), a.toWord F d = b.toWord F d → a = b := by
        rintro ⟨la, ra⟩ ⟨lb, rb⟩ hab
        simp only [IPARound.toWord, IPARoundWord.mk.injEq] at hab
        rw [F.encode_injective d hab.1, F.encode_injective d hab.2]
      exact ⟨inj _ _ (hr1.symm.trans hr0), inj _ _ (hr2.symm.trans hr0),
        inj _ _ (hr3.symm.trans hr0)⟩
    suffices hs : F.ipaStepTranscriptsProp d 0 gens
        ⟨tw, rw, [y0 % F.order d, y1 % F.order d, y2 % F.order d, y3 % F.order d],
          [w0, w1, w2, w3]⟩ by
      rw [decide_eq_true ⟨gens, hgens, hs⟩, PMF.pure_apply_self]
    refine ⟨t0, r0, ![Units.mk0 (y0 : ZMod (F.order d)) h0,
      Units.mk0 (y1 : ZMod (F.order d)) h1, Units.mk0 (y2 : ZMod (F.order d)) h2,
      Units.mk0 (y3 : ZMod (F.order d)) h3], hx, ht0, hr0, rfl, rfl,
      (fun j => by fin_cases j <;> simp [ZMod.natCast_mod]),
      (fun j => by
        fin_cases j
        · exact ⟨ha0, hb0⟩
        · exact ⟨ha1, hb1⟩
        · exact ⟨ha2, hb2⟩
        · exact ⟨ha3, hb3⟩),
      fun j => by
        fin_cases j
        · exact hv0
        · simpa [hteq.1, hreq.1] using hv1
        · simpa [hteq.2.1, hreq.2.1] using hv2
        · simpa [hteq.2.2, hreq.2.2] using hv3⟩
  · rw [decide_eq_false hpre, PMF.pure_apply]
    simp only [Bool.true_eq_false, ↓reduceIte, zero_le]

private lemma forkProb_replicate_eq (P : F.IPARound1Prover) (n : ℕ) (d : F.Desc)
    (gw : IPAGensWord) (tw : List Bool) (rw : IPARoundWord) (st : List Bool) :
    ((ProbComp.eval (F.sampleExp n d)).bind fun y0 =>
      (ProbComp.eval (F.sampleExp n d)).bind fun y1 =>
      (ProbComp.eval (F.sampleExp n d)).bind fun y2 =>
      (ProbComp.eval (F.sampleExp n d)).bind fun y3 =>
      (ProbComp.eval (P.respond n (d, gw) st (y0 % F.order d))).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st (y1 % F.order d))).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st (y2 % F.order d))).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st (y3 % F.order d))).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens
          ⟨tw, rw, [y0 % F.order d, y1 % F.order d, y2 % F.order d, y3 % F.order d],
            [w0, w1, w2, w3]⟩))) =
    ((ProbComp.eval (OracleComp.replicate 4 (F.sampleExp n d))).bind fun xs =>
      (ProbComp.eval (P.respond n (d, gw) st (xs.getD 0 0 % F.order d))).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st (xs.getD 1 0 % F.order d))).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st (xs.getD 2 0 % F.order d))).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st (xs.getD 3 0 % F.order d))).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens
          ⟨tw, rw, [xs.getD 0 0 % F.order d, xs.getD 1 0 % F.order d,
            xs.getD 2 0 % F.order d, xs.getD 3 0 % F.order d], [w0, w1, w2, w3]⟩))) := by
  rw [OracleComp.replicate_succ 3, OracleComp.replicate_succ 2, OracleComp.replicate_succ 1,
    OracleComp.replicate_succ 0, OracleComp.replicate_zero]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind,
    PMF.bind_map, PMF.pure_bind]
  rfl

private lemma forkIdeal_le_forkProb_sample_step (P : F.IPARound1Prover) (n : ℕ) (d : F.Desc)
    (gw : IPAGensWord) (tw : List Bool) (rw : IPARoundWord) (st : List Bool) :
    ((ProbComp.eval (F.sampleExp n d)).bind fun r0 =>
      (ProbComp.eval (F.sampleExp n d)).bind fun r1 =>
      (ProbComp.eval (F.sampleExp n d)).bind fun r2 =>
      (ProbComp.eval (F.sampleExp n d)).bind fun r3 =>
      if h0 : (r0 : ZMod (F.order d)) = 0 then PMF.pure false
      else if h1' : (r1 : ZMod (F.order d)) = 0 then PMF.pure false
      else if h2' : (r2 : ZMod (F.order d)) = 0 then PMF.pure false
      else if h3 : (r3 : ZMod (F.order d)) = 0 then PMF.pure false
      else
        (ProbComp.eval (P.respond n (d, gw) st
          (Units.mk0 (r0 : ZMod (F.order d)) h0).val.val)).bind fun w0 =>
        (ProbComp.eval (P.respond n (d, gw) st
          (Units.mk0 (r1 : ZMod (F.order d)) h1').val.val)).bind fun w1 =>
        (ProbComp.eval (P.respond n (d, gw) st
          (Units.mk0 (r2 : ZMod (F.order d)) h2').val.val)).bind fun w2 =>
        (ProbComp.eval (P.respond n (d, gw) st
          (Units.mk0 (r3 : ZMod (F.order d)) h3).val.val)).bind fun w3 =>
        PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
          gens.toWord F d = gw ∧
          Pairwise (fun i j => (![Units.mk0 _ h0, Units.mk0 _ h1', Units.mk0 _ h2',
            Units.mk0 _ h3] i).val ^ 2 ≠ (![Units.mk0 _ h0, Units.mk0 _ h1',
              Units.mk0 _ h2', Units.mk0 _ h3] j).val ^ 2) ∧
          ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw (![Units.mk0 _ h0, Units.mk0 _ h1',
            Units.mk0 _ h2', Units.mk0 _ h3] j) (![w0, w1, w2, w3] j)))) true ≤
      ((ProbComp.eval (OracleComp.replicate 4 (F.sampleExp n d))).bind fun xs =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 0 0 % F.order d))).bind fun w0 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 1 0 % F.order d))).bind fun w1 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 2 0 % F.order d))).bind fun w2 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 3 0 % F.order d))).bind fun w3 =>
        PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
          gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens
            ⟨tw, rw, [xs.getD 0 0 % F.order d, xs.getD 1 0 % F.order d,
              xs.getD 2 0 % F.order d, xs.getD 3 0 % F.order d], [w0, w1, w2, w3]⟩))) true := by
  classical
  rw [← F.forkProb_replicate_eq P n d gw tw rw st]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun r0 _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun r1 _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun r2 _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun r3 _ => ?_
  split_ifs with h0 h1' h2' h3'
  · simp
  · simp
  · simp
  · simp
  · exact F.forkIdeal_le_forkProb_inner P n d gw tw rw st r0 r1 r2 r3 h0 h1' h2' h3'

private lemma forkIdeal_le_forkProb_step (P : F.IPARound1Prover) (n m : ℕ) (d : F.Desc)
    (hm : m ≤ F.order d) (gw : IPAGensWord) (tw : List Bool) (rw : IPARoundWord) (st : List Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x3 =>
      (ProbComp.eval (P.respond n (d, gw) st x0.val.val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st x1.val.val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st x2.val.val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st x3.val.val)).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        Pairwise (fun i j => (![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2) ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw (![x0, x1, x2, x3] j)
          (![w0, w1, w2, w3] j)))) true ≤
      ((ProbComp.eval (OracleComp.replicate 4 (F.sampleExp n d))).bind fun xs =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 0 0 % F.order d))).bind fun w0 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 1 0 % F.order d))).bind fun w1 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 2 0 % F.order d))).bind fun w2 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 3 0 % F.order d))).bind fun w3 =>
        PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
          gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens
            ⟨tw, rw, [xs.getD 0 0 % F.order d, xs.getD 1 0 % F.order d,
              xs.getD 2 0 % F.order d, xs.getD 3 0 % F.order d], [w0, w1, w2, w3]⟩))) true +
      (4 * (m : ℝ≥0∞)⁻¹ + (((4 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  classical
  have h1 := units_four_le_zmod_four (F.order d) fun u0 u1 u2 u3 =>
    (ProbComp.eval (P.respond n (d, gw) st u0.val.val)).bind fun w0 =>
    (ProbComp.eval (P.respond n (d, gw) st u1.val.val)).bind fun w1 =>
    (ProbComp.eval (P.respond n (d, gw) st u2.val.val)).bind fun w2 =>
    (ProbComp.eval (P.respond n (d, gw) st u3.val.val)).bind fun w3 =>
    PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gw ∧
      Pairwise (fun i j => (![u0, u1, u2, u3] i).val ^ 2 ≠ (![u0, u1, u2, u3] j).val ^ 2) ∧
      ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw (![u0, u1, u2, u3] j)
        (![w0, w1, w2, w3] j)))
  have h2 := F.zmod_four_le_sampleExp_four n d fun z0 z1 z2 z3 =>
    if h0 : z0 = 0 then PMF.pure false else if h1' : z1 = 0 then PMF.pure false
    else if h2' : z2 = 0 then PMF.pure false else if h3 : z3 = 0 then PMF.pure false
    else (ProbComp.eval (P.respond n (d, gw) st (Units.mk0 z0 h0).val.val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st (Units.mk0 z1 h1').val.val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st (Units.mk0 z2 h2').val.val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st (Units.mk0 z3 h3).val.val)).bind fun w3 =>
      PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        Pairwise (fun i j => (![Units.mk0 z0 h0, Units.mk0 z1 h1', Units.mk0 z2 h2',
          Units.mk0 z3 h3] i).val ^ 2 ≠ (![Units.mk0 z0 h0, Units.mk0 z1 h1',
          Units.mk0 z2 h2', Units.mk0 z3 h3] j).val ^ 2) ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw (![Units.mk0 z0 h0, Units.mk0 z1 h1',
          Units.mk0 z2 h2', Units.mk0 z3 h3] j) (![w0, w1, w2, w3] j)))
  have hqm : 4 * (F.order d : ℝ≥0∞)⁻¹ ≤ 4 * (m : ℝ≥0∞)⁻¹ := by gcongr
  calc _ ≤ _ + 4 * (F.order d : ℝ≥0∞)⁻¹ := h1
    _ ≤ _ + (((4 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) + 4 * (F.order d : ℝ≥0∞)⁻¹ :=
        add_le_add h2 le_rfl
    _ ≤ _ + (((4 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) + 4 * (m : ℝ≥0∞)⁻¹ :=
        add_le_add (add_le_add (F.forkIdeal_le_forkProb_sample_step P n d gw tw rw st) le_rfl) hqm
    _ = _ + (4 * (m : ℝ≥0∞)⁻¹ + (((4 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by ac_rfl

private theorem forkIdeal_le_forkProb_add (setup : ℕ → PMF F.Desc) (P : F.IPARound1Prover)
    (n m : ℕ) (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.forkIdealGame setup P n) : ℝ) ≤
      Game.succProbability (F.forkProbGame setup P n) + 4 / m + 4 / 2 ^ n := by
  classical
  have henn : F.forkIdealGame setup P n true ≤
      F.forkProbGame setup P n true +
        (4 * (m : ℝ≥0∞)⁻¹ + (((4 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
    have hfp : F.forkProbGame setup P n =
        (setup n).bind fun d => (ProbComp.eval (F.ipaSampleGensWord n d 2)).bind fun gw =>
          (ProbComp.eval (P.commit n (d, gw))).bind fun (tw, rw, st) =>
          (ProbComp.eval (OracleComp.replicate 4 (F.sampleExp n d))).bind fun xs =>
          (ProbComp.eval (P.respond n (d, gw) st (xs.getD 0 0 % F.order d))).bind fun w0 =>
          (ProbComp.eval (P.respond n (d, gw) st (xs.getD 1 0 % F.order d))).bind fun w1 =>
          (ProbComp.eval (P.respond n (d, gw) st (xs.getD 2 0 % F.order d))).bind fun w2 =>
          (ProbComp.eval (P.respond n (d, gw) st (xs.getD 3 0 % F.order d))).bind fun w3 =>
          PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
            gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens
              ⟨tw, rw, [xs.getD 0 0 % F.order d, xs.getD 1 0 % F.order d,
                xs.getD 2 0 % F.order d, xs.getD 3 0 % F.order d], [w0, w1, w2, w3]⟩)) := by
      simp only [forkProbGame, ipaRun4Forks, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [hfp]
    dsimp only [forkIdealGame]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine pmf_bind_mono_add_const_on_support (setup n) fun d hd =>
      pmf_bind_mono_add_const _ fun gw => pmf_bind_mono_add_const _ fun p => ?_
    rcases p with ⟨tw, rw, st⟩
    exact F.forkIdeal_le_forkProb_step P n m d (hm d hd) gw tw rw st
  have hne1 : 4 * (m : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hm0.ne'))
  have hne2 : (((4 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have htr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ true, ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩⟩) henn
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ true) (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩),
    ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.coe_toReal, NNReal.coe_div,
    NNReal.coe_ofNat, NNReal.coe_pow, NNReal.coe_ofNat, ← div_eq_mul_inv] at htr
  simpa [Game.coe_succProbability, add_assoc] using htr

private lemma forkProb_point_cases (d : F.Desc) (gw : IPAGensWord) (tr : IPAStepTranscriptWord)
    (htr : ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens tr) :
    (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2, gens.toWord F d = gw ∧
        ∃ (targetWord : List Bool) (wWord : IPAWitnessWord),
          (if ipaValid4ChallengesWord (F.order d) tr.challenges then
            (F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
              (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
              (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
              (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).witness?.map
              (fun wWord => (tr.target, wWord))
          else none) = some (targetWord, wWord) ∧
          ∃ (target : F.Carrier d) (w : IPAWitness (ZMod (F.order d)) 2),
            F.encode d target = targetWord ∧ w.toWord = wWord ∧ ipaCommit gens w = target) ∨
      (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2, gens.toWord F d = gw ∧
        F.ipaStepTranscriptsProp d 0 gens tr ∧ (F.ipaStepRelWord? d tr).isSome) := by
  obtain ⟨gens, hgens, ⟨target, round, x, hx, htrg, hrnd, hlenC, hlenW, hch, hws, hver⟩⟩ := htr
  have hvc : ipaValid4ChallengesWord (F.order d) tr.challenges = true :=
    ipaValid4ChallengesWord_ofFn (F.order d) x hx tr.challenges hlenC hch
  let w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ 0) :=
    fun j => wordToWitness (F.order d) (2 ^ 0) (tr.witnesses.getD j.val ⟨[], []⟩)
  change ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
    ipaFoldTarget target round (x j) at hver
  have hrw : F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
      (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
      (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
      (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩) =
      F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord :=
    F.ipaExtractStepWord_wordToWitness_tr d x tr hch hws
  cases hext : F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord with
  | witness wWord =>
    obtain ⟨w, hw, hcom, _⟩ :=
      F.ipaExtractStepWord_witness_spec d gens target round x hx w' hver hext
    left; refine ⟨gens, hgens, tr.target, wWord, ?_, target, w, htrg.symm, hw, hcom⟩
    rw [hrw, hext]; simp only [hvc, ↓reduceIte]; rfl
  | relation relWord =>
    right
    refine ⟨gens, hgens, ⟨target, round, x, hx, htrg, hrnd, hlenC, hlenW, hch, hws, hver⟩, ?_⟩
    rw [ipaStepRelWord?, hrw, hext]; rfl

private theorem forkProb_le_succ_add_fail (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) :
    Game.succProbability (F.forkProbGame setup P n) ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
  classical
  let μ : PMF (F.Desc × IPAGensWord × IPAStepTranscriptWord) := do
    let d ← setup n
    let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
    let tr ← ProbComp.eval (F.ipaRun4Forks P n (d, gensWord))
    return (d, gensWord, tr)
  have hfp : F.forkProbGame setup P n = μ.bind fun p => PMF.pure (decide
      (∃ gens : IPAGens (ZMod (F.order p.1)) (F.Carrier p.1) 2,
        gens.toWord F p.1 = p.2.1 ∧ F.ipaStepTranscriptsProp p.1 0 gens p.2.2)) := by
    simp [forkProbGame, μ, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind]
  have hfail : F.ipaTreeExtractFailGame setup P n = μ.bind fun p => PMF.pure (decide
      (∃ gens : IPAGens (ZMod (F.order p.1)) (F.Carrier p.1) 2,
        gens.toWord F p.1 = p.2.1 ∧ F.ipaStepTranscriptsProp p.1 0 gens p.2.2 ∧
        (F.ipaStepRelWord? p.1 p.2.2).isSome)) := by
    simp [ipaTreeExtractFailGame, ipaStepRelWord?, μ, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  have hsucc : F.ipaTreeExtractSuccGame setup P n = μ.bind fun p =>
      PMF.pure (open Classical in decide
        (∃ gens : IPAGens (ZMod (F.order p.1)) (F.Carrier p.1) 2,
          gens.toWord F p.1 = p.2.1 ∧
          ∃ (targetWord : List Bool) (wWord : IPAWitnessWord),
            (if ipaValid4ChallengesWord (F.order p.1) p.2.2.challenges then
              (F.ipaExtractStepWord p.1 (p.2.2.challenges.getD 0 0) (p.2.2.challenges.getD 1 0)
                (p.2.2.challenges.getD 2 0) (p.2.2.challenges.getD 3 0)
                (p.2.2.witnesses.getD 0 ⟨[], []⟩) (p.2.2.witnesses.getD 1 ⟨[], []⟩)
                (p.2.2.witnesses.getD 2 ⟨[], []⟩)
                (p.2.2.witnesses.getD 3 ⟨[], []⟩)).witness?.map (fun wWord => (p.2.2.target, wWord))
            else none) = some (targetWord, wWord) ∧
            ∃ (target : F.Carrier p.1) (w : IPAWitness (ZMod (F.order p.1)) 2),
              F.encode p.1 target = targetWord ∧ w.toWord = wWord ∧
              ipaCommit gens w = target)) := by
    dsimp only [ipaTreeExtractSuccGame, ipaTreeExtract, μ]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [hfp, hsucc, hfail]
  refine Game.succProbability_bind_pure_le_add μ ?_
  rintro ⟨d, gw, tr⟩ _ htr
  simp only [decide_eq_true_eq] at htr ⊢
  exact F.forkProb_point_cases d gw tr htr

/-- **1-round (`2 → 1`) tree-forking knowledge-soundness inequality**: for any 1-round prover `P`
and any lower bound `1 < m ≤ F.order d` across `(setup n).support`, single-run acceptance `ε` and
4-fork extraction satisfy `ε^4 ≤ succProb(ipaTreeExtractSuccGame) + succProb(ipaTreeExtractFailGame)
+ 12 / (m - 1) + 4 / m + 4 / 2 ^ n`. -/
theorem pow_four_succProbability_ipaRound1AcceptGame_le (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n m : ℕ) (hm1 : 1 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) +
        12 / ((m : ℝ) - 1) + 4 / m + 4 / 2 ^ n := by
  have h1 := F.pow_four_ipaRound1AcceptGame_le_forkAll setup P n
  have h2 := F.forkAll_le_forkIdeal_add setup P n m hm1 hm
  have h3 := F.forkIdeal_le_forkProb_add setup P n m (by omega) hm
  have h4 : (Game.succProbability (F.forkProbGame setup P n) : ℝ) ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
    exact_mod_cast F.forkProb_le_succ_add_fail setup P n
  linarith

/-- **Asymptotic 1-round (`2 → 1`) knowledge extraction under `DiscreteLog`**: when every group in
`(setup n).support` has order at least `m n` (`1 < m n`, `1 / m n` negligible), there exists a
negligible function `ν` such that `(ε_accept n) ^ 4 ≤ succProb(ipaTreeExtractSuccGame n) + ν n`
for every uniform strict PPT 1-round prover `P`. -/
theorem DiscreteLog.succProbability_ipaRound1AcceptGame_pow_four_le {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {m : ℕ → ℕ} (hm1 : ∀ n, 1 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0))
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
        Game.succProbability (F.ipaTreeExtractSuccGame setup P n) + ν n := by
  have hfail := hDL.negligible_ipaTreeExtractFailGame
    (fun n => Nat.zero_lt_of_lt (hm1 n)) hm hinv hP
  let err (n : ℕ) : ℝ≥0 :=
    12 * (1 / ((m n - 1 : ℕ) : ℝ≥0)) + 4 * (1 / (m n : ℝ≥0)) + (4 : ℝ≥0) / 2 ^ n
  have herr : Negligible err := by
    have hinv' : Negligible fun n => (1 / ((m n - 1 : ℕ) : ℝ≥0)) := by
      negligible eventually Filter.eventually_atTop.mpr ⟨0, fun n _ => by
        have hm1n : 1 < m n := hm1 n
        have h1 : ((m n - 1 : ℕ) : ℝ) = (m n : ℝ) - 1 := by
          rw [Nat.cast_sub hm1n.le, Nat.cast_one]
        have hpos1 : (0 : ℝ) < (m n : ℝ) - 1 := by
          have : (1 : ℝ) < m n := by exact_mod_cast hm1n
          linarith
        have hpos2 : (0 : ℝ) < m n := by exact_mod_cast (by omega : 0 < m n)
        have hle : (1 : ℝ) / ((m n : ℝ) - 1) ≤ 2 * (1 / (m n : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ hpos1 hpos2]
          have : (2 : ℝ) ≤ m n := by exact_mod_cast hm1n
          nlinarith
        simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast, NNReal.coe_mul,
          NNReal.coe_ofNat, h1] using hle⟩
    dsimp only [err]
    negligible
  refine ⟨fun n => Game.succProbability (F.ipaTreeExtractFailGame setup P n) + err n,
    hfail.add herr, fun n => ?_⟩
  have h := F.pow_four_succProbability_ipaRound1AcceptGame_le setup P n (m n) (hm1 n) (hm n)
  have h1 : ((m n - 1 : ℕ) : ℝ) = (m n : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := hm1 n; omega), Nat.cast_one]
  have herr_coe : (err n : ℝ) = 12 / ((m n : ℝ) - 1) + 4 / m n + 4 / 2 ^ n := by
    simp only [err, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_pow, mul_one_div, h1]
  simpa only [NNReal.coe_add, herr_coe, add_assoc] using h

/-- Specialized word-level commitment for length-`2` generator and witness vectors `gens` and
`w`. -/
@[expose] def honestCommit2Word (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
    List Bool :=
  let g0 := F.encode d 0
  let a0 := w.a.getD 0 0; let a1 := w.a.getD 1 0
  let b0 := w.b.getD 0 0; let b1 := w.b.getD 1 0
  let gg0 := gens.g.getD 0 g0; let gg1 := gens.g.getD 1 g0
  let gh0 := gens.h.getD 0 g0; let gh1 := gens.h.getD 1 g0
  let gSum := F.add (d, F.add (d, g0, F.smul (d, a0, gg0)), F.smul (d, a1, gg1))
  let hSum := F.add (d, F.add (d, g0, F.smul (d, b0, gh0)), F.smul (d, b1, gh1))
  let z := (a0 * b0 + a1 * b1) % F.order d
  F.add (d, F.add (d, gSum, hSum), F.smul (d, z, gens.u))

/-- Specialized word-level 1-round cross-terms `(L, R)` for length-`2` vectors `gens` and `w`. -/
@[expose] def honestCrossTerms2Word (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
    IPARoundWord :=
  let g0 := F.encode d 0
  let q := F.order d
  let a0 := w.a.getD 0 0; let a1 := w.a.getD 1 0
  let b0 := w.b.getD 0 0; let b1 := w.b.getD 1 0
  let gg0 := gens.g.getD 0 g0; let gg1 := gens.g.getD 1 g0
  let gh0 := gens.h.getD 0 g0; let gh1 := gens.h.getD 1 g0
  let cL := F.add (d, F.add (d, F.add (d, g0, F.smul (d, a0, gg1)),
    F.add (d, g0, F.smul (d, b1, gh0))), F.smul (d, (a0 * b1) % q, gens.u))
  let cR := F.add (d, F.add (d, F.add (d, g0, F.smul (d, a1, gg0)),
    F.add (d, g0, F.smul (d, b0, gh1))), F.smul (d, (a1 * b0) % q, gens.u))
  ⟨cL, cR⟩

private theorem honestCommit2Word_toWord (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (w : IPAWitness (ZMod (F.order d)) 2) :
    F.honestCommit2Word d (gens.toWord F d) w.toWord =
      F.ipaCommitWord d (gens.toWord F d) w.toWord := by
  simp [honestCommit2Word, ipaCommitWord, groupMsmWord, dotProductNat, IPAGens.toWord,
    IPAWitness.toWord, List.ofFn_succ, F.smul_encode, F.add_encode]

private theorem honestCrossTerms2Word_toWord (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (w : IPAWitness (ZMod (F.order d)) 2) :
    F.honestCrossTerms2Word d (gens.toWord F d) w.toWord =
      F.ipaCrossTermsWord d (gens.toWord F d) w.toWord := by
  have hm : unaryHalf 2 = 1 := by rw [unaryHalf_eq]
  simp [honestCrossTerms2Word, ipaCrossTermsWord, hm, groupMsmWord, dotProductNat,
    IPAGens.toWord, IPAWitness.toWord, List.ofFn_succ]

private lemma computableInPolyTime_listGetD_encode {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {l : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hl : ComputableInPolyTime l enc (encList encBits)) (j : ℕ) :
    ComputableInPolyTime (fun a => (l a).getD j (F.encode (d a) 0)) enc encBits :=
  (ComputableInPolyTime.listHeadDWithInput
    (ComputableInPolyTime.listDropWithInput hl (.const j))
    (computableInPolyTime_encode_zero hd)).of_enc_eq fun a => by
    rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?,
      List.getElem?_drop, Nat.add_zero]

private theorem computableInPolyTime_honestCommit2Word {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.honestCommit2Word (d a) (gens a) (w a)) enc encBits := by
  have hg0 := computableInPolyTime_encode_zero hd
  have hq := F.computableInPolyTime_order.comp hd
  have ha := encIPAWitnessWord_a_polyTime hw
  have hb := encIPAWitnessWord_b_polyTime hw
  have ha0 := ComputableInPolyTime.listGetDWithInput (fallback := 0) ha (.const 0)
  have ha1 := ComputableInPolyTime.listGetDWithInput (fallback := 0) ha (.const 1)
  have hb0 := ComputableInPolyTime.listGetDWithInput (fallback := 0) hb (.const 0)
  have hb1 := ComputableInPolyTime.listGetDWithInput (fallback := 0) hb (.const 1)
  have hgg0 := F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_g_polyTime hgens) 0
  have hgg1 := F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_g_polyTime hgens) 1
  have hgh0 := F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_h_polyTime hgens) 0
  have hgh1 := F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_h_polyTime hgens) 1
  have hz := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' ha0 hb0)
      (ComputableInPolyTime.binary_mul' ha1 hb1)) hq
  have hgSum := F.computableInPolyTime_add_comp hd
    (F.computableInPolyTime_add_comp hd hg0 (F.computableInPolyTime_smul_comp hd ha0 hgg0))
    (F.computableInPolyTime_smul_comp hd ha1 hgg1)
  have hhSum := F.computableInPolyTime_add_comp hd
    (F.computableInPolyTime_add_comp hd hg0 (F.computableInPolyTime_smul_comp hd hb0 hgh0))
    (F.computableInPolyTime_smul_comp hd hb1 hgh1)
  exact F.computableInPolyTime_add_comp hd (F.computableInPolyTime_add_comp hd hgSum hhSum)
    (F.computableInPolyTime_smul_comp hd hz (encIPAGensWord_u_polyTime hgens))

private theorem computableInPolyTime_honestCrossTerms2Word {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.honestCrossTerms2Word (d a) (gens a) (w a))
      enc encIPARoundWord := by
  have hg0 := computableInPolyTime_encode_zero hd
  have hq := F.computableInPolyTime_order.comp hd
  have ha := encIPAWitnessWord_a_polyTime hw
  have hb := encIPAWitnessWord_b_polyTime hw
  have ha0 := ComputableInPolyTime.listGetDWithInput (fallback := 0) ha (.const 0)
  have ha1 := ComputableInPolyTime.listGetDWithInput (fallback := 0) ha (.const 1)
  have hb0 := ComputableInPolyTime.listGetDWithInput (fallback := 0) hb (.const 0)
  have hb1 := ComputableInPolyTime.listGetDWithInput (fallback := 0) hb (.const 1)
  have hgg0 := F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_g_polyTime hgens) 0
  have hgg1 := F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_g_polyTime hgens) 1
  have hgh0 := F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_h_polyTime hgens) 0
  have hgh1 := F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_h_polyTime hgens) 1
  have hgu := encIPAGensWord_u_polyTime hgens
  have hcL := F.computableInPolyTime_add_comp hd
    (F.computableInPolyTime_add_comp hd
      (F.computableInPolyTime_add_comp hd hg0 (F.computableInPolyTime_smul_comp hd ha0 hgg1))
      (F.computableInPolyTime_add_comp hd hg0 (F.computableInPolyTime_smul_comp hd hb1 hgh0)))
    (F.computableInPolyTime_smul_comp hd
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' ha0 hb1) hq) hgu)
  have hcR := F.computableInPolyTime_add_comp hd
    (F.computableInPolyTime_add_comp hd
      (F.computableInPolyTime_add_comp hd hg0 (F.computableInPolyTime_smul_comp hd ha1 hgg0))
      (F.computableInPolyTime_add_comp hd hg0 (F.computableInPolyTime_smul_comp hd hb0 hgh1)))
    (F.computableInPolyTime_smul_comp hd
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' ha1 hb0) hq) hgu)
  exact (encIPARoundWord_mk_polyTime hcL hcR).of_enc_eq fun _ => rfl

/-- Honest 1-round (`2 → 1`) prover executing `honestCommit2Word`, `honestCrossTerms2Word`, and
`ipaFoldWitnessWord` on a witness oracle `witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord`. -/
@[expose] noncomputable def honestRound1Prover
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord) : F.IPARound1Prover where
  commit n input :=
    let w := witness n input
    return (F.honestCommit2Word input.1 input.2 w,
      F.honestCrossTerms2Word input.1 input.2 w, [])
  respond n input _ x :=
    return ipaFoldWitnessWord (F.order input.1) (witness n input) x

/-- `honestRound1Prover witness` is uniform strict PPT whenever `witness` is computable in
polynomial time. -/
theorem isPPT_honestRound1Prover {witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord}
    (hw : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => witness p.1 p.2)
      (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAWitnessWord) :
    (F.honestRound1Prover witness).IsPPT := by
  refine ⟨?_, ?_⟩
  · have hin := ComputableInPolyTime.snd encUnary (encProd F.encDesc encIPAGensWord)
    have hd := (ComputableInPolyTime.fst F.encDesc encIPAGensWord).comp hin
    have hgens := (ComputableInPolyTime.snd F.encDesc encIPAGensWord).comp hin
    have hc := F.computableInPolyTime_honestCommit2Word hd hgens hw
    have hr := F.computableInPolyTime_honestCrossTerms2Word hd hgens hw
    exact ((hc.prod (hr.prod (.const []))).of_enc_eq fun _ => rfl).isPPTOn.congr fun _ => rfl
  · let E0 := encProd encUnary (encProd F.encDesc encIPAGensWord)
    have hp1 := ComputableInPolyTime.fst E0 (encProd encBits encNat)
    have hp2 := ComputableInPolyTime.snd E0 (encProd encBits encNat)
    have hd := (ComputableInPolyTime.fst F.encDesc encIPAGensWord).comp
      ((ComputableInPolyTime.snd encUnary (encProd F.encDesc encIPAGensWord)).comp hp1)
    have hx := (ComputableInPolyTime.snd encBits encNat).comp hp2
    have hf := F.computableInPolyTime_ipaFoldWitnessWord hd (hw.comp hp1) hx
    exact hf.isPPTOn.congr fun _ => rfl

private lemma honestRound1Prover_round1Accept_succ (setup : ℕ → PMF F.Desc)
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord)
    (hw : ∀ n, ∀ d ∈ (setup n).support,
      ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, witness n (d, gw) = w.toWord) (n : ℕ) :
    Game.succProbability (F.ipaRound1AcceptGame setup (F.honestRound1Prover witness) n) = 1 := by
  refine ENNReal.coe_inj.mp ((Game.coe_succProbability_ennreal _).trans ?_)
  simp only [ipaRound1AcceptGame, honestRound1Prover, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply]
  have h1 : (1 : ℝ≥0∞) = ((setup n).bind fun d =>
      (ProbComp.eval (F.ipaSampleGensWord n d 2)).bind fun gw =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun _ => PMF.pure true) true := by
    simp only [PMF.bind_apply, PMF.pure_apply_self, mul_one, PMF.tsum_coe]
  rw [ENNReal.coe_one, h1]
  simp only [PMF.bind_apply, PMF.pure_apply_self, mul_one]
  refine tsum_congr fun d => ?_
  by_cases hd : d ∈ (setup n).support
  · congr 1; refine tsum_congr fun gw => ?_
    by_cases hgw : gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support
    · congr 1; refine tsum_congr fun x => ?_
      obtain ⟨gens, rfl⟩ := F.mem_support_ipaSampleGensWord n d 2 hgw
      obtain ⟨w, hwW⟩ := hw n d hd _ hgw
      have hcom : F.honestCommit2Word d (gens.toWord F d) (witness n (d, gens.toWord F d)) =
          F.encode d (ipaCommit gens w) := by
        rw [hwW, F.honestCommit2Word_toWord, F.ipaCommitWord_toWord]
      have hrnd : F.honestCrossTerms2Word d (gens.toWord F d) (witness n (d, gens.toWord F d)) =
          (ipaCrossTerms (k := 0) gens w).toWord F d := by
        rw [hwW, F.honestCrossTerms2Word_toWord, F.ipaCrossTermsWord_toWord (k := 0)]
      have hfw : ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val =
          (ipaFoldWitness (k := 0) w x).toWord := by
        rw [hwW, ipaFoldWitnessWord_toWord (k := 0) w x]
      have hw1 : wordToWitness (F.order d) 1
          (ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val) =
          ipaFoldWitness (k := 0) w x := by
        rw [hfw]; ext i <;> fin_cases i <;> simp [wordToWitness, IPAWitness.toWord]
      have hlen :
          (ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val).a.length =
            1 ∧
          (ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val).b.length =
            1 := by rw [hfw]; simp [IPAWitness.toWord]
      have hfold := ipaCommit_fold (k := 0) gens w x
      have hok : F.ipaRound1AcceptProp d gens
          (F.honestCommit2Word d (gens.toWord F d) (witness n (d, gens.toWord F d)))
          (F.honestCrossTerms2Word d (gens.toWord F d) (witness n (d, gens.toWord F d)))
          x (ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val) :=
        ⟨ipaCommit gens w, ipaCrossTerms (k := 0) gens w, hcom, hrnd, hlen.1, hlen.2,
          by rwa [hw1]⟩
      have hex : ∃ g : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
          g.toWord F d = gens.toWord F d ∧ F.ipaRound1AcceptProp d g _ _ x _ := ⟨gens, rfl, hok⟩
      simp [hex]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hgw]
  · simp [(PMF.apply_eq_zero_iff (setup n) d).mpr hd]

private lemma honestRound1Prover_treeExtractFail_zero (setup : ℕ → PMF F.Desc)
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord)
    (hw : ∀ n, ∀ d ∈ (setup n).support,
      ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, witness n (d, gw) = w.toWord) (n : ℕ) :
    Game.succProbability (F.ipaTreeExtractFailGame setup (F.honestRound1Prover witness) n) =
      0 := by
  classical
  refine ENNReal.coe_inj.mp ((Game.coe_succProbability_ennreal _).trans ?_)
  rw [ENNReal.coe_zero]
  simp only [ipaTreeExtractFailGame, ipaRun4Forks, honestRound1Prover, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun d => ?_
  by_cases hd : d ∈ (setup n).support
  · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun gw => ?_)
    by_cases hgw : gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support
    · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun xs => ?_)
      refine mul_eq_zero_of_right _ ?_
      obtain ⟨gens, rfl⟩ := F.mem_support_ipaSampleGensWord n d 2 hgw
      obtain ⟨w, hwW⟩ := hw n d hd _ hgw
      simp only [List.getD_cons_zero, List.getD_cons_succ, PMF.pure_apply]
      split_ifs with htr
      · exfalso
        obtain ⟨_, _, ⟨_, _, x, hx, _, _, _, _, hch, _, _⟩, hrel⟩ := of_decide_eq_true htr.symm
        have hxv (j : Fin 4) : xs.getD j.val 0 % F.order d = (x j).val.val := by
          have hchj := hch j
          have hv : ((xs.getD j.val 0 % F.order d : ℕ) : ZMod (F.order d)) = (x j).val := by
            fin_cases j <;> simpa [ZMod.natCast_mod] using hchj
          exact ((congrArg ZMod.val hv).symm.trans
            (ZMod.val_natCast_of_lt (Nat.mod_lt _ (F.prime_order d).pos))).symm
        have hwf (j : Fin 4) : ipaFoldWitnessWord (F.order d)
            (witness n (d, gens.toWord F d)) (xs.getD j.val 0 % F.order d) =
            (ipaFoldWitness (k := 0) w (x j)).toWord := by
          rw [hxv j, hwW, ipaFoldWitnessWord_toWord (k := 0) w (x j)]
        have hxv0 := hxv 0; have hxv1 := hxv 1; have hxv2 := hxv 2; have hxv3 := hxv 3
        have hwf0 := hwf 0; have hwf1 := hwf 1; have hwf2 := hwf 2; have hwf3 := hwf 3
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hxv0 hxv1 hxv2 hwf0 hwf1 hwf2
        change xs.getD 3 0 % F.order d = (x 3).val.val at hxv3
        change ipaFoldWitnessWord (F.order d) _ (xs.getD 3 0 % F.order d) = _ at hwf3
        rw [hwf0, hwf1, hwf2, hwf3, hxv0, hxv1, hxv2, hxv3, F.ipaExtractStepWord_of_foldWitness d
          (k := 0) x hx w (fun j => ipaFoldWitness (k := 0) w (x j)) (fun _ => rfl)] at hrel
        simp [IPAExtractResultWord.relation?] at hrel
      · rfl
    · exact mul_eq_zero_of_left ((PMF.apply_eq_zero_iff _ _).mpr hgw) _
  · exact mul_eq_zero_of_left ((PMF.apply_eq_zero_iff (setup n) d).mpr hd) _

/-- On an honest length-`2` witness oracle, `ipaRound1AcceptGame` succeeds with probability `1`
and `ipaTreeExtractFailGame` fails with probability `0`, so `ipaTreeExtractSuccGame` succeeds with
probability at least `1 - 12 / (m - 1) - 4 / m - 4 / 2 ^ n`. -/
theorem honestRound1Prover_completeness (setup : ℕ → PMF F.Desc)
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord)
    (hw : ∀ n, ∀ d ∈ (setup n).support, ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, witness n (d, gw) = w.toWord)
    (n m : ℕ) (hm1 : 1 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    Game.succProbability (F.ipaRound1AcceptGame setup (F.honestRound1Prover witness) n) = 1 ∧
      Game.succProbability (F.ipaTreeExtractFailGame setup (F.honestRound1Prover witness) n) = 0 ∧
      1 - (12 / ((m : ℝ) - 1) + 4 / m + 4 / 2 ^ n) ≤
        Game.succProbability (F.ipaTreeExtractSuccGame setup (F.honestRound1Prover witness) n) := by
  have hacc := F.honestRound1Prover_round1Accept_succ setup witness hw n
  have hfail := F.honestRound1Prover_treeExtractFail_zero setup witness hw n
  have hbound := F.pow_four_succProbability_ipaRound1AcceptGame_le setup
    (F.honestRound1Prover witness) n m hm1 hm
  rw [hacc, hfail] at hbound
  simp only [NNReal.coe_one, one_pow, NNReal.coe_zero, add_zero] at hbound
  exact ⟨hacc, hfail, by linarith⟩

end Round1TreeForking

end Cslib.Crypto.PrimeOrderGroupFamily
