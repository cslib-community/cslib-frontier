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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational Soundness and 1-Round Tree-Forking Extraction for Bulletproofs IPA

This module reduces computational soundness of a single Bulletproofs inner-product argument (IPA)
halving step (`2 ^ (k + 1) → 2 ^ k`) and 4-fork extraction of the 1-round (`2 → 1`) interactive
protocol to the discrete-logarithm assumption `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`:

1. **Generator embedding:**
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
   Forking a two-stage prover on four fair-coin nonzero challenges (`sampleNonzeroExp`) recovers a
   valid witness whenever all four branches accept with distinct-square challenges, up to
   `ipaTreeExtractFailGame`, which reduces directly to `ipaStepSoundGame`
   (`DiscreteLog.negligible_ipaTreeExtractFailGame`).
   By repeated Jensen (`(E[g])^4 ≤ E[g^4]`), the single-run acceptance probability `ε` satisfies
   `ε^4 ≤ succProbability(ipaTreeExtractSuccGame) + succProbability(ipaTreeExtractFailGame) +
   12 / (m - 1) + 4 / 2 ^ n`, while `honestRound1Prover_completeness` verifies acceptance
   `1`, zero extractor failure, and this extraction lower bound on an honest length-`2` prover.

## Scope

The reductions proved here cover arbitrary-dimension **single-step** 4-transcript soundness
(`2 ^ (k + 1) → 2 ^ k`) and **1-round** (`2 → 1`, `k = 1`) interactive tree-forking knowledge
extraction with polynomial witness length `2 ^ (k n)`. Multi-round recursive tree-forking
extraction across multiple interactive challenge rounds is outside this module (tracked in #12979).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.IPAStepTranscriptWord`, `IPAStepAdversary`,
  `ipaStepSoundGame`, `ipaStepToDLAdversary`: 4-transcript single-step soundness game and reduction.
* `Cslib.Crypto.PrimeOrderGroupFamily.IPARound1Prover`, `ipaRound1AcceptGame`,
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
private def ipaEmbedExps (d : F.Desc) (h : F.Carrier d) (len : ℕ)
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
private def ipaEmbedGensFromExps (d : F.Desc) (len : ℕ) (hWord : List Bool)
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
  have h2l : ComputableInPolyTime (fun a => 2 * len a) enc encUnary := by polytime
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
  simp only [add_mul, Finset.sum_mul, ← mul_assoc]
  simp_rw [mul_comm (δ.a _) (c _), mul_comm (δ.b _) (c _), mul_comm (δ.a _) (β _),
    mul_comm (δ.b _) (β _)]
  ring

/-- Modular dot product between natural-number vector `exps` and a flattened
`IPABasisDecompWord`. -/
private def ipaRelDotWord (q len : ℕ) (exps : List ℕ) (rel : IPABasisDecompWord) : ℕ :=
  let d1 := dotProductNat q (exps.take len) rel.a
  let d2 := dotProductNat q ((exps.drop len).take len) rel.b
  let d3 := (exps.getD (2 * len) 0 % q) * (rel.z % q) % q
  (d1 + d2 + d3) % q

private theorem ipaRelDotWord_ofFn_cast {q len : ℕ} [NeZero q] (exps : Fin (2 * len + 1) → ℕ)
    (δ : IPABasisDecomp (ZMod q) len) :
    (ipaRelDotWord q len (List.ofFn exps) δ.toWord : ZMod q) =
      ∑ j : Fin (2 * len + 1), (exps j : ZMod q) * ipaDecompFlat len δ j := by
  have h1 : (dotProductNat q ((List.ofFn exps).take len) δ.toWord.a : ZMod q) =
      ∑ i : Fin len, (exps ⟨i.val, by omega⟩ : ZMod q) * δ.a i := by
    rw [dotProductNat_cast]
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
    rw [dotProductNat_cast]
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
  have h2l : ComputableInPolyTime (fun a => 2 * len a) enc encUnary := by polytime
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
private def ipaDLFromRelWord (d : F.Desc) (len : ℕ) (cExps βExps : List ℕ)
    (rel : IPABasisDecompWord) : List Bool :=
  let q := F.order d
  let denom := ipaRelDotWord q len cExps rel
  let numer := negModNat q (ipaRelDotWord q len βExps rel)
  if denom % q = 0 then [] else ((numer * invModNat q denom) % q).bits

@[fun_prop]
private theorem computableInPolyTime_ipaDLFromRelWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len : α → ℕ} {cExps βExps : α → List ℕ} {rel : α → IPABasisDecompWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hc : ComputableInPolyTime cExps enc (encList encNat))
    (hβ : ComputableInPolyTime βExps enc (encList encNat))
    (hrel : ComputableInPolyTime rel enc encIPABasisDecompWord) :
    ComputableInPolyTime
      (fun a => F.ipaDLFromRelWord (d a) (len a) (cExps a) (βExps a) (rel a)) enc encBits := by
  have hden := F.computableInPolyTime_ipaRelDotWord hd hlen hc hrel
  have hbdot := F.computableInPolyTime_ipaRelDotWord hd hlen hβ hrel
  have hinv := F.computableInPolyTime_invModNat hd hden
  have hcond : ComputableInPolyTime
      (fun a => decide (ipaRelDotWord (F.order (d a)) (len a) (cExps a) (rel a) %
        F.order (d a) = 0)) enc encBool := by realize_ppt
  have hres : ComputableInPolyTime
      (fun a => ((negModNat (F.order (d a)) (ipaRelDotWord (F.order (d a)) (len a) (βExps a)
        (rel a)) * invModNat (F.order (d a)) (ipaRelDotWord (F.order (d a)) (len a) (cExps a)
          (rel a))) % F.order (d a)).bits) enc encBits := by realize_ppt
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
      ZMod (F.order d)) ≠ 0 := by rwa [ipaRelDotWord_ofFn_cast]
  have hcond : ¬ (ipaRelDotWord (F.order d) len (List.ofFn cExps) δ.toWord % F.order d = 0) :=
    fun h0 => hcd (by rw [← ZMod.natCast_mod, h0, Nat.cast_zero])
  have hlin : (∑ j : Fin (2 * len + 1), (cExps j : ZMod (F.order d)) * ipaDecompFlat len δ j) *
      α + ∑ j : Fin (2 * len + 1), (βExps j : ZMod (F.order d)) * ipaDecompFlat len δ j = 0 :=
    F.smul_generator_injective d
      (by dsimp only; rw [← ipaBasisCommit_ipaEmbedExps, hzero, zero_smul])
  simp only [ipaDLFromRelWord, hcond, ↓reduceIte, ofBits_bits, ZMod.natCast_mod, Nat.cast_mul,
    negModNat_natCast, invModNat_cast hcd, ipaRelDotWord_ofFn_cast]
  symm; field_simp [hcne]; linear_combination hlin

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
        ext1 <;> [ext j; simp]; by_cases hj : j = j₀ <;> simp [hj, hf] }
  have hlaw : ((PMF.uniformOfFintype (Fin m → ZMod q)).bind fun c =>
      PMF.pure (decide (∑ j : Fin m, c j * v j = 0))) =
      ((PMF.uniformOfFintype (F0 × ZMod q)).bind fun p =>
        PMF.pure (decide (∑ j : Fin m, e.symm p j * v j = 0))) := by relabel_uniform e.symm
  rw [hlaw, ← Probability.PMF.uniformOfFintype_prod F0 (ZMod q), PMF.bind_bind]
  simp_rw [PMF.bind_map, Function.comp_def]
  have hsum (f : F0) (x : ZMod q) :
      (∑ j : Fin m, e.symm (f, x) j * v j) =
        x * v j₀ + ∑ j ∈ Finset.univ.erase j₀, f.val j * v j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    exact congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun j hj => by
      simp [e, Finset.ne_of_mem_erase hj])
  have hinner (S : ZMod q) :
      ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
        PMF.pure (decide (x * v j₀ + S = 0))) true = (q : ℝ≥0∞)⁻¹ := by
    simp only [PMF.bind_apply, PMF.pure_apply, true_eq_decide_iff, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_single (-S * (v j₀)⁻¹)]
    · simp [hj₀, Probability.PMF.uniformOfFintype_apply, ZMod.card]
    · intro x hx; rw [ite_eq_right_iff]; exact fun h0 => False.elim <| hx <| by
        calc x = (x * v j₀) * (v j₀)⁻¹ := by field_simp [hj₀]
          _ = -S * (v j₀)⁻¹ := by rw [eq_neg_of_add_eq_zero_left h0]
  simp only [hsum, PMF.bind_apply, hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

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

/-- Run `ipaExtractStepWord` on the four challenges and four witnesses stored in `tr`. -/
private def trExtractWord (d : F.Desc) (tr : IPAStepTranscriptWord) : IPAExtractResultWord :=
  F.ipaExtractStepWord d
    (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
    (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
    (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
    (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)

/-- Extract the optional linear-relation decomposition word from `tr`. -/
private def ipaStepRelWord? (d : F.Desc) (tr : IPAStepTranscriptWord) :
    Option IPABasisDecompWord :=
  (F.trExtractWord d tr).relation?

/-- Compute a discrete-logarithm candidate word from `tr` when `ipaStepRelWord?` yields `.some`. -/
private def ipaStepGuessWord (d : F.Desc) (len : ℕ) (cExps βExps : List ℕ)
    (tr : IPAStepTranscriptWord) : List Bool :=
  (F.ipaStepRelWord? d tr).elim [] fun relWord => F.ipaDLFromRelWord d len cExps βExps relWord

@[fun_prop]
private lemma computableInPolyTime_tr_extractStepWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {tr : α → IPAStepTranscriptWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (htr : ComputableInPolyTime tr enc encIPAStepTranscriptWord) :
    ComputableInPolyTime (fun a => F.trExtractWord (d a) (tr a))
      enc encIPAExtractResultWord := by
  have hch : ComputableInPolyTime (fun a => (tr a).challenges) enc (encList encNat) := by
    realize_ppt
  have hws : ComputableInPolyTime (fun a => (tr a).witnesses) enc (encList encIPAWitnessWord) := by
    realize_ppt
  dsimp only [trExtractWord]
  exact F.computableInPolyTime_ipaExtractStepWord hd
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

private theorem computableInPolyTime_ipaStepGuessWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len : α → ℕ} {cExps βExps : α → List ℕ} {tr : α → IPAStepTranscriptWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hc : ComputableInPolyTime cExps enc (encList encNat))
    (hβ : ComputableInPolyTime βExps enc (encList encNat))
    (htr : ComputableInPolyTime tr enc encIPAStepTranscriptWord) :
    ComputableInPolyTime
      (fun a => F.ipaStepGuessWord (d a) (len a) (cExps a) (βExps a) (tr a)) enc encBits := by
  have hrelOpt : ComputableInPolyTime (fun a => F.ipaStepRelWord? (d a) (tr a))
      enc (encOption encIPABasisDecompWord) := by
    dsimp only [ipaStepRelWord?]; realize_ppt
  have hbody : ComputableInPolyTime
      (fun p : α × IPABasisDecompWord =>
        F.ipaDLFromRelWord (d p.1) (len p.1) (cExps p.1) (βExps p.1) p.2)
      (encProd enc encIPABasisDecompWord) encBits := by realize_ppt
  exact ComputableInPolyTime.optionElimWithInput hrelOpt (.const []) hbody

/-- Discrete-logarithm adversary constructed from a single-step IPA adversary `A`: embeds `h` via
`(c, β)` into `2 * 2 ^ (k n + 1) + 1` IPA generators and, when `A` causes `ipaExtractStepWord` to
output `.relation relWord`, solves the linear equation `(c ⋅ relWord) * α + (β ⋅ relWord) = 0`. -/
noncomputable def ipaStepToDLAdversary (k : ℕ → ℕ) (A : F.IPAStepAdversary)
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
    ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary := by
  have h2 : ComputableInPolyTime (fun n => 2 * 2 ^ k n) encUnary encUnary := by realize_ppt
  exact h2.of_enc_eq fun n => by rw [Nat.pow_succ, Nat.mul_comm]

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
    (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).replicate (hcnt (by fun_prop))
  have hβ : IsPPTOn E1 (encList encNat)
      (fun p => OracleComp.replicate (2 * 2 ^ (k p.1.1 + 1) + 1) (F.sampleExp p.1.1 p.1.2.1)) :=
    (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).replicate (hcnt (by fun_prop))
  have h2_d : ComputableInPolyTime (fun p => p.1.1.2.1) E2 F.encDesc := by fun_prop
  have h2_n : ComputableInPolyTime (fun p => p.1.1.1) E2 encUnary := by fun_prop
  have h2_q : ComputableInPolyTime (fun p => F.order p.1.1.2.1) E2 encNat :=
    F.computableInPolyTime_order.comp h2_d
  have hmod : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 % q.1)
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_mod' (by fun_prop) (by fun_prop)
  have hc2 : ComputableInPolyTime (fun p => p.1.2.map (· % F.order p.1.1.2.1))
      E2 (encList encNat) :=
    ComputableInPolyTime.mapWith hmod h2_q (by fun_prop)
  have hβ2 : ComputableInPolyTime (fun p => p.2.map (· % F.order p.1.1.2.1))
      E2 (encList encNat) :=
    ComputableInPolyTime.mapWith hmod h2_q (by fun_prop)
  have h2_h : ComputableInPolyTime (fun p => p.1.1.2.2) E2 encBits := by fun_prop
  have hgens := F.computableInPolyTime_ipaEmbedGensFromExps h2_d (hk1.comp h2_n) h2_h hc2 hβ2
  have hAdv : IsPPTOn E2 encIPAStepTranscriptWord
      (fun p => A p.1.1.1 (p.1.1.2.1, F.ipaEmbedGensFromExps p.1.1.2.1 (2 ^ (k p.1.1.1 + 1))
        p.1.1.2.2 (p.1.2.map (· % F.order p.1.1.2.1))
        (p.2.map (· % F.order p.1.1.2.1)))) := by
    have hA' : IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord))
        encIPAStepTranscriptWord (fun p => A p.1 p.2) := hA
    realize_ppt
  have h3_2 := ComputableInPolyTime.fst E2 encIPAStepTranscriptWord
  have hfin := F.computableInPolyTime_ipaStepGuessWord (h2_d.comp h3_2) (hk1.comp (h2_n.comp h3_2))
    (hc2.comp h3_2) (hβ2.comp h3_2) (ComputableInPolyTime.snd E2 encIPAStepTranscriptWord)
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

private theorem advantage_ipaStepSoundGame_ideal_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) :
    Game.advantage (F.ipaStepSoundGame setup k A n) (F.ipaStepSoundIdealGame setup k A n) ≤
      (2 * 2 ^ (k n + 1) + 1 : ℝ≥0) / 2 ^ n := by
  classical
  dsimp only [ipaStepSoundGame, ipaStepSoundIdealGame]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  have hrew : ((F.ipaIdealGensLaw d (2 ^ (k n + 1))).map (·.toWord F d)).bind
      (fun gensWord => (ProbComp.eval (A n (d, gensWord))).bind fun tr =>
        PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k n + 1)),
          gens.toWord F d = gensWord ∧ F.ipaStepTranscriptsProp d (k n) gens tr ∧
          (F.ipaStepRelWord? d tr).isSome))) =
      (F.ipaIdealGensLaw d (2 ^ (k n + 1))).bind fun gens =>
        (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
          PMF.pure (decide (F.ipaStepTranscriptsProp d (k n) gens tr ∧
            (F.ipaStepRelWord? d tr).isSome)) := by
    rw [PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun gens _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun tr _ => ?_
    congr 1; simp only [decide_eq_decide]
    exact ⟨fun ⟨g, hg, h⟩ => (F.toWord_injective d _ hg) ▸ h, fun h => ⟨gens, rfl, h⟩⟩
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
  simp only [ipaStepToDLAdversary, dlStepCont, pmf_norm, ProbComp.eval_replicate_iid,
    List.map_ofFn]
  simp_rw [← ZMod.val_natCast]

private theorem advantage_dl_ipaStep_ideal_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) :
    Game.advantage (F.ipaStepToDLIdealGame setup k A n)
        (F.discreteLogGame setup (F.ipaStepToDLAdversary k A) n) ≤
      2 * (2 * 2 ^ (k n + 1) + 1 : ℝ≥0) / 2 ^ n := by
  classical
  dsimp only [ipaStepToDLIdealGame, discreteLogGame]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  peel_binds d α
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
  intro U; dsimp only [U]
  let ec (c : Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d)) :
      (Fin (2 * 2 ^ (k + 1) + 1) → ZMod (F.order d)) ≃ _ :=
    { toFun := fun r j => r j - c j * α, invFun := fun β j => c j * α + β j
      left_inv := fun r => funext fun j => by ring
      right_inv := fun β => funext fun j => by ring }
  conv_rhs => enter [2, r]; rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
  rw [← Probability.PMF.uniformOfFintype_bind_equiv (ec c)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  rw [show F.ipaEmbedExps d (α • F.generator d) (2 ^ (k + 1)) c (ec c r) =
    F.ipaGensOfExps d (2 ^ (k + 1)) r from by
    rw [F.ipaEmbedExps_smul_generator]; congr 1; funext j; dsimp [ec]; ring]; rfl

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
    cases hext : F.trExtractWord d tr with
    | witness _ => simp [ipaStepRelWord?, hext, IPAExtractResultWord.relation?] at hrel
    | relation relWord =>
      obtain ⟨rel, rfl⟩ := F.ipaExtractStepWord_relation_spec d (F.ipaGensOfExps d len r)
        P rnd x hx _ hver ((F.ipaExtractStepWord_wordToWitness_tr d x tr hch hws).symm.trans hext)
      have h1 : (1 : ℝ≥0∞) =
          (U.bind fun c => PMF.pure (decide (∑ j, c j * ipaDecompFlat len rel.coeffs j ≠ 0)))
            true +
          (U.bind fun c => PMF.pure (decide (∑ j, c j * ipaDecompFlat len rel.coeffs j = 0)))
            true := by
        simp only [PMF.bind_apply, PMF.pure_apply, true_eq_decide_iff]
        rw [← tsum_add]; conv_lhs => rw [← PMF.tsum_coe U]
        exact tsum_congr fun c => by
          by_cases hc : ∑ j, c j * ipaDecompFlat len rel.coeffs j = 0 <;> simp [hc]
      rw [h1, prob_dot_eq_zero (ipaDecompFlat_ne_zero rel.nontrivial)]; gcongr
      refine Probability.PMF.bind_apply_mono_on_support _ _ fun c _ => ?_
      by_cases hc : ∑ j, c j * ipaDecompFlat len rel.coeffs j = 0
      · simp [hc]
      · have hdl := F.ipaDLFromRelWord_spec d α len (fun j => (c j).val)
          (fun j => (r j - c j * α).val)
          (by rw [F.ipaEmbedExps_smul_generator, show (fun j => (((c j).val : ℕ) :
              ZMod (F.order d)) * α + (((r j - c j * α).val : ℕ) : ZMod (F.order d))) = r from
              funext fun j => by simp]; exact rel.sum_eq_zero)
          (by simpa [ZMod.natCast_zmod_val] using hc)
        exact (PMF.coe_le_one _ true).trans_eq <| by
          simp only [ipaStepGuessWord, ipaStepRelWord?, hext,
            IPAExtractResultWord.relation?, Option.elim_some]
          rw [decide_eq_true hdl, PMF.pure_apply_self]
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
      ((U.bind fun c => U.bind fun β =>
        let gens := F.ipaEmbedExps d (α • F.generator d) len c β
        (ProbComp.eval (A n (d, gens.toWord F d))).bind fun tr =>
          PMF.pure (decide ((ofBits (F.ipaStepGuessWord d len (List.ofFn fun j => (c j).val)
            (List.ofFn fun j => (β j).val) tr) : ZMod (F.order d)) = α))) true +
        (F.order d : ℝ≥0∞)⁻¹) := by
    simp only [ipaIdealGensLaw, PMF.bind_map]
    exact (Probability.PMF.bind_apply_le_add_const_on_support U true fun r _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun tr _ =>
        F.ipaStepIdeal_point_le d k α r tr).trans_eq (congrArg (· + (F.order d : ℝ≥0∞)⁻¹)
      (congrArg (fun p : Game => p true) (F.ipaStepIdeal_embed_rew d k n A α).symm))
  have hlhs (p : ℝ≥0∞) : p =
      ∑' α : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) α * p := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  refine (hlhs _).trans_le ((tsum_le_tsum fun α => mul_le_mul_of_nonneg_left
    (hfix α) zero_le).trans_eq ?_)
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.bind_apply]; rfl

private lemma discreteLogGame_pure_nil_eq (setup : ℕ → PMF F.Desc) (n : ℕ) :
    F.discreteLogGame setup (fun _ _ => pure []) n true =
      ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
  rw [discreteLogGame, PMF.monad_bind_eq_bind, PMF.bind_apply]
  refine tsum_congr fun d => congrArg (setup n d * ·) ?_
  have h0 : (ofBits ([] : List Bool) : ZMod (F.order d)) = 0 := by simp [ofBits]
  simp only [ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    h0, Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card]

private theorem DiscreteLog.negligible_pure_nil {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) :
    Negligible fun n => Game.succProbability (F.discreteLogGame setup (fun _ _ => pure []) n) :=
  hDL (fun _ _ => pure []) (by realize_ppt)

private theorem ipaStepSoundIdeal_le_dlIdeal_add_triv (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) :
    F.ipaStepSoundIdealGame setup k A n true ≤
      F.ipaStepToDLIdealGame setup k A n true +
        F.discreteLogGame setup (fun _ _ => pure []) n true := by
  simp only [ipaStepSoundIdealGame, ipaStepToDLIdealGame, discreteLogGame_pure_nil_eq,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun d => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (F.ipaStepSoundIdeal_le_dlIdeal_d d (k n) A n) zero_le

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
    have htriv : F.discreteLogGame setup (fun _ _ => pure []) n true ≤ (m : ℝ≥0∞)⁻¹ := by
      rw [discreteLogGame_pure_nil_eq]
      calc ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹
          ≤ ∑' d, setup n d * (m : ℝ≥0∞)⁻¹ := by
            refine tsum_le_tsum fun d => ?_
            by_cases hd : d ∈ (setup n).support
            · exact mul_le_mul_of_nonneg_left
                (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hm d hd))) zero_le
            · simp [(PMF.apply_eq_zero_iff (setup n) d).mpr hd]
        _ = (m : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact (F.ipaStepSoundIdeal_le_dlIdeal_add_triv setup k A n).trans (add_le_add le_rfl htriv)
  have h2 : (Game.succProbability (F.ipaStepSoundIdealGame setup k A n) : ℝ) ≤
      Game.succProbability (F.ipaStepToDLIdealGame setup k A n) + 1 / m := by
    ennreal_to_real at h2_enn
    simpa only [Game.coe_succProbability, one_div] using h2_enn
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow,
    NNReal.coe_one] at h1 h3
  linarith [show ((2 * (2 : ℝ) ^ (k n + 1) + 1) / (2 : ℝ) ^ n) +
      (2 * (2 * (2 : ℝ) ^ (k n + 1) + 1) / (2 : ℝ) ^ n) =
      3 * (2 * 2 ^ (k n + 1) + 1 : ℝ) / 2 ^ n by ring]

/-- **Single-step 4-transcript soundness under `DiscreteLog`**: when `n ↦ 2 ^ (k n)` is
computable in unary polynomial time, every uniform strict PPT adversary succeeds in
`ipaStepSoundGame` with negligible probability under `F.DiscreteLog setup`. -/
theorem DiscreteLog.negligible_ipaStepSoundGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaStepSoundGame setup k A n) := by
  have hdl := hDL _ (F.isPPTOn_ipaStepToDLAdversary hk hA)
  have htriv := hDL.negligible_pure_nil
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
      (Game.succProbability (F.discreteLogGame setup (fun _ _ => pure []) n) : ℝ) +
      (((3 * (2 * 2 ^ (k n + 1) + 1) : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    have h1 := Game.coe_succProbability_le_add_of_advantage_le
      (NNReal.coe_le_coe.mpr (F.advantage_ipaStepSoundGame_ideal_le setup k A n))
    have h2 := F.ipaStepSoundIdeal_le_dlIdeal_add_triv setup k A n
    ennreal_to_real at h2
    have h3 := Game.coe_succProbability_le_add_of_advantage_le
      (NNReal.coe_le_coe.mpr (F.advantage_dl_ipaStep_ideal_le setup k A n))
    simp only [← Game.coe_succProbability] at h2
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow,
      NNReal.coe_one] at h1 h3
    have hpush : ((2 * (2 : ℝ) ^ (k n + 1) + 1) / (2 : ℝ) ^ n) +
        (2 * (2 * (2 : ℝ) ^ (k n + 1) + 1) / (2 : ℝ) ^ n) =
        (((3 * (2 * 2 ^ (k n + 1) + 1) : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
      push_cast; ring
    linarith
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

/-- Single-step adversary obtained from a 1-round prover `P` by running `P.commit` once and
forking `P.respond` across four canonicalized fair-coin nonzero challenges sampled with
`F.sampleNonzeroExp`. -/
noncomputable def proverToStepAdversary (P : F.IPARound1Prover) : F.IPAStepAdversary :=
  fun n input => do
    let (targetWord, roundWord, st) ← P.commit n input
    let xs ← OracleComp.replicate 4 (F.sampleNonzeroExp n input.1)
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

/-- `proverToStepAdversary P` is uniform strict PPT whenever `P` is. -/
theorem isPPTOn_proverToStepAdversary {P : F.IPARound1Prover} (hP : P.IsPPT) :
    (F.proverToStepAdversary P).IsPPT := by
  let E0 := encProd encUnary (encProd F.encDesc encIPAGensWord)
  let encT0 := encProd encBits (encProd encIPARoundWord encBits)
  let E1 := encProd E0 encT0
  let E2 := encProd E1 (encList encNat)
  let E3 := encProd E2 encIPAWitnessWord
  let E4 := encProd E3 encIPAWitnessWord
  let E5 := encProd E4 encIPAWitnessWord
  let E6 := encProd E5 encIPAWitnessWord
  have hP1 : IsPPTOn E0 encT0 (fun p => P.commit p.1 p.2) := hP.1
  have hP2 : IsPPTOn (encProd E0 (encProd encBits encNat)) encIPAWitnessWord
      (fun q => P.respond q.1.1 q.1.2 q.2.1 q.2.2) := hP.2
  have hrep : IsPPTOn E1 (encList encNat)
      (fun p => OracleComp.replicate 4 (F.sampleNonzeroExp p.1.1 p.1.2.1)) :=
    (F.isPPTOn_sampleNonzeroExp (by realize_ppt) (by realize_ppt)).replicate (.const 4)
  have hr0 : IsPPTOn E2 encIPAWitnessWord
      (fun p => P.respond p.1.1.1 p.1.1.2 p.1.2.2.2 (p.2.getD 0 0 % F.order p.1.1.2.1)) := by
    realize_ppt
  have hr1 : IsPPTOn E3 encIPAWitnessWord (fun p =>
      P.respond p.1.1.1.1 p.1.1.1.2 p.1.1.2.2.2 (p.1.2.getD 1 0 % F.order p.1.1.1.2.1)) := by
    realize_ppt
  have hr2 : IsPPTOn E4 encIPAWitnessWord (fun p =>
      P.respond p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.2.2
        (p.1.1.2.getD 2 0 % F.order p.1.1.1.1.2.1)) := by
    realize_ppt
  have hr3 : IsPPTOn E5 encIPAWitnessWord (fun p =>
      P.respond p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2.2.2
        (p.1.1.1.2.getD 3 0 % F.order p.1.1.1.1.1.2.1)) := by
    realize_ppt
  have hfin : ComputableInPolyTime
      (fun q : ((((((ℕ × F.Desc × IPAGensWord) × (List Bool × IPARoundWord × List Bool)) ×
          List ℕ) × IPAWitnessWord) × IPAWitnessWord) × IPAWitnessWord) × IPAWitnessWord =>
        ({ target := q.1.1.1.1.1.2.1, round := q.1.1.1.1.1.2.2.1,
           challenges := [q.1.1.1.1.2.getD 0 0 % F.order q.1.1.1.1.1.1.2.1,
             q.1.1.1.1.2.getD 1 0 % F.order q.1.1.1.1.1.1.2.1,
             q.1.1.1.1.2.getD 2 0 % F.order q.1.1.1.1.1.1.2.1,
             q.1.1.1.1.2.getD 3 0 % F.order q.1.1.1.1.1.1.2.1],
           witnesses := [q.1.1.1.2, q.1.1.2, q.1.2, q.2] } : IPAStepTranscriptWord))
      E6 encIPAStepTranscriptWord :=
    (encIPAStepTranscriptWord_mk_polyTime (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt)).of_enc_eq fun _ => rfl
  exact ((hP1.keep_input.bind (hrep.keep_input.bind (hr0.keep_input.bind (hr1.keep_input.bind
    (hr2.keep_input.bind hr3.keep_input))))).map hfin).congr fun input => by
    dsimp only [proverToStepAdversary]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- Decidable check that `xs` consists of four challenges nonzero modulo `q` whose squares modulo
`q` are pairwise distinct. -/
private def ipaValid4ChallengesWord (q : ℕ) (xs : List ℕ) : Bool :=
  let m := xs.map fun x => x % q
  let sq := m.map fun x => (x * x) % q
  decide (xs.length = 4) &&
  m.all (fun x => decide (x ≠ 0)) &&
  decide (sq.getD 0 0 ≠ sq.getD 1 0) && decide (sq.getD 0 0 ≠ sq.getD 2 0) &&
  decide (sq.getD 0 0 ≠ sq.getD 3 0) && decide (sq.getD 1 0 ≠ sq.getD 2 0) &&
  decide (sq.getD 1 0 ≠ sq.getD 3 0) && decide (sq.getD 2 0 ≠ sq.getD 3 0)

@[fun_prop]
private theorem computableInPolyTime_ipaValid4ChallengesWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {xs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => ipaValid4ChallengesWord (F.order (d a)) (xs a)) enc encBool := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  have hm : ComputableInPolyTime (fun a => (xs a).map fun x => x % F.order (d a))
      enc (encList encNat) := by realize_ppt
  have hsq : ComputableInPolyTime
      (fun a => ((xs a).map fun x => x % F.order (d a)).map fun x => (x * x) % F.order (d a))
      enc (encList encNat) := by realize_ppt
  dsimp only [ipaValid4ChallengesWord]
  realize_ppt

private theorem ipaValid4ChallengesWord_ofFn (q : ℕ) [NeZero q] (x : Fin 4 → (ZMod q)ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)) (xs : List ℕ) (hlen : xs.length = 4)
    (hch : ∀ j : Fin 4, (xs.getD j.val 0 : ZMod q) = (x j).val) :
    ipaValid4ChallengesWord q xs = true := by
  have hq1 : 1 < q := by
    have := NeZero.pos q; by_contra hle; have hqeq : q = 1 := by omega
    subst hqeq; exact hx (by decide : (0 : Fin 4) ≠ 1) (Subsingleton.elim _ _)
  have : Fact (1 < q) := ⟨hq1⟩
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hnz : (xs.map fun v => v % q).all (fun v => decide (v ≠ 0)) = true := by
    rw [List.all_eq_true]; intro v hv; simp only [List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have h0 : (xs[i] : ZMod q) = (x ⟨i, hi.trans_eq hlen⟩).val := by
      have := hch ⟨i, hi.trans_eq hlen⟩
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
    simp only [decide_eq_true_eq]
    intro hmod
    have hz : ((x ⟨i, hi.trans_eq hlen⟩).val : ZMod q) = 0 := by
      rw [← h0, ← ZMod.natCast_mod, hmod, Nat.cast_zero]
    exact h10 (by simpa [hz] using (x ⟨i, hi.trans_eq hlen⟩).val_inv.symm)
  have hget (j : ℕ) (hj4 : j < 4) :
      (((xs.map fun v => v % q).map fun v => (v * v) % q).getD j 0) =
        ((x ⟨j, hj4⟩).val ^ 2).val := by
    have hj : j < xs.length := hj4.trans_eq hlen.symm
    have hv : (xs.getD j 0 % q : ℕ) = (x ⟨j, hj4⟩).val.val := by
      simpa [ZMod.val_natCast] using congrArg ZMod.val (hch ⟨j, hj4⟩)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some] at hv ⊢
    rw [hv, ← ZMod.val_mul, sq]
  have hp {i j : Fin 4} (hij : i ≠ j) : ((x i).val ^ 2).val ≠ ((x j).val ^ 2).val :=
    fun h => hx hij (ZMod.val_injective q h)
  simp only [ipaValid4ChallengesWord, hlen, decide_true, hnz, hget 0 (by decide),
    hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
    Bool.and_eq_true, decide_eq_true_eq, Bool.true_and, ne_eq]
  exact ⟨⟨⟨⟨⟨hp (i := 0) (j := 1) (by decide), hp (i := 0) (j := 2) (by decide)⟩,
    hp (i := 0) (j := 3) (by decide)⟩, hp (i := 1) (j := 2) (by decide)⟩,
    hp (i := 1) (j := 3) (by decide)⟩, hp (i := 2) (j := 3) (by decide)⟩

/-- 4-transcript tree-forking witness extractor for a 1-round (`2 → 1`) IPA prover: forks `P`
across four fair-coin challenges, checks `ipaValid4ChallengesWord`, and returns
`some (targetWord, wWord)` when `ipaExtractStepWord` outputs `.witness wWord`. -/
noncomputable def ipaTreeExtract (P : F.IPARound1Prover) (n : ℕ)
    (input : F.Desc × IPAGensWord) : ProbComp (Option (List Bool × IPAWitnessWord)) := do
  let tr ← F.proverToStepAdversary P n input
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
  have hd : ComputableInPolyTime
      (fun q : (ℕ × F.Desc × IPAGensWord) × IPAStepTranscriptWord => q.1.2.1) E1 F.encDesc := by
    realize_ppt
  have htr : ComputableInPolyTime
      (fun q : (ℕ × F.Desc × IPAGensWord) × IPAStepTranscriptWord => q.2)
      E1 encIPAStepTranscriptWord := by realize_ppt
  have hvalid : ComputableInPolyTime
      (fun q : (ℕ × F.Desc × IPAGensWord) × IPAStepTranscriptWord =>
        ipaValid4ChallengesWord (F.order q.1.2.1) q.2.challenges) E1 encBool := by realize_ppt
  have hwit : ComputableInPolyTime
      (fun q : (ℕ × F.Desc × IPAGensWord) × IPAStepTranscriptWord =>
        (F.trExtractWord q.1.2.1 q.2).witness?)
      E1 (encOption encIPAWitnessWord) := by realize_ppt
  have hpair : ComputableInPolyTime
      (fun p : ((ℕ × F.Desc × IPAGensWord) × IPAStepTranscriptWord) × IPAWitnessWord =>
        (p.1.2.target, p.2))
      (encProd E1 encIPAWitnessWord) (encProd encBits encIPAWitnessWord) := by realize_ppt
  have hmap := ComputableInPolyTime.optionMapWithInput
    (f := fun (q : (ℕ × F.Desc × IPAGensWord) × IPAStepTranscriptWord)
      (wWord : IPAWitnessWord) => (q.2.target, wWord))
    hwit hpair
  have hfin := ComputableInPolyTime.ite' hvalid hmap (.const none)
  exact ((F.isPPTOn_proverToStepAdversary hP).map_with hfin).congr fun input => by
    dsimp only [ipaTreeExtract, trExtractWord]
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

/-- Tree-extraction failure game for `ipaTreeExtract`: runs `proverToStepAdversary P` on fresh
length-`2` generators and accepts when all four forked transcripts pass verification with valid
distinct-square challenges yet `ipaExtractStepWord` returns `.relation` instead of a valid
witness. -/
@[expose] noncomputable def ipaTreeExtractFailGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let tr ← ProbComp.eval (F.proverToStepAdversary P n (d, gensWord))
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
      F.ipaStepSoundGame setup (fun _ => 0) (F.proverToStepAdversary P) n := by
  rfl

/-- **1-round tree-extraction failure negligibility under `DiscreteLog`**: any uniform strict PPT
1-round prover causes `ipaTreeExtractFailGame` with negligible probability under
`F.DiscreteLog setup`. -/
theorem DiscreteLog.negligible_ipaTreeExtractFailGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
  simp_rw [F.ipaTreeExtractFailGame_eq_ipaStepSoundGame]
  exact hDL.negligible_ipaStepSoundGame (k := fun _ => 0) (.const 1)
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
  let tr ← ProbComp.eval (F.proverToStepAdversary P n (d, gensWord))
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

private lemma tsum_pmf_prod4 {α : Type*} (μ0 μ1 μ2 μ3 : PMF α) (f0 f1 f2 f3 : α → ℝ≥0∞) :
    (∑' x0, μ0 x0 * ∑' x1, μ1 x1 * ∑' x2, μ2 x2 * ∑' x3, μ3 x3 *
        (f0 x0 * f1 x1 * f2 x2 * f3 x3)) =
      (∑' x0, μ0 x0 * f0 x0) * (∑' x1, μ1 x1 * f1 x1) *
        (∑' x2, μ2 x2 * f2 x2) * (∑' x3, μ3 x3 * f3 x3) := by
  have pullL (μ : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
      (∑' x, μ x * (c * f x)) = c * ∑' x, μ x * f x := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun x => by ring
  have pullR (μ : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
      (∑' x, μ x * (f x * c)) = (∑' x, μ x * f x) * c := by
    rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun x => by ring
  simp_rw [pullL μ3 _ f3, mul_assoc (f0 _ * f1 _), pullL μ2, pullR μ2 f2,
    mul_assoc (f0 _), pullL μ1, pullR μ1 f1, mul_assoc, pullR μ0 f0]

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
  have hw (x0 x1 x2 x3) := tsum_pmf_prod4 (R x0) (R x1) (R x2) (R x3) (p x0) (p x1) (p x2) (p x3)
  simp only [PMF.bind_apply, F.forkAllAccept_point_split s]
  dsimp only [R, p] at hw ⊢
  simp_rw [hw]
  rw [tsum_pmf_prod4 _ _ _ _ f f f f]
  have hacc : ∀ x, (acc x) true = f x := fun x => by
    simp only [acc, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_apply, R, f, p]
  rw [show f = fun x => (acc x) true from funext fun x => (hacc x).symm]
  ring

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
  let s : Finset (ZMod q)ˣ := {a, -a}
  rw [show ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun b =>
      PMF.pure (decide (a.val ^ 2 = b.val ^ 2))) =
      (PMF.uniformOfFintype (ZMod q)ˣ).map (fun b => decide (a.val ^ 2 = b.val ^ 2)) from
    PMF.bind_pure_comp _ _]
  have hle := Probability.PMF.map_true_le_sum (PMF.uniformOfFintype (ZMod q)ˣ) s
    (E := fun b => decide (a.val ^ 2 = b.val ^ 2)) (F := fun u b => decide (u = b))
    fun b _ hb => by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (of_decide_eq_true hb).symm with h | h
      · exact ⟨a, by simp [s], decide_eq_true (Units.ext h).symm⟩
      · exact ⟨-a, by simp [s], decide_eq_true (Units.ext h).symm⟩
  refine hle.trans ?_
  simp only [← PMF.bind_pure_comp, Function.comp_def,
    Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true,
    ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_le_two) zero_le

open Classical in
private theorem badFourPairs_units_le (q : ℕ) [Fact q.Prime] :
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x3 =>
      PMF.pure (decide (¬ Pairwise fun i j : Fin 4 =>
        ((![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2)))) true ≤
      (12 : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞) := by
  classical
  let P := PMF.uniformOfFintype (Fin 4 → (ZMod q)ˣ)
  let s : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2
  have hs : s.card = 6 := by decide
  rw [← Probability.PMF.bind_uniformOfFintype_fin_four]
  have hvec : ∀ f : Fin 4 → (ZMod q)ˣ, ![f 0, f 1, f 2, f 3] = f := fun f => by
    ext i; fin_cases i <;> rfl
  simp_rw [hvec]
  rw [show (P.bind fun f =>
      PMF.pure (decide (¬ Pairwise fun i j : Fin 4 => (f i).val ^ 2 ≠ (f j).val ^ 2))) =
      P.map (fun f => decide (¬ Pairwise fun i j : Fin 4 => (f i).val ^ 2 ≠ (f j).val ^ 2)) from
    PMF.bind_pure_comp _ _]
  have hunion := Probability.PMF.map_true_le_sum P s
    (E := fun f => decide (¬ Pairwise fun i j : Fin 4 => (f i).val ^ 2 ≠ (f j).val ^ 2))
    (F := fun p f => decide ((f p.1).val ^ 2 = (f p.2).val ^ 2)) fun f _ hf => by
      simp only [decide_eq_true_eq, Pairwise, not_forall, not_not] at hf
      obtain ⟨i, j, hij, heq⟩ := hf
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, decide_eq_true heq⟩
      · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, decide_eq_true heq.symm⟩
  calc (P.map (fun f => decide (¬ Pairwise fun i j : Fin 4 =>
        (f i).val ^ 2 ≠ (f j).val ^ 2))) true
      ≤ ∑ p ∈ s, (P.map (fun f => decide ((f p.1).val ^ 2 = (f p.2).val ^ 2))) true := hunion
    _ ≤ ∑ _p ∈ s, (2 : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞) := Finset.sum_le_sum fun p hp => by
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
        let emb : Bool ↪ Fin 4 := ⟨fun b => bif b then p.1 else p.2, fun b1 b2 h => by
          cases b1 <;> cases b2 <;> simp_all⟩
        have hmarg : (P.map (fun f => decide ((f p.1).val ^ 2 = (f p.2).val ^ 2))) =
            ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun a =>
              (PMF.uniformOfFintype (ZMod q)ˣ).bind fun b =>
                PMF.pure (decide (a.val ^ 2 = b.val ^ 2))) := by
          calc (P.map (fun f => decide ((f p.1).val ^ 2 = (f p.2).val ^ 2)))
              = (P.map (fun f u => f (emb u))).map fun g =>
                  decide ((g true).val ^ 2 = (g false).val ^ 2) := by
                rw [PMF.map_comp]; rfl
            _ = (PMF.uniformOfFintype ((ZMod q)ˣ × (ZMod q)ˣ)).map fun p =>
                  decide (p.1.val ^ 2 = p.2.val ^ 2) := by
                rw [Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb,
                  ← Probability.PMF.uniformOfFintype_map_equiv
                    ((Equiv.boolArrowEquivProd _).trans (Equiv.prodComm _ _)), PMF.map_comp]
                rfl
            _ = _ := by
                rw [← Probability.PMF.uniformOfFintype_prod, ← PMF.bind_pure_comp, PMF.bind_bind]
                simp only [PMF.bind_map, Function.comp_def]
        rw [hmarg]
        exact Probability.PMF.bind_apply_le_on_support _ fun a _ => badPair_uniformUnits_le q a
    _ = (12 : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞) := by
        simp [hs, mul_div_assoc', show (6 : ℝ≥0∞) * 2 = 12 by norm_num]

private theorem forkAll_le_forkIdeal_inner (P : F.IPARound1Prover) (n : ℕ)
    (d : F.Desc) (gw : IPAGensWord) (targetWord : List Bool)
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
    (12 : ℝ≥0∞) / ((F.order d - 1 : ℕ) : ℝ≥0∞) := by
  classical
  refine le_trans ?_ (add_le_add le_rfl (badFourPairs_units_le (F.order d)))
  refine Probability.PMF.bind_apply_le_add_on_support _ true fun x0 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun x1 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun x2 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun x3 _ => ?_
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
  refine Probability.PMF.bind_apply_le_add_on_support _ true fun w0 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun w1 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun w2 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun w3 _ => ?_
  by_cases hp : Pairwise fun i j : Fin 4 =>
      (![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2
  · simp [hp]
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
    refine Probability.PMF.bind_apply_le_add_const_on_support (setup n) true fun d hd =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun gw _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun p _ => ?_
    rcases p with ⟨tw, rw, st⟩
    have hm_le : (12 : ℝ≥0∞) / ((F.order d - 1 : ℕ) : ℝ≥0∞) ≤
        (12 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) := by
      gcongr; exact hm d hd
    exact (F.forkAll_le_forkIdeal_inner P n d gw tw rw st).trans (add_le_add le_rfl hm_le)
  have hm0 : (m - 1 : ℕ) ≠ 0 := by omega
  ennreal_to_real at henn
  simpa only [Game.coe_succProbability, Nat.cast_sub hm1.le, Nat.cast_one] using henn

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
  let u : Fin 4 → (ZMod (F.order d))ˣ :=
    ![Units.mk0 _ h0, Units.mk0 _ h1, Units.mk0 _ h2, Units.mk0 _ h3]
  by_cases hpre : ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gw ∧
      Pairwise (fun i j => (u i).val ^ 2 ≠ (u j).val ^ 2) ∧
      ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw (u j) (![w0, w1, w2, w3] j)
  · rw [decide_eq_true hpre, PMF.pure_apply_self]
    obtain ⟨gens, hgens, hx, hall⟩ := hpre
    obtain ⟨t0, r0, ht0, hr0, ha0, hb0, hv0⟩ := hall 0
    have injR : ∀ a b : IPARound (F.Carrier d), a.toWord F d = b.toWord F d → a = b := by
      rintro ⟨la, ra⟩ ⟨lb, rb⟩ hab
      simp only [IPARound.toWord, IPARoundWord.mk.injEq] at hab
      rw [F.encode_injective d hab.1, F.encode_injective d hab.2]
    suffices hs : F.ipaStepTranscriptsProp d 0 gens
        ⟨tw, rw, [y0 % F.order d, y1 % F.order d, y2 % F.order d, y3 % F.order d],
          [w0, w1, w2, w3]⟩ by
      rw [decide_eq_true ⟨gens, hgens, hs⟩, PMF.pure_apply_self]
    refine ⟨t0, r0, u, hx, ht0, hr0, rfl, rfl,
      (fun j => by fin_cases j <;> simp [u, ZMod.natCast_mod]),
      (fun j => by
        obtain ⟨_, _, _, _, ha, hb, _⟩ := hall j
        fin_cases j <;> exact ⟨ha, hb⟩),
      fun j => by
        obtain ⟨_, _, ht, hr, _, _, hv⟩ := hall j
        fin_cases j <;>
          rwa [F.encode_injective d (ht.symm.trans ht0), injR _ _ (hr.symm.trans hr0)] at hv⟩
  · rw [decide_eq_false hpre, PMF.pure_apply]; simp

private lemma forkIdeal_le_forkProb_step (P : F.IPARound1Prover) (n : ℕ) (d : F.Desc)
    (gw : IPAGensWord) (tw : List Bool) (rw : IPARoundWord) (st : List Bool) :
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
      ((ProbComp.eval (OracleComp.replicate 4 (F.sampleNonzeroExp n d))).bind fun xs =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 0 0 % F.order d))).bind fun w0 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 1 0 % F.order d))).bind fun w1 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 2 0 % F.order d))).bind fun w2 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 3 0 % F.order d))).bind fun w3 =>
        PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
          gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens
            ⟨tw, rw, [xs.getD 0 0 % F.order d, xs.getD 1 0 % F.order d,
              xs.getD 2 0 % F.order d, xs.getD 3 0 % F.order d], [w0, w1, w2, w3]⟩))) true +
      (((4 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  let S := ProbComp.eval (F.sampleNonzeroExp n d)
  let hK (z : Fin 4 → ZMod (F.order d)) : Game :=
    if hz : ∀ i, z i ≠ 0 then
      (ProbComp.eval (P.respond n (d, gw) st (z 0).val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st (z 1).val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st (z 2).val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st (z 3).val)).bind fun w3 =>
      PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        Pairwise (fun i j => (z i) ^ 2 ≠ (z j) ^ 2) ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw (Units.mk0 (z j) (hz j))
          (![w0, w1, w2, w3] j)))
    else PMF.pure false
  have hhop := (Game.apply_true_le_of_advantage_le
    (Game.advantage_bind_le_of_closeTo ((F.closeTo_sampleNonzeroExp_units n d).iid 4).symm hK)).1
  refine le_trans (le_of_eq ?_) (hhop.trans (add_le_add ?_ (le_of_eq (by
    congr 1; simp only [Nat.cast_ofNat, mul_one_div]))))
  · rw [← Probability.PMF.bind_uniformOfFintype_fin_four, ← Probability.PMF.iid_uniformOfFintype,
      Probability.PMF.iid_map, PMF.bind_map]
    refine congrArg (· true) (Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_)
    have hz (i) : (x i).val ≠ 0 := (x i).ne_zero
    have hmk (j) : Units.mk0 (x j).val (hz j) = x j := Units.ext rfl
    have hvec (j : Fin 4) : (![x 0, x 1, x 2, x 3] j) = x j := by fin_cases j <;> rfl
    simp only [hK, dite_eq_left_of_eq_true (eq_true hz), Function.comp_apply, hmk, hvec]
  · rw [Probability.PMF.iid_map, PMF.bind_map, ProbComp.eval_replicate_iid, PMF.bind_map]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun y hy => ?_
    have hz (i) : (y i : ZMod (F.order d)) ≠ 0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp
      n d ((Probability.PMF.mem_support_iid_iff S y).mp hy i)
    have hget : (List.ofFn y).getD 0 0 = y 0 ∧ (List.ofFn y).getD 1 0 = y 1 ∧
        (List.ofFn y).getD 2 0 = y 2 ∧ (List.ofFn y).getD 3 0 = y 3 := by simp
    have hvec (j : Fin 4) : (![Units.mk0 (y 0 : ZMod (F.order d)) (hz 0),
        Units.mk0 (y 1 : ZMod (F.order d)) (hz 1), Units.mk0 (y 2 : ZMod (F.order d)) (hz 2),
        Units.mk0 (y 3 : ZMod (F.order d)) (hz 3)] j) =
        Units.mk0 (y j : ZMod (F.order d)) (hz j) := by fin_cases j <;> rfl
    simp only [hK, Function.comp_apply, dite_eq_left_of_eq_true (eq_true hz),
      hget.1, hget.2.1, hget.2.2.1, hget.2.2.2, ZMod.val_natCast]
    simpa only [Units.val_mk0, ZMod.val_natCast, hvec] using
      F.forkIdeal_le_forkProb_inner P n d gw tw rw st (y 0) (y 1) (y 2) (y 3)
        (hz 0) (hz 1) (hz 2) (hz 3)

private theorem forkIdeal_le_forkProb_add (setup : ℕ → PMF F.Desc) (P : F.IPARound1Prover)
    (n : ℕ) :
    (Game.succProbability (F.forkIdealGame setup P n) : ℝ) ≤
      Game.succProbability (F.forkProbGame setup P n) + 4 / 2 ^ n := by
  classical
  have henn : F.forkIdealGame setup P n true ≤
      F.forkProbGame setup P n true + (((4 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simp only [forkIdealGame, forkProbGame, proverToStepAdversary, pmf_norm,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine Probability.PMF.bind_apply_le_add_const_on_support (setup n) true fun d _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun gw _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun p _ => ?_
    rcases p with ⟨tw, rw, st⟩
    exact F.forkIdeal_le_forkProb_step P n d gw tw rw st
  ennreal_to_real at henn
  simpa only [Game.coe_succProbability, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_pow] using
    henn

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
  have hrw : F.trExtractWord d tr =
      F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord :=
    F.ipaExtractStepWord_wordToWitness_tr d x tr hch hws
  cases hext : F.trExtractWord d tr with
  | witness wWord =>
    obtain ⟨w, hw, hcom, _⟩ :=
      F.ipaExtractStepWord_witness_spec d gens target round x hx w' hver (hrw.symm.trans hext)
    left; refine ⟨gens, hgens, tr.target, wWord, ?_, target, w, htrg.symm, hw, hcom⟩
    change (if ipaValid4ChallengesWord (F.order d) tr.challenges then
      (F.trExtractWord d tr).witness?.map (fun wWord => (tr.target, wWord)) else none) = _
    simp [hvc, hext, IPAExtractResultWord.witness?]
  | relation relWord =>
    right
    refine ⟨gens, hgens,
      ⟨target, round, x, hx, htrg, hrnd, hlenC, hlenW, hch, hws, hver⟩, ?_⟩
    simp [ipaStepRelWord?, hext, IPAExtractResultWord.relation?]

private theorem forkProb_le_succ_add_fail (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) :
    Game.succProbability (F.forkProbGame setup P n) ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
  classical
  let μ : PMF (F.Desc × IPAGensWord × IPAStepTranscriptWord) := do
    let d ← setup n
    let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
    let tr ← ProbComp.eval (F.proverToStepAdversary P n (d, gensWord))
    return (d, gensWord, tr)
  have hfp : F.forkProbGame setup P n = μ.bind fun p => PMF.pure (decide
      (∃ gens : IPAGens (ZMod (F.order p.1)) (F.Carrier p.1) 2,
        gens.toWord F p.1 = p.2.1 ∧ F.ipaStepTranscriptsProp p.1 0 gens p.2.2)) := by
    simp [forkProbGame, μ, pmf_norm]
  have hfail : F.ipaTreeExtractFailGame setup P n = μ.bind fun p => PMF.pure (decide
      (∃ gens : IPAGens (ZMod (F.order p.1)) (F.Carrier p.1) 2,
        gens.toWord F p.1 = p.2.1 ∧ F.ipaStepTranscriptsProp p.1 0 gens p.2.2 ∧
        (F.ipaStepRelWord? p.1 p.2.2).isSome)) := by
    simp [ipaTreeExtractFailGame, ipaStepRelWord?, trExtractWord, μ, pmf_norm]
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
    simp only [pmf_norm]
  rw [hfp, hsucc, hfail]
  refine Game.succProbability_bind_pure_le_add μ ?_
  rintro ⟨d, gw, tr⟩ _ htr
  simp only [decide_eq_true_eq] at htr ⊢
  exact F.forkProb_point_cases d gw tr htr

/-- **1-round (`2 → 1`) tree-forking knowledge-soundness inequality**: for any 1-round prover `P`
and any lower bound `1 < m ≤ F.order d` across `(setup n).support`, single-run acceptance `ε` and
4-fork extraction satisfy `ε^4 ≤ succProb(ipaTreeExtractSuccGame) + succProb(ipaTreeExtractFailGame)
+ 12 / (m - 1) + 4 / 2 ^ n`. -/
theorem pow_four_succProbability_ipaRound1AcceptGame_le (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n m : ℕ) (hm1 : 1 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) +
        12 / ((m : ℝ) - 1) + 4 / 2 ^ n := by
  have h1 := F.pow_four_ipaRound1AcceptGame_le_forkAll setup P n
  have h2 := F.forkAll_le_forkIdeal_add setup P n m hm1 hm
  have h3 := F.forkIdeal_le_forkProb_add setup P n
  have h4 : (Game.succProbability (F.forkProbGame setup P n) : ℝ) ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
    simpa only [NNReal.coe_add] using NNReal.coe_le_coe.mpr (F.forkProb_le_succ_add_fail setup P n)
  linarith

/-- **Asymptotic 1-round (`2 → 1`) knowledge extraction under `DiscreteLog`**: there exists a
negligible function `ν` such that `(ε_accept n) ^ 4 ≤ succProb(ipaTreeExtractSuccGame n) + ν n`
for every uniform strict PPT 1-round prover `P`. -/
theorem DiscreteLog.succProbability_ipaRound1AcceptGame_pow_four_le {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
        Game.succProbability (F.ipaTreeExtractSuccGame setup P n) + ν n := by
  have hfail := hDL.negligible_ipaTreeExtractFailGame hP
  have htriv := hDL.negligible_pure_nil
  let err (n : ℕ) : ℝ≥0 :=
    24 * Game.succProbability (F.discreteLogGame setup (fun _ _ => pure []) n) +
      (4 : ℝ≥0) / 2 ^ n
  have herr : Negligible err := by dsimp only [err]; negligible
  refine ⟨fun n => Game.succProbability (F.ipaTreeExtractFailGame setup P n) + err n,
    hfail.add herr, fun n => ?_⟩
  have h1 := F.pow_four_ipaRound1AcceptGame_le_forkAll setup P n
  have h2_enn : F.forkAllAcceptGame setup P n true ≤
      F.forkIdealGame setup P n true +
        24 * F.discreteLogGame setup (fun _ _ => pure []) n true := by
    classical
    rw [discreteLogGame_pure_nil_eq, ← ENNReal.tsum_mul_left]
    dsimp only [forkAllAcceptGame, forkIdealGame]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    rw [mul_left_comm 24 (setup n d), ← mul_add]
    refine mul_le_mul_of_nonneg_left
      (Probability.PMF.bind_apply_le_add_const_on_support _ true fun gw _ =>
        Probability.PMF.bind_apply_le_add_const_on_support _ true fun p _ => ?_) zero_le
    rcases p with ⟨tw, rw, st⟩
    have h2q : (2 : ℕ) ≤ F.order d := (F.prime_order d).two_le
    have hq0 : (F.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqm0 : ((F.order d - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinv_le : (12 : ℝ≥0∞) / ((F.order d - 1 : ℕ) : ℝ≥0∞) ≤
        24 * (F.order d : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl hqm0) (Or.inl (ENNReal.natCast_ne_top _)),
        mul_right_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl (ENNReal.natCast_ne_top _))]
      exact_mod_cast (by omega : 12 * F.order d ≤ 24 * (F.order d - 1))
    exact (F.forkAll_le_forkIdeal_inner P n d gw tw rw st).trans (add_le_add le_rfl hinv_le)
  have h2 : (Game.succProbability (F.forkAllAcceptGame setup P n) : ℝ) ≤
      Game.succProbability (F.forkIdealGame setup P n) +
        24 * Game.succProbability (F.discreteLogGame setup (fun _ _ => pure []) n) := by
    ennreal_to_real at h2_enn
    simpa only [Game.coe_succProbability] using h2_enn
  have h3 := F.forkIdeal_le_forkProb_add setup P n
  have h4 : (Game.succProbability (F.forkProbGame setup P n) : ℝ) ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
    simpa only [NNReal.coe_add] using NNReal.coe_le_coe.mpr (F.forkProb_le_succ_add_fail setup P n)
  have herr_coe : (err n : ℝ) =
      24 * Game.succProbability (F.discreteLogGame setup (fun _ _ => pure []) n) + 4 / 2 ^ n := by
    simp only [err, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div,
      NNReal.coe_pow]
  rw [NNReal.coe_add, herr_coe]
  linarith

/-- Specialized word-level commitment for length-`2` generator and witness vectors `gens` and
`w`. -/
private def honestCommit2Word (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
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
private def honestCrossTerms2Word (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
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
    F.honestCommit2Word d (gens.toWord F d) w.toWord = F.encode d (ipaCommit gens w) := by
  simp [honestCommit2Word, IPAGens.toWord, IPAWitness.toWord, List.ofFn_succ,
    F.smul_encode, F.add_encode, ipaCommit, dotProduct, Fin.sum_univ_two]

private theorem honestCrossTerms2Word_toWord (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (w : IPAWitness (ZMod (F.order d)) 2) :
    F.honestCrossTerms2Word d (gens.toWord F d) w.toWord =
      IPARound.toWord F d (ipaCrossTerms (k := 0) gens w) := by
  simp [honestCrossTerms2Word, IPARound.toWord, IPAGens.toWord, IPAWitness.toWord,
    List.ofFn_succ, F.smul_encode, F.add_encode, ipaCrossTerms, dotProduct,
    leftHalf, rightHalf, leftIdx, rightIdx]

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

private lemma computableInPolyTime_zeroAddSmul {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {s : α → ℕ} {e : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hs : ComputableInPolyTime s enc encNat)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun a => F.add (d a, F.encode (d a) 0, F.smul (d a, s a, e a)))
      enc encBits :=
  F.computableInPolyTime_add_comp hd (computableInPolyTime_encode_zero hd)
    (F.computableInPolyTime_smul_comp hd hs he)

private lemma computableInPolyTime_ipa2Atoms {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.order (d a)) enc encNat ∧
      ComputableInPolyTime (fun a => (w a).a.getD 0 0) enc encNat ∧
      ComputableInPolyTime (fun a => (w a).a.getD 1 0) enc encNat ∧
      ComputableInPolyTime (fun a => (w a).b.getD 0 0) enc encNat ∧
      ComputableInPolyTime (fun a => (w a).b.getD 1 0) enc encNat ∧
      ComputableInPolyTime (fun a => (gens a).g.getD 0 (F.encode (d a) 0)) enc encBits ∧
      ComputableInPolyTime (fun a => (gens a).g.getD 1 (F.encode (d a) 0)) enc encBits ∧
      ComputableInPolyTime (fun a => (gens a).h.getD 0 (F.encode (d a) 0)) enc encBits ∧
      ComputableInPolyTime (fun a => (gens a).h.getD 1 (F.encode (d a) 0)) enc encBits :=
  ⟨F.computableInPolyTime_order.comp hd,
    ComputableInPolyTime.listGetDWithInput (fallback := 0) (encIPAWitnessWord_a_polyTime hw)
      (.const 0),
    ComputableInPolyTime.listGetDWithInput (fallback := 0) (encIPAWitnessWord_a_polyTime hw)
      (.const 1),
    ComputableInPolyTime.listGetDWithInput (fallback := 0) (encIPAWitnessWord_b_polyTime hw)
      (.const 0),
    ComputableInPolyTime.listGetDWithInput (fallback := 0) (encIPAWitnessWord_b_polyTime hw)
      (.const 1),
    F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_g_polyTime hgens) 0,
    F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_g_polyTime hgens) 1,
    F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_h_polyTime hgens) 0,
    F.computableInPolyTime_listGetD_encode hd (encIPAGensWord_h_polyTime hgens) 1⟩

@[fun_prop]
private theorem computableInPolyTime_honestCommit2Word {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.honestCommit2Word (d a) (gens a) (w a)) enc encBits := by
  obtain ⟨hq, ha0, ha1, hb0, hb1, hgg0, hgg1, hgh0, hgh1⟩ :=
    F.computableInPolyTime_ipa2Atoms hd hgens hw
  have hz : ComputableInPolyTime (fun a =>
      (((w a).a.getD 0 0 * (w a).b.getD 0 0 + (w a).a.getD 1 0 * (w a).b.getD 1 0) %
        F.order (d a))) enc encNat := by realize_ppt
  have hgSum := F.computableInPolyTime_add_comp hd
    (F.computableInPolyTime_zeroAddSmul hd ha0 hgg0) (F.computableInPolyTime_smul_comp hd ha1 hgg1)
  have hhSum := F.computableInPolyTime_add_comp hd
    (F.computableInPolyTime_zeroAddSmul hd hb0 hgh0) (F.computableInPolyTime_smul_comp hd hb1 hgh1)
  exact F.computableInPolyTime_add_comp hd (F.computableInPolyTime_add_comp hd hgSum hhSum)
    (F.computableInPolyTime_smul_comp hd hz (encIPAGensWord_u_polyTime hgens))

@[fun_prop]
private theorem computableInPolyTime_honestCrossTerms2Word {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.honestCrossTerms2Word (d a) (gens a) (w a))
      enc encIPARoundWord := by
  obtain ⟨hq, ha0, ha1, hb0, hb1, hgg0, hgg1, hgh0, hgh1⟩ :=
    F.computableInPolyTime_ipa2Atoms hd hgens hw
  have hterm {sa sb : α → ℕ} {eg eh : α → List Bool}
      (hsa : ComputableInPolyTime sa enc encNat) (hsb : ComputableInPolyTime sb enc encNat)
      (heg : ComputableInPolyTime eg enc encBits) (heh : ComputableInPolyTime eh enc encBits) :
      ComputableInPolyTime (fun a =>
        F.add (d a, F.add (d a, F.add (d a, F.encode (d a) 0, F.smul (d a, sa a, eg a)),
          F.add (d a, F.encode (d a) 0, F.smul (d a, sb a, eh a))),
          F.smul (d a, (sa a * sb a) % F.order (d a), (gens a).u))) enc encBits :=
    F.computableInPolyTime_add_comp hd
      (F.computableInPolyTime_add_comp hd
        (F.computableInPolyTime_zeroAddSmul hd hsa heg)
        (F.computableInPolyTime_zeroAddSmul hd hsb heh))
      (F.computableInPolyTime_smul_comp hd
        (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hsa hsb) hq)
        (encIPAGensWord_u_polyTime hgens))
  exact (encIPARoundWord_mk_polyTime (hterm ha0 hb1 hgg1 hgh0)
    (hterm ha1 hb0 hgg0 hgh1)).of_enc_eq fun _ => rfl

/-- Honest 1-round (`2 → 1`) prover executing `honestCommit2Word`, `honestCrossTerms2Word`, and
`ipaFoldWitnessWord` on a witness oracle `witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord`. -/
noncomputable def honestRound1Prover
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
  · have hd : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => p.2.1)
        (encProd encUnary (encProd F.encDesc encIPAGensWord)) F.encDesc := by realize_ppt
    have hgens : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => p.2.2)
        (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAGensWord := by realize_ppt
    have hc := F.computableInPolyTime_honestCommit2Word hd hgens hw
    have hr := F.computableInPolyTime_honestCrossTerms2Word hd hgens hw
    have hpair : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord =>
        (F.honestCommit2Word p.2.1 p.2.2 (witness p.1 p.2),
          F.honestCrossTerms2Word p.2.1 p.2.2 (witness p.1 p.2), ([] : List Bool)))
        (encProd encUnary (encProd F.encDesc encIPAGensWord))
        (encProd encBits (encProd encIPARoundWord encBits)) := by realize_ppt
    exact hpair.isPPTOn.congr fun _ => rfl
  · let E0 := encProd encUnary (encProd F.encDesc encIPAGensWord)
    have hd : ComputableInPolyTime (fun q : (ℕ × F.Desc × IPAGensWord) × List Bool × ℕ =>
        q.1.2.1) (encProd E0 (encProd encBits encNat)) F.encDesc := by realize_ppt
    have hw' : ComputableInPolyTime (fun q : (ℕ × F.Desc × IPAGensWord) × List Bool × ℕ =>
        witness q.1.1 q.1.2) (encProd E0 (encProd encBits encNat)) encIPAWitnessWord := by
      realize_ppt
    have hx : ComputableInPolyTime (fun q : (ℕ × F.Desc × IPAGensWord) × List Bool × ℕ => q.2.2)
        (encProd E0 (encProd encBits encNat)) encNat := by realize_ppt
    exact (F.computableInPolyTime_ipaFoldWitnessWord hd hw' hx).isPPTOn.congr fun _ => rfl

private lemma honestRound1Prover_round1Accept_succ (setup : ℕ → PMF F.Desc)
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord) (n : ℕ)
    (hw : ∀ d ∈ (setup n).support,
      ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, witness n (d, gw) = w.toWord) :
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
      obtain ⟨w, hwW⟩ := hw d hd _ hgw
      have hcom : F.honestCommit2Word d (gens.toWord F d) (witness n (d, gens.toWord F d)) =
          F.encode d (ipaCommit gens w) := by
        rw [hwW, F.honestCommit2Word_toWord]
      have hrnd : F.honestCrossTerms2Word d (gens.toWord F d) (witness n (d, gens.toWord F d)) =
          (ipaCrossTerms (k := 0) gens w).toWord F d := by
        rw [hwW, F.honestCrossTerms2Word_toWord]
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
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord) (n : ℕ)
    (hw : ∀ d ∈ (setup n).support,
      ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, witness n (d, gw) = w.toWord) :
    Game.succProbability (F.ipaTreeExtractFailGame setup (F.honestRound1Prover witness) n) =
      0 := by
  classical
  refine ENNReal.coe_inj.mp ((Game.coe_succProbability_ennreal _).trans ?_)
  rw [ENNReal.coe_zero]
  simp only [ipaTreeExtractFailGame, proverToStepAdversary, honestRound1Prover,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun d => ?_
  by_cases hd : d ∈ (setup n).support
  · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun gw => ?_)
    by_cases hgw : gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support
    · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun xs => ?_)
      refine mul_eq_zero_of_right _ ?_
      obtain ⟨gens, rfl⟩ := F.mem_support_ipaSampleGensWord n d 2 hgw
      obtain ⟨w, hwW⟩ := hw d hd _ hgw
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
probability at least `1 - 12 / (m - 1) - 4 / 2 ^ n`. -/
theorem honestRound1Prover_completeness (setup : ℕ → PMF F.Desc)
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord) (n m : ℕ)
    (hw : ∀ d ∈ (setup n).support, ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, witness n (d, gw) = w.toWord)
    (hm1 : 1 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    Game.succProbability (F.ipaRound1AcceptGame setup (F.honestRound1Prover witness) n) = 1 ∧
      Game.succProbability (F.ipaTreeExtractFailGame setup (F.honestRound1Prover witness) n) = 0 ∧
      1 - (12 / ((m : ℝ) - 1) + 4 / 2 ^ n) ≤
        Game.succProbability (F.ipaTreeExtractSuccGame setup (F.honestRound1Prover witness) n) := by
  have hacc := F.honestRound1Prover_round1Accept_succ setup witness n hw
  have hfail := F.honestRound1Prover_treeExtractFail_zero setup witness n hw
  have hbound := F.pow_four_succProbability_ipaRound1AcceptGame_le setup
    (F.honestRound1Prover witness) n m hm1 hm
  rw [hacc, hfail] at hbound
  simp only [NNReal.coe_one, one_pow, NNReal.coe_zero, add_zero] at hbound
  exact ⟨hacc, hfail, by linarith⟩

end Round1TreeForking

end Cslib.Crypto.PrimeOrderGroupFamily
