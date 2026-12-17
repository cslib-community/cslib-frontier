/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.EliminationPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.ThresholdFormula
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.LinearEquivalence
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Uniform Polynomial-Time LSSS and Threshold Formula Compilation

This module supplies uniform multi-tape Turing-machine bit-operation complexity certificates and
word-level implementations over prime fields `ZMod q` (and general `FieldOps.IsPolyTime` carriers)
for the linear and threshold secret-sharing open items in `Linear.lean` and `ThresholdFormula.lean`
(#5293, #5684), building on `CslibFrontier.Computability.Circuit.SpanProgram.EliminationPolyTime`:

* **Word-level prime-field LSSS ([BonehShoup2023], Theorem 22.13, p. 980):**
  `linearShareWord` (`IsPPTOn` via `ProbComp.sampleModNat`, within total-variation distance `2⁻ⁿ`
  of `linearUniformAccessScheme`) and deterministic `linearCombineWord` (`ComputableInPolyTime` via
  `WordMSP.recombinationWord`, eliminating `Classical.choose`), with exact authorized secret
  reconstruction and `2 * 2⁻ⁿ` statistical privacy against unauthorized coalitions.
* **Uniform threshold formula compiler ([BonehShoup2023], Theorem 22.16, pp. 982–983; #5684):**
  `compileThresholdWord` uniformly compiles monotone `ThresholdFormula`s using evaluation points
  `ops.node (i + 1)` into `WordMSP`s representing `ThresholdFormula.toMonotoneSpanProgram` (and
  recognizing `φ.accessStructure` whenever `φ.IsValid` and `φ.maxFanin < q`), with a
  `ComputableInPolyTime` certificate over arbitrary `FieldOps.IsPolyTime` and composed uniform PPT
  sharing (`thresholdShareWord`) and polynomial-time combining (`thresholdCombineWord`).

## Scope

* Deterministic combining (`linearCombineWord`, `thresholdCombineWord`) and formula compilation
  (`compileThresholdWord`) hold uniformly over any `FieldOps.IsPolyTime` carrier (and specialize to
  binary `encNat` representations of prime fields `ZMod q`).
* Probabilistic sharing (`linearShareWord`, `thresholdShareWord`) and statistical closeness to
  `linearUniformAccessScheme` restrict to prime fields `ZMod q` with binary `encNat q`; infinite
  fields and non-monotone Boolean formulas with negation are outside scope.
* Formula acceptance equivalence and derived LSSS security assume valid monotone gates
  (`ThresholdFormula.IsValid`: `1 ≤ k ≤ args.length`) and strictly enough distinct nonzero field
  nodes (`φ.maxFanin < q`).

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Version 0.6, Section 22.5.2, Construction 22.2, Theorems 22.13 and 22.16 (pp. 978–983).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Circuits Cslib.Circuits.WordMSP
open Cslib.Probability Cslib.Probability.PMF Finset Turing.MultiTapeTM
open scoped Matrix ENNReal

/-! ### Word-level LSSS over prime fields `ZMod q` (Theorem 22.13) -/

section WordLSSS

private lemma zmodBinOps_norm_lt {q : ℕ} (hq : 0 < q) (a : ℕ) :
    (FieldOps.zmodBinOps q).norm a < q := by
  simpa [FieldOps.zmodBinOps, FieldOps.zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt a hq

private lemma zmodBinOps_add_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    (FieldOps.zmodBinOps q).add a b < q := by
  simpa [FieldOps.zmodBinOps, FieldOps.zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt _ hq

private lemma zmodBinOps_mul_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    (FieldOps.zmodBinOps q).mul a b < q := by
  simpa [FieldOps.zmodBinOps, FieldOps.zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt _ hq

private lemma zmodBinOps_dot_lt {q : ℕ} (hq : 0 < q) (u v : List ℕ) :
    (FieldOps.zmodBinOps q).dot u v < q := by
  unfold FieldOps.dot
  induction (List.range (min u.length v.length)) using List.reverseRecOn with
  | nil => simpa [FieldOps.zmodBinOps, FieldOps.zmodOps] using hq
  | append_singleton _ _ _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact zmodBinOps_add_lt hq _ _

/-- Deterministic word-level LSSS sharing map for `w` over `ops`, given randomness list `k` and
secret `secret`. Computes party `i`'s row dot products against `secret :: k`. -/
@[expose] def linearShareWithKey {α : Type} (ops : FieldOps α) (w : WordMSP α)
    (k : List α) (secret : α) : List (List α) :=
  let key := secret :: (List.range w.tailDim).map fun j => k.getD j ops.zero
  w.partyRows.map fun mat => mat.map fun row => ops.dot row key

/-- Uniform PPT word-level LSSS sharing over prime field `ZMod q`: samples `w.tailDim` residues
using `n + w.tailDim + q.size` fair bits each via `ProbComp.sampleModNat` and evaluates
`linearShareWithKey (FieldOps.zmodBinOps q)`. -/
noncomputable def linearShareWord (n q : ℕ) (w : WordMSP ℕ) (secret : ℕ) :
    ProbComp (List (List ℕ)) :=
  (fun k => linearShareWithKey (FieldOps.zmodBinOps q) w k secret) <$>
    OracleComp.replicate w.tailDim (ProbComp.sampleModNat (n + w.tailDim + q.size) q)

/-- Deterministic polynomial-time word-level LSSS combiner (`C` in [BonehShoup2023],
Theorem 22.13 / 22.14(a)): computes coalition weights via `w.recombinationWord` and forms the
weighted sum of member shares (normalized via `ops.norm`, ignoring non-members). -/
@[expose] def linearCombineWord {α : Type} [DecidableEq α] (ops : FieldOps α) (w : WordMSP α)
    (coal : List ℕ) (shares : List (List α)) : α :=
  let recomb := w.recombinationWord ops coal
  ops.norm (((List.range w.partyRows.length).filter fun i => decide (i ∈ coal)).foldl
    (fun acc i => ops.add acc (ops.dot (recomb.getD i []) (shares.getD i []))) ops.zero)

/-- Mask a word share vector to the coalition `coal` (replacing non-members' shares by `[]`). -/
@[expose] def maskShares (coal : List ℕ) (shares : List (List ℕ)) : List (List ℕ) :=
  shares.zipIdx.map fun p => if decide (p.2 ∈ coal) then p.1 else []

/-- Canonical encoding of typed `LinearShare P` vectors into word lists via `toNat`. -/
@[expose] def encodeShares {F : Type*} {N : ℕ} (P : MonotoneSpanProgram F (Fin N))
    (toNat : F → ℕ) (sh : (i : Fin N) → LinearShare P i) : List (List ℕ) :=
  List.ofFn fun i : Fin N => List.ofFn fun r : Fin (P.rowDim i) => toNat (sh i r)

/-- Canonical encoding of a coalition view `((i : s) → LinearShare P i.val)` masked to `s`. -/
@[expose] def encodeView {F : Type*} {N : ℕ} (P : MonotoneSpanProgram F (Fin N))
    (toNat : F → ℕ) (s : Finset (Fin N)) (v : (i : s) → LinearShare P i.val) :
    List (List ℕ) :=
  List.ofFn fun i : Fin N =>
    if h : i ∈ s then List.ofFn fun r : Fin (P.rowDim i) => toNat (v ⟨i, h⟩ r) else []

theorem linearShareWithKey_zmodBin_eq_encodeShares {q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P)
    (k : LinearKey P) (secret : ℕ) :
    linearShareWithKey (FieldOps.zmodBinOps q) w (List.ofFn fun j => (k j).val) secret =
      encodeShares P ZMod.val (linearShare P k (secret : ZMod q)) := by
  have hq : q.Prime := Fact.out
  have hz := FieldOps.zmodBinOps_lawful (p := q)
  let key := secret :: (List.range w.tailDim).map fun j =>
    (List.ofFn fun j => (k j).val).getD j (FieldOps.zmodBinOps q).zero
  have hkey_len : key.length = P.tailDim + 1 := by simp [key, hw.tailDim_eq]
  have hkey_cast (c : Fin (P.tailDim + 1)) :
      (key.getD c.val (FieldOps.zmodBinOps q).zero : ZMod q) =
        @Fin.cons P.tailDim (fun _ => ZMod q) (secret : ZMod q) k c := by
    refine Fin.cases ?_ (fun j => ?_) c
    · simp [key]
    · have hj : j.val < w.tailDim := hw.tailDim_eq.symm ▸ j.isLt
      simp [key, hw.tailDim_eq]
  refine List.ext_getElem (by simp [linearShareWithKey, encodeShares, hw.partyRows_length])
    fun i hi _ => ?_
  have hiN : i < N := by simpa [linearShareWithKey, hw.partyRows_length] using hi
  let p : Fin N := ⟨i, hiN⟩
  have hp : i < w.partyRows.length := hw.partyRows_length.symm ▸ hiN
  have hrow_p := hw.rowDim_eq p
  rw [List.getD_eq_getElem _ _ hp] at hrow_p
  simp only [linearShareWithKey, encodeShares, List.getElem_map, List.getElem_ofFn]
  refine List.ext_getElem (by rw [List.length_map, hrow_p, List.length_ofFn]) fun r hr _ => ?_
  have hr_w : r < w.partyRows[i].length := by simpa using hr
  have hrP : r < P.rowDim p := hrow_p ▸ hr_w
  let r' : Fin (P.rowDim p) := ⟨r, hrP⟩
  simp only [List.getElem_map, List.getElem_ofFn]
  have hlt : (FieldOps.zmodBinOps q).dot w.partyRows[i][r] key < q :=
    zmodBinOps_dot_lt hq.pos _ _
  have hmin : min (w.partyRows[i][r]).length key.length ≤ P.tailDim + 1 :=
    (Nat.min_le_right _ _).trans hkey_len.le
  have hcast :
      (((FieldOps.zmodBinOps q).dot w.partyRows[i][r] key : ℕ) : ZMod q) =
        linearShare P k (secret : ZMod q) p r' := by
    rw [hz.toRingLawful.toRing_dot _ _ hmin, linearShare, Matrix.mulVec]
    refine congrArg₂ dotProduct (funext fun c => ?_) (funext hkey_cast)
    have hent := hw.entry_eq p r' c
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hr_w] at hent
    exact hent
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hlt] at hval
  exact hval

theorem maskShares_encodeShares {F : Type*} {N : ℕ} (P : MonotoneSpanProgram F (Fin N))
    (toNat : F → ℕ) (coal : List ℕ) (s : Finset (Fin N))
    (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) (sh : (i : Fin N) → LinearShare P i) :
    maskShares coal (encodeShares P toNat sh) = encodeView P toNat s fun i => sh i.val := by
  refine List.ext_getElem (by simp [maskShares, encodeShares, encodeView]) fun i hi _ => ?_
  have hiN : i < N := by simpa [maskShares, encodeShares] using hi
  simp only [maskShares, encodeShares, encodeView, List.getElem_map, List.getElem_zipIdx,
    Nat.zero_add, List.getElem_ofFn]
  by_cases his : (⟨i, hiN⟩ : Fin N) ∈ s
  · have hmem : decide (i ∈ coal) = true := decide_eq_true ((hcoal ⟨i, hiN⟩).2 his)
    rw [ite_eq_left (by simp [hmem]), dite_eq_left his]
  · have hmem : decide (i ∈ coal) = false := decide_eq_false (mt (hcoal ⟨i, hiN⟩).1 his)
    rw [ite_eq_right (by simp [hmem]), dite_eq_right his]

/-- **Statistical closeness to ideal LSSS sharing** ([BonehShoup2023], Theorem 22.13):
over any prime field `ZMod q`, `linearShareWord n q w secret` is within total-variation distance
`2⁻ⁿ` of the ideal `linearUniformAccessScheme P` distribution. -/
theorem closeTo_linearShareWord_linearUniformAccessScheme {n q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P) (secret : ℕ) :
    CloseTo
      (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
        (secret : ZMod q)).map (encodeShares P ZMod.val))
      (ProbComp.eval (linearShareWord n q w secret)) ((2 : ℝ≥0∞)⁻¹ ^ n) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hrep := ProbComp.closeTo_replicate_sampleModNat_add_size w.tailDim n q
  rw [one_div, ENNReal.inv_pow] at hrep
  have hmap := hrep.map (fun k => linearShareWithKey (FieldOps.zmodBinOps q) w k secret)
  rw [PMF.map_comp] at hmap
  rw [linearShareWord, ProbComp.eval_map]
  have hid :
      ((uniformOfFintype (Fin w.tailDim → ZMod q)).map
        fun v => linearShareWithKey (FieldOps.zmodBinOps q) w (List.ofFn fun j => (v j).val)
          secret) =
        ((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
          (secret : ZMod q)).map (encodeShares P ZMod.val) := by
    let e : (Fin w.tailDim → ZMod q) ≃ LinearKey P :=
      Equiv.piCongrLeft' (fun _ => ZMod q) (Fin.castOrderIso hw.tailDim_eq).toEquiv
    rw [← PMF.uniformOfFintype_map_equiv e.symm, PMF.map_comp, AccessScheme.shareDist,
      PMF.map_comp]
    congr 1
    funext k
    simp only [Function.comp_def, linearUniformAccessScheme, AccessScheme.monoSources,
      linearAccessScheme]
    have hek : List.ofFn (fun j => (e.symm k j).val) =
        List.ofFn (fun j : Fin P.tailDim => (k j).val) := by
      refine List.ext_getElem (by simp [hw.tailDim_eq]) fun j hj _ => ?_
      simp [e, hw.tailDim_eq]
    rw [hek]
    exact linearShareWithKey_zmodBin_eq_encodeShares hw k secret
  simpa only [Function.comp_def, hid] using hmap

/-- **Statistical privacy of `linearShareWord`** ([BonehShoup2023], Theorem 22.13): for every
unauthorized coalition `s`, the views of any two secrets are within statistical distance
`2 * 2⁻ⁿ`. -/
theorem closeTo_view_linearShareWord_of_not_accepts {n q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (hs : ¬ P.Accepts s) (m₀ m₁ : ℕ) :
    CloseTo
      ((ProbComp.eval (linearShareWord n q w m₀)).map (maskShares coal))
      ((ProbComp.eval (linearShareWord n q w m₁)).map (maskShares coal))
      (2 * (2 : ℝ≥0∞)⁻¹ ^ n) := by
  have h₀ := ((closeTo_linearShareWord_linearUniformAccessScheme (n := n) hw m₀).map
    (maskShares coal)).symm
  have h₁ := (closeTo_linearShareWord_linearUniformAccessScheme (n := n) hw m₁).map
    (maskShares coal)
  have hideal :
      (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
        (m₀ : ZMod q)).map (encodeShares P ZMod.val)).map (maskShares coal) =
      (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
        (m₁ : ZMod q)).map (encodeShares P ZMod.val)).map (maskShares coal) := by
    have hfactor (m : ℕ) :
        (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
          (m : ZMod q)).map (encodeShares P ZMod.val)).map (maskShares coal) =
        ((linearUniformAccessScheme P).viewDist (uniformOfFintype (LinearKey P)) s
          (m : ZMod q)).map (encodeView P ZMod.val s) := by
      rw [AccessScheme.viewDist, AccessStructure.viewDistOf, AccessScheme.shareDist,
        PMF.map_comp, PMF.map_comp, PMF.map_comp]
      congr 1
      funext k
      exact maskShares_encodeShares P ZMod.val coal s hcoal _
    rw [hfactor m₀, hfactor m₁,
      (linearUniformAccessScheme P).viewDist_eq_of_not_authorized (Set.mem_singleton _) hs
        (m₀ : ZMod q) (m₁ : ZMod q)]
  have htrans := h₀.trans (hideal ▸ h₁)
  simpa only [two_mul] using htrans

/-- **Correctness of word-level combining** over any lawful `ops`: for any accepted coalition
`s`, `linearCombineWord` recovers `toField secret` from `linearShareWithKey` shares. -/
theorem toField_linearCombineWord_linearShareWithKey {α : Type} {F : Type*} [Field F]
    [DecidableEq α] {ops : FieldOps α} {toField : α → F} {q N : ℕ}
    (h : ops.Lawful toField q) {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)}
    (hw : RepresentsMSP ops toField w P) (coal : List ℕ) (s : Finset (Fin N))
    (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) (hs : P.Accepts s)
    (k : List α) (secret : α) :
    toField (linearCombineWord ops w coal (linearShareWithKey ops w k secret)) =
      toField secret := by
  classical
  have hrec := toField_recombinationWord h hw coal s hcoal
  let kF : LinearKey P := fun j => toField (k.getD j.val ops.zero)
  let key := secret :: (List.range w.tailDim).map fun j => k.getD j ops.zero
  have hkey_len : key.length = P.tailDim + 1 := by simp [key, hw.tailDim_eq]
  have hkey_cast (c : Fin (P.tailDim + 1)) :
      toField (key.getD c.val ops.zero) =
        @Fin.cons P.tailDim (fun _ => F) (toField secret) kF c := by
    refine Fin.cases ?_ (fun j => ?_) c
    · simp [key]
    · simp [key, hw.tailDim_eq, kF]
  let term (i : ℕ) : α :=
    ops.dot ((w.recombinationWord ops coal).getD i [])
      ((linearShareWithKey ops w k secret).getD i [])
  have hfold : ∀ (idxs : List ℕ) (acc : α),
      toField (idxs.foldl (fun a i => ops.add a (term i)) acc) =
        toField acc + (idxs.map fun i => toField (term i)).sum := by
    intro idxs
    induction idxs with
    | nil =>
      intro acc
      simp
    | cons idx idxs ih =>
      intro acc
      rw [List.foldl_cons, ih, h.toRing_add, List.map_cons, List.sum_cons, add_assoc]
  dsimp only [linearCombineWord]
  rw [h.toRing_norm, hfold, h.toRing_zero, zero_add]
  let idxs := (List.range w.partyRows.length).filter fun i => decide (i ∈ coal)
  have hidxs_nd : idxs.Nodup := (List.nodup_range).filter _
  have hidxs_mem (i : ℕ) : i ∈ idxs ↔ ∃ hi : i < N, (⟨i, hi⟩ : Fin N) ∈ s := by
    simp only [idxs, List.mem_filter, List.mem_range, decide_eq_true_eq, hw.partyRows_length]
    exact ⟨fun ⟨hi, hc⟩ => ⟨hi, (hcoal ⟨i, hi⟩).1 hc⟩,
      fun ⟨hi, hs'⟩ => ⟨hi, (hcoal ⟨i, hi⟩).2 hs'⟩⟩
  rw [← List.sum_toFinset _ hidxs_nd]
  have hsum :
      (∑ i ∈ idxs.toFinset, toField (term i)) =
        ∑ p : s, P.recombination s p.val ⬝ᵥ linearShare P kF (toField secret) p.val := by
    refine Finset.sum_bij (fun i hi => ⟨⟨i, ((hidxs_mem i).1 (List.mem_toFinset.1 hi)).1⟩,
        ((hidxs_mem i).1 (List.mem_toFinset.1 hi)).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ heq => by simpa using congrArg (fun x : s => x.val.val) heq)
      (fun p _ => ⟨p.val.val,
        List.mem_toFinset.2 ((hidxs_mem p.val.val).2 ⟨p.val.isLt, p.property⟩), rfl⟩)
      (fun i hi => ?_)
    have ⟨hiN, _⟩ := (hidxs_mem i).1 (List.mem_toFinset.1 hi)
    let p : Fin N := ⟨i, hiN⟩
    have hre_len := (hrec.2 p).1
    have hsh_len : ((linearShareWithKey ops w k secret).getD i []).length = P.rowDim p := by
      have hp : i < w.partyRows.length := hw.partyRows_length.symm ▸ hiN
      have hrow := hw.rowDim_eq p
      rw [List.getD_eq_getElem _ _ hp] at hrow
      rw [List.getD_eq_getElem _ _ (by simp [linearShareWithKey, hp])]
      simp [linearShareWithKey, hrow]
    have hmin : min ((w.recombinationWord ops coal).getD i []).length
        ((linearShareWithKey ops w k secret).getD i []).length ≤ P.rowDim p := by omega
    rw [show term i = ops.dot ((w.recombinationWord ops coal).getD p.val [])
      ((linearShareWithKey ops w k secret).getD p.val []) from rfl,
      h.toRingLawful.toRing_dot _ _ hmin]
    refine congrArg₂ dotProduct (funext fun r => (hrec.2 p).2 r) (funext fun r => ?_)
    have hp : i < w.partyRows.length := hw.partyRows_length.symm ▸ hiN
    have hrow := hw.rowDim_eq p
    rw [List.getD_eq_getElem _ _ hp] at hrow
    have hsh_p : p.val < (linearShareWithKey ops w k secret).length := by
      rw [linearShareWithKey, List.length_map]
      exact hp
    rw [List.getD_eq_getElem (linearShareWithKey ops w k secret) [] hsh_p]
    simp only [linearShareWithKey]
    have hrw : r.val < w.partyRows[i].length := hrow.symm ▸ r.isLt
    rw [List.getElem_map, List.getD_eq_getElem (w.partyRows[i].map _) ops.zero (by simp [hrw]),
      List.getElem_map]
    have hmin_c : min w.partyRows[i][r.val].length key.length ≤ P.tailDim + 1 :=
      (Nat.min_le_right _ _).trans hkey_len.le
    rw [h.toRingLawful.toRing_dot _ _ hmin_c, linearShare, Matrix.mulVec]
    refine congrArg₂ dotProduct (funext fun c => ?_) (funext hkey_cast)
    have hent := hw.entry_eq p r c
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hrw] at hent
    exact hent
  rw [hsum]
  exact sum_recombination_dotProduct_linearShare P hs kF (toField secret)

/-- **End-to-end correctness of word-level `ZMod q` LSSS**: for every prime `q`, accepted
coalition `s`, and share profile `sh` supported by `linearShareWord n q w secret`,
`linearCombineWord` recovers `secret % q`. -/
theorem linearCombineWord_linearShareWord_eq_mod {n q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (hs : P.Accepts s) (secret : ℕ) {sh : List (List ℕ)}
    (hsh : sh ∈ (ProbComp.eval (linearShareWord n q w secret)).support) :
    linearCombineWord (FieldOps.zmodBinOps q) w coal sh = secret % q := by
  have hq : q.Prime := Fact.out
  rw [linearShareWord, ProbComp.eval_map, PMF.mem_support_map_iff] at hsh
  rcases hsh with ⟨k, _, rfl⟩
  have hcast := toField_linearCombineWord_linearShareWithKey
    (FieldOps.zmodBinOps_lawful (p := q)) hw coal s hcoal hs k secret
  have hlt : linearCombineWord (FieldOps.zmodBinOps q) w coal
      (linearShareWithKey (FieldOps.zmodBinOps q) w k secret) < q :=
    zmodBinOps_norm_lt hq.pos _
  simpa [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast] using congrArg ZMod.val hcast

section WordLSSSPolyTime

open ComputableInPolyTime

/-- Uniform polynomial-time certificate for `linearShareWithKey`. -/
theorem computableInPolyTime_linearShareWithKey {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {k : γ → List α} {secret : γ → α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hk : ComputableInPolyTime k encIn (encList encα))
    (hsec : ComputableInPolyTime secret encIn encα) :
    ComputableInPolyTime (fun x => linearShareWithKey (ops (s x)) (w x) (k x) (secret x))
      encIn (encWordMatrix encα) := by
  dsimp only [encWordMatrix]
  let keyFn (x : γ) := secret x :: (List.range (w x).tailDim).map fun j =>
    (k x).getD j (ops (s x)).zero
  have htail : ComputableInPolyTime (fun x => (w x).tailDim) encIn encUnary := by realize_ppt
  have hkeyEntry : ComputableInPolyTime (fun p : γ × ℕ => (k p.1).getD p.2 (ops (s p.1)).zero)
      (encProd encIn encUnary) encα :=
    listGetD_dyn (hk.comp (fst _ _)) (snd _ _) (h.zero (hs.comp (fst _ _)))
  have hkeyTail := mapWith (par := fun x => x) (list := fun x => List.range (w x).tailDim)
    hkeyEntry id' (range.comp htail)
  have hkey : ComputableInPolyTime keyFn encIn (encList encα) :=
    (ComputableInPolyTime.cons encα).comp (hsec.prod hkeyTail)
  have hfst : ComputableInPolyTime (fun p : (γ × List (List α)) × List α => p.1.1)
      (encProd (encProd encIn (encList (encList encα))) (encList encα)) encIn :=
    (fst encIn (encList (encList encα))).comp (fst _ _)
  have hdot := h.dot (hs.comp hfst) (snd _ _) (hkey.comp hfst)
  have hmat := mapWith (par := fun p : γ × List (List α) => p) (list := fun p => p.2)
    hdot id' (snd _ _)
  have hrows := mapWith (par := fun x : γ => x) (list := fun x => (w x).partyRows)
    hmat id' (by realize_ppt)
  simpa [linearShareWithKey, keyFn] using hrows

/-- **Uniform strict-PPT sharing certificate** ([BonehShoup2023], Theorem 22.13):
`linearShareWord` over `ZMod q` runs in uniform strict probabilistic polynomial time on inputs
`(n, (q, (w, secret)))` (`n` in unary, `q` and `secret` in binary). -/
theorem isPPTOn_linearShareWord :
    IsPPTOn (encProd encUnary (encProd encNat (encProd (encWordMSP ℕ encNat) encNat)))
      (encWordMatrix encNat)
      (fun inp => linearShareWord inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  unfold linearShareWord
  have hsample :
      IsPPTOn (encProd encUnary (encProd encNat (encProd (encWordMSP ℕ encNat) encNat)))
        (encList encNat)
        (fun inp => OracleComp.replicate inp.2.2.1.tailDim
          (ProbComp.sampleModNat (inp.1 + inp.2.2.1.tailDim + inp.2.1.size) inp.2.1)) :=
    (isPPTOn_sampleModNat (by realize_ppt) (by realize_ppt)).replicate (by realize_ppt)
  refine hsample.map_with ?_
  exact computableInPolyTime_linearShareWithKey FieldOps.zmodBinOps_isPolyTime
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- **Uniform polynomial-time combining certificate** ([BonehShoup2023], Theorem 22.13):
`linearCombineWord` is polynomial-time over any `FieldOps.IsPolyTime`. -/
theorem computableInPolyTime_linearCombineWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {coal : γ → List ℕ} {sh : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encα)) :
    ComputableInPolyTime (fun x => linearCombineWord (ops (s x)) (w x) (coal x) (sh x))
      encIn encα := by
  dsimp only [encWordMatrix] at hsh
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  let B' (x : γ) := B (s x) + (encα (ops (s x)).zero).length
  have hB' : PolyBounded (fun x => (encIn x).length) B' :=
    (hB.comp hs.polyBounded_length).add (h.zero hs).polyBounded_length
  have hrec := computableInPolyTime_recombinationWord h hs hw hcoal
  dsimp only [encWordMatrix] at hrec
  let listFn (x : γ) := (List.range (w x).partyRows.length).filter fun i => decide (i ∈ coal x)
  have hlistFn : ComputableInPolyTime listFn encIn (encList encUnary) := by realize_ppt
  have hqx : ComputableInPolyTime (fun q : (γ × α) × ℕ => q.1.1)
      (encProd (encProd encIn encα) encUnary) encIn := (fst _ _).comp (fst _ _)
  have hacc : ComputableInPolyTime (fun q : (γ × α) × ℕ => q.1.2)
      (encProd (encProd encIn encα) encUnary) encα := (snd _ _).comp (fst _ _)
  have hstep : ComputableInPolyTime
      (fun q : (γ × α) × ℕ => (ops (s q.1.1)).add q.1.2
        ((ops (s q.1.1)).dot
          (((w q.1.1).recombinationWord (ops (s q.1.1)) (coal q.1.1)).getD q.2 [])
          ((sh q.1.1).getD q.2 [])))
      (encProd (encProd encIn encα) encUnary) encα :=
    h.add (hs.comp hqx) hacc
      (h.dot (hs.comp hqx) (listGetDWithInput (hrec.comp hqx) (snd _ _) [])
        (listGetDWithInput (hsh.comp hqx) (snd _ _) []))
  have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encα) (par := fun x => x) (list := listFn) (init := fun x => (ops (s x)).zero)
    (step := fun x acc i => (ops (s x)).add acc
      ((ops (s x)).dot (((w x).recombinationWord (ops (s x)) (coal x)).getD i [])
        ((sh x).getD i [])))
    id' hlistFn (h.zero hs) hstep
    (fun x _ acc => (encα acc).length ≤ B' x)
    (fun x => Nat.le_add_left _ _)
    (fun x _ _ _ _ _ => (hadd_le (s x) _ _).trans (Nat.le_add_right _ _))
    (size := B') hB' (fun _ _ _ _ hacc => hacc)).1
  exact h.norm hs hfold

/-- **Uniform binary polynomial-time combining certificate** over `ZMod q`
(`FieldOps.zmodBinOps`). -/
@[fun_prop]
theorem computableInPolyTime_linearCombineWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → WordMSP ℕ} {coal : γ → List ℕ} {sh : γ → List (List ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn (encWordMSP ℕ encNat))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encNat)) :
    ComputableInPolyTime (fun x =>
        linearCombineWord (FieldOps.zmodBinOps (q x)) (w x) (coal x) (sh x))
      encIn encNat :=
  computableInPolyTime_linearCombineWord FieldOps.zmodBinOps_isPolyTime hq hw hcoal hsh

end WordLSSSPolyTime

end WordLSSS

/-! ### Uniform threshold formula compiler (Theorem 22.16; #5684) -/

section ThresholdFormulaCompiler

/-- Postorder instruction token for serializing `ThresholdFormula ℕ`: either a leaf party index
(`isGate = false`, `arg1 = p`) or a threshold gate (`isGate = true`, `arg1 = k`, `arg2 = m`). -/
structure FormulaToken where
  /-- `false` for a leaf party, `true` for a threshold gate. -/
  isGate : Bool
  /-- Party label for a leaf, or threshold `k` for a gate. -/
  arg1 : ℕ
  /-- Unused (`0`) for a leaf, or child arity `m` for a gate. -/
  arg2 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary-compatible framed encoding of `FormulaToken` with unary party/threshold/arity. -/
enc_structure encFormulaToken : FormulaToken where
  isGate : encBool,
  arg1 : encUnary,
  arg2 : encUnary

namespace ThresholdFormula

mutual

/-- Postorder linearization of a `ThresholdFormula ℕ`. -/
@[expose] def toPostorder : ThresholdFormula ℕ → List FormulaToken
  | .leaf p => [{ isGate := false, arg1 := p, arg2 := 0 }]
  | .threshold k args =>
    toPostorderList args ++ [{ isGate := true, arg1 := k, arg2 := args.length }]

/-- Helper linearizing a list of child threshold formulas in order. -/
@[expose] def toPostorderList : List (ThresholdFormula ℕ) → List FormulaToken
  | [] => []
  | c :: cs => c.toPostorder ++ toPostorderList cs

end

private def parsePostorder :
    List (ThresholdFormula ℕ) → List FormulaToken → Option (List (ThresholdFormula ℕ))
  | stk, [] => some stk
  | stk, tok :: rest =>
    if tok.isGate then
      if tok.arg2 ≤ stk.length then
        parsePostorder (.threshold tok.arg1 (stk.take tok.arg2).reverse :: stk.drop tok.arg2) rest
      else
        none
    else
      parsePostorder (.leaf tok.arg1 :: stk) rest

private theorem parsePostorder_toPostorder_append (φ : ThresholdFormula ℕ)
    (stk : List (ThresholdFormula ℕ)) (rest : List FormulaToken) :
    parsePostorder stk (φ.toPostorder ++ rest) = parsePostorder (φ :: stk) rest := by
  induction φ using ThresholdFormula.recOn' generalizing stk rest with
  | leaf p => rfl
  | threshold k args ih =>
    have hlist (xs acc : List (ThresholdFormula ℕ)) (rest' : List FormulaToken)
        (hih : ∀ c ∈ xs, ∀ s r, parsePostorder s (c.toPostorder ++ r) = parsePostorder (c :: s) r) :
        parsePostorder acc (toPostorderList xs ++ rest') =
          parsePostorder (xs.reverse ++ acc) rest' := by
      induction xs generalizing acc with
      | nil => rfl
      | cons c cs ihcs =>
        rw [toPostorderList]
        simp only [List.append_assoc, List.reverse_cons, List.singleton_append]
        rw [hih c (by simp), ihcs (c :: acc) (fun x hx => hih x (by simp [hx]))]
    simp only [toPostorder, List.append_assoc, List.singleton_append]
    rw [hlist args stk (({ isGate := true, arg1 := k, arg2 := args.length } : FormulaToken) :: rest)
      ih]
    simp [parsePostorder, List.length_reverse]

/-- `ThresholdFormula.toPostorder` is injective (uniquely parsable). -/
theorem toPostorder_injective : Function.Injective toPostorder := by
  intro φ₁ φ₂ h
  have hparse : parsePostorder [] φ₁.toPostorder = parsePostorder [] φ₂.toPostorder := by
    rw [h]
  have h1 : parsePostorder [] φ₁.toPostorder = some [φ₁] := by
    simpa [parsePostorder] using parsePostorder_toPostorder_append φ₁ [] []
  have h2 : parsePostorder [] φ₂.toPostorder = some [φ₂] := by
    simpa [parsePostorder] using parsePostorder_toPostorder_append φ₂ [] []
  rw [h1, h2] at hparse
  simpa using hparse

/-- Embed a finite-party `ThresholdFormula (Fin N)` into `ThresholdFormula ℕ` via `Fin.val`. -/
@[expose] def toNat {N : ℕ} : ThresholdFormula (Fin N) → ThresholdFormula ℕ
  | .leaf p => .leaf p.val
  | .threshold k args => .threshold k (args.map toNat)

@[simp]
theorem toPostorder_foldl_maxFanin (φ : ThresholdFormula ℕ) :
    φ.toPostorder.foldl (fun acc tok => max acc (if tok.isGate then tok.arg2 else 0)) 0 =
      φ.maxFanin := by
  have hstep : ∀ (xs : List FormulaToken) (init : ℕ),
      xs.foldl (fun acc tok => max acc (if tok.isGate then tok.arg2 else 0)) init =
        max init (xs.foldl (fun acc tok => max acc (if tok.isGate then tok.arg2 else 0)) 0) := by
    intro xs
    induction xs with
    | nil =>
      intro init
      simp
    | cons tok xs ih =>
      intro init
      rw [List.foldl_cons, ih (max init _)]
      conv_rhs => rw [List.foldl_cons, ih (max 0 _), Nat.zero_max]
      rw [max_assoc]
  induction φ using ThresholdFormula.recOn' with
  | leaf p => rfl
  | threshold k args ih =>
    have hlist : ∀ xs : List (ThresholdFormula ℕ),
        (∀ c ∈ xs, c.toPostorder.foldl (fun acc tok =>
            max acc (if tok.isGate then tok.arg2 else 0)) 0 = c.maxFanin) →
          (toPostorderList xs).foldl (fun acc tok =>
            max acc (if tok.isGate then tok.arg2 else 0)) 0 = maxFaninList xs := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons c cs ihcs =>
        rw [toPostorderList, List.foldl_append, hstep, hxs c (by simp),
          ihcs (fun x hx => hxs x (by simp [hx])), maxFaninList]
    rw [toPostorder, List.foldl_append, List.foldl_cons, List.foldl_nil, hlist args ih, maxFanin]
    simp [max_comm]

end ThresholdFormula

/-- Canonical binary-compatible embedding of `ThresholdFormula ℕ` via its framed postorder token
stream `encList encFormulaToken`. -/
@[expose] def encThresholdFormula : ThresholdFormula ℕ ↪ List Bool where
  toFun φ := encList encFormulaToken φ.toPostorder
  inj' := (encList encFormulaToken).injective.comp ThresholdFormula.toPostorder_injective

section WordCompilerDefs

/-- Word-level leaf MSP over `ops` for party `p` among `numParties` (`MonotoneSpanProgram.ofParty`).
Party `p` holds `[[ops.one]]` and all other parties hold `[]`. -/
@[expose] def ofPartyWord {α : Type} (ops : FieldOps α) (numParties p : ℕ) : WordMSP α where
  tailDim := 0
  partyRows := (List.range numParties).map fun q => if q = p then [[ops.one]] else []

/-- Word-level `k`-out-of-`m` Shamir/Vandermonde row-substitution combinator over `ops`
(`MonotoneSpanProgram.thresholdCompose`). -/
@[expose] def thresholdComposeWord {α : Type} (ops : FieldOps α) (numParties k : ℕ)
    (pts : List α) (subs : List (WordMSP α)) : WordMSP α :=
  let subTails := subs.map WordMSP.tailDim
  let offsets := WordMSP.prefixSums subTails
  let totalSubTail := subTails.sum
  { tailDim := (k - 1) + totalSubTail
    partyRows := (List.range numParties).map fun q =>
      subs.zipIdx.flatMap fun sm =>
        let sub := sm.1
        let i := sm.2
        let pt := pts.getD i ops.zero
        let off := offsets.getD i 0
        let after := totalSubTail - off - sub.tailDim
        let pows := (List.range (k - 1)).map fun j => ops.pow pt (j + 1)
        (sub.partyRows.getD q []).map fun row =>
          let a := row.getD 0 ops.zero
          ops.norm a ::
            ((pows.map fun pv => ops.mul a pv) ++
            List.replicate off ops.zero ++
            ((List.range sub.tailDim).map fun c => ops.norm (row.getD (c + 1) ops.zero)) ++
            List.replicate after ops.zero) }

/-- One stack-machine step executing a `FormulaToken` over `ops`. -/
@[expose] def compilePostorderStep {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) (stk : List (WordMSP α)) (tok : FormulaToken) : List (WordMSP α) :=
  if tok.isGate then
    thresholdComposeWord ops numParties tok.arg1 pts (stk.take tok.arg2).reverse ::
      stk.drop tok.arg2
  else
    ofPartyWord ops numParties tok.arg1 :: stk

/-- Stack-machine postorder threshold-formula compiler over `ops`. -/
@[expose] def compilePostorder {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) (tokens : List FormulaToken) : List (WordMSP α) :=
  tokens.foldl (compilePostorderStep ops numParties pts) []

/-- **Uniform word-level threshold formula MSP compiler** ([BonehShoup2023], Theorem 22.16,
pp. 982–983; #5684): compiles `φ : ThresholdFormula ℕ` over `ops` with evaluation points
`ops.node (i + 1)` (`i < φ.maxFanin`) into a `WordMSP α` over `numParties` parties. -/
@[expose] def compileThresholdWord {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (φ : ThresholdFormula ℕ) : WordMSP α :=
  let pts := (List.range φ.maxFanin).map fun i => ops.node (i + 1)
  (compilePostorder ops numParties pts φ.toPostorder).headD ⟨0, []⟩

/-- Structural recursive equivalent of `compileThresholdWord` matching `toMonotoneSpanProgram`. -/
@[expose] def compileThresholdWordRec {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) : ThresholdFormula ℕ → WordMSP α
  | .leaf p => ofPartyWord ops numParties p
  | .threshold k args =>
    thresholdComposeWord ops numParties k pts
      (args.map (compileThresholdWordRec ops numParties pts))

end WordCompilerDefs

section ThresholdFormulaCorrectness

private theorem compilePostorderStep_append {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) (φ : ThresholdFormula ℕ) (stk : List (WordMSP α)) (rest : List FormulaToken) :
    (φ.toPostorder ++ rest).foldl (compilePostorderStep ops numParties pts) stk =
      rest.foldl (compilePostorderStep ops numParties pts)
        (compileThresholdWordRec ops numParties pts φ :: stk) := by
  induction φ using ThresholdFormula.recOn' generalizing stk rest with
  | leaf p => simp [ThresholdFormula.toPostorder, compilePostorderStep, compileThresholdWordRec]
  | threshold k args ih =>
    have hlist (xs : List (ThresholdFormula ℕ)) (acc : List (WordMSP α))
        (rest' : List FormulaToken)
        (hih : ∀ c ∈ xs, ∀ s r,
          (c.toPostorder ++ r).foldl (compilePostorderStep ops numParties pts) s =
            r.foldl (compilePostorderStep ops numParties pts)
              (compileThresholdWordRec ops numParties pts c :: s)) :
        (ThresholdFormula.toPostorderList xs ++ rest').foldl
            (compilePostorderStep ops numParties pts) acc =
          rest'.foldl (compilePostorderStep ops numParties pts)
            ((xs.map (compileThresholdWordRec ops numParties pts)).reverse ++ acc) := by
      induction xs generalizing acc with
      | nil => simp [ThresholdFormula.toPostorderList]
      | cons c cs ihcs =>
        simp only [ThresholdFormula.toPostorderList, List.append_assoc, List.map_cons,
          List.reverse_cons, List.singleton_append]
        rw [hih c (by simp), ihcs (compileThresholdWordRec ops numParties pts c :: acc)
          (fun x hx => hih x (by simp [hx]))]
    simp only [ThresholdFormula.toPostorder, List.append_assoc, List.singleton_append]
    rw [hlist args stk ({ isGate := true, arg1 := k, arg2 := args.length } :: rest) ih]
    simp [compilePostorderStep, compileThresholdWordRec, List.length_reverse]

theorem compileThresholdWord_eq_rec {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (φ : ThresholdFormula ℕ) :
    compileThresholdWord ops numParties φ =
      compileThresholdWordRec ops numParties
        ((List.range φ.maxFanin).map fun i => ops.node (i + 1)) φ := by
  unfold compileThresholdWord compilePostorder
  simpa using congrArg (fun l => l.headD ⟨0, []⟩)
    (compilePostorderStep_append ops numParties
      ((List.range φ.maxFanin).map fun i => ops.node (i + 1)) φ [] [])

private lemma prefixSums_getD_eq (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (WordMSP.prefixSums xs).getD i 0 = (xs.take i).sum := by
  unfold WordMSP.prefixSums
  rw [List.getD_eq_getElem _ 0 (by simp [hi]), List.getElem_map, List.getElem_range]
  induction (xs.take i) using List.reverseRecOn with
  | nil => simp
  | append_singleton _ _ ih => simp [List.foldl_append, ih]

private theorem length_thresholdComposeWord_row {α : Type} (ops : FieldOps α) (numParties k : ℕ)
    (pts : List α) (subs : List (WordMSP α)) {q : ℕ} {row : List α}
    (hrow : row ∈ (thresholdComposeWord ops numParties k pts subs).partyRows.getD q []) :
    row.length = (thresholdComposeWord ops numParties k pts subs).tailDim + 1 := by
  dsimp only [thresholdComposeWord] at hrow ⊢
  by_cases hq : q < numParties
  · rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range] at hrow
    rcases List.mem_flatMap.1 hrow with ⟨⟨sub, i⟩, hmem, hrow'⟩
    rcases List.mem_iff_getElem.1 hmem with ⟨idx, hidx, heq⟩
    have hidx' : idx < subs.length := by simpa using hidx
    rw [List.getElem_zipIdx] at heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    simp only [Nat.zero_add] at h2
    have hi : i < subs.length := by omega
    have hsubeq : sub = subs[i] := by
      subst h2
      exact h1.symm
    rcases List.mem_map.1 hrow' with ⟨r₀, _, rfl⟩
    have htake : ((subs.map WordMSP.tailDim).take i).sum + sub.tailDim ≤
        (subs.map WordMSP.tailDim).sum := by
      rw [← List.sum_take_add_sum_drop (subs.map WordMSP.tailDim) i]
      have hdrop : sub.tailDim ≤ ((subs.map WordMSP.tailDim).drop i).sum := by
        rw [List.drop_eq_getElem_cons (by simp [hi]), List.sum_cons, List.getElem_map, ← hsubeq]
        exact Nat.le_add_right _ _
      omega
    have hoff : (prefixSums (subs.map WordMSP.tailDim)).getD i 0 =
        ((subs.map WordMSP.tailDim).take i).sum :=
      prefixSums_getD_eq (subs.map WordMSP.tailDim) (by simp [hi])
    simp only [List.length_cons, List.length_append, List.length_map, List.length_range,
      List.length_replicate, hoff]
    omega
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hq)] at hrow
    simp at hrow

private lemma sum_castLE_eq_take_sum {m : ℕ} (d : Fin m → ℕ) {k : ℕ} (hk : k ≤ m) :
    ∑ x : Fin k, d (Fin.castLE hk x) = ((List.ofFn d).take k).sum := by
  rw [← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp [hk]) fun u hu _ => ?_)
  simp only [List.length_ofFn] at hu
  simp [List.getElem_take, List.getElem_ofFn]

private theorem finSigmaFinEquiv_lt_sum_castLE {m : ℕ} (d : Fin m → ℕ)
    {i i' : Fin m} (h : i' < i) (c' : Fin (d i')) :
    (finSigmaFinEquiv ⟨i', c'⟩ : ℕ) < ∑ x : Fin i.val, d (Fin.castLE i.isLt.le x) := by
  simp only [finSigmaFinEquiv_apply]
  have hi' : i'.val < i.val := h
  have hsplit3 :
      ∑ x : Fin (i.val - i'.val - 1), d ⟨i'.val + 1 + x.val, by omega⟩ =
        (((List.ofFn d).take i.val).drop (i'.val + 1)).sum := by
    rw [← List.sum_ofFn]
    refine congrArg List.sum (List.ext_getElem ?_ fun k hk _ => ?_)
    · rw [List.length_ofFn, List.length_drop, List.length_take, List.length_ofFn,
        Nat.min_eq_left i.isLt.le]
      omega
    simp only [List.length_ofFn] at hk
    simp [List.getElem_drop, List.getElem_take, List.getElem_ofFn]
  have hsplit :
      ∑ x : Fin i.val, d (Fin.castLE i.isLt.le x) =
        ∑ x : Fin i'.val, d (Fin.castLE i'.isLt.le x) +
          (d i' + ∑ x : Fin (i.val - i'.val - 1), d ⟨i'.val + 1 + x.val, by omega⟩) := by
    rw [sum_castLE_eq_take_sum d i.isLt.le, sum_castLE_eq_take_sum d i'.isLt.le, hsplit3,
      ← List.sum_take_add_sum_drop ((List.ofFn d).take i.val) i'.val,
      List.take_take, Nat.min_eq_left (Nat.le_of_lt hi'),
      List.drop_eq_getElem_cons (by simp [hi', i.isLt.le]), List.sum_cons,
      List.getElem_take, List.getElem_ofFn]
  rw [hsplit]
  have hc' := c'.isLt
  omega

private theorem sum_castLE_add_le_finSigmaFinEquiv {m : ℕ} (d : Fin m → ℕ)
    {i i' : Fin m} (h : i < i') (c' : Fin (d i')) :
    ∑ x : Fin i.val, d (Fin.castLE i.isLt.le x) + d i ≤ (finSigmaFinEquiv ⟨i', c'⟩ : ℕ) := by
  simp only [finSigmaFinEquiv_apply]
  have h1 :
      ∑ x : Fin i.val, d (Fin.castLE i.isLt.le x) + d i = ((List.ofFn d).take (i.val + 1)).sum := by
    rw [List.take_succ_eq_append_getElem (by simp [i.isLt]), List.sum_append, List.sum_singleton,
      List.getElem_ofFn, sum_castLE_eq_take_sum d i.isLt.le]
  rw [h1, sum_castLE_eq_take_sum d i'.isLt.le]
  have hsub : List.Sublist ((List.ofFn d).take (i.val + 1)) ((List.ofFn d).take i'.val) := by
    rw [← Nat.min_eq_left (show i.val + 1 ≤ i'.val from h), ← List.take_take]
    exact List.take_sublist _ _
  have hle := List.Sublist.sum_le_sum hsub (fun _ _ => Nat.zero_le _)
  omega

private theorem representsMSP_ofPartyWord {α : Type} {F : Type*} [Field F] {ops : FieldOps α}
    {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q) (p : Fin N) :
    RepresentsMSP ops toField (ofPartyWord ops N p.val) (MonotoneSpanProgram.ofParty F p) := by
  refine
    { partyRows_length := by simp [ofPartyWord]
      tailDim_eq := rfl
      rowDim_eq := fun q' => by
        rw [List.getD_eq_getElem _ _ (by simp [ofPartyWord, q'.isLt])]
        simp only [ofPartyWord, List.getElem_map, List.getElem_range]
        split_ifs with heq
        · simp [Fin.ext heq]
        · have hne : q' ≠ p := fun hp => heq (congrArg Fin.val hp)
          simp [hne]
      row_length := fun mat hmat row hrow => by
        rcases List.mem_map.1 hmat with ⟨q', _, rfl⟩
        split_ifs at hrow <;> simp_all [ofPartyWord]
      entry_eq := fun q' r c => ?_ }
  dsimp only [MonotoneSpanProgram.ofParty]
  fin_cases c
  have hqp : q' = p := by
    by_contra hne
    have hr := r.isLt
    simp [MonotoneSpanProgram.ofParty, hne] at hr
  subst hqp
  rw [List.getD_eq_getElem (ofPartyWord ops N q'.val).partyRows [] (by simp [ofPartyWord, q'.isLt])]
  simp only [ofPartyWord, List.getElem_map, List.getElem_range, ↓reduceIte]
  rcases r with ⟨rv, hrv⟩
  have hrv0 : rv = 0 := by
    have : rv < 1 := by simpa [MonotoneSpanProgram.ofParty] using hrv
    omega
  subst hrv0
  simp [MonotoneSpanProgram.ofParty, h.toRing_one]

private theorem thresholdCompose_matrix_eq {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p))
    (c : Fin (((k - 1) + ∑ x : Fin m, (sub x).tailDim) + 1)) :
    (MonotoneSpanProgram.thresholdCompose k pts sub).matrix p (finSigmaFinEquiv ⟨i, ri⟩) c =
      Fin.cases (motive := fun _ => F)
        ((sub i).matrix p ri 0)
        (fun ct : Fin ((k - 1) + ∑ x : Fin m, (sub x).tailDim) =>
          match finSumFinEquiv.symm ct with
          | Sum.inl j => (sub i).matrix p ri 0 * pts i ^ (j.val + 1)
          | Sum.inr cs =>
            (fun pc : (x : Fin m) × Fin ((sub x).tailDim) =>
              if h : pc.fst = i then
                (sub i).matrix p ri
                  (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd))
              else 0) (finSigmaFinEquiv.symm cs))
        c :=
  congrArg
    (fun pr : (x : Fin m) × Fin ((sub x).rowDim p) =>
      Fin.cases (motive := fun _ => F)
        ((sub pr.fst).matrix p pr.snd 0)
        (fun ct : Fin ((k - 1) + ∑ x : Fin m, (sub x).tailDim) =>
          match finSumFinEquiv.symm ct with
          | Sum.inl j => (sub pr.fst).matrix p pr.snd 0 * pts pr.fst ^ (j.val + 1)
          | Sum.inr cs =>
            (fun pc : (x : Fin m) × Fin ((sub x).tailDim) =>
              if h : pc.fst = pr.fst then
                (sub pr.fst).matrix p pr.snd
                  (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd))
              else 0) (finSigmaFinEquiv.symm cs))
        c)
    (Equiv.symm_apply_apply
      (finSigmaFinEquiv : ((x : Fin m) × Fin ((sub x).rowDim p)) ≃ _) ⟨i, ri⟩)

private theorem thresholdComposeWord_entry_zero {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q N m : ℕ} (h : ops.Lawful toField q)
    (k : ℕ) (ptsF : Fin m → F)
    {subw : WordMSP α} {sub : Fin m → MonotoneSpanProgram F (Fin N)} {p : Fin N} {i : Fin m}
    {ri : Fin ((sub i).rowDim p)} (hw : RepresentsMSP ops toField subw (sub i))
    (a : α) (ha : a = ((subw.partyRows.getD p.val []).getD ri.val []).getD 0 ops.zero)
    (tail : List α) :
    toField ((ops.norm a :: tail).getD (0 : Fin (((k - 1) + ∑ x : Fin m, (sub x).tailDim) + 1)).val
      ops.zero) =
      (MonotoneSpanProgram.thresholdCompose k ptsF sub).matrix p
        (finSigmaFinEquiv ⟨i, ri⟩) 0 := by
  refine Eq.trans ?_ ((thresholdCompose_matrix_eq k ptsF sub p i ri 0).trans Fin.cases_zero).symm
  simp only [Fin.val_zero, List.getD_cons_zero, h.toRing_norm, ha]
  exact hw.entry_eq p ri 0

private theorem thresholdComposeWord_entry_inl {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q N m : ℕ} (h : ops.Lawful toField q)
    (k : ℕ) (pts : List α) (ptsF : Fin m → F)
    (hpts : ∀ i : Fin m, toField (pts.getD i.val ops.zero) = ptsF i)
    {subw : WordMSP α} {sub : Fin m → MonotoneSpanProgram F (Fin N)} {p : Fin N} {i : Fin m}
    {ri : Fin ((sub i).rowDim p)} (hw : RepresentsMSP ops toField subw (sub i))
    (a : α) (ha : a = ((subw.partyRows.getD p.val []).getD ri.val []).getD 0 ops.zero)
    (restTail : List α) (j : Fin (k - 1)) :
    let pows := (List.range (k - 1)).map fun j => ops.pow (pts.getD i.val ops.zero) (j + 1)
    toField ((ops.norm a :: ((pows.map fun pv => ops.mul a pv) ++ restTail)).getD
      (Fin.succ (finSumFinEquiv (Sum.inl j : Fin (k - 1) ⊕ Fin (∑ x : Fin m, (sub x).tailDim)))).val
      ops.zero) =
      (MonotoneSpanProgram.thresholdCompose k ptsF sub).matrix p (finSigmaFinEquiv ⟨i, ri⟩)
        (Fin.succ (finSumFinEquiv (Sum.inl j))) := by
  intro pows
  have hj : j.val < (pows.map fun pv => ops.mul a pv).length := by simp [pows, j.isLt]
  have hrhs :
      (MonotoneSpanProgram.thresholdCompose k ptsF sub).matrix p (finSigmaFinEquiv ⟨i, ri⟩)
          (Fin.succ (finSumFinEquiv (Sum.inl j :
            Fin (k - 1) ⊕ Fin (∑ x : Fin m, (sub x).tailDim)))) =
        (sub i).matrix p ri 0 * ptsF i ^ (j.val + 1) := by
    refine (thresholdCompose_matrix_eq k ptsF sub p i ri _).trans ?_
    refine (Fin.cases_succ (motive := fun _ => F) _).trans ?_
    simp only [Equiv.symm_apply_apply]
  refine Eq.trans ?_ hrhs.symm
  simp only [Fin.val_succ, finSumFinEquiv_apply_left, Fin.val_castAdd, List.getD_cons_succ]
  have hent0 : toField (((subw.partyRows.getD p.val []).getD ri.val []).getD 0 ops.zero) =
      (sub i).matrix p ri 0 := hw.entry_eq p ri 0
  rw [List.getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hj (by simp)), List.getElem_append_left hj,
    List.getElem_map, List.getElem_map, List.getElem_range, h.toRing_mul, ha, hent0,
    h.toRingLawful.toRing_pow, hpts i]

private lemma sum_castLE_add_tailDim_le {m : ℕ} (d : Fin m → ℕ) (i : Fin m) :
    (∑ y : Fin i.val, d (Fin.castLE i.isLt.le y)) + d i ≤ ∑ x : Fin m, d x := by
  rw [sum_castLE_eq_take_sum d i.isLt.le, ← List.sum_ofFn,
    ← List.sum_take_add_sum_drop (List.ofFn d) i.val]
  have hdrop : d i ≤ ((List.ofFn d).drop i.val).sum := by
    rw [List.drop_eq_getElem_cons (by simp [i.isLt]), List.sum_cons, List.getElem_ofFn]
    exact Nat.le_add_right _ _
  omega

private theorem thresholdComposeWord_entry_inr {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q N m : ℕ} (h : ops.Lawful toField q)
    (k : ℕ) (ptsF : Fin m → F)
    {subw : WordMSP α} {sub : Fin m → MonotoneSpanProgram F (Fin N)} {p : Fin N} {i : Fin m}
    {ri : Fin ((sub i).rowDim p)} (hw : RepresentsMSP ops toField subw (sub i))
    (off totalSubTail : ℕ) (hoff : off = ∑ y : Fin i.val, (sub (Fin.castLE i.isLt.le y)).tailDim)
    (htotal : totalSubTail = ∑ x : Fin m, (sub x).tailDim) (row : List α)
    (hrow : row = (subw.partyRows.getD p.val []).getD ri.val []) (powsMul : List α)
    (hpows : powsMul.length = k - 1) (i' : Fin m) (ci' : Fin ((sub i').tailDim)) :
    let rightTail := (List.range subw.tailDim).map fun c => ops.norm (row.getD (c + 1) ops.zero)
    let after := totalSubTail - off - subw.tailDim
    let outRow := ops.norm (row.getD 0 ops.zero) ::
      (powsMul ++ List.replicate off ops.zero ++ rightTail ++ List.replicate after ops.zero)
    let cs : Fin (∑ x : Fin m, (sub x).tailDim) := finSigmaFinEquiv ⟨i', ci'⟩
    toField (outRow.getD (Fin.succ (finSumFinEquiv (Sum.inr cs :
        Fin (k - 1) ⊕ Fin (∑ x : Fin m, (sub x).tailDim)))).val ops.zero) =
      (MonotoneSpanProgram.thresholdCompose k ptsF sub).matrix p (finSigmaFinEquiv ⟨i, ri⟩)
        (Fin.succ (finSumFinEquiv (Sum.inr cs))) := by
  intro rightTail after outRow cs
  have htail_i : subw.tailDim = (sub i).tailDim := hw.tailDim_eq
  have hcs_lt : (cs : ℕ) < totalSubTail := htotal ▸ cs.isLt
  have hsum_le : off + subw.tailDim ≤ totalSubTail := by
    rw [hoff, htail_i, htotal]
    exact sum_castLE_add_tailDim_le (fun x => (sub x).tailDim) i
  have hidx_lt : (k - 1) + (cs : ℕ) <
      (powsMul ++ List.replicate off ops.zero ++ rightTail ++
        List.replicate after ops.zero).length := by
    simp only [List.length_append, hpows, List.length_replicate, rightTail, List.length_map,
      List.length_range]
    omega
  have hrhs_top :
      (MonotoneSpanProgram.thresholdCompose k ptsF sub).matrix p (finSigmaFinEquiv ⟨i, ri⟩)
          (Fin.succ (finSumFinEquiv (Sum.inr cs :
            Fin (k - 1) ⊕ Fin (∑ x : Fin m, (sub x).tailDim)))) =
        if h : i' = i then
          (sub i).matrix p ri (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) ci'))
        else 0 := by
    refine (thresholdCompose_matrix_eq k ptsF sub p i ri _).trans ?_
    refine (Fin.cases_succ (motive := fun _ => F) _).trans ?_
    simp only [Equiv.symm_apply_apply]
    dsimp only [cs]
    exact congrArg
      (fun pc : (x : Fin m) × Fin ((sub x).tailDim) =>
        if h : pc.fst = i then
          (sub i).matrix p ri (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd))
        else 0)
      (Equiv.symm_apply_apply
        (finSigmaFinEquiv : ((x : Fin m) × Fin ((sub x).tailDim)) ≃ _) ⟨i', ci'⟩)
  refine Eq.trans ?_ hrhs_top.symm
  simp only [Fin.val_succ, finSumFinEquiv_apply_right, Fin.val_natAdd, outRow, List.getD_cons_succ]
  rw [List.getD_eq_getElem _ _ hidx_lt]
  simp only [List.append_assoc]
  rw [List.getElem_append_right (by omega)]
  let tail := List.replicate off ops.zero ++ (rightTail ++ List.replicate after ops.zero)
  have htail_len : tail.length = off + subw.tailDim + after := by
    simp only [tail, List.length_append, List.length_replicate, rightTail, List.length_map,
      List.length_range]
    omega
  have hsub_idx : tail[(k - 1) + (cs : ℕ) - powsMul.length]'(by omega) =
      tail[(cs : ℕ)]'(by omega) := by
    rw [← List.getD_eq_getElem _ ops.zero, ← List.getD_eq_getElem _ ops.zero,
      show (k - 1) + (cs : ℕ) - powsMul.length = (cs : ℕ) by omega]
  rw [hsub_idx]
  rcases lt_trichotomy i' i with hlt | rfl | hgt
  · have hcs_off : (cs : ℕ) < off := by
      rw [hoff]
      exact finSigmaFinEquiv_lt_sum_castLE (fun x => (sub x).tailDim) hlt ci'
    rw [List.getElem_append_left (by simp [hcs_off]), List.getElem_replicate, h.toRing_zero,
      dite_eq_right (ne_of_lt hlt)]
  · have hcs_eq : (cs : ℕ) = off + ci'.val := by simp [cs, hoff, finSigmaFinEquiv_apply]
    have hci_lt : ci'.val < rightTail.length := by simp [rightTail, htail_i, ci'.isLt]
    let rtail := rightTail ++ List.replicate after ops.zero
    have hci_lt_app : ci'.val < rtail.length := by
      simp only [rtail, List.length_append, rightTail, List.length_map, List.length_range,
        List.length_replicate, htail_i]
      exact Nat.lt_of_lt_of_le ci'.isLt (Nat.le_add_right _ _)
    have hci_sub :
        rtail[(cs : ℕ) - (List.replicate off ops.zero).length]'(by
            simpa [hcs_eq] using hci_lt_app) =
          rtail[ci'.val]'hci_lt_app := by
      rw [← List.getD_eq_getElem _ ops.zero, ← List.getD_eq_getElem _ ops.zero,
        show (cs : ℕ) - (List.replicate off ops.zero).length = ci'.val by simp [hcs_eq]]
    rw [List.getElem_append_right (by simp [hcs_eq]), hci_sub,
      List.getElem_append_left hci_lt, List.getElem_map, List.getElem_range, h.toRing_norm, hrow,
      ← Fin.val_succ ci', hw.entry_eq p ri ci'.succ, dite_eq_left rfl]
    rfl
  · have hcs_ge : off + subw.tailDim ≤ (cs : ℕ) := by
      rw [hoff, htail_i]
      exact sum_castLE_add_le_finSigmaFinEquiv (fun x => (sub x).tailDim) hgt ci'
    have hlen_off : (List.replicate off ops.zero).length ≤ (cs : ℕ) := by
      rw [List.length_replicate]
      omega
    have hlen_rt :
        rightTail.length ≤ (cs : ℕ) - (List.replicate off ops.zero).length := by
      simp only [rightTail, List.length_map, List.length_range, List.length_replicate, htail_i]
      omega
    rw [List.getElem_append_right hlen_off,
      List.getElem_append_right hlen_rt,
      List.getElem_replicate, h.toRing_zero, dite_eq_right (ne_of_gt hgt)]

private theorem representsMSP_thresholdComposeWord {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q N m : ℕ} (h : ops.Lawful toField q)
    (k : ℕ) (pts : List α) (ptsF : Fin m → F)
    (hpts : ∀ i : Fin m, toField (pts.getD i.val ops.zero) = ptsF i)
    (subs : List (WordMSP α)) (sub : Fin m → MonotoneSpanProgram F (Fin N))
    (hsubs_len : subs.length = m)
    (hsubs : ∀ i : Fin m, RepresentsMSP ops toField (subs.getD i.val ⟨0, []⟩) (sub i)) :
    RepresentsMSP ops toField (thresholdComposeWord ops N k pts subs)
      (MonotoneSpanProgram.thresholdCompose k ptsF sub) := by
  let subTails := subs.map WordMSP.tailDim
  let offsets := WordMSP.prefixSums subTails
  let totalSubTail := subTails.sum
  have hsubTails : subTails = List.ofFn (fun x : Fin m => (sub x).tailDim) := by
    refine List.ext_getElem (by simp [subTails, hsubs_len]) fun idx hidx _ => ?_
    have hidx' : idx < m := by simpa [subTails, hsubs_len] using hidx
    rw [List.getElem_map, List.getElem_ofFn,
      ← List.getD_eq_getElem subs ⟨0, []⟩ (hsubs_len.symm ▸ hidx'), (hsubs ⟨idx, hidx'⟩).tailDim_eq]
  have hoffsets : offsets =
      List.ofFn fun x : Fin m => ∑ y : Fin x.val, (sub (Fin.castLE x.isLt.le y)).tailDim := by
    dsimp only [offsets]
    rw [hsubTails, prefixSums_ofFn]
  have htotal : totalSubTail = ∑ x : Fin m, (sub x).tailDim := by
    dsimp only [totalSubTail]
    rw [hsubTails, List.sum_ofFn]
  let blocks (p : Fin N) := subs.zipIdx.map fun sm =>
    let pows := (List.range (k - 1)).map fun j => ops.pow (pts.getD sm.2 ops.zero) (j + 1)
    let off := offsets.getD sm.2 0
    let after := totalSubTail - off - sm.1.tailDim
    (sm.1.partyRows.getD p.val []).map fun row =>
      let a := row.getD 0 ops.zero
      ops.norm a :: ((pows.map fun pv => ops.mul a pv) ++ List.replicate off ops.zero ++
        ((List.range sm.1.tailDim).map fun c => ops.norm (row.getD (c + 1) ops.zero)) ++
        List.replicate after ops.zero)
  have hblocks_len (p : Fin N) : (blocks p).length = m := by simp [blocks, hsubs_len]
  have hblocks_row (p : Fin N) (i : Fin m) :
      ((blocks p)[i.val]'((hblocks_len p).symm ▸ i.isLt)).length = (sub i).rowDim p := by
    have hi : i.val < subs.length := hsubs_len.symm ▸ i.isLt
    simp only [blocks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.length_map]
    rw [← List.getD_eq_getElem _ ⟨0, []⟩ hi]
    exact (hsubs i).rowDim_eq p
  have hparty (p : Fin N) :
      (thresholdComposeWord ops N k pts subs).partyRows.getD p.val [] = (blocks p).flatten := by
    dsimp only [thresholdComposeWord, blocks, offsets, totalSubTail, subTails]
    rw [List.getD_eq_getElem _ [] (by simp [p.isLt]), List.getElem_map, List.getElem_range,
      List.flatten_eq_flatMap, List.flatMap_map]
    rfl
  refine
    { partyRows_length := by simp [thresholdComposeWord]
      tailDim_eq := by
        change (k - 1) + totalSubTail = (k - 1) + ∑ x : Fin m, (sub x).tailDim
        rw [htotal]
      rowDim_eq := fun p => by
        dsimp only [MonotoneSpanProgram.thresholdCompose]
        rw [hparty p, List.length_flatten, ← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp [hblocks_len p]) fun i hi _ => ?_
        have hi' : i < m := by simpa [hblocks_len p] using hi
        simpa [List.getElem_ofFn] using hblocks_row p ⟨i, hi'⟩
      row_length := fun mat hmat row hrow => by
        dsimp only [thresholdComposeWord] at hmat hrow ⊢
        rcases List.mem_map.1 hmat with ⟨q', hq', rfl⟩
        have hrow' : row ∈ (thresholdComposeWord ops N k pts subs).partyRows.getD q' [] := by
          rw [List.getD_eq_getElem (thresholdComposeWord ops N k pts subs).partyRows []
            (by simp [thresholdComposeWord, List.mem_range.1 hq'])]
          simpa [thresholdComposeWord] using hrow
        exact length_thresholdComposeWord_row ops N k pts subs hrow'
      entry_eq := fun p r c => ?_ }
  change Fin (∑ i : Fin m, (sub i).rowDim p) at r
  change Fin (((k - 1) + ∑ x : Fin m, (sub x).tailDim) + 1) at c
  obtain ⟨⟨i, ri⟩, hr⟩ := finSigmaFinEquiv.surjective r
  rw [← hr]
  obtain ⟨hlt₁, hlt₂, heq⟩ := getElem_flatten_of_finSigmaFinEquiv _ (hblocks_len p) (hblocks_row p)
    ⟨i, ri⟩
  have hp_sub : ((subs.getD i.val ⟨0, []⟩).partyRows.getD p.val []).length = (sub i).rowDim p :=
    (hsubs i).rowDim_eq p
  have hi_len : i.val < subs.length := hsubs_len.symm ▸ i.isLt
  have hri_len : ri.val < ((subs.getD i.val ⟨0, []⟩).partyRows.getD p.val []).length :=
    hp_sub.symm ▸ ri.isLt
  rw [hparty p, List.getD_eq_getElem (blocks p).flatten [] hlt₁, heq]
  simp only [blocks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
    ← List.getD_eq_getElem _ ⟨0, []⟩ hi_len, ← List.getD_eq_getElem _ [] hri_len]
  have hoff_eq : offsets.getD i.val 0 =
      ∑ y : Fin i.val, (sub (Fin.castLE i.isLt.le y)).tailDim := by
    rw [hoffsets, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn, Fin.eta]
  refine Fin.cases ?_ (fun ct => ?_) c
  · exact thresholdComposeWord_entry_zero h k ptsF (hsubs i) _ rfl _
  · obtain ⟨j | cs, hct⟩ := finSumFinEquiv.surjective ct
    · rw [← hct]
      simpa [List.append_assoc] using
        thresholdComposeWord_entry_inl h k pts ptsF hpts (hsubs i) _ rfl _ j
    · obtain ⟨⟨i', ci'⟩, hcs⟩ := finSigmaFinEquiv.surjective cs
      rw [← hct, ← hcs]
      simpa [List.append_assoc] using
        thresholdComposeWord_entry_inr h k ptsF (hsubs i) (offsets.getD i.val 0) totalSubTail
          hoff_eq htotal _ rfl _ (by simp) i' ci'

private lemma maxFanin_le_of_mem {α : Type*} {φ : ThresholdFormula α}
    {xs : List (ThresholdFormula α)} (hmem : φ ∈ xs) :
    φ.maxFanin ≤ ThresholdFormula.maxFaninList xs := by
  induction xs with
  | nil => simp at hmem
  | cons c cs ih =>
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · exact le_max_left _ _
    · exact (ih hmem').trans (le_max_right _ _)

private lemma compileList_apply {F : Type*} [Field F] {N n : ℕ} (ptsF : Fin n → F)
    (args : List (ThresholdFormula (Fin N))) (h : ThresholdFormula.maxFaninList args ≤ n)
    (i : Fin args.length) :
    ThresholdFormula.compileList ptsF args h i =
      args[i.val].toMonotoneSpanProgram ptsF
        ((maxFanin_le_of_mem (List.getElem_mem i.isLt)).trans h) := by
  induction args with
  | nil => exact i.elim0
  | cons c cs ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih _ j

private theorem compileThresholdWordRec_toNat_representsMSP {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q N n : ℕ} (h : ops.Lawful toField q)
    (pts : List α) (ptsF : Fin n → F)
    (hpts : ∀ i : Fin n, toField (pts.getD i.val ops.zero) = ptsF i)
    (φ : ThresholdFormula (Fin N)) (hφ : φ.maxFanin ≤ n) :
    RepresentsMSP ops toField (compileThresholdWordRec ops N pts φ.toNat)
      (φ.toMonotoneSpanProgram ptsF hφ) := by
  induction φ using ThresholdFormula.recOn' with
  | leaf p =>
    unfold ThresholdFormula.toNat compileThresholdWordRec ThresholdFormula.toMonotoneSpanProgram
    exact representsMSP_ofPartyWord h p
  | threshold k args ih =>
    have hlen : args.length ≤ n := (le_max_left _ _).trans hφ
    have hlen_sub : ((args.map ThresholdFormula.toNat).map
        (compileThresholdWordRec ops N pts)).length = args.length := by
      simp
    unfold ThresholdFormula.toNat compileThresholdWordRec ThresholdFormula.toMonotoneSpanProgram
    refine representsMSP_thresholdComposeWord h k pts _
      (fun i => hpts (Fin.castLE hlen i))
      ((args.map ThresholdFormula.toNat).map (compileThresholdWordRec ops N pts))
      (ThresholdFormula.compileList ptsF args ((le_max_right _ _).trans hφ))
      hlen_sub (fun i => ?_)
    have hmem : args[i.val] ∈ args := List.getElem_mem i.isLt
    have hi_le : args[i.val].maxFanin ≤ ThresholdFormula.maxFaninList args :=
      maxFanin_le_of_mem hmem
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_map,
      compileList_apply]
    exact ih args[i.val] hmem ((hi_le.trans (le_max_right _ _)).trans hφ)

/-- **Uniform correctness of word-level threshold compilation** ([BonehShoup2023], Theorem 22.16):
over any lawful `ops`, `compileThresholdWord ops N φ.toNat` represents
`φ.toMonotoneSpanProgram (fun i => toField (ops.node (i + 1))) le_rfl`. -/
theorem representsMSP_compileThresholdWord {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q)
    (φ : ThresholdFormula (Fin N)) :
    RepresentsMSP ops toField (compileThresholdWord ops N φ.toNat)
      (φ.toMonotoneSpanProgram (fun i : Fin φ.maxFanin => toField (ops.node (i.val + 1)))
        le_rfl) := by
  have hmax : φ.toNat.maxFanin = φ.maxFanin := by
    induction φ using ThresholdFormula.recOn' with
    | leaf _ => simp [ThresholdFormula.toNat, ThresholdFormula.maxFanin]
    | threshold k args ih =>
      have hl : ThresholdFormula.maxFaninList (args.map ThresholdFormula.toNat) =
          ThresholdFormula.maxFaninList args := by
        induction args with
        | nil => rfl
        | cons c cs ihcs =>
          simp only [List.map_cons, ThresholdFormula.maxFaninList, ih c (by simp),
            ihcs (fun x hx => ih x (by simp [hx]))]
      simp [ThresholdFormula.toNat, ThresholdFormula.maxFanin, hl]
  rw [compileThresholdWord_eq_rec, hmax]
  refine compileThresholdWordRec_toNat_representsMSP h _ _ (fun i => ?_) φ le_rfl
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]

/-- **Acceptance equivalence for compiled word threshold MSPs** ([BonehShoup2023], Theorem 22.16):
whenever `φ.IsValid` and `φ.maxFanin < q`, the evaluation points `ops.node (i + 1)` are pairwise
distinct and nonzero, so the compiled MSP recognizes `φ.accessStructure`. -/
theorem accepts_compileThresholdWord_iff {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q)
    (φ : ThresholdFormula (Fin N)) (hvalid : φ.IsValid) (hq : φ.maxFanin < q)
    (s : Finset (Fin N)) :
    (φ.toMonotoneSpanProgram (fun i : Fin φ.maxFanin => toField (ops.node (i.val + 1)))
      le_rfl).Accepts s ↔ φ.eval s = true := by
  let ptsF : Fin φ.maxFanin → F := fun i => toField (ops.node (i.val + 1))
  have hinj : Function.Injective ptsF := fun i j hij => by
    have hi : i.val + 1 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    have hj : j.val + 1 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    exact Fin.ext (Nat.succ.inj (h.node_injOn hi hj hij))
  have hnz : ∀ i : Fin φ.maxFanin, ptsF i ≠ 0 := fun i hi0 => by
    have hi : i.val + 1 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    have h0 : 0 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    have heq := h.node_injOn hi h0 (hi0.trans h.toField_node_zero.symm)
    omega
  exact ThresholdFormula.accepts_toMonotoneSpanProgram_iff hinj hnz φ hvalid le_rfl s

/-- Every matrix entry produced by `compileThresholdWord (FieldOps.zmodBinOps q)` is `< q`. -/
theorem allLt_compileThresholdWord {q N : ℕ} (hq : 0 < q) (φ : ThresholdFormula ℕ) :
    (compileThresholdWord (FieldOps.zmodBinOps q) N φ).AllLt q := by
  have hsub_allLt : ∀ (pts : List ℕ) (ψ : ThresholdFormula ℕ),
      (compileThresholdWordRec (FieldOps.zmodBinOps q) N pts ψ).AllLt q := by
    intro pts ψ
    induction ψ using ThresholdFormula.recOn' with
    | leaf p =>
      unfold WordMSP.AllLt compileThresholdWordRec ofPartyWord
      intro mat hmat row hrow x hx
      rcases List.mem_map.1 hmat with ⟨q', _, rfl⟩
      split_ifs at hrow
      · simp_all only [List.mem_singleton]
        simpa [FieldOps.zmodBinOps, FieldOps.zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt 1 hq
      · simp at hrow
    | threshold k args ih =>
      unfold WordMSP.AllLt compileThresholdWordRec thresholdComposeWord
      intro mat hmat row hrow x hx
      rcases List.mem_map.1 hmat with ⟨q', _, rfl⟩
      rcases List.mem_flatMap.1 hrow with ⟨⟨sub, idx⟩, _, hrow'⟩
      rcases List.mem_map.1 hrow' with ⟨r₀, _, rfl⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact zmodBinOps_norm_lt hq _
      · simp only [List.mem_append, List.mem_map, List.mem_replicate] at hx
        rcases hx with (((⟨_, _, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, rfl⟩)
        · exact zmodBinOps_mul_lt hq _ _
        · exact hq
        · exact zmodBinOps_norm_lt hq _
        · exact hq
  rw [compileThresholdWord_eq_rec]
  exact hsub_allLt _ φ

end ThresholdFormulaCorrectness

section ThresholdFormulaPolyTime

open ComputableInPolyTime

/-- Uniform polynomial-time exposure of `ThresholdFormula.toPostorder` under
`encThresholdFormula`. -/
theorem computableInPolyTime_toPostorder {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → ThresholdFormula ℕ} (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime (fun x => (φ x).toPostorder) encIn (encList encFormulaToken) :=
  (of_eq (f := ThresholdFormula.toPostorder) (encIn := encThresholdFormula)
    (encOut := encList encFormulaToken) fun _ => rfl).comp hφ

private lemma sum_le_length_encList_of_le {α : Type} (enc : α ↪ List Bool) (f : α → ℕ)
    (hf : ∀ a, f a ≤ (enc a).length) (xs : List α) :
    (xs.map f).sum ≤ (encList enc xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hf a
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_delimit]
    omega

/-- Uniform polynomial-time computation of `ThresholdFormula.maxFanin`. -/
@[fun_prop]
theorem computableInPolyTime_maxFanin {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → ThresholdFormula ℕ} (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime (fun x => (φ x).maxFanin) encIn encUnary := by
  have htok := computableInPolyTime_toPostorder hφ
  have hstep : ComputableInPolyTime
      (fun q : (Unit × ℕ) × FormulaToken =>
        max q.1.2 (if q.2.isGate then q.2.arg2 else 0))
      (encProd (encProd encUnit encUnary) encFormulaToken) encUnary := by
    have hacc : ComputableInPolyTime (fun q : (Unit × ℕ) × FormulaToken => q.1.2)
        (encProd (encProd encUnit encUnary) encFormulaToken) encUnary :=
      (snd _ _).comp (fst _ _)
    have harg : ComputableInPolyTime
        (fun q : (Unit × ℕ) × FormulaToken => if q.2.isGate then q.2.arg2 else 0)
        (encProd (encProd encUnit encUnary) encFormulaToken) encUnary := by
      have _ := hacc
      realize_ppt
    exact unary_max.comp (hacc.prod harg)
  let B (x : γ) := (encList encFormulaToken (φ x).toPostorder).length + 1
  have hB : PolyBounded (fun x => (encIn x).length) B := htok.polyBounded_length.add (.const 1)
  have hfold := (foldlWith_spec (encA := encFormulaToken) (encL := encList encFormulaToken)
    (encB := encUnary) (par := fun _ => ()) (list := fun x => (φ x).toPostorder)
    (init := fun _ => 0) (step := fun _ acc tok => max acc (if tok.isGate then tok.arg2 else 0))
    (const ()) htok (const 0) hstep
    (fun x _ acc => acc ≤ (encList encFormulaToken (φ x).toPostorder).length)
    (fun _ => Nat.zero_le _)
    (fun x _ acc tok hpref hacc => by
      refine max_le hacc ?_
      have hmem : tok ∈ (φ x).toPostorder := hpref.mem (by simp)
      have htok_le := SizedListEncoding.length_elem_le (encA := encFormulaToken)
        (encL := encList encFormulaToken) (φ x).toPostorder tok hmem
      have harg_le : tok.arg2 ≤ (encFormulaToken tok).length := by
        enc_len [encFormulaToken_apply, encFormulaTokenFields, encProd_apply, encUnary_apply,
          encBool_apply]
      by_cases hg : tok.isGate
      · simp only [hg, ↓reduceIte]
        exact harg_le.trans htok_le
      · simp [hg])
    (size := B) hB
    (fun x _ acc _ hacc => by
      dsimp only [B]
      simp only [encUnary_apply, List.length_replicate]
      omega)).1
  simpa only [ThresholdFormula.toPostorder_foldl_maxFanin] using hfold

private theorem computableInPolyTime_listSumUnary {γ : Type} {encIn : γ ↪ List Bool}
    {xs : γ → List ℕ} (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => (xs x).sum) encIn encUnary := by
  have heq (x : γ) : (WordMSP.prefixSums (xs x ++ [0])).getD (xs x).length 0 = (xs x).sum := by
    rw [prefixSums_getD_eq (xs x ++ [0]) (by simp), List.take_left]
  have happ : ComputableInPolyTime (fun x => xs x ++ [0]) encIn (encList encUnary) :=
    (listAppend encUnary).comp (hxs.prod (const [0]))
  have hpref := WordMSP.computableInPolyTime_prefixSums happ
  exact (listGetDWithInput hpref hxs.length_list' 0).of_enc_eq fun x =>
    congrArg encUnary (heq x).symm

private theorem computableInPolyTime_ofPartyWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties p : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x => ofPartyWord (ops (s x)) (numParties x) (p x))
      encIn (encWordMSP α encα) := by
  have hrow : ComputableInPolyTime
      (fun q : γ × ℕ => if q.2 = p q.1 then [[(ops (s q.1)).one]] else [])
      (encProd encIn encUnary) (encList (encList encα)) := by
    have _ := h.one hs
    realize_ppt
  have hrows := mapWith hrow id' (range.comp hnum)
  have _ := hrows
  unfold ofPartyWord
  realize_ppt

private theorem computableInPolyTime_thresholdComposeRow {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {k : γ → ℕ} {pts : γ → List α} {subs : γ → List (WordMSP α)}
    (hs : ComputableInPolyTime s encIn encπ) (hk : ComputableInPolyTime k encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList encα))
    (hoffsets : ComputableInPolyTime (fun x => WordMSP.prefixSums ((subs x).map WordMSP.tailDim))
      encIn (encList encUnary))
    (htotal : ComputableInPolyTime (fun x => ((subs x).map WordMSP.tailDim).sum) encIn encUnary) :
    ComputableInPolyTime
      (fun r : ((γ × ℕ) × (WordMSP α × ℕ)) × List α =>
        let sm := r.1
        let x := sm.1.1
        let sub := sm.2.1
        let i := sm.2.2
        let off := (WordMSP.prefixSums ((subs x).map WordMSP.tailDim)).getD i 0
        let after := ((subs x).map WordMSP.tailDim).sum - off - sub.tailDim
        let a := r.2.getD 0 (ops (s x)).zero
        let pows := (List.range (k x - 1)).map fun j =>
          (ops (s x)).pow ((pts x).getD i (ops (s x)).zero) (j + 1)
        (ops (s x)).norm a :: ((pows.map fun pv => (ops (s x)).mul a pv) ++
          List.replicate off (ops (s x)).zero ++
          ((List.range sub.tailDim).map fun c =>
            (ops (s x)).norm (r.2.getD (c + 1) (ops (s x)).zero)) ++
          List.replicate after (ops (s x)).zero))
      (encProd (encProd (encProd encIn encUnary) (encProd (encWordMSP α encα) encUnary))
        (encList encα))
      (encList encα) := by
  let encSM := encProd (encProd encIn encUnary) (encProd (encWordMSP α encα) encUnary)
  let encR := encProd encSM (encList encα)
  have hsm : ComputableInPolyTime (fun sm : (γ × ℕ) × (WordMSP α × ℕ) => sm.1.1) encSM encIn :=
    (fst _ _).comp (fst _ _)
  have hpt := listGetD_dyn (hpts.comp hsm) ((snd _ _).comp (snd _ _)) (h.zero (hs.comp hsm))
  have hpowBody := h.pow (hs.comp (hsm.comp (fst encSM encUnary))) (hpt.comp (fst encSM encUnary))
    (unary_to_binary.comp (unary_add.comp ((snd encSM encUnary).prod (const 1))))
  have hpows := mapWith hpowBody id' (range.comp (unary_sub.comp ((hk.comp hsm).prod (const 1))))
  have hx : ComputableInPolyTime (fun r : ((γ × ℕ) × (WordMSP α × ℕ)) × List α => r.1.1.1)
      encR encIn := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have ha := listGetD_dyn (snd encSM (encList encα)) (const 0) (h.zero (hs.comp hx))
  have hmul_pows := mapWith
    (h.mul (hs.comp (hx.comp (fst encR encα))) (ha.comp (fst encR encα)) (snd encR encα))
    id' (hpows.comp (fst _ _))
  have hright_body := h.norm (hs.comp (hx.comp (fst encR encUnary)))
    (listGetD_dyn ((snd encSM (encList encα)).comp (fst encR encUnary))
      (unary_add.comp ((snd encR encUnary).prod (const 1)))
      (h.zero (hs.comp (hx.comp (fst encR encUnary)))))
  have hright_tail : ComputableInPolyTime
      (fun r : ((γ × ℕ) × (WordMSP α × ℕ)) × List α => r.1.2.1.tailDim) encR encUnary := by
    realize_ppt
  have hoff_r := listGetDWithInput (hoffsets.comp hx)
    ((snd (encWordMSP α encα) encUnary).comp ((snd _ _).comp (fst encSM (encList encα)))) 0
  have hafter_r := unary_sub.comp ((unary_sub.comp ((htotal.comp hx).prod hoff_r)).prod hright_tail)
  have htail_list := (listAppend encα).comp
    (((listAppend encα).comp (((listAppend encα).comp (hmul_pows.prod
      (replicate hoff_r (h.zero (hs.comp hx))))).prod
      (mapWith hright_body id' (range.comp hright_tail)))).prod
      (replicate hafter_r (h.zero (hs.comp hx))))
  exact (ComputableInPolyTime.cons encα).comp ((h.norm (hs.comp hx) ha).prod htail_list)

private theorem computableInPolyTime_thresholdComposeWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties k : γ → ℕ} {pts : γ → List α} {subs : γ → List (WordMSP α)}
    (hs : ComputableInPolyTime s encIn encπ) (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList encα))
    (hsubs : ComputableInPolyTime subs encIn (encList (encWordMSP α encα))) :
    ComputableInPolyTime
      (fun x => thresholdComposeWord (ops (s x)) (numParties x) (k x) (pts x) (subs x))
      encIn (encWordMSP α encα) := by
  let encSM := encProd (encProd encIn encUnary) (encProd (encWordMSP α encα) encUnary)
  have hsubTails : ComputableInPolyTime (fun x => (subs x).map WordMSP.tailDim)
      encIn (encList encUnary) := by realize_ppt
  have hoffsets := WordMSP.computableInPolyTime_prefixSums hsubTails
  have htotal := computableInPolyTime_listSumUnary hsubTails
  have hinnerRow := computableInPolyTime_thresholdComposeRow h hs hk hpts hoffsets htotal
  have hpr : ComputableInPolyTime (fun sm : (γ × ℕ) × (WordMSP α × ℕ) => sm.2.1.partyRows)
      encSM (encList (encList (encList encα))) := by realize_ppt
  have hpartyList := listGetDWithInput hpr ((snd _ _).comp (fst _ _)) []
  have hflat := flatMapWith (mapWith hinnerRow id' hpartyList) id'
    ((zipIdx (encWordMSP α encα)).comp (hsubs.comp (fst _ _)))
  have htailOut : ComputableInPolyTime
      (fun x => (thresholdComposeWord (ops (s x)) (numParties x) (k x) (pts x) (subs x)).tailDim)
      encIn encUnary :=
    (unary_add.comp ((unary_sub.comp (hk.prod (const 1))).prod htotal)).of_enc_eq fun _ => rfl
  have hrowsOut : ComputableInPolyTime
      (fun x => (thresholdComposeWord (ops (s x)) (numParties x) (k x) (pts x) (subs x)).partyRows)
      encIn (encList (encList (encList encα))) :=
    (mapWith hflat id' (range.comp hnum)).of_enc_eq fun _ => rfl
  have _ := htailOut
  have _ := hrowsOut
  exact (by realize_ppt : ComputableInPolyTime (fun x =>
      WordMSP.mk
        (thresholdComposeWord (ops (s x)) (numParties x) (k x) (pts x) (subs x)).tailDim
        (thresholdComposeWord (ops (s x)) (numParties x) (k x) (pts x) (subs x)).partyRows)
    encIn (encWordMSP α encα)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_compilePostorderStep {π α γ : Type}
    {ops : π → FieldOps α} {encπ : π ↪ List Bool} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {pts : γ → List α}
    {stk : γ → List (WordMSP α)} {tok : γ → FormulaToken}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList encα))
    (hstk : ComputableInPolyTime stk encIn (encList (encWordMSP α encα)))
    (htok : ComputableInPolyTime tok encIn encFormulaToken) :
    ComputableInPolyTime
      (fun x => compilePostorderStep (ops (s x)) (numParties x) (pts x) (stk x) (tok x))
      encIn (encList (encWordMSP α encα)) := by
  have hisGate : ComputableInPolyTime (fun x => (tok x).isGate) encIn encBool := by realize_ppt
  have harg1 : ComputableInPolyTime (fun x => (tok x).arg1) encIn encUnary := by realize_ppt
  have harg2 : ComputableInPolyTime (fun x => (tok x).arg2) encIn encUnary := by realize_ppt
  have hsubs : ComputableInPolyTime (fun x => ((stk x).take (tok x).arg2).reverse)
      encIn (encList (encWordMSP α encα)) :=
    (listReverse (encWordMSP α encα)).comp (listTakeWithInput hstk harg2)
  have hcomp := computableInPolyTime_thresholdComposeWord h hs hnum harg1 hpts hsubs
  have hgate : ComputableInPolyTime
      (fun x => thresholdComposeWord (ops (s x)) (numParties x) (tok x).arg1 (pts x)
        ((stk x).take (tok x).arg2).reverse :: (stk x).drop (tok x).arg2)
      encIn (encList (encWordMSP α encα)) :=
    (ComputableInPolyTime.cons (encWordMSP α encα)).comp
      (hcomp.prod (listDropWithInput hstk harg2))
  have hleaf : ComputableInPolyTime
      (fun x => ofPartyWord (ops (s x)) (numParties x) (tok x).arg1 :: stk x)
      encIn (encList (encWordMSP α encα)) :=
    (ComputableInPolyTime.cons (encWordMSP α encα)).comp
      ((computableInPolyTime_ofPartyWord h hs hnum harg1).prod hstk)
  exact (hisGate.ite hgate hleaf).of_enc_eq fun x => by
    by_cases hg : (tok x).isGate <;> simp [compilePostorderStep, hg]

private lemma length_encWordMSP_le {α : Type} (encα : α ↪ List Bool) (w : WordMSP α)
    {N R C T B : ℕ} (hN : w.partyRows.length ≤ N) (hT : w.tailDim ≤ T)
    (hR : ∀ mat ∈ w.partyRows, mat.length ≤ R)
    (hC : ∀ mat ∈ w.partyRows, ∀ row ∈ mat, row.length ≤ C)
    (hB : ∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ v ∈ row, (encα v).length ≤ B) :
    (encWordMSP α encα w).length ≤
      2 * (T + 1) + 1 + N * (2 * (R * (2 * (C * (2 * B + 1)) + 1)) + 1) := by
  have hrows : (encList (encList (encList encα)) w.partyRows).length ≤
      N * (2 * (R * (2 * (C * (2 * B + 1)) + 1)) + 1) := by
    refine (length_encList_le (encList (encList encα)) w.partyRows fun mat hmat => ?_).trans
      (Nat.mul_le_mul_right _ hN)
    refine (length_encList_le (encList encα) mat fun row hrow => ?_).trans
      (Nat.mul_le_mul_right _ (hR mat hmat))
    exact (length_encList_le encα row (hB mat hmat row hrow)).trans
      (Nat.mul_le_mul_right _ (hC mat hmat row hrow))
  have htail : (encUnary w.tailDim).length ≤ T + 1 := by
    simp only [encUnary_apply, List.length_replicate]
    omega
  rw [encWordMSP_apply]
  change (encProd encUnary (encList (encList (encList encα))) (w.tailDim, w.partyRows)).length ≤ _
  rw [encProd_apply, List.length_append, length_delimit]
  dsimp only [Prod.fst, Prod.snd]
  omega

private def PostorderInv {α : Type} (encα : α ↪ List Bool) (numParties B : ℕ)
    (pref : List FormulaToken) (stk : List (WordMSP α)) : Prop :=
  stk.length ≤ pref.length ∧
  (∀ w ∈ stk, w.partyRows.length = numParties) ∧
  ((stk.map fun w => (w.partyRows.map List.length).sum).sum ≤ pref.length) ∧
  ((stk.map WordMSP.tailDim).sum ≤
    (pref.map fun tok => if tok.isGate then tok.arg1 else 0).sum) ∧
  (∀ w ∈ stk, ∀ mat ∈ w.partyRows, ∀ row ∈ mat, row.length = w.tailDim + 1) ∧
  (∀ w ∈ stk, ∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ v ∈ row, (encα v).length ≤ B)

private lemma totalRows_ofPartyWord_le_one {α : Type} (ops : FieldOps α) (numParties p : ℕ) :
    ((ofPartyWord ops numParties p).partyRows.map List.length).sum ≤ 1 := by
  have hsum (n : ℕ) : ((List.range n).map fun q => if q = p then 1 else 0).sum ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      split_ifs with heq
      · have h0 : ((List.range n).map fun q => if q = p then 1 else 0).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          rcases List.mem_map.1 hx with ⟨q, hq, rfl⟩
          have hqn : q ≠ p := by
            have := List.mem_range.1 hq
            omega
          simp [hqn]
        omega
      · omega
  simpa [ofPartyWord, List.map_map, Function.comp_def, apply_ite List.length] using hsum numParties

private lemma totalRows_thresholdComposeWord {α : Type} (ops : FieldOps α) (numParties k : ℕ)
    (pts : List α) (subs : List (WordMSP α)) (hsubs : ∀ w ∈ subs, w.partyRows.length = numParties) :
    ((thresholdComposeWord ops numParties k pts subs).partyRows.map List.length).sum =
      (subs.map fun w => (w.partyRows.map List.length).sum).sum := by
  have hzip : ∀ (f : (WordMSP α × ℕ) → List α → List α) (q idx : ℕ) (ws : List (WordMSP α)),
      ((ws.zipIdx idx).flatMap fun sm => (sm.1.partyRows.getD q []).map (f sm)).length =
        (ws.map fun w => (w.partyRows.getD q []).length).sum := by
    intro f q idx ws
    induction ws generalizing idx with
    | nil => simp
    | cons w ws ih =>
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_map,
        List.map_cons, List.sum_cons, ih (idx + 1)]
  have hlen_sum : ∀ (ws : List (WordMSP α)), (∀ w ∈ ws, w.partyRows.length = numParties) →
      ((List.range numParties).map fun q =>
        (ws.map fun w => (w.partyRows.getD q []).length).sum).sum =
        (ws.map fun w => (w.partyRows.map List.length).sum).sum := by
    intro ws hws
    induction ws with
    | nil => simp
    | cons w ws ih =>
      have hw := hws w (by simp)
      simp only [List.map_cons, List.sum_cons, List.sum_map_add]
      rw [ih (fun x hx => hws x (by simp [hx]))]
      congr 1
      rw [← hw]
      congr 1
      refine List.ext_getElem (by simp) fun q hq _ => ?_
      have hq' : q < w.partyRows.length := by simpa using hq
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hq', List.getElem_map]
  rw [← hlen_sum subs hsubs]
  dsimp only [thresholdComposeWord]
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun q _ => hzip _ q 0 subs

private lemma postorderInv_step_gate {α : Type} (ops : FieldOps α) (encα : α ↪ List Bool)
    {numParties B : ℕ} (h0 : (encα ops.zero).length ≤ B)
    (hnorm : ∀ a, (encα (ops.norm a)).length ≤ B)
    (hmul : ∀ a b, (encα (ops.mul a b)).length ≤ B) (pts : List α)
    {pref : List FormulaToken} {stk : List (WordMSP α)} {tok : FormulaToken}
    (hinv : PostorderInv encα numParties B pref stk) (hgate : tok.isGate = true) :
    PostorderInv encα numParties B (pref ++ [tok])
      (compilePostorderStep ops numParties pts stk tok) := by
  let subs := (stk.take tok.arg2).reverse
  let w := thresholdComposeWord ops numParties tok.arg1 pts subs
  have hsubs_mem : ∀ u ∈ subs, u ∈ stk := fun u hu =>
    List.mem_of_mem_take (List.mem_reverse.1 hu)
  have hstep_eq : compilePostorderStep ops numParties pts stk tok = w :: stk.drop tok.arg2 := by
    simp [compilePostorderStep, hgate, subs, w]
  rcases hinv with ⟨hstk_len, hparty_len, htotal_rows, htail_sum, hrow_len, hentry_bound⟩
  rw [hstep_eq]
  dsimp only [PostorderInv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_drop, List.length_append]
    omega
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · simp [w, thresholdComposeWord]
    · exact hparty_len u (List.mem_of_mem_drop hu)
  · simp only [List.map_cons, List.sum_cons, List.length_append, List.length_singleton]
    rw [totalRows_thresholdComposeWord ops numParties tok.arg1 pts subs
      (fun u hu => hparty_len u (hsubs_mem u hu))]
    have hrev : (subs.map fun u => (u.partyRows.map List.length).sum).sum =
        ((stk.take tok.arg2).map fun u => (u.partyRows.map List.length).sum).sum := by
      simp [subs, List.map_reverse, List.sum_reverse]
    rw [hrev, ← List.sum_append, ← List.map_append, List.take_append_drop]
    exact htotal_rows.trans (Nat.le_succ _)
  · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hgate, ↓reduceIte]
    have hrev : (subs.map WordMSP.tailDim).sum =
        ((stk.take tok.arg2).map WordMSP.tailDim).sum := by
      simp [subs, List.map_reverse, List.sum_reverse]
    have htail_w : w.tailDim = (tok.arg1 - 1) + (subs.map WordMSP.tailDim).sum := rfl
    have hsplit : ((stk.take tok.arg2).map WordMSP.tailDim).sum +
        ((stk.drop tok.arg2).map WordMSP.tailDim).sum = (stk.map WordMSP.tailDim).sum := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
    omega
  · intro u hu mat hmat row hrow
    rcases List.mem_cons.1 hu with rfl | hu
    · rcases List.mem_map.1 hmat with ⟨q, hq, rfl⟩
      have hrow' : row ∈ w.partyRows.getD q [] := by
        rw [List.getD_eq_getElem w.partyRows []
          (by simp [w, thresholdComposeWord, List.mem_range.1 hq])]
        simpa [w, thresholdComposeWord] using hrow
      exact length_thresholdComposeWord_row ops numParties tok.arg1 pts subs hrow'
    · exact hrow_len u (List.mem_of_mem_drop hu) mat hmat row hrow
  · intro u hu mat hmat row hrow v hv
    rcases List.mem_cons.1 hu with rfl | hu
    · rcases List.mem_map.1 hmat with ⟨q, _, rfl⟩
      rcases List.mem_flatMap.1 hrow with ⟨⟨sub, _⟩, _, hrow'⟩
      rcases List.mem_map.1 hrow' with ⟨_, _, rfl⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hnorm _
      · simp only [List.mem_append, List.mem_map, List.mem_replicate] at hv
        rcases hv with (((⟨_, _, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, rfl⟩)
        · exact hmul _ _
        · exact h0
        · exact hnorm _
        · exact h0
    · exact hentry_bound u (List.mem_of_mem_drop hu) mat hmat row hrow v hv

private lemma postorderInv_step_leaf {α : Type} (ops : FieldOps α) (encα : α ↪ List Bool)
    {numParties B : ℕ} (h1 : (encα ops.one).length ≤ B) (pts : List α)
    {pref : List FormulaToken} {stk : List (WordMSP α)} {tok : FormulaToken}
    (hinv : PostorderInv encα numParties B pref stk) (hgate : tok.isGate ≠ true) :
    PostorderInv encα numParties B (pref ++ [tok])
      (compilePostorderStep ops numParties pts stk tok) := by
  have hstep_eq : compilePostorderStep ops numParties pts stk tok =
      ofPartyWord ops numParties tok.arg1 :: stk := by
    simp [compilePostorderStep, hgate]
  rcases hinv with ⟨hstk_len, hparty_len, htotal_rows, htail_sum, hrow_len, hentry_bound⟩
  rw [hstep_eq]
  dsimp only [PostorderInv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_append, List.length_nil, zero_add,
      add_le_add_iff_right]
    exact hstk_len
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · simp [ofPartyWord]
    · exact hparty_len u hu
  · simp only [List.map_cons, List.sum_cons, List.length_append, List.length_singleton]
    have h1_rows := totalRows_ofPartyWord_le_one ops numParties tok.arg1
    omega
  · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    have hg : tok.isGate = false := Bool.eq_false_iff.2 hgate
    simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have h0_tail : (ofPartyWord ops numParties tok.arg1).tailDim = 0 := rfl
    omega
  · intro u hu mat hmat row hrow
    rcases List.mem_cons.1 hu with rfl | hu
    · rcases List.mem_map.1 hmat with ⟨q, _, rfl⟩
      split_ifs at hrow
      · simp_all [ofPartyWord]
      · simp at hrow
    · exact hrow_len u hu mat hmat row hrow
  · intro u hu mat hmat row hrow v hv
    rcases List.mem_cons.1 hu with rfl | hu
    · rcases List.mem_map.1 hmat with ⟨q, _, rfl⟩
      split_ifs at hrow
      · simp_all [ofPartyWord]
      · simp at hrow
    · exact hentry_bound u hu mat hmat row hrow v hv

private lemma postorderInv_step {α : Type} (ops : FieldOps α) (encα : α ↪ List Bool)
    {numParties B : ℕ} (h0 : (encα ops.zero).length ≤ B) (h1 : (encα ops.one).length ≤ B)
    (hnorm : ∀ a, (encα (ops.norm a)).length ≤ B)
    (hmul : ∀ a b, (encα (ops.mul a b)).length ≤ B) (pts : List α)
    {pref : List FormulaToken} {stk : List (WordMSP α)} {tok : FormulaToken}
    (hinv : PostorderInv encα numParties B pref stk) :
    PostorderInv encα numParties B (pref ++ [tok])
      (compilePostorderStep ops numParties pts stk tok) := by
  by_cases hgate : tok.isGate
  · exact postorderInv_step_gate ops encα h0 hnorm hmul pts hinv hgate
  · exact postorderInv_step_leaf ops encα h1 pts hinv hgate

private theorem computableInPolyTime_compilePostorder {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {pts : γ → List α} {tokens : γ → List FormulaToken}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList encα))
    (htokens : ComputableInPolyTime tokens encIn (encList encFormulaToken)) :
    ComputableInPolyTime
      (fun x => compilePostorder (ops (s x)) (numParties x) (pts x) (tokens x))
      encIn (encList (encWordMSP α encα)) := by
  obtain ⟨B₀, hB₀, hnorm_le, _, _, hmul_le⟩ := h.elemBound
  let B (x : γ) := B₀ (s x) + (encα (ops (s x)).one).length + (encα (ops (s x)).zero).length
  have hB : PolyBounded (fun x => (encIn x).length) B :=
    ((hB₀.comp hs.polyBounded_length).add (h.one hs).polyBounded_length).add
      (h.zero hs).polyBounded_length
  let T (x : γ) := (encList encFormulaToken (tokens x)).length
  have hT : PolyBounded (fun x => (encIn x).length) T := htokens.polyBounded_length
  have hN : PolyBounded (fun x => (encIn x).length) numParties := by
    simpa [encUnary_apply] using hnum.polyBounded_length
  let wordBound (x : γ) :=
    2 * (T x + 1) + 1 + numParties x * (2 * (T x * (2 * ((T x + 1) * (2 * B x + 1)) + 1)) + 1)
  let encStep := encProd (encProd encIn (encList (encWordMSP α encα))) encFormulaToken
  let hstepIn : ComputableInPolyTime (fun q : (γ × List (WordMSP α)) × FormulaToken => q.1.1)
      encStep encIn := (fst _ _).comp (fst _ _)
  let hstepStk : ComputableInPolyTime (fun q : (γ × List (WordMSP α)) × FormulaToken => q.1.2)
      encStep (encList (encWordMSP α encα)) := (snd _ _).comp (fst _ _)
  have hstep := computableInPolyTime_compilePostorderStep h
    (hs.comp hstepIn) (hnum.comp hstepIn) (hpts.comp hstepIn) hstepStk (snd _ _)
  refine (foldlWith_spec (encA := encFormulaToken) (encL := encList encFormulaToken)
    (encB := encList (encWordMSP α encα)) (par := fun x => x) (list := tokens) (init := fun _ => [])
    (step := fun x stk tok => compilePostorderStep (ops (s x)) (numParties x) (pts x) stk tok)
    id' htokens (const []) hstep
    (fun x pref stk => PostorderInv encα (numParties x) (B x) pref stk)
    (fun x => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩)
    (fun x _ _ _ _ hinv => postorderInv_step (ops (s x)) encα (Nat.le_add_left _ _)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
      (fun a => (hnorm_le (s x) a).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      (fun a b => (hmul_le (s x) a b).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      (pts x) hinv)
    (size := fun x => T x * (2 * wordBound x + 1)) (by growth_poly)
    (fun x pref stk hpre hinv => by
      rcases hinv with ⟨hstk_len, hparty_len, htotal_rows, htail_sum, hrow_len, hentry_bound⟩
      have hlen_pre : pref.length ≤ T x :=
        (length_le_length_encList encFormulaToken pref).trans
          (length_encList_sublist _ hpre.sublist)
      have htail_pre : (pref.map fun tok => if tok.isGate then tok.arg1 else 0).sum ≤ T x := by
        refine (sum_le_length_encList_of_le encFormulaToken _ (fun tok => ?_) pref).trans
          (length_encList_sublist _ hpre.sublist)
        have harg : tok.arg1 ≤ (encFormulaToken tok).length := by
          enc_len [encFormulaToken_apply, encFormulaTokenFields, encProd_apply, encUnary_apply,
            encBool_apply]
        split_ifs <;> omega
      refine (length_encList_le (encWordMSP α encα) stk fun w hw => ?_).trans
        (Nat.mul_le_mul_right _ (hstk_len.trans hlen_pre))
      have hR : ∀ mat ∈ w.partyRows, mat.length ≤ T x := fun mat hmat => by
        have hle_sum : mat.length ≤ (w.partyRows.map List.length).sum :=
          List.le_sum_of_mem (List.mem_map.2 ⟨mat, hmat, rfl⟩)
        have hw_sum : (w.partyRows.map List.length).sum ≤
            (stk.map fun u => (u.partyRows.map List.length).sum).sum :=
          List.le_sum_of_mem (List.mem_map.2 ⟨w, hw, rfl⟩)
        exact (hle_sum.trans hw_sum).trans (htotal_rows.trans hlen_pre)
      have hTw : w.tailDim ≤ T x :=
        (List.le_sum_of_mem (List.mem_map.2 ⟨w, hw, rfl⟩)).trans (htail_sum.trans htail_pre)
      exact length_encWordMSP_le encα w (hparty_len w hw).le hTw hR
        (fun mat hmat row hrow => by
          rw [hrow_len w hw mat hmat row hrow]
          omega)
        (hentry_bound w hw))).1

/-- **Uniform polynomial-time threshold compilation certificate** ([BonehShoup2023],
Theorem 22.16, pp. 982–983; #5684): `compileThresholdWord` runs in uniform polynomial time
over any `FieldOps.IsPolyTime` carrier. -/
theorem computableInPolyTime_compileThresholdWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime (fun x => compileThresholdWord (ops (s x)) (numParties x) (φ x))
      encIn (encWordMSP α encα) := by
  have hpts : ComputableInPolyTime
      (fun x => (List.range (φ x).maxFanin).map fun i => (ops (s x)).node (i + 1))
      encIn (encList encα) :=
    mapWith (h.node (hs.comp (fst _ _)) (unary_add.comp ((snd _ _).prod (const 1)))) id'
      (range.comp (computableInPolyTime_maxFanin hφ))
  have hpost := computableInPolyTime_compilePostorder h hs hnum hpts
    (computableInPolyTime_toPostorder hφ)
  exact (listHeadDWithInput hpost (const ⟨0, []⟩)).of_enc_eq fun x => rfl

/-- **Uniform binary polynomial-time threshold compilation certificate** over `ZMod q`
(`FieldOps.zmodBinOps`). -/
@[fun_prop]
theorem computableInPolyTime_compileThresholdWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime
      (fun x => compileThresholdWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x))
      encIn (encWordMSP ℕ encNat) :=
  computableInPolyTime_compileThresholdWord FieldOps.zmodBinOps_isPolyTime hq hnum hφ

end ThresholdFormulaPolyTime

section ThresholdLSSSEndpoints

/-- Uniform PPT sharing over `ZMod q` for a compiled `ThresholdFormula ℕ`
([BonehShoup2023], Theorem 22.16, pp. 982–983; #5684). -/
noncomputable def thresholdShareWord (n q numParties : ℕ) (φ : ThresholdFormula ℕ)
    (secret : ℕ) : ProbComp (List (List ℕ)) :=
  linearShareWord n q (compileThresholdWord (FieldOps.zmodBinOps q) numParties φ) secret

/-- Deterministic polynomial-time combining over `ops` for a compiled `ThresholdFormula ℕ`
([BonehShoup2023], Theorem 22.16, pp. 982–983; #5684). -/
@[expose] def thresholdCombineWord {α : Type} [DecidableEq α] (ops : FieldOps α)
    (numParties : ℕ) (φ : ThresholdFormula ℕ) (coal : List ℕ) (shares : List (List α)) : α :=
  linearCombineWord ops (compileThresholdWord ops numParties φ) coal shares

/-- **Uniform strict-PPT threshold-formula sharing** ([BonehShoup2023], Theorem 22.16):
`thresholdShareWord` runs in uniform strict PPT on `(n, (q, (numParties, (φ, secret))))`. -/
theorem isPPTOn_thresholdShareWord :
    IsPPTOn
      (encProd encUnary (encProd encNat (encProd encUnary (encProd encThresholdFormula encNat))))
      (encWordMatrix encNat)
      (fun inp => thresholdShareWord inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2) := by
  have hq : ComputableInPolyTime (fun inp : ℕ × ℕ × ℕ × ThresholdFormula ℕ × ℕ => inp.2.1)
      (encProd encUnary (encProd encNat (encProd encUnary (encProd encThresholdFormula encNat))))
      encNat := by realize_ppt
  have hnum : ComputableInPolyTime (fun inp : ℕ × ℕ × ℕ × ThresholdFormula ℕ × ℕ => inp.2.2.1)
      (encProd encUnary (encProd encNat (encProd encUnary (encProd encThresholdFormula encNat))))
      encUnary := by realize_ppt
  have hφ : ComputableInPolyTime (fun inp : ℕ × ℕ × ℕ × ThresholdFormula ℕ × ℕ => inp.2.2.2.1)
      (encProd encUnary (encProd encNat (encProd encUnary (encProd encThresholdFormula encNat))))
      encThresholdFormula := by realize_ppt
  have hsec : ComputableInPolyTime (fun inp : ℕ × ℕ × ℕ × ThresholdFormula ℕ × ℕ => inp.2.2.2.2)
      (encProd encUnary (encProd encNat (encProd encUnary (encProd encThresholdFormula encNat))))
      encNat := by realize_ppt
  have hw := computableInPolyTime_compileThresholdWord_zmodBin hq hnum hφ
  have htail : ComputableInPolyTime
      (fun inp : ℕ × ℕ × ℕ × ThresholdFormula ℕ × ℕ =>
        (compileThresholdWord (FieldOps.zmodBinOps inp.2.1) inp.2.2.1 inp.2.2.2.1).tailDim)
      (encProd encUnary (encProd encNat (encProd encUnary (encProd encThresholdFormula encNat))))
      encUnary := by
    have _ := hw
    realize_ppt
  have hqsize : ComputableInPolyTime (fun inp : ℕ × ℕ × ℕ × ThresholdFormula ℕ × ℕ => inp.2.1.size)
      (encProd encUnary (encProd encNat (encProd encUnary (encProd encThresholdFormula encNat))))
      encUnary := (by realize_ppt : ComputableInPolyTime Nat.size encNat encUnary).comp hq
  have hbits := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst _ _) htail) hqsize
  unfold thresholdShareWord linearShareWord
  refine ((isPPTOn_sampleModNat hbits hq).replicate htail).map_with ?_
  have hfst := ComputableInPolyTime.fst
    (encProd encUnary (encProd encNat (encProd encUnary (encProd encThresholdFormula encNat))))
    (encList encNat)
  exact computableInPolyTime_linearShareWithKey FieldOps.zmodBinOps_isPolyTime
    (hq.comp hfst) (hw.comp hfst) (ComputableInPolyTime.snd _ _) (hsec.comp hfst)

/-- **Uniform polynomial-time threshold-formula combining** ([BonehShoup2023], Theorem 22.16)
over any `FieldOps.IsPolyTime`. -/
theorem computableInPolyTime_thresholdCombineWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    {coal : γ → List ℕ} {sh : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula)
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encα)) :
    ComputableInPolyTime
      (fun x => thresholdCombineWord (ops (s x)) (numParties x) (φ x) (coal x) (sh x))
      encIn encα :=
  computableInPolyTime_linearCombineWord h hs
    (computableInPolyTime_compileThresholdWord h hs hnum hφ) hcoal hsh

/-- **Uniform binary polynomial-time threshold-formula combining** over `ZMod q`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdCombineWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    {coal : γ → List ℕ} {sh : γ → List (List ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula)
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encNat)) :
    ComputableInPolyTime (fun x =>
        thresholdCombineWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x) (coal x) (sh x))
      encIn encNat :=
  computableInPolyTime_thresholdCombineWord FieldOps.zmodBinOps_isPolyTime hq hnum hφ hcoal hsh

/-- **Statistical closeness of threshold-formula sharing** to `linearUniformAccessScheme`
([BonehShoup2023], Theorem 22.16). -/
theorem closeTo_thresholdShareWord_linearUniformAccessScheme {n q N : ℕ} [Fact q.Prime]
    (φ : ThresholdFormula (Fin N)) (secret : ℕ) :
    CloseTo
      (((linearUniformAccessScheme (φ.toMonotoneSpanProgram
          (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
          le_rfl)).shareDist
        (uniformOfFintype (LinearKey (φ.toMonotoneSpanProgram
          (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
          le_rfl)))
        (secret : ZMod q)).map
          (encodeShares (φ.toMonotoneSpanProgram
            (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
            le_rfl) ZMod.val))
      (ProbComp.eval (thresholdShareWord n q N φ.toNat secret)) ((2 : ℝ≥0∞)⁻¹ ^ n) :=
  closeTo_linearShareWord_linearUniformAccessScheme
    (representsMSP_compileThresholdWord (FieldOps.zmodBinOps_lawful (p := q)) φ) secret

/-- **Statistical privacy of threshold-formula sharing** ([BonehShoup2023], Theorem 22.16):
for any valid `φ`, `φ.maxFanin < q`, and unauthorized coalition `φ.eval s ≠ true`, views of any
two secrets are within statistical distance `2 * 2⁻ⁿ`. -/
theorem closeTo_view_thresholdShareWord_of_not_authorized {n q N : ℕ} [Fact q.Prime]
    (φ : ThresholdFormula (Fin N)) (hvalid : φ.IsValid) (hq : φ.maxFanin < q)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (hs : φ.eval s ≠ true) (m₀ m₁ : ℕ) :
    CloseTo
      ((ProbComp.eval (thresholdShareWord n q N φ.toNat m₀)).map (maskShares coal))
      ((ProbComp.eval (thresholdShareWord n q N φ.toNat m₁)).map (maskShares coal))
      (2 * (2 : ℝ≥0∞)⁻¹ ^ n) := by
  have hz := FieldOps.zmodBinOps_lawful (p := q)
  have hacc : ¬ (φ.toMonotoneSpanProgram
      (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
      le_rfl).Accepts s := by
    rw [accepts_compileThresholdWord_iff hz φ hvalid hq s]
    exact hs
  exact closeTo_view_linearShareWord_of_not_accepts
    (representsMSP_compileThresholdWord hz φ) coal s hcoal hacc m₀ m₁

/-- **End-to-end correctness of threshold-formula sharing and combining**
([BonehShoup2023], Theorem 22.16): for every prime `q`, valid `φ` with `φ.maxFanin < q`, and
authorized coalition `φ.eval s = true`, `thresholdCombineWord` recovers `secret % q`. -/
theorem thresholdCombineWord_thresholdShareWord_eq_mod {n q N : ℕ} [Fact q.Prime]
    (φ : ThresholdFormula (Fin N)) (hvalid : φ.IsValid) (hq : φ.maxFanin < q)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (hs : φ.eval s = true) (secret : ℕ) {sh : List (List ℕ)}
    (hsh : sh ∈ (ProbComp.eval (thresholdShareWord n q N φ.toNat secret)).support) :
    thresholdCombineWord (FieldOps.zmodBinOps q) N φ.toNat coal sh = secret % q := by
  have hz := FieldOps.zmodBinOps_lawful (p := q)
  have hacc : (φ.toMonotoneSpanProgram
      (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
      le_rfl).Accepts s :=
    (accepts_compileThresholdWord_iff hz φ hvalid hq s).2 hs
  exact linearCombineWord_linearShareWord_eq_mod
    (representsMSP_compileThresholdWord hz φ) coal s hcoal hacc secret hsh

end ThresholdLSSSEndpoints

end ThresholdFormulaCompiler

end Cslib.Crypto.Protocols.SecretSharing
