/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Foundations.Data.Nat.Bitwise.Packing
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared radix arithmetic, flat-memory helpers, and Word-RAM subroutines

Internal building blocks shared by the Yates `#OV` and split-ternary-zeta `#PartialMatch`
Word-RAM realizations. Imported privately by `OVYates`, `TernaryYates`, `QueryExpand`, and
`Program`, so none of these internal declarations enter the public surface of
`CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch`.

## Main definitions

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal.powProg`: iterated multiplication computing
  `b ^ e` in `e` memory steps.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal.radixEncodeProg`: mixed-radix digit packer
  computing `packRadix mult len (fun k => mem (base + k))`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal.optSplitProg`: on-chip computation of
  `min d ⌊log_3 (max 1 q)⌋` by repeated division by `3`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal.OVHeader`: three-word flat header
  `[d, nA, nB]` shared by the `#OV` and autonomous `#PartialMatch` flat layouts.

## Implementation notes

* All multi-conjunct Word-RAM safety predicates (`PowProgSafe`, `RadixStepSafe`, `RadixEncodeSafe`,
  `OptSplitStepSafe`) are `Prop`-valued `structure`s with named fields so `realize` obligations
  discharge by field name rather than positional `∧`-projection chains.
* `exists_standard_list_program_of_realizes` encapsulates the common lift from `Realizes .exact`
  plus `Memory.FramedTriple` to a width-blind, random-free `Program .standard`.
-/

public section

namespace Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal

open Cslib.BitString Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.FramedLoop

/-! ## 1. Pure radix, disjoint-counting, and flat-memory lemmas -/

section PureHelpers

variable {α β : Type*}

private theorem packRadix_congr {mult len : ℕ} {f g : ℕ → ℕ} (h : ∀ k < len, f k = g k) :
    packRadix mult len f = packRadix mult len g :=
  Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

private theorem self_eq_packRadix_digits {mult len m : ℕ} (hmult : 0 < mult) (hm : m < mult ^ len) :
    packRadix mult len (fun k => (m / mult ^ k) % mult) = m := by
  induction len generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    simp [packRadix, hm0]
  | succ len ih =>
    have hsucc : packRadix mult (len + 1) (fun k => (m / mult ^ k) % mult) =
        packRadix mult len (fun k => (m / mult ^ k) % mult) +
          (m / mult ^ len) % mult * mult ^ len :=
      Finset.sum_range_succ _ _
    rw [hsucc]
    have hplen : 0 < mult ^ len := Nat.pow_pos hmult
    have hrem_lt : m % mult ^ len < mult ^ len := Nat.mod_lt m hplen
    have hquot_lt : m / mult ^ len < mult :=
      Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    -- Low digits of `m` depend only on `m % mult ^ len`.
    have hcongr : packRadix mult len (fun k => (m / mult ^ k) % mult) =
        packRadix mult len (fun k => ((m % mult ^ len) / mult ^ k) % mult) := by
      refine packRadix_congr fun k hk => ?_
      have hsplit : mult ^ len = mult ^ k * (mult * mult ^ (len - 1 - k)) := by
        calc mult ^ len = mult ^ (k + (1 + (len - 1 - k))) := by
              congr 1
              omega
          _ = mult ^ k * (mult ^ 1 * mult ^ (len - 1 - k)) := by rw [pow_add, pow_add]
          _ = mult ^ k * (mult * mult ^ (len - 1 - k)) := by rw [pow_one]
      have hdiv_add : m = m % mult ^ len +
          ((m / mult ^ len) * mult ^ (len - 1 - k) * mult) * mult ^ k := by
        have hdm := Nat.div_add_mod m (mult ^ len)
        have hmul : mult ^ len * (m / mult ^ len) =
            ((m / mult ^ len) * mult ^ (len - 1 - k) * mult) * mult ^ k := by
          rw [hsplit]
          ring
        linarith
      conv_lhs => rw [hdiv_add]
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hmult), Nat.add_mul_mod_self_right]
    rw [hcongr, ih hrem_lt, Nat.mod_eq_of_lt hquot_lt]
    have hdm := Nat.div_add_mod m (mult ^ len)
    have hcomm : (m / mult ^ len) * mult ^ len = mult ^ len * (m / mult ^ len) := by ring
    linarith

/-- Characterization of `packRadix mult len digitAt = m` via digitwise agreement. -/
theorem packRadix_eq_iff_digits {mult len m : ℕ} (hmult : 0 < mult)
    {digitAt : ℕ → ℕ} (hd : ∀ k < len, digitAt k < mult) (hm : m < mult ^ len) :
    packRadix mult len digitAt = m ↔ ∀ k < len, digitAt k = (m / mult ^ k) % mult := by
  constructor
  · rintro rfl k hk
    exact (packRadix_field hmult digitAt hd hk).symm
  · intro h
    rw [← self_eq_packRadix_digits hmult hm]
    exact packRadix_congr h

/-- Additivity of `List.countP` for a partition `P ↔ P₁ ∨ P₂` with disjoint branches on `xs`. -/
theorem countP_disjoint_or (xs : List α)
    (P P₁ P₂ : α → Prop) [DecidablePred P] [DecidablePred P₁] [DecidablePred P₂]
    (hor : ∀ x ∈ xs, P x ↔ P₁ x ∨ P₂ x)
    (hdisj : ∀ x ∈ xs, ¬(P₁ x ∧ P₂ x)) :
    xs.countP (fun x => decide (P x)) =
      xs.countP (fun x => decide (P₁ x)) + xs.countP (fun x => decide (P₂ x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx_or := hor x (List.mem_cons_self ..)
    have hx_disj := hdisj x (List.mem_cons_self ..)
    have hrest := ih (fun y hy => hor y (List.mem_cons_of_mem _ hy))
      (fun y hy => hdisj y (List.mem_cons_of_mem _ hy))
    simp only [List.countP_cons, hrest]
    by_cases h1 : P₁ x <;> by_cases h2 : P₂ x
    · exact absurd ⟨h1, h2⟩ hx_disj
    · have hp : P x := hx_or.mpr (Or.inl h1)
      simp only [decide_eq_true hp, decide_eq_true h1, decide_eq_false h2, ↓reduceIte,
        Bool.false_eq_true]
      omega
    · have hp : P x := hx_or.mpr (Or.inr h2)
      simp only [decide_eq_true hp, decide_eq_false h1, decide_eq_true h2, ↓reduceIte,
        Bool.false_eq_true]
      omega
    · have hp : ¬P x := fun h => (hx_or.mp h).elim h1 h2
      simp [hp, h1, h2]

private theorem getElem?_flatMap_range (l : List α) (d : ℕ) (f : α → ℕ → ℕ)
    {i k : ℕ} (hi : i < l.length) (hk : k < d) :
    (l.flatMap fun a => (List.range d).map (f a))[i * d + k]? = some (f l[i] k) := by
  rw [List.getElem?_flatMap_mul_add l (fun a => (List.range d).map (f a)) d
    (fun _ _ => by simp) hi hk, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem init_mem_of_getElem? {words : List ℕ} {idx v : ℕ} (h : words[idx]? = some v) :
    (Memory.State.init words).mem (1 + idx) = v := by
  unfold Memory.State.init
  dsimp only
  rw [Nat.add_comm 1 idx, Data.init_mem_succ, List.getD_eq_getElem?_getD, h]
  rfl

/-- Element lookup in `Memory.State.init` for a flat `[hdr] ++ flat(xs) ++ flat(ys)` layout. -/
theorem init_mem_flatBlock (hdr : List ℕ) (xs : List α) (ys : List β)
    (d : ℕ) (fx : α → ℕ → ℕ) (fy : β → ℕ → ℕ) :
    (∀ i (hi : i < xs.length), ∀ k < d,
      (Memory.State.init (hdr ++ (xs.flatMap fun a => (List.range d).map (fx a)) ++
        (ys.flatMap fun b => (List.range d).map (fy b)))).mem
          (1 + hdr.length + i * d + k) = fx xs[i] k) ∧
    (∀ j (hj : j < ys.length), ∀ k < d,
      (Memory.State.init (hdr ++ (xs.flatMap fun a => (List.range d).map (fx a)) ++
        (ys.flatMap fun b => (List.range d).map (fy b)))).mem
          (1 + hdr.length + xs.length * d + j * d + k) = fy ys[j] k) := by
  have hlen1 : (xs.flatMap fun a => (List.range d).map (fx a)).length = xs.length * d := by
    simp [List.length_flatMap, List.map_const']
  refine ⟨fun i hi k hk => ?_, fun j hj k hk => ?_⟩
  · rw [Nat.add_assoc (1 + hdr.length), Nat.add_assoc 1]
    refine init_mem_of_getElem? ?_
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by
        rw [hlen1]
        exact Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hi hk)]
    exact getElem?_flatMap_range xs d fx hi hk
  · rw [Nat.add_assoc (1 + hdr.length + xs.length * d),
      Nat.add_assoc (1 + hdr.length), Nat.add_assoc 1]
    refine init_mem_of_getElem? ?_
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_right (by
        rw [hlen1]
        omega),
      hlen1, Nat.add_sub_cancel_left]
    exact getElem?_flatMap_range ys d fy hj hk

/-- Recovering `outputList mem outBase = xs` from its length header and pointwise entries. -/
theorem outputList_eq_of_mem_getD {mem : ℕ → ℕ} {outBase : ℕ} {xs : List ℕ}
    (h0 : mem outBase = xs.length)
    (helem : ∀ j < xs.length, mem (outBase + 1 + j) = xs.getD j 0) :
    outputList mem outBase = xs := by
  rw [outputList_eq_iff]
  refine ⟨h0, fun j => ?_⟩
  dsimp only [Block.read]
  rw [helem j.val j.isLt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt]
  rfl

/-- Generic lift from a `Realizes .exact` program with bounded local work returning an output list
base address to a width-blind, random-free `Program .standard`. -/
theorem exists_standard_list_program_of_realizes {Inst Hdr : Type} {k : ℕ}
    {encHdr : Hdr ↪ (Fin k → ℕ)} {progM : Hdr → Memory.Prog ℕ}
    {safe : ℕ → Hdr → Memory.State → Prop} {work : Hdr → Memory.State → ℕ}
    (hreal : Realizes .exact progM encHdr wordWords safe work)
    (hdrOf : Inst → Hdr) (encode : Inst → List ℕ) (FitsW : Inst → ℕ → Prop)
    (budget : Inst → ℕ) (expected : Inst → List ℕ)
    (hlayout : ∀ I (j : Fin k), (encode I).getD j.val 0 = encHdr (hdrOf I) j)
    (hlen : ∀ I, k ≤ (encode I).length)
    (hfit_len : ∀ I {w}, FitsW I w → Fits w ((encode I).length + 1))
    (hbudget_pos : ∀ I, 1 ≤ budget I)
    (hwork : ∀ I, work (hdrOf I) (Memory.State.init (encode I)) ≤ budget I)
    (hspec : ∀ (I : Inst) {w : ℕ} {S : Set ℕ}, FitsW I w → S = Set.univ →
      safe w (hdrOf I) (Memory.State.init (encode I)) ∧
        Memory.FramedTriple w (Memory.State.init (encode I)) (progM (hdrOf I))
          (budget I) S fun r t =>
            outputList t.mem r = expected I ∧ Fits w (r + (expected I).length)) :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => encode I) (fun I _ => C * budget I) FitsW expected := by
  obtain ⟨r, C₁, pc, prog₀, hnw₀, _, _, he⟩ :=
    hreal.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, 3 * C₁ + 1, stripRand prog₀, not_readsWidth_stripRand hnw₀,
    isRandFree_stripRand prog₀, fun I w hfw hin_fits => ?_⟩
  have hs := hspec I hfw rfl
  obtain ⟨y, m, hruns, hhalt, hmem, _, hsteps⟩ :=
    he w (hdrOf I) (encode I) (hlayout I) (hlen I) (hfit_len I hfw) hin_fits hs.1 hs.2.validHistory
  dsimp only [wordWords] at hhalt
  have hymem : y.mem = ((Memory.spec w).clientState (Memory.State.init (encode I))
      (progM (hdrOf I))).mem := congrArg Memory.State.mem hmem
  refine ⟨m + 1, ⟨⟨pc, y⟩, m, _, runs_stripRand hruns, step_stripRand_of_halt hhalt,
    hymem ▸ hs.2.post.1, hs.2.post.2, rfl⟩, ?_⟩
  obtain ⟨_, hmc, _⟩ := framedTriple_iff_realization.mp hs.2
  have hbp := hbudget_pos I
  have hwk := hwork I
  have hmul : C₁ * (memoryCost (progM (hdrOf I)) (Memory.State.init (encode I)) +
        work (hdrOf I) (Memory.State.init (encode I)) + 1) ≤ C₁ * (3 * budget I) :=
    Nat.mul_le_mul_left C₁ (by omega)
  have hring : C₁ * (3 * budget I) + budget I = (3 * C₁ + 1) * budget I := by ring
  linarith

/-- If `2 ≤ N` and `d ≤ c · log₂ N`, then `2 ^ d ≤ N ^ c` in `ℝ`. -/
theorem two_pow_le_rpow_of_le_logb {d N : ℕ} {c : ℝ}
    (hN : 2 ≤ N) (hd : (d : ℝ) ≤ c * Real.logb 2 (N : ℝ)) :
    ((2 ^ d : ℕ) : ℝ) ≤ (N : ℝ) ^ c := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  calc ((2 ^ d : ℕ) : ℝ)
      = (2 : ℝ) ^ (d : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (c * Real.logb 2 (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hd
    _ = ((2 : ℝ) ^ Real.logb 2 (N : ℝ)) ^ c := by rw [mul_comm c, Real.rpow_mul (by norm_num)]
    _ = (N : ℝ) ^ c := by rw [Real.rpow_logb (by norm_num) (by norm_num) hN_pos]

/-- For `1 ≤ N` and `1 ≤ α`, we have `N ≤ ⌈N ^ α⌉₊`. -/
theorem nat_le_ceil_rpow_of_one_le {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα : 1 ≤ α) :
    N ≤ ⌈(N : ℝ) ^ α⌉₊ := by
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : (N : ℝ) ≤ (N : ℝ) ^ α :=
    (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hN_one hα)
  exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))

end PureHelpers

/-! ## 2. Shared Word-RAM subroutines (`powProg`, `radixEncodeProg`, `optSplitProg`) -/

section Subroutines

/-- One multiplication step of `powProg`. -/
def powStep (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  pure (Prod.fst x * Prod.snd x)

/-- Word-width safety for one multiplication step of `powProg`. -/
abbrev PowStepSafe (w : ℕ) (x : ℕ × ℕ) (_ : Memory.State) : Prop :=
  Fits w (Prod.fst x * Prod.snd x)

private theorem powStep_realizes :
    Realizes .exact powStep (appendWords wordWords wordWords) wordWords
      PowStepSafe (fun _ _ => 0) := by
  unfold powStep
  realize
  exact h

/-- Compute `p.1 ^ p.2` by `p.2` iterated multiplications. -/
def powProg (p : ℕ × ℕ) : Memory.Prog ℕ :=
  iterate powStep (Prod.fst p) (Prod.snd p) 1

/-- Word-width safety for `powProg`. -/
structure PowProgSafe (w : ℕ) (p : ℕ × ℕ) (s : Memory.State) : Prop where
  /-- The constant `1` fits in a word. -/
  fitsOne : Fits w 1
  /-- Each multiplication iteration is word-safe. -/
  iterSafe : iterationSafe powStep PowStepSafe w p.1 p.2 1 s

/-- Exact-basis realization certificate for `powProg`. -/
theorem powProg_realizes :
    Realizes .exact powProg (appendWords wordWords wordWords) wordWords
      PowProgSafe (fun _ _ => 0) := by
  unfold powProg
  realize [powStep_realizes]
  · exact h.fitsOne
  · exact iterationSafe_imp h.iterSafe (fun _ => rfl) (fun _ _ hs => hs)

/-- Correctness and cost specification for `powProg (b, e)`. -/
theorem powProg_spec {w : ℕ} (b e : ℕ) (hb : 1 ≤ b) (s₀ : Memory.State)
    (hfr : 0 < s₀.frontier) (hfit : Fits w (b ^ e)) :
    PowProgSafe w (b, e) s₀ ∧
      Memory.FramedTriple w s₀ (powProg (b, e)) e ∅ fun r t => r = b ^ e ∧ t = s₀ := by
  have hfit1 : Fits w 1 := hfit.of_le (Nat.one_le_pow e b hb)
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (w := w) (body := powStep)
    (safe := PowStepSafe) (d := b) (c := 1) (n := e) (a₀ := 1) (s := s₀) (S := ∅)
    (Q := fun r t => r = b ^ e ∧ t = s₀)
    (fun k acc t => acc = b ^ k ∧ t = s₀) ⟨by simp, rfl⟩
    (fun k hk acc t ⟨hacc, ht⟩ _ => by
      subst acc t
      have hfit_mul : Fits w (b * b ^ k) := hfit.of_le (by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hb hk)
      refine ⟨hfit_mul, ?_⟩
      unfold powStep
      exact Memory.FramedTriple.read_bind hfr
        (Memory.FramedTriple.pure (c := 0) ⟨by rw [pow_succ'], rfl⟩))
    fun _ _ h _ => h
  exact ⟨⟨hfit1, hsafe⟩, hloop.mono (by omega) fun _ _ => id⟩

/-- Input descriptor for `radixEncodeProg`: base `mult`, length `len`, and memory start `base`. -/
structure RadixArgs where
  /-- Positional radix base. -/
  mult : ℕ
  /-- Number of digits to pack. -/
  len : ℕ
  /-- Starting memory address of the digit slice. -/
  base : ℕ

/-- Word encoding of `RadixArgs`. -/
word_enc_structure encRadixArgs : RadixArgs where
  mult : wordWords, len : wordWords, base : wordWords

instance : WordEncoding RadixArgs := ⟨3, encRadixArgs⟩

/-- Loop state for `radixEncodeProg`: digit index `idx`, accumulator `acc`, and `mult ^ idx`. -/
structure RadixState where
  /-- Next digit offset. -/
  idx : ℕ
  /-- Partial radix sum over digits `< idx`. -/
  acc : ℕ
  /-- Current place value `mult ^ idx`. -/
  pow : ℕ

private word_enc_structure encRadixState : RadixState where
  idx : wordWords, acc : wordWords, pow : wordWords

private instance : WordEncoding RadixState := ⟨3, encRadixState⟩

/-- One step of `radixEncodeProg`: read digit `a.base + st.idx` and update `(idx, acc, pow)`. -/
def radixStep (x : RadixArgs × RadixState) : Memory.Prog RadixState := do
  let a := Prod.fst x
  let st := Prod.snd x
  let digit ← Memory.read (a.base + st.idx)
  pure ⟨st.idx + 1, st.acc + digit * st.pow, a.mult * st.pow⟩

/-- Word-width safety for one iteration of `radixStep`. -/
structure RadixStepSafe (w : ℕ) (x : RadixArgs × RadixState) (s : Memory.State) : Prop where
  /-- Digit read address fits in a word. -/
  addrFits : Fits w (x.1.base + x.2.idx)
  /-- Incremented digit index fits in a word. -/
  nextIdxFits : Fits w (x.2.idx + 1)
  /-- Updated radix accumulator fits in a word. -/
  accFits : Fits w (x.2.acc + s.mem (x.1.base + x.2.idx) * x.2.pow)
  /-- Next place value fits in a word. -/
  nextPowFits : Fits w (x.1.mult * x.2.pow)

private theorem radixStep_realizes :
    Realizes .exact radixStep (appendWords encRadixArgs encRadixState) encRadixState
      RadixStepSafe (fun _ _ => 0) := by
  unfold radixStep
  realize
  · exact h.addrFits
  · exact h.nextIdxFits
  · exact h.accFits
  · exact h.nextPowFits

/-- Read `a.len` base-`a.mult` digits starting at `a.base` and return their `packRadix` integer. -/
def radixEncodeProg (a : RadixArgs) : Memory.Prog ℕ := do
  let st ← iterate radixStep a a.len ⟨0, 0, 1⟩
  pure st.acc

/-- Word-width safety for `radixEncodeProg`. -/
structure RadixEncodeSafe (w : ℕ) (a : RadixArgs) (s : Memory.State) : Prop where
  /-- The initial place value `1` fits in a word. -/
  fitsOne : Fits w 1
  /-- Every digit-accumulation step is word-safe. -/
  iterSafe : iterationSafe radixStep RadixStepSafe w a a.len ⟨0, 0, 1⟩ s

/-- Exact-basis realization certificate for `radixEncodeProg`. -/
theorem radixEncodeProg_realizes :
    Realizes .exact radixEncodeProg encRadixArgs wordWords
      RadixEncodeSafe (fun _ _ => 0) := by
  unfold radixEncodeProg
  realize [radixStep_realizes]
  · exact h.fitsOne
  · exact iterationSafe_imp h.iterSafe (fun _ => rfl) (fun _ _ hs => hs)

private theorem radixEncodeProg_spec {w : ℕ} (a : RadixArgs) (s₀ : Memory.State)
    (hmult : 1 ≤ a.mult) (hfr : a.base + a.len ≤ s₀.frontier)
    (hdig : ∀ k < a.len, s₀.mem (a.base + k) < a.mult)
    (hfit_addr : Fits w (a.base + a.len)) (hfit_pow : Fits w (a.mult ^ a.len)) :
    RadixEncodeSafe w a s₀ ∧
      Memory.FramedTriple w s₀ (radixEncodeProg a) a.len ∅ fun r t =>
        r = packRadix a.mult a.len (fun k => s₀.mem (a.base + k)) ∧ t = s₀ := by
  have hfit1 : Fits w 1 := by fits [Nat.one_le_pow a.len a.mult hmult]
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (w := w) (body := radixStep)
    (safe := RadixStepSafe) (d := a) (c := 1) (n := a.len) (a₀ := ⟨0, 0, 1⟩) (s := s₀) (S := ∅)
    (Q := fun st t => st.acc = packRadix a.mult a.len (fun k => s₀.mem (a.base + k)) ∧ t = s₀)
    (fun k st t => st.idx = k ∧ st.acc = packRadix a.mult k (fun j => s₀.mem (a.base + j)) ∧
      st.pow = a.mult ^ k ∧ t = s₀)
    ⟨rfl, by simp [packRadix], by simp, rfl⟩
    (fun k hk st t ⟨hidx, hacc, hpow, ht⟩ _ => by
      subst t
      have hacc_lt : packRadix a.mult k (fun j => s₀.mem (a.base + j)) < a.mult ^ k :=
        packRadix_lt _ fun j hj => hdig j (lt_trans hj hk)
      have hpow_le : a.mult ^ (k + 1) ≤ a.mult ^ a.len := Nat.pow_le_pow_right hmult hk
      have hpow_eq : a.mult * st.pow = a.mult ^ (k + 1) := by rw [hpow, pow_succ']
      have hsum_lt : st.acc + s₀.mem (a.base + st.idx) * st.pow < a.mult ^ (k + 1) := by
        rw [hidx, hacc, hpow, pow_succ']
        have hd_le : s₀.mem (a.base + k) + 1 ≤ a.mult := hdig k hk
        have hmul : (s₀.mem (a.base + k) + 1) * a.mult ^ k ≤ a.mult * a.mult ^ k :=
          Nat.mul_le_mul_right _ hd_le
        linarith
      have hstep : RadixStepSafe w (a, st) s₀ := by
        constructor <;> dsimp only
        · exact hfit_addr.of_le (by omega)
        · exact hfit_addr.of_le (by omega)
        · exact hfit_pow.of_le (by omega)
        · exact hfit_pow.of_le (hpow_eq ▸ hpow_le)
      refine ⟨hstep, ?_⟩
      unfold radixStep
      framed_triple
      dsimp only
      refine ⟨by omega, ?_, hpow_eq, rfl⟩
      rw [hidx, hacc, hpow]
      exact (Finset.sum_range_succ _ _).symm)
    fun st t ⟨_, hacc, _, ht⟩ _ => ⟨hacc, ht⟩
  obtain ⟨st, t, -, -, hloop_eq, -, hacc, ht⟩ := hloop.exists_eq
  refine ⟨⟨hfit1, hsafe⟩, ?_⟩
  unfold radixEncodeProg
  framed_triple

/-- Specialized `radixEncodeProg` specification rewriting the digit slice to a pure function `f`. -/
theorem radixEncode_from_mem {w mult len base : ℕ} (f : ℕ → ℕ) (t : Memory.State)
    (hmult : 1 ≤ mult) (hfr : base + len ≤ t.frontier)
    (hmem : ∀ k < len, t.mem (base + k) = f k) (hdig : ∀ k < len, f k < mult)
    (hfit_addr : Fits w (base + len)) (hfit_pow : Fits w (mult ^ len)) :
    RadixEncodeSafe w ⟨mult, len, base⟩ t ∧
      Memory.FramedTriple w t (radixEncodeProg ⟨mult, len, base⟩) len ∅
        (fun r t' => r = packRadix mult len f ∧ t' = t) ∧
      (Memory.spec 0).clientResult t (radixEncodeProg ⟨mult, len, base⟩) = packRadix mult len f ∧
      (Memory.spec 0).clientState t (radixEncodeProg ⟨mult, len, base⟩) = t := by
  obtain ⟨hsafe, hft⟩ := radixEncodeProg_spec (w := w) ⟨mult, len, base⟩ t hmult hfr
    (fun k hk => by
      dsimp only at hk ⊢
      rw [hmem k hk]
      exact hdig k hk)
    hfit_addr hfit_pow
  have heq : packRadix mult len (fun k => t.mem (base + k)) = packRadix mult len f :=
    packRadix_congr hmem
  have hft' : Memory.FramedTriple w t (radixEncodeProg ⟨mult, len, base⟩) len ∅
      (fun r t' => r = packRadix mult len f ∧ t' = t) := by
    simpa only [heq] using hft
  have hpost := hft'.post
  rw [clientResult_width, clientState_width] at hpost
  exact ⟨hsafe, hft', hpost.1, hpost.2⟩

/-- Three-word flat header `[d, nA, nB]` shared by `encodeOVFlat` and `encodeAutoFlat`. -/
structure OVHeader where
  /-- Ambient coordinate dimension `d`. -/
  d : ℕ
  /-- Number of vectors in the first set (`|A|` or `|db|`). -/
  nA : ℕ
  /-- Number of vectors in the second set (`|B|` or `|queries|`). -/
  nB : ℕ

/-- Word encoding of `OVHeader`. -/
word_enc_structure encOVHeader : OVHeader where
  d : wordWords, nA : wordWords, nB : wordWords

instance : WordEncoding OVHeader := ⟨3, encOVHeader⟩

/-- Loop state for `optSplitProg`: division counter `cnt` and remaining quotient `rem`. -/
structure OptSplitState where
  /-- Number of completed divisions by `3`. -/
  cnt : ℕ
  /-- Remaining quotient `q / 3 ^ cnt`. -/
  rem : ℕ

private word_enc_structure encOptSplitState : OptSplitState where
  cnt : wordWords, rem : wordWords

private instance : WordEncoding OptSplitState := ⟨2, encOptSplitState⟩

/-- One step of `optSplitProg`, dividing `rem` by `3` while `3 ≤ rem`. -/
def optSplitStep (x : Unit × OptSplitState) : Memory.Prog OptSplitState := do
  let st := Prod.snd x
  let _ ← Memory.read 0
  if 3 ≤ st.rem then
    let q ← pure (st.rem / 3)
    pure ⟨st.cnt + 1, q⟩
  else
    pure st

/-- Word-width safety for one iteration of `optSplitStep`. -/
structure OptSplitStepSafe (w : ℕ) (x : Unit × OptSplitState) (_ : Memory.State) : Prop where
  /-- The divisor `3` fits in a word. -/
  fitsThree : Fits w 3
  /-- The incremented counter `cnt + 1` fits in a word. -/
  nextCntFits : Fits w (x.2.cnt + 1)

private theorem optSplitStep_realizes :
    Realizes .exact optSplitStep (appendWords WordEncoding.encode encOptSplitState)
      encOptSplitState OptSplitStepSafe (fun _ _ => 0) := by
  unfold optSplitStep
  realize
  all_goals first | exact h.fitsThree | exact h.nextCntFits | omega

/-- On-chip computation of `min dq.1 ⌊log_3 (max 1 dq.2)⌋` in `dq.1` steps. -/
def optSplitProg (dq : ℕ × ℕ) : Memory.Prog ℕ := do
  let st ← iterate optSplitStep () (Prod.fst dq) ⟨0, Prod.snd dq⟩
  pure st.cnt

/-- Word-width safety for `optSplitProg`. -/
abbrev OptSplitProgSafe (w : ℕ) (dq : ℕ × ℕ) (s : Memory.State) : Prop :=
  iterationSafe optSplitStep OptSplitStepSafe w () (Prod.fst dq) ⟨0, Prod.snd dq⟩ s

/-- Exact-basis realization certificate for `optSplitProg`. -/
theorem optSplitProg_realizes :
    Realizes .exact optSplitProg (appendWords wordWords wordWords) wordWords
      OptSplitProgSafe (fun _ _ => 0) := by
  unfold optSplitProg
  realize [optSplitStep_realizes]
  exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)

private theorem log3_eq_log3_max_one (q : ℕ) : Nat.log 3 q = Nat.log 3 (max 1 q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · simp
  · rw [max_eq_right hpos]

/-- Correctness and cost specification for `optSplitProg (d, q)`. -/
theorem optSplitProg_spec {w : ℕ} (d q : ℕ) (s₀ : Memory.State) (hfr : 0 < s₀.frontier)
    (hfit3 : Fits w 3) (hfit_d : Fits w d) :
    OptSplitProgSafe w (d, q) s₀ ∧
      Memory.FramedTriple w s₀ (optSplitProg (d, q)) d ∅
        fun r t => r = min d (Nat.log 3 (max 1 q)) ∧ t = s₀ := by
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (w := w) (body := optSplitStep)
    (safe := OptSplitStepSafe) (d := ()) (c := 1) (n := d) (a₀ := ⟨0, q⟩) (s := s₀) (S := ∅)
    (Q := fun st t => st.cnt = min d (Nat.log 3 q) ∧ t = s₀)
    (fun k st t => st.cnt = min k (Nat.log 3 q) ∧ st.rem = q / 3 ^ st.cnt ∧ t = s₀)
    ⟨by simp, by simp, rfl⟩
    (fun k hk st t ⟨hcnt, hrem, ht⟩ _ => by
      subst t
      have hcnt_lt_d : st.cnt + 1 ≤ d := by
        have : st.cnt ≤ k := hcnt ▸ min_le_left _ _
        omega
      refine ⟨⟨hfit3, hfit_d.of_le hcnt_lt_d⟩, ?_⟩
      unfold optSplitStep
      simp only [pure_bind]
      framed_walk
      · rename_i hge
        refine ⟨?_, ?_, rfl⟩
        · dsimp only
          have hpow_le : 3 ^ (st.cnt + 1) ≤ q := by
            rw [pow_succ']
            exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mp (hrem ▸ hge)
          have hlog_ge : st.cnt + 1 ≤ Nat.log 3 q := Nat.le_log_of_pow_le (by decide) hpow_le
          omega
        · dsimp only
          rw [hrem, Nat.div_div_eq_div_mul, ← pow_succ]
      · rename_i hlt
        refine ⟨?_, hrem, rfl⟩
        have hlt' : q / 3 ^ st.cnt < 3 := hrem ▸ not_le.mp hlt
        have hq_lt : q < 3 ^ (st.cnt + 1) := by
          rw [pow_succ']
          exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp hlt'
        have hlog_le : Nat.log 3 q ≤ st.cnt := by
          rcases Nat.eq_zero_or_pos q with rfl | hqpos
          · simp
          · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (Nat.ne_of_gt hqpos) hq_lt)
        omega)
    fun st t ⟨hcnt, _, ht⟩ _ => ⟨hcnt, ht⟩
  obtain ⟨st, t, -, -, hloop_eq, -, hcnt, ht⟩ := hloop.exists_eq
  refine ⟨hsafe, ?_⟩
  unfold optSplitProg
  framed_triple
  exact ⟨by rw [hcnt, log3_eq_log3_max_one], ht⟩

end Subroutines

end Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal
