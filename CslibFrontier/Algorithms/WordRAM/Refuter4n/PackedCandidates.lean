/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedChoose
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.Evaluator
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.List.GetD
-- `import all` for the private terminal-state lemmas of `RefuterSearch`, used here as they are:
-- `isFstOfAnyPair_eq_true_iff`, `terminalVal_fst`, `terminalVal_of_getElem`, `freeParams`,
-- `nodup_freeParams`, `mem_freeParams`, `foldl_xor_eq_sum`, `terminal_andOnPair`,
-- `terminal_gate`.
import all CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.RefuterSearch

/-!
# Packed candidates of the `4n - 9d` refuter

The final search of the refuter `refute` (`Cslib.Circuits.Boolean.AffineDisperser4n`) tries the
points `candidates d S` of a terminal state `S`. This module gives that list on the packed state
`PackedState`, as words: the pure layer of the candidate search of issue `#4322` (Milestone 4).
No program and no running time is claimed here.

**Parameter values as a word.** `candidateFamily d S` assigns to each list `A` of `d` bits the
values of the parameters. `pCandidateFamily N E d P` is its word data, a `PackedFamily`:

* `free`: the at most `d` free parameters that read the index, entry `j` reading bit `d - 1 - j`
  (the order of `allAssignments d`, `getD_allAssignments`);
* `fixed`: the mask of the first members of pairs whose bias is `true` (`pFstMasks`);
* `pins`: at most two names whose value is an affine row (`affRow`, the row format of `rowEval`)
  over the word `PackedFamily.base` of `free` and `fixed`: the pivot of an affine output, the two
  constants of the Case 5a gate, or the constant of the minimal gate.

`PackedFamily.assign N d i` is the word of the parameter values at index `i < 2 ^ d`
(`PackedFamily.testBit_assign`). On a valid terminal represented state the family is defined
(`Rep.pCandidateFamily_isSome`; the `none` branch of `pCandidateFamily` only mirrors
`candidateFamily`).

**Terminal states only.** The statements assume `chooseStep? S = none`, which the run of the
refuter provides. On such a state the output gate decides the case: if `findAndOnPair` finds a
gate it is the output gate, and otherwise the output gate is the minimal gate. So
`pCandidateFamily` reads the row of the output gate only and scans no gate: Case 5a is the row
test `rowAndOnPair` of the step choice (`PackedChoose`) on that row, with the mask of the paired
names `pPairMasks`.

**Two masks of the pairs.** `pFstMasks` (first members, and those with bias `true`) and
`pPairMasks` of the step choice (all members, and first members sharing a child) are different
masks of the same records; the family needs the first pair for the free parameters and the bias,
and the first mask of the second for Case 5a.

**Points.** `pCandidateWord N P σ` evaluates the `n` rows of the parameter map at the word `σ`.
On a valid state the parameter map reads parameter values only (`State.Valid.phi_congr`), so a
candidate point needs no value of an auxiliary variable or of any other name
(`candidatePoint_eq_phi`), and `evaluateAux` is not run per
candidate.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.fstStep`, `pFstMasks`, `pFreeParams`: the first members of
  pairs and the free parameters.
* `Cslib.Algorithms.WordRAM.Refuter4n.freeWord`, `affRow`, `setBitTo`, `PackedFamily`,
  `PackedFamily.base`, `PackedFamily.assign`: the word of the parameter values at an index.
* `Cslib.Algorithms.WordRAM.Refuter4n.pCandidateFamily`: the packed family of a terminal state.
* `Cslib.Algorithms.WordRAM.Refuter4n.pCandidateWord`: the point word of a parameter-value word.
* `Cslib.Algorithms.WordRAM.Refuter4n.freeStep`, `freeScan`, `parityWord`, `pinWord`,
  `FamilyWords`, `FamilyWords.base`, `FamilyWords.assign`, `pFamilyWords`: the family as six
  words, and its assignment word by shifts and bitwise operations.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.testBit_pFstMasks_fst`, `Rep.testBit_pFstMasks_snd`,
  `Rep.pFreeParams_eq`: the masks and the list of free parameters.
* `Cslib.Algorithms.WordRAM.Refuter4n.testBit_freeWord`, `testBit_setBitTo`, `affRow_maskOf`,
  `rowEval_affRow`, `PackedFamily.testBit_assign`: the bits of the words.
* `Cslib.Algorithms.WordRAM.Refuter4n.candidatePoint_eq_phi`, `Rep.pointWord_candidatePoint`: a
  candidate point depends on parameter values only, and its word is `pCandidateWord`.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.candidateFamily_eq`, `Rep.pCandidateFamily_isSome`: on
  a valid terminal represented state, `candidateFamily` and `pCandidateFamily` are both defined,
  and every bit of `PackedFamily.assign` is the parameter value of `candidateFamily`.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.candidates_eq`: on a valid terminal represented state,
  the words of `candidates d S` are the `pCandidateWord`s of the `2 ^ d` assignment words, in
  order.
* `Cslib.Algorithms.WordRAM.Refuter4n.and_one_eq_toNat`: a bit as a number.
* `Cslib.Algorithms.WordRAM.Refuter4n.freeScan_eq`, `freeStep_snd_lt`, `parityWord_row`,
  `parityWord_le`, `pinWord_zero`, `pinWord_two_pow`: the scan of the free parameters is
  `freeWord`, a row is a parity, and a pin sets one bit.
* `Cslib.Algorithms.WordRAM.Refuter4n.assign_pFamilyWords`: when the packed family is defined, its
  assignment words are those of `pFamilyWords`.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Finset
open Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.AffineDisperserCore Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Algorithms.WordRAM.XORSATDense Cslib.BitString

variable {n : ℕ}

/-! ### First members of pairs and free parameters -/

/-- One step of the first-member fold on the pair record `c`: the first name goes into `m.1`, and
into `m.2` if its bias is `true`. -/
@[expose] def fstStep (m : ℕ × ℕ) (c : ℕ × ℕ) : ℕ × ℕ :=
  (m.1 ||| 2 ^ (c.1 / 2), if c.1 % 2 = 1 then m.2 ||| 2 ^ (c.1 / 2) else m.2)

/-- The mask of the first members of the pairs, and the mask of those with bias `true`. -/
@[expose] def pFstMasks (P : PackedState) : ℕ × ℕ :=
  P.pairs.foldl fstStep (0, 0)

/-- The free parameters in increasing order: the parameters that are not the first member of a
pair. -/
@[expose] def pFreeParams (N : ℕ) (P : PackedState) : List ℕ :=
  (List.range N).filter fun x => P.params.testBit x && !(pFstMasks P).1.testBit x

private theorem testBit_foldl_fstStep (l : List (ℕ × ℕ)) (m : ℕ × ℕ) (y : ℕ) :
    (l.foldl fstStep m).1.testBit y = (m.1.testBit y || l.any fun c => c.1 / 2 == y) ∧
      (l.foldl fstStep m).2.testBit y =
        (m.2.testBit y || l.any fun c => c.1 / 2 == y && c.1 % 2 == 1) := by
  induction l generalizing m with
  | nil => simp
  | cons c l ih =>
    obtain ⟨h₁, h₂⟩ := ih (fstStep m c)
    rw [List.foldl_cons, h₁, h₂]
    constructor
    · simp only [fstStep, Nat.testBit_or, Nat.testBit_two_pow, List.any_cons, Bool.or_assoc,
        Bool.beq_eq_decide_eq]
    · by_cases hc : c.1 % 2 = 1
      · simp only [fstStep, hc, ↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, List.any_cons,
          Bool.or_assoc, Bool.beq_eq_decide_eq, decide_true, Bool.and_true]
      · simp only [fstStep, hc, ↓reduceIte, List.any_cons, Bool.beq_eq_decide_eq, decide_false,
          Bool.and_false, Bool.false_or]

/-! ### The word of the parameter values -/

/-- The word of the free parameters `L` at index `i`, from position `j` on: the parameter at
position `j + k` is set iff bit `d - 1 - (j + k)` of `i` is (truncated subtraction: positions from
`d` on read bit `0`, so the list is meant to have at most `d - j` entries). -/
@[expose] def freeWord (d i : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: L, j => (if i.testBit (d - 1 - j) then 2 ^ x else 0) ||| freeWord d i L (j + 1)

/-- Bit `y` of `freeWord`: some position of `L` holds `y` and reads a set bit of the index. -/
theorem testBit_freeWord (d i : ℕ) (L : List ℕ) (j y : ℕ) :
    (freeWord d i L j).testBit y = true ↔
      ∃ k, ∃ _ : k < L.length, L[k] = y ∧ i.testBit (d - 1 - (j + k)) = true := by
  induction L generalizing j with
  | nil => simp [freeWord]
  | cons x L ih =>
    rw [freeWord, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨k, hk, hy, hb⟩)
      · by_cases hb : i.testBit (d - 1 - j) = true
        · simp only [hb, ↓reduceIte, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨0, by simp, by simpa using h, by simpa using hb⟩
        · simp [hb] at h
      · refine ⟨k + 1, by simpa using hk, by simpa using hy, ?_⟩
        rw [← hb]
        congr 2
        omega
    · rintro ⟨k, hk, hy, hb⟩
      cases k with
      | zero =>
        left
        have hb' : i.testBit (d - 1 - j) = true := by simpa using hb
        simp only [hb', ↓reduceIte, Nat.testBit_two_pow, decide_eq_true_eq]
        simpa using hy
      | succ k =>
        right
        refine ⟨k, by simpa using hk, by simpa using hy, ?_⟩
        rw [← hb]
        congr 2
        omega

/-- The affine row with term mask `mask` and constant `b` at bit `N`. -/
@[expose] def affRow (N mask : ℕ) (b : Bool) : ℕ :=
  mask ||| (if b then 2 ^ N else 0)

/-- `affRow` on the mask of a set of names below `N` is the packed dense row of `∑ T = b`. -/
theorem affRow_maskOf {N : ℕ} {T : Finset ℕ} (hT : ∀ j ∈ T, j < N) (b : Bool) :
    affRow N (maskOf T) b = rowWord (toDenseRow N T b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [affRow, Nat.testBit_or, testBit_maskOf, testBit_rowWord_toDenseRow]
  by_cases hi : i < N
  · have hNi : N ≠ i := by omega
    cases b <;> simp [hi, hNi]
  · have hiT : i ∉ T := fun h => hi (hT i h)
    by_cases hiN : i = N
    · subst hiN
      cases b <;> simp [hiT]
    · have hNi : N ≠ i := Ne.symm hiN
      cases b <;> simp [hi, hiT, hiN, hNi]

/-- The value of `affRow` on the mask of a set of names below `N`. -/
theorem rowEval_affRow {N : ℕ} {T : Finset ℕ} (hT : ∀ j ∈ T, j < N) (b : Bool)
    (val : ℕ → Bool) : rowEval N (affRow N (maskOf T) b) val = b + ∑ j ∈ T, val j := by
  rw [affRow_maskOf hT, rowEval_rowWord hT]

/-- Set bit `y` of `w` to `b`. -/
@[expose] def setBitTo (w y : ℕ) (b : Bool) : ℕ :=
  if b then setBit w y else clearBit w y

/-- Bits of `setBitTo`. -/
theorem testBit_setBitTo (w y : ℕ) (b : Bool) (z : ℕ) :
    (setBitTo w y b).testBit z = if y = z then b else w.testBit z := by
  unfold setBitTo setBit clearBit
  by_cases hyz : y = z
  · subst hyz
    cases b <;> cases h : w.testBit y <;>
      simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, h]
  · cases b <;> cases h : w.testBit z <;>
      simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, h, hyz]

/-- The word data of `candidateFamily d S`. -/
structure PackedFamily where
  /-- The free parameters that read the index: entry `j` reads bit `d - 1 - j`. -/
  free : List ℕ
  /-- The mask of the first members of pairs with bias `true`. -/
  fixed : ℕ
  /-- Pinned names, each with the affine row (`rowEval`) giving its value over `base`. An earlier
  entry takes precedence. -/
  pins : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- The word of the free and the paired parameters at index `i`. -/
@[expose] def PackedFamily.base (F : PackedFamily) (d i : ℕ) : ℕ :=
  F.fixed ||| freeWord d i F.free 0

/-- The word of the parameter values at index `i`: `base`, with every pinned name set to the value
of its row on `base`. -/
@[expose] def PackedFamily.assign (F : PackedFamily) (N d i : ℕ) : ℕ :=
  F.pins.foldr (fun o w => setBitTo w o.1 (rowEval N o.2 (F.base d i).testBit)) (F.base d i)

/-- Bit `y` of the assignment word: the value of the row of the first pin naming `y`, or the bit of
`base`. -/
theorem PackedFamily.testBit_assign (F : PackedFamily) (N d i y : ℕ) :
    (F.assign N d i).testBit y =
      match F.pins.find? fun o => o.1 == y with
      | some o => rowEval N o.2 (F.base d i).testBit
      | none => (F.base d i).testBit y := by
  unfold PackedFamily.assign
  induction F.pins with
  | nil => rfl
  | cons o l ih =>
    rw [List.foldr_cons, testBit_setBitTo, List.find?_cons]
    by_cases hy : o.1 = y
    · simp only [hy, ↓reduceIte, beq_self_eq_true]
    · have hb : (o.1 == y) = false := by simpa using hy
      simp only [hy, ↓reduceIte, hb]
      exact ih

/-! ### The packed family -/

/-- `candidateFamily d S` on the packed state of a terminal state: the free parameters, the bias
mask and the pins of the case of the output (a constant; a parameter, or an auxiliary variable
over no gates; the Case 5a gate; the minimal gate). The gate cases read the row of the output
gate: Case 5a is the row test `rowAndOnPair` of the step choice with the mask of the paired names
(`pPairMasks`), and its paired argument is the left one if that is paired. -/
@[expose] def pCandidateFamily (N E d : ℕ) (P : PackedState) : Option PackedFamily :=
  let F := pFreeParams N P
  let fixed := (pFstMasks P).2
  if P.out / 2 < 2 then some ⟨F.take d, fixed, []⟩
  else
    let u := P.out / 2 - 2
    if (P.params.testBit u || P.gates == 0) = true then
      let rep : Bool × ℕ := if P.params.testBit u = true then (false, 2 ^ u)
        else pFindAffineRep N E u P
      match F.find? fun v => rep.2.testBit v with
      | some pivot =>
        some ⟨(F.filter fun x => decide (x ≠ pivot)).take d, fixed,
          [(pivot, affRow N (clearBit rep.2 pivot) (rep.1 ^^ decide (P.out % 2 = 1)))]⟩
      | none => some ⟨F.take d, fixed, []⟩
    else
      let r := P.gateRows.getD u ⟨0, 0, 0⟩
      let paired := (pPairMasks N E P).1
      if (P.gates.testBit u && rowAndOnPair P paired r) = true then
        let p := if paired.testBit (r.left - 2) = true then r.left - 2 else r.right - 2
        match pFindPair N p P with
        | some pr =>
          some ⟨(F.filter fun x => decide (x ≠ pr.snd)).take d, fixed,
            [(p, affRow N 0 (rowFixArg r p).1), (pr.partner p, affRow N 0 (pr.partnerBias p))]⟩
        | none => none
      else
        let t₁ := if 2 ≤ r.left then r.left - 2 else 0
        some ⟨(F.filter fun x => decide (x ≠ t₁)).take d, fixed,
          [(t₁, affRow N 0 (r.tt.testBit (idx true false) == r.tt.testBit (idx true true)))]⟩

/-- The point word of the parameter-value word `σ`: bit `i` is the value of row `i` of the
parameter map at the bits of `σ`. -/
@[expose] def pCandidateWord (N : ℕ) (P : PackedState) (σ : ℕ) : ℕ :=
  ∑ i ∈ range P.phiRows.length, (rowEval N (P.phiRows.getD i 0) σ.testBit).toNat * 2 ^ i

/-! ### Candidate points read parameter values only -/

private theorem pairCode_fst_div (pr : ZeroPair) : (pairCode pr).1 / 2 = pr.fst := by
  rw [pairCode, ← Nat.bit_val, Nat.bit_div_two]

private theorem pairCode_fst_mod (pr : ZeroPair) : ((pairCode pr).1 % 2 == 1) = pr.fstBias := by
  cases h : pr.fstBias <;> simp [pairCode, h, Nat.add_mod]

/-- On a valid state, the candidate point of `σ` is the parameter map at any assignment that
agrees with `σ` on the parameters: the values of the auxiliary variables are not read. -/
theorem candidatePoint_eq_phi {f : BooleanFunction n} {S : State n} (hS : S.Valid f)
    {σ val : ℕ → Bool} (hv : ∀ y ∈ S.params, val y = σ y) : candidatePoint S σ = S.phi val :=
  hS.phi_congr _ _ fun y hy => by simp [hy, hv y hy]

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

/-- The word of a candidate point is `pCandidateWord` of any word whose bits at the parameters
are the parameter values. -/
theorem pointWord_candidatePoint (h : Rep N E P S) (hS : S.Valid f) {σ : ℕ → Bool} {w : ℕ}
    (hw : ∀ y ∈ S.params, w.testBit y = σ y) :
    pointWord (candidatePoint S σ) = pCandidateWord N P w := by
  rw [pointWord, candidatePoint_eq_phi hS hw, val_equivFin_eq_sum, pCandidateWord, h.phi.length,
    ← Fin.sum_univ_eq_sum_range
      (fun i => (rowEval N (P.phiRows.getD i 0) w.testBit).toNat * 2 ^ i)]
  exact Finset.sum_congr rfl fun i _ => by rw [h.phi.eval]

/-- A test on the first words of the pair records holds for some record iff it holds for the
first word of the record of some pair of the state. -/
private theorem any_pairs_fst (h : Rep N E P S) (q : ℕ → Bool) :
    (P.pairs.any fun c => q c.1) = decide (∃ pr ∈ S.pairs, q (pairCode pr).1 = true) := by
  obtain ⟨l, -, hS, hP⟩ := h.pairs
  rw [hP, List.any_map, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨pr, hpr, hc⟩ => ⟨pr, hS ▸ List.mem_toFinset.2 hpr, hc⟩,
    fun ⟨pr, hpr, hc⟩ => ⟨pr, List.mem_toFinset.1 (hS ▸ hpr), hc⟩⟩

/-- The first mask of `pFstMasks`: the first members of the pairs. -/
theorem testBit_pFstMasks_fst (h : Rep N E P S) (y : ℕ) :
    (pFstMasks P).1.testBit y = decide (∃ pr ∈ S.pairs, pr.fst = y) := by
  rw [pFstMasks, (testBit_foldl_fstStep P.pairs (0, 0) y).1, Nat.zero_testBit, Bool.false_or]
  refine (h.any_pairs_fst fun c => c / 2 == y).trans ?_
  simp only [pairCode_fst_div, beq_iff_eq]

/-- The second mask of `pFstMasks`: the first members of the pairs with bias `true`. -/
theorem testBit_pFstMasks_snd (h : Rep N E P S) (y : ℕ) :
    (pFstMasks P).2.testBit y = decide (∃ pr ∈ S.pairs, pr.fst = y ∧ pr.fstBias = true) := by
  rw [pFstMasks, (testBit_foldl_fstStep P.pairs (0, 0) y).2, Nat.zero_testBit, Bool.false_or]
  refine (h.any_pairs_fst fun c => c / 2 == y && c % 2 == 1).trans ?_
  simp only [pairCode_fst_div, pairCode_fst_mod, Bool.and_eq_true, beq_iff_eq]

/-- The packed free parameters are the free parameters scanned by `candidateFamily`. -/
theorem pFreeParams_eq (h : Rep N E P S) (hS : S.Valid f) :
    pFreeParams N P = (S.params.sort (· ≤ ·)).filter fun x => !(isFstOfAnyPair S x) := by
  rw [sort_eq_filter_range (N := N) fun i hi => h.lt_of_mem_params hi, List.filter_filter,
    pFreeParams]
  refine List.filter_congr fun x _ => ?_
  have hfst : isFstOfAnyPair S x = decide (∃ pr ∈ S.pairs, pr.fst = x) := by
    rw [Bool.eq_iff_iff, isFstOfAnyPair_eq_true_iff hS, decide_eq_true_eq]
  rw [h.params, testBit_maskOf, h.testBit_pFstMasks_fst, hfst, Bool.and_comm]

end Rep

/-! ### The family on a terminal state -/

/-- On a valid represented state, `terminalVal` over a duplicate-free list of at most `d` free
parameters, at the assignment of index `i`, is a bit of the word of the bias mask and
`freeWord`. -/
private theorem terminalVal_eq_testBit {N E : ℕ} {P : PackedState} {S : State n}
    {f : BooleanFunction n} (h : Rep N E P S) (hS : S.Valid f) {L : List ℕ} (hL : L.Nodup)
    (hLF : ∀ x ∈ L, isFstOfAnyPair S x = false) {d i : ℕ} (hLd : L.length ≤ d) (hi : i < 2 ^ d)
    (x : ℕ) :
    terminalVal S L ((allAssignments d).getD i []) x =
      ((pFstMasks P).2 ||| freeWord d i L 0).testBit x := by
  rw [Nat.testBit_or, h.testBit_pFstMasks_snd]
  by_cases hx : isFstOfAnyPair S x = true
  · obtain ⟨pr, hpr, rfl⟩ := (isFstOfAnyPair_eq_true_iff hS).1 hx
    have hfree : (freeWord d i L 0).testBit pr.fst = false := by
      rw [← Bool.not_eq_true, testBit_freeWord]
      rintro ⟨k, hk, hk', -⟩
      have := hLF _ (List.getElem_mem hk)
      rw [hk', hx] at this
      exact absurd this (by simp)
    rw [terminalVal_fst hS _ _ hpr, hfree, Bool.or_false, Bool.eq_iff_iff, decide_eq_true_eq]
    refine ⟨fun hb => ⟨pr, hpr, rfl, hb⟩, ?_⟩
    rintro ⟨pr', hpr', hfst, hb⟩
    have hpp : pr' = pr := by
      by_contra hne
      exact (hS.pairs_disjoint pr' hpr' pr hpr hne).1 hfst
    exact hpp ▸ hb
  · have hx' : isFstOfAnyPair S x = false := by simpa using hx
    have hfix : decide (∃ pr ∈ S.pairs, pr.fst = x ∧ pr.fstBias = true) = false :=
      decide_eq_false fun ⟨pr, hpr, hfst, _⟩ =>
        hx ((isFstOfAnyPair_eq_true_iff hS).2 ⟨pr, hpr, hfst⟩)
    rw [hfix, Bool.false_or]
    by_cases hxL : x ∈ L
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxL
      rw [terminalVal_of_getElem hL _ hj hx', getD_allAssignments hi j (by omega),
        Bool.eq_iff_iff, testBit_freeWord]
      refine ⟨fun hb => ⟨j, hj, rfl, by simpa using hb⟩, ?_⟩
      rintro ⟨k, hk, hkj, hb⟩
      obtain rfl : k = j := (hL.getElem_inj_iff).1 hkj
      simpa using hb
    · have hidx : L.findIdx? (· = x) = none := by
        rw [List.findIdx?_eq_none_iff]
        exact fun y hy => by simpa using fun hyx : y = x => hxL (hyx ▸ hy)
      have h1 : terminalVal S L ((allAssignments d).getD i []) x = false := by
        unfold terminalVal
        rcases hfp : findPair S x with _ | pr
        · simp [hidx]
        · have hne : pr.fst ≠ x := by simpa [isFstOfAnyPair, hfp] using hx'
          simp [hne, hidx]
      rw [h1, eq_comm, ← Bool.not_eq_true, testBit_freeWord]
      rintro ⟨k, hk, rfl, -⟩
      exact hxL (List.getElem_mem hk)

/-- Bit `y` of the assignment word with one pin `(t, r)`: the value of `r` at `t`, else the bit of
the base word. -/
private theorem PackedFamily.testBit_assign_pin (free : List ℕ) (fixed t r N d i y : ℕ) :
    (PackedFamily.assign ⟨free, fixed, [(t, r)]⟩ N d i).testBit y =
      if y = t then rowEval N r (fixed ||| freeWord d i free 0).testBit
      else (fixed ||| freeWord d i free 0).testBit y := by
  rw [PackedFamily.testBit_assign]
  by_cases hy : y = t
  · subst hy
    simp [PackedFamily.base]
  · simp [PackedFamily.base, hy, Ne.symm hy]

/-- Bit `y` of the assignment word with two pins: the first pin naming `y`, else the bit of the base
word. -/
private theorem PackedFamily.testBit_assign_pins (free : List ℕ) (fixed p r p' r' N d i y : ℕ) :
    (PackedFamily.assign ⟨free, fixed, [(p, r), (p', r')]⟩ N d i).testBit y =
      if y = p then rowEval N r (fixed ||| freeWord d i free 0).testBit
      else if y = p' then rowEval N r' (fixed ||| freeWord d i free 0).testBit
      else (fixed ||| freeWord d i free 0).testBit y := by
  rw [PackedFamily.testBit_assign]
  by_cases hy : y = p
  · subst hy
    simp [PackedFamily.base]
  · by_cases hy' : y = p'
    · subst hy'
      simp [PackedFamily.base, hy, Ne.symm hy]
    · simp [PackedFamily.base, hy, hy', Ne.symm hy, Ne.symm hy']

/-- A constant affine row evaluates to its constant. -/
private theorem rowEval_affRow_zero (N : ℕ) (b : Bool) (val : ℕ → Bool) :
    rowEval N (affRow N 0 b) val = b := by
  have h0 : (0 : ℕ) = maskOf ∅ := by simp [maskOf]
  rw [h0, rowEval_affRow (by simp), Finset.sum_empty, add_zero]

/-- On a valid represented state, `terminalVal` over a sublist of the free parameters is a bit of
the base word. -/
private theorem terminalVal_eq_base {N E d : ℕ} {P : PackedState} {S : State n}
    {f : BooleanFunction n} (h : Rep N E P S) (hS : S.Valid f) {L : List ℕ}
    (hL : L.Sublist (pFreeParams N P)) (hLd : L.length ≤ d) (i : ℕ) (hi : i < 2 ^ d) (x : ℕ) :
    terminalVal S L ((allAssignments d).getD i []) x =
      ((pFstMasks P).2 ||| freeWord d i L 0).testBit x :=
  have hL' : L.Sublist ((S.params.sort (· ≤ ·)).filter fun x => !(isFstOfAnyPair S x)) :=
    h.pFreeParams_eq hS ▸ hL
  terminalVal_eq_testBit h hS ((nodup_freeParams S).sublist hL')
    (fun _ hy => (mem_freeParams.1 (hL'.subset hy)).2) hLd hi x

/-- The family when a gate is left (the output reads a gate): one pin for the minimal gate, two for
the gate of Case 5a, as in `Rep.candidateFamily_eq`. -/
private theorem candidateFamily_spec_gate {N E : ℕ} {P : PackedState} {S : State n}
    {f : BooleanFunction n} (h : Rep N E P S) (hS : S.Valid f) (hterm : chooseStep? S = none)
    (d : ℕ) {u : ℕ} (harg : S.out.arg = .node u) (hup : u ∉ S.params) (hne : S.gates.Nonempty) :
    ∃ σ F, candidateFamily d S = some σ ∧ pCandidateFamily N E d P = some F ∧
      ∀ i < 2 ^ d, ∀ y, (F.assign N d i).testBit y = σ ((allAssignments d).getD i []) y := by
  have hdiv : P.out / 2 = u + 2 := by
    have := Bool.toNat_le S.out.neg
    rw [h.out, litCode, harg, argCode]
    omega
  have hsub : ∀ t : ℕ, (((pFreeParams N P).filter fun x => decide (x ≠ t)).take d).Sublist
      (pFreeParams N P) := fun t => (List.take_sublist _ _).trans List.filter_sublist
  have htv := fun t => terminalVal_eq_base (d := d) h hS (hsub t) (List.length_take_le d _)
  -- one constant pin, and two constant pins
  have hpin1 : ∀ (t : ℕ) (b : Bool), ∀ i < 2 ^ d, ∀ y,
      (PackedFamily.assign ⟨((pFreeParams N P).filter fun x => decide (x ≠ t)).take d,
        (pFstMasks P).2, [(t, affRow N 0 b)]⟩ N d i).testBit y =
        if y = t then b else
          terminalVal S (((pFreeParams N P).filter fun x => decide (x ≠ t)).take d)
            ((allAssignments d).getD i []) y := fun t b i hi y => by
    rw [PackedFamily.testBit_assign_pin, rowEval_affRow_zero, htv t i hi]
  have hpin2 : ∀ (t p r : ℕ) (bp br : Bool), ∀ i < 2 ^ d, ∀ y,
      (PackedFamily.assign ⟨((pFreeParams N P).filter fun x => decide (x ≠ t)).take d,
        (pFstMasks P).2, [(p, affRow N 0 bp), (r, affRow N 0 br)]⟩ N d i).testBit y =
        if y = p then bp else if y = r then br else
          terminalVal S (((pFreeParams N P).filter fun x => decide (x ≠ t)).take d)
            ((allAssignments d).getD i []) y := fun t p r bp br i hi y => by
    rw [PackedFamily.testBit_assign_pins, rowEval_affRow_zero, rowEval_affRow_zero, htv t i hi]
  have hgz : (P.gates == 0) = false := by
    rw [h.gates, Bool.eq_false_iff, ne_eq, beq_iff_eq, maskOf_eq_zero_iff]
    exact hne.ne_empty
  have hcard : (S.gates.card == 0) = false := by
    simpa [Finset.card_eq_zero] using hne.ne_empty
  unfold candidateFamily pCandidateFamily
  simp only [← h.pFreeParams_eq hS, hdiv, show ¬ u + 2 < 2 by omega, ↓reduceIte,
    Nat.add_sub_cancel, h.params, testBit_maskOf, hup, decide_false, hgz, hcard, Bool.or_false,
    Bool.false_eq_true, harg]
  rcases hAOP : findAndOnPair S with _ | ⟨G, p⟩
  · -- the minimal gate
    obtain ⟨-, -, -, huG⟩ := terminal_gate hterm harg hup hAOP hne
    have hG : u ∈ S.gates := huG ▸ Finset.min'_mem _ hne
    have hpa : rowAndOnPair P (pPairMasks N E P).1 (rowOf (S.gate u)) = false := by
      have hb := List.findSome?_eq_none_iff.1 hAOP u ((Finset.mem_sort _).2 hG)
      simpa using (h.andOnPair_body u).symm.trans hb
    have hbit : P.gates.testBit u = true := by rw [h.gates, testBit_maskOf]; simpa using hG
    simp only [hbit, h.gateRow u hG, hpa, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hne,
      ↓reduceDIte, ← huG]
    simp only [rowOf, testBit_ttOf, Bool.decide_eq_true]
    obtain ⟨b, hl⟩ | ⟨x, hl⟩ : (∃ b, (S.gate u).left = .const b) ∨
        ∃ x, (S.gate u).left = .node x := by
      cases (S.gate u).left <;> simp
    · have hb2 : ¬ 2 ≤ b.toNat := by have := Bool.toNat_le b; omega
      simp only [hl, argCode, hb2, ↓reduceIte]
      exact ⟨_, _, rfl, rfl, hpin1 _ _⟩
    · simp only [hl, argCode, le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
      exact ⟨_, _, rfl, rfl, hpin1 _ _⟩
  · -- the Case 5a gate
    obtain rfl : u = G := terminal_andOnPair hterm harg hup hAOP
    obtain ⟨G', hG', hb⟩ := List.exists_of_findSome?_eq_some hAOP
    have hbody := (h.andOnPair_body G').symm.trans hb
    have hrow : rowAndOnPair P (pPairMasks N E P).1 (rowOf (S.gate G')) = true := by
      by_contra hc
      rw [ite_eq_right hc] at hbody
      exact absurd hbody (by simp)
    rw [ite_eq_left hrow] at hbody
    obtain ⟨rfl, hp'⟩ := Prod.mk.inj (Option.some.inj hbody)
    have hG : G' ∈ S.gates := (Finset.mem_sort _).1 hG'
    have hbit : P.gates.testBit G' = true := by rw [h.gates, testBit_maskOf]; simpa using hG
    obtain ⟨-, -, ⟨pr₀, hpr₀, hc₀⟩, -⟩ := findAndOnPair_eq_some hAOP
    simp only [hbit, h.gateRow G' hG, hrow, Bool.and_self, ↓reduceIte, hp', h.pFindPair_eq,
      rowFixArg_rowOf]
    rcases hpr : findPair S p with _ | pr
    · -- a paired parameter of a valid state has its pair found
      have hsome := findPair_isSome hS hpr₀ hc₀
      rw [hpr] at hsome
      exact absurd hsome (by simp)
    · exact ⟨_, _, rfl, rfl, hpin2 _ _ _ _ _⟩

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

/-- **The packed family.** On a valid terminal represented state, `candidateFamily` and
`pCandidateFamily` are both defined, and every bit of the assignment word at index `i < 2 ^ d` is
the parameter value of `candidateFamily` at the assignment of index `i` of `allAssignments d`. -/
theorem candidateFamily_eq (h : Rep N E P S) (hS : S.Valid f) (hterm : chooseStep? S = none)
    (d : ℕ) :
    ∃ σ F, candidateFamily d S = some σ ∧ pCandidateFamily N E d P = some F ∧
      ∀ i < 2 ^ d, ∀ y, (F.assign N d i).testBit y = σ ((allAssignments d).getD i []) y := by
  have hdiv : P.out / 2 = argCode S.out.arg := by
    have := Bool.toNat_le S.out.neg
    rw [h.out, litCode]
    omega
  have hneg : decide (P.out % 2 = 1) = S.out.neg := by
    rw [h.out, litCode]
    cases S.out.neg <;> simp [Nat.add_mod]
  have hsub : ∀ t : ℕ, (((pFreeParams N P).filter fun x => decide (x ≠ t)).take d).Sublist
      (pFreeParams N P) := fun t => (List.take_sublist _ _).trans List.filter_sublist
  -- no pin
  have hpin0 : ∀ i < 2 ^ d, ∀ y,
      (PackedFamily.assign ⟨(pFreeParams N P).take d, (pFstMasks P).2, []⟩ N d i).testBit y =
        terminalVal S ((pFreeParams N P).take d) ((allAssignments d).getD i []) y :=
    fun i hi y => by
      rw [PackedFamily.testBit_assign]
      exact (terminalVal_eq_base h hS (List.take_sublist _ _) (List.length_take_le d _) i hi y).symm
  rcases harg : S.out.arg with b | u
  · -- the output is a constant
    have hc : P.out / 2 < 2 := by
      have := Bool.toNat_le b
      rw [hdiv, harg, argCode]
      omega
    unfold candidateFamily pCandidateFamily
    simp only [← h.pFreeParams_eq hS, harg]
    exact ⟨_, ⟨(pFreeParams N P).take d, (pFstMasks P).2, []⟩, rfl,
      by simp only [hc, ↓reduceIte], hpin0⟩
  by_cases hgate : u ∉ S.params ∧ S.gates.Nonempty
  · exact candidateFamily_spec_gate h hS hterm d harg hgate.1 hgate.2
  -- the output is a parameter, or an auxiliary variable over no gates
  have hc : ¬ P.out / 2 < 2 := by rw [hdiv, harg, argCode]; omega
  have hu : P.out / 2 - 2 = u := by rw [hdiv, harg, argCode]; omega
  have hgz : (P.gates == 0) = (S.gates.card == 0) := by
    rw [h.gates, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Finset.card_eq_zero, maskOf_eq_zero_iff]
  have hB : (decide (u ∈ S.params) || S.gates.card == 0) = true := by
    by_cases hup : u ∈ S.params
    · simp [hup]
    · simp [Finset.not_nonempty_iff_eq_empty.1 fun hn => hgate ⟨hup, hn⟩]
  unfold candidateFamily pCandidateFamily
  simp only [← h.pFreeParams_eq hS, harg, hc, ↓reduceIte, hu, h.params, testBit_maskOf, hgz, hB]
  obtain ⟨c, T, hT, hrepS, hrepP⟩ : ∃ (c : Bool) (T : Finset ℕ), (∀ j ∈ T, j ∈ S.params) ∧
      (if decide (u ∈ S.params) = true then (false, ({u} : Finset ℕ)) else findAffineRep S u) =
        (c, T) ∧
      (if decide (u ∈ S.params) = true then (false, 2 ^ u) else pFindAffineRep N E u P) =
        (c, maskOf T) := by
    by_cases hup : u ∈ S.params
    · exact ⟨false, {u}, by simpa using hup, by simp [hup], by simp [hup, maskOf]⟩
    · have hg : S.gates = ∅ := by simpa [hup] using hB
      have hu_aux : u ∈ S.aux := by simpa [live, hup, hg] using hS.wf.out_live u harg
      exact ⟨(findAffineRep S u).1, (findAffineRep S u).2,
        (findAffineRep_spec hS.wf hu_aux).1, by simp [hup],
        by simp [hup, h.pFindAffineRep_eq (h.bounded hS) hS.wf hu_aux]⟩
  simp only [hrepS, hrepP, testBit_maskOf]
  rcases hpiv : (pFreeParams N P).find? (fun v => decide (v ∈ T)) with _ | pivot
  · exact ⟨_, _, rfl, rfl, hpin0⟩
  · have hpT : pivot ∈ T := by simpa using List.find?_some hpiv
    have hTe : ∀ j ∈ T.erase pivot, j < N := fun j hj =>
      h.lt_of_mem_params (hT j (Finset.mem_of_mem_erase hj))
    have htv := terminalVal_eq_base (d := d) h hS (hsub pivot) (List.length_take_le d _)
    refine ⟨_, _, rfl, rfl, fun i hi y => ?_⟩
    rw [PackedFamily.testBit_assign_pin]
    split_ifs with hy
    · subst hy
      simp only [hneg, ← maskOf_erase]
      rw [rowEval_affRow hTe, foldl_xor_eq_sum, Finset.filter_ne']
      simp only [← htv i hi]
      rfl
    · exact (htv i hi y).symm

/-- On a valid terminal represented state the packed family is defined: the `none` branch of
`pCandidateFamily` mirrors `candidateFamily` and is not taken there. -/
theorem pCandidateFamily_isSome (h : Rep N E P S) (hS : S.Valid f)
    (hterm : chooseStep? S = none) (d : ℕ) : (pCandidateFamily N E d P).isSome := by
  obtain ⟨σ, F, -, h₂, -⟩ := h.candidateFamily_eq hS hterm d
  rw [h₂]
  rfl

/-- **Packed candidates.** On a valid terminal represented state, the words of the candidate
points `candidates d S` are, in order, the point words of the `2 ^ d` assignment words of the
packed family. The `none` branch mirrors `candidateFamily`; it is not taken on such a state
(`pCandidateFamily_isSome`). -/
theorem candidates_eq (h : Rep N E P S) (hS : S.Valid f) (hterm : chooseStep? S = none) (d : ℕ) :
    (candidates d S).map pointWord =
      match pCandidateFamily N E d P with
      | some F => (List.range (2 ^ d)).map fun i => pCandidateWord N P (F.assign N d i)
      | none => [] := by
  obtain ⟨σ, F, h₁, h₂, hF⟩ := h.candidateFamily_eq hS hterm d
  simp only [candidates, h₁, h₂, List.map_map]
  apply List.ext_getElem
  · simp [length_allAssignments]
  · intro i h1 h2
    have hi : i < 2 ^ d := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    refine h.pointWord_candidatePoint hS fun y _ => ?_
    rw [hF i hi y, List.getD_eq_getElem _ _ (by simpa [length_allAssignments] using hi)]

end Rep

/-! ### The family as words

A search program keeps the family in six words (`FamilyWords`) and computes the assignment word of
an index with shifts and bitwise operations only: one scan of the names for the free parameters
(`freeScan`), one parity per pin (`parityWord`, `pinWord`). -/

/-- One step of the scan of the free parameters, at the name `x`: `s.1` is the word so far and
`s.2` holds the index bits not read yet, the next one at position `d - 1`. A free parameter takes
the next bit. -/
@[expose] def freeStep (d free : ℕ) (s : ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  if free.testBit x then (s.1 ||| (if s.2.testBit (d - 1) then 2 ^ x else 0), 2 * s.2 % 2 ^ d)
  else s

/-- The word of the first `d` names below `N` of the mask `free`, in increasing order, at the
index `i`: for `i < 2 ^ d`, the `j`-th of them is set iff bit `d - 1 - j` of `i` is
(`freeScan_eq`). -/
@[expose] def freeScan (N d free i : ℕ) : ℕ :=
  ((List.range N).foldl (freeStep d free) (0, i)).1

private theorem foldl_freeStep (d free i : ℕ) (l : List ℕ) (wd j : ℕ) :
    (l.foldl (freeStep d free) (wd, i * 2 ^ j % 2 ^ d)).1 =
      wd ||| freeWord d i ((l.filter fun x => free.testBit x).take (d - j)) j := by
  induction l generalizing wd j with
  | nil => simp [freeWord]
  | cons x l ih =>
    rw [List.foldl_cons]
    by_cases hx : free.testBit x = true
    · have hstep : freeStep d free (wd, i * 2 ^ j % 2 ^ d) x =
          (wd ||| (if (i * 2 ^ j % 2 ^ d).testBit (d - 1) then 2 ^ x else 0),
            i * 2 ^ (j + 1) % 2 ^ d) := by
        rw [freeStep, ite_eq_left hx, Nat.mul_mod_mod, pow_succ]
        congr 2
        ring
      rw [hstep, ih, List.filter_cons_of_pos hx]
      by_cases hjd : j < d
      · have hbit : (i * 2 ^ j % 2 ^ d).testBit (d - 1) = i.testBit (d - 1 - j) := by
          rw [Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]
          simp [show d - 1 < d by omega, show j ≤ d - 1 by omega]
        rw [hbit, show d - j = (d - (j + 1)) + 1 by omega, List.take_succ_cons, freeWord,
          Nat.or_assoc]
      · have hz : i * 2 ^ j % 2 ^ d = 0 :=
          Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) i)
        simp [hz, show d - j = 0 by omega, show d - (j + 1) = 0 by omega, freeWord]
    · have hstep : freeStep d free (wd, i * 2 ^ j % 2 ^ d) x = (wd, i * 2 ^ j % 2 ^ d) := by
        rw [freeStep, ite_eq_right hx]
      rw [hstep, ih, List.filter_cons_of_neg hx]

/-- **The scan of the free parameters.** For an index `i < 2 ^ d`, `freeScan` is `freeWord` on the
first `d` names below `N` of the mask. -/
theorem freeScan_eq {d i : ℕ} (hi : i < 2 ^ d) (N free : ℕ) :
    freeScan N d free i =
      freeWord d i (((List.range N).filter fun x => free.testBit x).take d) 0 := by
  have h := foldl_freeStep d free i (List.range N) 0 0
  rwa [pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hi, Nat.zero_or, Nat.sub_zero] at h

/-- Each step of the scan keeps the index bits below `2 ^ d`. -/
theorem freeStep_snd_lt {d free : ℕ} {s : ℕ × ℕ} (hs : s.2 < 2 ^ d) (x : ℕ) :
    (freeStep d free s x).2 < 2 ^ d := by
  unfold freeStep
  by_cases hx : free.testBit x = true
  · rw [ite_eq_left hx]
    exact Nat.mod_lt _ (Nat.two_pow_pos d)
  · rw [ite_eq_right hx]
    exact hs

/-- The parity of the low `K` bits of `x`, as `0` or `1`: bit `0` of the exclusive or of the
shifts `x >>> j` for `j < K`. -/
@[expose] def parityWord (K x : ℕ) : ℕ :=
  (List.range K).foldl (fun a j => a ^^^ (x >>> j)) 0 &&& 1

/-- The low bit of a word, as `0` or `1`. -/
theorem and_one_eq_toNat (a : ℕ) : a &&& 1 = (a.testBit 0).toNat := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

private theorem testBit_zero_foldl_xor (x K : ℕ) :
    ((List.range K).foldl (fun a j => a ^^^ (x >>> j)) 0).testBit 0 =
      ∑ j ∈ range K, x.testBit j := by
  induction K with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty,
      Nat.zero_testBit]
    rfl
  | succ K ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.testBit_xor, ih,
      Finset.sum_range_succ, Nat.testBit_shiftRight, Nat.add_zero]
    rfl

/-- **Rows by parity.** The value of the affine row `r` at the bits of `σ` is the parity of the
low `N + 1` bits of `r &&& (σ ||| 2 ^ N)`. -/
theorem parityWord_row (N r σ : ℕ) :
    parityWord (N + 1) (r &&& (σ ||| 2 ^ N)) = (rowEval N r σ.testBit).toNat := by
  have hlast : (r &&& (σ ||| 2 ^ N)).testBit N = r.testBit N := by
    simp [Nat.testBit_and, Nat.testBit_or]
  have hsum : ∑ j ∈ range N, (r &&& (σ ||| 2 ^ N)).testBit j =
      ∑ j ∈ (range N).filter fun j => r.testBit j, σ.testBit j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : N ≠ j := (Finset.mem_range.1 hj).ne'
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false hj',
      Bool.or_false]
    cases r.testBit j <;> rfl
  rw [parityWord, and_one_eq_toNat, testBit_zero_foldl_xor, Finset.sum_range_succ, hlast, hsum,
    rowEval, add_comm]

/-- A parity is `0` or `1`. -/
theorem parityWord_le (K x : ℕ) : parityWord K x ≤ 1 :=
  Nat.and_le_right

/-- Set the name of the one-bit mask `pin` in `w` to the value of the row `row` at the bits of
`base`; the mask `0` changes nothing. -/
@[expose] def pinWord (N base w pin row : ℕ) : ℕ :=
  andNot w pin ||| parityWord (N + 1) (row &&& (base ||| 2 ^ N)) * pin

/-- No pin. -/
theorem pinWord_zero (N base w row : ℕ) : pinWord N base w 0 row = w := by
  simp [pinWord, andNot]

/-- A pin of the name `y`. -/
theorem pinWord_two_pow (N base w y row : ℕ) :
    pinWord N base w (2 ^ y) row = setBitTo w y (rowEval N row base.testBit) := by
  rw [pinWord, parityWord_row]
  apply Nat.eq_of_testBit_eq
  intro z
  rw [testBit_setBitTo, Nat.testBit_or, testBit_andNot, Nat.testBit_two_pow]
  cases rowEval N row base.testBit <;> by_cases hyz : y = z <;>
    simp [hyz]

/-- The packed family as six words: the mask of the names whose first `d`, in increasing order,
read the index; the bias mask; and two pins, each the one-bit mask of its name (`0` for no pin)
and its row. The first pin takes precedence. -/
structure FamilyWords where
  /-- The mask of the free parameters that read the index. -/
  free : ℕ
  /-- The mask of the first members of pairs with bias `true`. -/
  fixed : ℕ
  /-- The one-bit mask of the first pinned name, or `0`. -/
  pin₁ : ℕ
  /-- The row of the first pin. -/
  row₁ : ℕ
  /-- The one-bit mask of the second pinned name, or `0`. -/
  pin₂ : ℕ
  /-- The row of the second pin. -/
  row₂ : ℕ
  deriving DecidableEq, Repr

/-- The word of the free and the paired parameters at index `i`. -/
@[expose] def FamilyWords.base (W : FamilyWords) (N d i : ℕ) : ℕ :=
  W.fixed ||| freeScan N d W.free i

/-- The word of the parameter values at index `i`. -/
@[expose] def FamilyWords.assign (W : FamilyWords) (N d i : ℕ) : ℕ :=
  pinWord N (W.base N d i) (pinWord N (W.base N d i) (W.base N d i) W.pin₂ W.row₂) W.pin₁ W.row₁

/-- `pCandidateFamily` as words: the same cases, with the free parameters as a mask and the pins
as one-bit masks. It does not depend on `d`. It agrees with `pCandidateFamily` when that is
defined (`assign_pFamilyWords`); where `pCandidateFamily` is `none` (no pair of the paired
argument of the Case 5a gate) it has no pin. -/
@[expose] def pFamilyWords (N E : ℕ) (P : PackedState) : FamilyWords :=
  let free := andNot P.params (pFstMasks P).1
  let fixed := (pFstMasks P).2
  if P.out / 2 < 2 then ⟨free, fixed, 0, 0, 0, 0⟩
  else
    let u := P.out / 2 - 2
    if (P.params.testBit u || P.gates == 0) = true then
      let rep : Bool × ℕ := if P.params.testBit u = true then (false, 2 ^ u)
        else pFindAffineRep N E u P
      let pm := match lowBit? N (free &&& rep.2) with
        | some pivot => 2 ^ pivot
        | none => 0
      ⟨andNot free pm, fixed, pm, affRow N (andNot rep.2 pm) (rep.1 ^^ decide (P.out % 2 = 1)),
        0, 0⟩
    else
      let r := P.gateRows.getD u ⟨0, 0, 0⟩
      let paired := (pPairMasks N E P).1
      if (P.gates.testBit u && rowAndOnPair P paired r) = true then
        let p := if paired.testBit (r.left - 2) = true then r.left - 2 else r.right - 2
        match pFindPair N p P with
        | some pr =>
          ⟨andNot free (2 ^ pr.snd), fixed, 2 ^ p, affRow N 0 (rowFixArg r p).1,
            2 ^ pr.partner p, affRow N 0 (pr.partnerBias p)⟩
        | none => ⟨free, fixed, 0, 0, 0, 0⟩
      else
        let t₁ := if 2 ≤ r.left then r.left - 2 else 0
        ⟨andNot free (2 ^ t₁), fixed, 2 ^ t₁,
          affRow N 0 (r.tt.testBit (idx true false) == r.tt.testBit (idx true true)), 0, 0⟩

private theorem pFreeParams_eq_filter (N : ℕ) (P : PackedState) :
    pFreeParams N P =
      (List.range N).filter fun x => (andNot P.params (pFstMasks P).1).testBit x :=
  List.filter_congr fun x _ => (testBit_andNot _ _ x).symm

private theorem filter_ne_pFreeParams (N : ℕ) (P : PackedState) (t : ℕ) :
    ((pFreeParams N P).filter fun x => decide (x ≠ t)) =
      (List.range N).filter fun x =>
        (andNot (andNot P.params (pFstMasks P).1) (2 ^ t)).testBit x := by
  rw [pFreeParams_eq_filter, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  rw [testBit_andNot _ (2 ^ t), Nat.testBit_two_pow]
  by_cases hx : x = t
  · simp [hx]
  · simp [hx, Ne.symm hx]

private theorem assign_words {N d i : ℕ} (hi : i < 2 ^ d) (fm fixed : ℕ) :
    (∀ row row', FamilyWords.assign ⟨fm, fixed, 0, row, 0, row'⟩ N d i =
      PackedFamily.assign
        ⟨((List.range N).filter fun x => fm.testBit x).take d, fixed, []⟩ N d i) ∧
    (∀ y row row', FamilyWords.assign ⟨fm, fixed, 2 ^ y, row, 0, row'⟩ N d i =
      PackedFamily.assign
        ⟨((List.range N).filter fun x => fm.testBit x).take d, fixed, [(y, row)]⟩ N d i) ∧
    ∀ y row y' row', FamilyWords.assign ⟨fm, fixed, 2 ^ y, row, 2 ^ y', row'⟩ N d i =
      PackedFamily.assign
        ⟨((List.range N).filter fun x => fm.testBit x).take d, fixed,
          [(y, row), (y', row')]⟩ N d i := by
  simp only [FamilyWords.assign, FamilyWords.base, PackedFamily.assign, PackedFamily.base,
    List.foldr_cons, List.foldr_nil, pinWord_zero, pinWord_two_pow, freeScan_eq hi, and_self,
    implies_true]

/-- **The family as words.** When the packed family is defined, its assignment word at every
index `i < 2 ^ d` is the assignment word of `pFamilyWords`. -/
theorem assign_pFamilyWords {N E d : ℕ} {P : PackedState} {F : PackedFamily}
    (hF : pCandidateFamily N E d P = some F) {i : ℕ} (hi : i < 2 ^ d) :
    (pFamilyWords N E P).assign N d i = F.assign N d i := by
  have hw := fun fm fixed => assign_words (N := N) hi fm fixed
  unfold pCandidateFamily at hF
  unfold pFamilyWords
  simp only at hF ⊢
  by_cases hc : P.out / 2 < 2
  · simp only [hc, ↓reduceIte] at hF ⊢
    obtain rfl := Option.some.inj hF
    rw [(hw _ _).1, ← pFreeParams_eq_filter]
  simp only [hc, ↓reduceIte] at hF ⊢
  by_cases hB : (P.params.testBit (P.out / 2 - 2) || P.gates == 0) = true
  · simp only [hB, ↓reduceIte] at hF ⊢
    generalize (if P.params.testBit (P.out / 2 - 2) = true then (false, 2 ^ (P.out / 2 - 2))
      else pFindAffineRep N E (P.out / 2 - 2) P) = rep at hF ⊢
    have hfind : ((pFreeParams N P).find? fun v => rep.2.testBit v) =
        lowBit? N (andNot P.params (pFstMasks P).1 &&& rep.2) := by
      rw [pFreeParams_eq_filter, List.find?_filter, lowBit?]
      exact List.find?_congr rfl fun x _ => (Nat.testBit_and _ _ x).symm
    rw [hfind] at hF
    rcases hpiv : lowBit? N (andNot P.params (pFstMasks P).1 &&& rep.2) with _ | pivot
    · simp only [hpiv] at hF ⊢
      obtain rfl := Option.some.inj hF
      have h0 : ∀ m : ℕ, andNot m 0 = m := fun m => by simp [andNot]
      rw [h0, (hw _ _).1, ← pFreeParams_eq_filter]
    · simp only [hpiv] at hF ⊢
      obtain rfl := Option.some.inj hF
      rw [(hw _ _).2.1, ← filter_ne_pFreeParams]
      rfl
  simp only [hB, Bool.false_eq_true, ↓reduceIte] at hF ⊢
  by_cases hrow : (P.gates.testBit (P.out / 2 - 2) && rowAndOnPair P (pPairMasks N E P).1
      (P.gateRows.getD (P.out / 2 - 2) ⟨0, 0, 0⟩)) = true
  · simp only [hrow, ↓reduceIte] at hF ⊢
    generalize pFindPair N _ P = o at hF ⊢
    rcases o with _ | pr
    · exact absurd hF (by simp)
    · obtain rfl := Option.some.inj hF
      simp only
      rw [(hw _ _).2.2, ← filter_ne_pFreeParams]
  · simp only [hrow, Bool.false_eq_true, ↓reduceIte] at hF ⊢
    obtain rfl := Option.some.inj hF
    rw [(hw _ _).2.1, ← filter_ne_pFreeParams]

end Cslib.Algorithms.WordRAM.Refuter4n
