/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Windowed
public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Reverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedInit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedParts
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.SizePow
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Textbook time–space speedup via windowed block simulation

Upgrades `Cslib.Complexity.TISP_subset_SigmaTwoTIME` from `O(√t · (s + n log² n + log² t))` to the
Kannan / Arora–Barak / Fortnow–Lipton–van Melkebeek–Viglas speedup step
`TISP(t, s) ⊆ Σ₂TIME(n + s + √(t · (s + log n)) · log t)` by replacing step-by-step configuration
copying (`Universal.lookRun`) with the `O(B log B)` divide-and-conquer windowed block simulation
(`Universal.Windowed.sim`, `Universal.computableInO_sim_of_init`).

For a fixed machine `M` running in time `T` and space `S` on an input `x` of length `n`, cutting
the run into `m` blocks of `B` steps (`T ≤ m * B`) yields:
* existential certificates of total length `O(m · (S + log n + 1) + log B)` (holding `m`
  configurations of `M`, each covered by the `≤ S` visited work cells via
  `Universal.Windowed.sim_block_covered`), and
* universal single-block verification in time `O(n + S + (B + 1) · (log B + 1))` (extracting the
  radius-`B` input window in a single linear pass over the forward and reversed coded input,
  running `Windowed.sim d B` in `O(B log B)`, and pasting the work windows back in `O(S + B)`).

Balancing `m = ⌊√((T + 1) / (S + log n + 2))⌋ + 1` and `B = ⌈T / m⌉` gives
`TISP(t, s) ⊆ Σ₂TIME(n + s + (√((t + 1) · (s + log n + 2)) + 1) · (log t + 1))`
(`Cslib.Complexity.TISP_subset_SigmaTwoTIME_windowed`).

## Main definitions

* `Cslib.Complexity.eCfgOut`: encoding of configurations with emitted output
  (`encProd eCfg (encList encUnary)`).
* `Cslib.Complexity.winBlockStep`: one windowed block step of `ofBits bw` steps, parametric over
  an arbitrary radius-`B` coded input-window builder `buildWin`.
* `Cslib.Complexity.winBlockMaxVal`: maximum symbol value on the initialized window of
  `winBlockStep`, appearing in the `O(B log B)` runtime certificate.

## Reusable kit

* `Cslib.Complexity.winBlockStep_inO`, `.winBlockGoal_inO`, `.winBlockStep_iterate_output`,
  `.winBlockStep_iterate_honest`: reusable runtime, soundness, and honest space/symbol bounds for
  iterated windowed block steps over an arbitrary input-window builder.

## Main results

* `Cslib.Complexity.TISP_subset_SigmaTwoTIME_of_split`: arbitrary `(m, B)` block-split speedup.
* `Cslib.Complexity.TISP_subset_SigmaTwoTIME_windowed`: balanced `√(t · (s + log n)) · log t`
  speedup.
* `Cslib.Complexity.TISP_subset_SigmaTwoTIME_windowed_rpow`: rational-exponent wrapper for
  `t₀ m ^ D ≤ C₀ · (m + 1) ^ E`, `s₀ m ^ D ≤ C₀ · (m + 1) ^ F`, and
  `(n + 1) ^ P ≤ C₁ · (τ n + 1) ^ Q`.
* `Cslib.Complexity.TISP_pow_twelve_subset_SigmaTwoTIME`: `TISP(n¹², n²) ⊆ Σ₂TIME(n⁸)`, the
  Arora–Barak instance.

## References

* [R. Kannan, *Towards Separating Nondeterminism from Determinism*][Kannan1984]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], §5.4
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas, *Time-Space Lower Bounds for
  Satisfiability*][FortnowLiptonVanMelkebeekViglas2005], Lemma 3.1
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open _root_.Turing.MultiTapeTM.Universal.Windowed

/-! ### Elementary numeric helpers -/

private lemma sq_two_add_le (a b : ℕ) : (2 * a + b) ^ 2 ≤ 8 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg ((2 * a : ℤ) - b)]

private lemma sq_add_le_four (a b : ℕ) : (a + b) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 := by
  nlinarith [sq_nonneg ((a : ℤ) - b)]

/-! ### Precomputed forward/reversed coded input and radius-`B` input window -/

/-- Forward coded input (`some 0 :: coded x`), reversed coded input (`(some 0 :: coded x).reverse`),
and its length `x.length + 1`. -/
private structure WinIn where
  fwd : List (Option ℕ)
  rev : List (Option ℕ)
  len : ℕ

private enc_structure encWinIn : WinIn where
  fwd : (encList eSym), rev : (encList eSym), len : encNat

private def mkWinIn (x : List Bool) : WinIn :=
  let fwd := some 0 :: x.map fun b => some (eBit b + 1)
  let rev := (x.reverse.map fun b => some (eBit b + 1)) ++ [some 0]
  ⟨fwd, rev, x.length + 1⟩

private lemma mkWinIn_rev_eq (x : List Bool) :
    (mkWinIn x).rev = (mkWinIn x).fwd.reverse := by
  simp [mkWinIn, List.map_reverse]

private lemma length_encList_codeBits (x : List Bool) :
    (encList eSym (x.map fun b => some (eBit b + 1))).length ≤ 9 * x.length := by
  induction x with
  | nil => simp
  | cons b x ih =>
    have hb : (delimit (eSym (some (eBit b + 1)))).length ≤ 9 := by cases b <;> decide
    simp only [List.map_cons, encList_cons, List.length_append, List.length_cons]
    omega

private lemma length_encWinIn_mkWinIn (x : List Bool) :
    (encWinIn (mkWinIn x)).length ≤ 100 * (x.length + 1) := by
  have h1 := length_encList_codeBits x
  have h2 := length_encList_codeBits x.reverse
  rw [List.length_reverse] at h2
  have h3 : (encNat (x.length + 1)).length ≤ x.length + 1 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_self (x.length + 1)
  have h0 : (delimit (eSym (some 0))).length ≤ 5 := by decide
  simp only [encWinIn_apply, encWinInFields, mkWinIn, length_encProd, encList_cons,
    encList_append, encList_nil, List.length_append, List.length_nil] at h1 h2 ⊢
  omega

private lemma mkWinIn_inO :
    ComputableInO mkWinIn encBits encWinIn (fun x => x.length) (fun x => x.length) := by
  have hrev : ComputableInO List.reverse encBits encBits (fun x => x.length) (fun x => x.length) :=
    ComputableInO.of_bounds (computableInTimeAndSpace_reverse fun _ => rfl) 4
      (fun x => by simp only [encBits_apply]; omega) (fun _ => Nat.zero_le _)
      (fun x => by simp only [encBits_apply, List.length_reverse]; omega)
  have hfwd : ComputableInO (fun x : List Bool => some 0 :: x.map fun b => some (eBit b + 1))
      encBits (encList eSym) (fun x => x.length) (fun x => x.length) := by
    have h := (ComputableInO.const (encIn := encBits) (encMid := encList eSym) [some 0]).listAppend'
      codeBits_inO
    refine (h.of_enc_eq fun _ => rfl).mono 4 (fun x => ?_) (fun x => ?_) <;>
      · simp only [encBits_apply]; omega
  have hrevC : ComputableInO
      (fun x : List Bool => (x.reverse.map fun b => some (eBit b + 1)) ++ [some 0])
      encBits (encList eSym) (fun x => x.length) (fun x => x.length) := by
    have h := (codeBits_inO.comp_linear hrev).listAppend'
      (ComputableInO.const (encIn := encBits) (encMid := encList eSym) [some 0])
    refine h.mono 4 (fun x => ?_) (fun x => ?_) <;>
      · simp only [encBits_apply]; omega
  have hlen : ComputableInO (fun x : List Bool => x.length + 1) encBits encNat
      (fun x => x.length) (fun x => x.length) := by
    have h := (ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear
      ComputableInO.lengthNat
    refine h.mono 4 (fun x => ?_) (fun x => ?_) <;> omega
  exact (encWinIn_mk_inO hfwd hrevC hlen).mono 8 (fun _ => by omega) (fun _ => by omega)

/-- Extract the radius-`B` input window around `pos` from `w : WinIn`, clamping `pos` to `w.len`
and taking at most `B` left cells so `cells ≤ 2 * B + 1` holds on arbitrary inputs. -/
private def buildInWin (w : WinIn) (pos B : ℕ) : Tape :=
  let p := if pos ≤ w.len then pos else w.len
  ⟨0, ((w.rev.drop (w.len - p)).take B ++ List.replicate (B - p) none).take B,
    (w.fwd.drop p).take (B + 1)⟩

private lemma getElem?_mkWinIn_fwd (x : List Bool) (j : ℕ) :
    (mkWinIn x).fwd[j]? = inCell (x.map eBit) j := by
  rcases j with _ | j
  · simp [mkWinIn, inCell]
  · simp only [mkWinIn, List.getElem?_cons_succ, List.getElem?_map, inCell,
      show ((j + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte,
      show (((j + 1 : ℕ) : ℤ) - 1).toNat = j by omega]
    cases x[j]? <;> simp

private lemma buildInWin_spec (x : List Bool) {pos : ℕ} (hpos : pos ≤ x.length + 1) (B : ℕ) :
    let t := buildInWin (mkWinIn x) pos B
    t.left.length = B ∧
    t.head = 0 ∧
    cells t ≤ 2 * B + 1 ∧
    (∀ o ∈ t.left ++ t.right, o.getD 0 ≤ 2) ∧
    ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B → cellAt t i = inCell (x.map eBit) (pos + i) := by
  dsimp only
  have hlen1 : (mkWinIn x).fwd.length = x.length + 1 := by simp [mkWinIn]
  have hlen2 : (mkWinIn x).rev.length = x.length + 1 := by simp [mkWinIn]
  have hlen3 : (mkWinIn x).len = x.length + 1 := rfl
  have hp : (if pos ≤ x.length + 1 then pos else x.length + 1) = pos := ite_eq_left hpos
  have hleft_len_raw :
      (((mkWinIn x).rev.drop (x.length + 1 - pos)).take B ++
        List.replicate (B - pos) (none : Option ℕ)).length = B := by
    simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate, hlen2]
    omega
  have hleft_eq : (buildInWin (mkWinIn x) pos B).left =
      ((mkWinIn x).rev.drop (x.length + 1 - pos)).take B ++ List.replicate (B - pos) none := by
    simp only [buildInWin, hlen3, hp]
    exact List.take_of_length_le hleft_len_raw.le
  have hLlen : (buildInWin (mkWinIn x) pos B).left.length = B := by
    rw [hleft_eq]; exact hleft_len_raw
  have hRlen : (buildInWin (mkWinIn x) pos B).right.length ≤ B + 1 := by
    simp only [buildInWin, hlen3, hp, List.length_take]; exact Nat.min_le_left _ _
  have hval_fwd : ∀ o ∈ (mkWinIn x).fwd, o.getD 0 ≤ 2 := by
    intro o ho
    simp only [mkWinIn, List.mem_cons, List.mem_map] at ho
    rcases ho with rfl | ⟨b, -, rfl⟩
    · decide
    · cases b <;> decide
  refine ⟨hLlen, rfl, by simp only [cells]; omega, ?_, ?_⟩
  · intro o ho
    rw [List.mem_append, hleft_eq] at ho
    simp only [buildInWin, hlen3, hp, List.mem_append] at ho
    rcases ho with (ho | ho) | ho
    · have hmem := List.mem_of_mem_drop (List.mem_of_mem_take ho)
      rw [mkWinIn_rev_eq, List.mem_reverse] at hmem
      exact hval_fwd o hmem
    · obtain rfl := List.eq_of_mem_replicate ho; decide
    · exact hval_fwd o (List.mem_of_mem_drop (List.mem_of_mem_take ho))
  · intro i hlo hhi
    by_cases hi : 0 ≤ i
    · simp only [cellAt, ite_eq_left hi, buildInWin, hlen3, hp]
      have hj : i.toNat < B + 1 := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop,
        getElem?_mkWinIn_fwd]
      have hcast : ((pos + i.toNat : ℕ) : ℤ) = (pos : ℤ) + i := by omega
      rw [hcast]
      cases inCell (x.map eBit) ((pos : ℤ) + i) <;> rfl
    · simp only [cellAt, ite_eq_right hi, hleft_eq]
      set k := (-i - 1).toNat with hk_def
      have hkB : k < B := by omega
      rw [List.getD_eq_getElem?_getD]
      by_cases hkp : k < pos
      · have hlt : k < (((mkWinIn x).rev.drop (x.length + 1 - pos)).take B).length := by
          simp only [List.length_take, List.length_drop, hlen2]; omega
        rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt hkB, List.getElem?_drop,
          mkWinIn_rev_eq, List.getElem?_reverse (by omega)]
        have heq : (mkWinIn x).fwd.length - 1 - (x.length + 1 - pos + k) = pos - 1 - k := by
          omega
        rw [heq, getElem?_mkWinIn_fwd]
        have hcast : ((pos - 1 - k : ℕ) : ℤ) = (pos : ℤ) + i := by omega
        rw [hcast]
        cases inCell (x.map eBit) ((pos : ℤ) + i) <;> rfl
      · have hge : (((mkWinIn x).rev.drop (x.length + 1 - pos)).take B).length ≤ k := by
          simp only [List.length_take, List.length_drop, hlen2]; omega
        rw [List.getElem?_append_right hge]
        have hneg : (pos : ℤ) + i < 0 := by omega
        simp only [inCell, show (pos : ℤ) + i ≠ 0 by omega, ↓reduceIte,
          show ¬(0 : ℤ) < pos + i by omega]
        cases hget : (List.replicate (B - pos) (none : Option ℕ))[k - _]? with
        | none => rfl
        | some o =>
          have := List.eq_of_mem_replicate (List.mem_of_getElem? hget)
          simp [this]

private lemma buildInWin_cells (w : WinIn) (pos B : ℕ) :
    (buildInWin w pos B).head = 0 ∧
    (buildInWin w pos B).left.length + (buildInWin w pos B).right.length ≤ 2 * B + 1 := by
  refine ⟨rfl, ?_⟩
  simp only [buildInWin, List.length_take]
  omega

private lemma buildInWin_inO :
    ComputableInO (fun q : WinIn × ℕ × ℕ => buildInWin q.1 q.2.1 q.2.2)
      (encProd encWinIn (encProd encNat encNat)) eTape
      (fun q => (encProd encWinIn (encProd encNat encNat) q).length +
        ((encNat q.2.1).length + 1) ^ 2 + q.1.len + q.2.2)
      (fun q => (encProd encWinIn (encProd encNat encNat) q).length +
        ((encNat q.2.1).length + 1) ^ 2 + q.1.len + q.2.2) := by
  let eQ := encProd encWinIn (encProd encNat encNat)
  have hw := ComputableInO.fst encWinIn (encProd encNat encNat)
  have hwf := hw.of_enc_eq (encC := encWinInFields)
    (g := fun q : WinIn × ℕ × ℕ => (q.1.fwd, q.1.rev, q.1.len)) fun _ => rfl
  have hpos := (ComputableInO.snd encWinIn (encProd encNat encNat)).fst'
  have hB := (ComputableInO.snd encWinIn (encProd encNat encNat)).snd'
  have hN := hwf.snd'.snd'
  have hle : ComputableInO (fun q : WinIn × ℕ × ℕ => decide (q.2.1 ≤ q.1.len)) eQ encBool
      (fun q => (eQ q).length) (fun q => (eQ q).length) := by
    refine ((ComputableInO.of_linear ComputableInDegree.natLe).comp_linear (hpos.prod hN)).mono 8
      (fun q => ?_) (fun q => ?_) <;>
      · simp only [eQ, encWinIn_apply, encWinInFields, length_encProd]; omega
  have hp : ComputableInO (fun q : WinIn × ℕ × ℕ => if q.2.1 ≤ q.1.len then q.2.1 else q.1.len)
      eQ encNat (fun q => (eQ q).length) (fun q => (eQ q).length) := by
    refine ((hle.ite hpos hN).of_enc_eq fun q => by by_cases h : q.2.1 ≤ q.1.len <;> simp [h]).mono
      8 (fun q => ?_) (fun q => ?_) <;>
      · by_cases h : q.2.1 ≤ q.1.len
        · simp only [h, decide_true, ↓reduceIte, eQ, encWinIn_apply, encWinInFields,
            length_encProd]; omega
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, eQ, encWinIn_apply,
            encWinInFields, length_encProd]; omega
  have hpU := ComputableInO.natToUnary.comp hp
  have hsub1 : ComputableInO
      (fun q : WinIn × ℕ × ℕ => q.1.len - if q.2.1 ≤ q.1.len then q.2.1 else q.1.len)
      eQ encNat (fun q => (eQ q).length + q.1.len) (fun q => (eQ q).length) := by
    refine ((ComputableInO.of_linear ComputableInDegree.natSub).comp (hN.prod hp)).mono 16
      (fun q => ?_) (fun q => ?_) <;>
      · have hp_le : (if q.2.1 ≤ q.1.len then q.2.1 else q.1.len) ≤ q.1.len := by
          split_ifs <;> omega
        have h1 : (encNat (if q.2.1 ≤ q.1.len then q.2.1 else q.1.len)).length ≤
            (encNat q.1.len).length := length_encNat_mono hp_le
        simp only [eQ, encWinIn_apply, encWinInFields, length_encProd]
        omega
  have hsub1U := ComputableInO.natToUnary.comp hsub1
  have hsub2 : ComputableInO
      (fun q : WinIn × ℕ × ℕ => q.2.2 - if q.2.1 ≤ q.1.len then q.2.1 else q.1.len)
      eQ encNat (fun q => (eQ q).length + q.1.len + q.2.2) (fun q => (eQ q).length) := by
    refine ((ComputableInO.of_linear ComputableInDegree.natSub).comp (hB.prod hp)).mono 16
      (fun q => ?_) (fun q => ?_) <;>
      · have hp_le : (if q.2.1 ≤ q.1.len then q.2.1 else q.1.len) ≤ q.1.len := by
          split_ifs <;> omega
        have h1 : (encNat (if q.2.1 ≤ q.1.len then q.2.1 else q.1.len)).length ≤
            (encNat q.1.len).length := length_encNat_mono hp_le
        simp only [eQ, encWinIn_apply, encWinInFields, length_encProd]
        omega
  have hsub2U := ComputableInO.natToUnary.comp hsub2
  have hBU := ComputableInO.natToUnary.comp hB
  have hB1U := ComputableInO.unarySucc'.comp hBU
  have hleft1 := ((ComputableInDegree.takeUnary eSym).inO_one.comp
    (((ComputableInDegree.dropUnary eSym).inO_one.comp (hwf.snd'.fst'.prod hsub1U)).prod hBU))
  have hleft2 := repNone_inO.comp hsub2U
  have hleft :=
    (ComputableInDegree.takeUnary eSym).inO_one.comp ((hleft1.listAppend' hleft2).prod hBU)
  have hright := (ComputableInDegree.takeUnary eSym).inO_one.comp
    (((ComputableInDegree.dropUnary eSym).inO_one.comp (hwf.fst'.prod hpU)).prod hB1U)
  have hzero := ComputableInO.const (encIn := eQ) (encMid := encIntUnary) (0 : ℤ)
  have hall := (hzero.prod (hleft.prod hright)).of_enc_eq (encOut := eTape)
    (g := fun q : WinIn × ℕ × ℕ => buildInWin q.1 q.2.1 q.2.2) fun _ => rfl
  refine hall.mono 64 (fun q => ?_) (fun q => ?_)
  all_goals
    have hdrop1 := length_encList_sublist eSym
      (List.drop_sublist (q.1.len - if q.2.1 ≤ q.1.len then q.2.1 else q.1.len) q.1.rev)
    have htake1 := length_encList_take_le eSym
      (q.1.rev.drop (q.1.len - if q.2.1 ≤ q.1.len then q.2.1 else q.1.len)) q.2.2
    have hdrop2 := length_encList_sublist eSym
      (List.drop_sublist (if q.2.1 ≤ q.1.len then q.2.1 else q.1.len) q.1.fwd)
    have htake2 := length_encList_take_le eSym
      (q.1.fwd.drop (if q.2.1 ≤ q.1.len then q.2.1 else q.1.len)) (q.2.2 + 1)
    have hrep : (encList eSym (List.replicate
        (q.2.2 - if q.2.1 ≤ q.1.len then q.2.1 else q.1.len) none)).length ≤ 3 * q.2.2 := by
      have h := length_encList_le eSym (List.replicate
        (q.2.2 - if q.2.1 ≤ q.1.len then q.2.1 else q.1.len) none) (b := 1) fun o ho => by
        obtain rfl := List.eq_of_mem_replicate ho; decide
      rw [List.length_replicate] at h; omega
    have hple : (if q.2.1 ≤ q.1.len then q.2.1 else q.1.len) ≤ q.1.len := by
      split_ifs <;> omega
    simp only [Function.comp_apply, eQ, length_encProd, encWinIn_apply, encWinInFields,
      encUnary_apply, List.length_replicate, encList_append, List.length_append]
      at hdrop1 htake1 hdrop2 htake2 ⊢
    omega

/-! ### Windowed block step and its `O(n + |c| + B log B)` complexity -/

/-- Maximum symbol value occurring on a tape, for `WInv` cell bounds on arbitrary inputs. -/
private def maxTapeVal (t : Tape) : ℕ :=
  max (listMax (fun o : Option ℕ => o.getD 0) t.left)
    (listMax (fun o : Option ℕ => o.getD 0) t.right)

private def maxWinVal (w : Win) : ℕ :=
  listMax maxTapeVal w.tapes

private lemma val_le_maxWinVal {w : Win} {t : Tape} (ht : t ∈ w.tapes) {o : Option ℕ}
    (ho : o ∈ t.left ++ t.right) : o.getD 0 ≤ maxWinVal w := by
  have h1 : maxTapeVal t ≤ maxWinVal w := le_listMax ht
  simp only [List.mem_append] at ho
  rcases ho with ho | ho
  · exact (le_listMax ho).trans ((le_max_left _ _).trans h1)
  · exact (le_listMax ho).trans ((le_max_right _ _).trans h1)

/-- Encoding of configurations with emitted output. -/
abbrev eCfgOut : (SCfg × List ℕ) ↪ List Bool := encProd eCfg (encList encUnary)

/-- One windowed block initialization of `ofBits bw` steps for description `d` using input
window builder `buildWin`, clamping state and tape count so `WInv` holds unconditionally on all
inputs while remaining exact on honest runs. -/
private def winBlockInit {π : Type} (d : Desc) (buildWin : π × (ℕ × ℕ) → Tape)
    (q : π × (SCfg × List ℕ) × List Bool) : Prob :=
  let (p, (c, _), bw) := q
  let B := ofBits bw
  let st := if c.state.getD 0 ≤ descLen d then c.state else none
  let ts := c.workTapes.take (descLen d)
  let inW := buildWin (p, c.inputPos, B)
  ⟨d, B, ⟨st, inW :: ts.map (cut B)⟩⟩

/-- Maximum symbol value occurring on the initialized window of `winBlockStep d buildWin q`,
appearing in the `O(B log B)` runtime certificate `winBlockStep_inO`. -/
def winBlockMaxVal {π : Type} (d : Desc) (buildWin : π × (ℕ × ℕ) → Tape)
    (q : π × (SCfg × List ℕ) × List Bool) : ℕ :=
  maxWinVal (winBlockInit d buildWin q).win

/-- One windowed block step of `ofBits bw` steps for description `d`, using `buildWin` to
construct the radius-`B` coded input window around the current input head, clamping state and tape
count so `WInv` holds unconditionally on all inputs while remaining exact on honest runs. -/
def winBlockStep {π : Type} (d : Desc) (buildWin : π × (ℕ × ℕ) → Tape)
    (q : π × (SCfg × List ℕ) × List Bool) : SCfg × List ℕ :=
  let (_, (c, out), bw) := q
  let B := ofBits bw
  let ts := c.workTapes.take (descLen d)
  let prob := winBlockInit d buildWin q
  let ⟨⟨st, tapes⟩, emitted⟩ := sim prob.desc prob.steps prob.win
  let nextWork := List.zipWith (paste B) ts tapes.tail
  let nextPos := c.inputPos + (tapes.headD ⟨0, [], []⟩).left.length - B
  (⟨st, nextPos, nextWork⟩, out ++ emitted)

private lemma winv_winBlockInit {π : Type} (d : Desc) (buildWin : π × (ℕ × ℕ) → Tape)
    (hcells : ∀ p pos B, (buildWin (p, pos, B)).head = 0 ∧
      (buildWin (p, pos, B)).left.length + (buildWin (p, pos, B)).right.length ≤ 2 * B + 1)
    (q : π × (SCfg × List ℕ) × List Bool) :
    WInv (descLen d) (descLen d + maxWinVal (winBlockInit d buildWin q).win) 0
      (2 * (winBlockInit d buildWin q).steps + 1) (winBlockInit d buildWin q).win := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [winBlockInit]
    split_ifs with h <;> simp [h]
  · dsimp only [winBlockInit]
    simp only [List.length_cons, List.length_map, List.length_take]
    omega
  · intro t ht
    simp only [winBlockInit, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨t₀, -, rfl⟩
    · simp [(hcells _ _ _).1]
    · simp [cut]
  · intro t ht
    simp only [winBlockInit, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨t₀, -, rfl⟩
    · exact (hcells _ _ _).2
    · simp only [cells, cut, List.length_take]; dsimp only [winBlockInit]; omega
  · intro t ht o ho
    exact (val_le_maxWinVal ht ho).trans (Nat.le_add_left _ _)

private lemma length_encList_map_cut_le (r : ℕ) (ts : List Tape) :
    (encList eTape (ts.map (cut r))).length ≤ (encList eTape ts).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hc : (eTape (cut r t)).length ≤ (eTape t).length := by
      have h1 := one_le_length_encIntUnary t.head
      have h2 := length_encList_take_le eSym t.left r
      have h3 := length_encList_take_le eSym t.right (r + 1)
      simp only [cut, eTape_apply, length_encProd, encIntUnary_zero, List.length_singleton]
      omega
    simp only [List.map_cons, encList_cons, List.length_append, length_delimit]
    omega

private lemma winBlockTakeTapes_inO {π : Type} {eP : π ↪ List Bool} (d : Desc) :
    let eInB := encProd eP (encProd eCfgOut encBits)
    ComputableInO (fun q : π × (SCfg × List ℕ) × List Bool =>
      q.2.1.1.workTapes.take (descLen d)) eInB (encList eTape)
      (fun q => (eInB q).length) (fun q => (eInB q).length) := by
  intro eInB
  have hts0 := ((ComputableInO.snd eP (encProd eCfgOut encBits)).fst'.fst'.of_enc_eq
    (encC := eCfgFields) (g := fun q : π × (SCfg × List ℕ) × List Bool =>
      (q.2.1.1.state, q.2.1.1.inputPos, q.2.1.1.workTapes)) fun _ => rfl).snd'.snd'
  have h := (ComputableInDegree.takeUnary eTape).inO_one.comp
    (hts0.prod (ComputableInO.const (encIn := eInB) (encMid := encUnary) (descLen d)))
  refine h.mono (4 * descLen d + 8) (fun q => ?_) (fun q => ?_) <;>
    · have h1 : (encList eTape q.2.1.1.workTapes).length ≤ (eInB q).length := by
        simp only [eInB, eCfgOut, eCfg_apply, length_encProd]; omega
      change (eInB q).length + (eInB q).length +
          (encProd (encList eTape) encUnary (q.2.1.1.workTapes, descLen d)).length ≤
        (4 * descLen d + 8) * ((eInB q).length + 1)
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      nlinarith

private lemma winBlockInit_inO {π : Type} {eP : π ↪ List Bool} (d : Desc)
    (buildWin : π × (ℕ × ℕ) → Tape) (T_win : π × (ℕ × ℕ) → ℕ)
    (hbuildWin : ComputableInO buildWin (encProd eP (encProd encNat encNat)) eTape T_win T_win) :
    ComputableInO (winBlockInit d buildWin)
      (encProd eP (encProd eCfgOut encBits)) eProb
      (fun q =>
        let eInB := encProd eP (encProd eCfgOut encBits)
        (eInB q).length + T_win (q.1, q.2.1.1.inputPos, ofBits q.2.2) + ofBits q.2.2 + 1)
      (fun q =>
        let eInB := encProd eP (encProd eCfgOut encBits)
        (eInB q).length + T_win (q.1, q.2.1.1.inputPos, ofBits q.2.2) + ofBits q.2.2 + 1) := by
  let eInB := encProd eP (encProd eCfgOut encBits)
  obtain ⟨c_w, hc_w⟩ := hbuildWin.length_le_time
  have hw := ComputableInO.fst eP (encProd eCfgOut encBits)
  have hsnd := ComputableInO.snd eP (encProd eCfgOut encBits)
  have hcfg := hsnd.fst'.fst'
  have hcf := hcfg.of_enc_eq (encC := eCfgFields)
    (g := fun q : π × (SCfg × List ℕ) × List Bool =>
      (q.2.1.1.state, q.2.1.1.inputPos, q.2.1.1.workTapes)) fun _ => rfl
  have hst0 := hcf.fst'
  have hpos := hcf.snd'.fst'
  have hBnat := ComputableInO.bitsToNat.comp_linear hsnd.snd'
  have hBU := ComputableInO.natToUnary.comp hBnat
  have hstVal : ComputableInO (fun q : π × (SCfg × List ℕ) × List Bool =>
      q.2.1.1.state.getD 0) eInB encUnary
      (fun q => (eInB q).length) (fun q => (eInB q).length) := by
    have hgetD : ComputableInO (fun o : Option ℕ => o.getD 0) eSym encUnary
        (fun o => (eSym o).length) (fun o => (eSym o).length) := by
      have h := (ComputableInDegree.optionElim_one (encA := eSym) (encB := encUnary)
        (encC := encUnary) (body := fun (_ : Option ℕ) (n : ℕ) => n)
        ComputableInDegree.id'
        (ComputableInDegree.const (encIn := eSym) (encMid := encUnary) 0).mono
        (ComputableInDegree.snd eSym encUnary)).inO_one
      exact h.of_enc_eq fun o => by cases o <;> rfl
    exact hgetD.comp_linear hst0
  have hstCl : ComputableInO (fun q : π × (SCfg × List ℕ) × List Bool =>
      if q.2.1.1.state.getD 0 ≤ descLen d then q.2.1.1.state else none) eInB eSym
      (fun q => (eInB q).length) (fun q => (eInB q).length) := by
    have hleD : ComputableInO (fun n : ℕ => decide (n ≤ descLen d)) encUnary encBool
        (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
      have h := (ComputableInO.of_linear ComputableInDegree.natLe).comp
        (ComputableInO.unaryToNat.prod
          (ComputableInO.const (encIn := encUnary) (encMid := encNat) (descLen d)))
      refine h.mono (4 * (encNat (descLen d)).length + 8) (fun n => ?_) (fun n => ?_) <;>
        · have h1 : (encNat n).length ≤ n := by
            rw [length_encNat_eq_size]; exact Nat.size_le_self n
          simp only [encUnary_apply, List.length_replicate, length_encProd]
          nlinarith
    have h := (hleD.comp_linear hstVal).ite hst0
      (ComputableInO.const (encIn := eInB) (encMid := eSym) (none : Option ℕ))
    refine (h.of_enc_eq fun q => by
      by_cases hc : q.2.1.1.state.getD 0 ≤ descLen d <;> simp [hc]).mono 4
      (fun q => ?_) (fun q => ?_) <;>
      · dsimp only [Function.comp_apply, eInB]
        by_cases hc : q.2.1.1.state.getD 0 ≤ descLen d
        · simp only [hc, decide_true, ↓reduceIte]; omega
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have htsCl := winBlockTakeTapes_inO (eP := eP) d
  have hinW := hbuildWin.comp (hw.prod (hpos.prod hBnat))
  have hworkW : ComputableInO (fun q : π × (SCfg × List ℕ) × List Bool =>
      (q.2.1.1.workTapes.take (descLen d)).map (cut (ofBits q.2.2))) eInB (encList eTape)
      (fun q => (eInB q).length + ofBits q.2.2) (fun q => (eInB q).length + ofBits q.2.2) := by
    have hwin := eWin_mk_inO
      (ComputableInO.const (encIn := eInB) (encMid := eSym) (none : Option ℕ)) htsCl
    have hext := ((extract_inO.comp (hBU.prod hwin)).of_enc_eq (encC := eWinFields)
      (g := fun q : π × (SCfg × List ℕ) × List Bool =>
        let w := extract (ofBits q.2.2) ⟨none, q.2.1.1.workTapes.take (descLen d)⟩
        (w.state, w.tapes)) fun _ => rfl).snd'
    refine (hext.of_enc_eq fun _ => rfl).mono (8 * (descLen d + 1) + 16) (fun q => ?_)
      (fun q => ?_)
    all_goals
      have hlen_t : (q.2.1.1.workTapes.take (descLen d)).length ≤ descLen d := by
        simp only [List.length_take]; exact Nat.min_le_left _ _
      have hts_le : (encList eTape (q.2.1.1.workTapes.take (descLen d))).length ≤
          (eInB q).length := by
        have h1 := length_encList_take_le eTape q.2.1.1.workTapes (descLen d)
        have h2 : (encList eTape q.2.1.1.workTapes).length ≤ (eInB q).length := by
          simp only [eInB, eCfgOut, eCfg_apply, length_encProd]; omega
        omega
      have hnone : (eSym none).length = 0 := by simp [eSym, encOption_none]
      change (eInB q).length + ofBits q.2.2 + ((eInB q).length + (eInB q).length) +
          ((q.2.1.1.workTapes.take (descLen d)).length + 1) *
            ((encProd encUnary eWin
              (ofBits q.2.2, ⟨none, q.2.1.1.workTapes.take (descLen d)⟩)).length + 1) ≤
        (8 * (descLen d + 1) + 16) * ((eInB q).length + ofBits q.2.2 + 1)
      simp only [eWin_apply, eWinFields, length_encProd, encUnary_apply, List.length_replicate,
        hnone]
      have h1 : (q.2.1.1.workTapes.take (descLen d)).length + 1 ≤ descLen d + 1 := by omega
      have h2 := Nat.mul_le_mul h1
        (show 2 * ofBits q.2.2 + 1 + (2 * 0 + 1 +
            (encList eTape (q.2.1.1.workTapes.take (descLen d))).length) + 1 ≤
            2 * ofBits q.2.2 + (eInB q).length + 3 by omega)
      nlinarith
  have htapes : ComputableInO (fun q : π × (SCfg × List ℕ) × List Bool =>
      buildWin (q.1, q.2.1.1.inputPos, ofBits q.2.2) ::
        (q.2.1.1.workTapes.take (descLen d)).map (cut (ofBits q.2.2))) eInB (encList eTape)
      (fun q => (eInB q).length + T_win (q.1, q.2.1.1.inputPos, ofBits q.2.2) + ofBits q.2.2 + 1)
      (fun q => (eInB q).length + T_win (q.1, q.2.1.1.inputPos, ofBits q.2.2) +
        ofBits q.2.2 + 1) := by
    have hsing : ComputableInO (fun t : Tape => [t]) eTape (encList eTape)
        (fun t => (eTape t).length) (fun t => (eTape t).length) := by
      have h := ComputableInO.delimit' (ComputableInO.of_eq (encIn := eTape) (encMid := encBits)
        fun _ => rfl)
      exact (h.of_enc_eq (encC := encList eTape) (g := fun t : Tape => [t]) fun t => by
        simp only [encList_cons, encList_nil, List.append_nil, encBits_apply]; rfl).mono 4
        (fun _ => by omega) (fun _ => by omega)
    have h := (hsing.comp hinW).listAppend' hworkW
    refine (h.of_enc_eq fun _ => rfl).mono (8 * c_w + 32) (fun q => ?_) (fun q => ?_) <;>
      · dsimp only [Function.comp_apply]
        have h2 : (eTape (buildWin (q.1, q.2.1.1.inputPos, ofBits q.2.2))).length ≤
            c_w * (T_win (q.1, q.2.1.1.inputPos, ofBits q.2.2) + 1) :=
          hc_w (q.1, q.2.1.1.inputPos, ofBits q.2.2)
        have hcut_len : (encList eTape
            ((q.2.1.1.workTapes.take (descLen d)).map (cut (ofBits q.2.2)))).length ≤
            (eInB q).length := by
          have h1 := length_encList_map_cut_le (ofBits q.2.2) (q.2.1.1.workTapes.take (descLen d))
          have h2' := length_encList_take_le eTape q.2.1.1.workTapes (descLen d)
          have h3 : (encList eTape q.2.1.1.workTapes).length ≤ (eInB q).length := by
            simp only [eInB, eCfgOut, eCfg_apply, length_encProd]; omega
          omega
        have hsing_len : (encList eTape [buildWin (q.1, q.2.1.1.inputPos, ofBits q.2.2)]).length =
            2 * (eTape (buildWin (q.1, q.2.1.1.inputPos, ofBits q.2.2))).length + 1 := by
          simp only [encList_cons, encList_nil, List.append_nil, length_delimit]
        dsimp only [eInB] at hcut_len ⊢
        nlinarith
  have hall := (eProb_mk_inO (ComputableInO.const (encIn := eInB) (encMid := eDesc) d) hBU
    (eWin_mk_inO hstCl htapes)).of_enc_eq (g := winBlockInit d buildWin) fun _ => rfl
  refine hall.mono (8 * (eDesc d).length + 32) (fun q => ?_) (fun q => ?_) <;>
    · dsimp only [Function.comp_apply]; nlinarith

/-- Time and space complexity `O(|q| + (log inputPos + 1)^2 + T_win + (D + M + 2)^6 · B log B)`
of a single windowed block step `winBlockStep d buildWin`. -/
theorem winBlockStep_inO {π : Type} {eP : π ↪ List Bool} (d : Desc)
    (buildWin : π × (ℕ × ℕ) → Tape) (T_win : π × (ℕ × ℕ) → ℕ)
    (hbuildWin : ComputableInO buildWin (encProd eP (encProd encNat encNat)) eTape T_win T_win)
    (hcells : ∀ p pos B, (buildWin (p, pos, B)).head = 0 ∧
      (buildWin (p, pos, B)).left.length + (buildWin (p, pos, B)).right.length ≤ 2 * B + 1) :
    ComputableInO (winBlockStep d buildWin)
      (encProd eP (encProd eCfgOut encBits)) eCfgOut
      (fun q =>
        let (p, (c, _), bw) := q
        (encProd eP (encProd eCfgOut encBits) q).length +
          ((encNat c.inputPos).length + 1) ^ 2 +
          T_win (p, c.inputPos, ofBits bw) +
          (2 * descLen d + winBlockMaxVal d buildWin q + 2) ^ 6 *
            ((ofBits bw + 1) * (Nat.log 2 (ofBits bw + 1) + 1)))
      (fun q =>
        let (p, (c, _), bw) := q
        (encProd eP (encProd eCfgOut encBits) q).length +
          ((encNat c.inputPos).length + 1) ^ 2 +
          T_win (p, c.inputPos, ofBits bw) +
          (2 * descLen d + winBlockMaxVal d buildWin q + 2) ^ 6 *
            ((ofBits bw + 1) * (Nat.log 2 (ofBits bw + 1) + 1))) := by
  let eInB := encProd eP (encProd eCfgOut encBits)
  have hsim := computableInO_sim_of_init (winBlockInit_inO d buildWin T_win hbuildWin)
    (B := fun q => descLen d + maxWinVal (winBlockInit d buildWin q).win)
    (fun _ => by dsimp only [winBlockInit]; omega) (winv_winBlockInit d buildWin hcells)
  have hsimP := hsim.of_enc_eq (encC := encProd (encProd eSym (encList eTape)) (encList encUnary))
    (g := fun q =>
      let s := sim (winBlockInit d buildWin q).desc (winBlockInit d buildWin q).steps
        (winBlockInit d buildWin q).win
      ((s.win.state, s.win.tapes), s.out)) fun _ => rfl
  have hsnd := ComputableInO.snd eP (encProd eCfgOut encBits)
  have hcfg := hsnd.fst'.fst'
  have hout := hsnd.fst'.snd'
  have hcf := hcfg.of_enc_eq (encC := eCfgFields)
    (g := fun q : π × (SCfg × List ℕ) × List Bool =>
      (q.2.1.1.state, q.2.1.1.inputPos, q.2.1.1.workTapes)) fun _ => rfl
  have hpos := hcf.snd'.fst'
  have hBnat := ComputableInO.bitsToNat.comp_linear hsnd.snd'
  have hBU := ComputableInO.natToUnary.comp hBnat
  have htsCl := winBlockTakeTapes_inO (eP := eP) d
  have hsim_len (q : π × (SCfg × List ℕ) × List Bool) :
      (eSol (sim (winBlockInit d buildWin q).desc (winBlockInit d buildWin q).steps
          (winBlockInit d buildWin q).win)).length ≤
        (2000 * (descLen d + 2)) *
          ((2 * descLen d + maxWinVal (winBlockInit d buildWin q).win + 2) ^ 6 *
            ((ofBits q.2.2 + 1) * (Nat.log 2 (ofBits q.2.2 + 1) + 1))) := by
    set B := ofBits q.2.2
    set M := maxWinVal (winBlockInit d buildWin q).win
    set Q := (2 * descLen d + M + 2) ^ 6 * ((B + 1) * (Nat.log 2 (B + 1) + 1))
    have hwin := length_eWin_le
      ((winv_winBlockInit d buildWin hcells q).sim (hDB := by dsimp only [winBlockInit]; omega) B)
    have hout_e : (encList encUnary (sim d B (winBlockInit d buildWin q).win).out).length ≤
        B * (2 * descLen d + 1) := length_encList_sim_out_le d B _
    have hwb : winBound (descLen d) (descLen d + M) 1 (2 * B + 1 + 2 * B) ≤
        500 * (descLen d + 2) * ((2 * descLen d + M + 2) * (B + 1)) := by
      unfold winBound
      nlinarith
    have hmul1 : (2 * descLen d + M + 2) * (B + 1) ≤ Q :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hD1 : 1 ≤ descLen d + 2 := by omega
    have hQ1 : 1 ≤ Q :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.mul_pos (Nat.succ_pos B) (Nat.succ_pos _))
    have hwin2 : (eWin (sim d B (winBlockInit d buildWin q).win).win).length ≤
        500 * ((descLen d + 2) * Q) :=
      ((hwin.trans hwb).trans (Nat.mul_le_mul_left _ hmul1)).trans_eq (by ring)
    have hmul3 : B * (2 * descLen d + 1) ≤ (descLen d + 2) * Q :=
      ((show B * (2 * descLen d + 1) ≤ (2 * descLen d + M + 2) * (B + 1) by nlinarith).trans
        hmul1).trans (Nat.le_mul_of_pos_left _ hD1)
    have h1le : 1 ≤ (descLen d + 2) * Q := Nat.mul_pos hD1 hQ1
    change (eSol (sim d B (winBlockInit d buildWin q).win)).length ≤ 2000 * (descLen d + 2) * Q
    rw [show 2000 * (descLen d + 2) * Q = 2000 * ((descLen d + 2) * Q) by ring,
      eSol_apply, eSolFields, length_encProd (enc₁ := eWin)]
    dsimp only
    omega
  have htail : ComputableInO (fun l : List Tape => l.tail) (encList eTape) (encList eTape)
      (fun l => (encList eTape l).length) (fun l => (encList eTape l).length) := by
    have h := (ComputableInDegree.dropUnary eTape).inO_one.comp
      ((ComputableInO.of_eq (encIn := encList eTape) (encMid := encList eTape) fun _ => rfl).prod
        (ComputableInO.const (encIn := encList eTape) (encMid := encUnary) 1))
    exact (h.of_enc_eq fun l => by simp).mono 4 (fun l => by enc_len) (fun l => by enc_len)
  have hresTapes := hsimP.fst'.snd'
  have hresTail := htail.comp hresTapes
  have houterWin := eWin_mk_inO
    (ComputableInO.const (encIn := eInB) (encMid := eSym) (none : Option ℕ)) htsCl
  have hinnerWin := eWin_mk_inO
    (ComputableInO.const (encIn := eInB) (encMid := eSym) (none : Option ℕ)) hresTail
  have hnextWork := ((restore_inO.comp (hBU.prod (houterWin.prod hinnerWin))).of_enc_eq
    (encC := eWinFields)
    (g := fun q : π × (SCfg × List ℕ) × List Bool =>
      let w := restore (ofBits q.2.2) ⟨none, q.2.1.1.workTapes.take (descLen d)⟩
        ⟨none, (sim (winBlockInit d buildWin q).desc (winBlockInit d buildWin q).steps
          (winBlockInit d buildWin q).win).win.tapes.tail⟩
      (w.state, w.tapes)) fun _ => rfl).snd'
  have hheadTape := (ComputableInO.headD' (enc := eTape) ⟨0, [], []⟩).comp hresTapes
  have hheadLeft : ComputableInO (fun t : Tape => t.left) eTape (encList eSym)
      (fun t => (eTape t).length) (fun t => (eTape t).length) :=
    ((ComputableInO.of_eq (encIn := eTape) (encMid := eTape) fun _ => rfl).of_enc_eq
      (encOut := encProd encIntUnary (encProd (encList eSym) (encList eSym)))
      (g := fun t : Tape => (t.head, t.left, t.right)) fun _ => rfl).snd'.fst'
  have hleftLenNat := ComputableInO.unaryToNat.comp
    ((ComputableInO.listLengthUnary eSym).comp (hheadLeft.comp hheadTape))
  have hposAdd := (ComputableInO.of_linear ComputableInDegree.natAdd).comp (hpos.prod hleftLenNat)
  have hnextPos := (ComputableInO.of_linear ComputableInDegree.natSub).comp (hposAdd.prod hBnat)
  have hnextCfg := (hsimP.fst'.fst'.prod (hnextPos.prod hnextWork)).of_enc_eq (encOut := eCfg)
    (g := fun q => (winBlockStep d buildWin q).1) fun _ => rfl
  have hnextOut := hout.listAppend' hsimP.snd'
  have hall := (hnextCfg.prod hnextOut).of_enc_eq (g := winBlockStep d buildWin) fun _ => rfl
  refine hall.mono (200000 * (descLen d + 2) ^ 2) (fun q => ?_) (fun q => ?_)
  all_goals
    set B := ofBits q.2.2
    set M := maxWinVal (winBlockInit d buildWin q).win
    set Q := (2 * descLen d + M + 2) ^ 6 * ((B + 1) * (Nat.log 2 (B + 1) + 1))
    set W_sim := sim d B (winBlockInit d buildWin q).win
    set X_in := (eInB q).length
    have hX_eq : (encProd eP (encProd eCfgOut encBits) q).length = X_in := rfl
    have hsol : (eSol W_sim).length ≤ 2000 * (descLen d + 2) * Q := hsim_len q
    have hB_le : B ≤ Q := by
      have h1 : 1 ≤ (2 * descLen d + M + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ Nat.log 2 (B + 1) + 1 := Nat.succ_pos _
      have : B ≤ (B + 1) * (Nat.log 2 (B + 1) + 1) :=
        (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ h2)
      exact this.trans (Nat.le_mul_of_pos_left _ h1)
    have hts_len : (q.2.1.1.workTapes.take (descLen d)).length ≤ descLen d := by
      simp only [List.length_take]; exact Nat.min_le_left _ _
    have hts_e : (encList eTape (q.2.1.1.workTapes.take (descLen d))).length ≤ X_in := by
      have h1 := length_encList_take_le eTape q.2.1.1.workTapes (descLen d)
      have h2 : (encList eTape q.2.1.1.workTapes).length ≤ X_in := by
        simp only [X_in, eInB, eCfgOut, eCfg_apply, length_encProd]; omega
      omega
    have hres_tapes_e : (encList eTape W_sim.win.tapes).length ≤ (eSol W_sim).length := by
      simp only [eSol_apply, eSolFields, eWin_apply, eWinFields, length_encProd]; omega
    have hres_tail_e : (encList eTape W_sim.win.tapes.tail).length ≤ (eSol W_sim).length :=
      (length_encList_sublist eTape (List.tail_sublist _)).trans hres_tapes_e
    have hhead_e : (eTape (W_sim.win.tapes.headD ⟨0, [], []⟩)).length ≤
        (eSol W_sim).length + 10 := by
      cases h : W_sim.win.tapes with
      | nil =>
        have h0 : (eTape ⟨0, [], []⟩).length ≤ 10 := by decide
        exact h0.trans (Nat.le_add_left _ _)
      | cons hd tl =>
        have : (eTape hd).length ≤ (encList eTape (hd :: tl)).length := by
          simp only [encList_cons, List.length_append, length_delimit]; omega
        rw [← h] at this; exact this.trans (hres_tapes_e.trans (Nat.le_add_right _ _))
    have hleft_e : (encList eSym (W_sim.win.tapes.headD ⟨0, [], []⟩).left).length ≤
        (eTape (W_sim.win.tapes.headD ⟨0, [], []⟩)).length := by
      simp only [eTape_apply, length_encProd]; omega
    have hllen_le : (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length ≤
        (encList eSym (W_sim.win.tapes.headD ⟨0, [], []⟩).left).length :=
      length_le_length_encList eSym _
    have hllen_sq : ((encNat (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length).length + 1) ^ 2 ≤
        8 * ((W_sim.win.tapes.headD ⟨0, [], []⟩).left.length + 1) := by
      rw [length_encNat_eq_size]
      exact size_succ_sq_le_linear _
    have hB_sq : ((encNat B).length + 1) ^ 2 ≤ 8 * (B + 1) := by
      rw [length_encNat_eq_size]
      exact size_succ_sq_le_linear B
    have hadd_sq : ((encNat (q.2.1.1.inputPos +
        (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length)).length + 1) ^ 2 ≤
        4 * ((encNat q.2.1.1.inputPos).length + 1) ^ 2 +
          4 * ((encNat (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length).length + 1) ^ 2 := by
      have h1 : (encNat (q.2.1.1.inputPos +
            (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length)).length ≤
          max (encNat q.2.1.1.inputPos).length
            (encNat (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length).length + 1 := by
        simpa only [length_encNat_eq_size] using
          Nat.size_add_le_max q.2.1.1.inputPos (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length
      exact (Nat.pow_le_pow_left (by omega) 2).trans (sq_add_le_four _ _)
    have hsub_sq : (2 * (encNat B).length + 1 +
        (encNat (q.2.1.1.inputPos +
          (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length)).length + 1) ^ 2 ≤
        8 * ((encNat B).length + 1) ^ 2 +
          2 * ((encNat (q.2.1.1.inputPos +
            (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length)).length + 1) ^ 2 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (sq_two_add_le _ _)
    have hpos_enc : (encNat q.2.1.1.inputPos).length ≤ X_in := by
      simp only [X_in, eInB, eCfgOut, eCfg_apply, length_encProd]
      omega
    have hB_enc : (encNat B).length ≤ X_in :=
      (length_encNat_ofBits_le q.2.2).trans (by
        simp only [X_in, eInB, length_encProd, encBits_apply]
        omega)
    have hnone_len : (eSym none).length = 0 := by simp [eSym, encOption_none]
    have hD2_pos : 1 ≤ (descLen d + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hsol_D2 : (eSol W_sim).length ≤ 2000 * ((descLen d + 2) ^ 2 * Q) :=
      (hsol.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.le_self_pow two_ne_zero _)))).trans_eq (by ring)
    have hrest_mul : ((q.2.1.1.workTapes.take (descLen d)).length + 1) *
        (2 * B + 1 + (2 * (2 * (eSym none).length + 1 +
            (encList eTape (q.2.1.1.workTapes.take (descLen d))).length) +
          1 + (2 * (eSym none).length + 1 + (encList eTape W_sim.win.tapes.tail).length)) + 1) ≤
        4000 * ((descLen d + 2) ^ 2 * (X_in + Q + 1)) := by
      have h1 : 2 * B + 1 +
          (2 * (2 * (eSym none).length + 1 +
              (encList eTape (q.2.1.1.workTapes.take (descLen d))).length) +
            1 + (2 * (eSym none).length + 1 + (encList eTape W_sim.win.tapes.tail).length)) + 1 ≤
          4000 * (descLen d + 2) * (X_in + Q + 1) := by
        nlinarith only [hB_le, hts_e, hres_tail_e, hsol, hnone_len]
      exact (Nat.mul_le_mul (by omega : (q.2.1.1.workTapes.take (descLen d)).length + 1 ≤
        descLen d + 2) h1).trans_eq (by ring)
    set E := X_in + ((encNat q.2.1.1.inputPos).length + 1) ^ 2 +
      T_win (q.1, q.2.1.1.inputPos, B) + Q + 1
    have hbase_D2 : E ≤ (descLen d + 2) ^ 2 * E := Nat.le_mul_of_pos_left _ hD2_pos
    have hE_add : (descLen d + 2) ^ 2 * (X_in + Q + 1) ≤ (descLen d + 2) ^ 2 * E :=
      Nat.mul_le_mul_left _ (by dsimp only [E]; omega)
    have hQ_D2 : (descLen d + 2) ^ 2 * Q ≤ (descLen d + 2) ^ 2 * E :=
      Nat.mul_le_mul_left _ (by dsimp only [E]; omega)
    have hmul_assoc : 200000 * (descLen d + 2) ^ 2 * E = 200000 * ((descLen d + 2) ^ 2 * E) := by
      ring
    have hgoal_eq : (descLen d + (descLen d + M) + 2) = 2 * descLen d + M + 2 := by omega
    have h1 := hrest_mul.trans (Nat.mul_le_mul_left 4000 hE_add)
    have h2 := hsol_D2.trans (Nat.mul_le_mul_left 2000 hQ_D2)
    have hw1 : (winBlockInit d buildWin q).desc = d := rfl
    have hw2 : (winBlockInit d buildWin q).steps = B := rfl
    have hw3 : ofBits q.2.2 = B := rfl
    have hW_eq : sim d B (winBlockInit d buildWin q).win = W_sim := rfl
    have ho1 : (encNat (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length).length ≤
        (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length := by
      rw [length_encNat_eq_size]; exact Nat.size_le_self _
    have hp1 : (encNat (q.2.1.1.inputPos +
          (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length)).length ≤
        ((encNat (q.2.1.1.inputPos +
          (W_sim.win.tapes.headD ⟨0, [], []⟩).left.length)).length + 1) ^ 2 :=
      (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)
    clear hsim hsimP hsim_len htail hresTapes hresTail houterWin hinnerWin hnextWork hheadTape
      hheadLeft hleftLenNat hposAdd hnextPos hnextCfg hnextOut hall htsCl hBnat hBU hsnd
      hcfg hout hcf hpos
    dsimp only [Function.comp_apply, eInB] at h1 h2 hbase_D2 hpos_enc hB_enc hts_e ⊢
    simp only [hX_eq]
    simp only [hw1, hw2, hw3, hW_eq, hgoal_eq, eWin_apply, eWinFields, length_encProd,
      encUnary_apply, List.length_replicate]
    change _ ≤ 200000 * (descLen d + 2) ^ 2 * E
    omega

/-- Checking whether a simulated configuration's emitted output equals `[1]` (accepting bit
`true`) in linear time. -/
theorem winBlockGoal_inO {π : Type} {eP : π ↪ List Bool} :
    ComputableInO (fun x : π × (SCfg × List ℕ) => let (_, (_, out)) := x; decide ([1] = out))
      (encProd eP eCfgOut) encBool
      (fun x => (encProd eP eCfgOut x).length)
      (fun x => (encProd eP eCfgOut x).length) := by
  have h := (ComputableInO.const (encIn := encProd eP eCfgOut)
    (encMid := encList encUnary) [1]).eq' (ComputableInO.snd eP eCfgOut).snd'
  have h1 : (encList encUnary [1]).length ≤ 4 := by decide
  have h2 (x : π × (SCfg × List ℕ)) : (encList encUnary x.2.2).length ≤
      (encProd eP eCfgOut x).length := by
    simp only [eCfgOut, length_encProd]; omega
  refine h.mono 64 (fun x => ?_) (fun x => ?_)
  · nlinarith [h2 x]
  · have hx := h2 x; enc_len at hx ⊢

/-! ### Honest invariant along iterated windowed block steps -/

private lemma coveredAt_length_le {t : Tape} {h : ℤ} {V : Finset ℤ} (ht : CoveredAt t h V) :
    t.left.length + t.right.length ≤ V.card := by
  let f : ℕ → ℤ := fun k =>
    if k < t.left.length then h - 1 - k else h + (k - t.left.length : ℕ)
  have := Finset.card_le_card_of_injOn f (s := Finset.range (t.left.length + t.right.length))
    (t := V) (fun k hk => by
      simp only [Finset.coe_range, Set.mem_Iio] at hk
      simp only [Finset.mem_coe, f]
      split_ifs with h'
      · exact ht.left k h'
      · exact ht.right _ (by omega))
    (fun a ha b hb hab => by
      simp only [Finset.coe_range, Set.mem_Iio, f] at ha hb hab
      split_ifs at hab <;> omega)
  simpa using this

private structure HonestWinCfg (d : Desc) (x : List ℕ) (V : ℕ → Set ℤ) (j : ℕ)
    (s : SCfg × List ℕ) : Prop where
  state : s.1.state = ((stepOut d x)^[j] (init d, [])).1.state
  inputPos : s.1.inputPos = ((stepOut d x)^[j] (init d, [])).1.inputPos
  tapesLen : s.1.workTapes.length = ((stepOut d x)^[j] (init d, [])).1.workTapes.length
  output : s.2 = ((stepOut d x)^[j] (init d, [])).2
  heads : ∀ t ∈ s.1.workTapes, t.head = 0
  vals : ∀ t ∈ s.1.workTapes, ∀ o ∈ t.left ++ t.right, o.getD 0 ≤ descLen d + 2
  agr : ∀ (k : ℕ) W t, s.1.workTapes[k]? = some W →
    ((stepOut d x)^[j] (init d, [])).1.workTapes[k]? = some t →
    ∀ z : ℤ, cellAt W z = cellAt t z
  cov : ∀ (k : ℕ) W t, s.1.workTapes[k]? = some W →
    ((stepOut d x)^[j] (init d, [])).1.workTapes[k]? = some t →
    CoveredAt W t.head (V k)

private lemma honestWinCfg_init (d : Desc) (x : List ℕ) (V : ℕ → Set ℤ) :
    HonestWinCfg d x V 0 (init d, []) where
  state := rfl
  inputPos := rfl
  tapesLen := rfl
  output := rfl
  heads t ht := by
    obtain rfl := List.eq_of_mem_replicate ht; rfl
  vals t ht o ho := by
    obtain rfl := List.eq_of_mem_replicate ht; simp at ho
  agr k W t hW ht z := by
    have := Option.some.inj (hW.symm.trans ht); subst this; rfl
  cov k W t hW _ := by
    obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? hW)
    exact ⟨fun _ hk => by simp at hk, fun _ hk => by simp at hk⟩

private lemma length_stepOut_workTapes_from (d : Desc) (x : List ℕ) (n : ℕ) (c₀ : SCfg) :
    ((stepOut d x)^[n] (c₀, [])).1.workTapes.length = c₀.workTapes.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep_len (c₁ : SCfg) : (step d x c₁).1.workTapes.length = c₁.workTapes.length := by
      rw [step_eq_stepWith]
      unfold stepWith
      cases c₁.state with
      | none => rfl
      | some q =>
        dsimp only
        split
        · rfl
        · exact length_applyTapes_eq _ _
    exact (hstep_len _).trans ih

private lemma honestWinCfg_step {π : Type} (d : Desc) (buildWin : π × (ℕ × ℕ) → Tape)
    (p : π) (y : List Bool) (V : ℕ → Set ℤ)
    (hspec_in : ∀ pos, pos ≤ y.length + 1 → ∀ B,
      let t := buildWin (p, pos, B)
      t.left.length = B ∧
      (∀ o ∈ t.left ++ t.right, o.getD 0 ≤ 2) ∧
      ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B → cellAt t i = inCell (y.map eBit) (pos + i))
    (hvis : ∀ t (k : ℕ) tp, ((stepOut d (y.map eBit))^[t] (init d, [])).1.workTapes[k]? = some tp →
      tp.head ∈ V k)
    {j : ℕ} {s : SCfg × List ℕ} (hs : HonestWinCfg d (y.map eBit) V j s) (bw : List Bool) :
    HonestWinCfg d (y.map eBit) V (j + ofBits bw) (winBlockStep d buildWin (p, (s, bw))) := by
  set x := y.map eBit
  set B := ofBits bw
  set c := ((stepOut d x)^[j] (init d, [])).1
  have hinv := inv_iterate d x j
  have hst_le : s.1.state.getD 0 ≤ descLen d := by
    rw [hs.state]
    exact hinv.1.state
  have htapes_le : s.1.workTapes.length ≤ descLen d := by
    rw [hs.tapesLen]
    exact hinv.1.tapes
  have hpos_le : s.1.inputPos ≤ y.length + 1 := by
    rw [hs.inputPos]
    simpa only [x, List.length_map] using hinv.1.inputPos
  have hst_eq : (if s.1.state.getD 0 ≤ descLen d then s.1.state else none) = s.1.state :=
    ite_eq_left hst_le
  have hts_eq : s.1.workTapes.take (descLen d) = s.1.workTapes :=
    List.take_of_length_le htapes_le
  obtain ⟨hinL, hbv, hinA⟩ := hspec_in s.1.inputPos hpos_le B
  have hspec := sim_block_spec d x B c (buildWin (p, s.1.inputPos, B)) s.1.workTapes
    hs.tapesLen (by omega) (by rw [← hs.inputPos]; exact hinA) hs.agr
  have haux : ∀ n (c₀ : SCfg) (o : List ℕ),
      (stepOut d x)^[n] (c₀, o) =
        (((stepOut d x)^[n] (c₀, [])).1, o ++ ((stepOut d x)^[n] (c₀, [])).2) := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro c₀ o
      simp only [Function.iterate_succ_apply, stepOut]
      rw [ih, ih (o := [] ++ _)]
      simp
  have hcov := sim_block_covered d x B V c (buildWin (p, s.1.inputPos, B)) s.1.workTapes
    hs.tapesLen (by rw [← hs.inputPos]; exact hinA) hs.agr hs.cov
    (fun t _ k tp htp => by
      have hiter : ((stepOut d x)^[t] (c, [])).1 = ((stepOut d x)^[j + t] (init d, [])).1 := by
        rw [Nat.add_comm, Function.iterate_add_apply]
        exact (congrArg Prod.fst (haux t c _)).symm
      rw [hiter] at htp
      exact hvis (j + t) k tp htp)
  have hiter_full : (stepOut d x)^[j + B] (init d, []) =
      (((stepOut d x)^[B] (c, [])).1, ((stepOut d x)^[j] (init d, [])).2 ++
        ((stepOut d x)^[B] (c, [])).2) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact haux B c ((stepOut d x)^[j] (init d, [])).2
  obtain ⟨hout_eq, hst_out, hlen_out, hpos_out, hagr_out⟩ := hspec
  have hprob : winBlockInit d buildWin (p, (s, bw)) =
      ⟨d, B, ⟨c.state, buildWin (p, s.1.inputPos, B) :: s.1.workTapes.map (cut B)⟩⟩ := by
    unfold winBlockInit
    dsimp only
    rw [hst_eq, hts_eq, hs.state]
  have hstep_eq : winBlockStep d buildWin (p, (s, bw)) =
      (⟨(sim d B ⟨c.state, buildWin (p, s.1.inputPos, B) :: s.1.workTapes.map (cut B)⟩).win.state,
        s.1.inputPos + ((sim d B ⟨c.state, buildWin (p, s.1.inputPos, B) ::
          s.1.workTapes.map (cut B)⟩).win.tapes.headD ⟨0, [], []⟩).left.length - B,
        List.zipWith (paste B) s.1.workTapes
          (sim d B ⟨c.state, buildWin (p, s.1.inputPos, B) ::
            s.1.workTapes.map (cut B)⟩).win.tapes.tail⟩,
        s.2 ++ (sim d B ⟨c.state, buildWin (p, s.1.inputPos, B) ::
          s.1.workTapes.map (cut B)⟩).out) := by
    simp only [winBlockStep, hts_eq, hprob]
    rfl
  have hsim_vals : ∀ tp ∈ (sim d B ⟨c.state,
      buildWin (p, s.1.inputPos, B) :: s.1.workTapes.map (cut B)⟩).win.tapes,
      ∀ o ∈ tp.left ++ tp.right, o.getD 0 ≤ descLen d + 2 :=
    sim_cells d (fun a => a.getD 0 ≤ descLen d + 2) (by simp only [Option.getD_none]; omega)
      (fun e he ta hta o ho => by
        have h := write_le he hta
        rw [ho, Option.getD_some] at h
        exact h.trans (Nat.le_add_right _ 2))
      B ⟨c.state, buildWin (p, s.1.inputPos, B) :: s.1.workTapes.map (cut B)⟩
      fun tp htp a ha => by
        simp only [List.mem_cons, List.mem_map] at htp
        rcases htp with rfl | ⟨t₀, ht₀, rfl⟩
        · exact (hbv a ha).trans (Nat.le_add_left 2 _)
        · simp only [cut, List.mem_append] at ha
          rcases ha with ha | ha
          · exact hs.vals t₀ ht₀ a (List.mem_append_left _ (List.mem_of_mem_take ha))
          · exact hs.vals t₀ ht₀ a (List.mem_append_right _ (List.mem_of_mem_take ha))
  rw [hstep_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hiter_full]
    exact hst_out
  · rw [hiter_full]
    dsimp only
    rw [hs.inputPos] at hpos_out hinL ⊢
    rw [hinL] at hpos_out
    have hpos_z : (((sim d B ⟨c.state, buildWin (p, c.inputPos, B) ::
        s.1.workTapes.map (cut B)⟩).win.tapes.headD ⟨0, [], []⟩).left.length : ℤ) + c.inputPos =
        (B : ℤ) + ((stepOut d x)^[B] (c, [])).1.inputPos := hpos_out
    change c.inputPos + ((sim d B ⟨c.state, buildWin (p, c.inputPos, B) ::
      s.1.workTapes.map (cut B)⟩).win.tapes.headD ⟨0, [], []⟩).left.length - B =
      ((stepOut d x)^[B] (c, [])).1.inputPos
    omega
  · rw [hiter_full]
    dsimp only
    rw [List.length_zipWith, List.length_tail, hlen_out, hs.tapesLen,
      length_stepOut_workTapes_from d x B c]
    dsimp only [c]
    omega
  · rw [hiter_full]
    dsimp only
    rw [hs.output, hout_eq]
  · intro t ht
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp ht
    rw [List.getElem?_zipWith_eq_some] at hidx
    obtain ⟨_, _, _, _, rfl⟩ := hidx
    rfl
  · intro t ht o ho
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp ht
    rw [List.getElem?_zipWith_eq_some] at hidx
    obtain ⟨W₀, I, hW₀, hI, rfl⟩ := hidx
    have hW₀_mem := List.mem_of_getElem? hW₀
    have hI_mem := List.mem_of_mem_tail (List.mem_of_getElem? hI)
    simp only [paste, List.mem_append] at ho
    rcases ho with (ho | ho) | (ho | ho)
    · exact hsim_vals I hI_mem o (List.mem_append_left _ ho)
    · exact hs.vals W₀ hW₀_mem o (List.mem_append_left _ (List.mem_of_mem_drop ho))
    · exact hsim_vals I hI_mem o (List.mem_append_right _ ho)
    · exact hs.vals W₀ hW₀_mem o (List.mem_append_right _ (List.mem_of_mem_drop ho))
  · rw [hiter_full]
    exact hagr_out
  · rw [hiter_full]
    exact hcov

private lemma honestWinCfg_iterate {π : Type} (d : Desc) (buildWin : π × (ℕ × ℕ) → Tape)
    (p : π) (y : List Bool) (V : ℕ → Set ℤ)
    (hspec_in : ∀ pos, pos ≤ y.length + 1 → ∀ B,
      let t := buildWin (p, pos, B)
      t.left.length = B ∧
      (∀ o ∈ t.left ++ t.right, o.getD 0 ≤ 2) ∧
      ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B → cellAt t i = inCell (y.map eBit) (pos + i))
    (hvis : ∀ t (k : ℕ) tp, ((stepOut d (y.map eBit))^[t] (init d, [])).1.workTapes[k]? = some tp →
      tp.head ∈ V k) (bw : List Bool) (i : ℕ) :
    HonestWinCfg d (y.map eBit) V (ofBits bw * i)
      ((fun s => winBlockStep d buildWin (p, (s, bw)))^[i] (init d, [])) := by
  induction i with
  | zero => exact honestWinCfg_init d (y.map eBit) V
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ]
    exact honestWinCfg_step d buildWin p y V hspec_in hvis ih bw

private lemma length_stepOut_workTapes (d : Desc) (x : List ℕ) (j : ℕ) :
    ((stepOut d x)^[j] (init d, [])).1.workTapes.length = d.tapes := by
  rw [length_stepOut_workTapes_from, init, List.length_replicate]

private lemma length_honestWinCfg_le {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (M : MultiTapeTM k Bool State) {y : List Bool} {b : Bool} {T S : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T S)
    {j : ℕ} {s : SCfg × List ℕ}
    (hs : HonestWinCfg (desc eS eBit M) (y.map eBit)
      (fun i => (Universal.visited (desc eS eBit M) (y.map eBit) T i : Set ℤ)) j s) :
    (encProd eCfg (encList encUnary) s).length ≤
      (40 * descLen (desc eS eBit M) ^ 2 + 200 * descLen (desc eS eBit M) + 100) *
        (S + y.length.size + 2) := by
  set d := desc eS eBit M
  set D := descLen d
  have hinv := inv_iterate d (y.map eBit) j
  have hsp : simSpace d (y.map eBit) T ≤ S :=
    (simSpace_desc eS eBit M y T).trans_le (space_le_of_runsInSpace hM.2.2 T)
  have hcells : ∀ tp ∈ s.1.workTapes, tp.left.length + tp.right.length ≤ S := by
    intro tp htp
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem htp
    have hidx' : idx < ((stepOut d (y.map eBit))^[j] (init d, [])).1.workTapes.length := by
      have := hs.tapesLen; omega
    have hcov := hs.cov idx s.1.workTapes[idx] _ (List.getElem?_eq_getElem hidx)
      (List.getElem?_eq_getElem hidx')
    have hlen := coveredAt_length_le (V := Universal.visited d (y.map eBit) T idx) hcov
    have hidx_tapes : idx < d.tapes := by
      rw [length_stepOut_workTapes] at hidx'; exact hidx'
    have hcard : (Universal.visited d (y.map eBit) T idx).card ≤ simSpace d (y.map eBit) T :=
      Finset.single_le_sum (f := fun i => (Universal.visited d (y.map eBit) T i).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hidx_tapes)
    exact hlen.trans (hcard.trans hsp)
  have htapes_e : (encList eTape s.1.workTapes).length ≤
      D * (2 * (2 * (4 * (D + 2) + 7) * S + 8) + 1) := by
    have h1 := length_encList_le eTape s.1.workTapes
      (b := 2 * (4 * (D + 2) + 7) * S + 8) fun tp htp => by
      have hh : tp.head = 0 := hs.heads tp htp
      have hc := hcells tp htp
      have hl := length_encList_eSym_le (B := D + 2) fun o ho =>
        hs.vals tp htp o (List.mem_append_left _ ho)
      have hr := length_encList_eSym_le (B := D + 2) fun o ho =>
        hs.vals tp htp o (List.mem_append_right _ ho)
      have hm := Nat.mul_le_mul_left (4 * (D + 2) + 7) hc
      simp only [eTape_apply, length_encProd, hh, encIntUnary_zero, List.length_singleton]
      have hhlr : 2 * (tp.left.length * (4 * (D + 2) + 7)) + tp.right.length * (4 * (D + 2) + 7) ≤
          2 * ((4 * (D + 2) + 7) * (tp.left.length + tp.right.length)) := by
        nlinarith
      have hcomm : 2 * ((4 * (D + 2) + 7) * (tp.left.length + tp.right.length)) ≤
          2 * (4 * (D + 2) + 7) * S := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hm
      omega
    have htlen : s.1.workTapes.length ≤ D := by rw [hs.tapesLen]; exact hinv.1.tapes
    exact h1.trans (Nat.mul_le_mul_right _ htlen)
  have hst_e : (eSym s.1.state).length ≤ D + 1 := by
    have hst : s.1.state.getD 0 ≤ D := by rw [hs.state]; exact hinv.1.state
    cases h : s.1.state with
    | none => simp [eSym, encOption_none]
    | some v =>
      rw [h] at hst; simp only [Option.getD_some] at hst
      simp only [eSym, encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
      omega
  have hpos_e : (encNat s.1.inputPos).length ≤ y.length.size + 1 := by
    have hp : s.1.inputPos ≤ y.length + 1 := by
      rw [hs.inputPos]; simpa only [List.length_map] using hinv.1.inputPos
    have h1 := (length_encNat_mono hp).trans (length_encNat_add_le y.length 1)
    rwa [length_encNat_eq_size y.length] at h1
  have hout_e : (encList encUnary s.2).length ≤ 2 * D + 1 := by
    have hsim := congrArg Prod.fst (simulate_desc eS eBit M y j)
    have hout_len : s.2.length ≤ 1 := by
      rw [hs.output]
      have : ((stepOut d (y.map eBit))^[j] (init d, [])).2 =
          (M.runFrom (M.initCfg y) j).output.map eBit := hsim
      rw [this, List.length_map]
      simpa using (hM.output_runFrom_prefix j).length_le
    have h1 := length_encList_le encUnary s.2 (b := D) fun o ho => by
      rw [hs.output] at ho
      simpa only [encUnary_apply, List.length_replicate] using hinv.2.2 o ho
    exact h1.trans ((Nat.mul_le_mul_right _ hout_len).trans (by omega))
  have hD_le : D * (2 * (2 * (4 * (D + 2) + 7) * S + 8) + 1) ≤
      (16 * D ^ 2 + 60 * D) * S + 17 * D := by nlinarith
  simp only [length_encProd, eCfg_apply]
  nlinarith

/-- **Soundness of iterated windowed block steps:** whenever `buildWin` faithfully builds the
radius-`B` coded input window of `y` around every reachable input head position `pos ≤ |y| + 1`,
`i` iterations of `winBlockStep d buildWin` with block size `ofBits bw` produce the same emitted
output list as `ofBits bw * i` steps of `stepOut d (y.map eBit)`. -/
theorem winBlockStep_iterate_output {π : Type} (d : Desc) (buildWin : π × (ℕ × ℕ) → Tape)
    (p : π) (y : List Bool)
    (hspec_in : ∀ pos, pos ≤ y.length + 1 → ∀ B,
      let t := buildWin (p, pos, B)
      t.left.length = B ∧
      (∀ o ∈ t.left ++ t.right, o.getD 0 ≤ 2) ∧
      ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B → cellAt t i = inCell (y.map eBit) (pos + i))
    (bw : List Bool) (i : ℕ) :
    ((fun s => winBlockStep d buildWin (p, (s, bw)))^[i] (init d, [])).2 =
      ((stepOut d (y.map eBit))^[ofBits bw * i] (init d, [])).2 :=
  (honestWinCfg_iterate d buildWin p y (fun _ => Set.univ) hspec_in
    (fun _ _ _ _ => trivial) bw i).output

/-- **Completeness and size bounds for iterated windowed block steps:** for a machine `M`
computing `[b]` on `y` in time `T` and space `S` and a faithful radius-`B` input-window builder
`buildWin` at parameter `p`, every iterate `s_i` of `winBlockStep (desc eS eBit M) buildWin`
satisfies:
1. `s_i.1.inputPos ≤ y.length + 1`,
2. `s_i.2 = ((stepOut (desc eS eBit M) (y.map eBit))^[ofBits bw * i]
     (init (desc eS eBit M), [])).2`,
3. `(eCfgOut s_i).length ≤
     (40 * descLen (desc eS eBit M) ^ 2 + 200 * descLen (desc eS eBit M) + 100) *
       (S + y.length.size + 2)`, and
4. `winBlockMaxVal (desc eS eBit M) buildWin (p, (s_i, bw)) ≤ descLen (desc eS eBit M) + 2`. -/
theorem winBlockStep_iterate_honest {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (M : MultiTapeTM k Bool State) {π : Type} (buildWin : π × (ℕ × ℕ) → Tape)
    (p : π) {y : List Bool} {b : Bool} {T S : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T S)
    (hspec_in : ∀ pos, pos ≤ y.length + 1 → ∀ B,
      let t := buildWin (p, pos, B)
      t.left.length = B ∧
      (∀ o ∈ t.left ++ t.right, o.getD 0 ≤ 2) ∧
      ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B → cellAt t i = inCell (y.map eBit) (pos + i))
    (bw : List Bool) (i : ℕ) :
    let d := desc eS eBit M
    let s_i := (fun s => winBlockStep d buildWin (p, (s, bw)))^[i] (init d, [])
    s_i.1.inputPos ≤ y.length + 1 ∧
    s_i.2 = ((stepOut d (y.map eBit))^[ofBits bw * i] (init d, [])).2 ∧
    (eCfgOut s_i).length ≤
      (40 * descLen d ^ 2 + 200 * descLen d + 100) * (S + y.length.size + 2) ∧
    winBlockMaxVal d buildWin (p, (s_i, bw)) ≤ descLen d + 2 := by
  dsimp only
  set d := desc eS eBit M
  let V (idx : ℕ) : Set ℤ := (Universal.visited d (y.map eBit) T idx : Set ℤ)
  have hvis : ∀ t (idx : ℕ) tp,
      ((stepOut d (y.map eBit))^[t] (init d, [])).1.workTapes[idx]? = some tp →
      tp.head ∈ V idx := by
    intro t idx tp htp
    have hhead : tp.head = Universal.headAt d (y.map eBit) t idx := by
      simp only [Universal.headAt, Universal.run, List.getD_eq_getElem?_getD, htp]; rfl
    rw [hhead]
    by_cases ht : t ≤ T
    · exact Universal.visited_mono d (y.map eBit) ht idx
        (Universal.headAt_mem d (y.map eBit) t idx)
    · have hhalt : ∀ r, Universal.headAt d (y.map eBit) (T + r) idx =
          Universal.headAt d (y.map eBit) T idx := by
        intro r
        have hrun0 := hM.runFrom_of_le le_rfl
        have heq : M.runFrom (M.initCfg y) (T + r) = M.runFrom (M.initCfg y) T := by
          have hh : (M.runFrom (M.initCfg y) T).Halted := hrun0.1
          clear hrun0
          induction r with
          | zero => rfl
          | succ r ih => rw [← Nat.add_assoc, M.runFrom_succ, ih, M.step_of_halt hh]
        by_cases hk : idx < k
        · have h1 := congrArg (·.workTapePos ⟨idx, hk⟩)
            (toCfg_iterate eS eBit M y (T + r)).1
          have h2 := congrArg (·.workTapePos ⟨idx, hk⟩)
            (toCfg_iterate eS eBit M y T).1
          simp only [SCfg.toCfg, Cfg.map] at h1 h2
          change (M.runFrom (M.initCfg y) (T + r)).workTapePos ⟨idx, hk⟩ =
            Universal.headAt d (y.map eBit) (T + r) idx at h1
          change (M.runFrom (M.initCfg y) T).workTapePos ⟨idx, hk⟩ =
            Universal.headAt d (y.map eBit) T idx at h2
          rw [← h1, ← h2, heq]
        · have h1 := length_stepOut_workTapes d (y.map eBit) (T + r)
          have h2 := length_stepOut_workTapes d (y.map eBit) T
          have hdt : d.tapes = k := rfl
          simp only [Universal.headAt, Universal.run, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : ((stepOut d (y.map eBit))^[T + r]
              (init d, [])).1.workTapes.length ≤ idx),
            List.getElem?_eq_none (by omega : ((stepOut d (y.map eBit))^[T]
              (init d, [])).1.workTapes.length ≤ idx)]
      have htr := hhalt (t - T)
      rw [Nat.add_sub_of_le (by omega)] at htr
      rw [htr]
      exact Universal.headAt_mem d (y.map eBit) T idx
  have hiter := honestWinCfg_iterate d buildWin p y V hspec_in hvis bw i
  set s_i := (fun s => winBlockStep d buildWin (p, (s, bw)))^[i] (init d, [])
  have hpos_le : s_i.1.inputPos ≤ y.length + 1 := by
    rw [hiter.inputPos]
    simpa only [List.length_map] using (inv_iterate d (y.map eBit) (ofBits bw * i)).1.inputPos
  refine ⟨hpos_le, hiter.output, length_honestWinCfg_le eS M hM hiter, ?_⟩
  unfold winBlockMaxVal maxWinVal
  refine listMax_le fun tp htp => ?_
  simp only [winBlockInit, List.mem_cons, List.mem_map] at htp
  rcases htp with rfl | ⟨t₀, ht₀, rfl⟩
  · have hbv := (hspec_in s_i.1.inputPos hpos_le (ofBits bw)).2.1
    exact max_le
      (listMax_le fun o ho => (hbv o (List.mem_append_left _ ho)).trans (Nat.le_add_left 2 _))
      (listMax_le fun o ho => (hbv o (List.mem_append_right _ ho)).trans (Nat.le_add_left 2 _))
  · have ht₀_mem := List.mem_of_mem_take ht₀
    exact max_le
      (listMax_le fun o ho =>
        hiter.vals t₀ ht₀_mem o (List.mem_append_left _ (List.mem_of_mem_take ho)))
      (listMax_le fun o ho =>
        hiter.vals t₀ ht₀_mem o (List.mem_append_right _ (List.mem_of_mem_take ho)))

/-! ### Textbook time–space speedup theorems -/

variable {α : Type} {enc : α ↪ List Bool}

/-- **Windowed speedup with an arbitrary block split `(m, B)`.** If `t n ≤ m n * B n` and
`n + (m n + 1) · (s n + log n + 2) + (B n + 1) · (log (B n) + 1) = O(τ n)`, then
`TISP enc t s ⊆ Σ₂TIME enc τ`. -/
theorem TISP_subset_SigmaTwoTIME_of_split {t s m B τ : ℕ → ℕ}
    (hsplit : ∀ n, t n ≤ m n * B n)
    (hτ : ∃ C, ∀ n, (n + 1) + (m n + 1) * (s n + n.size + 2) +
      (B n + 1) * ((B n).size + 1) ≤ C * τ n + C) :
    TISP enc t s ⊆ SigmaTwoTIME enc τ := by
  obtain ⟨C, hC⟩ := hτ
  intro A hA
  obtain ⟨c, ⟨k, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp hA
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d := desc eS eBit M
  let D := descLen d
  have hset : A = {a | indicator A a = true} := Set.ext (indicator_eq_iff.mp rfl)
  rw [hset]
  let buildWin : WinIn × (ℕ × ℕ) → Tape := fun q => buildInWin q.1 q.2.1 q.2.2
  let T_win : WinIn × (ℕ × ℕ) → ℕ := fun q =>
    (encProd encWinIn (encProd encNat encNat) q).length +
      ((encNat q.2.1).length + 1) ^ 2 + q.1.len + q.2.2
  have hP : ComputableInO (fun a => mkWinIn (enc a)) enc encWinIn
      (fun a => (enc a).length) (fun a => (enc a).length) :=
    mkWinIn_inO.comp_linear (ComputableInO.of_eq (encMid := encBits) fun _ => rfl)
  have hnext := (winBlockStep_inO d buildWin T_win buildInWin_inO buildInWin_cells).prod
    (ComputableInO.const (encMid := encBool) true)
  have hgoal := winBlockGoal_inO (eP := encWinIn)
  refine mem_SigmaTwoTIME_of_chain (eS := eCfgOut) (t := τ)
    (s₀ := (init d, [])) (next := winBlockStep d buildWin) hP hnext hgoal ?_ ?_
  · -- Soundness
    intro a bw m0 h
    have hout := winBlockStep_iterate_output d buildWin (mkWinIn (enc a)) (enc a)
      (fun pos hpos B =>
        let ⟨hL, _, _, hbv, hinA⟩ := buildInWin_spec (enc a) hpos B
        ⟨hL, hbv, hinA⟩) bw m0
    have hsim := congrArg Prod.fst (simulate_desc eS eBit M (enc a) (ofBits bw * m0))
    simp only [simulate] at hsim
    dsimp only at h
    rw [hout, hsim] at h
    have h' : [1] = (M.runFrom (M.initCfg (enc a)) (ofBits bw * m0)).output.map eBit :=
      of_decide_eq_true h
    obtain ⟨b, hb, h1⟩ := List.map_eq_singleton_iff.mp h'.symm
    have hpre := (hM a).output_runFrom_prefix (ofBits bw * m0)
    rw [hb] at hpre
    have hbg : b = indicator A a := by simpa using hpre.eq_of_length (by simp)
    change indicator A a = true
    rw [← hbg]
    cases b
    · exact absurd h1 (by decide)
    · rfl
  · -- Completeness
    obtain ⟨Kcfg, hKcfg⟩ : ∃ Kcfg, Kcfg = 40 * D ^ 2 + 200 * D + 100 := ⟨_, rfl⟩
    obtain ⟨Ksim, hKsim⟩ : ∃ Ksim, Ksim = (3 * D + 4) ^ 6 := ⟨_, rfl⟩
    obtain ⟨Kbig, hKbig⟩ : ∃ Kbig, Kbig = 8 * Kcfg * (c + 1) + 4 * Ksim * (2 * c + 2) ^ 2 + 2000 :=
      ⟨_, rfl⟩
    obtain ⟨Ktot, hKtot⟩ : ∃ Ktot, Ktot = Kbig * C + 200 := ⟨_, rfl⟩
    have hKcfg_pos : 1 ≤ Kcfg := by rw [hKcfg]; omega
    have hKsim_ge4 : 4 ≤ Ksim := by
      rw [hKsim]
      have : 4 ≤ 3 * D + 4 := by omega
      exact this.trans (Nat.le_self_pow (by decide) _)
    refine ⟨Ktot, fun a ha => ?_⟩
    have ha : indicator A a = true := ha
    set n := (enc a).length with hn
    set T_a := c * (t n + 1)
    set S_a := c * (s n + 1)
    set B_a := c * (B n + 1)
    set m_a := m n + 1
    have hTB : T_a ≤ B_a * m_a := by
      have := hsplit n
      dsimp only [T_a, B_a, m_a]
      nlinarith
    have hob : ofBits B_a.bits = B_a := Nat.foldr_bit_bits B_a
    have hhon (i : ℕ) := winBlockStep_iterate_honest eS M buildWin (mkWinIn (enc a)) (hM a)
      (fun pos hpos B =>
        let ⟨hL, _, _, hbv, hinA⟩ := buildInWin_spec (enc a) hpos B
        ⟨hL, hbv, hinA⟩) B_a.bits i
    have hcfg_le : ∀ i, (eCfgOut
        ((fun s => winBlockStep d buildWin
          (mkWinIn (enc a), (s, B_a.bits)))^[i] (init d, []))).length ≤
        Kcfg * (S_a + n.size + 2) := fun i => by
      rw [hKcfg]
      exact (hhon i).2.2.1
    have hwin_le : (encWinIn (mkWinIn (enc a))).length ≤ 100 * (n + 1) :=
      length_encWinIn_mkWinIn (enc a)
    have hB_bits : B_a.bits.length ≤ B_a + 1 := by
      rw [Nat.size_eq_bits_len B_a]
      exact (Nat.size_le_self B_a).trans (Nat.le_succ B_a)
    have hlog_B : Nat.log 2 (B_a + 1) + 1 ≤ (2 * c + 2) * ((B n).size + 1) := by
      have h1 : Nat.log 2 (B_a + 1) ≤ (B_a + 1).size :=
        (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) (Nat.lt_size_self (B_a + 1))).le
      have h2 : (B_a + 1).size ≤ (B n).size + 2 * c + 1 := by
        have hlt : B_a + 1 < 2 ^ ((B n).size + c + 1) := by
          have ht : B n + 1 ≤ 2 ^ (B n).size := Nat.lt_size_self (B n)
          have hc : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
          have h1 : B_a + 1 ≤ (c + 1) * (B n + 1) := by dsimp only [B_a]; nlinarith only
          have h2 : (c + 1) * (B n + 1) ≤ 2 ^ c * 2 ^ (B n).size := Nat.mul_le_mul hc ht
          have hpos : 0 < 2 ^ ((B n).size + c) := by positivity
          rw [pow_succ, pow_add]
          nlinarith only [h1, h2, hpos]
        exact ((Nat.size_le).mpr hlt).trans (by omega)
      nlinarith only [h1, h2]
    have hCn := hC n
    have hSa : S_a + n.size + 2 ≤ (c + 1) * (s n + n.size + 2) := by
      dsimp only [S_a]
      nlinarith only
    have hBa : B_a + 1 ≤ (c + 1) * (B n + 1) := by
      dsimp only [B_a]
      nlinarith only
    have hBprod : (B_a + 1) * (Nat.log 2 (B_a + 1) + 1) ≤
        (2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1)) := by
      have hsq : (c + 1) * (2 * c + 2) ≤ (2 * c + 2) ^ 2 := by nlinarith only
      exact (Nat.mul_le_mul hBa hlog_B).trans (by
        calc (c + 1) * (B n + 1) * ((2 * c + 2) * ((B n).size + 1))
            = ((c + 1) * (2 * c + 2)) * ((B n + 1) * ((B n).size + 1)) := by ring
          _ ≤ (2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1)) := Nat.mul_le_mul_right _ hsq)
    have hB_le_prod : B_a + 1 ≤ (2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1)) :=
      hBa.trans (Nat.mul_le_mul (by nlinarith only) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    have hS_le_m : S_a + n.size + 2 ≤ (c + 1) * (m_a * (s n + n.size + 2)) :=
      hSa.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have hKbig_sum : 1600 * (n + 1) + 8 * (Kcfg * ((c + 1) * (m_a * (s n + n.size + 2)))) +
        (Ksim + 8) * ((2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1))) ≤
        Ktot * τ n + Ktot := by
      have h1 : Kbig * ((n + 1) + m_a * (s n + n.size + 2) + (B n + 1) * ((B n).size + 1)) ≤
          Ktot * τ n + Ktot := by
        have hm := Nat.mul_le_mul_left Kbig hCn
        rw [show Kbig * (C * τ n + C) = (Kbig * C) * τ n + (Kbig * C) by ring] at hm
        have hle : Kbig * C ≤ Ktot := by rw [hKtot]; omega
        exact hm.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hle) hle)
      have hK_n : 1600 ≤ Kbig := by rw [hKbig]; omega
      have hK_S : 8 * Kcfg * (c + 1) ≤ Kbig := by rw [hKbig]; omega
      have hK_B : (Ksim + 8) * (2 * c + 2) ^ 2 ≤ Kbig := by
        have := Nat.mul_le_mul_right ((2 * c + 2) ^ 2) (show Ksim + 8 ≤ 4 * Ksim by omega)
        rw [hKbig]
        omega
      have hsum_K : 1600 * (n + 1) + 8 * (Kcfg * ((c + 1) * (m_a * (s n + n.size + 2)))) +
          (Ksim + 8) * ((2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1))) ≤
          Kbig * ((n + 1) + m_a * (s n + n.size + 2) + (B n + 1) * ((B n).size + 1)) := by
        calc _ = 1600 * (n + 1) + (8 * Kcfg * (c + 1)) * (m_a * (s n + n.size + 2)) +
              ((Ksim + 8) * (2 * c + 2) ^ 2) * ((B n + 1) * ((B n).size + 1)) := by ring
          _ ≤ Kbig * (n + 1) + Kbig * (m_a * (s n + n.size + 2)) +
              Kbig * ((B n + 1) * ((B n).size + 1)) :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hK_n)
              (Nat.mul_le_mul_right _ hK_S)) (Nat.mul_le_mul_right _ hK_B)
          _ = _ := by ring
      exact hsum_K.trans h1
    refine ⟨B_a.bits, m_a, ?_, fun i hi => ?_, ?_, ?_⟩
    · -- Goal accepts at `m_a`
      dsimp only
      rw [(hhon m_a).2.1, hob]
      have hsim := congrArg Prod.fst (simulate_desc eS eBit M (enc a) (B_a * m_a))
      simp only [simulate] at hsim
      rw [hsim, ((hM a).runFrom_of_le hTB).2, ha]
      rfl
    · -- Single block step cost
      dsimp only
      set s_i :=
        (fun s => winBlockStep d buildWin (mkWinIn (enc a), (s, B_a.bits)))^[i] (init d, [])
      have hpos_le : s_i.1.inputPos ≤ n + 1 := (hhon i).1
      have hpos_sq : ((encNat s_i.1.inputPos).length + 1) ^ 2 ≤ 32 * (n + 1) := by
        have h1 : (encNat s_i.1.inputPos).length ≤ (encNat (n + 1)).length :=
          length_encNat_mono hpos_le
        have h2 : ((encNat (n + 1)).length + 1) ^ 2 ≤ 8 * (n + 2) := by
          rw [length_encNat_eq_size]
          exact size_succ_sq_le_linear (n + 1)
        have h3 : ((encNat s_i.1.inputPos).length + 1) ^ 2 ≤ ((encNat (n + 1)).length + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        omega
      have hM_le : winBlockMaxVal d buildWin (mkWinIn (enc a), (s_i, B_a.bits)) ≤ D + 2 :=
        (hhon i).2.2.2
      have hMpow :
          (2 * D + winBlockMaxVal d buildWin (mkWinIn (enc a), (s_i, B_a.bits)) + 2) ^ 6 ≤
            Ksim := by
        rw [hKsim]
        exact Nat.pow_le_pow_left (by omega) 6
      have hq_mul :
          (2 * D + winBlockMaxVal d buildWin (mkWinIn (enc a), (s_i, B_a.bits)) + 2) ^ 6 *
            ((B_a + 1) * (Nat.log 2 (B_a + 1) + 1)) ≤
            Ksim * ((2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1))) :=
        Nat.mul_le_mul hMpow hBprod
      have hcfg_i : (eCfgOut s_i).length ≤
          Kcfg * ((c + 1) * (m_a * (s n + n.size + 2))) :=
        (hcfg_le i).trans (Nat.mul_le_mul_left _ hS_le_m)
      have hpair_len : (encProd encWinIn (encProd eCfgOut encBits)
          (mkWinIn (enc a), s_i, B_a.bits)).length ≤
          2 * (encWinIn (mkWinIn (enc a))).length +
            2 * (eCfgOut s_i).length + B_a.bits.length + 2 := by
        rw [length_encProd (enc₁ := encWinIn)]
        dsimp only
        rw [length_encProd (enc₁ := eCfgOut)]
        dsimp only [encBits_apply]
        omega
      have hTwin_le :
          T_win (mkWinIn (enc a), s_i.1.inputPos, B_a) ≤ 300 * (n + 1) + 2 * B_a + 10 := by
        have hpos_e : (encNat s_i.1.inputPos).length ≤ ((encNat s_i.1.inputPos).length + 1) ^ 2 :=
          (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)
        have hB_e : (encNat B_a).length ≤ B_a := by
          rw [length_encNat_eq_size]
          exact Nat.size_le_self B_a
        have hmk : (mkWinIn (enc a)).len = n + 1 := rfl
        dsimp only [T_win]
        rw [length_encProd (enc₁ := encWinIn)]
        dsimp only
        rw [length_encProd (enc₁ := encNat), hmk]
        dsimp only
        omega
      change (encProd encWinIn (encProd eCfgOut encBits)
          (mkWinIn (enc a), s_i, B_a.bits)).length +
          ((encNat s_i.1.inputPos).length + 1) ^ 2 +
          T_win (mkWinIn (enc a), s_i.1.inputPos, ofBits B_a.bits) +
          (2 * D + winBlockMaxVal d buildWin (mkWinIn (enc a), s_i, B_a.bits) + 2) ^ 6 *
            ((ofBits B_a.bits + 1) * (Nat.log 2 (ofBits B_a.bits + 1) + 1)) +
          (encProd encWinIn (encProd eCfgOut encBits)
            (mkWinIn (enc a), s_i, B_a.bits)).length ≤ Ktot * τ n + Ktot
      rw [hob]
      have h8B : 8 * (B_a + 1) ≤ 8 * ((2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1))) :=
        Nat.mul_le_mul_left 8 hB_le_prod
      have hKadd : (Ksim + 8) * ((2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1))) =
          Ksim * ((2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1))) +
            8 * ((2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1))) := by ring
      omega
    · -- Final goal test cost
      set s_m :=
        (fun s => winBlockStep d buildWin (mkWinIn (enc a), (s, B_a.bits)))^[m_a] (init d, [])
      have hcfg_m : (eCfgOut s_m).length ≤
          Kcfg * ((c + 1) * (m_a * (s n + n.size + 2))) :=
        (hcfg_le m_a).trans (Nat.mul_le_mul_left _ hS_le_m)
      change (encProd encWinIn eCfgOut (mkWinIn (enc a), s_m)).length ≤
        Ktot * τ n + Ktot
      rw [length_encProd (enc₁ := encWinIn)]
      dsimp only
      omega
    · -- Existential certificate length
      have hl := length_encList_le eCfgOut
        ((List.range m_a).map fun i =>
          (fun s => winBlockStep d buildWin (mkWinIn (enc a), (s, B_a.bits)))^[i + 1] (init d, []))
        (b := Kcfg * (S_a + n.size + 2)) fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        exact hcfg_le (i + 1)
      rw [List.length_map, List.length_range] at hl
      have hl' : m_a * (2 * (Kcfg * (S_a + n.size + 2)) + 1) ≤
          3 * (Kcfg * ((c + 1) * (m_a * (s n + n.size + 2)))) := by
        have h2 : 1 ≤ S_a + n.size + 2 := by omega
        have h3 : 2 * (Kcfg * (S_a + n.size + 2)) + 1 ≤ 3 * (Kcfg * (S_a + n.size + 2)) := by
          have : 1 ≤ Kcfg * (S_a + n.size + 2) := Nat.mul_pos hKcfg_pos h2
          omega
        calc m_a * (2 * (Kcfg * (S_a + n.size + 2)) + 1)
            ≤ m_a * (3 * (Kcfg * (S_a + n.size + 2))) := Nat.mul_le_mul_left _ h3
          _ ≤ m_a * (3 * (Kcfg * ((c + 1) * (s n + n.size + 2)))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSa))
          _ = 3 * (Kcfg * ((c + 1) * (m_a * (s n + n.size + 2)))) := by ring
      have h2B : 2 * (B_a + 1) ≤
          (Ksim + 8) * ((2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1))) := by
        calc 2 * (B_a + 1) ≤ 2 * ((2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1))) :=
              Nat.mul_le_mul_left 2 hB_le_prod
          _ ≤ (Ksim + 8) * ((2 * c + 2) ^ 2 * ((B n + 1) * ((B n).size + 1))) :=
              Nat.mul_le_mul_right _ (by omega)
      rw [length_encProd (enc₁ := encBits)]
      dsimp only [encBits_apply]
      omega

/-- **A windowed speedup step toward the textbook `TISP(t, s) ⊆ Σ₂TIME(√(t s))`** of
[Kannan1984], [AroraBarak09, §5.4], and [FortnowLiptonVanMelkebeekViglas2005, Lemma 3.1], not that
statement: proves `TISP(t, s) ⊆ Σ₂TIME(n + s + √(t · (s + log n)) · log t)` by balancing
`m = ⌊√((t + 1) / (s + log n + 2))⌋ + 1` blocks of `B = ⌈t / m⌉` steps under
`TISP_subset_SigmaTwoTIME_of_split`. The bound retains a logarithmic factor `log t` and additive
`n + s`; the exact `√(t s)` bound remains open in
[#2896](https://github.com/cslib-community/cslib-frontier/issues/2896). -/
theorem TISP_subset_SigmaTwoTIME_windowed {t s τ : ℕ → ℕ}
    (hτ : ∃ C, ∀ n, (n + 1) + s n +
      (Nat.sqrt ((t n + 1) * (s n + n.size + 2)) + 1) * ((t n).size + 1) ≤ C * τ n + C) :
    TISP enc t s ⊆ SigmaTwoTIME enc τ := by
  obtain ⟨C, hC⟩ := hτ
  let W (n : ℕ) : ℕ := s n + n.size + 2
  let m (n : ℕ) : ℕ := Nat.sqrt ((t n + 1) / W n) + 1
  let B (n : ℕ) : ℕ := t n / m n + 1
  refine TISP_subset_SigmaTwoTIME_of_split (m := m) (B := B)
    (fun n => by
      have hm : 0 < m n := Nat.succ_pos _
      have hdiv := Nat.div_add_mod (t n) (m n)
      have hmod := Nat.mod_lt (t n) hm
      dsimp only [B]; nlinarith)
    ⟨16 * C + 16, fun n => ?_⟩
  set R := Nat.sqrt ((t n + 1) * W n)
  have hW_pos : 1 ≤ W n := by dsimp only [W]; omega
  have hm_sq : (Nat.sqrt ((t n + 1) / W n) * W n) ^ 2 ≤ (t n + 1) * W n := by
    have hsq : Nat.sqrt ((t n + 1) / W n) ^ 2 ≤ (t n + 1) / W n := by
      simpa only [sq] using Nat.sqrt_le ((t n + 1) / W n)
    calc (Nat.sqrt ((t n + 1) / W n) * W n) ^ 2
        = (Nat.sqrt ((t n + 1) / W n) ^ 2 * W n) * W n := by ring
      _ ≤ ((t n + 1) / W n * W n) * W n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsq)
      _ ≤ (t n + 1) * W n := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hmW : Nat.sqrt ((t n + 1) / W n) * W n ≤ R := Nat.le_sqrt.mpr (by simpa [sq] using hm_sq)
  have hB_le_R : t n / m n ≤ R := by
    by_cases htm : t n / m n = 0
    · omega
    · refine Nat.le_sqrt.mpr ?_
      have hm_lt : (t n + 1) / W n < (m n) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt ((t n + 1) / W n)
      have hq : t n + 1 < (m n) ^ 2 * W n := by
        have hdiv := Nat.div_add_mod (t n + 1) (W n)
        have hmod := Nat.mod_lt (t n + 1) hW_pos
        nlinarith
      have hmul : (t n / m n) * m n ≤ t n := Nat.div_mul_le_self _ _
      have hsq : (t n / m n) ^ 2 * (m n) ^ 2 ≤ (t n + 1) ^ 2 := by
        calc (t n / m n) ^ 2 * (m n) ^ 2 = ((t n / m n) * m n) ^ 2 := (mul_pow _ _ 2).symm
          _ ≤ (t n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hlt : (t n / m n) ^ 2 * (m n) ^ 2 < (t n + 1) * ((m n) ^ 2 * W n) := by
        nlinarith [Nat.succ_pos (t n)]
      have hm2_pos : 0 < (m n) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
      have : (t n / m n) ^ 2 < (t n + 1) * W n := by nlinarith
      simpa [sq] using this.le
  have hB_sz : (B n).size ≤ (t n).size + 1 := by
    have hle : B n ≤ t n + 1 := by
      have : t n / m n ≤ t n := Nat.div_le_self _ _
      dsimp only [B]; omega
    have h1 : (t n + 1).size ≤ (t n).size + 1 := by
      rw [Nat.size_le, pow_succ]
      have := Nat.lt_size_self (t n); omega
    exact (Nat.size_le_size hle).trans h1
  have hB_prod : (B n + 1) * ((B n).size + 1) ≤ 4 * ((R + 1) * ((t n).size + 1)) := by
    have h1 : B n + 1 ≤ 2 * (R + 1) := by dsimp only [B]; omega
    have h2 : (B n).size + 1 ≤ 2 * ((t n).size + 1) := by omega
    have := Nat.mul_le_mul h1 h2
    linarith
  have hnsz : n.size ≤ n := Nat.size_le_self n
  have hW_le : W n ≤ s n + (n + 1) + 1 := by dsimp only [W]; omega
  have hR_le : R ≤ (R + 1) * ((t n).size + 1) :=
    (Nat.le_succ R).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hm_prod : (m n + 1) * W n ≤ R + 2 * W n := by dsimp only [m]; nlinarith
  have hCn := hC n
  dsimp only [W] at hm_prod hW_le ⊢
  nlinarith

/-- Combine two power bounds `x ^ D ≤ C₀ * (y + 1) ^ E` and `(y + 1) ^ P ≤ C₁ * (z + 1) ^ Q`
with `E * Q ≤ P * D` into a linear bound `x ≤ (C₀ + 1) * (C₁ + 1) * (z + 1)`. -/
theorem le_mul_of_pow_le_of_pow_le {x y z C₀ C₁ D E P Q : ℕ}
    (hD : 0 < D) (hQ : 0 < Q)
    (hx : x ^ D ≤ C₀ * (y + 1) ^ E) (hz : (y + 1) ^ P ≤ C₁ * (z + 1) ^ Q) (hEP : E * Q ≤ P * D) :
    x ≤ (C₀ + 1) * (C₁ + 1) * (z + 1) := by
  have hDQ : 0 < D * Q := Nat.mul_pos hD hQ
  have hpow : x ^ (D * Q) ≤ ((C₀ + 1) * (C₁ + 1) * (z + 1)) ^ (D * Q) := by
    have h1 : x ^ (D * Q) ≤ (C₀ * (y + 1) ^ E) ^ Q := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hx Q
    have h2 : (y + 1) ^ (E * Q) ≤ (C₁ * (z + 1) ^ Q) ^ D := by
      calc (y + 1) ^ (E * Q) ≤ (y + 1) ^ (P * D) := Nat.pow_le_pow_right (Nat.succ_pos y) hEP
        _ = ((y + 1) ^ P) ^ D := pow_mul _ _ _
        _ ≤ (C₁ * (z + 1) ^ Q) ^ D := Nat.pow_le_pow_left hz D
    rw [mul_pow, ← pow_mul] at h1
    rw [mul_pow, ← pow_mul] at h2
    have hC0 : C₀ ^ Q ≤ (C₀ + 1) ^ (D * Q) :=
      (Nat.pow_le_pow_left (Nat.le_succ C₀) Q).trans
        (Nat.pow_le_pow_right (Nat.succ_pos C₀) (Nat.le_mul_of_pos_left Q hD))
    have hC1 : C₁ ^ D ≤ (C₁ + 1) ^ (D * Q) :=
      (Nat.pow_le_pow_left (Nat.le_succ C₁) D).trans
        (Nat.pow_le_pow_right (Nat.succ_pos C₁) (Nat.le_mul_of_pos_right D hQ))
    calc x ^ (D * Q) ≤ C₀ ^ Q * (y + 1) ^ (E * Q) := h1
      _ ≤ C₀ ^ Q * (C₁ ^ D * (z + 1) ^ (Q * D)) := Nat.mul_le_mul_left _ h2
      _ = (C₀ ^ Q * C₁ ^ D) * (z + 1) ^ (D * Q) := by rw [Nat.mul_comm Q D]; ring
      _ ≤ ((C₀ + 1) ^ (D * Q) * (C₁ + 1) ^ (D * Q)) * (z + 1) ^ (D * Q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hC0 hC1)
      _ = ((C₀ + 1) * (C₁ + 1) * (z + 1)) ^ (D * Q) := by rw [mul_pow, mul_pow]
  exact (Nat.pow_le_pow_iff_left hDQ.ne').mp hpow

/-- Power bound for the windowed-speedup `sqrt((t + 1) * (s + |m| + 2)) * (|t| + 1)` term. -/
private lemma windowed_sqrt_term_pow_le {t s : ℕ → ℕ} {C D E F K : ℕ}
    (hD : 0 < D) (ht : ∀ m, t m ^ D ≤ C * (m + 1) ^ E) (hs : ∀ m, s m ^ D ≤ C * (m + 1) ^ F) :
    ∃ C_sq : ℕ, ∀ m : ℕ,
      ((Nat.sqrt ((t m + 1) * (s m + m.size + 2)) + 1) * ((t m).size + 1)) ^ (2 * K * D) ≤
        C_sq * (m + 1) ^ (K * (E + F) + 2) := by
  obtain ⟨C_log1, hC_log1⟩ := Nat.size_pow_le_const_mul (K * D)
  obtain ⟨C_log2, hC_log2⟩ := Nat.size_pow_le_const_mul (2 * K * D)
  have ht_crude (m : ℕ) : t m ≤ (C + 1) * (m + 1) ^ E :=
    le_of_pow_le_mul_pow hD ((ht m).trans (Nat.mul_le_mul_left C (Nat.le_self_pow hD.ne' _)))
  have htsize (m : ℕ) : (t m).size + 1 ≤ (2 * (C + 1) + E + 2) * (m.size + 1) :=
    (Nat.add_le_add_right (Nat.size_le_size ((ht_crude m).trans (Nat.le_add_right _ (C + 1))))
      1).trans (size_mul_pow_add_le (C + 1) E m)
  let C_t1 := 2 ^ (K * D) * (C ^ K + 1)
  let C_s1 := 2 ^ (K * D) * (C ^ K + 2 ^ (K * D) * C_log1)
  let C_ts := (2 * (C + 1) + E + 2) ^ (2 * K * D) * C_log2
  refine ⟨2 ^ (2 * K * D) * (C_t1 * C_s1 + 1) * C_ts, fun m => ?_⟩
  have ht1 : (t m + 1) ^ (K * D) ≤ C_t1 * (m + 1) ^ (K * E) := by
    have h1 : t m ^ (K * D) ≤ C ^ K * (m + 1) ^ (K * E) := by
      rw [show K * D = D * K by ring, pow_mul]
      calc (t m ^ D) ^ K ≤ (C * (m + 1) ^ E) ^ K := Nat.pow_le_pow_left (ht m) K
        _ = C ^ K * (m + 1) ^ (K * E) := by rw [mul_pow, ← pow_mul, Nat.mul_comm E K]
    have h2 : 1 ^ (K * D) ≤ (m + 1) ^ (K * E) := by
      rw [one_pow]
      exact Nat.one_le_pow _ _ (Nat.succ_pos m)
    calc (t m + 1) ^ (K * D) ≤ 2 ^ (K * D) * (t m ^ (K * D) + 1 ^ (K * D)) :=
          add_pow_le_two_pow_mul _ _ _
      _ ≤ 2 ^ (K * D) * (C ^ K * (m + 1) ^ (K * E) + (m + 1) ^ (K * E)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
      _ = C_t1 * (m + 1) ^ (K * E) := by dsimp only [C_t1]; ring
  have hs1 : (s m + m.size + 2) ^ (K * D) ≤ C_s1 * (m + 1) ^ (K * F + 1) := by
    have h1 : s m ^ (K * D) ≤ C ^ K * (m + 1) ^ (K * F + 1) := by
      rw [show K * D = D * K by ring, pow_mul]
      calc (s m ^ D) ^ K ≤ (C * (m + 1) ^ F) ^ K := Nat.pow_le_pow_left (hs m) K
        _ = C ^ K * (m + 1) ^ (K * F) := by rw [mul_pow, ← pow_mul, Nat.mul_comm F K]
        _ ≤ C ^ K * (m + 1) ^ (K * F + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ _))
    have h2 : (m.size + 2) ^ (K * D) ≤ 2 ^ (K * D) * C_log1 * (m + 1) ^ (K * F + 1) := by
      calc (m.size + 2) ^ (K * D) ≤ (2 * (m.size + 1)) ^ (K * D) := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ (K * D) * (m.size + 1) ^ (K * D) := mul_pow _ _ _
        _ ≤ 2 ^ (K * D) * (C_log1 * (m + 1)) := Nat.mul_le_mul_left _ (hC_log1 m)
        _ = 2 ^ (K * D) * C_log1 * (m + 1) ^ 1 := by rw [pow_one]; ring
        _ ≤ 2 ^ (K * D) * C_log1 * (m + 1) ^ (K * F + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m) (by omega))
    calc (s m + m.size + 2) ^ (K * D) = (s m + (m.size + 2)) ^ (K * D) := by ring_nf
      _ ≤ 2 ^ (K * D) * (s m ^ (K * D) + (m.size + 2) ^ (K * D)) := add_pow_le_two_pow_mul _ _ _
      _ ≤ 2 ^ (K * D) * (C ^ K * (m + 1) ^ (K * F + 1) +
            2 ^ (K * D) * C_log1 * (m + 1) ^ (K * F + 1)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
      _ = C_s1 * (m + 1) ^ (K * F + 1) := by dsimp only [C_s1]; ring
  have hts : ((t m).size + 1) ^ (2 * K * D) ≤ C_ts * (m + 1) := by
    calc ((t m).size + 1) ^ (2 * K * D)
        ≤ ((2 * (C + 1) + E + 2) * (m.size + 1)) ^ (2 * K * D) :=
          Nat.pow_le_pow_left (htsize m) _
      _ = (2 * (C + 1) + E + 2) ^ (2 * K * D) * (m.size + 1) ^ (2 * K * D) := mul_pow _ _ _
      _ ≤ (2 * (C + 1) + E + 2) ^ (2 * K * D) * (C_log2 * (m + 1)) :=
          Nat.mul_le_mul_left _ (hC_log2 m)
      _ = C_ts * (m + 1) := by dsimp only [C_ts]; ring
  have hsqrt_sq : Nat.sqrt ((t m + 1) * (s m + m.size + 2)) ^ 2 ≤
      (t m + 1) * (s m + m.size + 2) := by
    simpa only [sq] using Nat.sqrt_le ((t m + 1) * (s m + m.size + 2))
  have h1 : Nat.sqrt ((t m + 1) * (s m + m.size + 2)) ^ (2 * K * D) ≤
      C_t1 * C_s1 * (m + 1) ^ (K * (E + F) + 1) := by
    calc Nat.sqrt ((t m + 1) * (s m + m.size + 2)) ^ (2 * K * D)
        = (Nat.sqrt ((t m + 1) * (s m + m.size + 2)) ^ 2) ^ (K * D) := by
          rw [← pow_mul, show 2 * (K * D) = 2 * K * D by ring]
      _ ≤ ((t m + 1) * (s m + m.size + 2)) ^ (K * D) := Nat.pow_le_pow_left hsqrt_sq _
      _ = (t m + 1) ^ (K * D) * (s m + m.size + 2) ^ (K * D) := mul_pow _ _ _
      _ ≤ (C_t1 * (m + 1) ^ (K * E)) * (C_s1 * (m + 1) ^ (K * F + 1)) := Nat.mul_le_mul ht1 hs1
      _ = C_t1 * C_s1 * (m + 1) ^ (K * (E + F) + 1) := by
          rw [pow_add, show K * (E + F) + 1 = K * E + (K * F + 1) by ring, pow_add]; ring
  have h2 : 1 ^ (2 * K * D) ≤ (m + 1) ^ (K * (E + F) + 1) := by
    rw [one_pow]
    exact Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hadd : (Nat.sqrt ((t m + 1) * (s m + m.size + 2)) + 1) ^ (2 * K * D) ≤
      2 ^ (2 * K * D) * (C_t1 * C_s1 + 1) * (m + 1) ^ (K * (E + F) + 1) := by
    calc _ ≤ 2 ^ (2 * K * D) * (Nat.sqrt ((t m + 1) * (s m + m.size + 2)) ^ (2 * K * D) +
          1 ^ (2 * K * D)) := add_pow_le_two_pow_mul _ _ _
      _ ≤ 2 ^ (2 * K * D) * (C_t1 * C_s1 * (m + 1) ^ (K * (E + F) + 1) +
            (m + 1) ^ (K * (E + F) + 1)) := Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
      _ = _ := by ring
  calc _ = (Nat.sqrt ((t m + 1) * (s m + m.size + 2)) + 1) ^ (2 * K * D) *
          ((t m).size + 1) ^ (2 * K * D) := mul_pow _ _ _
    _ ≤ (2 ^ (2 * K * D) * (C_t1 * C_s1 + 1) * (m + 1) ^ (K * (E + F) + 1)) *
          (C_ts * (m + 1)) := Nat.mul_le_mul hadd hts
    _ = 2 ^ (2 * K * D) * (C_t1 * C_s1 + 1) * C_ts * (m + 1) ^ (K * (E + F) + 2) := by
        rw [pow_succ]; ring

/-- **Rational-exponent windowed speedup:** if `t₀ m ^ D ≤ C₀ * (m + 1) ^ E`,
`s₀ m ^ D ≤ C₀ * (m + 1) ^ F` (`0 < D ≤ F`), and `(n + 1) ^ P ≤ C₁ * (τ n + 1) ^ Q` (`0 < Q`)
with `F * Q ≤ P * D` and `(E + F) * Q < 2 * P * D` (strict inequality absorbs the `log t₀` factor
in pure `ℕ`), then `TISP enc t₀ s₀ ⊆ Σ₂TIME enc τ`. -/
theorem TISP_subset_SigmaTwoTIME_windowed_rpow
    {t₀ s₀ τ : ℕ → ℕ} {C₀ C₁ D E F P Q : ℕ}
    (hD : 0 < D) (hQ : 0 < Q) (hDF : D ≤ F)
    (ht₀ : ∀ m, t₀ m ^ D ≤ C₀ * (m + 1) ^ E) (hs₀ : ∀ m, s₀ m ^ D ≤ C₀ * (m + 1) ^ F)
    (hτ : ∀ n, (n + 1) ^ P ≤ C₁ * (τ n + 1) ^ Q) (hFP : F * Q ≤ P * D)
    (hstrict : (E + F) * Q < 2 * P * D) :
    TISP enc t₀ s₀ ⊆ SigmaTwoTIME enc τ := by
  let K := 4 * Q + 4
  have hQ_le_P : Q ≤ P := by
    have : D * Q ≤ P * D := (Nat.mul_le_mul_right Q hDF).trans hFP
    nlinarith
  have hm_le (m : ℕ) : m + 1 ≤ (C₁ + 1) * (τ m + 1) :=
    le_of_pow_le_mul_pow hQ ((Nat.pow_le_pow_right (Nat.succ_pos m) hQ_le_P).trans (hτ m))
  have hs_le (m : ℕ) : s₀ m ≤ (C₀ + 1) * (C₁ + 1) * (τ m + 1) :=
    le_mul_of_pow_le_of_pow_le hD hQ (hs₀ m) (hτ m) hFP
  obtain ⟨C_sq, hsq1⟩ := windowed_sqrt_term_pow_le (K := K) hD ht₀ hs₀
  have hexp : (K * (E + F) + 2) * Q ≤ P * (2 * K * D) := by
    have h1 := Nat.mul_le_mul_left K (show (E + F) * Q + 1 ≤ 2 * P * D from hstrict)
    have h2 : 2 * Q ≤ K := by dsimp only [K]; omega
    nlinarith
  have hsq_le (m : ℕ) : (Nat.sqrt ((t₀ m + 1) * (s₀ m + m.size + 2)) + 1) * ((t₀ m).size + 1) ≤
      (C_sq + 1) * (C₁ + 1) * (τ m + 1) :=
    le_mul_of_pow_le_of_pow_le (by positivity : 0 < 2 * K * D) hQ (hsq1 m) (hτ m) hexp
  refine TISP_subset_SigmaTwoTIME_windowed
    ⟨(C₁ + 1) + (C₀ + 1) * (C₁ + 1) + (C_sq + 1) * (C₁ + 1) + 2, fun m => ?_⟩
  have h1 := hm_le m
  have h2 := hs_le m
  have h3 := hsq_le m
  nlinarith

/-- A verifier-form, visited-cell instance of Arora–Barak's speedup, `TISP(n¹², n²) ⊆ Σ₂TIME(n⁸)`:
it targets the library's `SigmaTwoTIME`, whose verifier reads the certificate, and its visited-cell
`TISP`, not the source's alternating machines and ever-nonblank space (row 5.14.1 of
`results/arora-barak-2007.md`, tracked in
[#2896](https://github.com/cslib-community/cslib-frontier/issues/2896)). The source states the
inclusion ([AroraBarak09], §5.4) for the proof of `NTIME(n) ⊄ TISP(n^{1.2}, n^{0.2})`. The windowed
speedup gives `Σ₂TIME(n⁷ log n)`, which the exponent `8` absorbs. -/
theorem TISP_pow_twelve_subset_SigmaTwoTIME :
    TISP enc (fun n => (n + 1) ^ 12) (fun n => (n + 1) ^ 2) ⊆
      SigmaTwoTIME enc (fun n => (n + 1) ^ 8) :=
  TISP_subset_SigmaTwoTIME_windowed_rpow (C₀ := 1) (C₁ := 1) (D := 1) (E := 12) (F := 2)
    (P := 8) (Q := 1) Nat.one_pos Nat.one_pos (by decide)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (by decide) (by decide)

end Cslib.Complexity
