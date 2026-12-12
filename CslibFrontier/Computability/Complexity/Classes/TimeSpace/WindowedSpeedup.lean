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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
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
`TISP(t, s) ⊆ Σ₂TIME(√(t · (min s t + min (log n) (log t))) · log t)` by replacing step-by-step
configuration copying (`Universal.lookRun`) with the `O(B log B)` divide-and-conquer windowed block
simulation (`Universal.Windowed.sim`, `Universal.computableInO_sim_of_init`).

For a fixed machine `M` running in time `T` and space `S` on an input `x` of length `n`, cutting
the run into `m` blocks of `B` steps (`T ≤ m * B`) yields:
* existential certificates of total length `O(m · (min S T + min (log n) (log T) + 1) + log B)`
  (holding `m` configurations of `M`, each covered by the `≤ min S (k · T + k)` visited work cells
  via `Universal.Windowed.sim_block_covered` with `inputPos ≤ min (n + 1) (T + 1)`), and
* universal single-block verification in time `O(n + min S T + (B + 1) · (log B + 1))` (extracting
  the radius-`B` input window in a single linear pass over the forward and reversed coded input,
  running `Windowed.sim d B` in `O(B log B)`, and pasting the work windows back in `O(S + B)`),
  whose linear `O(n)` input scan is absorbed by the `O(n + τ n)` replay clock of
  `Cslib.Complexity.mem_SigmaTwoTIME_of_chain`.

Balancing `m = ⌊√((T + 1) / (min S T + min (log n) (log T) + 2))⌋ + 1` and `B = ⌈T / m⌉` gives
`TISP(t, s) ⊆ Σ₂TIME((√((t + 1) · (min s t + min (log n) (log t) + 2)) + 1) · (log t + 1))`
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
    have hb : eBit b ≤ 1 := by cases b <;> decide
    enc_len [List.map_cons]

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
  have hfwd := ((ComputableInO.const (encIn := encBits) (encMid := encList eSym)
    [some 0]).listAppend' codeBits_inO).of_enc_eq fun _ => rfl
  have hrevC := (codeBits_inO.comp_linear hrev).listAppend'
    (ComputableInO.const (encIn := encBits) (encMid := encList eSym) [some 0])
  have hlen := (ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear
    ComputableInO.lengthNat
  exact (fun hb => (encWinIn_mk_inO hfwd hrevC hlen).mono 8 hb hb) fun _ => by
    simp only [encBits_apply]; omega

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
      (fun q => (encProd encWinIn (encProd encNat encNat) q).length + q.1.len + q.2.2)
      (fun q => (encProd encWinIn (encProd encNat encNat) q).length + q.1.len + q.2.2) := by
  let eQ := encProd encWinIn (encProd encNat encNat)
  have hwf := (ComputableInO.fst encWinIn (encProd encNat encNat)).of_enc_eq
    (encC := encWinInFields) (g := fun q : WinIn × ℕ × ℕ => (q.1.fwd, q.1.rev, q.1.len))
    fun _ => rfl
  have hpos := (ComputableInO.snd encWinIn (encProd encNat encNat)).fst'
  have hB := (ComputableInO.snd encWinIn (encProd encNat encNat)).snd'
  have hN := hwf.snd'.snd'
  have hle := (ComputableInO.of_linear ComputableInDegree.natLe).comp_linear (hpos.prod hN)
  have hp := (hle.ite hpos hN).of_enc_eq (encC := encNat)
    (g := fun q : WinIn × ℕ × ℕ => if q.2.1 ≤ q.1.len then q.2.1 else q.1.len)
    fun q => by by_cases h : q.2.1 ≤ q.1.len <;> simp [h]
  have hsub {f : WinIn × ℕ × ℕ → ℕ}
      (hf : ComputableInO f eQ encNat (fun q => (eQ q).length) (fun q => (eQ q).length)) :=
    (ComputableInO.of_linear ComputableInDegree.natSub).comp_linear (hf.prod hp)
  have hBU := ComputableInO.natToUnary.comp hB
  have hrepLin : ComputableInO (fun n : ℕ => List.replicate n (none : Option ℕ)) encUnary
      (encList eSym) (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa [encUnary_apply] using repNone_inO
  have hleft1 := (ComputableInDegree.takeUnary eSym).inO_one.comp_linear
    (((ComputableInDegree.dropUnary eSym).inO_one.comp_linear
      (hwf.snd'.fst'.prod (ComputableInO.natToUnary.comp (hsub hN)))).prod hBU)
  have hleft := (ComputableInDegree.takeUnary eSym).inO_one.comp_linear
    ((hleft1.listAppend' (hrepLin.comp_linear (ComputableInO.natToUnary.comp (hsub hB)))).prod hBU)
  have hright := (ComputableInDegree.takeUnary eSym).inO_one.comp_linear
    (((ComputableInDegree.dropUnary eSym).inO_one.comp_linear
      (hwf.fst'.prod (ComputableInO.natToUnary.comp hp))).prod
      (ComputableInO.unarySucc'.comp_linear hBU))
  have hall := ((ComputableInO.const (encIn := eQ) (encMid := encIntUnary) (0 : ℤ)).prod
    (hleft.prod hright)).of_enc_eq (encOut := eTape)
    (g := fun q : WinIn × ℕ × ℕ => buildInWin q.1 q.2.1 q.2.2) fun _ => rfl
  refine (fun hb => hall.mono 32 hb hb) fun q => ?_
  dsimp only [Function.comp_apply, eQ]
  split_ifs <;> omega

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

private lemma winBlockTakeTapes_inO {π : Type} {eP : π ↪ List Bool} (d : Desc) :
    let eInB := encProd eP (encProd eCfgOut encBits)
    ComputableInO (fun q : π × (SCfg × List ℕ) × List Bool =>
      q.2.1.1.workTapes.take (descLen d)) eInB (encList eTape)
      (fun q => (eInB q).length) (fun q => (eInB q).length) := by
  intro eInB
  have hts0 := ((ComputableInO.snd eP (encProd eCfgOut encBits)).fst'.fst'.of_enc_eq
    (encC := eCfgFields) (g := fun q : π × (SCfg × List ℕ) × List Bool =>
      (q.2.1.1.state, q.2.1.1.inputPos, q.2.1.1.workTapes)) fun _ => rfl).snd'.snd'
  have h := (ComputableInDegree.takeUnary eTape).inO_one.comp_linear
    (hts0.prod (ComputableInO.const (encIn := eInB) (encMid := encUnary) (descLen d)))
  exact (fun hb => h.mono 2 hb hb) fun _ => by dsimp only [eInB]; omega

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
  have hw := ComputableInO.fst eP (encProd eCfgOut encBits)
  have hsnd := ComputableInO.snd eP (encProd eCfgOut encBits)
  have hcf := hsnd.fst'.fst'.of_enc_eq (encC := eCfgFields)
    (g := fun q : π × (SCfg × List ℕ) × List Bool =>
      (q.2.1.1.state, q.2.1.1.inputPos, q.2.1.1.workTapes)) fun _ => rfl
  have hst0 := hcf.fst'
  have hpos := hcf.snd'.fst'
  have hBnat := ComputableInO.bitsToNat.comp_linear hsnd.snd'
  have hBU := ComputableInO.natToUnary.comp hBnat
  have hstVal : ComputableInO (fun q : π × (SCfg × List ℕ) × List Bool =>
      q.2.1.1.state.getD 0) eInB encUnary
      (fun q => (eInB q).length) (fun q => (eInB q).length) :=
    (((ComputableInDegree.optionElim_one (encA := eSym) (encB := encUnary) (encC := encUnary)
      (body := fun (_ : Option ℕ) (n : ℕ) => n) ComputableInDegree.id'
      (ComputableInDegree.const (encIn := eSym) (encMid := encUnary) 0).mono
      (ComputableInDegree.snd eSym encUnary)).inO_one).of_enc_eq (encC := encUnary)
      (g := fun o : Option ℕ => o.getD 0) fun o => by cases o <;> rfl).comp_linear hst0
  have hleD : ComputableInO (fun n : ℕ => decide (n ≤ descLen d)) encUnary encBool
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    have h := (ComputableInO.of_linear ComputableInDegree.natLe).comp_linear
      (ComputableInO.unaryToNat.prod
        (ComputableInO.const (encIn := encUnary) (encMid := encNat) (descLen d)))
    exact (fun hb => h.mono 2 hb hb) fun n => by
      simp only [encUnary_apply, List.length_replicate]
      omega
  have hstCl := ((hleD.comp_linear hstVal).ite hst0
    (ComputableInO.const (encIn := eInB) (encMid := eSym) (none : Option ℕ))).of_enc_eq
    (encC := eSym) (g := fun q : π × (SCfg × List ℕ) × List Bool =>
      if q.2.1.1.state.getD 0 ≤ descLen d then q.2.1.1.state else none)
    fun q => by by_cases hc : q.2.1.1.state.getD 0 ≤ descLen d <;> simp [hc]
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
    refine (fun hb => (hext.of_enc_eq fun _ => rfl).mono (8 * (descLen d + 1) + 16) hb hb)
      fun q => ?_
    have hts_le : (encList eTape (q.2.1.1.workTapes.take (descLen d))).length ≤ (eInB q).length :=
      (length_encList_take_le eTape q.2.1.1.workTapes (descLen d)).trans
        (by enc_len [eInB, eCfg_apply])
    have hnone : (eSym none).length = 0 := by simp [eSym, encOption_none]
    have h1 : (q.2.1.1.workTapes.take (descLen d)).length + 1 ≤ descLen d + 1 := by
      simp only [List.length_take]; omega
    have h2 := Nat.mul_le_mul h1
      (show 2 * ofBits q.2.2 + 1 + (2 * 0 + 1 +
          (encList eTape (q.2.1.1.workTapes.take (descLen d))).length) + 1 ≤
          2 * ofBits q.2.2 + (eInB q).length + 3 by omega)
    dsimp only [Function.comp_apply]
    simp only [show (encProd eP (encProd eCfgOut encBits) q).length = (eInB q).length from rfl,
      eWin_apply, eWinFields, length_encProd, encUnary_apply, List.length_replicate, hnone]
    nlinarith
  have hsing : ComputableInO (fun t : Tape => [t]) eTape (encList eTape)
      (fun t => (eTape t).length) (fun t => (eTape t).length) :=
    ((ComputableInO.delimit' (ComputableInO.of_eq (encIn := eTape) (encMid := encBits)
      fun _ => rfl)).of_enc_eq (encC := encList eTape) (g := fun t : Tape => [t]) fun t => by
        simp only [encList_cons, encList_nil, List.append_nil, encBits_apply]; rfl).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have htapes := ((hsing.comp_linear hinW).listAppend' hworkW).of_enc_eq fun _ => rfl
  have hall := (eProb_mk_inO (ComputableInO.const (encIn := eInB) (encMid := eDesc) d) hBU
    (eWin_mk_inO hstCl htapes)).of_enc_eq (g := winBlockInit d buildWin) fun _ => rfl
  refine (fun hb => hall.mono 32 hb hb) fun q => ?_
  dsimp only [Function.comp_apply, eInB]
  split_ifs <;> omega

/-- Time and space complexity `O(|q| + T_win + (D + M + 2)^6 · B log B)` of a single windowed
block step `winBlockStep d buildWin`. -/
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
          T_win (p, c.inputPos, ofBits bw) +
          (2 * descLen d + winBlockMaxVal d buildWin q + 2) ^ 6 *
            ((ofBits bw + 1) * (Nat.log 2 (ofBits bw + 1) + 1)))
      (fun q =>
        let (p, (c, _), bw) := q
        (encProd eP (encProd eCfgOut encBits) q).length +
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
  have hout := hsnd.fst'.snd'
  have hpos := (hsnd.fst'.fst'.of_enc_eq (encC := eCfgFields)
    (g := fun q : π × (SCfg × List ℕ) × List Bool =>
      (q.2.1.1.state, q.2.1.1.inputPos, q.2.1.1.workTapes)) fun _ => rfl).snd'.fst'
  have hBnat := ComputableInO.bitsToNat.comp_linear hsnd.snd'
  have hBU := ComputableInO.natToUnary.comp hBnat
  have htsCl := winBlockTakeTapes_inO (eP := eP) d
  have hresTapes := hsimP.fst'.snd'
  have hnextWork := ((restore_inO.comp (hBU.prod
    ((eWin_mk_inO (ComputableInO.const (encIn := eInB) (encMid := eSym) none) htsCl).prod
     (eWin_mk_inO (ComputableInO.const (encIn := eInB) (encMid := eSym) none)
       ((ComputableInDegree.listTail eTape).inO_one.comp_linear hresTapes))))).of_enc_eq
    (encC := eWinFields) (g := fun q : π × (SCfg × List ℕ) × List Bool =>
      let w := restore (ofBits q.2.2) ⟨none, q.2.1.1.workTapes.take (descLen d)⟩
        ⟨none, (sim (winBlockInit d buildWin q).desc (winBlockInit d buildWin q).steps
          (winBlockInit d buildWin q).win).win.tapes.tail⟩
      (w.state, w.tapes)) fun _ => rfl).snd'
  have hheadLeft : ComputableInO (fun t : Tape => t.left) eTape (encList eSym)
      (fun t => (eTape t).length) (fun t => (eTape t).length) :=
    ((ComputableInO.of_eq (encIn := eTape) (encMid := eTape) fun _ => rfl).of_enc_eq
      (encOut := encProd encIntUnary (encProd (encList eSym) (encList eSym)))
      (g := fun t : Tape => (t.head, t.left, t.right)) fun _ => rfl).snd'.fst'
  have hunaryLin : ComputableInO (fun n : ℕ => n) encUnary encNat
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa [encUnary_apply] using ComputableInO.unaryToNat
  have hleftLenNat := hunaryLin.comp_linear ((ComputableInO.listLengthUnary eSym).comp_linear
    (hheadLeft.comp_linear ((ComputableInO.headD' (enc := eTape) ⟨0, [], []⟩).comp_linear
      hresTapes)))
  have hnextPos := (ComputableInO.of_linear ComputableInDegree.natSub).comp_linear
    (((ComputableInO.of_linear ComputableInDegree.natAdd).comp_linear
      (hpos.prod hleftLenNat)).prod hBnat)
  have hnextCfg := (hsimP.fst'.fst'.prod (hnextPos.prod hnextWork)).of_enc_eq (encOut := eCfg)
    (g := fun q => (winBlockStep d buildWin q).1) fun _ => rfl
  have hall := (hnextCfg.prod (hout.listAppend' hsimP.snd')).of_enc_eq
    (g := winBlockStep d buildWin) fun _ => rfl
  refine (fun hb => hall.mono (200000 * (descLen d + 2) ^ 2) hb hb) fun q => ?_
  set B := ofBits q.2.2
  set M := maxWinVal (winBlockInit d buildWin q).win
  set Q := (2 * descLen d + M + 2) ^ 6 * ((B + 1) * (Nat.log 2 (B + 1) + 1))
  set W_sim := sim d B (winBlockInit d buildWin q).win
  set X_in := (eInB q).length
  set E := X_in + T_win (q.1, q.2.1.1.inputPos, B) + Q + 1
  have hsol : (eSol W_sim).length ≤ 2000 * ((descLen d + 2) * Q) := by
    have hwin : (eWin W_sim.win).length ≤
        winBound (descLen d) (descLen d + M) 1 (2 * B + 1 + 2 * B) :=
      length_eWin_le
        ((winv_winBlockInit d buildWin hcells q).sim (hDB := by dsimp only [winBlockInit]; omega) B)
    have hmul1 : (2 * descLen d + M + 2) * (B + 1) ≤ Q :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hwb : winBound (descLen d) (descLen d + M) 1 (2 * B + 1 + 2 * B) ≤
        500 * ((descLen d + 2) * Q) := by
      have h1 : 4 * 1 + 4 * (2 * B + 1 + 2 * B) * (2 * (descLen d + M) + 3) + 9 ≤
          100 * ((2 * descLen d + M + 2) * (B + 1)) := by nlinarith
      have h2 := Nat.mul_le_mul (show descLen d + 1 ≤ descLen d + 2 by omega) (h1.trans
        (Nat.mul_le_mul_left 100 hmul1))
      have h3 : descLen d + 2 ≤ (descLen d + 2) * Q :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.one_le_pow _ _ (by omega))
          (Nat.mul_pos (Nat.succ_pos B) (Nat.succ_pos _)))
      unfold winBound
      linarith
    have hout_e : (encList encUnary W_sim.out).length ≤ (descLen d + 2) * Q :=
      ((length_encList_sim_out_le d B _).trans
        (show B * (2 * descLen d + 1) ≤ (2 * descLen d + M + 2) * (B + 1) by nlinarith)).trans
        (hmul1.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have h1le : 1 ≤ (descLen d + 2) * Q := Nat.mul_pos (by omega)
      (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.mul_pos (Nat.succ_pos B) (Nat.succ_pos _)))
    rw [eSol_apply, eSolFields, length_encProd (enc₁ := eWin)]
    dsimp only
    omega
  have hB_le : B ≤ Q := (Nat.le_succ B).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))))
  have hts_e : (encList eTape (q.2.1.1.workTapes.take (descLen d))).length ≤ X_in :=
    (length_encList_take_le eTape q.2.1.1.workTapes (descLen d)).trans
      (by enc_len [X_in, eInB, eCfgOut, eCfg_apply])
  have hres_tail_e : (encList eTape W_sim.win.tapes.tail).length ≤ (eSol W_sim).length :=
    (length_encList_sublist eTape (List.tail_sublist _)).trans
      (by enc_len [eSol_apply, eSolFields, eWin_apply, eWinFields])
  have hnone_len : (eSym none).length = 0 := by simp [eSym, encOption_none]
  have hrest_in : (encProd encUnary (encProd eWin eWin)
      (B, ⟨none, q.2.1.1.workTapes.take (descLen d)⟩, ⟨none, W_sim.win.tapes.tail⟩)).length + 1 ≤
      4000 * (descLen d + 2) * E := by
    have hE : X_in + Q + 1 ≤ E := by dsimp only [E]; omega
    simp only [eWin_apply, eWinFields, length_encProd, encUnary_apply, List.length_replicate,
      hnone_len]
    nlinarith only [hB_le, hts_e, hres_tail_e, hsol, hE]
  have hrest_mul : ((q.2.1.1.workTapes.take (descLen d)).length + 1) *
      ((encProd encUnary (encProd eWin eWin)
        (B, ⟨none, q.2.1.1.workTapes.take (descLen d)⟩, ⟨none, W_sim.win.tapes.tail⟩)).length + 1) ≤
      4000 * ((descLen d + 2) ^ 2 * E) :=
    (Nat.mul_le_mul (show (q.2.1.1.workTapes.take (descLen d)).length + 1 ≤ descLen d + 2 by
      rw [List.length_take]; omega) hrest_in).trans_eq (by ring)
  have hbase_D2 : E ≤ (descLen d + 2) ^ 2 * E :=
    Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))
  have hmul_assoc :
      200000 * (descLen d + 2) ^ 2 * E = 200000 * ((descLen d + 2) ^ 2 * E) := by ring
  have hgoal_eq : (descLen d + (descLen d + M) + 2) = 2 * descLen d + M + 2 := by omega
  clear hsim hsimP hresTapes hnextWork hheadLeft hunaryLin hleftLenNat hnextPos hnextCfg
    hall htsCl hBnat hBU hsnd hout hpos hrest_in
  dsimp only [Function.comp_apply, eInB] at hrest_mul hbase_D2 hts_e ⊢
  simp only [show (encProd eP (encProd eCfgOut encBits) q).length = X_in from rfl,
    show (winBlockInit d buildWin q).desc = d from rfl,
    show (winBlockInit d buildWin q).steps = B from rfl,
    show ofBits q.2.2 = B from rfl,
    show sim d B (winBlockInit d buildWin q).win = W_sim from rfl, hgoal_eq]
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

private structure HonestWinCfg (d : Desc) (x : List ℕ) (V : ℕ → Set ℤ) (Pval : Option ℕ → Prop)
    (j : ℕ) (s : SCfg × List ℕ) : Prop where
  state : s.1.state = ((stepOut d x)^[j] (init d, [])).1.state
  inputPos : s.1.inputPos = ((stepOut d x)^[j] (init d, [])).1.inputPos
  tapesLen : s.1.workTapes.length = ((stepOut d x)^[j] (init d, [])).1.workTapes.length
  output : s.2 = ((stepOut d x)^[j] (init d, [])).2
  heads : ∀ t ∈ s.1.workTapes, t.head = 0
  vals : ∀ t ∈ s.1.workTapes, ∀ o ∈ t.left ++ t.right, Pval o
  agr : ∀ (k : ℕ) W t, s.1.workTapes[k]? = some W →
    ((stepOut d x)^[j] (init d, [])).1.workTapes[k]? = some t →
    ∀ z : ℤ, cellAt W z = cellAt t z
  cov : ∀ (k : ℕ) W t, s.1.workTapes[k]? = some W →
    ((stepOut d x)^[j] (init d, [])).1.workTapes[k]? = some t →
    ({ W with head := t.head } : Tape).Covered (V k)

private lemma honestWinCfg_init (d : Desc) (x : List ℕ) (V : ℕ → Set ℤ)
    (Pval : Option ℕ → Prop) :
    HonestWinCfg d x V Pval 0 (init d, []) where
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

private lemma honestWinCfg_step {π : Type} (d : Desc) (buildWin : π × (ℕ × ℕ) → Tape)
    (p : π) (y : List Bool) (V : ℕ → Set ℤ) (Pval : Option ℕ → Prop) (bw : List Bool)
    (hPnone : Pval none)
    (hPwrite : ∀ e ∈ d.table, ∀ ta ∈ e.2.workTapes, ∀ o, ta.1 = some o → Pval o)
    (hspec_in : ∀ pos, pos ≤ y.length + 1 →
      let t := buildWin (p, pos, ofBits bw)
      t.left.length = ofBits bw ∧
      (∀ o ∈ t.left ++ t.right, Pval o) ∧
      ∀ i : ℤ, -(ofBits bw : ℤ) ≤ i → i ≤ ofBits bw →
        cellAt t i = inCell (y.map eBit) (pos + i))
    (hvis : ∀ t (k : ℕ) tp, ((stepOut d (y.map eBit))^[t] (init d, [])).1.workTapes[k]? = some tp →
      tp.head ∈ V k)
    {j : ℕ} {s : SCfg × List ℕ} (hs : HonestWinCfg d (y.map eBit) V Pval j s) :
    HonestWinCfg d (y.map eBit) V Pval (j + ofBits bw) (winBlockStep d buildWin (p, (s, bw))) := by
  set x := y.map eBit
  set B := ofBits bw
  set c := ((stepOut d x)^[j] (init d, [])).1
  have hinv := inv_iterate d x j
  have hst_eq : (if s.1.state.getD 0 ≤ descLen d then s.1.state else none) = s.1.state :=
    ite_eq_left (hs.state ▸ hinv.1.state)
  have hts_eq : s.1.workTapes.take (descLen d) = s.1.workTapes :=
    List.take_of_length_le (hs.tapesLen ▸ hinv.1.tapes)
  have hpos_le : s.1.inputPos ≤ y.length + 1 :=
    hs.inputPos ▸ (by simpa only [x, List.length_map] using hinv.1.inputPos)
  obtain ⟨hinL, hbv, hinA⟩ := hspec_in s.1.inputPos hpos_le
  have hinA' : ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B →
      cellAt (buildWin (p, s.1.inputPos, B)) i = inCell x (c.inputPos + i) :=
    hs.inputPos ▸ hinA
  obtain ⟨hout_eq, hst_out, hlen_out, hpos_out, hagr_out⟩ :=
    sim_block_spec d x B c (buildWin (p, s.1.inputPos, B)) s.1.workTapes hs.tapesLen (by omega)
      hinA' hs.agr
  have hcov := sim_block_covered d x B V c (buildWin (p, s.1.inputPos, B)) s.1.workTapes
    hs.tapesLen hinA' hs.agr hs.cov (fun t _ k tp htp => by
      have hiter := congrArg Prod.fst (Windowed.run_add d x j t (init d))
      change ((stepOut d x)^[j + t] (init d, [])).1 = ((stepOut d x)^[t] (c, [])).1 at hiter
      exact hvis (j + t) k tp (hiter.symm ▸ htp))
  have hrun : (stepOut d x)^[j + B] (init d, []) =
      (((stepOut d x)^[B] (c, [])).1, ((stepOut d x)^[j] (init d, [])).2 ++
        ((stepOut d x)^[B] (c, [])).2) := Windowed.run_add d x j B (init d)
  set w0 : Win := ⟨c.state, buildWin (p, s.1.inputPos, B) :: s.1.workTapes.map (cut B)⟩
  have hprob : winBlockInit d buildWin (p, (s, bw)) = ⟨d, B, w0⟩ := by
    simp only [winBlockInit]
    rw [hst_eq, hts_eq, hs.state]
  have hsim_vals : ∀ tp ∈ (sim d B w0).win.tapes, ∀ o ∈ tp.left ++ tp.right, Pval o :=
    sim_cells d Pval hPnone hPwrite B w0 fun tp htp a ha => by
      simp only [w0, List.mem_cons, List.mem_map] at htp
      rcases htp with rfl | ⟨t₀, ht₀, rfl⟩
      · exact hbv a ha
      · simp only [cut, List.mem_append] at ha
        rcases ha with ha | ha
        · exact hs.vals t₀ ht₀ a (List.mem_append_left _ (List.mem_of_mem_take ha))
        · exact hs.vals t₀ ht₀ a (List.mem_append_right _ (List.mem_of_mem_take ha))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [winBlockStep, hts_eq, hprob, hrun] using hst_out
  · simp only [winBlockStep, hts_eq, hprob, hrun]
    rw [hinL] at hpos_out
    have hpos' : (((sim d B w0).win.tapes.headD ⟨0, [], []⟩).left.length : ℤ) + c.inputPos =
        (B : ℤ) + ((stepOut d x)^[B] (c, [])).1.inputPos := hpos_out
    have hspos : s.1.inputPos = c.inputPos := hs.inputPos
    change s.1.inputPos + ((sim d B w0).win.tapes.headD ⟨0, [], []⟩).left.length - B =
      ((stepOut d x)^[B] (c, [])).1.inputPos
    omega
  · simp only [winBlockStep, hts_eq, hprob, hrun, List.length_zipWith, List.length_tail]
    have hlen_run : ((stepOut d x)^[B] (c, [])).1.workTapes.length = c.workTapes.length :=
      Windowed.length_workTapes_run d x B c
    have hlen_w : (sim d B w0).win.tapes.length = c.workTapes.length + 1 := hlen_out
    have hts_c : s.1.workTapes.length = c.workTapes.length := hs.tapesLen
    change min s.1.workTapes.length ((sim d B w0).win.tapes.length - 1) =
      ((stepOut d x)^[B] (c, [])).1.workTapes.length
    omega
  · simp only [winBlockStep, hts_eq, hprob, hrun, hs.output, hout_eq]
  · intro t ht
    simp only [winBlockStep, B, hts_eq, hprob] at ht
    obtain ⟨_, h⟩ := List.mem_iff_getElem?.mp ht
    obtain ⟨_, _, _, _, rfl⟩ := List.getElem?_zipWith_eq_some.mp h
    rfl
  · intro t ht o ho
    simp only [winBlockStep, B, hts_eq, hprob] at ht
    obtain ⟨_, h⟩ := List.mem_iff_getElem?.mp ht
    obtain ⟨W₀, I, hW₀, hI, rfl⟩ := List.getElem?_zipWith_eq_some.mp h
    simp only [paste, List.mem_append] at ho
    rcases ho with (ho | ho) | (ho | ho)
    · exact hsim_vals I (List.mem_of_mem_tail (List.mem_of_getElem? hI)) o
        (List.mem_append_left _ ho)
    · exact hs.vals W₀ (List.mem_of_getElem? hW₀) o
        (List.mem_append_left _ (List.mem_of_mem_drop ho))
    · exact hsim_vals I (List.mem_of_mem_tail (List.mem_of_getElem? hI)) o
        (List.mem_append_right _ ho)
    · exact hs.vals W₀ (List.mem_of_getElem? hW₀) o
        (List.mem_append_right _ (List.mem_of_mem_drop ho))
  · simpa only [winBlockStep, B, hts_eq, hprob, hrun] using hagr_out
  · simpa only [winBlockStep, B, hts_eq, hprob, hrun] using hcov

private lemma honestWinCfg_iterate {π : Type} (d : Desc) (buildWin : π × (ℕ × ℕ) → Tape)
    (p : π) (y : List Bool) (V : ℕ → Set ℤ) (Pval : Option ℕ → Prop) (bw : List Bool)
    (hPnone : Pval none)
    (hPwrite : ∀ e ∈ d.table, ∀ ta ∈ e.2.workTapes, ∀ o, ta.1 = some o → Pval o)
    (hspec_in : ∀ pos, pos ≤ y.length + 1 →
      let t := buildWin (p, pos, ofBits bw)
      t.left.length = ofBits bw ∧
      (∀ o ∈ t.left ++ t.right, Pval o) ∧
      ∀ i : ℤ, -(ofBits bw : ℤ) ≤ i → i ≤ ofBits bw →
        cellAt t i = inCell (y.map eBit) (pos + i))
    (hvis : ∀ t (k : ℕ) tp, ((stepOut d (y.map eBit))^[t] (init d, [])).1.workTapes[k]? = some tp →
      tp.head ∈ V k) (i : ℕ) :
    HonestWinCfg d (y.map eBit) V Pval (ofBits bw * i)
      ((fun s => winBlockStep d buildWin (p, (s, bw)))^[i] (init d, [])) := by
  induction i with
  | zero => exact honestWinCfg_init d (y.map eBit) V Pval
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ]
    exact honestWinCfg_step d buildWin p y V Pval bw hPnone hPwrite hspec_in hvis ih

private lemma inputPos_run_le (d : Desc) (x : List ℕ) (k : ℕ) :
    (Universal.run d x k).inputPos ≤ k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : Universal.run d x (k + 1) = (Universal.step d x (Universal.run d x k)).1 := by
      rw [Universal.run, Function.iterate_succ_apply']; rfl
    rw [hstep]
    unfold Universal.step
    split
    · exact ih.trans (Nat.le_succ _)
    · split
      · exact ih.trans (Nat.le_succ _)
      · rename_i e _
        simp only [Act.apply, moveInput]
        split <;> first | omega | (split_ifs <;> omega)

private lemma length_honestWinCfg_le {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (M : MultiTapeTM k Bool State) {y : List Bool} {b : Bool} {T S : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T S)
    (hstate : (Universal.run (desc eS eBit M) (y.map eBit) T).state = none)
    {j : ℕ} {s : SCfg × List ℕ}
    (hs : HonestWinCfg (desc eS eBit M) (y.map eBit)
      (fun i => (Universal.visited (desc eS eBit M) (y.map eBit) T i : Set ℤ))
      (fun o => o.getD 0 ≤ descLen (desc eS eBit M) + 2) j s) :
    (eCfgOut s).length ≤
      (40 * descLen (desc eS eBit M) ^ 2 + 200 * descLen (desc eS eBit M) + 100) *
        (S + min y.length.size T.size + 2) := by
  set d := desc eS eBit M
  set D := descLen d
  have hinv := inv_iterate d (y.map eBit) j
  have hsp : simSpace d (y.map eBit) T ≤ S :=
    (simSpace_desc eS eBit M y T).trans_le (space_le_of_runsInSpace hM.2.2 T)
  have hcells : ∀ tp ∈ s.1.workTapes, tp.left.length + tp.right.length ≤ S := by
    intro tp htp
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem htp
    have hidx' : idx < (Universal.run d (y.map eBit) j).workTapes.length := hs.tapesLen ▸ hidx
    have hcov := hs.cov idx s.1.workTapes[idx] _ (List.getElem?_eq_getElem hidx)
      (List.getElem?_eq_getElem hidx')
    have hidx_tapes : idx < d.tapes := Universal.length_run_workTapes d (y.map eBit) j ▸ hidx'
    have hcard : (Universal.visited d (y.map eBit) T idx).card ≤ simSpace d (y.map eBit) T :=
      Finset.single_le_sum (f := fun i => (Universal.visited d (y.map eBit) T i).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hidx_tapes)
    exact hcov.length_le.trans (hcard.trans hsp)
  have htapes_e : (encList eTape s.1.workTapes).length ≤
      D * (2 * (2 * (2 * (D + 2) + 3) * S + 8) + 1) := by
    have h1 := length_encList_le eTape s.1.workTapes
      (b := 2 * (2 * (D + 2) + 3) * S + 8) fun tp htp => by
      have hh : tp.head = 0 := hs.heads tp htp
      have hc := hcells tp htp
      have hl := length_cells_le (D := D + 2) fun o ho =>
        hs.vals tp htp o (List.mem_append_left _ ho)
      have hr := length_cells_le (D := D + 2) fun o ho =>
        hs.vals tp htp o (List.mem_append_right _ ho)
      have hm := Nat.mul_le_mul_right (2 * (D + 2) + 3) hc
      simp only [eTape_apply, length_encProd, hh, encIntUnary_zero, List.length_singleton]
      nlinarith
    exact h1.trans (Nat.mul_le_mul_right _ (hs.tapesLen ▸ hinv.1.tapes))
  have hst_e : (eSym s.1.state).length ≤ D + 1 :=
    length_eSym_le (hs.state ▸ hinv.1.state)
  have hpos_e : (encNat s.1.inputPos).length ≤ min y.length.size T.size + 1 := by
    have hp1 : s.1.inputPos ≤ y.length + 1 :=
      hs.inputPos ▸ (by simpa only [List.length_map] using hinv.1.inputPos)
    have hp2 : s.1.inputPos ≤ T + 1 := by
      rw [hs.inputPos]
      rcases le_or_gt j T with hj | hj
      · exact (inputPos_run_le d (y.map eBit) j).trans (by omega)
      · rw [show ((stepOut d (y.map eBit))^[j] (init d, [])).1 = Universal.run d (y.map eBit) j
            from rfl, Universal.run_eq_of_state_eq_none d (y.map eBit) hstate hj.le]
        exact inputPos_run_le d (y.map eBit) T
    have h1 := (length_encNat_mono hp1).trans (length_encNat_add_le y.length 1)
    have h2 := (length_encNat_mono hp2).trans (length_encNat_add_le T 1)
    simp only [length_encNat_eq_size] at h1 h2 ⊢
    omega
  have hout_e : (encList encUnary s.2).length ≤ 2 * D + 1 :=
    hs.output.symm ▸ length_encList_output_stepOut_le eS M hM j
  have hD_le : D * (2 * (2 * (2 * (D + 2) + 3) * S + 8) + 1) ≤
      (16 * D ^ 2 + 60 * D) * S + 17 * D := by nlinarith
  simp only [eCfgOut, length_encProd, eCfg_apply]
  nlinarith

/-- **Soundness of iterated windowed block steps:** whenever `buildWin` faithfully builds the
radius-`ofBits bw` coded input window of `y` around every reachable input head position
`pos ≤ |y| + 1`, `i` iterations of `winBlockStep d buildWin` with block size `ofBits bw` produce
the same emitted output list as `ofBits bw * i` steps of `stepOut d (y.map eBit)`. -/
theorem winBlockStep_iterate_output {π : Type} (d : Desc) (buildWin : π × (ℕ × ℕ) → Tape)
    (p : π) (y : List Bool) (bw : List Bool)
    (hspec_in : ∀ pos, pos ≤ y.length + 1 →
      let t := buildWin (p, pos, ofBits bw)
      t.left.length = ofBits bw ∧
      ∀ i : ℤ, -(ofBits bw : ℤ) ≤ i → i ≤ ofBits bw →
        cellAt t i = inCell (y.map eBit) (pos + i))
    (i : ℕ) :
    ((fun s => winBlockStep d buildWin (p, (s, bw)))^[i] (init d, [])).2 =
      ((stepOut d (y.map eBit))^[ofBits bw * i] (init d, [])).2 :=
  (honestWinCfg_iterate d buildWin p y (fun _ => Set.univ) (fun _ => True) bw trivial
    (fun _ _ _ _ _ _ => trivial)
    (fun pos hpos =>
      let ⟨hL, hinA⟩ := hspec_in pos hpos
      ⟨hL, fun _ _ => trivial, hinA⟩)
    (fun _ _ _ _ => trivial) i).output

/-- **Completeness and size bounds for iterated windowed block steps:** for a machine `M`
computing `[b]` on `y` in time `T` and space `S` and a faithful radius-`ofBits bw` input-window
builder `buildWin` at parameter `p` whose cells are bounded by `descLen d + 2`, every iterate `s_i`
of `winBlockStep (desc eS eBit M) buildWin` satisfies:
1. `s_i.1.inputPos ≤ y.length + 1`,
2. `s_i.2 = ((stepOut (desc eS eBit M) (y.map eBit))^[ofBits bw * i]
     (init (desc eS eBit M), [])).2`,
3. `(eCfgOut s_i).length ≤
     (40 * descLen (desc eS eBit M) ^ 2 + 200 * descLen (desc eS eBit M) + 100) *
       (S + min y.length.size T.size + 2)`, and
4. `winBlockMaxVal (desc eS eBit M) buildWin (p, (s_i, bw)) ≤ descLen (desc eS eBit M) + 2`. -/
theorem winBlockStep_iterate_honest {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (M : MultiTapeTM k Bool State) {π : Type} (buildWin : π × (ℕ × ℕ) → Tape)
    (p : π) {y : List Bool} {b : Bool} {T S : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T S) (bw : List Bool)
    (hspec_in : ∀ pos, pos ≤ y.length + 1 →
      let t := buildWin (p, pos, ofBits bw)
      t.left.length = ofBits bw ∧
      (∀ o ∈ t.left ++ t.right, o.getD 0 ≤ descLen (desc eS eBit M) + 2) ∧
      ∀ i : ℤ, -(ofBits bw : ℤ) ≤ i → i ≤ ofBits bw →
        cellAt t i = inCell (y.map eBit) (pos + i))
    (i : ℕ) :
    let d := desc eS eBit M
    let s_i := (fun s => winBlockStep d buildWin (p, (s, bw)))^[i] (init d, [])
    s_i.1.inputPos ≤ y.length + 1 ∧
    s_i.2 = ((stepOut d (y.map eBit))^[ofBits bw * i] (init d, [])).2 ∧
    (eCfgOut s_i).length ≤
      (40 * descLen d ^ 2 + 200 * descLen d + 100) * (S + min y.length.size T.size + 2) ∧
    winBlockMaxVal d buildWin (p, (s_i, bw)) ≤ descLen d + 2 := by
  dsimp only
  set d := desc eS eBit M
  let V (idx : ℕ) : Set ℤ := (Universal.visited d (y.map eBit) T idx : Set ℤ)
  have hstate : (Universal.run d (y.map eBit) T).state = none := by
    have hsim := congrArg Prod.snd (simulate_desc eS eBit M y T)
    have hhalt : (M.runFrom (M.initCfg y) T).state = none := (hM.runFrom_of_le le_rfl).1
    exact Option.isNone_iff_eq_none.mp
      (by simpa only [simulate, Universal.run, hhalt, Option.isNone_none] using hsim)
  have hvis : ∀ t (idx : ℕ) tp,
      ((stepOut d (y.map eBit))^[t] (init d, [])).1.workTapes[idx]? = some tp →
      tp.head ∈ V idx := by
    intro t idx tp htp
    have hhead : tp.head = Universal.headAt d (y.map eBit) t idx := by
      simp only [Universal.headAt, Universal.run, List.getD_eq_getElem?_getD, htp]
      rfl
    rw [hhead]
    rcases le_or_gt t T with ht | ht
    · exact Universal.visited_mono d (y.map eBit) ht idx
        (Universal.headAt_mem d (y.map eBit) t idx)
    · dsimp only [V]
      rw [← Universal.visited_eq_of_state_eq_none d (y.map eBit) hstate ht.le idx]
      exact Universal.headAt_mem d (y.map eBit) t idx
  have hiter := honestWinCfg_iterate d buildWin p y V (fun o => o.getD 0 ≤ descLen d + 2) bw
    (by simp only [Option.getD_none]; omega)
    (fun e he ta hta o ho => by
      have h := write_le he hta
      rw [ho, Option.getD_some] at h
      exact h.trans (Nat.le_add_right _ 2))
    hspec_in hvis i
  set s_i := (fun s => winBlockStep d buildWin (p, (s, bw)))^[i] (init d, [])
  have hpos_le : s_i.1.inputPos ≤ y.length + 1 := by
    rw [hiter.inputPos]
    simpa only [List.length_map] using (inv_iterate d (y.map eBit) (ofBits bw * i)).1.inputPos
  refine ⟨hpos_le, hiter.output, length_honestWinCfg_le eS M hM hstate hiter, ?_⟩
  unfold winBlockMaxVal maxWinVal
  refine listMax_le fun tp htp => ?_
  simp only [winBlockInit, List.mem_cons, List.mem_map] at htp
  rcases htp with rfl | ⟨t₀, ht₀, rfl⟩
  · have hbv := (hspec_in s_i.1.inputPos hpos_le).2.1
    exact max_le
      (listMax_le fun o ho => hbv o (List.mem_append_left _ ho))
      (listMax_le fun o ho => hbv o (List.mem_append_right _ ho))
  · have ht₀_mem := List.mem_of_mem_take ht₀
    exact max_le
      (listMax_le fun o ho =>
        hiter.vals t₀ ht₀_mem o (List.mem_append_left _ (List.mem_of_mem_take ho)))
      (listMax_le fun o ho =>
        hiter.vals t₀ ht₀_mem o (List.mem_append_right _ (List.mem_of_mem_take ho)))

/-! ### Textbook time–space speedup theorems -/

variable {α : Type} {enc : α ↪ List Bool}

/-- **Windowed speedup with an arbitrary block split `(m, B)`.** If `t n ≤ m n * B n` and
`(m n + 1) · (min (s n) (t n) + min (log n) (log (t n)) + 2) + (B n + 1) · (log (B n) + 1) =`
`O(τ n)`, then `TISP enc t s ⊆ Σ₂TIME enc τ`. -/
theorem TISP_subset_SigmaTwoTIME_of_split {t s m B τ : ℕ → ℕ}
    (hsplit : ∀ n, t n ≤ m n * B n)
    (hτ : ∃ C, ∀ n, (m n + 1) * (min (s n) (t n) + min n.size (t n).size + 2) +
      (B n + 1) * ((B n).size + 1) ≤ C * τ n + C) :
    TISP enc t s ⊆ SigmaTwoTIME enc τ := by
  obtain ⟨C, hC⟩ := hτ
  intro A hA
  obtain ⟨c, ⟨k, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp hA
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d := desc eS eBit M
  let D := descLen d
  rw [show A = {a | indicator A a = true} from Set.ext (indicator_eq_iff.mp rfl)]
  let buildWin : WinIn × (ℕ × ℕ) → Tape := fun q => buildInWin q.1 q.2.1 q.2.2
  let T_win : WinIn × (ℕ × ℕ) → ℕ := fun q =>
    (encProd encWinIn (encProd encNat encNat) q).length + q.1.len + q.2.2
  refine mem_SigmaTwoTIME_of_chain (eS := eCfgOut) (t := τ) (P := fun a => mkWinIn (enc a))
    (s₀ := (init d, [])) (next := winBlockStep d buildWin)
    (mkWinIn_inO.comp_linear (ComputableInO.of_eq (encMid := encBits) fun _ => rfl))
    ((winBlockStep_inO d buildWin T_win buildInWin_inO buildInWin_cells).prod
      (ComputableInO.const (encMid := encBool) true))
    (winBlockGoal_inO (eP := encWinIn)) ?_ ?_
  · -- Soundness
    intro a bw m0 h
    have hout := winBlockStep_iterate_output d buildWin (mkWinIn (enc a)) (enc a) bw
      (fun pos hpos =>
        let ⟨hL, _, _, _, hinA⟩ := buildInWin_spec (enc a) hpos (ofBits bw); ⟨hL, hinA⟩) m0
    have hsim : ((stepOut d ((enc a).map eBit))^[ofBits bw * m0] (init d, [])).2 =
        (M.runFrom (M.initCfg (enc a)) (ofBits bw * m0)).output.map eBit := by
      simpa only [simulate] using
        congrArg Prod.fst (simulate_desc eS eBit M (enc a) (ofBits bw * m0))
    dsimp only at h
    rw [hout, hsim] at h
    obtain ⟨b, hb, h1⟩ := List.map_eq_singleton_iff.mp (of_decide_eq_true h).symm
    have hbg : b = indicator A a :=
      (List.cons.inj ((hb ▸ (hM a).output_runFrom_prefix (ofBits bw * m0)).eq_of_length rfl)).1
    change indicator A a = true
    rw [← hbg]
    cases b <;> first | exact absurd h1 (by decide) | rfl
  · -- Completeness
    let Kcfg := 40 * D ^ 2 + 200 * D + 100
    let Ksim := (3 * D + 4) ^ 6
    let Km := (k + 1) * (2 * c + 5)
    let Kbig := 8 * Kcfg * Km + (Ksim + 8) * (2 * c + 5) ^ 2 + 2000
    let Ktot := Kbig * C + 2000
    refine ⟨Ktot, fun a (ha : indicator A a = true) => ?_⟩
    set n := (enc a).length
    set T_a := c * (t n + 1)
    set S_a := min (c * (s n + 1)) (k * T_a + k) with hS_a
    set B_a := c * (B n + 1)
    set m_a := m n + 1
    set W_n := min (s n) (t n) + min n.size (t n).size + 2
    let f : SCfg × List ℕ → SCfg × List ℕ :=
      fun s => winBlockStep d buildWin (mkWinIn (enc a), (s, B_a.bits))
    have hMa : M.ComputesInTimeAndSpace (enc a) [indicator A a] T_a S_a := by
      rcases min_cases (c * (s n + 1)) (k * T_a + k) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [hS_a, he]
      exacts [hM a, (hM a).space_linear]
    have hTB : T_a ≤ B_a * m_a := by
      dsimp only [T_a, B_a, m_a]
      nlinarith [hsplit n]
    have hob : ofBits B_a.bits = B_a := Nat.foldr_bit_bits B_a
    have hhon (i : ℕ) := winBlockStep_iterate_honest eS M buildWin (mkWinIn (enc a)) hMa B_a.bits
      (fun pos hpos =>
        let ⟨hL, _, _, hbv, hinA⟩ := buildInWin_spec (enc a) hpos (ofBits B_a.bits)
        ⟨hL, fun o ho => (hbv o ho).trans (Nat.le_add_left 2 _), hinA⟩) i
    have hwin_le : (encWinIn (mkWinIn (enc a))).length ≤ 100 * (n + 1) :=
      length_encWinIn_mkWinIn (enc a)
    have hB_bits : B_a.bits.length ≤ B_a + 1 :=
      (Nat.size_eq_bits_len B_a ▸ Nat.size_le_self B_a).trans (Nat.le_succ B_a)
    have hsize_mul (u : ℕ) : (c * (u + 1) + 1).size + 1 ≤ (2 * c + 5) * (u.size + 1) :=
      (Nat.add_le_add_right (Nat.size_le_size (show c * (u + 1) + 1 ≤
          (c + 1) * (u + 1) ^ 1 + (c + 1) by nlinarith)) 1).trans
        (by simpa only [show 2 * (c + 1) + 1 + 2 = 2 * c + 5 by omega] using
          size_mul_pow_add_le (c + 1) 1 u)
    have hlog_B : Nat.log 2 (B_a + 1) + 1 ≤ (2 * c + 5) * ((B n).size + 1) :=
      (Nat.add_le_add_right
        (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero B_a) (Nat.lt_size_self (B_a + 1))).le 1).trans
        (hsize_mul (B n))
    have hSa : S_a + min n.size T_a.size + 2 ≤ Km * W_n := by
      have hKm1 : k * c + k + 1 ≤ Km := by dsimp only [Km]; nlinarith
      have hKm2 : 2 * c + 5 ≤ Km := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      have hS1 : S_a + 1 ≤ Km * (min (s n) (t n) + 1) := by
        rw [hS_a, ← min_add_add_right, ← min_add_add_right, mul_min_of_nonneg _ _ (Nat.zero_le _)]
        refine min_le_min (by nlinarith) ?_
        dsimp only [T_a]
        nlinarith [Nat.mul_le_mul_right (t n + 1) hKm1]
      have hTsz : min n.size T_a.size + 1 ≤ Km * (min n.size (t n).size + 1) := by
        rw [← min_add_add_right, ← min_add_add_right, mul_min_of_nonneg _ _ (Nat.zero_le _)]
        exact min_le_min (Nat.le_mul_of_pos_left _ (by omega))
          ((Nat.add_le_add_right (Nat.size_le_size (Nat.le_succ T_a)) 1).trans
            ((hsize_mul (t n)).trans (Nat.mul_le_mul_right _ hKm2)))
      dsimp only [W_n]
      linarith
    have hBprod : (B_a + 1) * (Nat.log 2 (B_a + 1) + 1) ≤
        (2 * c + 5) ^ 2 * ((B n + 1) * ((B n).size + 1)) := by
      have h1 : B_a + 1 ≤ (2 * c + 5) * (B n + 1) := by dsimp only [B_a]; nlinarith only
      exact (Nat.mul_le_mul h1 hlog_B).trans_eq (by ring)
    have hB_le_prod : B_a + 1 ≤ (2 * c + 5) ^ 2 * ((B n + 1) * ((B n).size + 1)) :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hBprod
    have hS_le_m : S_a + min n.size T_a.size + 2 ≤ Km * (m_a * W_n) :=
      hSa.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have hKbig_cert : 8 * (Kcfg * (Km * (m_a * W_n))) +
        (Ksim + 8) * ((2 * c + 5) ^ 2 * ((B n + 1) * ((B n).size + 1))) ≤
        (Kbig * C) * τ n + Kbig * C := by
      have h1 : Kbig * (m_a * W_n + (B n + 1) * ((B n).size + 1)) ≤
          (Kbig * C) * τ n + Kbig * C := (Nat.mul_le_mul_left Kbig (hC n)).trans_eq (by ring)
      have hK2 := Nat.mul_le_mul_right (m_a * W_n)
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _) : 8 * Kcfg * Km ≤ Kbig)
      have hK3 := Nat.mul_le_mul_right ((B n + 1) * ((B n).size + 1))
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _) : (Ksim + 8) * (2 * c + 5) ^ 2 ≤ Kbig)
      linarith
    have hKtot_tau : (Kbig * C) * τ n ≤ Ktot * τ n :=
      Nat.mul_le_mul_right (τ n) (Nat.le_add_right _ _)
    have hKbig_lin : 1600 * (n + 1) + 8 * (Kcfg * (Km * (m_a * W_n))) +
        (Ksim + 8) * ((2 * c + 5) ^ 2 * ((B n + 1) * ((B n).size + 1))) ≤
        Ktot * (n + τ n) + Ktot := by
      linarith [hKbig_cert, hKtot_tau,
        Nat.mul_le_mul_right n (show 1600 ≤ Ktot from Nat.le_add_left_of_le (by decide)),
        show Kbig * C + 1600 ≤ Ktot from Nat.add_le_add_left (by decide) (Kbig * C)]
    refine ⟨B_a.bits, m_a, ?_, fun i hi => ?_, ?_, ?_⟩
    · -- Goal accepts at `m_a`
      dsimp only
      rw [(hhon m_a).2.1, hob]
      have hsim : ((stepOut d ((enc a).map eBit))^[B_a * m_a] (init d, [])).2 =
          (M.runFrom (M.initCfg (enc a)) (B_a * m_a)).output.map eBit := by
        simpa only [simulate] using congrArg Prod.fst (simulate_desc eS eBit M (enc a) (B_a * m_a))
      rw [hsim, ((hM a).runFrom_of_le hTB).2, ha]
      rfl
    · -- Single block step cost
      dsimp only
      have hq_mul : (2 * D + winBlockMaxVal d buildWin (mkWinIn (enc a), f^[i] (init d, []),
            B_a.bits) + 2) ^ 6 * ((B_a + 1) * (Nat.log 2 (B_a + 1) + 1)) ≤
            Ksim * ((2 * c + 5) ^ 2 * ((B n + 1) * ((B n).size + 1))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left
          (by have hM_le : winBlockMaxVal d buildWin (mkWinIn (enc a), f^[i] (init d, []),
                B_a.bits) ≤ D + 2 := (hhon i).2.2.2; omega) 6) hBprod
      have hcfg_i : (eCfgOut (f^[i] (init d, []))).length ≤ Kcfg * (Km * (m_a * W_n)) :=
        (hhon i).2.2.1.trans (Nat.mul_le_mul_left _ hS_le_m)
      have hpos_e : (encNat (f^[i] (init d, [])).1.inputPos).length ≤ n + 1 :=
        (length_encNat_mono (hhon i).1).trans (length_encNat_le_self (n + 1))
      have hB_e := length_encNat_le_self B_a
      have hdist := Nat.add_mul Ksim 8 ((2 * c + 5) ^ 2 * ((B n + 1) * ((B n).size + 1)))
      have hmk : (mkWinIn (enc a)).len = n + 1 := rfl
      rw [show descLen d = D from rfl, hob]
      enc_len [T_win, f] at hq_mul hcfg_i hpos_e ⊢
    · -- Final goal test cost
      have hcfg_m : (eCfgOut (f^[m_a] (init d, []))).length ≤ Kcfg * (Km * (m_a * W_n)) :=
        (hhon m_a).2.2.1.trans (Nat.mul_le_mul_left _ hS_le_m)
      enc_len [f] at hcfg_m ⊢
    · -- Existential certificate length
      have hl := length_encList_le eCfgOut ((List.range m_a).map fun i => f^[i + 1] (init d, []))
        (b := Kcfg * (S_a + min n.size T_a.size + 2)) fun x hx => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact (hhon (i + 1)).2.2.1
      rw [List.length_map, List.length_range] at hl
      have hl' : m_a * (2 * (Kcfg * (S_a + min n.size T_a.size + 2)) + 1) ≤
          3 * (Kcfg * (Km * (m_a * W_n))) := by
        have h1 : 1 ≤ Kcfg * (S_a + min n.size T_a.size + 2) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        exact (Nat.mul_le_mul_left m_a ((by linarith only [h1] :
          2 * (Kcfg * (S_a + min n.size T_a.size + 2)) + 1 ≤
            3 * (Kcfg * (S_a + min n.size T_a.size + 2))).trans
          (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left Kcfg hSa)))).trans_eq (by ring)
      have h2B : 2 * (B_a + 1) ≤
          (Ksim + 8) * ((2 * c + 5) ^ 2 * ((B n + 1) * ((B n).size + 1))) :=
        (Nat.mul_le_mul_left 2 hB_le_prod).trans (Nat.mul_le_mul_right _ (by omega))
      have hKtot_1 : Kbig * C + 1 ≤ Ktot := Nat.add_le_add_left (by decide : 1 ≤ 2000) _
      enc_len [f] at hl ⊢

/-- **A windowed speedup step toward the textbook `TISP(t, s) ⊆ Σ₂TIME(√(t s))`** of
[Kannan1984], [AroraBarak09, §5.4], and [FortnowLiptonVanMelkebeekViglas2005, Lemma 3.1], not that
statement: proves
`TISP(t, s) ⊆ Σ₂TIME((√((t + 1) · (min s t + min (log n) (log t) + 2)) + 1) · (log t + 1))`
by balancing `m = ⌊√((t + 1) / (min s t + min (log n) (log t) + 2))⌋ + 1` blocks of
`B = ⌈t / m⌉` steps under `TISP_subset_SigmaTwoTIME_of_split`. The bound retains a logarithmic
factor `log t`; the exact `√(t s)` bound remains open in
[#2896](https://github.com/cslib-community/cslib-frontier/issues/2896). -/
theorem TISP_subset_SigmaTwoTIME_windowed {t s τ : ℕ → ℕ}
    (hτ : ∃ C, ∀ n,
      (Nat.sqrt ((t n + 1) * (min (s n) (t n) + min n.size (t n).size + 2)) + 1) *
        ((t n).size + 1) ≤ C * τ n + C) :
    TISP enc t s ⊆ SigmaTwoTIME enc τ := by
  obtain ⟨C, hC⟩ := hτ
  let W (n : ℕ) : ℕ := min (s n) (t n) + min n.size (t n).size + 2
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
  have hW_le : W n ≤ 2 * (R + 1) := by
    have hts : (t n).size ≤ t n := Nat.size_le_self (t n)
    have hWt : W n ≤ 2 * (t n + 1) := by dsimp only [W]; omega
    by_contra h
    have := Nat.lt_succ_sqrt ((t n + 1) * W n)
    nlinarith
  have hR_le : R + 1 ≤ (R + 1) * ((t n).size + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hm_prod : (m n + 1) * W n ≤ R + 2 * W n := by dsimp only [m]; nlinarith
  have hCn := hC n
  dsimp only [W] at hm_prod hW_le ⊢
  nlinarith

/-- Combine two power bounds `x ^ D ≤ C₀ * (y + 1) ^ E` and `(y + 1) ^ P ≤ C₁ * (z + 1) ^ Q`
with `E * Q ≤ P * D` into a linear bound `x ≤ (C₀ + 1) * (C₁ + 1) * (z + 1)`. -/
private theorem le_mul_of_pow_le_of_pow_le {x y z C₀ C₁ D E P Q : ℕ}
    (hD : 0 < D) (hQ : 0 < Q)
    (hx : x ^ D ≤ C₀ * (y + 1) ^ E) (hz : (y + 1) ^ P ≤ C₁ * (z + 1) ^ Q) (hEP : E * Q ≤ P * D) :
    x ≤ (C₀ + 1) * (C₁ + 1) * (z + 1) := by
  refine (Nat.pow_le_pow_iff_left (Nat.mul_pos hD hQ).ne').mp ?_
  have h1 : x ^ (D * Q) ≤ C₀ ^ Q * (y + 1) ^ (E * Q) := by
    rw [pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left hx Q
  have h2 : (y + 1) ^ (E * Q) ≤ C₁ ^ D * (z + 1) ^ (D * Q) :=
    calc (y + 1) ^ (E * Q) ≤ ((y + 1) ^ P) ^ D := by
          rw [← pow_mul]; exact Nat.pow_le_pow_right (Nat.succ_pos y) hEP
      _ ≤ (C₁ * (z + 1) ^ Q) ^ D := Nat.pow_le_pow_left hz D
      _ = C₁ ^ D * (z + 1) ^ (D * Q) := by rw [mul_pow, ← pow_mul, Nat.mul_comm Q D]
  have hC0 : C₀ ^ Q ≤ (C₀ + 1) ^ (D * Q) :=
    (Nat.pow_le_pow_left (Nat.le_succ C₀) Q).trans
      (Nat.pow_le_pow_right (Nat.succ_pos C₀) (Nat.le_mul_of_pos_left Q hD))
  have hC1 : C₁ ^ D ≤ (C₁ + 1) ^ (D * Q) :=
    (Nat.pow_le_pow_left (Nat.le_succ C₁) D).trans
      (Nat.pow_le_pow_right (Nat.succ_pos C₁) (Nat.le_mul_of_pos_right D hQ))
  calc x ^ (D * Q) ≤ (C₀ ^ Q * C₁ ^ D) * (z + 1) ^ (D * Q) :=
        (h1.trans (Nat.mul_le_mul_left _ h2)).trans_eq (by ring)
    _ ≤ ((C₀ + 1) ^ (D * Q) * (C₁ + 1) ^ (D * Q)) * (z + 1) ^ (D * Q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hC0 hC1)
    _ = ((C₀ + 1) * (C₁ + 1) * (z + 1)) ^ (D * Q) := by rw [mul_pow, mul_pow]

/-- Power bound for the windowed-speedup `sqrt((t + 1) * (s + |m| + 2)) * (|t| + 1)` term. -/
private lemma windowed_sqrt_term_pow_le {t s : ℕ → ℕ} {C D E F K : ℕ}
    (hD : 0 < D) (ht : ∀ m, t m ^ D ≤ C * (m + 1) ^ E) (hs : ∀ m, s m ^ D ≤ C * (m + 1) ^ F) :
    ∃ C_sq : ℕ, ∀ m : ℕ,
      ((Nat.sqrt ((t m + 1) * (s m + m.size + 2)) + 1) * ((t m).size + 1)) ^ (2 * K * D) ≤
        C_sq * (m + 1) ^ (K * (E + F) + 2) := by
  obtain ⟨C_log1, hC_log1⟩ := Nat.size_pow_le_const_mul (K * D)
  obtain ⟨C_log2, hC_log2⟩ := Nat.size_pow_le_const_mul (2 * K * D)
  have htsize (m : ℕ) : (t m).size + 1 ≤ (2 * (C + 1) + E + 2) * (m.size + 1) :=
    (Nat.add_le_add_right (Nat.size_le_size
      ((le_of_pow_le_mul_pow hD
        ((ht m).trans (Nat.mul_le_mul_left C (Nat.le_self_pow hD.ne' _)))).trans
        (Nat.le_add_right _ (C + 1)))) 1).trans (size_mul_pow_add_le (C + 1) E m)
  let C_t1 := 2 ^ (K * D) * (C ^ K + 1)
  let C_s1 := 2 ^ (K * D) * (C ^ K + 2 ^ (K * D) * C_log1)
  let C_ts := (2 * (C + 1) + E + 2) ^ (2 * K * D) * C_log2
  refine ⟨2 ^ (2 * K * D) * (C_t1 * C_s1 + 1) * C_ts, fun m => ?_⟩
  have hpowK {a b : ℕ} (h : a ^ D ≤ C * (m + 1) ^ b) :
      a ^ (K * D) ≤ C ^ K * (m + 1) ^ (K * b) := by
    rw [show K * D = D * K by ring, pow_mul]
    exact (Nat.pow_le_pow_left h K).trans_eq (by rw [mul_pow, ← pow_mul, Nat.mul_comm b K])
  have hadd1 {a A e k : ℕ} (h : a ^ k ≤ A * (m + 1) ^ e) :
      (a + 1) ^ k ≤ 2 ^ k * (A + 1) * (m + 1) ^ e :=
    (add_pow_le_two_pow_mul _ _ _).trans
      ((Nat.mul_le_mul_left _ (Nat.add_le_add h (show 1 ^ k ≤ (m + 1) ^ e by
        rw [one_pow]; exact Nat.one_le_pow _ _ (Nat.succ_pos m)))).trans_eq (by ring))
  have hs1 : (s m + m.size + 2) ^ (K * D) ≤ C_s1 * (m + 1) ^ (K * F + 1) := by
    have h1 : s m ^ (K * D) ≤ C ^ K * (m + 1) ^ (K * F + 1) :=
      (hpowK (hs m)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ _)))
    have h2 : (m.size + 2) ^ (K * D) ≤ 2 ^ (K * D) * C_log1 * (m + 1) ^ (K * F + 1) :=
      ((Nat.pow_le_pow_left (by omega : m.size + 2 ≤ 2 * (m.size + 1)) _).trans
        ((mul_pow _ _ _).le.trans (Nat.mul_le_mul_left _ (hC_log1 m)))).trans
        ((by rw [pow_one]; ring : 2 ^ (K * D) * (C_log1 * (m + 1)) =
          2 ^ (K * D) * C_log1 * (m + 1) ^ 1).le.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos m) (by omega))))
    exact (by ring_nf : (s m + m.size + 2) ^ (K * D) = (s m + (m.size + 2)) ^ (K * D)).le.trans
      ((add_pow_le_two_pow_mul _ _ _).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)).trans_eq (by dsimp only [C_s1]; ring)))
  have hts : ((t m).size + 1) ^ (2 * K * D) ≤ C_ts * (m + 1) :=
    ((Nat.pow_le_pow_left (htsize m) _).trans_eq (mul_pow _ _ _)).trans
      ((Nat.mul_le_mul_left _ (hC_log2 m)).trans_eq (by dsimp only [C_ts]; ring))
  have h1 : Nat.sqrt ((t m + 1) * (s m + m.size + 2)) ^ (2 * K * D) ≤
      C_t1 * C_s1 * (m + 1) ^ (K * (E + F) + 1) :=
    calc Nat.sqrt ((t m + 1) * (s m + m.size + 2)) ^ (2 * K * D)
        = (Nat.sqrt ((t m + 1) * (s m + m.size + 2)) ^ 2) ^ (K * D) := by
          rw [← pow_mul, show 2 * (K * D) = 2 * K * D by ring]
      _ ≤ (t m + 1) ^ (K * D) * (s m + m.size + 2) ^ (K * D) :=
          (Nat.pow_le_pow_left (by simpa only [sq] using Nat.sqrt_le _) _).trans_eq (mul_pow _ _ _)
      _ ≤ (C_t1 * (m + 1) ^ (K * E)) * (C_s1 * (m + 1) ^ (K * F + 1)) :=
          Nat.mul_le_mul (hadd1 (hpowK (ht m))) hs1
      _ = C_t1 * C_s1 * (m + 1) ^ (K * (E + F) + 1) := by
          rw [show K * (E + F) + 1 = K * E + (K * F + 1) by ring, pow_add]; ring
  exact (mul_pow _ _ _).le.trans
    ((Nat.mul_le_mul (hadd1 h1) hts).trans_eq (by rw [pow_succ]; ring))

/-- **Rational-exponent windowed speedup:** if `t₀ m ^ D ≤ C₀ * (m + 1) ^ E`,
`s₀ m ^ D ≤ C₀ * (m + 1) ^ F` (allowing sublinear space `F < D`), and
`(n + 1) ^ P ≤ C₁ * (τ n + 1) ^ Q` with `(E + F) * Q < 2 * P * D` (strict inequality absorbs the
`log t₀` factor in pure `ℕ`, and forces `0 < D` and `0 < Q`), then
`TISP enc t₀ s₀ ⊆ Σ₂TIME enc τ`. -/
theorem TISP_subset_SigmaTwoTIME_windowed_rpow
    {t₀ s₀ τ : ℕ → ℕ} {C₀ C₁ D E F P Q : ℕ}
    (ht₀ : ∀ m, t₀ m ^ D ≤ C₀ * (m + 1) ^ E) (hs₀ : ∀ m, s₀ m ^ D ≤ C₀ * (m + 1) ^ F)
    (hτ : ∀ n, (n + 1) ^ P ≤ C₁ * (τ n + 1) ^ Q)
    (hstrict : (E + F) * Q < 2 * P * D) :
    TISP enc t₀ s₀ ⊆ SigmaTwoTIME enc τ := by
  have hD : 0 < D := Nat.pos_of_ne_zero fun h => by simp [h] at hstrict
  have hP : 0 < P := Nat.pos_of_ne_zero fun h => by simp [h] at hstrict
  have hQ : 0 < Q := Nat.pos_of_ne_zero fun h => by
    have h1 := hτ C₁
    rw [h, pow_zero, mul_one] at h1
    have h2 : C₁ + 1 ≤ (C₁ + 1) ^ P := by simpa using Nat.pow_le_pow_right (Nat.succ_pos C₁) hP
    omega
  let K := 4 * Q + 4
  obtain ⟨C_sq, hsq1⟩ := windowed_sqrt_term_pow_le (K := K) hD ht₀ hs₀
  have hexp : (K * (E + F) + 2) * Q ≤ P * (2 * K * D) := by
    have h1 := Nat.mul_le_mul_left K (show (E + F) * Q + 1 ≤ 2 * P * D from hstrict)
    have h2 : 2 * Q ≤ K := by dsimp only [K]; omega
    nlinarith
  refine TISP_subset_SigmaTwoTIME_windowed ⟨(C_sq + 1) * (C₁ + 1), fun m => ?_⟩
  have hsq_le := le_mul_of_pow_le_of_pow_le (by positivity : 0 < 2 * K * D) hQ (hsq1 m) (hτ m) hexp
  have hmin : Nat.sqrt ((t₀ m + 1) * (min (s₀ m) (t₀ m) + min m.size (t₀ m).size + 2)) ≤
      Nat.sqrt ((t₀ m + 1) * (s₀ m + m.size + 2)) :=
    Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (by omega))
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right hmin 1)).trans (by linarith)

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
    (P := 8) (Q := 1) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (by decide)

end Cslib.Complexity
