/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compile

/-!
# The increment of a group as a digit procedure

The increment digits of a group (`DescriptorRead.incrementDigits`) are the sum of the
contributions of the numbered descriptors of the group, by the sum tree
(`Turing.CounterProgram.WithCalls.Digits.SumHyp`). Its leaf procedure decodes the descriptor whose
number is in the offset register of the tree into the field registers
(`decodeBody`), asks the contribution procedure, and clears the fields (`clearBody`), by
`Turing.CounterProgram.WithCalls.Digits.setBody`.

## Main results

* `decodedLeaf_digitProc`: the leaf answers the contribution of the descriptor of its offset.
* `DecodeIdx.getD_decoded_of_not_mem`, `DecodeIdx.desc_decoded`, `DecodeIdx.decoded_term`: the
  decoded registers keep the inputs and hold the coefficient of the term.
* `incrementDigits_digitProc`: the doubled sum tree answers the increment digits.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing.CounterProgram Turing.CounterProgram.WithCalls
open Turing.CounterProgram.WithCalls.Digits Turing.MultiTapeTM Cslib.RowCompression

attribute [-simp] List.getD_eq_getElem?_getD

namespace DecodeIdx

variable (R : DecodeIdx) {m : ℕ}

/-- The decoding keeps the registers outside the fields. -/
theorem getD_decoded_of_not_mem {g : List ℕ} {x : ℕ} (hx : x ∉ R.outputs) :
    (R.decoded m g).getD x 0 = g.getD x 0 :=
  getD_writes_of_not_mem (by rwa [fieldsAt, map_fst_fields])

/-- The decoding keeps the descriptor. -/
theorem desc_decoded {g : List ℕ} (h : ∀ x ∈ R.inputs, x ∉ R.outputs) :
    R.desc m (R.decoded m g) = R.desc m g := by
  simp only [desc, inputs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h ⊢
  rw [R.getD_decoded_of_not_mem h.1, R.getD_decoded_of_not_mem h.2.1,
    R.getD_decoded_of_not_mem h.2.2.1]

/-- **The coefficient in the decoded registers**: the numerator, the denominator and the flag of
a negative term, for the parameters in the input registers. -/
theorem decoded_term {g : List ℕ} (hnd : R.outputs.Nodup) :
    let D := R.desc m g
    let a := g.getD R.task 0
    let d := g.getD R.slack 0
    (R.decoded m g).getD R.num 0 = D.scaleNum (g.getD R.prime 0) a d ∧
      (R.decoded m g).getD R.den 0 = D.scaleDen (g.getD R.zeta 0) (g.getD R.margin 0)
        (g.getD R.prime 0) a (g.getD R.walk 0) (g.getD R.budget 0) d ∧
      (R.decoded m g).getD R.neg 0 = if D.negativeTerm a d then 1 else 0 :=
  ⟨R.getD_decoded hnd (by simp [fieldsAt, fields]), R.getD_decoded hnd (by simp [fieldsAt, fields]),
    R.getD_decoded hnd (by simp [fieldsAt, fields])⟩

end DecodeIdx

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The leaf of the increment sum.** If the body at `self` sets the fields of the descriptor
of the global registers around the procedure `d` (`setBody` with `decodeBody` and `clearBody`),
and `d` answers, at the decoded registers of `g`, the digits of `z g` at the descriptor of `g`,
then `self` answers them at `g`. The fields must hold zeros at the start. -/
theorem decodedLeaf_digitProc {m self st d cl pl J D b V L : ℕ} {R : DecodeIdx}
    {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ} {z : List ℕ → Desc m → ℕ → Dig}
    (hself : P.body self = setBody st d cl) (hst : P.body st = decodeBody m R)
    (hcl : P.body cl = clearBody R)
    (hOk : ∀ g, Ok g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧ (∀ o ∈ R.outputs, g.getD o 0 = 0) ∧
      R.Bounded m V g)
    (hout : ∀ o ∈ R.outputs, o < L) (hpl : pl < L) (hplI : pl ∉ R.inputs)
    (hplO : pl ∉ R.outputs) (hJ : J ≤ V) (hG : L * (2 * (encNat V).length + 1) ≤ G)
    (hW : 21 * (2 * (encNat V).length + 1) ≤ W)
    (hd : DigitProc P w W G pl d (fun g' => ∃ g, Ok g ∧ g' = R.decoded m g) x J D b)
    (hxz : ∀ g, Ok g → x (R.decoded m g) = fun t => (z g (R.desc m g) t).val) :
    DigitProc P w W G pl self Ok (fun g t => (z g (R.desc m g) t).val) J D (b + 10) := by
  have h := setBody_digitProc (n := 0) hself
    (decodeBody_setGlobals hst (fun g hg => ⟨(hOk g hg).1, (hOk g hg).2.1, (hOk g hg).2.2.2⟩)
      hout hpl hplI hplO hJ hG hW)
    (clearBody_setGlobals hcl (fun g hg => ⟨(hOk g hg).1, (hOk g hg).2.1, (hOk g hg).2.2.1,
      (hOk g hg).2.2.2.2.2.2.2⟩) hout hpl hplO hJ hG (by omega))
    hd (fun g hg => ⟨g, hg, rfl⟩) (fun g hg => by rw [hxz g hg]; exact isSignedStream_val _)
    (by omega)
  rw [Nat.max_zero] at h
  exact h.congr fun g hg => hxz g hg

/-- **The increment digits as a digit procedure.** If the leaves of a sum tree are the
contributions of the numbered descriptors of the group `j`, its doubling procedure answers the
increment digits, with a tree of depth `u + 1` doubled `u + 1` times, for `u` the binary
logarithm of the number of descriptors. -/
theorem incrementDigits_digitProc {m : ℕ} {a : SumIdx} {pl : ℕ} {Base : List ℕ → Prop}
    {V JL D b Mw J : ℕ} (read : DescriptorRead m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M P' ζBits c margin : ℕ) (σ : EnvData 3) (x j y : ℕ) (ν : Fin 2)
    (h : SumHyp P w W G a pl Base (fun _ i =>
      (Desc.ofNat m N (dyadicSlack (groups M) j) i).contributionDigits read p τ rounds N M
        (dyadicSlack (groups M) j) P' ζBits c margin σ x y ν) V JL D b Mw)
    (hJ : J + 21 * ((descCount m p.walk N (dyadicSlack (groups M) j)).log2 + 1) ≤ JL) :
    let u := (descCount m p.walk N (dyadicSlack (groups M) j)).log2
    DigitProc P w W G pl a.dbl (fun g => DblOk a Base V u (u + 1) g ∧
        g.getD a.cnt 0 = descCount m p.walk N (dyadicSlack (groups M) j))
      (fun _ t => (read.incrementDigits p τ rounds N M P' ζBits c margin σ x j y ν t).val) J D
      (b + 12 + (u + 1) * sumLevelCost D + (u + 1) * sumDblCost D) :=
  h.scaledSum_digitProc (by omega)

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
