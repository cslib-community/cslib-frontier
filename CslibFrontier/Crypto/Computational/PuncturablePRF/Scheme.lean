/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.GGM.Evaluation
public import CslibFrontier.Crypto.Primitives.PuncturablePRF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Word-level GGM puncturable pseudorandom functions

Co-path puncturing and punctured evaluation over bit words (`List Bool`), building directly on the
word GGM tree evaluator `Cslib.Crypto.GGM.eval` ([GGM1986], extended with co-path puncturing as in
Sahai–Waters 2014, Boneh–Waters 2013, and Kiayias–Papadopoulos–Triandopoulos–Zacharias 2013).

`ggmPunctureWord generator key xStar` walks down `xStar` from root `key` and records the off-path
sibling seed `GGM.child generator cur (!b)` at each depth. `ggmEvalPuncWord generator pk x`
returns `none` at `x = pk.puncturedPoint` or on mismatched word/co-path lengths, and otherwise
locates the first bit where `x` diverges from `pk.puncturedPoint` and resumes `GGM.eval` from the
corresponding sibling seed. Both algorithms carry uniform deterministic polynomial-time certificates
(`ComputableInPolyTime`) whenever `generator` is deterministic polynomial time, and agree on
canonical word encodings with the fixed-width `BitString` definitions `Cslib.Crypto.ggmPuncture`
and `Cslib.Crypto.ggmEvalPunc`.

## Main definitions

* `Cslib.Crypto.GGM.PuncturedKeyWord`: word-level punctured key storing `puncturedPoint` and
  root-to-leaf `copath` sibling seeds, encoded by `encPuncturedKeyWord`.
* `Cslib.Crypto.GGM.ggmPunctureWord`: puncture `GGM.eval generator key` at `xStar`.
* `Cslib.Crypto.GGM.ggmEvalPuncWord`: evaluate a punctured key on `x : List Bool`.
* `Cslib.Crypto.GGM.PuncturedKeyWord.ofFinite`: bridge from fixed-width `PuncturedKey κ n`.

## Main results

* `Cslib.Crypto.GGM.computableInPolyTime_ggmPunctureWord`,
  `Cslib.Crypto.GGM.computableInPolyTime_ggmEvalPuncWord`: uniform `ComputableInPolyTime`
  certificates for word-level puncturing and punctured evaluation.
* `Cslib.Crypto.GGM.ggmEvalPuncWord_puncturedPoint`,
  `Cslib.Crypto.GGM.ggmEvalPuncWord_eq_none_iff`,
  `Cslib.Crypto.GGM.ggmEvalPuncWord_of_ne`: exact punctured evaluation correctness at and away
  from `xStar`.
* `Cslib.Crypto.GGM.ggmPunctureWord_ofFn`, `Cslib.Crypto.GGM.ggmEvalPuncWord_ofFn`: exact
  agreement with `Cslib.Crypto.ggmPuncture` and `Cslib.Crypto.ggmEvalPunc`.
* `Cslib.Crypto.GGM.ggmPunctureWord_truncate`, `Cslib.Crypto.GGM.ggmEvalPuncWord_truncate`:
  invariance under surplus generator-output truncation to `2 * seed.length`.

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986],
  Section 3.2.
-/

public section

namespace Cslib.Crypto.GGM

open Turing.MultiTapeTM

/-- Word-level punctured GGM key storing the punctured input `puncturedPoint` and the off-path
sibling seeds along the path from the root to `puncturedPoint` in root-to-leaf order. -/
@[ext] structure PuncturedKeyWord where
  /-- The punctured input word `x*` at which `ggmEvalPuncWord` returns `none`. -/
  puncturedPoint : List Bool
  /-- Off-path sibling seeds at depths `0, ..., puncturedPoint.length - 1`. -/
  copath : List (List Bool)
  deriving DecidableEq

/-- Encoding of `PuncturedKeyWord`: `puncturedPoint` (`encBits`, framed) followed by `copath`
(`encList encBits`). -/
enc_structure encPuncturedKeyWord : PuncturedKeyWord where
  puncturedPoint : encBits,
  copath : (encList encBits)

/-- Puncture a word-level GGM tree (`GGM.eval generator`) at `xStar : List Bool` from root
`key : List Bool`, recording at each depth the off-path sibling seed `!(xStar[i])`. -/
@[expose] def ggmPunctureWord (generator : List Bool → List Bool) (key xStar : List Bool) :
    PuncturedKeyWord :=
  ⟨xStar, (xStar.foldl (fun acc bit =>
    (GGM.child generator acc.1 bit, GGM.child generator acc.1 (!bit) :: acc.2))
    (key, [])).2.reverse⟩

private abbrev punctureStep (generator : List Bool → List Bool)
    (acc : List Bool × List (List Bool)) (bit : Bool) : List Bool × List (List Bool) :=
  (GGM.child generator acc.1 bit, GGM.child generator acc.1 (!bit) :: acc.2)

/-- Evaluate a word-level punctured GGM key `pk` at `x : List Bool`. Returns `none` when
`x = pk.puncturedPoint`, when `x.length ≠ pk.puncturedPoint.length`, or when
`pk.copath.length ≠ pk.puncturedPoint.length`. Otherwise locates the first bit position `i` where
`x` diverges from `pk.puncturedPoint` and returns `some` of `eval` from `pk.copath[i]`. -/
@[expose] def ggmEvalPuncWord (generator : List Bool → List Bool) (pk : PuncturedKeyWord)
    (x : List Bool) : Option (List Bool) :=
  if x.length == pk.puncturedPoint.length && pk.copath.length == pk.puncturedPoint.length then
    match (x.zip (pk.puncturedPoint.zip pk.copath)).zipIdx.find?
        fun ((xBit, xStarBit, _), _) => xBit != xStarBit with
    | none => none
    | some ((_, _, sib), idx) => some (eval generator sib (x.drop (idx + 1)))
  else
    none

/-! ### Punctured key invariants and recursive equations -/

@[simp] theorem puncturedPoint_ggmPunctureWord (generator : List Bool → List Bool)
    (key xStar : List Bool) :
    (ggmPunctureWord generator key xStar).puncturedPoint = xStar :=
  rfl

private theorem foldl_punctureStep_acc (generator : List Bool → List Bool)
    (xs : List Bool) (cur : List Bool) (revSibs : List (List Bool)) :
    (xs.foldl (punctureStep generator) (cur, revSibs)).1 = eval generator cur xs ∧
      (xs.foldl (punctureStep generator) (cur, revSibs)).2 =
        (xs.foldl (punctureStep generator) (cur, [])).2 ++ revSibs ∧
      ((xs.foldl (punctureStep generator) (cur, [])).2).length = xs.length ∧
      ∀ s ∈ (xs.foldl (punctureStep generator) (cur, [])).2, s.length ≤ cur.length := by
  induction xs generalizing cur revSibs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨hcur, happ, hlen, hmem⟩ := ih (child generator cur b) [child generator cur (!b)]
    obtain ⟨hcur', happ', _, _⟩ := ih (child generator cur b) (child generator cur (!b) :: revSibs)
    simp only [List.foldl_cons, punctureStep, eval_cons, hcur', happ', true_and]
    refine ⟨?_, ?_, fun s hs => ?_⟩
    · rw [happ, List.append_assoc, List.cons_append, List.nil_append]
    · simp only [happ, List.length_append, List.length_cons, List.length_nil, hlen]
    · rw [happ, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact (hmem s hs).trans (length_child_le generator cur b)
      · exact length_child_le generator cur (!b)

@[simp] theorem length_copath_ggmPunctureWord (generator : List Bool → List Bool)
    (key xStar : List Bool) :
    (ggmPunctureWord generator key xStar).copath.length = xStar.length := by
  simp [ggmPunctureWord, (foldl_punctureStep_acc generator xStar key []).2.2.1]

theorem mem_copath_ggmPunctureWord_length_le (generator : List Bool → List Bool)
    (key xStar s : List Bool) (hs : s ∈ (ggmPunctureWord generator key xStar).copath) :
    s.length ≤ key.length := by
  simp only [ggmPunctureWord, List.mem_reverse] at hs
  exact (foldl_punctureStep_acc generator xStar key []).2.2.2 s hs

@[simp] theorem ggmPunctureWord_nil (generator : List Bool → List Bool) (key : List Bool) :
    ggmPunctureWord generator key [] = ⟨[], []⟩ :=
  rfl

theorem ggmPunctureWord_cons (generator : List Bool → List Bool) (key : List Bool)
    (b : Bool) (xs : List Bool) :
    (ggmPunctureWord generator key (b :: xs)).copath =
      child generator key (!b) ::
        (ggmPunctureWord generator (child generator key b) xs).copath := by
  have h := (foldl_punctureStep_acc generator xs (child generator key b)
    [child generator key (!b)]).2.1
  simp only [ggmPunctureWord, List.foldl_cons, h, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

@[simp] theorem ggmPunctureWord_truncate (generator : List Bool → List Bool) :
    ggmPunctureWord (fun seed => (generator seed).take (2 * seed.length)) =
      ggmPunctureWord generator := by
  funext key xStar
  induction xStar generalizing key with
  | nil => rfl
  | cons b xs ih =>
    ext
    · rfl
    · simp only [ggmPunctureWord_cons]
      have hc (bit : Bool) :
          child (fun seed => (generator seed).take (2 * seed.length)) key bit =
            child generator key bit := by
        simp [child]
      simp only [hc, ih]

/-! ### Polynomial-time certificates -/

private theorem length_encProd_punctureStep_le (generator : List Bool → List Bool)
    (key xStar : List Bool) (i : ℕ) :
    (encProd encBits (encList encBits)
      ((xStar.take i).foldl (punctureStep generator) (key, []))).length ≤
      (xStar.length + 2) * (4 * key.length + 4) := by
  let p := xStar.take i
  have hfst : (p.foldl (punctureStep generator) (key, [])).1.length ≤ key.length := by
    rw [(foldl_punctureStep_acc generator p key []).1]
    exact length_eval_le generator key p
  have hsnd := (foldl_punctureStep_acc generator p key []).2.2.2
  have hlen : (p.foldl (punctureStep generator) (key, [])).2.length = p.length :=
    (foldl_punctureStep_acc generator p key []).2.2.1
  have hmem : ∀ s ∈ (p.foldl (punctureStep generator) (key, [])).2,
      (encBits s).length ≤ 2 * key.length + 1 := by
    intro s hs
    have hsl := hsnd s hs
    simp only [encBits_apply]
    omega
  have hl1 := length_encList_le encBits _ hmem
  have hplen : p.length ≤ xStar.length := by simp [p]
  simp only [length_encProd, encBits_apply]
  rw [hlen, show 2 * (2 * key.length + 1) + 1 = 4 * key.length + 3 by omega] at hl1
  have h2 : (encList encBits (List.foldl (punctureStep generator) (key, []) p).2).length ≤
      xStar.length * (4 * key.length + 3) :=
    hl1.trans (Nat.mul_le_mul_right _ hplen)
  nlinarith

/-- Puncturing a word-level GGM tree is computable in deterministic polynomial time whenever
its generator is. -/
@[fun_prop]
theorem computableInPolyTime_ggmPunctureWord {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime (fun p : List Bool × List Bool => ggmPunctureWord generator p.1 p.2)
      (encProd encBits encBits) encPuncturedKeyWord := by
  let step : List Bool × List (List Bool) → Bool → List Bool × List (List Bool) :=
    punctureStep generator
  have hstep : ComputableInPolyTime (fun q : (List Bool × List (List Bool)) × Bool =>
      step q.1 q.2) (encProd (encProd encBits (encList encBits)) encBool)
      (encProd encBits (encList encBits)) := by
    dsimp [step, punctureStep]
    have hc : ComputableInPolyTime (fun q : List Bool × Bool => child generator q.1 q.2)
        (encProd encBits encBool) encBits := computableInPolyTime_child hgenerator
    fun_prop
  have hfold : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.2.foldl step (p.1, []))
      (encProd encBits encBits) (encProd encBits (encList encBits)) := by
    refine ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits)
      (encB := encProd encBits (encList encBits))
      (ComputableInPolyTime.snd encBits encBits)
      ((ComputableInPolyTime.fst encBits encBits).prod (ComputableInPolyTime.const []))
      hstep
      (B := fun p : List Bool × List Bool =>
        2 * ((encProd encBits encBits p).length * (encProd encBits encBits p).length) + 16)
      (((PolyBounded.const 2).mul (PolyBounded.self.mul PolyBounded.self)).add (.const 16)) ?_
    intro p i _
    refine (length_encProd_punctureStep_le generator p.1 p.2 i).trans ?_
    simp only [length_encProd, encBits_apply]
    nlinarith
  have hcopath : ComputableInPolyTime
      (fun p : List Bool × List Bool => (ggmPunctureWord generator p.1 p.2).copath)
      (encProd encBits encBits) (encList encBits) := by
    change ComputableInPolyTime
      (fun p : List Bool × List Bool => (p.2.foldl step (p.1, [])).2.reverse)
      (encProd encBits encBits) (encList encBits)
    exact (ComputableInPolyTime.listReverse encBits).comp
      ((ComputableInPolyTime.snd encBits (encList encBits)).comp hfold)
  change ComputableInPolyTime
    (fun p : List Bool × List Bool =>
      PuncturedKeyWord.mk p.2 (ggmPunctureWord generator p.1 p.2).copath)
    (encProd encBits encBits) encPuncturedKeyWord
  fun_prop

/-- Evaluating a word-level punctured GGM key is computable in deterministic polynomial time
whenever its generator is. -/
@[fun_prop]
theorem computableInPolyTime_ggmEvalPuncWord {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime (fun p : PuncturedKeyWord × List Bool => ggmEvalPuncWord generator p.1 p.2)
      (encProd encPuncturedKeyWord encBits) (encSilentOption encBits) := by
  let elemEnc : (Bool × (Bool × List Bool)) × ℕ ↪ List Bool :=
    encProd (encProd encBool (encProd encBool encBits)) encUnary
  have hev : ComputableInPolyTime (fun q : List Bool × List Bool => eval generator q.1 q.2)
      (encProd encBits encBits) encBits := computableInPolyTime_eval hgenerator
  have hbits : ComputableInPolyTime (fun w : List Bool => w) encBits (encList encBool) :=
    (bits_encList_polyTime encBool).1
  have hp1 : ComputableInPolyTime (fun p : PuncturedKeyWord × List Bool => p.1.puncturedPoint)
      (encProd encPuncturedKeyWord encBits) encBits :=
    encPuncturedKeyWord_puncturedPoint_polyTime (ComputableInPolyTime.fst _ _)
  have hp2 : ComputableInPolyTime (fun p : PuncturedKeyWord × List Bool => p.1.copath)
      (encProd encPuncturedKeyWord encBits) (encList encBits) :=
    encPuncturedKeyWord_copath_polyTime (ComputableInPolyTime.fst _ _)
  have hzip : ComputableInPolyTime
      (fun p : PuncturedKeyWord × List Bool =>
        (p.2.zip (p.1.puncturedPoint.zip p.1.copath)).zipIdx)
      (encProd encPuncturedKeyWord encBits) (encList elemEnc) :=
    (ComputableInPolyTime.zipIdx _).comp
      ((ComputableInPolyTime.zip encBool _).comp
        ((hbits.comp (ComputableInPolyTime.snd _ _)).prod
          ((ComputableInPolyTime.zip encBool encBits).comp
            ((hbits.comp hp1).prod hp2))))
  have hfind : ComputableInPolyTime
      (fun p : PuncturedKeyWord × List Bool =>
        (p.2.zip (p.1.puncturedPoint.zip p.1.copath)).zipIdx.find?
          fun entry => entry.1.1 != entry.1.2.1)
      (encProd encPuncturedKeyWord encBits) (encSilentOption elemEnc) :=
    ComputableInPolyTime.findWithInput hzip (by fun_prop)
  have hbody : ComputableInPolyTime
      (fun p : PuncturedKeyWord × List Bool =>
        ((p.2.zip (p.1.puncturedPoint.zip p.1.copath)).zipIdx.find?
          fun entry => entry.1.1 != entry.1.2.1).elim none
          fun entry => some (eval generator entry.1.2.2 (p.2.drop (entry.2 + 1))))
      (encProd encPuncturedKeyWord encBits) (encSilentOption encBits) :=
    ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const none) (by fun_prop)
  have hguard : ComputableInPolyTime
      (fun p : PuncturedKeyWord × List Bool =>
        (p.2.length == p.1.puncturedPoint.length &&
          p.1.copath.length == p.1.puncturedPoint.length))
      (encProd encPuncturedKeyWord encBits) encBool := by fun_prop
  refine hguard.ite
    (by
      convert hbody using 2
      rename_i p
      cases ((p.2.zip (p.1.puncturedPoint.zip p.1.copath)).zipIdx.find?
        fun entry => entry.1.1 != entry.1.2.1) <;> rfl)
    (ComputableInPolyTime.const none)

/-! ### Recursive unwinding and punctured correctness -/

private theorem find?_zipIdx_cons {α : Type*} (p : α → Bool) (a : α) (l : List α) (k : ℕ) :
    ((a :: l).zipIdx k).find? (fun e => p e.1) =
      if p a then some (a, k) else (l.zipIdx (k + 1)).find? (fun e => p e.1) := by
  simp only [List.zipIdx_cons, List.find?_cons]
  cases p a <;> simp

private theorem find?_zipIdx_one_eq_map {α : Type*} (p : α → Bool) (l : List α) :
    (l.zipIdx 1).find? (fun e => p e.1) =
      (l.zipIdx.find? (fun e => p e.1)).map fun e => (e.1, e.2 + 1) := by
  suffices h : ∀ k, (l.zipIdx (k + 1)).find? (fun e => p e.1) =
      ((l.zipIdx k).find? (fun e => p e.1)).map fun e => (e.1, e.2 + 1) from h 0
  intro k
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    rw [find?_zipIdx_cons, find?_zipIdx_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih (k + 1)]
    · simp

theorem ggmEvalPuncWord_cons (generator : List Bool → List Bool)
    (bStar : Bool) (xStar : List Bool) (sib : List Bool) (copath : List (List Bool))
    (b : Bool) (xs : List Bool) (hx : xs.length = xStar.length)
    (hc : copath.length = xStar.length) :
    ggmEvalPuncWord generator ⟨bStar :: xStar, sib :: copath⟩ (b :: xs) =
      if b = bStar then
        ggmEvalPuncWord generator ⟨xStar, copath⟩ xs
      else
        some (eval generator sib xs) := by
  have hcond1 : ((b :: xs).length == (bStar :: xStar).length &&
      (sib :: copath).length == (bStar :: xStar).length) = true := by
    simp [hx, hc]
  have hcond2 : (xs.length == xStar.length && copath.length == xStar.length) = true := by
    simp [hx, hc]
  simp only [ggmEvalPuncWord, hcond1, hcond2, ↓reduceIte, List.zip_cons_cons,
    List.zipIdx_cons, List.find?_cons]
  by_cases hb : b = bStar
  · simp only [hb, bne_self_eq_false, ↓reduceIte]
    have hmap := find?_zipIdx_one_eq_map (fun q : Bool × Bool × List Bool => q.1 != q.2.1)
      (xs.zip (xStar.zip copath))
    rw [show (0 + 1 : ℕ) = 1 from rfl,
      show (fun x : (Bool × Bool × List Bool) × ℕ => x.1.1 != x.1.2.1) =
        (fun e => (e.1.1 != e.1.2.1)) from rfl, hmap]
    cases (xs.zip (xStar.zip copath)).zipIdx.find? (fun e => e.1.1 != e.1.2.1) <;>
      simp
  · have hne : (b != bStar) = true := by simp [hb]
    simp [hb, hne]

@[simp] theorem ggmEvalPuncWord_puncturedPoint (generator : List Bool → List Bool)
    (pk : PuncturedKeyWord) :
    ggmEvalPuncWord generator pk pk.puncturedPoint = none := by
  rcases pk with ⟨xStar, copath⟩
  by_cases hc : copath.length = xStar.length
  · induction xStar generalizing copath with
    | nil =>
      cases copath with
      | nil => simp [ggmEvalPuncWord]
      | cons _ _ => simp at hc
    | cons b xs ih =>
      cases copath with
      | nil => simp at hc
      | cons sib cs =>
        rw [ggmEvalPuncWord_cons _ _ _ _ _ _ _ rfl (by simpa using hc)]
        simp [ih cs (by simpa using hc)]
  · simp [ggmEvalPuncWord, hc]

/-- Evaluating a punctured key returns `none` if and only if the query equals
`pk.puncturedPoint` or either the query or co-path length disagrees with
`pk.puncturedPoint.length`. -/
theorem ggmEvalPuncWord_eq_none_iff (generator : List Bool → List Bool) (pk : PuncturedKeyWord)
    (x : List Bool) :
    ggmEvalPuncWord generator pk x = none ↔
      x = pk.puncturedPoint ∨ x.length ≠ pk.puncturedPoint.length ∨
        pk.copath.length ≠ pk.puncturedPoint.length := by
  constructor
  · intro h
    by_cases hx : x.length = pk.puncturedPoint.length
    · by_cases hc : pk.copath.length = pk.puncturedPoint.length
      · refine Or.inl ?_
        rcases pk with ⟨xStar, copath⟩
        dsimp only at hx hc h ⊢
        induction x generalizing xStar copath with
        | nil =>
          cases xStar with
          | nil => rfl
          | cons _ _ => simp at hx
        | cons b xs ih =>
          cases xStar with
          | nil => simp at hx
          | cons bStar xStars =>
            cases copath with
            | nil => simp at hc
            | cons sib cs =>
              rw [ggmEvalPuncWord_cons _ _ _ _ _ _ _ (by simpa using hx) (by simpa using hc)]
                at h
              split_ifs at h with hb
              · simp [hb, ih xStars cs h (by simpa using hx) (by simpa using hc)]
      · exact Or.inr (Or.inr hc)
    · exact Or.inr (Or.inl hx)
  · rintro (rfl | hx | hc)
    · exact ggmEvalPuncWord_puncturedPoint generator pk
    · simp [ggmEvalPuncWord, hx]
    · simp [ggmEvalPuncWord, hc]

/-- **Punctured correctness away from `x*`**: for every `x ≠ xStar` of length `xStar.length`,
evaluating the punctured key `ggmPunctureWord generator key xStar` at `x` agrees with
`some (GGM.eval generator key x)`. -/
theorem ggmEvalPuncWord_of_ne (generator : List Bool → List Bool) (key : List Bool)
    {xStar x : List Bool} (hlen : x.length = xStar.length) (hne : x ≠ xStar) :
    ggmEvalPuncWord generator (ggmPunctureWord generator key xStar) x =
      some (eval generator key x) := by
  induction xStar generalizing key x with
  | nil =>
    cases x with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons bStar xStars ih =>
    cases x with
    | nil => simp at hlen
    | cons b xs =>
      have hxs : xs.length = xStars.length := by simpa using hlen
      have hcop : (ggmPunctureWord generator (child generator key bStar) xStars).copath.length =
          xStars.length := length_copath_ggmPunctureWord _ _ _
      rw [show ggmPunctureWord generator key (bStar :: xStars) =
          ⟨bStar :: xStars, (ggmPunctureWord generator key (bStar :: xStars)).copath⟩ from rfl,
        ggmPunctureWord_cons, ggmEvalPuncWord_cons _ bStar xStars _ _ b xs hxs hcop, eval_cons]
      by_cases hb : b = bStar
      · simp only [hb, ↓reduceIte]
        exact ih (child generator key bStar) hxs (fun heq => hne (by simp [hb, heq]))
      · have hflip : (!bStar) = b := by cases b <;> cases bStar <;> simp_all
        simp [hb, hflip]

@[simp] theorem ggmEvalPuncWord_truncate (generator : List Bool → List Bool) :
    ggmEvalPuncWord (fun seed => (generator seed).take (2 * seed.length)) =
      ggmEvalPuncWord generator := by
  funext pk x
  simp only [ggmEvalPuncWord, eval_truncate]

/-! ### Bridge to fixed-width `PuncturablePRF` -/

/-- Lift a fixed-width `PuncturedKey κ n` to a word-level `PuncturedKeyWord` via `List.ofFn`. -/
@[expose] def PuncturedKeyWord.ofFinite {κ n : ℕ} (pk : PuncturedKey κ n) : PuncturedKeyWord :=
  ⟨List.ofFn pk.puncturedPoint, List.ofFn fun i => List.ofFn (pk.copath i)⟩

private theorem ofFn_block_eq_child {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (seed : BitString κ) (bit : Bool) :
    List.ofFn (BitString.block (G seed) (finTwoEquiv.symm bit)) =
      child (listGenerator G) (List.ofFn seed) bit := by
  have h := ofFn_evalBits G seed (fun _ : Fin 1 => bit)
  simpa [evalBits_succ, evalBits_zero, eval_cons, eval_nil] using h

/-- Word-level puncturing under `listGenerator G` agrees with `Cslib.Crypto.ggmPuncture`. -/
theorem ggmPunctureWord_ofFn {κ n : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (seed : BitString κ) (xStar : BitString n) :
    ggmPunctureWord (listGenerator G) (List.ofFn seed) (List.ofFn xStar) =
      PuncturedKeyWord.ofFinite (ggmPuncture G seed xStar) := by
  induction n generalizing seed with
  | zero => simp [PuncturedKeyWord.ofFinite, ggmPuncture]
  | succ n ih =>
    rw [PuncturedKeyWord.ext_iff]
    refine ⟨rfl, ?_⟩
    simp only [PuncturedKeyWord.ofFinite, List.ofFn_succ, ggmPunctureWord_cons, ggmPuncture,
      Fin.cons_zero, Fin.cons_succ]
    refine congrArg₂ List.cons (ofFn_block_eq_child G seed (!(xStar 0))).symm ?_
    have hsub := ih (BitString.block (G seed) (finTwoEquiv.symm (xStar 0))) (Fin.tail xStar)
    have hcop := congrArg PuncturedKeyWord.copath hsub
    rw [show (fun i : Fin n => xStar i.succ) = Fin.tail xStar from rfl]
    simpa only [PuncturedKeyWord.ofFinite, ← ofFn_block_eq_child G seed (xStar 0)] using hcop

/-- Word-level punctured evaluation on `PuncturedKeyWord.ofFinite pk` agrees with
`Cslib.Crypto.ggmEvalPunc`. -/
theorem ggmEvalPuncWord_ofFn {κ n : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (pk : PuncturedKey κ n) (x : BitString n) :
    ggmEvalPuncWord (listGenerator G) (.ofFinite pk) (List.ofFn x) =
      (ggmEvalPunc G pk x).map List.ofFn := by
  induction n with
  | zero => simp [ggmEvalPuncWord, PuncturedKeyWord.ofFinite, ggmEvalPunc]
  | succ n ih =>
    simp only [PuncturedKeyWord.ofFinite, List.ofFn_succ, ggmEvalPunc]
    rw [ggmEvalPuncWord_cons _ _ _ _ _ _ _ (by simp) (by simp)]
    rw [show (fun i : Fin n => x i.succ) = Fin.tail x from rfl,
      show (fun i : Fin n => pk.puncturedPoint i.succ) = Fin.tail pk.puncturedPoint from rfl,
      show (fun i : Fin n => List.ofFn (pk.copath i.succ)) =
        fun i : Fin n => List.ofFn ((Fin.tail pk.copath) i) from rfl]
    by_cases h0 : x 0 = pk.puncturedPoint 0
    · simpa [h0, PuncturedKeyWord.ofFinite] using
        ih ⟨Fin.tail pk.puncturedPoint, Fin.tail pk.copath⟩ (Fin.tail x)
    · simp only [h0, ↓reduceIte, Option.map_some, ofFn_evalBits]

end Cslib.Crypto.GGM
