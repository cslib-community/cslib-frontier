/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.DelegatedLine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.Space

/-!
# Linear-in-`log S` work-space decider for the GKR line equation

A Boolean-cube / `ZMod p` step toward doubly-efficient delegation of the GKR wiring check,
following [Thaler][Thaler2022], §4.6.6 (author manuscript, 18 July 2023, printed pp. 66–67 /
PDF pp. 67–68) and the repository-recorded outsourcing step of
[Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015], §4.2, Claim 4.6 (paywalled J. ACM
2015 pagination not verified firsthand). This module tightens the space certificate for
`LineEquation.Correct` on `encLineEquation` from polynomial space in the query length down to
work space `O(lineSpaceBound encI C q)`, which specializes via
`exists_lineSpaceBound_ofSumcheckEnd_le` to `O((S n).log2 + 1)` on sumcheck-end queries:

1. **Streaming wiring-MLE evaluation** (`wiringSpaceBound`,
   `computableInSpace_evalWiringByEnumeration`): `evalWiringByEnumeration C wiring` runs in work
   space `O(|encI q.index| + q.layer.size + q.modulus.size + kOut + kIn + log |enc q|)` by
   summing the enumerated modular terms with a stored counter (`ComputableInSpace.sumWith`),
   streaming `q.z`, `q.y`, `q.w` bit-by-bit from the read-only input tape modulo `q.modulus`, and
   reducing modulo `max q.modulus 1` once at the end.
2. **Line-equation decider** (`lineSpaceBound`, `exists_computableInSpace_lineEquation`,
   `exists_computableInSpace_lineEquation_of_unaryWiring`): decides `LineEquation.Correct C` in
   work space `O(lineSpaceBound encI C q)` — using `ComputableInLogSpace.inSpace_of_unary` in
   the unary-index specialization — rejecting out-of-range layers and zero moduli before
   evaluating layer widths and reducing `q.claim`, `q.atZero`, `q.atOne` modulo `q.modulus` on the
   fly.
3. **Unary polynomial-time bound and `O(log S)` specialization**
   (`computableInPolyTime_lineSpaceBound_unary`, `exists_lineSpaceBound_ofSumcheckEnd_le`):
   `lineSpaceBound encI C` is computable in unary polynomial time and bounded by
   `K * ((S n).log2 + 1)` on every `LineEquation.ofSumcheckEnd` query whenever `n ≤ S n`, `depth`
   and `p` are polynomially bounded in `S`, and `2 ^ width ≤ S`.

## Main definitions

* `Cslib.Interactive.GKR.wiringSpaceBound`: explicit work-space bound for streaming
  `evalWiringByEnumeration`.
* `Cslib.Interactive.GKR.lineSpaceBound`: explicit work-space bound for deciding
  `LineEquation.Correct`, guarded on `q.layer < (C q.index).depth ∧ 0 < q.modulus`.

## Main results

* `Cslib.Interactive.GKR.computableInSpace_evalWiringByEnumeration`: streaming small-space bound
  for `evalWiringByEnumeration`.
* `Cslib.Interactive.GKR.exists_computableInSpace_lineEquation`,
  `Cslib.Interactive.GKR.exists_computableInSpace_lineEquation_of_unaryWiring`:
  `O(lineSpaceBound)` space deciders for `LineEquation.Correct C`.
* `Cslib.Interactive.GKR.computableInPolyTime_lineSpaceBound_unary`: unary polynomial-time
  computability of `lineSpaceBound`.
* `Cslib.Interactive.GKR.exists_lineSpaceBound_ofSumcheckEnd_le`: `O((S n).log2 + 1)` bound on
  `lineSpaceBound encNat C` for valid GKR sumcheck-end queries.

## References

* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022], §4.6.6 (author manuscript,
  18 July 2023, printed pp. 66–67 / PDF pp. 67–68).
* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015] (paywalled J. ACM 2015 pagination not verified firsthand;
  repository-recorded §4.2, Claim 4.6).
-/

public section

namespace Cslib.Interactive.GKR

open Cslib Cslib.BitString Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-! ### Unary-index wiring specialization -/

private theorem computableInSpace_wiring_of_unaryLogSpace {wiring : WiringQuery ℕ → Bool}
    (hw : ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool) :
    ComputableInSpace wiring (encWiringQuery ℕ encNat encNat) encBool
      (fun q => q.index.size + (encWiringQuery ℕ encNat encNat q).length.log2) := by
  let payload := encProd encGate (encProd encNat (encProd encBits (encProd encBits encBits)))
  let pack : ℕ × Gate × ℕ × List Bool × List Bool × List Bool → WiringQuery ℕ
    | (n, g, i, a, b, c) => ⟨n, g, i, a, b, c⟩
  let fields (q : WiringQuery ℕ) := (q.index, q.gate, q.layer, q.outGate, q.leftGate, q.rightGate)
  have hpack : ComputableInLogSpace pack (encProd encUnary payload)
      (encWiringQuery ℕ encUnary encNat) :=
    ComputableInLogSpace.of_eq fun ⟨_, _, _, _, _, _⟩ => rfl
  have hbin := (hw.comp hpack).inSpace_of_unary
  have hback := hbin.of_encIn_eq fields (encWiringQuery_apply ℕ encNat encNat)
  refine hback.weaken ⟨2, fun q => ?_⟩
  have hle : (payload (q.gate, q.layer, q.outGate, q.leftGate, q.rightGate)).length ≤
      (encWiringQuery ℕ encNat encNat q).length := by
    simpa only [encWiringQuery_apply, encWiringQueryFields] using
      length_le_encProd_right encNat payload (fields q)
  have hlog : (payload (q.gate, q.layer, q.outGate, q.leftGate, q.rightGate)).length.log2 ≤
      (encWiringQuery ℕ encNat encNat q).length.log2 := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hle
  simp only [fields, Function.comp_apply, pack, encBool_apply, List.length_singleton]
  omega

/-! ### Reusable small-space combinators and bit-streaming primitives -/

private theorem logSpace_inSpace_self {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} (hf : ComputableInLogSpace f encIn encOut) :
    ComputableInSpace f encIn encOut (fun a => (encOut (f a)).length + (encIn a).length.log2) := by
  obtain ⟨t, c, h⟩ := hf
  refine ⟨t, max c 1, h.mono (fun _ => le_rfl) fun a => ?_, fun a => ?_⟩
  · have h1 := Nat.mul_le_mul_right ((encIn a).length.log2 + 1) (le_max_left c 1)
    exact h1.trans (Nat.mul_le_mul_left (max c 1) (by dsimp only; omega))
  · have h1 : 1 ≤ max c 1 := le_max_right c 1
    dsimp only
    nlinarith

private theorem budget_natMax {α : Type} {enc : α ↪ List Bool} {S a b : α → ℕ}
    (ha : ComputableInSpace a enc encNat S) (hb : ComputableInSpace b enc encNat S) :
    ComputableInSpace (fun x => max (a x) (b x)) enc encNat S :=
  (budget_ite (budget_natLt ha hb) hb ha).of_enc_eq fun x => by
    simp only [decide_eq_true_eq]
    by_cases h : a x < b x
    · simp [h, Nat.max_eq_right h.le]
    · simp [h, Nat.max_eq_left (Nat.le_of_not_lt h)]

/-- Stream a logspace-projected bit word through a linear-space state transition whose states
stay within a constant multiple of the initial state size, charging only the registers and the
logarithm of the read-only input length. -/
private theorem foldl_bits_context {α ρ σ : Type} {encA : α ↪ List Bool} {encR : ρ ↪ List Bool}
    {encS : σ ↪ List Bool} {init : ρ → σ} {proj : α → List Bool} {step : σ → Bool → σ}
    (hinit : ComputableInSpace init encR encS fun r => (encR r).length)
    (hproj : ComputableInLogSpace proj encA encBits)
    (hstep : ComputableInSpace (fun p : σ × Bool => step p.1 p.2) (encProd encS encBool) encS
      fun p => (encProd encS encBool p).length)
    (hbound : ∃ c, ∀ (s₀ : σ) (l : List Bool) (i : ℕ), i ≤ l.length →
      (encS ((l.take i).foldl step s₀)).length ≤ c * ((encS s₀).length + 1)) :
    ComputableInSpace (fun p : ρ × α => (proj p.2).foldl step (init p.1))
      (encProd encR encA) encS
      fun p => (encR p.1).length + (encA p.2).length.log2 := by
  obtain ⟨ts, cs, hstepM, -⟩ := hstep
  obtain ⟨cb, hcb⟩ := hbound
  let B (p : σ × List Bool) := cb * ((encS p.1).length + 1)
  let Q (p : σ × List Bool) := cs * (2 * B p + 3)
  let R (p : σ × List Bool) (i : ℕ) :=
    ts ((p.2.take i).foldl step p.1, p.2.getD i false) + 2 * B p + 1
  obtain ⟨cf, hfoldM⟩ := hstepM.foldl_bits_pair_stream_sum (R := R) (Q := Q) (B := B)
    (fun p i hi => by
      have h1 := hcb p.1 p.2 i hi.le
      have h2 := hcb p.1 p.2 (i + 1) hi
      dsimp only [R, B] at h1 h2 ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      omega)
    (fun p i hi => by
      have h1 := hcb p.1 p.2 i hi.le
      dsimp only [Q, B] at h1 ⊢
      refine Nat.mul_le_mul_left cs ?_
      simp only [length_encProd, encBool_apply, List.length_singleton]
      omega)
    (fun p i hi => hcb p.1 p.2 i hi)
  have hfold : ComputableInSpace (fun p : σ × List Bool => p.2.foldl step p.1)
      (encProd encS encBits) encS fun p => (encS p.1).length := by
    refine ⟨_, max (cf * (cs * (2 * cb + 3) + cb + 1)) cb,
      hfoldM.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
    · refine (Nat.mul_le_mul_left cf ?_).trans
        ((Nat.mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
      dsimp only [Q, B]
      have hL : 1 ≤ (encS p.1).length + 1 := Nat.succ_pos _
      generalize (encS p.1).length + 1 = L at hL ⊢
      nlinarith
    · have hfin := hcb p.1 p.2 p.2.length le_rfl
      rw [List.take_length] at hfin
      exact hfin.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hfoldA : ComputableInSpace (fun q : σ × α => (proj q.2).foldl step q.1)
      (encProd encS encA) encS fun q => (encS q.1).length + (encA q.2).length.log2 :=
    hfold.comp_logSpace_context (f := fun q : σ × α => (q.1, proj q.2))
      (S := fun a => (encA a).length.log2) (by logspace)
      (.of_le fun _ => Nat.le_add_right _ _)
      fun _ => le_rfl
  have hinitP : ComputableInSpace (fun p : ρ × α => init p.1) (encProd encR encA) encS
      fun p => (encR p.1).length + (encA p.2).length.log2 := by
    have hreg := budget_registers (encR := encR) (encA := encA)
      (Bs := fun p => (encR p.1).length + (encA p.2).length.log2) (.refl _)
    space
  exact budget_let (S := fun a => (encA a).length.log2)
    hinitP hfoldA (.refl _) (.of_le fun _ => Nat.le_add_left _ _)

private theorem length_encNat_le_of_le_max {x y m : ℕ} (hxy : x ≤ max y m) :
    (encNat x).length ≤ (encNat y).length + (encNat m).length := by
  rcases le_total y m with h | h
  · exact (length_encNat_mono (hxy.trans (max_eq_right h).le)).trans (Nat.le_add_left _ _)
  · exact (length_encNat_mono (hxy.trans (max_eq_left h).le)).trans (Nat.le_add_right _ _)

/-! ### Streaming multilinear indicator evaluation -/

private def litFactorMod (p : ℕ) (b : Bool) (r : ℕ) : ℕ :=
  if p = 0 then 0 else if b then r % p else (1 % p + (p - r % p)) % p

private theorem litFactorMod_mod (p : ℕ) (b : Bool) (r : ℕ) :
    litFactorMod p b (r % p) = litFactorMod p b r := by
  by_cases hp : p = 0
  · simp [litFactorMod, hp]
  · cases b <;> simp [litFactorMod, hp]

private theorem natCast_litFactorMod {p : ℕ} [NeZero p] (b : Bool) (r : ℕ) :
    ((litFactorMod p b r : ℕ) : ZMod p) = WireLit.litFactor b (r : ZMod p) := by
  have hp : p ≠ 0 := NeZero.ne p
  cases b with
  | true => simp [litFactorMod, WireLit.litFactor, hp, ZMod.natCast_mod]
  | false =>
    simp only [litFactorMod, WireLit.litFactor, hp, Bool.false_eq_true, ↓reduceIte,
      ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg]
    ring

private theorem budget_litFactorMod {α : Type} {enc : α ↪ List Bool} {S p r : α → ℕ}
    {b : α → Bool} (hp : ComputableInSpace p enc encNat S)
    (hb : ComputableInSpace b enc encBool S) (hr : ComputableInSpace r enc encNat S) :
    ComputableInSpace (fun x => litFactorMod (p x) (b x) (r x)) enc encNat S := by
  space [litFactorMod]

private structure IndState where
  modulus : ℕ
  label : List Bool
  acc : ℕ
  rem : ℕ
  pow2 : ℕ
  payload : Bool

private enc_structure encIndState : IndState where
  modulus : encNat, label : encBits, acc : encNat, rem : encNat, pow2 : encNat, payload : encBool

private def initInd (p : ℕ) (a : List Bool) : IndState :=
  if p = 0 then ⟨0, [], 0, 0, 0, false⟩ else ⟨p, a, 1 % p, 0, 1 % p, false⟩

private def indStep (s : IndState) (b : Bool) : IndState :=
  if s.modulus = 0 ∨ s.label.isEmpty then s
  else if s.payload then
    { s with
      rem := (s.rem + if b then s.pow2 else 0) % s.modulus,
      pow2 := (2 * s.pow2) % s.modulus,
      payload := false }
  else if b then { s with payload := true }
  else
    let factor := litFactorMod s.modulus (s.label.headD false) s.rem
    { s with
      label := s.label.tail,
      acc := (s.acc * factor) % s.modulus,
      rem := 0,
      pow2 := 1 % s.modulus,
      payload := false }

private def finishInd (s : IndState) : ℕ :=
  if s.modulus = 0 ∨ !(s.label.all (!·)) then 0 else s.acc

private def indProd (p : ℕ) : List Bool → List ℕ → ℕ
  | [], _ => 1 % p
  | b :: bs, [] => (litFactorMod p b 0 * indProd p bs []) % p
  | b :: bs, r :: rs => (litFactorMod p b r * indProd p bs rs) % p

private theorem indProd_lt {p : ℕ} (hp : 0 < p) (a : List Bool) (z : List ℕ) :
    indProd p a z < p := by
  cases a with
  | nil => exact Nat.mod_lt _ hp
  | cons b bs => cases z <;> exact Nat.mod_lt _ hp

private theorem natCast_indProd {p : ℕ} [NeZero p] (a : List Bool) (z : List ℕ) :
    ((indProd p a z : ℕ) : ZMod p) =
      ∏ j : Fin a.length, WireLit.litFactor a[j.val] ((z.getD j.val 0 : ℕ) : ZMod p) := by
  induction a generalizing z with
  | nil => simp [indProd, ZMod.natCast_mod]
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    cases z with
    | nil =>
      simp only [indProd, ZMod.natCast_mod, Nat.cast_mul, natCast_litFactorMod, ih []]
      rfl
    | cons r rs =>
      simp only [indProd, ZMod.natCast_mod, Nat.cast_mul, natCast_litFactorMod, ih rs]
      rfl

private theorem indProd_eq_evalIndicatorMod {p : ℕ} (hp : 0 < p) (a : List Bool) (z : List ℕ) :
    indProd p a z = evalIndicatorMod p a z := by
  let : NeZero p := ⟨hp.ne'⟩
  have hcast : ((indProd p a z : ℕ) : ZMod p) = ((evalIndicatorMod p a z : ℕ) : ZMod p) := by
    have h1 := natCast_evalIndicatorMod (p := p) (a := fun j : Fin a.length => a[j.val]) z
    rw [List.ofFn_getElem, eval_indicatorPoly_apply] at h1
    rw [h1, natCast_indProd]
    rfl
  rw [ZMod.natCast_eq_natCast_iff'] at hcast
  rwa [Nat.mod_eq_of_lt (indProd_lt hp a z), Nat.mod_eq_of_lt (evalIndicatorMod_lt hp a z)] at hcast

private theorem indProd_nil (p : ℕ) (hp : p ≠ 0) (a : List Bool) :
    indProd p a [] = if a.all (!·) then 1 % p else 0 := by
  induction a with
  | nil => simp [indProd]
  | cons b bs ih =>
    cases b with
    | true => simp [indProd, litFactorMod, hp]
    | false =>
      have h1 : litFactorMod p false 0 = 1 % p := by
        simp [litFactorMod, hp]
      rw [indProd, ih, h1]
      simp only [List.all_cons, Bool.not_false, Bool.true_and]
      split_ifs <;> simp

private theorem indStep_bounds (s : IndState) (b : Bool) :
    (indStep s b).modulus = s.modulus ∧
    (indStep s b).label.length ≤ s.label.length ∧
    (indStep s b).acc ≤ max s.acc s.modulus ∧
    (indStep s b).rem ≤ max s.rem s.modulus ∧
    (indStep s b).pow2 ≤ max s.pow2 s.modulus := by
  unfold indStep
  by_cases h0 : s.modulus = 0 ∨ s.label.isEmpty = true
  · rw [ite_eq_left h0]
    exact ⟨rfl, le_rfl, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
  · have hp : 0 < s.modulus := Nat.pos_of_ne_zero fun hz => h0 (Or.inl hz)
    rw [ite_eq_right h0]
    by_cases h1 : s.payload = true
    · rw [ite_eq_left h1]
      exact ⟨rfl, le_rfl, le_max_left _ _, (Nat.mod_lt _ hp).le.trans (le_max_right _ _),
        (Nat.mod_lt _ hp).le.trans (le_max_right _ _)⟩
    · rw [ite_eq_right h1]
      by_cases h2 : b = true
      · rw [ite_eq_left h2]
        exact ⟨rfl, le_rfl, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
      · rw [ite_eq_right h2]
        exact ⟨rfl, by simp, (Nat.mod_lt _ hp).le.trans (le_max_right _ _),
          Nat.zero_le _, (Nat.mod_lt _ hp).le.trans (le_max_right _ _)⟩

private theorem foldl_indStep_bounds (l : List Bool) (s : IndState) :
    (l.foldl indStep s).modulus = s.modulus ∧
    (l.foldl indStep s).label.length ≤ s.label.length ∧
    (l.foldl indStep s).acc ≤ max s.acc s.modulus ∧
    (l.foldl indStep s).rem ≤ max s.rem s.modulus ∧
    (l.foldl indStep s).pow2 ≤ max s.pow2 s.modulus := by
  induction l generalizing s with
  | nil => exact ⟨rfl, le_rfl, le_max_left _ _, le_max_left _ _, le_max_left _ _⟩
  | cons b l ih =>
    obtain ⟨hm, hl, ha, hr, hp⟩ := indStep_bounds s b
    obtain ⟨hm', hl', ha', hr', hp'⟩ := ih (indStep s b)
    refine ⟨hm'.trans hm, hl'.trans hl, ha'.trans ?_, hr'.trans ?_, hp'.trans ?_⟩ <;>
      rw [hm] <;> exact max_le (by omega) (le_max_right _ _)

private theorem foldl_indStep_delimit (p : ℕ) (hp : p ≠ 0) (b : Bool) (bs : List Bool)
    (acc rem pow2 : ℕ) (hrem : rem < p) (bits : List Bool) :
    (Cslib.Encoding.delimit bits).foldl indStep ⟨p, b :: bs, acc, rem, pow2, false⟩ =
      ⟨p, bs, (acc * litFactorMod p b ((rem + pow2 * bits.foldr Nat.bit 0) % p)) % p,
        0, 1 % p, false⟩ := by
  induction bits generalizing rem pow2 with
  | nil =>
    simp [Cslib.Encoding.delimit, indStep, hp, Nat.mod_eq_of_lt hrem]
  | cons bit bits ih =>
    change (true :: bit :: Cslib.Encoding.delimit bits).foldl indStep _ = _
    simp only [List.foldl_cons, indStep, hp, List.isEmpty_cons, or_self, ↓reduceIte,
      Bool.false_eq_true, List.foldr_cons]
    have hpos : 0 < p := Nat.pos_of_ne_zero hp
    rw [ih _ _ (Nat.mod_lt _ hpos)]
    have harg :
        ((rem + if bit = true then pow2 else 0) % p +
            2 * pow2 % p * bits.foldr Nat.bit 0) % p =
          (rem + pow2 * Nat.bit bit (bits.foldr Nat.bit 0)) % p := by
      rw [Nat.bit_val, Nat.mod_add_mod, Nat.add_mod _ (_ % _ * _) _, Nat.mod_mul_mod,
        ← Nat.add_mod]
      cases bit <;> simp <;> congr 1 <;> ring
    rw [harg]

private theorem finishInd_foldl_encNatList (p : ℕ) (hp : p ≠ 0) (z : List ℕ) :
    ∀ (a : List Bool) (acc : ℕ), acc < p →
      finishInd ((encNatList z).foldl indStep ⟨p, a, acc, 0, 1 % p, false⟩) =
        (acc * indProd p a z) % p := by
  have hpos : 0 < p := Nat.pos_of_ne_zero hp
  induction z with
  | nil =>
    intro a acc hacc
    simp only [encNatList, encList_nil, List.foldl_nil, finishInd, hp, false_or, indProd_nil p hp]
    cases hall : a.all (!·)
    · simp
    · simp [Nat.mod_eq_of_lt hacc]
  | cons r rs ih =>
    intro a acc hacc
    cases a with
    | nil =>
      rw [List.foldl_fixed' (fun bit => by simp [indStep])]
      simp [finishInd, hp, indProd, Nat.mod_eq_of_lt hacc]
    | cons b bs =>
      change finishInd ((Cslib.Encoding.delimit (encNat r) ++ encNatList rs).foldl indStep _) = _
      rw [List.foldl_append, foldl_indStep_delimit p hp b bs acc 0 (1 % p) hpos (encNat r)]
      simp only [encNat_apply, zero_add, Nat.foldr_bit_bits, Nat.mod_mul_mod, one_mul,
        litFactorMod_mod]
      rw [ih bs _ (Nat.mod_lt _ hpos), indProd, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private theorem evalIndicatorModSafe_eq_fold (p : ℕ) (a : List Bool) (z : List ℕ) :
    finishInd ((encNatList z).foldl indStep (initInd p a)) =
      if p = 0 then 0 else evalIndicatorMod p a z := by
  by_cases hp : p = 0
  · subst hp
    rw [List.foldl_fixed' (fun bit => by simp [indStep, initInd])]
    simp [initInd, finishInd]
  · have hpos : 0 < p := Nat.pos_of_ne_zero hp
    simp only [initInd, hp, ↓reduceIte]
    rw [finishInd_foldl_encNatList p hp z a (1 % p) (Nat.mod_lt _ hpos),
      Nat.mod_mul_mod, one_mul, indProd_eq_evalIndicatorMod hpos]
    exact Nat.mod_eq_of_lt (evalIndicatorMod_lt hpos a z)

private theorem indStep_inSpace :
    ComputableInSpace (fun p : IndState × Bool => indStep p.1 p.2)
      (encProd encIndState encBool) encIndState
      fun p => (encProd encIndState encBool p).length := by
  have hlab := encIndState_label_budget (fst encIndState encBool)
  have _ := budget_comp_linear
    (of_inO (.of_linear (ListEncoding.tail encBool)) :
      ComputableInSpace List.tail encBits encBits fun w => (encBits w).length) hlab
  have hhead := budget_comp_linear
    (of_inO (.of_linear (ListEncoding.headD false)) :
      ComputableInSpace (fun w : List Bool => w.headD false) encBits encBool
        fun w => (encBits w).length) hlab
  have _ := budget_comp_linear
    (of_inO (ComputableInDegree.isEmpty (enc₁ := encBool) (enc := encBits)).inO_one) hlab
  have _ := budget_litFactorMod (encIndState_modulus_budget (fst encIndState encBool)) hhead
    (encIndState_rem_budget (fst encIndState encBool))
  space [indStep]

private theorem evalIndicatorModSafe_context {α : Type} {encA : α ↪ List Bool}
    {proj : α → List ℕ} (hproj : ComputableInLogSpace proj encA encNatList) :
    ComputableInSpace
      (fun q : (ℕ × List Bool) × α =>
        if q.1.1 = 0 then 0 else evalIndicatorMod q.1.1 q.1.2 (proj q.2))
      (encProd (encProd encNat encBits) encA) encNat
      fun q => (encProd encNat encBits q.1).length + (encA q.2).length.log2 := by
  have hfold := foldl_bits_context
    (show ComputableInSpace (fun p : ℕ × List Bool => initInd p.1 p.2)
      (encProd encNat encBits) encIndState fun p => (encProd encNat encBits p).length by
        space [initInd])
    (hproj.congr (encOut := encBits) fun _ => rfl) indStep_inSpace
    ⟨4, fun s₀ l i _ => by
      obtain ⟨hm, hl, ha, hr, hp⟩ := foldl_indStep_bounds (l.take i) s₀
      have ha' := length_encNat_le_of_le_max ha
      have hr' := length_encNat_le_of_le_max hr
      have hp' := length_encNat_le_of_le_max hp
      simp only [encIndState_apply, encIndStateFields, length_encProd, hm, encBits_apply,
        encBool_apply, List.length_singleton] at *
      omega⟩
  exact (budget_comp_linear
    (show ComputableInSpace finishInd encIndState encNat fun s => (encIndState s).length by
      space [finishInd]) hfold).of_enc_eq fun q =>
    congrArg encNat (evalIndicatorModSafe_eq_fold q.1.1 q.1.2 (proj q.2)).symm

/-- Stream `if p = 0 then 0 else proj a % p` from a read-only input `a` using space
`O(p.size + log |encA a|)` (independent of `(proj a).size`), by specializing
`evalIndicatorModSafe_context` to the singleton coordinate `[proj a]` with label `[true]`. -/
private theorem natModSafe_context {α : Type} {encA : α ↪ List Bool} {proj : α → ℕ}
    (hproj : ComputableInLogSpace proj encA encNat) :
    ComputableInSpace (fun q : ℕ × α => if q.1 = 0 then 0 else proj q.2 % q.1)
      (encProd encNat encA) encNat
      fun q => (encNat q.1).length + (encA q.2).length.log2 := by
  have hsing : ComputableInLogSpace (fun a => [proj a]) encA encNatList :=
    ComputableInLogSpace.listSingleton.comp hproj
  refine ((evalIndicatorModSafe_context hsing).comp_logSpace_context
    (f := fun q : ℕ × α => ((q.1, [true]), q.2)) (S := fun a => (encA a).length.log2)
    (by logspace)
    ⟨2, fun q => by simp only [length_encProd, encBits_apply, List.length_singleton]; omega⟩
    fun _ => le_rfl).of_enc_eq fun q => congrArg encNat ?_
  by_cases hp : q.1 = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    rw [← indProd_eq_evalIndicatorMod (Nat.pos_of_ne_zero hp)]
    simp [indProd, litFactorMod, hp, Nat.mul_mod_mod]

/-! ### Streaming `evalWiringByEnumeration` in small space -/

/-- Work-space bound for streaming `evalWiringByEnumeration C wiring q`: the encoded length of the
circuit index, the binary sizes of the layer and modulus, the two adjacent layer bit-widths, and
the logarithm of the encoded query length. -/
@[expose] def wiringSpaceBound {I : Type} (encI : I ↪ List Bool) (C : I → LayeredCircuit)
    (q : WiringMLEQuery I) : ℕ :=
  (encI q.index).length + q.layer.size + q.modulus.size +
    (C q.index).width (q.layer + 1) + (C q.index).width q.layer +
    (encWiringMLEQuery I encI encNat q).length.log2

private theorem encWiringMLEQuery_logSpace_fields {I : Type} (encI : I ↪ List Bool) :
    let encQ := encWiringMLEQuery I encI encNat
    ComputableInLogSpace (fun q : WiringMLEQuery I => q.index) encQ encI ∧
    ComputableInLogSpace (fun q : WiringMLEQuery I => q.gate) encQ encGate ∧
    ComputableInLogSpace (fun q : WiringMLEQuery I => q.layer) encQ encNat ∧
    ComputableInLogSpace (fun q : WiringMLEQuery I => q.modulus) encQ encNat ∧
    ComputableInLogSpace (fun q : WiringMLEQuery I => q.z) encQ encNatList ∧
    ComputableInLogSpace (fun q : WiringMLEQuery I => q.y) encQ encNatList ∧
    ComputableInLogSpace (fun q : WiringMLEQuery I => q.w) encQ encNatList := by
  open ComputableInLogSpace in
  have hF : ComputableInLogSpace
      (fun q : WiringMLEQuery I => (q.index, q.gate, q.layer, q.modulus, q.z, q.y, q.w))
      (encWiringMLEQuery I encI encNat) (encWiringMLEQueryFields I encI encNat) :=
    of_eq (encWiringMLEQuery_apply I encI encNat)
  have h1 := snd' hF
  have h2 := snd' h1
  have h3 := snd' h2
  have h4 := snd' h3
  have h5 := snd' h4
  exact ⟨fst' hF, fst' h1, fst' h2, fst' h3, fst' h4, fst' h5, snd' h5⟩

private def wiringLowBitsAddr {I : Type} (C : I → LayeredCircuit) (p : ℕ × WiringMLEQuery I) :
    WiringQuery I :=
  let kOut := (C p.2.index).width (p.2.layer + 1)
  let kIn := (C p.2.index).width p.2.layer
  let n := 2 ^ kIn
  ⟨p.2.index, p.2.gate, p.2.layer,
    (lowBits kOut (p.1 / n / n)).reverse,
    (lowBits kIn (p.1 / n % n)).reverse,
    (lowBits kIn (p.1 % n)).reverse⟩

private def wiringLowBitsTerm {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (p : ℕ × WiringMLEQuery I) : ℕ :=
  let a := wiringLowBitsAddr C p
  let w1 := if p.2.modulus = 0 then 0 else evalIndicatorMod p.2.modulus a.outGate p.2.z
  let w2 := if p.2.modulus = 0 then 0 else evalIndicatorMod p.2.modulus a.leftGate p.2.y
  let w3 := if p.2.modulus = 0 then 0 else evalIndicatorMod p.2.modulus a.rightGate p.2.w
  if wiring a then (w1 * w2 * w3) % max p.2.modulus 1 else 0

private theorem evalWiringByEnumeration_eq_lowBits {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : WiringMLEQuery I) :
    evalWiringByEnumeration C wiring q =
      (∑ j ∈ Finset.range ((C q.index).wiringTripleCount q.layer),
        wiringLowBitsTerm C wiring (j, q)) % max q.modulus 1 := by
  rw [evalWiringByEnumeration_eq]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range, LayeredCircuit.wiringTripleCount] at hj
  have hbw {w a : ℕ} (ha : a < 2 ^ w) : binaryWord w a = (lowBits w a).reverse := by
    rw [← binaryWord_reverse_eq_lowBits ha, List.reverse_reverse]
  have h1 : j / 2 ^ (C q.index).width q.layer / 2 ^ (C q.index).width q.layer <
      2 ^ (C q.index).width (q.layer + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    rwa [← mul_assoc]
  dsimp only [wiringLowBitsTerm, wiringLowBitsAddr]
  rw [hbw h1, hbw (Nat.mod_lt _ (pow_pos two_pos _)), hbw (Nat.mod_lt _ (pow_pos two_pos _))]
  by_cases hm0 : q.modulus = 0 <;> simp [hm0, Nat.mod_one]

private theorem length_sum_wiringLowBitsTerm_le {I : Type} (encI : I ↪ List Bool)
    (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool) (q : WiringMLEQuery I) :
    (encNat (∑ j ∈ Finset.range ((C q.index).wiringTripleCount q.layer),
      wiringLowBitsTerm C wiring (j, q))).length ≤ 2 * (wiringSpaceBound encI C q + 1) := by
  have hmax : max q.modulus 1 ≤ 2 ^ q.modulus.size :=
    max_le (Nat.lt_size_self _).le Nat.one_le_two_pow
  have hle : ∑ j ∈ Finset.range ((C q.index).wiringTripleCount q.layer),
      wiringLowBitsTerm C wiring (j, q) ≤
      2 ^ ((C q.index).width (q.layer + 1) + 2 * (C q.index).width q.layer + q.modulus.size) := by
    calc _ ≤ (Finset.range ((C q.index).wiringTripleCount q.layer)).card • 2 ^ q.modulus.size :=
          Finset.sum_le_card_nsmul _ _ _ fun j _ => by
            dsimp only [wiringLowBitsTerm]
            split
            · exact (Nat.mod_lt _ (by omega)).le.trans hmax
            · exact Nat.zero_le _
      _ = _ := by
          simp only [Finset.card_range, smul_eq_mul, LayeredCircuit.wiringTripleCount, ← pow_add]
          congr 1
          omega
  have hlen := length_encNat_le_of_lt_two_pow
    (hle.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
  simp only [wiringSpaceBound]
  omega

/-- **Streaming `ComputableInSpace` bound for `evalWiringByEnumeration`**: given binary-layer
widths in space `O(|encI ι| + i.size + width)` and a linear-space Boolean wiring predicate on
compact binary `WiringQuery I` inputs, `evalWiringByEnumeration C wiring` runs in work space
`O(wiringSpaceBound encI C q)` without copying `q.z`, `q.y`, or `q.w` onto a work tape. -/
theorem computableInSpace_evalWiringByEnumeration {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hwidth : ComputableInSpace (fun p : I × ℕ => (C p.1).width p.2)
      (encProd encI encNat) encNat fun p => (encI p.1).length + p.2.size + (C p.1).width p.2)
    {wiring : WiringQuery I → Bool}
    (hw : ComputableInSpace wiring (encWiringQuery I encI encNat) encBool
      fun a => (encWiringQuery I encI encNat a).length) :
    ComputableInSpace (evalWiringByEnumeration C wiring)
      (encWiringMLEQuery I encI encNat) encNat (wiringSpaceBound encI C) := by
  let encQ := encWiringMLEQuery I encI encNat
  let B := wiringSpaceBound encI C
  let T (p : ℕ × WiringMLEQuery I) := (encNat p.1).length + B p.2
  obtain ⟨hidxL, hgateL, hlayerL, hmodL, hzL, hyL, hwL⟩ := encWiringMLEQuery_logSpace_fields encI
  have ofLog {β : Type} {encB : β ↪ List Bool} {g : WiringMLEQuery I → β}
      (hg : ComputableInLogSpace g encQ encB) (h : (fun q => (encB (g q)).length) ≼ B) :
      ComputableInSpace g encQ encB B :=
    (logSpace_inSpace_self hg).weaken
      (h.add (.of_le fun q => by dsimp only [B, encQ, wiringSpaceBound]; omega))
  have hidx := ofLog hidxL (.of_le fun q => by dsimp only [B, wiringSpaceBound]; omega)
  have hgate := ofLog hgateL ⟨1, fun q => by
    have : (encGate q.gate).length = 1 := by cases q.gate <;> decide
    dsimp only; omega⟩
  have hlayer := ofLog hlayerL (.of_le fun q => by
    simp only [B, wiringSpaceBound, length_encNat_eq_size]; omega)
  have hmod := ofLog hmodL (.of_le fun q => by
    simp only [B, wiringSpaceBound, length_encNat_eq_size]; omega)
  have hkIn : ComputableInSpace (fun q : WiringMLEQuery I => (C q.index).width q.layer)
      encQ encNat B :=
    budget_comp (g := fun p : I × ℕ => (C p.1).width p.2) hwidth (budget_prod hidx hlayer)
      (.of_le fun q => by dsimp only [B, wiringSpaceBound]; omega)
  have hkOut : ComputableInSpace (fun q : WiringMLEQuery I => (C q.index).width (q.layer + 1))
      encQ encNat B :=
    budget_comp (g := fun p : I × ℕ => (C p.1).width p.2) hwidth
      (budget_prod hidx (budget_natSucc hlayer))
      (.of_le_linear 1 2 fun q => by
        have hadd := length_encNat_add_le_add q.layer 1
        simp only [length_encNat_eq_size, show (1 : ℕ).size = 1 by decide] at hadd
        dsimp only [B, wiringSpaceBound]; omega)
  have hn := budget_twoPow hkIn (.of_le fun q => by dsimp only [B, wiringSpaceBound]; omega)
  have _ := budget_twoPow hkOut (.of_le fun q => by dsimp only [B, wiringSpaceBound]; omega)
  have hcount : ComputableInSpace (fun q => (C q.index).wiringTripleCount q.layer)
      encQ encNat B := by
    space [LayeredCircuit.wiringTripleCount]
  have hcov : CoversContext encNat encQ T :=
    .of_le fun p => by dsimp only [T, B, encQ, wiringSpaceBound]; omega
  have hlog : (fun p : ℕ × WiringMLEQuery I => (encQ p.2).length.log2) ≼ T :=
    .of_le fun p => by dsimp only [T, B, encQ, wiringSpaceBound]; omega
  have lift {β : Type} {encB : β ↪ List Bool} {g : WiringMLEQuery I → β}
      (hg : ComputableInSpace g encQ encB B) :=
    budget_ofInput hg hcov (.of_le fun p => Nat.le_add_left _ _)
  have hj := budget_registers hcov
  have hmodT := lift hmod
  have hnT := lift hn
  have hbits {k v : ℕ × WiringMLEQuery I → ℕ}
      (hk : ComputableInSpace k (encProd encNat encQ) encNat T)
      (hv : ComputableInSpace v (encProd encNat encQ) encNat T) (hkb : k ≼ T) :=
    budget_bitsReverse (budget_comp_linear listToBits (budget_lowBits hk hv hkb))
  have haddr : ComputableInSpace (wiringLowBitsAddr C) (encProd encNat encQ)
      (encWiringQuery I encI encNat) T :=
    encWiringQuery_mk_budget I encI encNat (lift hidx) (lift hgate) (lift hlayer)
      (hbits (lift hkOut) (budget_natDiv (budget_natDiv hj hnT) hnT)
        (.of_le fun p => by dsimp only [T, B, wiringSpaceBound]; omega))
      (hbits (lift hkIn) (budget_natMod (budget_natDiv hj hnT) hnT)
        (.of_le fun p => by dsimp only [T, B, wiringSpaceBound]; omega))
      (hbits (lift hkIn) (budget_natMod hj hnT)
        (.of_le fun p => by dsimp only [T, B, wiringSpaceBound]; omega))
  have _ := budget_comp_linear hw haddr
  have hweight {g : WiringQuery I → List Bool} {proj : WiringMLEQuery I → List ℕ}
      (hg : ComputableInSpace (fun p : ℕ × WiringMLEQuery I =>
        (p.2.modulus, g (wiringLowBitsAddr C p))) (encProd encNat encQ) (encProd encNat encBits) T)
      (hp : ComputableInLogSpace proj encQ encNatList) :=
    budget_let (S := fun q => (encQ q).length.log2) hg (evalIndicatorModSafe_context hp) hcov hlog
  have _ := hweight (g := WiringQuery.outGate) (by space) hzL
  have _ := hweight (g := WiringQuery.leftGate) (by space) hyL
  have _ := hweight (g := WiringQuery.rightGate) (by space) hwL
  have _ := budget_natMax hmodT (budget_const 1)
  have hterm : ComputableInSpace (wiringLowBitsTerm C wiring) (encProd encNat encQ) encNat T := by
    space [wiringLowBitsTerm]
  have htot : ComputableInSpace
      (fun q => ∑ j ∈ Finset.range ((C q.index).wiringTripleCount q.layer),
        wiringLowBitsTerm C wiring (j, q)) encQ encNat B :=
    (hcount.sumWith hterm ⟨2, length_sum_wiringLowBitsTerm_le encI C wiring⟩).weaken
      ⟨2, fun q => by dsimp only [B, encQ, wiringSpaceBound]; omega⟩
  exact (budget_natMod htot (budget_natMax hmod (budget_const 1))).of_enc_eq fun q =>
    congrArg encNat (evalWiringByEnumeration_eq_lowBits C wiring q)

/-! ### `O(log S)` work-space decider for `LineEquation.Correct` -/

/-- Work-space bound for deciding `LineEquation.Correct q C`: the encoded length of the circuit
index, the binary sizes of the layer, modulus and depth, the two adjacent layer bit-widths when
`q.layer` is in range and `0 < q.modulus` (zero on out-of-range layers or zero modulus), and the
logarithm of the encoded query length. -/
@[expose] def lineSpaceBound {I : Type} (encI : I ↪ List Bool) (C : I → LayeredCircuit)
    (q : LineEquation I) : ℕ :=
  (encI q.index).length + q.layer.size + q.modulus.size + ((C q.index).depth).size +
    (if q.layer < (C q.index).depth ∧ 0 < q.modulus then
      (C q.index).width (q.layer + 1) + (C q.index).width q.layer
    else 0) +
    (encLineEquation I encI q).length.log2 + 1

private theorem encLineEquation_logSpace_fields {I : Type} (encI : I ↪ List Bool) :
    let enc := encLineEquation I encI
    ComputableInLogSpace (fun q : LineEquation I => q.index) enc encI ∧
    ComputableInLogSpace (fun q : LineEquation I => q.layer) enc encNat ∧
    ComputableInLogSpace (fun q : LineEquation I => q.modulus) enc encNat ∧
    ComputableInLogSpace (fun q : LineEquation I => q.point) enc encNatList ∧
    ComputableInLogSpace (fun q : LineEquation I => q.left) enc encNatList ∧
    ComputableInLogSpace (fun q : LineEquation I => q.right) enc encNatList ∧
    ComputableInLogSpace (fun q : LineEquation I => q.claim) enc encNat ∧
    ComputableInLogSpace (fun q : LineEquation I => q.atZero) enc encNat ∧
    ComputableInLogSpace (fun q : LineEquation I => q.atOne) enc encNat := by
  open ComputableInLogSpace in
  have hF : ComputableInLogSpace
      (fun q : LineEquation I =>
        (q.index, q.layer, q.modulus, q.point, q.left, q.right, q.claim, q.atZero, q.atOne))
      (encLineEquation I encI) (encLineEquationFields I encI) :=
    of_eq (encLineEquation_apply I encI)
  have h1 := snd' hF
  have h2 := snd' h1
  have h3 := snd' h2
  have h4 := snd' h3
  have h5 := snd' h4
  have h6 := snd' h5
  have h7 := snd' h6
  exact ⟨fst' hF, fst' h1, fst' h2, fst' h3, fst' h4, fst' h5, fst' h6, fst' h7, snd' h7⟩

private def lineToWiringMLE {I : Type} (g : Gate) (q : LineEquation I) : WiringMLEQuery I :=
  ⟨q.index, g, q.layer, q.modulus, q.point, q.left, q.right⟩

private theorem lineToWiringMLE_logSpace {I : Type} (encI : I ↪ List Bool) (g : Gate) :
    ComputableInLogSpace (lineToWiringMLE g) (encLineEquation I encI)
      (encWiringMLEQuery I encI encNat) := by
  obtain ⟨hidx, hlayer, hmod, hpt, hleft, hright, -, -, -⟩ := encLineEquation_logSpace_fields encI
  have hF : ComputableInLogSpace
      (fun q : LineEquation I => (q.index, g, q.layer, q.modulus, q.point, q.left, q.right))
      (encLineEquation I encI) (encWiringMLEQueryFields I encI encNat) := by
    logspace
  exact hF.congr fun q => (encWiringMLEQuery_apply I encI encNat (lineToWiringMLE g q)).symm

private theorem log2_lineToWiringMLE_le {I : Type} (encI : I ↪ List Bool) (g : Gate)
    (q : LineEquation I) :
    (encWiringMLEQuery I encI encNat (lineToWiringMLE g q)).length.log2 ≤
      (encLineEquation I encI q).length.log2 + 2 := by
  have hgl : (encGate g).length = 1 := by cases g <;> decide
  have hlen : (encWiringMLEQuery I encI encNat (lineToWiringMLE g q)).length ≤
      (encLineEquation I encI q).length + 3 := by
    simp only [lineToWiringMLE, encWiringMLEQuery_apply, encWiringMLEQueryFields,
      encLineEquation_apply, encLineEquationFields, length_encProd, hgl]
    omega
  have hlt : (encWiringMLEQuery I encI encNat (lineToWiringMLE g q)).length <
      2 ^ ((encLineEquation I encI q).length.log2 + 3) := by
    have hself := Nat.lt_log2_self (n := (encLineEquation I encI q).length)
    have hpow : 1 ≤ 2 ^ (encLineEquation I encI q).length.log2 := Nat.one_le_two_pow
    rw [pow_add] at hself ⊢
    omega
  exact (Nat.eq_zero_or_pos _).elim (fun h0 => by rw [h0]; exact Nat.zero_le _) fun hpos =>
    Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').mpr hlt)

private theorem lineEquation_validGuard_inSpace {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hdepth : ComputableInSpace (fun ι => (C ι).depth) encI encNat
      fun ι => (encI ι).length + ((C ι).depth).size) :
    ComputableInSpace
      (fun q : LineEquation I => decide (q.layer < (C q.index).depth) && decide (0 < q.modulus))
      (encLineEquation I encI) encBool
      fun q => (encI q.index).length + q.layer.size + q.modulus.size + ((C q.index).depth).size +
        (encLineEquation I encI q).length.log2 := by
  let enc := encLineEquation I encI
  let Sc (q : LineEquation I) :=
    (encI q.index).length + q.layer.size + q.modulus.size + ((C q.index).depth).size +
      (enc q).length.log2
  obtain ⟨hidxL, hlayerL, hmodL, -, -, -, -, -, -⟩ := encLineEquation_logSpace_fields encI
  have hidxC : ComputableInSpace (fun q : LineEquation I => q.index) enc encI Sc :=
    (logSpace_inSpace_self hidxL).mono_le fun q => by dsimp only [Sc, enc]; omega
  have hlayerC : ComputableInSpace (fun q : LineEquation I => q.layer) enc encNat Sc :=
    (logSpace_inSpace_self hlayerL).mono_le fun q => by
      simp only [Sc, enc, length_encNat_eq_size]; omega
  have hmodC : ComputableInSpace (fun q : LineEquation I => q.modulus) enc encNat Sc :=
    (logSpace_inSpace_self hmodL).mono_le fun q => by
      simp only [Sc, enc, length_encNat_eq_size]; omega
  have hdepthC : ComputableInSpace (fun q : LineEquation I => (C q.index).depth) enc encNat Sc :=
    budget_comp (g := fun ι => (C ι).depth) hdepth hidxC
      (.of_le fun q => by dsimp only [Sc]; omega)
  space

/-- **Small-space decider for `LineEquation.Correct`** from a direct linear-space binary wiring
predicate, polymorphic in the circuit family index type `I` and encoding `encI`. Out-of-range
layers and zero moduli are rejected immediately without evaluating layer widths. -/
theorem exists_computableInSpace_lineEquation {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hdepth : ComputableInSpace (fun ι => (C ι).depth) encI encNat
      fun ι => (encI ι).length + ((C ι).depth).size)
    (hwidth : ComputableInSpace (fun p : I × ℕ => (C p.1).width p.2)
      (encProd encI encNat) encNat fun p => (encI p.1).length + p.2.size + (C p.1).width p.2)
    {wiring : WiringQuery I → Bool}
    (hw : ComputableInSpace wiring (encWiringQuery I encI encNat) encBool
      fun a => (encWiringQuery I encI encNat a).length)
    (hc : ∀ ι g i, i < (C ι).depth →
      ∀ (a : Fin ((C ι).width (i + 1)) → Bool) (b c : Fin ((C ι).width i) → Bool),
        wiring ⟨ι, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g i a b c) :
    ∃ dec : LineEquation I → Bool,
      ComputableInSpace dec (encLineEquation I encI) encBool (lineSpaceBound encI C) ∧
      ∀ q, dec q = true ↔ q.Correct C := by
  let enc := encLineEquation I encI
  have heval := computableInSpace_evalWiringByEnumeration hwidth hw
  obtain ⟨-, -, hmodL, -, -, -, hclaimL, hat0L, hat1L⟩ := encLineEquation_logSpace_fields encI
  have hcond := lineEquation_validGuard_inSpace hdepth
  let St (q : LineEquation I) :=
    (encI q.index).length + q.layer.size + q.modulus.size +
      (C q.index).width (q.layer + 1) + (C q.index).width q.layer + (enc q).length.log2
  have hmodT : ComputableInSpace (fun q : LineEquation I => q.modulus) enc encNat St :=
    (logSpace_inSpace_self hmodL).mono_le fun q => by
      have := length_encNat_eq_size q.modulus
      dsimp only [St, enc]
      omega
  let red (proj : LineEquation I → ℕ) (q : LineEquation I) :=
    if q.modulus = 0 then 0 else proj q % q.modulus
  have hred {proj : LineEquation I → ℕ} (hp : ComputableInLogSpace proj enc encNat) :
      ComputableInSpace (red proj) enc encNat St :=
    (bindWith (h := LineEquation.modulus) (Sg := fun q => (enc q).length.log2)
      hmodT (natModSafe_context hp)).weaken ⟨3, fun q => by
        dsimp only [St]
        omega⟩
  let W (g : Gate) (q : LineEquation I) := evalWiringByEnumeration C wiring (lineToWiringMLE g q)
  have hW (g : Gate) : ComputableInSpace (W g) enc encNat St :=
    (heval.comp_logSpace (lineToWiringMLE_logSpace encI g)).weaken ⟨3, fun q => by
      have hlog := log2_lineToWiringMLE_le encI g q
      dsimp only [wiringSpaceBound, lineToWiringMLE, St, enc] at hlog ⊢
      omega⟩
  have heq : ComputableInSpace (fun q => decide (red LineEquation.claim q =
      (W .add q * ((red LineEquation.atZero q + red LineEquation.atOne q) % q.modulus) +
        W .mul q * ((red LineEquation.atZero q * red LineEquation.atOne q) % q.modulus)) %
          q.modulus)) enc encBool St := by
    have _ := hred hclaimL
    have _ := hred hat0L
    have _ := hred hat1L
    have _ := hW .add
    have _ := hW .mul
    space
  have hdec : ComputableInSpace _ enc encBool (lineSpaceBound encI C) :=
    (hcond.ite heq (constZero false)).weaken ⟨2, fun q => by
      dsimp only [St, enc, lineSpaceBound]
      by_cases hi : q.layer < (C q.index).depth <;> by_cases hm : 0 < q.modulus <;>
        (simp only [hi, hm, decide_true, decide_false, Bool.and_self, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, and_self, and_false, false_and]
         omega)⟩
  refine ⟨_, hdec, fun q => ?_⟩
  rw [LineEquation.correct_iff_evalWiringByEnumeration q (fun g hi => hc q.index g q.layer hi)]
  by_cases hi : q.layer < (C q.index).depth <;> by_cases hm : 0 < q.modulus
  · simp only [red, W, lineToWiringMLE, hi, hm, hm.ne', decide_true, Bool.and_self, ↓reduceIte,
      decide_eq_true_eq, true_and]
    simp only [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
  · simp [hi, hm]
  · simp [hi, hm]
  · simp [hi, hm]

/-- **Small-space decider for `LineEquation.Correct` from unary-index wiring**: Boolean-cube /
`ZMod p` step toward doubly-efficient GKR wiring delegation, following [Thaler][Thaler2022], §4.6.6
(author manuscript, 18 July 2023, printed pp. 66–67 / PDF pp. 67–68) and repository-recorded
[Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015], §4.2, Claim 4.6 (paywalled J. ACM
2015 pagination not verified firsthand). Tightens `lineEquation_mem_PSPACE_of_unaryWiring` to work
space `O(lineSpaceBound encNat C q)`, which pairs with `exists_lineSpaceBound_ofSumcheckEnd_le` to
give `O((S n).log2 + 1)` on sumcheck-end queries. -/
theorem exists_computableInSpace_lineEquation_of_unaryWiring {C : ℕ → LayeredCircuit}
    (hdepth : ComputableInSpace (fun n => (C n).depth) encNat encNat
      fun n => n.size + ((C n).depth).size)
    (hwidth : ComputableInSpace (fun p : ℕ × ℕ => (C p.1).width p.2)
      (encProd encNat encNat) encNat fun p => p.1.size + p.2.size + (C p.1).width p.2)
    {wiring : WiringQuery ℕ → Bool}
    (hw : ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hc : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c) :
    ∃ dec : LineEquation ℕ → Bool,
      ComputableInSpace dec (encLineEquation ℕ encNat) encBool (lineSpaceBound encNat C) ∧
      ∀ q, dec q = true ↔ q.Correct C := by
  have hwLin : ComputableInSpace wiring (encWiringQuery ℕ encNat encNat) encBool
      fun a => (encWiringQuery ℕ encNat encNat a).length :=
    (computableInSpace_wiring_of_unaryLogSpace hw).weaken ⟨2, fun a => by
      have h1 : a.index.size ≤ (encWiringQuery ℕ encNat encNat a).length := by
        simpa only [length_encNat_eq_size] using encWiringQuery_index_length_le ℕ encNat encNat a
      have h2 := Nat.log2_le_self (encWiringQuery ℕ encNat encNat a).length
      dsimp only
      omega⟩
  exact exists_computableInSpace_lineEquation
    (hdepth.mono_le fun n => by rw [length_encNat_eq_size])
    (hwidth.mono_le fun p => by rw [length_encNat_eq_size])
    hwLin hc

/-! ### Polynomial-time computability and `O(log S)` specialization of `lineSpaceBound` -/

private theorem computableInPolyTime_lineSpaceBound_base {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hdepth : ComputableInPolyTime (fun ι => (C ι).depth) encI encNat) :
    ComputableInPolyTime
      (fun q : LineEquation I => (encI q.index).length + q.layer.size + q.modulus.size +
        ((C q.index).depth).size + (encLineEquation I encI q).length.log2 + 1)
      (encLineEquation I encI) encUnary := by
  let enc := encLineEquation I encI
  have hlenI : ComputableInPolyTime (fun ι : I => (encI ι).length) encI encUnary :=
    (ComputableInLogSpace.bitsLength.comp'
      (.of_eq (encIn := encI) (encMid := encBits) fun _ => rfl)).computableInPolyTime
  have hsizeU : ComputableInPolyTime Nat.size encNat encUnary := by
    have h := (ComputableInLogSpace.bitsLength.comp'
      (.of_eq (encIn := encNat) (encMid := encBits) fun _ => rfl)).computableInPolyTime
    convert h using 1
    funext n
    exact (Nat.size_eq_bits_len n).symm
  have hlogU : ComputableInPolyTime (fun q : LineEquation I => (enc q).length.log2) enc encUnary :=
    ((ComputableInLogSpace.unaryLog2 ComputableInLogSpace.bitsLength).comp'
      (.of_eq (encIn := enc) (encMid := encBits) fun _ => rfl)).computableInPolyTime
  have h1 : ComputableInPolyTime (fun q : LineEquation I => (encI q.index).length) enc encUnary :=
    hlenI.comp (by polytime)
  have h2 : ComputableInPolyTime (fun q : LineEquation I => q.layer.size) enc encUnary :=
    hsizeU.comp (by polytime)
  have h3 : ComputableInPolyTime (fun q : LineEquation I => q.modulus.size) enc encUnary :=
    hsizeU.comp (by polytime)
  have h4 : ComputableInPolyTime (fun q : LineEquation I => (C q.index).depth.size) enc encUnary :=
    hsizeU.comp (by polytime)
  open ComputableInPolyTime in
  exact unary_add' (unary_add' (unary_add' (unary_add' (unary_add' h1 h2) h3) h4) hlogU) (const 1)

/-- `lineSpaceBound encI C` is computable in polynomial time in **unary** (`encUnary`) whenever
`depth` is computable in binary polynomial time and `width` is computable in unary polynomial
time. -/
theorem computableInPolyTime_lineSpaceBound_unary {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hdepth : ComputableInPolyTime (fun ι => (C ι).depth) encI encNat)
    (hwidth : ComputableInPolyTime (fun p : I × ℕ => (C p.1).width p.2)
      (encProd encI encNat) encUnary) :
    ComputableInPolyTime (lineSpaceBound encI C) (encLineEquation I encI) encUnary := by
  let enc := encLineEquation I encI
  have hbase := computableInPolyTime_lineSpaceBound_base hdepth
  have hlt1 : ComputableInPolyTime (fun q : LineEquation I => decide (q.layer < (C q.index).depth))
      enc encBool :=
    ComputableInPolyTime.binary_lt' (by polytime) (by polytime)
  have hlt2 : ComputableInPolyTime (fun q : LineEquation I => decide (0 < q.modulus))
      enc encBool :=
    ComputableInPolyTime.binary_lt' (by polytime) (by polytime)
  have hcond : ComputableInPolyTime
      (fun q : LineEquation I => decide (q.layer < (C q.index).depth ∧ 0 < q.modulus))
      enc encBool := by
    convert ComputableInPolyTime.bool_and.comp (hlt1.prod hlt2) using 1
    funext q
    simp [Bool.decide_and]
  have hwIn : ComputableInPolyTime (fun q : LineEquation I => (C q.index).width q.layer)
      enc encUnary := by
    polytime
  have hwOut : ComputableInPolyTime (fun q : LineEquation I => (C q.index).width (q.layer + 1))
      enc encUnary := by
    polytime
  have hguard := ComputableInPolyTime.ite' hcond (ComputableInPolyTime.unary_add' hwOut hwIn)
    (ComputableInPolyTime.const 0)
  convert ComputableInPolyTime.unary_add' hbase hguard using 1
  funext q
  simp only [lineSpaceBound, decide_eq_true_eq]
  split_ifs <;> omega

/-- **`O(log S)` work-space specialization on GKR sumcheck-end queries**: whenever `n ≤ S n`,
`depth` and the prime modulus `p` are polynomially bounded in `S`, and every layer has at most
`S n` gates (`2 ^ width j ≤ S n`), `lineSpaceBound encNat C` is bounded by `K * ((S n).log2 + 1)`
uniformly over all valid `LineEquation.ofSumcheckEnd` queries. -/
theorem exists_lineSpaceBound_ofSumcheckEnd_le {C : ℕ → LayeredCircuit}
    {S p : ℕ → ℕ} (hn : ∀ n, n ≤ S n)
    (hd : PolyBounded S fun n => (C n).depth)
    (hw : ∀ n, ∀ j ≤ (C n).depth, 2 ^ (C n).width j ≤ S n)
    (hp : PolyBounded S p) :
    ∃ K : ℕ, ∀ (n i : ℕ) [Fact (p n).Prime], i < (C n).depth →
      ∀ (x : SumcheckEnd (C n) (ZMod (p n)) i) (linePoly : Polynomial (ZMod (p n))),
      lineSpaceBound encNat C (LineEquation.ofSumcheckEnd C n i (p n) x linePoly) ≤
        K * ((S n).log2 + 1) := by
  obtain ⟨Ad, ed, hde⟩ := hd.exists_le
  obtain ⟨Ap, ep, hpe⟩ := hp.exists_le
  let Kd := Ad.size + 2 * ed + 1
  let Kp := Ap.size + 2 * ep + 1
  let M := 2 * (1 + Kd) + 19 * Kp + 14
  refine ⟨1 + 2 * Kd + Kp + 2 + 2 * (M.size + 5) + 1, fun n i hprime hi x linePoly => ?_⟩
  let L := (S n).log2 + 1
  let q := LineEquation.ofSumcheckEnd C n i (p n) x linePoly
  have hL : 1 ≤ L := Nat.le_add_left 1 _
  have hns : n.size ≤ L := by
    simpa only [length_encNat_eq_size, L] using length_encNat_le_log2 (hn n)
  have hds : ((C n).depth).size ≤ Kd * L := by
    simpa only [length_encNat_eq_size, Kd, L] using length_encNat_le_of_le_mul_pow (hde n)
  have his : i.size ≤ Kd * L := (Nat.size_le_size hi.le).trans hds
  have hps : (p n).size ≤ Kp * L := by
    simpa only [length_encNat_eq_size, Kp, L] using length_encNat_le_of_le_mul_pow (hpe n)
  have hwLe (j : ℕ) (hj : j ≤ (C n).depth) : (C n).width j ≤ L := by
    have hlog : (C n).width j ≤ (S n).log2 := by
      simpa only [Nat.log2_eq_log_two] using Nat.le_log_of_pow_le one_lt_two (hw n j hj)
    omega
  have hwI := hwLe i hi.le
  have hwO := hwLe (i + 1) hi
  have hlen := LineEquation.length_ofSumcheckEnd_le encNat C n i (p n) x linePoly
  rw [length_encNat_eq_size] at hlen
  have hlenQuad : (encLineEquation ℕ encNat q).length ≤ M * (L + 1) ^ 2 := by
    have h1 : 2 * ((C n).width (i + 1) + 2 * (C n).width i) * (2 * (p n).size + 1) ≤
        6 * L * (2 * Kp * L + L) := by
      apply Nat.mul_le_mul (by omega)
      nlinarith
    have h2 : (encLineEquation ℕ encNat q).length ≤ M * L ^ 2 := by
      have hM : M * L ^ 2 = (2 * (1 + Kd) + 19 * Kp + 14) * L ^ 2 := rfl
      dsimp only [q]
      nlinarith
    exact h2.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left (Nat.le_succ L) 2))
  have hlogLen : (encLineEquation ℕ encNat q).length.log2 ≤ 2 * (M.size + 5) * L := by
    have h1 : (encLineEquation ℕ encNat q).length.size ≤ (M.size + 2 * 2 + 1) * (L.log2 + 1) := by
      simpa only [length_encNat_eq_size] using length_encNat_le_of_le_mul_pow hlenQuad
    have h2 := (Nat.log2_le_size _).trans h1
    have h3 : L.log2 + 1 ≤ 2 * L := by have := Nat.log2_le_self L; omega
    calc _ ≤ (M.size + 5) * (L.log2 + 1) := h2
      _ ≤ (M.size + 5) * (2 * L) := Nat.mul_le_mul_left _ h3
      _ = 2 * (M.size + 5) * L := by ring
  have hpPos : 0 < p n := (Fact.out : (p n).Prime).pos
  have hqIdx : q.index = n := rfl
  have hqLayer : q.layer = i := rfl
  have hqMod : q.modulus = p n := rfl
  change lineSpaceBound encNat C q ≤ (1 + 2 * Kd + Kp + 2 + 2 * (M.size + 5) + 1) * L
  rw [lineSpaceBound, hqIdx, hqLayer, hqMod, length_encNat_eq_size]
  simp only [hi, hpPos, and_self, ↓reduceIte]
  nlinarith

end Cslib.Interactive.GKR
