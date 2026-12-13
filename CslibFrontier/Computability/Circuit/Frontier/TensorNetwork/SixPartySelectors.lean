/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyLayout
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.DeriveFintype

/-!
# Selector tapes of the six-party conversion

The fixed base maps of a conversion have finitely many labelled entries. A repeated
conversion puts the same sequence of selectors in every supply header, followed by
that edge's concatenated payload. A local map checks its copies and the announced
payload widths. A passing entry is a monomial with one base-map entry per repetition.
The same selector sequence is forced on every supply wire by connectivity of the motif.

`headers_agree_iff` expresses the connectivity argument. `SelectorField.equivBits`
and `sliceFields` identify the literal strings, and `targetSlices_injective` gives
the capacity condition for recovering the input. `evalEntry_eq_monomial` groups
factors by label, with total degree given by `sum_exponent`.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum],
  “Conversion of a fixed motif,” selector grouping step.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Cslib

/-- The two demand edges. -/
inductive Demand
  | ab | cd
  deriving DecidableEq, Fintype

/-- At most one demand wire ends at each party. The two auxiliaries have a zero-width
exterior argument. -/
def targetWidth (width : Demand → ℕ) : Party → ℕ
  | .a | .b => width .ab
  | .c | .d => width .cd
  | .m | .n => 0

/-- The demand half-wire arguments at all six parties. -/
abbrev TargetFields (width : Demand → ℕ) := (v : Party) → BitString (targetWidth width v)

/-- The designated supply edge holding the locally read header at each party. -/
def anchor (v : Party) : Incident v :=
  match v with
  | .a => ⟨.ac, Or.inl rfl⟩
  | .b => ⟨.bc, Or.inl rfl⟩
  | .c => ⟨.ac, Or.inr rfl⟩
  | .d => ⟨.dn, Or.inl rfl⟩
  | .m => ⟨.am, Or.inr rfl⟩
  | .n => ⟨.dn, Or.inr rfl⟩

/-- The same local header is read on all incident wires. -/
def HeadersAgree {A : Type*} (v : Party) (h : Incident v → A) : Prop :=
  ∀ e, h e = h (anchor v)

instance {A : Type*} [DecidableEq A] (v : Party) (h : Incident v → A) :
    Decidable (HeadersAgree v h) := inferInstanceAs (Decidable (∀ e, h e = h (anchor v)))

/-- The six-party graph is connected for selector propagation. Agreement of all local
copies is equivalent to agreement with the designated global copy on `AC`. -/
theorem headers_agree_iff {A : Type*} (z : Supply → A) :
    (∀ v, HeadersAgree v (fun e => z e.val)) ↔ ∀ e, z e = z .ac := by
  constructor
  · intro h
    have am : z .am = z .ac := h .a ⟨.am, Or.inl rfl⟩
    have cm : z .cm = z .ac := h .c ⟨.cm, Or.inl rfl⟩
    have bc : z .bc = z .ac := h .c ⟨.bc, Or.inr rfl⟩
    have cn : z .cn = z .ac := h .c ⟨.cn, Or.inl rfl⟩
    have dn : z .dn = z .ac := (h .n ⟨.cn, Or.inr rfl⟩).symm.trans cn
    have bn : z .bn = z .ac := (h .b ⟨.bn, Or.inl rfl⟩).trans bc
    have dm : z .dm = z .ac := (h .m ⟨.dm, Or.inr rfl⟩).trans am
    intro e
    cases e <;> first | rfl | assumption
  · intro h v e
    exact (h e.val).trans (h (anchor v).val).symm

/-- A supply field consists of `u` selectors of `s` bits, followed by its payload. -/
structure SelectorField (u s payload : ℕ) where
  /-- The header, in copy order. -/
  header : Fin u → BitString s
  /-- The concatenation of the selected payload slices. -/
  bits : BitString payload
  deriving DecidableEq

/-- Flatten the header and payload into `u*s + payload` physical bits. -/
def SelectorField.equivBits (u s payload : ℕ) : SelectorField u s payload ≃
    BitString (u * s + payload) where
  toFun x j := (finSumFinEquiv.symm j).elim
    (fun i => let p := finProdFinEquiv.symm i; x.header p.1 p.2) x.bits
  invFun x := ⟨fun i j => x (finSumFinEquiv (.inl (finProdFinEquiv (i, j)))),
    fun j => x (finSumFinEquiv (.inr j))⟩
  left_inv x := by
    cases x
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  right_inv x := by
    funext j
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · simp only [Equiv.symm_apply_apply, Sum.elim_inl, Prod.eta, Equiv.apply_symm_apply]
    · simp only [Equiv.symm_apply_apply, Sum.elim_inr]

instance (u s payload : ℕ) : Fintype (SelectorField u s payload) :=
  Fintype.ofEquiv _ (SelectorField.equivBits u s payload).symm

/-- The concatenation of an ordered width vector is in bijection with its literal slices. -/
def sliceFields {u : ℕ} (width : Fin u → ℕ) :
    BitString (∑ i, width i) ≃ ((i : Fin u) → BitString (width i)) where
  toFun x i j := x (finSigmaFinEquiv (n := width) ⟨i, j⟩)
  invFun x j := let p := (finSigmaFinEquiv (n := width)).symm j; x p.1 p.2
  left_inv x := by
    funext j
    let e := finSigmaFinEquiv (n := width)
    obtain ⟨a, rfl⟩ := e.surjective j
    exact congrArg (fun t => x (e t)) (e.symm_apply_apply a)
  right_inv x := by
    funext i j
    let e := finSigmaFinEquiv (n := width)
    exact congrArg (fun t => x t.1 t.2) (e.symm_apply_apply ⟨i, j⟩)

/-- Reshape a field with a declared width justified by its selected slice widths. -/
def sliceAtWidth {u b : ℕ} (width : Fin u → ℕ) (h : (∑ i, width i) = b) :
    BitString b ≃ ((i : Fin u) → BitString (width i)) :=
  (Equiv.cast (congrArg BitString h.symm)).trans (sliceFields width)

/-- Read the demand fields across the copies, extending by zero or truncating to fit.
The two auxiliary parties have zero-width fields. -/
def targetSlices {u : ℕ} (old base : Demand → ℕ) (x : TargetFields old)
    (v : Party) : Fin u → BitString (targetWidth base v) :=
  sliceFields (fun _ => targetWidth base v) (BitString.zeroExtend (x v))

/-- With enough total capacity the slices recover every demand field. -/
theorem targetSlices_injective {u : ℕ} {old base : Demand → ℕ}
    (fits : ∀ v, targetWidth old v ≤ ∑ _i : Fin u, targetWidth base v) :
    Function.Injective (targetSlices (u := u) old base) := by
  intro x y h
  funext v
  exact BitString.zeroExtend_injective (fits v)
    ((sliceFields (fun _ : Fin u => targetWidth base v)).injective (congrFun h v))

/-- The payload width announced for each edge is the sum of its selected widths. -/
def payloadWidth {E : Type*} {N u : ℕ} (width : Fin N → E → ℕ) (selector : Fin u → Fin N)
    (e : E) : ℕ := ∑ i, width (selector i) e

/-- Canonically encode each actual selector in an `s`-bit header. -/
def encodeSelectors {N u s : ℕ} (hN : N ≤ 2 ^ s) (selector : Fin u → Fin N) :
    Fin u → BitString s :=
  fun i => (BitString.equivFin s).symm ⟨(selector i).val, (selector i).isLt.trans_le hN⟩

/-- Read the `u` selectors and reject any unused `s`-bit code. -/
def decodeSelectors {u s : ℕ} (N : ℕ) (header : Fin u → BitString s) :
    Option (Fin u → Fin N) :=
  if allowed : ∀ i, (BitString.equivFin s (header i)).val < N then
    some (fun i => ⟨_, allowed i⟩)
  else none

/-- The two selector operations agree on every typed sequence. -/
@[simp] theorem decode_encodeSelectors {N u s : ℕ} (hN : N ≤ 2 ^ s)
    (selector : Fin u → Fin N) :
    decodeSelectors N (encodeSelectors hN selector) = some selector := by
  have h (i : Fin u) : (BitString.equivFin s (encodeSelectors hN selector i)).val =
      (selector i).val := by simp only [encodeSelectors, Equiv.apply_symm_apply]
  have ha : ∀ i, (BitString.equivFin s (encodeSelectors hN selector i)).val < N :=
    fun i => (h i).symm ▸ (selector i).isLt
  rw [decodeSelectors, dite_eq_left ha]
  congr 1
  funext i
  exact Fin.ext (h i)

/-- A passing header has one canonical representation of exactly the decoded sequence. -/
theorem encode_of_decodeSelectors {N u s : ℕ} (hN : N ≤ 2 ^ s)
    {header : Fin u → BitString s} {selector : Fin u → Fin N}
    (h : decodeSelectors N header = some selector) : encodeSelectors hN selector = header := by
  unfold decodeSelectors at h
  split at h
  · obtain rfl := Option.some.inj h
    funext i
    apply (BitString.equivFin s).injective
    rw [encodeSelectors, Equiv.apply_symm_apply]
  · contradiction

/-- Label a scalar by its base selector, party and exact source and target coordinates. -/
structure EntryIndex {N : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ) where
  /-- The chosen base term. -/
  selector : Fin N
  /-- Party at which the local map acts. -/
  party : Party
  /-- Its incident supply fields. -/
  source : SourceFields (width selector) party
  /-- Its demand half-wire, with a zero-width field at an auxiliary party. -/
  output : BitString (targetWidth target party)
  deriving DecidableEq

instance {N : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ) :
    Fintype (EntryIndex width target) :=
  let e : (Σ s : Fin N, Σ v : Party, SourceFields (width s) v ×
      BitString (targetWidth target v)) ≃ EntryIndex width target :=
    ⟨fun ⟨s, v, x, y⟩ => ⟨s, v, x, y⟩, fun ⟨s, v, x, y⟩ => ⟨s, v, x, y⟩,
      fun _ => rfl, fun _ => rfl⟩
  Fintype.ofEquiv _ e

/-- The entry label in each repetition, using the actual selected slices of the payloads. -/
def readEntries {N u : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (v : Party) (selector : Fin u → Fin N) (payload : Supply → ℕ)
    (hwidth : payloadWidth width selector = payload)
    (bits : (e : Incident v) → BitString (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (i : Fin u) : EntryIndex width target :=
  ⟨selector i, v, fun e =>
    sliceAtWidth (fun j => width (selector j) e.val) (congrFun hwidth e.val) (bits e) i,
    output i⟩

/-- Check the local copies, the fixed selector range and the declared total payload.
A valid map entry returns its `u` scalar labels in copy order. -/
def localEntry {N u s : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (v : Party) (payload : Supply → ℕ)
    (x : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) :
    Option (Fin u → EntryIndex width target) :=
  if HeadersAgree v (fun e => (x e).header) then
    (decodeSelectors N (x (anchor v)).header).bind fun selector =>
      if h : payloadWidth width selector = payload then
        some (readEntries width target v selector payload h (fun e => (x e).bits) output)
      else none
  else none

/-- A checked local entry evaluates to its scalar monomial. Rejection evaluates to zero. -/
def evalEntry {R : Type*} [CommMonoid R] [Zero R] {N u : ℕ} {width : Fin N → Supply → ℕ}
    {target : Demand → ℕ} (scalar : EntryIndex width target → R)
    (labels : Option (Fin u → EntryIndex width target)) : R :=
  labels.elim 0 (fun indices => ∏ i, scalar (indices i))

/-- The exponent of a scalar is the number of its occurrences in the checked entry. -/
def exponent {N u : ℕ} {width : Fin N → Supply → ℕ} {target : Demand → ℕ}
    (labels : Fin u → EntryIndex width target) (scalar : EntryIndex width target) : ℕ :=
  (Finset.univ.filter fun i => labels i = scalar).card

/-- No scalar exponent in a successful entry exceeds the number of copies. -/
theorem exponent_le {N u : ℕ} {width : Fin N → Supply → ℕ} {target : Demand → ℕ}
    (labels : Fin u → EntryIndex width target) (scalar : EntryIndex width target) :
    exponent labels scalar ≤ u := by
  exact (Finset.card_filter_le ..).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])

/-- The product of the selected entries is exactly the monomial represented by its
exponent vector. This holds even when some prime-field scalars specialize to zero. -/
theorem evalEntry_eq_monomial {R : Type*} [CommMonoid R] [Zero R] {N u : ℕ}
    {width : Fin N → Supply → ℕ} {target : Demand → ℕ}
    (scalar : EntryIndex width target → R) (labels : Fin u → EntryIndex width target) :
    evalEntry scalar (some labels) = ∏ k, scalar k ^ exponent labels k := by
  change (∏ i, scalar (labels i)) = _
  simpa only [Finset.prod_const, exponent] using
    (Finset.prod_fiberwise' Finset.univ labels scalar).symm

/-- The total degree of an admitted selector entry is the number of selected copies. -/
theorem sum_exponent {N u : ℕ} {width : Fin N → Supply → ℕ} {target : Demand → ℕ}
    (labels : Fin u → EntryIndex width target) : (∑ k, exponent labels k) = u := by
  have h := Fintype.sum_fiberwise labels (fun _ => (1 : ℕ))
  simpa only [exponent, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_subtype, Fintype.card_fin] using h

end Cslib.Circuits.Frontier.SixPartyLayout

end
