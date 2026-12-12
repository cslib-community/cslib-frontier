/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Simulation
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.InnerSize
public import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomnessBinary
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Tactic.Ring

/-!
# Constant field-operation bounds for imperfect-randomness sharing

[Aggarwal2026STOC], Theorem 1.1, asserts that sharing and reconstruction in the two-out-of-two
imperfect-randomness secret-sharing scheme use a constant number of operations in `𝔽_{2^b}`.
Section 3.2 encodes each key as two branch bits followed by the `b`-bit field index and each share
as its tag bit followed by the `b`-bit field payload.

We formalize this constant field-operation bound in the repository's arithmetic-circuit model
(`Cslib.Circuits.arithSignature`, `Cslib.Circuits.arithInterpretation`,
`Cslib.Circuits.Circuit.innerSize`, `Cslib.Circuits.ArithOp.mulCost`,
`Cslib.Circuits.ArithOp.addCost`). In an arithmetic circuit, nullary constant gates are leaves and
`Circuit.innerSize` counts exactly the binary additions and multiplications:

* For every field `V`, slope `α : V`, and branch `br : Option Branch`, `shareCircuit α br` computes
  both share payloads of `(paddedFirst m ⟨br, i⟩, paddedSecond α m ⟨br, i⟩)` from `![m, i]` with
  `innerSize ≤ 3` (at most `1` multiplication and `2` additions), while the two output tag bits
  `shareTags br` depend only on `br`.
* For every field `V`, slope `α : V`, and share tag pair `(t₁, t₂)`, `reconstructCircuit α t₁ t₂`
  computes `reconstruct α (tagShare t₁ x) (tagShare t₂ y)` from `![x, y]` with `innerSize ≤ 3`
  (at most `2` multiplications and `1` addition). The fixed per-field scheme parameters `α` and
  `(α - 1)⁻¹` enter only as nullary constant gates, independent of the runtime secret, key index,
  and share payloads. Subtraction `x - y` is realized as `x + (-1) * y` uniformly over arbitrary
  fields (over characteristic two it uses only one addition, while the uniform bound `3` is still
  determined by the two-ordinary-share branch).
* `binary_string_separation_with_field_ops` attaches these exact circuits to the literal bit-string
  scheme of Theorem 1.1 via the explicit Section 3.2 encodings `encodePaddedKey` and `encodeShare`
  induced by a single fixed field bijection `em : GaloisField 2 b ≃ (Fin b → Bool)`. The bit-level
  cost of `em` itself is outside the scope of the field-operation bound.

## Main definitions

* `tagShare`, `shareTags`: tag/payload assembly for shares and branch-only output tags.
* `branchBitsEquiv`, `encodePaddedKey`, `encodeShare`: Section 3.2 bit-string encodings of keys
  and shares from a fixed field bijection.
* `shareCircuit`, `reconstructCircuit`: explicit arithmetic circuits for sharing and
  reconstruction.

## Main results

* `shareCircuit_eval`, `shareCircuit_eval_key`: `shareCircuit` computes the exact sharing maps
  `paddedFirst`/`paddedSecond` and `first`/`second`.
* `shareCircuit_innerSize`, `shareCircuit_innerSize_le`: sharing uses at most `3` field operations
  (`≤ 1` multiplication, `≤ 2` additions), independent of the field.
* `reconstructCircuit_eval`: `reconstructCircuit` computes `reconstruct` exactly for every tag
  pair.
* `reconstructCircuit_innerSize`, `reconstructCircuit_innerSize_le`: reconstruction uses at most
  `3` field operations (`≤ 2` multiplications, `≤ 1` addition), independent of the field.
* `binary_string_separation_with_field_ops`: unified Theorem 1.1 on literal bit strings combining
  all statistical guarantees with `innerSize ≤ 3` arithmetic circuits implementing the exact
  `scheme.share` and `scheme.reconstruct` maps.

## References

* [D. Aggarwal, *Secret Sharing Despite Non-Extractable Randomness*][Aggarwal2026STOC],
  Theorem 1.1 and Section 3.2, submission PDF pp. 2 and 7.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness

open Cslib.Circuits Cslib.Probability
open scoped Cslib.Probability.PMF

/-! ### Tag/payload decompositions and Section 3.2 bit encodings -/

/-- Assemble a share from its tag bit (`false` for an ordinary share, `true` for a tagged index)
and field payload. -/
@[expose] def tagShare {V : Type*} (tag : Bool) (v : V) : Share V :=
  if tag then .inr v else .inl v

/-- Reassembling a share from its tag bit and field payload recovers the share. -/
@[simp] theorem tagShare_isRight_elim {V : Type*} (s : Share V) :
    tagShare s.isRight (Sum.elim id id s) = s := by
  cases s <;> rfl

/-- Output tag bits for both parties determined solely by the key branch, independent of the
secret and field index. -/
@[expose] def shareTags : Option Branch → Bool × Bool
  | some .central | none => (false, false)
  | some .left => (false, true)
  | some .right => (true, false)

/-- Two-bit encoding of the four ambient key branches of [Aggarwal2026STOC], Section 3.2. -/
@[expose] def branchBitsEquiv : Option Branch ≃ Bool × Bool where
  toFun
    | some .central => (false, false)
    | some .left => (false, true)
    | some .right => (true, false)
    | none => (true, true)
  invFun
    | (false, false) => some .central
    | (false, true) => some .left
    | (true, false) => some .right
    | (true, true) => none
  left_inv br := by cases br with | none => rfl | some b => cases b <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl

/-- Section 3.2 key encoding: two branch bits followed by the `b`-bit encoding of the field
index. -/
@[expose] def encodePaddedKey {V : Type*} {b : ℕ} (em : V ≃ (Fin b → Bool)) :
    PaddedKey V ≃ (Fin (b + 2) → Bool) where
  toFun k :=
    let p := branchBitsEquiv k.branch
    Fin.cons p.1 (Fin.cons p.2 (em k.index))
  invFun w := ⟨branchBitsEquiv.symm (w 0, Fin.tail w 0), em.symm (Fin.tail (Fin.tail w))⟩
  left_inv k := by
    rcases k with ⟨br, i⟩
    ext
    · simp [Fin.tail_cons]
    · simp [Fin.tail_cons]
  right_inv w := by
    simp [Fin.cons_self_tail]

/-- Section 3.2 share encoding: the tag bit followed by the `b`-bit encoding of the field
payload. -/
@[expose] def encodeShare {V : Type*} {b : ℕ} (em : V ≃ (Fin b → Bool)) :
    Share V ≃ (Fin (b + 1) → Bool) where
  toFun s := Fin.cons s.isRight (em (Sum.elim id id s))
  invFun w := tagShare (w 0) (em.symm (Fin.tail w))
  left_inv s := by
    cases s <;> simp [tagShare, Fin.tail_cons]
  right_inv w := by
    cases hw : w 0
    · simp only [tagShare, hw, Bool.false_eq_true, ↓reduceIte, Sum.isRight_inl, Sum.elim_inl,
        id_eq, Equiv.apply_symm_apply]
      rw [← hw]
      exact Fin.cons_self_tail w
    · simp only [tagShare, hw, ↓reduceIte, Sum.isRight_inr, Sum.elim_inr, id_eq,
        Equiv.apply_symm_apply]
      rw [← hw]
      exact Fin.cons_self_tail w

/-! ### Arithmetic circuits for sharing and reconstruction -/

private theorem arith_innerSize_eq_mulCost_add_addCost {V : Type*} {n m : ℕ}
    (c : Circuit (arithSignature V) n m) :
    c.innerSize =
      c.program.cost ArithOp.mulCost + c.program.cost ArithOp.addCost := by
  rw [Circuit.innerSize, Program.innerGates, Finset.card_filter,
    Program.cost_eq_sum, Program.cost_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  cases (c.program.lines k).op <;> simp [ArithOp.mulCost, ArithOp.addCost]

/-- Arithmetic circuit computing the two share field payloads from inputs `![m, i]` on branch `br`.
The fixed slope `α` is a nullary constant gate; additions and multiplications are binary inner
gates. -/
@[expose] def shareCircuit {V : Type*} (α : V) :
    Option Branch → Circuit (arithSignature V) 2 2
  | some .central | none =>
    let p0 : Program (arithSignature V) 2 1 :=
      Program.empty.gate ⟨.const α, Fin.elim0⟩
    let p1 : Program (arithSignature V) 2 2 :=
      p0.gate ⟨.mul, ![.gate 0, .input 1]⟩
    let p2 : Program (arithSignature V) 2 3 :=
      p1.gate ⟨.add, ![.input 1, .input 0]⟩
    let p3 : Program (arithSignature V) 2 4 :=
      p2.gate ⟨.add, ![.gate 1, .input 0]⟩
    ⟨p3, ![.gate 2, .gate 3]⟩
  | some .left =>
    let p0 : Program (arithSignature V) 2 1 :=
      Program.empty.gate ⟨.add, ![.input 1, .input 0]⟩
    ⟨p0, ![.gate 0, .input 1]⟩
  | some .right =>
    let p0 : Program (arithSignature V) 2 1 :=
      Program.empty.gate ⟨.const α, Fin.elim0⟩
    let p1 : Program (arithSignature V) 2 2 :=
      p0.gate ⟨.mul, ![.gate 0, .input 1]⟩
    let p2 : Program (arithSignature V) 2 3 :=
      p1.gate ⟨.add, ![.gate 1, .input 0]⟩
    ⟨p2, ![.input 1, .gate 2]⟩

/-- `shareCircuit` paired with the branch-only tag bits `shareTags` computes `paddedFirst` and
`paddedSecond` exactly for every secret and padded key. -/
theorem shareCircuit_eval {V : Type*} [Field V] (α m : V) (k : PaddedKey V) :
    let out := (shareCircuit α k.branch).eval (arithInterpretation V) ![m, k.index]
    tagShare (shareTags k.branch).1 (out 0) = paddedFirst m k ∧
      tagShare (shareTags k.branch).2 (out 1) = paddedSecond α m k := by
  rcases k with ⟨br, i⟩
  cases br with
  | none =>
    simp only [shareCircuit, shareTags, tagShare, paddedFirst, paddedSecond, first, second,
      OddSources.taggedAffine, Option.getD_none, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      one_mul, Sum.inl.injEq]
    exact ⟨rfl, rfl⟩
  | some b =>
    cases b <;>
      simp only [shareCircuit, shareTags, tagShare, paddedFirst, paddedSecond, first, second,
        OddSources.taggedAffine, Option.getD_some, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        one_mul, Sum.inl.injEq, Sum.inr.injEq] <;>
      exact ⟨rfl, rfl⟩

/-- On the unpadded three-branch key alphabet, `shareCircuit` computes `first` and `second`
exactly. -/
theorem shareCircuit_eval_key {V : Type*} [Field V] (α m : V) (k : Key V) :
    let out := (shareCircuit α (some k.branch)).eval (arithInterpretation V) ![m, k.index]
    tagShare (shareTags (some k.branch)).1 (out 0) = first m k ∧
      tagShare (shareTags (some k.branch)).2 (out 1) = second α m k := by
  simpa only [pad_branch, pad_index, paddedFirst, paddedSecond, Option.getD_some] using
    shareCircuit_eval α m (pad k)

/-- Exact multiplication count of `shareCircuit` on each branch. -/
theorem shareCircuit_mulCost {V : Type*} (α : V) (br : Option Branch) :
    (shareCircuit α br).program.cost ArithOp.mulCost =
      match br with
      | some .central | none => 1
      | some .left => 0
      | some .right => 1 := by
  cases br with
  | none => rfl
  | some b => cases b <;> rfl

/-- Exact addition count of `shareCircuit` on each branch. -/
theorem shareCircuit_addCost {V : Type*} (α : V) (br : Option Branch) :
    (shareCircuit α br).program.cost ArithOp.addCost =
      match br with
      | some .central | none => 2
      | some .left => 1
      | some .right => 1 := by
  cases br with
  | none => rfl
  | some b => cases b <;> rfl

/-- Exact field-operation count (`innerSize`) of `shareCircuit` on each branch. -/
theorem shareCircuit_innerSize {V : Type*} (α : V) (br : Option Branch) :
    (shareCircuit α br).innerSize =
      match br with
      | some .central | none => 3
      | some .left => 1
      | some .right => 2 := by
  rw [arith_innerSize_eq_mulCost_add_addCost, shareCircuit_mulCost, shareCircuit_addCost]
  cases br with
  | none => rfl
  | some b => cases b <;> rfl

/-- Sharing uses at most `1` field multiplication on every branch, independent of the field. -/
theorem shareCircuit_mulCost_le {V : Type*} (α : V) (br : Option Branch) :
    (shareCircuit α br).program.cost ArithOp.mulCost ≤ 1 := by
  rw [shareCircuit_mulCost]
  cases br with
  | none => decide
  | some b => cases b <;> decide

/-- Sharing uses at most `2` field additions on every branch, independent of the field. -/
theorem shareCircuit_addCost_le {V : Type*} (α : V) (br : Option Branch) :
    (shareCircuit α br).program.cost ArithOp.addCost ≤ 2 := by
  rw [shareCircuit_addCost]
  cases br with
  | none => decide
  | some b => cases b <;> decide

/-- Sharing uses at most `3` field operations (`innerSize ≤ 3`) on every branch, independent of
the field. -/
theorem shareCircuit_innerSize_le {V : Type*} (α : V) (br : Option Branch) :
    (shareCircuit α br).innerSize ≤ 3 := by
  rw [shareCircuit_innerSize]
  cases br with
  | none => decide
  | some b => cases b <;> decide

/-- Arithmetic circuit computing `reconstruct α (tagShare t₁ x) (tagShare t₂ y)` from field
inputs `![x, y]` for share tags `(t₁, t₂)`. The scheme constants `α` and `(α - 1)⁻¹` enter only
as nullary constant gates, independent of the runtime share payloads. Subtraction `x - y` is
realized as `x + (-1) * y` uniformly over every field. -/
@[expose] def reconstructCircuit {V : Type*} [Field V] (α : V) :
    Bool → Bool → Circuit (arithSignature V) 2 1
  | false, false =>
    let p0 : Program (arithSignature V) 2 1 :=
      Program.empty.gate ⟨.const (α * (α - 1)⁻¹), Fin.elim0⟩
    let p1 : Program (arithSignature V) 2 2 :=
      p0.gate ⟨.mul, ![.gate 0, .input 0]⟩
    let p2 : Program (arithSignature V) 2 3 :=
      p1.gate ⟨.const (-(α - 1)⁻¹), Fin.elim0⟩
    let p3 : Program (arithSignature V) 2 4 :=
      p2.gate ⟨.mul, ![.gate 2, .input 1]⟩
    let p4 : Program (arithSignature V) 2 5 :=
      p3.gate ⟨.add, ![.gate 1, .gate 3]⟩
    ⟨p4, ![.gate 4]⟩
  | false, true =>
    let p0 : Program (arithSignature V) 2 1 :=
      Program.empty.gate ⟨.const (-1), Fin.elim0⟩
    let p1 : Program (arithSignature V) 2 2 :=
      p0.gate ⟨.mul, ![.gate 0, .input 1]⟩
    let p2 : Program (arithSignature V) 2 3 :=
      p1.gate ⟨.add, ![.input 0, .gate 1]⟩
    ⟨p2, ![.gate 2]⟩
  | true, false =>
    let p0 : Program (arithSignature V) 2 1 :=
      Program.empty.gate ⟨.const (-α), Fin.elim0⟩
    let p1 : Program (arithSignature V) 2 2 :=
      p0.gate ⟨.mul, ![.gate 0, .input 0]⟩
    let p2 : Program (arithSignature V) 2 3 :=
      p1.gate ⟨.add, ![.input 1, .gate 1]⟩
    ⟨p2, ![.gate 2]⟩
  | true, true =>
    let p0 : Program (arithSignature V) 2 1 :=
      Program.empty.gate ⟨.const 0, Fin.elim0⟩
    ⟨p0, ![.gate 0]⟩

/-- `reconstructCircuit` computes `reconstruct` exactly for every tag pair and pair of field
payloads. -/
theorem reconstructCircuit_eval {V : Type*} [Field V] (α : V) (t₁ t₂ : Bool) (x y : V) :
    (reconstructCircuit α t₁ t₂).eval (arithInterpretation V) ![x, y] 0 =
      reconstruct α (tagShare t₁ x) (tagShare t₂ y) := by
  cases t₁ <;> cases t₂
  · change α * (α - 1)⁻¹ * x + -(α - 1)⁻¹ * y = (α * x - y) / (α - 1)
    rw [div_eq_mul_inv]
    ring
  · change x + -1 * y = x - y
    ring
  · change y + -α * x = y - α * x
    ring
  · rfl

/-- Exact multiplication count of `reconstructCircuit` for each tag pair. -/
theorem reconstructCircuit_mulCost {V : Type*} [Field V] (α : V) (t₁ t₂ : Bool) :
    (reconstructCircuit α t₁ t₂).program.cost ArithOp.mulCost =
      match t₁, t₂ with
      | false, false => 2
      | false, true => 1
      | true, false => 1
      | true, true => 0 := by
  cases t₁ <;> cases t₂ <;> rfl

/-- Exact addition count of `reconstructCircuit` for each tag pair. -/
theorem reconstructCircuit_addCost {V : Type*} [Field V] (α : V) (t₁ t₂ : Bool) :
    (reconstructCircuit α t₁ t₂).program.cost ArithOp.addCost =
      match t₁, t₂ with
      | false, false => 1
      | false, true => 1
      | true, false => 1
      | true, true => 0 := by
  cases t₁ <;> cases t₂ <;> rfl

/-- Exact field-operation count (`innerSize`) of `reconstructCircuit` for each tag pair. -/
theorem reconstructCircuit_innerSize {V : Type*} [Field V] (α : V) (t₁ t₂ : Bool) :
    (reconstructCircuit α t₁ t₂).innerSize =
      match t₁, t₂ with
      | false, false => 3
      | false, true => 2
      | true, false => 2
      | true, true => 0 := by
  rw [arith_innerSize_eq_mulCost_add_addCost, reconstructCircuit_mulCost,
    reconstructCircuit_addCost]
  cases t₁ <;> cases t₂ <;> rfl

/-- Reconstruction uses at most `2` field multiplications for every tag pair, independent of the
field. -/
theorem reconstructCircuit_mulCost_le {V : Type*} [Field V] (α : V) (t₁ t₂ : Bool) :
    (reconstructCircuit α t₁ t₂).program.cost ArithOp.mulCost ≤ 2 := by
  rw [reconstructCircuit_mulCost]
  cases t₁ <;> cases t₂ <;> decide

/-- Reconstruction uses at most `1` field addition for every tag pair, independent of the field. -/
theorem reconstructCircuit_addCost_le {V : Type*} [Field V] (α : V) (t₁ t₂ : Bool) :
    (reconstructCircuit α t₁ t₂).program.cost ArithOp.addCost ≤ 1 := by
  rw [reconstructCircuit_addCost]
  cases t₁ <;> cases t₂ <;> decide

/-- Reconstruction uses at most `3` field operations (`innerSize ≤ 3`) for every tag pair,
independent of the field. -/
theorem reconstructCircuit_innerSize_le {V : Type*} [Field V] (α : V) (t₁ t₂ : Bool) :
    (reconstructCircuit α t₁ t₂).innerSize ≤ 3 := by
  rw [reconstructCircuit_innerSize]
  cases t₁ <;> cases t₂ <;> decide

/-! ### Unified Theorem 1.1 on literal bit strings with constant field-operation bounds -/

/-- [Aggarwal2026STOC], Theorem 1.1 on literal bit strings, combining all statistical guarantees
with the constant field-operation bound (`innerSize ≤ 3` in `GaloisField 2 b`) applied to the
exact sharing and reconstruction maps of that scheme via the Section 3.2 encodings
`encodePaddedKey` and `encodeShare`. The bit-level cost of the fixed field bijection
`em : GaloisField 2 b ≃ (Fin b → Bool)` is outside the scope of the field-operation count. -/
theorem binary_string_separation_with_field_ops (b : ℕ) (hb : 2 ≤ b) :
    ∃ (sources : Finset (GaloisField 2 b) → PMF (Fin (b + 2) → Bool))
      (scheme : AccessScheme (Fin b → Bool) (Fin (b + 2) → Bool) Bool
        (fun _ => Fin (b + 1) → Bool))
      (em : GaloisField 2 b ≃ (Fin b → Bool))
      (shareC : Option Branch → Circuit (arithSignature (GaloisField 2 b)) 2 2)
      (recC : Bool → Bool → Circuit (arithSignature (GaloisField 2 b)) 2 1),
      scheme.access = AccessStructure.all Bool ∧
      scheme.sources = Set.range sources ∧
      (∀ T, ∃ (K : Finset (Fin (b + 2) → Bool)) (hK : K.Nonempty),
        sources T = PMF.uniformOfFinset K hK ∧ 2 ^ b ≤ K.card ∧ K.card ≤ 2 ^ (b + 1)) ∧
      (∀ T, (b : ℝ) ≤ PMF.minEntropy (sources T)) ∧
      (∀ ℓ : ℕ, 0 < ℓ → ∀ ext : (Fin (b + 2) → Bool) → (Fin ℓ → Bool),
        ∃ T, (1 : ℝ) / 6 ≤ dist ((sources T).map ext)
          (PMF.uniformOfFintype (Fin ℓ → Bool))) ∧
      (∀ br, (shareC br).innerSize ≤ 3) ∧
      (∀ t₁ t₂, (recC t₁ t₂).innerSize ≤ 3) ∧
      (∀ k m,
        let pk := (encodePaddedKey em).symm k
        let out := (shareC pk.branch).eval (arithInterpretation (GaloisField 2 b))
          ![em.symm m, pk.index]
        scheme.share k m false = encodeShare em (tagShare (shareTags pk.branch).1 (out 0)) ∧
        scheme.share k m true = encodeShare em (tagShare (shareTags pk.branch).2 (out 1))) ∧
      (∀ x,
        let w₀ := x ⟨false, Finset.mem_univ false⟩
        let w₁ := x ⟨true, Finset.mem_univ true⟩
        scheme.reconstruct Finset.univ x =
          em ((recC (w₀ 0) (w₁ 0)).eval (arithInterpretation (GaloisField 2 b))
            ![em.symm (Fin.tail w₀), em.symm (Fin.tail w₁)] 0)) := by
  classical
  let V := GaloisField 2 b
  let : Fintype V := Fintype.ofFinite _
  obtain ⟨hV, α, hα0, hα1⟩ := galoisField_card_and_slope b hb
  let em : V ≃ (Fin b → Bool) := Fintype.equivOfCardEq (by simpa using hV)
  let ek := encodePaddedKey em
  let es := encodeShare em
  obtain ⟨hacc, hsrc, hflat, hent, hext⟩ := binaryScheme_statistical hV hα0 hα1 em ek es
  refine ⟨fun T => (paddedSource T).map ek, binaryScheme hα0 hα1 em ek es, em,
    shareCircuit α, reconstructCircuit α, hacc, hsrc, hflat, hent, hext,
    shareCircuit_innerSize_le α, reconstructCircuit_innerSize_le α, ?_, ?_⟩
  · intro k m
    have hsh := shareCircuit_eval α (em.symm m) (ek.symm k)
    refine ⟨?_, ?_⟩
    · rw [binaryScheme_share]
      simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg es hsh.1.symm
    · rw [binaryScheme_share]
      simpa only [↓reduceIte] using congrArg es hsh.2.symm
  · intro x
    rw [binaryScheme_reconstruct_univ]
    exact congrArg em (reconstructCircuit_eval α _ _ _ _).symm

end Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness
