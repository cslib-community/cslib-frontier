/-
Copyright (c) 2026 Dan Borkhus, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification.ExpanderWalkHash
public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
public import CslibFrontier.Foundations.Combinatorics.Expander.Walk
public import CslibFrontier.Foundations.Data.BitString.Binary
public import Mathlib.Analysis.Asymptotics.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit Expander-Walk Linear `B₂` Hash Family (CLY22 Construction 4 & Lemma 3.5)

This module lifts the fixed-length expander-walk hash of `ExpanderWalkHash.lean` to a
**uniform, explicitly binary-seeded, polynomial-time computable** `AlmostUniversalHashB2` family
matching Chen, Li, and Yang (CCC 2022, ECCC TR22-086, Construction 4 and Lemma 3.5):

1. **Explicit binary-seeded hash families (`ExplicitHashB2`):**
   Specializes `AlmostUniversalHashB2` to concrete binary seeds `BitString s`, closed under
   monotonicity (`ExplicitHashB2.weaken`) and composition (`ExplicitHashB2.comp`, concatenating
   seeds into `BitString (s₁ + s₂)`), with direct embedding `ExplicitHashB2.toAlmostUniversalHashB2`
   whose `.seed` is definitionally `BitString s`.
2. **Executable lazy shear-translation walk (`lazyShearStepNat`, `lazyShearWalkVertices`):**
   Represents vertices of `(Cslib.RotationMap.shearTranslation (2 ^ w)).lazy` as binary pairs
   `(a, b) : ℕ × ℕ` with `a, b < 2 ^ w` and decodes `4`-bit step labels via
   `Cslib.RotationMap.lazyShearEdgeEquiv`. Certified `ComputableInPolyTime` on `encNat` vertex
   coordinates and unary `(w, steps)`, serving both Construction 4 here and the
   permutation-amplification walk in `ExpanderWalkPerm.lean`.
3. **Explicit binary-seeded `H_expw` (`expwSeedLen`, `expwHashEval`,
   `explicitExpanderWalkHashB2`):**
   Uses the uniform polynomial-time `1/10`-biased powering generator `Cslib.BitString.poweringWord`
   over `Cslib.BinaryField (smallBiasDegree n 10)` and walks `ℓ - 1` steps on
   `(shearTranslation (2 ^ smallBiasDegree n 10)).lazy`. The seed type is literally
   `BitString (expwSeedLen n ℓ)` with `expwSeedLen n ℓ = 2 * smallBiasDegree n 10 + 4 * (ℓ - 1)`,
   circuit size `≤ n * ℓ + 1`, collision probability `≤ (1 - 1 / 20480) ^ ℓ ≤ exp (-ℓ / 20480)`,
   and `expwHashEval` is certified `ComputableInPolyTime` and agrees pointwise with the `B₂`
   circuits (`ofList_expwHashEval_eq_eval`).

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086),
  Construction 4 and Lemma 3.5 (pp. 21–22).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.BinaryField
open Cslib.RotationMap Cslib.Probability Finset
open Turing.MultiTapeTM ComputableInPolyTime
open scoped NNReal

/-! ### Bit-string splitting equivalences and `ExplicitHashB2` -/

section ExplicitHash

/-- Canonical equivalence splitting a `BitString (a + b)` into its prefix of `a` bits and suffix
of `b` bits. -/
@[expose] def bitStringAddEquiv (a b : ℕ) : BitString (a + b) ≃ BitString a × BitString b where
  toFun s := (fun i => s (Fin.castAdd b i), fun j => s (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv s := funext fun idx => by
    cases idx using Fin.addCases with
    | left i => simp [Fin.append_left]
    | right j => simp [Fin.append_right]
  right_inv p := Prod.ext
    (funext fun i => by simp [Fin.append_left])
    (funext fun j => by simp [Fin.append_right])

/-- Prefix coordinate projection of `bitStringAddEquiv`. -/
@[simp, scoped grind =]
theorem bitStringAddEquiv_fst {a b : ℕ} (s : BitString (a + b)) (i : Fin a) :
    (bitStringAddEquiv a b s).1 i = s (Fin.castAdd b i) := rfl

/-- Suffix coordinate projection of `bitStringAddEquiv`. -/
@[simp, scoped grind =]
theorem bitStringAddEquiv_snd {a b : ℕ} (s : BitString (a + b)) (j : Fin b) :
    (bitStringAddEquiv a b s).2 j = s (Fin.natAdd a j) := rfl

/-- Canonical equivalence splitting `BitString (k * m)` into `m` consecutive `k`-bit blocks. -/
@[expose] def bitStringBlocksEquiv (k m : ℕ) : BitString (k * m) ≃ (Fin m → BitString k) where
  toFun s j i := s ⟨k * j.val + i.val, by nlinarith [j.isLt, i.isLt]⟩
  invFun f idx :=
    have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
      have := idx.isLt
      simp [h] at this
    f ⟨idx.val / k, Nat.div_lt_of_lt_mul idx.isLt⟩
      ⟨idx.val % k, Nat.mod_lt _ hk⟩
  left_inv s := funext fun idx => by
    have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
      have := idx.isLt
      simp [h] at this
    dsimp only
    congr 1
    exact Fin.ext (Nat.div_add_mod idx.val k)
  right_inv f := funext fun j => funext fun i => by
    have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
      have := i.isLt
      omega
    have hdiv : (k * j.val + i.val) / k = j.val := by
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
    have hmod : (k * j.val + i.val) % k = i.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    dsimp only
    simp only [hdiv, hmod, Fin.eta]

/-- Coordinate evaluation of `bitStringBlocksEquiv`. -/
@[simp, scoped grind =]
theorem bitStringBlocksEquiv_apply {k m : ℕ} (s : BitString (k * m)) (j : Fin m) (i : Fin k) :
    bitStringBlocksEquiv k m s j i = s ⟨k * j.val + i.val, by nlinarith [j.isLt, i.isLt]⟩ := rfl

/-- An explicit binary-seeded `ε`-almost-universal `B₂` hash family from `BitString n` to
`BitString m`, indexed directly by `BitString s` with circuit size at most `sizeBound`. -/
structure ExplicitHashB2 (n m s sizeBound : ℕ) (ε : ℝ≥0) where
  /-- Multi-output `B₂` circuit computing the hash function for binary seed `v : BitString s`. -/
  circuit : BitString s → Circuit (fullSignature 2 Bool) n m
  /-- Every hash circuit in the family has size at most `sizeBound`. -/
  size_le : ∀ v, (circuit v).size ≤ sizeBound
  /-- Pairwise collision probability over a uniform `s`-bit seed is at most `ε`. -/
  universal : IsUniversalHash (PMF.uniformOfFintype (BitString s))
    (fun v x => (circuit v).eval fullInterpretation x) ε

/-- View an `ExplicitHashB2` as an `AlmostUniversalHashB2` whose seed type is definitionally
`BitString s`. -/
@[expose] def ExplicitHashB2.toAlmostUniversalHashB2 {n m s sizeBound : ℕ} {ε : ℝ≥0}
    (H : ExplicitHashB2 n m s sizeBound ε) : AlmostUniversalHashB2 n m sizeBound ε where
  seed := BitString s
  circuit := H.circuit
  size_le := H.size_le
  universal := H.universal

/-- Relax the circuit-size and collision bounds of an `ExplicitHashB2`. -/
@[expose] def ExplicitHashB2.weaken {n m s size₁ size₂ : ℕ} {ε₁ ε₂ : ℝ≥0}
    (H : ExplicitHashB2 n m s size₁ ε₁) (hsize : size₁ ≤ size₂) (hε : ε₁ ≤ ε₂) :
    ExplicitHashB2 n m s size₂ ε₂ where
  circuit := H.circuit
  size_le v := (H.size_le v).trans hsize
  universal := H.universal.mono (ENNReal.coe_le_coe.mpr hε)

/-- Composing two `ExplicitHashB2` families sums their pairwise collision probabilities. -/
theorem explicitHashB2_comp_universal {n m₁ m₂ s₁ s₂ size₁ size₂ : ℕ} {ε₁ ε₂ : ℝ≥0}
    (H₂ : ExplicitHashB2 m₁ m₂ s₂ size₂ ε₂) (H₁ : ExplicitHashB2 n m₁ s₁ size₁ ε₁) :
    IsUniversalHash (PMF.uniformOfFintype (BitString (s₁ + s₂)))
      (fun (v : BitString (s₁ + s₂)) (x : BitString n) =>
        let p := bitStringAddEquiv s₁ s₂ v
        ((H₂.circuit p.2).comp (H₁.circuit p.1)).eval fullInterpretation x)
      ((ε₁ + ε₂ : ℝ≥0) : ENNReal) :=
  IsUniversalHash.of_card_div_le fun x y hxy => by
    classical
    let e := bitStringAddEquiv s₁ s₂
    let f₁ : BitString s₁ → BitString m₁ := fun v₁ => (H₁.circuit v₁).eval fullInterpretation x
    let g₁ : BitString s₁ → BitString m₁ := fun v₁ => (H₁.circuit v₁).eval fullInterpretation y
    let A₁ : Finset (BitString s₁) := Finset.univ.filter fun v₁ => f₁ v₁ = g₁ v₁
    have hS₁ : (0 : ℝ) < Fintype.card (BitString s₁) := Nat.cast_pos.mpr Fintype.card_pos
    have hS₂ : (0 : ℝ) < Fintype.card (BitString s₂) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_eq : (Finset.univ.filter fun v : BitString (s₁ + s₂) =>
          ((H₂.circuit (e v).2).comp (H₁.circuit (e v).1)).eval fullInterpretation x =
            ((H₂.circuit (e v).2).comp (H₁.circuit (e v).1)).eval fullInterpretation y).card =
        ∑ v₁ : BitString s₁, (Finset.univ.filter fun v₂ : BitString s₂ =>
          (H₂.circuit v₂).eval fullInterpretation (f₁ v₁) =
            (H₂.circuit v₂).eval fullInterpretation (g₁ v₁)).card := by
      have h1 : (Finset.univ.filter fun v : BitString (s₁ + s₂) =>
            ((H₂.circuit (e v).2).comp (H₁.circuit (e v).1)).eval fullInterpretation x =
              ((H₂.circuit (e v).2).comp (H₁.circuit (e v).1)).eval fullInterpretation y).card =
          (Finset.univ.filter fun p : BitString s₁ × BitString s₂ =>
            (H₂.circuit p.2).eval fullInterpretation (f₁ p.1) =
              (H₂.circuit p.2).eval fullInterpretation (g₁ p.1)).card :=
        Finset.card_equiv e fun v => by simp [e, f₁, g₁, Circuit.eval_comp]
      rw [h1, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v₁ _ => (Finset.card_filter _ _).symm
    have hA₁ : (A₁.card : ℝ) ≤ (ε₁ : ℝ) * (Fintype.card (BitString s₁) : ℝ) := by
      have hdiv : (A₁.card : ℝ) / (Fintype.card (BitString s₁) : ℝ) ≤ (ε₁ : ℝ) := by
        simpa [A₁, f₁, g₁] using H₁.universal.card_filter_le ENNReal.coe_ne_top hxy
      exact (div_le_iff₀ hS₁).mp hdiv
    have hterm : ∀ v₁ : BitString s₁,
        ((Finset.univ.filter fun v₂ : BitString s₂ =>
          (H₂.circuit v₂).eval fullInterpretation (f₁ v₁) =
            (H₂.circuit v₂).eval fullInterpretation (g₁ v₁)).card : ℝ) ≤
          (if v₁ ∈ A₁ then (Fintype.card (BitString s₂) : ℝ) else 0) +
            (ε₂ : ℝ) * (Fintype.card (BitString s₂) : ℝ) := by
      intro v₁
      by_cases hv : v₁ ∈ A₁
      · simp only [hv, ↓reduceIte]
        have hle : ((Finset.univ.filter fun v₂ : BitString s₂ =>
            (H₂.circuit v₂).eval fullInterpretation (f₁ v₁) =
              (H₂.circuit v₂).eval fullInterpretation (g₁ v₁)).card : ℝ) ≤
            (Fintype.card (BitString s₂) : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ _)
        linarith [mul_nonneg ε₂.coe_nonneg hS₂.le]
      · simp only [hv, ↓reduceIte, zero_add]
        have hne : f₁ v₁ ≠ g₁ v₁ := by simpa [A₁] using hv
        exact (div_le_iff₀ hS₂).mp (by
          simpa using H₂.universal.card_filter_le ENNReal.coe_ne_top hne)
    have hdom : Fintype.card (BitString (s₁ + s₂)) =
        Fintype.card (BitString s₁) * Fintype.card (BitString s₂) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    dsimp only
    rw [hcard_eq, hdom, div_le_iff₀ (by positivity : (0 : ℝ) < _)]
    push_cast
    calc (∑ v₁ : BitString s₁, ((Finset.univ.filter fun v₂ : BitString s₂ =>
            (H₂.circuit v₂).eval fullInterpretation (f₁ v₁) =
              (H₂.circuit v₂).eval fullInterpretation (g₁ v₁)).card : ℝ))
        ≤ ∑ v₁ : BitString s₁,
            ((if v₁ ∈ A₁ then (Fintype.card (BitString s₂) : ℝ) else 0) +
              (ε₂ : ℝ) * (Fintype.card (BitString s₂) : ℝ)) :=
          Finset.sum_le_sum fun v₁ _ => hterm v₁
      _ = (A₁.card : ℝ) * (Fintype.card (BitString s₂) : ℝ) +
            (Fintype.card (BitString s₁) : ℝ) * ((ε₂ : ℝ) * (Fintype.card (BitString s₂) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ ((ε₁ : ℝ) * (Fintype.card (BitString s₁) : ℝ)) * (Fintype.card (BitString s₂) : ℝ) +
            (Fintype.card (BitString s₁) : ℝ) * ((ε₂ : ℝ) * (Fintype.card (BitString s₂) : ℝ)) := by
          gcongr
      _ = ((ε₁ : ℝ) + (ε₂ : ℝ)) *
            ((Fintype.card (BitString s₁) : ℝ) * (Fintype.card (BitString s₂) : ℝ)) := by ring

/-- Compose two `ExplicitHashB2` families, concatenating their binary seeds into
`BitString (s₁ + s₂)` via `bitStringAddEquiv`. -/
@[expose] def ExplicitHashB2.comp {n m₁ m₂ s₁ s₂ size₁ size₂ : ℕ} {ε₁ ε₂ : ℝ≥0}
    (H₂ : ExplicitHashB2 m₁ m₂ s₂ size₂ ε₂) (H₁ : ExplicitHashB2 n m₁ s₁ size₁ ε₁) :
    ExplicitHashB2 n m₂ (s₁ + s₂) (size₁ + size₂) (ε₁ + ε₂) where
  circuit v :=
    let p := bitStringAddEquiv s₁ s₂ v
    (H₂.circuit p.2).comp (H₁.circuit p.1)
  size_le v := by
    rw [Circuit.size_comp]
    exact Nat.add_le_add (H₁.size_le _) (H₂.size_le _)
  universal := explicitHashB2_comp_universal H₂ H₁

/-- Evaluating a composed `ExplicitHashB2` evaluates `H₁` on the seed prefix then `H₂` on the
seed suffix. -/
@[simp, scoped grind =]
theorem ExplicitHashB2.eval_comp {n m₁ m₂ s₁ s₂ size₁ size₂ : ℕ} {ε₁ ε₂ : ℝ≥0}
    (H₂ : ExplicitHashB2 m₁ m₂ s₂ size₂ ε₂) (H₁ : ExplicitHashB2 n m₁ s₁ size₁ ε₁)
    (v : BitString (s₁ + s₂)) (x : BitString n) :
    ((H₂.comp H₁).circuit v).eval fullInterpretation x =
      (H₂.circuit (bitStringAddEquiv s₁ s₂ v).2).eval fullInterpretation
        ((H₁.circuit (bitStringAddEquiv s₁ s₂ v).1).eval fullInterpretation x) := by
  simp [ExplicitHashB2.comp, Circuit.eval_comp]

end ExplicitHash

/-! ### Executable lazy shear-translation walk on `ℕ × ℕ` -/

section LazyShearWalk

/-- One step of `(shearTranslation (2 ^ w)).lazy` on natural-number vertex coordinates `(a, b)`
modulo `2 ^ w`, driven by four bits `(b₀, b₁, b₂, b₃)` matching `lazyShearEdgeEquiv`. -/
@[expose] def lazyShearStepNat (w : ℕ) (v : ℕ × ℕ) (b₀ b₁ b₂ b₃ : Bool) : ℕ × ℕ :=
  let M := 2 ^ w
  if b₀ then v
  else
    match b₂, b₃, b₁ with
    | false, false, false => ((v.1 + v.2) % M, v.2 % M)
    | false, false, true  => ((v.1 + M - v.2) % M, v.2 % M)
    | false, true,  false => (v.1 % M, (v.2 + v.1) % M)
    | false, true,  true  => (v.1 % M, (v.2 + M - v.1) % M)
    | true,  false, false => ((v.1 + 1) % M, v.2 % M)
    | true,  false, true  => ((v.1 + M - 1) % M, v.2 % M)
    | true,  true,  false => (v.1 % M, (v.2 + 1) % M)
    | true,  true,  true  => (v.1 % M, (v.2 + M - 1) % M)

/-- Reading a 4-bit chunk at step index `j` from a bit list `steps`, starting at offset `off`. -/
@[expose] def lazyShearStepAt (w off : ℕ) (steps : List Bool) (v : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  lazyShearStepNat w v
    (steps.getD (off + 4 * j) false)
    (steps.getD (off + 4 * j + 1) false)
    (steps.getD (off + 4 * j + 2) false)
    (steps.getD (off + 4 * j + 3) false)

/-- Vertex of the lazy shear-translation walk after `t` steps from `v₀` using `4`-bit step chunks
starting at offset `off` in `steps`. -/
@[expose] def lazyShearWalkAtNat (w off : ℕ) (steps : List Bool) (v₀ : ℕ × ℕ) (t : ℕ) : ℕ × ℕ :=
  (List.range t).foldl (lazyShearStepAt w off steps) v₀

/-- Full list of `t + 1` vertices visited by a `t`-step lazy shear-translation walk from `v₀`. -/
@[expose] def lazyShearWalkVertices (w off : ℕ) (steps : List Bool) (v₀ : ℕ × ℕ) (t : ℕ) :
    List (ℕ × ℕ) :=
  (List.range t).foldl
    (fun acc j =>
      let cur := acc.getD (acc.length - 1) (0, 0)
      acc ++ [lazyShearStepAt w off steps cur j])
    [v₀]

/-- Both coordinates of `lazyShearStepNat` stay strictly below `2 ^ w`. -/
theorem lazyShearStepNat_lt {w : ℕ} {v : ℕ × ℕ} (hv₁ : v.1 < 2 ^ w) (hv₂ : v.2 < 2 ^ w)
    (b₀ b₁ b₂ b₃ : Bool) :
    (lazyShearStepNat w v b₀ b₁ b₂ b₃).1 < 2 ^ w ∧
      (lazyShearStepNat w v b₀ b₁ b₂ b₃).2 < 2 ^ w := by
  have hM : 0 < 2 ^ w := by positivity
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp [lazyShearStepNat, hv₁, hv₂, Nat.mod_lt _ hM]

/-- Both coordinates stay below `2 ^ w` after any number of walk steps. -/
theorem lazyShearWalkAtNat_lt {w off : ℕ} {steps : List Bool} {v₀ : ℕ × ℕ}
    (hv₁ : v₀.1 < 2 ^ w) (hv₂ : v₀.2 < 2 ^ w) (t : ℕ) :
    (lazyShearWalkAtNat w off steps v₀ t).1 < 2 ^ w ∧
      (lazyShearWalkAtNat w off steps v₀ t).2 < 2 ^ w := by
  induction t with
  | zero => exact ⟨hv₁, hv₂⟩
  | succ t ih =>
    simpa only [lazyShearWalkAtNat, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, lazyShearStepAt] using lazyShearStepNat_lt ih.1 ih.2 _ _ _ _

/-- A zero-step walk stays at the start vertex. -/
@[simp, scoped grind =]
theorem lazyShearWalkAtNat_zero (w off : ℕ) (steps : List Bool) (v₀ : ℕ × ℕ) :
    lazyShearWalkAtNat w off steps v₀ 0 = v₀ := rfl

/-- Step recurrence for `lazyShearWalkAtNat`. -/
@[simp, scoped grind =]
theorem lazyShearWalkAtNat_succ (w off : ℕ) (steps : List Bool) (v₀ : ℕ × ℕ) (t : ℕ) :
    lazyShearWalkAtNat w off steps v₀ (t + 1) =
      lazyShearStepAt w off steps (lazyShearWalkAtNat w off steps v₀ t) t := by
  simp [lazyShearWalkAtNat, List.range_succ]

/-- `lazyShearWalkVertices` produces exactly the `t + 1` walk vertices in order. -/
theorem lazyShearWalkVertices_eq_map (w off : ℕ) (steps : List Bool) (v₀ : ℕ × ℕ) (t : ℕ) :
    lazyShearWalkVertices w off steps v₀ t =
      (List.range (t + 1)).map (lazyShearWalkAtNat w off steps v₀) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlast : ((List.range (t + 1)).map (lazyShearWalkAtNat w off steps v₀)).getD
        (((List.range (t + 1)).map (lazyShearWalkAtNat w off steps v₀)).length - 1) (0, 0) =
        lazyShearWalkAtNat w off steps v₀ t := by
      rw [List.length_map, List.length_range, Nat.add_sub_cancel,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
      simp
    unfold lazyShearWalkVertices
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (lazyShearWalkVertices w off steps v₀ t) ++
        [lazyShearStepAt w off steps
          ((lazyShearWalkVertices w off steps v₀ t).getD
            ((lazyShearWalkVertices w off steps v₀ t).length - 1) (0, 0)) t] = _
    rw [ih, hlast]
    conv_rhs => rw [List.range_succ]
    rw [List.map_append, List.map_singleton, lazyShearWalkAtNat_succ]

/-- The vertex list of a `t`-step walk has length `t + 1`. -/
@[simp, scoped grind =]
theorem length_lazyShearWalkVertices (w off : ℕ) (steps : List Bool) (v₀ : ℕ × ℕ) (t : ℕ) :
    (lazyShearWalkVertices w off steps v₀ t).length = t + 1 := by
  rw [lazyShearWalkVertices_eq_map, List.length_map, List.length_range]

private theorem zmod_sub_nat_eq {M a b : ℕ} (hb : b ≤ M) :
    (((a + M - b) % M : ℕ) : ZMod M) = (a : ZMod M) - (b : ZMod M) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (le_trans hb (Nat.le_add_left M a)), Nat.cast_add,
    ZMod.natCast_self, add_zero]

/-- `lazyShearStepNat` agrees modulo `2 ^ w` with `(shearTranslation (2 ^ w)).lazy.neighbor` via
`lazyShearEdgeEquiv`. -/
theorem lazyShearStepNat_cast_eq {w : ℕ} {v : ℕ × ℕ}
    (hv₁ : v.1 < 2 ^ w) (hv₂ : v.2 < 2 ^ w) (u : BitString 4) :
    let step := lazyShearStepNat w v (u 0) (u 1) (u 2) (u 3)
    ((step.1 : ZMod (2 ^ w)), (step.2 : ZMod (2 ^ w))) =
      (shearTranslation (2 ^ w)).lazy.neighbor ((v.1 : ZMod (2 ^ w)), (v.2 : ZMod (2 ^ w)))
        (lazyShearEdgeEquiv u) := by
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  dsimp only
  cases h0 : u 0 <;> cases h1' : u 1 <;> cases h2 : u 2 <;> cases h3 : u 3 <;>
    simp [lazyShearStepNat, lazyShearEdgeEquiv, shearTranslation, shearTranslationMove,
      shearFst_symm, shearSnd_symm, h0, h1', h2, h3, ZMod.natCast_mod,
      zmod_sub_nat_eq hv₁.le, zmod_sub_nat_eq hv₂.le, zmod_sub_nat_eq h1, sub_eq_add_neg]

/-- Transparent equivalence `Fin M ≃ ZMod M` sending `k` to `(k.val : ZMod M)`. -/
@[expose] def finToZModEquiv (M : ℕ) [NeZero M] : Fin M ≃ ZMod M where
  toFun k := (k.val : ZMod M)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv z := ZMod.natCast_zmod_val z

/-- Canonical bijection from `BitString (2 * w + 4 * t)` to a start vertex in
`ZMod (2 ^ w) × ZMod (2 ^ w)` and `t` lazy shear-translation edge labels. -/
@[expose] def lazyShearSeedEquiv (w t : ℕ) [NeZero (2 ^ w)] :
    BitString (2 * w + 4 * t) ≃
      (ZMod (2 ^ w) × ZMod (2 ^ w)) × (Fin t → (Fin 4 × Bool) ⊕ (Fin 4 × Bool)) :=
  let eVert : BitString (2 * w) ≃ ZMod (2 ^ w) × ZMod (2 ^ w) :=
    (Equiv.piCongrLeft' (fun _ => Bool) (finCongr (two_mul w))).trans
      ((bitStringAddEquiv w w).trans
        (Equiv.prodCongr
          ((BitString.equivFin w).trans (finToZModEquiv (2 ^ w)))
          ((BitString.equivFin w).trans (finToZModEquiv (2 ^ w)))))
  let eSteps : BitString (4 * t) ≃ (Fin t → (Fin 4 × Bool) ⊕ (Fin 4 × Bool)) :=
    (bitStringBlocksEquiv 4 t).trans (Equiv.piCongrRight fun _ => lazyShearEdgeEquiv)
  (bitStringAddEquiv (2 * w) (4 * t)).trans (Equiv.prodCongr eVert eSteps)

/-- Natural-number start vertex `(a₀, b₀)` decoded from the first `2 * w` bits of a bit list. -/
@[expose] def decodePairNat (w : ℕ) (s : List Bool) : ℕ × ℕ :=
  (lsbValue (s.take w), lsbValue ((s.drop w).take w))

/-- Both coordinates returned by `decodePairNat w s` are strictly below `2 ^ w`. -/
theorem decodePairNat_lt (w : ℕ) (s : List Bool) :
    (decodePairNat w s).1 < 2 ^ w ∧ (decodePairNat w s).2 < 2 ^ w := by
  have h1 : (s.take w).length ≤ w := List.length_take_le w s
  have h2 : ((s.drop w).take w).length ≤ w := List.length_take_le w (s.drop w)
  exact ⟨(lsbValue_lt _).trans_le (Nat.pow_le_pow_right (by decide) h1),
    (lsbValue_lt _).trans_le (Nat.pow_le_pow_right (by decide) h2)⟩

private theorem decodePairNat_cast_eq {w t : ℕ} [NeZero (2 ^ w)] (s : BitString (2 * w + 4 * t)) :
    let v₀ := decodePairNat w (List.ofFn s)
    ((v₀.1 : ZMod (2 ^ w)), (v₀.2 : ZMod (2 ^ w))) = (lazyShearSeedEquiv w t s).1 := by
  have htake1 : (List.ofFn s).take w =
      List.ofFn (fun i : Fin w => s ⟨i.val, by omega⟩) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi₁ hi₂
    simp [List.getElem_take]
  have htake2 : ((List.ofFn s).drop w).take w =
      List.ofFn (fun i : Fin w => s ⟨w + i.val, by omega⟩) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi₁ hi₂
    simp [List.getElem_take, List.getElem_drop]
  simp only [decodePairNat, lazyShearSeedEquiv, bitStringAddEquiv, finToZModEquiv,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_mk,
    Equiv.piCongrLeft'_apply, finCongr_symm, finCongr_apply, htake1, htake2, lsbValue_ofFn]
  rfl

private theorem stepBits_eq {w t : ℕ} [NeZero (2 ^ w)] (s : BitString (2 * w + 4 * t))
    (j : Fin t) :
    (fun k : Fin 4 => (List.ofFn s).getD (2 * w + 4 * j.val + k.val) false) =
      lazyShearEdgeEquiv.symm ((lazyShearSeedEquiv w t s).2 j) := by
  funext k
  have hlt : 2 * w + 4 * j.val + k.val < 2 * w + 4 * t := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
    List.getElem_ofFn]
  have hstep : (lazyShearSeedEquiv w t s).2 j =
      lazyShearEdgeEquiv (fun i : Fin 4 => s ⟨2 * w + (4 * j.val + i.val), by omega⟩) := rfl
  rw [hstep, Equiv.symm_apply_apply]
  congr 1
  exact Fin.ext (by dsimp; omega)

/-- Every vertex along `lazyShearWalkAtNat` agrees modulo `2 ^ w` with
`(shearTranslation (2 ^ w)).lazy.walkAt (lazyShearSeedEquiv w t s)`. -/
theorem lazyShearWalkAtNat_cast_eq {w t : ℕ} [NeZero (2 ^ w)]
    (s : BitString (2 * w + 4 * t)) {i : ℕ} (hi : i ≤ t) :
    let v := lazyShearWalkAtNat w (2 * w) (List.ofFn s) (decodePairNat w (List.ofFn s)) i
    ((v.1 : ZMod (2 ^ w)), (v.2 : ZMod (2 ^ w))) =
      (shearTranslation (2 ^ w)).lazy.walkAt (lazyShearSeedEquiv w t s) i := by
  induction i with
  | zero =>
    simpa only [lazyShearWalkAtNat_zero, walkAt_zero] using decodePairNat_cast_eq s
  | succ i ih =>
    have hit : i < t := by omega
    have hlt := lazyShearWalkAtNat_lt (decodePairNat_lt w (List.ofFn s)).1
      (decodePairNat_lt w (List.ofFn s)).2 i (off := 2 * w) (steps := List.ofFn s)
    rw [lazyShearWalkAtNat_succ, walkAt_succ_of_lt _ _ hit, ← ih hit.le]
    let u : BitString 4 := fun k => (List.ofFn s).getD (2 * w + 4 * i + k.val) false
    have hu : lazyShearEdgeEquiv u = (lazyShearSeedEquiv w t s).2 ⟨i, hit⟩ := by
      have hs := stepBits_eq s ⟨i, hit⟩
      change u = lazyShearEdgeEquiv.symm ((lazyShearSeedEquiv w t s).2 ⟨i, hit⟩) at hs
      rw [hs, Equiv.apply_symm_apply]
    rw [← hu]
    have hstep := lazyShearStepNat_cast_eq hlt.1 hlt.2 u
    have h0 : u 0 = (List.ofFn s).getD (2 * w + 4 * i) false := by simp [u]
    have h1 : u 1 = (List.ofFn s).getD (2 * w + 4 * i + 1) false := rfl
    have h2 : u 2 = (List.ofFn s).getD (2 * w + 4 * i + 2) false := rfl
    have h3 : u 3 = (List.ofFn s).getD (2 * w + 4 * i + 3) false := rfl
    simpa only [lazyShearStepAt, h0, h1, h2, h3] using hstep

/-! #### Polynomial-time certification for `lazyShearWalkVertices` -/

private theorem polyTime_lazyShearStepNat_aux {α : Type} {encIn : α ↪ List Bool}
    {w : α → ℕ} {v : α → ℕ × ℕ} {b₀ b₁ b₂ b₃ : α → Bool}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hv : ComputableInPolyTime v encIn (encProd encNat encNat))
    (hb₀ : ComputableInPolyTime b₀ encIn encBool)
    (hb₁ : ComputableInPolyTime b₁ encIn encBool)
    (hb₂ : ComputableInPolyTime b₂ encIn encBool)
    (hb₃ : ComputableInPolyTime b₃ encIn encBool) :
    ComputableInPolyTime (fun a => lazyShearStepNat (w a) (v a) (b₀ a) (b₁ a) (b₂ a) (b₃ a))
      encIn (encProd encNat encNat) := by
  have hv1 : ComputableInPolyTime (fun a => (v a).1) encIn encNat := by polytime
  have hv2 : ComputableInPolyTime (fun a => (v a).2) encIn encNat := by polytime
  have hM : ComputableInPolyTime (fun a => 2 ^ w a) encIn encNat := by polytime
  have hmod1 : ComputableInPolyTime (fun a => (v a).1 % 2 ^ w a) encIn encNat := by polytime
  have hmod2 : ComputableInPolyTime (fun a => (v a).2 % 2 ^ w a) encIn encNat := by polytime
  have h000 : ComputableInPolyTime (fun a => (((v a).1 + (v a).2) % 2 ^ w a, (v a).2 % 2 ^ w a))
      encIn (encProd encNat encNat) := by polytime
  have h001 : ComputableInPolyTime
      (fun a => (((v a).1 + 2 ^ w a - (v a).2) % 2 ^ w a, (v a).2 % 2 ^ w a))
      encIn (encProd encNat encNat) := by polytime
  have h010 : ComputableInPolyTime (fun a => ((v a).1 % 2 ^ w a, ((v a).2 + (v a).1) % 2 ^ w a))
      encIn (encProd encNat encNat) := by polytime
  have h011 : ComputableInPolyTime
      (fun a => ((v a).1 % 2 ^ w a, ((v a).2 + 2 ^ w a - (v a).1) % 2 ^ w a))
      encIn (encProd encNat encNat) := by polytime
  have h100 : ComputableInPolyTime (fun a => (((v a).1 + 1) % 2 ^ w a, (v a).2 % 2 ^ w a))
      encIn (encProd encNat encNat) := by polytime
  have h101 : ComputableInPolyTime
      (fun a => (((v a).1 + 2 ^ w a - 1) % 2 ^ w a, (v a).2 % 2 ^ w a))
      encIn (encProd encNat encNat) := by polytime
  have h110 : ComputableInPolyTime (fun a => ((v a).1 % 2 ^ w a, ((v a).2 + 1) % 2 ^ w a))
      encIn (encProd encNat encNat) := by polytime
  have h111 : ComputableInPolyTime
      (fun a => ((v a).1 % 2 ^ w a, ((v a).2 + 2 ^ w a - 1) % 2 ^ w a))
      encIn (encProd encNat encNat) := by polytime
  have hbranch :=
    ite' hb₀ hv
      (ite' hb₂
        (ite' hb₃ (ite' hb₁ h111 h110) (ite' hb₁ h101 h100))
        (ite' hb₃ (ite' hb₁ h011 h010) (ite' hb₁ h001 h000)))
  convert hbranch using 1
  funext a
  cases b₀ a <;> cases b₁ a <;> cases b₂ a <;> cases b₃ a <;> rfl

/-- `lazyShearStepAt` is polynomial-time on unary `(w, off, j)`, bit-list `steps`, and binary-coded
vertex `(a, b)`. -/
@[fun_prop]
theorem polyTime_lazyShearStepAt :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × (ℕ × ℕ)) × ℕ =>
        lazyShearStepAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encProd encUnary encUnary) encBits) (encProd encNat encNat))
        encUnary)
      (encProd encNat encNat) := by
  unfold lazyShearStepAt
  exact polyTime_lazyShearStepNat_aux (by polytime) (by polytime)
    (by polytime) (by polytime) (by polytime) (by polytime)

/-- `decodePairNat` is polynomial-time from unary `w` and bit-list `s` to binary-coded pairs. -/
@[fun_prop]
theorem polyTime_decodePairNat :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodePairNat p.1 p.2)
      (encProd encUnary encBits) (encProd encNat encNat) := by
  have hlsb : ComputableInPolyTime lsbValue encBits encNat := by
    have : lsbValue = fun w => binaryValue w.reverse := funext lsbValue_eq_binaryValue_reverse
    rw [this]
    exact bitsBinaryValue.comp bitsReverse
  unfold decodePairNat
  exact (hlsb.comp (by polytime)).prod (hlsb.comp (by polytime))

/-- `lazyShearWalkVertices` is computable in polynomial time when the starting vertex has
coordinates below `2 ^ w`, uniformly in unary `(w, off, t)`, bit-list `steps`, and binary `v₀`. -/
theorem computableInPolyTime_lazyShearWalkVertices {α : Type} {encIn : α ↪ List Bool}
    {w off t : α → ℕ} {steps : α → List Bool} {v₀ : α → ℕ × ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hoff : ComputableInPolyTime off encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary)
    (hsteps : ComputableInPolyTime steps encIn encBits)
    (hv₀ : ComputableInPolyTime v₀ encIn (encProd encNat encNat))
    (hv₀_lt : ∀ a, (v₀ a).1 < 2 ^ w a ∧ (v₀ a).2 < 2 ^ w a) :
    ComputableInPolyTime (fun a => lazyShearWalkVertices (w a) (off a) (steps a) (v₀ a) (t a))
      encIn (encList (encProd encNat encNat)) := by
  let EVert := encProd encNat encNat
  let EPar := encProd (encProd encUnary encUnary) encBits
  let EStep := encProd (encProd EPar (encList EVert)) encUnary
  let par : α → (ℕ × ℕ) × List Bool := fun a => ((w a, off a), steps a)
  have hpar : ComputableInPolyTime par encIn EPar := (hw.prod hoff).prod hsteps
  have hinit : ComputableInPolyTime (fun a => [v₀ a]) encIn (encList EVert) :=
    (ComputableInPolyTime.cons EVert).comp (hv₀.prod (const []))
  have hparStep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × List (ℕ × ℕ)) × ℕ => p.1.1) EStep EPar :=
    (fst EPar (encList EVert)).comp (fst (encProd EPar (encList EVert)) encUnary)
  have haccStep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × List (ℕ × ℕ)) × ℕ => p.1.2) EStep (encList EVert) :=
    (snd EPar (encList EVert)).comp (fst (encProd EPar (encList EVert)) encUnary)
  have hjStep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × List (ℕ × ℕ)) × ℕ => p.2) EStep encUnary :=
    snd (encProd EPar (encList EVert)) encUnary
  have hcur : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × List (ℕ × ℕ)) × ℕ =>
        p.1.2.getD (p.1.2.length - 1) (0, 0)) EStep EVert :=
    listGetDWithInput haccStep (unary_sub.comp ((length_list' haccStep).prod (const 1))) (0, 0)
  have hnext : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × List (ℕ × ℕ)) × ℕ =>
        lazyShearStepAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 (p.1.2.getD (p.1.2.length - 1) (0, 0)) p.2)
      EStep EVert :=
    polyTime_lazyShearStepAt.comp ((hparStep.prod hcur).prod hjStep)
  let stepFn : ((ℕ × ℕ) × List Bool) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) :=
    fun par acc j =>
      acc ++ [lazyShearStepAt par.1.1 par.1.2 par.2 (acc.getD (acc.length - 1) (0, 0)) j]
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × List (ℕ × ℕ)) × ℕ => stepFn p.1.1 p.1.2 p.2)
      (encProd (encProd EPar (encList EVert)) encUnary) (encList EVert) :=
    (listAppend EVert).comp
      (haccStep.prod ((ComputableInPolyTime.cons EVert).comp (hnext.prod (const []))))
  have hbound : ComputableInPolyTime
      (fun a => (t a + 1) * (2 * (2 * (w a + 1) + 1 + (w a + 1)) + 1)) encIn encUnary := by
    polytime
  refine foldlWith (encA := encUnary) (encB := encList EVert) (encL := encList encUnary)
    (encP := EPar) (step := stepFn) hpar (range.comp ht) hinit hstep hbound.polyBounded
    fun a i hi => ?_
  rw [List.length_range] at hi
  have htake : (List.range (t a)).take i = List.range i := by
    rw [List.take_range, Nat.min_eq_left hi]
  rw [htake]
  change (encList EVert (lazyShearWalkVertices (w a) (off a) (steps a) (v₀ a) i)).length ≤ _
  refine length_encList_le_mul EVert (by rw [length_lazyShearWalkVertices]; omega) fun u hu => ?_
  rw [lazyShearWalkVertices_eq_map, List.mem_map] at hu
  obtain ⟨k, _, rfl⟩ := hu
  have hlt := lazyShearWalkAtNat_lt (hv₀_lt a).1 (hv₀_lt a).2 k (off := off a) (steps := steps a)
  have hsz1 : (lazyShearWalkAtNat (w a) (off a) (steps a) (v₀ a) k).1.size ≤ w a + 1 :=
    Nat.size_le.mpr (hlt.1.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (w a))))
  have hsz2 : (lazyShearWalkAtNat (w a) (off a) (steps a) (v₀ a) k).2.size ≤ w a + 1 :=
    Nat.size_le.mpr (hlt.2.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (w a))))
  dsimp only [EVert]
  enc_len [encNat_apply, Nat.size_eq_bits_len]

end LazyShearWalk

/-! ### Explicit binary-seeded expander-walk hash (CLY22 Construction 4 & Lemma 3.5) -/

section ExplicitExpanderWalkHash

/-- Seed bit-length `2 * smallBiasDegree n 10 + 4 * (ℓ - 1)` for CLY22 Construction 4 (`H_expw`).
For `n ≥ 1` and `ℓ ≥ 1`, this is `O(log n + ℓ)`. -/
@[expose] def expwSeedLen (n ℓ : ℕ) : ℕ :=
  2 * smallBiasDegree n 10 + 4 * (ℓ - 1)

/-- Seed-length upper bound `expwSeedLen n ℓ ≤ 2 * Nat.log 2 (10 * n + 1) + 4 * ℓ + 2`. -/
theorem expwSeedLen_le (n ℓ : ℕ) :
    expwSeedLen n ℓ ≤ 2 * Nat.log 2 (10 * n + 1) + 4 * ℓ + 2 := by
  unfold expwSeedLen smallBiasDegree
  have hmax : max 1 (n * 10) ≤ 10 * n + 1 := by omega
  have hlog : Nat.log 2 (max 1 (n * 10)) ≤ Nat.log 2 (10 * n + 1) := Nat.log_mono_right hmax
  omega

/-- Executable polynomial-time evaluator for CLY22 Construction 4 (`H_expw`): given `(n, ℓ)`,
binary seed `seed`, and input word `x`, walks `ℓ - 1` steps on `(shearTranslation (2 ^ w)).lazy`
(`w = smallBiasDegree n 10`) and outputs the `ℓ` inner products over `𝔽₂` with the `1/10`-biased
powering masks `poweringWord (fieldTable w) n`. -/
@[expose] def expwHashEval (n ℓ : ℕ) (seed x : List Bool) : List Bool :=
  let w := smallBiasDegree n 10
  let tab := fieldTable w
  let v₀ := decodePairNat w seed
  let verts := lazyShearWalkVertices w (2 * w) seed v₀ (ℓ - 1)
  (List.range ℓ).map fun j =>
    let v := verts.getD j (0, 0)
    listDot (poweringWord tab n (lowBits w v.1) (lowBits w v.2)) x

/-- `expwHashEval n ℓ seed x` always outputs exactly `ℓ` bits. -/
@[simp, scoped grind =]
theorem length_expwHashEval (n ℓ : ℕ) (seed x : List Bool) :
    (expwHashEval n ℓ seed x).length = ℓ := by
  simp [expwHashEval]

/-- Input encoding for uniform binary-seeded hash evaluators: unary `(n, ℓ)` paired with binary
`(seed, x)`. -/
abbrev encExplicitHashInput : ((ℕ × ℕ) × (List Bool × List Bool)) ↪ List Bool :=
  encProd (encProd encUnary encUnary) (encProd encBits encBits)

/-- The explicit expander-walk hash evaluator `expwHashEval` is computable in uniform polynomial
time on unary `(n, ℓ)` and bit strings `(seed, x)`. -/
theorem computableInPolyTime_expwHashEval :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => expwHashEval p.1.1 p.1.2 p.2.1 p.2.2)
      encExplicitHashInput encBits := by
  let EIn := encProd (encProd encUnary encUnary) (encProd encBits encBits)
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
      smallBiasDegree p.1.1 10) EIn encUnary := by
    unfold smallBiasDegree
    polytime
  have h2w : PolyBounded (fun p : (ℕ × ℕ) × (List Bool × List Bool) => (EIn p).length)
      (fun p => 2 ^ smallBiasDegree p.1.1 10) := by
    have hle : ∀ p : (ℕ × ℕ) × (List Bool × List Bool),
        2 ^ smallBiasDegree p.1.1 10 ≤ 2 * (p.1.1 * 10 + 1) := fun p => by
      unfold smallBiasDegree
      nat_log
    growth_poly [hle]
  have htab : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => fieldTable (smallBiasDegree p.1.1 10))
      EIn encTable := computableInPolyTime_fieldTable hw h2w
  have hv₀ : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
        decodePairNat (smallBiasDegree p.1.1 10) p.2.1)
      EIn (encProd encNat encNat) :=
    polyTime_decodePairNat.comp (hw.prod (by polytime))
  have hverts : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
        lazyShearWalkVertices (smallBiasDegree p.1.1 10) (2 * smallBiasDegree p.1.1 10)
          p.2.1 (decodePairNat (smallBiasDegree p.1.1 10) p.2.1) (p.1.2 - 1))
      EIn (encList (encProd encNat encNat)) :=
    computableInPolyTime_lazyShearWalkVertices hw (by fun_prop) (by polytime) (by polytime) hv₀
      (fun p => decodePairNat_lt _ _)
  unfold expwHashEval
  refine mapToBitsWithInput (range.comp (by polytime)) ?_
  have hv : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ =>
        (lazyShearWalkVertices (smallBiasDegree q.1.1.1 10) (2 * smallBiasDegree q.1.1.1 10)
          q.1.2.1 (decodePairNat (smallBiasDegree q.1.1.1 10) q.1.2.1) (q.1.1.2 - 1)).getD
          q.2 (0, 0))
      (encProd EIn encUnary) (encProd encNat encNat) :=
    listGetDWithInput (hverts.comp (fst' id')) (snd' id') (0, 0)
  have hmask : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ =>
        let w := smallBiasDegree q.1.1.1 10
        let v := (lazyShearWalkVertices w (2 * w) q.1.2.1 (decodePairNat w q.1.2.1)
          (q.1.1.2 - 1)).getD q.2 (0, 0)
        poweringWord (fieldTable w) q.1.1.1 (lowBits w v.1) (lowBits w v.2))
      (encProd EIn encUnary) encBits :=
    poweringWord_polyTime (htab.comp (fst' id')) (by polytime)
      (bitsLow (hw.comp (fst' id')) ((fst encNat encNat).comp hv))
      (bitsLow (hw.comp (fst' id')) ((snd encNat encNat).comp hv))
  exact bitsListDot hmask (by polytime)

/-- Mask bit-string associated to a vertex `v : ZMod (2 ^ w) × ZMod (2 ^ w)` of the powering
space. -/
@[expose] def expwVertexMask (n : ℕ)
    (v : ZMod (2 ^ smallBiasDegree n 10) × ZMod (2 ^ smallBiasDegree n 10)) : BitString n :=
  let w := smallBiasDegree n 10
  ofList n (poweringWord (fieldTable w) n (lowBits w v.1.val) (lowBits w v.2.val))

/-- For any nonempty support `S : Finset (Fin n)`, at most a `3 / 5` fraction of vertices in the
`1 / 10`-small-bias powering space have even parity on `S`. -/
theorem dens_expwVertexMask_le {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    let w := smallBiasDegree n 10
    have : NeZero (2 ^ w) := ⟨pow_ne_zero w (by decide)⟩
    (Finset.dens (Finset.univ.filter fun v : ZMod (2 ^ w) × ZMod (2 ^ w) =>
      parityOn S (expwVertexMask n v) = false) : ℝ) ≤ 3 / 5 := by
  classical
  dsimp only
  let w := smallBiasDegree n 10
  have : NeZero (2 ^ w) := ⟨pow_ne_zero w (by decide)⟩
  let e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString w × BitString w :=
    Equiv.prodCongr ((finToZModEquiv (2 ^ w)).symm.trans (BitString.equivFin w).symm)
      ((finToZModEquiv (2 ^ w)).symm.trans (BitString.equivFin w).symm)
  let B := Finset.univ.filter fun v : ZMod (2 ^ w) × ZMod (2 ^ w) =>
    parityOn S (expwVertexMask n v) = false
  have hbias := (abs_le.mp (isSmallBias_poweringWord n (k := 10) (by decide) S hS)).2
  rw [bias_uniformOfFintype_map, Fintype.expect_equiv e.symm
    (fun s => chi ℝ S (ofList n (poweringWord (fieldTable w) n (List.ofFn s.1) (List.ofFn s.2))))
    (fun v => chi ℝ S (expwVertexMask n v)) (fun s => by
      have he1 : (e.symm s).1.val = (BitString.equivFin w s.1 : ℕ) := by
        change (((BitString.equivFin w s.1 : ℕ) : ZMod (2 ^ w))).val = _
        exact ZMod.val_natCast_of_lt (BitString.equivFin w s.1).isLt
      have he2 : (e.symm s).2.val = (BitString.equivFin w s.2 : ℕ) := by
        change (((BitString.equivFin w s.2 : ℕ) : ZMod (2 ^ w))).val = _
        exact ZMod.val_natCast_of_lt (BitString.equivFin w s.2).isLt
      dsimp only [expwVertexMask]
      change chi ℝ S (ofList n (poweringWord (fieldTable w) n (List.ofFn s.1) (List.ofFn s.2))) =
        chi ℝ S (ofList n (poweringWord (fieldTable w) n
          (lowBits w (e.symm s).1.val) (lowBits w (e.symm s).2.val)))
      rw [he1, he2, lowBits_eq_ofFn_equivFin_symm, lowBits_eq_ofFn_equivFin_symm,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply])] at hbias
  have hchi : ∀ v : ZMod (2 ^ w) × ZMod (2 ^ w),
      chi ℝ S (expwVertexMask n v) = 2 * (if v ∈ B then (1 : ℝ) else 0) - 1 := fun v => by
    rw [chi_eq_signVal_parityOn]
    cases hpar : parityOn S (expwVertexMask n v) <;> simp [B, hpar]
    norm_num
  have hexp : Finset.univ.expect (fun v : ZMod (2 ^ w) × ZMod (2 ^ w) =>
      chi ℝ S (expwVertexMask n v)) = 2 * (Finset.dens B : ℝ) - 1 := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod (2 ^ w) × ZMod (2 ^ w)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    simp_rw [hchi]
    rw [Finset.expect, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, NNRat.smul_def,
      NNRat.cast_inv, NNRat.cast_natCast]
    simp only [div_eq_inv_mul]
    rw [mul_sub, inv_mul_cancel₀ hcard_pos.ne']
    ring
  rw [hexp] at hbias
  change (Finset.dens B : ℝ) ≤ 3 / 5
  norm_num at hbias
  linarith

/-- Parity rows for seed `s : BitString (expwSeedLen n ℓ)` in CLY22 Construction 4. -/
private def expwRows (n ℓ : ℕ) (s : BitString (expwSeedLen n ℓ)) (j : Fin ℓ) : Finset (Fin n) :=
  let w := smallBiasDegree n 10
  have : NeZero (2 ^ w) := ⟨pow_ne_zero w (by decide)⟩
  let v := (shearTranslation (2 ^ w)).lazy.walkAt (lazyShearSeedEquiv w (ℓ - 1) s) j.val
  Finset.univ.filter fun i => expwVertexMask n v i = true

private theorem expwHashEval_getD_eq_parityOn {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (s : BitString (expwSeedLen n ℓ)) (x : BitString n) (j : Fin ℓ) :
    (expwHashEval n ℓ (List.ofFn s) (List.ofFn x)).getD j.val false =
      parityOn (expwRows n ℓ s j) x := by
  let w := smallBiasDegree n 10
  have : NeZero (2 ^ w) := ⟨pow_ne_zero w (by decide)⟩
  let v₀ := decodePairNat w (List.ofFn s)
  let vNat := lazyShearWalkAtNat w (2 * w) (List.ofFn s) v₀ j.val
  let vZ := (shearTranslation (2 ^ w)).lazy.walkAt (lazyShearSeedEquiv w (ℓ - 1) s) j.val
  have hj_le : j.val ≤ ℓ - 1 := by have := j.isLt; omega
  have hlt : vNat.1 < 2 ^ w ∧ vNat.2 < 2 ^ w :=
    lazyShearWalkAtNat_lt (decodePairNat_lt w (List.ofFn s)).1
      (decodePairNat_lt w (List.ofFn s)).2 j.val
  have hv_eq : ((vNat.1 : ZMod (2 ^ w)), (vNat.2 : ZMod (2 ^ w))) = vZ :=
    lazyShearWalkAtNat_cast_eq s hj_le
  have h1 : vZ.1.val = vNat.1 := by
    rw [← congrArg Prod.fst hv_eq, ZMod.val_natCast_of_lt hlt.1]
  have h2 : vZ.2.val = vNat.2 := by
    rw [← congrArg Prod.snd hv_eq, ZMod.val_natCast_of_lt hlt.2]
  have hverts : (lazyShearWalkVertices w (2 * w) (List.ofFn s) v₀ (ℓ - 1)).getD j.val (0, 0) =
      vNat := by
    rw [lazyShearWalkVertices_eq_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega)]
    simp [vNat]
  rw [expwHashEval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
    Option.getD_some, List.getElem_map, List.getElem_range]
  dsimp only
  change listDot (poweringWord (fieldTable w) n
    (lowBits w ((lazyShearWalkVertices w (2 * w) (List.ofFn s) v₀ (ℓ - 1)).getD j.val (0, 0)).1)
    (lowBits w ((lazyShearWalkVertices w (2 * w) (List.ofFn s) v₀ (ℓ - 1)).getD j.val (0, 0)).2))
    (List.ofFn x) = _
  rw [hverts, ← h1, ← h2]
  have hlen : (poweringWord (fieldTable w) n (lowBits w vZ.1.val) (lowBits w vZ.2.val)).length =
      n := length_poweringWord _ _ _ _
  have hof : List.ofFn (expwVertexMask n vZ) =
      poweringWord (fieldTable w) n (lowBits w vZ.1.val) (lowBits w vZ.2.val) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi₁ hi₂
    dsimp only [w] at hi₂ ⊢
    simp only [List.getElem_ofFn, expwVertexMask, ofList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₂, Option.getD_some]
  rw [← hof, listDot_ofFn, dotProduct_comm, dotProduct_eq_parityOn]
  rfl

private theorem expw_coll_div_le {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (circOfSeed : BitString (expwSeedLen n ℓ) → Circuit (fullSignature 2 Bool) n ℓ)
    (hcirc : ∀ s, (circOfSeed s).Computes fullInterpretation
      (fun x j => parityOn (expwRows n ℓ s j) x))
    {x y : BitString n} (hxy : x ≠ y) :
    ((Finset.univ.filter fun s : BitString (expwSeedLen n ℓ) =>
        (circOfSeed s).eval fullInterpretation x =
          (circOfSeed s).eval fullInterpretation y).card : ℝ) /
      (Fintype.card (BitString (expwSeedLen n ℓ)) : ℝ) ≤
      (1 - (1 : ℝ) / 20480) ^ ℓ := by
  classical
  let w := smallBiasDegree n 10
  have : NeZero (2 ^ w) := ⟨pow_ne_zero w (by decide)⟩
  let G := (shearTranslation (2 ^ w)).lazy
  let e := lazyShearSeedEquiv w (ℓ - 1)
  let S : Finset (Fin n) := Finset.univ.filter fun i => (x + y) i = true
  let B : Finset (ZMod (2 ^ w) × ZMod (2 ^ w)) :=
    Finset.univ.filter fun v => parityOn S (expwVertexMask n v) = false
  have hB : (Finset.dens B : ℝ) ≤ 3 / 5 := dens_expwVertexMask_le (xorSupport_nonempty hxy)
  have hwalk := lazyShear_walk_mem_le_pow hℓ B hB
  have hiff : ∀ s : BitString (expwSeedLen n ℓ),
      ((circOfSeed s).eval fullInterpretation x = (circOfSeed s).eval fullInterpretation y) ↔
      (∀ i ≤ ℓ - 1, G.walkAt (e s) i ∈ B) := by
    intro s
    rw [hcirc s x, hcirc s y, funext_iff]
    dsimp only
    constructor
    · intro h i hi
      have hpar : parityOn (expwRows n ℓ s ⟨i, by omega⟩) (x + y) = false := by
        rw [parityOn_add, h ⟨i, by omega⟩, Bool.xor_self]
      have hswap : parityOn S (expwVertexMask n (G.walkAt (e s) i)) =
          parityOn (expwRows n ℓ s ⟨i, by omega⟩) (x + y) := by
        rw [← dotProduct_eq_parityOn, dotProduct_comm, dotProduct_eq_parityOn]
        rfl
      exact mem_filter.mpr ⟨mem_univ _, hswap.trans hpar⟩
    · intro h j
      have hv := mem_filter.mp (h j.val (by have := j.isLt; omega))
      have hswap : parityOn (expwRows n ℓ s j) (x + y) =
          parityOn S (expwVertexMask n (G.walkAt (e s) j.val)) := by
        rw [← dotProduct_eq_parityOn, dotProduct_comm, dotProduct_eq_parityOn]
        rfl
      have hpar := hswap.trans hv.2
      rw [parityOn_add] at hpar
      cases h1 : parityOn (expwRows n ℓ s j) x <;>
        cases h2 : parityOn (expwRows n ℓ s j) y <;> simp_all
  have hcard_eq : (Finset.univ.filter fun s : BitString (expwSeedLen n ℓ) =>
        (circOfSeed s).eval fullInterpretation x = (circOfSeed s).eval fullInterpretation y).card =
      (Finset.univ.filter fun p => ∀ i ≤ ℓ - 1, G.walkAt p i ∈ B).card :=
    Finset.card_equiv e fun s => by simp only [mem_filter, mem_univ, true_and]; exact hiff s
  have hcard_dom : Fintype.card (BitString (expwSeedLen n ℓ)) =
      Fintype.card ((ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → (Fin 4 × Bool) ⊕ (Fin 4 × Bool))) := Fintype.card_congr e
  rw [hcard_eq, hcard_dom]
  rw [show ((Finset.univ.filter fun p => ∀ i ≤ ℓ - 1, G.walkAt p i ∈ B).card : ℝ) / _ =
      (Finset.dens (Finset.univ.filter fun p => ∀ i ≤ ℓ - 1, G.walkAt p i ∈ B) : ℝ) by
    rw [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]]
  exact hwalk

/-- **CLY22 Construction 4 & Lemma 3.5 (explicit binary-seeded expander-walk hash):**
for every `n` and `ℓ ≥ 1`, an `ExplicitHashB2` family with binary seed type
`BitString (expwSeedLen n ℓ)`, circuit size `≤ n * ℓ + 1`, and collision probability
`≤ (1 - 1 / 20480) ^ ℓ`. -/
noncomputable def explicitExpanderWalkHashB2 (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ExplicitHashB2 n ℓ (expwSeedLen n ℓ) (n * ℓ + 1)
      ⟨(1 - (1 : ℝ) / 20480) ^ ℓ, pow_nonneg (by norm_num) ℓ⟩ where
  circuit s := Classical.choose (exists_b2Circuit_multiParity_le_mul_add_one (expwRows n ℓ s))
  size_le s :=
    (Classical.choose_spec (exists_b2Circuit_multiParity_le_mul_add_one (expwRows n ℓ s))).2
  universal := IsUniversalHash.of_card_div_le fun _ _ hxy =>
    expw_coll_div_le hℓ _ (fun s =>
      (Classical.choose_spec (exists_b2Circuit_multiParity_le_mul_add_one (expwRows n ℓ s))).1) hxy

/-- Exponential-bound form of `explicitExpanderWalkHashB2` with collision probability at most
`Real.exp (-ℓ / 20480)`. -/
noncomputable def explicitExpanderWalkHashB2Exp (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ExplicitHashB2 n ℓ (expwSeedLen n ℓ) (n * ℓ + 1)
      ⟨Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ :=
  (explicitExpanderWalkHashB2 n ℓ hℓ).weaken le_rfl
    (NNReal.coe_le_coe.mp (expanderWalk_error_le ℓ))

/-- Exact pointwise agreement between the polynomial-time evaluator `expwHashEval` and the `B₂`
circuit family `explicitExpanderWalkHashB2`. -/
theorem ofList_expwHashEval_eq_eval {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (s : BitString (expwSeedLen n ℓ)) (x : BitString n) :
    ofList ℓ (expwHashEval n ℓ (List.ofFn s) (List.ofFn x)) =
      ((explicitExpanderWalkHashB2 n ℓ hℓ).circuit s).eval fullInterpretation x := by
  have hcomp := (Classical.choose_spec
    (exists_b2Circuit_multiParity_le_mul_add_one (expwRows n ℓ s))).1 x
  change ofList ℓ (expwHashEval n ℓ (List.ofFn s) (List.ofFn x)) =
    (Classical.choose (exists_b2Circuit_multiParity_le_mul_add_one (expwRows n ℓ s))).eval
      fullInterpretation x
  rw [hcomp]
  funext j
  exact expwHashEval_getD_eq_parityOn hℓ s x j

/-- Exact pointwise agreement between `expwHashEval` and `explicitExpanderWalkHashB2Exp`. -/
theorem ofList_expwHashEval_eq_eval_exp {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (s : BitString (expwSeedLen n ℓ)) (x : BitString n) :
    ofList ℓ (expwHashEval n ℓ (List.ofFn s) (List.ofFn x)) =
      ((explicitExpanderWalkHashB2Exp n ℓ hℓ).circuit s).eval fullInterpretation x :=
  ofList_expwHashEval_eq_eval hℓ s x

/-- **CLY22 Lemma 3.5 (asymptotic explicit expander-walk hash summary):**
for any output length function `ℓ : ℕ → ℕ` with `∀ᶠ n, 1 ≤ ℓ n`, `explicitExpanderWalkHashB2Exp`
supplies an explicitly binary-seeded `ExplicitHashB2` (hence `AlmostUniversalHashB2` with seed
type `BitString (expwSeedLen n (ℓ n))`) of circuit size `n * ℓ n + 1`, collision probability
`exp (-ℓ n / 20480)`, seed length `O(log n + ℓ n)`, and uniform polynomial-time evaluation via
`expwHashEval`. -/
theorem asymptotic_expanderWalkHashB2_lemma35 {ℓ : ℕ → ℕ}
    (hℓ : ∀ᶠ n in Filter.atTop, 1 ≤ ℓ n) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => expwHashEval p.1.1 p.1.2 p.2.1 p.2.2)
      encExplicitHashInput encBits ∧
    (∀ᶠ n in Filter.atTop,
      expwSeedLen n (ℓ n) ≤ 2 * Nat.log 2 (10 * n + 1) + 4 * ℓ n + 2 ∧
      ∃ hn : 1 ≤ ℓ n,
        ∀ (s : BitString (expwSeedLen n (ℓ n))) (x : BitString n),
          ofList (ℓ n) (expwHashEval n (ℓ n) (List.ofFn s) (List.ofFn x)) =
            ((explicitExpanderWalkHashB2Exp n (ℓ n) hn).circuit s).eval
              fullInterpretation x) := by
  refine ⟨computableInPolyTime_expwHashEval, ?_⟩
  filter_upwards [hℓ] with n hn
  exact ⟨expwSeedLen_le n (ℓ n), hn, fun s x => ofList_expwHashEval_eq_eval_exp hn s x⟩

end ExplicitExpanderWalkHash

end Cslib.MCSP.SharpMagnification
