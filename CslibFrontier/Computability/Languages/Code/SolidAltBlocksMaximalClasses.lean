/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.SolidAltBlocksMaximalBinary
public import CslibFrontier.Computability.Languages.ContextFreeLanguage
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.Dyck
import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Maximal solid codes in `0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺`: finiteness, regularity, `C = PS`

Jürgensen and Konstantinidis relate the maximal solid codes `C ⊆ 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺` over
`X = {0, 1}` (Theorem 11.9, `SolidAltBlocksMaximalBinary.lean`) to the Chomsky hierarchy and to
prefix and suffix codes [JurgensenKonstantinidis1997, §11, pp. 594–595]:

* Theorem 11.10(1): `C` is finite iff it is of type `O` or `FF`;
* Theorem 11.10(2): `C` is regular iff it is of type `O`, `FF`, `IF` or `FI`; moreover, there are
  infinitely many infinite regular maximal solid codes in `0⁺1⁺0⁺1⁺`;
* Theorem 11.10(3): if `C` is context-free but not regular, then it is of type `II` (this is a
  restatement of (2)); moreover, there are infinitely many context-free non-regular maximal solid
  codes in `0⁺1⁺0⁺1⁺`;
* Theorem 11.11: if `C` is infinite, then `C = PS` with `P, S ⊆ 0⁺1⁺`, `P` a suffix code and `S`
  a prefix code, which are both infinite for type `II`, `P` finite and `S` infinite for type
  `IF`, and `P` infinite and `S` finite for type `FI`.

Here `0`, `1` are distinct letters `a`, `b`. Theorem 11.10(1) holds for every solid code of one
of the five types, maximal or not. Theorems 11.10(2) and 11.11 are stated for any alphabet: a
code in `a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` that is maximal over a larger alphabet does not exist, so nothing is
lost. The examples of the "moreover" parts are `{a b^j a^i b^m | 0 < j < m, 0 < i}` (type `IF`,
for `m ≥ 2`) and `{a^{j+c+1} b^j a^i b^{max(1, i-c)} | 0 < j, 0 < i}` (type `II`, for `c ∈ ℕ`);
the source does not give examples. Parts (4)–(6) of Theorem 11.10 (recursiveness for type `II`,
context-sensitive codes, a code that is not recursively enumerable) are not formalized.

The chapter gives no proofs (it refers to [55]); **the proofs in this file are original**. For
the types `II`, `IF`, `FI`, the monotonicity conditions of Theorem 11.9 give
`C = {a^{f₁(j)} b^j | j} · {a^i b^{g₁(i)} | i}`; the limit conditions make one factor regular
when its exponent is eventually constant, and for type `II` the unbounded values of `f₁` give
infinitely many residuals of `C`.

## Main results

* `Cslib.Language.finite_iff_of_nonExtendableType_holds`: Theorem 11.10(1).
* `Cslib.Language.isRegular_iff_of_maximal_isSolid`: Theorem 11.10(2).
* `Cslib.Language.infinite_setOf_maximal_isSolid_infinite_isRegular`: Theorem 11.10(2),
  "moreover".
* `Cslib.Language.infinite_setOf_maximal_isSolid_isContextFree_not_isRegular`: Theorem 11.10(3),
  "moreover".
* `Cslib.Language.exists_eq_image2_of_maximal_isSolid`: Theorem 11.11.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open List

variable {α : Type*} {a b : α} {C : Set (List α)}

section Classes

variable {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ}

private theorem finite_of_finite_shapes (hC : C ⊆ twoOrFourBlocks a b)
    (h₃ : UniqueWords a b C f g) (hN : (blockShapes a b C 1).Finite) : C.Finite := by
  refine ((subsingleton_code_zero (a := a) (b := b) (C := C) (f := f) (g := g)).finite.union
    (hN.image fun x => altBlockWord a b (f 1 x) [x 0, x 1] (g 1 x))).subset fun w hw => ?_
  rcases h₃.mem_code hC hw with h | ⟨x, hx, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hx, rfl⟩

private theorem infinite_of_infinite_shapes (hab : a ≠ b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₃ : UniqueWords a b C f g) (hN : (blockShapes a b C 1).Infinite) : C.Infinite := by
  refine Set.Infinite.mono ?_ (hN.image (f := fun x => altBlockWord a b (f 1 x) [x 0, x 1] (g 1 x))
    fun x hx y hy h => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact h₃.mem_one hx
  · have := altBlockWord_inj hab (h₁ 1 x hx).1 (h₁ 1 x hx).2 (h₁ 1 y hy).1 (h₁ 1 y hy).2
      (by simp [(pos_of_mem_one hx).1, (pos_of_mem_one hx).2])
      (by simp [(pos_of_mem_one hy).1, (pos_of_mem_one hy).2]) ⟨1, rfl⟩ ⟨1, rfl⟩ h
    simp only [cons.injEq, and_true] at this
    rw [← (List.ofFn_inj.mp rfl : ![x 0, x 1] = x), ← (List.ofFn_inj.mp rfl : ![y 0, y 1] = y),
      this.2.1.1, this.2.1.2]

private theorem finite_setOf_left_lt_right_lt (m n : ℕ) :
    {x : Fin (2 * 1) → ℕ | 0 < x 0 ∧ x 0 < m ∧ 0 < x 1 ∧ x 1 < n}.Finite := by
  refine (Set.Finite.prod (Set.finite_lt_nat m) (Set.finite_lt_nat n)).image (fun p => ![p.1, p.2])
    |>.subset fun x hx => ⟨(x 0, x 1), ⟨hx.2.1, hx.2.2.2⟩, List.ofFn_inj.mp rfl⟩

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.10(1), p. 594]** A solid code
`C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` of one of the types of Theorem 11.8 is finite iff it is of type `O` or
`FF`. The source states this for maximal solid codes over `{0, 1}`; here neither maximality nor
the alphabet assumption is needed (by Theorem 11.8, a maximal solid code has a type). The
source refers to [55]; this proof is original. -/
theorem finite_iff_of_nonExtendableType_holds (hab : a ≠ b) (hC : C ⊆ twoOrFourBlocks a b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₃ : ∀ k, ∀ x ∈ blockShapes a b C k, C ∩ posPowWrap a (altBlocks b a (ofFn x)) b =
      {altBlockWord a b (f k x) (ofFn x) (g k x)})
    {τ : NonExtendableType} (hτ : τ.Holds (blockShapes a b C) f g) :
    C.Finite ↔ τ = .O ∨ τ = .FF := by
  cases τ with
  | O =>
    simp only [true_or, iff_true]
    exact finite_of_finite_shapes hC h₃ (by rw [hτ.2.1 1 le_rfl]; exact Set.finite_empty)
  | FF =>
    simp only [or_true, iff_true]
    exact finite_of_finite_shapes hC h₃
      (by rw [hτ.2.2.2.1]; exact finite_setOf_left_lt_right_lt _ _)
  | II =>
    simp only [reduceCtorEq, or_self, iff_false]
    refine (infinite_of_infinite_shapes hab h₁ h₃ ?_)
    rw [hτ.2.1]
    exact Set.infinite_of_injective_forall_mem (f := fun j : ℕ => ![j + 1, 1])
      (fun j j' h => by simpa using congrFun h 0) fun j => by simp
  | IF =>
    simp only [reduceCtorEq, or_self, iff_false]
    obtain ⟨m, hm, hN, -⟩ := hτ.2.1
    refine (infinite_of_infinite_shapes hab h₁ h₃ ?_)
    rw [hN]
    exact Set.infinite_of_injective_forall_mem (f := fun i : ℕ => ![1, i + 1])
      (fun i i' h => by simpa using congrFun h 1) fun i => by simp [hm]
  | FI =>
    simp only [reduceCtorEq, or_self, iff_false]
    obtain ⟨n, hn, hN, -⟩ := hτ.2.1
    refine (infinite_of_infinite_shapes hab h₁ h₃ ?_)
    rw [hN]
    exact Set.infinite_of_injective_forall_mem (f := fun j : ℕ => ![j + 1, 1])
      (fun j j' h => by simpa using congrFun h 0) fun j => by simp [hn]

private theorem eq_of_append_replicate_append_replicate (hab : a ≠ b) {t : List α}
    {p j p' j' : ℕ} (hp : 0 < p) (h : t ++ (replicate p a ++ replicate j b) =
      replicate p' a ++ replicate j' b) : j = j' ∧ p ≤ p' := by
  rcases append_eq_append_iff.mp h.symm with ⟨c, -, h₂⟩ | ⟨c, h₁, h₂⟩
  · have : a ∈ replicate j' b := by
      rw [h₂]
      exact mem_append_right _ (mem_append_left _ (mem_replicate.2 ⟨hp.ne', rfl⟩))
    exact absurd (eq_of_mem_replicate this) hab
  · obtain ⟨hl, -, hc⟩ := replicate_eq_append_iff.mp h₁
    rw [hc] at h₂
    obtain ⟨rfl, rfl⟩ := (replicate_append_replicate_inj hab).1 h₂
    exact ⟨rfl, by omega⟩

private theorem eq_of_replicate_append_replicate_append (hab : a ≠ b) {t : List α}
    {i γ i' γ' : ℕ} (hγ : 0 < γ) (h : (replicate i a ++ replicate γ b) ++ t =
      replicate i' a ++ replicate γ' b) : i = i' := by
  rcases append_eq_append_iff.mp h with ⟨c, h₁, -⟩ | ⟨c, h₁, h₂⟩
  · have : b ∈ replicate i' a := by
      rw [h₁]
      exact mem_append_left _ (mem_append_right _ (mem_replicate.2 ⟨hγ.ne', rfl⟩))
    exact absurd (eq_of_mem_replicate this).symm hab
  · obtain ⟨-, hc, -⟩ := replicate_eq_append_iff.mp h₂
    rw [hc] at h₁
    exact ((replicate_append_replicate_inj hab).1 h₁).1

private theorem infinite_prefixes_of_forall_mem (hab : a ≠ b)
    {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)} {f : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ} {i : ℕ}
    (h : ∀ j, 0 < j → ![j, i] ∈ N 1) :
    {u | ∃ x ∈ N 1, u = replicate (f 1 x) a ++ replicate (x 0) b}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun j : ℕ => replicate (f 1 ![j + 1, i]) a ++ replicate (j + 1) b) ?_
    fun j => ⟨_, h (j + 1) j.succ_pos, rfl⟩
  intro j j' e
  have := ((replicate_append_replicate_inj hab).1 e).2
  omega

private theorem infinite_suffixes_of_forall_mem (hab : a ≠ b)
    {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)} {g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ} {j : ℕ}
    (h : ∀ i, 0 < i → ![j, i] ∈ N 1) :
    {v | ∃ x ∈ N 1, v = replicate (x 1) a ++ replicate (g 1 x) b}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun i : ℕ => replicate (i + 1) a ++ replicate (g 1 ![j, i + 1]) b) ?_
    fun i => ⟨_, h (i + 1) i.succ_pos, rfl⟩
  intro i i' e
  have := ((replicate_append_replicate_inj hab).1 e).1
  omega

private theorem finite_prefixes_of_forall_lt {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)}
    {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ} (hmono : ShapeMapsMonotone N f g) {m i : ℕ}
    (hm : ∀ x ∈ N 1, x 0 < m) (hi : ∀ j, ∀ x ∈ N 1, x 0 = j → ![j, i] ∈ N 1) :
    {u | ∃ x ∈ N 1, u = replicate (f 1 x) a ++ replicate (x 0) b}.Finite := by
  refine ((Set.finite_lt_nat m).image
    fun j => replicate (f 1 ![j, i]) a ++ replicate j b).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hz := hi _ x hx rfl
  refine ⟨x 0, hm x hx, ?_⟩
  simp only
  rw [le_antisymm (hmono.1 _ hz x hx (by simp)) (hmono.1 x hx _ hz (by simp))]

private theorem finite_suffixes_of_forall_lt {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)}
    {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ} (hmono : ShapeMapsMonotone N f g) {n j : ℕ}
    (hn : ∀ x ∈ N 1, x 1 < n) (hj : ∀ i, ∀ x ∈ N 1, x 1 = i → ![j, i] ∈ N 1) :
    {v | ∃ x ∈ N 1, v = replicate (x 1) a ++ replicate (g 1 x) b}.Finite := by
  refine ((Set.finite_lt_nat n).image
    fun i => replicate i a ++ replicate (g 1 ![j, i]) b).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hz := hj _ x hx rfl
  refine ⟨x 1, hn x hx, ?_⟩
  simp only
  rw [le_antisymm (hmono.2 _ hz x hx (by simp)) (hmono.2 x hx _ hz (by simp))]

/-- For types `II`, `IF`, `FI` of a maximal solid code, `C` is the product of the prefixes
`a^{f₁(j, ·)} b^j` and the suffixes `a^i b^{g₁(·, i)}` of its words. -/
private theorem eq_image2_of_shapeMapsMonotone (hC : C ⊆ twoOrFourBlocks a b)
    (h₃ : UniqueWords a b C f g) (hN₀ : blockShapes a b C 0 = ∅)
    (hmono : ShapeMapsMonotone (blockShapes a b C) f g)
    (hprod : ∀ x ∈ blockShapes a b C 1, ∀ y ∈ blockShapes a b C 1,
      ![x 0, y 1] ∈ blockShapes a b C 1) :
    C = Set.image2 (· ++ ·)
      {u | ∃ x ∈ blockShapes a b C 1, u = replicate (f 1 x) a ++ replicate (x 0) b}
      {v | ∃ x ∈ blockShapes a b C 1, v = replicate (x 1) a ++ replicate (g 1 x) b} := by
  ext w
  constructor
  · intro hw
    rcases h₃.mem_code hC hw with ⟨z, hz, -⟩ | ⟨x, hx, rfl⟩
    · rw [hN₀] at hz
      exact hz.elim
    · exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, by simp [append_assoc]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hz := hprod x hx y hy
    have hf : f 1 ![x 0, y 1] = f 1 x :=
      le_antisymm (hmono.1 _ hz x hx (by simp)) (hmono.1 x hx _ hz (by simp))
    have hg : g 1 ![x 0, y 1] = g 1 y :=
      le_antisymm (hmono.2 _ hz y hy (by simp)) (hmono.2 y hy _ hz (by simp))
    have := h₃.mem_pair hz
    rw [hf, hg] at this
    simpa [append_assoc] using this

private theorem prefixes_suffixes_spec (hab : a ≠ b) (hC : C ⊆ twoOrFourBlocks a b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₃ : UniqueWords a b C f g) (hN₀ : blockShapes a b C 0 = ∅)
    (hmono : ShapeMapsMonotone (blockShapes a b C) f g)
    (hprod : ∀ x ∈ blockShapes a b C 1, ∀ y ∈ blockShapes a b C 1,
      ![x 0, y 1] ∈ blockShapes a b C 1) :
    C = Set.image2 (· ++ ·)
      {u | ∃ x ∈ blockShapes a b C 1, u = replicate (f 1 x) a ++ replicate (x 0) b}
      {v | ∃ x ∈ blockShapes a b C 1, v = replicate (x 1) a ++ replicate (g 1 x) b} ∧
    {u | ∃ x ∈ blockShapes a b C 1, u = replicate (f 1 x) a ++ replicate (x 0) b} ⊆
      posPowAppend a b ∧
    {v | ∃ x ∈ blockShapes a b C 1, v = replicate (x 1) a ++ replicate (g 1 x) b} ⊆
      posPowAppend a b ∧
    IsSuffixFree
      {u | ∃ x ∈ blockShapes a b C 1, u = replicate (f 1 x) a ++ replicate (x 0) b} ∧
    InformationTheory.IsPrefixFree
      {v | ∃ x ∈ blockShapes a b C 1, v = replicate (x 1) a ++ replicate (g 1 x) b} := by
  refine ⟨eq_image2_of_shapeMapsMonotone hC h₃ hN₀ hmono hprod, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, _, (h₁ 1 x hx).1, (pos_of_mem_one hx).1, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, _, (pos_of_mem_one hx).2, (h₁ 1 x hx).2, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨t, ht⟩
    obtain ⟨e, -⟩ := eq_of_append_replicate_append_replicate hab (h₁ 1 x hx).1 ht
    rw [le_antisymm (hmono.1 x hx y hy e.le) (hmono.1 y hy x hx e.ge), e]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨t, ht⟩
    have e := eq_of_replicate_append_replicate_append hab (h₁ 1 x hx).2 ht
    rw [le_antisymm (hmono.2 x hx y hy e.le) (hmono.2 y hy x hx e.ge), e]

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.11, p. 595]** Let `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` be
an infinite maximal solid code, with `f`, `g` as in Lemma 11.1 and of type `τ`. Then `C = PS`
for a suffix code `P ⊆ a⁺b⁺` and a prefix code `S ⊆ a⁺b⁺`, where `P` and `S` are infinite for
type `II`, `P` is finite and `S` infinite for type `IF`, and `P` is infinite and `S` finite for
type `FI`. The source assumes `X = {0, 1}`; the alphabet is arbitrary here (over a larger
alphabet no such `C` is maximal). The source refers to [55]; this proof is original. -/
theorem exists_eq_image2_of_maximal_isSolid (hab : a ≠ b) (hC : C ⊆ twoOrFourBlocks a b)
    (hmax : Maximal IsSolid C) (hinf : C.Infinite)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g)
    (h₃ : ∀ k, ∀ x ∈ blockShapes a b C k, C ∩ posPowWrap a (altBlocks b a (ofFn x)) b =
      {altBlockWord a b (f k x) (ofFn x) (g k x)})
    {τ : NonExtendableType} (hτ : τ.Holds (blockShapes a b C) f g) :
    ∃ P S : Set (List α), C = Set.image2 (· ++ ·) P S ∧ P ⊆ posPowAppend a b ∧
      S ⊆ posPowAppend a b ∧ IsSuffixFree P ∧ InformationTheory.IsPrefixFree S ∧
      (τ = .II → P.Infinite ∧ S.Infinite) ∧ (τ = .IF → P.Finite ∧ S.Infinite) ∧
      (τ = .FI → P.Infinite ∧ S.Finite) := by
  have hτ' := NonExtendableType.maximalHolds_of_maximal hab hmax hC h₁ h₂ h₃ hτ
  have hfin := finite_iff_of_nonExtendableType_holds hab hC h₁ h₃ hτ
  have hmono : ShapeMapsMonotone (blockShapes a b C) f g := by
    cases τ with
    | O => exact absurd (hfin.2 (Or.inl rfl)) hinf
    | FF => exact absurd (hfin.2 (Or.inr rfl)) hinf
    | II => exact hτ'.1
    | IF => exact hτ'.1
    | FI => exact hτ'.1
  have h₃' : UniqueWords a b C f g := h₃
  cases τ with
  | O => exact absurd (hfin.2 (Or.inl rfl)) hinf
  | FF => exact absurd (hfin.2 (Or.inr rfl)) hinf
  | II =>
    obtain ⟨hN₀, hN₁, -⟩ := hτ
    obtain ⟨e, hPs, hSs, hPf, hSf⟩ := prefixes_suffixes_spec hab hC h₁ h₃' hN₀ hmono
      (by rw [hN₁]; exact fun x hx y hy => ⟨hx.1, hy.2⟩)
    refine ⟨_, _, e, hPs, hSs, hPf, hSf, fun _ => ⟨?_, ?_⟩, by simp, by simp⟩
    · exact infinite_prefixes_of_forall_mem hab (i := 1) fun j hj => hN₁ ▸ ⟨hj, one_pos⟩
    · exact infinite_suffixes_of_forall_mem hab (j := 1) fun i hi => hN₁ ▸ ⟨one_pos, hi⟩
  | IF =>
    obtain ⟨hN₀, ⟨m, hm, hN₁, -⟩, -⟩ := hτ
    obtain ⟨e, hPs, hSs, hPf, hSf⟩ := prefixes_suffixes_spec hab hC h₁ h₃' hN₀ hmono
      (by rw [hN₁]; exact fun x hx y hy => ⟨hx.1, hx.2.1, hy.2.2⟩)
    refine ⟨_, _, e, hPs, hSs, hPf, hSf, by simp, fun _ => ⟨?_, ?_⟩, by simp⟩
    · refine finite_prefixes_of_forall_lt hmono (m := m) (i := 1) ?_ ?_ <;> rw [hN₁]
      · exact fun x hx => hx.2.1
      · rintro _ x hx rfl
        exact ⟨hx.1, hx.2.1, one_pos⟩
    · exact infinite_suffixes_of_forall_mem hab (j := 1) fun i hi => hN₁ ▸ ⟨one_pos, hm, hi⟩
  | FI =>
    obtain ⟨hN₀, ⟨n, hn, hN₁, -⟩, -⟩ := hτ
    obtain ⟨e, hPs, hSs, hPf, hSf⟩ := prefixes_suffixes_spec hab hC h₁ h₃' hN₀ hmono
      (by rw [hN₁]; exact fun x hx y hy => ⟨hx.1, hy.2.1, hy.2.2⟩)
    refine ⟨_, _, e, hPs, hSs, hPf, hSf, by simp, by simp, fun _ => ⟨?_, ?_⟩⟩
    · exact infinite_prefixes_of_forall_mem hab (i := 1) fun j hj => hN₁ ▸ ⟨hj, one_pos, hn⟩
    · refine finite_suffixes_of_forall_lt hmono (n := n) (j := 1) ?_ ?_ <;> rw [hN₁]
      · exact fun x hx => hx.2.2
      · rintro _ x hx rfl
        exact ⟨one_pos, hx.2.1, hx.2.2⟩

end Classes

section PairCodes

/-- The code `{a^{φ(j)} b^j a^i b^{γ(i)} | R j i}` in `a⁺b⁺a⁺b⁺`. -/
private def pairCode (a b : α) (R : ℕ → ℕ → Prop) (φ γ : ℕ → ℕ) : Set (List α) :=
  {w | ∃ j i, R j i ∧ w = altBlockWord a b (φ j) [j, i] (γ i)}

/-- The map `f` of `pairCode`: `f₁(j, i) = φ(j)`, and `1` elsewhere. -/
private def pairF (φ : ℕ → ℕ) : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ
  | 1, x => φ (x 0)
  | _, _ => 1

/-- The map `g` of `pairCode`: `g₁(j, i) = γ(i)`, and `1` elsewhere. -/
private def pairG (γ : ℕ → ℕ) : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ
  | 1, x => γ (x 1)
  | _, _ => 1

variable {R : ℕ → ℕ → Prop} {φ γ : ℕ → ℕ}

private theorem pairCode_subset (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j)
    (hγ : ∀ i, 0 < γ i) : pairCode a b R φ γ ⊆ twoOrFourBlocks a b := by
  rintro _ ⟨j, i, h, rfl⟩
  exact Or.inr ⟨_, _, _, _, hφ j, (hR j i h).1, (hR j i h).2, hγ i, rfl⟩

private theorem exists_of_altBlockWord_mem_pairCode (hab : a ≠ b)
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i) {k : ℕ}
    {x : Fin (2 * k) → ℕ} (hx : ∀ t, 0 < x t) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hw : altBlockWord a b m (ofFn x) n ∈ pairCode a b R φ γ) :
    ∃ j i, R j i ∧ m = φ j ∧ ofFn x = [j, i] ∧ n = γ i := by
  obtain ⟨j, i, h, e⟩ := hw
  have := altBlockWord_inj hab hm hn (hφ j) (hγ i)
    (fun z hz => by obtain ⟨t, rfl⟩ := mem_ofFn.mp hz; exact hx t) (by simp [hR j i h])
    ⟨k, by simp; omega⟩ ⟨1, rfl⟩ e
  exact ⟨j, i, h, this.1, this.2.1, this.2.2⟩

private theorem eq_one_of_mem_blockShapes_pairCode (hab : a ≠ b)
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i) {k : ℕ}
    {x : Fin (2 * k) → ℕ} (hx : x ∈ blockShapes a b (pairCode a b R φ γ) k) : k = 1 := by
  obtain ⟨hpos, m, n, hm, hn, hw⟩ := mem_blockShapes_iff.1 hx
  obtain ⟨j, i, -, -, e, -⟩ := exists_of_altBlockWord_mem_pairCode hab hR hφ hγ hpos hm hn hw
  have := congrArg length e
  simp at this
  omega

private theorem mem_blockShapes_pairCode_one (hab : a ≠ b)
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i)
    {x : Fin (2 * 1) → ℕ} : x ∈ blockShapes a b (pairCode a b R φ γ) 1 ↔ R (x 0) (x 1) := by
  constructor
  · intro hx
    obtain ⟨hpos, m, n, hm, hn, hw⟩ := mem_blockShapes_iff.1 hx
    obtain ⟨j, i, h, -, e, -⟩ := exists_of_altBlockWord_mem_pairCode hab hR hφ hγ hpos hm hn hw
    rw [ofFn_pair] at e
    simp only [cons.injEq, and_true] at e
    rwa [e.1, e.2]
  · intro h
    refine mem_blockShapes_iff.2 ⟨Fin.forall_fin_two.2 (hR _ _ h), _, _, hφ (x 0), hγ (x 1),
      ⟨x 0, x 1, h, by rw [ofFn_pair]⟩⟩

private theorem uniqueWords_pairCode (hab : a ≠ b)
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i) :
    UniqueWords a b (pairCode a b R φ γ) (pairF φ) (pairG γ) := by
  intro k x hx
  obtain rfl := eq_one_of_mem_blockShapes_pairCode hab hR hφ hγ hx
  have hR' := (mem_blockShapes_pairCode_one hab hR hφ hγ).1 hx
  ext w
  constructor
  · rintro ⟨hw, m, n, hm, hn, rfl⟩
    obtain ⟨j, i, -, rfl, e, rfl⟩ :=
      exists_of_altBlockWord_mem_pairCode hab hR hφ hγ hx.1 hm hn hw
    rw [ofFn_pair] at e
    simp only [cons.injEq, and_true] at e
    change _ = altBlockWord a b (φ (x 0)) (ofFn x) (γ (x 1))
    rw [e.1, e.2]
  · rintro rfl
    exact ⟨⟨x 0, x 1, hR', by rw [ofFn_pair]; rfl⟩, _, _, hφ _, hγ _, rfl⟩

private theorem pairF_pos_pairG_pos (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i) :
    ∀ k, ∀ x : Fin (2 * k) → ℕ, 0 < pairF φ k x ∧ 0 < pairG γ k x
  | 0, _ => ⟨one_pos, one_pos⟩
  | 1, _ => ⟨hφ _, hγ _⟩
  | _ + 2, _ => ⟨one_pos, one_pos⟩

/-- Theorem 11.9 for `pairCode`: the conditions of the type `τ` make it a maximal solid code. -/
private theorem maximal_isSolid_pairCode (hab : a ≠ b) (hX : ∀ c : α, c = a ∨ c = b)
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i)
    {τ : NonExtendableType}
    (hτ : τ.Holds (blockShapes a b (pairCode a b R φ γ)) (pairF φ) (pairG γ))
    (hτ' : τ.MaximalHolds (blockShapes a b (pairCode a b R φ γ)) (pairF φ) (pairG γ)) :
    Maximal IsSolid (pairCode a b R φ γ) := by
  refine (maximal_isSolid_iff_of_subset_twoOrFourBlocks hab hX (pairCode_subset hR hφ hγ)).2
    ⟨pairF φ, pairG γ, fun k x _ => pairF_pos_pairG_pos hφ hγ k x,
      NonExtendableType.solidityCondition_of_maximalHolds hab hτ hτ',
      uniqueWords_pairCode hab hR hφ hγ, τ, hτ, hτ'⟩

end PairCodes

section Regular

/-- The words `c^i d^{h(i)}` with `i ≥ 1` form a regular language when `h` is eventually
constant. -/
private theorem isRegular_setOf_replicate_of_eventually_eq (c d : α) {h : ℕ → ℕ} {i₀ m : ℕ}
    (H : ∀ i, i₀ < i → h i = m) :
    Language.IsRegular
      ({v | ∃ i, 0 < i ∧ v = replicate i c ++ replicate (h i) d} : Language α) := by
  have e : ({v | ∃ i, 0 < i ∧ v = replicate i c ++ replicate (h i) d} : Language α) =
      (show Language α from (fun i => replicate i c ++ replicate (h i) d) '' Set.Ioc 0 i₀) +
        ({replicate (i₀ + 1) c} : Language α) * (show Language α from {w | ∀ x ∈ w, x = c}) *
          ({replicate m d} : Language α) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hii : i ≤ i₀
      · exact Or.inl ⟨i, ⟨hi, hii⟩, rfl⟩
      refine Or.inr ⟨_, ⟨_, rfl, replicate (i - (i₀ + 1)) c, fun x hx =>
        eq_of_mem_replicate hx, rfl⟩, _, rfl, ?_⟩
      dsimp only
      rw [H i (by omega), ← replicate_add, Nat.add_sub_cancel' (by omega)]
    · rintro (⟨i, ⟨hi, -⟩, rfl⟩ | ⟨_, ⟨_, rfl, w, hw, rfl⟩, _, rfl, rfl⟩)
      · exact ⟨i, hi, rfl⟩
      refine ⟨i₀ + 1 + w.length, by omega, ?_⟩
      dsimp only
      rw [H _ (by omega), eq_replicate_iff.2 ⟨rfl, hw⟩]
      simp only [length_replicate, replicate_add, append_assoc]
  rw [e]
  exact IsRegular.add (IsRegular.of_finite ((Set.finite_Ioc 0 i₀).image _))
    (IsRegular.mul (IsRegular.mul (IsRegular.singleton _) (IsRegular.setOf_forall_mem _))
      (IsRegular.singleton _))

/-- The words `c^{h(j)} d^j` with `j ≥ 1` form a regular language when `h` is eventually
constant. -/
private theorem isRegular_setOf_replicate_of_eventually_eq' (c d : α) {h : ℕ → ℕ} {j₀ n : ℕ}
    (H : ∀ j, j₀ < j → h j = n) :
    Language.IsRegular
      ({u | ∃ j, 0 < j ∧ u = replicate (h j) c ++ replicate j d} : Language α) := by
  have e : Language.reverse
      ({u | ∃ j, 0 < j ∧ u = replicate (h j) c ++ replicate j d} : Language α) =
      ({v | ∃ i, 0 < i ∧ v = replicate i d ++ replicate (h i) c} : Language α) := by
    ext u
    change (∃ j, 0 < j ∧ u.reverse = _) ↔ ∃ j, 0 < j ∧ u = _
    refine exists_congr fun j => and_congr_right fun _ => ?_
    rw [← reverse_inj, reverse_reverse, reverse_append, reverse_replicate, reverse_replicate]
  exact IsRegular.reverse_iff.1 (e ▸ isRegular_setOf_replicate_of_eventually_eq d c H)

private theorem eventually_eq_of_tendsto {h : ℕ → ℕ} {m : ℕ}
    (H : Filter.Tendsto h Filter.atTop (nhds m)) : ∃ i₀, ∀ i, i₀ < i → h i = m := by
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 (Filter.tendsto_pure.1 (nhds_discrete ℕ ▸ H))
  exact ⟨i₀, fun i hi => hi₀ i hi.le⟩

variable {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ}

private theorem suffixes_eq {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)}
    (hmono : ShapeMapsMonotone N f g) {j : ℕ} (hN : ∀ x ∈ N 1, ![j, x 1] ∈ N 1)
    (hN' : ∀ i, 0 < i → ![j, i] ∈ N 1) (hpos : ∀ x ∈ N 1, 0 < x 1) :
    {v | ∃ x ∈ N 1, v = replicate (x 1) a ++ replicate (g 1 x) b} =
      {v | ∃ i, 0 < i ∧ v = replicate i a ++ replicate (g 1 ![j, i]) b} := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hz := hN x hx
    refine ⟨x 1, hpos x hx, ?_⟩
    rw [le_antisymm (hmono.2 _ hz x hx (by simp)) (hmono.2 x hx _ hz (by simp))]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, hN' i hi, by simp⟩

private theorem prefixes_eq {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)}
    (hmono : ShapeMapsMonotone N f g) {i : ℕ} (hN : ∀ x ∈ N 1, ![x 0, i] ∈ N 1)
    (hN' : ∀ j, 0 < j → ![j, i] ∈ N 1) (hpos : ∀ x ∈ N 1, 0 < x 0) :
    {u | ∃ x ∈ N 1, u = replicate (f 1 x) a ++ replicate (x 0) b} =
      {u | ∃ j, 0 < j ∧ u = replicate (f 1 ![j, i]) a ++ replicate j b} := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hz := hN x hx
    refine ⟨x 0, hpos x hx, ?_⟩
    rw [le_antisymm (hmono.1 _ hz x hx (by simp)) (hmono.1 x hx _ hz (by simp))]
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, hN' j hj, by simp⟩

/-- For type `II`, the code is not regular: the values `f₁(j, 1)` are unbounded, and distinct
values `v ≠ w` are distinguished by the suffix completing `a^v` to a word of `C`. -/
private theorem not_isRegular_of_tendsto (hab : a ≠ b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x) (h₃ : UniqueWords a b C f g)
    (hN : ∀ j, 0 < j → ![j, 1] ∈ blockShapes a b C 1)
    (htend : Filter.Tendsto (fun l => f 1 ![l, 1]) Filter.atTop Filter.atTop) :
    ¬ Language.IsRegular C := by
  have hR : (Set.range fun j : ℕ => f 1 ![j + 1, 1]).Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
    obtain ⟨l₀, H⟩ := Filter.eventually_atTop.1 (htend.eventually_gt_atTop B)
    exact absurd (hB ⟨l₀, rfl⟩) (not_le.2 (H (l₀ + 1) (by omega)))
  have := hR.to_subtype
  have hv : ∀ v : Set.range fun j : ℕ => f 1 ![j + 1, 1], f 1 ![v.property.choose + 1, 1] = v :=
    fun v => v.property.choose_spec
  refine IsRegular.not_of_distinguishing (fun v : Set.range fun j : ℕ => f 1 ![j + 1, 1] =>
      replicate v a)
    (fun v => replicate (v.property.choose + 1) b ++ replicate 1 a ++
      replicate (g 1 ![v.property.choose + 1, 1]) b) (fun v => ?_) (fun v w hvw hw => ?_)
  · have hw := h₃.mem_pair (hN (v.property.choose + 1) (by omega))
    rw [hv] at hw
    change _ ∈ (C : Set (List α))
    simpa only [altBlockWord, altBlocks_cons, altBlocks_nil, append_assoc, append_nil] using hw
  · have hj := hN (v.property.choose + 1) (by omega)
    replace hw : _ ∈ (C : Set (List α)) := hw
    have hw' : altBlockWord a b w [v.property.choose + 1, 1]
        (g 1 ![v.property.choose + 1, 1]) ∈ C := by
      simpa only [altBlockWord, altBlocks_cons, altBlocks_nil, append_assoc, append_nil]
        using hw
    have hpos : 0 < (w : ℕ) := by
      obtain ⟨j, hj⟩ := w.property
      exact hj ▸ (h₁ 1 _ (hN _ j.succ_pos)).1
    have e := (h₃.shape_four hab h₁ hpos (by omega) one_pos (h₁ 1 _ hj).2 hw').2.1
    rw [hv] at e
    exact hvw.ne' (Subtype.ext e)

/-- Theorem 11.10(2) for type `IF`: `C` is a finite language times a regular one. -/
private theorem isRegular_of_IF (hab : a ≠ b) (hC : C ⊆ twoOrFourBlocks a b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x) (h₃' : UniqueWords a b C f g)
    (hτ : NonExtendableType.IF.Holds (blockShapes a b C) f g)
    (hτ' : NonExtendableType.IF.MaximalHolds (blockShapes a b C) f g) : Language.IsRegular C := by
  obtain ⟨hmono, m, hN₁, -, htend⟩ := hτ'
  obtain ⟨hN₀, ⟨m', hm', hN₁', -⟩, -⟩ := hτ
  have hm : 1 < m := by
    have h11 : ![1, 1] ∈ blockShapes a b C 1 := hN₁' ▸ ⟨one_pos, hm', one_pos⟩
    rw [hN₁] at h11
    exact h11.2.1
  obtain ⟨e, -, -, -, -⟩ := prefixes_suffixes_spec hab hC h₁ h₃' hN₀ hmono
    (by rw [hN₁]; exact fun x hx y hy => ⟨hx.1, hx.2.1, hy.2.2⟩)
  rw [e]
  change Language.IsRegular ((_ : Language α) * (_ : Language α))
  refine IsRegular.mul (IsRegular.of_finite ?_) ?_
  · refine finite_prefixes_of_forall_lt hmono (m := m) (i := 1) ?_ ?_ <;> rw [hN₁]
    · exact fun x hx => hx.2.1
    · rintro _ x hx rfl
      exact ⟨hx.1, hx.2.1, one_pos⟩
  rw [suffixes_eq hmono (j := 1) (by rw [hN₁]; exact fun x hx => ⟨one_pos, hm, hx.2.2⟩)
    (fun i hi => by rw [hN₁]; exact ⟨one_pos, hm, hi⟩) (by rw [hN₁]; exact fun x hx => hx.2.2)]
  exact isRegular_setOf_replicate_of_eventually_eq a b
    (eventually_eq_of_tendsto (htend 1 one_pos hm)).choose_spec

/-- Theorem 11.10(2) for type `FI`: `C` is a regular language times a finite one. -/
private theorem isRegular_of_FI (hab : a ≠ b) (hC : C ⊆ twoOrFourBlocks a b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x) (h₃' : UniqueWords a b C f g)
    (hτ : NonExtendableType.FI.Holds (blockShapes a b C) f g)
    (hτ' : NonExtendableType.FI.MaximalHolds (blockShapes a b C) f g) : Language.IsRegular C := by
  obtain ⟨hmono, n, hN₁, -, htend⟩ := hτ'
  obtain ⟨hN₀, ⟨n', hn', hN₁', -⟩, -⟩ := hτ
  have hn : 1 < n := by
    have h11 : ![1, 1] ∈ blockShapes a b C 1 := hN₁' ▸ ⟨one_pos, one_pos, hn'⟩
    rw [hN₁] at h11
    exact h11.2.2
  obtain ⟨e, -, -, -, -⟩ := prefixes_suffixes_spec hab hC h₁ h₃' hN₀ hmono
    (by rw [hN₁]; exact fun x hx y hy => ⟨hx.1, hy.2.1, hy.2.2⟩)
  rw [e]
  change Language.IsRegular ((_ : Language α) * (_ : Language α))
  refine IsRegular.mul ?_ (IsRegular.of_finite ?_)
  · rw [prefixes_eq hmono (i := 1) (by rw [hN₁]; exact fun x hx => ⟨hx.1, one_pos, hn⟩)
      (fun j hj => by rw [hN₁]; exact ⟨hj, one_pos, hn⟩) (by rw [hN₁]; exact fun x hx => hx.1)]
    exact isRegular_setOf_replicate_of_eventually_eq' a b
      (eventually_eq_of_tendsto (htend 1 one_pos hn)).choose_spec
  · refine finite_suffixes_of_forall_lt hmono (n := n) (j := 1) ?_ ?_ <;> rw [hN₁]
    · exact fun x hx => hx.2.2
    · rintro _ x hx rfl
      exact ⟨one_pos, hx.2.1, hx.2.2⟩

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.10(2), p. 594]** Let
`C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` be a maximal solid code, with `f`, `g` as in Lemma 11.1 and of type `τ`.
Then `C` is regular if and only if `τ ≠ II`. The source assumes `X = {0, 1}`; the alphabet is
arbitrary here (over a larger alphabet no such `C` is maximal). The source refers to [55]; this
proof is original. -/
theorem isRegular_iff_of_maximal_isSolid (hab : a ≠ b) (hC : C ⊆ twoOrFourBlocks a b)
    (hmax : Maximal IsSolid C) (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₂ : SolidityCondition a b (blockShapes a b C) f g)
    (h₃ : ∀ k, ∀ x ∈ blockShapes a b C k, C ∩ posPowWrap a (altBlocks b a (ofFn x)) b =
      {altBlockWord a b (f k x) (ofFn x) (g k x)})
    {τ : NonExtendableType} (hτ : τ.Holds (blockShapes a b C) f g) :
    Language.IsRegular C ↔ τ ≠ .II := by
  have hτ' := NonExtendableType.maximalHolds_of_maximal hab hmax hC h₁ h₂ h₃ hτ
  have hfin := finite_iff_of_nonExtendableType_holds hab hC h₁ h₃ hτ
  have h₃' : UniqueWords a b C f g := h₃
  cases τ with
  | O => exact iff_of_true (IsRegular.of_finite (hfin.2 (Or.inl rfl))) (by simp)
  | FF => exact iff_of_true (IsRegular.of_finite (hfin.2 (Or.inr rfl))) (by simp)
  | II =>
    obtain ⟨-, hN₁, -⟩ := hτ
    refine iff_of_false (not_isRegular_of_tendsto hab h₁ h₃' (fun j hj => ?_)
      (hτ'.2.2.1 1 one_pos)) (by simp)
    rw [hN₁]
    exact ⟨hj, one_pos⟩
  | IF => exact iff_of_true (isRegular_of_IF hab hC h₁ h₃' hτ hτ') (by simp)
  | FI => exact iff_of_true (isRegular_of_FI hab hC h₁ h₃' hτ hτ') (by simp)

end Regular

section RegularFamily

/-- The shapes of `pairCode` outside `N₁` are empty. -/
private theorem blockShapes_pairCode_eq_empty (hab : a ≠ b)
    {R : ℕ → ℕ → Prop} {φ γ : ℕ → ℕ}
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i) {k : ℕ}
    (hk : k ≠ 1) : blockShapes a b (pairCode a b R φ γ) k = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx =>
    hk (eq_one_of_mem_blockShapes_pairCode hab hR hφ hγ hx)

private theorem blockShapes_pairCode_one (hab : a ≠ b)
    {R : ℕ → ℕ → Prop} {φ γ : ℕ → ℕ}
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i) :
    blockShapes a b (pairCode a b R φ γ) 1 = {x | R (x 0) (x 1)} :=
  Set.ext fun _ => mem_blockShapes_pairCode_one hab hR hφ hγ

/-- The type-`IF` code `{a b^j a^i b^m | 0 < j < m, 0 < i}`. -/
private theorem IF_pairCode (hab : a ≠ b) {m : ℕ} (hm : 1 < m) :
    let C := pairCode a b (fun j i => 0 < j ∧ j < m ∧ 0 < i) (fun _ => 1) (fun _ => m)
    NonExtendableType.IF.Holds (blockShapes a b C) (pairF fun _ => 1) (pairG fun _ => m) ∧
    NonExtendableType.IF.MaximalHolds (blockShapes a b C) (pairF fun _ => 1)
      (pairG fun _ => m) := by
  have hR : ∀ j i : ℕ, (0 < j ∧ j < m ∧ 0 < i) → 0 < j ∧ 0 < i := fun j i h => ⟨h.1, h.2.2⟩
  have hN₁ := blockShapes_pairCode_one (a := a) (b := b) hab hR (fun _ => one_pos)
    (fun _ => (by omega : 0 < m))
  have hN := fun k => blockShapes_pairCode_eq_empty (a := a) (b := b) (k := k) hab hR
    (fun _ => one_pos) (fun _ => (by omega : 0 < m))
  refine ⟨⟨hN 0 (by omega), ⟨m, hm, hN₁, ?_⟩, fun k hk => hN k (by omega)⟩,
    ⟨fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩, m, hN₁,
    fun x hx => ⟨⟨?_, fun l hl => ?_⟩, le_rfl⟩, fun _ _ _ => tendsto_const_nhds⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun i => i + 1)
      (fun i i' h => by simpa using h) fun i => ⟨![1, i + 1], ?_, rfl, rfl⟩
    rw [hN₁]
    exact ⟨one_pos, hm, i.succ_pos⟩
  · rw [hN₁] at hx ⊢
    exact ⟨⟨hx.1, hx.2.1, one_pos⟩, hx.2.1⟩
  · rw [hN₁] at hl
    exact hl.1.2.2

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.10(2), "Moreover", p. 594]** Over the
alphabet `{a, b}`, there are infinitely many infinite regular maximal solid codes in `a⁺b⁺a⁺b⁺`,
for example the codes `{a b^j a^i b^m | 0 < j < m, 0 < i}` of type `IF` for `m ≥ 2`. The source
refers to [55]; this proof is original. -/
theorem infinite_setOf_maximal_isSolid_infinite_isRegular (hab : a ≠ b)
    (hX : ∀ c : α, c = a ∨ c = b) :
    {C : Set (List α) | Maximal IsSolid C ∧ C.Infinite ∧ Language.IsRegular C ∧
      ∀ w ∈ C, ∃ m j i n, 0 < m ∧ 0 < j ∧ 0 < i ∧ 0 < n ∧
        w = altBlockWord a b m [j, i] n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun m => pairCode a b (fun j i => 0 < j ∧ j < m + 2 ∧ 0 < i) (fun _ => 1)
      (fun _ => m + 2)) (fun m m' e => ?_) fun m => ?_
  · obtain ⟨j, i, ⟨hj, -, hi⟩, e'⟩ :=
      (Set.ext_iff.1 e (altBlockWord a b 1 [1, 1] (m + 2))).1
        ⟨1, 1, ⟨one_pos, by omega, one_pos⟩, rfl⟩
    have := (altBlockWord_inj hab one_pos (by omega) one_pos (by dsimp only; omega) (by simp)
      (by simp [hj, hi]) ⟨1, rfl⟩ ⟨1, rfl⟩ e').2.2
    simp only at this
    omega
  have hR : ∀ j i : ℕ, (0 < j ∧ j < m + 2 ∧ 0 < i) → 0 < j ∧ 0 < i :=
    fun j i h => ⟨h.1, h.2.2⟩
  have hC := pairCode_subset (a := a) (b := b) hR (fun _ => one_pos)
    (fun _ => (by omega : 0 < m + 2))
  obtain ⟨hτ, hτ'⟩ := IF_pairCode (a := a) (b := b) hab (m := m + 2) (by omega)
  have h₁ := fun k x (_ : x ∈ blockShapes a b (pairCode a b
      (fun j i => 0 < j ∧ j < m + 2 ∧ 0 < i) (fun _ => 1) (fun _ => m + 2)) k) =>
    pairF_pos_pairG_pos (φ := fun _ => 1) (γ := fun _ => m + 2) (fun _ => one_pos)
      (fun _ => by omega) k x
  have h₃ := uniqueWords_pairCode (a := a) (b := b) hab hR (fun _ => one_pos)
    (fun _ => (by omega : 0 < m + 2))
  have hmax := maximal_isSolid_pairCode hab hX hR (fun _ => one_pos) (fun _ => by omega) hτ hτ'
  refine ⟨hmax, fun hfin => ?_, (isRegular_iff_of_maximal_isSolid hab hC hmax h₁
    (NonExtendableType.solidityCondition_of_maximalHolds hab hτ hτ') h₃ hτ).2 (by simp), ?_⟩
  · simpa using (finite_iff_of_nonExtendableType_holds hab hC h₁ h₃ hτ).1 hfin
  · rintro _ ⟨j, i, h, rfl⟩
    exact ⟨_, _, _, _, one_pos, h.1, h.2.2, by dsimp only; omega, rfl⟩

end RegularFamily

section ContextFree

private theorem isDyck_replicate_append_replicate (n : ℕ) :
    IsDyck (replicate n (DyckSymbol.opening ()) ++ replicate n (DyckSymbol.closing ())) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [replicate_succ, replicate_succ', cons_append, ← append_assoc]
    exact IsDyck.wrap () ih

private theorem count_opening_eq_of_isDyck {w : List (DyckSymbol Unit)} (hw : IsDyck w) :
    w.count (.opening ()) = w.count (.closing ()) := by
  induction hw with
  | nil => rfl
  | wrap_append _ _ _ ihu ihv =>
    simp only [count_cons, count_append, beq_iff_eq, reduceCtorEq, reduceIte, add_zero]
    omega

/-- The language `{c^n d^n | n ∈ ℕ}`. -/
private abbrev balancedPairs (c d : α) : Language α :=
  {w | ∃ n, w = replicate n c ++ replicate n d}

/-- The words `c^n d^n` form a context-free language. -/
private theorem isContextFree_balancedPairs (c d : α) :
    Language.IsContextFree (balancedPairs c d) := by
  let h : DyckSymbol Unit → α := fun | .opening _ => c | .closing _ => d
  have e : balancedPairs c d =
      Language.map h (dyckLanguage Unit ⊓
        ((show Language (DyckSymbol Unit) from {w | ∀ x ∈ w, x = .opening ()}) *
          (show Language (DyckSymbol Unit) from {w | ∀ x ∈ w, x = .closing ()}))) := by
    ext w
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨_, ⟨isDyck_replicate_append_replicate n, _, fun x hx => eq_of_mem_replicate hx,
        _, fun x hx => eq_of_mem_replicate hx, rfl⟩, by simp [h]⟩
    · rintro ⟨_, ⟨hv, u, hu, u', hu', rfl⟩, rfl⟩
      have hv' : IsDyck (u ++ u') := hv
      rw [eq_replicate_iff.2 ⟨rfl, hu⟩, eq_replicate_iff.2 ⟨rfl, hu'⟩] at hv' ⊢
      have hlen : u.length = u'.length := by
        simpa [count_replicate] using count_opening_eq_of_isDyck hv'
      exact ⟨u.length, by simp [h, hlen]⟩
  rw [e]
  exact IsContextFree.map h (IsContextFree.inf_isRegular (isContextFree_dyckLanguage Unit)
    (IsRegular.mul (IsRegular.setOf_forall_mem _) (IsRegular.setOf_forall_mem _)))

end ContextFree

section ContextFreeFamily

/-- The type-`II` code `{a^{j+c+1} b^j a^i b^{max(1, i-c)} | 0 < j, 0 < i}`. -/
private theorem II_pairCode (hab : a ≠ b) (c : ℕ) :
    let C := pairCode a b (fun j i => 0 < j ∧ 0 < i) (· + c + 1) (fun i => max 1 (i - c))
    NonExtendableType.II.Holds (blockShapes a b C) (pairF (· + c + 1))
      (pairG fun i => max 1 (i - c)) ∧
    NonExtendableType.II.MaximalHolds (blockShapes a b C) (pairF (· + c + 1))
      (pairG fun i => max 1 (i - c)) := by
  have hR : ∀ j i : ℕ, (0 < j ∧ 0 < i) → 0 < j ∧ 0 < i := fun _ _ h => h
  have hφ : ∀ j, 0 < j + c + 1 := fun _ => by omega
  have hγ : ∀ i, 0 < max 1 (i - c) := fun _ => by omega
  have hN₁ := blockShapes_pairCode_one (a := a) (b := b) hab hR hφ hγ
  have hN := fun k => blockShapes_pairCode_eq_empty (a := a) (b := b) (k := k) hab hR hφ hγ
  refine ⟨⟨hN 0 (by omega), hN₁, fun k hk => hN k (by omega)⟩,
    ⟨fun x _ y _ h => ?_, fun x _ y _ h => ?_⟩, fun x hx => ⟨?_, fun l hl => ?_⟩,
    fun i _ => Filter.tendsto_atTop_mono (fun l => ?_) Filter.tendsto_id,
    fun j _ => Filter.tendsto_atTop_mono (fun l => ?_) (Filter.tendsto_sub_atTop_nat c)⟩
  · change x 0 + c + 1 ≤ y 0 + c + 1
    omega
  · change max 1 (x 1 - c) ≤ max 1 (y 1 - c)
    omega
  · rw [hN₁] at hx ⊢
    exact ⟨⟨by change 0 < max 1 (x 1 - c); omega, hx.2⟩,
      by change x 1 < max 1 (x 1 - c) + c + 1; omega⟩
  · rw [hN₁] at hl
    obtain ⟨⟨hl0, -⟩, hlt⟩ := hl
    change 0 < l at hl0
    change x 1 < l + c + 1 at hlt
    change max 1 (x 1 - c) ≤ l
    omega
  · change l ≤ l + c + 1
    omega
  · change l - c ≤ max 1 (l - c)
    omega

/-- The type-`II` code of `II_pairCode` is context-free: it is the product of
`a^{c+2} {a^n b^n} b` and `{a^i b | 0 < i ≤ c} ∪ a^{c+1} {a^n b^n} b`. -/
private theorem isContextFree_II_pairCode (a b : α) (c : ℕ) :
    Language.IsContextFree
      (pairCode a b (fun j i => 0 < j ∧ 0 < i) (· + c + 1) (fun i => max 1 (i - c))) := by
  have AB := isContextFree_balancedPairs a b
  have hP : ({u | ∃ j, 0 < j ∧ u = replicate (j + c + 1) a ++ replicate j b} : Language α) =
      ({replicate (c + 2) a} : Language α) *
        balancedPairs a b * ({[b]} : Language α) := by
    ext u
    constructor
    · rintro ⟨_ | n, hj, rfl⟩
      · omega
      refine ⟨_, ⟨_, rfl, _, ⟨n, rfl⟩, rfl⟩, _, rfl, ?_⟩
      rw [show n + 1 + c + 1 = c + 2 + n by omega, replicate_add (c + 2) n a,
        replicate_succ' (a := b)]
      simp only [append_assoc]
    · rintro ⟨_, ⟨_, rfl, _, ⟨n, rfl⟩, rfl⟩, _, rfl, rfl⟩
      refine ⟨n + 1, n.succ_pos, ?_⟩
      rw [show n + 1 + c + 1 = c + 2 + n by omega, replicate_add (c + 2) n a,
        replicate_succ' (a := b)]
      simp only [append_assoc]
  have hS : ({v | ∃ i, 0 < i ∧ v = replicate i a ++ replicate (max 1 (i - c)) b} :
        Language α) =
      (show Language α from (fun i => replicate i a ++ [b]) '' Set.Ioc 0 c) +
        ({replicate (c + 1) a} : Language α) *
          balancedPairs a b * ({[b]} : Language α) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hic : i ≤ c
      · exact Or.inl ⟨i, ⟨hi, hic⟩, by rw [show max 1 (i - c) = 1 by omega]; rfl⟩
      obtain ⟨n, rfl⟩ : ∃ n, i = c + 1 + n := ⟨i - c - 1, by omega⟩
      refine Or.inr ⟨_, ⟨_, rfl, _, ⟨n, rfl⟩, rfl⟩, _, rfl, ?_⟩
      rw [show max 1 (c + 1 + n - c) = n + 1 by omega, replicate_succ' (a := b),
        replicate_add (c + 1) n a]
      simp only [append_assoc]
    · rintro (⟨i, ⟨hi, hic⟩, rfl⟩ | ⟨_, ⟨_, rfl, _, ⟨n, rfl⟩, rfl⟩, _, rfl, rfl⟩)
      · exact ⟨i, hi, by rw [show max 1 (i - c) = 1 by omega]; rfl⟩
      refine ⟨c + 1 + n, by omega, ?_⟩
      rw [show max 1 (c + 1 + n - c) = n + 1 by omega, replicate_succ' (a := b),
        replicate_add (c + 1) n a]
      simp only [append_assoc]
  have hC : pairCode a b (fun j i => 0 < j ∧ 0 < i) (· + c + 1) (fun i => max 1 (i - c)) =
      Set.image2 (· ++ ·)
        {u | ∃ j, 0 < j ∧ u = replicate (j + c + 1) a ++ replicate j b}
        {v | ∃ i, 0 < i ∧ v = replicate i a ++ replicate (max 1 (i - c)) b} := by
    ext w
    constructor
    · rintro ⟨j, i, ⟨hj, hi⟩, rfl⟩
      exact ⟨_, ⟨j, hj, rfl⟩, _, ⟨i, hi, rfl⟩, by
        simp only [altBlockWord, altBlocks_cons, altBlocks_nil, append_assoc, append_nil]⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, _, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨j, i, ⟨hj, hi⟩, by
        simp only [altBlockWord, altBlocks_cons, altBlocks_nil, append_assoc, append_nil]⟩
  rw [hC]
  change Language.IsContextFree ((_ : Language α) * (_ : Language α))
  refine IsContextFree.mul (hP ▸ IsContextFree.mul (IsContextFree.mul
    (Language.IsContextFree.of_finite (Set.finite_singleton _)) AB)
      (Language.IsContextFree.of_finite (Set.finite_singleton _))) (hS ▸ IsContextFree.add
    (Language.IsContextFree.of_finite ((Set.finite_Ioc 0 c).image _)) (IsContextFree.mul
      (IsContextFree.mul (Language.IsContextFree.of_finite (Set.finite_singleton _)) AB)
      (Language.IsContextFree.of_finite (Set.finite_singleton _))))

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.10(3), "Moreover", p. 594]** Over the
alphabet `{a, b}`, there are infinitely many context-free, non-regular maximal solid codes in
`a⁺b⁺a⁺b⁺`, for example the codes `{a^{j+c+1} b^j a^i b^{max(1, i-c)} | 0 < j, 0 < i}` of type
`II` for `c ∈ ℕ`. The source refers to [55]; this proof is original. -/
theorem infinite_setOf_maximal_isSolid_isContextFree_not_isRegular (hab : a ≠ b)
    (hX : ∀ c : α, c = a ∨ c = b) :
    {C : Set (List α) | Maximal IsSolid C ∧ Language.IsContextFree C ∧ ¬ Language.IsRegular C ∧
      ∀ w ∈ C, ∃ m j i n, 0 < m ∧ 0 < j ∧ 0 < i ∧ 0 < n ∧
        w = altBlockWord a b m [j, i] n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun c => pairCode a b (fun j i => 0 < j ∧ 0 < i) (· + c + 1) (fun i => max 1 (i - c)))
    (fun c c' e => ?_) fun c => ?_
  · obtain ⟨j, i, ⟨hj, hi⟩, e'⟩ :=
      (Set.ext_iff.1 e (altBlockWord a b (1 + c + 1) [1, 1] (max 1 (1 - c)))).1
        ⟨1, 1, ⟨one_pos, one_pos⟩, rfl⟩
    have := altBlockWord_inj hab (by omega) (by omega) (by dsimp only; omega)
      (by dsimp only; omega) (by simp) (by simp [hj, hi]) ⟨1, rfl⟩ ⟨1, rfl⟩ e'
    simp only [cons.injEq, and_true] at this
    omega
  have hR : ∀ j i : ℕ, (0 < j ∧ 0 < i) → 0 < j ∧ 0 < i := fun _ _ h => h
  have hφ : ∀ j, 0 < j + c + 1 := fun _ => by omega
  have hγ : ∀ i, 0 < max 1 (i - c) := fun _ => by omega
  have hC := pairCode_subset (a := a) (b := b) hR hφ hγ
  obtain ⟨hτ, hτ'⟩ := II_pairCode (a := a) (b := b) hab c
  have hmax := maximal_isSolid_pairCode hab hX hR hφ hγ hτ hτ'
  refine ⟨hmax, isContextFree_II_pairCode a b c, fun hreg => ?_, ?_⟩
  · exact (isRegular_iff_of_maximal_isSolid hab hC hmax
      (fun k x _ => pairF_pos_pairG_pos hφ hγ k x)
      (NonExtendableType.solidityCondition_of_maximalHolds hab hτ hτ')
      (uniqueWords_pairCode hab hR hφ hγ) hτ).1 hreg rfl
  · rintro _ ⟨j, i, h, rfl⟩
    exact ⟨_, _, _, _, hφ j, h.1, h.2, hγ i, rfl⟩

end ContextFreeFamily

/-- Non-vacuity of `infinite_setOf_maximal_isSolid_infinite_isRegular`: its hypotheses hold for
the alphabet `Bool`. -/
private example := infinite_setOf_maximal_isSolid_infinite_isRegular Bool.false_ne_true
  (fun c => by cases c <;> simp)

/-- Non-vacuity of `infinite_setOf_maximal_isSolid_isContextFree_not_isRegular`: its hypotheses
hold for the alphabet `Bool`. -/
private example :=
  infinite_setOf_maximal_isSolid_isContextFree_not_isRegular Bool.false_ne_true
    (fun c => by cases c <;> simp)

end Cslib.Language
