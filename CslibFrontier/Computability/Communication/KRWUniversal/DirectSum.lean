/-
Copyright (c) 2026 Nissan Hajaj, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KRWUniversal.Compose
public import CslibFrontier.Computability.Communication.KhrapchenkoTiling
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.KRWCommon
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith

/-!
# Direct Sum of Independent Universal Relations

Formalizes the `k`-fold direct sum `U_{m₁} × ⋯ × U_{mₖ}` of independent universal relations
(`DirectSumUniversalRel ns`) [Meir2017, Kozachinskiy2017]: Alice and Bob hold `k`-tuples of
bitstrings `u, v` differing in **every** coordinate (`DirectSumAllNe u v`) and must output a
differing bit index at **every** coordinate (`DirectSumAnswer u v out`).

Using the explicit `ℚ`-inverse `⊗_r ((2 ^ m_r - 1)⁻¹ • J - I)` of `⊗_r (J - I)`, we prove the
unconditional rectangle-tiling lower bound `2 ^ (ns.sum - ns.length) ≤ P.size`, the communication
depth lower bound `ns.sum - ns.length ≤ CC(DirectSumUniversalRel ns)`, and the matching
constructive sequential upper bound.

## Main definitions

* `Cslib.Communication.DirectSumInput`, `Cslib.Communication.DirectSumAllNe`,
  `Cslib.Communication.DirectSumAnswer`, `Cslib.Communication.DirectSumUniversalRel`:
  `k`-fold direct sum `U_{m₁} × ⋯ × U_{mₖ}` of independent universal relations.

## Main results

* `Cslib.Communication.two_pow_sum_sub_length_le_size_directSumUniversalRel`,
  `Cslib.Communication.sum_sub_length_le_ecomplexity_directSumUniversalRel`,
  `Cslib.Communication.ecomplexity_directSumUniversalRel_le`: unconditional direct-sum lower
  bounds (`∑ (m_r - 1) ≤ CC(U_{m₁} × ⋯ × U_{mₖ})`) and matching constructive upper bounds
  [Meir2017, Kozachinskiy2017].

## References

* [O. Meir, *The Direct Sum of Universal Relations*][Meir2017]
* [A. Kozachinskiy, *Comment on Meir's Paper "The Direct Sum of Universal
  Relations"*][Kozachinskiy2017]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString

section DirectSumUniversalLowerBound

/-- Input tuple of independent bitstrings for the `k`-fold direct sum of universal relations
`U_{m₁} × ⋯ × U_{mₖ}` [Meir2017, Kozachinskiy2017]. -/
@[expose] def DirectSumInput : List ℕ → Type
  | [] => Unit
  | m :: ms => BitString m × DirectSumInput ms

/-- Promise predicate for `DirectSumUniversalRel`: Alice's and Bob's bitstrings differ in every
coordinate of `ns`. -/
def DirectSumAllNe : ∀ {ns : List ℕ}, DirectSumInput ns → DirectSumInput ns → Prop
  | [], (), () => True
  | _ :: _, (x, xs), (y, ys) => x ≠ y ∧ DirectSumAllNe xs ys

@[simp] theorem directSumAllNe_nil {u v : DirectSumInput []} :
    DirectSumAllNe (ns := []) u v :=
  trivial

@[simp] theorem directSumAllNe_cons {m : ℕ} {ms : List ℕ}
    {u v : DirectSumInput (m :: ms)} :
    DirectSumAllNe (ns := m :: ms) u v ↔ u.1 ≠ v.1 ∧ DirectSumAllNe u.2 v.2 :=
  Iff.rfl

/-- Output predicate for `DirectSumUniversalRel`: `out` exhibits a differing bit index at every
coordinate of `ns`. -/
def DirectSumAnswer : ∀ {ns : List ℕ},
    DirectSumInput ns → DirectSumInput ns → KRWIterOutput ns → Prop
  | [], (), (), .nil => True
  | _ :: _, (x, xs), (y, ys), .cons i rest => DiffersAt x y i ∧ DirectSumAnswer xs ys rest

@[simp] theorem directSumAnswer_nil {u v : DirectSumInput []} :
    DirectSumAnswer (ns := []) u v .nil :=
  trivial

@[simp] theorem directSumAnswer_cons {m : ℕ} {ms : List ℕ}
    {u v : DirectSumInput (m :: ms)} {i : Fin m} {rest : KRWIterOutput ms} :
    DirectSumAnswer (ns := m :: ms) u v (.cons i rest) ↔
      DiffersAt u.1 v.1 i ∧ DirectSumAnswer u.2 v.2 rest :=
  Iff.rfl

/-- **`k`-fold direct sum of independent universal relations** `U_{m₁} × ⋯ × U_{mₖ}`
[Meir2017, Kozachinskiy2017]: given component-wise distinct bitstring tuples `u, v`, players must
output a differing index at every level. -/
def DirectSumUniversalRel (ns : List ℕ)
    (u v : DirectSumInput ns) (out : KRWIterOutput ns) : Prop :=
  DirectSumAllNe u v → DirectSumAnswer u v out

@[simp] theorem directSumUniversalRel_iff {ns : List ℕ}
    {u v : DirectSumInput ns} {out : KRWIterOutput ns} :
    DirectSumUniversalRel ns u v out ↔ (DirectSumAllNe u v → DirectSumAnswer u v out) :=
  Iff.rfl

private instance instFintypeDirectSumInput : ∀ ns : List ℕ, Fintype (DirectSumInput ns)
  | [] => inferInstanceAs (Fintype Unit)
  | m :: ms =>
    letI := instFintypeDirectSumInput ms
    inferInstanceAs (Fintype (BitString m × DirectSumInput ms))

private instance instDecidableEqDirectSumInput : ∀ ns : List ℕ, DecidableEq (DirectSumInput ns)
  | [] => inferInstanceAs (DecidableEq Unit)
  | m :: ms =>
    letI := instDecidableEqDirectSumInput ms
    inferInstanceAs (DecidableEq (BitString m × DirectSumInput ms))

private theorem card_directSumInput : ∀ ns : List ℕ, Fintype.card (DirectSumInput ns) = 2 ^ ns.sum
  | [] => by
    change Fintype.card Unit = 1
    exact Fintype.card_unique
  | m :: ms => by
    change Fintype.card (BitString m × DirectSumInput ms) = 2 ^ (m + ms.sum)
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      card_directSumInput ms, pow_add]

private instance instDecidableDirectSumAllNe :
    ∀ {ns : List ℕ} (u v : DirectSumInput ns), Decidable (DirectSumAllNe u v)
  | [], (), () => isTrue trivial
  | _ :: _, (x, xs), (y, ys) =>
    letI := instDecidableDirectSumAllNe xs ys
    inferInstanceAs (Decidable (x ≠ y ∧ DirectSumAllNe xs ys))

private def evalAt : ∀ {ns : List ℕ}, DirectSumInput ns → KRWIterOutput ns → BitString ns.length
  | [], (), .nil => Fin.elim0
  | _ :: _, (x, xs), .cons i rest => Fin.cons (x i) (evalAt xs rest)

private theorem directSumAnswer_iff :
    ∀ {ns : List ℕ} (u v : DirectSumInput ns) (out : KRWIterOutput ns),
      DirectSumAnswer u v out ↔ evalAt v out = fun k => !(evalAt u out k)
  | [], (), (), .nil => ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => trivial⟩
  | _ :: _, (x, xs), (y, ys), .cons i rest => by
    change (DiffersAt x y i ∧ DirectSumAnswer xs ys rest) ↔
      Fin.cons (α := fun _ => Bool) (y i) (evalAt ys rest) =
        fun k => !(Fin.cons (α := fun _ => Bool) (x i) (evalAt xs rest) k)
    have hnot : (fun k => !(Fin.cons (α := fun _ => Bool) (x i) (evalAt xs rest) k)) =
        Fin.cons (α := fun _ => Bool) (!x i) (fun k => !(evalAt xs rest k)) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [hnot, funext_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_zero,
      differsAt_iff, directSumAnswer_iff xs ys rest, funext_iff]
    simp only [Fin.cons_succ]
    constructor
    · rintro ⟨hxy, hrest⟩
      exact ⟨by cases hx : x i <;> cases hy : y i <;> simp_all, hrest⟩
    · rintro ⟨hxy, hrest⟩
      exact ⟨by cases hx : x i <;> cases hy : y i <;> simp_all, hrest⟩

private theorem directSumAllNe_of_directSumAnswer :
    ∀ {ns : List ℕ} {u v : DirectSumInput ns} {out : KRWIterOutput ns},
      DirectSumAnswer u v out → DirectSumAllNe u v
  | [], (), (), .nil, _ => trivial
  | _ :: _, (_, _), (_, _), .cons i _, hout =>
    ⟨fun h => hout.1 (congrFun h i), directSumAllNe_of_directSumAnswer hout.2⟩

/-- Kronecker product `⊗_r (J_{2^{m_r}} - I_{2^{m_r}})` over `ℚ`. -/
private def allNeMatrix : (ns : List ℕ) → Matrix (DirectSumInput ns) (DirectSumInput ns) ℚ
  | [] => Matrix.of fun _ _ => 1
  | _ :: ms => Matrix.of fun u v =>
    (if u.1 ≠ v.1 then (1 : ℚ) else 0) * allNeMatrix ms u.2 v.2

private theorem allNeMatrix_apply :
    ∀ (ns : List ℕ) (u v : DirectSumInput ns),
      allNeMatrix ns u v = if DirectSumAllNe u v then (1 : ℚ) else 0
  | [], (), () => rfl
  | _ :: ms, (x, xs), (y, ys) => by
    change (if x ≠ y then (1 : ℚ) else 0) * allNeMatrix ms xs ys =
      if x ≠ y ∧ DirectSumAllNe xs ys then (1 : ℚ) else 0
    rw [allNeMatrix_apply ms xs ys]
    by_cases h1 : x ≠ y <;> by_cases h2 : DirectSumAllNe xs ys <;> simp [h1, h2]

/-- Explicit Kronecker inverse `⊗_r ((2 ^ m_r - 1)⁻¹ • J - I)` over `ℚ`. -/
private noncomputable def allNeInv :
    (ns : List ℕ) → Matrix (DirectSumInput ns) (DirectSumInput ns) ℚ
  | [] => Matrix.of fun _ _ => 1
  | m :: ms => Matrix.of fun u v =>
    (((2 : ℚ) ^ m - 1)⁻¹ - if u.1 = v.1 then 1 else 0) * allNeInv ms u.2 v.2

private theorem allNeMatrix_mul_allNeInv :
    ∀ (ns : List ℕ), (∀ m ∈ ns, 1 ≤ m) → allNeMatrix ns * allNeInv ns = 1
  | [], _ => by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases u with ⟨⟩
    rcases v with ⟨⟩
    change ∑ _ : Unit, (1 : ℚ) * 1 = 1
    simp
  | m :: ms, hpos => by
    have hm : 1 ≤ m := hpos m (by simp)
    have hms : ∀ k ∈ ms, 1 ≤ k := fun k hk => hpos k (by simp [hk])
    have ih := allNeMatrix_mul_allNeInv ms hms
    have hden_ne : ((2 : ℚ) ^ m - 1) ≠ 0 := by
      have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ m := by
        have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
        exact_mod_cast this
      linarith
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases u with ⟨x, xs⟩
    rcases v with ⟨y, ys⟩
    have hsplit :
        ∑ p : DirectSumInput (m :: ms),
            allNeMatrix (m :: ms) (x, xs) p * allNeInv (m :: ms) p (y, ys) =
          (∑ z : BitString m,
            (if x ≠ z then (1 : ℚ) else 0) * (((2 : ℚ) ^ m - 1)⁻¹ - if z = y then 1 else 0)) *
          (∑ zs : DirectSumInput ms, allNeMatrix ms xs zs * allNeInv ms zs ys) := by
      change ∑ p : BitString m × DirectSumInput ms,
          ((if x ≠ p.1 then (1 : ℚ) else 0) * allNeMatrix ms xs p.2) *
          ((((2 : ℚ) ^ m - 1)⁻¹ - if p.1 = y then 1 else 0) * allNeInv ms p.2 ys) = _
      sum_ring [Fintype.sum_prod_type]
    rw [hsplit]
    have h1 :
        ∑ z : BitString m,
          (if x ≠ z then (1 : ℚ) else 0) * (((2 : ℚ) ^ m - 1)⁻¹ - if z = y then 1 else 0) =
          if x = y then 1 else 0 := by
      have hsub :
          ∑ z : BitString m,
            (if x ≠ z then (1 : ℚ) else 0) * (((2 : ℚ) ^ m - 1)⁻¹ - if z = y then 1 else 0) =
            (∑ z : BitString m, (if x ≠ z then (1 : ℚ) else 0)) * ((2 : ℚ) ^ m - 1)⁻¹ -
              ∑ z : BitString m,
                (if x ≠ z then (1 : ℚ) else 0) * (if z = y then (1 : ℚ) else 0) := by
        sum_ring [mul_sub]
      have hcnt : ∑ z : BitString m, (if x ≠ z then (1 : ℚ) else 0) = (2 : ℚ) ^ m - 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have hones : ∑ z ∈ Finset.univ.erase x, (if x ≠ z then (1 : ℚ) else 0) =
            ∑ _ ∈ Finset.univ.erase x, (1 : ℚ) :=
          Finset.sum_congr rfl fun z hz => by simp [(Finset.ne_of_mem_erase hz).symm]
        rw [hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Nat.cast_sub (Nat.one_le_two_pow)]
        push_cast
        rfl
      have hdiag : ∑ z : BitString m,
          (if x ≠ z then (1 : ℚ) else 0) * (if z = y then (1 : ℚ) else 0) =
          if x ≠ y then 1 else 0 := by
        rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hzy
          simp [hzy]
        · intro hy
          exact absurd (Finset.mem_univ y) hy
      rw [hsub, hcnt, mul_inv_cancel₀ hden_ne, hdiag]
      by_cases hxy : x = y <;> simp [hxy]
    have h2 : ∑ zs : DirectSumInput ms, allNeMatrix ms xs zs * allNeInv ms zs ys =
        if xs = ys then 1 else 0 := by
      have hmul := congrFun (congrFun ih xs) ys
      simpa only [Matrix.mul_apply, Matrix.one_apply] using hmul
    rw [h1, h2]
    change (if x = y then (1 : ℚ) else 0) * (if xs = ys then (1 : ℚ) else 0) =
      if (x, xs) = (y, ys) then (1 : ℚ) else 0
    by_cases hxy : x = y <;> by_cases hxs : xs = ys <;> simp [hxy, hxs]

private theorem rank_allNeMatrix {ns : List ℕ} (hpos : ∀ m ∈ ns, 1 ≤ m) :
    (allNeMatrix ns).rank = 2 ^ ns.sum := by
  have hge : Fintype.card (DirectSumInput ns) ≤ (allNeMatrix ns).rank := by
    calc Fintype.card (DirectSumInput ns)
        = (1 : Matrix (DirectSumInput ns) (DirectSumInput ns) ℚ).rank := Matrix.rank_one.symm
      _ = (allNeMatrix ns * allNeInv ns).rank := by rw [allNeMatrix_mul_allNeInv ns hpos]
      _ ≤ (allNeMatrix ns).rank := Matrix.rank_mul_le_left _ _
  have hle : (allNeMatrix ns).rank ≤ Fintype.card (DirectSumInput ns) :=
    Matrix.rank_le_card_height _
  exact (le_antisymm hle hge).trans (card_directSumInput ns)

private def directSumInput_default : (ns : List ℕ) → DirectSumInput ns
  | [] => ()
  | _ :: ms => (fun _ => false, directSumInput_default ms)

private theorem isEmpty_krwIterOutput_of_zero_mem :
    ∀ {ns : List ℕ}, 0 ∈ ns → IsEmpty (KRWIterOutput ns)
  | [], h => absurd h List.not_mem_nil
  | m :: ms, h => by
    rcases List.mem_cons.mp h with rfl | hms
    · exact ⟨fun out => by cases out with | cons i _ => exact Fin.elim0 i⟩
    · have hms' := isEmpty_krwIterOutput_of_zero_mem hms
      exact ⟨fun out => by cases out with | cons _ rest => exact hms'.false rest⟩

/-- **Unconditional Direct-Sum Rectangle-Tiling Lower Bound** [Meir2017, Kozachinskiy2017]:
every rectangle partition solving the `k`-fold direct sum `DirectSumUniversalRel ns`
(`U_{m₁} × ⋯ × U_{mₖ}`) has at least `2 ^ (ns.sum - ns.length)` pieces. -/
theorem two_pow_sum_sub_length_le_size_directSumUniversalRel {ns : List ℕ}
    (P : RectanglePartition (DirectSumInput ns) (DirectSumInput ns) (KRWIterOutput ns))
    (hP : P.Solves (DirectSumUniversalRel ns) Set.univ Set.univ) :
    2 ^ (ns.sum - ns.length) ≤ P.size := by
  classical
  by_cases hpos : ∀ m ∈ ns, 1 ≤ m
  · have hP' := RectanglePartition.solves_iff.mp hP
    let U (r : Fin P.size) : Matrix (DirectSumInput ns) (BitString ns.length) ℚ :=
      Matrix.of fun u b =>
        if u ∈ P.alice r ∧ evalAt u (P.output r) = b then 1 else 0
    let V (r : Fin P.size) : Matrix (BitString ns.length) (DirectSumInput ns) ℚ :=
      Matrix.of fun b v =>
        if v ∈ P.bob r ∧ evalAt v (P.output r) = fun k => !b k then 1 else 0
    have hdecomp : allNeMatrix ns = ∑ r : Fin P.size, U r * V r := by
      ext u v
      rw [allNeMatrix_apply, Matrix.sum_apply]
      obtain ⟨r₀, hr₀, huniq⟩ := P.partition u v
      rw [Finset.sum_eq_single r₀]
      · simp only [U, V, Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single (evalAt u (P.output r₀))]
        · have hiff : DirectSumAllNe u v ↔
              evalAt v (P.output r₀) = fun k => !(evalAt u (P.output r₀) k) := by
            rw [← directSumAnswer_iff u v (P.output r₀)]
            exact ⟨fun hall =>
              hP' r₀ u (Set.mem_univ _) v (Set.mem_univ _) hr₀.1 hr₀.2 hall,
              directSumAllNe_of_directSumAnswer⟩
          simp only [hr₀.1, hr₀.2, true_and, ↓reduceIte, one_mul, hiff]
        · intro b _ hb
          have hne : evalAt u (P.output r₀) ≠ b := hb.symm
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · intro r _ hne
        simp only [U, V, Matrix.mul_apply, Matrix.of_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnot : ¬ (u ∈ P.alice r ∧ v ∈ P.bob r) := fun h => hne (huniq r h)
        by_cases hA : u ∈ P.alice r
        · have hB : v ∉ P.bob r := fun hB => hnot ⟨hA, hB⟩
          simp [hB]
        · simp [hA]
      · intro hnot
        exact absurd (Finset.mem_univ r₀) hnot
    have hrank : 2 ^ ns.sum ≤ P.size * 2 ^ ns.length := by
      calc 2 ^ ns.sum
          = (allNeMatrix ns).rank := (rank_allNeMatrix hpos).symm
        _ = (∑ r : Fin P.size, U r * V r).rank := by rw [hdecomp]
        _ ≤ ∑ r : Fin P.size, (U r * V r).rank :=
            Finset.le_sum_of_subadditive
              (Matrix.rank (R := ℚ) (m := DirectSumInput ns) (n := DirectSumInput ns))
              Matrix.rank_zero.le Cslib.ForMathlib.Matrix.rank_add_le Finset.univ fun r => U r * V r
        _ ≤ ∑ _ : Fin P.size, 2 ^ ns.length := Finset.sum_le_sum fun r _ => by
            calc (U r * V r).rank ≤ (U r).rank := Matrix.rank_mul_le_left _ _
              _ ≤ Fintype.card (BitString ns.length) := Matrix.rank_le_card_width _
              _ = 2 ^ ns.length := BitString.card
        _ = P.size * 2 ^ ns.length := by simp
    have hlen : ns.length ≤ ns.sum := by
      clear P hP hP' U V hdecomp hrank
      induction ns with
      | nil => simp
      | cons m ms ih =>
        have hm : 1 ≤ m := hpos m (by simp)
        have hms : ms.length ≤ ms.sum := ih fun k hk => hpos k (by simp [hk])
        simp only [List.length_cons, List.sum_cons]
        omega
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := ns.length) (by omega : 0 < 2))
    calc 2 ^ (ns.sum - ns.length) * 2 ^ ns.length
        = 2 ^ (ns.sum - ns.length + ns.length) := (pow_add 2 _ _).symm
      _ = 2 ^ ns.sum := by rw [Nat.sub_add_cancel hlen]
      _ ≤ P.size * 2 ^ ns.length := hrank
  · push Not at hpos
    obtain ⟨m, hm, hm0⟩ := hpos
    obtain ⟨r₀, _, _⟩ := P.partition (directSumInput_default ns) (directSumInput_default ns)
    have hempty := isEmpty_krwIterOutput_of_zero_mem (Nat.lt_one_iff.mp hm0 ▸ hm)
    exact (hempty.false (P.output r₀)).elim

/-- **Unconditional `k`-Fold Direct-Sum Lower Bound for Universal Relations**
[Meir2017, Kozachinskiy2017]: for any list `ns` of widths,
`ns.sum - ns.length ≤ CC(DirectSumUniversalRel ns)`. -/
theorem sum_sub_length_le_ecomplexity_directSumUniversalRel {ns : List ℕ} :
    ((ns.sum - ns.length : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (DirectSumUniversalRel ns) Set.univ Set.univ := by
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => Nat.cast_le.mpr ?_
  have hsz := two_pow_sum_sub_length_le_size_directSumUniversalRel
    p.toRectanglePartition hp.toRectanglePartition
  have hle : 2 ^ (ns.sum - ns.length) ≤ 2 ^ p.depth :=
    hsz.trans (by simpa only [Protocol.toRectanglePartition] using p.leafCount_le_two_pow_depth)
  exact (Nat.pow_le_pow_iff_right (by omega)).mp hle

private def directSumUpperProtocol :
    (ns : List ℕ) → (∀ m ∈ ns, 1 ≤ m) →
      Protocol (DirectSumInput ns) (DirectSumInput ns) (KRWIterOutput ns)
  | [], _ => Protocol.output .nil
  | m :: ms, hpos =>
    let pHead : Protocol (DirectSumInput (m :: ms)) (DirectSumInput (m :: ms)) (Fin m) :=
      (universalRelUpperProtocol m (hpos m (by simp))).comap Prod.fst Prod.fst
    let pTail : Protocol (DirectSumInput (m :: ms)) (DirectSumInput (m :: ms)) (KRWIterOutput ms) :=
      (directSumUpperProtocol ms fun k hk => hpos k (by simp [hk])).comap Prod.snd Prod.snd
    pHead.bind fun i => pTail.map (KRWIterOutput.cons i)

private theorem solves_directSumUpperProtocol :
    ∀ (ns : List ℕ) (hpos : ∀ m ∈ ns, 1 ≤ m),
      (directSumUpperProtocol ns hpos).Solves (DirectSumUniversalRel ns) Set.univ Set.univ
  | [], _ => fun u _ v _ _ => by
    cases u
    cases v
    trivial
  | m :: ms, hpos => by
    intro u _ v _ ⟨hxy, hrest⟩
    rcases u with ⟨x, xs⟩
    rcases v with ⟨y, ys⟩
    let pHead : Protocol (BitString m × DirectSumInput ms) (BitString m × DirectSumInput ms)
        (Fin m) :=
      (universalRelUpperProtocol m (hpos m (by simp))).comap Prod.fst Prod.fst
    let pTail : Protocol (BitString m × DirectSumInput ms) (BitString m × DirectSumInput ms)
        (KRWIterOutput ms) :=
      (directSumUpperProtocol ms fun k hk => hpos k (by simp [hk])).comap Prod.snd Prod.snd
    change DirectSumAnswer (ns := m :: ms) (x, xs) (y, ys)
      ((pHead.bind fun i => pTail.map (KRWIterOutput.cons i)).run (x, xs) (y, ys))
    rw [Protocol.run_bind, Protocol.run_map]
    dsimp only [pHead, pTail]
    rw [Protocol.run_comap, Protocol.run_comap]
    refine ⟨?_, ?_⟩
    · exact (universalRel_iff.mp (solves_universalRelUpperProtocol (hpos m (by simp))
        x (Set.mem_univ _) y (Set.mem_univ _))) hxy
    · exact solves_directSumUpperProtocol ms (fun k hk => hpos k (by simp [hk]))
        xs (Set.mem_univ _) ys (Set.mem_univ _) hrest

private theorem depth_directSumUpperProtocol_le :
    ∀ (ns : List ℕ) (hpos : ∀ m ∈ ns, 1 ≤ m),
      (directSumUpperProtocol ns hpos).depth ≤ (ns.map fun n => n - 1 + Nat.clog 2 n).sum
  | [], _ => by simp [directSumUpperProtocol]
  | m :: ms, hpos =>
    (depth_bind_comap_map_le (universalRelUpperProtocol m (hpos m (by simp))) Prod.fst Prod.fst
      (directSumUpperProtocol ms fun k hk => hpos k (by simp [hk]))
      (fun _ => Prod.snd) (fun _ => Prod.snd) KRWIterOutput.cons).trans <|
      Nat.add_le_add (depth_universalRelUpperProtocol_le (hpos m (by simp)))
        (depth_directSumUpperProtocol_le ms fun k hk => hpos k (by simp [hk]))

/-- Matching constructive depth upper bound for `DirectSumUniversalRel ns`. -/
theorem ecomplexity_directSumUniversalRel_le {ns : List ℕ} (hpos : ∀ m ∈ ns, 1 ≤ m) :
    Protocol.ecomplexity (DirectSumUniversalRel ns) Set.univ Set.univ ≤
      (((ns.map fun n : ℕ => n - 1 + Nat.clog 2 n).sum : ℕ) : ℕ∞) :=
  (Protocol.ecomplexity_le_depth (solves_directSumUpperProtocol ns hpos)).trans
    (Nat.cast_le.mpr (depth_directSumUpperProtocol_le ns hpos))

end DirectSumUniversalLowerBound

end Cslib.Communication
