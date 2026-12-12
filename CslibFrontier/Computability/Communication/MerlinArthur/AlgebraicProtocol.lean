/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Disjointness
public import CslibFrontier.Computability.Communication.MerlinArthur.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring

/-!
# Aaronson–Wigderson `O(√n log n)` algebraic `MA₁` communication protocols

This module constructs Aaronson and Wigderson's algebraic perfect-completeness Merlin–Arthur
protocols (`MA₁`) over prime fields `ZMod p` [Aaronson and Wigderson][AaronsonWigderson2009],
isolating the `Polynomial`, `ZMod`, Reed–Solomon agreement, and Bertrand-postulate machinery.

Packing `n ≤ a * b` bits into an `a × b` grid, the degree-`(2a - 2)` polynomial
`H(t) = ∑_{j < b} P_j(t) Q_j(t)` over `ZMod p` (`p > max (n + 1) (6a)`) has middle coefficient
equal to the exact integer overlap `#{k | x k = true ∧ y k = true} < p`. Checking `H(r)` at a
uniform public `r : ZMod p` gives parametric tradeoffs and balanced `O(√n log n)` `MA₁` upper
bounds for both Set Disjointness and Inner Product modulo 2.

## Main definitions

* `Cslib.Communication.innerCount`: exact integer overlap count
  `#{k : Fin n | x k = true ∧ y k = true}`.

## Main results

* `Cslib.Communication.exists_awInnerCountMA_tradeoff`: Aaronson–Wigderson parametric `MA₁`
  tradeoff for any predicate of `innerCount x y`.
* `Cslib.Communication.ecomplexityOneSided_innerCount_le`: balanced `O(√n log n)` `MA₁` upper
  bound for any predicate of `innerCount x y`.

## References

* [S. Aaronson and A. Wigderson, *Algebrization: A New Barrier in Complexity Theory*]
  [AaronsonWigderson2009]
-/

public section

namespace Cslib.Communication

open Finset Probability Polynomial

section AaronsonWigdersonUpper

/-- Exact integer overlap count `#{k : Fin n | x k = true ∧ y k = true}`. -/
@[expose] def innerCount {n : ℕ} (x y : BitString n) : ℕ :=
  #{k : Fin n | x k = true ∧ y k = true}

/-- `disjointness x y` holds iff the integer overlap count `innerCount x y` vanishes. -/
theorem disjointness_eq_decide_innerCount {n : ℕ} (x y : BitString n) :
    disjointness x y = decide (innerCount x y = 0) := by
  unfold disjointness innerCount
  refine decide_eq_decide.mpr ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h k _
    cases hx : x k <;> cases hy : y k <;> simp_all
  · intro h k
    have hk := h (mem_univ k)
    cases hx : x k <;> cases hy : y k <;> simp_all

/-- Mod-2 inner product `x ⬝ᵥ y` equals the parity of `innerCount x y`. -/
theorem dotProduct_eq_decide_innerCount :
    ∀ {n : ℕ} (x y : BitString n), x ⬝ᵥ y = decide (innerCount x y % 2 = 1)
  | 0, _, _ => rfl
  | n + 1, x, y => by
      have ih := dotProduct_eq_decide_innerCount (Fin.tail x) (Fin.tail y)
      have hdot : x ⬝ᵥ y = ((x 0 && y 0) ^^ (Fin.tail x ⬝ᵥ Fin.tail y)) := by
        change ∑ i : Fin (n + 1), x i * y i = _
        rw [Fin.sum_univ_succ]
        rfl
      have hcnt : innerCount x y =
          (if x 0 = true ∧ y 0 = true then 1 else 0) + innerCount (Fin.tail x) (Fin.tail y) := by
        dsimp only [innerCount]
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        rfl
      rw [hdot, hcnt, ih]
      cases x 0 <;> cases y 0 <;>
        rcases Nat.mod_two_eq_zero_or_one (innerCount (Fin.tail x) (Fin.tail y)) with h | h <;>
        simp [h, Nat.add_mod]

/-- Grid entry `(i, j)` of `x : BitString n` mapped into `ZMod p` (zero-padded beyond `n`). -/
private def gridEntry {n a b p : ℕ} (x : BitString n) (i : Fin a) (j : Fin b) : ZMod p :=
  if h : i.val * b + j.val < n then
    if x ⟨i.val * b + j.val, h⟩ then 1 else 0
  else 0

/-- Alice's column polynomial `P_j(t) = ∑_{i < a} X_{i,j} t^i` over `ZMod p`. -/
private noncomputable def aliceColPoly {n a b p : ℕ} (x : BitString n) (j : Fin b) :
    (ZMod p)[X] :=
  ∑ i : Fin a, monomial i.val (gridEntry x i j)

/-- Bob's reversed column polynomial `Q_j(t) = ∑_{i < a} Y_{i,j} t^{a - 1 - i}` over `ZMod p`. -/
private noncomputable def bobColPoly {n a b p : ℕ} (y : BitString n) (j : Fin b) :
    (ZMod p)[X] :=
  ∑ i : Fin a, monomial (a - 1 - i.val) (gridEntry y i j)

/-- Combined Aaronson–Wigderson polynomial `H(t) = ∑_{j < b} P_j(t) Q_j(t)`. -/
private noncomputable def jointPoly {n a b p : ℕ} (x y : BitString n) : (ZMod p)[X] :=
  ∑ j : Fin b, aliceColPoly (a := a) x j * bobColPoly (a := a) y j

private theorem natDegree_aliceColPoly_le {n a b p : ℕ} (x : BitString n) (j : Fin b) :
    (aliceColPoly (a := a) (p := p) x j).natDegree ≤ a - 1 := by
  refine natDegree_sum_le_of_forall_le univ _ fun i _ => ?_
  exact (natDegree_monomial_le _).trans (by omega)

private theorem natDegree_bobColPoly_le {n a b p : ℕ} (y : BitString n) (j : Fin b) :
    (bobColPoly (a := a) (p := p) y j).natDegree ≤ a - 1 := by
  refine natDegree_sum_le_of_forall_le univ _ fun i _ => ?_
  exact (natDegree_monomial_le _).trans (by omega)

private theorem natDegree_jointPoly_le {n a b p : ℕ} (x y : BitString n) :
    (jointPoly (a := a) (b := b) (p := p) x y).natDegree ≤ 2 * a - 2 := by
  refine natDegree_sum_le_of_forall_le univ _ fun j _ => ?_
  exact natDegree_mul_le.trans (by
    have h1 := natDegree_aliceColPoly_le (a := a) (p := p) x j
    have h2 := natDegree_bobColPoly_le (a := a) (p := p) y j
    omega)

/-- The middle coefficient `(a - 1)` of `jointPoly x y` equals `innerCount x y` in `ZMod p`. -/
private theorem coeff_jointPoly_mid {n a b p : ℕ} (ha : 1 ≤ a) (hnab : n ≤ a * b)
    (x y : BitString n) :
    (jointPoly (a := a) (b := b) (p := p) x y).coeff (a - 1) = (innerCount x y : ZMod p) := by
  have hcol (j : Fin b) :
      (aliceColPoly (a := a) (p := p) x j * bobColPoly (a := a) (p := p) y j).coeff (a - 1) =
        ∑ i : Fin a, gridEntry (p := p) x i j * gridEntry y i j := by
    dsimp only [aliceColPoly, bobColPoly]
    rw [sum_mul]
    simp_rw [mul_sum, finsetSum_coeff, monomial_mul_monomial, coeff_monomial]
    refine sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_eq_single i₁]
    · have heq : i₁.val + (a - 1 - i₁.val) = a - 1 := by omega
      simp [heq]
    · intro i₂ _ hne
      have hne' : a - 1 ≠ i₁.val + (a - 1 - i₂.val) := fun h => hne (Fin.ext (by omega))
      simp [hne']
    · intro hnot
      exact absurd (mem_univ i₁) hnot
  rw [jointPoly, finsetSum_coeff]
  simp_rw [hcol]
  rw [sum_comm, ← Fintype.sum_prod_type']
  have hbij :
      ∑ ij : Fin a × Fin b, gridEntry (p := p) x ij.1 ij.2 * gridEntry y ij.1 ij.2 =
        ∑ k : Fin (a * b),
          if h : k.val < n then
            (if x ⟨k.val, h⟩ then (1 : ZMod p) else 0) *
              (if y ⟨k.val, h⟩ then (1 : ZMod p) else 0)
          else 0 := by
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun ij => ?_
    have hval : (finProdFinEquiv ij).val = ij.1.val * b + ij.2.val := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      ring
    simp only [gridEntry, hval]
    split_ifs <;> simp
  rw [hbij]
  have hsub :
      (∑ k : Fin (a * b),
        if h : k.val < n then
          (if x ⟨k.val, h⟩ then (1 : ZMod p) else 0) *
            (if y ⟨k.val, h⟩ then (1 : ZMod p) else 0)
        else 0) =
      ∑ k : Fin n,
        (if x k then (1 : ZMod p) else 0) * (if y k then (1 : ZMod p) else 0) := by
    rw [← sum_subset (subset_univ (univ.map (Fin.castLEEmb hnab)))]
    · rw [sum_map]
      refine sum_congr rfl fun k _ => ?_
      simp [k.isLt]
    · intro k _ hnot
      have hge : ¬k.val < n := fun hlt =>
        hnot (mem_map.mpr ⟨⟨k.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
      simp [hge]
  rw [hsub]
  unfold innerCount
  rw [Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  cases x k <;> cases y k <;> simp

private theorem eval_jointPoly {n a b p : ℕ} (x y : BitString n) (r : ZMod p) :
    (jointPoly (a := a) (b := b) (p := p) x y).eval r =
      ∑ j : Fin b, (aliceColPoly (a := a) (p := p) x j).eval r *
        (bobColPoly (a := a) (p := p) y j).eval r := by
  simp only [jointPoly, eval_finsetSum, eval_mul]

/-- Encode an element of `ZMod p` (`NeZero p`) into `Nat.clog 2 p` bits via `BitString.equivFin`. -/
private def encodeZMod {p : ℕ} [NeZero p] (z : ZMod p) : BitString (Nat.clog 2 p) :=
  (BitString.equivFin (Nat.clog 2 p)).symm
    ⟨z.val, lt_of_lt_of_le z.val_lt (Nat.le_pow_clog one_lt_two p)⟩

/-- Decode a `Nat.clog 2 p`-bit string back to `ZMod p`. -/
private def decodeZMod {p : ℕ} (bs : BitString (Nat.clog 2 p)) : ZMod p :=
  ((BitString.equivFin (Nat.clog 2 p) bs).val : ZMod p)

private theorem decodeZMod_encodeZMod {p : ℕ} [NeZero p] (z : ZMod p) :
    decodeZMod (encodeZMod z) = z := by
  simp [decodeZMod, encodeZMod]

/-- Pack a tuple `v : Fin m → BitString w` into `BitString (m * w)`. -/
private def packBits {m w : ℕ} (v : Fin m → BitString w) : BitString (m * w) :=
  fun idx => v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Unpack `bs : BitString (m * w)` into `Fin m → BitString w`. -/
private def unpackBits {m w : ℕ} (bs : BitString (m * w)) (i : Fin m) : BitString w :=
  fun j => bs (finProdFinEquiv (i, j))

private theorem unpackBits_packBits {m w : ℕ} (v : Fin m → BitString w) (i : Fin m) :
    unpackBits (packBits v) i = v i := by
  funext j
  simp [unpackBits, packBits]

/-- Decode Merlin's `((2 * a - 1) * Nat.clog 2 p)`-bit proof into a polynomial of degree
`≤ 2 * a - 2` over `ZMod p`. -/
private noncomputable def proofPoly {a p : ℕ}
    (proof : BitString ((2 * a - 1) * Nat.clog 2 p)) : (ZMod p)[X] :=
  ∑ k : Fin (2 * a - 1), monomial k.val (decodeZMod (p := p) (unpackBits proof k))

private theorem natDegree_proofPoly_le {a p : ℕ}
    (proof : BitString ((2 * a - 1) * Nat.clog 2 p)) :
    (proofPoly proof).natDegree ≤ 2 * a - 2 := by
  refine natDegree_sum_le_of_forall_le univ _ fun k _ => ?_
  exact (natDegree_monomial_le _).trans (by omega)

/-- Honest Merlin proof encoding the `2 * a - 1` coefficients of `jointPoly x y`. -/
private noncomputable def honestProof {n a b p : ℕ} [NeZero p] (x y : BitString n) :
    BitString ((2 * a - 1) * Nat.clog 2 p) :=
  packBits fun k : Fin (2 * a - 1) =>
    encodeZMod ((jointPoly (a := a) (b := b) (p := p) x y).coeff k.val)

private theorem proofPoly_honestProof {n a b p : ℕ} [NeZero p] (ha : 1 ≤ a)
    (x y : BitString n) :
    proofPoly (honestProof (a := a) (b := b) (p := p) x y) =
      jointPoly (a := a) (b := b) (p := p) x y := by
  ext d
  dsimp only [proofPoly, honestProof]
  rw [finsetSum_coeff]
  simp_rw [coeff_monomial, unpackBits_packBits, decodeZMod_encodeZMod]
  by_cases hd : d < 2 * a - 1
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro k _ hk
      have hne : d ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro hnot
      exact absurd (mem_univ _) hnot
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_jointPoly_le x y) (by omega))]
    exact sum_eq_zero fun k _ => by
      have hne : d ≠ k.val := by omega
      simp [hne]

/-- Deterministic verifier for a fixed Merlin proof and Arthur evaluation point `r : ZMod p`:
Alice sends `(P_0(r), ..., P_{b-1}(r))` in `b * Nat.clog 2 p` bits and Bob sends `1` bit checking
both `pred (H̃.coeff (a - 1)).val = true` and `H̃.eval r = ∑_j P_j(r) * Q_j(r)`. -/
private noncomputable def awDetVerifier {n a b p : ℕ} [NeZero p] (pred : ℕ → Bool)
    (proof : BitString ((2 * a - 1) * Nat.clog 2 p)) (r : ZMod p) :
    Protocol (BitString n) (BitString n) Bool :=
  Protocol.aliceSend (b * Nat.clog 2 p)
    (fun x => packBits fun j : Fin b =>
      encodeZMod ((aliceColPoly (a := a) (p := p) x j).eval r))
    fun msg =>
      Protocol.bob
        (fun y =>
          let Htilde := proofPoly (a := a) (p := p) proof
          let evalSum := ∑ j : Fin b,
            decodeZMod (p := p) (unpackBits msg j) *
              (bobColPoly (a := a) (p := p) y j).eval r
          decide (pred (Htilde.coeff (a - 1)).val = true ∧ Htilde.eval r = evalSum))
        (.output false) (.output true)

private theorem run_awDetVerifier {n a b p : ℕ} [NeZero p] (pred : ℕ → Bool)
    (proof : BitString ((2 * a - 1) * Nat.clog 2 p)) (r : ZMod p) (x y : BitString n) :
    (awDetVerifier (a := a) (b := b) (p := p) pred proof r).run x y =
      decide (pred ((proofPoly (a := a) (p := p) proof).coeff (a - 1)).val = true ∧
        (proofPoly (a := a) (p := p) proof).eval r =
          (jointPoly (a := a) (b := b) (p := p) x y).eval r) := by
  simp only [awDetVerifier, Protocol.run_aliceSend, Protocol.run_bob, unpackBits_packBits,
    decodeZMod_encodeZMod, ← eval_jointPoly]
  cases decide (pred ((proofPoly (a := a) (p := p) proof).coeff (a - 1)).val = true ∧
      (proofPoly (a := a) (p := p) proof).eval r =
        (jointPoly (a := a) (b := b) (p := p) x y).eval r) <;> rfl

private theorem depth_awDetVerifier_le {n a b p : ℕ} [NeZero p] (pred : ℕ → Bool)
    (proof : BitString ((2 * a - 1) * Nat.clog 2 p)) (r : ZMod p) :
    (awDetVerifier (n := n) (a := a) (b := b) (p := p) pred proof r).depth ≤
      b * Nat.clog 2 p + 1 :=
  Protocol.depth_aliceSend_le fun _ => by simp

/-- **Parametric Aaronson–Wigderson `MA₁` protocol** [Aaronson and Wigderson]
[AaronsonWigderson2009] deciding `fun x y => pred (innerCount x y)` for any `n ≤ a * b` over a
prime field `ZMod p` with `n < p` and `6 * a ≤ p`. -/
private noncomputable def awInnerCountMA {n a b p : ℕ} [NeZero p] (pred : ℕ → Bool) :
    MAProtocol (BitString n) (BitString n) where
  proofBits := (2 * a - 1) * Nat.clog 2 p
  verifier proof :=
    (PMF.uniformOfFintype (ZMod p)).map (awDetVerifier (a := a) (b := b) (p := p) pred proof)

private theorem commCost_awInnerCountMA_le {n a b p : ℕ} [NeZero p] (pred : ℕ → Bool) :
    (awInnerCountMA (n := n) (a := a) (b := b) (p := p) pred).commCost ≤
      ((b * Nat.clog 2 p + 1 : ℕ) : ℕ∞) := by
  refine MAProtocol.commCost_le_iff.mpr fun proof => ?_
  exact PMF.maxCost_map_le_of_le Protocol.depth _ _ fun r _ =>
    Nat.cast_le.mpr (depth_awDetVerifier_le pred proof r)

private theorem solvesOneSided_awInnerCountMA {n a b p : ℕ} [hp : Fact p.Prime] (ha : 1 ≤ a)
    (hnab : n ≤ a * b) (hnp : n < p) (hap : 6 * a ≤ p) (pred : ℕ → Bool) :
    (awInnerCountMA (n := n) (a := a) (b := b) (p := p) pred).SolvesOneSided (1 / 3)
      (fun x y => pred (innerCount x y)) := by
  have hcount_lt (x y : BitString n) : innerCount x y < p :=
    lt_of_le_of_lt ((card_le_univ _).trans_eq (Fintype.card_fin n)) hnp
  have hmid_val (x y : BitString n) :
      ((jointPoly (a := a) (b := b) (p := p) x y).coeff (a - 1)).val = innerCount x y := by
    rw [coeff_jointPoly_mid ha hnab, ZMod.val_natCast_of_lt (hcount_lt x y)]
  constructor
  · intro x y hxy
    dsimp only at hxy
    refine ⟨honestProof (a := a) (b := b) (p := p) x y, ?_⟩
    dsimp only [MAProtocol.acceptProb, awInnerCountMA]
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (awDetVerifier (a := a) (b := b) (p := p) pred
          (honestProof (a := a) (b := b) (p := p) x y)) ⁻¹'
        {P : Protocol (BitString n) (BitString n) Bool | P.run x y = true} = Set.univ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, run_awDetVerifier,
        proofPoly_honestProof ha, hmid_val, hxy, and_self, decide_true]
    rw [hpre, PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp [ZMod.card]
  · intro x y hxy proof
    dsimp only at hxy
    dsimp only [awInnerCountMA] at proof
    dsimp only [MAProtocol.acceptProb, awInnerCountMA]
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (awDetVerifier (a := a) (b := b) (p := p) pred proof) ⁻¹'
        {P : Protocol (BitString n) (BitString n) Bool | P.run x y = true} =
        {r : ZMod p | pred ((proofPoly (a := a) (p := p) proof).coeff (a - 1)).val = true ∧
          (proofPoly (a := a) (p := p) proof).eval r =
            (jointPoly (a := a) (b := b) (p := p) x y).eval r} := by
      ext r
      change (awDetVerifier (a := a) (b := b) (p := p) pred proof r).run x y = true ↔ _
      rw [run_awDetVerifier, decide_eq_true_eq]
      rfl
    rw [hpre]
    set Htilde := proofPoly (a := a) (p := p) proof
    set H := jointPoly (a := a) (b := b) (p := p) x y
    by_cases hpred : pred (Htilde.coeff (a - 1)).val = true
    · have hne : Htilde ≠ H := fun heq => by
        have hv : (Htilde.coeff (a - 1)).val = innerCount x y := by
          rw [heq]
          exact hmid_val x y
        rw [hv, hxy] at hpred
        cases hpred
      have hagree : #{r : ZMod p | Htilde.eval r = H.eval r} ≤ 2 * a - 2 :=
        Cslib.Code.card_filter_eval_eq_eval_le Function.injective_id
          (natDegree_proofPoly_le proof) (natDegree_jointPoly_le x y) hne
      classical
      rw [PMF.toOuterMeasure_uniformOfFintype_toReal, ZMod.card]
      have hfilt : (univ.filter fun r : ZMod p =>
          r ∈ {r : ZMod p | pred (Htilde.coeff (a - 1)).val = true ∧ Htilde.eval r = H.eval r}) =
          univ.filter fun r : ZMod p => Htilde.eval r = H.eval r := by
        ext r
        simp [hpred]
      rw [hfilt]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      have hnat : #{r : ZMod p | Htilde.eval r = H.eval r} * 3 ≤ 1 * p := by omega
      exact_mod_cast hnat
    · rw [PMF.toOuterMeasure_apply_toReal]
      refine (le_of_eq (sum_eq_zero fun r _ => ?_)).trans (by norm_num)
      simp [hpred]

/-- Choose a prime `p` via Bertrand's postulate (or a trivial `0`-cost constant protocol when
`a = 0`) and construct the parametric `MA₁` protocol for any `pred (innerCount x y)` with
`n ≤ a * b`. -/
theorem exists_awInnerCountMA_tradeoff {n a b : ℕ}
    (hnab : n ≤ a * b) (pred : ℕ → Bool) :
    ∃ M : MAProtocol (BitString n) (BitString n),
      M.SolvesOneSided (1 / 3) (fun x y => pred (innerCount x y)) ∧
      M.proofBits ≤ 2 * a * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) ∧
      M.commCost ≤ ((b * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) + 1 : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hn : n = 0 := by simpa using hnab
    subst hn
    refine ⟨⟨0, fun _ => PMF.pure (.output (pred 0))⟩, ⟨fun x y hxy => ⟨Fin.elim0, ?_⟩,
      fun x y hxy _ => ?_⟩, Nat.zero_le _, MAProtocol.commCost_le_iff.mpr fun _ => ?_⟩
    · have hcnt : innerCount x y = 0 := by simp [innerCount]
      dsimp only [MAProtocol.acceptProb]
      rw [PMF.toOuterMeasure_pure_apply]
      have hmem : (Protocol.output (pred 0) : Protocol (BitString 0) (BitString 0) Bool) ∈
          {p | p.run x y = true} := by
        simpa [hcnt] using hxy
      simp [hmem]
    · have hcnt : innerCount x y = 0 := by simp [innerCount]
      dsimp only [MAProtocol.acceptProb]
      rw [PMF.toOuterMeasure_pure_apply]
      have hnmem : (Protocol.output (pred 0) : Protocol (BitString 0) (BitString 0) Bool) ∉
          {p | p.run x y = true} := by
        simpa [hcnt] using hxy
      simp [hnmem]
    · simp only [PublicCoin.depth_pure, Protocol.depth_output, Nat.cast_zero, zero_le]
  · set N := max (n + 1) (6 * a)
    have hN_ne : N ≠ 0 := by omega
    obtain ⟨p, hp, hNp, hp2N⟩ := Nat.exists_prime_lt_and_le_two_mul N hN_ne
    have : Fact p.Prime := ⟨hp⟩
    have hnp : n < p := by omega
    have hap : 6 * a ≤ p := by omega
    have hclog : Nat.clog 2 p ≤ Nat.clog 2 N + 1 := by nat_log
    refine ⟨awInnerCountMA (n := n) (a := a) (b := b) (p := p) pred,
      solvesOneSided_awInnerCountMA ha hnab hnp hap pred, ?_, ?_⟩
    · change (2 * a - 1) * Nat.clog 2 p ≤ 2 * a * (Nat.clog 2 N + 1)
      exact Nat.mul_le_mul (by omega) hclog
    · refine (commCost_awInnerCountMA_le (n := n) (a := a) (b := b) (p := p) pred).trans ?_
      exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left b hclog) 1

/-- Balanced `a = b = Nat.sqrt n + 1` instantiation of `awInnerCountMA`, yielding total cost
`≤ 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1` for any `pred (innerCount x y)`. -/
theorem ecomplexityOneSided_innerCount_le (n : ℕ) (pred : ℕ → Bool) :
    MAProtocol.ecomplexityOneSided (1 / 3) (fun x y : BitString n => pred (innerCount x y)) ≤
      ((3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) := by
  set a := Nat.sqrt n + 1
  have hnab : n ≤ a * a := le_of_lt (Nat.lt_succ_sqrt n)
  obtain ⟨M, hsol, hm, hc⟩ := exists_awInnerCountMA_tradeoff hnab pred
  have hmax_le : max (n + 1) (6 * a) ≤ 8 * (n + 1) := by
    have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    omega
  have hclog_le : Nat.clog 2 (max (n + 1) (6 * a)) ≤ Nat.clog 2 (n + 1) + 3 := by nat_log
  have hm' : M.proofBits ≤ 2 * a * (Nat.clog 2 (n + 1) + 4) :=
    hm.trans (Nat.mul_le_mul_left (2 * a) (by omega))
  have hc' : M.commCost ≤ ((a * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) :=
    hc.trans (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left a (by omega)) 1))
  refine (MAProtocol.ecomplexityOneSided_le_totalCost hsol).trans ?_
  calc M.totalCost
      ≤ ((2 * a * (Nat.clog 2 (n + 1) + 4) : ℕ) : ℕ∞) +
          ((a * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) :=
        add_le_add (Nat.cast_le.mpr hm') hc'
    _ = ((3 * a * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) := by
        norm_cast
        ring

end AaronsonWigdersonUpper

end Cslib.Communication
