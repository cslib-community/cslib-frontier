/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Reconstruction
public import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import Mathlib.NumberTheory.Bertrand

/-!
# Concrete deterministic prime finder and `(n * q, n, 1, q ^ 2)` Reed–Solomon designs

This module provides deterministic polynomial-time combinatorial building blocks for constructing a
genuinely compressing `PolyTimeNWScheme`:

1. `Cslib.Kolmogorov.KtNonBlackBox.nextPrimeAt`: deterministic prime finder returning a prime in
   `[m, 2 * m]` (`nextPrimeAt_spec`) in polynomial time on unary inputs
   (`computableInPolyTime_nextPrimeAt`).
2. `Cslib.Kolmogorov.KtNonBlackBox.concreteDesign`: concrete `(n * q, n, 1, q ^ 2)` Reed–Solomon
   combinatorial design for prime `q ≥ n` (`rsPoint`, `orderEmbOfFin_concreteDesign_block`,
   `overlapCoords_concreteDesign_eq`), together with polynomial-time overlap-coordinate extraction
   (`computableInPolyTime_allOverlapCoords_concreteDesign`) and block-restriction indexing
   (`concreteDesign_restrict_getD`).
-/

public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.BitString Cslib.Crypto.PRG.NisanWigderson Finset
open _root_.Turing.MultiTapeTM ComputableInPolyTime

/-! ### Deterministic prime finder in `[m, 2 * m]` -/

/-- The least prime in `[m, 2 * m]` (falling back to `2` if `m = 0`), computed by bounded search. -/
@[expose] def nextPrimeAt (m : ℕ) : ℕ :=
  ((List.range (2 * m + 1)).filter fun p => decide (m ≤ p) && decide p.Prime).headD 2

theorem nextPrimeAt_spec {m : ℕ} (hm : 1 ≤ m) :
    (nextPrimeAt m).Prime ∧ m ≤ nextPrimeAt m ∧ nextPrimeAt m ≤ 2 * m := by
  obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hmem : p ∈ (List.range (2 * m + 1)).filter fun p => decide (m ≤ p) && decide p.Prime := by
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨by omega, hmp.le, hp⟩
  have hne : ((List.range (2 * m + 1)).filter fun p => decide (m ≤ p) && decide p.Prime) ≠ [] :=
    List.ne_nil_of_mem hmem
  have hhead : ((List.range (2 * m + 1)).filter fun p => decide (m ≤ p) && decide p.Prime).headD 2 ∈
      (List.range (2 * m + 1)).filter fun p => decide (m ≤ p) && decide p.Prime := by
    cases hl : (List.range (2 * m + 1)).filter fun p => decide (m ≤ p) && decide p.Prime with
    | nil => exact absurd hl hne
    | cons x xs => simp [List.headD]
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    at hhead
  exact ⟨hhead.2.2, hhead.2.1, Nat.le_of_lt_succ hhead.1⟩

/-- `nextPrimeAt` is computable in polynomial time in unary. -/
theorem computableInPolyTime_nextPrimeAt :
    ComputableInPolyTime nextPrimeAt encUnary encUnary := by
  have hfilt : ComputableInPolyTime
      (fun m : ℕ =>
        (List.range (2 * m + 1)).filter fun p => decide (m ≤ p) && decide p.Prime)
      encUnary (encList encUnary) := by
    refine filterWithInput
      (unary_range' (unary_add.comp ((unary_mul.comp ((const 2).prod id')).prod (const 1)))) ?_
    exact bool_and.comp
      ((unary_le.comp ((fst encUnary encUnary).prod (snd encUnary encUnary))).prod
        (unary_decide_prime.comp (snd encUnary encUnary)))
  exact (listHeadDWithInput hfilt (const 2)).of_enc_eq fun _ => rfl

/-! ### Concrete `(n * q, n, 1, q ^ 2)` Reed–Solomon design -/

/-- Block coordinate map for `rsDesign q n 2` mapped into `Fin (n * q)` via `finProdFinEquiv`. -/
@[expose] def rsPoint (n : ℕ) {q : ℕ} (hq : 0 < q) (c₀ c₁ : ℕ) (x : Fin n) : Fin (n * q) :=
  finProdFinEquiv (x, ⟨(c₀ + c₁ * x.val) % q, Nat.mod_lt _ hq⟩)

theorem rsPoint_injective (n : ℕ) {q : ℕ} (hq : 0 < q) (c₀ c₁ : ℕ) :
    Function.Injective (rsPoint n hq c₀ c₁) := by
  intro x y h
  exact (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1

private theorem concreteDesign_card_inter_le {n q : ℕ} (hq : q.Prime) (hnq : n ≤ q)
    {i j : Fin (q ^ 2)} (hij : i ≠ j) :
    #((let c := finProdFinEquiv.symm (Fin.cast (sq q) i);
        Finset.univ.map ⟨rsPoint n hq.pos c.1.val c.2.val,
          rsPoint_injective n hq.pos c.1.val c.2.val⟩) ∩
      (let c := finProdFinEquiv.symm (Fin.cast (sq q) j);
        Finset.univ.map ⟨rsPoint n hq.pos c.1.val c.2.val,
          rsPoint_injective n hq.pos c.1.val c.2.val⟩)) ≤ 1 := by
  have : Fact q.Prime := ⟨hq⟩
  let ci := finProdFinEquiv.symm (Fin.cast (sq q) i)
  let cj := finProdFinEquiv.symm (Fin.cast (sq q) j)
  have hcij : ci ≠ cj := by
    intro h
    apply hij
    have := congrArg finProdFinEquiv h
    simp only [ci, cj, Equiv.apply_symm_apply] at this
    exact Fin.ext (by simpa using congrArg Fin.val this)
  let eCoeff : Fin q × Fin q ≃ (Fin 2 → ZMod q) :=
    { toFun := fun p t => if t = 0 then (p.1.val : ZMod q) else (p.2.val : ZMod q)
      invFun := fun f =>
        (⟨(f 0).val, ZMod.val_lt _⟩, ⟨(f 1).val, ZMod.val_lt _⟩)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> simp [ZMod.val_natCast, Nat.mod_eq_of_lt]
      right_inv := fun f => by
        ext t
        fin_cases t <;> simp }
  have heq_block (c : Fin q × Fin q) :
      (Finset.univ.map ⟨rsPoint n hq.pos c.1.val c.2.val,
          rsPoint_injective n hq.pos c.1.val c.2.val⟩) =
        (rsDesign q n 2 (eCoeff c)).map
          ⟨fun p : Fin n × ZMod q =>
            finProdFinEquiv (p.1, ⟨p.2.val, ZMod.val_lt p.2⟩),
            fun p₁ p₂ h => by
              have hp := Prod.ext_iff.mp (finProdFinEquiv.injective h)
              refine Prod.ext hp.1 ?_
              have hval : p₁.2.val = p₂.2.val := congrArg Fin.val hp.2
              exact ZMod.val_injective q hval⟩ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, rsDesign]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(x, (eCoeff c) 0 + (eCoeff c) 1 * ((x : ℕ) : ZMod q)), ⟨x, ?_⟩, ?_⟩
      · simp [Fin.sum_univ_two]
      · ext
        simp only [rsPoint, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, eCoeff,
          Fin.isValue, ↓reduceIte, one_ne_zero]
        have hmod : ((c.1.val : ZMod q) + (c.2.val : ZMod q) * (x.val : ZMod q)).val =
            (c.1.val + c.2.val * x.val) % q := by
          rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
        simp [hmod]
    · rintro ⟨p, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      simp only [rsPoint, finProdFinEquiv, Equiv.coe_fn_mk, eCoeff, Fin.isValue, ↓reduceIte,
        one_ne_zero, Fin.sum_univ_two]
      have hmod : ((c.1.val : ZMod q) + (c.2.val : ZMod q) * (x.val : ZMod q)).val =
          (c.1.val + c.2.val * x.val) % q := by
        rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
      simp [hmod]
  dsimp only
  rw [heq_block ci, heq_block cj, ← Finset.map_inter, Finset.card_map]
  exact (isDesign_rsDesign (q := q) (m := n) (k := 2) hnq).2 _ _
    (eCoeff.injective.ne hcij)

/-- Concrete `(n * q, n, 1, q ^ 2)`-design from degree-`< 2` polynomials over `ZMod q`. -/
@[expose] def concreteDesign (n q : ℕ) (hq : q.Prime) (hnq : n ≤ q) :
    Design (n * q) n 1 (q ^ 2) where
  block i :=
    let c := finProdFinEquiv.symm (Fin.cast (sq q) i)
    Finset.univ.map ⟨rsPoint n hq.pos c.1.val c.2.val, rsPoint_injective n hq.pos c.1.val c.2.val⟩
  card_block i := by simp
  card_inter_le hij := by exact concreteDesign_card_inter_le hq hnq hij

private theorem rsPoint_strictMono (n : ℕ) {q : ℕ} (hq : 0 < q) (c₀ c₁ : ℕ) :
    StrictMono (rsPoint n hq c₀ c₁) := by
  intro x y hxy
  rw [Fin.lt_def] at hxy ⊢
  simp only [rsPoint, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  have hx := Nat.mod_lt (c₀ + c₁ * x.val) hq
  have hy := Nat.mod_lt (c₀ + c₁ * y.val) hq
  have hmul : q * x.val + q ≤ q * y.val := by
    calc q * x.val + q = q * (x.val + 1) := by ring
      _ ≤ q * y.val := Nat.mul_le_mul_left q hxy
  omega

theorem orderEmbOfFin_concreteDesign_block {n q : ℕ} (hq : q.Prime) (hnq : n ≤ q)
    (i : Fin (q ^ 2)) (x : Fin n) :
    ((concreteDesign n q hq hnq).block i).orderEmbOfFin
        ((concreteDesign n q hq hnq).card_block i) x =
      rsPoint n hq.pos
        (finProdFinEquiv.symm (Fin.cast (sq q) i)).1.val
        (finProdFinEquiv.symm (Fin.cast (sq q) i)).2.val x := by
  set c := finProdFinEquiv.symm (Fin.cast (sq q) i)
  let emb : Fin n ↪o Fin (n * q) :=
    OrderEmbedding.ofStrictMono (rsPoint n hq.pos c.1.val c.2.val)
      (rsPoint_strictMono n hq.pos _ _)
  have hmem : ∀ y : Fin n, emb y ∈ (concreteDesign n q hq hnq).block i := fun y => by
    simp [emb, concreteDesign, c]
  have horder : emb = ((concreteDesign n q hq hnq).block i).orderEmbOfFin
      ((concreteDesign n q hq hnq).card_block i) :=
    Finset.orderEmbOfFin_unique' ((concreteDesign n q hq hnq).card_block i) hmem
  exact (congrArg (fun f => f x) horder).symm

/-- Exact list characterization of `Design.restrict` on `BitString.ofList (n * q) zBits`. -/
theorem concreteDesign_restrict_getD {n q : ℕ} (hq : q.Prime) (hnq : n ≤ q)
    (zBits : List Bool) (i : Fin (q ^ 2)) (j : Fin n) :
    (concreteDesign n q hq hnq).restrict i (BitString.ofList (n * q) zBits) j =
      zBits.getD (j.val * q + (i.val / q + (i.val % q) * j.val) % q) false := by
  simp only [Design.restrict, Function.comp_apply, orderEmbOfFin_concreteDesign_block]
  have hdivi : (finProdFinEquiv.symm (Fin.cast (sq q) i)).1.val = i.val / q := by
    simp only [finProdFinEquiv, Fin.divNat]
    rfl
  have hmodi : (finProdFinEquiv.symm (Fin.cast (sq q) i)).2.val = i.val % q := by
    simp only [finProdFinEquiv, Fin.modNat]
    rfl
  rw [hdivi, hmodi]
  simp only [BitString.ofList, rsPoint, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk,
    List.getD_eq_getElem?_getD, Nat.add_comm, Nat.mul_comm]

/-- Exact polynomial-time characterization of `overlapCoords` for `concreteDesign`. -/
theorem overlapCoords_concreteDesign_eq {n q : ℕ} (hq : q.Prime) (hnq : n ≤ q)
    (i : Fin (q ^ 2)) (j : Fin i) :
    overlapCoords (concreteDesign n q hq hnq) i j =
      (List.range n).filter fun x =>
        let ci := finProdFinEquiv.symm (Fin.cast (sq q) i)
        let cj := finProdFinEquiv.symm (Fin.cast (sq q) (Fin.castLE i.isLt.le j))
        decide ((ci.1.val + ci.2.val * x) % q = (cj.1.val + cj.2.val * x) % q) := by
  set ci := finProdFinEquiv.symm (Fin.cast (sq q) i)
  set cj := finProdFinEquiv.symm (Fin.cast (sq q) (Fin.castLE i.isLt.le j))
  set S := (concreteDesign n q hq hnq).overlap i (Fin.castLE i.isLt.le j)
  have hS : ∀ x : Fin n, x ∈ S ↔
      (ci.1.val + ci.2.val * x.val) % q = (cj.1.val + cj.2.val * x.val) % q := by
    intro x
    simp only [S, Design.overlap, Finset.mem_filter, Finset.mem_univ, true_and,
      orderEmbOfFin_concreteDesign_block]
    change rsPoint n hq.pos ci.1.val ci.2.val x ∈ (concreteDesign n q hq hnq).block _ ↔ _
    simp only [concreteDesign, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy⟩
      have hxy := Prod.ext_iff.mp (finProdFinEquiv.injective hy)
      have hx : y = x := hxy.1
      subst hx
      exact (congrArg Fin.val hxy.2).symm
    · intro h
      refine ⟨x, ?_⟩
      dsimp only [rsPoint]
      congr 2
      ext
      exact h.symm
  have hL_nodup : (overlapCoords (concreteDesign n q hq hnq) i j).Nodup := by
    rw [overlapCoords, List.nodup_ofFn]
    intro r₁ r₂ h
    exact (S.orderEmbOfFin rfl).injective (Fin.ext h)
  have hR_nodup : ((List.range n).filter fun x =>
      decide ((ci.1.val + ci.2.val * x) % q = (cj.1.val + cj.2.val * x) % q)).Nodup :=
    List.nodup_range.filter _
  have hL_sorted : (overlapCoords (concreteDesign n q hq hnq) i j).Pairwise (· < ·) := by
    rw [overlapCoords, List.pairwise_ofFn]
    intro r₁ r₂ h
    exact (S.orderEmbOfFin rfl).strictMono h
  have hR_sorted : ((List.range n).filter fun x =>
      decide ((ci.1.val + ci.2.val * x) % q = (cj.1.val + cj.2.val * x) % q)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  refine List.Perm.eq_of_pairwise
    (fun _ _ _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _))
    hL_sorted hR_sorted ?_
  refine (List.perm_ext_iff_of_nodup hL_nodup hR_nodup).mpr fun x => ?_
  simp only [overlapCoords, List.mem_ofFn, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨r, rfl⟩
    have hxmem : (S.orderEmbOfFin rfl r) ∈ S := Finset.orderEmbOfFin_mem S rfl r
    exact ⟨(S.orderEmbOfFin rfl r).isLt, (hS _).mp hxmem⟩
  · rintro ⟨hxlt, hmod⟩
    have hxmem : (⟨x, hxlt⟩ : Fin n) ∈ S := (hS ⟨x, hxlt⟩).mpr hmod
    obtain ⟨r, hr⟩ : (⟨x, hxlt⟩ : Fin n) ∈ Set.range (S.orderEmbOfFin rfl) := by simpa using hxmem
    exact ⟨r, congrArg Fin.val hr⟩

/-- Any polynomial-time unary `(n, q)` family with `q r` prime and `n r ≤ q r` yields
polynomial-time overlap-coordinate computation for `concreteDesign (n r) (q r)`. -/
theorem computableInPolyTime_allOverlapCoords_concreteDesign {n q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hq_prime : ∀ r, (q r).Prime)
    (hnq : ∀ r, n r ≤ q r) :
    ComputableInPolyTime
      (fun rp : ℕ × ℕ =>
        if h : rp.2 < q rp.1 ^ 2 then
          allOverlapCoords (concreteDesign (n rp.1) (q rp.1) (hq_prime rp.1) (hnq rp.1))
            ⟨rp.2, h⟩
        else [])
      (encProd encUnary encUnary) encOverlapCoords := by
  have hr := fst encUnary encUnary
  have hp := snd encUnary encUnary
  have hm : ComputableInPolyTime (fun rp : ℕ × ℕ => q rp.1 ^ 2)
      (encProd encUnary encUnary) encUnary :=
    (unary_mul.comp ((hq.comp hr).prod (hq.comp hr))).of_enc_eq fun rp => by
      simp only [encUnary_apply, Function.comp_apply, sq]
  have hq_rp := hq.comp hr
  have hn_rp := hn.comp hr
  have hcond := unary_lt.comp (hp.prod hm)
  have hmap : ComputableInPolyTime
      (fun rp : ℕ × ℕ =>
        (List.range rp.2).map fun j =>
          (List.range (n rp.1)).filter fun x =>
            decide (((rp.2 / q rp.1) + (rp.2 % q rp.1) * x) % q rp.1 =
              ((j / q rp.1) + (j % q rp.1) * x) % q rp.1))
      (encProd encUnary encUnary) (encList (encList encUnary)) := by
    refine mapWithInput (unary_range' hp) ?_
    have hq' := hq_rp.comp (fst (encProd encUnary encUnary) encUnary)
    have hn' := hn_rp.comp (fst (encProd encUnary encUnary) encUnary)
    have hp' := hp.comp (fst (encProd encUnary encUnary) encUnary)
    have hj' := snd (encProd encUnary encUnary) encUnary
    refine filterWithInput (unary_range' hn') ?_
    have hq'' := hq'.comp (fst _ encUnary)
    have hp'' := hp'.comp (fst _ encUnary)
    have hj'' := hj'.comp (fst _ encUnary)
    have hx'' := snd (encProd (encProd encUnary encUnary) encUnary) encUnary
    have lhs := unary_mod.comp ((unary_add.comp ((unary_div.comp (hp''.prod hq'')).prod
      (unary_mul.comp ((unary_mod.comp (hp''.prod hq'')).prod hx'')))).prod hq'')
    have rhs := unary_mod.comp ((unary_add.comp ((unary_div.comp (hj''.prod hq'')).prod
      (unary_mul.comp ((unary_mod.comp (hj''.prod hq'')).prod hx'')))).prod hq'')
    exact unary_decide_eq lhs rhs
  refine (ite' hcond hmap (const (encOut := encList (encList encUnary)) [])).of_enc_eq fun rp => ?_
  rcases rp with ⟨r, p⟩
  dsimp only [Function.comp_apply]
  by_cases hlt : p < q r ^ 2
  · have hcond_eq : decide (p < q r ^ 2) = true := decide_eq_true hlt
    simp only [hcond_eq, ↓reduceIte]
    rw [dite_eq_left hlt]
    refine congrArg (encList (encList encUnary)) ?_
    refine List.ext_getElem (by simp [allOverlapCoords]) fun j hj₁ hj₂ => ?_
    have hj_lt : j < p := by simpa [allOverlapCoords] using hj₁
    simp only [allOverlapCoords, List.getElem_map, List.getElem_finRange, List.getElem_range]
    change overlapCoords (concreteDesign (n r) (q r) (hq_prime r) (hnq r))
        ⟨p, hlt⟩ ⟨j, hj_lt⟩ = _
    rw [overlapCoords_concreteDesign_eq (hq_prime r) (hnq r) ⟨p, hlt⟩ ⟨j, hj_lt⟩]
    refine List.filter_congr fun x _ => ?_
    have hfin_div (k : Fin (q r ^ 2)) :
        (finProdFinEquiv.symm (Fin.cast (sq (q r)) k)).1.val = k.val / q r := by
      simp only [finProdFinEquiv, Fin.divNat]
      rfl
    have hfin_mod (k : Fin (q r ^ 2)) :
        (finProdFinEquiv.symm (Fin.cast (sq (q r)) k)).2.val = k.val % q r := by
      simp only [finProdFinEquiv, Fin.modNat]
      rfl
    simp only [hfin_div, hfin_mod, Fin.val_castLE]
  · simp [hlt]

end Cslib.Kolmogorov.KtNonBlackBox
