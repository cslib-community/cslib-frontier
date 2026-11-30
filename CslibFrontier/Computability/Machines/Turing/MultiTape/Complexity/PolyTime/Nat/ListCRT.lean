/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ChineseRemainder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.ModEq

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.ZMod.Basic

/-!
# Polynomial-Time Multi-Modulus Chinese Remainder Recombination

This module lifts two-modulus Chinese Remainder recombination (`Cslib.crtCombine`) to arbitrary
lists of residue-modulus pairs `(r, m)` via left folding, proving both arithmetic correctness for
pairwise coprime positive moduli and polynomial-time computability on binary-encoded lists.

## Main definitions

* `Turing.MultiTapeTM.ComputableInPolyTime.crtListStep`: single two-modulus recombination step
  used by both `crtList` and its polynomial-time certificate.
* `Turing.MultiTapeTM.ComputableInPolyTime.crtList`: folds `(r, m)` pairs into `(acc, M)`
  with `acc < M` and `acc ≡ r [MOD m]`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.crtList_spec`: correctness of `crtList` on
  pairwise coprime positive moduli.
* `Turing.MultiTapeTM.ComputableInPolyTime.crtList_fst_eq_chineseRemainderOfList_mod`:
  agreement of the canonical residue `(crtList pairs).1` with Mathlib's
  `Nat.chineseRemainderOfList` modulo the product of the moduli.
* `Turing.MultiTapeTM.ComputableInPolyTime.computableInPolyTime_crtList`: polynomial-time
  computability of `crtList` on `encList (encPair encNat encNat)`.
-/

public section

open Cslib Turing.MultiTapeTM

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Single left-fold step for `crtList`: leaves the accumulator `(acc, M)` unchanged if `p.2 = 0`,
and otherwise combines `(acc, M)` with `(p.1 % p.2, p.2)` via `Cslib.crtCombine`. -/
def crtListStep (st p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then st
  else (Cslib.crtCombine st.2 p.2 st.1 (p.1 % p.2) (BinaryGcd.modInv st.2 p.2), st.2 * p.2)

/-- Recombine a list of congruence pairs `(r, m)` into a single `(acc, M)` with `acc < M` and
`acc ≡ r [MOD m]` for pairwise coprime positive moduli `m`. -/
def crtList (pairs : List (ℕ × ℕ)) : ℕ × ℕ :=
  pairs.foldl crtListStep (0, 1)

/-- Correctness of `crtList`: for pairwise coprime positive moduli, `(crtList pairs).2` is the
product of the moduli, `(crtList pairs).1 < (crtList pairs).2`, and `(crtList pairs).1 ≡ r [MOD m]`
for every `(r, m) ∈ pairs`. -/
theorem crtList_spec (pairs : List (ℕ × ℕ))
    (hpos : ∀ p ∈ pairs, 0 < p.2)
    (hcop : pairs.Pairwise fun p q => Nat.Coprime p.2 q.2) :
    (crtList pairs).2 = (pairs.map Prod.snd).prod ∧
    (crtList pairs).1 < (crtList pairs).2 ∧
    ∀ p ∈ pairs, (crtList pairs).1 ≡ p.1 [MOD p.2] := by
  induction pairs using List.reverseRecOn with
  | nil =>
      simp [crtList]
  | append_singleton pairs q ih =>
      have hpos_prev : ∀ p ∈ pairs, 0 < p.2 := fun p hp => hpos p (List.mem_append_left _ hp)
      have hpos_q : 0 < q.2 := hpos q (List.mem_append_right _ (List.mem_singleton_self q))
      have hcop_split := List.pairwise_append.mp hcop
      have hcop_prev : pairs.Pairwise fun p₁ p₂ => Nat.Coprime p₁.2 p₂.2 := hcop_split.1
      have hcop_q : ∀ p ∈ pairs, Nat.Coprime p.2 q.2 :=
        fun p hp => hcop_split.2.2 p hp q (List.mem_singleton_self q)
      obtain ⟨hmod, hlt, hcong⟩ := ih hpos_prev hcop_prev
      have hcop_prod : Nat.Coprime (crtList pairs).2 q.2 := by
        rw [hmod]
        suffices ∀ l : List (ℕ × ℕ), (∀ p ∈ l, Nat.Coprime p.2 q.2) →
            Nat.Coprime (l.map Prod.snd).prod q.2 from this pairs hcop_q
        intro l
        induction l with
        | nil => intro _; simp
        | cons a tl ihtl =>
            intro h
            simp only [List.map_cons, List.prod_cons]
            exact (h a (List.mem_cons_self ..)).mul_left
              (ihtl fun p hp => h p (List.mem_cons_of_mem _ hp))
      have hinv : ((BinaryGcd.modInv (crtList pairs).2 q.2 : ℕ) : ZMod q.2) * (crtList pairs).2 =
        1 := by
        have h1 := BinaryGcd.mul_modInv_modEq_one hpos_q hcop_prod
        have h2 : (((crtList pairs).2 * BinaryGcd.modInv (crtList pairs).2 q.2 : ℕ) : ZMod q.2) =
          1 := by
          simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
        push_cast at h2
        rw [mul_comm]
        exact h2
      have hstep : crtList (pairs ++ [q]) =
          (Cslib.crtCombine (crtList pairs).2 q.2 (crtList pairs).1 (q.1 % q.2)
            (BinaryGcd.modInv (crtList pairs).2 q.2), (crtList pairs).2 * q.2) := by
        unfold crtList
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, crtListStep, hpos_q.ne',
          ↓reduceIte]
      rw [hstep]
      refine ⟨by simp [hmod], Cslib.crtCombine_lt hlt hpos_q _ _, ?_⟩
      intro p hp
      rcases List.mem_append.mp hp with hp_prev | hp_q
      · have hdvd : p.2 ∣ (crtList pairs).2 := by
          rw [hmod]
          exact List.dvd_prod (List.mem_map.mpr ⟨p, hp_prev, rfl⟩)
        exact ((Cslib.crtCombine_modEq_left ..).of_dvd hdvd).trans (hcong p hp_prev)
      · rw [List.mem_singleton.mp hp_q]
        exact (Cslib.crtCombine_modEq_right hpos_q hinv _ _).trans (Nat.mod_modEq q.1 q.2)

/-- Agreement of the canonical residue `(crtList pairs).1` with Mathlib's
`Nat.chineseRemainderOfList`: under pairwise coprimality and positivity of the moduli,
`(crtList pairs).1` equals the Mathlib residue reduced modulo `(pairs.map Prod.snd).prod`. -/
theorem crtList_fst_eq_chineseRemainderOfList_mod (pairs : List (ℕ × ℕ))
    (hpos : ∀ p ∈ pairs, 0 < p.2)
    (hcop : pairs.Pairwise fun p q => Nat.Coprime p.2 q.2) :
    (crtList pairs).1 =
      (Nat.chineseRemainderOfList Prod.fst Prod.snd pairs hcop).val %
        (pairs.map Prod.snd).prod := by
  obtain ⟨hmod, hlt, hcong⟩ := crtList_spec pairs hpos hcop
  set k := (Nat.chineseRemainderOfList Prod.fst Prod.snd pairs hcop).val
  have hk : ∀ p ∈ pairs, k ≡ p.1 [MOD p.2] :=
    (Nat.chineseRemainderOfList Prod.fst Prod.snd pairs hcop).property
  have hmodEq : ∀ (l : List (ℕ × ℕ)),
      l.Pairwise (fun p q => Nat.Coprime p.2 q.2) →
      (∀ p ∈ l, (crtList pairs).1 ≡ k [MOD p.2]) →
      (crtList pairs).1 ≡ k [MOD (l.map Prod.snd).prod] := by
    intro l hl hcl
    induction l with
    | nil =>
        simp [Nat.ModEq, Nat.mod_one]
    | cons a tl ih =>
        rw [List.pairwise_cons] at hl
        simp only [List.map_cons, List.prod_cons]
        have hcop_prod : Nat.Coprime a.2 (tl.map Prod.snd).prod := by
          have haux : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, Nat.Coprime a.2 p.2) →
              Nat.Coprime a.2 (l.map Prod.snd).prod := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons b bs ihbs =>
                intro h
                simp only [List.map_cons, List.prod_cons]
                exact (h b (List.mem_cons_self ..)).mul_right
                  (ihbs fun p hp => h p (List.mem_cons_of_mem _ hp))
          exact haux tl hl.1
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_prod).mp
          ⟨hcl a (List.mem_cons_self ..),
           ih hl.2 (fun p hp => hcl p (List.mem_cons_of_mem _ hp))⟩
  have hall : (crtList pairs).1 ≡ k [MOD (pairs.map Prod.snd).prod] :=
    hmodEq pairs hcop (fun p hp => (hcong p hp).trans (hk p hp).symm)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (hmod ▸ hlt)] at hall
  exact hall

/-- `crtList` is computable in polynomial time on binary-encoded lists of pairs. -/
theorem computableInPolyTime_crtList :
    ComputableInPolyTime crtList (encList (encPair encNat encNat)) (encPair encNat encNat) := by
  have hstep : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => crtListStep x.1 x.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat))
      (encPair encNat encNat) := by
    let enc := encPair (encPair encNat encNat) (encPair encNat encNat)
    have hst1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1) enc encNat := by fun_prop
    have hst2 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2) enc encNat := by fun_prop
    have hp1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1) enc encNat := by fun_prop
    have hp2 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2) enc encNat := by fun_prop
    have hinv := ComputableInPolyTime.binary_modInv' hst2 hp2
    have hcomb := ComputableInPolyTime.crtCombine' hst2 hp2 hst1
      (ComputableInPolyTime.binary_mod' hp1 hp2) hinv
    have hmul := ComputableInPolyTime.binary_mul' hst2 hp2
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hp2 (.const 0))
      (ComputableInPolyTime.fst _ _)
      (hcomb.prod hmul)
  have hinv_len : ∀ (l : List (ℕ × ℕ)),
      ((l.map fun p : ℕ × ℕ => max 1 p.2).prod).size ≤
        (encList (encPair encNat encNat) l).length + 1 := by
    intro l
    induction l with
    | nil => simp [Nat.size]
    | cons a tl ih =>
        have hmul_sz : ∀ x y : ℕ, (x * y).size ≤ x.size + y.size := fun x y => by
          by_cases hx : x = 0
          · simp [hx]
          by_cases hy : y = 0
          · simp [hy]
          rw [Nat.size_le]
          calc x * y < 2 ^ x.size * 2 ^ y.size :=
                Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)
            _ = 2 ^ (x.size + y.size) := (pow_add 2 _ _).symm
        have ha_sz : (max 1 a.2).size ≤ (encNat a.2).length + 1 := by
          by_cases ha0 : a.2 = 0
          · simp [ha0, Nat.size]
          · rw [max_eq_right (Nat.pos_of_ne_zero ha0)]
            have h1 : a.2.size ≤ (encNat a.2).length := by
              rw [length_encNat_eq_size]
            omega
        have hcons_len : (encNat a.2).length + 1 + (encList (encPair encNat encNat) tl).length ≤
            (encList (encPair encNat encNat) (a :: tl)).length := by
          enc_len
        have hstep1 := hmul_sz (max 1 a.2) ((tl.map fun p : ℕ × ℕ => max 1 p.2).prod)
        simp only [List.map_cons, List.prod_cons]
        omega
  unfold crtList
  refine (ComputableInPolyTime.foldl_spec
    (list := id) (init := fun _ => (0, 1)) (step := crtListStep)
    ComputableInPolyTime.id' (.const (0, 1)) hstep
    (invariant := fun _ consumed st =>
      st.1 < st.2 ∧ st.2 ≤ (consumed.map fun p : ℕ × ℕ => max 1 p.2).prod)
    (fun _ => ⟨by omega, by simp⟩)
    (fun _ consumed st q _ ⟨hst1, hst2⟩ => by
      dsimp only [crtListStep]
      split_ifs with hq0
      · refine ⟨hst1, hst2.trans ?_⟩
        simp [hq0]
      · have hqpos : 0 < q.2 := Nat.pos_of_ne_zero hq0
        refine ⟨Cslib.crtCombine_lt hst1 hqpos _ _, ?_⟩
        simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          max_eq_right (Nat.succ_le_of_lt hqpos)]
        exact Nat.mul_le_mul_right q.2 hst2)
    (size := fun l => 6 * (encList (encPair encNat encNat) l).length + 16)
    (PolyBounded.of_forall_le 16 1 fun l => by simp only [pow_one]; omega)
    (fun l consumed st hpref ⟨hst1, hst2⟩ => by
      have hprod_le : (consumed.map fun p : ℕ × ℕ => max 1 p.2).prod ≤
          (l.map fun p : ℕ × ℕ => max 1 p.2).prod := by
        rcases hpref with ⟨rest, rfl⟩
        simp only [List.map_append, List.prod_append]
        have hpos_rest : 1 ≤ (rest.map fun p : ℕ × ℕ => max 1 p.2).prod := by
          induction rest with
          | nil => simp
          | cons b tl ihtl =>
              simp only [List.map_cons, List.prod_cons]
              exact Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 b.2)) ihtl
        exact Nat.le_mul_of_pos_right _ hpos_rest
      have hst2_sz : st.2.size ≤ (encList (encPair encNat encNat) l).length + 1 :=
        (Nat.size_le_size (hst2.trans hprod_le)).trans (hinv_len l)
      have hst1_sz : st.1.size ≤ st.2.size := Nat.size_le_size hst1.le
      have h1 : (encNat st.1).length = st.1.size := length_encNat_eq_size st.1
      have h2 : (encNat st.2).length = st.2.size := length_encNat_eq_size st.2
      enc_len)).1

end Turing.MultiTapeTM.ComputableInPolyTime

end
