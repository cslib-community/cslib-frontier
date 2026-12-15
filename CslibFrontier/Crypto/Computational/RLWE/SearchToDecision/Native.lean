/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.LWE.Module.Native
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic

/-!
# Native Residue Arithmetic for PPT RLWE Search-to-Decision

Provides polynomial-time native residue arithmetic on `List ℕ` polynomials, CRT slot evaluation,
negacyclic inverse evaluation, deterministic root and Galois-exponent search, ciphertext
rerandomization, single-slot hybrid shifts, batch re-encoding, and unary bounded helpers used by
`CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Efficient`.
-/

@[expose] public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

attribute [local fun_prop] Turing.MultiTapeTM.computableInPolyTime_powMod

/-- Native `d × d` negacyclic rotation matrix `rotMatrix a` modulo `q` as a list of `d` residue
rows of length `d`. -/
def rotMatrixResidues (d q : ℕ) (a : List ℕ) : List (List ℕ) :=
  (List.range d).map fun i =>
    (List.range d).map fun j =>
      if j ≤ i then a.getD (i - j) 0 % q
      else (q - a.getD (d + i - j) 0 % q) % q

/-- Re-encode `n_samp` polynomial mask/body residue lists into the canonical
`ModuleLWE.encodeSample` word format of `encodeRLWEBatch`. -/
def encodeRLWEBatchResidues (d q : ℕ) (aRes bRes : List (List ℕ)) : List Bool :=
  (encProd encBits (encList encNat))
    (encList (encList encNat) (aRes.map (rotMatrixResidues d q)).flatten, bRes.flatten)

/-- Decode an `encodeRLWEBatch` word into the `n_samp` mask residue lists and `n_samp` body
residue lists of degree `d`. -/
def decodeRLWEBatchResidues (n_samp d : ℕ) (word : List Bool) : List (List ℕ) × List (List ℕ) :=
  let decoded := ModuleLWE.sampleDecoder.decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode decoded.1
  ((ModuleLWE.entryResidues n_samp 1 d rows).map (fun l => l.headD []),
    ModuleLWE.chunkResidues n_samp d decoded.2)

@[fun_prop]
theorem computableInPolyTime_rotMatrixResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {a : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => rotMatrixResidues (d x) (q x) (a x)) enc encPolyVecResidues := by
  unfold rotMatrixResidues
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_encodeRLWEBatchResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {aRes bRes : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime aRes enc encPolyVecResidues)
    (hb : ComputableInPolyTime bRes enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => encodeRLWEBatchResidues (d x) (q x) (aRes x) (bRes x))
      enc encBits := by
  unfold encodeRLWEBatchResidues
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_decodeRLWEBatchResidues {α : Type} {enc : α ↪ List Bool}
    {n_samp d : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n_samp enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun x => decodeRLWEBatchResidues (n_samp x) (d x) (word x))
      enc (encProd encPolyVecResidues encPolyVecResidues) := by
  unfold decodeRLWEBatchResidues
  realize_ppt

/-- Scalar multiplication modulo `q` on a residue list. -/
def scalarMulResidues (q c : ℕ) (a : List ℕ) : List ℕ :=
  a.map fun x => c * x % q

theorem scalarMulResidues_polyResidues {d q : ℕ} (c : ZMod q) (a : Fin d → ZMod q) :
    scalarMulResidues q c.val (polyResidues a) = polyResidues (c • a) := by
  apply List.ext_getElem (by simp [scalarMulResidues, polyResidues]) fun i hi _ => ?_
  simp [scalarMulResidues, polyResidues, ZMod.val_mul]

@[fun_prop]
theorem computableInPolyTime_scalarMulResidues {α : Type} {enc : α ↪ List Bool}
    {q c : α → ℕ} {a : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hc : ComputableInPolyTime c enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => scalarMulResidues (q x) (c x) (a x)) enc (encList encNat) := by
  unfold scalarMulResidues
  realize_ppt

/-- CRT slot evaluation of a degree-`< d` polynomial `a` at root `ζ` and slot `j` modulo `q`. -/
def crtEvalSlot (d q ζ j : ℕ) (a : List ℕ) : ℕ :=
  ((List.range d).map fun i => a.getD i 0 * powMod q ζ ((2 * j + 1) * i)).sum % q

theorem crtEvalSlot_lt {q : ℕ} (hq : 0 < q) (d ζ j : ℕ) (a : List ℕ) :
    crtEvalSlot d q ζ j a < q :=
  Nat.mod_lt _ hq

theorem natCast_crtEvalSlot {m q : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m))
    (j : Fin (2 ^ m)) :
    ((crtEvalSlot (2 ^ m) q ζ.val j.val (polyResidues a.coeffs) : ℕ) : ZMod q) =
      negacyclicCRTEquiv ζ hprim a j := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  rw [crtEvalSlot, ZMod.natCast_mod, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum,
    negacyclicCRTEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some, Nat.cast_mul, ZMod.natCast_zmod_val, natCast_powMod hq, ← pow_mul]

@[fun_prop]
theorem computableInPolyTime_crtEvalSlot {α : Type} {enc : α ↪ List Bool}
    {d q ζ j : α → ℕ} {a : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hj : ComputableInPolyTime j enc encUnary)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => crtEvalSlot (d x) (q x) (ζ x) (j x) (a x)) enc encNat := by
  unfold crtEvalSlot
  realize_ppt

/-- Inverse CRT transformation `negacyclicInvEval` on residue lists of length `d` modulo prime
`q`. -/
def negacyclicInvEvalResidues (d q ζ : ℕ) (y : List ℕ) : List ℕ :=
  let invD := powMod q d (q - 2)
  let invZ := powMod q ζ (q - 2)
  let zSq := ζ * ζ % q
  (List.range d).map fun i =>
    let negI := if i = 0 then 0 else d - i
    let dftVal := ((List.range d).map fun j => y.getD j 0 * powMod q zSq (j * negI)).sum % q
    (invD * powMod q invZ i % q * dftVal) % q

private theorem two_pow_lt_of_isPrimitiveRoot {m q : ℕ} [Fact q.Prime] {ζ : ZMod q}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) :
    2 * 2 ^ m ∣ q - 1 ∧ 2 ^ m < q ∧ ζ ≠ 0 := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hζ0 : ζ ≠ 0 := by
    intro h0
    have hpow := hprim.pow_eq_one
    rw [h0, zero_pow (by positivity)] at hpow
    exact zero_ne_one hpow
  have hdvd : 2 * 2 ^ m ∣ q - 1 :=
    hprim.dvd_of_pow_eq_one (q - 1) (ZMod.pow_card_sub_one_eq_one hζ0)
  have hle : 2 * 2 ^ m ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq2) hdvd
  exact ⟨hdvd, by have := Nat.one_le_pow m 2 (by norm_num); omega, hζ0⟩

theorem negacyclicInvEvalResidues_eq {m q : ℕ} [Fact q.Prime] {ζ : ZMod q}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (y : Fin (2 ^ m) → ZMod q) :
    negacyclicInvEvalResidues (2 ^ m) q ζ.val (List.ofFn fun j => (y j).val) =
      polyResidues (negacyclicInvEval ζ y).coeffs := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  obtain ⟨_, hlt, hζ0⟩ := two_pow_lt_of_isPrimitiveRoot hprim
  have hdpos : 0 < 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hd_ne : ((2 ^ m : ℕ) : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 ^ m := (ZMod.natCast_eq_zero_iff (2 ^ m) q).mp h
    exact absurd (Nat.le_of_dvd hdpos hdvd) (not_le_of_gt hlt)
  have hinvD : (powMod q (2 ^ m) (q - 2) : ZMod q) = ((2 ^ m : ℕ) : ZMod q)⁻¹ := by
    have hval : ((2 ^ m : ℕ) : ZMod q).val = 2 ^ m := ZMod.val_natCast_of_lt hlt
    simpa only [hval] using powMod_sub_two_zmod ((2 ^ m : ℕ) : ZMod q) hd_ne
  have hinvZ : (powMod q ζ.val (q - 2) : ZMod q) = ζ⁻¹ := powMod_sub_two_zmod ζ hζ0
  apply List.ext_getElem (by simp [negacyclicInvEvalResidues, polyResidues]) fun i hi _ => ?_
  have him : i < 2 ^ m := by simpa [negacyclicInvEvalResidues] using hi
  let fi : Fin (2 ^ m) := ⟨i, him⟩
  have hneg : (-fi).val = if i = 0 then 0 else 2 ^ m - i := by
    rw [Fin.val_neg]
    by_cases hi0 : i = 0
    · simp [fi, hi0]
    · simp [fi, hi0]
  simp only [negacyclicInvEvalResidues, List.getElem_map, List.getElem_range, polyResidues,
    List.getElem_ofFn, negacyclicInvEval]
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod]
  congr 1
  rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, hinvD, natCast_powMod hq,
    hinvZ, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum]
  have hdft :
      (∑ j : Fin (2 ^ m),
          (((List.ofFn fun j => (y j).val).getD j.val 0 *
            powMod q (ζ.val * ζ.val % q) (j.val * if i = 0 then 0 else 2 ^ m - i) : ℕ) :
              ZMod q)) =
        dft (ζ ^ 2) y (-fi) := by
    rw [dft]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.cast_mul, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some, ZMod.natCast_zmod_val, natCast_powMod hq, ZMod.natCast_mod, hneg, sq]
  rw [hdft]
  norm_cast

@[fun_prop]
theorem computableInPolyTime_negacyclicInvEvalResidues {α : Type} {enc : α ↪ List Bool}
    {d q ζ : α → ℕ} {y : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hy : ComputableInPolyTime y enc (encList encNat)) :
    ComputableInPolyTime (fun x => negacyclicInvEvalResidues (d x) (q x) (ζ x) (y x))
      enc (encList encNat) := by
  unfold negacyclicInvEvalResidues
  realize_ppt

/-- Deterministically find the smallest primitive `(2 * d)`-th root of unity in `ZMod q` (as a
natural `< q`) by scanning `List.range q` for `powMod q x d = q - 1`. -/
def findNegacyclicRoot (d q : ℕ) : ℕ :=
  ((List.range q).filter fun x => decide (powMod q x d = q - 1)).headD 0

theorem findNegacyclicRoot_spec {m q : ℕ} [Fact q.Prime] (hsplit : 2 * 2 ^ m ∣ q - 1) :
    findNegacyclicRoot (2 ^ m) q < q ∧
      IsPrimitiveRoot ((findNegacyclicRoot (2 ^ m) q : ℕ) : ZMod q) (2 * 2 ^ m) := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hqne2 : q ≠ 2 := by
    intro h
    subst h
    have hdvd : 2 * 2 ^ m ∣ 1 := hsplit
    have := Nat.le_of_dvd Nat.one_pos hdvd
    have := Nat.one_le_pow m 2 (by norm_num)
    omega
  obtain ⟨ζ, _, hζpow⟩ := exists_negacyclic_root (m := m) (q := q) hsplit
  have hζ_mem : ζ.val ∈ (List.range q).filter fun x => decide (powMod q x (2 ^ m) = q - 1) := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨ZMod.val_lt ζ, ?_⟩
    rw [decide_eq_true_eq]
    have heq : ((powMod q ζ.val (2 ^ m) : ℕ) : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
      rw [natCast_powMod hq, ZMod.natCast_zmod_val, hζpow, Nat.cast_sub (by omega),
        ZMod.natCast_self, zero_sub, Nat.cast_one]
    have hlt1 : powMod q ζ.val (2 ^ m) < q := by
      rw [powMod_of_ne_zero hq]
      exact Nat.mod_lt _ (NeZero.pos q)
    have hlt2 : q - 1 < q := Nat.sub_lt (NeZero.pos q) Nat.one_pos
    simpa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] using congrArg ZMod.val heq
  have hne : ((List.range q).filter fun x => decide (powMod q x (2 ^ m) = q - 1)) ≠ [] :=
    List.ne_nil_of_mem hζ_mem
  have hhead_mem : findNegacyclicRoot (2 ^ m) q ∈
      (List.range q).filter fun x => decide (powMod q x (2 ^ m) = q - 1) := by
    rw [findNegacyclicRoot, List.headD_eq_head?_getD]
    cases hl : ((List.range q).filter fun x => decide (powMod q x (2 ^ m) = q - 1)) with
    | nil => exact absurd hl hne
    | cons a as => simp
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hhead_mem
  refine ⟨hhead_mem.1, negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one hqne2 ?_⟩
  rw [← natCast_powMod hq, hhead_mem.2, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
    Nat.cast_one]

@[fun_prop]
theorem computableInPolyTime_findNegacyclicRoot {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => findNegacyclicRoot (d x) (q x)) enc encNat := by
  unfold findNegacyclicRoot
  realize_ppt

/-- Native residue-list computation of `galoisAutomorph k hk`. -/
def galoisAutomorphResidues (d q k : ℕ) (p : List ℕ) : List ℕ :=
  (List.range d).map fun i =>
    ((List.range d).map fun j =>
      if (j * k) % d = i then
        if (j * k / d) % 2 = 0 then p.getD j 0 % q
        else (q - p.getD j 0 % q) % q
      else 0).sum % q

theorem galoisAutomorphResidues_polyResidues {d q : ℕ} [NeZero q] (k : ℕ) (hk : Odd k)
    (p : Negacyclic (ZMod q) d) :
    galoisAutomorphResidues d q k (polyResidues p.coeffs) =
      polyResidues (galoisAutomorph k hk p).coeffs := by
  apply List.ext_getElem (by simp [galoisAutomorphResidues, polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [galoisAutomorphResidues] using hi
  simp only [galoisAutomorphResidues, List.getElem_map, List.getElem_range, polyResidues,
    List.getElem_ofFn, coeffs_galoisAutomorph_eq_sum]
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod]
  congr 1
  rw [List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
    Option.getD_some, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  split_ifs with hmod hpar
  · rw [← Nat.mod_add_div (j.val * k / d) 2, hpar, zero_add, pow_mul, neg_one_sq, one_pow,
      one_mul, ZMod.natCast_zmod_val]
  · have hodd : (j.val * k / d) % 2 = 1 := by omega
    rw [← Nat.div_add_mod (j.val * k / d) 2, hodd, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul, pow_one, neg_one_mul]
    have hval := ZMod.neg_val (p.coeffs j)
    rw [← ZMod.natCast_zmod_val (-p.coeffs j), hval]
    split_ifs with hz
    · simp [hz]
    · rw [Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos q) (ZMod.val_pos.mpr hz))]
  · simp

@[fun_prop]
theorem computableInPolyTime_galoisAutomorphResidues {α : Type} {enc : α ↪ List Bool}
    {d q k : α → ℕ} {p : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime (fun x => galoisAutomorphResidues (d x) (q x) (k x) (p x))
      enc (encList encNat) := by
  unfold galoisAutomorphResidues
  realize_ppt

/-- Deterministically find an odd `k < 2 * d` mapping slot `i` to slot `j` under `slotPerm d`. -/
def findGaloisK (d i j : ℕ) : ℕ :=
  ((List.range (2 * d)).filter fun k =>
    decide (k % 2 = 1 ∧ ((2 * i + 1) * k % (2 * d)) / 2 = j)).headD 1

theorem findGaloisK_spec (m : ℕ) (i j : Fin (2 ^ m)) :
    Odd (findGaloisK (2 ^ m) i.val j.val) ∧
      slotPerm (2 ^ m) (findGaloisK (2 ^ m) i.val j.val) i = j := by
  obtain ⟨k, hk_odd, hk_lt, hslot⟩ := galois_transitive_on_slots m i j
  have hmem : k ∈ (List.range (2 * 2 ^ m)).filter fun k =>
      decide (k % 2 = 1 ∧ ((2 * i.val + 1) * k % (2 * 2 ^ m)) / 2 = j.val) := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨hk_lt, Nat.odd_iff.mp hk_odd, ?_⟩
    simpa [slotPerm] using congrArg Fin.val hslot
  have hne : ((List.range (2 * 2 ^ m)).filter fun k =>
      decide (k % 2 = 1 ∧ ((2 * i.val + 1) * k % (2 * 2 ^ m)) / 2 = j.val)) ≠ [] :=
    List.ne_nil_of_mem hmem
  have hhead : findGaloisK (2 ^ m) i.val j.val ∈ (List.range (2 * 2 ^ m)).filter fun k =>
      decide (k % 2 = 1 ∧ ((2 * i.val + 1) * k % (2 * 2 ^ m)) / 2 = j.val) := by
    rw [findGaloisK, List.headD_eq_head?_getD]
    cases hl : (List.range (2 * 2 ^ m)).filter fun k =>
        decide (k % 2 = 1 ∧ ((2 * i.val + 1) * k % (2 * 2 ^ m)) / 2 = j.val) with
    | nil => exact absurd hl hne
    | cons a as => simp
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hhead
  exact ⟨Nat.odd_iff.mpr hhead.2.1, Fin.ext hhead.2.2⟩

@[fun_prop]
theorem computableInPolyTime_findGaloisK {α : Type} {enc : α ↪ List Bool}
    {d i j : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => findGaloisK (d x) (i x) (j x)) enc encUnary := by
  unfold findGaloisK
  realize_ppt

/-- Native residue-list computation of `rlweRerandomize`. -/
def rlweRerandomizeResidues (d q : ℕ) (s' a b : List ℕ) : List ℕ × List ℕ :=
  (a.map (· % q), addResidues q b (negacyclicMulResidues d q a s'))

theorem rlweRerandomizeResidues_eq {d q : ℕ} [NeZero q]
    (s' : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    rlweRerandomizeResidues d q (polyResidues s'.coeffs)
        (polyResidues ct.mask.coeffs) (polyResidues ct.body.coeffs) =
      (polyResidues (rlweRerandomize s' ct).mask.coeffs,
        polyResidues (rlweRerandomize s' ct).body.coeffs) := by
  have hmask : (polyResidues ct.mask.coeffs).map (· % q) = polyResidues ct.mask.coeffs := by
    apply List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    simp [polyResidues, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hmul : negacyclicMulResidues d q (polyResidues ct.mask.coeffs) (polyResidues s'.coeffs) =
      polyResidues (ct.mask * s').coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (NeZero.pos q) ct.mask.coeffs s'.coeffs
  rw [rlweRerandomizeResidues, hmask, hmul, addResidues_polyResidues]
  rfl

@[fun_prop]
theorem computableInPolyTime_rlweRerandomizeResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {s' a b : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s' enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc (encList encNat)) :
    ComputableInPolyTime (fun x => rlweRerandomizeResidues (d x) (q x) (s' x) (a x) (b x))
      enc (encProd (encList encNat) (encList encNat)) := by
  unfold rlweRerandomizeResidues
  realize_ppt

/-- Native residue-list computation of `rlweSlotShiftDet`. -/
def rlweSlotShiftDetResidues (d q ζ i₀ g r : ℕ) (u a b : List ℕ) : List ℕ × List ℕ :=
  let rVec := (List.range d).map fun j => if j = i₀ then r % q else 0
  let uVec := (List.range d).map fun j => if j < i₀ then u.getD j 0 % q else 0
  let rPoly := negacyclicInvEvalResidues d q ζ rVec
  let uPoly := negacyclicInvEvalResidues d q ζ uVec
  (addResidues q a rPoly,
    addResidues q (addResidues q b (scalarMulResidues q (g % q) rPoly)) uPoly)

theorem rlweSlotShiftDetResidues_eq {m q : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (i₀ : Fin (2 ^ m)) (g r : ZMod q)
    (u : Fin (2 ^ m) → ZMod q) (ct : Ciphertext (2 ^ m) q) :
    rlweSlotShiftDetResidues (2 ^ m) q ζ.val i₀.val g.val r.val
        (polyResidues u) (polyResidues ct.mask.coeffs) (polyResidues ct.body.coeffs) =
      (polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).mask.coeffs,
        polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).body.coeffs) := by
  have hrVec : ((List.range (2 ^ m)).map fun j => if j = i₀.val then r.val % q else 0) =
      List.ofFn fun j : Fin (2 ^ m) => (Pi.single (M := fun _ => ZMod q) i₀ r j).val := by
    apply List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      Nat.mod_eq_of_lt (ZMod.val_lt r)]
    by_cases hij : j = i₀.val
    · simp only [hij, ↓reduceIte, Pi.single_eq_same]
    · have hjne : (⟨j, by simpa using hj⟩ : Fin (2 ^ m)) ≠ i₀ :=
        fun h => hij (congrArg Fin.val h)
      simp only [hij, ↓reduceIte, Pi.single_eq_of_ne hjne, ZMod.val_zero]
  have huVec : ((List.range (2 ^ m)).map fun j =>
        if j < i₀.val then (polyResidues u).getD j 0 % q else 0) =
      List.ofFn fun j : Fin (2 ^ m) => (if j.val < i₀.castSucc.val then u j else 0).val := by
    apply List.ext_getElem (by simp) fun j hj _ => ?_
    have hjm : j < 2 ^ m := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, polyResidues,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjm, ↓reduceDIte, Option.getD_some,
      Nat.mod_eq_of_lt (ZMod.val_lt _), Fin.val_castSucc]
    split_ifs <;> simp
  have hrPoly : negacyclicInvEvalResidues (2 ^ m) q ζ.val
      ((List.range (2 ^ m)).map fun j => if j = i₀.val then r.val % q else 0) =
      polyResidues ((negacyclicCRTEquiv ζ hprim).symm (Pi.single i₀ r)).coeffs := by
    rw [hrVec, negacyclicInvEvalResidues_eq hprim, negacyclicCRTEquiv_symm_apply]
  have huPoly : negacyclicInvEvalResidues (2 ^ m) q ζ.val
      ((List.range (2 ^ m)).map fun j =>
        if j < i₀.val then (polyResidues u).getD j 0 % q else 0) =
      polyResidues ((negacyclicCRTEquiv ζ hprim).symm fun j =>
        if j.val < i₀.castSucc.val then u j else 0).coeffs := by
    rw [huVec, negacyclicInvEvalResidues_eq hprim, negacyclicCRTEquiv_symm_apply]
  simp only [rlweSlotShiftDetResidues, rlweSlotShiftDet, hrPoly, huPoly,
    Nat.mod_eq_of_lt (ZMod.val_lt g)]
  refine Prod.ext (addResidues_polyResidues _ _) ?_
  dsimp only
  have h1 : addResidues q (polyResidues ct.body.coeffs)
      (scalarMulResidues q g.val
        (polyResidues ((negacyclicCRTEquiv ζ hprim).symm (Pi.single i₀ r)).coeffs)) =
      polyResidues (ct.body + g • (negacyclicCRTEquiv ζ hprim).symm (Pi.single i₀ r)).coeffs := by
    rw [scalarMulResidues_polyResidues, ← Negacyclic.coeffs_smul, addResidues_polyResidues,
      ← Negacyclic.coeffs_add]
  rw [h1, addResidues_polyResidues, ← Negacyclic.coeffs_add]

@[fun_prop]
theorem computableInPolyTime_rlweSlotShiftDetResidues {α : Type} {enc : α ↪ List Bool}
    {d q ζ i₀ g r : α → ℕ} {u a b : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hi₀ : ComputableInPolyTime i₀ enc encUnary)
    (hg : ComputableInPolyTime g enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hu : ComputableInPolyTime u enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => rlweSlotShiftDetResidues (d x) (q x) (ζ x) (i₀ x) (g x) (r x) (u x) (a x) (b x))
      enc (encProd (encList encNat) (encList encNat)) := by
  unfold rlweSlotShiftDetResidues
  realize_ppt

/-- Deterministic batch transformation of an `n_samp`-sample residue batch `(aRes, bRes)` in
`rlweS2DTrial`, given sampled `s' : List ℕ` (len `d`), `r : List ℕ` (len `n_samp`), and
`u : List ℕ` (len `n_samp * d`). -/
def rlweTrialTransformResidues (d q ζ i₀ k g : ℕ) (s' r u : List ℕ)
    (aRes bRes : List (List ℕ)) : List Bool :=
  let g' := (g + crtEvalSlot d q ζ i₀ s') % q
  let cts := (List.range aRes.length).map fun t =>
    let a₁ := galoisAutomorphResidues d q k (aRes.getD t [])
    let b₁ := galoisAutomorphResidues d q k (bRes.getD t [])
    let ab₂ := rlweRerandomizeResidues d q s' a₁ b₁
    let u_t := (u.drop (t * d)).take d
    rlweSlotShiftDetResidues d q ζ i₀ g' (r.getD t 0) u_t ab₂.1 ab₂.2
  encodeRLWEBatchResidues d q (cts.map Prod.fst) (cts.map Prod.snd)

@[fun_prop]
theorem computableInPolyTime_rlweTrialTransformResidues {α : Type} {enc : α ↪ List Bool}
    {d q ζ i₀ k g : α → ℕ} {s' r u : α → List ℕ} {aRes bRes : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hi₀ : ComputableInPolyTime i₀ enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary)
    (hs' : ComputableInPolyTime s' enc (encList encNat))
    (hr : ComputableInPolyTime r enc (encList encNat))
    (hu : ComputableInPolyTime u enc (encList encNat))
    (ha : ComputableInPolyTime aRes enc encPolyVecResidues)
    (hb : ComputableInPolyTime bRes enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => rlweTrialTransformResidues (d x) (q x) (ζ x) (i₀ x) (k x) (g x)
        (s' x) (r x) (u x) (aRes x) (bRes x))
      enc encBits := by
  unfold rlweTrialTransformResidues
  realize_ppt

/-- Deterministic argmax over `g ∈ [0, q)` maximizing `counts.getD g 0`. -/
def maxCountGuess (q : ℕ) (counts : List ℕ) : ℕ :=
  ((List.range q).filter fun g =>
    (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0)).headD 0

theorem maxCountGuess_lt {q : ℕ} (hq : 0 < q) (counts : List ℕ) :
    maxCountGuess q counts < q := by
  obtain ⟨gmax, hgmax, hmax⟩ := Finset.exists_max_image (Finset.range q)
    (fun g => counts.getD g 0) ⟨0, Finset.mem_range.mpr hq⟩
  have hmem : gmax ∈ (List.range q).filter fun g =>
      (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0) := by
    rw [List.mem_filter, List.mem_range, List.all_eq_true]
    exact ⟨Finset.mem_range.mp hgmax, fun g' hg' =>
      decide_eq_true (hmax g' (Finset.mem_range.mpr (List.mem_range.mp hg')))⟩
  have hne : ((List.range q).filter fun g =>
      (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0)) ≠ [] :=
    List.ne_nil_of_mem hmem
  have hhead : maxCountGuess q counts ∈ (List.range q).filter fun g =>
      (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0) := by
    rw [maxCountGuess, List.headD_eq_head?_getD]
    cases hl : (List.range q).filter fun g =>
        (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0) with
    | nil => exact absurd hl hne
    | cons a as => simp
  exact List.mem_range.mp (List.mem_filter.mp hhead).1

theorem maxCountGuess_eq_of_strict_max {q : ℕ} (_hq : 0 < q) (counts : List ℕ)
    {g₀ : ℕ} (hg₀ : g₀ < q) (hstrict : ∀ g < q, g ≠ g₀ → counts.getD g 0 < counts.getD g₀ 0) :
    maxCountGuess q counts = g₀ := by
  have hmem : g₀ ∈ (List.range q).filter fun g =>
      (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0) := by
    rw [List.mem_filter, List.mem_range, List.all_eq_true]
    refine ⟨hg₀, fun g' hg' => decide_eq_true ?_⟩
    by_cases heq : g' = g₀
    · subst heq; exact le_rfl
    · exact (hstrict g' (List.mem_range.mp hg') heq).le
  have hne : ((List.range q).filter fun g =>
      (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0)) ≠ [] :=
    List.ne_nil_of_mem hmem
  have hhead : maxCountGuess q counts ∈ (List.range q).filter fun g =>
      (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0) := by
    rw [maxCountGuess, List.headD_eq_head?_getD]
    cases hl : (List.range q).filter fun g =>
        (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0) with
    | nil => exact absurd hl hne
    | cons a as => simp
  rw [List.mem_filter, List.mem_range, List.all_eq_true] at hhead
  by_contra hne_g
  have hle : counts.getD g₀ 0 ≤ counts.getD (maxCountGuess q counts) 0 :=
    decide_eq_true_eq.mp (hhead.2 g₀ (List.mem_range.mpr hg₀))
  have hlt := hstrict (maxCountGuess q counts) hhead.1 hne_g
  omega

@[fun_prop]
theorem computableInPolyTime_maxCountGuess {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {counts : α → List ℕ}
    (_hq : ComputableInPolyTime q enc encUnary)
    (hcounts : ComputableInPolyTime counts enc (encList encUnary)) :
    ComputableInPolyTime (fun x => maxCountGuess (q x) (counts x)) enc encUnary := by
  unfold maxCountGuess
  realize_ppt

/-- Boolean equality between natural numbers used as a unary-to-binary helper. -/
def eqUnaryNat (j n : ℕ) : Bool := j == n

@[fun_prop]
theorem computableInPolyTime_eqUnaryNat {α : Type} {enc : α ↪ List Bool}
    {j n : α → ℕ} (hj : ComputableInPolyTime j enc encUnary)
    (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun x => eqUnaryNat (j x) (n x)) enc encBool :=
  ComputableInPolyTime.beq (ComputableInPolyTime.unary_to_binary.comp hj) hn

/-- Convert a natural number modulo `d` into unary by scanning `List.range d`. -/
def toUnaryBounded (d i : ℕ) : ℕ :=
  ((List.range d).filter fun j => eqUnaryNat j (i % d)).headD 0

theorem toUnaryBounded_eq {d i : ℕ} (hd : 0 < d) : toUnaryBounded d i = i % d := by
  have hlt : i % d < d := Nat.mod_lt i hd
  have hmem : i % d ∈ (List.range d).filter fun j => eqUnaryNat j (i % d) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨hlt, by simp [eqUnaryNat]⟩
  have hne : ((List.range d).filter fun j => eqUnaryNat j (i % d)) ≠ [] :=
    List.ne_nil_of_mem hmem
  cases hl : (List.range d).filter fun j => eqUnaryNat j (i % d) with
  | nil => exact absurd hl hne
  | cons a as =>
    have ha : a ∈ (List.range d).filter fun j => eqUnaryNat j (i % d) := by rw [hl]; simp
    have hval : toUnaryBounded d i = a := by
      rw [toUnaryBounded, hl]
      rfl
    have heq := (List.mem_filter.mp ha).2
    rw [hval]
    simpa [eqUnaryNat] using heq

@[fun_prop]
theorem computableInPolyTime_toUnaryBounded {α : Type} {enc : α ↪ List Bool}
    {d i : α → ℕ} (hd : ComputableInPolyTime d enc encUnary)
    (_hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => toUnaryBounded (d x) (i x)) enc encUnary := by
  unfold toUnaryBounded
  realize_ppt

end Cslib.Crypto.RLWE
