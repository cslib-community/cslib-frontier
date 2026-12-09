/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPrime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Tactic.Ring

/-!
# Linear-space modular exponentiation and prime-window CRT cofactors

Shared `Turing.MultiTapeTM.ComputableInSpace` primitives for modular arithmetic in binary length:

* `Turing.MultiTapeTM.ComputableInSpace.powModGuarded_inSpace` / `budget_powModGuarded`:
  guarded binary modular exponentiation `if p = 0 then 0 else a ^ e % p` via repeated squaring in
  space `O(|encNat p| + |encNat a| + |encNat e|)`.
* `Turing.MultiTapeTM.ComputableInSpace.primeWindowCofactorMod_inSpace` /
  `budget_primeWindowCofactorMod`: prime-window CRT cofactor
  `if p = 0 then 0 else (∏ r ∈ (Finset.range (Y + 1)).filter (·.Prime ∧ L < · ∧ · ≠ p), r) % p`
  in space `O(|encNat Y| + |encNat L| + |encNat p|)`.

## Main results

* `Turing.MultiTapeTM.ComputableInSpace.powModGuarded_inSpace`
* `Turing.MultiTapeTM.ComputableInSpace.budget_powModGuarded`
* `Turing.MultiTapeTM.ComputableInSpace.primeWindowCofactorMod_inSpace`
* `Turing.MultiTapeTM.ComputableInSpace.budget_primeWindowCofactorMod`
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpace

/-! ### Binary modular exponentiation in linear space -/

private structure PowModState where
  p : ℕ
  base : ℕ
  exp : ℕ
  acc : ℕ

private instance : Inhabited PowModState := ⟨⟨0, 0, 0, 0⟩⟩

private enc_structure encPowModState : PowModState where
  p : encNat, base : encNat, exp : encNat, acc : encNat

private def powModStep (s : PowModState) : PowModState :=
  if s.exp = 0 then s
  else
    let acc' := if s.exp % 2 = 1 then (s.acc * s.base) % s.p else s.acc
    ⟨s.p, (s.base * s.base) % s.p, s.exp / 2, acc'⟩

private theorem powModStep_inv (s : PowModState) :
    ((powModStep s).acc * (powModStep s).base ^ (powModStep s).exp) % s.p =
      (s.acc * s.base ^ s.exp) % s.p ∧ (powModStep s).p = s.p ∧
      (powModStep s).exp = s.exp / 2 := by
  unfold powModStep
  by_cases h0 : s.exp = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, and_true]
    have hdiv := Nat.div_add_mod s.exp 2
    have hsq : (s.base * s.base % s.p) ^ (s.exp / 2) % s.p =
        (s.base ^ 2) ^ (s.exp / 2) % s.p := by
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, sq]
    by_cases hodd : s.exp % 2 = 1
    · rw [ite_eq_left hodd]
      have hexp : s.exp = 2 * (s.exp / 2) + 1 := by omega
      have hpow : s.base ^ s.exp = s.base * (s.base ^ 2) ^ (s.exp / 2) := by
        conv_lhs => rw [hexp, pow_succ, pow_mul]
        ring
      calc (s.acc * s.base % s.p * (s.base * s.base % s.p) ^ (s.exp / 2)) % s.p
          = ((s.acc * s.base % s.p) % s.p *
              ((s.base * s.base % s.p) ^ (s.exp / 2) % s.p)) % s.p := Nat.mul_mod _ _ _
        _ = (s.acc * s.base % s.p * ((s.base ^ 2) ^ (s.exp / 2) % s.p)) % s.p := by
              rw [Nat.mod_mod, hsq]
        _ = (s.acc * s.base * (s.base ^ 2) ^ (s.exp / 2)) % s.p := (Nat.mul_mod _ _ _).symm
        _ = (s.acc * s.base ^ s.exp) % s.p := by rw [hpow]; ring_nf
    · rw [ite_eq_right hodd]
      have hexp : s.exp = 2 * (s.exp / 2) := by omega
      have hpow : s.base ^ s.exp = (s.base ^ 2) ^ (s.exp / 2) := by
        conv_lhs => rw [hexp, pow_mul]
      calc (s.acc * (s.base * s.base % s.p) ^ (s.exp / 2)) % s.p
          = (s.acc % s.p * ((s.base * s.base % s.p) ^ (s.exp / 2) % s.p)) % s.p :=
              Nat.mul_mod _ _ _
        _ = (s.acc % s.p * ((s.base ^ 2) ^ (s.exp / 2) % s.p)) % s.p := by rw [hsq]
        _ = (s.acc * (s.base ^ 2) ^ (s.exp / 2)) % s.p := (Nat.mul_mod _ _ _).symm
        _ = (s.acc * s.base ^ s.exp) % s.p := by rw [hpow]

private theorem iterate_powModStep_props (s : PowModState) (k : ℕ) :
    ((powModStep^[k] s).acc * (powModStep^[k] s).base ^ (powModStep^[k] s).exp) % s.p =
      (s.acc * s.base ^ s.exp) % s.p ∧ (powModStep^[k] s).p = s.p ∧
      (powModStep^[k] s).exp = s.exp / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := powModStep_inv (powModStep^[k] s)
    rw [ih.2.1] at h
    exact ⟨h.1.trans ih.1, h.2.1, by rw [h.2.2, ih.2.2, Nat.div_div_eq_div_mul, pow_succ]⟩

private theorem iterate_powModStep_lt {p a e : ℕ} (hp : 0 < p) (k : ℕ) :
    (powModStep^[k] ⟨p, a % p, e, 1 % p⟩).base < p ∧
      (powModStep^[k] ⟨p, a % p, e, 1 % p⟩).acc < p := by
  induction k with
  | zero => exact ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set st := powModStep^[k] ⟨p, a % p, e, 1 % p⟩
    have hstp : st.p = p := (iterate_powModStep_props _ k).2.1
    dsimp only [powModStep]
    rw [hstp]
    split_ifs
    · exact ih
    · exact ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩
    · exact ⟨Nat.mod_lt _ hp, ih.2⟩

private theorem iterate_powModStep_eq {p : ℕ} (hp : 0 < p) (a e : ℕ) :
    (powModStep^[e.size] ⟨p, a % p, e, 1 % p⟩).acc = a ^ e % p := by
  have hpr := iterate_powModStep_props ⟨p, a % p, e, 1 % p⟩ e.size
  have hexp0 : (powModStep^[e.size] ⟨p, a % p, e, 1 % p⟩).exp = 0 := by
    rw [hpr.2.2]
    exact Nat.div_eq_of_lt (Nat.lt_size_self e)
  have hinv := hpr.1
  rw [hexp0, pow_zero, mul_one, Nat.mod_eq_of_lt (iterate_powModStep_lt hp e.size).2] at hinv
  dsimp only at hinv
  rw [hinv, Nat.mod_mul_mod, one_mul]
  exact (Nat.pow_mod a e p).symm

private theorem powModStep_inSpace :
    ComputableInSpace powModStep encPowModState encPowModState
      fun s => (encPowModState s).length := by
  have hs := budget_id (enc := encPowModState) (.refl _)
  have hp := encPowModState_p_budget hs
  have hbase := encPowModState_base_budget hs
  have hexp := encPowModState_exp_budget hs
  have hacc := encPowModState_acc_budget hs
  have hzero := budget_natIsZero hexp
  have hodd := budget_natEq (budget_natMod hexp (budget_const 2)) (budget_const 1)
  have hacc' := budget_ite hodd (budget_natMod (budget_natMul hacc hbase) hp) hacc
  have hbase' := budget_natMod (budget_natMul hbase hbase) hp
  have hexp' := budget_natDiv hexp (budget_const 2)
  exact (budget_ite hzero hs (encPowModState_mk_budget hp hbase' hexp' hacc')).of_enc_eq fun s => by
    unfold powModStep
    by_cases h : s.exp = 0 <;> simp [h]

/-- Guarded binary modular exponentiation `if p = 0 then 0 else a ^ e % p` in space
`O(|encNat p| + |encNat a| + |encNat e|)`. -/
theorem powModGuarded_inSpace :
    ComputableInSpace (fun q : ℕ × ℕ × ℕ => if q.1 = 0 then 0 else q.2.1 ^ q.2.2 % q.1)
      encNat3 encNat fun q => (encNat3 q).length := by
  have hp := fst encNat (encProd encNat encNat)
  have hrest := snd encNat (encProd encNat encNat)
  have ha := fst' hrest
  have he := snd' hrest
  have hp0 := budget_natIsZero hp
  have hp_safe := budget_ite hp0 (budget_const 1) hp
  have hsize := budget_comp_linear natSize he
  have hinit := encPowModState_mk_budget hp_safe (budget_natMod ha hp_safe) he
    (budget_natMod (budget_const 1) hp_safe)
  have hstate (q : ℕ × ℕ × ℕ) (k : ℕ) (_hk : k ≤ q.2.2.size) :
      let ps := if q.1 = 0 then 1 else q.1
      (encPowModState (powModStep^[k] ⟨ps, q.2.1 % ps, q.2.2, 1 % ps⟩)).length ≤
        32 * ((encNat3 q).length + 1) := by
    intro ps
    have hps_pos : 0 < ps := by dsimp only [ps]; split_ifs <;> omega
    have hpr := iterate_powModStep_props ⟨ps, q.2.1 % ps, q.2.2, 1 % ps⟩ k
    have hba := iterate_powModStep_lt (a := q.2.1) (e := q.2.2) hps_pos k
    have hps_len : (encNat ps).length ≤ (encNat q.1).length + 1 := by
      dsimp only [ps]
      split_ifs
      · have : (encNat 1).length = 1 := rfl; omega
      · omega
    have hbase_len := (length_encNat_mono hba.1.le).trans hps_len
    have hacc_len := (length_encNat_mono hba.2.le).trans hps_len
    have hexp_len : (encNat (powModStep^[k] ⟨ps, q.2.1 % ps, q.2.2, 1 % ps⟩).exp).length ≤
        (encNat q.2.2).length := by
      rw [hpr.2.2]; exact length_encNat_mono (Nat.div_le_self _ _)
    simp only [encPowModState_apply, encPowModStateFields, encNat3, length_encProd, hpr.2.1] at *
    omega
  have hrun := budget_iterate hsize hinit powModStep_inSpace
    (fun q k hk => by
      have h := hstate q k hk
      simpa only [decide_eq_true_eq, Nat.mul_add, mul_one] using h)
    (.of_le_linear 32 32 fun _ => le_rfl)
  exact (budget_ite hp0 (budget_const 0) (encPowModState_acc_budget hrun)).of_enc_eq fun q => by
    congr 1
    by_cases h0 : q.1 = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (iterate_powModStep_eq (Nat.pos_of_ne_zero h0) q.2.1 q.2.2).symm

/-- Budget combinator for guarded binary modular exponentiation `if p = 0 then 0 else a ^ e % p`. -/
theorem budget_powModGuarded {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {p a e : α → ℕ}
    (hp : ComputableInSpace p encIn encNat Bs)
    (ha : ComputableInSpace a encIn encNat Bs)
    (he : ComputableInSpace e encIn encNat Bs) :
    ComputableInSpace (fun x => if p x = 0 then 0 else a x ^ e x % p x) encIn encNat Bs :=
  (budget_comp_linear powModGuarded_inSpace (budget_prod hp (budget_prod ha he))).of_enc_eq
    fun _ => rfl

/-! ### Prime-window CRT cofactor product in linear space -/

private structure CofactorState where
  L : ℕ
  p : ℕ
  q : ℕ
  acc : ℕ

private instance : Inhabited CofactorState := ⟨⟨0, 0, 0, 0⟩⟩

private enc_structure encCofactorState : CofactorState where
  L : encNat, p : encNat, q : encNat, acc : encNat

private def cofactorStep (s : CofactorState) : CofactorState :=
  let acc' :=
    if s.p = 0 then 0
    else if decide s.q.Prime && decide (s.L < s.q) && !decide (s.q = s.p) then
      (s.acc * s.q) % s.p
    else s.acc
  ⟨s.L, s.p, s.q + 1, acc'⟩

private theorem iterate_cofactorStep (L p k : ℕ) :
    let s := cofactorStep^[k] ⟨L, p, 0, if p = 0 then 0 else 1 % p⟩
    s.L = L ∧ s.p = p ∧ s.q = k ∧ s.acc ≤ p ∧
    s.acc = if p = 0 then 0 else
      (∏ r ∈ (Finset.range k).filter (fun r => r.Prime ∧ L < r ∧ r ≠ p), r) % p := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, rfl, ?_, by simp⟩
    change (if p = 0 then 0 else 1 % p) ≤ p
    split_ifs with hp
    · omega
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize hs : cofactorStep^[k] ⟨L, p, 0, if p = 0 then 0 else 1 % p⟩ = s at ih ⊢
    obtain ⟨hL, hp, hq, hacc_le, hacc_eq⟩ := ih
    dsimp only [cofactorStep]
    rw [hL, hp, hq]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · by_cases hp0 : p = 0
      · rw [ite_eq_left hp0]; omega
      · rw [ite_eq_right hp0]
        split_ifs
        · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le
        · exact hacc_le
    · by_cases hp0 : p = 0
      · simp [hp0]
      · rw [ite_eq_right hp0, ite_eq_right hp0, Finset.range_add_one, Finset.filter_insert]
        rw [ite_eq_right hp0] at hacc_eq
        by_cases hcond : k.Prime ∧ L < k ∧ k ≠ p
        · have hb : (decide k.Prime && decide (L < k) && !decide (k = p)) = true := by
            simp [hcond]
          rw [ite_eq_left hb, ite_eq_left hcond, Finset.prod_insert (by simp), hacc_eq,
            Nat.mod_mul_mod, mul_comm]
        · have hb : (decide k.Prime && decide (L < k) && !decide (k = p)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
              decide_eq_true_eq]
            tauto
          rw [ite_eq_right (by simp [hb]), ite_eq_right hcond, hacc_eq]

private theorem cofactorStep_inSpace :
    ComputableInSpace cofactorStep encCofactorState encCofactorState
      fun s => (encCofactorState s).length := by
  have hs := budget_id (enc := encCofactorState) (.refl _)
  have hL := encCofactorState_L_budget hs
  have hp := encCofactorState_p_budget hs
  have hq := encCofactorState_q_budget hs
  have hacc := encCofactorState_acc_budget hs
  have hprime := budget_comp_linear natPrime hq
  have hcond := budget_boolAnd (budget_boolAnd hprime (budget_natLt hL hq))
    (budget_boolNot (budget_natEq hq hp))
  have hacc' := budget_ite (budget_natIsZero hp) (budget_const 0)
    (budget_ite hcond (budget_natMod (budget_natMul hacc hq) hp) hacc)
  exact (encCofactorState_mk_budget hL hp (budget_natSucc hq) hacc').of_enc_eq fun s => by
    simp only [cofactorStep, decide_eq_true_eq]

/-- Guarded prime-window CRT cofactor product
`if p = 0 then 0 else (∏ r ∈ (Finset.range (Y + 1)).filter (·.Prime ∧ L < · ∧ · ≠ p), r) % p`
in space `O(|encNat Y| + |encNat L| + |encNat p|)`. -/
theorem primeWindowCofactorMod_inSpace :
    ComputableInSpace
      (fun t : ℕ × ℕ × ℕ =>
        if t.2.2 = 0 then 0
        else (∏ r ∈ (Finset.range (t.1 + 1)).filter (fun r => r.Prime ∧ t.2.1 < r ∧ r ≠ t.2.2), r) %
          t.2.2)
      encNat3 encNat fun t => (encNat3 t).length := by
  have hY := fst encNat (encProd encNat encNat)
  have hrest := snd encNat (encProd encNat encNat)
  have hL := fst' hrest
  have hp := snd' hrest
  have hinit : ComputableInSpace
      (fun t : ℕ × ℕ × ℕ => (⟨t.2.1, t.2.2, 0, if t.2.2 = 0 then 0 else 1 % t.2.2⟩ :
        CofactorState))
      encNat3 encCofactorState fun t => (encNat3 t).length := by
    have hacc0 := budget_ite (budget_natIsZero hp) (budget_const 0)
      (budget_natMod (budget_const 1) hp)
    exact (encCofactorState_mk_budget hL hp (budget_const 0) hacc0).of_enc_eq fun t => by
      simp only [decide_eq_true_eq]
  have hrun := budget_iterate (budget_natSucc hY) hinit cofactorStep_inSpace (fun t k hk => ?_)
    (.of_le_linear 16 16 fun _ => le_rfl)
  · exact (encCofactorState_acc_budget hrun).of_enc_eq fun t => by
      congr 1
      exact (iterate_cofactorStep t.2.1 t.2.2 (t.1 + 1)).2.2.2.2.symm
  · obtain ⟨hLf, hpf, hqf, haccf, _⟩ := iterate_cofactorStep t.2.1 t.2.2 k
    have hq_le := length_encNat_mono hk
    have hY1 := length_encNat_add_le_add t.1 1
    have h1_len : (encNat 1).length = 1 := rfl
    have hacc_len := length_encNat_mono haccf
    simp only [encCofactorState_apply, encCofactorStateFields, encNat3, length_encProd,
      hLf, hpf, hqf] at *
    omega

/-- Budget combinator for the guarded prime-window CRT cofactor product. -/
theorem budget_primeWindowCofactorMod {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {Y L p : α → ℕ}
    (hY : ComputableInSpace Y encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs)
    (hp : ComputableInSpace p encIn encNat Bs) :
    ComputableInSpace
      (fun x =>
        if p x = 0 then 0
        else (∏ r ∈ (Finset.range (Y x + 1)).filter (fun r => r.Prime ∧ L x < r ∧ r ≠ p x), r) %
          p x)
      encIn encNat Bs :=
  (budget_comp_linear primeWindowCofactorMod_inSpace (budget_prod hY (budget_prod hL hp))).of_enc_eq
    fun _ => rfl

end Turing.MultiTapeTM.ComputableInSpace
