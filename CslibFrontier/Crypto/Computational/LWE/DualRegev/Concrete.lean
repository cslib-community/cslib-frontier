/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Concrete
public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security bounds for dual-Regev encryption

Provides explicit `(t, ε)` IND-CPA security bounds (`Game.IndistinguishableWithin`) for serialized
dual-Regev encryption from `(m + 1)`-sample concrete decision LWE plus `DualRegev.hidingError`,
along with explicit polynomial-time overhead bounds for `DualRegev.lweDistinguisher`.

Note on `#11120`: `Game.WithinTimeUpTo` and `Encryption.AdversaryWithinTime` bound step count per
`κ` without bounding finite control (`states` / `tapes`), so per-parameter `Negligible` schedules
cannot recover uniform `IsPPT` hardness. The concrete reduction remains a valid finite conditional
transfer; for asymptotic uniform `INDCPA` security, see `DualRegev.indCPA_of_decisionLWE` in
`CslibFrontier.Crypto.Computational.LWE.DualRegev.Security`.

## Main results

* `DualRegev.length_lweExtractPublicKey`, `DualRegev.length_lweExtractChallenge`: exact bit
  lengths of the public-key and challenge-ciphertext words extracted by `lweDistinguisher`.
* `DualRegev.length_of_mem_support_encryptSerialized`,
  `DualRegev.exists_computesInTimeOn_encryptSerialized`: ciphertext length and halting time
  bound for `DualRegev.encryptSerialized`.
* `DualRegev.withinTimeUpTo_lweDistinguisher`: explicit runtime bound for `lweDistinguisher`.
* `DualRegev.indCPAWithin_of_decisionLWEWithin`: concrete `(t, ε)` IND-CPA bound via
  `Game.IndistinguishableWithin`.

## References

* [C. Gentry, C. Peikert and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New Cryptographic
  Constructions*, Section 7.1][GentryPeikertVaikuntanathan2008]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*,
  Section 5][Regev2009]
-/

@[expose] public section

namespace Cslib.Crypto.DualRegev

open Probability BitString Turing.MultiTapeTM
open scoped BigOperators NNReal

/-- Exact bit length of the dual-Regev public-key word extracted by `lweExtractPublicKey`. -/
@[simp] theorem length_lweExtractPublicKey (n m w : ℕ) (lweWord : List Bool) :
    (lweExtractPublicKey n m w lweWord).length = (m + 1) * n * w := by
  unfold lweExtractPublicKey
  simp only [List.length_flatMap, lowBits_eq_ofFn, List.length_ofFn, List.map_const',
    List.sum_replicate, smul_eq_mul, List.length_range]
  ring

/-- Exact bit length of the dual-Regev challenge-ciphertext word extracted by
`lweExtractChallenge`. -/
@[simp] theorem length_lweExtractChallenge (m n w : ℕ) (lweWord : List Bool) (msg : Bool) :
    (lweExtractChallenge m n w lweWord msg).length = (m + 1) * w := by
  unfold lweExtractChallenge
  simp only [List.length_append, List.length_flatMap, lowBits_eq_ofFn, List.length_ofFn,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  ring

/-- Every ciphertext in the support of `DualRegev.encryptSerialized` has exact bit length
`(m + 1) * w`. -/
theorem length_of_mem_support_encryptSerialized {n m w η : ℕ} {publicWord : List Bool}
    {message : Bool} {c : List Bool}
    (hc : c ∈ (ProbComp.eval (encryptSerialized n m w η publicWord message)).support) :
    c.length = (m + 1) * w := by
  rw [eval_encryptSerialized, PMF.mem_support_map_iff] at hc
  obtain ⟨ct, -, rfl⟩ := hc
  exact length_serializeCiphertext ct

/-- **Concrete halting time bound for `DualRegev.encryptSerialized`** on keyed inputs
`(κ, pk, msg)`. -/
theorem exists_computesInTimeOn_encryptSerialized {n m w η : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary) :
    ∃ c d : ℕ, ComputesInTimeOn (encKeyedInput encBool) encBits
      (fun ⟨κ, pk, _⟩ => c * (κ + pk.length + 2) ^ d)
      (fun ⟨κ, pk, msg⟩ => encryptSerialized (n κ) (m κ) (w κ) (η κ) pk msg) := by
  have hppt : IsPPTOn (encKeyedInput encBool) encBits
      (fun p : ℕ × List Bool × Bool =>
        encryptSerialized (n p.1) (m p.1) (w p.1) (η p.1) p.2.1 p.2.2) :=
    isPPTOn_encryptSerialized (hn.comp (by fun_prop)) (hm.comp (by fun_prop))
      (hw.comp (by fun_prop)) (hη.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  obtain ⟨t, ht_pb, ht⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt
  obtain ⟨c, d, hc⟩ := ht_pb.exists_le
  refine ⟨c * 2 ^ d, d, ht.mono fun p => ?_⟩
  have hlen : (encKeyedInput encBool p).length + 1 ≤ 2 * (p.1 + p.2.1.length + 2) := by
    enc_len [encKeyedInput]
  calc t p ≤ c * ((encKeyedInput encBool p).length + 1) ^ d := hc p
    _ ≤ c * (2 * (p.1 + p.2.1.length + 2)) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
    _ = c * 2 ^ d * (p.1 + p.2.1.length + 2) ^ d := by rw [Nat.mul_pow, mul_assoc]

/-! ### Concrete runtime and IND-CPA bound for `DualRegev.lweDistinguisher` -/

private noncomputable def dualLweTail (m n w : ℕ → ℕ)
    (adversary : Encryption.Adversary)
    (p : (ℕ × List Bool) × Encryption.ChoiceOut Bool) : ProbComp Bool := do
  let bit ← ProbComp.uniform Bool
  let msg := if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2
  let ctWord := lweExtractChallenge (m p.1.1) (n p.1.1) (w p.1.1) p.1.2 msg
  let guess ← adversary.guess p.1.1 (Encryption.ChoiceOut.state p.2) ctWord
  return guess ^^ bit

private theorem computesInTimeOn_dualLweTail_plumbing (n m w : ℕ → ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ cGP dGP cX dX : ℕ,
      ComputableInTimeAndSpace
        (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
          (q.1.1.1, Encryption.ChoiceOut.state q.1.2,
            lweExtractChallenge (m q.1.1.1) (n q.1.1.1) (w q.1.1.1) q.1.1.2
              (if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2)))
        (encProd (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)) encBool)
        Encryption.encGuessInput
        (fun q => cGP * ((encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool q).length + 1) ^ dGP)
        (fun q => cGP * ((encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool q).length + 1) ^ dGP) ∧
      ComputableInTimeAndSpace
        (fun qb : (((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × Bool =>
          qb.2 ^^ qb.1.2)
        (encProd (encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool) encBool)
        encBool
        (fun qb => cX * ((encProd (encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool) encBool qb).length + 1) ^ dX)
        (fun qb => cX * ((encProd (encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool) encBool qb).length + 1) ^ dX) := by
  let I := encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)
  let IB := encProd I encBool
  have hMsg : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
        if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2)
      IB encBool :=
    (by polytime : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool => q.2) IB encBool).ite'
      (by fun_prop) (by fun_prop)
  have hCt : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
        lweExtractChallenge (m q.1.1.1) (n q.1.1.1) (w q.1.1.1) q.1.1.2
          (if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2))
      IB encBits :=
    computableInPolyTime_lweExtractChallenge (hm.comp (by fun_prop)) (hn.comp (by fun_prop))
      (hw.comp (by fun_prop)) (by fun_prop) hMsg
  obtain ⟨cGP, dGP, hGP⟩ := Encryption.computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
          (q.1.1.1, Encryption.ChoiceOut.state q.1.2,
            lweExtractChallenge (m q.1.1.1) (n q.1.1.1) (w q.1.1.1) q.1.1.2
              (if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2)))
        IB Encryption.encGuessInput by
      dsimp only [Encryption.encGuessInput]
      exact (by polytime : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
            q.1.1.1) IB encUnary).prod
        ((by fun_prop : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
            Encryption.ChoiceOut.state q.1.2) IB encBits).prod hCt))
  obtain ⟨cX, dX, hX⟩ := Encryption.computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun qb : (((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × Bool =>
          qb.2 ^^ qb.1.2)
        (encProd IB encBool) encBool by
      let hx : ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2)
          (encProd encBool encBool) encBool :=
        ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 ^^ p.2)
      exact hx.comp (by
        dsimp only [I, IB, Encryption.encChoiceOut, Encryption.ChoiceOut]
        fun_prop : ComputableInPolyTime
          (fun qb : (((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × Bool =>
            (qb.2, qb.1.2))
          (encProd IB encBool) (encProd encBool encBool)))
  exact ⟨cGP, dGP, cX, dX, hGP, hX⟩

private theorem dualLweTail_arith (cGP dGP cX dX κ lwe chL t2M : ℕ) :
    let L := 4 * κ + 2 * lwe + chL + 3
    let LB := 2 * L + 2
    let bT := 6 * LB + 2 * (2 * (cGP * (LB + 1) ^ dGP) + t2M + 4) + cX * (2 * LB + 3) ^ dX + 8
    6 * L + 2 * 1 + bT + 8 ≤
      (256 + 4 * cGP * 18 ^ dGP + cX * 19 ^ dX) *
        (κ + lwe + chL + t2M + 1) ^ (2 + max dGP dX) := by
  intro L LB bT
  let S := κ + lwe + chL + t2M + 1
  let D := max dGP dX
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hSD : 1 ≤ S ^ D := Nat.one_le_pow _ _ hS
  have hS2D : S ^ D ≤ S * S * S ^ D := by
    calc S ^ D = 1 * S ^ D := (Nat.one_mul _).symm
      _ ≤ (S * S) * S ^ D := Nat.mul_le_mul_right _ (Nat.mul_pos hS hS)
  have hS_pow : S ≤ S * S * S ^ D := by
    calc S = S * 1 := (Nat.mul_one S).symm
      _ ≤ S * (S * S ^ D) := Nat.mul_le_mul_left S (Nat.mul_pos hS hSD)
      _ = S * S * S ^ D := (Nat.mul_assoc S S (S ^ D)).symm
  have hcGP : cGP * (LB + 1) ^ dGP ≤ cGP * 18 ^ dGP * (S * S * S ^ D) := by
    calc cGP * (LB + 1) ^ dGP
        ≤ cGP * (18 * S) ^ dGP :=
          Nat.mul_le_mul_left cGP (Nat.pow_le_pow_left (by dsimp only [LB, L, S]; omega) dGP)
      _ = cGP * 18 ^ dGP * S ^ dGP := by rw [Nat.mul_pow, mul_assoc]
      _ ≤ cGP * 18 ^ dGP * (S * S * S ^ D) :=
          Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hS (le_max_left _ _)).trans hS2D)
  have hcX : cX * (2 * LB + 3) ^ dX ≤ cX * 19 ^ dX * (S * S * S ^ D) := by
    calc cX * (2 * LB + 3) ^ dX
        ≤ cX * (19 * S) ^ dX :=
          Nat.mul_le_mul_left cX (Nat.pow_le_pow_left (by dsimp only [LB, L, S]; omega) dX)
      _ = cX * 19 ^ dX * S ^ dX := by rw [Nat.mul_pow, mul_assoc]
      _ ≤ cX * 19 ^ dX * (S * S * S ^ D) :=
          Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hS (le_max_right _ _)).trans hS2D)
  have hlin : 6 * L + 2 * 1 + bT + 8 ≤
      256 * S + 4 * (cGP * (LB + 1) ^ dGP) + cX * (2 * LB + 3) ^ dX := by
    dsimp only [bT, LB, L, S]; omega
  have hS256 := Nat.mul_le_mul_left 256 hS_pow
  have hcGP4 := Nat.mul_le_mul_left 4 hcGP
  have hSD2 : S ^ (2 + D) = S * S * S ^ D := by rw [Nat.pow_add, Nat.pow_two]
  calc 6 * L + 2 * 1 + bT + 8
      ≤ 256 * (S * S * S ^ D) + 4 * (cGP * 18 ^ dGP * (S * S * S ^ D)) +
          cX * 19 ^ dX * (S * S * S ^ D) := by omega
    _ = (256 + 4 * cGP * 18 ^ dGP + cX * 19 ^ dX) * S ^ (2 + D) := by rw [hSD2]; ring

private theorem computesInTimeOn_dualLweTail_body {n m w : ℕ → ℕ} {cGP dGP cX dX : ℕ}
    (hGP : ComputableInTimeAndSpace
      (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
        (q.1.1.1, Encryption.ChoiceOut.state q.1.2,
          lweExtractChallenge (m q.1.1.1) (n q.1.1.1) (w q.1.1.1) q.1.1.2
            (if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2)))
      (encProd (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)) encBool)
      Encryption.encGuessInput
      (fun q => cGP * ((encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool q).length + 1) ^ dGP)
      (fun q => cGP * ((encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool q).length + 1) ^ dGP))
    (hX : ComputableInTimeAndSpace
      (fun qb : (((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × Bool => qb.2 ^^ qb.1.2)
      (encProd (encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool) encBool)
      encBool
      (fun qb => cX * ((encProd (encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool) encBool qb).length + 1) ^ dX)
      (fun qb => cX * ((encProd (encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool) encBool qb).length + 1) ^ dX))
    (κ : ℕ) (r : ℕ × ℕ) (adversary : Encryption.Adversary) (T₂ : ℕ → ℕ → ℕ → ℕ)
    (hT₂ : ∀ l₁ ≤ r.1, ∀ l₂ ≤ (m κ + 1) * w κ, T₂ κ l₁ l₂ ≤ r.2)
    (hguess : ComputesInTimeOn Encryption.encGuessInput encBool
      (fun p => T₂ p.1 p.2.1.length p.2.2.length) (fun p => adversary.guess p.1 p.2.1 p.2.2)) :
    let IB := encProd (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)) encBool
    let t2M (p : (ℕ × List Bool) × Encryption.ChoiceOut Bool) : ℕ :=
      if p.1.1 = κ ∧ (Encryption.encChoiceOut encBool p.2).length ≤ r.1 then r.2
      else Encryption.mono2D (T₂ p.1.1) (Encryption.encChoiceOut encBool p.2).length
        ((m p.1.1 + 1) * w p.1.1)
    ComputesInTimeOn IB encBool
      (fun q => 6 * (IB q).length + 2 * (2 * (cGP * ((IB q).length + 1) ^ dGP) + t2M q.1 + 4) +
        cX * (2 * (IB q).length + 3) ^ dX + 8)
      (fun q => (fun g => g ^^ q.2) <$> adversary.guess q.1.1.1 (Encryption.ChoiceOut.state q.1.2)
        (lweExtractChallenge (m q.1.1.1) (n q.1.1.1) (w q.1.1.1) q.1.1.2
          (if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2))) := by
  intro IB t2M
  have hGuess : ComputesInTimeOn IB encBool
      (fun q => 2 * (cGP * ((IB q).length + 1) ^ dGP) + t2M q.1 + 4)
      (fun q => adversary.guess q.1.1.1 (Encryption.ChoiceOut.state q.1.2)
        (lweExtractChallenge (m q.1.1.1) (n q.1.1.1) (w q.1.1.1) q.1.1.2
          (if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2))) :=
    (hguess.preprocess hGP).mono fun q => by
      have hst := Encryption.encChoiceOut_state_length_le encBool q.1.2
      have hct : (lweExtractChallenge (m q.1.1.1) (n q.1.1.1) (w q.1.1.1) q.1.1.2
          (if q.2 then Encryption.ChoiceOut.msg₁ q.1.2
            else Encryption.ChoiceOut.msg₀ q.1.2)).length = (m q.1.1.1 + 1) * w q.1.1.1 :=
        length_lweExtractChallenge ..
      have ht2 : T₂ q.1.1.1 (Encryption.ChoiceOut.state q.1.2).length
          (lweExtractChallenge (m q.1.1.1) (n q.1.1.1) (w q.1.1.1) q.1.1.2
            (if q.2 then Encryption.ChoiceOut.msg₁ q.1.2
              else Encryption.ChoiceOut.msg₀ q.1.2)).length ≤ t2M q.1 := by
        dsimp only [t2M]
        by_cases hκ : q.1.1.1 = κ ∧ (Encryption.encChoiceOut encBool q.1.2).length ≤ r.1
        · rcases hκ with ⟨rfl, hch⟩
          simp only [hch, and_self, ite_true]
          exact hT₂ _ (hst.trans hch) _ (le_of_eq hct)
        · simp only [hκ, ite_false]
          exact (Encryption.le_mono2D (T₂ q.1.1.1) _ _).trans
            (Encryption.mono2D_mono (T₂ q.1.1.1) hst (le_of_eq hct))
      exact Nat.add_le_add_right (Nat.add_le_add_left ht2 _) 4
  exact Encryption.computesInTimeOn_map_with
    (f := fun (q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) (g : Bool) => g ^^ q.2)
    hGuess hX fun q b _ => by
      have hlen : (encProd IB encBool (q, b)).length + 1 ≤ 2 * (IB q).length + 3 := by enc_len
      exact Nat.mul_le_mul_left cX (Nat.pow_le_pow_left hlen dX)

private theorem computesInTimeOn_dualLweTail {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ cT dT : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (adversary : Encryption.Adversary)
        (T₂ : ℕ → ℕ → ℕ → ℕ),
        (∀ l₁ ≤ r.1, ∀ l₂ ≤ (m κ + 1) * w κ, T₂ κ l₁ l₂ ≤ r.2) →
        ComputesInTimeOn Encryption.encGuessInput encBool
          (fun p => T₂ p.1 p.2.1.length p.2.2.length)
          (fun p => adversary.guess p.1 p.2.1 p.2.2) →
        ComputesInTimeOn
          (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)) encBool
          (fun p =>
            let chL := (Encryption.encChoiceOut encBool p.2).length
            let t2M := if p.1.1 = κ ∧ chL ≤ r.1 then r.2
              else Encryption.mono2D (T₂ p.1.1) chL ((m p.1.1 + 1) * w p.1.1)
            cT * (p.1.1 + p.1.2.length + chL + t2M + 1) ^ dT)
          (dualLweTail m n w adversary) := by
  let I := encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)
  let IB := encProd I encBool
  obtain ⟨cGP, dGP, cX, dX, hGP, hX⟩ := computesInTimeOn_dualLweTail_plumbing n m w hn hm hw
  refine ⟨256 + 4 * cGP * 18 ^ dGP + cX * 19 ^ dX, 2 + max dGP dX,
    fun κ r adversary T₂ hT₂ hguess => ?_⟩
  let t2M (p : (ℕ × List Bool) × Encryption.ChoiceOut Bool) : ℕ :=
    if p.1.1 = κ ∧ (Encryption.encChoiceOut encBool p.2).length ≤ r.1 then r.2
    else Encryption.mono2D (T₂ p.1.1) (Encryption.encChoiceOut encBool p.2).length
      ((m p.1.1 + 1) * w p.1.1)
  have hGX := computesInTimeOn_dualLweTail_body hGP hX κ r adversary T₂ hT₂ hguess
  refine ((Encryption.computesInTimeOn_bind_with
    (second := fun (p : (ℕ × List Bool) × Encryption.ChoiceOut Bool) (bit : Bool) =>
      (fun g => g ^^ bit) <$>
      adversary.guess p.1.1 (Encryption.ChoiceOut.state p.2)
        (lweExtractChallenge (m p.1.1) (n p.1.1) (w p.1.1) p.1.2
          (if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2)))
    (t₂ := fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
      6 * (IB q).length +
        2 * (2 * (cGP * ((IB q).length + 1) ^ dGP) + t2M q.1 + 4) +
        cX * (2 * (IB q).length + 3) ^ dX + 8)
    (ComputesInTimeOn.uniform_bool I) hGX
    (t₂' := fun p =>
      let L := (I p).length
      let LB := 2 * L + 2
      6 * LB + 2 * (2 * (cGP * (LB + 1) ^ dGP) + t2M p + 4) +
        cX * (2 * LB + 3) ^ dX + 8)
    fun p bit _ => ?_).mono fun p => ?_).congr fun p => by
    dsimp only [dualLweTail]
    rw [ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun bit => ?_)
    rw [ProbComp.eval_map, ProbComp.eval_bind, ← PMF.bind_pure_comp]
    simp only [ProbComp.eval_pure]
    rfl
  · have hIB : (IB (p, bit)).length = 2 * (I p).length + 2 := by dsimp only [IB]; enc_len
    rw [hIB]
  · have hI : (I p).length = 4 * p.1.1 + 2 * p.1.2.length +
        (Encryption.encChoiceOut encBool p.2).length + 3 := by dsimp only [I]; enc_len
    rw [hI]
    exact dualLweTail_arith cGP dGP cX dX p.1.1 p.1.2.length
      (Encryption.encChoiceOut encBool p.2).length (t2M p)

private theorem dualLweDist_arith (cT dT cP dP κ llwe lweLen r1 r2 t1 t2M : ℕ)
    (hllwe : llwe ≤ lweLen) (ht1 : t1 ≤ r1) (ht2 : t2M = r2) :
    6 * (2 * κ + 1 + llwe) + 2 * (2 * (cP * (2 * κ + 1 + llwe + 1) ^ dP) + t1 + 4) +
      cT * (κ + llwe + t1 + t2M + 1) ^ dT + 8 ≤
      (26 + 4 * cP * 3 ^ dP + cT * 2 ^ dT) *
        (κ + lweLen + r1 + r2 + 1) ^ (1 + max dP dT) := by
  let S := κ + lweLen + r1 + r2 + 1
  let D := 1 + max dP dT
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hP_le : cP * (2 * κ + 1 + llwe + 1) ^ dP ≤ cP * 3 ^ dP * S ^ D := by
    calc cP * (2 * κ + 1 + llwe + 1) ^ dP
        ≤ cP * (3 * S) ^ dP :=
          Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (by dsimp only [S]; omega) dP)
      _ = cP * 3 ^ dP * S ^ dP := by rw [Nat.mul_pow, mul_assoc]
      _ ≤ cP * 3 ^ dP * S ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS
            (le_trans (le_max_left _ _) (Nat.le_add_left _ _)))
  have hT_le : cT * (κ + llwe + t1 + t2M + 1) ^ dT ≤ cT * 2 ^ dT * S ^ D := by
    calc cT * (κ + llwe + t1 + t2M + 1) ^ dT
        ≤ cT * (2 * S) ^ dT :=
          Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (by rw [ht2]; dsimp only [S]; omega) dT)
      _ = cT * 2 ^ dT * S ^ dT := by rw [Nat.mul_pow, mul_assoc]
      _ ≤ cT * 2 ^ dT * S ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS
            (le_trans (le_max_right _ _) (Nat.le_add_left _ _)))
  have hS_D : S ≤ S ^ D := Nat.le_self_pow (by dsimp only [D]; omega) S
  have h26 : 6 * (2 * κ + 1 + llwe) + 2 * (2 * (cP * (2 * κ + 1 + llwe + 1) ^ dP) + t1 + 4) +
      cT * (κ + llwe + t1 + t2M + 1) ^ dT + 8 ≤
      26 * S + 4 * (cP * (2 * κ + 1 + llwe + 1) ^ dP) +
        cT * (κ + llwe + t1 + t2M + 1) ^ dT := by
    dsimp only [S]; omega
  have hS26 := Nat.mul_le_mul_left 26 hS_D
  have hP4 := Nat.mul_le_mul_left 4 hP_le
  calc 6 * (2 * κ + 1 + llwe) + 2 * (2 * (cP * (2 * κ + 1 + llwe + 1) ^ dP) + t1 + 4) +
        cT * (κ + llwe + t1 + t2M + 1) ^ dT + 8
      ≤ 26 * S ^ D + 4 * (cP * 3 ^ dP * S ^ D) + cT * 2 ^ dT * S ^ D := by omega
    _ = (26 + 4 * cP * 3 ^ dP + cT * 2 ^ dT) * S ^ D := by ring

private theorem dualLweDistinguisher_hBind {n m w : ℕ → ℕ} {cT dT cP dP : ℕ}
    (hP : ComputableInTimeAndSpace
      (fun p : ℕ × List Bool => (p.1, lweExtractPublicKey (n p.1) (m p.1) (w p.1) p.2))
      (encProd encUnary encBits) (encProd encUnary encBits)
      (fun p => cP * ((encProd encUnary encBits p).length + 1) ^ dP)
      (fun p => cP * ((encProd encUnary encBits p).length + 1) ^ dP))
    (κ : ℕ) (r : ℕ × ℕ) (adversary : Encryption.Adversary)
    (T₁ : ℕ → ℕ → ℕ) (T₂ : ℕ → ℕ → ℕ → ℕ)
    (hT₁ : ∀ l ≤ (m κ + 1) * n κ * w κ, T₁ κ l ≤ r.1)
    (hChoose : ComputesInTime (Encryption.encChoiceOut encBool) T₁ adversary.choose)
    (hTail : ComputesInTimeOn
      (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)) encBool
      (fun p =>
        let chL := (Encryption.encChoiceOut encBool p.2).length
        let t2M := if p.1.1 = κ ∧ chL ≤ r.1 then r.2
          else Encryption.mono2D (T₂ p.1.1) chL ((m p.1.1 + 1) * w p.1.1)
        cT * (p.1.1 + p.1.2.length + chL + t2M + 1) ^ dT)
      (dualLweTail m n w adversary)) :
    let pkLen (k : ℕ) := (m k + 1) * n k * w k
    let ctLen (k : ℕ) := (m k + 1) * w k
    let t2M₀ (κ' : ℕ) : ℕ :=
      if κ' = κ then r.2 else Encryption.mono2D (T₂ κ') (T₁ κ' (pkLen κ')) (ctLen κ')
    ComputesInTimeOn (encProd encUnary encBits) encBool
      (fun p =>
        6 * (encProd encUnary encBits p).length +
          2 * (2 * (cP * ((encProd encUnary encBits p).length + 1) ^ dP) +
            T₁ p.1 (pkLen p.1) + 4) +
          cT * (p.1 + p.2.length + T₁ p.1 (pkLen p.1) + t2M₀ p.1 + 1) ^ dT + 8)
      (fun p => do
        let choice ← adversary.choose p.1 (lweExtractPublicKey (n p.1) (m p.1) (w p.1) p.2)
        dualLweTail m n w adversary (p, choice)) := by
  intro pkLen ctLen t2M₀
  refine (Encryption.computesInTimeOn_bind_with
    (second := fun (p : ℕ × List Bool) (c : Encryption.ChoiceOut Bool) =>
      dualLweTail m n w adversary (p, c))
    (t₂ := fun p : (ℕ × List Bool) × Encryption.ChoiceOut Bool =>
      let chL := (Encryption.encChoiceOut encBool p.2).length
      let t2M := if p.1.1 = κ ∧ chL ≤ r.1 then r.2
        else Encryption.mono2D (T₂ p.1.1) chL (ctLen p.1.1)
      cT * (p.1.1 + p.1.2.length + chL + t2M + 1) ^ dT)
    (hChoose.preprocess hP) hTail
    (t₂' := fun p =>
      cT * (p.1 + p.2.length + T₁ p.1 (pkLen p.1) + t2M₀ p.1 + 1) ^ dT)
    fun p choice hch => by
      have hchLen := hChoose.length_le p.1 (lweExtractPublicKey (n p.1) (m p.1) (w p.1) p.2) hch
      rw [length_lweExtractPublicKey] at hchLen
      dsimp only [t2M₀, pkLen] at hchLen ⊢
      refine Nat.mul_le_mul_left cT (Nat.pow_le_pow_left ?_ dT)
      by_cases hκ : p.1 = κ
      · rw [hκ] at hchLen
        have hle : (Encryption.encChoiceOut encBool choice).length ≤ r.1 :=
          hchLen.trans (hT₁ (pkLen κ) le_rfl)
        simp only [hκ, hle, and_self, ite_true]
        omega
      · simp only [hκ, ite_false]
        have hm := Encryption.mono2D_mono (T₂ p.1) hchLen (le_rfl : ctLen p.1 ≤ _)
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hchLen _) hm) 1).mono
    fun p => by rw [length_lweExtractPublicKey]

/-- **Concrete runtime bound for `DualRegev.lweDistinguisher`**: uniform polynomial overhead over
the adversary's concrete bounds `(r.1, r.2)` and `(m κ + 1)`-sample decision-LWE input size. -/
theorem withinTimeUpTo_lweDistinguisher {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ C D : ℕ, ∀ (κ : ℕ) (r : ℕ × ℕ) (adversary : Encryption.Adversary),
      Encryption.AdversaryWithinTime encBool (fun k => (m k + 1) * n k * w k)
        (fun k => (m k + 1) * w k) κ r adversary →
      Game.WithinTimeUpTo encBool (fun k => (m k + 1) * (n k + 1) * w k) κ
        (C * (κ + (m κ + 1) * (n κ + 1) * w κ + r.1 + r.2 + 1) ^ D)
        (lweDistinguisher n m w adversary) := by
  obtain ⟨cT, dT, hTailFn⟩ := computesInTimeOn_dualLweTail hn hm hw
  obtain ⟨cP, dP, hP⟩ := Encryption.computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.1, lweExtractPublicKey (n p.1) (m p.1) (w p.1) p.2))
        (encProd encUnary encBits) (encProd encUnary encBits) by
      exact (by polytime : ComputableInPolyTime
          (fun p : ℕ × List Bool => p.1) (encProd encUnary encBits) encUnary).prod
        (computableInPolyTime_lweExtractPublicKey (hn.comp (by fun_prop)) (hm.comp (by fun_prop))
          (hw.comp (by fun_prop)) (by fun_prop)))
  refine ⟨26 + 4 * cP * 3 ^ dP + cT * 2 ^ dT, 1 + max dP dT,
    fun κ r adversary ⟨⟨T₁, hT₁, hChoose⟩, ⟨T₂, hT₂, hGuess⟩⟩ => ?_⟩
  let pkLen (k : ℕ) := (m k + 1) * n k * w k
  let lweLen (k : ℕ) := (m k + 1) * (n k + 1) * w k
  have hBind := dualLweDistinguisher_hBind hP κ r adversary T₁ T₂ hT₁ hChoose
    (hTailFn κ r adversary T₂ hT₂ hGuess)
  let t2M₀ (κ' : ℕ) : ℕ :=
    if κ' = κ then r.2 else Encryption.mono2D (T₂ κ') (T₁ κ' (pkLen κ')) ((m κ' + 1) * w κ')
  let T_out (κ' l_lwe : ℕ) : ℕ :=
    6 * (2 * κ' + 1 + l_lwe) + 2 * (2 * (cP * (2 * κ' + 1 + l_lwe + 1) ^ dP) +
      T₁ κ' (pkLen κ') + 4) +
      cT * (κ' + l_lwe + T₁ κ' (pkLen κ') + t2M₀ κ' + 1) ^ dT + 8
  have hArith : ∀ llwe ≤ lweLen κ, T_out κ llwe ≤
      (26 + 4 * cP * 3 ^ dP + cT * 2 ^ dT) *
        (κ + (m κ + 1) * (n κ + 1) * w κ + r.1 + r.2 + 1) ^ (1 + max dP dT) :=
    fun llwe hllwe => by
      have ht2_eq : t2M₀ κ = r.2 := by simp only [t2M₀, ite_true]
      dsimp only [T_out]
      exact dualLweDist_arith cT dT cP dP κ llwe (lweLen κ) r.1 r.2
        (T₁ κ (pkLen κ)) (t2M₀ κ) hllwe (hT₁ (pkLen κ) le_rfl) ht2_eq
  have hCongr : ∀ p : ℕ × List Bool,
      ProbComp.eval (do let choice ← adversary.choose p.1
                          (lweExtractPublicKey (n p.1) (m p.1) (w p.1) p.2)
                        dualLweTail m n w adversary (p, choice)) =
        ProbComp.eval (lweDistinguisher n m w adversary p.1 p.2) := fun _ =>
    congrArg ProbComp.eval rfl
  refine ⟨T_out, hArith, (hBind.mono fun p => ?_).congr hCongr⟩
  have hlen : (encProd encUnary encBits p).length = 2 * p.1 + 1 + p.2.length := by enc_len
  dsimp only [T_out, pkLen]; rw [hlen]

/-- **Concrete `(t, ε)` IND-CPA security of dual-Regev encryption** via
`Game.IndistinguishableWithin`, bounded in terms of `(m + 1)`-sample concrete `(t', ε_lwe)`
decision LWE plus `DualRegev.hidingError`. -/
theorem indCPAWithin_of_decisionLWEWithin {n m w η : ℕ → ℕ} {ε_lwe : ℕ → ℕ → ℝ≥0}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hLWE : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.realEnsemble n (fun k => m k + 1) w
          (fun k => LWE.noiseLaw (w k) (η k)) κ) (W κ))
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun k => (m k + 1) * (n k + 1) * w k)) ε_lwe) :
    ∃ C D : ℕ,
      Game.IndistinguishableWithin
        (fun (adversary : Encryption.Adversary) κ =>
          ProbComp.eval (Encryption.game
            (fun k => keyGenSerialized (n k) (m k) (w k))
            (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary false κ))
        (fun (adversary : Encryption.Adversary) κ =>
          ProbComp.eval (Encryption.game
            (fun k => keyGenSerialized (n k) (m k) (w k))
            (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary true κ))
        (fun κ (r : ℕ × ℕ) adversary =>
          Encryption.AdversaryWithinTime encBool (fun k => (m k + 1) * n k * w k)
            (fun k => (m k + 1) * w k) κ r adversary)
        (fun κ r =>
          2 * ε_lwe κ (C * (κ + (m κ + 1) * (n κ + 1) * w κ + r.1 + r.2 + 1) ^ D) +
            hidingError (n κ) (m κ) (w κ)) := by
  obtain ⟨C, D, hTime⟩ := withinTimeUpTo_lweDistinguisher hn hm hw
  refine ⟨C, D, fun κ r adversary hadv => ?_⟩
  have hRed := hLWE κ _ (lweDistinguisher n m w adversary) (hTime κ r adversary hadv)
  exact (advantage_game_le n m w η adversary κ).trans
    (add_le_add (mul_le_mul_of_nonneg_left hRed (by positivity)) le_rfl)

end Cslib.Crypto.DualRegev
