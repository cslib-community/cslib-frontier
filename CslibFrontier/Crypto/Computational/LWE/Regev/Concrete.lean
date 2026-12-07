/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Concrete
public import CslibFrontier.Crypto.Computational.LWE.Regev.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ExplicitBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete step-only transfer bounds for Regev encryption

**Warning (`#5285`, `#11120`)**: `Game.WithinTimeUpTo`, `Encryption.AdversaryWithinTime`, and
`Encryption.LoRAdversaryWithinTime` bound step schedules per `κ` without bounding finite control
(`states` / `tapes`), so per-parameter `Negligible` schedules cannot recover uniform `IsPPT`
hardness. Accordingly, `indCPAWithin_of_withinTimeUpTo_step` and
`lorIndCPAWithin_of_withinTimeUpTo_step` below are **control-unbounded step-only transfer helpers**
and are **not concrete computational security theorems**. For uniform asymptotic `INDCPA` and
`LoRINDCPA` security, see `Regev.indCPA_of_decisionLWE` and `Regev.lorIndCPA_of_decisionLWE` in
`CslibFrontier.Crypto.Computational.LWE.Regev.Security`.

## Main results

* `Regev.exists_computesInTimeOn_encryptSerialized`: explicit halting time bound for
  `encryptSerialized`.
* `Regev.withinTimeUpTo_lweDistinguisher`: explicit runtime bound for `lweDistinguisher`.
* `Regev.indCPAWithin_of_withinTimeUpTo_step`: control-unbounded `(t, ε)` step-only transfer
  helper for single-challenge IND-CPA.
* `Regev.withinTimeUpTo_lorLweDistinguisher`: explicit runtime bound for `lorLweDistinguisher`
  with fixed query budget `q`.
* `Regev.lorIndCPAWithin_of_withinTimeUpTo_step`: control-unbounded `(t, q, ε)` step-only
  transfer helper for adaptive left-or-right IND-CPA on `lorGameSerialized`.

## References

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*,
  Section 5][Regev2009]
-/

public section

namespace Cslib.Crypto.Regev

open Cslib Probability BitString Turing.MultiTapeTM
open scoped BigOperators NNReal

/-- **Concrete halting time bound for `Regev.encryptSerialized`** on keyed inputs
`(κ, pk, msg)`. -/
theorem exists_computesInTimeOn_encryptSerialized {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ c d : ℕ, ComputesInTimeOn (encKeyedInput encBool) encBits
      (fun ⟨κ, pk, _⟩ => c * (κ + pk.length + 2) ^ d)
      (fun ⟨κ, pk, msg⟩ => encryptSerialized (n κ) (m κ) (w κ) pk msg) := by
  have hppt : IsPPTOn (encKeyedInput encBool) encBits
      (fun p : ℕ × List Bool × Bool =>
        encryptSerialized (n p.1) (m p.1) (w p.1) p.2.1 p.2.2) :=
    isPPTOn_encryptSerialized (hn.comp (by fun_prop)) (hm.comp (by fun_prop))
      (hw.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  obtain ⟨t, ht_pb, ht⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt
  obtain ⟨c, d, hc⟩ := ht_pb.exists_le
  refine ⟨c * 2 ^ d, d, ht.mono fun p => ?_⟩
  have hlen : (encKeyedInput encBool p).length + 1 ≤ 2 * (p.1 + p.2.1.length + 2) := by
    enc_len [encKeyedInput]
  calc t p ≤ c * ((encKeyedInput encBool p).length + 1) ^ d := hc p
    _ ≤ c * (2 * (p.1 + p.2.1.length + 2)) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
    _ = c * 2 ^ d * (p.1 + p.2.1.length + 2) ^ d := by rw [Nat.mul_pow, mul_assoc]

/-! ### Single-challenge concrete IND-CPA reduction -/

private noncomputable def keyDistTail (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (adversary : Encryption.Adversary)
    (p : (ℕ × List Bool) × Encryption.ChoiceOut Bool) : ProbComp Bool := do
  let bit ← ProbComp.uniform Bool
  let ciphertext ← encrypt p.1.1 p.1.2
    (if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2)
  let guess ← adversary.guess p.1.1 (Encryption.ChoiceOut.state p.2) ciphertext
  return guess ^^ bit

private theorem computesInTimeOn_keyDistTail_plumbing :
    ∃ cEP dEP cGP dGP cX dX : ℕ,
      ComputableInTimeAndSpace
        (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
          (q.1.1.1, q.1.1.2,
            if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2))
        (encProd (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)) encBool)
        (encKeyedInput encBool)
        (fun q => cEP * ((encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool q).length + 1) ^ dEP)
        (fun q => cEP * ((encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool q).length + 1) ^ dEP) ∧
      ComputableInTimeAndSpace
        (fun q : (((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × List Bool =>
          (q.1.1.1.1, Encryption.ChoiceOut.state q.1.1.2, q.2))
        (encProd (encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool) encBits)
        Encryption.encGuessInput
        (fun q => cGP * ((encProd (encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool) encBits q).length + 1) ^ dGP)
        (fun q => cGP * ((encProd (encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool) encBits q).length + 1) ^ dGP) ∧
      ComputableInTimeAndSpace
        (fun qb : (((((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × List Bool) × Bool) =>
          qb.2 ^^ qb.1.1.2)
        (encProd (encProd (encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool) encBits) encBool)
        encBool
        (fun qb => cX * ((encProd (encProd (encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool) encBits) encBool qb).length + 1) ^ dX)
        (fun qb => cX * ((encProd (encProd (encProd (encProd (encProd encUnary encBits)
          (Encryption.encChoiceOut encBool)) encBool) encBits) encBool qb).length + 1) ^ dX) := by
  let I := encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)
  let IB := encProd I encBool
  have hEPrepFn : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
        (q.1.1.1, q.1.1.2,
          if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2))
      IB (encKeyedInput encBool) := by
    have hbit : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool => q.2) IB encBool := by
      polytime
    have h1 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
          Encryption.ChoiceOut.msg₁ q.1.2) IB encBool := by fun_prop
    have h0 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
          Encryption.ChoiceOut.msg₀ q.1.2) IB encBool := by fun_prop
    have hm := hbit.ite' h1 h0
    dsimp only [encKeyedInput]
    fun_prop
  obtain ⟨cEP, dEP, hEP⟩ := computableInPolyTime_exists_timeAndSpace hEPrepFn
  obtain ⟨cGP, dGP, hGP⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × List Bool =>
          (q.1.1.1.1, Encryption.ChoiceOut.state q.1.1.2, q.2))
        (encProd IB encBits) Encryption.encGuessInput by
      dsimp only [Encryption.encGuessInput]
      fun_prop)
  obtain ⟨cX, dX, hX⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun qb : ((((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × List Bool) × Bool =>
          qb.2 ^^ qb.1.1.2)
        (encProd (encProd IB encBits) encBool) encBool by
      let hx : ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2)
          (encProd encBool encBool) encBool :=
        ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 ^^ p.2)
      exact hx.comp (by
        dsimp only [I, IB, Encryption.encChoiceOut, Encryption.ChoiceOut]
        fun_prop : ComputableInPolyTime
          (fun qb :
              ((((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × List Bool) × Bool =>
            (qb.2, qb.1.1.2))
          (encProd (encProd IB encBits) encBool) (encProd encBool encBool)))
  exact ⟨cEP, dEP, cGP, dGP, cX, dX, hEP, hGP, hX⟩

private theorem keyDistTail_arith (cE dE cEP dEP cGP dGP cX dX κ lpk chL ctM t2M : ℕ) :
    let L := 4 * κ + 2 * lpk + chL + 3
    let LB := 2 * L + 2
    let LG := 2 * LB + 1 + ctM
    let eT := 2 * (cEP * (LB + 1) ^ dEP) + cE * (κ + lpk + 2) ^ dE + 4
    let gT := 2 * (cGP * (LG + 1) ^ dGP) + t2M + 4
    let xT := cX * (4 * LB + 2 * ctM + 5) ^ dX
    let bT := 6 * LB + 2 * eT + (6 * LG + 2 * gT + xT + 8) + 8
    6 * L + 2 * 1 + bT + 8 ≤
      (460 + 4 * cEP * 18 ^ dEP + 2 * cE * 2 ^ dE + 4 * cGP * 37 ^ dGP + cX * 37 ^ dX) *
        (κ + lpk + chL + ctM + t2M + 1) ^ (2 + max dEP (max dE (max dGP dX))) := by
  intro L LB LG eT gT xT bT
  set S := κ + lpk + chL + ctM + t2M + 1
  set D := max dEP (max dE (max dGP dX))
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hS_pow : S ≤ S ^ (2 + D) := Nat.le_self_pow (by omega) S
  have hdEP : dEP ≤ 2 + D := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
  have hdE : dE ≤ 2 + D :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_add_left _ _)
  have hdGP : dGP ≤ 2 + D :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (Nat.le_add_left _ _)
  have hdX : dX ≤ 2 + D :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (Nat.le_add_left _ _)
  have hcEP : cEP * (LB + 1) ^ dEP ≤ cEP * 18 ^ dEP * S ^ (2 + D) :=
    mul_pow_le_lin hS hdEP (by dsimp only [LB, L, S]; omega)
  have hcE : cE * (κ + lpk + 2) ^ dE ≤ cE * 2 ^ dE * S ^ (2 + D) :=
    mul_pow_le_lin hS hdE (by dsimp only [S]; omega)
  have hcGP : cGP * (LG + 1) ^ dGP ≤ cGP * 37 ^ dGP * S ^ (2 + D) :=
    mul_pow_le_lin hS hdGP (by dsimp only [LG, LB, L, S]; omega)
  have hcX : cX * (4 * LB + 2 * ctM + 5) ^ dX ≤ cX * 37 ^ dX * S ^ (2 + D) :=
    mul_pow_le_lin hS hdX (by dsimp only [LB, L, S]; omega)
  have hlin : 6 * L + 2 * 1 + bT + 8 ≤
      460 * S + 4 * (cEP * (LB + 1) ^ dEP) + 2 * (cE * (κ + lpk + 2) ^ dE) +
        4 * (cGP * (LG + 1) ^ dGP) + cX * (4 * LB + 2 * ctM + 5) ^ dX := by
    dsimp only [bT, eT, gT, xT, LG, LB, L, S]
    omega
  have hS460 := Nat.mul_le_mul_left 460 hS_pow
  calc 6 * L + 2 * 1 + bT + 8
      ≤ 460 * S ^ (2 + D) + 4 * (cEP * 18 ^ dEP * S ^ (2 + D)) +
          2 * (cE * 2 ^ dE * S ^ (2 + D)) + 4 * (cGP * 37 ^ dGP * S ^ (2 + D)) +
          cX * 37 ^ dX * S ^ (2 + D) := by omega
    _ = (460 + 4 * cEP * 18 ^ dEP + 2 * cE * 2 ^ dE + 4 * cGP * 37 ^ dGP +
          cX * 37 ^ dX) * S ^ (2 + D) := by ring

private theorem computesInTimeOn_keyDistTail_body {cE dE cEP dEP cGP dGP cX dX : ℕ}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (hencrypt : ComputesInTimeOn (encKeyedInput encBool) encBits
      (fun ⟨κ, pk, _⟩ => cE * (κ + pk.length + 2) ^ dE)
      (fun ⟨κ, pk, m⟩ => encrypt κ pk m))
    (hEP : ComputableInTimeAndSpace
      (fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
        (q.1.1.1, q.1.1.2,
          if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2))
      (encProd (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)) encBool)
      (encKeyedInput encBool)
      (fun q => cEP * ((encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool q).length + 1) ^ dEP)
      (fun q => cEP * ((encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool q).length + 1) ^ dEP))
    (hGP : ComputableInTimeAndSpace
      (fun q : (((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × List Bool =>
        (q.1.1.1.1, Encryption.ChoiceOut.state q.1.1.2, q.2))
      (encProd (encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool) encBits)
      Encryption.encGuessInput
      (fun q => cGP * ((encProd (encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool) encBits q).length + 1) ^ dGP)
      (fun q => cGP * ((encProd (encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool) encBits q).length + 1) ^ dGP))
    (hX : ComputableInTimeAndSpace
      (fun qb : (((((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × List Bool) × Bool) =>
        qb.2 ^^ qb.1.1.2)
      (encProd (encProd (encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool) encBits) encBool)
      encBool
      (fun qb => cX * ((encProd (encProd (encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool) encBits) encBool qb).length + 1) ^ dX)
      (fun qb => cX * ((encProd (encProd (encProd (encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBool)) encBool) encBits) encBool qb).length + 1) ^ dX))
    (pkLen ctLen : ℕ → ℕ) (κ : ℕ) (r : ℕ × ℕ) (adversary : Encryption.Adversary)
    (T₂ : ℕ → ℕ → ℕ → ℕ)
    (hT₂ : ∀ l₁ ≤ r.1, ∀ l₂ ≤ ctLen κ, T₂ κ l₁ l₂ ≤ r.2)
    (hguess : ComputesInTimeOn Encryption.encGuessInput encBool
      (fun p => T₂ p.1 p.2.1.length p.2.2.length) (fun p => adversary.guess p.1 p.2.1 p.2.2))
    (hct : ∀ pk m c, pk.length ≤ pkLen κ →
      c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) :
    let IB := encProd (encProd (encProd encUnary encBits)
      (Encryption.encChoiceOut encBool)) encBool
    let ctM (p : (ℕ × List Bool) × Encryption.ChoiceOut Bool) : ℕ :=
      if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ then ctLen κ
      else cE * (p.1.1 + p.1.2.length + 2) ^ dE
    let t2M (p : (ℕ × List Bool) × Encryption.ChoiceOut Bool) : ℕ :=
      if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ ∧ (Encryption.encChoiceOut encBool p.2).length ≤ r.1
      then r.2
      else mono2D (T₂ p.1.1) (Encryption.encChoiceOut encBool p.2).length (ctM p)
    ComputesInTimeOn IB encBool
      (fun q =>
        let LB := (IB q).length
        let LG := 2 * LB + 1 + ctM q.1
        6 * LB + 2 * (2 * (cEP * (LB + 1) ^ dEP) + cE * (q.1.1.1 + q.1.1.2.length + 2) ^ dE + 4) +
          (6 * LG + 2 * (2 * (cGP * (LG + 1) ^ dGP) + t2M q.1 + 4) +
            cX * (4 * LB + 2 * ctM q.1 + 5) ^ dX + 8) + 8)
      (fun q => do
        let c ← encrypt q.1.1.1 q.1.1.2
          (if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2)
        let g ← adversary.guess q.1.1.1 (Encryption.ChoiceOut.state q.1.2) c
        return g ^^ q.2) := by
  intro IB ctM t2M
  have hEnc := (hencrypt.preprocess hEP).mono (fun _ => le_rfl)
  have hGX := ComputesInTimeOn.map_with
    (f := fun (q : (((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × List Bool)
        (g : Bool) => g ^^ q.1.2)
    (hguess.preprocess hGP) hX fun q b _ => by
      have hlen : (encProd (encProd IB encBits) encBool (q, b)).length + 1 ≤
          4 * (IB q.1).length + 2 * q.2.length + 5 := by enc_len
      exact Nat.mul_le_mul_left cX (Nat.pow_le_pow_left hlen dX)
  refine (ComputesInTimeOn.bind_with
    (second := fun (q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool)
        (c : List Bool) => (fun g => g ^^ q.2) <$>
      adversary.guess q.1.1.1 (Encryption.ChoiceOut.state q.1.2) c)
    (t₂ := fun q : (((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool) × List Bool =>
      6 * (encProd IB encBits q).length +
        2 * (2 * (cGP * ((encProd IB encBits q).length + 1) ^ dGP) +
          T₂ q.1.1.1.1 (Encryption.ChoiceOut.state q.1.1.2).length q.2.length + 4) +
        cX * (4 * (IB q.1).length + 2 * q.2.length + 5) ^ dX + 8)
    hEnc hGX fun q c hc => ?_).congr fun q => by
    rw [ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun c => ?_)
    rw [ProbComp.eval_map, ProbComp.eval_bind, ← PMF.bind_pure_comp]
    simp only [ProbComp.eval_pure]; rfl
  have hc_le : c.length ≤ ctM q.1 := by
    dsimp only [ctM]
    split_ifs with hκ
    · exact hct q.1.1.2 _ c hκ.2 (hκ.1 ▸ hc)
    · exact hencrypt.length_le (q.1.1.1, q.1.1.2,
        if q.2 then Encryption.ChoiceOut.msg₁ q.1.2 else Encryption.ChoiceOut.msg₀ q.1.2) hc
  have hst_le := Encryption.encChoiceOut_state_length_le encBool q.1.2
  have ht2 : T₂ q.1.1.1 (Encryption.ChoiceOut.state q.1.2).length c.length ≤ t2M q.1 := by
    dsimp only [t2M]
    split_ifs with hκ
    · rcases hκ with ⟨rfl, hpk, hch⟩
      exact hT₂ _ (hst_le.trans hch) _ (hct _ _ c hpk hc)
    · exact (le_mono2D (T₂ q.1.1.1) _ _).trans
        (mono2D_mono (T₂ q.1.1.1) hst_le hc_le)
  have hLG : (encProd IB encBits (q, c)).length ≤ 2 * (IB q).length + 1 + ctM q.1 := by enc_len
  dsimp only; gcongr

private theorem computesInTimeOn_keyDistTail {cE dE : ℕ}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (hencrypt : ComputesInTimeOn (encKeyedInput encBool) encBits
      (fun ⟨κ, pk, _⟩ => cE * (κ + pk.length + 2) ^ dE)
      (fun ⟨κ, pk, m⟩ => encrypt κ pk m)) :
    ∃ cT dT : ℕ,
      ∀ (pkLen ctLen : ℕ → ℕ) (κ : ℕ) (r : ℕ × ℕ) (adversary : Encryption.Adversary)
        (T₂ : ℕ → ℕ → ℕ → ℕ),
        (∀ l₁ ≤ r.1, ∀ l₂ ≤ ctLen κ, T₂ κ l₁ l₂ ≤ r.2) →
        ComputesInTimeOn Encryption.encGuessInput encBool
          (fun p => T₂ p.1 p.2.1.length p.2.2.length)
          (fun p => adversary.guess p.1 p.2.1 p.2.2) →
        (∀ pk m c, pk.length ≤ pkLen κ →
          c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) →
        ComputesInTimeOn
          (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)) encBool
          (fun p =>
            let chL := (Encryption.encChoiceOut encBool p.2).length
            let ctM := if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ then ctLen κ
              else cE * (p.1.1 + p.1.2.length + 2) ^ dE
            let t2M := if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ ∧ chL ≤ r.1 then r.2
              else mono2D (T₂ p.1.1) chL ctM
            cT * (p.1.1 + p.1.2.length + chL + ctM + t2M + 1) ^ dT)
          (keyDistTail encrypt adversary) := by
  let I := encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)
  let IB := encProd I encBool
  obtain ⟨cEP, dEP, cGP, dGP, cX, dX, hEP, hGP, hX⟩ := computesInTimeOn_keyDistTail_plumbing
  refine ⟨460 + 4 * cEP * 18 ^ dEP + 2 * cE * 2 ^ dE + 4 * cGP * 37 ^ dGP + cX * 37 ^ dX,
    2 + max dEP (max dE (max dGP dX)), fun pkLen ctLen κ r adversary T₂ hT₂ hguess hct => ?_⟩
  let ctM (p : (ℕ × List Bool) × Encryption.ChoiceOut Bool) : ℕ :=
    if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ then ctLen κ
    else cE * (p.1.1 + p.1.2.length + 2) ^ dE
  let t2M (p : (ℕ × List Bool) × Encryption.ChoiceOut Bool) : ℕ :=
    if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ ∧ (Encryption.encChoiceOut encBool p.2).length ≤ r.1
    then r.2
    else mono2D (T₂ p.1.1) (Encryption.encChoiceOut encBool p.2).length (ctM p)
  have hBody := computesInTimeOn_keyDistTail_body hencrypt hEP hGP hX pkLen ctLen κ r adversary T₂
    hT₂ hguess hct
  refine ((ComputesInTimeOn.bind_with
    (t₁ := fun _ => 1)
    (second := fun (p : (ℕ × List Bool) × Encryption.ChoiceOut Bool) (bit : Bool) => do
      let c ← encrypt p.1.1 p.1.2
        (if bit then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2)
      let g ← adversary.guess p.1.1 (Encryption.ChoiceOut.state p.2) c
      return g ^^ bit)
    (t₂ := fun q : ((ℕ × List Bool) × Encryption.ChoiceOut Bool) × Bool =>
      let LB := (IB q).length
      let LG := 2 * LB + 1 + ctM q.1
      6 * LB + 2 * (2 * (cEP * (LB + 1) ^ dEP) + cE * (q.1.1.1 + q.1.1.2.length + 2) ^ dE + 4) +
        (6 * LG + 2 * (2 * (cGP * (LG + 1) ^ dGP) + t2M q.1 + 4) +
          cX * (4 * LB + 2 * ctM q.1 + 5) ^ dX + 8) + 8)
    (ComputesInTimeOn.uniform_bool I) hBody
    (t₂' := fun p =>
      let L := (I p).length
      let LB := 2 * L + 2
      let LG := 2 * LB + 1 + ctM p
      6 * LB + 2 * (2 * (cEP * (LB + 1) ^ dEP) + cE * (p.1.1 + p.1.2.length + 2) ^ dE + 4) +
        (6 * LG + 2 * (2 * (cGP * (LG + 1) ^ dGP) + t2M p + 4) +
          cX * (4 * LB + 2 * ctM p + 5) ^ dX + 8) + 8)
    fun p bit _ => by
      have hLen : (IB (p, bit)).length = 2 * (I p).length + 2 := by dsimp only [IB]; enc_len
      rw [hLen]).mono fun p => by
    have hLen : (I p).length = 4 * p.1.1 + 2 * p.1.2.length +
        (Encryption.encChoiceOut encBool p.2).length + 3 := by dsimp only [I]; enc_len
    rw [hLen]
    exact keyDistTail_arith cE dE cEP dEP cGP dGP cX dX p.1.1 p.1.2.length
      (Encryption.encChoiceOut encBool p.2).length (ctM p) (t2M p)).congr fun _ => rfl

private theorem lwePrep_arith (cE dE cT dT cP dP κ lpk pkLen ctLen r1 r2 t1 t2M : ℕ)
    (hlpk : lpk ≤ pkLen) (ht1 : t1 ≤ r1) (ht2 : t2M = r2) :
    6 * (2 * κ + 1 + lpk) + 2 * (2 * (cP * (2 * κ + 1 + lpk + 1) ^ dP) + t1 + 4) +
      cT * (κ + lpk + t1 + ctLen + t2M + 1) ^ dT + 8 ≤
      (26 + 4 * cP * 3 ^ dP + cT * (3 + cE * 2 ^ dE) ^ dT) *
        (κ + pkLen + ctLen + r1 + r2 + 1) ^ (1 + max dP (dT * max dE 1)) := by
  let S := κ + pkLen + ctLen + r1 + r2 + 1
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hedT : max dE 1 * dT ≤ 1 + max dP (dT * max dE 1) := by
    rw [mul_comm (max dE 1) dT]
    exact le_trans (le_max_right _ _) (Nat.le_add_left _ _)
  have hT : κ + lpk + t1 + ctLen + t2M + 1 ≤ (3 + cE * 2 ^ dE) * S ^ (max dE 1) := by
    have h1 : κ + lpk + t1 + ctLen + t2M + 1 ≤ 3 * S := by rw [ht2]; dsimp only [S]; omega
    have hS1 : S ≤ S ^ (max dE 1) := Nat.le_self_pow (by omega) S
    exact (h1.trans (Nat.mul_le_mul_left 3 hS1)).trans
      (by rw [Nat.add_mul]; exact Nat.le_add_right _ _)
  have h26 : 6 * (2 * κ + 1 + lpk) + 2 * (t1 + 4) + 8 ≤ 26 * S := by
    dsimp only [S]; omega
  have hP' : 2 * κ + 1 + lpk + 1 ≤ 3 * S := by dsimp only [S]; omega
  exact Encryption.lwePrepStep_arith hS
    (le_trans (le_max_left _ _) (Nat.le_add_left _ _)) hedT (by omega) h26 hP' hT

/-- **Concrete runtime bound for `Regev.lweDistinguisher`**: uniform polynomial overhead over
the adversary's concrete bounds `(r.1, r.2)` and parameter sizes. -/
private theorem lweDistinguisher_hBind {n m w : ℕ → ℕ} {cE dE cT dT cP dP : ℕ}
    (hP : ComputableInTimeAndSpace (fun p : ℕ × List Bool => p)
      (encProd encUnary encBits) (encProd encUnary encBits)
      (fun p => cP * ((encProd encUnary encBits p).length + 1) ^ dP)
      (fun p => cP * ((encProd encUnary encBits p).length + 1) ^ dP))
    (κ : ℕ) (r : ℕ × ℕ) (adversary : Encryption.Adversary)
    (T₁ : ℕ → ℕ → ℕ) (T₂ : ℕ → ℕ → ℕ → ℕ)
    (hT₁ : ∀ l ≤ m κ * (n κ + 1) * w κ, T₁ κ l ≤ r.1)
    (hChoose : ComputesInTime (Encryption.encChoiceOut encBool) T₁ adversary.choose)
    (hTail : ComputesInTimeOn
      (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBool)) encBool
      (fun p =>
        let chL := (Encryption.encChoiceOut encBool p.2).length
        let ctM := if p.1.1 = κ ∧ p.1.2.length ≤ m κ * (n κ + 1) * w κ then (n κ + 1) * w κ
          else cE * (p.1.1 + p.1.2.length + 2) ^ dE
        let t2M := if p.1.1 = κ ∧ p.1.2.length ≤ m κ * (n κ + 1) * w κ ∧ chL ≤ r.1 then r.2
          else mono2D (T₂ p.1.1) chL ctM
        cT * (p.1.1 + p.1.2.length + chL + ctM + t2M + 1) ^ dT)
      (keyDistTail (fun k => encryptSerialized (n k) (m k) (w k)) adversary)) :
    let pkLen (k : ℕ) := m k * (n k + 1) * w k
    let ctLen (k : ℕ) := (n k + 1) * w k
    let ctM₀ (κ' lpk : ℕ) : ℕ :=
      if κ' = κ ∧ lpk ≤ pkLen κ then ctLen κ else cE * (κ' + lpk + 2) ^ dE
    let t2M₀ (κ' lpk : ℕ) : ℕ :=
      if κ' = κ ∧ lpk ≤ pkLen κ then r.2 else mono2D (T₂ κ') (T₁ κ' lpk) (ctM₀ κ' lpk)
    ComputesInTimeOn (encProd encUnary encBits) encBool
      (fun p =>
        6 * (encProd encUnary encBits p).length +
          2 * (2 * (cP * ((encProd encUnary encBits p).length + 1) ^ dP) +
            T₁ p.1 p.2.length + 4) +
          cT * (p.1 + p.2.length + T₁ p.1 p.2.length + ctM₀ p.1 p.2.length +
            t2M₀ p.1 p.2.length + 1) ^ dT + 8)
      (fun p => do
        let choice ← adversary.choose p.1 p.2
        keyDistTail (fun k => encryptSerialized (n k) (m k) (w k)) adversary (p, choice)) := by
  intro pkLen ctLen ctM₀ t2M₀
  refine ComputesInTimeOn.bind_with
    (second := fun (p : ℕ × List Bool) (c : Encryption.ChoiceOut Bool) =>
      keyDistTail (fun k => encryptSerialized (n k) (m k) (w k)) adversary (p, c))
    (t₂ := fun p : (ℕ × List Bool) × Encryption.ChoiceOut Bool =>
      let chL := (Encryption.encChoiceOut encBool p.2).length
      let ctM := if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ then ctLen κ
        else cE * (p.1.1 + p.1.2.length + 2) ^ dE
      let t2M := if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ ∧ chL ≤ r.1 then r.2
        else mono2D (T₂ p.1.1) chL ctM
      cT * (p.1.1 + p.1.2.length + chL + ctM + t2M + 1) ^ dT)
    (hChoose.preprocess hP) hTail
    (t₂' := fun p =>
      cT * (p.1 + p.2.length + T₁ p.1 p.2.length + ctM₀ p.1 p.2.length +
        t2M₀ p.1 p.2.length + 1) ^ dT)
    fun p choice hch => by
      have hchLen := hChoose.length_le p.1 p.2 hch
      dsimp only [ctM₀, t2M₀]
      refine Nat.mul_le_mul_left cT (Nat.pow_le_pow_left ?_ dT)
      by_cases hκ : p.1 = κ ∧ p.2.length ≤ pkLen κ
      · rcases hκ with ⟨h1, h2⟩
        rw [h1] at hchLen
        have hle : (Encryption.encChoiceOut encBool choice).length ≤ r.1 :=
          hchLen.trans (hT₁ p.2.length h2)
        simp only [h1, h2, hle, and_self, ite_true]
        omega
      · have hfalse : ¬ (p.1 = κ ∧ p.2.length ≤ pkLen κ ∧
            (Encryption.encChoiceOut encBool choice).length ≤ r.1) :=
          fun ⟨a, b, _⟩ => hκ ⟨a, b⟩
        simp only [hκ, hfalse, ite_false]
        have hm := mono2D_mono (T₂ p.1) hchLen (le_rfl : ctM₀ p.1 p.2.length ≤ _)
        dsimp only [ctM₀] at hm
        simp only [hκ, ite_false] at hm
        exact Nat.add_le_add_right (Nat.add_le_add
          (Nat.add_le_add_right (Nat.add_le_add_left hchLen _) _) hm) 1

/-- **Concrete runtime bound for `Regev.lweDistinguisher`**: uniform polynomial overhead over
the adversary's concrete bounds `(r.1, r.2)` and decision-LWE input size `m κ * (n κ + 1) * w κ`. -/
theorem withinTimeUpTo_lweDistinguisher {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ C D : ℕ, ∀ (κ : ℕ) (r : ℕ × ℕ) (adversary : Encryption.Adversary),
      Encryption.AdversaryWithinTime encBool (fun k => m k * (n k + 1) * w k)
        (fun k => (n k + 1) * w k) κ r adversary →
      Game.WithinTimeUpTo encBool (fun k => m k * (n k + 1) * w k) κ
        (C * (κ + m κ * (n κ + 1) * w κ + (n κ + 1) * w κ + r.1 + r.2 + 1) ^ D)
        (lweDistinguisher n m w adversary) := by
  obtain ⟨cE, dE, hEnc⟩ := exists_computesInTimeOn_encryptSerialized hn hm hw
  obtain ⟨cT, dT, hTailFn⟩ := computesInTimeOn_keyDistTail
    (encrypt := fun k => encryptSerialized (n k) (m k) (w k)) hEnc
  obtain ⟨cP, dP, hP⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime (fun p : ℕ × List Bool => p)
        (encProd encUnary encBits) (encProd encUnary encBits) by fun_prop)
  refine ⟨26 + 4 * cP * 3 ^ dP + cT * (3 + cE * 2 ^ dE) ^ dT, 1 + max dP (dT * max dE 1),
    fun κ r adversary ⟨⟨T₁, hT₁, hChoose⟩, ⟨T₂, hT₂, hGuess⟩⟩ => ?_⟩
  let pkLen (k : ℕ) := m k * (n k + 1) * w k
  let ctLen (k : ℕ) := (n k + 1) * w k
  have hCt : ∀ pk m' c, pk.length ≤ pkLen κ →
      c ∈ (ProbComp.eval (encryptSerialized (n κ) (m κ) (w κ) pk m')).support →
      c.length ≤ ctLen κ := fun pk m' c _ hc =>
    le_of_eq (length_of_mem_support_encryptSerialized hc)
  have hTail := hTailFn pkLen ctLen κ r adversary T₂ hT₂ hGuess hCt
  have hBind := lweDistinguisher_hBind hP κ r adversary T₁ T₂ hT₁ hChoose hTail
  let ctM₀ (κ' lpk : ℕ) : ℕ :=
    if κ' = κ ∧ lpk ≤ pkLen κ then ctLen κ else cE * (κ' + lpk + 2) ^ dE
  let t2M₀ (κ' lpk : ℕ) : ℕ :=
    if κ' = κ ∧ lpk ≤ pkLen κ then r.2 else mono2D (T₂ κ') (T₁ κ' lpk) (ctM₀ κ' lpk)
  let T_out (κ' lpk : ℕ) : ℕ :=
    6 * (2 * κ' + 1 + lpk) + 2 * (2 * (cP * (2 * κ' + 1 + lpk + 1) ^ dP) + T₁ κ' lpk + 4) +
      cT * (κ' + lpk + T₁ κ' lpk + ctM₀ κ' lpk + t2M₀ κ' lpk + 1) ^ dT + 8
  have hArith : ∀ lpk ≤ pkLen κ, T_out κ lpk ≤
      (26 + 4 * cP * 3 ^ dP + cT * (3 + cE * 2 ^ dE) ^ dT) *
        (κ + m κ * (n κ + 1) * w κ + (n κ + 1) * w κ + r.1 + r.2 + 1) ^
          (1 + max dP (dT * max dE 1)) := fun lpk hlpk => by
    have hct_eq : ctM₀ κ lpk = ctLen κ := by simp only [ctM₀, hlpk, and_self, ite_true]
    have ht2_eq : t2M₀ κ lpk = r.2 := by simp only [t2M₀, hlpk, and_self, ite_true]
    dsimp only [T_out]; rw [hct_eq]
    exact lwePrep_arith cE dE cT dT cP dP κ lpk (pkLen κ) (ctLen κ) r.1 r.2
      (T₁ κ lpk) (t2M₀ κ lpk) hlpk (hT₁ lpk hlpk) ht2_eq
  have hCongr : ∀ p : ℕ × List Bool,
      ProbComp.eval (do let choice ← adversary.choose p.1 p.2
                        keyDistTail (fun k => encryptSerialized (n k) (m k) (w k))
                          adversary (p, choice)) =
        ProbComp.eval (lweDistinguisher n m w adversary p.1 p.2) := fun p =>
    congrArg ProbComp.eval (by
      simp only [lweDistinguisher, Encryption.keyDistinguisher, Encryption.keyDistinguisherOn,
        keyDistTail, ite_true])
  refine ⟨T_out, hArith, (hBind.mono fun p => ?_).congr hCongr⟩
  have hlen : (encProd encUnary encBits p).length = 2 * p.1 + 1 + p.2.length := by enc_len
  dsimp only [T_out]; rw [hlen]

/-- **Control-unbounded step-only transfer helper (not a concrete computational security
theorem)**: single-challenge IND-CPA advantage bound of Regev encryption via
`Game.IndistinguishableWithin`, parameterized by concrete `(t', ε_lwe)` decision LWE. Because
`Game.WithinTimeUpTo` and `Encryption.AdversaryWithinTime` do not bound finite control (`#5285`,
`#11120`), this establishes a conditional step-schedule transfer only. -/
theorem indCPAWithin_of_withinTimeUpTo_step {n m w η : ℕ → ℕ} {ε_lwe : ℕ → ℕ → ℝ≥0}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hLWE : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) κ) (W κ))
      (fun (W : Distinguisher) κ => distinguishingGame (LWE.uniformEnsemble n m w κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun k => m k * (n k + 1) * w k)) ε_lwe) :
    ∃ C D : ℕ,
      Game.IndistinguishableWithin
        (fun (adversary : Encryption.Adversary) κ =>
          ProbComp.eval (Encryption.game
            (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
            (fun k => encryptSerialized (n k) (m k) (w k)) adversary false κ))
        (fun (adversary : Encryption.Adversary) κ =>
          ProbComp.eval (Encryption.game
            (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
            (fun k => encryptSerialized (n k) (m k) (w k)) adversary true κ))
        (fun κ (r : ℕ × ℕ) adversary =>
          Encryption.AdversaryWithinTime encBool (fun k => m k * (n k + 1) * w k)
            (fun k => (n k + 1) * w k) κ r adversary)
        (fun κ r =>
          2 * ε_lwe κ (C * (κ + m κ * (n κ + 1) * w κ + (n κ + 1) * w κ + r.1 + r.2 + 1) ^ D) +
            hidingError (n κ) (m κ) (w κ)) := by
  obtain ⟨C, D, hTime⟩ := withinTimeUpTo_lweDistinguisher hn hm hw
  refine ⟨C, D, fun κ r adversary hadv => ?_⟩
  have hRed := hLWE κ _ (lweDistinguisher n m w adversary) (hTime κ r adversary hadv)
  exact (advantage_game_le n m w η adversary κ).trans
    (add_le_add (mul_le_mul_of_nonneg_left hRed (by positivity)) le_rfl)

/-! ### Concrete `(t, q, ε)` adaptive left-or-right security -/

/-- **Concrete runtime bound for `Regev.lorLweDistinguisher`** with fixed query budget `q`:
uniform polynomial overhead over `LoRAdversaryWithinTime` resources `r : Encryption.LoRResource`. -/
theorem withinTimeUpTo_lorLweDistinguisher {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ C D : ℕ, ∀ (q κ : ℕ) (r : Encryption.LoRResource) (adversary : Encryption.LoRAdversary),
      Encryption.LoRAdversaryWithinTime encBool (fun k => m k * (n k + 1) * w k)
        (fun k => (n k + 1) * w k) q κ r adversary →
      Game.WithinTimeUpTo encBool (fun k => m k * (n k + 1) * w k) κ
        (C * (κ + m κ * (n κ + 1) * w κ + r.start + r.query + r.guess +
          q * (r.stateGrowth + (n κ + 1) * w κ + 1) + 1) ^ D)
        (lorLweDistinguisher n m w (fun _ => q) adversary) := by
  obtain ⟨cE, dE, hEnc⟩ := exists_computesInTimeOn_encryptSerialized hn hm hw
  obtain ⟨C₀, D₀, hLor⟩ := Encryption.withinTimeUpTo_lorKeyDistinguisherConst
    (encrypt := fun k => encryptSerialized (n k) (m k) (w k))
    (te := fun κ lpk _ => cE * (κ + lpk + 2) ^ dE) hEnc
  refine ⟨C₀ * (1 + cE * 2 ^ dE) ^ D₀, D₀ * max dE 1, fun q κ r adversary hadv => ?_⟩
  let pkLen (k : ℕ) := m k * (n k + 1) * w k
  let ctLen (k : ℕ) := (n k + 1) * w k
  have hwt := hLor pkLen ctLen q κ r adversary hadv fun pk m' c _ _ hc =>
    le_of_eq (length_of_mem_support_encryptSerialized hc)
  rcases hwt with ⟨T, hT, hcomp⟩
  refine ⟨T, fun lpk hlpk => (hT lpk hlpk).trans ?_, hcomp⟩
  set S := κ + pkLen κ + r.start + r.query + r.guess + q * (r.stateGrowth + ctLen κ + 1) + 1
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hm2d : mono2D (fun lpk _ => cE * (κ + lpk + 2) ^ dE) (pkLen κ) r.query ≤
      cE * 2 ^ dE * S ^ (max dE 1) := by
    refine Finset.sup_le fun i hi => Finset.sup_le fun _ _ => ?_
    have hi' : i ≤ pkLen κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_pow_le_lin hS (le_max_left _ _) (by dsimp only [S]; omega)
  have hS1 : S ≤ S ^ (max dE 1) := Nat.le_self_pow (by omega) S
  have harg : κ + pkLen κ + r.start + r.query + r.guess + q * (r.stateGrowth + ctLen κ + 1) +
      mono2D (fun lpk _ => cE * (κ + lpk + 2) ^ dE) (pkLen κ) r.query + 1 ≤
      (1 + cE * 2 ^ dE) * S ^ (max dE 1) := by
    calc κ + pkLen κ + r.start + r.query + r.guess + q * (r.stateGrowth + ctLen κ + 1) +
          mono2D (fun lpk _ => cE * (κ + lpk + 2) ^ dE) (pkLen κ) r.query + 1
        = S + mono2D (fun lpk _ => cE * (κ + lpk + 2) ^ dE) (pkLen κ) r.query := by
          dsimp only [S]; omega
      _ ≤ S ^ (max dE 1) + cE * 2 ^ dE * S ^ (max dE 1) := Nat.add_le_add hS1 hm2d
      _ = (1 + cE * 2 ^ dE) * S ^ (max dE 1) := by ring
  calc C₀ * (κ + pkLen κ + r.start + r.query + r.guess + q * (r.stateGrowth + ctLen κ + 1) +
          mono2D (fun lpk _ => cE * (κ + lpk + 2) ^ dE) (pkLen κ) r.query + 1) ^ D₀
      ≤ C₀ * ((1 + cE * 2 ^ dE) * S ^ (max dE 1)) ^ D₀ :=
        Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left harg D₀)
    _ = C₀ * (1 + cE * 2 ^ dE) ^ D₀ * S ^ (D₀ * max dE 1) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm (max dE 1) D₀, mul_assoc]

/-- **Control-unbounded step-only transfer helper (not a concrete computational security
theorem)**: adaptive `(t, q, ε)` left-or-right IND-CPA advantage bound on `lorGameSerialized` via
`Game.IndistinguishableWithin`. Because `Game.WithinTimeUpTo` and
`Encryption.LoRAdversaryWithinTime` do not bound finite control (`#5285`, `#11120`),
this establishes a conditional step-schedule transfer only. -/
theorem lorIndCPAWithin_of_withinTimeUpTo_step {n m w η Q : ℕ → ℕ} {ε_lwe : ℕ → ℕ → ℝ≥0}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hLWE : Game.IndistinguishableWithin
      (fun (W : Distinguisher) κ =>
        distinguishingGame (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) κ) (W κ))
      (fun (W : Distinguisher) κ => distinguishingGame (LWE.uniformEnsemble n m w κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun k => m k * (n k + 1) * w k)) ε_lwe) :
    ∃ C D : ℕ,
      Game.IndistinguishableWithin
        (fun (adversary : Encryption.LoRAdversary) κ =>
          ProbComp.eval (lorGameSerialized n m w η Q adversary false κ))
        (fun (adversary : Encryption.LoRAdversary) κ =>
          ProbComp.eval (lorGameSerialized n m w η Q adversary true κ))
        (fun κ (r : Encryption.LoRResource) adversary =>
          Encryption.LoRAdversaryWithinTime encBool (fun k => m k * (n k + 1) * w k)
            (fun k => (n k + 1) * w k) (Q κ) κ r adversary)
        (fun κ r =>
          2 * ε_lwe κ (C * (κ + m κ * (n κ + 1) * w κ + r.start + r.query + r.guess +
            Q κ * (r.stateGrowth + (n κ + 1) * w κ + 1) + 1) ^ D) +
            Q κ * hidingError (n κ) (m κ) (w κ)) := by
  obtain ⟨C, D, hTime⟩ := withinTimeUpTo_lorLweDistinguisher hn hm hw
  refine ⟨C, D, fun κ r adversary hadv => ?_⟩
  have hRed := hLWE κ _ (lorLweDistinguisher n m w (fun _ => Q κ) adversary)
    (hTime (Q κ) κ r adversary hadv)
  have hMain := lorGameSerialized_advantage_le_two_mul n m w η (fun _ => Q κ) adversary κ
  exact hMain.trans (add_le_add (mul_le_mul_of_nonneg_left hRed (by positivity)) le_rfl)

end Cslib.Crypto.Regev
