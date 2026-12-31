/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ResourceBound
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Tri-factored universal simulation bounds

Arithmetic closure lemmas and universal-machine simulation bounds for tri-factored resource
expressions of the form `C * (M u) ^ K * (X u) ^ D`, separating an instance/index factor `M u` from
an auxiliary input-length factor `X u`. These bounds are shared by conditionally linear sampler
constructions (`CslibFrontier/Computability/PCP/TwoProverGame/CL/Sampler.lean`) and self-referential
gap-compression reductions
(`CslibFrontier/Computability/Complexity/Classes/MIPStar/GapCompression.lean`).

## Main results

* `Turing.MultiTapeTM.Universal.tri_bound_add`, `Turing.MultiTapeTM.Universal.tri_bound_pow`,
  `Turing.MultiTapeTM.Universal.tri_bound_mul`: closure of `C * M ^ K * X ^ D` bounds under
  addition, powers, and multiplication.
* `Turing.MultiTapeTM.Universal.computableInO_tri_prod`: pairing two tri-factored
  `ComputableInOWithOutput` computations.
* `Turing.MultiTapeTM.Universal.computableInO_tri_comp_polyTime`: post-composing a tri-factored
  computation with a `ComputableInPolyTime` function.
* `Turing.MultiTapeTM.Universal.computableInO_runWord_dynamic`: dynamic universal-simulation cost
  bound for `Universal.runWord (dFn u) (wFn u) (tFn u)` under a tri-factored clock bound.
* `Turing.MultiTapeTM.Universal.exists_desc_of_tri`: extracting a `Universal.Desc` with a
  tri-factored `runWord` clock from a tri-factored `ComputableInOWithOutput` certificate.
-/

public section

namespace Turing.MultiTapeTM.Universal

/-- Sum closure for tri-factored bounds `C * M ^ K * X ^ D`. -/
theorem tri_bound_add {M X a b C₁ C₂ K₁ K₂ D₁ D₂ : ℕ} (hM : 1 ≤ M) (hX : 1 ≤ X)
    (ha : a ≤ C₁ * M ^ K₁ * X ^ D₁) (hb : b ≤ C₂ * M ^ K₂ * X ^ D₂) :
    a + b ≤ (C₁ + C₂) * M ^ max K₁ K₂ * X ^ max D₁ D₂ := by
  have h1 := ha.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C₁
    (Nat.pow_le_pow_right hM (le_max_left K₁ K₂))) (Nat.pow_le_pow_right hX (le_max_left D₁ D₂)))
  have h2 := hb.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C₂
    (Nat.pow_le_pow_right hM (le_max_right K₁ K₂))) (Nat.pow_le_pow_right hX (le_max_right D₁ D₂)))
  nlinarith

/-- Power closure for tri-factored bounds `C * M ^ K * X ^ D`. -/
theorem tri_bound_pow {M X a C K D e : ℕ} (ha : a ≤ C * M ^ K * X ^ D) :
    a ^ e ≤ C ^ e * M ^ (K * e) * X ^ (D * e) := by
  calc a ^ e ≤ (C * M ^ K * X ^ D) ^ e := Nat.pow_le_pow_left ha e
    _ = C ^ e * (M ^ K) ^ e * (X ^ D) ^ e := by rw [Nat.mul_pow, Nat.mul_pow]
    _ = C ^ e * M ^ (K * e) * X ^ (D * e) := by rw [← Nat.pow_mul, ← Nat.pow_mul]

/-- Product closure for tri-factored bounds `C * M ^ K * X ^ D`. -/
theorem tri_bound_mul {M X a b C₁ C₂ K₁ K₂ D₁ D₂ : ℕ}
    (ha : a ≤ C₁ * M ^ K₁ * X ^ D₁) (hb : b ≤ C₂ * M ^ K₂ * X ^ D₂) :
    a * b ≤ (C₁ * C₂) * M ^ (K₁ + K₂) * X ^ (D₁ + D₂) := by
  calc a * b ≤ (C₁ * M ^ K₁ * X ^ D₁) * (C₂ * M ^ K₂ * X ^ D₂) := Nat.mul_le_mul ha hb
    _ = (C₁ * C₂) * M ^ (K₁ + K₂) * X ^ (D₁ + D₂) := by
      rw [Nat.pow_add, Nat.pow_add]
      ring

/-- Pairing two tri-factored `ComputableInOWithOutput` computations preserves tri-factored
bounds. -/
theorem computableInO_tri_prod {α β₁ β₂ : Type}
    {encIn : α ↪ List Bool} {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool}
    {f₁ : α → β₁} {f₂ : α → β₂} {M X : α → ℕ} {C₁ K₁ D₁ C₂ K₂ D₂ : ℕ}
    (hM : ∀ u, 1 ≤ M u) (hX : ∀ u, 1 ≤ X u)
    (h₁ : ComputableInOWithOutput f₁ encIn enc₁
      (fun u => C₁ * (M u) ^ K₁ * (X u) ^ D₁) (fun u => C₁ * (M u) ^ K₁ * (X u) ^ D₁))
    (h₂ : ComputableInOWithOutput f₂ encIn enc₂
      (fun u => C₂ * (M u) ^ K₂ * (X u) ^ D₂) (fun u => C₂ * (M u) ^ K₂ * (X u) ^ D₂)) :
    ComputableInOWithOutput (fun u => (f₁ u, f₂ u)) encIn (encProd enc₁ enc₂)
      (fun u => (C₁ + C₂) * (M u) ^ max K₁ K₂ * (X u) ^ max D₁ D₂)
      (fun u => (C₁ + C₂) * (M u) ^ max K₁ K₂ * (X u) ^ max D₁ D₂) :=
  (h₁.prod h₂).mono_le (fun u => tri_bound_add (hM u) (hX u) le_rfl le_rfl)
    (fun u => tri_bound_add (hM u) (hX u) le_rfl le_rfl)

/-- Post-composing a tri-factored `ComputableInOWithOutput` computation with a
`ComputableInPolyTime` function preserves tri-factored bounds. -/
theorem computableInO_tri_comp_polyTime {α β γ : Type}
    {encIn : α ↪ List Bool} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {f : α → β} {g : α × β → γ} {M X : α → ℕ} {Cf Kf Df : ℕ}
    (hM : ∀ u, 1 ≤ M u) (hX : ∀ u, 1 ≤ X u)
    (hlen : ∀ u, (encIn u).length + 1 ≤ 4 * M u * X u)
    (hf : ComputableInOWithOutput f encIn encMid
      (fun u => Cf * (M u) ^ Kf * (X u) ^ Df) (fun u => Cf * (M u) ^ Kf * (X u) ^ Df))
    (hg : ComputableInPolyTime g (encProd encIn encMid) encOut) :
    ∃ C K D,
      ComputableInOWithOutput (fun u => g (u, f u)) encIn encOut
        (fun u => C * (M u) ^ K * (X u) ^ D) (fun u => C * (M u) ^ K * (X u) ^ D) := by
  obtain ⟨dg, _, hdg⟩ := hg.exists_degree
  obtain ⟨cf, hcf⟩ := hf.length_le
  have hcomp := hdg.inO.comp ((ComputableInOWithOutput.id' (encMid := encIn)).prod hf)
  let K₀ := max 1 Kf
  let D₀ := max 1 Df
  let C₀ := 4 + Cf
  let C₁ := 8 + cf * (Cf + 1) + 2
  refine ⟨C₀ + C₁ ^ dg, max K₀ (K₀ * dg), max D₀ (D₀ * dg), ?_⟩
  have hstep (u : α) :
      ((encIn u).length + Cf * (M u) ^ Kf * (X u) ^ Df) +
        ((encProd encIn encMid (u, f u)).length + 1) ^ dg ≤
        (C₀ + C₁ ^ dg) * (M u) ^ max K₀ (K₀ * dg) * (X u) ^ max D₀ (D₀ * dg) := by
    have hlen1 : (encIn u).length ≤ 4 * (M u) ^ 1 * (X u) ^ 1 := by
      have := hlen u
      simp only [pow_one]
      omega
    have hAB := tri_bound_add (hM u) (hX u) hlen1 (le_refl (Cf * (M u) ^ Kf * (X u) ^ Df))
    have hprod : (encProd encIn encMid (u, f u)).length + 1 ≤ C₁ * (M u) ^ K₀ * (X u) ^ D₀ := by
      set P := (M u) ^ K₀ * (X u) ^ D₀
      have hP1 : 1 ≤ P := Nat.mul_pos (Nat.one_le_pow _ _ (hM u)) (Nat.one_le_pow _ _ (hX u))
      have hmid_le : (encMid (f u)).length ≤ cf * (Cf + 1) * P := by
        have hpow1 : (M u) ^ Kf * (X u) ^ Df ≤ P :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (hM u) (le_max_right 1 Kf))
            (Nat.pow_le_pow_right (hX u) (le_max_right 1 Df))
        have hstep1 : Cf * (M u) ^ Kf * (X u) ^ Df + 1 ≤ (Cf + 1) * P := by
          rw [mul_assoc]
          nlinarith [hpow1, hP1]
        simpa only [mul_assoc] using (hcf u).trans (Nat.mul_le_mul_left cf hstep1)
      have hin_le : (encIn u).length ≤ 4 * P := by
        have hmx : M u * X u ≤ P := by
          simpa only [pow_one] using Nat.mul_le_mul (Nat.pow_le_pow_right (hM u) (le_max_left 1 Kf))
            (Nat.pow_le_pow_right (hX u) (le_max_left 1 Df))
        nlinarith [hlen u, hmx]
      rw [length_encProd, mul_assoc]
      change 2 * (encIn u).length + 1 + (encMid (f u)).length + 1 ≤ C₁ * P
      dsimp only [C₁]
      nlinarith [hmid_le, hin_le, hP1]
    exact tri_bound_add (hM u) (hX u) hAB (tri_bound_pow (e := dg) hprod)
  exact hcomp.mono_le hstep hstep

/-- Dynamic universal-simulation cost bound for `Universal.runWord (dFn u) (wFn u) (tFn u)` under a
tri-factored clock bound `tFn u ≤ Ct * (M u) ^ Kt * (X u) ^ dt`. -/
theorem computableInO_runWord_dynamic {α : Type} {enc : α ↪ List Bool}
    {dFn : α → Desc} {wFn : α → List Bool} {tFn M X : α → ℕ} {Ct Kt dt : ℕ}
    (hM : ∀ u, 1 ≤ M u) (hX : ∀ u, 1 ≤ X u)
    (hlen : ∀ u, (enc u).length + 1 ≤ 4 * M u * X u)
    (hd : ComputableInPolyTime dFn enc eDesc)
    (hw : ComputableInPolyTime wFn enc encBits)
    (ht : ComputableInPolyTime tFn enc encNat)
    (ht_le : ∀ u, tFn u ≤ Ct * (M u) ^ Kt * (X u) ^ dt) :
    ∃ C K deg,
      ComputableInOWithOutput (fun u => runWord (dFn u) (wFn u) (tFn u))
        enc (encSilentOption encBits)
        (fun u => C * (M u) ^ K * (X u) ^ deg)
        (fun u => C * (M u) ^ K * (X u) ^ deg) := by
  let simIn : α → Desc × List ℕ × ℕ := fun u => (dFn u, (wFn u).map eBit, tFn u)
  have hsimIn : ComputableInPolyTime simIn enc eIn := by
    have _ := computableInPolyTime_map_eBit.comp hw
    polytime [simIn]
  have hdec : ComputableInPolyTime
      (fun r : List ℕ × Bool => if r.2 then some (r.1.map (· != 0)) else none)
      eOut (encSilentOption encBits) := by polytime
  obtain ⟨d_in, e_in, hdeg_in⟩ := hsimIn.exists_degree
  obtain ⟨d_dec, _, hdeg_dec⟩ := hdec.exists_degree
  obtain ⟨c_in, hc_in⟩ := hdeg_in.2
  obtain ⟨c_out, hc_out⟩ := computableInO_universal_polynomialBound.length_le
  have hcomp := hdeg_dec.inO.comp (computableInO_universal_polynomialBound.comp hdeg_in.inO)
  let C₀ := 4 ^ d_in + (c_in * 4 ^ e_in + 1) ^ 4 * (Ct + 1) ^ 2
  let K₀ := max d_in (e_in * 4 + Kt * 2)
  let D₀ := max d_in (e_in * 4 + dt * 2)
  have hsq (u : α) : ((eIn (simIn u)).length + 1) ^ 2 * (tFn u + 1) ≤
      ((eIn (simIn u)).length + 1) ^ 4 * (tFn u + 1) ^ 2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
      (Nat.le_self_pow (by decide) _)
  refine ⟨C₀ + (c_out * (C₀ + 1) + 1) ^ d_dec, max K₀ (K₀ * d_dec), max D₀ (D₀ * d_dec), ?_⟩
  have hstep (u : α) :
      ((enc u).length + 1) ^ d_in + ((eIn (simIn u)).length + 1) ^ 4 * (tFn u + 1) ^ 2 +
        ((eOut (universal (simIn u))).length + 1) ^ d_dec ≤
        (C₀ + (c_out * (C₀ + 1) + 1) ^ d_dec) * (M u) ^ max K₀ (K₀ * d_dec) *
          (X u) ^ max D₀ (D₀ * d_dec) := by
    have hpow (k : ℕ) : ((enc u).length + 1) ^ k ≤ 4 ^ k * (M u) ^ k * (X u) ^ k := by
      simpa only [one_mul] using tri_bound_pow (e := k) (K := 1) (D := 1)
        (by simpa only [pow_one] using hlen u)
    have hIn : (eIn (simIn u)).length + 1 ≤
        (c_in * 4 ^ e_in + 1) * (M u) ^ e_in * (X u) ^ e_in := by
      have := (hc_in u).trans (Nat.mul_le_mul_left c_in (hpow e_in))
      nlinarith [Nat.one_le_pow e_in (M u) (hM u), Nat.one_le_pow e_in (X u) (hX u)]
    have htk : tFn u + 1 ≤ (Ct + 1) * (M u) ^ Kt * (X u) ^ dt := by
      nlinarith [ht_le u, Nat.one_le_pow Kt (M u) (hM u), Nat.one_le_pow dt (X u) (hX u)]
    have hmid := tri_bound_mul (tri_bound_pow (e := 4) hIn) (tri_bound_pow (e := 2) htk)
    have hbase := tri_bound_add (hM u) (hX u) (hpow d_in) hmid
    have hout1 : (eOut (universal (simIn u))).length + 1 ≤
        (c_out * (C₀ + 1) + 1) * (M u) ^ K₀ * (X u) ^ D₀ := by
      set P := (M u) ^ K₀ * (X u) ^ D₀
      have hP1 : 1 ≤ P := Nat.mul_pos (Nat.one_le_pow _ _ (hM u)) (Nat.one_le_pow _ _ (hX u))
      have h2a : (eOut (universal (simIn u))).length ≤ c_out * (C₀ * P + 1) := by
        simpa only [mul_assoc, C₀, K₀, D₀, P] using (hc_out (simIn u)).trans
          (Nat.mul_le_mul_left c_out
            (Nat.add_le_add_right ((hsq u).trans ((Nat.le_add_left _ _).trans hbase)) 1))
      have h2 := h2a.trans (Nat.mul_le_mul_left c_out (by nlinarith : C₀ * P + 1 ≤ (C₀ + 1) * P))
      rw [mul_assoc]
      change _ ≤ (c_out * (C₀ + 1) + 1) * P
      nlinarith [h2, hP1]
    exact tri_bound_add (hM u) (hX u) hbase (tri_bound_pow (e := d_dec) hout1)
  exact (hcomp.mono 2 (fun u => (hstep u).trans (by omega)) fun u =>
    (Nat.add_le_add_right (Nat.add_le_add_left (hsq u) _) _).trans
      ((hstep u).trans (by omega))).of_enc_eq fun _ => rfl

/-- Extract a `Universal.Desc` realizing a tri-factored `ComputableInOWithOutput` function with an
explicit tri-factored `runWord` clock. -/
theorem exists_desc_of_tri {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    {M X : α → ℕ} {C K D : ℕ} (hM : ∀ u, 1 ≤ M u) (hX : ∀ u, 1 ≤ X u)
    (hf : ComputableInOWithOutput f enc encBits
      (fun u => C * (M u) ^ K * (X u) ^ D) (fun u => C * (M u) ^ K * (X u) ^ D)) :
    ∃ (d : Desc) (C' : ℕ),
      ∀ u, runWord d (enc u) (C' * (M u) ^ K * (X u) ^ D) = some (f u) := by
  obtain ⟨c, hts, -⟩ := hf
  obtain ⟨_, State, _, tm, htm⟩ := hts
  have _ := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨desc eS eBit tm, c * (C + 1), fun u => ?_⟩
  obtain ⟨p, hp_head, hp_halt, hp_out, hp_len, -⟩ :=
    (tm.computesInTimeAndSpace_iff_exists_runPath).mp (htm u)
  have hlast : p.last = tm.runFrom (tm.initCfg (enc u)) p.length :=
    (tm.runPath_last_eq_runFrom p).trans (congrArg (fun cfg => tm.runFrom cfg p.length) hp_head)
  rw [hlast] at hp_halt hp_out
  have h1 : 1 ≤ (M u) ^ K * (X u) ^ D :=
    Nat.mul_pos (Nat.one_le_pow _ _ (hM u)) (Nat.one_le_pow _ _ (hX u))
  simpa only [hp_out, encBits_apply] using
    runWord_desc_of_halted eS tm hp_halt (by nlinarith [hp_len])

end Turing.MultiTapeTM.Universal
