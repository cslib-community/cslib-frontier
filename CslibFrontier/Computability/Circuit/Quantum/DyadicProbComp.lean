/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Output
public import CslibFrontier.Languages.Probabilistic.Basic

import Mathlib.Tactic.Ring

/-!
# Dyadic-Rationality Semantic Bridge from `GateCode` Circuits to `ProbComp`

Every circuit over the universal gate set `GateCode = {H, NOT, CNOT, Toffoli}` produces amplitudes
in `ℤ * (1 / √2)^h` on any computational basis input (`exists_dyadic_amplitudes_ofCodes`), so its
squared-norm measurement distribution is dyadic rational with a common power-of-two denominator
`2 ^ h` and equals `ProbComp.eval` of a finite `ProbComp` program
(`exists_probComp_eval_eq_measure_ofCodes`).

This semantic bridge allows downstream reductions to reuse `ProbComp`-indexed semantic bounds for
arbitrary unitary `GateCode` quantum circuits without changing the circuit's operational semantics.

## Main results

* `Cslib.Quantum.exists_dyadic_amplitudes_ofCodes`: every amplitude of `Circuit.ofCodes w gs` on a
  computational basis state lies in `ℤ * (1 / √2)^h`.
* `Cslib.Quantum.exists_probComp_eval_eq_measure_ofCodes`: every `GateCode` measurement
  distribution `Circuit.measure (Circuit.ofCodes w gs) x` equals `ProbComp.eval` of a finite
  `ProbComp` program.

## References

Original formalization infrastructure for `GateCode` circuit semantics.
-/

public section

namespace Cslib.Quantum

open Cslib.Probability Cslib.ProbComp Cslib.Quantum.GateCode
open scoped BigOperators ENNReal Real

/-- Every amplitude of a `{H, NOT, CNOT, Toffoli}` circuit on a computational basis state lies in
`ℤ * (1 / √2)^h` for a common integer exponent `h`. -/
theorem exists_dyadic_amplitudes_ofCodes (w : ℕ) (gs : List GateCode) (x : Fin w → Bool) :
    ∃ (h : ℕ) (a : (Fin w → Bool) → ℤ),
      ∀ y, (Circuit.run (Circuit.ofCodes w gs) x).ofLp y =
        (a y : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ h := by
  have hstep (pg : PlacedGate w) (g : GateCode) (hpg : g.toPlacedGate? w = some pg)
      {h : ℕ} {a : (Fin w → Bool) → ℤ} {ψ : Qubits w}
      (hψ : ∀ y, ψ.ofLp y = (a y : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ h) :
      ∃ (h' : ℕ) (a' : (Fin w → Bool) → ℤ),
        ∀ y, (pg.eval ψ).ofLp y = (a' y : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ h' := by
    have hlin : ψ = ∑ z : Fin w → Bool, ψ.ofLp z • ket z := by ext y; simp [ket_apply]
    rcases g with ⟨isH, t, cs⟩
    cases isH
    · have ht : t < w :=
        (GateCode.isSome_toPlacedGate?_iff.mp (Option.isSome_iff_exists.mpr ⟨pg, hpg⟩)).2.2
          t List.mem_cons_self
      let step (z : Fin w → Bool) : Fin w → Bool :=
        Function.update z ⟨t, ht⟩ (z ⟨t, ht⟩ ^^ cs.all fun c => (List.ofFn z).getD c false)
      refine ⟨h, fun y => ∑ z : Fin w → Bool, if y = step z then a z else 0, fun y => ?_⟩
      rw [hlin, map_sum]
      simp only [map_smul, GateCode.eval_toPlacedGate_ket hpg ht, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply, hψ,
        Int.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by by_cases hy : y = step z <;> simp [step, hy]
    · cases cs with
      | cons _ _ => simp [GateCode.toPlacedGate?] at hpg
      | nil =>
        have ht : t < w :=
          (GateCode.isSome_toPlacedGate?_iff.mp (Option.isSome_iff_exists.mpr ⟨pg, hpg⟩)).1
        refine ⟨h + 1, fun y => ∑ z : Fin w → Bool, ∑ c : Bool,
            if y = Function.update z ⟨t, ht⟩ c then
              (if z ⟨t, ht⟩ && c then (-1 : ℤ) else 1) * a z else 0, fun y => ?_⟩
        rw [hlin, map_sum]
        simp only [map_smul, GateCode.eval_toPlacedGate_hadamard_ket hpg ht, Finset.smul_sum,
          smul_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ket_apply, hψ, Int.cast_sum, Finset.sum_mul, pow_succ]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ => ?_
        by_cases hy : y = Function.update z ⟨t, ht⟩ c
        · cases z ⟨t, ht⟩ <;> cases c <;> simp [hy] <;> ring
        · simp [hy]
  induction gs using List.reverseRecOn with
  | nil =>
    exact ⟨0, fun y => if y = x then 1 else 0, fun y => by
      by_cases hy : y = x <;> simp [Circuit.run, ket_apply, hy]⟩
  | append_singleton gs g ih =>
    obtain ⟨h, a, ha⟩ := ih
    rw [Circuit.run, Circuit.ofCodes_append, Circuit.eval_append]
    cases hpg : g.toPlacedGate? w with
    | none => exact ⟨h, a, fun y => by simpa [Circuit.ofCodes, hpg, Circuit.run] using ha y⟩
    | some pg =>
      simpa [Circuit.ofCodes, hpg, Circuit.eval_cons, Circuit.eval_nil, Circuit.run] using
        hstep pg g hpg ha

private def pickBucket {α : Type} (fallback : α) : List (α × ℕ) → ℕ → α
  | [], _ => fallback
  | (a, k) :: rest, u => if u < k then a else pickBucket fallback rest (u - k)

private theorem card_filter_pickBucket {α : Type} [DecidableEq α] (fallback : α) :
    ∀ (l : List (α × ℕ)), (l.map Prod.fst).Nodup → ∀ (a : α),
      (Finset.univ.filter fun u : Fin (l.map Prod.snd).sum =>
        pickBucket fallback l u.val = a).card =
        if a ∈ l.map Prod.fst then ((l.filter fun p => p.1 = a).map Prod.snd).sum else 0
  | [], _, _ => by simp
  | (b, k) :: rest, hnodup, a => by
    have hnd := List.nodup_cons.mp hnodup
    have hsplit : (Finset.univ.filter fun u : Fin (k + (rest.map Prod.snd).sum) =>
        pickBucket fallback ((b, k) :: rest) u.val = a).card =
        (Finset.univ.filter fun _ : Fin k => b = a).card +
          (Finset.univ.filter fun u : Fin (rest.map Prod.snd).sum =>
            pickBucket fallback rest u.val = a).card := by
      simp only [Finset.card_filter, Fin.sum_univ_add]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by simp [pickBucket, i.isLt])
        (Finset.sum_congr rfl fun j _ => by simp [pickBucket])
    rw [show (((b, k) :: rest).map Prod.snd).sum = k + (rest.map Prod.snd).sum from rfl, hsplit,
      card_filter_pickBucket fallback rest hnd.2 a]
    by_cases hab : a = b
    · subst hab
      have hfilt : rest.filter (fun p => p.1 = a) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp hpa =>
          hnd.1 (List.mem_map.mpr ⟨p, hp, of_decide_eq_true hpa⟩)
      simp [hnd.1, hfilt]
    · by_cases hmem : a ∈ rest.map Prod.fst <;> simp [Ne.symm hab, hab, hmem]

/-- Every `{H, NOT, CNOT, Toffoli}` circuit measurement distribution
`Circuit.measure (Circuit.ofCodes w gs) x` is realized identically as `ProbComp.eval` of a finite
`ProbComp` program. -/
theorem exists_probComp_eval_eq_measure_ofCodes (w : ℕ) (gs : List GateCode) (x : Fin w → Bool) :
    ∃ prog : ProbComp (Fin w → Bool),
      ProbComp.eval prog = Circuit.measure (Circuit.ofCodes w gs) x := by
  classical
  obtain ⟨h, a, ha⟩ := exists_dyadic_amplitudes_ofCodes w gs x
  have : NeZero (2 ^ h) := ⟨(Nat.two_pow_pos h).ne'⟩
  let k (y : Fin w → Bool) : ℕ := (a y).natAbs ^ 2
  have hnorm_sq (y : Fin w → Bool) :
      ‖(Circuit.run (Circuit.ofCodes w gs) x).ofLp y‖ ^ 2 = (k y : ℝ) / (2 : ℝ) ^ h := by
    rw [ha y, norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, inv_pow, inv_pow,
      ← pow_mul, mul_comm h 2, pow_mul, Real.sq_sqrt zero_le_two, div_eq_mul_inv]
    simp [k]
  let l : List ((Fin w → Bool) × ℕ) := (Finset.univ.toList).map fun y => (y, k y)
  have hsum_nat : (l.map Prod.snd).sum = 2 ^ h := by
    have h1 : ∑ y : Fin w → Bool, (k y : ℝ) / (2 : ℝ) ^ h = 1 := by
      have hm := measureProb_univ (Circuit.run (Circuit.ofCodes w gs) x)
      rw [Circuit.norm_run, one_pow, measureProb] at hm
      simpa only [hnorm_sq] using hm
    rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)] at h1
    have h2 : ∑ y : Fin w → Bool, k y = 2 ^ h := by exact_mod_cast h1
    simpa [l, List.map_map, Function.comp_def] using h2
  have hnodup : (l.map Prod.fst).Nodup := by
    simpa [l, List.map_map, Function.comp_def] using Finset.nodup_toList (Finset.univ : Finset _)
  refine ⟨(fun u : Fin (2 ^ h) => pickBucket x l u.val) <$> ProbComp.uniform (Fin (2 ^ h)), ?_⟩
  ext y
  rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply, tsum_fintype]
  have hcard : (Finset.univ.filter fun u : Fin (2 ^ h) => pickBucket x l u.val = y).card = k y := by
    have hc := card_filter_pickBucket x l hnodup y
    rw [hsum_nat] at hc
    have hfilt : l.filter (fun p => p.1 = y) = [(y, k y)] := by
      have hcnt : Finset.univ.toList.filter (fun u => decide (u = y)) = [y] := by
        have hnd := (Finset.nodup_toList (Finset.univ : Finset (Fin w → Bool))).filter
          (fun u => decide (u = y))
        have hmem : y ∈ Finset.univ.toList.filter (fun u => decide (u = y)) :=
          List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ y), by simp⟩
        cases hf : Finset.univ.toList.filter (fun u => decide (u = y)) with
        | nil => rw [hf] at hmem; simp at hmem
        | cons z rest =>
          have hz_mem : z ∈ Finset.univ.toList.filter (fun u => decide (u = y)) := by
            rw [hf]; exact List.mem_cons_self
          have hz : z = y := of_decide_eq_true (List.mem_filter.mp hz_mem).2
          subst hz
          cases rest with
          | nil => rfl
          | cons z' rest' =>
            have hz'_mem : z' ∈ Finset.univ.toList.filter (fun u => decide (u = z)) := by
              rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self
            have hz' : z' = z := of_decide_eq_true (List.mem_filter.mp hz'_mem).2
            rw [hf, hz', List.nodup_cons] at hnd
            exact (hnd.1 List.mem_cons_self).elim
      simpa [l, Function.comp_def, hcnt] using
        List.filter_map (l := Finset.univ.toList) (f := fun z : Fin w → Bool => (z, k z))
          (p := fun p : (Fin w → Bool) × ℕ => decide (p.1 = y))
    simpa [l, List.map_map, Function.comp_def, hfilt] using hc
  rw [Circuit.measure_apply, hnorm_sq y, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, eq_comm (a := y), hcard, Nat.cast_pow,
    Nat.cast_ofNat]

end Cslib.Quantum

end
