/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceLoopBound
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkLoop
public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.IncidenceBranching
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkAdmissible
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkBuilder
import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.TruncatedEntry

/-!
# A native incidence-network counter for one sparse branch

At fixed degree and sparsity exponents, all degree arrays share one native counting
certificate. Every streamed contraction runs with size parameter `n ⌈log₂ ⌈log₂ n⌉⌉`.

This is the resource step on a reduced branch in the proof of Lemma D.2. The separate
identification of the contraction sum with the common-zero count is tracked in #1538.

## Main definitions

* `Cslib.Circuits.Frontier.IncidenceNetwork.degreeCap` chooses the linear total degree budget.

## Main results

* `Cslib.Circuits.Frontier.IncidenceNetwork.exists_incidenceCount_certificate` gives a native
  streamed counter with the sharp time and polynomial space bounds on reduced branches.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma D.2, pp. 54–57.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.Complexity Cslib.Complexity.SubexponentialSAT.IncidenceBranching
open Cslib.GenericRAM Turing.MultiTapeTM ComputableInPolyTime

/-- The incidence budget for branch equations of degree at most `k`. Using at least degree one
also covers constant systems in the linear-cap estimates. -/
@[expose] def degreeCap (k n m : ℕ) : ℕ := max 1 k * (m + 2 * n)

/-- A uniform native certificate for the modular branch counter, with an explicit factor
for the number of degree arrays in its time bound and polynomial workspace. -/
private theorem exists_incidenceCount_certificate_raw (k c : ℕ) :
    ∃ (cs : NativeCertificate (fun p : ℕ × List (List (List ℕ)) =>
          incidenceCount (degreeCap k p.1 p.2.length, p.1, p.2))
        (encProd encUnary encSparseSystem) encNat) (a n₀ : ℕ),
      ∀ n ≥ n₀, ∀ sys, IsSparseBranch k c n sys →
        cs.time (n, sys) ≤ (arrayCount (degreeCap k n sys.length) n + 1) *
          (a * ((encProd encUnary encSparseSystem (n, sys)).length + 1) ^ a *
            2 ^ (a * sizeParam n / Nat.sqrt (Nat.log 2 (sizeParam n)))) ∧
        cs.space (n, sys) ≤ a * ((encProd encUnary encSparseSystem (n, sys)).length + 1) ^ a := by
  let input := encProd encUnary encSparseSystem
  let cap (p : ℕ × List (List (List ℕ))) := degreeCap k p.1 p.2.length
  let d := max c (max 1 k * (c + 2))
  obtain ⟨C, n₁, hadm⟩ := exists_truncEntryAdmissible d
  have hn := fst encUnary encSparseSystem
  have hsys := snd encUnary encSparseSystem
  have hcap : ComputableInPolyTime cap input encUnary :=
    unary_mul' (const (max 1 k)) (unary_add' ((length_list encSparseEquation).comp hsys)
      (unary_mul' (const 2) hn))
  have hp := fst input encNat
  have hb := indexedNetwork_polyTime (hcap.comp hp) (hn.comp hp) (hsys.comp hp) (snd input encNat)
  have hcount := arrayCount_polyTime.comp (hcap.prod hn)
  have hmod := binary_two_pow.comp (unary_add' hn (const 1))
  obtain ⟨cs, a, ha⟩ := CountingSimulation.exists_truncSum_certificate
    (CountingSimulation.truncEntryContractionAlgorithm incCertificate) hb hmod hcount
    (fun _ => Nat.two_pow_pos _) C 2 (fun p => sizeParam p.1)
  refine ⟨cs.congr (fun p => ?_), a, max 4 n₁, fun n hn₀ sys h => ?_⟩
  · rw [incidenceCount, CountingSimulation.truncSum_eq, CountingSimulation.truncSum_eq]
    rfl
  have hn4 : 4 ≤ n := by omega
  have hlam : 2 ≤ Nat.clog 2 n := (Nat.clog_mono_right 2 hn4 : Nat.clog 2 4 ≤ _)
  have hs : n ≤ sizeParam n := Nat.le_mul_of_pos_right _ (Nat.clog_pos one_lt_two hlam)
  apply ha (n, sys)
  · exact (by omega : 2 ≤ n).trans hs
  · intro i _
    have hcd := le_max_left c (max 1 k * (c + 2))
    have hsize (h' : ℕ) (hh : h' ≤ Nat.clog 2 n ^ c) : h' ≤ Nat.clog 2 n ^ d :=
      hh.trans (Nat.pow_le_pow_right (by omega) hcd)
    have hlen := h.length_le
    have hcap₁ : n ≤ cap (n, sys) := (by omega : n ≤ sys.length + 2 * n).trans
      (Nat.le_mul_of_pos_left _ (by simp : 0 < max 1 k))
    have hcap₂ : cap (n, sys) ≤ d * n := by
      calc
        _ ≤ max 1 k * (c * n + 2 * n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hlen _)
        _ = (max 1 k * (c + 2)) * n := by ring
        _ ≤ d * n := Nat.mul_le_mul_right _ (le_max_right ..)
    have hprec : n + 1 ≤ 2 * sizeParam n := by omega
    exact ⟨Nat.succ_pos _, hprec, Nat.succ_pos _, hprec, hadm n (by omega) _ _ _
      (hlen.trans (Nat.mul_le_mul_right _ hcd)) hcap₁ hcap₂
      (fun eq he => hsize _ (h.scope_le eq he)) h.vars_lt
      (fun v hv => hsize _ (h.varDegree_le v hv))⟩

/-- The native branch counter runs in polynomial workspace and in time polynomial in the
input length times `2 ^ O(n log log n / √log n)` on every sufficiently large sparse branch. -/
theorem exists_incidenceCount_certificate (k c : ℕ) :
    ∃ (cs : NativeCertificate (fun p : ℕ × List (List (List ℕ)) =>
          incidenceCount (degreeCap k p.1 p.2.length, p.1, p.2))
        (encProd encUnary encSparseSystem) encNat) (a n₀ : ℕ),
      ∀ n ≥ n₀, ∀ sys, IsSparseBranch k c n sys →
        cs.time (n, sys) ≤ a * ((encProd encUnary encSparseSystem (n, sys)).length + 1) ^ a *
          2 ^ (a * sizeParam n / Nat.sqrt (Nat.log 2 n)) ∧
        cs.space (n, sys) ≤ a * ((encProd encUnary encSparseSystem (n, sys)).length + 1) ^ a := by
  obtain ⟨cs, a, n₁, ha⟩ := exists_incidenceCount_certificate_raw k c
  let d := max 1 k * (c + 2)
  obtain ⟨n₂, harrays⟩ := exists_arrayCount_le d
  let b := a + 4 * (d + 2) + 1
  refine ⟨cs, b, max 4 (max n₁ n₂), fun n hn sys h => ?_⟩
  let L := (encProd encUnary encSparseSystem (n, sys)).length
  let s := sizeParam n
  let r := Nat.sqrt (Nat.log 2 n)
  have hn4 : 4 ≤ n := by omega
  have hlam : 2 ≤ Nat.clog 2 n := (Nat.clog_mono_right 2 hn4 : Nat.clog 2 4 ≤ _)
  have hns : n ≤ s := Nat.le_mul_of_pos_right _ (Nat.clog_pos one_lt_two hlam)
  have hr : 0 < r := Nat.one_le_sqrt_log_two (by omega)
  have hrs : r ≤ s := (Nat.sqrt_le_self _).trans ((Nat.log_le_self 2 n).trans hns)
  have hcap : degreeCap k n sys.length ≤ d * n := by
    unfold degreeCap d
    rw [Nat.mul_assoc, Nat.add_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right h.length_le _)
  have hc := harrays n (by omega) _ hcap
  have hcount : arrayCount (degreeCap k n sys.length) n + 1 ≤ 2 ^ (4 * (d + 2) * n / r + 1) := by
    rw [pow_succ]
    exact (Nat.add_le_add hc Nat.one_le_two_pow).trans_eq (Nat.mul_two _).symm
  have he : (4 * (d + 2) * n / r + 1) + a * s / (Nat.log 2 s).sqrt ≤ b * s / r := by
    have hden : a * s / (Nat.log 2 s).sqrt ≤ a * s / r :=
      Nat.div_le_div_left (Nat.sqrt_log_two_mono hns) hr
    apply (Nat.le_div_iff_mul_le hr).mpr
    calc
      _ ≤ (4 * (d + 2) * n / r + 1 + a * s / r) * r := by gcongr
      _ = (4 * (d + 2) * n / r) * r + r + (a * s / r) * r := by ring
      _ ≤ 4 * (d + 2) * n + s + a * s :=
        Nat.add_le_add (Nat.add_le_add (Nat.div_mul_le_self ..) hrs) (Nat.div_mul_le_self ..)
      _ ≤ b * s := by dsimp [b]; nlinarith [Nat.mul_le_mul_left (4 * (d + 2)) hns]
  have hab : a ≤ b := by dsimp [b]; omega
  have hpoly : a * (L + 1) ^ a ≤ b * (L + 1) ^ b :=
    Nat.mul_le_mul hab (Nat.pow_le_pow_right (Nat.succ_pos _) hab)
  obtain ⟨ht, hs⟩ := ha n (by omega) sys h
  refine ⟨ht.trans ?_, hs.trans hpoly⟩
  calc
    _ ≤ (2 ^ (4 * (d + 2) * n / r + 1)) *
        (a * (L + 1) ^ a * 2 ^ (a * s / (Nat.log 2 s).sqrt)) :=
      Nat.mul_le_mul_right _ hcount
    _ = (a * (L + 1) ^ a) * 2 ^ (4 * (d + 2) * n / r + 1 + a * s / (Nat.log 2 s).sqrt) := by
      rw [pow_add (2 : ℕ) (4 * (d + 2) * n / r + 1)]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul hpoly (Nat.pow_le_pow_right (by decide) he)

end Cslib.Circuits.Frontier.IncidenceNetwork
