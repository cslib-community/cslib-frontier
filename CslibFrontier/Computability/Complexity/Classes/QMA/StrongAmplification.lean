/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QMA
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.Counter
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Complexity.Classes.QMA.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Quantum.JordanProjectors
import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import Mathlib.Data.List.GetD

/-!
# Witness-Preserving Strong Error Reduction for `QMA` (Marriott–Watrous)

This module formalizes **Marriott–Watrous witness-preserving strong error reduction for `QMA`** at
the `(2 / 3, 1 / 3)` gap ([MarriottWatrous2005], Theorem 3.3; [Watrous2008], Section V.3),
strengthening the weak parallel repetition of
`CslibFrontier.Computability.Complexity.Classes.QMA.Amplification` so the witness length is
preserved.

Unlike Kitaev's weak parallel repetition (`UniformVerifierFamily.amplify`), which multiplies the
witness length by `2 r(n)`, `UniformVerifierFamily.strongAmplify` keeps the **exact same witness
length** (`(V.strongAmplify r hr).witnessLength = V.witnessLength`) while driving both completeness
and soundness errors down to `(8 / 9) ^ r(n)` (and hence `2^{-q(n)}` for `r = 6 q`):

1. **Uniform-in-`n` input snapshot:** before running the verifier, `CNOT` copies the classical
   input `|x⟩` on qubits `0, …, n - 1` into `n` read-only copy ancillas `m, …, m + n - 1`
   (producing no entanglement since `|x⟩` is a computational basis state).
2. **Alternating coherent measurements:** for `t = 0, …, 2 r(n) - 1`:
   - on even `t`, run `gs`, `CNOT` acceptance qubit `0` into record qubit `rec t`, and uncompute
     `gs.reverse` (implementing `Π₁ = U† Π_acc U`, since every `{H, NOT, CNOT, Toffoli}` gate in
     `GateCode` is self-inverse);
   - on odd `t`, run a classical zero-test using `m + 1` reusable scratch ancillas to toggle
     `rec t` iff the `0, …, m - 1` block satisfies `in == copy ∧ work == 0`, touching no witness
     qubits (implementing `Π₀` uniformly in `n`, with zero Hadamard gates).
3. **In-place parity transitions and reversible majority vote:** convert the `2 r(n)` record qubits
   in place to `transitionBits a`, run `Counter.codes` to compute the strict majority
   `r(n) < count`, and swap the answer into qubit `0`.
4. **Spectral amplification via `JordanProjectors`:** by deferred measurement, the acceptance
   probability equals `∑_{r < weight(transitionBits a)} ‖π.altChain a (embed_m ψ)‖²`, and
   `ProjectorPair.sum_norm_sq_altChain_le_of_sound` /
   `ProjectorPair.exists_one_sub_le_sum_norm_sq_altChain` yield `(8 / 9) ^ r(n)` soundness on
   every witness and `1 - (8 / 9) ^ r(n)` completeness on an optimal unit eigenstate of the same
   witness length `V.witnessLength n`.

## Scope

This module proves witness-length-preserving exponential error reduction at the standard `QMA` gap
`(2 / 3, 1 / 3)` (`Cslib.Complexity.exists_strongAmplify_of_isQMAVerifier`). Strong error reduction
from an arbitrary inverse-polynomial gap `c(n) - s(n) ≥ 1 / poly(n)` is not formalized here
(#2876).

## Main definitions

* `Cslib.Quantum.UniformVerifierFamily.strongAmplify`: witness-preserving amplified verifier
  family with `(V.strongAmplify r hr).witnessLength = V.witnessLength`.

## Main results

* `Cslib.Quantum.UniformVerifierFamily.witnessLength_strongAmplify`: the witness length is
  strictly preserved.
* `Cslib.Quantum.UniformVerifierFamily.acceptProb_strongAmplify_le`,
  `Cslib.Quantum.UniformVerifierFamily.exists_one_sub_le_acceptProb_strongAmplify`: witness-
  preserving `(8 / 9) ^ r(n)` soundness and completeness amplification.
* `Cslib.Complexity.exists_strongAmplify_of_isQMAVerifier`: every `QMA(2 / 3, 1 / 3)` verifier
  amplifies to `(1 - 2^{-q}, 2^{-q})` with strictly identical witness length.

## References

* [C. Marriott, J. Watrous, *Quantum Arthur–Merlin games*][MarriottWatrous2005], Theorem 3.3.
* [J. Watrous, *Quantum computational complexity*][Watrous2008], Section V.3.
-/

public section

namespace Cslib.Quantum

open Finset GateCode Turing.MultiTapeTM
open scoped InnerProductSpace

/-! ### Self-inverseness of `GateCode` circuits (via `Controlled.eval_ofCodes_reverse`) -/

private theorem eval_ofCodes_reverse_uncond {m : ℕ} (gs : List GateCode) (ψ : Qubits m) :
    Circuit.eval (Circuit.ofCodes m gs.reverse) (Circuit.eval (Circuit.ofCodes m gs) ψ) = ψ := by
  let gs' := gs.filter fun g => (toPlacedGate? m g).isSome
  have hwf : ∀ g ∈ gs', WellFormed m g := fun g hg =>
    isSome_toPlacedGate?_iff.mp (List.mem_filter.mp hg).2
  have h1 : Circuit.ofCodes m gs' = Circuit.ofCodes m gs := by
    simp only [gs', Circuit.ofCodes, List.filterMap_filter]
    congr 1
    funext g
    cases toPlacedGate? m g <;> rfl
  have h2 : Circuit.ofCodes m gs'.reverse = Circuit.ofCodes m gs.reverse := by
    simp only [gs', ← List.filter_reverse, Circuit.ofCodes, List.filterMap_filter]
    congr 1
    funext g
    cases toPlacedGate? m g <;> rfl
  rw [← h1, ← h2]
  exact Circuit.eval_ofCodes_reverse hwf ψ

private theorem eval_ofCodes_of_reverse_uncond {m : ℕ} (gs : List GateCode) (ψ : Qubits m) :
    Circuit.eval (Circuit.ofCodes m gs) (Circuit.eval (Circuit.ofCodes m gs.reverse) ψ) = ψ := by
  simpa using eval_ofCodes_reverse_uncond (m := m) gs.reverse ψ

/-! ### Diagonal orthogonal projections (via `projOutcomes`) and verifier `ProjectorPair` -/

namespace QMAStrongAmplify

/-- Continuous-linear wrapper around canonical `Cslib.Quantum.projOutcomes` on `Qubits m`. -/
private noncomputable def projOutcomesCLM {m : ℕ} (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    Qubits m →L[ℂ] Qubits m :=
  (projOutcomes P).toContinuousLinearMap

private theorem projOutcomesCLM_mul_self {m : ℕ} (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    projOutcomesCLM P * projOutcomesCLM P = projOutcomesCLM P := by
  ext φ u
  change (projOutcomes P (projOutcomes P φ)).ofLp u = (projOutcomes P φ).ofLp u
  rw [projOutcomes_projOutcomes]
  simp only [projOutcomes_apply, and_self]

private theorem isSelfAdjoint_projOutcomesCLM {m : ℕ} (P : (Fin m → Bool) → Prop)
    [DecidablePred P] : IsSelfAdjoint (projOutcomesCLM P) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ₁ φ₂
  change inner ℂ (projOutcomes P φ₁) φ₂ = inner ℂ φ₁ (projOutcomes P φ₂)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, projOutcomes_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : P u <;> simp [hu]

/-- Initial-subspace predicate on the `m`-qubit verifier register for input word `x` of length `n`
and witness length `p`: qubits `< n` match `x` and ancillas `≥ n + p` are `false`. -/
private def isInitBasis (n p m : ℕ) (x : List Bool) (u : Fin m → Bool) : Prop :=
  ∀ j : Fin m, (j.val < n → u j = x.getD j.val false) ∧ (n + p ≤ j.val → u j = false)

private instance (n p m : ℕ) (x : List Bool) : DecidablePred (isInitBasis n p m x) := by
  intro u
  unfold isInitBasis
  infer_instance

/-- The two-projector pair `(Π₀, Π₁)` on `Qubits m` for a circuit `gs` on input `x`, where
`Π₀` projects onto valid initial basis states and `Π₁ = U† P_acc U`. -/
private noncomputable def verifierProjectorPair (n p m : ℕ) (gs : List GateCode)
    (x : List Bool) : ProjectorPair (Qubits m) where
  P0 := projOutcomesCLM (isInitBasis n p m x)
  P1 := (Circuit.eval (Circuit.ofCodes m gs.reverse)).toContinuousLinearMap *
    projOutcomesCLM (fun u : Fin m → Bool => u ∈ accepting m) *
    (Circuit.eval (Circuit.ofCodes m gs)).toContinuousLinearMap
  isIdemp_P0 := projOutcomesCLM_mul_self _
  isSelfAdjoint_P0 := isSelfAdjoint_projOutcomesCLM _
  isIdemp_P1 := by
    let C := Circuit.eval (Circuit.ofCodes m gs)
    let Crev := Circuit.eval (Circuit.ofCodes m gs.reverse)
    ext φ u
    change (Crev (projOutcomesCLM (fun v => v ∈ accepting m)
      (C (Crev (projOutcomesCLM (fun v => v ∈ accepting m) (C φ)))))).ofLp u =
      (Crev (projOutcomesCLM (fun v => v ∈ accepting m) (C φ))).ofLp u
    rw [eval_ofCodes_of_reverse_uncond]
    have h := congrArg (fun f : Qubits m →L[ℂ] Qubits m => f (C φ))
      (projOutcomesCLM_mul_self (fun v : Fin m → Bool => v ∈ accepting m))
    change (projOutcomesCLM (fun v => v ∈ accepting m)
      (projOutcomesCLM (fun v => v ∈ accepting m) (C φ))) = _ at h
    rw [h]
  isSelfAdjoint_P1 := by
    let C := Circuit.eval (Circuit.ofCodes m gs)
    let Crev := Circuit.eval (Circuit.ofCodes m gs.reverse)
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro φ₁ φ₂
    have hCrev_eq : ∀ v, Crev v = C.symm v := fun v =>
      C.injective (by simp [C, Crev, eval_ofCodes_of_reverse_uncond])
    have hadj (u v : Qubits m) : ⟪Crev u, v⟫_ℂ = ⟪u, C v⟫_ℂ := by
      rw [hCrev_eq, ← C.inner_map_map (C.symm u) v, LinearIsometryEquiv.apply_symm_apply]
    have hadj' (u v : Qubits m) : ⟪C u, v⟫_ℂ = ⟪u, Crev v⟫_ℂ := by
      rw [hCrev_eq, ← C.inner_map_map u (C.symm v), LinearIsometryEquiv.apply_symm_apply]
    change ⟪Crev (projOutcomesCLM (fun u => u ∈ accepting m) (C φ₁)), φ₂⟫_ℂ =
      ⟪φ₁, Crev (projOutcomesCLM (fun u => u ∈ accepting m) (C φ₂))⟫_ℂ
    rw [hadj]
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_projOutcomesCLM (fun u : Fin m → Bool => u ∈ accepting m))) (C φ₁) (C φ₂)
    change ⟪projOutcomesCLM (fun u => u ∈ accepting m) (C φ₁), C φ₂⟫_ℂ =
      ⟪C φ₁, projOutcomesCLM (fun u => u ∈ accepting m) (C φ₂)⟫_ℂ at hsym
    rw [hsym]
    exact hadj' φ₁ _

private theorem P0_embedState_witness {n p m : ℕ} (hnp : n + p ≤ m) {gs : List GateCode}
    {x : List Bool} (hx : x.length = n) (ψ : Qubits p) :
    (verifierProjectorPair n p m gs x).P0
      (embedState (blockEmb n hnp) (inputState m x) ψ) =
    embedState (blockEmb n hnp) (inputState m x) ψ := by
  ext u
  change (projOutcomes (isInitBasis n p m x)
    (embedState (blockEmb n hnp) (inputState m x) ψ)).ofLp u = _
  simp only [projOutcomes_apply, embedState_apply]
  by_cases h1 : isInitBasis n p m x u
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : AgreeOff (blockEmb n hnp) u (inputState m x)
    · exfalso
      apply h1
      intro j
      constructor
      · intro hjn
        have hne : ∀ i : Fin p, blockEmb n hnp i ≠ j := fun i h => by
          have hv : i.val + n = j.val := congrArg Fin.val h
          omega
        rw [h2 j hne]
        rfl
      · intro hjhi
        have hne : ∀ i : Fin p, blockEmb n hnp i ≠ j := fun i h => by
          have hv : i.val + n = j.val := congrArg Fin.val h
          have hi := i.isLt
          omega
        rw [h2 j hne, inputState, List.getD_eq_default x false (by omega)]
    · simp [h2]

private theorem exists_embedState_of_P0_eq {n p m : ℕ} (hnp : n + p ≤ m) {gs : List GateCode}
    {x : List Bool} (hx : x.length = n) {φ : Qubits m}
    (hφ : (verifierProjectorPair n p m gs x).P0 φ = φ) :
    ∃ ψ : Qubits p, ‖ψ‖ = ‖φ‖ ∧
      embedState (blockEmb n hnp) (inputState m x) ψ = φ := by
  let ψ : Qubits p := WithLp.toLp 2 fun z => φ.ofLp (glue (blockEmb n hnp) z (inputState m x))
  have hem : embedState (blockEmb n hnp) (inputState m x) ψ = φ := by
    ext u
    rw [embedState_apply]
    by_cases hu : AgreeOff (blockEmb n hnp) u (inputState m x)
    · simp only [hu, ↓reduceIte, ψ, glue_comp_of_agreeOff hu]
    · simp only [hu, ↓reduceIte]
      have hinit : ¬ isInitBasis n p m x u := by
        intro h
        apply hu
        intro j hj
        have hnot : ¬ (n ≤ j.val ∧ j.val < n + p) := by
          rintro ⟨h1, h2⟩
          exact hj ⟨j.val - n, by omega⟩ (Fin.ext (by simp; omega))
        by_cases hjn : j.val < n
        · exact (h j).1 hjn
        · have hjhi : n + p ≤ j.val := by omega
          rw [(h j).2 hjhi, inputState, List.getD_eq_default x false (by omega)]
      have h0 := congrArg (fun v : Qubits m => v.ofLp u) hφ
      change (projOutcomes (isInitBasis n p m x) φ).ofLp u = φ.ofLp u at h0
      simp only [projOutcomes_apply, hinit, ↓reduceIte] at h0
      exact h0
  refine ⟨ψ, ?_, hem⟩
  have hn := (embedState (blockEmb n hnp) (inputState m x)).norm_map ψ
  rw [hem] at hn
  exact hn.symm

private theorem norm_sq_P1_embedState {n p m : ℕ} (hnp : n + p ≤ m) {gs : List GateCode}
    (x : List Bool) (ψ : Qubits p) :
    ‖(verifierProjectorPair n p m gs x).P1
      (embedState (blockEmb n hnp) (inputState m x) ψ)‖ ^ 2 =
    measureProb (Circuit.eval (Circuit.ofCodes m gs)
      (embedState (blockEmb n hnp) (inputState m x) ψ)) (accepting m) := by
  change ‖Circuit.eval (Circuit.ofCodes m gs.reverse) (projOutcomes (· ∈ accepting m)
    (Circuit.eval (Circuit.ofCodes m gs)
      (embedState (blockEmb n hnp) (inputState m x) ψ)))‖ ^ 2 = _
  rw [(Circuit.eval (Circuit.ofCodes m gs.reverse)).norm_map, norm_projOutcomes_sq_mem]

/-! ### Uniform-in-`n` Marriott–Watrous circuit layout and gate codes -/

/-- Start index of the `m + 1` scratch qubits for the uniform `Π₀` zero-test. -/
private def scrStart (n m : ℕ) : ℕ := m + n

/-- Start index of the `2 R` measurement record qubits. -/
private def recStart (n m : ℕ) : ℕ := 2 * m + n + 1

/-- Start index of the reversible threshold counter's ancillas. -/
private def ctrBase (n m R : ℕ) : ℕ := recStart n m + 2 * R

/-- Total register width of the Marriott–Watrous amplified verifier. -/
private def totalWidth (n m R : ℕ) : ℕ :=
  ctrBase n m R + 1 + (2 * R + 1) * (R + 1)

/-- The counter output qubit holding whether strictly more than `R` transitions succeeded. -/
private def answerQubit (n m R : ℕ) : ℕ :=
  Counter.level (ctrBase n m R) (R + 1) (2 * R) R

/-- Step 0: copy the `n` classical input bits `0, …, n - 1` into read-only copy ancillas
`m, …, m + n - 1`. -/
private def copyInCodes (n m : ℕ) : List GateCode :=
  (List.range n).map fun i => (false, m + i, [i])

/-- Forward pass of the uniform-in-`n` `Π₀` zero-test: computes into `scrStart n m + m` whether
every qubit `j < n` matches `copy_j` (`m + j`) and every ancilla `n + p ≤ j < m` is `false`,
restoring qubits `0, …, m - 1` immediately at each step `j` and never touching witness qubits
`n, …, n + p - 1`. -/
private def zeroTestFwd (n p m : ℕ) : List GateCode :=
  (false, scrStart n m, []) ::
    (List.range m).flatMap fun j =>
      if j < n then
        [(false, j, [m + j]),
         (false, j, []),
         (false, scrStart n m + j + 1, [scrStart n m + j, j]),
         (false, j, []),
         (false, j, [m + j])]
      else if j < n + p then
        [(false, scrStart n m + j + 1, [scrStart n m + j])]
      else
        [(false, j, []),
         (false, scrStart n m + j + 1, [scrStart n m + j, j]),
         (false, j, [])]

/-- Even-step coherent `Π₀` measurement circuit: toggles record qubit `rec` iff the `0, …, m - 1`
block lies in `Im(Π₀)`, leaving all other qubits (including the `m + 1` scratch qubits) restored. -/
private def evenStepCodes (n p m rec : ℕ) : List GateCode :=
  zeroTestFwd n p m ++ [(false, rec, [scrStart n m + m])] ++ (zeroTestFwd n p m).reverse

/-- Odd-step coherent `Π₁` measurement circuit: runs `gs`, toggles `rec` on acceptance qubit `0`,
and uncomputes `gs.reverse`. -/
private def oddStepCodes (gs : List GateCode) (rec : ℕ) : List GateCode :=
  gs ++ [(false, rec, [0])] ++ gs.reverse

/-- All `2 R` alternating coherent measurements in `R` pairs
`(oddStepCodes (2 j), evenStepCodes (2 j + 1))`. -/
private def altCodes (n p m R : ℕ) (gs : List GateCode) : List GateCode :=
  (List.range R).flatMap fun j =>
    oddStepCodes gs (recStart n m + 2 * j) ++ evenStepCodes n p m (recStart n m + (2 * j + 1))

/-- In-place parity-transition conversion on record qubits `recBase, …, recBase + k - 1`:
transforms `(a_0, …, a_{k-1})` into `(transitionBits a 0, …, transitionBits a (k - 1))`. -/
private def parityCodes (recBase k : ℕ) : List GateCode :=
  ((List.range (k - 1)).reverse).flatMap fun t =>
    [(false, recBase + t + 1, [recBase + t]), (false, recBase + t + 1, [])]

/-- Classical post-processing circuit (`parityCodes`, `Counter.codes`, and `swapCodes`) reading
the `2 * R` record bits, testing whether strictly more than `R` transitions match, and swapping
the result into qubit `0`. -/
private def postCodes (n m R : ℕ) : List GateCode :=
  parityCodes (recStart n m) (2 * R) ++
    (Counter.codes (ctrBase n m R) (R + 1) (fun s => recStart n m + s) (2 * R) ++
      swapCodes (answerQubit n m R))

/-- Full gate codes of the Marriott–Watrous witness-preserving amplified verifier. -/
private def codes (n p m R : ℕ) (gs : List GateCode) : List GateCode :=
  copyInCodes n m ++ (altCodes n p m R gs ++ postCodes n m R)

/-! ### Classical circuit correctness lemmas -/

private theorem classicalRun_reverse_self {W : ℕ} {gs : List GateCode} (hgs : IsClassical W gs)
    (X : Fin W → Bool) : classicalRun gs.reverse (classicalRun gs X) = X :=
  (classicalUnrun_eq_classicalRun_reverse gs _).symm.trans (classicalUnrun_classicalRun hgs X)

private theorem classicalRun_update_of_avoid {W : ℕ} {gs : List GateCode} {q : Fin W}
    (h : ∀ g ∈ gs, g.target ≠ q.val ∧ q.val ∉ g.controls) (X : Fin W → Bool) (b : Bool) :
    classicalRun gs (Function.update X q b) = Function.update (classicalRun gs X) q b := by
  induction gs generalizing X with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, classicalRun_cons]
    have hg := h g (List.mem_cons_self ..)
    have hstep : classicalStep g (Function.update X q b) =
        Function.update (classicalStep g X) q b := by
      apply funext_readBit
      intro c
      have hupd (Y : Fin W → Bool) (k : ℕ) :
          readBit (Function.update Y q b) k = if k = q.val then b else readBit Y k := by
        by_cases hk : k < W
        · rw [readBit_of_lt _ hk, readBit_of_lt _ hk, Function.update_apply]
          by_cases hkq : k = q.val
          · simp [hkq]
          · have hfin : (⟨k, hk⟩ : Fin W) ≠ q := fun heq => hkq (congrArg Fin.val heq)
            simp [hfin, hkq]
        · have hne : k ≠ q.val := by
            have := q.isLt
            omega
          simp [readBit_of_le _ (not_lt.mp hk), hne]
      have hall :
          g.controls.all (readBit (Function.update X q b)) = g.controls.all (readBit X) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine ⟨fun h1 k hk => ?_, fun h1 k hk => ?_⟩
        · have hne : k ≠ q.val := fun heq => hg.2 (heq ▸ hk)
          simpa [hupd, hne] using h1 k hk
        · have hne : k ≠ q.val := fun heq => hg.2 (heq ▸ hk)
          simpa [hupd, hne] using h1 k hk
      rw [readBit_classicalStep, hall, hupd, hupd, readBit_classicalStep]
      by_cases hcq : c = q.val
      · subst hcq
        simp [hg.1.symm]
      · simp [hcq]
    rw [hstep, ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')]

/-- Conjugated-CNOT lemma: for any classical circuit `gs` that neither reads nor writes `rec`,
`gs ++ [(false, rec, [ans])] ++ gs.reverse` leaves every qubit except `rec` unchanged and flips
`rec` iff `readBit (classicalRun gs X) ans = true`. -/
private theorem classicalRun_conj_cnot {W : ℕ} {gs : List GateCode} {rec ans : ℕ}
    (hgs : IsClassical W gs) (hrec : rec < W)
    (havoid : ∀ g ∈ gs, g.target ≠ rec ∧ rec ∉ g.controls) (X : Fin W → Bool) :
    classicalRun (gs ++ [(false, rec, [ans])] ++ gs.reverse) X =
      Function.update X ⟨rec, hrec⟩ (X ⟨rec, hrec⟩ ^^ readBit (classicalRun gs X) ans) := by
  rw [classicalRun_append, classicalRun_append, classicalRun_cons, classicalRun_nil]
  set Y := classicalRun gs X
  have hYrec : Y ⟨rec, hrec⟩ = X ⟨rec, hrec⟩ := by
    have := readBit_classicalRun_of_forall_ne (fun g hg => (havoid g hg).1) X
    simpa [Y, readBit_of_lt _ hrec] using this
  have hstep : classicalStep (false, rec, [ans]) Y =
      Function.update Y ⟨rec, hrec⟩ (X ⟨rec, hrec⟩ ^^ readBit Y ans) := by
    simp [classicalStep, hrec, hYrec]
  rw [hstep, classicalRun_update_of_avoid
    (fun g hg => havoid g (List.mem_reverse.mp hg)), classicalRun_reverse_self hgs X]

private theorem isClassical_zeroTestFwd {n p m W : ℕ} (hW : scrStart n m + m + 1 ≤ W) :
    IsClassical W (zeroTestFwd n p m) := by
  unfold zeroTestFwd scrStart at *
  intro g hg
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range] at hg
  rcases hg with rfl | ⟨j, hj, hgj⟩
  · refine ⟨rfl, ?_⟩
    simp [WellFormed]
    omega
  · split_ifs at hgj with h1 h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
      rcases hgj with rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨rfl, ?_⟩ <;> simp [WellFormed] <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
      rcases hgj with rfl
      refine ⟨rfl, ?_⟩
      simp [WellFormed]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
      rcases hgj with rfl | rfl | rfl <;>
        refine ⟨rfl, ?_⟩ <;> simp [WellFormed] <;> omega

private theorem zeroTestFwd_avoid {n p m rec : ℕ} (hrec : scrStart n m + m + 1 ≤ rec) :
    ∀ g ∈ zeroTestFwd n p m, g.target ≠ rec ∧ rec ∉ g.controls := by
  intro g hg
  unfold zeroTestFwd at hg
  unfold scrStart at hg hrec
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range] at hg
  rcases hg with rfl | ⟨j, hj, hgj⟩
  · simp
    omega
  · split_ifs at hgj with h1 h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
      rcases hgj with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
      rcases hgj with rfl
      simp
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgj
      rcases hgj with rfl | rfl | rfl <;> simp <;> omega

private theorem isClassical_evenStepCodes {n p m rec W : ℕ}
    (hrec_lo : scrStart n m + m + 1 ≤ rec) (hrec_hi : rec < W) :
    IsClassical W (evenStepCodes n p m rec) := by
  have hfwd : IsClassical W (zeroTestFwd n p m) := isClassical_zeroTestFwd (by omega)
  refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hfwd, ?_⟩, hfwd.reverse⟩
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  refine ⟨rfl, ?_⟩
  simp [WellFormed]
  omega

private theorem readBit_classicalRun_zeroBitCheck {W k src dst : ℕ}
    (hk : k < W) (hdst : dst < W) (hk_ne_dst : k ≠ dst) (hsrc_ne_k : src ≠ k)
    (Y : Fin W → Bool) (q : ℕ) :
    readBit (classicalRun [(false, k, []), (false, dst, [src, k]), (false, k, [])] Y) q =
      if q = dst then readBit Y dst ^^ (readBit Y src && !readBit Y k) else readBit Y q := by
  simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target_mk,
    GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
  by_cases hqd : q = dst
  · subst hqd
    simp only [↓reduceIte, hk_ne_dst.symm, false_and, decide_false, Bool.xor_false, hdst, and_self,
      decide_true, Bool.true_and, hsrc_ne_k, hk, Bool.xor_true]
  · simp only [hqd, ↓reduceIte, false_and, decide_false, Bool.false_and, Bool.xor_false]
    by_cases hqk : q = k
    · subst hqk
      simp [hk]
    · simp [hqk]

private theorem readBit_classicalRun_eqBitCheck {W k r src dst : ℕ}
    (hk : k < W) (hdst : dst < W) (hk_ne_dst : k ≠ dst) (hr_ne_k : r ≠ k)
    (hr_ne_dst : r ≠ dst) (hsrc_ne_k : src ≠ k) (Y : Fin W → Bool) (q : ℕ) :
    readBit (classicalRun
      [(false, k, [r]), (false, k, []), (false, dst, [src, k]), (false, k, []),
        (false, k, [r])] Y) q =
      if q = dst then readBit Y dst ^^ (readBit Y src && !(readBit Y k ^^ readBit Y r))
      else readBit Y q := by
  have hsplit :
      ([(false, k, [r]), (false, k, []), (false, dst, [src, k]), (false, k, []),
          (false, k, [r])] : List GateCode) =
        [(false, k, [r])] ++ [(false, k, []), (false, dst, [src, k]), (false, k, [])] ++
          [(false, k, [r])] := rfl
  rw [hsplit, classicalRun_append, classicalRun_append, classicalRun_cons, classicalRun_nil,
    readBit_classicalStep]
  simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true,
    readBit_classicalRun_zeroBitCheck hk hdst hk_ne_dst hsrc_ne_k]
  simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target_mk,
    GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true, hr_ne_dst, hr_ne_k,
    hk_ne_dst.symm, hsrc_ne_k, hk, ↓reduceIte, false_and, decide_false,
    Bool.false_and, Bool.xor_false, and_self, decide_true, Bool.true_and]
  by_cases hqd : q = dst
  · subst hqd
    simp [hk_ne_dst.symm]
  · simp only [hqd, ↓reduceIte]
    by_cases hqk : q = k
    · subst hqk
      cases readBit Y q <;> cases readBit Y r <;> simp
    · simp [hqk]

/-- Forward evaluation of `zeroTestFwd`: after running `zeroTestFwd n p m` on a basis state `X`
whose scratch qubits `scrStart n m .. scrStart n m + m` are `false`, qubit `scrStart n m + m`
reads `true` iff every `j < n` matches `copy_j` (`m + j`) and every `n + p ≤ j < m` is `false`. -/
private theorem readBit_classicalRun_zeroTestFwd {n p m W : ℕ}
    (hW : scrStart n m + m + 1 ≤ W) (X : Fin W → Bool)
    (hscr : ∀ k ≤ m, readBit X (scrStart n m + k) = false) :
    readBit (classicalRun (zeroTestFwd n p m) X) (scrStart n m + m) =
      decide (∀ j < m,
        (j < n → readBit X j = readBit X (m + j)) ∧
        (n + p ≤ j → readBit X j = false)) := by
  let zGate (j : ℕ) : List GateCode :=
    [(false, j, []), (false, scrStart n m + j + 1, [scrStart n m + j, j]), (false, j, [])]
  let stepJ (j : ℕ) : List GateCode :=
    if j < n then [(false, j, [m + j])] ++ zGate j ++ [(false, j, [m + j])]
    else if j < n + p then [(false, scrStart n m + j + 1, [scrStart n m + j])]
    else zGate j
  suffices hinv : ∀ k ≤ m,
      let Y := classicalRun ((List.range k).flatMap stepJ)
        (classicalStep (false, scrStart n m, []) X)
      (∀ q < scrStart n m, readBit Y q = readBit X q) ∧
      (∀ t, k < t → t ≤ m → readBit Y (scrStart n m + t) = false) ∧
      readBit Y (scrStart n m + k) =
        decide (∀ j < k,
          (j < n → readBit X j = readBit X (m + j)) ∧
          (n + p ≤ j → readBit X j = false)) by
    exact (hinv m le_rfl).2.2
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun q hq => by
        simp [classicalRun, readBit_classicalStep, show q ≠ scrStart n m by omega],
      fun t ht htm => by
        simp [classicalRun, readBit_classicalStep, show t ≠ 0 by omega, hscr t htm],
      by simp [classicalRun, readBit_classicalStep, show scrStart n m < W by omega,
        show readBit X (scrStart n m) = false by simpa using hscr 0 (Nat.zero_le m)]⟩
  | succ k ih =>
    obtain ⟨hkeep, hzero, hcur⟩ := ih (by omega)
    set Y := classicalRun ((List.range k).flatMap stepJ) (classicalStep (false, scrStart n m, []) X)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
    have hk_lt_scr : k < scrStart n m := by
      unfold scrStart
      omega
    have hk_lt_W : k < W := by omega
    have hscrk1_lt : scrStart n m + k + 1 < W := by omega
    have hzero_k1' : readBit Y (scrStart n m + k + 1) = false := by
      simpa [Nat.add_assoc] using hzero (k + 1) (by omega) hk
    have hstep_of (b : Bool)
        (hread : ∀ q, readBit (classicalRun (stepJ k) Y) q =
          if q = scrStart n m + k + 1 then
            readBit Y (scrStart n m + k + 1) ^^ (readBit Y (scrStart n m + k) && b)
          else readBit Y q)
        (hb : b = decide ((k < n → readBit X k = readBit X (m + k)) ∧
          (n + p ≤ k → readBit X k = false))) :
        (∀ q < scrStart n m, readBit (classicalRun (stepJ k) Y) q = readBit X q) ∧
        (∀ t, k + 1 < t → t ≤ m → readBit (classicalRun (stepJ k) Y) (scrStart n m + t) = false) ∧
        readBit (classicalRun (stepJ k) Y) (scrStart n m + (k + 1)) =
          decide (∀ j < k + 1,
            (j < n → readBit X j = readBit X (m + j)) ∧
            (n + p ≤ j → readBit X j = false)) := by
      refine ⟨fun q hq => by rw [hread, ite_eq_right (by omega), hkeep q hq],
        fun t ht htm => by rw [hread, ite_eq_right (by omega), hzero t (by omega) htm], ?_⟩
      rw [show scrStart n m + (k + 1) = scrStart n m + k + 1 by omega, hread, ite_eq_left rfl,
        hzero_k1', Bool.false_xor, hcur, hb, ← Bool.decide_and]
      refine decide_eq_decide.mpr
        ⟨fun ⟨h1, h2⟩ j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h1 j) fun h => h ▸ h2,
          fun h => ⟨fun j hj => h j (by omega), h k (by omega)⟩⟩
    by_cases h1 : k < n
    · have hmk_lt_scr : m + k < scrStart n m := by
        unfold scrStart
        omega
      refine hstep_of (!(readBit X k ^^ readBit X (m + k))) (fun q => ?_) (by
        cases readBit X k <;> cases readBit X (m + k) <;> simp [h1, show ¬ (n + p ≤ k) by omega])
      simp only [stepJ, zGate, h1, ↓reduceIte, List.cons_append, List.nil_append]
      rw [readBit_classicalRun_eqBitCheck hk_lt_W hscrk1_lt (by omega) (by omega)
        (by omega) (by omega), hkeep k hk_lt_scr, hkeep (m + k) hmk_lt_scr]
    · by_cases h2 : k < n + p
      · refine hstep_of true (fun q => ?_) (by simp [h1, show ¬ (n + p ≤ k) by omega])
        simp only [stepJ, h1, h2, ↓reduceIte, classicalRun_cons, classicalRun_nil,
          readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
          List.all_nil, Bool.and_true]
        by_cases hq : q = scrStart n m + k + 1
        · subst hq
          simp [hscrk1_lt]
        · simp [hq]
      · refine hstep_of (!readBit X k) (fun q => ?_) (by
          cases readBit X k <;> simp [h1, show n + p ≤ k by omega])
        simp only [stepJ, zGate, h1, h2, ↓reduceIte]
        rw [readBit_classicalRun_zeroBitCheck hk_lt_W hscrk1_lt (by omega) (by omega),
          hkeep k hk_lt_scr]

private theorem classicalRun_evenStepCodes {n p m rec W : ℕ}
    (hrec_lo : scrStart n m + m + 1 ≤ rec) (hrec_hi : rec < W) (X : Fin W → Bool)
    (hscr : ∀ k ≤ m, readBit X (scrStart n m + k) = false) :
    classicalRun (evenStepCodes n p m rec) X =
      Function.update X ⟨rec, hrec_hi⟩
        (X ⟨rec, hrec_hi⟩ ^^ decide (∀ j < m,
          (j < n → readBit X j = readBit X (m + j)) ∧
          (n + p ≤ j → readBit X j = false))) := by
  have hW : scrStart n m + m + 1 ≤ W := by omega
  rw [evenStepCodes, classicalRun_conj_cnot (isClassical_zeroTestFwd hW) hrec_hi
    (zeroTestFwd_avoid hrec_lo) X, readBit_classicalRun_zeroTestFwd hW X hscr]

/-! ### Exact alternating-step evolution on the full `W`-qubit register -/

/-- State of the tail qubits `m, …, W - 1` after Step 0 and `k` alternating steps with outcome
record `a : Fin k → Bool`. -/
private def tailWithRecord (n m W : ℕ) (x : List Bool) {k : ℕ}
    (a : Fin k → Bool) : Fin W → Bool :=
  fun q =>
    if h1 : m ≤ q.val ∧ q.val < m + n then x.getD (q.val - m) false
    else if h2 : recStart n m ≤ q.val ∧ q.val < recStart n m + k then
      a ⟨q.val - recStart n m, by omega⟩
    else false

private theorem readBit_tailWithRecord_copy {n m W : ℕ} (hW : m + n ≤ W) {x : List Bool} {k : ℕ}
    (a : Fin k → Bool) {i : ℕ} (hi : i < n) :
    readBit (tailWithRecord n m W x a) (m + i) = x.getD i false := by
  have hlt : m + i < W := by omega
  rw [readBit_of_lt _ hlt]
  simp [tailWithRecord, hi]

private theorem readBit_tailWithRecord_scr {n m W : ℕ} (hW : scrStart n m + m < W) {x : List Bool}
    {k : ℕ} (a : Fin k → Bool) {j : ℕ} (hj : j ≤ m) :
    readBit (tailWithRecord n m W x a) (scrStart n m + j) = false := by
  have hlt : scrStart n m + j < W := by omega
  have hnot1 : ¬ (m ≤ scrStart n m + j ∧ scrStart n m + j < m + n) := by
    unfold scrStart
    omega
  have hnot2 : ¬ (recStart n m ≤ scrStart n m + j ∧ scrStart n m + j < recStart n m + k) := by
    unfold scrStart recStart
    omega
  rw [readBit_of_lt _ hlt]
  simp [tailWithRecord, hnot1, hnot2]

private theorem readBit_tailWithRecord_rec_ge {n m W : ℕ} {x : List Bool} {k : ℕ}
    (a : Fin k → Bool) {t : ℕ} (ht : k ≤ t) :
    readBit (tailWithRecord n m W x a) (recStart n m + t) = false := by
  by_cases hlt : recStart n m + t < W
  · have hnot1 : ¬ (m ≤ recStart n m + t ∧ recStart n m + t < m + n) := by
      unfold recStart
      omega
    have hnot2 : ¬ t < k := by omega
    rw [readBit_of_lt _ hlt]
    simp [tailWithRecord, hnot1, hnot2]
  · exact readBit_of_le _ (not_lt.mp hlt)

private theorem tailWithRecord_snoc {n m W : ℕ} {x : List Bool} {k : ℕ}
    (hrec : recStart n m + k < W) (a : Fin k → Bool) (b : Bool) :
    Function.update (tailWithRecord n m W x a) ⟨recStart n m + k, hrec⟩ b =
      tailWithRecord n m W x (Fin.snoc a b) := by
  funext q
  simp only [Function.update_apply, tailWithRecord]
  by_cases hq : q = ⟨recStart n m + k, hrec⟩
  · subst hq
    have hnot1 : ¬ (m ≤ recStart n m + k ∧ recStart n m + k < m + n) := by
      unfold recStart
      omega
    have h2 : recStart n m ≤ recStart n m + k ∧ recStart n m + k < recStart n m + (k + 1) := by
      omega
    simp only [↓reduceIte, hnot1, h2, and_self, ↓reduceDIte]
    have hsub : (⟨recStart n m + k - recStart n m, by omega⟩ : Fin (k + 1)) = Fin.last k := by
      ext
      simp [Fin.last]
    rw [hsub, Fin.snoc_last]
  · have hqne : q.val ≠ recStart n m + k := fun h => hq (Fin.ext h)
    simp only [hq, ↓reduceIte]
    split_ifs with h1 h2 h3
    · rfl
    · have hsub : (⟨q.val - recStart n m, by omega⟩ : Fin (k + 1)) =
          Fin.castSucc ⟨q.val - recStart n m, by omega⟩ := by
        ext
        rfl
      rw [hsub, Fin.snoc_castSucc]
    · omega
    · omega
    · rfl

private theorem circuit_ofCodes_le {m W : ℕ} (hm : m ≤ W) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed m g) :
    Circuit.ofCodes W gs =
      Circuit.mapWires (blockEmb 0 (by omega : 0 + m ≤ W)) (Circuit.ofCodes m gs) := by
  have h0 : gs.map (GateCode.shift 0) = gs := by
    rw [show GateCode.shift 0 = id from funext GateCode.shift_zero, List.map_id]
  have h := Circuit.ofCodes_map_shift (o := 0) (by omega : 0 + m ≤ W) hgs
  rwa [h0] at h

private theorem eval_classical_embedState_of_forall {m W : ℕ} {e : Fin m ↪ Fin W}
    {gs : List GateCode} (hcl : IsClassical W gs) (Y Y' : Fin W → Bool) (v : Qubits m)
    (h : ∀ u : Fin m → Bool, v.ofLp u ≠ 0 → classicalRun gs (glue e u Y) = glue e u Y') :
    Circuit.eval (Circuit.ofCodes W gs) (embedState e Y v) = embedState e Y' v := by
  rw [embedState_eq_sum, embedState_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hvu : v.ofLp u = 0
  · simp [hvu]
  · rw [map_smul, Circuit.eval_ofCodes_ket hcl, h u hvu]

private theorem blockEmb_zero_val_ne {m W c : ℕ} (hm : 0 + m ≤ W) (hc : m ≤ c) (i : Fin m) :
    (blockEmb 0 hm i).val ≠ c := by
  have hi := i.isLt
  change i.val + 0 ≠ c
  omega

private theorem blockEmb_zero_ne {m W : ℕ} (hm : 0 + m ≤ W) {q : Fin W} (hq : m ≤ q.val)
    (i : Fin m) : blockEmb 0 hm i ≠ q :=
  fun h => blockEmb_zero_val_ne hm hq i (congrArg Fin.val h)

private theorem readBit_glue_blockEmb_zero {m W c : ℕ} (hm : 0 + m ≤ W) (hc : c < m)
    (u : Fin m → Bool) (Y : Fin W → Bool) :
    readBit (glue (blockEmb 0 hm) u Y) c = u ⟨c, hc⟩ := by
  rw [readBit_of_lt _ (by omega : c < W)]
  have hf : blockEmb 0 hm ⟨c, hc⟩ = ⟨c, by omega⟩ := Fin.ext (Nat.add_zero c)
  rw [← hf, glue_apply_emb]

private theorem projOutcomesCLM_ofLp_ne_zero {m : ℕ} {P : (Fin m → Bool) → Prop} [DecidablePred P]
    {v : Qubits m} {u : Fin m → Bool} (hu : (projOutcomesCLM P v).ofLp u ≠ 0) : P u := by
  change (projOutcomes P v).ofLp u ≠ 0 at hu
  rw [projOutcomes_apply] at hu
  by_contra h
  simp [h] at hu

private theorem one_sub_projOutcomesCLM_ofLp_ne_zero {m : ℕ} {P : (Fin m → Bool) → Prop}
    [DecidablePred P] {v : Qubits m} {u : Fin m → Bool}
    (hu : ((1 - projOutcomesCLM P) v).ofLp u ≠ 0) : ¬ P u := by
  simp only [sub_apply, one_apply_eq_self, WithLp.ofLp_sub, Pi.sub_apply] at hu
  change v.ofLp u - (projOutcomes P v).ofLp u ≠ 0 at hu
  rw [projOutcomes_apply] at hu
  intro h
  simp [h] at hu

/-- Single odd-step coherent `Π₁` evolution on `embedState (blockEmb 0 hm) (tailWithRecord …) φ`. -/
private theorem eval_oddStepCodes_embedState {n p m R : ℕ} (hm0 : 0 < m)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed m g)
    (x : List Bool) {k : ℕ} (hk : k + 1 ≤ 2 * R) (a : Fin k → Bool) (φ : Qubits m) :
    let W := totalWidth n m R
    have hm : 0 + m ≤ W := by unfold W totalWidth ctrBase recStart; omega
    Circuit.eval (Circuit.ofCodes W (oddStepCodes gs (recStart n m + k)))
      (embedState (blockEmb 0 hm) (tailWithRecord n m W x a) φ) =
    embedState (blockEmb 0 hm) (tailWithRecord n m W x (Fin.snoc a true))
        ((verifierProjectorPair n p m gs x).P1 φ) +
      embedState (blockEmb 0 hm) (tailWithRecord n m W x (Fin.snoc a false))
        ((1 - (verifierProjectorPair n p m gs x).P1) φ) := by
  intro W hm
  set rec := recStart n m + k
  set Y := tailWithRecord n m W x a
  have hm_rec : m ≤ rec := by unfold rec recStart; omega
  have hrec : rec < W := by unfold rec W totalWidth ctrBase recStart; omega
  have hYrec : Y ⟨rec, hrec⟩ = false := by
    have := readBit_tailWithRecord_rec_ge (n := n) (m := m) (W := W) (x := x) a le_rfl
    simpa [Y, rec, readBit_of_lt _ hrec] using this
  have hgs_rev : ∀ g ∈ gs.reverse, WellFormed m g := fun g hg => hgs g (List.mem_reverse.mp hg)
  have hcnot_cl : IsClassical W [(false, rec, [0])] := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, ?_⟩
    simp [WellFormed]
    omega
  rw [oddStepCodes, Circuit.ofCodes_append, Circuit.ofCodes_append,
    circuit_ofCodes_le (W := W) (by omega) hgs, circuit_ofCodes_le (W := W) (by omega) hgs_rev,
    Circuit.eval_append, Circuit.eval_append, Circuit.eval_mapWires_embedState]
  set ψ := Circuit.eval (Circuit.ofCodes m gs) φ
  let Q : (Fin m → Bool) → Prop := fun u => u ∈ accepting m
  have hsplit : ψ = projOutcomesCLM Q ψ + (1 - projOutcomesCLM Q) ψ := by
    simp only [sub_apply, one_apply_eq_self, add_sub_cancel]
  have hcnot_action (v : Qubits m) (b : Bool)
      (hv : ∀ u : Fin m → Bool, v.ofLp u ≠ 0 → u ⟨0, hm0⟩ = b) :
      Circuit.eval (Circuit.ofCodes W [(false, rec, [0])])
        (embedState (blockEmb 0 hm) Y v) =
      embedState (blockEmb 0 hm) (Function.update Y ⟨rec, hrec⟩ b) v := by
    refine eval_classical_embedState_of_forall hcnot_cl Y _ v fun u hvu => ?_
    rw [classicalRun_cons, classicalRun_nil]
    have hout_bit : readBit (glue (blockEmb 0 hm) u Y) 0 = b := by
      rw [readBit_glue_blockEmb_zero hm hm0 u Y, hv u hvu]
    change classicalStep (false, rec, [0]) (glue (blockEmb 0 hm) u Y) =
      glue (blockEmb 0 hm) u (Function.update Y ⟨rec, hrec⟩ b)
    apply funext_readBit
    intro c
    rw [readBit_classicalStep]
    by_cases hc : c = rec
    · rw [hc, readBit_glue_of_forall_ne _ _ _ (blockEmb_zero_val_ne hm hm_rec),
        readBit_glue_of_forall_ne _ _ _ (blockEmb_zero_val_ne hm hm_rec),
        readBit_of_lt _ hrec, readBit_of_lt _ hrec, hYrec, Function.update_self]
      simp [hrec, hout_bit]
    · by_cases hcm : c < m
      · rw [readBit_glue_blockEmb_zero hm hcm, readBit_glue_blockEmb_zero hm hcm]
        simp [hc]
      · rw [readBit_glue_of_forall_ne _ _ _ (blockEmb_zero_val_ne hm (not_lt.mp hcm)),
          readBit_glue_of_forall_ne _ _ _ (blockEmb_zero_val_ne hm (not_lt.mp hcm))]
        by_cases hcW : c < W
        · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW,
            Function.update_of_ne (fun h => hc (congrArg Fin.val h))]
          simp [hc]
        · simp [readBit_of_le _ (not_lt.mp hcW), hc]
  conv_lhs => rw [hsplit, map_add, map_add]
  rw [hcnot_action _ true fun u hu => (mem_accepting hm0).mp (projOutcomesCLM_ofLp_ne_zero hu),
    hcnot_action _ false fun u hu =>
      Bool.eq_false_iff.mpr (mt (mem_accepting hm0).mpr (one_sub_projOutcomesCLM_ofLp_ne_zero hu)),
    map_add, Circuit.eval_mapWires_embedState, Circuit.eval_mapWires_embedState,
    tailWithRecord_snoc hrec a true, tailWithRecord_snoc hrec a false]
  have h1 : Circuit.eval (Circuit.ofCodes m gs.reverse) (projOutcomesCLM Q ψ) =
      (verifierProjectorPair n p m gs x).P1 φ := rfl
  have h2 : Circuit.eval (Circuit.ofCodes m gs.reverse) ((1 - projOutcomesCLM Q) ψ) =
      (1 - (verifierProjectorPair n p m gs x).P1) φ := by
    simp only [sub_apply, one_apply_eq_self, map_sub, eval_ofCodes_reverse_uncond, h1, ψ]
  rw [h1, h2]

/-- Single even-step coherent `Π₀` evolution on `embedState (blockEmb 0 hm) (tailWithRecord …) φ`.
-/
private theorem eval_evenStepCodes_embedState {n p m R : ℕ} (x : List Bool) {k : ℕ}
    (hk : k + 1 ≤ 2 * R) (a : Fin k → Bool) (φ : Qubits m) :
    let W := totalWidth n m R
    have hm : 0 + m ≤ W := by unfold W totalWidth ctrBase recStart; omega
    Circuit.eval (Circuit.ofCodes W (evenStepCodes n p m (recStart n m + k)))
      (embedState (blockEmb 0 hm) (tailWithRecord n m W x a) φ) =
    embedState (blockEmb 0 hm) (tailWithRecord n m W x (Fin.snoc a true))
        (projOutcomesCLM (isInitBasis n p m x) φ) +
      embedState (blockEmb 0 hm) (tailWithRecord n m W x (Fin.snoc a false))
        ((1 - projOutcomesCLM (isInitBasis n p m x)) φ) := by
  intro W hm
  set rec := recStart n m + k
  set Y := tailWithRecord n m W x a
  have hrec_lo : scrStart n m + m + 1 ≤ rec := by unfold rec scrStart recStart; omega
  have hrec_hi : rec < W := by unfold rec W totalWidth ctrBase recStart; omega
  have hm_rec : m ≤ rec := by unfold rec recStart; omega
  have hev_cl : IsClassical W (evenStepCodes n p m rec) :=
    isClassical_evenStepCodes hrec_lo hrec_hi
  have hYrec : Y ⟨rec, hrec_hi⟩ = false := by
    have := readBit_tailWithRecord_rec_ge (n := n) (m := m) (W := W) (x := x) a le_rfl
    simpa [Y, rec, readBit_of_lt _ hrec_hi] using this
  let P := isInitBasis n p m x
  have hsplit : φ = projOutcomesCLM P φ + (1 - projOutcomesCLM P) φ := by
    simp only [sub_apply, one_apply_eq_self, add_sub_cancel]
  have hev_action (v : Qubits m) (b : Bool)
      (hv : ∀ u : Fin m → Bool, v.ofLp u ≠ 0 → decide (P u) = b) :
      Circuit.eval (Circuit.ofCodes W (evenStepCodes n p m rec))
        (embedState (blockEmb 0 hm) Y v) =
      embedState (blockEmb 0 hm) (Function.update Y ⟨rec, hrec_hi⟩ b) v := by
    refine eval_classical_embedState_of_forall hev_cl Y _ v fun u hvu => ?_
    have hscr' (j : ℕ) (hj : j ≤ m) :
        readBit (glue (blockEmb 0 hm) u Y) (scrStart n m + j) = false := by
      rw [readBit_glue_of_forall_ne _ _ _ (blockEmb_zero_val_ne hm (by unfold scrStart; omega))]
      exact readBit_tailWithRecord_scr (by unfold W totalWidth ctrBase scrStart recStart; omega)
        a hj
    have hYrec' : glue (blockEmb 0 hm) u Y ⟨rec, hrec_hi⟩ = false := by
      rw [glue_of_not _ _ _ (blockEmb_zero_ne hm hm_rec)]
      exact hYrec
    have hrun := classicalRun_evenStepCodes (n := n) (p := p) (m := m)
      hrec_lo hrec_hi (glue (blockEmb 0 hm) u Y) hscr'
    have hdec :
        decide (∀ j < m,
          (j < n → readBit (glue (blockEmb 0 hm) u Y) j =
            readBit (glue (blockEmb 0 hm) u Y) (m + j)) ∧
          (n + p ≤ j → readBit (glue (blockEmb 0 hm) u Y) j = false)) = decide (P u) := by
      refine decide_eq_decide.mpr ⟨fun h j => ⟨fun hjn => ?_, fun hjhi => ?_⟩,
        fun h j hj => ⟨fun hjn => ?_, fun hjhi => ?_⟩⟩
      · have h1 := (h j.val j.isLt).1 hjn
        rw [readBit_glue_blockEmb_zero hm j.isLt,
          readBit_glue_of_forall_ne _ _ _ (blockEmb_zero_val_ne hm (Nat.le_add_right m j.val)),
          readBit_tailWithRecord_copy (by unfold W totalWidth ctrBase recStart; omega) a hjn] at h1
        exact h1
      · have h2 := (h j.val j.isLt).2 hjhi
        rwa [readBit_glue_blockEmb_zero hm j.isLt] at h2
      · rw [readBit_glue_blockEmb_zero hm hj,
          readBit_glue_of_forall_ne _ _ _ (blockEmb_zero_val_ne hm (Nat.le_add_right m j)),
          readBit_tailWithRecord_copy (by unfold W totalWidth ctrBase recStart; omega) a hjn]
        exact (h ⟨j, hj⟩).1 hjn
      · rw [readBit_glue_blockEmb_zero hm hj]
        exact (h ⟨j, hj⟩).2 hjhi
    rw [hYrec', Bool.false_xor, hdec, hv u hvu] at hrun
    rw [hrun]
    funext q
    by_cases hq : q = ⟨rec, hrec_hi⟩
    · subst hq
      rw [Function.update_self, glue_of_not _ _ _ (blockEmb_zero_ne hm hm_rec),
        Function.update_self]
    · rw [Function.update_of_ne hq]
      by_cases hqm : ∃ i : Fin m, blockEmb 0 hm i = q
      · obtain ⟨i, rfl⟩ := hqm
        rw [glue_apply_emb, glue_apply_emb]
      · rw [glue_of_not _ _ _ (not_exists.mp hqm), glue_of_not _ _ _ (not_exists.mp hqm),
          Function.update_of_ne hq]
  conv_lhs => rw [hsplit, map_add, map_add]
  rw [hev_action _ true fun u hu => decide_eq_true (projOutcomesCLM_ofLp_ne_zero hu),
    hev_action _ false fun u hu => decide_eq_false (one_sub_projOutcomesCLM_ofLp_ne_zero hu),
    tailWithRecord_snoc hrec_hi a true, tailWithRecord_snoc hrec_hi a false]

private theorem altCodes_eq_flatMap (n p m R : ℕ) (gs : List GateCode) :
    altCodes n p m R gs =
      (List.range (2 * R)).flatMap fun t =>
        if t % 2 = 0 then oddStepCodes gs (recStart n m + t)
        else evenStepCodes n p m (recStart n m + t) := by
  unfold altCodes
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      show 2 * (R + 1) = (2 * R + 1) + 1 by omega,
      List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc]
    have hev : (2 * R) % 2 = 0 := by omega
    have hodd : (2 * R + 1) % 2 ≠ 0 := by omega
    simp only [hev, hodd, ↓reduceIte]

/-- Inductive Marriott–Watrous evolution over `k ≤ 2 R` alternating steps: running the first `k`
steps of `altCodes` on `embedState (blockEmb 0 hm) Y₀ φ` yields the exact superposition
`∑ a : Fin k → Bool, embedState (blockEmb 0 hm) (tailWithRecord a) (altChain a φ)`. -/
private theorem eval_altCodes_prefix {n p m R : ℕ} (hm0 : 0 < m)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed m g) (x : List Bool) (φ : Qubits m) :
    ∀ (k : ℕ), k ≤ 2 * R →
      let W := totalWidth n m R
      have hm : 0 + m ≤ W := by unfold W totalWidth ctrBase recStart; omega
      let stepT (t : ℕ) : List GateCode :=
        if t % 2 = 0 then oddStepCodes gs (recStart n m + t)
        else evenStepCodes n p m (recStart n m + t)
      Circuit.eval (Circuit.ofCodes W ((List.range k).flatMap stepT))
        (embedState (blockEmb 0 hm) (tailWithRecord n m W x Fin.elim0) φ) =
      ∑ a : Fin k → Bool,
        embedState (blockEmb 0 hm) (tailWithRecord n m W x a)
          ((verifierProjectorPair n p m gs x).altChain a φ) := by
  intro k hk W hm stepT
  let π := verifierProjectorPair n p m gs x
  induction k with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, Circuit.ofCodes, List.filterMap_nil,
      Circuit.eval, Circuit.matrix, unitaryEquiv_one]
    rw [Finset.sum_eq_single Fin.elim0
      (fun b _ hb => absurd (Subsingleton.elim b Fin.elim0) hb)
      (fun h => absurd (mem_univ _) h)]
    rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Circuit.ofCodes_append,
      Circuit.eval_append, ih (by omega), map_sum]
    have hsplit_sum (f : (Fin (k + 1) → Bool) → Qubits W) :
        ∑ a : Fin (k + 1) → Bool, f a =
          ∑ a : Fin k → Bool, (f (Fin.snoc a true) + f (Fin.snoc a false)) := by
      let e : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun a => (fun i => a i.castSucc, a (Fin.last k))
          left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by simp [Fin.snoc_castSucc])
            (by simp [Fin.snoc_last])
          right_inv := fun a => Fin.snoc_init_self a }
      rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_bool]
      rfl
    rw [hsplit_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcast_eq (b : Bool) :
        π.altChain (Fin.snoc a b) φ = π.stepOp k b (π.altChain a φ) := by
      rw [ProjectorPair.altChain_succ, Fin.snoc_last]
      have hcast : (fun i : Fin k => (Fin.snoc (α := fun _ => Bool) a b) i.castSucc) = a :=
        funext fun i => Fin.snoc_castSucc (α := fun _ => Bool) b a i
      rw [hcast]
      rfl
    by_cases hpar : k % 2 = 0
    · simp only [stepT, hpar, ↓reduceIte]
      rw [eval_oddStepCodes_embedState (p := p) hm0 hgs x hk a, hcast_eq true, hcast_eq false]
      simp only [ProjectorPair.stepOp, hpar, ↓reduceIte]
      rfl
    · simp only [stepT, hpar, ↓reduceIte]
      rw [eval_evenStepCodes_embedState x hk a, hcast_eq true, hcast_eq false]
      simp only [ProjectorPair.stepOp, hpar, ↓reduceIte]
      rfl

/-! ### Step 0 (`copyInCodes`), `parityCodes`, and final `Counter` + `swapCodes` -/

private theorem isClassical_copyInCodes {n m W : ℕ} (hnm : n ≤ m) (hW : m + n ≤ W) :
    IsClassical W (copyInCodes n m) := by
  intro g hg
  simp only [copyInCodes, List.mem_map, List.mem_range] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  refine ⟨rfl, ?_⟩
  simp [WellFormed]
  omega

private theorem blockEmb_val_ne_of_not_mem {a b W c : ℕ} (h : a + b ≤ W)
    (hc : ¬ (a ≤ c ∧ c < a + b)) (i : Fin b) : (blockEmb a h i).val ≠ c := by
  have hi := i.isLt
  change i.val + a ≠ c
  omega

private theorem classicalRun_copyInCodes {n p m W : ℕ} (hnp : n + p ≤ m) (hW : m + n ≤ W)
    (x : List Bool) (hx : x.length = n) (z : Fin p → Bool) :
    have hm : 0 + m ≤ W := by omega
    have hnpW : n + p ≤ W := by omega
    classicalRun (copyInCodes n m) (glue (blockEmb n hnpW) z (inputState W x)) =
      glue (blockEmb 0 hm) (glue (blockEmb n hnp) z (inputState m x))
        (tailWithRecord n m W x Fin.elim0) := by
  intro hm hnpW
  have hnodup : ((copyInCodes n m).map fun g => g.target).Nodup := by
    simp only [copyInCodes, List.map_map, Function.comp_def, GateCode.target_mk]
    exact List.nodup_range.map fun a b h => by omega
  have hdisj : ∀ g ∈ copyInCodes n m, ∀ g' ∈ copyInCodes n m, g.target ∉ g'.controls := by
    intro g hg g' hg'
    simp only [copyInCodes, List.mem_map, List.mem_range] at hg hg'
    obtain ⟨i, hi, rfl⟩ := hg
    obtain ⟨i', hi', rfl⟩ := hg'
    simp only [GateCode.target_mk, GateCode.controls_mk, List.mem_singleton]
    omega
  have hlt : ∀ g ∈ copyInCodes n m, g.target < W := by
    intro g hg
    simp only [copyInCodes, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    simp only [GateCode.target_mk]
    omega
  have hnot_target (c : ℕ) (hc : c < m ∨ m + n ≤ c) : ∀ g ∈ copyInCodes n m, g.target ≠ c := by
    intro g hg
    simp only [copyInCodes, List.mem_map, List.mem_range] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    simp only [GateCode.target_mk]
    omega
  apply funext_readBit
  intro c
  by_cases hc : c < m
  · rw [readBit_classicalRun_of_forall_ne (hnot_target c (.inl hc)),
      readBit_glue_blockEmb_zero hm hc, readBit_of_lt _ (by omega : c < W)]
    by_cases hcn : n ≤ c ∧ c < n + p
    · have h1 := glue_apply_emb (blockEmb n hnpW) z (inputState W x) ⟨c - n, by omega⟩
      have h2 := glue_apply_emb (blockEmb n hnp) z (inputState m x) ⟨c - n, by omega⟩
      have hfinW : blockEmb n hnpW ⟨c - n, by omega⟩ = ⟨c, by omega⟩ := Fin.ext (by
        change (c - n) + n = c
        omega)
      have hfinm : blockEmb n hnp ⟨c - n, by omega⟩ = ⟨c, hc⟩ := Fin.ext (by
        change (c - n) + n = c
        omega)
      rw [hfinW] at h1
      rw [hfinm] at h2
      rw [h1, h2]
    · rw [glue_of_not _ _ _ fun i h => blockEmb_val_ne_of_not_mem hnpW hcn i (congrArg Fin.val h),
        glue_of_not _ _ _ fun i h => blockEmb_val_ne_of_not_mem hnp hcn i (congrArg Fin.val h)]
      rfl
  · rw [readBit_glue_of_forall_ne _ _ _ (blockEmb_zero_val_ne hm (not_lt.mp hc))]
    by_cases hcp : c < m + n
    · have hi : c - m < n := by omega
      have hmem : ((false, m + (c - m), [c - m]) : GateCode) ∈ copyInCodes n m := by
        simp only [copyInCodes, List.mem_map, List.mem_range]
        exact ⟨c - m, hi, rfl⟩
      have hread := readBit_classicalRun_of_mem hlt hnodup hdisj
        (glue (blockEmb n hnpW) z (inputState W x)) hmem
      have hcm : m + (c - m) = c := by omega
      rw [hcm] at hread
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true] at hread
      rw [hread,
        readBit_glue_of_forall_ne _ _ _ (blockEmb_val_ne_of_not_mem hnpW (by omega)),
        readBit_glue_of_forall_ne _ _ _ (blockEmb_val_ne_of_not_mem hnpW (by omega)),
        readBit_inputState_of_le (by omega), readBit_inputState (by omega), Bool.false_xor]
      have hcopy := readBit_tailWithRecord_copy hW (x := x) Fin.elim0 hi
      rw [hcm] at hcopy
      exact hcopy.symm
    · rw [readBit_classicalRun_of_forall_ne (hnot_target c (.inr (not_lt.mp hcp))),
        readBit_glue_of_forall_ne _ _ _ (blockEmb_val_ne_of_not_mem hnpW (by omega)),
        readBit_inputState_of_le (by omega)]
      by_cases hcW : c < W
      · have hnot1 : ¬ (m ≤ c ∧ c < m + n) := by omega
        rw [readBit_of_lt _ hcW]
        simp [tailWithRecord, hnot1]
      · rw [readBit_of_le _ (not_lt.mp hcW)]

private theorem eval_copyInCodes_embedState {n p m W : ℕ} (hnp : n + p ≤ m) (hW : m + n ≤ W)
    (x : List Bool) (hx : x.length = n) (ψ : Qubits p) :
    have hm : 0 + m ≤ W := by omega
    have hnpW : n + p ≤ W := by omega
    Circuit.eval (Circuit.ofCodes W (copyInCodes n m))
      (embedState (blockEmb n hnpW) (inputState W x) ψ) =
    embedState (blockEmb 0 hm) (tailWithRecord n m W x Fin.elim0)
      (embedState (blockEmb n hnp) (inputState m x) ψ) := by
  intro hm hnpW
  have hcopy_cl : IsClassical W (copyInCodes n m) := isClassical_copyInCodes (by omega) hW
  rw [embedState_eq_sum (blockEmb n hnpW), map_sum]
  have hphi : embedState (blockEmb n hnp) (inputState m x) ψ = ∑ z : Fin p → Bool,
      ψ.ofLp z • ket (glue (blockEmb n hnp) z (inputState m x)) :=
    embedState_eq_sum (blockEmb n hnp) (inputState m x) ψ
  rw [hphi, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, map_smul, Circuit.eval_ofCodes_ket hcopy_cl,
    classicalRun_copyInCodes hnp hW x hx z, embedState_ket]

private theorem isClassical_parityCodes {recBase k W : ℕ} (hW : recBase + k ≤ W) :
    IsClassical W (parityCodes recBase k) := by
  intro g hg
  simp only [parityCodes, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  obtain ⟨t, ht, rfl | rfl⟩ := hg <;> refine ⟨rfl, ?_⟩ <;> simp [WellFormed] <;> omega

private theorem readBit_classicalRun_parityCodes {recBase k W : ℕ} (hW : recBase + k ≤ W)
    (X : Fin W → Bool) :
    (∀ q, (q < recBase ∨ recBase + k ≤ q) → readBit (classicalRun (parityCodes recBase k) X) q =
      readBit X q) ∧
    ∀ t : Fin k, readBit (classicalRun (parityCodes recBase k) X) (recBase + t.val) =
      transitionBits (fun i : Fin k => readBit X (recBase + i.val)) t := by
  let pairG (t : ℕ) : List GateCode :=
    [(false, recBase + t + 1, [recBase + t]), (false, recBase + t + 1, [])]
  suffices h : ∀ s ≤ k - 1,
      let Z := classicalRun (((List.range s).reverse).flatMap pairG) X
      (∀ q, (q < recBase + 1 ∨ recBase + s + 1 ≤ q) → readBit Z q = readBit X q) ∧
      ∀ j < s, readBit Z (recBase + j + 1) =
        (readBit X (recBase + j + 1) == readBit X (recBase + j)) by
    obtain ⟨hkeep, hconv⟩ := h (k - 1) le_rfl
    refine ⟨fun q hq => hkeep q (by omega), fun t => ?_⟩
    rcases t with ⟨j, hj⟩
    cases j with
    | zero =>
      simp only [transitionBits, ↓reduceDIte, add_zero]
      exact hkeep recBase (Or.inl (by omega))
    | succ j =>
      have hjne : j + 1 ≠ 0 := Nat.succ_ne_zero j
      simp only [transitionBits, hjne, ↓reduceDIte, Nat.add_sub_cancel]
      simpa only [parityCodes, pairG, Nat.add_assoc] using hconv j (by omega)
  intro s hs
  induction s with
  | zero => exact ⟨fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ s ih =>
    obtain ⟨hkeep, hconv⟩ := ih (by omega)
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.flatMap_append,
      List.flatMap_singleton, classicalRun_append]
    set X1 := classicalRun (pairG s) X
    have hX1_ne (q : ℕ) (hq : q ≠ recBase + s + 1) : readBit X1 q = readBit X q := by
      simp only [X1, pairG, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
        GateCode.target_mk, GateCode.controls_mk, hq, false_and, decide_false, Bool.false_and,
        Bool.xor_false]
    have hX1_eq : readBit X1 (recBase + s + 1) =
        (readBit X (recBase + s + 1) == readBit X (recBase + s)) := by
      have hlt : recBase + s + 1 < W := by omega
      simp only [X1, pairG, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
        GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true,
        hlt, and_self, decide_true, Bool.true_and]
      cases readBit X (recBase + s + 1) <;> cases readBit X (recBase + s) <;> rfl
    have hkeep_s (q : ℕ) (hq : q < recBase + 1 ∨ recBase + s + 1 ≤ q) :
        readBit (classicalRun (((List.range s).reverse).flatMap pairG) X1) q = readBit X1 q := by
      refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X1
      simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, pairG, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      obtain ⟨t, ht, rfl | rfl⟩ := hg <;> simp <;> omega
    refine ⟨fun q hq => by rw [hkeep_s q (by omega), hX1_ne q (by omega)], fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · set idx : Fin W := ⟨recBase + s + 1, by omega⟩
      set b1 : Bool := readBit X1 (recBase + s + 1)
      have hX1_upd : X1 = Function.update X idx b1 := by
        funext q
        by_cases hq : q = idx
        · subst hq
          simpa [idx, b1] using (readBit_of_lt X1 idx.isLt).symm
        · have hne : q.val ≠ recBase + s + 1 := fun h => hq (Fin.ext h)
          simpa [Function.update_of_ne hq, readBit_of_lt _ q.isLt] using hX1_ne q.val hne
      have heq : classicalRun (((List.range s).reverse).flatMap pairG) X1 =
          Function.update (classicalRun (((List.range s).reverse).flatMap pairG) X) idx b1 := by
        rw [hX1_upd]
        refine classicalRun_update_of_avoid (fun g hg => ?_) X b1
        simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, pairG, List.mem_cons,
          List.not_mem_nil, or_false] at hg
        obtain ⟨t, ht, rfl | rfl⟩ := hg <;> simp [idx] <;> omega
      have hlt_j : recBase + j + 1 < W := by omega
      have hne_js : (⟨recBase + j + 1, hlt_j⟩ : Fin W) ≠ idx := fun h => by
        have := congrArg Fin.val h
        simp [idx] at this
        omega
      rw [heq, readBit_of_lt _ hlt_j, Function.update_of_ne hne_js,
        ← readBit_of_lt (classicalRun (((List.range s).reverse).flatMap pairG) X) hlt_j,
        hconv j hj']
    · rw [hkeep_s (recBase + j + 1) (Or.inr le_rfl), hX1_eq]

private theorem readBit_tailWithRecord_rec {n m R : ℕ} (x : List Bool)
    (a : Fin (2 * R) → Bool) (t : Fin (2 * R)) :
    readBit (tailWithRecord n m (totalWidth n m R) x a) (recStart n m + t.val) = a t := by
  have hlt : recStart n m + t.val < totalWidth n m R := by
    have ht := t.isLt
    unfold totalWidth ctrBase recStart
    omega
  rw [readBit_of_lt _ hlt]
  simp only [tailWithRecord]
  have hnot1 : ¬ (m ≤ recStart n m + t.val ∧ recStart n m + t.val < m + n) := by
    unfold recStart
    omega
  have h2 : recStart n m ≤ recStart n m + t.val ∧ recStart n m + t.val < recStart n m + 2 * R := by
    have ht := t.isLt
    omega
  simp [hnot1, h2]

private theorem readBit_tailWithRecord_ctr {n m R : ℕ} (x : List Bool)
    (a : Fin (2 * R) → Bool) {q : ℕ} (hq : ctrBase n m R ≤ q) :
    readBit (tailWithRecord n m (totalWidth n m R) x a) q = false := by
  by_cases hqW : q < totalWidth n m R
  · have hnot1 : ¬ (m ≤ q ∧ q < m + n) := by
      unfold ctrBase recStart at hq
      omega
    have hnot2 : ¬ (recStart n m ≤ q ∧ q < recStart n m + 2 * R) := by
      unfold ctrBase at hq
      omega
    rw [readBit_of_lt _ hqW]
    simp [tailWithRecord, hnot1, hnot2]
  · exact readBit_of_le _ (not_lt.mp hqW)

private theorem tailWithRecord_eq_of_agreeOff {n m R : ℕ} (x : List Bool)
    (hm : 0 + m ≤ totalWidth n m R) {Y : Fin (totalWidth n m R) → Bool}
    {a₁ a₂ : Fin (2 * R) → Bool}
    (h1 : AgreeOff (blockEmb 0 hm) Y (tailWithRecord n m (totalWidth n m R) x a₁))
    (h2 : AgreeOff (blockEmb 0 hm) Y (tailWithRecord n m (totalWidth n m R) x a₂)) :
    a₁ = a₂ := by
  funext t
  have hlt : recStart n m + t.val < totalWidth n m R := by
    have ht := t.isLt
    unfold totalWidth ctrBase recStart
    omega
  have hm_rec : m ≤ recStart n m + t.val := by
    unfold recStart
    omega
  have heq :=
    (h1 ⟨recStart n m + t.val, hlt⟩ (blockEmb_zero_ne hm hm_rec)).symm.trans
      (h2 ⟨recStart n m + t.val, hlt⟩ (blockEmb_zero_ne hm hm_rec))
  simpa only [← readBit_of_lt _ hlt, readBit_tailWithRecord_rec] using heq

private theorem classicalRun_postCodes_mem_accepting_iff {n m R : ℕ} (x : List Bool)
    (hm : 0 + m ≤ totalWidth n m R) (u : Fin m → Bool) (a : Fin (2 * R) → Bool) :
    let W := totalWidth n m R
    classicalRun (postCodes n m R)
        (glue (blockEmb 0 hm) u (tailWithRecord n m W x a)) ∈ accepting W ↔
      R < (univ.filter fun t => transitionBits a t = true).card := by
  intro W
  have ha_lt : answerQubit n m R < W := by
    unfold answerQubit Counter.level W totalWidth ctrBase recStart
    have hmul : 2 * R * (R + 1) + R < (2 * R + 1) * (R + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  have ha_pos : 0 < answerQubit n m R := by
    unfold answerQubit Counter.level ctrBase recStart
    omega
  have hrecW : recStart n m + 2 * R ≤ W := by
    unfold W totalWidth ctrBase recStart
    omega
  have hWpos : 0 < W := by omega
  set X0 := glue (blockEmb 0 hm) u (tailWithRecord n m W x a)
  set X1 := classicalRun (parityCodes (recStart n m) (2 * R)) X0
  set X2 := classicalRun (Counter.codes (ctrBase n m R) (R + 1)
    (fun s => recStart n m + s) (2 * R)) X1
  rw [postCodes, classicalRun_append, classicalRun_append, mem_accepting hWpos,
    ← readBit_of_lt (classicalRun (swapCodes (answerQubit n m R)) X2) hWpos,
    readBit_classicalRun_swapCodes ha_pos ha_lt X2]
  have hX1_hi (q : ℕ) (hq : ctrBase n m R ≤ q) : readBit X1 q = false := by
    have hq_rec : recStart n m + 2 * R ≤ q := by
      unfold ctrBase at hq
      omega
    have hq_m : m ≤ q := by
      unfold ctrBase recStart at hq
      omega
    rw [(readBit_classicalRun_parityCodes hrecW X0).1 q (Or.inr hq_rec),
      readBit_glue_of_forall_ne _ _ _ (blockEmb_zero_val_ne hm hq_m)]
    exact readBit_tailWithRecord_ctr x a hq
  have hctr := (Counter.readBit_classicalRun_codes
    (base := ctrBase n m R) (T := R + 1) (k := 2 * R)
    (src := fun s => recStart n m + s)
    (hsrc := fun s hs => by unfold ctrBase; omega)
    (hN := by unfold totalWidth; omega) X1 hX1_hi).2 R (by omega)
  rw [show answerQubit n m R = Counter.level (ctrBase n m R) (R + 1) (2 * R) R from rfl, hctr,
    decide_eq_true_iff]
  have hX0_rec : (fun i : Fin (2 * R) => readBit X0 (recStart n m + i.val)) = a := by
    funext i
    have hm_rec : m ≤ recStart n m + i.val := by
      unfold recStart
      omega
    rw [readBit_glue_of_forall_ne _ _ _ (blockEmb_zero_val_ne hm hm_rec)]
    exact readBit_tailWithRecord_rec x a i
  have hcnt : Counter.count X1 (fun s => recStart n m + s) (2 * R) =
      (univ.filter fun t : Fin (2 * R) => transitionBits a t = true).card := by
    unfold Counter.count
    rw [Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range
      (fun s => if readBit X1 (recStart n m + s) = true then 1 else 0) (2 * R)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [X1, (readBit_classicalRun_parityCodes hrecW X0).2 t, hX0_rec]
  rw [hcnt]

private theorem altSum_ofLp_eq {n m R : ℕ} (x : List Bool)
    (π : ProjectorPair (Qubits m)) (φ0 : Qubits m)
    (hm : 0 + m ≤ totalWidth n m R) (Y : Fin (totalWidth n m R) → Bool) :
    let W := totalWidth n m R
    (∑ a : Fin (2 * R) → Bool,
        embedState (blockEmb 0 hm) (tailWithRecord n m W x a) (π.altChain a φ0)).ofLp Y =
      if h : ∃ a : Fin (2 * R) → Bool, AgreeOff (blockEmb 0 hm) Y (tailWithRecord n m W x a)
      then (π.altChain h.choose φ0).ofLp (Y ∘ blockEmb 0 hm)
      else 0 := by
  intro W
  simp only [WithLp.ofLp_sum, Finset.sum_apply, embedState_apply]
  by_cases h : ∃ a : Fin (2 * R) → Bool, AgreeOff (blockEmb 0 hm) Y (tailWithRecord n m W x a)
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single h.choose]
    · simp [h.choose_spec]
    · intro a _ hane
      have hnot : ¬ AgreeOff (blockEmb 0 hm) Y (tailWithRecord n m W x a) :=
        fun ha => hane (tailWithRecord_eq_of_agreeOff x hm ha h.choose_spec)
      simp [hnot]
    · intro hm'
      exact absurd (mem_univ _) hm'
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hnot : ¬ AgreeOff (blockEmb 0 hm) Y (tailWithRecord n m W x a) := fun ha => h ⟨a, ha⟩
    simp [hnot]

/-- Post-processing acceptance-probability identity: applying `postCodes n m R` to the
alternating-chain record superposition yields
`∑ a with R < weight(transitionBits a), ‖π.altChain a φ0‖²`. -/
private theorem measureProb_postCodes_altSum {n m R : ℕ} (x : List Bool)
    (π : ProjectorPair (Qubits m)) (φ0 : Qubits m) :
    let W := totalWidth n m R
    have hm : 0 + m ≤ W := by unfold W totalWidth ctrBase recStart; omega
    measureProb
      (Circuit.eval (Circuit.ofCodes W (postCodes n m R))
        (∑ a : Fin (2 * R) → Bool,
          embedState (blockEmb 0 hm) (tailWithRecord n m W x a) (π.altChain a φ0)))
      (accepting W) =
    ∑ a : Fin (2 * R) → Bool with
        R < (univ.filter fun t => transitionBits a t = true).card,
      ‖π.altChain a φ0‖ ^ 2 := by
  intro W hm
  have hpar_cl : IsClassical W (parityCodes (recStart n m) (2 * R)) :=
    isClassical_parityCodes (by unfold W totalWidth ctrBase recStart; omega)
  have hctr_cl : IsClassical W
      (Counter.codes (ctrBase n m R) (R + 1) (fun s => recStart n m + s) (2 * R)) :=
    Counter.isClassical_codes (fun s hs => by unfold ctrBase; omega)
      (by unfold W totalWidth; omega)
  have ha_lt : answerQubit n m R < W := by
    unfold answerQubit Counter.level W totalWidth ctrBase recStart
    have hmul : 2 * R * (R + 1) + R < (2 * R + 1) * (R + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  have ha_pos : 0 < answerQubit n m R := by
    unfold answerQubit Counter.level ctrBase recStart
    omega
  have hpost_cl : IsClassical W (postCodes n m R) :=
    IsClassical.append.mpr
      ⟨hpar_cl, IsClassical.append.mpr ⟨hctr_cl, isClassical_swapCodes ha_pos ha_lt⟩⟩
  let Ψmid : Qubits W := ∑ a : Fin (2 * R) → Bool,
    embedState (blockEmb 0 hm) (tailWithRecord n m W x a) (π.altChain a φ0)
  rw [Circuit.measureProb_eval_ofCodes hpost_cl, ← Finset.sum_filter]
  let embAU : (Fin (2 * R) → Bool) × (Fin m → Bool) → (Fin W → Bool) :=
    fun p => glue (blockEmb 0 hm) p.2 (tailWithRecord n m W x p.1)
  have hembAU_inj : Function.Injective embAU := by
    rintro ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ h
    have h2 : AgreeOff (blockEmb 0 hm) (embAU (a₁, u₁)) (tailWithRecord n m W x a₂) := by
      rw [h]
      exact agreeOff_glue (blockEmb 0 hm) u₂ _
    have ha : a₁ = a₂ := tailWithRecord_eq_of_agreeOff x hm
      (agreeOff_glue (blockEmb 0 hm) u₁ _) h2
    subst ha
    have hu : u₁ = u₂ := by
      simpa [embAU, glue_comp] using congrArg (fun Y => Y ∘ blockEmb 0 hm) h
    exact Prod.ext rfl hu
  have hsupp_eq :
      (∑ Y ∈ univ.filter fun Y : Fin W → Bool =>
          classicalRun (postCodes n m R) Y ∈ accepting W,
        ‖Ψmid.ofLp Y‖ ^ 2) =
      ∑ au ∈ (univ.filter fun a : Fin (2 * R) → Bool =>
          R < (univ.filter fun t => transitionBits a t = true).card) ×ˢ
          (univ : Finset (Fin m → Bool)),
        ‖(π.altChain au.1 φ0).ofLp au.2‖ ^ 2 := by
    refine (Finset.sum_subset_zero_on_sdiff
      (s₁ := ((univ.filter fun a : Fin (2 * R) → Bool =>
        R < (univ.filter fun t => transitionBits a t = true).card) ×ˢ
        (univ : Finset (Fin m → Bool))).image embAU)
      (f := fun Y => ‖Ψmid.ofLp Y‖ ^ 2) ?_ ?_ fun _ _ => rfl).symm.trans ?_
    · intro Y hY
      obtain ⟨⟨a, u⟩, hau, rfl⟩ := mem_image.mp hY
      rw [mem_product, mem_filter] at hau
      exact mem_filter.mpr
        ⟨mem_univ _, (classicalRun_postCodes_mem_accepting_iff x hm u a).mpr hau.1.2⟩
    · intro Y hY
      rw [mem_sdiff, mem_filter, mem_image] at hY
      rw [altSum_ofLp_eq x π φ0 hm Y]
      split_ifs with h
      · exfalso
        have hYeq : embAU (h.choose, Y ∘ blockEmb 0 hm) = Y := glue_comp_of_agreeOff h.choose_spec
        refine hY.2 ⟨(h.choose, Y ∘ blockEmb 0 hm), ?_, hYeq⟩
        rw [mem_product, mem_filter]
        exact ⟨⟨mem_univ _,
          (classicalRun_postCodes_mem_accepting_iff x hm _ _).mp (hYeq.symm ▸ hY.1.2)⟩,
          mem_univ _⟩
      · simp
    · rw [Finset.sum_image fun _ _ _ _ h => hembAU_inj h]
      refine Finset.sum_congr rfl fun ⟨a, u⟩ _ => ?_
      rw [altSum_ofLp_eq x π φ0 hm (embAU (a, u))]
      have hag : ∃ a', AgreeOff (blockEmb 0 hm) (embAU (a, u))
          (tailWithRecord n m (totalWidth n m R) x a') :=
        ⟨a, agreeOff_glue _ _ _⟩
      rw [dite_eq_left hag]
      simp only [embAU, glue_comp]
      rw [tailWithRecord_eq_of_agreeOff x hm hag.choose_spec (agreeOff_glue _ _ _)]
  rw [hsupp_eq, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.norm_sq_eq]

/-- Exact acceptance probability of the Marriott–Watrous circuit `codes n p m R gs` on any
`p`-qubit witness `ψ`: equals the sum of `‖altChain a (embed_m ψ)‖²` over all `2 R`-bit outcome
sequences with strictly more than `R` parity-transition matches. -/
private theorem measureProb_codes {n p m R : ℕ} (hnp : n + p ≤ m) (hnpW : n + p ≤ totalWidth n m R)
    (hm0 : 0 < m) {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed m g)
    (x : List Bool) (hx : x.length = n) (ψ : Qubits p) :
    measureProb (Circuit.eval (Circuit.ofCodes (totalWidth n m R) (codes n p m R gs))
        (embedState (blockEmb n hnpW) (inputState (totalWidth n m R) x) ψ))
        (accepting (totalWidth n m R)) =
      ∑ a : Fin (2 * R) → Bool with
          R < (univ.filter fun t => transitionBits a t = true).card,
        ‖(verifierProjectorPair n p m gs x).altChain a
          (embedState (blockEmb n hnp) (inputState m x) ψ)‖ ^ 2 := by
  set W := totalWidth n m R
  have hm : 0 + m ≤ W := by unfold W totalWidth ctrBase recStart; omega
  let φ0 : Qubits m := embedState (blockEmb n hnp) (inputState m x) ψ
  have hmid :
      Circuit.eval (Circuit.ofCodes W (copyInCodes n m ++ altCodes n p m R gs))
        (embedState (blockEmb n hnpW) (inputState W x) ψ) =
      ∑ a : Fin (2 * R) → Bool,
        embedState (blockEmb 0 hm) (tailWithRecord n m W x a)
          ((verifierProjectorPair n p m gs x).altChain a φ0) := by
    rw [Circuit.ofCodes_append, Circuit.eval_append,
      eval_copyInCodes_embedState hnp
        (by unfold W totalWidth ctrBase recStart; omega) x hx ψ,
      altCodes_eq_flatMap]
    exact eval_altCodes_prefix hm0 hgs x φ0 (2 * R) le_rfl
  rw [codes, ← List.append_assoc, Circuit.ofCodes_append, Circuit.eval_append, hmid]
  exact measureProb_postCodes_altSum (n := n) (m := m) (R := R) x
    (verifierProjectorPair n p m gs x) φ0

/-! ### Polynomial-time computability of the Marriott–Watrous gate codes -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

private theorem computableInPolyTime_zeroTestFwd {n p m : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hp : ComputableInPolyTime p enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun c => zeroTestFwd (n c) (p c) (m c)) enc
      (encList encGateCode) := by
  unfold zeroTestFwd scrStart
  fun_prop

private theorem computableInPolyTime_codes {n p m R : γ → ℕ} {gs : γ → List GateCode}
    (hn : ComputableInPolyTime n enc encUnary) (hp : ComputableInPolyTime p enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hR : ComputableInPolyTime R enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => codes (n c) (p c) (m c) (R c) (gs c)) enc
      (encList encGateCode) := by
  have h1 : ComputableInPolyTime (fun c => copyInCodes (n c) (m c)) enc (encList encGateCode) := by
    unfold copyInCodes
    fun_prop
  have h2 : ComputableInPolyTime (fun c => altCodes (n c) (p c) (m c) (R c) (gs c)) enc
      (encList encGateCode) := by
    have hzf := computableInPolyTime_zeroTestFwd (enc := encProd enc encUnary)
      (n := fun q => n q.1) (p := fun q => p q.1) (m := fun q => m q.1)
      (by fun_prop) (by fun_prop) (by fun_prop)
    unfold altCodes oddStepCodes evenStepCodes recStart scrStart
    fun_prop
  have h3 : ComputableInPolyTime (fun c => parityCodes (recStart (n c) (m c)) (2 * R c)) enc
      (encList encGateCode) := by
    unfold parityCodes recStart
    fun_prop
  have h4 : ComputableInPolyTime
      (fun c => Counter.codes (ctrBase (n c) (m c) (R c)) (R c + 1)
        (fun s => recStart (n c) (m c) + s) (2 * R c)) enc (encList encGateCode) := by
    have hstage := Amplify.computableInPolyTime_stage (enc := encProd enc encUnary)
      (base := fun q => ctrBase (n q.1) (m q.1) (R q.1))
      (T := fun q => R q.1 + 1)
      (b := fun q => recStart (n q.1) (m q.1) + q.2)
      (s := fun q => q.2)
      (by unfold ctrBase recStart; fun_prop) (by fun_prop)
      (by unfold recStart; fun_prop) (by fun_prop)
    have hbase : ComputableInPolyTime (fun c => ctrBase (n c) (m c) (R c)) enc encUnary := by
      unfold ctrBase recStart
      fun_prop
    unfold Counter.codes
    fun_prop
  have h5 : ComputableInPolyTime (fun c => swapCodes (answerQubit (n c) (m c) (R c))) enc
      (encList encGateCode) := by
    simp only [swapCodes, swapWireCodes, answerQubit, Counter.level, ctrBase, recStart]
    fun_prop
  unfold codes postCodes
  fun_prop

end PolyTime

end QMAStrongAmplify

namespace UniformVerifierFamily

open QMAStrongAmplify

variable (V : UniformVerifierFamily)

private theorem wellFormed_mono {m W : ℕ} (hmW : m ≤ W) {g : GateCode} (hg : WellFormed m g) :
    WellFormed W g := by
  rcases g with ⟨_ | _, t, cs⟩
  · exact ⟨hg.1, hg.2.1, fun i hi => lt_of_lt_of_le (hg.2.2 i hi) hmW⟩
  · exact ⟨lt_of_lt_of_le hg.1 hmW, hg.2⟩

/-- **The Marriott–Watrous witness-preserving amplified verifier family**
([Marriott, Watrous][MarriottWatrous2005], Theorem 3.3 at the gap `(2 / 3, 1 / 3)`;
[Watrous][Watrous2008], Section V.3): keeps the **exact same witness length** `V.witnessLength n`
while amplifying completeness and soundness errors to `(8 / 9) ^ r(n)`. -/
def strongAmplify (r : ℕ → ℕ) (hr : ComputableInPolyTime r encUnary encUnary) :
    UniformVerifierFamily where
  width n := totalWidth n (V.width n) (r n)
  gates n := codes n (V.witnessLength n) (V.width n) (r n) (V.gates n)
  le_width n := by
    have := V.le_width n
    unfold totalWidth ctrBase recStart
    omega
  width_pos n := by
    unfold totalWidth ctrBase recStart
    omega
  wellFormed n g hg := by
    have hnp := V.add_witnessLength_le n
    unfold codes postCodes at hg
    simp only [List.mem_append] at hg
    rcases hg with hcopy | halt | hpar | hctr | hswap
    · exact (isClassical_copyInCodes (by omega)
        (by unfold totalWidth ctrBase recStart; omega) g hcopy).2
    · unfold altCodes at halt
      simp only [List.mem_flatMap, List.mem_range, List.mem_append] at halt
      obtain ⟨j, hj, hodd | hev⟩ := halt
      · unfold oddStepCodes at hodd
        simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hodd
        rcases hodd with (hg1 | rfl) | hg2
        · exact wellFormed_mono (by unfold totalWidth ctrBase recStart; omega)
            (V.wellFormed n g hg1)
        · simp [WellFormed, recStart, totalWidth, ctrBase]
          omega
        · exact wellFormed_mono (by unfold totalWidth ctrBase recStart; omega)
            (V.wellFormed n g hg2)
      · exact (isClassical_evenStepCodes (by unfold scrStart recStart; omega)
          (by unfold totalWidth ctrBase recStart; omega) g hev).2
    · exact (isClassical_parityCodes (by unfold totalWidth ctrBase recStart; omega) g hpar).2
    · exact (Counter.isClassical_codes (fun s hs => by unfold ctrBase; omega)
        (by unfold totalWidth; omega) g hctr).2
    · have ha_lt : answerQubit n (V.width n) (r n) < totalWidth n (V.width n) (r n) := by
        unfold answerQubit Counter.level totalWidth ctrBase recStart
        have : 2 * r n * (r n + 1) + r n < (2 * r n + 1) * (r n + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        omega
      have ha_pos : 0 < answerQubit n (V.width n) (r n) := by
        unfold answerQubit Counter.level ctrBase recStart
        omega
      exact (isClassical_swapCodes ha_pos ha_lt g hswap).2
  computableInPolyTime_width := by
    have hw := V.computableInPolyTime_width
    unfold totalWidth ctrBase recStart
    fun_prop
  computableInPolyTime_gates :=
    computableInPolyTime_codes (by fun_prop) V.computableInPolyTime_witnessLength
      V.computableInPolyTime_width hr V.computableInPolyTime_gates
  witnessLength := V.witnessLength
  add_witnessLength_le n := by
    have := V.add_witnessLength_le n
    unfold totalWidth ctrBase recStart
    omega
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength

/-- **Witness-length preservation**: `V.strongAmplify r hr` has the exact same witness length as
`V` (zero extra witness qubits). -/
@[simp] theorem witnessLength_strongAmplify (r : ℕ → ℕ)
    (hr : ComputableInPolyTime r encUnary encUnary) :
    (V.strongAmplify r hr).witnessLength = V.witnessLength := by rfl

/-- Exact acceptance probability of `V.strongAmplify r hr` in terms of `ProjectorPair.altChain`. -/
private theorem acceptProb_strongAmplify (r : ℕ → ℕ) (hr : ComputableInPolyTime r encUnary encUnary)
    (x : List Bool) (ψ : Qubits ((V.strongAmplify r hr).witnessLength x.length)) :
    (V.strongAmplify r hr).acceptProb x ψ =
      ∑ a : Fin (2 * r x.length) → Bool with
          r x.length < (univ.filter fun t => transitionBits a t = true).card,
        ‖(verifierProjectorPair x.length (V.witnessLength x.length) (V.width x.length)
            (V.gates x.length) x).altChain a
          (embedState (blockEmb x.length (V.add_witnessLength_le x.length))
            (inputState (V.width x.length) x)
            (cast (congrArg Qubits (congrFun (V.witnessLength_strongAmplify r hr) x.length))
              ψ))‖ ^ 2 := by
  exact measureProb_codes (V.add_witnessLength_le x.length)
    ((V.strongAmplify r hr).add_witnessLength_le x.length) (V.width_pos x.length)
    (V.wellFormed x.length) x rfl ψ

/-- **Marriott–Watrous witness-preserving soundness amplification**: if `V` accepts every unit
witness with probability at most `1 / 3`, then `V.strongAmplify r hr` accepts every witness of the
same length `V.witnessLength n` with probability at most `(8 / 9) ^ r(n) * ‖ψ‖²`. -/
theorem acceptProb_strongAmplify_le {r : ℕ → ℕ} (hr : ComputableInPolyTime r encUnary encUnary)
    {x : List Bool}
    (hx : ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 → V.acceptProb x ψ ≤ 1 / 3)
    (ψ : Qubits ((V.strongAmplify r hr).witnessLength x.length)) :
    (V.strongAmplify r hr).acceptProb x ψ ≤ (8 / 9 : ℝ) ^ r x.length * ‖ψ‖ ^ 2 := by
  rw [acceptProb_strongAmplify]
  let π := verifierProjectorPair x.length (V.witnessLength x.length) (V.width x.length)
    (V.gates x.length) x
  have hsound : ∀ φ : Qubits (V.width x.length), ‖φ‖ = 1 → π.P0 φ = φ → ‖π.P1 φ‖ ^ 2 ≤ 1 / 3 := by
    intro φ hφ hP0
    obtain ⟨ξ, hξnorm, rfl⟩ := exists_embedState_of_P0_eq (V.add_witnessLength_le x.length) rfl hP0
    rw [norm_sq_P1_embedState]
    exact hx ξ (hξnorm.trans hφ)
  let ψ0 : Qubits (V.witnessLength x.length) := ψ
  have hbound := π.sum_norm_sq_altChain_le_of_sound hsound (r x.length)
    (P0_embedState_witness (V.add_witnessLength_le x.length) rfl ψ0)
  have hnorm : ‖embedState (blockEmb x.length (V.add_witnessLength_le x.length))
      (inputState (V.width x.length) x) ψ0‖ = ‖ψ0‖ :=
    (embedState _ _).norm_map ψ0
  rwa [hnorm] at hbound

/-- **Marriott–Watrous witness-preserving completeness amplification**: if `V` accepts some unit
witness with probability at least `2 / 3`, then there exists a unit witness `ψ*` of the **exact
same length `V.witnessLength n`** accepted by `V.strongAmplify r hr` with probability at least
`1 - (8 / 9) ^ r(n)`. -/
theorem exists_one_sub_le_acceptProb_strongAmplify {r : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary) {x : List Bool}
    {ψ : Qubits (V.witnessLength x.length)} (hψ : ‖ψ‖ = 1) (hx : 2 / 3 ≤ V.acceptProb x ψ) :
    ∃ ψStar : Qubits ((V.strongAmplify r hr).witnessLength x.length), ‖ψStar‖ = 1 ∧
      1 - (8 / 9 : ℝ) ^ r x.length ≤ (V.strongAmplify r hr).acceptProb x ψStar := by
  let π := verifierProjectorPair x.length (V.witnessLength x.length) (V.width x.length)
    (V.gates x.length) x
  let φ := embedState (blockEmb x.length (V.add_witnessLength_le x.length))
    (inputState (V.width x.length) x) ψ
  have hφnorm : ‖φ‖ = 1 :=
    ((embedState (blockEmb x.length (V.add_witnessLength_le x.length))
      (inputState (V.width x.length) x)).norm_map ψ).trans hψ
  have hφP0 : π.P0 φ = φ := P0_embedState_witness (V.add_witnessLength_le x.length) rfl ψ
  have hφcomp : 2 / 3 ≤ ‖π.P1 φ‖ ^ 2 := by
    rw [norm_sq_P1_embedState]
    exact hx
  obtain ⟨φStar, hφStar_norm, hφStar_P0, hbound⟩ :=
    π.exists_one_sub_le_sum_norm_sq_altChain hφnorm hφP0 hφcomp (r x.length)
  obtain ⟨ψStar, hψStar_norm, rfl⟩ :=
    exists_embedState_of_P0_eq (V.add_witnessLength_le x.length) rfl hφStar_P0
  let ψStar' : Qubits ((V.strongAmplify r hr).witnessLength x.length) := ψStar
  refine ⟨ψStar', hψStar_norm.trans hφStar_norm, ?_⟩
  rw [acceptProb_strongAmplify]
  exact hbound

end UniformVerifierFamily

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- **Marriott–Watrous witness-preserving strong error reduction**
([Marriott, Watrous][MarriottWatrous2005], Theorem 3.3 at the gap `(2 / 3, 1 / 3)`;
[Watrous][Watrous2008], Section V.3): every `QMA(2 / 3, 1 / 3)` verifier `V` deciding a promise
problem `Q` amplifies to a uniform verifier `V'` deciding `Q` with completeness `1 - 2^{-q(n)}`,
soundness `2^{-q(n)}`, and **strictly identical witness length**
`V'.witnessLength = V.witnessLength`. -/
theorem exists_strongAmplify_of_isQMAVerifier {Q : PromiseProblem α} {V : UniformVerifierFamily}
    (hV : Q.IsQMAVerifier enc (fun _ => 2 / 3) (fun _ => 1 / 3) V) (q : Polynomial ℕ) :
    ∃ V' : UniformVerifierFamily,
      V'.witnessLength = V.witnessLength ∧
      Q.IsQMAVerifier enc (fun n => 1 - ((2 : ℝ) ^ q.eval n)⁻¹)
        (fun n => ((2 : ℝ) ^ q.eval n)⁻¹) V' := by
  have hr : ComputableInPolyTime (fun n => 6 * q.eval n) encUnary encUnary := by fun_prop
  refine ⟨V.strongAmplify _ hr, V.witnessLength_strongAmplify _ hr, fun a => ⟨?_, ?_⟩⟩
  · intro ha
    obtain ⟨ψ, hψ, h⟩ := (hV a).1 ha
    obtain ⟨ψStar, hψStar, h'⟩ := V.exists_one_sub_le_acceptProb_strongAmplify hr hψ h
    exact ⟨ψStar, hψStar,
      (sub_le_sub_left (eight_ninths_pow_le (q.eval (enc a).length)) 1).trans h'⟩
  · intro ha ψ hψ
    have h := V.acceptProb_strongAmplify_le hr ((hV a).2 ha) ψ
    exact (by simpa [hψ] using h : _ ≤ _).trans (eight_ninths_pow_le _)

end Cslib.Complexity
