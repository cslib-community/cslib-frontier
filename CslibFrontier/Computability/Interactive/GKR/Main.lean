/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Classes.IP.OptimalProver
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
import CslibFrontier.Computability.Interactive.GKR.DoublyEfficient
import CslibFrontier.Computability.Interactive.GKR.BooleanLayering
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log

/-!
# Time-bounded private-coin GKR interactive proofs for logspace-uniform Boolean circuits

Composes the Boolean-circuit layering compiler
(`Cslib.Interactive.GKR.exists_paddedLayeredCircuit_of_isLogspaceUniform`) with the logspace-uniform
`LayeredCircuit` GKR protocol
(`Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_paddedLogSpaceWiring`),
yielding the private-coin, time-bounded, unary `O(log n)`-space-uniform (`poly(n)`-size) endpoint
toward [Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015], Theorem 1.1:

1. **Circuit family form (`exists_doublyEfficientGKR_of_isLogspaceUniform`)**: every
   logspace-uniform De Morgan Boolean circuit family `C`
   (`Circuit.IsLogspaceUniform Boolean.encOp C`, which yields an existential polynomial size bound
   `S` satisfying `n ≤ S n` and `(C n).size ≤ S n`) deciding `lang : Language Bool` with compactly
   computable depth bound `D` admits an interactive proof with private-coin oracle verifier time
   `(w.length + 3 * D w.length + 2) * Q (S w.length + 3 * D w.length + 1).log2`, deterministic
   history-based `ComputableInO` honest prover running in time polynomial in `S(n) + D(n)`,
   completeness `1`, and soundness `≤ 1 / 3` against every unbounded `Complexity.Prover Unit`.
2. **Depth-class form (`exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass`)**: for any
   depth bound `D` computable on binary `encNat` in `poly(log n)` time and output-charged
   `O(log n)` space (which automatically implies `PolynomiallyBounded D`), every language
   `lang ∈ LogspaceUniformDepthClass Boolean.interpretation Boolean.encOp D` admits a private-coin
   verifier with runtime `(w.length + D w.length + 1) * Q (w.length + 2).log2`, deterministic
   history-based polynomial-time honest prover, completeness `1`, and soundness `≤ 1 / 3`.
3. **Uniform `NC` corollaries (`exists_doublyEfficientGKR_of_mem_LogspaceUniformNC`,
   `exists_doublyEfficientGKR_of_mem_LogspaceUniformNCAll`)**: every language in
   `LogspaceUniformNC i` or `LogspaceUniformNCAll` admits a private-coin doubly-efficient
   interactive proof with near-linear verifier time `(w.length + 1) * Q (w.length + 2).log2`,
   deterministic polynomial-time honest prover, completeness `1`, and soundness `≤ 1 / 3`.

## Formal setting and scope

Compared with the full textbook statement of GKR Theorem 1.1, this formalization targets the
time-bounded private-coin endpoint and leaves the following outside this module:
* **Private-coin adaptive verifier:** `V : List Bool → FunctionOracleComp Unit Bool` under
  `ComputesOracleInTimeOn` is a private-coin adaptive multi-tape probabilistic oracle Turing
  machine verifier (not public-coin), paired with a deterministic history-based honest prover
  `Prover.ofHistoryFun (reply w)`.
* **Time, space, and round bounds:** theorems certify verifier *time* (`(n + O(D n)) * polylog` and
  `O(n * polylog n)` in `LogspaceUniformNCAll`). Verifier `O(log S)` work-space is an explicit
  non-goal of `#16480`, and public-coin verifier, `n`-independent `d · polylog S` communication or
  round-count bounds (honest-transcript round count is bounded by `out.2.length ≤ vTime w`),
  superpolynomial `S(n)` under `O(log S(n))`-space uniformity, and the LDE-oracle `poly(d, log S)`
  verifier-time clause are omitted here (`#16480` item 3 primary-source locator verification and
  `#892` remain tracked separately).
* **`O(log n)`-space uniformity and existential `S`:** `Circuit.IsLogspaceUniform` runs in
  `O(log n)` space on unary `1^n` over `Boolean.signature`, so every such family automatically has
  existential polynomial size `S(n)` with `n ≤ S n` and `(C n).size ≤ S n` (caller-supplied `S`
  for padded `LayeredCircuit` lives in
  `DoublyEfficient.exists_doublyEfficientGKR_of_paddedLogSpaceWiring`, whereas superpolynomial
  `S(n)` under `O(log S(n))`-space uniformity is out of scope).
* **Binary `D` hypotheses and `log2` shift:** `exists_doublyEfficientGKR_of_isLogspaceUniform` and
  `exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass` assume `D` is computable on binary
  `encNat` in `poly(log n)` time (`hD_pt`) and *output-charged* `O(log n)` space (`hD_space`,
  bounding `(encNat (D n)).length ≤ c * (n.size + 1)` and hence implying `PolynomiallyBounded D`).
  The depth-class and `NC` theorems write `(w.length + 2).log2` instead of `w.length.log2` to avoid
  `log2 0 = log2 1 = 0`; for `PolynomiallyBounded Q`, both expressions are equivalent up to
  polynomial rescaling since `(n + 2).log2 ≤ n.log2 + 1`.
* **Honest-prover clock:** per-round and total-transcript prover bounds are stated on the
  `ComputableInO` clock `pTime` (actual multi-tape TM steps are `≤ c * (pTime x + 1)` per round
  and `≤ c * (P_tot(...) + vTime w)` total across any supported transcript, for one
  existential `c`).

## Main results

* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_isLogspaceUniform`: time-bounded private-coin
  GKR interactive proof for logspace-uniform De Morgan Boolean circuit families.
* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass`:
  `O((n + D n) * polylog n)`-verifier doubly-efficient interactive proof for
  `LogspaceUniformDepthClass`.
* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformNC`: specialization to
  `LogspaceUniformNC i`.
* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformNCAll`: near-linear
  `O(n * polylog n)`-verifier doubly-efficient interactive proof for `LogspaceUniformNCAll`.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015], Theorem 1.1 (paywalled J. ACM 2015 pagination not
  verified firsthand)
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022], Section 4.6
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.Circuits Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

private theorem computableInPolyTime_arithPrefix :
    ComputableInPolyTime (fun p : ℕ => [0, 1, p - 1]) encNat encNatList :=
  let h0 : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ)) encNat encNatList :=
    ComputableInPolyTime.const []
  let hp : ComputableInPolyTime (fun p : ℕ => [p - 1]) encNat encNatList :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.binary_sub' ComputableInPolyTime.id'
        (ComputableInPolyTime.const 1)).prod h0)
  (ComputableInPolyTime.cons encNat).comp
    ((ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 1).prod hp)))

private theorem computableInSpace_widthBinary {W : ℕ × ℕ → ℕ}
    (hW : ComputableInSpace W (encProd encNat encNat) encUnary
      (fun q => (encNat q.1).length)) :
    ComputableInSpace W (encProd encNat encNat) encNat
      (fun q => q.1.size + q.2.size + W q) := by
  have hbin := (ComputableInLogSpace.unaryToBinary_inSpace
    (ComputableInLogSpace.id : ComputableInLogSpace id encUnary encUnary)).comp hW
  refine hbin.mono_le fun q => ?_
  have hlog : Nat.log2 (encUnary (W q)).length ≤ W q := by
    rw [encUnary_apply, List.length_replicate]
    exact Nat.log2_le_self _
  rw [length_encNat_eq_size]
  omega

private theorem log2_le_mul_log2_add_two {S : ℕ → ℕ} (hS : Cslib.PolynomiallyBounded S) :
    ∃ K : ℕ, ∀ n : ℕ, (S n).log2 ≤ K * (n + 2).log2 := by
  obtain ⟨e, he⟩ := Cslib.PolynomiallyBounded.exists_clog_le_mul_log hS
  refine ⟨2 * e, fun n => ?_⟩
  have hlog : Nat.log 2 n ≤ (n + 2).log2 := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (by omega)
  have hpos : 1 ≤ (n + 2).log2 := by
    simpa only [Nat.log2_eq_log_two] using
      (show 1 ≤ Nat.log 2 2 by decide).trans (Nat.log_mono_right (by omega))
  calc (S n).log2
      ≤ Nat.clog 2 (S n) := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog 2 (S n)
    _ ≤ e * (Nat.log 2 n + 1) := he n
    _ ≤ e * (2 * (n + 2).log2) := Nat.mul_le_mul_left e (by omega)
    _ = 2 * e * (n + 2).log2 := by ring

private theorem polynomiallyBounded_of_computableInSpace_length {D : ℕ → ℕ}
    (hD : ComputableInSpace D encNat encNat fun n => (encNat n).length) :
    Cslib.PolynomiallyBounded D := by
  obtain ⟨_, c, _, hc⟩ := hD
  refine Cslib.PolynomiallyBounded.of_forall_le (4 ^ c) c fun n => ?_
  have hlen := hc n
  simp only [length_encNat_eq_size] at hlen
  have hlt : D n < 2 ^ (D n).size :=
    Nat.lt_of_not_le fun h => (Nat.lt_size.mpr h).false
  calc D n ≤ 2 ^ (D n).size := hlt.le
    _ ≤ 2 ^ (c * (n.size + 1)) := Nat.pow_le_pow_right two_pos hlen
    _ = (2 * 2 ^ n.size) ^ c := by rw [mul_comm c, pow_mul, pow_succ']
    _ ≤ (2 * (2 * n + 1)) ^ c := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 2 (Nat.two_pow_size_le n)) c
    _ ≤ (4 * (n + 1)) ^ c := Nat.pow_le_pow_left (by omega) c
    _ = 4 ^ c * (n + 1) ^ c := mul_pow 4 (n + 1) c

private theorem circuitEval_correct_iff (lang : Language Bool)
    (C : (n : ℕ) → Circuit Boolean.signature n 1) (L : ℕ → LayeredCircuit)
    (heval : ∀ (p : ℕ) [NeZero p] (n : ℕ) (x : Fin n → Bool),
      (L n).output (tableFn p ((L n).width 0) (arithInput p (List.ofFn x))) =
        tableFn p ((L n).width (L n).depth) [(C n).eval Boolean.interpretation x 0 |>.toNat])
    (hcomp : ∀ n, (C n).Computes Boolean.interpretation (single (lang.slice n)))
    {p : ℕ} (hp : 2 ≤ p) (w : List Bool) :
    (⟨w.length, p, [0, 1, p - 1] ++ w.map Bool.toNat, [1]⟩ : Instance ℕ).CorrectOutputFor L ↔
      w ∈ lang := by
  have : NeZero p := ⟨by omega⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  let x : Fin w.length → Bool := fun j => w[j.val]
  have hofFn : List.ofFn x = w := List.ofFn_getElem
  have hevC : (C w.length).eval Boolean.interpretation x 0 = true ↔ w ∈ lang := by
    have hc := congrFun (hcomp w.length x) 0
    simp only [single_apply] at hc
    rw [hc, Language.slice_eq_true_iff, hofFn]
  have hevW : (L w.length).output (tableFn p ((L w.length).width 0) (arithInput p w)) =
      tableFn p ((L w.length).width (L w.length).depth)
        [((C w.length).eval Boolean.interpretation x 0).toNat] := by
    simpa only [hofFn] using heval p w.length x
  change tableFn p ((L w.length).width (L w.length).depth) [1] =
    (L w.length).output (tableFn p ((L w.length).width 0) (arithInput p w)) ↔ w ∈ lang
  rw [hevW, ← hevC]
  constructor
  · intro h
    have h0 := congrFun h (fun _ => false)
    simp only [tableFn, List.ofFn_const, BitString.binaryValue_replicate_false] at h0
    cases hcv : (C w.length).eval Boolean.interpretation x 0
    · simp [hcv] at h0
    · rfl
  · intro h
    simp [h]

/-- **Time-bounded private-coin GKR interactive proof for logspace-uniform De Morgan Boolean circuit
families** (the private-coin, unary `O(log n)`-space-uniform, `poly(n)`-size endpoint toward
[Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015], Theorem 1.1):
every logspace-uniform family `C` (`Circuit.IsLogspaceUniform Boolean.encOp C`, which yields an
existential polynomial size bound `S` with `n ≤ S n` and `(C n).size ≤ S n`) deciding
`lang : Language Bool` with compactly computable depth bound `D` (in binary `poly(log n)` time and
output-charged `O(log n)` space) admits a private-coin doubly-efficient interactive proof
`(V, reply)` with:
1. adaptive oracle-PTM verifier time
   `(w.length + 3 * D w.length + 2) * Q (S w.length + 3 * D w.length + 1).log2`,
2. deterministic history-based `ComputableInO` honest prover per-round clock
   `pTime x ≤ P_prov (S x.1.length + 3 * D x.1.length + 1 + |encReplyInput x|)`,
3. total honest-prover clock on every supported execution transcript at most
   `P_tot (S w.length + 3 * D w.length + 1)` (with round count `≤ vTime w`),
4. completeness `1` (`acceptProb = 1` for `w ∈ lang`), and
5. soundness error `≤ 1 / 3` against every unbounded `Complexity.Prover Unit` for `w ∉ lang`. -/
theorem exists_doublyEfficientGKR_of_isLogspaceUniform
    {lang : Language Bool} (C : (n : ℕ) → Circuit Boolean.signature n 1)
    (hU : Circuit.IsLogspaceUniform Boolean.encOp C)
    (hcomp : ∀ n, (C n).Computes Boolean.interpretation (single (lang.slice n)))
    (D : ℕ → ℕ) (hdepth : ∀ n, (C n).depth ≤ D n)
    (hD_pt : ComputableInPolyTime D encNat encNat)
    (hD_space : ComputableInSpace D encNat encNat (fun n => (encNat n).length)) :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (S : ℕ → ℕ) (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot : ℕ → ℕ),
      Cslib.PolynomiallyBounded S ∧
      (∀ n, n ≤ S n) ∧
      (∀ n, (C n).size ≤ S n) ∧
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤
        (w.length + 3 * D w.length + 2) * Q (S w.length + 3 * D w.length + 1).log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInO (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (S x.1.length + 3 * D x.1.length + 1 +
        (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        (∑ k : Fin out.2.length, pTime (w, out.2.take k.val, (out.2[k.val]).1)) ≤
          P_tot (S w.length + 3 * D w.length + 1)) ∧
      (∀ w ∈ lang, acceptProb (V w) (Complexity.Prover.ofHistoryFun (reply w)) = 1) ∧
      (∀ w ∉ lang, ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  obtain ⟨L, S₀, wiring, hS₀, hSn, hSw, hLd, hLpad, hd_pt, hd_sp, hw_pt, hw_sp, hw_log,
    hw_corr, heval⟩ := exists_paddedLayeredCircuit_of_isLogspaceUniform C hU D hdepth hD_pt hD_space
  let S (n : ℕ) := S₀ n + (C n).size
  let S_tot (n : ℕ) := S n + (3 * D n + 1)
  have hS_poly : Cslib.PolynomiallyBounded S := hS₀.add hU.polynomiallyBounded_size
  have hd_sp' : ComputableInSpace (fun n => (L n).depth) encNat encNat
      fun n => n.size + ((L n).depth).size :=
    hd_sp.mono_le fun n => by rw [length_encNat_eq_size]; omega
  obtain ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, hV, hQ, hvT, hPp, hmPp, hPt, hPc, hpT, htot,
      hcompGKR, hsoundGKR⟩ :=
    exists_doublyEfficientGKR_of_paddedLogSpaceWiring L hd_pt hd_sp' hw_pt
      (computableInSpace_widthBinary hw_sp)
      (fun n j _ => (hLpad n (j + 1)).trans (hLpad n 1).symm) hw_log hw_corr
      computableInPolyTime_arithPrefix S_tot
      (fun n => (hSn n).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      (fun n => by dsimp only [S_tot]; rw [hLd n]; exact Nat.le_add_left _ _)
      (fun n i _ => by
        rw [hLpad n i]
        exact (hSw n).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  refine ⟨V, reply, S, vTime, Q, pTime, P_prov, P_tot, hS_poly,
    fun n => (hSn n).trans (Nat.le_add_right _ _), fun _ => Nat.le_add_left _ _,
    hV, hQ, fun w => ?_, hPp, hmPp, hPt, hPc, hpT, htot, fun w hw => ?_, fun w hw P => ?_⟩
  · have hv := hvT w
    rw [hLd w.length] at hv
    simpa only [S_tot, add_assoc] using hv
  · exact hcompGKR w ((circuitEval_correct_iff lang C L heval hcomp
      (honestPrime_spec L w.length).1.two_le w).mpr hw)
  · exact hsoundGKR w (fun p hp _ _ => by
      rwa [circuitEval_correct_iff lang C L heval hcomp hp.two_le w]) P

/-- **Time-bounded private-coin GKR interactive proof for `LogspaceUniformDepthClass`** (toward
[Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015], Theorem 1.1): every language in
`LogspaceUniformDepthClass Boolean.interpretation Boolean.encOp D` (with `D` computable on binary
`encNat` in `poly(log n)` time and output-charged `O(log n)` space) admits a private-coin
doubly-efficient interactive proof with verifier time
`(w.length + D w.length + 1) * Q (w.length + 2).log2`, deterministic history-based `ComputableInO`
honest prover running in time polynomial in `w.length` and request length, completeness `1`, and
soundness error `≤ 1 / 3`. -/
theorem exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass
    {D : ℕ → ℕ} (hD_pt : ComputableInPolyTime D encNat encNat)
    (hD_space : ComputableInSpace D encNat encNat (fun n => (encNat n).length))
    {lang : Language Bool}
    (hlang : lang ∈ Boolean.LogspaceUniformDepthClass Boolean.interpretation Boolean.encOp D) :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + D w.length + 1) * Q (w.length + 2).log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInO (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        (∑ k : Fin out.2.length, pTime (w, out.2.take k.val, (out.2[k.val]).1)) ≤
          P_tot w.length) ∧
      (∀ w ∈ lang, acceptProb (V w) (Complexity.Prover.ofHistoryFun (reply w)) = 1) ∧
      (∀ w ∉ lang, ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  have hD_poly : Cslib.PolynomiallyBounded D :=
    polynomiallyBounded_of_computableInSpace_length hD_space
  obtain ⟨C, hU, c, hC⟩ := hlang
  have hD'_pt : ComputableInPolyTime (fun n => c * D n) encNat encNat :=
    ComputableInPolyTime.binary_mul' (.const c) hD_pt
  have hD'_sp : ComputableInSpace (fun n => c * D n) encNat encNat (fun n => (encNat n).length) :=
    ComputableInSpace.budget_natMul (.budget_const c) hD_space
  obtain ⟨V, reply, S, vTime, Q, pTime, P_prov, P_tot, hS_poly, _, _, hV, hQ, hvT, hPp, hmPp, hPt,
      hPc, hpT, htot, hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_isLogspaceUniform C hU (fun n => (hC n).1) (fun n => c * D n)
      (fun n => (hC n).2) hD'_pt hD'_sp
  let S_tot (n : ℕ) := S n + 3 * (c * D n) + 1
  have hS_tot : Cslib.PolynomiallyBounded S_tot := by
    dsimp only [S_tot]
    fun_prop
  obtain ⟨cS, dS, hcS⟩ := Cslib.polynomiallyBounded_iff_le.mp hS_tot
  obtain ⟨K, hK⟩ := log2_le_mul_log2_add_two hS_tot
  obtain ⟨cQ, dQ, hcQ⟩ := Cslib.polynomiallyBounded_iff_le.mp hQ
  obtain ⟨cP, dP, hcP⟩ := Cslib.polynomiallyBounded_iff_le.mp hPp
  obtain ⟨cT, dT, hcT⟩ := Cslib.polynomiallyBounded_iff_le.mp hPt
  let Q' (m : ℕ) := (3 * c + 2) * (cQ * (K * m + 1) ^ dQ)
  let P_prov' (m : ℕ) := cP * (cS * (m + 1) ^ dS + m + 1) ^ dP
  let P_tot' (m : ℕ) := cT * (cS * (m + 1) ^ dS + 1) ^ dT
  refine ⟨V, reply, vTime, Q', pTime, P_prov', P_tot', hV, by dsimp only [Q']; fun_prop,
    fun w => ?_, by dsimp only [P_prov']; fun_prop,
    fun _ _ _ => by dsimp only [P_prov']; gcongr, by dsimp only [P_tot']; fun_prop, hPc,
    fun x => ?_, fun w out hout => ?_, hcomp, hsound⟩
  · have hlin :
        w.length + 3 * (c * D w.length) + 2 ≤ (3 * c + 2) * (w.length + D w.length + 1) := by
      nlinarith
    have hq : Q (S_tot w.length).log2 ≤ cQ * (K * (w.length + 2).log2 + 1) ^ dQ :=
      (hcQ _).trans
        (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by have := hK w.length; omega) dQ))
    calc vTime w
        ≤ (w.length + 3 * (c * D w.length) + 2) * Q (S_tot w.length).log2 := hvT w
      _ ≤ (3 * c + 2) * (w.length + D w.length + 1) * (cQ * (K * (w.length + 2).log2 + 1) ^ dQ) :=
          Nat.mul_le_mul hlin hq
      _ = (w.length + D w.length + 1) * Q' (w.length + 2).log2 := by dsimp only [Q']; ring
  · have hlen : S x.1.length + 3 * (c * D x.1.length) + 1 +
        (Interaction.encReplyInput encBits x).length ≤
        cS * (x.1.length + (Interaction.encReplyInput encBits x).length + 1) ^ dS +
          (x.1.length + (Interaction.encReplyInput encBits x).length) := by
      have h1 := (hcS x.1.length).trans
        (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left
          (Nat.add_le_add_right
            (Nat.le_add_right x.1.length (Interaction.encReplyInput encBits x).length) 1) dS))
      dsimp only [S_tot] at h1
      omega
    exact (hpT x).trans ((hmPp hlen).trans (hcP _))
  · obtain ⟨h1, h2⟩ := htot w out hout
    have hS_bd := hcS w.length
    dsimp only [S_tot] at hS_bd
    exact ⟨h1, h2.trans ((hcT _).trans
      (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (by omega) dT)))⟩

/-- **Time-bounded private-coin GKR interactive proof for `LogspaceUniformNC i`**: every language in
`LogspaceUniformNC i` admits a private-coin doubly-efficient interactive proof with near-linear
verifier time `(w.length + 1) * Q (w.length + 2).log2`, deterministic polynomial-time honest
prover, completeness `1`, and soundness error `≤ 1 / 3`. -/
theorem exists_doublyEfficientGKR_of_mem_LogspaceUniformNC {i : ℕ} {lang : Language Bool}
    (hlang : lang ∈ Boolean.LogspaceUniformNC i) :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + 1) * Q (w.length + 2).log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInO (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        (∑ k : Fin out.2.length, pTime (w, out.2.take k.val, (out.2[k.val]).1)) ≤
          P_tot w.length) ∧
      (∀ w ∈ lang, acceptProb (V w) (Complexity.Prover.ofHistoryFun (reply w)) = 1) ∧
      (∀ w ∉ lang, ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  have hpt : ComputableInPolyTime (fun n => (Nat.log 2 n + 1) ^ i) encNat encNat := by
    simpa only [one_mul] using computableInPolyTime_ncDepth 1 i
  have hsp : ComputableInSpace (fun n => (Nat.log 2 n + 1) ^ i) encNat encNat
      (fun n => (encNat n).length) := by
    simpa only [one_mul] using computableInSpace_ncDepth 1 i
  obtain ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, hV, hQ, hvT, hPp, hmPp, hPt, hPc, hpT, htot,
      hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass hpt hsp hlang
  let Q' (m : ℕ) := ((m + 1) ^ i + 1) * Q m
  refine ⟨V, reply, vTime, Q', pTime, P_prov, P_tot, hV, by dsimp only [Q']; fun_prop, fun w => ?_,
    hPp, hmPp, hPt, hPc, hpT, htot, hcomp, hsound⟩
  have hlog : Nat.log 2 w.length ≤ (w.length + 2).log2 := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (by omega)
  have hpow : (Nat.log 2 w.length + 1) ^ i ≤ ((w.length + 2).log2 + 1) ^ i :=
    Nat.pow_le_pow_left (by omega) i
  have hmul : w.length + (Nat.log 2 w.length + 1) ^ i + 1 ≤
      (w.length + 1) * (((w.length + 2).log2 + 1) ^ i + 1) := by
    set k := ((w.length + 2).log2 + 1) ^ i
    calc w.length + (Nat.log 2 w.length + 1) ^ i + 1
        ≤ w.length + k + 1 := by omega
      _ ≤ w.length * (k + 1) + (k + 1) := by nlinarith
      _ = (w.length + 1) * (k + 1) := by ring
  calc vTime w
      ≤ (w.length + (Nat.log 2 w.length + 1) ^ i + 1) * Q (w.length + 2).log2 := hvT w
    _ ≤ (w.length + 1) * (((w.length + 2).log2 + 1) ^ i + 1) * Q (w.length + 2).log2 :=
        Nat.mul_le_mul_right _ hmul
    _ = (w.length + 1) * Q' (w.length + 2).log2 := by dsimp only [Q']; ring

/-- **Time-bounded private-coin GKR interactive proof for `LogspaceUniformNCAll`**: every language
in logspace-uniform `NC` admits a private-coin doubly-efficient interactive proof with near-linear
verifier time `(w.length + 1) * Q (w.length + 2).log2`, deterministic polynomial-time honest
prover, completeness `1`, and soundness error `≤ 1 / 3`. -/
theorem exists_doublyEfficientGKR_of_mem_LogspaceUniformNCAll {lang : Language Bool}
    (hlang : lang ∈ Boolean.LogspaceUniformNCAll) :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + 1) * Q (w.length + 2).log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInO (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        (∑ k : Fin out.2.length, pTime (w, out.2.take k.val, (out.2[k.val]).1)) ≤
          P_tot w.length) ∧
      (∀ w ∈ lang, acceptProb (V w) (Complexity.Prover.ofHistoryFun (reply w)) = 1) ∧
      (∀ w ∉ lang, ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  obtain ⟨_, hi⟩ := Boolean.mem_LogspaceUniformNCAll.mp hlang
  exact exists_doublyEfficientGKR_of_mem_LogspaceUniformNC hi

end Cslib.Interactive.GKR
