/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.CoreProver
public import CslibFrontier.Computability.Interactive.GKR.DelegatedMessages
public import CslibFrontier.Computability.Interactive.GKR.Verifier
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Doubly-efficient delegated GKR with internal AKS-verified prime selection

Assembles a self-contained doubly-efficient interactive proof for padded uniform `LayeredCircuit`
families with no external prime-modulus parameter, parameterized over an abstract `poly(S n)`-time
delegated line-equation checker (`DelegatedLineProver`):

1. **Internal prime selection**: in one opening query, the honest prover sends
   `honestPrime C n = Cslib.bertrandPrime (4 * layerCost (C n))` (computed in `poly(S n)` time via
   `unary_bertrandPrime`). The verifier checks `4 * layerCost (C n) ≤ p ≤ 8 * layerCost (C n)` and
   `p.Prime` via `Cslib.Complexity.primes_mem_P` (AKS) in `poly(log S n)` time, rejecting otherwise,
   and then runs `verifierWithLineCheck` on `prefixInput p ++ w.map Bool.toNat`.
2. **Computable multiplexed honest prover**: `primeHistoryProver` (`Prover.ofHistoryFun` over
   `primeHistoryReply`) dispatches delegated `LineEquation` requests via
   `LineEquation.decodeRequestWord Decoder.nat` (answering endorsement requests in `O(1)` and
   same-index subprotocol queries with `dl.answer`), while filtering delegated entries from the
   history for `coreHistoryReply`.
3. **Headline doubly-efficient theorem**: `exists_doublyEfficientGKR_of_paddedWiring` delivers
   verifier time `(w.length + (C w.length).depth + 1) * Q ((S w.length).log2)`, deterministic
   honest prover per-round `ComputableInO` time `P_prov (S w.length + |encReplyInput|)` and total
   transcript time `∑ k, pTime (w, out.2.take k, (out.2[k]).1) ≤ P_tot (S w.length)` on every
   supported execution, perfect completeness (`acceptProb = 1`), and soundness `≤ 1 / 3` against
   every unbounded randomized stateful `Complexity.Prover Unit`.

## Main definitions

* `Cslib.Interactive.GKR.DelegatedLineProver`: abstract amplified stateless delegated line-equation
  verifier paired with a `poly(S q.index, |request|)`-time deterministic honest responder.
* `Cslib.Interactive.GKR.honestPrime`: canonical Bertrand prime in `[4 * layerCost, 8 * layerCost]`.
* `Cslib.Interactive.GKR.primeOpenInst`: AKS-verified opening phase reading a valid prime modulus.
* `Cslib.Interactive.GKR.primeGKRVerifier`: self-contained GKR verifier with internal prime
  selection and optional `p`-dependent input prefix.
* `Cslib.Interactive.GKR.filterCoreHistory`, `Cslib.Interactive.GKR.multiplexedHistoryReply`,
  `Cslib.Interactive.GKR.primeHistoryReply`, `Cslib.Interactive.GKR.primeHistoryProver`:
  computable deterministic history-based honest prover.

## Main results

* `Cslib.Interactive.GKR.honestPrime_spec`: primality, `[4 * layerCost, 8 * layerCost]` bounds, and
  `minModulus` lower bound for `honestPrime`.
* `Cslib.Interactive.GKR.acceptProb_primeGKRVerifier_sound`: soundness error `≤ 1 / 3` against all
  unbounded stateful randomized `Complexity.Prover Unit`.
* `Cslib.Interactive.GKR.exists_time_primeGKRVerifier`: verifier oracle-machine runtime bound
  `(w.length + (C w.length).depth + 1) * Q ((S w.length).log2)`.
* `Cslib.Interactive.GKR.acceptProb_primeGKRVerifier_primeHistoryProver`: perfect completeness
  (`= 1`) of `primeHistoryProver`.
* `Cslib.Interactive.GKR.length_primeHistoryReply_le`: history-independent polynomial reply-length
  bound for `primeHistoryReply`.
* `Cslib.Interactive.GKR.exists_computableInO_primeHistoryReply`: native `ComputableInO` per-round
  time and space certificate for `primeHistoryReply`.
* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_paddedWiring`: end-to-end doubly-efficient
  GKR theorem combining verifier time, per-round and total deterministic prover time, perfect
  completeness, and soundness.
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### Abstract polynomial-time delegated line-equation checker -/

/-- An amplified stateless delegated line-equation verifier together with a deterministic honest
responder running in time and space polynomial in `S q.index` and the encoded request length. -/
structure DelegatedLineProver (C : ℕ → LayeredCircuit) (S : ℕ → ℕ) where
  /-- Amplified stateless oracle-PPT verifier checking a single `LineEquation ℕ`. -/
  verifier : LineEquation ℕ → FunctionOracleComp Unit Bool
  /-- Deterministic honest responder answering each subprotocol query for a `LineEquation ℕ`. -/
  answer : LineEquation ℕ → List Bool → List Bool
  /-- Unary-encoded reply-length cap for the delegated line subprotocol. -/
  limit : LineEquation ℕ → ℕ
  verifier_ppt : IsOraclePPTOn (encLineEquation ℕ encNat) encBool verifier
  limit_polyTime : ComputableInPolyTime limit (encLineEquation ℕ encNat) encUnary
  answer_length_le : ∀ q msg, (answer q msg).length ≤ limit q
  complete : ∀ q, q.Correct C →
    acceptProb (verifier q) (Complexity.Prover.stateless fun r => answer q r.2) = 1
  sound : ∀ q, ¬ q.Correct C → ∀ P : Complexity.Prover Unit,
    acceptProb (verifier q) P ≤ (100 * max 1 ((C q.index).depth) : ℝ≥0∞)⁻¹
  answer_time : ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
    ComputableInO (fun ⟨q, msg⟩ => answer q msg)
      (encProd (encLineEquation ℕ encNat) encBits) encBits
      (fun x => P (S x.1.index + (encProd (encLineEquation ℕ encNat) encBits x).length))
      (fun x => P (S x.1.index + (encProd (encLineEquation ℕ encNat) encBits x).length))

/-! ### Canonical Bertrand prime selection and AKS-verified opening phase -/

/-- Canonical prime modulus selected by the honest prover for circuit index `n`. -/
@[expose] def honestPrime (C : ℕ → LayeredCircuit) (n : ℕ) : ℕ :=
  Cslib.bertrandPrime (4 * layerCost (C n))

private theorem layerCost_pos (C : LayeredCircuit) : 0 < layerCost C := by
  unfold layerCost
  omega

/-- `honestPrime C n` is prime, lies in `(4 * layerCost (C n), 8 * layerCost (C n)]`, and
satisfies `minModulus (C n) ≤ honestPrime C n`. -/
theorem honestPrime_spec (C : ℕ → LayeredCircuit) (n : ℕ) :
    (honestPrime C n).Prime ∧ 4 * layerCost (C n) ≤ honestPrime C n ∧
      honestPrime C n ≤ 8 * layerCost (C n) ∧ minModulus (C n) ≤ honestPrime C n := by
  have hpos : 4 * layerCost (C n) ≠ 0 := by
    have := layerCost_pos (C n)
    omega
  obtain ⟨hp, hgt, hle⟩ := Cslib.bertrandPrime_spec hpos
  exact ⟨hp, hgt.le, by change Cslib.bertrandPrime _ ≤ _; omega,
    by unfold honestPrime minModulus; omega⟩

private theorem layerCost_le_of_sizeBound (C : LayeredCircuit) {S : ℕ}
    (hd : C.depth ≤ S) (hw : ∀ i ≤ C.depth, 2 ^ C.width i ≤ S) :
    layerCost C ≤ 1 + S + 5 * S * S := by
  unfold layerCost
  have hwd : C.width C.depth ≤ S := Nat.lt_two_pow_self.le.trans (hw C.depth le_rfl)
  have hsum : ((List.range C.depth).map fun i => 5 * C.width i).sum ≤ 5 * S * S := by
    have hle : ∀ x ∈ (List.range C.depth).map (fun i => 5 * C.width i), x ≤ 5 * S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hwi : C.width i ≤ S := Nat.lt_two_pow_self.le.trans (hw i (List.mem_range.mp hi).le)
      omega
    calc ((List.range C.depth).map fun i => 5 * C.width i).sum
        ≤ ((List.range C.depth).map fun i => 5 * C.width i).length * (5 * S) :=
          List.sum_le_length_nsmul _ _ hle
      _ = C.depth * (5 * S) := by simp
      _ ≤ S * (5 * S) := Nat.mul_le_mul_right _ hd
      _ = 5 * S * S := by ring
  omega

private theorem honestPrime_le_of_sizeBound (C : ℕ → LayeredCircuit) {n S : ℕ}
    (hd : (C n).depth ≤ S) (hw : ∀ i ≤ (C n).depth, 2 ^ (C n).width i ≤ S) :
    honestPrime C n ≤ 8 * (1 + S + 5 * S * S) :=
  (honestPrime_spec C n).2.2.1.trans (Nat.mul_le_mul_left 8 (layerCost_le_of_sizeBound (C n) hd hw))

private theorem length_encNat_le_succ (n : ℕ) : (encNat n).length ≤ n + 1 := by
  simpa only [encNat_apply, Nat.size_eq_bits_len] using (Nat.size_le_self n).trans (Nat.le_succ n)

/-- Opening phase of the prime-selecting GKR verifier: reads a candidate binary prime `p` of
bit-length at most `(8 * layerCost (C n)).size` from the prover, verifies `p.Prime` and
`4 * layerCost (C n) ≤ p ≤ 8 * layerCost (C n)`, and returns an empty-input instance with
modulus `p` if valid or `0` (causing immediate rejection) otherwise. -/
noncomputable def primeOpenInst (C : ℕ → LayeredCircuit) (n : ℕ) :
    FunctionOracleComp Unit (Instance ℕ) := do
  let B := 4 * layerCost (C n)
  let raw ← List.take (2 * B).size <$> ProbOracleComp.query ((), encNat n)
  let p := Decoder.nat.decode raw
  if decide p.Prime && decide (B ≤ p) && decide (p ≤ 2 * B) then
    pure ⟨n, p, [], [1]⟩
  else
    pure ⟨n, 0, [], [1]⟩

/-- Self-contained GKR verifier with internal AKS-verified prime selection and optional
`p`-dependent input prefix `prefixInput p ++ w.map Bool.toNat`. -/
noncomputable def primeGKRVerifier (C : ℕ → LayeredCircuit)
    (check : LineEquation ℕ → FunctionOracleComp Unit Bool)
    (prefixInput : ℕ → List ℕ) (w : List Bool) : FunctionOracleComp Unit Bool := do
  let inst ← primeOpenInst C w.length
  verifierWithLineCheck C check
    { inst with input := prefixInput inst.modulus ++ w.map Bool.toNat }

private theorem computableInPolyTime_decide_prime_binary :
    ComputableInPolyTime (fun p : ℕ => decide p.Prime) encNat encBool := by
  obtain ⟨f, hf, hiff⟩ := Cslib.Complexity.primes_mem_P
  have hEq : f = fun p : ℕ => decide p.Prime := funext fun p => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact (hiff p).symm
  exact hEq ▸ hf

private theorem isOraclePPTOn_primeOpenInst (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1) :
    IsOraclePPTOn encNat (encInstance ℕ encNat) (primeOpenInst C) := by
  have hlc : ComputableInPolyTime (fun n => layerCost (C n)) encNat encNat :=
    layerCost_pt_of_padded hd hw hpad
  have hB : ComputableInPolyTime (fun n => 4 * layerCost (C n)) encNat encNat :=
    ComputableInPolyTime.binary_mul' (.const 4) hlc
  have h2B : ComputableInPolyTime (fun n => 2 * (4 * layerCost (C n))) encNat encNat :=
    ComputableInPolyTime.binary_mul' (.const 2) hB
  have hsz : ComputableInPolyTime (fun n => (2 * (4 * layerCost (C n))).size) encNat encUnary :=
    ComputableInPolyTime.binary_size.comp h2B
  have hprime := computableInPolyTime_decide_prime_binary
  obtain ⟨_, _, hdecDeg⟩ := Decoder.nat.computable
  have hdec : ComputableInPolyTime Decoder.nat.decode encBits encNat := hdecDeg.computableInPolyTime
  realize_ppt [primeOpenInst]

private theorem primeOpenInst_support (C : ℕ → LayeredCircuit) (n : ℕ)
    {State : Type} (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (s : State) (z : Instance ℕ × State)
    (hz : z ∈ (ProbOracleComp.runWith oracle (primeOpenInst C n) s).support) :
    z.1.index = n ∧ z.1.input = [] ∧ z.1.claimedOutput = [1] ∧
      z.1.modulus ≤ 8 * layerCost (C n) ∧
      (z.1.modulus = 0 ∨
        (z.1.modulus.Prime ∧ 4 * layerCost (C n) ≤ z.1.modulus ∧
          z.1.modulus ≤ 8 * layerCost (C n))) := by
  simp only [primeOpenInst, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query] at hz
  supp_cases hz with ⟨⟨raw, s'⟩, ⟨⟨w, _⟩, _, hraw⟩, hz⟩
  split_ifs at hz with hcond
  · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    refine ⟨rfl, rfl, rfl, by dsimp only; omega,
      Or.inr ⟨hcond.1.1, hcond.1.2, by dsimp only; omega⟩⟩
  · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨rfl, rfl, rfl, Nat.zero_le _, Or.inl rfl⟩

/-- **Soundness of `primeGKRVerifier`**: if no prime `p ∈ [4 * layerCost, 8 * layerCost]` makes the
prefixed input evaluate to `[1]`, and `check` has soundness error `≤ (100 * max 1 depth)⁻¹` on
incorrect line equations, then every unbounded stateful randomized `Complexity.Prover Unit` is
accepted with probability at most `1 / 3`. -/
theorem acceptProb_primeGKRVerifier_sound (C : ℕ → LayeredCircuit)
    (check : LineEquation ℕ → FunctionOracleComp Unit Bool)
    (hcheck : ∀ q : LineEquation ℕ, ¬ q.Correct C → ∀ P : Complexity.Prover Unit,
      acceptProb (check q) P ≤ (100 * max 1 ((C q.index).depth) : ℝ≥0∞)⁻¹)
    (prefixInput : ℕ → List ℕ) (w : List Bool)
    (hfalse : ∀ p : ℕ, p.Prime → 4 * layerCost (C w.length) ≤ p → p ≤ 8 * layerCost (C w.length) →
      ¬ (⟨w.length, p, prefixInput p ++ w.map Bool.toNat, [1]⟩ : Instance ℕ).CorrectOutputFor C)
    (P : Complexity.Prover Unit) :
    acceptProb (primeGKRVerifier C check prefixInput w) P ≤ 1 / 3 := by
  rw [acceptProb, primeGKRVerifier, Complexity.Prover.run_bind, PMF.map_bind, PMF.bind_apply]
  refine Probability.PMF.tsum_mul_le_of_support _ fun ⟨inst, s'⟩ hsupp => ?_
  obtain ⟨hidx, _, hclaim, _, hmod⟩ :=
    primeOpenInst_support C w.length P.respond P.init (inst, s') hsupp
  dsimp only at hidx hclaim hmod
  rcases hmod with hzero | ⟨hp, hlo, hhi⟩
  · have hlt : inst.modulus < minModulus (C inst.index) := by
      have := layerCost_pos (C inst.index)
      unfold minModulus
      omega
    have hrej : verifierWithLineCheck C check
        { inst with input := prefixInput inst.modulus ++ w.map Bool.toNat } = pure false :=
      verifierWithLineCheck_of_lt_minModulus C check hlt
    simp [hrej]
  · let inst' : Instance ℕ :=
      { inst with input := prefixInput inst.modulus ++ w.map Bool.toNat }
    have hnot : ¬ inst'.CorrectOutputFor C := by
      have heq : inst' = ⟨w.length, inst.modulus, prefixInput inst.modulus ++ w.map Bool.toNat,
          [1]⟩ := by
        cases inst
        dsimp only at hidx hclaim
        subst hidx hclaim
        rfl
      rw [heq]
      exact hfalse inst.modulus hp hlo hhi
    let P' : Complexity.Prover Unit := { P with init := s' }
    have hsound : (PMF.map Prod.fst (ProbOracleComp.runWith P.respond
        (verifierWithLineCheck C check inst') s')) true ≤
        (layerCost (C inst'.index) : ℝ≥0∞) / inst'.modulus + 1 / 100 := by
      simpa only [acceptProb, P', Complexity.Prover.run_eq_runWith] using
        acceptProb_verifierWithLineCheck_sound C check hcheck inst' hp hnot P'
    have h14 : (layerCost (C inst'.index) : ℝ≥0∞) / inst'.modulus ≤ 1 / 4 := by
      have hm0 : (inst'.modulus : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by
        have := layerCost_pos (C w.length)
        change inst.modulus ≠ 0
        omega)
      rw [ENNReal.div_le_iff_le_mul (Or.inl hm0) (Or.inl (ENNReal.natCast_ne_top _))]
      have hmul : (4 : ℝ≥0∞) * layerCost (C inst'.index) ≤ inst'.modulus := by
        exact_mod_cast (show 4 * layerCost (C inst'.index) ≤ inst'.modulus by
          change 4 * layerCost (C inst.index) ≤ inst.modulus
          rw [hidx]
          exact hlo)
      calc (layerCost (C inst'.index) : ℝ≥0∞)
          = (1 / 4 : ℝ≥0∞) * (4 * layerCost (C inst'.index)) := by
            rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
        _ ≤ (1 / 4 : ℝ≥0∞) * inst'.modulus := by gcongr
    have hsum : (1 : ℝ≥0∞) / 4 + 1 / 100 ≤ 1 / 3 := by
      have h' := ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) / 4 + 1 / 100 ≤ 1 / 3)
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num)] at h'
      simpa using h'
    exact hsound.trans ((add_le_add h14 le_rfl).trans hsum)

/-- **Verifier time bound for `primeGKRVerifier`**: runs on a single halting probabilistic oracle
machine in `(w.length + (C w.length).depth + 1) * Q ((S w.length).log2)` steps. -/
theorem exists_time_primeGKRVerifier (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {check : LineEquation ℕ → FunctionOracleComp Unit Bool}
    (hc : IsOraclePPTOn (encLineEquation ℕ encNat) encBool check)
    {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList)
    (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n) :
    ∃ (time : List Bool → ℕ) (Q : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool time (primeGKRVerifier C check prefixInput) ∧
      Cslib.PolynomiallyBounded Q ∧
      ∀ w : List Bool,
        time w ≤ (w.length + (C w.length).depth + 1) * Q (S w.length).log2 :=
  exists_time_prefixedVerifier_of_padded C hd hw hpad hc hpref
    (isOraclePPTOn_primeOpenInst C hd hw hpad)
    (fun n State oracle s z hz =>
      let h := primeOpenInst_support C n oracle s z hz
      ⟨h.1, h.2.1, h.2.2.1⟩)
    S hn (fun n => hwidth n 0 (Nat.zero_le _))
    ⟨fun s => 8 * (1 + s + 5 * s * s), by fun_prop, fun n State oracle s z hz =>
      (primeOpenInst_support C n oracle s z hz).2.2.2.1.trans
        (Nat.mul_le_mul_left 8 (layerCost_le_of_sizeBound (C n) (hdepth n) (hwidth n)))⟩

/-! ### Computable multiplexed honest prover and perfect completeness -/

private theorem runWith_map_fst_eq_of_bisim {S₁ S₂ α : Type}
    (o₁ : Unit × List Bool → StateT S₁ PMF (List Bool))
    (o₂ : Unit × List Bool → StateT S₂ PMF (List Bool))
    (R : S₁ → S₂ → Prop)
    (hstep : ∀ m s₁ s₂, R s₁ s₂ →
      ∃ r s₁' s₂', o₁ ((), m) s₁ = PMF.pure (r, s₁') ∧
        o₂ ((), m) s₂ = PMF.pure (r, s₂') ∧ R s₁' s₂')
    (comp : FunctionOracleComp Unit α) {s₁ : S₁} {s₂ : S₂} (hR : R s₁ s₂) :
    (ProbOracleComp.runWith o₁ comp s₁).map Prod.fst =
      (ProbOracleComp.runWith o₂ comp s₂).map Prod.fst := by
  induction comp generalizing s₁ s₂ with
  | pure a =>
    simp [ProbOracleComp.runWith_pure]
  | liftBind q next ih =>
    rcases q with n | ⟨⟨⟩, m⟩
    · simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, PMF.map_bind, PMF.bind_map, Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun x => ih x hR)
    · obtain ⟨r, s₁', s₂', h1, h2, hR'⟩ := hstep m s₁ s₂ hR
      simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, h1, h2, PMF.pure_bind]
      exact ih r hR'

/-- Filter delegated `LineEquation` entries out of an interaction history, leaving only the core
GKR messages consumed by `coreHistoryReply`. -/
def filterCoreHistory (h : Interaction.History) : Interaction.History :=
  h.filter fun e => (LineEquation.decodeRequestWord Decoder.nat e.1).isNone

/-- History-based deterministic reply for `verifierWithLineCheck` with delegated line checks. -/
def multiplexedHistoryReply (C : ℕ → LayeredCircuit) (wiring : WiringQuery ℕ → Bool)
    {S : ℕ → ℕ} (dl : DelegatedLineProver C S) (inst : Instance ℕ)
    (h : Interaction.History) (msg : List Bool) : List Bool :=
  match LineEquation.decodeRequestWord Decoder.nat msg with
  | some (_, none) => [true]
  | some (q, some subMsg) => if q.index = inst.index then dl.answer q subMsg else []
  | none => coreHistoryReply C wiring inst (filterCoreHistory h) msg

/-- History-based deterministic reply for `primeGKRVerifier`: sends `encNat (honestPrime C |w|)` on
the empty history and delegates subsequent messages to `multiplexedHistoryReply` on `h.tail`. -/
def primeHistoryReply (C : ℕ → LayeredCircuit) (wiring : WiringQuery ℕ → Bool)
    {S : ℕ → ℕ} (dl : DelegatedLineProver C S) (prefixInput : ℕ → List ℕ)
    (w : List Bool) (h : Interaction.History) (msg : List Bool) : List Bool :=
  match h with
  | [] => encNat (honestPrime C w.length)
  | _ :: rest =>
    let p := honestPrime C w.length
    multiplexedHistoryReply C wiring dl
      ⟨w.length, p, prefixInput p ++ w.map Bool.toNat, [1]⟩ rest msg

/-- Explicit deterministic `Complexity.Prover.ofHistoryFun` honest prover for
`primeGKRVerifier`. -/
noncomputable abbrev primeHistoryProver (C : ℕ → LayeredCircuit) (wiring : WiringQuery ℕ → Bool)
    {S : ℕ → ℕ} (dl : DelegatedLineProver C S) (prefixInput : ℕ → List ℕ)
    (w : List Bool) : Complexity.Prover Unit :=
  Complexity.Prover.ofHistoryFun (primeHistoryReply C wiring dl prefixInput w)

private theorem acceptProb_verifierWithLineCheck_multiplexedHistoryProver
    (C : ℕ → LayeredCircuit) (wiring : WiringQuery ℕ → Bool) {S : ℕ → ℕ}
    (dl : DelegatedLineProver C S) (inst : Instance ℕ) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus) (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c) :
    acceptProb
      (verifierWithLineCheck C (LineEquation.withMessages encNat dl.verifier dl.limit) inst)
      (Complexity.Prover.ofHistoryFun (multiplexedHistoryReply C wiring dl inst)) = 1 := by
  let isCore (msg : List Bool) : Bool := (LineEquation.decodeRequestWord Decoder.nat msg).isNone
  let delReply (msg : List Bool) : List Bool :=
    match LineEquation.decodeRequestWord Decoder.nat msg with
    | some (_, none) => [true]
    | some (q, some subMsg) => if q.index = inst.index then dl.answer q subMsg else []
    | none => []
  have hreply : multiplexedHistoryReply C wiring dl inst = fun h msg =>
      if isCore msg then coreHistoryReply C wiring inst (h.filter fun e => isCore e.1) msg
      else delReply msg := by
    funext h msg
    have haux : ∀ x : Option (LineEquation ℕ × Option (List Bool)),
        (match x with
          | some (_, none) => [true]
          | some (q, some subMsg) => if q.index = inst.index then dl.answer q subMsg else []
          | none => coreHistoryReply C wiring inst (filterCoreHistory h) msg) =
        (if x.isNone then coreHistoryReply C wiring inst (filterCoreHistory h) msg
          else match x with
            | some (_, none) => [true]
            | some (q, some subMsg) => if q.index = inst.index then dl.answer q subMsg else []
            | none => []) := by
      rintro (_ | ⟨_, _ | _⟩) <;> rfl
    exact haux (LineEquation.decodeRequestWord Decoder.nat msg)
  rw [hreply]
  refine acceptProb_verifierWithLineCheck_coreHistoryProver_withCheck C wiring
    (LineEquation.withMessages encNat dl.verifier dl.limit) isCore delReply inst hp hmin hcorr hw
    (fun w hord => by
      have hnone : LineEquation.decodeRequestWord Decoder.nat w = none := by
        rcases hord with ⟨n, rfl⟩ | ⟨ns, rfl⟩ | rfl
        · exact LineEquation.decodeRequestWord_encNat Decoder.nat n
        · exact LineEquation.decodeRequestWord_encNatList Decoder.nat ns
        · exact LineEquation.decodeRequestWord_encNatList Decoder.nat []
      simp [isCore, hnone])
    fun q hidx hq State r hr s =>
      LineEquation.runWith_withMessages_of_respond encNat C dl.verifier dl.answer dl.limit
        dl.answer_length_le dl.complete r q hq
        (fun s' => by
          have h1 := hr (LineEquation.requestWord encNat q none) s'
            (by simp [isCore, LineEquation.decodeRequestWord_requestWord])
          simpa [delReply, LineEquation.decodeRequestWord_requestWord] using h1)
        (fun m s' => by
          have h1 := hr (LineEquation.requestWord encNat q (some m)) s'
            (by simp [isCore, LineEquation.decodeRequestWord_requestWord])
          simpa [delReply, LineEquation.decodeRequestWord_requestWord, hidx] using h1) s

/-- **Perfect completeness of `primeHistoryProver`**: on every Boolean input `w` whose circuit
instance with modulus `honestPrime C w.length` evaluates to `[1]`, `primeHistoryProver` is accepted
with probability `1`. -/
theorem acceptProb_primeGKRVerifier_primeHistoryProver
    (C : ℕ → LayeredCircuit) (wiring : WiringQuery ℕ → Bool) {S : ℕ → ℕ}
    (dl : DelegatedLineProver C S) (prefixInput : ℕ → List ℕ) (w : List Bool)
    (hcorr : (⟨w.length, honestPrime C w.length,
        prefixInput (honestPrime C w.length) ++ w.map Bool.toNat,
        [1]⟩ : Instance ℕ).CorrectOutputFor C)
    (hw : ∀ g r, r < (C w.length).depth →
      ∀ (a : Fin ((C w.length).width (r + 1)) → Bool) (b c : Fin ((C w.length).width r) → Bool),
        wiring ⟨w.length, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C w.length).isWiring g r a b c) :
    acceptProb
      (primeGKRVerifier C (LineEquation.withMessages encNat dl.verifier dl.limit) prefixInput w)
      (primeHistoryProver C wiring dl prefixInput w) = 1 := by
  set p := honestPrime C w.length
  obtain ⟨hp, hlo, hhi, hmin⟩ := honestPrime_spec C w.length
  have hlen : (encNat p).length ≤ (2 * (4 * layerCost (C w.length))).size := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (by omega)
  have hopen : ProbOracleComp.runWith (primeHistoryProver C wiring dl prefixInput w).respond
      (primeOpenInst C w.length) [] =
      PMF.pure (⟨w.length, p, [], [1]⟩, [(encNat w.length, encNat p)]) := by
    simp only [primeOpenInst, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, primeHistoryProver, Complexity.Prover.ofHistoryFun,
      primeHistoryReply, PMF.pure_map, Prod.map, id_eq, PMF.pure_bind, List.nil_append]
    change ProbOracleComp.runWith _ (if (decide (Nat.Prime (Decoder.nat.decode
      (List.take (2 * (4 * layerCost (C w.length))).size (encNat p)))) &&
        decide (4 * layerCost (C w.length) ≤ Decoder.nat.decode
          (List.take (2 * (4 * layerCost (C w.length))).size (encNat p))) &&
        decide (Decoder.nat.decode (List.take (2 * (4 * layerCost (C w.length))).size (encNat p)) ≤
          2 * (4 * layerCost (C w.length)))) = true
      then pure (⟨w.length, Decoder.nat.decode
        (List.take (2 * (4 * layerCost (C w.length))).size (encNat p)), [], [1]⟩ : Instance ℕ)
      else pure (⟨w.length, 0, [], [1]⟩ : Instance ℕ)) [(encNat w.length, encNat p)] = _
    rw [List.take_of_length_le hlen, Decoder.nat.decode_enc]
    have hhi' : p ≤ 2 * (4 * layerCost (C w.length)) := by omega
    simp [hp, hlo, hhi', ProbOracleComp.runWith_pure, p]
  let inst : Instance ℕ := ⟨w.length, p, prefixInput p ++ w.map Bool.toNat, [1]⟩
  have hbisim := congrArg (fun μ : PMF Bool => μ true) <|
    runWith_map_fst_eq_of_bisim
      (primeHistoryProver C wiring dl prefixInput w).respond
      (Complexity.Prover.ofHistoryFun (multiplexedHistoryReply C wiring dl inst)).respond
      (fun h₁ h₂ => h₁ = (encNat w.length, encNat p) :: h₂)
      (fun m h₁ h₂ hEq => by
        subst hEq
        refine ⟨multiplexedHistoryReply C wiring dl inst h₂ m,
          (encNat w.length, encNat p) ::
            (h₂ ++ [(m, multiplexedHistoryReply C wiring dl inst h₂ m)]),
          h₂ ++ [(m, multiplexedHistoryReply C wiring dl inst h₂ m)],
          by simp [primeHistoryProver, Complexity.Prover.ofHistoryFun, primeHistoryReply, inst, p],
          by simp [Complexity.Prover.ofHistoryFun], rfl⟩)
      (s₁ := [(encNat w.length, encNat p)]) (s₂ := ([] : Interaction.History))
      (verifierWithLineCheck C (LineEquation.withMessages encNat dl.verifier dl.limit) inst)
      rfl
  rw [acceptProb, primeGKRVerifier, Complexity.Prover.run_bind, Complexity.Prover.run_eq_runWith]
  change ((ProbOracleComp.runWith (primeHistoryProver C wiring dl prefixInput w).respond
    (primeOpenInst C w.length) []).bind _).map Prod.fst true = 1
  rw [hopen, PMF.pure_bind]
  exact hbisim.trans (acceptProb_verifierWithLineCheck_multiplexedHistoryProver C wiring dl inst
    hp hmin hcorr hw)

/-! ### Native `ComputableInO` runtime certificates (per-round and total execution) -/

private theorem exists_mono_poly_of_pb (P : ℕ → ℕ) (hP : Cslib.PolynomiallyBounded P) :
    ∃ Q : ℕ → ℕ, Cslib.PolynomiallyBounded Q ∧ Monotone Q ∧ ∀ n, P n ≤ Q n := by
  obtain ⟨c, d, hcd⟩ := (PolyBounded.of_polynomiallyBounded id hP).exists_le
  exact ⟨fun n => c * (n + 1) ^ d, by fun_prop,
    fun a b hab => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) d),
    fun n => hcd n⟩

private theorem computableInPolyTime_length_bits :
    ComputableInPolyTime (List.length : List Bool → ℕ) encBits encNat :=
  ComputableInO.lengthNat.computableInPolyTime PolyBounded.self PolyBounded.self

private theorem computableInPolyTime_map_boolToNat :
    ComputableInPolyTime (fun w : List Bool => w.map Bool.toNat) encBits encNatList :=
  (Universal.computableInO_map_eBit.of_enc_eq fun w => by
    induction w with
    | nil => rfl
    | cons b ws ih =>
      cases b <;> (simp only [List.map_cons, encNatList, encList_cons, ih]; congr 1)
  ).computableInPolyTime PolyBounded.self PolyBounded.self

private theorem computableInPolyTime_filterCoreHistory :
    ComputableInPolyTime filterCoreHistory
      (encList (encProd encBits encBits)) (encList (encProd encBits encBits)) := by
  have hdec := (LineEquation.computableInPolyTime_decodeRequestWord Decoder.nat).comp
    (ComputableInPolyTime.fst encBits encBits)
  exact ComputableInPolyTime.filter (ComputableInPolyTime.optionIsNone hdec)

private theorem exists_computableInO_honestPrime (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInO (honestPrime C) encNat encNat
        (fun n => P (layerCost (C n) + (encNat n).length))
        (fun n => P (layerCost (C n) + (encNat n).length)) := by
  have hlc_pt := layerCost_pt_of_padded hd hw hpad
  have hB_pt : ComputableInPolyTime (fun n => 4 * layerCost (C n)) encNat encNat := by
    polytime
  have hber_pt : ComputableInPolyTime Cslib.bertrandPrime encUnary encNat := by
    polytime
  obtain ⟨dB, _, hBDeg⟩ := hB_pt.exists_degree
  obtain ⟨dP, _, hPDeg⟩ := hber_pt.exists_degree
  have h2 := hPDeg.inO.comp (ComputableInO.natToUnary.comp hBDeg.inO)
  let sz (n : ℕ) : ℕ := layerCost (C n) + (encNat n).length
  let B (n : ℕ) : ℕ :=
    ((encNat n).length + 1) ^ dB + 4 * layerCost (C n) + (4 * layerCost (C n) + 1) ^ dP
  have hpb : PolyBounded sz B := by
    have hlc : PolyBounded sz (fun n => layerCost (C n)) :=
      PolyBounded.self.mono fun _ => Nat.le_add_right _ _
    have hln : PolyBounded sz (fun n => (encNat n).length) :=
      PolyBounded.self.mono fun _ => Nat.le_add_left _ _
    dsimp only [B]
    growth_poly [hlc, hln]
  obtain ⟨P, hP, hle⟩ := hpb
  obtain ⟨P', hP', hmP', hP'le⟩ := exists_mono_poly_of_pb P hP
  refine ⟨P', hP', hmP', h2.mono_le (fun n => ?_) (fun n => ?_)⟩
  all_goals
    have hlen : (encUnary (4 * layerCost (C n))).length = 4 * layerCost (C n) := by
      simp [encUnary_apply]
    dsimp only [Function.comp_apply]
    rw [hlen]
    exact (hle n).trans (hP'le _)

private theorem replyInput_decodeMsg_polyTime :
    ComputableInPolyTime
      (fun x : List Bool × (Interaction.History × List Bool) =>
        LineEquation.decodeRequestWord Decoder.nat x.2.2)
      (Interaction.encReplyInput encBits) (LineEquation.encDecodedRequest ℕ encNat) := by
  have _ := LineEquation.computableInPolyTime_decodeRequestWord Decoder.nat
  polytime

private theorem replyInput_len_polyTime :
    ComputableInPolyTime
      (fun x : List Bool × (Interaction.History × List Bool) => x.1.length)
      (Interaction.encReplyInput encBits) encNat := by
  have _ := computableInPolyTime_length_bits
  polytime

private def delegatedNormReq (x : List Bool × (Interaction.History × List Bool)) :
    LineEquation ℕ × List Bool :=
  (LineEquation.decodeRequestWord Decoder.nat x.2.2).elim
    (⟨x.1.length, 0, 0, [], [], [], 0, 0, 0⟩, [])
    fun p => p.2.elim (⟨x.1.length, 0, 0, [], [], [], 0, 0, 0⟩, [])
      fun subMsg => ({ p.1 with index := x.1.length }, subMsg)

private theorem delegatedNormReq_polyTime :
    ComputableInPolyTime delegatedNormReq (Interaction.encReplyInput encBits)
      (encProd (encLineEquation ℕ encNat) encBits) := by
  let encIn := Interaction.encReplyInput encBits
  let encReq := encProd (encLineEquation ℕ encNat) encBits
  have hdec := replyInput_decodeMsg_polyTime
  have hlen := replyInput_len_polyTime
  have hdef : ComputableInPolyTime (fun x : List Bool × (Interaction.History × List Bool) =>
      (⟨x.1.length, 0, 0, [], [], [], 0, 0, 0⟩, ([] : List Bool))) encIn encReq := by
    polytime
  let encP := encProd encIn (LineEquation.encRequestPayload ℕ encNat)
  have hp1 := ComputableInPolyTime.fst encIn (LineEquation.encRequestPayload ℕ encNat)
  have hp2 := ComputableInPolyTime.snd encIn (LineEquation.encRequestPayload ℕ encNat)
  have hq' : ComputableInPolyTime (fun p : (List Bool × (Interaction.History × List Bool)) ×
        (LineEquation ℕ × Option (List Bool)) => { p.2.1 with index := p.1.1.length })
      encP (encLineEquation ℕ encNat) := by
    have hq := (ComputableInPolyTime.fst (encLineEquation ℕ encNat)
      (encSilentOption encBits)).comp hp2
    have hidx := hlen.comp hp1
    polytime
  have hsome : ComputableInPolyTime
      (fun p : (List Bool × (Interaction.History × List Bool)) ×
          (LineEquation ℕ × Option (List Bool)) =>
        p.2.2.elim (⟨p.1.1.length, 0, 0, [], [], [], 0, 0, 0⟩, ([] : List Bool))
          fun subMsg => ({ p.2.1 with index := p.1.1.length }, subMsg)) encP encReq :=
    ComputableInPolyTime.optionElimWithInput
      ((ComputableInPolyTime.snd (encLineEquation ℕ encNat) (encSilentOption encBits)).comp hp2)
      (hdef.comp hp1)
      ((hq'.comp (ComputableInPolyTime.fst encP encBits)).prod
        (ComputableInPolyTime.snd encP encBits))
  exact ComputableInPolyTime.optionElimWithInput hdec hdef hsome

private theorem delegatedFlags_polyTime :
    let encIn := Interaction.encReplyInput encBits
    ComputableInPolyTime (fun x : List Bool × (Interaction.History × List Bool) =>
        (LineEquation.decodeRequestWord Decoder.nat x.2.2).elim false
          fun p => p.2.isNone) encIn encBool ∧
    ComputableInPolyTime (fun x : List Bool × (Interaction.History × List Bool) =>
        (LineEquation.decodeRequestWord Decoder.nat x.2.2).elim false
          fun p => p.2.elim false fun _ => decide (p.1.index = x.1.length)) encIn encBool := by
  intro encIn
  have hdec := replyInput_decodeMsg_polyTime
  have hlen := replyInput_len_polyTime
  let encP := encProd encIn (LineEquation.encRequestPayload ℕ encNat)
  have hp1 := ComputableInPolyTime.fst encIn (LineEquation.encRequestPayload ℕ encNat)
  have hp2 := ComputableInPolyTime.snd encIn (LineEquation.encRequestPayload ℕ encNat)
  have ho := (ComputableInPolyTime.snd (encLineEquation ℕ encNat)
    (encSilentOption encBits)).comp hp2
  have heq : ComputableInPolyTime
      (fun p : (List Bool × (Interaction.History × List Bool)) ×
          (LineEquation ℕ × Option (List Bool)) => decide (p.2.1.index = p.1.1.length))
      encP encBool := by
    have hq := (ComputableInPolyTime.fst (encLineEquation ℕ encNat)
      (encSilentOption encBits)).comp hp2
    have hidx := hlen.comp hp1
    polytime
  refine ⟨ComputableInPolyTime.optionElimWithInput hdec (.const false)
      (ComputableInPolyTime.optionIsNone ho),
    ComputableInPolyTime.optionElimWithInput hdec (.const false)
      (ComputableInPolyTime.optionElimWithInput ho (.const false)
        (heq.comp (ComputableInPolyTime.fst encP encBits)))⟩

private theorem exists_computableInO_delegatedBranch {C : ℕ → LayeredCircuit} {S : ℕ → ℕ}
    (dl : DelegatedLineProver C S) :
    let encIn := Interaction.encReplyInput encBits
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInO
        (fun x : List Bool × (Interaction.History × List Bool) =>
          match LineEquation.decodeRequestWord Decoder.nat x.2.2 with
          | some (_, none) => [true]
          | some (q, some subMsg) => if q.index = x.1.length then dl.answer q subMsg else []
          | none => [])
        encIn encBits
        (fun x => P (S x.1.length + (encIn x).length))
        (fun x => P (S x.1.length + (encIn x).length)) := by
  intro encIn
  have hnorm_idx (x : List Bool × (Interaction.History × List Bool)) :
      (delegatedNormReq x).1.index = x.1.length := by
    dsimp only [delegatedNormReq]
    cases LineEquation.decodeRequestWord Decoder.nat x.2.2 with
    | none => rfl
    | some p =>
      rcases p with ⟨q, o⟩
      cases o <;> rfl
  obtain ⟨Pd, hPd, hmPd, hans⟩ := dl.answer_time
  obtain ⟨dn, _, hndeg⟩ := delegatedNormReq_polyTime.exists_degree
  obtain ⟨cn, dnl, hnl⟩ := delegatedNormReq_polyTime.polyBounded_length.exists_le
  obtain ⟨hisEnd, hisSub⟩ := delegatedFlags_polyTime
  obtain ⟨de, _, hedeg⟩ := hisEnd.exists_degree
  obtain ⟨ds, _, hsdeg⟩ := hisSub.exists_degree
  have hbr' := (hedeg.inO.ite (ComputableInO.const [true])
    (hsdeg.inO.ite (hans.comp hndeg.inO) (ComputableInO.const []))).of_enc_eq (encC := encBits)
    (g := fun x : List Bool × (Interaction.History × List Bool) =>
      match LineEquation.decodeRequestWord Decoder.nat x.2.2 with
      | some (_, none) => [true]
      | some (q, some subMsg) => if q.index = x.1.length then dl.answer q subMsg else []
      | none => []) fun x => congrArg encBits (by
    cases h : LineEquation.decodeRequestWord Decoder.nat x.2.2 with
    | none => simp [Option.elim_none]
    | some p =>
      rcases p with ⟨q, o⟩
      cases o with
      | none => simp [Option.elim_some, Option.isNone_none]
      | some subMsg =>
        by_cases hi : q.index = x.1.length
        · simp only [delegatedNormReq, h, hi, decide_true, Option.elim_some, Option.isNone_some,
            Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
          cases q
          simp only at hi
          subst hi
          rfl
        · simp [hi, Option.elim_some, Option.isNone_some])
  obtain ⟨cP, dP, hPle⟩ := (PolyBounded.of_polynomiallyBounded id hPd).exists_le
  let sz (x : List Bool × (Interaction.History × List Bool)) := S x.1.length + (encIn x).length
  let B (x : List Bool × (Interaction.History × List Bool)) :=
    ((encIn x).length + 1) ^ de + ((encIn x).length + 1) ^ ds + ((encIn x).length + 1) ^ dn +
      (encIn x).length + cP * (S x.1.length + cn * ((encIn x).length + 1) ^ dnl + 1) ^ dP + 4
  obtain ⟨P0, hP0, hP0le⟩ : PolyBounded sz B := by
    have hS : PolyBounded sz (fun x => S x.1.length) :=
      PolyBounded.self.mono fun _ => Nat.le_add_right _ _
    have hL : PolyBounded sz (fun x => (encIn x).length) :=
      PolyBounded.self.mono fun _ => Nat.le_add_left _ _
    dsimp only [B]
    growth_poly [hS, hL]
  obtain ⟨P', hP', hmP', hP'le⟩ := exists_mono_poly_of_pb P0 hP0
  refine ⟨P', hP', hmP', hbr'.mono_le (fun x => ?_) (fun x => ?_)⟩
  all_goals
    have h2 : Pd (S (delegatedNormReq x).1.index +
        (encProd (encLineEquation ℕ encNat) encBits (delegatedNormReq x)).length) ≤
        cP * (S x.1.length + cn * ((encIn x).length + 1) ^ dnl + 1) ^ dP := by
      rw [hnorm_idx x]
      exact (hmPd (Nat.add_le_add_left (hnl x) _)).trans (hPle _)
    have h3 : B x ≤ P' (sz x) := (hP0le x).trans (hP'le _)
    dsimp only [Function.comp_apply, id, encIn, B, sz] at h2 h3 ⊢
    split_ifs <;> omega

private theorem coreBranchArg_polyTime {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList) :
    ComputableInPolyTime
      (fun u : (List Bool × (Interaction.History × List Bool)) × ℕ =>
        (⟨u.1.1.length, u.2, prefixInput u.2 ++ u.1.1.map Bool.toNat, [1]⟩,
          (filterCoreHistory u.1.2.1.tail, u.1.2.2)))
      (encProd (Interaction.encReplyInput encBits) encNat)
      (Interaction.encReplyInput (encInstance ℕ encNat)) := by
  let encIn := Interaction.encReplyInput encBits
  have hu1 := ComputableInPolyTime.fst encIn encNat
  have hp := ComputableInPolyTime.snd encIn encNat
  have hw0 := (ComputableInPolyTime.fst _ _).comp hu1
  have hh := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hu1)
  have hm := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hu1)
  have hidx := computableInPolyTime_length_bits.comp hw0
  have hinp : ComputableInPolyTime
      (fun u : (List Bool × (Interaction.History × List Bool)) × ℕ =>
        prefixInput u.2 ++ u.1.1.map Bool.toNat)
      (encProd encIn encNat) encNatList := by
    have h1 := hpref.comp hp
    have h2 := computableInPolyTime_map_boolToNat.comp hw0
    polytime
  have hinst : ComputableInPolyTime
      (fun u : (List Bool × (Interaction.History × List Bool)) × ℕ =>
        (⟨u.1.1.length, u.2, prefixInput u.2 ++ u.1.1.map Bool.toNat, [1]⟩ : Instance ℕ))
      (encProd encIn encNat) (encInstance ℕ encNat) := by
    polytime
  have hflt := computableInPolyTime_filterCoreHistory.comp
    ((ComputableInPolyTime.tail (encA := encProd encBits encBits)).comp hh)
  exact hinst.prod (hflt.prod hm)

private theorem length_encNat_fst_le_encReplyInput
    (x : List Bool × (Interaction.History × List Bool)) :
    (encNat x.1.length).length ≤ (Interaction.encReplyInput encBits x).length := by
  have h1 : (encNat x.1.length).length ≤ x.1.length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_self _
  have h2 : x.1.length ≤ (Interaction.encReplyInput encBits x).length := by
    dsimp only [Interaction.encReplyInput]
    enc_len
  omega

private theorem exists_computableInO_coreBranch (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool)
    {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList)
    (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n) :
    let encIn := Interaction.encReplyInput encBits
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInO
        (fun x : List Bool × (Interaction.History × List Bool) =>
          let p := honestPrime C x.1.length
          coreHistoryReply C wiring ⟨x.1.length, p, prefixInput p ++ x.1.map Bool.toNat, [1]⟩
            (filterCoreHistory x.2.1.tail) x.2.2)
        encIn encBits
        (fun x => P (S x.1.length + (encIn x).length))
        (fun x => P (S x.1.length + (encIn x).length)) := by
  intro encIn
  obtain ⟨Pc, hPc, hmPc, hcore⟩ :=
    exists_computableInO_coreHistoryReply_of_paddedWiring C hd hw hlookup
  obtain ⟨Pp, hPp, hmPp, hprime⟩ := exists_computableInO_honestPrime C hd hw hpad
  have hbp := coreBranchArg_polyTime hpref
  obtain ⟨db, _, hbdeg⟩ := hbp.exists_degree
  obtain ⟨cb, dbl, hbl⟩ := hbp.polyBounded_length.exists_le
  let encHist := encList (encProd encBits encBits)
  have hprimeX := hprime.comp
    (ComputableInO.lengthNat.comp_linear (ComputableInO.fst encBits (encProd encHist encBits)))
  have hcomp := hcore.comp (hbdeg.inO.comp ((ComputableInO.id' (encMid := encIn)).prod hprimeX))
  obtain ⟨cP, dP, hPle⟩ := (PolyBounded.of_polynomiallyBounded id hPp).exists_le
  obtain ⟨cC, dC, hCle⟩ := (PolyBounded.of_polynomiallyBounded id hPc).exists_le
  let sz (x : List Bool × (Interaction.History × List Bool)) := S x.1.length + (encIn x).length
  let M (x : List Bool × (Interaction.History × List Bool)) :=
    2 * (encIn x).length + 1 + 8 * (1 + S x.1.length + 5 * S x.1.length * S x.1.length) + 1
  let B (x : List Bool × (Interaction.History × List Bool)) :=
    2 * (encIn x).length +
      cP * (1 + S x.1.length + 5 * S x.1.length * S x.1.length + (encIn x).length + 1) ^ dP +
      (M x + 1) ^ db + M x + cC * (2 * S x.1.length + cb * (M x + 1) ^ dbl + 1) ^ dC + 8
  obtain ⟨P0, hP0, hP0le⟩ : PolyBounded sz B := by
    dsimp only [B, M]
    growth_poly [PolyBounded.self.mono (fun x : List Bool × (Interaction.History × List Bool) =>
      Nat.le_add_right (S x.1.length) (encIn x).length),
      PolyBounded.self.mono (fun x : List Bool × (Interaction.History × List Bool) =>
      Nat.le_add_left (encIn x).length (S x.1.length))]
  obtain ⟨P', hP', hmP', hP'le⟩ := exists_mono_poly_of_pb P0 hP0
  refine ⟨P', hP', hmP', hcomp.mono_le (fun x => ?_) (fun x => ?_)⟩
  all_goals
    have hlc := layerCost_le_of_sizeBound (C x.1.length) (hdepth x.1.length) (hwidth x.1.length)
    have hp_le := honestPrime_le_of_sizeBound C (hdepth x.1.length) (hwidth x.1.length)
    have hplen := length_encNat_le_succ (honestPrime C x.1.length)
    have hwx : (encNat x.1.length).length ≤ (encIn x).length :=
      length_encNat_fst_le_encReplyInput x
    have hpair : (encProd encIn encNat (x, honestPrime C x.1.length)).length ≤ M x := by
      dsimp only [M]
      enc_len
    have hblx := (hbl (x, honestPrime C x.1.length)).trans
      (Nat.mul_le_mul_left cb (Nat.pow_le_pow_left (Nat.add_le_add_right hpair 1) dbl))
    have hsb := LayeredCircuit.sizeBound_le (C x.1.length) (hdepth x.1.length) (hwidth x.1.length)
    have hxn := hn x.1.length
    have hp1 := (hmPp (show layerCost (C x.1.length) + (encNat x.1.length).length ≤
      1 + S x.1.length + 5 * S x.1.length * S x.1.length + (encIn x).length by omega)).trans
      (hPle _)
    have hp2 := (hmPc ((Nat.add_le_add (Nat.add_le_add hxn hsb) hblx).trans
      (by omega : S x.1.length + S x.1.length + cb * (M x + 1) ^ dbl ≤
        2 * S x.1.length + cb * (M x + 1) ^ dbl))).trans (hCle _)
    have hpair_pow : ((encProd encIn encNat (x, honestPrime C x.1.length)).length + 1) ^ db ≤
        (M x + 1) ^ db := Nat.pow_le_pow_left (by omega) db
    have h3 : B x ≤ P' (sz x) := (hP0le x).trans (hP'le _)
    dsimp only [Function.comp_apply, id, encIn, encHist, Interaction.encReplyInput, B, sz]
      at hp1 hp2 h3 hpair hpair_pow ⊢
    omega

/-- **Native per-round `ComputableInO` runtime certificate for `primeHistoryReply`**: computes every
message of the self-contained doubly-efficient GKR honest prover in time and space polynomial in
`S w.length + (Interaction.encReplyInput encBits x).length`. -/
theorem exists_computableInO_primeHistoryReply (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool)
    {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList)
    (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n)
    (dl : DelegatedLineProver C S) :
    let encIn := Interaction.encReplyInput encBits
    ∃ (pTime : List Bool × (Interaction.History × List Bool) → ℕ) (P : ℕ → ℕ),
      Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInO
        (fun ⟨w, h, msg⟩ => primeHistoryReply C wiring dl prefixInput w h msg)
        encIn encBits pTime pTime ∧
      ∀ x, pTime x ≤ P (S x.1.length + (encIn x).length) := by
  intro encIn
  obtain ⟨Pp, hPp, hmPp, hprime⟩ := exists_computableInO_honestPrime C hd hw hpad
  obtain ⟨Pd, hPd, hmPd, hdel⟩ := exists_computableInO_delegatedBranch dl
  obtain ⟨Pc, hPc, hmPc, hcore⟩ :=
    exists_computableInO_coreBranch C hd hw hpad hlookup hpref S hn hdepth hwidth
  let encHist := encList (encProd encBits encBits)
  have hopen := (hprime.comp (ComputableInO.lengthNat.comp_linear
    (ComputableInO.fst encBits (encProd encHist encBits)))).of_enc_eq
    (g := fun x : List Bool × (Interaction.History × List Bool) =>
      encNat (honestPrime C x.1.length)) (encC := encBits) fun _ => rfl
  have hnilPt : ComputableInPolyTime
      (fun x : List Bool × (Interaction.History × List Bool) => decide (x.2.1 = []))
      encIn encBool := by
    polytime
  have hdecPt := replyInput_decodeMsg_polyTime
  have hsomePt : ComputableInPolyTime
      (fun x : List Bool × (Interaction.History × List Bool) =>
        (LineEquation.decodeRequestWord Decoder.nat x.2.2).isSome)
      encIn encBool := by
    polytime
  obtain ⟨dn, _, hndeg⟩ := hnilPt.exists_degree
  obtain ⟨dd, _, hddeg⟩ := hsomePt.exists_degree
  have hfin := (hndeg.inO.ite hopen (hddeg.inO.ite hdel hcore)).of_enc_eq (encC := encBits)
    (g := fun ⟨w, h, msg⟩ => primeHistoryReply C wiring dl prefixInput w h msg) fun x =>
    congrArg encBits (by
      rcases x with ⟨w, h, m⟩
      cases h with
      | nil => simp [primeHistoryReply]
      | cons e rest =>
        cases hdec' : LineEquation.decodeRequestWord Decoder.nat m with
        | none => simp [primeHistoryReply, multiplexedHistoryReply, hdec', Option.isSome_none]
        | some p =>
          rcases p with ⟨q, o⟩
          cases o <;> simp [primeHistoryReply, multiplexedHistoryReply, hdec', Option.isSome_some])
  obtain ⟨cP, dP, hP_le⟩ := (PolyBounded.of_polynomiallyBounded id hPp).exists_le
  obtain ⟨cD, dD, hD_le⟩ := (PolyBounded.of_polynomiallyBounded id hPd).exists_le
  obtain ⟨cC, dC, hC_le⟩ := (PolyBounded.of_polynomiallyBounded id hPc).exists_le
  let sz (x : List Bool × (Interaction.History × List Bool)) := S x.1.length + (encIn x).length
  let B (x : List Bool × (Interaction.History × List Bool)) :=
    ((encIn x).length + 1) ^ dn + ((encIn x).length + 1) ^ dd + (encIn x).length +
      cP * (1 + S x.1.length + 5 * S x.1.length * S x.1.length + (encIn x).length + 1) ^ dP +
      cD * (sz x + 1) ^ dD + cC * (sz x + 1) ^ dC + 8
  obtain ⟨P0, hP0, hP0le⟩ : PolyBounded sz B := by
    dsimp only [B, sz]
    growth_poly [PolyBounded.self.mono (fun x : List Bool × (Interaction.History × List Bool) =>
      Nat.le_add_right (S x.1.length) (encIn x).length),
      PolyBounded.self.mono (fun x : List Bool × (Interaction.History × List Bool) =>
      Nat.le_add_left (encIn x).length (S x.1.length))]
  obtain ⟨P', hP', hmP', hP'le⟩ := exists_mono_poly_of_pb P0 hP0
  refine ⟨_, P', hP', hmP', hfin, fun x => ?_⟩
  have hlc := layerCost_le_of_sizeBound (C x.1.length) (hdepth x.1.length) (hwidth x.1.length)
  have hwx : (encNat x.1.length).length ≤ (encIn x).length := length_encNat_fst_le_encReplyInput x
  have hp1 := (hmPp (show layerCost (C x.1.length) + (encNat x.1.length).length ≤
    1 + S x.1.length + 5 * S x.1.length * S x.1.length + (encIn x).length by omega)).trans (hP_le _)
  have hd1 := hD_le (sz x)
  have hc1 := hC_le (sz x)
  have hb1 := (hP0le x).trans (hP'le _)
  dsimp only [Function.comp_apply, id, encIn, encHist, Interaction.encReplyInput, B, sz]
    at hp1 hd1 hc1 hb1 ⊢
  split_ifs <;> omega

/-- History-independent polynomial bit-length bound on every reply of `primeHistoryReply`. -/
theorem length_primeHistoryReply_le (C : ℕ → LayeredCircuit)
    (wiring : WiringQuery ℕ → Bool) {S : ℕ → ℕ} (dl : DelegatedLineProver C S)
    (prefixInput : ℕ → List ℕ) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n) :
    ∃ R : ℕ → ℕ, Cslib.PolynomiallyBounded R ∧ Monotone R ∧
      ∀ w h msg, (primeHistoryReply C wiring dl prefixInput w h msg).length ≤
        R (S w.length + msg.length) := by
  obtain ⟨cL, dL, hL⟩ := dl.limit_polyTime.polyBounded_length.exists_le
  let R (m : ℕ) : ℕ :=
    (m + 4) * (8 * (1 + m + 5 * m * m) + 1) + cL * (m + 1) ^ dL + 1
  have hRpb : Cslib.PolynomiallyBounded R := by
    dsimp only [R]
    fun_prop
  have hRmono : Monotone R := fun a b hab => by
    have h1 : 8 * (1 + a + 5 * a * a) + 1 ≤ 8 * (1 + b + 5 * b * b) + 1 := by nlinarith
    have h2 := Nat.mul_le_mul (Nat.add_le_add_right hab 4) h1
    have h3 := Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) dL)
    dsimp only [R]
    omega
  refine ⟨R, hRpb, hRmono, fun w h msg => ?_⟩
  have hp_le := honestPrime_le_of_sizeBound C (hdepth w.length) (hwidth w.length)
  have hsb := LayeredCircuit.sizeBound_le (C w.length) (hdepth w.length) (hwidth w.length)
  have hpq : honestPrime C w.length + 1 ≤
      8 * (1 + (S w.length + msg.length) +
        5 * (S w.length + msg.length) * (S w.length + msg.length)) + 1 := by nlinarith
  cases h with
  | nil =>
    have h1 := length_encNat_le_succ (honestPrime C w.length)
    have h2 := Nat.le_mul_of_pos_left
      (8 * (1 + (S w.length + msg.length) +
        5 * (S w.length + msg.length) * (S w.length + msg.length)) + 1)
      (show 0 < S w.length + msg.length + 4 by omega)
    dsimp only [primeHistoryReply, R]
    omega
  | cons _ rest =>
    dsimp only [primeHistoryReply, multiplexedHistoryReply]
    match hdec : LineEquation.decodeRequestWord Decoder.nat msg with
    | none =>
      have hcore := length_coreHistoryReply_le C wiring
        ⟨w.length, honestPrime C w.length,
          prefixInput (honestPrime C w.length) ++ w.map Bool.toNat, [1]⟩
        (filterCoreHistory rest) msg
      have hew : elemWidth (honestPrime C w.length) ≤ honestPrime C w.length + 1 := by
        have := Nat.log_le_self 2 (honestPrime C w.length)
        unfold elemWidth
        omega
      have hprod := Nat.mul_le_mul
        (show (C w.length).sizeBound + 3 ≤ S w.length + msg.length + 4 by omega) (hew.trans hpq)
      dsimp only [R] at hcore ⊢
      omega
    | some (_, none) =>
      simp only [List.length_singleton, R]
      omega
    | some (qEq, some subMsg) =>
      dsimp only
      split_ifs
      · have hqlen : (encLineEquation ℕ encNat qEq).length ≤ msg.length :=
          ((LineEquation.decodeRequestWord_eq_some_iff Decoder.nat msg (qEq, some subMsg)).mp hdec)
            ▸ LineEquation.length_encLineEquation_le_requestWord encNat qEq (some subMsg)
        have hlim : (dl.answer qEq subMsg).length ≤ cL * (S w.length + msg.length + 1) ^ dL :=
          (dl.answer_length_le qEq subMsg).trans
            ((show dl.limit qEq ≤ cL * ((encLineEquation ℕ encNat qEq).length + 1) ^ dL by
              simpa only [encUnary_apply, List.length_replicate] using hL qEq).trans
              (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (by omega) dL)))
        dsimp only [R]
        omega
      · simp

private theorem length_encHistory_le_of_forall {h : Interaction.History} {B : ℕ}
    (hB : ∀ e ∈ h, e.1.length ≤ B ∧ e.2.length ≤ B) :
    (encList (encProd encBits encBits) h).length ≤ h.length * (6 * B + 5) := by
  induction h with
  | nil => simp [encList_nil]
  | cons e es ih =>
    have he := hB e List.mem_cons_self
    have hes := ih fun x hx => hB x (List.mem_cons_of_mem e hx)
    have h1 : (encList (encProd encBits encBits) (e :: es)).length =
        2 * (2 * e.1.length + 1 + e.2.length) + 1 +
          (encList (encProd encBits encBits) es).length := by
      enc_len
    rw [h1, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem support_runWith_ofHistoryFun_of_query_bounds {α : Type}
    (reply : Interaction.History → List Bool → List Bool)
    (comp : FunctionOracleComp Unit α) :
    ∀ {n B : ℕ}, comp.IsQueryBounded n →
      (comp.QueriesSatisfy fun req => req.2.length ≤ B) →
      ∀ (h : Interaction.History) {out : α × Interaction.History},
        out ∈ (ProbOracleComp.runWith (Complexity.Prover.ofHistoryFun reply).respond
          comp h).support →
        h <+: out.2 ∧ out.2.length ≤ h.length + n ∧
        (∀ e ∈ out.2.drop h.length, e.1.length ≤ B) ∧
        ∀ k (hk : k < out.2.length), h.length ≤ k →
          (out.2[k]).2 = reply (out.2.take k) (out.2[k]).1 := by
  induction comp with
  | pure a =>
    intro n B _ _ h out hout
    simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
      PMF.mem_support_pure_iff] at hout
    subst hout
    exact ⟨List.prefix_rfl, Nat.le_add_right _ _, by simp, fun k hk hge => by
      dsimp only at hk
      omega⟩
  | liftBind q next ih =>
    intro n B hcnt hmsg h out hout
    rcases q with m | ⟨⟨⟩, m⟩
    · have hcnt' := (OracleComp.IsCostBounded.liftBind_iff.mp hcnt).2
      have hmsg' := (OracleComp.QueriesSatisfy.liftBind_iff.mp hmsg).2
      simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, PMF.bind_map, Function.comp_def] at hout
      supp_cases hout with ⟨x, _, hout⟩
      exact ih x (hcnt' x) (hmsg' x) h hout
    · obtain ⟨hn1, hcnt'⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hcnt
      obtain ⟨hmB, hmsg'⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hmsg
      dsimp only [Sum.elim] at hn1 hmB hcnt'
      simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, Complexity.Prover.ofHistoryFun, PMF.pure_bind] at hout
      obtain ⟨hpre, hlen, hdrop, hrep⟩ :=
        ih (reply h m) (hcnt' (reply h m)) (hmsg' (reply h m)) (h ++ [(m, reply h m)]) hout
      refine ⟨(List.prefix_append h [(m, reply h m)]).trans hpre, by simp at hlen; omega,
        fun e he => ?_, fun k hk hge => ?_⟩
      · obtain ⟨suf, hsuf⟩ := hpre
        rw [← hsuf, List.append_assoc, List.drop_append_of_le_length le_rfl,
          List.drop_length, List.nil_append, List.cons_append, List.mem_cons] at he
        rcases he with rfl | he
        · exact hmB
        · exact hdrop e (by simpa [← hsuf] using he)
      · by_cases hlt : h.length < k
        · exact hrep k hk (by simp; omega)
        · obtain rfl : k = h.length := by omega
          obtain ⟨suf, hsuf⟩ := hpre
          have helem : out.2[h.length] = (m, reply h m) := by simp [← hsuf]
          have htake : out.2.take h.length = h := by simp [← hsuf]
          simp [helem, htake]

private theorem totalTime_primeHistoryProver_le {C : ℕ → LayeredCircuit} {S : ℕ → ℕ}
    {vTime : List Bool → ℕ} {Q : ℕ → ℕ}
    {pTime : List Bool × (Interaction.History × List Bool) → ℕ} {P_prov R : ℕ → ℕ}
    {reply : List Bool → Interaction.History → List Bool → List Bool}
    {V : List Bool → FunctionOracleComp Unit Bool}
    (hV : ComputesOracleInTimeOn encBits encBool vTime V)
    (hQ : Cslib.PolynomiallyBounded Q)
    (hvTime : ∀ w, vTime w ≤ (w.length + (C w.length).depth + 1) * Q (S w.length).log2)
    (hPprov : Cslib.PolynomiallyBounded P_prov) (hmPprov : Monotone P_prov)
    (hpTime : ∀ x, pTime x ≤ P_prov (S x.1.length + (Interaction.encReplyInput encBits x).length))
    (hR : Cslib.PolynomiallyBounded R) (hmR : Monotone R)
    (hRle : ∀ w h msg, (reply w h msg).length ≤ R (S w.length + msg.length))
    (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n) :
    ∃ P_tot : ℕ → ℕ, Cslib.PolynomiallyBounded P_tot ∧
      ∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        (∑ k : Fin out.2.length, pTime (w, out.2.take k.val, (out.2[k.val]).1)) ≤
          P_tot (S w.length) := by
  obtain ⟨cQ, dQ, hQle⟩ := (PolyBounded.of_polynomiallyBounded id hQ).exists_le
  obtain ⟨cP, dP, hPle⟩ := (PolyBounded.of_polynomiallyBounded id hPprov).exists_le
  obtain ⟨cR, dR, hRble⟩ := (PolyBounded.of_polynomiallyBounded id hR).exists_le
  let Vt (s : ℕ) : ℕ := (2 * s + 1) * (cQ * (s + 1) ^ dQ)
  let Bmax (s : ℕ) : ℕ := Vt s + cR * (s + Vt s + 1) ^ dR
  let EncMax (s : ℕ) : ℕ := 2 * s + 1 + (2 * (Vt s * (6 * Bmax s + 5)) + 1 + Vt s)
  let P_tot (s : ℕ) : ℕ := Vt s * (cP * (s + EncMax s + 1) ^ dP)
  refine ⟨P_tot, by dsimp only [P_tot, EncMax, Bmax, Vt]; fun_prop, fun w out hout => ?_⟩
  obtain ⟨hcnt, hmsg⟩ := hV.query_bounds w
  obtain ⟨_, hlen, hdrop, hrep⟩ :=
    support_runWith_ofHistoryFun_of_query_bounds (reply w) (V w) hcnt hmsg [] hout
  simp only [List.length_nil, zero_add, List.drop_zero] at hlen hdrop
  have hv_le : vTime w ≤ Vt (S w.length) := by
    have hlog : (S w.length).log2 ≤ S w.length := Nat.log2_le_self _
    have h2 : w.length + (C w.length).depth + 1 ≤ 2 * S w.length + 1 := by
      have := hn w.length
      have := hdepth w.length
      omega
    have h3 : Q (S w.length).log2 ≤ cQ * (S w.length + 1) ^ dQ :=
      (hQle (S w.length).log2).trans
        (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (Nat.add_le_add_right hlog 1) dQ))
    exact (hvTime w).trans (Nat.mul_le_mul h2 h3)
  have hB : ∀ e ∈ out.2, e.1.length ≤ Bmax (S w.length) ∧ e.2.length ≤ Bmax (S w.length) := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have he1 := hdrop _ (List.getElem_mem hj)
    have hrepj : (out.2[j]).2.length ≤ cR * (S w.length + Vt (S w.length) + 1) ^ dR := by
      rw [hrep j hj (Nat.zero_le j)]
      have hstep : R (S w.length + (out.2[j]).1.length) ≤ R (S w.length + Vt (S w.length)) :=
        hmR (by omega)
      exact ((hRle w _ (out.2[j]).1).trans hstep).trans (hRble (S w.length + Vt (S w.length)))
    exact ⟨by dsimp only [Bmax]; omega, by dsimp only [Bmax]; omega⟩
  refine ⟨hlen, ?_⟩
  calc ∑ k : Fin out.2.length, pTime (w, out.2.take k.val, (out.2[k.val]).1)
      ≤ ∑ _k : Fin out.2.length, cP * (S w.length + EncMax (S w.length) + 1) ^ dP := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hB' : ∀ e ∈ out.2.take k.val,
            e.1.length ≤ Bmax (S w.length) ∧ e.2.length ≤ Bmax (S w.length) :=
          fun e he => hB e (List.mem_of_mem_take he)
        have hhenc := (length_encHistory_le_of_forall hB').trans
          (Nat.mul_le_mul_right _ (by simp; omega : (out.2.take k.val).length ≤ Vt (S w.length)))
        have hmsgk := hdrop _ (List.getElem_mem k.isLt)
        have henc : (Interaction.encReplyInput encBits
            (w, out.2.take k.val, (out.2[k.val]).1)).length ≤ EncMax (S w.length) := by
          have h1 : (Interaction.encReplyInput encBits
              (w, out.2.take k.val, (out.2[k.val]).1)).length =
              2 * w.length + 1 +
                (2 * (encList (encProd encBits encBits) (out.2.take k.val)).length + 1 +
                  (out.2[k.val]).1.length) := by
            dsimp only [Interaction.encReplyInput]
            enc_len
          have hwn := hn w.length
          rw [h1]
          dsimp only [EncMax]
          omega
        exact (hpTime _).trans ((hmPprov (Nat.add_le_add_left henc _)).trans (hPle _))
    _ = out.2.length * (cP * (S w.length + EncMax (S w.length) + 1) ^ dP) := by simp
    _ ≤ Vt (S w.length) * (cP * (S w.length + EncMax (S w.length) + 1) ^ dP) :=
        Nat.mul_le_mul_right _ (hlen.trans hv_le)

/-! ### Headline doubly-efficient GKR theorem -/

/-- **Doubly-efficient delegated GKR with internal AKS-verified prime selection**:
for any padded uniform `LayeredCircuit` family `C` with binary-layer / unary-index polynomial-time
wiring, polynomial-time `p`-dependent input prefix `prefixInput`, size bound `S`, and
`poly(S n)`-time delegated line-equation checker `dl`, `primeGKRVerifier` paired with
`primeHistoryProver` achieves:
1. verifier oracle-machine time `(w.length + (C w.length).depth + 1) * Q ((S w.length).log2)`,
2. deterministic honest prover per-round `ComputableInO` time
   `pTime x ≤ P_prov (S |w| + |enc x|)`,
3. total deterministic prover time across all rounds of every execution transcript bounded by
   `P_tot (S |w|)` (with at most `vTime w` rounds),
4. perfect completeness (`acceptProb = 1`), and
5. soundness error `≤ 1 / 3` against every unbounded randomized stateful
   `Complexity.Prover Unit`. -/
theorem exists_doublyEfficientGKR_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hcorrect : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c)
    {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList)
    (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hdepth : ∀ n, (C n).depth ≤ S n)
    (hwidth : ∀ n i, i ≤ (C n).depth → 2 ^ (C n).width i ≤ S n)
    (dl : DelegatedLineProver C S) :
    let V := primeGKRVerifier C (LineEquation.withMessages encNat dl.verifier dl.limit) prefixInput
    let reply := primeHistoryReply C wiring dl prefixInput
    ∃ (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + (C w.length).depth + 1) * Q (S w.length).log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInO (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (S x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((primeHistoryProver C wiring dl prefixInput w).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        (∑ k : Fin out.2.length, pTime (w, out.2.take k.val, (out.2[k.val]).1)) ≤
          P_tot (S w.length)) ∧
      (∀ w,
        (⟨w.length, honestPrime C w.length,
            prefixInput (honestPrime C w.length) ++ w.map Bool.toNat,
            [1]⟩ : Instance ℕ).CorrectOutputFor C →
        acceptProb (V w) (primeHistoryProver C wiring dl prefixInput w) = 1) ∧
      (∀ w,
        (∀ p : ℕ, p.Prime → 4 * layerCost (C w.length) ≤ p →
          p ≤ 8 * layerCost (C w.length) →
          ¬ (⟨w.length, p, prefixInput p ++ w.map Bool.toNat,
              [1]⟩ : Instance ℕ).CorrectOutputFor C) →
        ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  intro V reply
  have hcheck_ppt :=
    LineEquation.isOraclePPTOn_withMessages encNat dl.verifier_ppt dl.limit_polyTime
  obtain ⟨vTime, Q, hV, hQ, hvTime⟩ :=
    exists_time_primeGKRVerifier C hd hw hpad hcheck_ppt hpref S hn hdepth hwidth
  obtain ⟨pTime, P_prov, hPprov, hmPprov, hPcomp, hpTime⟩ :=
    exists_computableInO_primeHistoryReply C hd hw hpad hlookup hpref S hn hdepth hwidth dl
  obtain ⟨R, hR, hmR, hRle⟩ := length_primeHistoryReply_le C wiring dl prefixInput hdepth hwidth
  obtain ⟨P_tot, hPtot, htot⟩ :=
    totalTime_primeHistoryProver_le hV hQ hvTime hPprov hmPprov hpTime hR hmR hRle hn hdepth
  refine ⟨vTime, Q, pTime, P_prov, P_tot, hV, hQ, hvTime, hPprov, hmPprov, hPtot, hPcomp, hpTime,
    htot, fun w hcorr => acceptProb_primeGKRVerifier_primeHistoryProver C wiring dl prefixInput w
      hcorr fun g r hr a b c => hcorrect w.length g r hr a b c,
    fun w hfalse P => acceptProb_primeGKRVerifier_sound C _
      (fun q hq P' => LineEquation.withMessages_sound encNat dl.limit q _ (dl.sound q hq) P')
      prefixInput w hfalse P⟩

end Cslib.Interactive.GKR
