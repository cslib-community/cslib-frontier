/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Kilian.MicaliSoundness
public import CslibFrontier.Crypto.Computational.Kilian.MicaliRaw
public import CslibFrontier.Crypto.Game.Concrete
-- `import all` only to unfold `micaliSoundnessGame` and `micaliSoundnessProg` in attacks.
import all CslibFrontier.Crypto.Computational.Kilian.MicaliSoundness
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Languages.Probabilistic.RandomOracle.QueryHit
import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete query-bounded ROM soundness and tradeoffs for Micali's CS proofs

Packages `MicaliSoundness` and `MicaliRaw` ([Micali2000]; [ChiesaYogev2024], §21.1–21.2) into
`Game.SuccWithin` ROM bounds over `MicaliBudget`, gives calibrated `(m, σ)` parameters for
`2⁻ᵏ` error (`micaliProofBits`), and proves the `fsGrindProver` (`1 - (1 / 2) ^ t_FS`) break.
-/

public section

namespace Cslib.Crypto

open Cslib Complexity Probability OracleComp
open scoped NNReal ENNReal

/-! ### Query budgets and `Game.SuccWithin` ROM bounds -/

/-- Query budget for concrete Micali ROM security theorems: bounds the prover's Merkle-tree hash
calls, Fiat–Shamir oracle calls, and verifier Merkle-tree hash calls. -/
@[ext]
structure MicaliBudget where
  /-- Maximum Merkle-tree hash oracle queries made by the cheating prover. -/
  mtProver : ℕ
  /-- Maximum Fiat–Shamir oracle queries made by the cheating prover. -/
  fsProver : ℕ
  /-- Maximum Merkle-tree hash oracle queries made by `micaliVerify` on prover outputs. -/
  mtVerifier : ℕ
  deriving DecidableEq, Repr

/-- Explicit `ℝ≥0` concrete ROM soundness error against `r : MicaliBudget` with `σ n`-bit
Merkle digests and `m n` Fiat–Shamir repetitions. -/
@[expose] noncomputable def micaliSoundnessErr (σ m : ℕ → ℕ) (n : ℕ)
    (r : MicaliBudget) : ℝ≥0 :=
  ((r.fsProver + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ m n +
    ((r.mtProver + r.mtVerifier : ℕ) : ℝ≥0) *
      (((3 * (r.mtProver + r.mtVerifier) + (r.fsProver + 1) : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0)⁻¹) ^ σ n)

/-- Admissibility predicate for structured Micali ROM cheating provers under `MicaliBudget`. -/
@[expose] def WithinMicali {α : Type} (V : PCPVerifier α) (n : ℕ) (r : MicaliBudget)
    (P : ℕ → OracleComp (MicaliSpec α) (α × MicaliProof)) : Prop :=
  (P n).IsCostBounded micaliMTCost r.mtProver ∧
    (P n).IsCostBounded micaliFSCost r.fsProver ∧
    ∀ x proof, (x, proof) ∈ (P n).support →
      OracleComp.IsCostBounded micaliMTCost (micaliVerify V x proof) r.mtVerifier

/-- Admissibility predicate for bounded-prefix raw-byte Micali ROM cheating provers under
`MicaliBudget` when verifier queries per repetition are at most `d`. -/
@[expose] def WithinMicaliRaw {α : Type} (V : PCPVerifier α) (m : ℕ → ℕ) (d n : ℕ)
    (r : MicaliBudget) (P : ℕ → OracleComp (MicaliSpec α) (α × List Bool)) : Prop :=
  (P n).IsCostBounded micaliMTCost r.mtProver ∧
    (P n).IsCostBounded micaliFSCost r.fsProver ∧
    ∀ x rawProof, (x, rawProof) ∈ (P n).support →
      m n * d * (kilianDepth V x + 1) ≤ r.mtVerifier

private theorem micaliErr_cast (σ m : ℕ → ℕ) (n : ℕ) (r : MicaliBudget) :
    ((r.fsProver + 1 : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m n +
        ((r.mtProver + r.mtVerifier : ℕ) : ℝ≥0∞) *
          (((3 * (r.mtProver + r.mtVerifier) + (r.fsProver + 1) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ n)) = (micaliSoundnessErr σ m n r : ℝ≥0∞) := by
  simp [micaliSoundnessErr, one_div, ENNReal.inv_pow]

/-- **Concrete two-channel ROM soundness for Micali's construction**. -/
theorem succWithin_micaliSoundnessGame {α : Type} [DecidableEq α] (V : PCPVerifier α)
    (L : Set α) (σ m : ℕ → ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool,
      2 * acceptCount (fun y => V.accepts y.1 π y.2) x (V.coins x) ≤ 2 ^ V.coins x) :
    Game.SuccWithin (fun P n => micaliSoundnessGame V L (P n) (σ n) (m n))
      (WithinMicali V) (micaliSoundnessErr σ m) := by
  intro n r P ⟨hMT, hFS, hV⟩
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top
    ((micaliSoundness_bound_of_prover_verifier V L (σ n) (m n) hsound hMT hFS hV).trans_eq
      (micaliErr_cast σ m n r))).trans_eq (ENNReal.toNNReal_coe _)

/-- **Concrete two-channel ROM soundness for bounded-prefix raw Micali proofs**. -/
theorem succWithin_micaliRawSoundnessGame {α : Type} [DecidableEq α] (V : PCPVerifier α)
    (L : Set α) (σ m : ℕ → ℕ) (d : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool,
      2 * acceptCount (fun y => V.accepts y.1 π y.2) x (V.coins x) ≤ 2 ^ V.coins x)
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) :
    Game.SuccWithin (fun P n => micaliRawSoundnessGame V L (P n) (σ n) (m n))
      (WithinMicaliRaw V m d) (micaliSoundnessErr σ m) := by
  intro n r P ⟨hMT, hFS, hdepth⟩
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top
    ((micaliRawSoundness_bound V L (σ n) (m n) d hsound hq hMT hFS hdepth).trans_eq
      (micaliErr_cast σ m n r))).trans_eq (ENNReal.toNNReal_coe _)

/-! ### Concrete `(m, σ)` calibration and proof-size tradeoff -/

/-- Repetition count calibrated so `(fsProver + 1) * 2⁻ᵐ ≤ (1 / 2) * (2⁻¹) ^ κ`. -/
@[expose] def micaliCalibratedReps (κ fsProver : ℕ) : ℕ := κ + Nat.clog 2 (fsProver + 1) + 1

/-- Merkle digest length calibrated so the Merkle bad-event term is at most `(1 / 2) * 2⁻ᵏ`. -/
@[expose] def micaliCalibratedDigest (κ mtProver fsProver mtVerifier : ℕ) : ℕ :=
  κ + Nat.clog 2
    ((mtProver + mtVerifier) * (3 * (mtProver + mtVerifier) + fsProver + 1) + 1) + 1

private theorem mul_inv_pow_clog_add_le {a b κ : ℕ} (ha : a ≤ 2 ^ Nat.clog 2 b) :
    (a : ℝ≥0) * ((2 : ℝ≥0) ^ (κ + Nat.clog 2 b + 1))⁻¹ ≤
      (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
  set c := Nat.clog 2 b
  have hpow : ((2 : ℝ≥0) ^ c) ≠ 0 := by positivity
  have hpow_eq : ((2 : ℝ≥0) ^ (κ + c + 1))⁻¹ =
      ((2 : ℝ≥0) ^ c)⁻¹ * ((1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ) := by
    rw [one_div, inv_pow, ← mul_inv, ← mul_inv, ← pow_succ', ← pow_add,
      show c + (κ + 1) = κ + c + 1 by omega]
  calc (a : ℝ≥0) * ((2 : ℝ≥0) ^ (κ + c + 1))⁻¹
      ≤ ((2 : ℝ≥0) ^ c) * (((2 : ℝ≥0) ^ c)⁻¹ * ((1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ)) := by
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
    _ = (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
        rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]

/-- Explicit parameter calibration gives concrete ROM soundness error at most `(2⁻¹) ^ κ`. -/
theorem micaliSoundnessErr_calibrated_le (κ : ℕ) (r : MicaliBudget) :
    micaliSoundnessErr (fun _ => micaliCalibratedDigest κ r.mtProver r.fsProver r.mtVerifier)
      (fun _ => micaliCalibratedReps κ r.fsProver) 0 r ≤ ((2 : ℝ≥0)⁻¹) ^ κ := by
  unfold micaliSoundnessErr micaliCalibratedDigest micaliCalibratedReps
  have hfs_le : ((r.fsProver + 1 : ℕ) : ℝ≥0) *
      ((2 : ℝ≥0)⁻¹) ^ (κ + Nat.clog 2 (r.fsProver + 1) + 1) ≤
      (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
    rw [inv_pow]
    exact mul_inv_pow_clog_add_le (Nat.le_pow_clog (by decide) (r.fsProver + 1))
  have hmt_le :
      ((r.mtProver + r.mtVerifier : ℕ) : ℝ≥0) *
          (((3 * (r.mtProver + r.mtVerifier) + (r.fsProver + 1) : ℕ) : ℝ≥0) *
            ((2 : ℝ≥0)⁻¹) ^ (κ + Nat.clog 2
              ((r.mtProver + r.mtVerifier) * (3 * (r.mtProver + r.mtVerifier) + r.fsProver + 1) +
                1) + 1)) ≤ (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ := by
    have hlog := Nat.le_pow_clog (by decide : 1 < 2)
      ((r.mtProver + r.mtVerifier) * (3 * (r.mtProver + r.mtVerifier) + r.fsProver + 1) + 1)
    have hbound : (r.mtProver + r.mtVerifier) *
        (3 * (r.mtProver + r.mtVerifier) + (r.fsProver + 1)) ≤
        2 ^ Nat.clog 2 ((r.mtProver + r.mtVerifier) *
          (3 * (r.mtProver + r.mtVerifier) + r.fsProver + 1) + 1) := by
      rw [show 3 * (r.mtProver + r.mtVerifier) + (r.fsProver + 1) =
        3 * (r.mtProver + r.mtVerifier) + r.fsProver + 1 by omega]
      exact (Nat.le_succ _).trans hlog
    rw [← mul_assoc, ← Nat.cast_mul, inv_pow]
    exact mul_inv_pow_clog_add_le hbound
  have hhalf : (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ + (1 / 2 : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ κ =
      ((2 : ℝ≥0)⁻¹) ^ κ := by
    rw [← add_mul]
    norm_num
  exact (add_le_add hfs_le hmt_le).trans_eq hhalf

/-- **Calibrated concrete ROM soundness (`Game.SuccWithin`)** paired with `micaliProofBits`. -/
theorem succWithin_micaliSoundnessGame_calibrated {α : Type} [DecidableEq α]
    (V : PCPVerifier α) (L : Set α) (κ : ℕ → ℕ) (B : ℕ → MicaliBudget)
    (hsound : ∀ x ∉ L, ∀ π : List Bool,
      2 * acceptCount (fun y => V.accepts y.1 π y.2) x (V.coins x) ≤ 2 ^ V.coins x) :
    Game.SuccWithin
      (fun P n => micaliSoundnessGame V L (P n)
        (micaliCalibratedDigest (κ n) (B n).mtProver (B n).fsProver (B n).mtVerifier)
        (micaliCalibratedReps (κ n) (B n).fsProver))
      (fun n _ P => WithinMicali V n (B n) P) (fun n (_ : Unit) => ((2 : ℝ≥0)⁻¹) ^ κ n) :=
  fun n _ P hP => (succWithin_micaliSoundnessGame V L
    (fun n => micaliCalibratedDigest (κ n) (B n).mtProver (B n).fsProver (B n).mtVerifier)
    (fun n => micaliCalibratedReps (κ n) (B n).fsProver) hsound n (B n) P hP).trans
    (micaliSoundnessErr_calibrated_le (κ n) (B n))

/-- Raw-prover calibrated `2⁻ᵏ` ROM soundness counterpart. -/
theorem succWithin_micaliRawSoundnessGame_calibrated {α : Type} [DecidableEq α]
    (V : PCPVerifier α) (L : Set α) (κ : ℕ → ℕ) (B : ℕ → MicaliBudget) (d : ℕ)
    (hsound : ∀ x ∉ L, ∀ π : List Bool,
      2 * acceptCount (fun y => V.accepts y.1 π y.2) x (V.coins x) ≤ 2 ^ V.coins x)
    (hq : ∀ x ρ, ρ.length = V.coins x → (V.queries (x, ρ)).length ≤ d) :
    Game.SuccWithin
      (fun P n => micaliRawSoundnessGame V L (P n)
        (micaliCalibratedDigest (κ n) (B n).mtProver (B n).fsProver (B n).mtVerifier)
        (micaliCalibratedReps (κ n) (B n).fsProver))
      (fun n _ P => WithinMicaliRaw V (fun k => micaliCalibratedReps (κ k) (B k).fsProver)
        d n (B n) P)
      (fun n (_ : Unit) => ((2 : ℝ≥0)⁻¹) ^ κ n) :=
  fun n _ P hP => (succWithin_micaliRawSoundnessGame V L
    (fun n => micaliCalibratedDigest (κ n) (B n).mtProver (B n).fsProver (B n).mtVerifier)
    (fun n => micaliCalibratedReps (κ n) (B n).fsProver) d hsound hq n (B n) P hP).trans
    (micaliSoundnessErr_calibrated_le (κ n) (B n))

/-! ### Concrete parameter-threshold attack (Fiat–Shamir grinding) -/

section Attacks

/-- Minimal 1-coin PCP verifier over `Bool` accepting `ρ = [true]` regardless of proof bits: every
fixed proof passes half the coins on `true ∉ ({false} : Set Bool)`, modeling PCP soundness `1 / 2`
while isolating Fiat–Shamir repetition and grinding behavior. -/
@[expose] def grindVerifier : PCPVerifier Bool where
  coins _ := 1
  queries _ := []
  verdict := fun ⟨⟨_, ρ⟩, _⟩ => decide (ρ = [true])

/-- `grindVerifier` has PCP soundness error `1 / 2` outside `{false}`. -/
theorem grindVerifier_sound :
    ∀ x ∉ ({false} : Set Bool), ∀ π : List Bool,
      2 * acceptCount (fun y => grindVerifier.accepts y.1 π y.2) x (grindVerifier.coins x) ≤
        2 ^ grindVerifier.coins x := by
  intro x hx π
  have hx' : x = true := by cases x <;> simp_all
  subst hx'
  have hcard : acceptCount (fun y => grindVerifier.accepts y.1 π y.2) true 1 ≤ 1 := by
    unfold acceptCount grindVerifier PCPVerifier.accepts PCPVerifier.answers
    simp only [decide_eq_true_eq]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha0 : a 0 = true := by simpa using congrArg List.head? ha
    have hb0 : b 0 = true := by simpa using congrArg List.head? hb
    exact funext fun i => by rw [Fin.eq_zero i, ha0, hb0]
  simpa [grindVerifier] using Nat.mul_le_mul_left 2 hcard

/-- Adaptive Fiat–Shamir grinding loop querying `t` distinct roots `List.replicate i true`
(`i = 0, ..., t - 1`) in `m = 1` repetition; on receiving `[[true]]`, it stops and returns that
winning root. If all `t` queries miss, it returns the already-queried root `[]`. -/
def fsGrindProver : ℕ → OracleComp (MicaliSpec Bool) (Bool × MicaliProof)
  | 0 => pure (true, { root := [], response := [[]] })
  | k + 1 => do
    let ρs ← OracleComp.liftRight (spec₁ := MerkleHashSpec)
      (OracleComp.query (spec := MicaliFSSpec Bool) (true, List.replicate k true))
    if ρs = [[true]] then
      pure (true, { root := List.replicate k true, response := [[]] })
    else
      fsGrindProver k

/-- `fsGrindProver t` makes `0` Merkle queries and at most `t` Fiat–Shamir queries. -/
theorem isCostBounded_fsGrindProver (t : ℕ) :
    (fsGrindProver t).IsCostBounded micaliMTCost 0 ∧
      (fsGrindProver t).IsCostBounded micaliFSCost t := by
  induction t with
  | zero => exact ⟨.pure _ 0, .pure _ 0⟩
  | succ k ih =>
    dsimp [fsGrindProver]
    refine ⟨?_, ?_⟩
    · refine (OracleComp.IsCostBounded.liftRight_of_cost_inr_eq_zero (cost := micaliMTCost)
        (fun _ => rfl) _).bind (m := 0) fun ρs => ?_
      split_ifs
      · exact .pure _ 0
      · exact ih.1
    · rw [Nat.add_comm k 1]
      refine ((OracleComp.IsCostBounded.query (spec := MicaliFSSpec Bool) (cost := fun _ => 1)
        _).liftRight (cost := micaliFSCost) fun _ => le_rfl).bind (m := k) fun ρs => ?_
      split_ifs
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · exact ih.2

private theorem kilianChallenges_one_grind_eq :
    ProbComp.eval (kilianChallenges grindVerifier 1 true) =
      (PMF.uniformOfFintype Bool).map fun b => [[b]] := by
  simp only [kilianChallenges, OracleComp.replicate, grindVerifier, BitString.sampleList]
  simp

private theorem map_fst_runWith_grind_fs (σ : ℕ) (root : List Bool)
    (c : RandomOracle.Cache (MicaliSpec Bool)) (hc : c (.inr (true, root)) = none)
    (k : List (List Bool) → OracleComp (MicaliSpec Bool) Bool) :
    (OracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (OracleComp.liftRight (spec₁ := MerkleHashSpec)
          (OracleComp.query (spec := MicaliFSSpec Bool) (true, root)) >>= k) c).map Prod.fst =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (OracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
          (k [[b]]) (Function.update c (.inr (true, root)) (some [[b]]))).map Prod.fst := by
  rw [OracleComp.runWith_bind, OracleComp.liftRight_query, OracleComp.runWith_query,
    RandomOracle.answer_of_none _ _ _ hc]
  simp only [micaliOracleDist, kilianChallenges_one_grind_eq, PMF.map_bind, PMF.bind_map,
    Function.comp_def]

private theorem verify_grind_eq_true (σ : ℕ) (root : List Bool) (ρs : List (List Bool))
    (c : RandomOracle.Cache (MicaliSpec Bool)) (hc : c (.inr (true, root)) = some ρs) :
    ((OracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (micaliVerify grindVerifier true { root := root, response := [[]] }) c).map Prod.fst) =
      PMF.pure (decide (ρs = [[true]])) := by
  have hkv : ∀ hd : List Bool,
      kilianVerifyProg grindVerifier true root [hd] [[]] = pure (decide (hd = [true])) := by
    intro hd
    simp [kilianVerifyProg, kilianCheckProg, grindVerifier]
  cases ρs with
  | nil =>
    simp [micaliVerify, kilianVerifyProg, OracleComp.runWith_bind, OracleComp.liftRight_query,
      OracleComp.runWith_query, RandomOracle.answer_of_some _ _ _ _ hc, PMF.pure_map]
  | cons hd tl =>
    cases tl with
    | nil =>
      simp only [micaliVerify, OracleComp.runWith_bind, OracleComp.liftRight_query,
        OracleComp.runWith_query, RandomOracle.answer_of_some _ _ _ _ hc, PMF.pure_bind,
        hkv hd, OracleComp.liftLeft_pure, OracleComp.runWith_pure, PMF.pure_map]
      simp
    | cons hd' tl' =>
      simp [micaliVerify, kilianVerifyProg, kilianCheckProg, grindVerifier,
        OracleComp.liftRight_query, OracleComp.runWith_query,
        RandomOracle.answer_of_some _ _ _ _ hc, PMF.pure_map]

private theorem verify_grind_soundness_leaf (σ : ℕ) (L : Set Bool) (hL : (true : Bool) ∉ L)
    (c : RandomOracle.Cache (MicaliSpec Bool)) (root : List Bool) (b : Bool) :
    ((OracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (micaliSoundnessProg grindVerifier L (pure (true, { root := root, response := [[]] })))
        (Function.update c (.inr (true, root)) (some [[b]]))).map Prod.fst) = PMF.pure b := by
  have hup : Function.update c (.inr (true, root)) (some [[b]]) (.inr (true, root)) =
      some [[b]] := Function.update_self _ _ _
  rw [micaliSoundnessProg, pure_bind]
  dsimp only
  have hd : ∀ inst, @decide ((true : Bool) ∉ L) inst = true := fun _ => decide_eq_true hL
  rw [hd]
  simp only [Bool.true_and, bind_pure]
  cases b <;> simpa using verify_grind_eq_true σ root _ _ hup

private theorem runWith_fsGrind_base (σ : ℕ) (c : RandomOracle.Cache (MicaliSpec Bool))
    (h0 : c (.inr (true, [])) = none) :
    ((OracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (micaliSoundnessProg grindVerifier {false} (fsGrindProver 1)) c).map Prod.fst) false =
      (1 / 2 : ℝ≥0∞) := by
  have hstep : fsGrindProver 1 = (do
      let ρs ← OracleComp.liftRight (spec₁ := MerkleHashSpec)
        (OracleComp.query (spec := MicaliFSSpec Bool) (true, []))
      if ρs = [[true]] then pure (true, { root := [], response := [[]] })
      else fsGrindProver 0) := rfl
  rw [micaliSoundnessProg, hstep, bind_assoc, map_fst_runWith_grind_fs σ [] c h0, PMF.bind_apply,
    tsum_bool]
  have hmem : (true : Bool) ∉ ({false} : Set Bool) := by simp
  have hbf := verify_grind_soundness_leaf σ {false} hmem c [] false
  have hbt := verify_grind_soundness_leaf σ {false} hmem c [] true
  rw [micaliSoundnessProg] at hbf hbt
  dsimp only
  rw [ite_eq_right (fun h : ([[false]] : List (List Bool)) = [[true]] => by cases h),
    show fsGrindProver 0 = pure (true, { root := [], response := [[]] }) from rfl,
    hbf, ite_eq_left rfl, hbt]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, PMF.pure_apply]
  norm_num

private theorem runWith_fsGrind_succ_false (σ m : ℕ) (c : RandomOracle.Cache (MicaliSpec Bool))
    (hc : ∀ i < m + 1, c (.inr (true, List.replicate i true)) = none) :
    ((OracleComp.runWith (RandomOracle.answer (micaliOracleDist grindVerifier σ 1))
        (micaliSoundnessProg grindVerifier {false} (fsGrindProver (m + 1))) c).map Prod.fst)
      false = ((1 / 2 : ℝ≥0∞) ^ (m + 1)) := by
  induction m generalizing c with
  | zero =>
    simpa only [Nat.zero_add, pow_one] using
      runWith_fsGrind_base σ c (by simpa using hc 0 (Nat.zero_lt_succ 0))
  | succ k ih =>
    have hk1 := hc (k + 1) (Nat.lt_succ_self _)
    have hstep : fsGrindProver (k + 2) = (do
        let ρs ← OracleComp.liftRight (spec₁ := MerkleHashSpec)
          (OracleComp.query (spec := MicaliFSSpec Bool) (true, List.replicate (k + 1) true))
        if ρs = [[true]] then
          pure (true, { root := List.replicate (k + 1) true, response := [[]] })
        else fsGrindProver (k + 1)) := rfl
    rw [micaliSoundnessProg, hstep, bind_assoc, map_fst_runWith_grind_fs σ _ c hk1, PMF.bind_apply,
      tsum_bool]
    have hup_none : ∀ i < k + 1,
        Function.update c (.inr (true, List.replicate (k + 1) true)) (some [[false]])
          (.inr (true, List.replicate i true)) = none := fun i hi => by
      rw [Function.update_of_ne]
      · exact hc i (Nat.lt_succ_of_lt hi)
      · intro heq
        have := congrArg (fun q : List Bool ⊕ (Bool × List Bool) => match q with
          | .inl _ => 0 | .inr (_, r) => r.length) heq
        simp only [List.length_replicate] at this
        omega
    have hbt := verify_grind_soundness_leaf σ {false} (by simp) c (List.replicate (k + 1) true) true
    rw [micaliSoundnessProg] at hbt
    dsimp only
    rw [ite_eq_right (fun h : ([[false]] : List (List Bool)) = [[true]] => by cases h),
      ite_eq_left rfl, hbt, ← micaliSoundnessProg, ih _ hup_none]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, PMF.pure_apply,
      Bool.false_eq_true, ↓reduceIte, mul_zero, pow_succ', one_div]
    ring

/-- **Adaptive Fiat–Shamir grinding bound (`m = 1`)**: for `1 ≤ t_FS`, `fsGrindProver t_FS` makes
`0` Merkle queries and at most `t_FS` Fiat–Shamir queries while breaking `micaliSoundnessGame` on
`grindVerifier` with exact probability `1 - (1 / 2) ^ t_FS`. -/
theorem succProbability_micali_grinding {σ t_FS : ℕ} (ht : 1 ≤ t_FS) :
    Game.succProbability (micaliSoundnessGame grindVerifier {false} (fsGrindProver t_FS) σ 1) =
      1 - (1 / 2 : ℝ≥0) ^ t_FS := by
  obtain ⟨m, rfl⟩ : ∃ m, t_FS = m + 1 := ⟨t_FS - 1, by omega⟩
  have hfalse :
      micaliSoundnessGame grindVerifier {false} (fsGrindProver (m + 1)) σ 1 false =
        (1 / 2 : ℝ≥0∞) ^ (m + 1) :=
    runWith_fsGrind_succ_false σ m (fun _ => none) fun _ _ => rfl
  have hprob : (Game.succProbability
      (micaliSoundnessGame grindVerifier {false} (fsGrindProver (m + 1)) σ 1) : ℝ) =
        1 - (1 / 2 : ℝ) ^ (m + 1) := by
    change ((micaliSoundnessGame grindVerifier {false} (fsGrindProver (m + 1)) σ 1 true).toNNReal :
      ℝ) = _
    rw [ENNReal.coe_toNNReal_eq_toReal, Cslib.Probability.PMF.toReal_true_eq_one_sub, hfalse,
      ENNReal.toReal_pow]
    simp
  rw [← NNReal.coe_inj]
  have hsub : ((1 / 2 : ℝ≥0) ^ (m + 1)) ≤ 1 :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans_eq (one_pow _)
  simpa only [NNReal.coe_sub hsub, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_ofNat] using hprob

/-- **Refutation of sub-grinding error at `m = 1`**: any concrete error surface smaller than
`1 - (1 / 2) ^ r.fsProver` fails `Game.SuccWithin` once `1 ≤ r.fsProver`. -/
theorem not_succWithin_micali_grinding (σ : ℕ → ℕ) {ε : ℕ → MicaliBudget → ℝ≥0}
    {n₀ : ℕ} {r : MicaliBudget} (hr : 1 ≤ r.fsProver)
    (hε : ε n₀ r < 1 - (1 / 2 : ℝ≥0) ^ r.fsProver) :
    ¬ Game.SuccWithin (fun P n => micaliSoundnessGame grindVerifier {false} (P n) (σ n) 1)
      (WithinMicali grindVerifier) ε := by
  intro h
  let P : ℕ → OracleComp (MicaliSpec Bool) (Bool × MicaliProof) := fun _ => fsGrindProver r.fsProver
  have hbd := isCostBounded_fsGrindProver r.fsProver
  have hwithin : WithinMicali grindVerifier n₀ r P := by
    refine ⟨hbd.1.mono (Nat.zero_le _), hbd.2, fun _ prf _ => ?_⟩
    rw [← Nat.zero_add r.mtVerifier]
    refine (OracleComp.IsCostBounded.query (spec := MicaliSpec Bool) (cost := micaliMTCost)
      (.inr _)).bind fun ρs =>
        (OracleComp.IsCostBounded.liftLeft ?_ fun _ => le_rfl).mono (Nat.zero_le _)
    unfold kilianVerifyProg
    have hmapM : ∀ xs : List (List Bool × List (MerkleOpening Bool)),
        OracleComp.IsCostBounded (fun x => micaliMTCost (α := Bool) (.inl x))
          (xs.mapM fun p => kilianCheckProg grindVerifier true prf.root p.1 p.2) 0 := by
      intro xs
      induction xs with
      | nil => simpa using OracleComp.IsCostBounded.pure [] 0
      | cons hd tl ih =>
        have hhd : OracleComp.IsCostBounded (fun x => micaliMTCost (α := Bool) (.inl x))
            (kilianCheckProg grindVerifier true prf.root hd.1 hd.2) 0 := by
          simp only [kilianCheckProg, grindVerifier, List.zip_nil_left, List.mapM_nil, pure_bind]
          exact OracleComp.IsCostBounded.pure _ 0
        simpa [List.mapM_cons] using hhd.bind (m := 0) fun y =>
          ih.bind (m := 0) fun ys => OracleComp.IsCostBounded.pure (y :: ys) 0
    exact (hmapM (ρs.zip prf.response)).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0
  exact not_lt_of_ge ((succProbability_micali_grinding (σ := σ n₀) hr) ▸ h n₀ r P hwithin) hε

end Attacks

end Cslib.Crypto
