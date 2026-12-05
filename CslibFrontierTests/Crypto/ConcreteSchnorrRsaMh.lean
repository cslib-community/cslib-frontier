/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
public import CslibFrontier.Crypto.Computational.SchnorrProtocol.Concrete
public import CslibFrontier.Crypto.Computational.SchnorrRelatedNonce.Concrete
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete security instantiations and tightness refutations for Schnorr protocols

Exercises `CslibFrontier.Crypto.Computational.SchnorrProtocol.Concrete` and
`CslibFrontier.Crypto.Computational.SchnorrRelatedNonce.Concrete` on the concrete prime-order
Schnorr group `d23` (`p = 23`, `q = 11`, generator `g = 2` in `(ZMod 23)ˣ`):

* **Unconditional SHVZK and simulation hops (`SchnorrProtocol.Concrete`)**:
  concrete Attack Game 20.4 bounds (`2 / 2^n`, `4 / 2^n`, `6 / 2^n`, `2 * K n / 2^n`), direct
  native-vs-ideal key generation (`1 / 2^n`), and eavesdropping simulation (`(2 * Q n + 1) / 2^n`).
* **Conditional discrete-log and extraction steps (`SchnorrProtocol.Concrete`)**:
  checked clients of `succWithin_schnorrDirectProbGame_of_reduction_le`,
  `succWithin_schnorrEavesdropProbGame_of_reduction_le`,
  `succWithin_schnorrPoKGame_of_reduction_le`, and
  `succWithin_schnorrPoKAcceptanceGame_of_reduction_le`, keeping the discrete-log / extraction
  premises explicit.
* **Honest-game tightness refutations (`SchnorrProtocol.Concrete`)**:
  uniform strict-PPT guessing impersonators achieving `1 / 8` on `3`-bit challenges in
  `schnorrDirectProbGame` and `schnorrEavesdropProbGame` (refuting `1 / 16`), and
  `schnorrZeroProver` achieving `1 / 11` in `acceptanceGame` (refuting `1 / 22`).
* **Leaked-nonce (`1` query) and affine related-nonce / nonce-reuse (`2` queries) attacks
  (`SchnorrRelatedNonce.Concrete`)**:
  query bounds, `IsOraclePPTOn` certificates, `7 / 8` key-recovery lower bounds on `d23` with
  `3`-bit stateful random-oracle challenges (`2^3 ≤ 11`), and `Game.SuccWithin` impossibility
  refutations below `7 / 8` (e.g. `3 / 4`), plus finite degenerate/overflow probes (`m = 4` with
  `2 ^ 4 > 11` and equal-message nonce reuse).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteSchnorrRsaMh

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
  Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Concrete Schnorr group parameters `p = 23`, `q = 11`, `g = 2` for tests. -/
def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Constant group-parameter setup outputting `d23` for tests. -/
noncomputable def setup23 : ℕ → PMF schnorrGroups.Desc :=
  fun _ => PMF.pure d23

private lemma order_d23 : schnorrGroups.order d23 = 11 := rfl

private lemma three_pow_le_d23 : 2 ^ 3 ≤ schnorrGroups.order d23 := by decide

private lemma eleven_le_order_d23 : 11 ≤ schnorrGroups.order d23 := by decide

/-! ### 1. Concrete SHVZK and simulation hops on `d23` -/

example {σ : Type} {Resource : Type*}
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × schnorrGroups.Desc)
        (fun i => ZMod (schnorrGroups.order i.2))
        (fun i => schnorrGroups.Carrier i.2) (fun i => schnorrGroups.Carrier i.2)
        (fun i => ZMod (schnorrGroups.order i.2))
        (fun i => ZMod (schnorrGroups.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame schnorrGroups.schnorrProbFamily
        (fun i α u => α • schnorrGroups.generator i.2 = u)
        (fun m => (setup23 m).map (m, ·)))
      (chvzkSimGame (fun i α u => α • schnorrGroups.generator i.2 = u)
        (fun m => (setup23 m).map (m, ·)) schnorrGroups.schnorrSimulator)
      Within (fun n _ => 2 * (1 / 2 : ℝ≥0) ^ n) :=
  schnorrGroups.indistinguishableWithin_chvzkGame_schnorrProb setup23

example {σ : Type} {Resource : Type*}
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × schnorrGroups.Desc)
        (fun i => ZMod (schnorrGroups.order i.2) × ZMod (schnorrGroups.order i.2))
        (fun i => schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
        (fun i => schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
        (fun i => ZMod (schnorrGroups.order i.2))
        (fun i => ZMod (schnorrGroups.order i.2) × ZMod (schnorrGroups.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame
        (fun i => (schnorrGroups.schnorrProbFamily i).andProof
          (schnorrGroups.schnorrProbFamily i))
        (fun i x y =>
          x.1 • schnorrGroups.generator i.2 = y.1 ∧ x.2 • schnorrGroups.generator i.2 = y.2)
        (fun m => (setup23 m).map (m, ·)))
      (chvzkSimGame
        (fun i x y =>
          x.1 • schnorrGroups.generator i.2 = y.1 ∧ x.2 • schnorrGroups.generator i.2 = y.2)
        (fun m => (setup23 m).map (m, ·))
        (andSimulator schnorrGroups.schnorrSimulator schnorrGroups.schnorrSimulator))
      Within (fun n _ => 4 * (1 / 2 : ℝ≥0) ^ n) :=
  schnorrGroups.indistinguishableWithin_chvzkGame_schnorrProb_andProof setup23

example {σ : Type} {Resource : Type*}
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × schnorrGroups.Desc)
        (fun i => ZMod (schnorrGroups.order i.2) ⊕ ZMod (schnorrGroups.order i.2))
        (fun i => schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
        (fun i => schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
        (fun i => ZMod (schnorrGroups.order i.2))
        (fun i => ZMod (schnorrGroups.order i.2) × ZMod (schnorrGroups.order i.2) ×
          ZMod (schnorrGroups.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame schnorrGroups.schnorrOrProbFamily
        (fun i => orRelation (fun α u => α • schnorrGroups.generator i.2 = u)
          (fun α u => α • schnorrGroups.generator i.2 = u))
        (fun m => (setup23 m).map (m, ·)))
      (chvzkSimGame
        (fun i => orRelation (fun α u => α • schnorrGroups.generator i.2 = u)
          (fun α u => α • schnorrGroups.generator i.2 = u))
        (fun m => (setup23 m).map (m, ·))
        (orSimulator schnorrGroups.schnorrSampleChallenge
          schnorrGroups.schnorrSimulator schnorrGroups.schnorrSimulator))
      Within (fun n _ => 6 * (1 / 2 : ℝ≥0) ^ n) :=
  schnorrGroups.indistinguishableWithin_chvzkGame_schnorrOrProb setup23

example {σ : Type} {Resource : Type*} (k : ℕ × schnorrGroups.Desc → ℕ) (K : ℕ → ℕ)
    (hk : ∀ n, k (n, d23) ≤ K n)
    {Within : ℕ → Resource →
      CHVZKAdversary (ℕ × schnorrGroups.Desc)
        (fun i => ZMod (schnorrGroups.order i.2))
        (fun i => schnorrGroups.Carrier i.2)
        (fun i => Fin (k i) → schnorrGroups.Carrier i.2)
        (fun i => Fin (k i) → ZMod (schnorrGroups.order i.2))
        (fun i => Fin (k i) → ZMod (schnorrGroups.order i.2)) σ → Prop} :
    Game.IndistinguishableWithin
      (chvzkRealGame (fun i => (schnorrGroups.schnorrProbFamily i).parallelRepetition (k i))
        (fun i α u => α • schnorrGroups.generator i.2 = u)
        (fun m => (setup23 m).map (m, ·)))
      (chvzkSimGame (fun i α u => α • schnorrGroups.generator i.2 = u)
        (fun m => (setup23 m).map (m, ·))
        (parallelSimulator schnorrGroups.schnorrSimulator k))
      Within (fun n _ => (2 * K n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) :=
  schnorrGroups.indistinguishableWithin_chvzkGame_schnorrProb_parallelRepetition k setup23 K
    (fun n _ hd => by
      simp only [setup23, PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      exact hk n)

example {Resource : Type*} {Within : ℕ → Resource → schnorrGroups.SchnorrImpersonator → Prop} :
    Game.IndistinguishableWithin
      (schnorrGroups.schnorrDirectProbGame setup23 (fun _ => 3))
      (schnorrGroups.schnorrDirectGame setup23 (fun _ => 3))
      Within (fun n _ => (1 / 2 : ℝ≥0) ^ n) :=
  schnorrGroups.indistinguishableWithin_schnorrDirectProbGame_ideal setup23 (fun _ => 3)

example {Resource : Type*}
    {Within : ℕ → Resource → schnorrGroups.SchnorrEavesdropAdversary → Prop} :
    Game.IndistinguishableWithin
      (schnorrGroups.schnorrEavesdropProbGame setup23 (fun _ => 3) (fun _ => 2))
      (fun A n =>
        schnorrGroups.schnorrDirectGame setup23 (fun _ => 3)
          (A.toDirect (fun _ => 3) (fun _ => 2)) n)
      Within (fun n _ => (2 * 2 + 1 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) :=
  schnorrGroups.indistinguishableWithin_schnorrEavesdropProbGame_direct
    setup23 (fun _ => 3) (fun _ => 2)

/-! ### 2. Conditional reduction clients on `d23` -/

example {DLRes ImpRes : Type*}
    {DLWithin : ℕ → DLRes → (ℕ → schnorrGroups.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {ε_dl : ℕ → DLRes → ℝ≥0}
    (hdl : Game.SuccWithin (schnorrGroups.discreteLogGame setup23) DLWithin ε_dl)
    (mapRes : ℕ → ImpRes → DLRes)
    {ImpWithin : ℕ → ImpRes → schnorrGroups.SchnorrImpersonator → Prop}
    (hred : ∀ n r A, ImpWithin n r A → DLWithin n (mapRes n r) (A.rewind (fun _ => 3))) :
    Game.SuccWithin (schnorrGroups.schnorrDirectProbGame setup23 (fun _ => 3)) ImpWithin
      (fun n r =>
        (1 / 2 : ℝ≥0) ^ n + (1 / 2 : ℝ≥0) ^ 3 +
          ⟨√(ε_dl n (mapRes n r)), Real.sqrt_nonneg _⟩) :=
  schnorrGroups.succWithin_schnorrDirectProbGame_of_reduction_le setup23 (fun _ => 3)
    (fun _ _ hd => by
      simp only [setup23, PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      exact three_pow_le_d23)
    hdl mapRes hred

example {DLRes EavRes : Type*}
    {DLWithin : ℕ → DLRes → (ℕ → schnorrGroups.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {ε_dl : ℕ → DLRes → ℝ≥0}
    (hdl : Game.SuccWithin (schnorrGroups.discreteLogGame setup23) DLWithin ε_dl)
    (mapRes : ℕ → EavRes → DLRes)
    {EavWithin : ℕ → EavRes → schnorrGroups.SchnorrEavesdropAdversary → Prop}
    (hred : ∀ n r A, EavWithin n r A →
      DLWithin n (mapRes n r) ((A.toDirect (fun _ => 3) (fun _ => 2)).rewind (fun _ => 3))) :
    Game.SuccWithin
      (schnorrGroups.schnorrEavesdropProbGame setup23 (fun _ => 3) (fun _ => 2)) EavWithin
      (fun n r =>
        (2 * 2 + 1 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n + (1 / 2 : ℝ≥0) ^ 3 +
          ⟨√(ε_dl n (mapRes n r)), Real.sqrt_nonneg _⟩) :=
  schnorrGroups.succWithin_schnorrEavesdropProbGame_of_reduction_le setup23
    (fun _ => 3) (fun _ => 2)
    (fun _ _ hd => by
      simp only [setup23, PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      exact three_pow_le_d23)
    hdl mapRes hred

example {DLRes ProverRes : Type*}
    {DLWithin : ℕ → DLRes → (ℕ → schnorrGroups.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {ε_dl : ℕ → DLRes → ℝ≥0}
    (hdl : Game.SuccWithin (schnorrGroups.discreteLogGame setup23) DLWithin ε_dl)
    (mapRes : ℕ → ProverRes → DLRes)
    {ProverWithin : ℕ → ProverRes → MaliciousProver (ℕ × schnorrGroups.Desc) → Prop}
    (hred : ∀ n r A, ProverWithin n r A →
      DLWithin n (mapRes n r) (schnorrGroups.schnorrPoKToDLogSolver A)) :
    Game.SuccWithin (schnorrGroups.schnorrPoKGame setup23) ProverWithin
      (fun n r =>
        (1 / (11 : ℝ≥0)) + 2 * (1 / 2 : ℝ≥0) ^ n +
          ⟨√(ε_dl n (mapRes n r)), Real.sqrt_nonneg _⟩) :=
  schnorrGroups.succWithin_schnorrPoKGame_of_reduction_le setup23 (fun _ => 11)
    (fun _ => by decide)
    (fun _ _ hd => by
      simp only [setup23, PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      exact eleven_le_order_d23)
    hdl mapRes hred

example {Resource : Type*}
    {Within : ℕ → Resource → MaliciousProver (ℕ × schnorrGroups.Desc) → Prop}
    {ε_ext : ℕ → Resource → ℝ≥0}
    (hext : Game.SuccWithin
      (fun A n => extractionGame schnorrGroups.schnorrEncoding
        (fun i => schnorrGroups.encScalar i.2)
        (fun i α u => α • schnorrGroups.generator i.2 = u)
        (schnorrGroups.schnorrKnowledgeExtractor A) (n, d23)
        ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23))
      Within ε_ext) :
    Game.SuccWithin
      (fun A n => acceptanceGame schnorrGroups.schnorrProbFamily schnorrGroups.schnorrEncoding
        A (n, d23) ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
        (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23))))
      Within
      (fun n r =>
        1 / (schnorrGroups.order d23 : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ n +
          ⟨√(ε_ext n r), Real.sqrt_nonneg _⟩) :=
  schnorrGroups.succWithin_schnorrPoKAcceptanceGame_of_reduction_le
    (fun _ => d23) (fun _ => (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    hext

/-! ### 3. Honest-game PPT tightness and boundary refutations on `d23` -/

/-- Tightness refutation for ideal-key direct Schnorr identification on `d23`. -/
theorem schnorrDirectIdeal_guessing_refutation :
    ¬ Game.SuccWithin (schnorrGroups.schnorrDirectGame setup23 (fun _ => 3))
      (fun _ (_ : Unit) A => A.IsPPT) (fun _ _ => (1 / 16 : ℝ≥0)) := by
  refine schnorrGroups.not_succWithin_schnorrDirectGame_lt setup23 (fun _ => 3) (fun _ => 0)
    (r₀ := ()) (n₀ := 0) ?_ (by decide) (by norm_num)
  exact schnorrGroups.isPPT_schnorrGuessingImpersonator (by fun_prop)

example :
    ¬ Game.SuccWithin (schnorrGroups.schnorrDirectProbGame setup23 (fun _ => 3))
      (fun _ (_ : Unit) A => A.IsPPT) (fun _ _ => (1 / 16 : ℝ≥0)) := by
  refine schnorrGroups.not_succWithin_schnorrDirectProbGame_lt setup23 (fun _ => 3) (fun _ => 0)
    (r₀ := ()) (n₀ := 0) ?_ (by decide) (by norm_num)
  exact schnorrGroups.isPPT_schnorrGuessingImpersonator (by fun_prop)

example :
    ¬ Game.SuccWithin
      (schnorrGroups.schnorrEavesdropProbGame setup23 (fun _ => 3) (fun _ => 2))
      (fun _ (_ : Unit) A => A.IsPPT) (fun _ _ => (1 / 16 : ℝ≥0)) := by
  refine schnorrGroups.not_succWithin_schnorrEavesdropProbGame_lt setup23
    (fun _ => 3) (fun _ => 2) (fun _ => 0) (r₀ := ()) (n₀ := 0) ?_ (by decide) (by norm_num)
  exact schnorrGroups.isPPT_schnorrGuessingEavesdropper (by fun_prop)

example :
    ¬ Game.SuccWithin
      (fun A n => acceptanceGame schnorrGroups.schnorrProbFamily schnorrGroups.schnorrEncoding A
        (n, d23) ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
        (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23))))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 22 : ℝ≥0)) := by
  refine schnorrGroups.not_succWithin_acceptanceGame_schnorrProb_lt (fun _ => d23)
    (fun i => (3 : ZMod (schnorrGroups.order i.2)) • schnorrGroups.generator i.2)
    (fun _ => 0) (n₀ := 0) (r₀ := ()) trivial ?_
  rw [order_d23]
  norm_num

/-! ### 4. Leaked-nonce (`1` query) and affine related-nonce (`2` queries) refutations on `d23` -/

example (input : schnorrGroups.Desc × ℕ × List Bool × List Bool × List Bool) :
    (schnorrGroups.schnorrLeakedNonceWordAdversary input).IsQueryBounded 1 :=
  schnorrGroups.isQueryBounded_schnorrLeakedNonceWordAdversary input

example (input : schnorrGroups.SchnorrRelatedNonceInput) :
    (schnorrGroups.schnorrRelatedNonceWordAdversary input).IsQueryBounded 2 :=
  schnorrGroups.isQueryBounded_schnorrRelatedNonceWordAdversary input

example :
    IsOraclePPTOn schnorrGroups.encSchnorrRelatedNonceInput encBits
      schnorrGroups.schnorrRelatedNonceWordAdversary :=
  schnorrGroups.isOraclePPTOn_schnorrRelatedNonceWordAdversary

example :
    ¬ Game.SuccWithin
      (fun A n => schnorrGroups.schnorrLeakedNonceWordGame n d23 3 [false] A)
      (fun _ q A =>
        IsOraclePPTOn
          (encProd schnorrGroups.encDesc
            (encProd encUnary (encProd encBits (encProd encBits encBits))))
          encBits A ∧ ∀ x, (A x).IsQueryBounded q)
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  refine schnorrGroups.not_succWithin_schnorrLeakedNonceWordGame_ppt_lt
    (fun _ => d23) (fun _ => 3) (fun _ => [false]) (n₀ := 0) (q₀ := 1)
    le_rfl three_pow_le_d23 (lt_tsub_iff_right.mpr (by norm_num))

example (n : ℕ) :
    (7 / 8 : ℝ≥0) ≤
      Game.succProbability
        (schnorrGroups.schnorrRelatedNonceWordGame n d23 3 2 5 [false] [true]
          schnorrGroups.schnorrRelatedNonceWordAdversary) := by
  have h := schnorrGroups.one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame
    n d23 three_pow_le_d23 2 5 (msg₀ := [false]) (msg₁ := [true]) (by decide)
  have hsub : (7 / 8 : ℝ≥0) + (2 ^ 3 : ℝ≥0)⁻¹ ≤ 1 := by norm_num
  exact le_of_add_le_add_right (hsub.trans (tsub_le_iff_right.mp h))

example (n : ℕ) :
    (7 / 8 : ℝ≥0) ≤
      Game.succProbability
        (schnorrGroups.schnorrNonceReuseWordGame n d23 3 [false] [true]
          schnorrGroups.schnorrRelatedNonceWordAdversary) := by
  have h := schnorrGroups.one_sub_inv_two_pow_le_succProbability_schnorrNonceReuseWordGame
    n d23 three_pow_le_d23 (msg₀ := [false]) (msg₁ := [true]) (by decide)
  have hsub : (7 / 8 : ℝ≥0) + (2 ^ 3 : ℝ≥0)⁻¹ ≤ 1 := by norm_num
  exact le_of_add_le_add_right (hsub.trans (tsub_le_iff_right.mp h))

example :
    ¬ Game.SuccWithin
      (fun A n => schnorrGroups.schnorrRelatedNonceWordGame n d23 3 2 5 [false] [true] A)
      (fun _ q A =>
        IsOraclePPTOn schnorrGroups.encSchnorrRelatedNonceInput encBits A ∧
          ∀ x, (A x).IsQueryBounded q)
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  refine schnorrGroups.not_succWithin_schnorrRelatedNonceWordGame_ppt_lt
    (fun _ => d23) (fun _ => 3) (fun _ => 2) (fun _ => 5) (fun _ => [false]) (fun _ => [true])
    (n₀ := 0) (q₀ := 2) le_rfl three_pow_le_d23 (by decide) (lt_tsub_iff_right.mpr (by norm_num))

example :
    ¬ Game.SuccWithin
      (fun A n => schnorrGroups.schnorrNonceReuseWordGame n d23 3 [false] [true] A)
      (fun _ (_ : Unit) A => A = schnorrGroups.schnorrRelatedNonceWordAdversary)
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  refine schnorrGroups.not_succWithin_schnorrNonceReuseWordGame_lt
    (fun _ => d23) (fun _ => 3) (fun _ => [false]) (fun _ => [true]) (r₀ := ()) (n₀ := 0)
    rfl three_pow_le_d23 (by decide) (lt_tsub_iff_right.mpr (by norm_num))

/-! ### 5. Finite boundary probes kept in tests (`2^4 > 11` and equal-message reuse) -/

-- For `m = 4` (`2^4 = 16 > 11 = order d23`), two distinct `4`-bit challenges (`0` and `11`)
-- reduce to `0 mod 11`, so injectivity of `m`-bit challenges into `ZMod 11` fails.
example :
    ((Finset.univ : Finset (BitString 4)).filter
      fun c => (ofBits (List.ofFn c) : ZMod (schnorrGroups.order d23)) = 0).card = 2 := by
  decide

end CslibFrontierTests.Crypto.ConcreteSchnorrRsaMh
