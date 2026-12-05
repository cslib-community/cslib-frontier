/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.AOSRingSig.Concrete
public import CslibFrontier.Crypto.Protocols.FROST.Concrete
public import CslibFrontierTests.Crypto.AOSRingSig
public import CslibFrontierTests.Crypto.FROST
import CslibFrontier.Probability.PMF.Bind
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Game-Level Perfect Packaging and Attack-Boundary Tests for Ring and Threshold Signatures

Checked finite instantiations and attack/boundary refutations for
`CslibFrontier.Crypto.Protocols.AOSRingSig.Concrete` and
`CslibFrontier.Crypto.Protocols.FROST.Concrete`:

* **Instantiated vs assumed breakdown**: Both `AOSRingSig.Concrete` and `FROST.Concrete` package
  exact finite-`PMF` equalities (`ε = 0`) and algebraic extraction with zero unproven hardness
  assumptions and no time or query parameters. All ring keys, non-signer entries (including
  `(0, 1) ∉ ⟨(1, 0)⟩`), hash maps, Shamir quorums, binding factors, and distinguisher predicates are
  explicitly instantiated over `ZMod 7`, `ZMod 11`, and `ZMod 7 × ZMod 7` reusing fixtures from
  `CslibFrontierTests.Crypto.AOSRingSig` and `CslibFrontierTests.Crypto.FROST`.
* **Positive game-level checks**: Exact `PMF` equality and `0` distinguishing advantage for CDS and
  AOS ring anonymity over `ring7` and `ring2d`, FROST quorum aggregate effective-nonce uniformity on
  `quorum01`, and FROST single-signer SHVZK over `ZMod 7` and `ZMod 11`.
* **Boundary refutations and key-recovery attack**: Local unguarded `rawSignerGame` tests showing
  why `chosenSignerGame`'s key-validity guard is needed (wrong-key CDS advantage `1` and
  wrong-key AOS advantage `6 / 7`), plus FROST refutations for missing honest quorum members
  (advantage `6 / 7`), wrong verification key in SHVZK (advantage `1`), and disabled-binding
  nonce-reuse recovery (attack success probability `1`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteRingThresholdSig

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Probability
open scoped NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem half_lt_six_sevenths : (1 / 2 : ℝ≥0) < 1 - (7 : ℝ≥0)⁻¹ := by
  have hle : (7 : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub hle]
  norm_num

/-! ### 1. CDS and AOS ring-signature concrete anonymity and wrong-key refutations -/

/-- Exact `0` concrete CDS anonymity on `ring7` (`ZMod 7`, `g = 3`) for a distinguisher running
`verify` and choosing pair `(0, 2)` on message `5`. -/
theorem cdsAnonymity_ring7_zero :
    Game.IndistinguishableWithin
      (AOSRingSig.cdsAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => 3) (fun _ => AOSRingSig.toyHashCDS 7)
        (fun _ => AOSRingSig.ring7) (fun _ => AOSRingSig.sks7)
        (fun _ _ => PMF.pure ((), 5, 0, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.verify 3 (AOSRingSig.toyHashCDS 7)
          AOSRingSig.ring7 5 sig)))
        false)
      (AOSRingSig.cdsAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => 3) (fun _ => AOSRingSig.toyHashCDS 7)
        (fun _ => AOSRingSig.ring7) (fun _ => AOSRingSig.sks7)
        (fun _ _ => PMF.pure ((), 5, 0, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.verify 3 (AOSRingSig.toyHashCDS 7)
          AOSRingSig.ring7 5 sig)))
        true)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  AOSRingSig.cdsAnonymity_indistinguishableWithin _ _ _ _ _ _ _

/-- Exact `0` concrete CDS anonymity on `ring2d` (`ZMod 7 × ZMod 7`, `g2d = (1, 0)`), where
non-signer index `1` holds `(0, 1) ∉ ⟨(1, 0)⟩`, checked for signer pair `(0, 2)`. -/
theorem cdsAnonymity_ring2d_zero :
    (∀ sk : ZMod 7, AOSRingSig.ring2d 1 ≠ sk • AOSRingSig.g2d) ∧
    Game.IndistinguishableWithin
      (AOSRingSig.cdsAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7 × ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => AOSRingSig.g2d) (fun _ => AOSRingSig.toyHashCDS2d)
        (fun _ => AOSRingSig.ring2d) (fun _ => ![2, 0, 5])
        (fun _ _ => PMF.pure ((), 4, 0, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.verify AOSRingSig.g2d
          AOSRingSig.toyHashCDS2d AOSRingSig.ring2d 4 sig)))
        false)
      (AOSRingSig.cdsAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7 × ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => AOSRingSig.g2d) (fun _ => AOSRingSig.toyHashCDS2d)
        (fun _ => AOSRingSig.ring2d) (fun _ => ![2, 0, 5])
        (fun _ _ => PMF.pure ((), 4, 0, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.verify AOSRingSig.g2d
          AOSRingSig.toyHashCDS2d AOSRingSig.ring2d 4 sig)))
        true)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨by decide, AOSRingSig.cdsAnonymity_indistinguishableWithin _ _ _ _ _ _ _⟩

/-- Exact `0` concrete AOS cyclic-chain anonymity on `ring7` and `ring2d` (`(0, 1) ∉ ⟨g2d⟩`). -/
theorem aosAnonymity_ring7_and_ring2d_zero :
    Game.IndistinguishableWithin
      (AOSRingSig.aosAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => 3) (fun _ => AOSRingSig.toyHashAOS 7)
        (fun _ => AOSRingSig.ring7) (fun _ => AOSRingSig.sks7)
        (fun _ _ => PMF.pure ((), 5, 1, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.aosVerify 3 (AOSRingSig.toyHashAOS 7)
          AOSRingSig.ring7 5 sig)))
        false)
      (AOSRingSig.aosAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => 3) (fun _ => AOSRingSig.toyHashAOS 7)
        (fun _ => AOSRingSig.ring7) (fun _ => AOSRingSig.sks7)
        (fun _ _ => PMF.pure ((), 5, 1, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.aosVerify 3 (AOSRingSig.toyHashAOS 7)
          AOSRingSig.ring7 5 sig)))
        true)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (AOSRingSig.aosAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7 × ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => AOSRingSig.g2d) (fun _ => AOSRingSig.toyHashAOS2d)
        (fun _ => AOSRingSig.ring2d) (fun _ => ![2, 0, 5])
        (fun _ _ => PMF.pure ((), 4, 0, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.aosVerify AOSRingSig.g2d
          AOSRingSig.toyHashAOS2d AOSRingSig.ring2d 4 sig)))
        false)
      (AOSRingSig.aosAnonymityGame (Adversary := Unit)
        (G := fun _ => ZMod 7 × ZMod 7) (M := fun _ => ZMod 7) (St := fun _ => Unit)
        (q := fun _ => 7) (ringSize := fun _ => 3)
        (fun _ => AOSRingSig.g2d) (fun _ => AOSRingSig.toyHashAOS2d)
        (fun _ => AOSRingSig.ring2d) (fun _ => ![2, 0, 5])
        (fun _ _ => PMF.pure ((), 4, 0, 2))
        (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.aosVerify AOSRingSig.g2d
          AOSRingSig.toyHashAOS2d AOSRingSig.ring2d 4 sig)))
        true)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨AOSRingSig.aosAnonymity_indistinguishableWithin _ _ _ _ _ _ _,
   AOSRingSig.aosAnonymity_indistinguishableWithin _ _ _ _ _ _ _⟩

/-- Unguarded chosen-signer-pair challenge game used locally to show why `chosenSignerGame`'s
key-validity guard is required. -/
noncomputable def rawSignerGame {Adversary : Type*} {Sig : ℕ → Type}
    {M St : ℕ → Type} {q ringSize : ℕ → ℕ}
    (sk : ∀ n, Fin (ringSize n) → ZMod (q n))
    (signFn : ∀ n, M n → Fin (ringSize n) → ZMod (q n) → PMF (Sig n))
    (choose : Adversary → ∀ n, PMF (St n × M n × Fin (ringSize n) × Fin (ringSize n)))
    (guess : Adversary → ∀ n, St n → Sig n → PMF Bool)
    (b : Bool) (adversary : Adversary) (n : ℕ) : Game :=
  (choose adversary n).bind fun ⟨st, m, π₀, π₁⟩ =>
    (signFn n m (if b then π₁ else π₀) (sk n (if b then π₁ else π₀))).bind fun sig =>
      guess adversary n st sig

private theorem rawCDS_not_verify_of_oneMember_constOne {G M : Type} {q : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (ring : Fin 1 → G) (m : M) (sk₁ : ZMod q) (hne : ring 0 ≠ sk₁ • g)
    (r : ZMod q) (cSim sSim : {i : Fin 1 // i ≠ 0} → ZMod q) :
    ¬ AOSRingSig.verify g (fun _ _ _ => (1 : ZMod q)) ring m
        (AOSRingSig.sign g (fun _ _ _ => 1) ring m 0 sk₁ r cSim sSim) := by
  intro hver
  have heq0 := hver.left 0
  have : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun ⟨i, hi⟩ => hi (Subsingleton.elim i 0)⟩
  have hpi : AOSRingSig.signChalPi g (fun _ _ _ => 1) ring m 0 r cSim sSim = 1 := by
    simp [AOSRingSig.signChalPi]
  simp only [AOSRingSig.sign, AOSRingSig.signCommit, ↓reduceDIte, hpi, one_mul, one_smul,
    add_smul] at heq0
  exact hne (add_left_cancel heq0).symm

private theorem not_rawCDS_indistinguishableWithin_wrongKey
    {Adversary Resource : Type*} {G M St : ℕ → Type} {q : ℕ → ℕ}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, NeZero (q n)]
    [∀ n, DecidableEq (G n)]
    (g : ∀ n, G n) (ring : ∀ n, Fin 1 → G n) (sk₀ sk₁ : ∀ n, ZMod (q n))
    (choose : Adversary → ∀ n, PMF (St n × M n × Fin 1 × Fin 1))
    (guess : Adversary → ∀ n, St n → AOSRingSig.RingSig (G n) (q n) 1 → PMF Bool)
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r : Resource) (adv : Adversary) (hw : Within n₀ r adv) (hε : ε n₀ r < 1)
    (st₀ : St n₀) (m₀ : M n₀)
    (hchoose : choose adv n₀ = PMF.pure (st₀, m₀, 0, 0))
    (hguess : ∀ sig, guess adv n₀ st₀ sig =
      PMF.pure (decide (AOSRingSig.verify (g n₀) (fun _ _ _ => 1) (ring n₀) m₀ sig)))
    (hgood : ring n₀ 0 = sk₀ n₀ • g n₀) (hbad : ring n₀ 0 ≠ sk₁ n₀ • g n₀) :
    ¬ Game.IndistinguishableWithin
        (rawSignerGame (fun n i => if i = 0 then sk₀ n else sk₁ n)
          (fun n m π skπ => AOSRingSig.signDist (g n) (fun _ _ _ => 1) (ring n) m π skπ)
          choose guess false)
        (rawSignerGame (fun n i => if i = 0 then sk₁ n else sk₀ n)
          (fun n m π skπ => AOSRingSig.signDist (g n) (fun _ _ _ => 1) (ring n) m π skπ)
          choose guess true)
        Within ε := by
  intro hind
  have hle := hind n₀ r adv hw
  have hfalse : rawSignerGame (fun n i => if i = 0 then sk₀ n else sk₁ n)
      (fun n m π skπ => AOSRingSig.signDist (g n) (fun _ _ _ => 1) (ring n) m π skπ)
      choose guess false adv n₀ = PMF.pure true := by
    simp [rawSignerGame, hchoose, AOSRingSig.signDist, hguess,
      AOSRingSig.verify_sign (g n₀) (fun _ _ _ => 1) (ring n₀) m₀ 0 hgood]
  have htrue : rawSignerGame (fun n i => if i = 0 then sk₁ n else sk₀ n)
      (fun n m π skπ => AOSRingSig.signDist (g n) (fun _ _ _ => 1) (ring n) m π skπ)
      choose guess true adv n₀ = PMF.pure false := by
    simp [rawSignerGame, hchoose, AOSRingSig.signDist, hguess,
      rawCDS_not_verify_of_oneMember_constOne (g n₀) (ring n₀) m₀ (sk₁ n₀) hbad]
  rw [hfalse, htrue] at hle
  have hadv : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
    simp [Game.advantage, Game.succProbability]
  rw [hadv] at hle
  exact absurd (hle.trans_lt hε) (lt_irrefl _)

private theorem aosVerify_wrongKey_iff_zero {M : Type} {q : ℕ} [Fact q.Prime]
    (pk sk₁ : ZMod q) (m : M) (hne : pk ≠ sk₁) (r : ZMod q)
    (sSim : {i : Fin 1 // i ≠ 0} → ZMod q) :
    AOSRingSig.aosVerify (1 : ZMod q) (fun _ _ pt => pt) (fun _ => pk) m
        (AOSRingSig.aosSign (1 : ZMod q) (fun _ _ pt => pt) (fun _ => pk) m 0 sk₁ r sSim) ↔
      r = 0 := by
  have hdrop : (List.finRange 1).drop 1 = [] := by decide
  have htake : (List.finRange 1).take 0 = [] := by decide
  have hfr : List.finRange 1 = [0] := by decide
  simp only [AOSRingSig.aosVerify, AOSRingSig.aosSign, AOSRingSig.aosSeedC0,
    AOSRingSig.aosChalPi, Fin.val_zero, zero_add]
  rw [hdrop, htake, hfr]
  simp only [AOSRingSig.aosWalk, AOSRingSig.aosResp, AOSRingSig.aosStep, List.foldl_nil,
    List.foldl_cons, ↓reduceDIte, smul_eq_mul, mul_one]
  constructor
  · intro heq
    have hmul : r * (sk₁ - pk) = 0 := by linear_combination heq
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne.symm)
  · intro hr
    subst hr
    ring

private theorem succProb_eq_one_div_card {q : ℕ} [Fact q.Prime] (pk sk₁ : ZMod q)
    (hne : pk ≠ sk₁) {M : Type} (m : M) :
    Game.succProbability
        ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype ({i : Fin 1 // i ≠ 0} → ZMod q)).bind fun sSim =>
            PMF.pure (decide (AOSRingSig.aosVerify (1 : ZMod q) (fun _ _ pt => pt) (fun _ => pk) m
              (AOSRingSig.aosSign (1 : ZMod q) (fun _ _ pt => pt) (fun _ => pk) m 0 sk₁ r sSim))))
      = (q : ℝ≥0)⁻¹ := by
  have hsimp :
      ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype ({i : Fin 1 // i ≠ 0} → ZMod q)).bind fun sSim =>
          PMF.pure (decide (AOSRingSig.aosVerify (1 : ZMod q) (fun _ _ pt => pt) (fun _ => pk) m
            (AOSRingSig.aosSign (1 : ZMod q) (fun _ _ pt => pt) (fun _ => pk) m 0 sk₁ r sSim))))
        = (PMF.uniformOfFintype (ZMod q)).map (fun r => decide (r = 0)) := by
    rw [← PMF.bind_pure_comp]
    congr 1
    funext r
    trans (PMF.uniformOfFintype ({i : Fin 1 // i ≠ 0} → ZMod q)).bind fun _ =>
        PMF.pure (decide (r = 0))
    · congr 1
      funext sS
      simp [aosVerify_wrongKey_iff_zero pk sk₁ m hne r sS]
    · simp
  rw [hsimp, Game.succProbability]
  simp [PMF.map_apply, PMF.uniformOfFintype_apply, ZMod.card]

private theorem not_rawAOS_indistinguishableWithin_wrongKey
    {Adversary Resource : Type*} {M St : ℕ → Type} {q : ℕ → ℕ}
    [∀ n, Fact (q n).Prime]
    (pk sk₁ : ∀ n, ZMod (q n))
    (choose : Adversary → ∀ n, PMF (St n × M n × Fin 1 × Fin 1))
    (guess : Adversary → ∀ n, St n → AOSRingSig.CyclicSig (q n) 1 → PMF Bool)
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r : Resource) (adv : Adversary) (hw : Within n₀ r adv)
    (hε : ε n₀ r < 1 - (q n₀ : ℝ≥0)⁻¹) (st₀ : St n₀) (m₀ : M n₀)
    (hchoose : choose adv n₀ = PMF.pure (st₀, m₀, 0, 0))
    (hguess : ∀ sig, guess adv n₀ st₀ sig =
      PMF.pure (decide (AOSRingSig.aosVerify (1 : ZMod (q n₀)) (fun _ _ pt => pt)
        (fun _ => pk n₀) m₀ sig)))
    (hne : pk n₀ ≠ sk₁ n₀) :
    ¬ Game.IndistinguishableWithin
        (rawSignerGame (fun n _ => pk n)
          (fun n m π skπ => AOSRingSig.aosSignDist (1 : ZMod (q n)) (fun _ _ pt => pt)
            (fun _ => pk n) m π skπ) choose guess false)
        (rawSignerGame (fun n _ => sk₁ n)
          (fun n m π skπ => AOSRingSig.aosSignDist (1 : ZMod (q n)) (fun _ _ pt => pt)
            (fun _ => pk n) m π skπ) choose guess true)
        Within ε := by
  intro hind
  have hle := hind n₀ r adv hw
  have hfalse : rawSignerGame (fun n _ => pk n)
      (fun n m π skπ => AOSRingSig.aosSignDist (1 : ZMod (q n)) (fun _ _ pt => pt)
        (fun _ => pk n) m π skπ) choose guess false adv n₀ = PMF.pure true := by
    have hgood : (fun _ : Fin 1 => pk n₀) 0 = pk n₀ • (1 : ZMod (q n₀)) := by simp
    simp [rawSignerGame, hchoose, AOSRingSig.aosSignDist, hguess,
      AOSRingSig.aosVerify_aosSign (1 : ZMod (q n₀)) (fun _ _ pt => pt) (fun _ => pk n₀) m₀ 0
        hgood]
  have htrue : rawSignerGame (fun n _ => sk₁ n)
      (fun n m π skπ => AOSRingSig.aosSignDist (1 : ZMod (q n)) (fun _ _ pt => pt)
        (fun _ => pk n) m π skπ) choose guess true adv n₀ =
      (PMF.uniformOfFintype (ZMod (q n₀))).bind fun r₀ =>
        (PMF.uniformOfFintype ({i : Fin 1 // i ≠ 0} → ZMod (q n₀))).bind fun sS =>
          PMF.pure (decide (AOSRingSig.aosVerify (1 : ZMod (q n₀)) (fun _ _ pt => pt)
            (fun _ => pk n₀) m₀
            (AOSRingSig.aosSign (1 : ZMod (q n₀)) (fun _ _ pt => pt) (fun _ => pk n₀) m₀ 0
              (sk₁ n₀) r₀ sS))) := by
    simp [rawSignerGame, hchoose, AOSRingSig.aosSignDist, hguess]
  rw [hfalse, htrue] at hle
  have hsp2 : Game.succProbability
      ((PMF.uniformOfFintype (ZMod (q n₀))).bind fun r₀ =>
        (PMF.uniformOfFintype ({i : Fin 1 // i ≠ 0} → ZMod (q n₀))).bind fun sS =>
          PMF.pure (decide (AOSRingSig.aosVerify (1 : ZMod (q n₀)) (fun _ _ pt => pt)
            (fun _ => pk n₀) m₀
            (AOSRingSig.aosSign (1 : ZMod (q n₀)) (fun _ _ pt => pt) (fun _ => pk n₀) m₀ 0
              (sk₁ n₀) r₀ sS)))) = (q n₀ : ℝ≥0)⁻¹ :=
    succProb_eq_one_div_card (pk n₀) (sk₁ n₀) hne m₀
  have hq : (q n₀ : ℝ≥0)⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ≥0) ≤ q n₀ := by exact_mod_cast (Fact.out (p := (q n₀).Prime)).one_lt.le
    exact inv_le_one_of_one_le₀ h1
  have hadv : Game.advantage (PMF.pure true)
      ((PMF.uniformOfFintype (ZMod (q n₀))).bind fun r₀ =>
        (PMF.uniformOfFintype ({i : Fin 1 // i ≠ 0} → ZMod (q n₀))).bind fun sS =>
          PMF.pure (decide (AOSRingSig.aosVerify (1 : ZMod (q n₀)) (fun _ _ pt => pt)
            (fun _ => pk n₀) m₀
            (AOSRingSig.aosSign (1 : ZMod (q n₀)) (fun _ _ pt => pt) (fun _ => pk n₀) m₀ 0
              (sk₁ n₀) r₀ sS)))) = 1 - (q n₀ : ℝ≥0)⁻¹ := by
    rw [Game.advantage, NNReal.nndist_eq, Game.succProbability, hsp2]
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
    exact max_eq_left (tsub_eq_zero_of_le hq ▸ bot_le)
  rw [hadv] at hle
  exact absurd (hle.trans_lt hε) (lt_irrefl _)

/-- Boundary refutation for unguarded CDS challenge over `ZMod 7`: valid key `2` (`ring 0 = 6`)
vs mismatched key `5` (`5 • 3 = 1 ≠ 6`) yields distinguishing advantage `1 > 1 / 2`, showing why
`chosenSignerGame` requires the key-validity guard. -/
theorem cdsRawChallenge_wrongKey_zmod7_refuted :
    ¬ Game.IndistinguishableWithin
        (rawSignerGame (Adversary := Unit) (M := fun _ => ZMod 7)
          (St := fun _ => Unit) (q := fun _ => 7) (ringSize := fun _ => 1)
          (fun _ i => if i = 0 then 2 else 5)
          (fun _ m π skπ => AOSRingSig.signDist (3 : ZMod 7) (fun _ _ _ => 1)
            (fun _ => (2 : ZMod 7) • (3 : ZMod 7)) m π skπ)
          (fun _ _ => PMF.pure ((), 5, 0, 0))
          (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.verify (3 : ZMod 7) (fun _ _ _ => 1)
            (fun _ => (2 : ZMod 7) • (3 : ZMod 7)) 5 sig)))
          false)
        (rawSignerGame (Adversary := Unit) (M := fun _ => ZMod 7)
          (St := fun _ => Unit) (q := fun _ => 7) (ringSize := fun _ => 1)
          (fun _ i => if i = 0 then 5 else 2)
          (fun _ m π skπ => AOSRingSig.signDist (3 : ZMod 7) (fun _ _ _ => 1)
            (fun _ => (2 : ZMod 7) • (3 : ZMod 7)) m π skπ)
          (fun _ _ => PMF.pure ((), 5, 0, 0))
          (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.verify (3 : ZMod 7) (fun _ _ _ => 1)
            (fun _ => (2 : ZMod 7) • (3 : ZMod 7)) 5 sig)))
          true)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_rawCDS_indistinguishableWithin_wrongKey (G := fun _ => ZMod 7)
    (M := fun _ => ZMod 7) (St := fun _ => Unit) (q := fun _ => 7)
    (fun _ => 3) (fun _ _ => (2 : ZMod 7) • (3 : ZMod 7)) (fun _ => 2) (fun _ => 5)
    (fun _ _ => PMF.pure ((), 5, 0, 0))
    (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.verify (3 : ZMod 7) (fun _ _ _ => 1)
      (fun _ => (2 : ZMod 7) • (3 : ZMod 7)) 5 sig)))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 () () trivial
    (by norm_num) () 5 rfl (fun _ => rfl) rfl (by decide)

/-- Boundary refutation for unguarded AOS challenge over `ZMod 7`: valid key `4` vs wrong key
`1` with identity chain hash achieves distinguishing advantage `6 / 7 > 1 / 2`. -/
theorem aosRawChallenge_wrongKey_zmod7_refuted :
    ¬ Game.IndistinguishableWithin
        (rawSignerGame (Adversary := Unit) (M := fun _ => ZMod 7)
          (St := fun _ => Unit) (q := fun _ => 7) (ringSize := fun _ => 1)
          (fun _ _ => 4)
          (fun _ m π skπ => AOSRingSig.aosSignDist (1 : ZMod 7) (fun _ _ pt => pt)
            (fun _ => 4) m π skπ)
          (fun _ _ => PMF.pure ((), 5, 0, 0))
          (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.aosVerify (1 : ZMod 7) (fun _ _ pt => pt)
            (fun _ => 4) 5 sig)))
          false)
        (rawSignerGame (Adversary := Unit) (M := fun _ => ZMod 7)
          (St := fun _ => Unit) (q := fun _ => 7) (ringSize := fun _ => 1)
          (fun _ _ => 1)
          (fun _ m π skπ => AOSRingSig.aosSignDist (1 : ZMod 7) (fun _ _ pt => pt)
            (fun _ => 4) m π skπ)
          (fun _ _ => PMF.pure ((), 5, 0, 0))
          (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.aosVerify (1 : ZMod 7) (fun _ _ pt => pt)
            (fun _ => 4) 5 sig)))
          true)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_rawAOS_indistinguishableWithin_wrongKey (M := fun _ => ZMod 7)
    (St := fun _ => Unit) (q := fun _ => 7)
    (fun _ => 4) (fun _ => 1) (fun _ _ => PMF.pure ((), 5, 0, 0))
    (fun _ _ _ sig => PMF.pure (decide (AOSRingSig.aosVerify (1 : ZMod 7) (fun _ _ pt => pt)
      (fun _ => 4) 5 sig)))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 () () trivial
    half_lt_six_sevenths () 5 rfl (fun _ => rfl) (by decide)

/-! ### 2. FROST concrete quorum nonce uniformity, SHVZK, and nonce-reuse extraction -/

/-- Exact `0` concrete aggregate effective-nonce uniformity on `quorum01 = {0, 1}` over `ZMod 7`
with honest participant `0` (`other := nonces7`, `ρ := rho7A`). -/
theorem frostAggNonce_quorum01_zmod7_zero :
    Game.IndistinguishableWithin
      (FROST.frostAggNonceRealGame (Adversary := Unit) (Party := fun _ => Fin 3)
        (q := fun _ => 7) (fun _ => FROST.quorum01) (fun _ => 0)
        (fun _ => FROST.nonces7) (fun _ => FROST.rho7A)
        (fun _ _ x => PMF.pure (decide (x = 0))))
      (FROST.frostAggNonceIdealGame (Adversary := Unit) (q := fun _ => 7)
        (fun _ _ x => PMF.pure (decide (x = 0))))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  FROST.frostAggNonce_indistinguishableWithin _ _ (fun _ => by decide) _ _ _ _

/-- Non-vacuity refutation when no honest participant lies in `quorum01 = {0, 1}`
(`h = 2 ∉ {0, 1}`): the aggregate nonce is fixed, yielding advantage `6 / 7 > 1 / 2` over
`ZMod 7`. -/
theorem frostAggNonce_noHonest_zmod7_refuted :
    ¬ Game.IndistinguishableWithin
        (FROST.frostAggNonceRealGame (Adversary := Unit) (Party := fun _ => Fin 3)
          (q := fun _ => 7) (fun _ => FROST.quorum01) (fun _ => 2)
          (fun _ => FROST.nonces7) (fun _ => FROST.rho7A)
          (fun _ _ x => PMF.pure (decide (x =
            FROST.aggEffectiveNonce FROST.quorum01 FROST.nonces7 FROST.rho7A))))
        (FROST.frostAggNonceIdealGame (Adversary := Unit) (q := fun _ => 7)
          (fun _ _ x => PMF.pure (decide (x =
            FROST.aggEffectiveNonce FROST.quorum01 FROST.nonces7 FROST.rho7A))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  FROST.not_frostAggNonce_indistinguishableWithin_noHonest
    (fun _ => FROST.quorum01) (fun _ => 2) (fun _ => FROST.nonces7) (fun _ => FROST.rho7A)
    (fun _ _ x => PMF.pure (decide (x =
      FROST.aggEffectiveNonce FROST.quorum01 FROST.nonces7 FROST.rho7A)))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 () () trivial
    (by decide) (by omega) half_lt_six_sevenths _ rfl (fun _ => rfl)

/-- Exact `0` concrete fixed-challenge single-signer SHVZK over `ZMod 7` (`g = 1`) and
`ZMod 11` (`g = 2`). -/
theorem frostShareSHVZK_zmod7_and_zmod11_zero :
    Game.IndistinguishableWithin
      (FROST.frostShareRealGame (Adversary := Unit) (G := fun _ => ZMod 7) (q := fun _ => 7)
        (fun _ => 1) (fun _ => FROST.rho7A 0) (fun _ => FROST.lam01Mod7 0)
        (fun _ => FROST.shares7 0) (fun _ => FROST.hSig7 FROST.groupR01Mod7 5 0)
        (fun _ _ tr => PMF.pure (decide (FROST.verifyShare (1 : ZMod 7) tr.commit
          (FROST.rho7A 0) (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0)
          (FROST.vk7 0) tr.z))))
      (FROST.frostShareSimGame (Adversary := Unit) (G := fun _ => ZMod 7) (q := fun _ => 7)
        (fun _ => 1) (fun _ => FROST.vk7 0) (fun _ => FROST.rho7A 0)
        (fun _ => FROST.lam01Mod7 0) (fun _ => FROST.hSig7 FROST.groupR01Mod7 5 0)
        (fun _ _ tr => PMF.pure (decide (FROST.verifyShare (1 : ZMod 7) tr.commit
          (FROST.rho7A 0) (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0)
          (FROST.vk7 0) tr.z))))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (FROST.frostShareRealGame (Adversary := Unit) (G := fun _ => ZMod 11) (q := fun _ => 11)
        (fun _ => 2) (fun _ => FROST.rho11 2) (fun _ => FROST.lam02Mod11 2)
        (fun _ => FROST.shares11 2) (fun _ => FROST.hSig11 FROST.groupR02Mod11 3 1)
        (fun _ _ tr => PMF.pure (decide (FROST.verifyShare (2 : ZMod 11) tr.commit
          (FROST.rho11 2) (FROST.lam02Mod11 2) (FROST.hSig11 FROST.groupR02Mod11 3 1)
          (FROST.shares11 2 • (2 : ZMod 11)) tr.z))))
      (FROST.frostShareSimGame (Adversary := Unit) (G := fun _ => ZMod 11) (q := fun _ => 11)
        (fun _ => 2) (fun _ => FROST.shares11 2 • (2 : ZMod 11)) (fun _ => FROST.rho11 2)
        (fun _ => FROST.lam02Mod11 2) (fun _ => FROST.hSig11 FROST.groupR02Mod11 3 1)
        (fun _ _ tr => PMF.pure (decide (FROST.verifyShare (2 : ZMod 11) tr.commit
          (FROST.rho11 2) (FROST.lam02Mod11 2) (FROST.hSig11 FROST.groupR02Mod11 3 1)
          (FROST.shares11 2 • (2 : ZMod 11)) tr.z))))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨FROST.frostShareSHVZK_indistinguishableWithin _ _ _ _ _ _ (fun _ => rfl) _ _,
   FROST.frostShareSHVZK_indistinguishableWithin _ _ _ _ _ _ (fun _ => rfl) _ _⟩

/-- Non-vacuity refutation for FROST single-signer SHVZK when the verification key mismatches
`vk' = vk7 0 + 1 ≠ shares7 0 • 1`: `verifyShare` achieves advantage `1 > 1 / 2` over `ZMod 7`. -/
theorem frostShareSHVZK_badVk_zmod7_refuted :
    ¬ Game.IndistinguishableWithin
        (FROST.frostShareRealGame (Adversary := Unit) (G := fun _ => ZMod 7) (q := fun _ => 7)
          (fun _ => 1) (fun _ => FROST.rho7A 0) (fun _ => FROST.lam01Mod7 0)
          (fun _ => FROST.shares7 0) (fun _ => FROST.hSig7 FROST.groupR01Mod7 5 0)
          (fun _ _ tr => PMF.pure (decide (FROST.verifyShare (1 : ZMod 7) tr.commit
            (FROST.rho7A 0) (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0)
            (FROST.vk7 0 + 1) tr.z))))
        (FROST.frostShareSimGame (Adversary := Unit) (G := fun _ => ZMod 7) (q := fun _ => 7)
          (fun _ => 1) (fun _ => FROST.vk7 0 + 1) (fun _ => FROST.rho7A 0)
          (fun _ => FROST.lam01Mod7 0) (fun _ => FROST.hSig7 FROST.groupR01Mod7 5 0)
          (fun _ _ tr => PMF.pure (decide (FROST.verifyShare (1 : ZMod 7) tr.commit
            (FROST.rho7A 0) (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0)
            (FROST.vk7 0 + 1) tr.z))))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  FROST.not_frostShareSHVZK_indistinguishableWithin_badVk
    (fun _ => 1) (fun _ => FROST.vk7 0 + 1) (fun _ => FROST.rho7A 0)
    (fun _ => FROST.lam01Mod7 0) (fun _ => FROST.shares7 0)
    (fun _ => FROST.hSig7 FROST.groupR01Mod7 5 0)
    (fun _ _ tr => PMF.pure (decide (FROST.verifyShare (1 : ZMod 7) tr.commit
      (FROST.rho7A 0) (FROST.lam01Mod7 0) (FROST.hSig7 FROST.groupR01Mod7 5 0)
      (FROST.vk7 0 + 1) tr.z)))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 () () trivial
    (by norm_num) (by decide) (by decide) (fun _ => rfl)

/-- Concrete FROST key-share recovery refutation with disabled binding (`ρ = 0`) over `ZMod 7`:
reusing `d` across challenges `1 ≠ 4` lets the algebraic extractor recover `shares7 0` with
probability `1 > 1 / 2`. -/
theorem frostNonceReuse_zmod7_extracted :
    ¬ Game.SuccWithin
        (FROST.frostShareRecoveryGame (Adversary := Unit) (q := fun _ => 7)
          (fun _ => 5) (fun _ => 4) (fun _ => 0) (fun _ => 0)
          (fun _ => FROST.lam01Mod7 0) (fun _ => FROST.shares7 0) (fun _ => 1) (fun _ => 4)
          (fun _ _ z₁ z₂ => PMF.pure ((z₁ - z₂) * (FROST.lam01Mod7 0 * (1 - 4))⁻¹)))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  FROST.not_frostShareUnrecoverable_of_effectiveNonce_eq
    (fun _ => 5) (fun _ => 4) (fun _ => 0) (fun _ => 0)
    (fun _ => FROST.lam01Mod7 0) (fun _ => FROST.shares7 0) (fun _ => 1) (fun _ => 4)
    (fun _ _ z₁ z₂ => PMF.pure ((z₁ - z₂) * (FROST.lam01Mod7 0 * (1 - 4))⁻¹))
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) 0 () () trivial
    (by norm_num) (by decide) (by decide) (by decide) (fun _ _ => rfl)

end CslibFrontierTests.Crypto.ConcreteRingThresholdSig
