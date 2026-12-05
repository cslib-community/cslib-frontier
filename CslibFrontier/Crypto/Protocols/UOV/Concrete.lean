/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UOV.Attacks
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign

/-!
# Concrete security bounds and query-bounded attacks for UOV and trapdoor hash-and-sign

This module bridges the finite classical-ROM hash-and-sign bounds of
`CslibFrontier/Crypto/Protocols/UOV/HashAndSign.lean` and the explicit rescaling and zero-target
attack programs of `CslibFrontier/Crypto/Protocols/UOV/Attacks.lean` into the concrete security
predicates `Game.SuccWithin` and `Game.IndistinguishableWithin`.

## Scope and model boundaries

* **Conditional finite-transfer scope for salted hash-and-sign.** The salted ROM EUF-CMA bounds
  (`saltedRomWorld_succWithin_of_inv_le`, `saltedEufCma_pureCoins_succWithin_of_inv_le`) are
  intermediate finite-transfer step helpers for typed `ProbOracleComp` / pure-coin
  `ROMSignature.Forger` adversaries with explicit signing and hash call budgets `(q_S, q_H)`.
  `withinPSQueries_saltedPSDistinguisher` discharges the `q_S`-query preimage-simulatability
  (`PS`) budget via `saltedPSDistinguisher_queryBound` against `Game.IndistinguishableWithin` on
  `WithinPSDistinguisherQueries`, while preimage resistance (`INV`) is taken as an explicit finite
  bound on `saltedInverter` without claiming polynomial-time Turing-machine efficiency in this
  typed layer (tracked in #7068; round-3 UOV signing/retry bounds remain in #4987 and #5219).
* **Certified `1`-query and `0`-query concrete refutations.** Without fresh-target protection, an
  unqueried structured-message binding, or message hashing, `rescaleAttack` (`1` query) and
  `rawZeroForger` (`0` queries) achieve success probability `1`, refuting `Game.SuccWithin` over
  arbitrary resource predicates `Within` admitting those explicit programs whenever `ε < 1`, as
  well as explicit query-bounded classes (`WithinFreshTargetQueries`, `WithinZeroOpeningQueries`,
  `WithinRawUOVForgerQueries`).

## Main definitions

* `Cslib.Crypto.UOV.HashAndSign.SaltedProbForgerFamily`, `SaltedDetForgerFamily`,
  `PSDistinguisherFamily`: parameter-indexed forger and `PS`-distinguisher families.
* `Cslib.Crypto.UOV.HashAndSign.WithinSaltedForgerCalls`, `WithinDetSaltedForgerCalls`,
  `WithinPSDistinguisherQueries`: call-budget resource predicates for `(q_S, q_H)` forgers and
  `q`-query `PS` distinguishers.
* `Cslib.Crypto.UOV.freshTargetGame`, `Cslib.Crypto.UOV.zeroOpeningGame`: concrete unqueried-target
  and fixed-zero-opening homogeneous preimage attack games matching
  `CslibFrontier/Crypto/Protocols/UOV/Attacks.lean`.
* `Cslib.Crypto.UOV.WithinFreshTargetQueries`, `Cslib.Crypto.UOV.WithinZeroOpeningQueries`,
  `Cslib.Crypto.UOV.WithinRawUOVForgerQueries`: query-count resource predicates for the raw and
  structured preimage games.

## Main results

* `Cslib.Crypto.UOV.HashAndSign.withinPSQueries_saltedPSDistinguisher`: `WithinSaltedForgerCalls`
  transfers `(q_S, q_H)` forger budgets to `q_S`-query `WithinPSDistinguisherQueries`.
* `Cslib.Crypto.UOV.HashAndSign.saltedRomWorld_succWithin_of_inv_le`,
  `saltedEufCma_pureCoins_succWithin_of_inv_le`: conditional `Game.SuccWithin` EUF-CMA bounds
  for salted hash-and-sign with `(q_H + 1)` `INV` loss, `q_S`-query `PS` advantage, and
  `(q_S * q_H + q_S.choose 2) / |Salt|` salt-collision slack.
* `Cslib.Crypto.UOV.not_succWithin_freshTarget_of_admits`,
  `not_succWithin_freshTarget_withinQueries`: `1`-query rescaling refutation of the
  unqueried-target preimage game over arbitrary `Within` and `WithinFreshTargetQueries` (`q ≥ 1`).
* `Cslib.Crypto.UOV.not_succWithin_zeroOpening_of_admits`,
  `not_succWithin_zeroOpening_withinQueries`: `1`-query rescaling refutation of the
  zero-opening structured target game when both blocks vanish at zero (`q ≥ 1`).
* `Cslib.Crypto.UOV.not_succWithin_rawUovEufCma_of_admits`,
  `not_succWithin_rawUovEufCma_withinQueries`: `0`-query refutation of raw target EUF-CMA on
  `idealRawScheme` over arbitrary `Within` and `WithinRawUOVForgerQueries`.
-/

public section

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Probability
open scoped ENNReal NNReal

namespace Cslib.Crypto.UOV.HashAndSign

section SaltedConcrete

variable {PK SK M Target Preimage Salt : ℕ → Type}

/-- Parameter-indexed family of probabilistic ROM forgers against salted hash-and-sign. -/
abbrev SaltedProbForgerFamily (PK M Target Preimage Salt : ℕ → Type) : Type :=
  ∀ n, PK n → ProbOracleComp
    (ROMSignature.ForgerSpec (M n) (M n × Salt n) (Salt n × Option (Preimage n)) (Target n))
    (M n × (Salt n × Option (Preimage n)))

/-- Parameter-indexed family of explicit-coin `ROMSignature.Forger`s against salted
hash-and-sign. -/
abbrev SaltedDetForgerFamily (PK M Target Preimage Salt : ℕ → Type) : Type 1 :=
  ∀ n, ROMSignature.Forger (PK n) (M n) (Salt n × Option (Preimage n)) (M n × Salt n) (Target n)

/-- Parameter-indexed family of preimage-simulatability (`PS`) distinguishers. -/
abbrev PSDistinguisherFamily (PK Target Preimage : ℕ → Type) : Type :=
  ∀ n, PSDistinguisher (PK n) (Target n) (Preimage n)

/-- Call-budget predicate for `SaltedProbForgerFamily`: at parameter `n`, `forger n` makes at most
`r.1` signing queries and `r.2` direct random-oracle queries on every path. -/
@[expose] def WithinSaltedForgerCalls (n : ℕ) (r : ℕ × ℕ)
    (forger : SaltedProbForgerFamily PK M Target Preimage Salt) : Prop :=
  ProbForgerCallBounded (forger n) r.1 r.2

/-- Call-budget predicate for deterministic pure-coin `SaltedDetForgerFamily`: at parameter `n`,
`forger n` satisfies `CallBounded r.1 r.2` and draws a deterministic coin value. -/
@[expose] def WithinDetSaltedForgerCalls (n : ℕ) (r : ℕ × ℕ)
    (forger : SaltedDetForgerFamily PK M Target Preimage Salt) : Prop :=
  (forger n).CallBounded r.1 r.2 ∧ ∃ c : (forger n).Coins, (forger n).coins = PMF.pure c

/-- Query-budget predicate for `PSDistinguisherFamily`: at parameter `n`, `D n pk` makes at most
`q` queries to the `PS` sampling oracle for every public key `pk`. -/
@[expose] def WithinPSDistinguisherQueries (n q : ℕ)
    (D : PSDistinguisherFamily PK Target Preimage) : Prop :=
  ∀ pk, (D n pk).IsQueryBounded q

/-- `saltedPSDistinguisher` transfers `(q_S, q_H)` forger budgets to `q_S`-query
`WithinPSDistinguisherQueries`, independently of `q_H`. -/
theorem withinPSQueries_saltedPSDistinguisher
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Salt n)] [∀ n, DecidableEq (Target n)]
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (Target n)] [∀ n, Nonempty (Target n)]
    (sys : ∀ n, TrapdoorPreimageSystem (PK n) (SK n) (Target n) (Preimage n))
    {n q_S q_H : ℕ} {forger : SaltedProbForgerFamily PK M Target Preimage Salt}
    (hforger : WithinSaltedForgerCalls n (q_S, q_H) forger) :
    WithinPSDistinguisherQueries n q_S
      (fun m => saltedPSDistinguisher (sys m) (Salt m) (forger m)) :=
  fun pk => saltedPSDistinguisher_queryBound (sys n) (forger n) hforger pk

/-- **Conditional finite-transfer step helper** (`Game.SuccWithin`) for `saltedScheme` in
`ROMSignature.worldGame` (intermediate helper under `policy/statements.md` rule 2; does not
establish Turing-machine efficiency of `saltedInverter`, tracked in #7068): given an `INV`
success bound `εInv` on `saltedInverter` for every `(r.1, r.2)`-call-bounded forger and a concrete
`Game.IndistinguishableWithin` bound `εPS` against `q_S`-query `PS` distinguishers
(`WithinPSDistinguisherQueries`), every `(q_S, q_H)`-call-bounded forger wins `worldGame` with
probability at most
`(q_H + 1) * εInv n (q_S, q_H) + εPS n q_S + (q_S * q_H + q_S.choose 2) / |Salt n|`. -/
theorem saltedRomWorld_succWithin_of_inv_le
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Salt n)] [∀ n, DecidableEq (Target n)]
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (Target n)] [∀ n, Nonempty (Target n)] [∀ n, Finite (Preimage n)]
    (sys : ∀ n, TrapdoorPreimageSystem (PK n) (SK n) (Target n) (Preimage n))
    {εInv : ℕ → ℕ × ℕ → ℝ≥0} {εPS : ℕ → ℕ → ℝ≥0}
    (hInv : ∀ n r (forger : SaltedProbForgerFamily PK M Target Preimage Salt),
      WithinSaltedForgerCalls n r forger →
        Experiment.succProbability
          (Signature.targetExperiment (sys n).toRawScheme
            (fun _ => ProbComp.uniform (Target n))
            (saltedInverter (sys n) (Salt n) r.2 (forger n))) ≤ εInv n r)
    (hPS : Game.IndistinguishableWithin
      (fun (D : PSDistinguisherFamily PK Target Preimage) n =>
        ProbComp.eval (psExperimentReal (sys n) (D n)))
      (fun (D : PSDistinguisherFamily PK Target Preimage) n =>
        ProbComp.eval (psExperimentSim (sys n) (D n)))
      WithinPSDistinguisherQueries εPS) :
    Game.SuccWithin
      (fun (forger : SaltedProbForgerFamily PK M Target Preimage Salt) n =>
        ROMSignature.worldGame (saltedScheme (sys n) (Salt n)) (forger n) eufCmaAccept)
      WithinSaltedForgerCalls
      (fun n r =>
        (r.2 + 1 : ℝ≥0) * εInv n r + εPS n r.1 +
          ((r.1 * r.2 + r.1.choose 2 : ℕ) : ℝ≥0) * (Fintype.card (Salt n) : ℝ≥0)⁻¹) := by
  intro n r forger hw
  have hle := saltedRomWorldEufCma_succProbability_le (sys n) (forger n) hw
  have hps_q : WithinPSDistinguisherQueries n r.1
      (fun m => saltedPSDistinguisher (sys m) (Salt m) (forger m)) :=
    withinPSQueries_saltedPSDistinguisher sys hw
  have hps_b :
      Experiment.advantage
        (psExperimentReal (sys n) (saltedPSDistinguisher (sys n) (Salt n) (forger n)))
        (psExperimentSim (sys n) (saltedPSDistinguisher (sys n) (Salt n) (forger n))) ≤
      εPS n r.1 :=
    hPS n r.1 (fun m => saltedPSDistinguisher (sys m) (Salt m) (forger m)) hps_q
  refine hle.trans (add_le_add (add_le_add ?_ hps_b) le_rfl)
  exact mul_le_mul_of_nonneg_left (hInv n r forger hw) zero_le

/-- **Conditional finite-transfer step helper** (`Game.SuccWithin`) for `saltedScheme` in
`ROMSignature.eufCmaGame` over deterministic pure-coin `ROMSignature.Forger`s
(`WithinDetSaltedForgerCalls`), bridging via `probForgerCallBounded_liftOracleForger` to
`saltedRomWorld_succWithin_of_inv_le`. -/
theorem saltedEufCma_pureCoins_succWithin_of_inv_le
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Salt n)] [∀ n, DecidableEq (Target n)]
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (Target n)] [∀ n, Nonempty (Target n)] [∀ n, Finite (Preimage n)]
    (sys : ∀ n, TrapdoorPreimageSystem (PK n) (SK n) (Target n) (Preimage n))
    {εInv : ℕ → ℕ × ℕ → ℝ≥0} {εPS : ℕ → ℕ → ℝ≥0}
    (hInv : ∀ n r (forger : SaltedProbForgerFamily PK M Target Preimage Salt),
      WithinSaltedForgerCalls n r forger →
        Experiment.succProbability
          (Signature.targetExperiment (sys n).toRawScheme
            (fun _ => ProbComp.uniform (Target n))
            (saltedInverter (sys n) (Salt n) r.2 (forger n))) ≤ εInv n r)
    (hPS : Game.IndistinguishableWithin
      (fun (D : PSDistinguisherFamily PK Target Preimage) n =>
        ProbComp.eval (psExperimentReal (sys n) (D n)))
      (fun (D : PSDistinguisherFamily PK Target Preimage) n =>
        ProbComp.eval (psExperimentSim (sys n) (D n)))
      WithinPSDistinguisherQueries εPS) :
    Game.SuccWithin
      (fun (A : SaltedDetForgerFamily PK M Target Preimage Salt) n =>
        ROMSignature.eufCmaGame (saltedScheme (sys n) (Salt n)) (A n))
      WithinDetSaltedForgerCalls
      (fun n r =>
        (r.2 + 1 : ℝ≥0) * εInv n r + εPS n r.1 +
          ((r.1 * r.2 + r.1.choose 2 : ℕ) : ℝ≥0) * (Fintype.card (Salt n) : ℝ≥0)⁻¹) := by
  intro n r A ⟨hcb, c, hc⟩
  let lifted : SaltedProbForgerFamily PK M Target Preimage Salt := fun m pk =>
    let cm : (A m).Coins :=
      if h : m = n then h ▸ c else Classical.choose (A m).coins.support_nonempty
    ROMSignature.liftOracleForger ((A m).forge pk cm)
  have hlifted_eq : lifted n = fun pk => ROMSignature.liftOracleForger ((A n).forge pk c) := by
    funext pk
    simp only [lifted, ↓reduceDIte]
  have hforger_cb : WithinSaltedForgerCalls n r lifted := by
    rw [WithinSaltedForgerCalls, hlifted_eq]
    exact probForgerCallBounded_liftOracleForger hcb c
  have hgame :
      ROMSignature.eufCmaGame (saltedScheme (sys n) (Salt n)) (A n) =
        ROMSignature.worldGame (saltedScheme (sys n) (Salt n)) (lifted n) eufCmaAccept := by
    rw [eufCmaGame_eq_worldGame_liftForger (saltedScheme (sys n) (Salt n)) (A n) (pure c)
      (by simp [hc]), ROMSignature.worldGame, ROMSignature.worldGame]
    congr 1
    funext ⟨pk, sk⟩
    rw [ROMSignature.eval_world_worldRealize, ROMSignature.eval_world_worldRealize]
    have hl : (liftForger (A n) (pure c) pk) = lifted n pk := by
      simp only [liftForger, hlifted_eq, ProbOracleComp.sample_pure, pure_bind]
    rw [hl]
  dsimp only
  rw [hgame]
  exact saltedRomWorld_succWithin_of_inv_le sys hInv hPS n r lifted hforger_cb

end SaltedConcrete

end Cslib.Crypto.UOV.HashAndSign

namespace Cslib.Crypto.UOV

/-! ### Concrete `1`-query and `0`-query `Game.SuccWithin` refutations -/

section FreshTargetRefutation

variable {K : Type} [Field K] {X Y : ℕ → Type}
variable [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
variable [∀ n, AddCommGroup (Y n)] [∀ n, Module K (Y n)] [∀ n, DecidableEq (Y n)]

/-- Family of `1`-stage preimage-oracle programs returning `X n` after querying `Y n`. -/
abbrev RawTargetOracleAdversary (X Y : ℕ → Type) : Type :=
  ∀ n, ProbOracleComp (fun _ : Y n => X n) (X n)

/-- Unqueried-target preimage game matching `rescaleAttack_freshTarget`: `A n` succeeds iff its
output maps under `P n` to `y n`, `y n` was never queried, and `A n` logged `1` call. -/
@[expose] noncomputable def freshTargetGame
    (P : ∀ n, QuadraticMap K (X n) (Y n)) (y : ∀ n, Y n)
    (oracle : ∀ n, Y n → ProbComp (X n))
    (A : RawTargetOracleAdversary X Y) (n : ℕ) : Game :=
  (ProbComp.eval ((A n).runLog (oracle n))).map fun result =>
    decide (P n result.1 = y n ∧ y n ∉ result.2.map Prod.fst ∧ result.2.length = 1)

/-- Query-count resource predicate for `RawTargetOracleAdversary`. -/
@[expose] def WithinFreshTargetQueries (n q : ℕ)
    (A : RawTargetOracleAdversary X Y) : Prop :=
  (A n).IsQueryBounded q

/-- For any nonzero field scalar `a` with `a^2 ≠ 1`, nonzero target `y n`, and locally correct
preimage oracle at `(a * a)⁻¹ • y n`, `rescaleAttack` refutes `Game.SuccWithin` over arbitrary
`Within` admitting it whenever `ε n r < 1`. -/
theorem not_succWithin_freshTarget_of_admits
    (P : ∀ n, QuadraticMap K (X n) (Y n)) (a : K) (ha : a ≠ 0) (hsquare : a * a ≠ 1)
    (y : ∀ n, Y n) (oracle : ∀ n, Y n → ProbComp (X n))
    {Resource : Type*} {Within : ℕ → Resource → RawTargetOracleAdversary X Y → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hy : y n ≠ 0)
    (hanswer : ∀ ans ∈ (ProbComp.eval (oracle n ((a * a)⁻¹ • y n))).support,
      P n ans = (a * a)⁻¹ • y n)
    (hA : Within n r (fun m => rescaleAttack a ((a * a)⁻¹ • y m)))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (freshTargetGame P y oracle) Within ε := by
  intro hsucc
  have hbound := hsucc n r (fun m => rescaleAttack a ((a * a)⁻¹ • y m)) hA
  have hwin : freshTargetGame P y oracle (fun m => rescaleAttack a ((a * a)⁻¹ • y m)) n =
      PMF.pure true :=
    rescaleAttack_freshTarget (P n) a (y n) ha hsquare hy (oracle n) hanswer
  rw [hwin] at hbound
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hbound
  exact not_lt_of_ge hbound hε

/-- Certified `1`-query `WithinFreshTargetQueries` refutation of `freshTargetGame` for all query
budgets `q ≥ 1` with `ε n q < 1`, discharged by `rescaleAttack_queryBound`. -/
theorem not_succWithin_freshTarget_withinQueries
    (P : ∀ n, QuadraticMap K (X n) (Y n)) (a : K) (ha : a ≠ 0) (hsquare : a * a ≠ 1)
    (y : ∀ n, Y n) (oracle : ∀ n, Y n → ProbComp (X n))
    {ε : ℕ → ℕ → ℝ≥0} {n q : ℕ}
    (hy : y n ≠ 0)
    (hanswer : ∀ ans ∈ (ProbComp.eval (oracle n ((a * a)⁻¹ • y n))).support,
      P n ans = (a * a)⁻¹ • y n)
    (hq : 1 ≤ q) (hε : ε n q < 1) :
    ¬ Game.SuccWithin (freshTargetGame P y oracle) WithinFreshTargetQueries ε :=
  not_succWithin_freshTarget_of_admits P a ha hsquare y oracle hy hanswer
    ((rescaleAttack_queryBound a ((a * a)⁻¹ • y n)).mono hq) hε

end FreshTargetRefutation

section ZeroOpeningRefutation

variable {K : Type} [Field K] {Message Tail Opening X : ℕ → Type}
variable [∀ n, AddCommGroup (Message n)] [∀ n, Module K (Message n)]
variable [∀ n, AddCommGroup (Tail n)] [∀ n, Module K (Tail n)]
variable [∀ n, Zero (Opening n)]
variable [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
variable [∀ n, DecidableEq (Message n)] [∀ n, DecidableEq (Tail n)]

/-- Family of oracle programs against structured-target `(message, opening)` preimage oracles. -/
abbrev ZeroOpeningOracleAdversary (Message Opening X : ℕ → Type) : Type :=
  ∀ n, ProbOracleComp (fun _ : Message n × Opening n => X n) (X n)

/-- Zero-opening structured-target game matching `rescaleAttack_zeroOpening`: `A n` wins when
its answer maps to `structuredTarget (front n) (tail n) (targetMsg n) 0`, `targetMsg n` never
appeared as the message coordinate of any query, and `A n` made `1` oracle query. -/
@[expose] noncomputable def zeroOpeningGame
    (P : ∀ n, QuadraticMap K (X n) (Message n × Tail n))
    (front : ∀ n, Opening n → Message n) (tail : ∀ n, Opening n → Tail n)
    (targetMsg : ∀ n, Message n) (oracle : ∀ n, Message n × Opening n → ProbComp (X n))
    (A : ZeroOpeningOracleAdversary Message Opening X) (n : ℕ) : Game :=
  (ProbComp.eval ((A n).runLog (oracle n))).map fun result =>
    decide (P n result.1 = structuredTarget (front n) (tail n) (targetMsg n) 0 ∧
      targetMsg n ∉ result.2.map (fun ((msg, _), _) => msg) ∧ result.2.length = 1)

/-- Query-count resource predicate for `ZeroOpeningOracleAdversary`. -/
@[expose] def WithinZeroOpeningQueries (n q : ℕ)
    (A : ZeroOpeningOracleAdversary Message Opening X) : Prop :=
  (A n).IsQueryBounded q

/-- When both structured blocks vanish at opening `0`, `rescaleAttack` refutes `Game.SuccWithin` on
`zeroOpeningGame` over arbitrary `Within` admitting it whenever `ε n r < 1`. -/
theorem not_succWithin_zeroOpening_of_admits
    (P : ∀ n, QuadraticMap K (X n) (Message n × Tail n))
    (front : ∀ n, Opening n → Message n) (tail : ∀ n, Opening n → Tail n)
    (hfront : ∀ n, front n 0 = 0) (htail : ∀ n, tail n 0 = 0)
    (a : K) (hsquare : a * a ≠ 1) (message : ∀ n, Message n)
    (oracle : ∀ n, Message n × Opening n → ProbComp (X n))
    {Resource : Type*} {Within : ℕ → Resource → ZeroOpeningOracleAdversary Message Opening X → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hmsg : message n ≠ 0)
    (hanswer : ∀ ans ∈ (ProbComp.eval (oracle n (message n, (0 : Opening n)))).support,
      P n ans = structuredTarget (front n) (tail n) (message n) 0)
    (hA : Within n r (fun m => rescaleAttack a (message m, (0 : Opening m))))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (zeroOpeningGame P front tail (fun m => (a * a) • message m) oracle) Within ε := by
  intro hsucc
  have hbound := hsucc n r (fun m => rescaleAttack a (message m, (0 : Opening m))) hA
  have hwin :
      zeroOpeningGame P front tail (fun m => (a * a) • message m) oracle
        (fun m => rescaleAttack a (message m, (0 : Opening m))) n = PMF.pure true :=
    rescaleAttack_zeroOpening (P n) (front n) (tail n) (hfront n) (htail n) a hsquare
      (message n) hmsg (oracle n) hanswer
  rw [hwin] at hbound
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hbound
  exact not_lt_of_ge hbound hε

/-- Certified `1`-query `WithinZeroOpeningQueries` refutation of `zeroOpeningGame` for all query
budgets `q ≥ 1` with `ε n q < 1`, discharged by `rescaleAttack_queryBound`. -/
theorem not_succWithin_zeroOpening_withinQueries
    (P : ∀ n, QuadraticMap K (X n) (Message n × Tail n))
    (front : ∀ n, Opening n → Message n) (tail : ∀ n, Opening n → Tail n)
    (hfront : ∀ n, front n 0 = 0) (htail : ∀ n, tail n 0 = 0)
    (a : K) (hsquare : a * a ≠ 1) (message : ∀ n, Message n)
    (oracle : ∀ n, Message n × Opening n → ProbComp (X n))
    {ε : ℕ → ℕ → ℝ≥0} {n q : ℕ}
    (hmsg : message n ≠ 0)
    (hanswer : ∀ ans ∈ (ProbComp.eval (oracle n (message n, (0 : Opening n)))).support,
      P n ans = structuredTarget (front n) (tail n) (message n) 0)
    (hq : 1 ≤ q) (hε : ε n q < 1) :
    ¬ Game.SuccWithin
      (zeroOpeningGame P front tail (fun m => (a * a) • message m) oracle)
      WithinZeroOpeningQueries ε :=
  not_succWithin_zeroOpening_of_admits P front tail hfront htail a hsquare message oracle
    hmsg hanswer ((rescaleAttack_queryBound a (message n, (0 : Opening n))).mono hq) hε

end ZeroOpeningRefutation

section RawZeroRefutation

/-- Family of raw-UOV target forgers `Signature.Forger`. -/
abbrev RawUOVForgerFamily (F : ℕ → Type) [∀ n, CommRing (F n)] (v o : ℕ → ℕ) : Type :=
  ∀ n, Signature.Forger
    (MultivariateQuadraticMap (F n) (Fin (v n + o n)) (Fin (o n)))
    (Fin (o n) → F n) (Option (Fin (v n + o n) → F n))

/-- Query-count resource predicate for `RawUOVForgerFamily`: at parameter `n`, `A n P` issues at
most `q` target signing queries for every public quadratic map `P`. -/
@[expose] def WithinRawUOVForgerQueries {F : ℕ → Type} [∀ n, CommRing (F n)] {v o : ℕ → ℕ}
    (n q : ℕ) (A : RawUOVForgerFamily F v o) : Prop :=
  ∀ P, (A n P).IsQueryBounded q

/-- Independently of the preimage-derivation program `derive`, `rawZeroForger` wins raw target
EUF-CMA (`idealRawScheme`) with probability `1` and `0` oracle calls, refuting `Game.SuccWithin`
for arbitrary `Within` admitting `rawZeroForger` whenever `ε n r < 1`. -/
theorem not_succWithin_rawUovEufCma_of_admits
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (v o : ℕ → ℕ)
    (derive : ∀ n, IdealKeyMaterial (F n) (v n) (o n) → (Fin (o n) → F n) →
      ProbComp (Option (Fin (v n + o n) → F n)))
    {Resource : Type*} {Within : ℕ → Resource → RawUOVForgerFamily F v o → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (fun _ P => rawZeroForger P))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin
      (fun (A : RawUOVForgerFamily F v o) m =>
        ProbComp.eval ((idealRawScheme (derive m)).eufCmaExperiment (A m)))
      Within ε := by
  intro hsucc
  have hbound := hsucc n r (fun _ P => rawZeroForger P) hA
  have hwin :
      ProbComp.eval ((idealRawScheme (derive n)).eufCmaExperiment rawZeroForger) = PMF.pure true :=
    eval_rawZeroForger (derive n)
  dsimp only at hbound
  rw [hwin] at hbound
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hbound
  exact not_lt_of_ge hbound hε

/-- Certified `0`-query `WithinRawUOVForgerQueries` refutation of raw target EUF-CMA on
`idealRawScheme` for every query budget `q` with `ε n q < 1`, via `rawZeroForger_queryBounded`. -/
theorem not_succWithin_rawUovEufCma_withinQueries
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (v o : ℕ → ℕ)
    (derive : ∀ n, IdealKeyMaterial (F n) (v n) (o n) → (Fin (o n) → F n) →
      ProbComp (Option (Fin (v n + o n) → F n)))
    {ε : ℕ → ℕ → ℝ≥0} {n q : ℕ} (hε : ε n q < 1) :
    ¬ Game.SuccWithin
      (fun (A : RawUOVForgerFamily F v o) m =>
        ProbComp.eval ((idealRawScheme (derive m)).eufCmaExperiment (A m)))
      WithinRawUOVForgerQueries ε :=
  not_succWithin_rawUovEufCma_of_admits F v o derive
    (fun P => (rawZeroForger_queryBounded P).mono (Nat.zero_le q)) hε

end RawZeroRefutation

end Cslib.Crypto.UOV
