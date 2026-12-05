/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GenericGroup.BabyStepGiantStep
public import CslibFrontier.Crypto.Computational.GenericGroup.DiffieHellman
public import CslibFrontier.Crypto.Computational.GenericGroup.DiscreteLog
public import CslibFrontier.Crypto.Computational.GenericGroup.LinearGame
public import CslibFrontier.Crypto.Computational.GenericGroup.Power
public import CslibFrontier.Crypto.Computational.GenericGroup.RecursiveDlog
public import CslibFrontier.Crypto.Game.Concrete
-- `import all` only to unfold `cdhGame` and `dlogGame`, whose bodies are not exposed upstream.
import all CslibFrontier.Crypto.Computational.GenericGroup.DiffieHellman
-- `import all` only to unfold `dlogGame` when evaluating BSGS and `recursiveDlog` games.
import all CslibFrontier.Crypto.Computational.GenericGroup.DiscreteLog
import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.Sum
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete query-bounded generic-group security and matching upper bounds

Packages Shoup's generic-group lower bounds (`dlogGame`, `cdhGame`, `linearGame`) into
resource-indexed `Game.SuccWithin` bounds (`[BonehShoup2023]`, §16.3), pairs them with exact
`succProbability = 1` solvers (`bsgsDlogAdversary`, `bsgsCdhAdversary`, `recursiveDlog` on
`q = 2 ^ ℓ`), and derives `¬ Game.SuccWithin` tightness and composite-order refutations.
-/

public section

namespace Cslib.Crypto.GenericGroup

open Cslib Probability OracleComp
open scoped NNReal

/-! ### Helper for embedding pure oracle programs into `runLabeled` -/

private theorem interpret_pure_eq_evalPure {ι α : Type} {spec : OracleSpec ι}
    (answer : (q : ι) → spec q) (prog : OracleComp spec α) :
    OracleComp.interpret (fun q => PMF.pure (answer q)) prog = PMF.pure (prog.evalPure answer) := by
  induction prog with
  | pure a => rfl
  | liftBind q cont ih =>
    change (PMF.pure (answer q)).bind (fun x =>
      OracleComp.interpret (fun q => PMF.pure (answer q)) (cont x)) = _
    rw [PMF.pure_bind, ih (answer q)]
    rfl

private theorem bind_eq_const {ι α : Type} (p : PMF ι) (f : ι → PMF α) (c : PMF α)
    (h : ∀ x ∈ p.support, f x = c) : p.bind f = c :=
  (Cslib.Probability.PMF.bind_congr_on_support p f (fun _ => c) h).trans (PMF.bind_const p c)

private theorem runLabeled_liftRight {q : ℕ} {S α : Type} (L : ZMod q → S)
    (prog : OracleComp (GroupOracleSpec q S) α) :
    runLabeled L (OracleComp.liftRight (spec₁ := unifSpec) prog) =
      PMF.pure (prog.evalPure (answer L)) := by
  unfold runLabeled
  rw [OracleComp.interpret_sumHandler_liftRight]
  exact interpret_pure_eq_evalPure (answer L) prog

private theorem succProbability_dlogGame_liftRight_eq_one {q : ℕ} {S : Type}
    [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (prog : S → S → OracleComp (GroupOracleSpec q S) (ZMod q))
    (heval : ∀ (L : ZMod q ↪ S) (α : ZMod q),
      (prog (L 1) (L α)).evalPure (answer (L : ZMod q → S)) = α) :
    (dlogGame (fun g u => OracleComp.liftRight (prog g u))).succProbability = 1 := by
  have heq : dlogGame (fun g u => OracleComp.liftRight (prog g u)) = PMF.pure true := by
    unfold dlogGame
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, runLabeled_liftRight]
    refine bind_eq_const _ _ _ fun L _ => bind_eq_const _ _ _ fun α _ => ?_
    simp [heval L α]
  simp [Game.succProbability, heq]

/-! ### Family-indexed `Game.SuccWithin` query bounds -/

section FamilyBounds

variable (q : ℕ → ℕ) (S : ℕ → Type)

/-- Family-indexed generic-group discrete-logarithm game. -/
noncomputable def dlogFamilyGame [∀ n, NeZero (q n)] [∀ n, Fintype (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)]
    (A : ∀ n, S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (ZMod (q n))) (n : ℕ) :
    Game :=
  dlogGame (A n)

/-- Query budget predicate for `dlogFamilyGame`. -/
@[expose] def WithinGroupDlog (n T : ℕ)
    (A : ∀ n, S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (ZMod (q n))) : Prop :=
  ∀ g u, (A n g u).IsQueryBounded T

/-- **Concrete DLOG query bound, sharp binomial form** ([BonehShoup2023], Theorem 16.3,
eq. (16.6)). -/
theorem succWithin_dlogFamilyGame_choose [∀ n, NeZero (q n)] [∀ n, Fintype (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)] (hq : ∀ n, (q n).Prime) :
    Game.SuccWithin (dlogFamilyGame q S) (WithinGroupDlog q S)
      (fun n T => (((3 * T + 2).choose 2 + 1 : ℕ) : ℝ≥0) / q n) :=
  fun n _ _ hA => succProbability_dlogGame_le_choose (hq n) hA

/-- Family-indexed generic-group CDH game and admissibility predicate. -/
noncomputable def cdhFamilyGame [∀ n, NeZero (q n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)]
    (A : ∀ n, S n → S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (S n)) (n : ℕ) :
    Game :=
  cdhGame (A n)

/-- Concrete query-budget admissibility predicate for `cdhFamilyGame`. -/
@[expose] def WithinGroupCdh (n T : ℕ)
    (A : ∀ n, S n → S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (S n)) : Prop :=
  ∀ g u v, (A n g u v).IsQueryBounded T

/-- **Concrete CDH query bound, sharp binomial form** ([BonehShoup2023], Exercise 16.5(a)). -/
theorem succWithin_cdhFamilyGame_choose [∀ n, NeZero (q n)] [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] [∀ n, Nonempty (ZMod (q n) ↪ S n)] (hq : ∀ n, (q n).Prime) :
    Game.SuccWithin (cdhFamilyGame q S) (WithinGroupCdh q S)
      (fun n T => (((3 * T + 4).choose 2 + 2 : ℕ) : ℝ≥0) / q n) :=
  fun n _ _ hA => succProbability_cdhGame_le_choose (hq n) hA

/-- Family-indexed generic-group game with linear inputs. -/
noncomputable def linearFamilyGame {ι κ γ : ℕ → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)]
    (W : ∀ n, (ι n → ZMod (q n)) → γ n → (κ n → ZMod (q n)) → Bool)
    (A : ∀ n, S n → (ι n → S n) →
      ProbOracleComp (GroupOracleSpec (q n) (S n)) (γ n × (κ n → S n))) (n : ℕ) : Game :=
  linearGame (W n) (A n)

/-- Concrete query-budget admissibility predicate for `linearFamilyGame`. -/
@[expose] def WithinGroupLinear {ι κ γ : ℕ → Type} (n T : ℕ)
    (A : ∀ n, S n → (ι n → S n) →
      ProbOracleComp (GroupOracleSpec (q n) (S n)) (γ n × (κ n → S n))) : Prop :=
  ∀ g u, (A n g u).IsQueryBounded T

/-- **Concrete linear-input generic-group query bound.** -/
theorem succWithin_linearFamilyGame {ι κ γ : ℕ → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)] (hq : ∀ n, (q n).Prime)
    (W : ∀ n, (ι n → ZMod (q n)) → γ n → (κ n → ZMod (q n)) → Bool) (ε : ℕ → ℝ≥0)
    (hW : ∀ (n : ℕ) (o : γ n) (F : κ n → (ι n → ZMod (q n)) × ZMod (q n)),
      (((Finset.univ.filter fun x : ι n → ZMod (q n) =>
        W n x o fun k => ∑ i, (F k).1 i * x i + (F k).2).card : ℕ) : ℝ≥0) ≤
          ε n * (q n : ℝ≥0) ^ Fintype.card (ι n)) :
    Game.SuccWithin (linearFamilyGame q S W) (WithinGroupLinear q S) (fun n T =>
      (((3 * T + Fintype.card (ι n) + 1 + Fintype.card (κ n)).choose 2 : ℕ) : ℝ≥0) / q n + ε n) :=
  fun n _ _ hA => succProbability_linearGame_le (hq n) (W n) hA (ε n) (hW n)

end FamilyBounds

/-! ### Matching `O(√q)` BSGS upper bounds and tightness refutations -/

section BSGS

variable {q : ℕ} {S : Type}

/-- Baby-step/giant-step lifted into `ProbOracleComp (GroupOracleSpec q S)` for `dlogGame`. -/
def bsgsDlogAdversary [DecidableEq S] (m n : ℕ) (g u : S) :
    ProbOracleComp (GroupOracleSpec q S) (ZMod q) :=
  OracleComp.liftRight (babyStepGiantStep m n g u)

/-- `bsgsDlogAdversary m n` makes at most `(m - 1) + (n - 1)` group oracle queries. -/
theorem isQueryBounded_bsgsDlogAdversary [DecidableEq S] (m n : ℕ) (g u : S) :
    (bsgsDlogAdversary (q := q) m n g u).IsQueryBounded ((m - 1) + (n - 1)) :=
  OracleComp.IsCostBounded.liftRight (isQueryBounded_babyStepGiantStep m n g u) fun _ => le_rfl

/-- Balanced `m = n = Nat.sqrt (q - 1) + 1` specialization of `bsgsDlogAdversary`. -/
def bsgsSqrtDlogAdversary [DecidableEq S] (q : ℕ) (g u : S) :
    ProbOracleComp (GroupOracleSpec q S) (ZMod q) :=
  bsgsDlogAdversary (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g u

/-- `bsgsSqrtDlogAdversary q` makes at most `2 * Nat.sqrt (q - 1)` queries. -/
theorem isQueryBounded_bsgsSqrtDlogAdversary [DecidableEq S] (g u : S) :
    (bsgsSqrtDlogAdversary (S := S) q g u).IsQueryBounded (2 * Nat.sqrt (q - 1)) := by
  simpa only [bsgsSqrtDlogAdversary, Nat.add_sub_cancel, Nat.two_mul] using
    isQueryBounded_bsgsDlogAdversary (q := q) (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g u

/-- **Exact `dlogGame` success probability of BSGS**: whenever `q ≠ 0` and `q ≤ m * n`,
`bsgsDlogAdversary m n` wins `dlogGame` with probability `1`. -/
theorem succProbability_dlogGame_bsgs_eq_one [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] {m n : ℕ} (hmn : q ≤ m * n) :
    (dlogGame (bsgsDlogAdversary (q := q) (S := S) m n)).succProbability = 1 :=
  succProbability_dlogGame_liftRight_eq_one _ fun L α =>
    evalPure_babyStepGiantStep L.injective hmn α

/-- `bsgsSqrtDlogAdversary q` wins `dlogGame` with probability `1` for every `q ≠ 0`. -/
theorem succProbability_dlogGame_bsgsSqrt_eq_one [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] :
    (dlogGame (bsgsSqrtDlogAdversary (S := S) q)).succProbability = 1 :=
  succProbability_dlogGame_bsgs_eq_one (by
    have hlt := Nat.lt_succ_sqrt (q - 1)
    have hpos := Nat.pos_of_ne_zero (NeZero.ne q)
    rw [Nat.succ_eq_add_one] at hlt
    omega)

/-- **Tightness of the concrete generic-group DLOG bound**: any sub-`1` `Game.SuccWithin` bound on
`dlogFamilyGame` fails once the query budget reaches `2 * Nat.sqrt (q n₀ - 1)`. -/
theorem not_succWithin_dlogFamilyGame_of_bsgs {q : ℕ → ℕ} {S : ℕ → Type}
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)] {ε : ℕ → ℕ → ℝ≥0} {n₀ T : ℕ}
    (hT : 2 * Nat.sqrt (q n₀ - 1) ≤ T) (hε : ε n₀ T < 1) :
    ¬ Game.SuccWithin (dlogFamilyGame q S) (WithinGroupDlog q S) ε := by
  classical
  intro h
  let A : ∀ n, S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (ZMod (q n)) :=
    fun n g u => bsgsSqrtDlogAdversary (q n) g u
  have hwithin : WithinGroupDlog q S n₀ T A := fun _ _ =>
    (isQueryBounded_bsgsSqrtDlogAdversary _ _).mono hT
  have h1 : (dlogFamilyGame q S A n₀).succProbability = 1 :=
    succProbability_dlogGame_bsgsSqrt_eq_one
  exact not_lt_of_ge (h1 ▸ h n₀ T A hwithin) hε

/-- Generic-group CDH solver built from `babyStepGiantStep` followed by `power` (or `.label 0` when
the recovered discrete logarithm is `0`). -/
def bsgsCdhAdversary [DecidableEq S] (m n : ℕ) (g u v : S) :
    ProbOracleComp (GroupOracleSpec q S) S :=
  OracleComp.liftRight do
    let α ← babyStepGiantStep m n g u
    if α.val = 0 then OracleComp.query (GroupQuery.label 0) else power v α.val

/-- Query budget for `bsgsCdhAdversary m n`: `(m - 1) + (n - 1) + max 1 (2 * Nat.log 2 (q - 1))`. -/
theorem isQueryBounded_bsgsCdhAdversary [NeZero q] [DecidableEq S] (m n : ℕ) (g u v : S) :
    (bsgsCdhAdversary (q := q) m n g u v).IsQueryBounded
      ((m - 1) + (n - 1) + max 1 (2 * Nat.log 2 (q - 1))) := by
  refine OracleComp.IsCostBounded.liftRight ?_ fun _ => le_rfl
  refine (isQueryBounded_babyStepGiantStep m n g u).bind fun α => ?_
  split_ifs with h0
  · exact (OracleComp.IsCostBounded.query _).mono (le_max_left 1 _)
  · refine (isQueryBounded_power v α.val).mono (le_trans ?_ (le_max_right 1 _))
    exact Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.le_pred_of_lt (ZMod.val_lt α)))

/-- Balanced `m = n = Nat.sqrt (q - 1) + 1` specialization of `bsgsCdhAdversary`. -/
def bsgsSqrtCdhAdversary [DecidableEq S] (q : ℕ) (g u v : S) :
    ProbOracleComp (GroupOracleSpec q S) S :=
  bsgsCdhAdversary (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g u v

/-- Balanced `bsgsSqrtCdhAdversary q` query bound: at most
`2 * Nat.sqrt (q - 1) + max 1 (2 * Nat.log 2 (q - 1))`. -/
theorem isQueryBounded_bsgsSqrtCdhAdversary [NeZero q] [DecidableEq S] (g u v : S) :
    (bsgsSqrtCdhAdversary (S := S) q g u v).IsQueryBounded
      (2 * Nat.sqrt (q - 1) + max 1 (2 * Nat.log 2 (q - 1))) := by
  simpa only [bsgsSqrtCdhAdversary, Nat.add_sub_cancel, Nat.two_mul] using
    isQueryBounded_bsgsCdhAdversary (q := q) (Nat.sqrt (q - 1) + 1) (Nat.sqrt (q - 1) + 1) g u v

/-- **Exact `cdhGame` success probability of BSGS + `power`** when `q ≠ 0` and `q ≤ m * n`. -/
theorem succProbability_cdhGame_bsgs_eq_one [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] {m n : ℕ} (hmn : q ≤ m * n) :
    (cdhGame (bsgsCdhAdversary (q := q) (S := S) m n)).succProbability = 1 := by
  have heval (L : ZMod q ↪ S) (α β : ZMod q) :
      (do
        let a ← babyStepGiantStep m n (L 1) (L α)
        if a.val = 0 then OracleComp.query (GroupQuery.label 0)
        else power (L β) a.val).evalPure (answer (L : ZMod q → S)) = L (α * β) := by
    simp only [OracleComp.evalPure_bind, evalPure_babyStepGiantStep L.injective hmn α]
    split_ifs with h0
    · simp [show α = 0 by simpa [ZMod.val_eq_zero] using h0]
    · rw [evalPure_power (fun _ _ => by rw [answer_op_label L.injective, one_mul, one_mul]) β
        (Nat.pos_of_ne_zero h0), ZMod.natCast_zmod_val]
  have heq : cdhGame (bsgsCdhAdversary (q := q) (S := S) m n) = PMF.pure true := by
    unfold cdhGame bsgsCdhAdversary
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, runLabeled_liftRight]
    refine bind_eq_const _ _ _ fun L _ => bind_eq_const _ _ _ fun α _ =>
      bind_eq_const _ _ _ fun β _ => ?_
    rw [PMF.pure_bind, heval L α β]
    simp
  simp [Game.succProbability, heq]

/-- `bsgsSqrtCdhAdversary q` wins `cdhGame` with probability `1` for every `q ≠ 0`. -/
theorem succProbability_cdhGame_bsgsSqrt_eq_one [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] :
    (cdhGame (bsgsSqrtCdhAdversary (S := S) q)).succProbability = 1 := by
  have hle : q ≤ (Nat.sqrt (q - 1) + 1) * (Nat.sqrt (q - 1) + 1) := by
    have hlt := Nat.lt_succ_sqrt (q - 1)
    rw [Nat.succ_eq_add_one] at hlt
    have hpos := Nat.pos_of_ne_zero (NeZero.ne q)
    omega
  exact succProbability_cdhGame_bsgs_eq_one hle

/-- **Tightness of the concrete generic-group CDH bound**: any sub-`1` `Game.SuccWithin` bound on
`cdhFamilyGame` fails once the query budget reaches
`2 * Nat.sqrt (q n₀ - 1) + max 1 (2 * Nat.log 2 (q n₀ - 1))`. -/
theorem not_succWithin_cdhFamilyGame_of_bsgs {q : ℕ → ℕ} {S : ℕ → Type}
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Nonempty (ZMod (q n) ↪ S n)] {ε : ℕ → ℕ → ℝ≥0} {n₀ T : ℕ}
    (hT : 2 * Nat.sqrt (q n₀ - 1) + max 1 (2 * Nat.log 2 (q n₀ - 1)) ≤ T) (hε : ε n₀ T < 1) :
    ¬ Game.SuccWithin (cdhFamilyGame q S) (WithinGroupCdh q S) ε := by
  intro h
  let A : ∀ n, S n → S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) (S n) :=
    fun n g u v => bsgsSqrtCdhAdversary (q n) g u v
  have hwithin : WithinGroupCdh q S n₀ T A := fun _ _ _ =>
    (isQueryBounded_bsgsSqrtCdhAdversary _ _ _).mono hT
  have h1 : (cdhFamilyGame q S A n₀).succProbability = 1 := succProbability_cdhGame_bsgsSqrt_eq_one
  exact not_lt_of_ge (h1 ▸ h n₀ T A hwithin) hε

end BSGS

/-! ### Composite-order Pohlig–Hellman (`q = 2 ^ ℓ`) refutation of the prime bound -/

section CompositeOrderBreak

/-- Discrete-logarithm adversary running `recursiveDlog (subgroupDlog 2) 2 ℓ` in `ZMod (2 ^ ℓ)`. -/
def recursiveDlogAdversary {S : Type} [DecidableEq S] (ℓ : ℕ) (g u : S) :
    ProbOracleComp (GroupOracleSpec (2 ^ ℓ) S) (ZMod (2 ^ ℓ)) :=
  OracleComp.liftRight ((fun k => (k : ZMod (2 ^ ℓ))) <$> recursiveDlog (subgroupDlog 2) 2 ℓ g u)

/-- `recursiveDlogAdversary ℓ` makes at most `2 * ℓ + 6 * ℓ * Nat.clog 2 ℓ` queries for `1 ≤ ℓ`. -/
theorem isQueryBounded_recursiveDlogAdversary {S : Type} [DecidableEq S] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (g u : S) :
    (recursiveDlogAdversary (S := S) ℓ g u).IsQueryBounded (2 * ℓ + 6 * ℓ * Nat.clog 2 ℓ) := by
  refine OracleComp.IsCostBounded.liftRight ((OracleComp.isCostBounded_map_iff _ _ _).mpr ?_)
    fun _ => le_rfl
  have hb : ∀ g u : S, OracleComp.IsQueryBounded (subgroupDlog (q := 2 ^ ℓ) 2 g u) 2 :=
    fun g u => by simpa using isQueryBounded_subgroupDlog (q := 2 ^ ℓ) 2 g u
  simpa [show Nat.clog 2 2 = 1 by decide, mul_one, Nat.mul_comm ℓ 2] using
    isQueryBounded_recursiveDlog hb (by omega : 2 ≤ 2) ℓ hℓ g u

/-- **Exact `dlogGame` success prob of `recursiveDlog` on `q = 2 ^ ℓ`** (`1 ≤ ℓ`): wins with `1`. -/
theorem succProbability_dlogGame_recursive_two_pow_eq_one {S : Type} {ℓ : ℕ} [Fintype S]
    [DecidableEq S] [Nonempty (ZMod (2 ^ ℓ) ↪ S)] (hℓ : 1 ≤ ℓ) :
    (dlogGame (recursiveDlogAdversary (S := S) ℓ)).succProbability = 1 :=
  succProbability_dlogGame_liftRight_eq_one _ fun L α => by
    simp [(recursiveDlog_two_pow hℓ L.injective α).1]

/-- **Composite-order necessity in Theorem 16.3**: for composite group order `2 ^ ℓ` (`1 ≤ ℓ`),
any sub-`1` `Game.SuccWithin` bound on `dlogFamilyGame` fails once the query budget reaches
`2 * ℓ + 6 * ℓ * Nat.clog 2 ℓ`. -/
theorem not_succWithin_dlogFamilyGame_of_two_pow {ℓ : ℕ} {S : ℕ → Type}
    [∀ n, Fintype (S n)] [∀ n, Nonempty (ZMod (2 ^ ℓ) ↪ S n)]
    {ε : ℕ → ℕ → ℝ≥0} {n₀ T : ℕ} (hℓ : 1 ≤ ℓ)
    (hT : 2 * ℓ + 6 * ℓ * Nat.clog 2 ℓ ≤ T) (hε : ε n₀ T < 1) :
    ¬ Game.SuccWithin (dlogFamilyGame (fun _ => 2 ^ ℓ) S)
      (WithinGroupDlog (fun _ => 2 ^ ℓ) S) ε := by
  classical
  intro h
  let A : ∀ n, S n → S n → ProbOracleComp (GroupOracleSpec (2 ^ ℓ) (S n)) (ZMod (2 ^ ℓ)) :=
    fun _ g u => recursiveDlogAdversary ℓ g u
  have hwithin : WithinGroupDlog (fun _ => 2 ^ ℓ) S n₀ T A := fun g u =>
    (isQueryBounded_recursiveDlogAdversary hℓ g u).mono hT
  have h1 : (dlogFamilyGame (fun _ => 2 ^ ℓ) S A n₀).succProbability = 1 :=
    succProbability_dlogGame_recursive_two_pow_eq_one hℓ
  exact not_lt_of_ge (h1 ▸ h n₀ T A hwithin) hε

end CompositeOrderBreak

end Cslib.Crypto.GenericGroup
