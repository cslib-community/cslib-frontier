/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Traverse.FindM
import Cslib.Foundations.Control.Monad.IsMonadHom.List
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Perm

/-!
# Concrete query-bounded security and attacks for ideal-permutation commitments

Packages the query-bounded static hiding theorem `permComHiding_advantage_le` and target-preimage
binding theorem `permComTargetPreimage_succProbability_le` from
`CslibFrontier.Crypto.Protocols.Commitment.IdealPerm` into `Game.IndistinguishableWithin` and
`Game.SuccWithin`, derives resource monotonicity and asymptotic `Game.Indistinguishable` bridges,
and exhibits sharp concrete attacks over arbitrary `{Within}` resource predicates:

* **Concrete hiding bounds:** `HidingWithinQueries` and `HidingFamilyWithinQueries` capture the
  per-digest uniform query count `Q` for fixed messages `m₀, m₁` in
  `permComHiding_indistinguishableWithin` and `permComHiding_indistinguishableWithin_family`,
  lifting via `Game.IndistinguishableWithin.indistinguishable` when `|Opening|⁻¹` and `|Tail|⁻¹`
  are negligible (yielding static hiding bound `2 * Q * (|Opening|⁻¹ + |Tail|⁻¹)`).
* **Concrete hiding attacks:** `hidingZeroOpeningAttack` (`1` forward query when `Subsingleton
  Opening`, advantage `1` under `Subsingleton Tail` and `≥ 1 - |Digest|⁻¹` in general),
  `hidingZeroTailAttack` (`1` inverse query when `Subsingleton Tail`, advantage `1` for disjoint
  message ranges), and `hidingExhaustOpeningAttack` (at most `rs.length` forward queries on
  covering `rs : List Opening` via `List.findM?`, advantage `1` under `Subsingleton Tail`), each
  refuting `Game.IndistinguishableWithin` over arbitrary `{Within}` admitting the adversary.
* **Concrete target-preimage bounds:** `TargetPreimageWithinQueries`,
  `TargetPreimageFamilyWithinQueries`, and `targetPreimageBound` package the asymmetric forward and
  inverse query counts `(Q_fwd, Q_inv)` for a fixed target digest `cStar` and valid set `Valid` into
  unconditional `Game.SuccWithin`, with asymptotic lifting to
  `Game.Indistinguishable ... (fun _ _ => PMF.pure false)`.
* **Concrete target-preimage attacks:** `targetPreimageInverseAttack` (`1` inverse query,
  success probability `1` on `Valid = Finset.univ`), a fixed zero-query guess `pure x₀` (`0`
  queries, exact success probability `|Tail| / |State|`), and `targetPreimageExhaustForwardAttack`
  (at most `xs.length` forward queries and `0` inverse queries on covering `xs : List State`
  via `List.findM?`, success probability `1`), each refuting `Game.SuccWithin` over arbitrary
  `{Within}`.
-/

public section

namespace Cslib.Crypto.Protocols.Commitment.IdealPerm

open Cslib.Crypto Cslib.OracleComp Cslib.Probability Cslib.RandomPermutation
open scoped ENNReal NNReal BigOperators

/-! ### Query-bounded resource predicates and concrete bounds -/

/-- Uniform per-digest bidirectional query count `Q` for a static-hiding adversary against fixed
messages. -/
@[expose] def HidingWithinQueries {Digest State : Type} (_n Q : ℕ)
    (A : Digest → ProbOracleComp (PermOracleSpec State) Bool) : Prop :=
  ∀ c : Digest, ProbOracleComp.IsQueryBounded (A c) Q

/-- Increasing the hiding query count preserves `HidingWithinQueries`. -/
theorem hidingWithinQueries_mono {Digest State : Type} {n Q Q' : ℕ}
    {A : Digest → ProbOracleComp (PermOracleSpec State) Bool}
    (hQ : HidingWithinQueries n Q A) (hle : Q ≤ Q') :
    HidingWithinQueries n Q' A :=
  fun c => (hQ c).mono hle

/-- Security-parameter-indexed per-digest query count `Q` for a static-hiding adversary family
against fixed messages. -/
@[expose] def HidingFamilyWithinQueries {Digest State : ℕ → Type} (n Q : ℕ)
    (A : ∀ n, Digest n → ProbOracleComp (PermOracleSpec (State n)) Bool) : Prop :=
  HidingWithinQueries n Q (A n)

/-- Increasing the family hiding query count preserves `HidingFamilyWithinQueries`. -/
theorem hidingFamilyWithinQueries_mono {Digest State : ℕ → Type} {n Q Q' : ℕ}
    {A : ∀ n, Digest n → ProbOracleComp (PermOracleSpec (State n)) Bool}
    (hQ : HidingFamilyWithinQueries n Q A) (hle : Q ≤ Q') :
    HidingFamilyWithinQueries n Q' A :=
  hidingWithinQueries_mono hQ hle

/-- Asymmetric forward- and inverse-query counts `(Q_fwd, Q_inv)` for fixed-target preimage
binding. -/
@[expose] def TargetPreimageWithinQueries (State : Type) (_n : ℕ) (r : ℕ × ℕ)
    (A : ProbOracleComp (PermOracleSpec State) State) : Prop :=
  IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost State)) A r.1 ∧
    IsCostBounded (Sum.elim (fun _ => 0) (permInvCost State)) A r.2

/-- Increasing either forward or inverse query count preserves `TargetPreimageWithinQueries`. -/
theorem targetPreimageWithinQueries_mono {State : Type} {n : ℕ} {r r' : ℕ × ℕ}
    {A : ProbOracleComp (PermOracleSpec State) State}
    (hr : TargetPreimageWithinQueries State n r A)
    (hfwd : r.1 ≤ r'.1) (hinv : r.2 ≤ r'.2) :
    TargetPreimageWithinQueries State n r' A :=
  ⟨hr.1.mono hfwd, hr.2.mono hinv⟩

/-- Security-parameter-indexed forward/inverse query counts `(Q_fwd, Q_inv)` for fixed-target
preimage adversaries. -/
@[expose] def TargetPreimageFamilyWithinQueries (State : ℕ → Type) (n : ℕ) (r : ℕ × ℕ)
    (A : ∀ n, ProbOracleComp (PermOracleSpec (State n)) (State n)) : Prop :=
  TargetPreimageWithinQueries (State n) n r (A n)

/-- Any uniform bidirectional query count `Q` satisfies any split `(qFwd, qInv)` with
`Q ≤ qFwd` and `Q ≤ qInv`. -/
theorem targetPreimageWithinQueries_of_isQueryBounded {State : Type} {n Q qFwd qInv : ℕ}
    {A : ProbOracleComp (PermOracleSpec State) State} (hQ : ProbOracleComp.IsQueryBounded A Q)
    (hfwd : Q ≤ qFwd) (hinv : Q ≤ qInv) :
    TargetPreimageWithinQueries State n (qFwd, qInv) A := by
  have hle_fwd : ∀ req : PermQuery State, permFwdCost State req ≤ 1 := by
    rintro (x | y) <;> simp [permFwdCost]
  have hle_inv : ∀ req : PermQuery State, permInvCost State req ≤ 1 := by
    rintro (x | y) <;> simp [permInvCost]
  have hf : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost State)) A Q :=
    hQ.of_le fun | .inl _ => le_rfl | .inr req => hle_fwd req
  have hi : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost State)) A Q :=
    hQ.of_le fun | .inl _ => le_rfl | .inr req => hle_inv req
  exact ⟨hf.mono hfwd, hi.mono hinv⟩

/-- Concrete `Game.IndistinguishableWithin` static-hiding bound for fixed messages `m₀, m₁` and
fixed `PermCommitmentSpec` under per-digest query count `Q` (`HidingWithinQueries`). -/
theorem permComHiding_indistinguishableWithin
    {Msg Opening Digest Tail State : Type}
    [Fintype Opening] [Nonempty Opening] [Fintype Tail] [Nonempty Tail]
    [Fintype State] [DecidableEq State] [Nonempty State]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ m₁ : Msg) :
    Game.IndistinguishableWithin
      (fun A _ => permComHidingWorld spec m₀ A)
      (fun A _ => permComHidingWorld spec m₁ A)
      HidingWithinQueries
      (fun _ Q =>
        2 * (Q : ℝ≥0) * ((Fintype.card Opening : ℝ≥0)⁻¹ + (Fintype.card Tail : ℝ≥0)⁻¹)) :=
  fun _ _ A hQ => permComHiding_advantage_le spec m₀ m₁ A hQ

/-- Concrete `Game.IndistinguishableWithin` static-hiding bound for fixed messages `m₀ n, m₁ n` in
an `n`-indexed commitment family under per-digest query count `Q` (`HidingFamilyWithinQueries`). -/
theorem permComHiding_indistinguishableWithin_family
    {Msg Opening Digest Tail State : ℕ → Type}
    [∀ n, Fintype (Opening n)] [∀ n, Nonempty (Opening n)]
    [∀ n, Fintype (Tail n)] [∀ n, Nonempty (Tail n)]
    [∀ n, Fintype (State n)] [∀ n, DecidableEq (State n)] [∀ n, Nonempty (State n)]
    (spec : ∀ n, PermCommitmentSpec (Msg n) (Opening n) (Digest n) (Tail n) (State n))
    (m₀ m₁ : ∀ n, Msg n) :
    Game.IndistinguishableWithin
      (fun A n => permComHidingWorld (spec n) (m₀ n) (A n))
      (fun A n => permComHidingWorld (spec n) (m₁ n) (A n))
      HidingFamilyWithinQueries
      (fun n Q =>
        2 * (Q : ℝ≥0) * ((Fintype.card (Opening n) : ℝ≥0)⁻¹ +
          (Fintype.card (Tail n) : ℝ≥0)⁻¹)) :=
  fun n Q A hQ => permComHiding_indistinguishableWithin (spec n) (m₀ n) (m₁ n) n Q (A n) hQ

/-- Concrete-to-asymptotic static hiding bridge for fixed messages `m₀, m₁`: if every adversary in
`Admissible` obeys a polynomially bounded per-digest query count schedule under
`HidingFamilyWithinQueries`, and both `|Opening n|⁻¹` and `|Tail n|⁻¹` are negligible, then
`permComHidingWorld` is asymptotically `Indistinguishable` against `Admissible`. -/
theorem permComHiding_indistinguishable_of_queryBounded
    {Msg Opening Digest Tail State : ℕ → Type}
    [∀ n, Fintype (Opening n)] [∀ n, Nonempty (Opening n)]
    [∀ n, Fintype (Tail n)] [∀ n, Nonempty (Tail n)]
    [∀ n, Fintype (State n)] [∀ n, DecidableEq (State n)] [∀ n, Nonempty (State n)]
    (spec : ∀ n, PermCommitmentSpec (Msg n) (Opening n) (Digest n) (Tail n) (State n))
    (m₀ m₁ : ∀ n, Msg n)
    {Admissible : (∀ n, Digest n → ProbOracleComp (PermOracleSpec (State n)) Bool) → Prop}
    (hsched : ∀ A, Admissible A →
      ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, HidingFamilyWithinQueries n (Q n) A)
    (hopen : Negligible fun n => (Fintype.card (Opening n) : ℝ≥0)⁻¹)
    (htail : Negligible fun n => (Fintype.card (Tail n) : ℝ≥0)⁻¹) :
    Game.Indistinguishable
      (fun A n => permComHidingWorld (spec n) (m₀ n) (A n))
      (fun A n => permComHidingWorld (spec n) (m₁ n) (A n))
      Admissible := by
  refine (permComHiding_indistinguishableWithin_family spec m₀ m₁).indistinguishable
    PolynomiallyBounded hsched fun Q hQ => ?_
  have hsum : Negligible fun n =>
      (Fintype.card (Opening n) : ℝ≥0)⁻¹ + (Fintype.card (Tail n) : ℝ≥0)⁻¹ := hopen.add htail
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    hsum.polynomiallyBounded_mul ((PolynomiallyBounded.const 2).mul hQ)

/-- Nonnegative real (`ℝ≥0`) fixed-target preimage success bound clamping at `1` once
`qFwd + qInv + 1` reaches `stateCard`. -/
@[expose] noncomputable def targetPreimageBound
    (tailCard validCard stateCard qFwd qInv : ℕ) : ℝ≥0 :=
  if qFwd + qInv + 1 < stateCard then
    min 1
      ((((qFwd + 1 : ℕ) : ℝ≥0) * (tailCard : ℝ≥0) + (qInv : ℕ) * (validCard : ℝ≥0)) /
        ((stateCard - (qFwd + qInv + 1) : ℕ) : ℝ≥0))
  else
    1

/-- When `qFwd + qInv + 1 < stateCard`, `permComTargetPreimage_succProbability_le` yields the direct
nonnegative real (`ℝ≥0`) ratio bound. -/
private theorem succProbability_permComTargetPreimage_le_ratio
    {Digest Tail State : Type}
    [Fintype Tail] [DecidableEq Digest] [Fintype State] [DecidableEq State] [Nonempty State]
    (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State) (cStar : Digest)
    (A : ProbOracleComp (PermOracleSpec State) State) {qFwd qInv : ℕ}
    (hfwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost State)) A qFwd)
    (hinv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost State)) A qInv)
    (hlt : qFwd + qInv + 1 < Fintype.card State) :
    Game.succProbability (permComTargetPreimageGame stateEquiv Valid cStar A) ≤
      (((qFwd + 1 : ℕ) : ℝ≥0) * (Fintype.card Tail : ℝ≥0) +
          (qInv : ℝ≥0) * (Valid.card : ℝ≥0)) /
        ((Fintype.card State - (qFwd + qInv + 1) : ℕ) : ℝ≥0) := by
  have h := permComTargetPreimage_succProbability_le stateEquiv Valid cStar A hfwd hinv
  have hden : ((Fintype.card State - (qFwd + qInv + 1) : ℕ) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hlt).ne'
  rw [← ENNReal.coe_le_coe]
  refine h.trans_eq ?_
  rw [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_inv hden]
  push_cast
  rfl

/-- Concrete `Game.SuccWithin` fixed-target preimage binding bound holding unconditionally across
all forward and inverse query counts `(qFwd, qInv) : ℕ × ℕ` via `targetPreimageBound` for fixed
target digest `cStar` and valid set `Valid`. -/
theorem permComTargetPreimage_succWithin
    {Digest Tail State : Type}
    [Fintype Tail] [DecidableEq Digest] [Fintype State] [DecidableEq State] [Nonempty State]
    (stateEquiv : State ≃ Digest × Tail) (Valid : Finset State) (cStar : Digest) :
    Game.SuccWithin
      (fun A _ => permComTargetPreimageGame stateEquiv Valid cStar A)
      (TargetPreimageWithinQueries State)
      (fun _ r =>
        targetPreimageBound (Fintype.card Tail) Valid.card (Fintype.card State) r.1 r.2) := by
  intro _ r A ⟨hfwd, hinv⟩
  dsimp only [targetPreimageBound]
  split_ifs with hlt
  · exact le_min (Game.succProbability_le_one _)
      (succProbability_permComTargetPreimage_le_ratio stateEquiv Valid cStar A hfwd hinv hlt)
  · exact Game.succProbability_le_one _

/-- Security-parameter-indexed `Game.SuccWithin` fixed-target preimage binding bound for fixed
targets `cStar n` and valid sets `Valid n` under forward/inverse query counts
(`TargetPreimageFamilyWithinQueries`). -/
theorem permComTargetPreimage_succWithin_family
    {Digest Tail State : ℕ → Type}
    [∀ n, Fintype (Tail n)] [∀ n, DecidableEq (Digest n)]
    [∀ n, Fintype (State n)] [∀ n, DecidableEq (State n)] [∀ n, Nonempty (State n)]
    (stateEquiv : ∀ n, State n ≃ Digest n × Tail n)
    (Valid : ∀ n, Finset (State n)) (cStar : ∀ n, Digest n) :
    Game.SuccWithin
      (fun A n => permComTargetPreimageGame (stateEquiv n) (Valid n) (cStar n) (A n))
      (TargetPreimageFamilyWithinQueries State)
      (fun n r =>
        targetPreimageBound (Fintype.card (Tail n)) (Valid n).card (Fintype.card (State n))
          r.1 r.2) :=
  fun n _ A ⟨hfwd, hinv⟩ =>
    permComTargetPreimage_succWithin (stateEquiv n) (Valid n) (cStar n) n _ (A n) ⟨hfwd, hinv⟩

private theorem inv_sub_le_two_mul_inv {a b : ℕ} (hle : b ≤ a / 2) (hpos : 0 < a) :
    ((a - b : ℕ) : ℝ≥0)⁻¹ ≤ 2 * (a : ℝ≥0)⁻¹ := by
  have hlt : b < a := lt_of_le_of_lt hle (Nat.div_lt_self hpos (by norm_num))
  have hden_pos : (0 : ℝ≥0) < ((a - b : ℕ) : ℝ≥0) := by exact_mod_cast Nat.sub_pos_of_lt hlt
  have ha_pos : (0 : ℝ≥0) < (a : ℝ≥0) := by exact_mod_cast hpos
  have hge : (a : ℝ≥0) ≤ ((a - b : ℕ) : ℝ≥0) * 2 := by
    have hnat : a ≤ (a - b) * 2 := by omega
    exact_mod_cast hnat
  calc ((a - b : ℕ) : ℝ≥0)⁻¹
      = 1 * ((a - b : ℕ) : ℝ≥0)⁻¹ := (one_mul _).symm
    _ = ((a : ℝ≥0) * (a : ℝ≥0)⁻¹) * ((a - b : ℕ) : ℝ≥0)⁻¹ := by
          rw [mul_inv_cancel₀ ha_pos.ne']
    _ ≤ ((((a - b : ℕ) : ℝ≥0) * 2) * (a : ℝ≥0)⁻¹) * ((a - b : ℕ) : ℝ≥0)⁻¹ := by
          gcongr
    _ = 2 * (a : ℝ≥0)⁻¹ := by
          field_simp [ha_pos.ne', hden_pos.ne']

private theorem targetPreimageBound_le_two_mul
    {tailCard validCard stateCard qFwd qInv : ℕ}
    (hle : qFwd + qInv + 1 ≤ stateCard / 2) (hpos : 0 < stateCard) :
    targetPreimageBound tailCard validCard stateCard qFwd qInv ≤
      2 * (((qFwd + 1 : ℕ) : ℝ≥0) * (tailCard : ℝ≥0) + (qInv : ℝ≥0) * (validCard : ℝ≥0)) *
        (stateCard : ℝ≥0)⁻¹ := by
  have hlt : qFwd + qInv + 1 < stateCard := lt_of_le_of_lt hle (Nat.div_lt_self hpos (by norm_num))
  have hinv_le := inv_sub_le_two_mul_inv hle hpos
  simp only [targetPreimageBound, hlt, ↓reduceIte]
  refine (min_le_right _ _).trans ?_
  rw [div_eq_mul_inv]
  calc (((qFwd + 1 : ℕ) : ℝ≥0) * (tailCard : ℝ≥0) + (qInv : ℝ≥0) * (validCard : ℝ≥0)) *
        ((stateCard - (qFwd + qInv + 1) : ℕ) : ℝ≥0)⁻¹
      ≤ (((qFwd + 1 : ℕ) : ℝ≥0) * (tailCard : ℝ≥0) + (qInv : ℝ≥0) * (validCard : ℝ≥0)) *
          (2 * (stateCard : ℝ≥0)⁻¹) := mul_le_mul_of_nonneg_left hinv_le zero_le
    _ = 2 * (((qFwd + 1 : ℕ) : ℝ≥0) * (tailCard : ℝ≥0) + (qInv : ℝ≥0) * (validCard : ℝ≥0)) *
          (stateCard : ℝ≥0)⁻¹ := by ring

private theorem eventually_le_half_of_negligible_inv
    {State : ℕ → Type} [∀ n, Fintype (State n)] [∀ n, Nonempty (State n)]
    {qSum : ℕ → ℕ} (hpolySum : PolynomiallyBounded qSum)
    (hstate : Negligible fun n => (Fintype.card (State n) : ℝ≥0)⁻¹) :
    ∀ᶠ n in Filter.atTop, qSum n ≤ Fintype.card (State n) / 2 := by
  have hnegRatio :
      Negligible fun n => ↑(2 * qSum n) * (Fintype.card (State n) : ℝ≥0)⁻¹ :=
    hstate.polynomiallyBounded_mul ((PolynomiallyBounded.const 2).mul hpolySum)
  have htend : Filter.Tendsto
      (fun n => (2 : ℝ) * (qSum n : ℝ) * (Fintype.card (State n) : ℝ)⁻¹)
      Filter.atTop (nhds 0) := by
    have h0 := hnegRatio 0
    simp only [pow_zero, one_mul, Nat.cast_mul, Nat.cast_ofNat] at h0
    have h0R := NNReal.tendsto_coe.mpr h0
    simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_ofNat,
      NNReal.coe_zero] at h0R
    simpa only [mul_assoc] using h0R
  filter_upwards [htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have hpos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlt' : (2 * (qSum n : ℝ)) < (1 / 2 : ℝ) * (Fintype.card (State n) : ℝ) := by
    rw [← mul_inv_lt_iff₀ hpos]
    simpa using hn
  have hltNat : 4 * qSum n < Fintype.card (State n) := by
    have hreal : ((4 * qSum n : ℕ) : ℝ) < (Fintype.card (State n) : ℝ) := by
      calc ((4 * qSum n : ℕ) : ℝ) = 2 * (2 * (qSum n : ℝ)) := by
            push_cast
            ring
        _ < 2 * ((1 / 2 : ℝ) * (Fintype.card (State n) : ℝ)) :=
            mul_lt_mul_of_pos_left hlt' (by norm_num)
        _ = (Fintype.card (State n) : ℝ) := by ring
    exact_mod_cast hreal
  omega

/-- Concrete-to-asymptotic fixed-target preimage binding bridge: if every adversary in `Admissible`
obeys a polynomially bounded forward/inverse query count schedule `(qFwd, qInv)`, `|State n|⁻¹`,
`|Tail n| / |State n|`, and `|Valid n| / |State n|` are negligible, then `permComTargetPreimageGame`
against fixed targets `cStar n` is asymptotically indistinguishable from `PMF.pure false` against
`Admissible`. -/
theorem permComTargetPreimage_indistinguishable_pure_false_of_queryBounded
    {Digest Tail State : ℕ → Type}
    [∀ n, Fintype (Tail n)] [∀ n, DecidableEq (Digest n)]
    [∀ n, Fintype (State n)] [∀ n, DecidableEq (State n)] [∀ n, Nonempty (State n)]
    (stateEquiv : ∀ n, State n ≃ Digest n × Tail n)
    (Valid : ∀ n, Finset (State n)) (cStar : ∀ n, Digest n)
    {Admissible : (∀ n, ProbOracleComp (PermOracleSpec (State n)) (State n)) → Prop}
    (hsched : ∀ A, Admissible A →
      ∃ r : ℕ → ℕ × ℕ,
        (PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2)) ∧
          ∀ n, TargetPreimageFamilyWithinQueries State n (r n) A)
    (hstate : Negligible fun n => (Fintype.card (State n) : ℝ≥0)⁻¹)
    (htail : Negligible fun n => (Fintype.card (Tail n) : ℝ≥0) / (Fintype.card (State n) : ℝ≥0))
    (hvalid : Negligible fun n => ((Valid n).card : ℝ≥0) / (Fintype.card (State n) : ℝ≥0)) :
    Game.Indistinguishable
      (fun A n => permComTargetPreimageGame (stateEquiv n) (Valid n) (cStar n) (A n))
      (fun _ _ => PMF.pure false) Admissible := by
  refine
    (permComTargetPreimage_succWithin_family stateEquiv Valid cStar).indistinguishable_pure_false
      (fun r => PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    hsched fun r ⟨hfwd, hinv⟩ => ?_
  have heventuallyHalf := eventually_le_half_of_negligible_inv ((hfwd.add hinv).add (.const 1))
    hstate
  have hdom : Negligible fun n =>
      (2 : ℝ≥0) * (((r n).1 + 1 : ℕ) : ℝ≥0) *
          ((Fintype.card (Tail n) : ℝ≥0) / (Fintype.card (State n) : ℝ≥0)) +
        (2 : ℝ≥0) * ((r n).2 : ℝ≥0) *
          (((Valid n).card : ℝ≥0) / (Fintype.card (State n) : ℝ≥0)) := by
    have h1 := htail.polynomiallyBounded_mul
      ((PolynomiallyBounded.const 2).mul (hfwd.add (.const 1)))
    have h2 := hvalid.polynomiallyBounded_mul ((PolynomiallyBounded.const 2).mul hinv)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using Negligible.add_fun h1 h2
  refine negligible_of_eventually_le hdom ?_
  filter_upwards [heventuallyHalf] with n hn
  refine (targetPreimageBound_le_two_mul hn Fintype.card_pos).trans_eq ?_
  ring

/-! ### Concrete hiding and target-preimage attacks over arbitrary `{Within}` -/

/-- `1`-forward-query hiding distinguisher attacking zero/unique opening randomness: probes
`forward (spec.encode m₀ r₀)` and checks whether its digest matches the challenge `c`. -/
def hidingZeroOpeningAttack {Msg Opening Digest Tail State : Type} [DecidableEq Digest]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (r₀ : Opening) :
    Digest → ProbOracleComp (PermOracleSpec State) Bool := fun c => do
  let y ← ProbOracleComp.query (spec := PermOracleSpec State)
    (PermQuery.forward (spec.encode m₀ r₀))
  return decide ((spec.stateEquiv y).1 = c)

/-- `hidingZeroOpeningAttack` makes at most `1` permutation oracle query on every digest. -/
theorem hidingWithinQueries_hidingZeroOpeningAttack
    {Msg Opening Digest Tail State : Type} [DecidableEq Digest]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (r₀ : Opening)
    (n : ℕ) :
    HidingWithinQueries n 1 (hidingZeroOpeningAttack spec m₀ r₀) := by
  intro c
  unfold hidingZeroOpeningAttack
  change ProbOracleComp.IsQueryBounded
    (ProbOracleComp.query (spec := PermOracleSpec State)
      (PermQuery.forward (spec.encode m₀ r₀)) >>= fun y =>
        pure (decide ((spec.stateEquiv y).1 = c))) (1 + 0)
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => IsCostBounded.pure _ 0

/-- Under `Subsingleton Opening`, `hidingZeroOpeningAttack` accepts `m₀` with probability `1`. -/
private theorem permComHidingWorld_m0_hidingZeroOpeningAttack
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype State] [DecidableEq State] [DecidableEq Digest] [Subsingleton Opening]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (r₀ : Opening) :
    permComHidingWorld spec m₀ (hidingZeroOpeningAttack spec m₀ r₀) = PMF.pure true := by
  unfold permComHidingWorld hidingZeroOpeningAttack
  simp only [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
    OracleComp.interpret_pure]
  have hr : ∀ r : Opening, r = r₀ := fun r => Subsingleton.elim r r₀
  simp [hr, PMF.bind_const]

/-- Exact failure under `m₁` when both `Opening` and `Tail` are subsingletons and `encode m₀ r₀ ≠
encode m₁ r₀`. -/
private theorem permComHidingWorld_m1_hidingZeroOpeningAttack_of_subsingleton_tail
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype State] [DecidableEq State] [DecidableEq Digest]
    [Subsingleton Opening] [Subsingleton Tail]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (r₀ : Opening)
    (hne : spec.encode m₀ r₀ ≠ spec.encode m₁ r₀) :
    permComHidingWorld spec m₁ (hidingZeroOpeningAttack spec m₀ r₀) = PMF.pure false := by
  unfold permComHidingWorld hidingZeroOpeningAttack
  simp only [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
    OracleComp.interpret_pure]
  have hneq : ∀ (π : Equiv.Perm State) (r : Opening),
      decide ((spec.stateEquiv (π (spec.encode m₀ r₀))).1 =
        (spec.stateEquiv (π (spec.encode m₁ r))).1) = false := by
    intro π r
    rw [Subsingleton.elim r r₀, decide_eq_false_iff_not]
    intro hd
    have hpair : spec.stateEquiv (π (spec.encode m₀ r₀)) =
        spec.stateEquiv (π (spec.encode m₁ r₀)) :=
      Prod.ext hd (Subsingleton.elim _ _)
    exact hne (π.injective (spec.stateEquiv.injective hpair))
  simp [hneq, PMF.bind_const]

/-- Helper for `perm_digest_collision_prob_le`: swapping `(π x₁)` to `(d', tail(π x₁))` is
injective on digest-colliding permutations paired with `d' ≠ digest(π x₀)`. -/
private theorem perm_digest_swap_injOn
    {Digest Tail State : Type} [Fintype Digest] [DecidableEq Digest] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) {x₀ x₁ : State} (hne : x₀ ≠ x₁)
    (S : Finset (Equiv.Perm State))
    (hS : ∀ π ∈ S, (stateEquiv (π x₀)).1 = (stateEquiv (π x₁)).1) :
    Set.InjOn
      (fun p : Σ _ : Equiv.Perm State, Digest =>
        Equiv.swap (p.1 x₁) (stateEquiv.symm (p.2, (stateEquiv (p.1 x₁)).2)) * p.1)
      ↑(S.sigma fun π => Finset.univ.erase (stateEquiv (π x₀)).1) := by
  rintro ⟨π₁, d₁⟩ h₁ ⟨π₂, d₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ,
    and_true] at h₁ h₂
  have hx0 (π : Equiv.Perm State) (d : Digest) (hd : d ≠ (stateEquiv (π x₀)).1) :
      (Equiv.swap (π x₁) (stateEquiv.symm (d, (stateEquiv (π x₁)).2))) (π x₀) = π x₀ := by
    refine Equiv.swap_apply_of_ne_of_ne (fun h => hne (π.injective h)) fun h => ?_
    have hs := congrArg (fun z => (stateEquiv z).1) h
    simp only [Equiv.apply_symm_apply] at hs
    exact hd hs.symm
  have hd_eq : d₁ = d₂ := by
    have hfx1 := congrArg (fun σ : Equiv.Perm State => (stateEquiv (σ x₁)).1) heq
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply] at hfx1
    exact hfx1
  subst hd_eq
  have hπx0 : π₁ x₀ = π₂ x₀ := by
    have hfx0 := congrArg (fun σ : Equiv.Perm State => σ x₀) heq
    simp only [Equiv.Perm.mul_apply, hx0 π₁ d₁ h₁.2, hx0 π₂ d₁ h₂.2] at hfx0
    exact hfx0
  have hπx1 : π₁ x₁ = π₂ x₁ := by
    apply stateEquiv.injective
    apply Prod.ext
    · rw [← hS π₁ h₁.1, ← hS π₂ h₂.1, hπx0]
    · have hfx1 := congrArg (fun σ : Equiv.Perm State => (stateEquiv (σ x₁)).2) heq
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply] at hfx1
      exact hfx1
  have hswap :
      Equiv.swap (π₁ x₁) (stateEquiv.symm (d₁, (stateEquiv (π₁ x₁)).2)) =
        Equiv.swap (π₂ x₁) (stateEquiv.symm (d₁, (stateEquiv (π₂ x₁)).2)) := by
    rw [hπx1]
  have heq' :
      Equiv.swap (π₂ x₁) (stateEquiv.symm (d₁, (stateEquiv (π₂ x₁)).2)) * π₁ =
        Equiv.swap (π₂ x₁) (stateEquiv.symm (d₁, (stateEquiv (π₂ x₁)).2)) * π₂ := by
    simpa [hswap] using heq
  have hπ : π₁ = π₂ := mul_left_cancel heq'
  clear h₁ h₂ hx0 hπx0 hπx1 hswap heq heq'
  subst hπ
  rfl

/-- Counting fibers via `Equiv.swap`, a permutation collides on `(x₀, x₁)` digests with
probability at most `|Digest|⁻¹` for arbitrary `Tail`. -/
private theorem perm_digest_collision_prob_le
    {Digest Tail State : Type} [Fintype Digest] [DecidableEq Digest]
    [Fintype State] [DecidableEq State] [Nonempty State]
    (stateEquiv : State ≃ Digest × Tail) {x₀ x₁ : State} (hne : x₀ ≠ x₁) :
    ((PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
      PMF.pure (decide ((stateEquiv (π x₀)).1 = (stateEquiv (π x₁)).1))) true ≤
      (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
  have : Nonempty Digest := ⟨(stateEquiv (Classical.arbitrary State)).1⟩
  let S : Finset (Equiv.Perm State) :=
    Finset.univ.filter fun π => (stateEquiv (π x₀)).1 = (stateEquiv (π x₁)).1
  have hprob :
      ((PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
          PMF.pure (decide ((stateEquiv (π x₀)).1 = (stateEquiv (π x₁)).1))) true =
        (S.card : ℝ≥0∞) / (Fintype.card (Equiv.Perm State) : ℝ≥0∞) := by
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, eq_comm (a := true),
      decide_eq_true_eq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, S, div_eq_mul_inv]
  let S_pair : Finset (Σ π : Equiv.Perm State, Digest) :=
    S.sigma fun π => Finset.univ.erase (stateEquiv (π x₀)).1
  have hS_pair : S_pair.card = S.card * (Fintype.card Digest - 1) := by
    rw [Finset.card_sigma]
    simp [Finset.card_erase_of_mem, Finset.card_univ, Finset.sum_const]
  let f : (Σ π : Equiv.Perm State, Digest) → Equiv.Perm State := fun ⟨π, d'⟩ =>
    Equiv.swap (π x₁) (stateEquiv.symm (d', (stateEquiv (π x₁)).2)) * π
  have hf_notS : ∀ p ∈ S_pair, f p ∉ S := by
    rintro ⟨π, d'⟩ hp hfS
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, S_pair, S] at hp hfS
    have hx0 : f ⟨π, d'⟩ x₀ = π x₀ := by
      refine Equiv.swap_apply_of_ne_of_ne (fun h => hne (π.injective h)) fun h => ?_
      have hs := congrArg (fun z => (stateEquiv z).1) h
      simp only [Equiv.apply_symm_apply] at hs
      exact hp.2.1 hs.symm
    have hx1 : f ⟨π, d'⟩ x₁ = stateEquiv.symm (d', (stateEquiv (π x₁)).2) :=
      Equiv.swap_apply_left _ _
    rw [hx0, hx1, Equiv.apply_symm_apply] at hfS
    exact hp.2.1 hfS.symm
  have hf_inj := perm_digest_swap_injOn stateEquiv hne S (fun π h => (Finset.mem_filter.mp h).2)
  have hle_card :
      S.card * (Fintype.card Digest - 1) ≤ Fintype.card (Equiv.Perm State) - S.card := by
    rw [← hS_pair]
    refine (Finset.card_le_card_of_injOn f
      (fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hf_notS x hx⟩) hf_inj).trans_eq ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hmul : S.card * Fintype.card Digest ≤ Fintype.card (Equiv.Perm State) := by
    have hsub : S.card ≤ Fintype.card (Equiv.Perm State) := Finset.card_le_univ S
    have hposD : 1 ≤ Fintype.card Digest := Fintype.card_pos
    rw [Nat.mul_sub_left_distrib, mul_one] at hle_card
    omega
  rw [hprob, ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
  calc (S.card : ℝ≥0∞)
      = (S.card * Fintype.card Digest : ℕ) * (Fintype.card Digest : ℝ≥0∞)⁻¹ := by
          rw [Nat.cast_mul, mul_assoc, ENNReal.mul_inv_cancel
            (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
    _ ≤ (Fintype.card (Equiv.Perm State) : ℝ≥0∞) * (Fintype.card Digest : ℝ≥0∞)⁻¹ := by gcongr
    _ = (Fintype.card Digest : ℝ≥0∞)⁻¹ * (Fintype.card (Equiv.Perm State) : ℝ≥0∞) := mul_comm _ _

/-- **General `1`-query hiding break under `Subsingleton Opening` (`Tail` arbitrary):**
for `spec` with `Subsingleton Opening`, `hidingZeroOpeningAttack` achieves advantage at least
`1 - |Digest|⁻¹` whenever `spec.encode m₀ r₀ ≠ spec.encode m₁ r₀`. -/
theorem hidingZeroOpeningAttack_advantage_ge
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype Digest] [DecidableEq Digest] [Fintype State] [DecidableEq State] [Nonempty State]
    [Subsingleton Opening]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (r₀ : Opening)
    (hne : spec.encode m₀ r₀ ≠ spec.encode m₁ r₀) :
    1 - (Fintype.card Digest : ℝ≥0)⁻¹ ≤
      Game.advantage (permComHidingWorld spec m₀ (hidingZeroOpeningAttack spec m₀ r₀))
        (permComHidingWorld spec m₁ (hidingZeroOpeningAttack spec m₀ r₀)) := by
  have : Nonempty Digest := ⟨(spec.stateEquiv (Classical.arbitrary State)).1⟩
  have hm0 := permComHidingWorld_m0_hidingZeroOpeningAttack spec m₀ r₀
  rw [hm0, ← NNReal.coe_le_coe, Game.coe_advantage_pure_true_left]
  have hm1_eq : permComHidingWorld spec m₁ (hidingZeroOpeningAttack spec m₀ r₀) =
      (PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
        PMF.pure (decide ((spec.stateEquiv (π (spec.encode m₀ r₀))).1 =
          (spec.stateEquiv (π (spec.encode m₁ r₀))).1)) := by
    unfold permComHidingWorld hidingZeroOpeningAttack
    simp only [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_pure]
    congr 1 with π
    have hr : ∀ r : Opening, r = r₀ := fun r => Subsingleton.elim r r₀
    simp [hr, PMF.bind_const]
  have hle : (permComHidingWorld spec m₁ (hidingZeroOpeningAttack spec m₀ r₀) true).toReal ≤
      (Fintype.card Digest : ℝ)⁻¹ := by
    rw [hm1_eq]
    have h := perm_digest_collision_prob_le spec.stateEquiv hne
    simpa [ENNReal.toReal_inv] using
      ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) h
  have hsub : ((1 - (Fintype.card Digest : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) =
      1 - (Fintype.card Digest : ℝ)⁻¹ := by
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := Digest)))]
    simp
  rw [hsub]
  linarith

/-- Concrete hiding refutation over arbitrary `{Within}` for `Subsingleton Opening`: any bound
`< 1 - |Digest|⁻¹` is refuted by `hidingZeroOpeningAttack`. -/
theorem not_permComHiding_indistinguishableWithin_of_zeroOpening
    {Msg Opening Digest Tail State Resource : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype Digest] [DecidableEq Digest] [Fintype State] [DecidableEq State] [Nonempty State]
    [Subsingleton Opening]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (r₀ : Opening)
    (hne : spec.encode m₀ r₀ ≠ spec.encode m₁ r₀)
    {Within : ℕ → Resource → (Digest → ProbOracleComp (PermOracleSpec State) Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r, Within n r (hidingZeroOpeningAttack spec m₀ r₀) ∧
      ε n r < 1 - (Fintype.card Digest : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A _ => permComHidingWorld spec m₀ A)
        (fun A _ => permComHidingWorld spec m₁ A)
        Within ε := by
  intro h
  rcases hadm with ⟨n, r, hw, hlt⟩
  have hbound := h n r (hidingZeroOpeningAttack spec m₀ r₀) hw
  exact not_lt_of_ge ((hidingZeroOpeningAttack_advantage_ge spec r₀ hne).trans hbound) hlt

/-- Exact `advantage = 1` hiding refutation over arbitrary `{Within}` when both `Opening` and
`Tail` are subsingletons. -/
theorem not_permComHiding_indistinguishableWithin_of_zeroOpening_zeroTail
    {Msg Opening Digest Tail State Resource : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype State] [DecidableEq State] [DecidableEq Digest]
    [Subsingleton Opening] [Subsingleton Tail]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (r₀ : Opening)
    (hne : spec.encode m₀ r₀ ≠ spec.encode m₁ r₀)
    {Within : ℕ → Resource → (Digest → ProbOracleComp (PermOracleSpec State) Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r, Within n r (hidingZeroOpeningAttack spec m₀ r₀) ∧ ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (fun A _ => permComHidingWorld spec m₀ A)
        (fun A _ => permComHidingWorld spec m₁ A)
        Within ε := by
  intro h
  rcases hadm with ⟨n, r, hw, hlt⟩
  have hbound := h n r (hidingZeroOpeningAttack spec m₀ r₀) hw
  dsimp only at hbound
  rw [permComHidingWorld_m0_hidingZeroOpeningAttack spec m₀ r₀,
    permComHidingWorld_m1_hidingZeroOpeningAttack_of_subsingleton_tail spec r₀ hne] at hbound
  have hadv : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
    simp [Game.advantage, Game.succProbability]
  exact not_lt_of_ge (hadv.symm.trans_le hbound) hlt

/-- `1`-inverse-query hiding distinguisher attacking zero tail randomness (`Subsingleton Tail`):
inverts `(c, t₀)` directly to recover the encoded state and tests membership in `encode m₀`. -/
def hidingZeroTailAttack {Msg Opening Digest Tail State : Type}
    [Fintype Opening] [DecidableEq State]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (t₀ : Tail) :
    Digest → ProbOracleComp (PermOracleSpec State) Bool := fun c => do
  let x ← ProbOracleComp.query (spec := PermOracleSpec State)
    (PermQuery.inverse (spec.stateEquiv.symm (c, t₀)))
  return decide (∃ r : Opening, spec.encode m₀ r = x)

/-- `hidingZeroTailAttack` makes at most `1` permutation oracle query on every digest. -/
theorem hidingWithinQueries_hidingZeroTailAttack
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [DecidableEq State]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (t₀ : Tail) (n : ℕ) :
    HidingWithinQueries n 1 (hidingZeroTailAttack spec m₀ t₀) := by
  intro c
  unfold hidingZeroTailAttack
  change ProbOracleComp.IsQueryBounded
    (ProbOracleComp.query (spec := PermOracleSpec State)
      (PermQuery.inverse (spec.stateEquiv.symm (c, t₀))) >>= fun x =>
        pure (decide (∃ r : Opening, spec.encode m₀ r = x))) (1 + 0)
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => IsCostBounded.pure _ 0

/-- Under `Subsingleton Tail` and disjoint `encode m₀` / `encode m₁` ranges, `hidingZeroTailAttack`
achieves exact `Game.advantage = 1` regardless of `|Opening|`. -/
theorem advantage_hidingZeroTailAttack
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype State] [DecidableEq State] [Subsingleton Tail]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (t₀ : Tail)
    (hdisj : ∀ r₀ r₁ : Opening, spec.encode m₀ r₀ ≠ spec.encode m₁ r₁) :
    Game.advantage (permComHidingWorld spec m₀ (hidingZeroTailAttack spec m₀ t₀))
      (permComHidingWorld spec m₁ (hidingZeroTailAttack spec m₀ t₀)) = 1 := by
  have ht : ∀ y : State, spec.stateEquiv.symm ((spec.stateEquiv y).1, t₀) = y := fun y => by
    conv_rhs => rw [← spec.stateEquiv.symm_apply_apply y]
    exact congrArg spec.stateEquiv.symm (Prod.ext rfl (Subsingleton.elim _ _))
  have hm0 : permComHidingWorld spec m₀ (hidingZeroTailAttack spec m₀ t₀) = PMF.pure true := by
    unfold permComHidingWorld hidingZeroTailAttack
    simp only [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_pure]
    simp [ht, PMF.bind_const]
  have hm1 : permComHidingWorld spec m₁ (hidingZeroTailAttack spec m₀ t₀) = PMF.pure false := by
    unfold permComHidingWorld hidingZeroTailAttack
    simp only [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_bind,
      OracleComp.interpret_pure]
    simp [ht, hdisj, PMF.bind_const]
  rw [hm0, hm1]
  simp [Game.advantage, Game.succProbability]

/-- Concrete hiding refutation over arbitrary `{Within}` for `Subsingleton Tail` via
`hidingZeroTailAttack`. -/
theorem not_permComHiding_indistinguishableWithin_of_zeroTail
    {Msg Opening Digest Tail State Resource : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype State] [DecidableEq State] [Subsingleton Tail]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (t₀ : Tail)
    (hdisj : ∀ r₀ r₁ : Opening, spec.encode m₀ r₀ ≠ spec.encode m₁ r₁)
    {Within : ℕ → Resource → (Digest → ProbOracleComp (PermOracleSpec State) Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r, Within n r (hidingZeroTailAttack spec m₀ t₀) ∧ ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (fun A _ => permComHidingWorld spec m₀ A)
        (fun A _ => permComHidingWorld spec m₁ A)
        Within ε := by
  intro h
  rcases hadm with ⟨n, r, hw, hlt⟩
  have hbound := h n r (hidingZeroTailAttack spec m₀ t₀) hw
  dsimp only at hbound
  rw [advantage_hidingZeroTailAttack spec t₀ hdisj] at hbound
  exact not_lt_of_ge hbound hlt

/-- Short-circuiting forward scan over `xs : List α`, querying `forward (f x)` until `pred y`
succeeds. Deterministic evaluation reduces `List.findM?` to `List.find?`. -/
private theorem interpret_findM?_forward {α State : Type} (π : Equiv.Perm State)
    (f : α → State) (pred : State → Bool) (xs : List α) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (evalPerm π q))
        (xs.findM? fun x =>
          pred <$> ProbOracleComp.query (spec := PermOracleSpec State) (PermQuery.forward (f x))) =
      PMF.pure (xs.find? fun x => pred (π (f x))) := by
  have hhom :
      IsMonadHom (OracleComp (PermOracleSpec State)) (ProbOracleComp (PermOracleSpec State))
        (fun {γ} => OracleComp.liftRight (spec₁ := unifSpec) (α := γ)) :=
    .mk' OracleComp.liftRight_pure OracleComp.liftRight_bind
  have hlift :
      (xs.findM? fun x =>
          pred <$> ProbOracleComp.query (spec := PermOracleSpec State) (PermQuery.forward (f x))) =
        OracleComp.liftRight (spec₁ := unifSpec)
          (xs.findM? fun x => pred <$>
            OracleComp.query (spec := PermOracleSpec State) (PermQuery.forward (f x))) := by
    rw [hhom.map_listFindM?]
    simp only [Function.comp_def, OracleComp.liftRight_map, OracleComp.liftRight_query]
    rfl
  rw [hlift, OracleComp.interpret_sumHandler_liftRight, ← OracleComp.evalWith_eq_interpret,
    OracleComp.evalWith_pure_oracle, OracleComp.evalPure_findM?]
  simp [evalPerm_forward]

/-- Forward-query exhaustion hiding distinguisher scanning `rs : List Opening` via `List.findM?`
under fixed message `m₀`: stops at the first `r ∈ rs` whose digest matches `c` (`true`) and
otherwise returns `false`. May repeat entries in `rs` and makes at most `rs.length` forward
queries. -/
def hidingExhaustOpeningAttack {Msg Opening Digest Tail State : Type} [DecidableEq Digest]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (rs : List Opening) :
    Digest → ProbOracleComp (PermOracleSpec State) Bool := fun c =>
  Option.isSome <$> rs.findM? fun r =>
    (fun y => decide ((spec.stateEquiv y).1 = c)) <$>
      ProbOracleComp.query (spec := PermOracleSpec State) (PermQuery.forward (spec.encode m₀ r))

/-- `hidingExhaustOpeningAttack` makes at most `rs.length` forward queries (an upper bound even
when `rs` contains duplicate openings or the scan stops early). -/
theorem hidingWithinQueries_hidingExhaustOpeningAttack
    {Msg Opening Digest Tail State : Type} [DecidableEq Digest]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) (m₀ : Msg) (rs : List Opening)
    (n : ℕ) :
    HidingWithinQueries n rs.length (hidingExhaustOpeningAttack spec m₀ rs) := by
  intro c
  rw [hidingExhaustOpeningAttack, ProbOracleComp.IsQueryBounded, isCostBounded_map_iff]
  simpa using OracleComp.IsCostBounded.findM? (xs := rs) (n := 1) fun r _ =>
    (isCostBounded_map_iff _ _ 1).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- Under the coverage hypothesis `∀ r : Opening, r ∈ rs` (`rs` may contain duplicate entries),
`Subsingleton Tail`, and disjoint ranges for fixed messages `m₀, m₁`,
`hidingExhaustOpeningAttack` achieves exact `Game.advantage = 1` using at most `rs.length` forward
queries. -/
theorem advantage_hidingExhaustOpeningAttack
    {Msg Opening Digest Tail State : Type} [Fintype Opening] [Nonempty Opening]
    [Fintype State] [DecidableEq State] [DecidableEq Digest] [Subsingleton Tail]
    (spec : PermCommitmentSpec Msg Opening Digest Tail State) {m₀ m₁ : Msg} (rs : List Opening)
    (hcover : ∀ r : Opening, r ∈ rs)
    (hdisj : ∀ r₀ r₁ : Opening, spec.encode m₀ r₀ ≠ spec.encode m₁ r₁) :
    Game.advantage (permComHidingWorld spec m₀ (hidingExhaustOpeningAttack spec m₀ rs))
      (permComHidingWorld spec m₁ (hidingExhaustOpeningAttack spec m₀ rs)) = 1 := by
  have hm0 :
      permComHidingWorld spec m₀ (hidingExhaustOpeningAttack spec m₀ rs) = PMF.pure true := by
    unfold permComHidingWorld hidingExhaustOpeningAttack
    simp_rw [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_map,
      interpret_findM?_forward, ← Probability.PMF.monad_pure_eq_pure, map_pure,
      Probability.PMF.monad_pure_eq_pure]
    have htrue : ∀ (π : Equiv.Perm State) (r : Opening),
        (rs.find? fun r' => decide ((spec.stateEquiv (π (spec.encode m₀ r'))).1 =
          (spec.stateEquiv (π (spec.encode m₀ r))).1)).isSome = true :=
      fun π r => List.find?_isSome.mpr ⟨r, hcover r, decide_eq_true rfl⟩
    simp [htrue, PMF.bind_const]
  have hm1 :
      permComHidingWorld spec m₁ (hidingExhaustOpeningAttack spec m₀ rs) = PMF.pure false := by
    unfold permComHidingWorld hidingExhaustOpeningAttack
    simp_rw [Probability.PMF.monad_bind_eq_bind, OracleComp.interpret_map,
      interpret_findM?_forward, ← Probability.PMF.monad_pure_eq_pure, map_pure,
      Probability.PMF.monad_pure_eq_pure]
    have hfalse : ∀ (π : Equiv.Perm State) (r : Opening),
        (rs.find? fun r' => decide ((spec.stateEquiv (π (spec.encode m₀ r'))).1 =
          (spec.stateEquiv (π (spec.encode m₁ r))).1)).isSome = false := by
      intro π r
      rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, List.find?_eq_none]
      intro r' _ hd
      rw [decide_eq_true_eq] at hd
      have hpair : spec.stateEquiv (π (spec.encode m₀ r')) =
          spec.stateEquiv (π (spec.encode m₁ r)) := Prod.ext hd (Subsingleton.elim _ _)
      exact hdisj r' r (π.injective (spec.stateEquiv.injective hpair))
    simp [hfalse, PMF.bind_const]
  rw [hm0, hm1]
  simp [Game.advantage, Game.succProbability]

/-- `1`-inverse-query target-preimage attack querying `inverse (stateEquiv.symm (cStar, t₀))`. -/
@[expose] def targetPreimageInverseAttack {Digest Tail State : Type}
    (stateEquiv : State ≃ Digest × Tail) (t₀ : Tail) (cStar : Digest) :
    ProbOracleComp (PermOracleSpec State) State :=
  ProbOracleComp.query (spec := PermOracleSpec State)
    (PermQuery.inverse (stateEquiv.symm (cStar, t₀)))

/-- `targetPreimageInverseAttack` uses `(0, 1)` queries (`0` forward, `1` inverse). -/
theorem targetPreimageWithinQueries_inverseAttack {Digest Tail State : Type}
    (stateEquiv : State ≃ Digest × Tail) (t₀ : Tail) (cStar : Digest) (n : ℕ) :
    TargetPreimageWithinQueries State n (0, 1)
      (targetPreimageInverseAttack stateEquiv t₀ cStar) := by
  refine ⟨?_, ?_⟩
  · simpa [targetPreimageInverseAttack, permFwdCost] using
      ProbOracleComp.isCostBounded_query (spec := PermOracleSpec State) (permFwdCost State)
        (PermQuery.inverse (stateEquiv.symm (cStar, t₀)))
  · simpa [targetPreimageInverseAttack, permInvCost] using
      ProbOracleComp.isCostBounded_query (spec := PermOracleSpec State) (permInvCost State)
        (PermQuery.inverse (stateEquiv.symm (cStar, t₀)))

/-- On `Valid = Finset.univ`, `targetPreimageInverseAttack` wins `permComTargetPreimageGame` with
exact probability `1` in `1` inverse query. -/
theorem succProbability_targetPreimageInverseAttack
    {Digest Tail State : Type} [DecidableEq Digest] [Fintype State] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) (t₀ : Tail) (cStar : Digest) :
    Game.succProbability (permComTargetPreimageGame stateEquiv Finset.univ cStar
      (targetPreimageInverseAttack stateEquiv t₀ cStar)) = 1 := by
  have heq : permComTargetPreimageGame stateEquiv Finset.univ cStar
      (targetPreimageInverseAttack stateEquiv t₀ cStar) = PMF.pure true := by
    unfold permComTargetPreimageGame targetPreimageInverseAttack
    simp [Probability.PMF.monad_bind_eq_bind, evalPerm_inverse, Equiv.apply_symm_apply,
      PMF.bind_const]
  rw [heq]
  simp [Game.succProbability]

/-- Concrete target-preimage refutation over arbitrary `{Within}` via `targetPreimageInverseAttack`.
-/
theorem not_permComTargetPreimage_succWithin_of_inverse
    {Digest Tail State Resource : Type} [DecidableEq Digest] [Fintype State] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) (t₀ : Tail) (cStar : Digest)
    {Within : ℕ → Resource → ProbOracleComp (PermOracleSpec State) State → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r, Within n r (targetPreimageInverseAttack stateEquiv t₀ cStar) ∧ ε n r < 1) :
    ¬ Game.SuccWithin
        (fun A _ => permComTargetPreimageGame stateEquiv Finset.univ cStar A) Within ε := by
  intro h
  rcases hadm with ⟨n, r, hw, hlt⟩
  have hbound := h n r (targetPreimageInverseAttack stateEquiv t₀ cStar) hw
  dsimp only at hbound
  rw [succProbability_targetPreimageInverseAttack] at hbound
  exact not_lt_of_ge hbound hlt

/-- Uniform random permutation evaluation at a fixed `x₀` is uniform on `State`, derived via
`RandomPermutation.uniform_interpret_eq_lazy` on a single forward query from the empty cache. -/
private theorem uniformPerm_map_apply_eq_uniform {State : Type}
    [Fintype State] [DecidableEq State] [Nonempty State] (x₀ : State) :
    (PMF.uniformOfFintype (Equiv.Perm State)).map (fun π => π x₀) =
      PMF.uniformOfFintype State := by
  have hlazy := RandomPermutation.uniform_interpret_eq_lazy
    (OracleComp.query (spec := PermOracleSpec State) (.forward x₀))
  have hlhs :
      (do
        let π ← PMF.uniformOfFintype (Equiv.Perm State)
        OracleComp.interpret (fun q => PMF.pure (evalPerm π q))
          (OracleComp.query (spec := PermOracleSpec State) (.forward x₀))) =
        (PMF.uniformOfFintype (Equiv.Perm State)).map fun π => π x₀ := by
    simp [Probability.PMF.monad_bind_eq_bind, PMF.map, evalPerm_forward, Function.comp_def]
  have hunused : unusedRange ([] : Cache State) = Finset.univ := by
    ext y
    simp [unusedRange, invLookup]
  have hrhs :
      ((OracleComp.interpret (answer (α := State))
        (OracleComp.query (spec := PermOracleSpec State) (.forward x₀))).run []).map Prod.fst =
        PMF.uniformOfFintype State := by
    simp only [OracleComp.run_interpret_query, answer, hunused, List.lookup]
    split_ifs with h
    · rw [PMF.map_comp, show Prod.fst ∘ (fun y : State => (y, [(x₀, y)])) = id from rfl,
        PMF.map_id]
      ext y
      simp
    · exact absurd Finset.univ_nonempty h
  exact hlhs.symm.trans (hlazy.trans hrhs)

/-- For fixed target `cStar` and `x₀ ∈ Valid`, the zero-query guess `pure x₀` succeeds in
`permComTargetPreimageGame` with exact probability `|Tail| / |State|`. -/
theorem succProbability_targetPreimage_pure
    {Digest Tail State : Type} [Fintype Tail] [DecidableEq Digest]
    [Fintype State] [DecidableEq State] [Nonempty State]
    (stateEquiv : State ≃ Digest × Tail) {Valid : Finset State} {x₀ : State} (hx₀ : x₀ ∈ Valid)
    (cStar : Digest) :
    Game.succProbability (permComTargetPreimageGame stateEquiv Valid cStar (pure x₀)) =
      (Fintype.card Tail : ℝ≥0) / (Fintype.card State : ℝ≥0) := by
  have : Nonempty Digest := ⟨(stateEquiv (Classical.arbitrary State)).1⟩
  have : Nonempty Tail := ⟨(stateEquiv (Classical.arbitrary State)).2⟩
  let : Fintype Digest := digestFintypeOfStateEquiv stateEquiv
  have heq : permComTargetPreimageGame stateEquiv Valid cStar (pure x₀) =
      (PMF.uniformOfFintype Digest).map (fun d => decide (d = cStar)) := by
    have h0 : permComTargetPreimageGame stateEquiv Valid cStar (pure x₀) =
        ((PMF.uniformOfFintype (Equiv.Perm State)).map (fun π => π x₀)).map
          (fun y => decide ((stateEquiv y).1 = cStar)) := by
      unfold permComTargetPreimageGame
      simp [Probability.PMF.monad_bind_eq_bind, hx₀, PMF.map, Function.comp_def]
    rw [h0, uniformPerm_map_apply_eq_uniform]
    calc (PMF.uniformOfFintype State).map (fun y => decide ((stateEquiv y).1 = cStar))
        = ((PMF.uniformOfFintype State).map stateEquiv).map
            (fun dt : Digest × Tail => decide (dt.1 = cStar)) := by
            rw [PMF.map_comp]
            rfl
      _ = ((PMF.uniformOfFintype (Digest × Tail)).map Prod.fst).map
            (fun d : Digest => decide (d = cStar)) := by
            rw [PMF.uniformOfFintype_map_equiv stateEquiv, PMF.map_comp]
            rfl
      _ = (PMF.uniformOfFintype Digest).map (fun d : Digest => decide (d = cStar)) := by
            rw [PMF.uniformOfFintype_prod_map_fst]
  rw [heq, Game.succProbability, PMF.map_apply, tsum_fintype]
  simp only [eq_comm (a := true), decide_eq_true_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, PMF.uniformOfFintype_apply]
  have hcardS : Fintype.card State = Fintype.card Digest * Fintype.card Tail :=
    (Fintype.card_congr stateEquiv).trans (Fintype.card_prod Digest Tail)
  have hposD : (Fintype.card Digest : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hposT : (Fintype.card Tail : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, hcardS, Nat.cast_mul]
  field_simp [hposD, hposT]

/-- Concrete zero-query target-preimage refutation over arbitrary `{Within}` for fixed target
`cStar`: any bound `< |Tail| / |State|` is refuted whenever `x₀ ∈ Valid` and `Within` admits
`pure x₀`. -/
theorem not_permComTargetPreimage_succWithin_of_zeroQuery
    {Digest Tail State Resource : Type} [Fintype Tail] [DecidableEq Digest]
    [Fintype State] [DecidableEq State] [Nonempty State]
    (stateEquiv : State ≃ Digest × Tail) {Valid : Finset State} {x₀ : State} (hx₀ : x₀ ∈ Valid)
    (cStar : Digest)
    {Within : ℕ → Resource → ProbOracleComp (PermOracleSpec State) State → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r, Within n r (pure x₀) ∧
      ε n r < (Fintype.card Tail : ℝ≥0) / (Fintype.card State : ℝ≥0)) :
    ¬ Game.SuccWithin
        (fun A _ => permComTargetPreimageGame stateEquiv Valid cStar A) Within ε := by
  intro h
  rcases hadm with ⟨n, r, hw, hlt⟩
  have hbound := h n r (pure x₀) hw
  dsimp only at hbound
  rw [succProbability_targetPreimage_pure stateEquiv hx₀ cStar] at hbound
  exact not_lt_of_ge hbound hlt

/-- Forward-query exhaustion target-preimage attack scanning `xs : List State` via `List.findM?`:
queries `forward x` along `xs`, stops at the first `x ∈ xs` hitting fixed target digest `cStar`,
and returns `fallback` if none match. `xs` may repeat entries, so the attack issues at most
`(xs.length, 0)` forward/inverse queries. -/
def targetPreimageExhaustForwardAttack {Digest Tail State : Type} [DecidableEq Digest]
    (stateEquiv : State ≃ Digest × Tail) (cStar : Digest) (fallback : State)
    (xs : List State) : ProbOracleComp (PermOracleSpec State) State :=
  (·.getD fallback) <$> xs.findM? fun x =>
    (fun y => decide ((stateEquiv y).1 = cStar)) <$>
      ProbOracleComp.query (spec := PermOracleSpec State) (PermQuery.forward x)

/-- `targetPreimageExhaustForwardAttack` makes at most `(xs.length, 0)` forward/inverse queries
(an upper bound even when `xs` contains duplicates or a hit short-circuits early). -/
theorem targetPreimageWithinQueries_exhaustForwardAttack
    {Digest Tail State : Type} [DecidableEq Digest]
    (stateEquiv : State ≃ Digest × Tail) (cStar : Digest) (fallback : State) (xs : List State)
    (n : ℕ) :
    TargetPreimageWithinQueries State n (xs.length, 0)
      (targetPreimageExhaustForwardAttack stateEquiv cStar fallback xs) := by
  rw [TargetPreimageWithinQueries, targetPreimageExhaustForwardAttack,
    isCostBounded_map_iff, isCostBounded_map_iff]
  refine ⟨?_, ?_⟩
  · simpa [permFwdCost] using OracleComp.IsCostBounded.findM? (xs := xs) (n := 1) fun x _ =>
      (isCostBounded_map_iff _ _ 1).mpr (by
        simpa [permFwdCost] using ProbOracleComp.isCostBounded_query
          (spec := PermOracleSpec State) (permFwdCost State) (PermQuery.forward x))
  · simpa [permInvCost] using OracleComp.IsCostBounded.findM? (xs := xs) (n := 0) fun x _ =>
      (isCostBounded_map_iff _ _ 0).mpr (by
        simpa [permInvCost] using ProbOracleComp.isCostBounded_query
          (spec := PermOracleSpec State) (permInvCost State) (PermQuery.forward x))

/-- Under the coverage hypothesis `∀ x : State, x ∈ xs` (`xs` may repeat entries) and
`Valid = Finset.univ`, `targetPreimageExhaustForwardAttack` finds a preimage of fixed target `cStar`
with exact probability `1` using at most `xs.length` forward queries and `0` inverse queries. -/
theorem succProbability_targetPreimageExhaustForwardAttack
    {Digest Tail State : Type} [DecidableEq Digest] [Fintype State] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) (t₀ : Tail) (cStar : Digest)
    (fallback : State) (xs : List State) (hcover : ∀ x : State, x ∈ xs) :
    Game.succProbability (permComTargetPreimageGame stateEquiv Finset.univ cStar
      (targetPreimageExhaustForwardAttack stateEquiv cStar fallback xs)) = 1 := by
  have heq : permComTargetPreimageGame stateEquiv Finset.univ cStar
      (targetPreimageExhaustForwardAttack stateEquiv cStar fallback xs) = PMF.pure true := by
    dsimp only [permComTargetPreimageGame]
    rw [targetPreimageExhaustForwardAttack]
    have hpi : ∀ π : Equiv.Perm State,
        (OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (evalPerm π q))
          ((·.getD fallback) <$> xs.findM? fun x =>
            (fun y => decide ((stateEquiv y).1 = cStar)) <$>
              ProbOracleComp.query (spec := PermOracleSpec State) (PermQuery.forward x))).bind
          (fun x => PMF.pure (decide (x ∈ Finset.univ ∧ (stateEquiv (π x)).1 = cStar))) =
        PMF.pure true := by
      intro π
      rw [OracleComp.interpret_map, interpret_findM?_forward, ← Probability.PMF.monad_pure_eq_pure,
        map_pure, Probability.PMF.monad_pure_eq_pure, PMF.pure_bind]
      have hex : (xs.find? fun x => decide ((stateEquiv (π x)).1 = cStar)).isSome :=
        List.find?_isSome.mpr
          ⟨π.symm (stateEquiv.symm (cStar, t₀)), hcover _, by simp⟩
      rcases Option.isSome_iff_exists.mp hex with ⟨z, hz⟩
      have hhit := List.find?_some hz
      rw [decide_eq_true_eq] at hhit
      simp [hz, hhit]
    simpa [Probability.PMF.monad_bind_eq_bind] using
      (by simp_rw [hpi, PMF.bind_const] :
        ((PMF.uniformOfFintype (Equiv.Perm State)).bind fun π =>
          (OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (evalPerm π q))
            ((·.getD fallback) <$> xs.findM? fun x =>
              (fun y => decide ((stateEquiv y).1 = cStar)) <$>
                ProbOracleComp.query (spec := PermOracleSpec State)
                  (PermQuery.forward x))).bind
            fun x => PMF.pure (decide (x ∈ Finset.univ ∧ (stateEquiv (π x)).1 = cStar))) =
        PMF.pure true)
  rw [heq]
  simp [Game.succProbability]

/-- Concrete forward-exhaustion refutation over arbitrary `{Within}` (`Valid = Finset.univ`,
fixed target `cStar`) under the coverage hypothesis `∀ x : State, x ∈ xs` (with `xs.length` upper
bounding forward queries). -/
theorem not_permComTargetPreimage_succWithin_of_exhaustForward
    {Digest Tail State Resource : Type} [DecidableEq Digest] [Fintype State] [DecidableEq State]
    (stateEquiv : State ≃ Digest × Tail) (t₀ : Tail) (cStar : Digest)
    (fallback : State) (xs : List State) (hcover : ∀ x : State, x ∈ xs)
    {Within : ℕ → Resource → ProbOracleComp (PermOracleSpec State) State → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r,
      Within n r (targetPreimageExhaustForwardAttack stateEquiv cStar fallback xs) ∧ ε n r < 1) :
    ¬ Game.SuccWithin
        (fun A _ => permComTargetPreimageGame stateEquiv Finset.univ cStar A) Within ε := by
  intro h
  rcases hadm with ⟨n, r, hw, hlt⟩
  have hbound := h n r (targetPreimageExhaustForwardAttack stateEquiv cStar fallback xs) hw
  dsimp only at hbound
  rw [succProbability_targetPreimageExhaustForwardAttack stateEquiv t₀ cStar fallback xs hcover]
    at hbound
  exact not_lt_of_ge hbound hlt

end Cslib.Crypto.Protocols.Commitment.IdealPerm
