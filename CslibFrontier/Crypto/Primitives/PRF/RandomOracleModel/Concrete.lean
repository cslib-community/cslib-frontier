/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRF.RandomOracleModel
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete random-oracle PRF bounds and key-search attacks

Packages the query-bounded random-oracle-model PRF bounds from
`CslibFrontier.Crypto.Primitives.PRF.RandomOracleModel` into `Game.IndistinguishableWithin`,
connects them to total query budgets and asymptotic `Game.Indistinguishable`, and constructs
concrete distinguishing attacks over arbitrary `{Within}` resource predicates:

* **Concrete bounds:** `ROWithinQueries`, `ROWithinFamilyQueries`, and `ROWithinTotalQueries`
  express oracle-query and total-query budgets for `roRealExperiment` vs `roIdealExperiment`.
  `roPrependKey_indistinguishableWithin`, `roPrependKey_indistinguishableWithin_min_one`,
  `roPrependKey_indistinguishableWithin_family`, and
  `roPrependKey_keyAppend_indistinguishableWithin` expose `Q / |Key|` and `min 1 (Q / |Key|)`.
  `roPrependKey_indistinguishable_of_queryBounded` bridges to asymptotic security via
  `Game.IndistinguishableWithin.indistinguishable`.
* **Sharp key-search / query-exhaustion attack:** `roKeySearchDistinguisher encode x₀ keys` queries
  `F(x₀)` once (`0` RO queries) and probes `O(encode k x₀)` for `k ∈ keys` (`|keys|` RO queries).
  Under `Function.Injective2 encode` and `keys.Nodup`, its advantage is shown to equal
  `(|keys| / |Key|) * (1 - |T|⁻¹) ^ |keys|` (`roAdvantage_roKeySearchDistinguisher`), refuting
  `Game.IndistinguishableWithin` over arbitrary `{Within}` for any strictly smaller error surface.
* **Zero-query collapse attack:** `roCollapseDistinguisher` queries `F(x₀)` and `F(x₁)` (`0` RO
  queries) and catches non-injective `encode ·` collapsing `x₀` and `x₁` across all keys with
  exact advantage `1 - |Y|⁻¹` (`roAdvantage_roCollapseDistinguisher`).
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Crypto Cslib.OracleComp Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### Query-bounded concrete security for `prependKey` -/

/-- Random-oracle-only query budget `Q` (ignoring `F`-queries) for a fixed `ROAdversary`. -/
@[expose] def ROWithinQueries {X Y M T : Type} (_n Q : ℕ)
    (A : ROAdversary X Y M T) : Prop :=
  A.IsOracleQueryBounded Q

/-- Increasing the random-oracle query budget preserves `ROWithinQueries`. -/
theorem roWithinQueries_mono {X Y M T : Type} {n Q Q' : ℕ} {A : ROAdversary X Y M T}
    (hQ : ROWithinQueries n Q A) (hle : Q ≤ Q') :
    ROWithinQueries n Q' A :=
  hQ.mono hle

/-- Security-parameter-indexed random-oracle query budget `Q` for an `ROAdversary` family. -/
@[expose] def ROWithinFamilyQueries {X Y M T : ℕ → Type} (n Q : ℕ)
    (A : ∀ n, ROAdversary (X n) (Y n) (M n) (T n)) : Prop :=
  (A n).IsOracleQueryBounded Q

/-- Increasing the family random-oracle query budget preserves `ROWithinFamilyQueries`. -/
theorem roWithinFamilyQueries_mono {X Y M T : ℕ → Type} {n Q Q' : ℕ}
    {A : ∀ n, ROAdversary (X n) (Y n) (M n) (T n)}
    (hQ : ROWithinFamilyQueries n Q A) (hle : Q ≤ Q') :
    ROWithinFamilyQueries n Q' A :=
  hQ.mono hle

/-- Total external query budget (counting both `F`-queries and `O`-queries). -/
@[expose] def ROWithinTotalQueries {X Y M T : Type} (_n Q : ℕ)
    (A : ROAdversary X Y M T) : Prop :=
  ProbOracleComp.IsQueryBounded A Q

/-- A total external query budget implies the corresponding random-oracle query budget. -/
theorem roWithinQueries_of_total {X Y M T : Type} {n Q : ℕ} {A : ROAdversary X Y M T}
    (hQ : ROWithinTotalQueries n Q A) : ROWithinQueries n Q A :=
  ROAdversary.IsOracleQueryBounded.of_isQueryBounded hQ

/-- Concrete `Game.IndistinguishableWithin` bound for `prependKey encode` under `ROWithinQueries`
with error surface `(Q : ℝ≥0) / (Fintype.card Key : ℝ≥0)`. -/
theorem roPrependKey_indistinguishableWithin
    {Key X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T]
    [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} (hencode : Function.Injective2 encode) :
    Game.IndistinguishableWithin
      (fun (A : ROAdversary X T M T) _ => ProbComp.eval (roRealExperiment (prependKey encode) A))
      (fun A _ => ProbComp.eval (roIdealExperiment A))
      ROWithinQueries
      (fun _ Q => (Q : ℝ≥0) / (Fintype.card Key : ℝ≥0)) := by
  intro _ _ A hQ
  exact NNReal.coe_le_coe.mp (roAdvantage_prependKey_le hencode hQ)

/-- Clamped concrete `Game.IndistinguishableWithin` bound `min 1 (Q / |Key|)` for
`prependKey encode`. -/
theorem roPrependKey_indistinguishableWithin_min_one
    {Key X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T]
    [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} (hencode : Function.Injective2 encode) :
    Game.IndistinguishableWithin
      (fun (A : ROAdversary X T M T) _ => ProbComp.eval (roRealExperiment (prependKey encode) A))
      (fun A _ => ProbComp.eval (roIdealExperiment A))
      ROWithinQueries
      (fun _ Q => min 1 ((Q : ℝ≥0) / (Fintype.card Key : ℝ≥0))) := by
  intro n Q A hQ
  exact le_min (Game.advantage_le_one _ _)
    (roPrependKey_indistinguishableWithin hencode n Q A hQ)

/-- Concrete `Game.IndistinguishableWithin` transfer to total external query budgets via
`Game.IndistinguishableWithin.of_within`. -/
theorem roPrependKey_indistinguishableWithin_totalQueries
    {Key X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T]
    [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} (hencode : Function.Injective2 encode) :
    Game.IndistinguishableWithin
      (fun (A : ROAdversary X T M T) _ => ProbComp.eval (roRealExperiment (prependKey encode) A))
      (fun A _ => ProbComp.eval (roIdealExperiment A))
      ROWithinTotalQueries
      (fun _ Q => min 1 ((Q : ℝ≥0) / (Fintype.card Key : ℝ≥0))) :=
  (roPrependKey_indistinguishableWithin_min_one hencode).of_within (fun _ Q => Q)
    fun _ _ _ hQ => roWithinQueries_of_total hQ

/-- Concrete `Game.IndistinguishableWithin` bound specialized to `keyAppend κ L`. -/
theorem roPrependKey_keyAppend_indistinguishableWithin
    {T : Type} [Fintype T] [Nonempty T] (κ L : ℕ) :
    Game.IndistinguishableWithin
      (fun (A : ROAdversary (BitString.shortWords L) T (BitString.shortWords (κ + L)) T) _ =>
        ProbComp.eval (roRealExperiment (prependKey (keyAppend κ L)) A))
      (fun A _ => ProbComp.eval (roIdealExperiment A))
      ROWithinQueries
      (fun _ Q => min 1 ((Q : ℝ≥0) / (2 : ℝ≥0) ^ κ)) := by
  intro _ _ A hQ
  exact le_min (Game.advantage_le_one _ _)
    (NNReal.coe_le_coe.mp (by
      simpa using roAdvantage_prependKey_keyAppend_le (T := T) κ L hQ))

/-- Security-parameter-indexed concrete `Game.IndistinguishableWithin` bound for
`prependKey (encode n)` under `ROWithinFamilyQueries`. -/
theorem roPrependKey_indistinguishableWithin_family
    {Key X M T : ℕ → Type} [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    {encode : ∀ n, Key n → X n → M n} (hencode : ∀ n, Function.Injective2 (encode n)) :
    Game.IndistinguishableWithin
      (fun (A : ∀ n, ROAdversary (X n) (T n) (M n) (T n)) n =>
        ProbComp.eval (roRealExperiment (prependKey (encode n)) (A n)))
      (fun A n => ProbComp.eval (roIdealExperiment (A n)))
      ROWithinFamilyQueries
      (fun n Q => min 1 ((Q : ℝ≥0) / (Fintype.card (Key n) : ℝ≥0))) :=
  fun n _ _ hQ =>
    le_min (Game.advantage_le_one _ _)
      (NNReal.coe_le_coe.mp (roAdvantage_prependKey_le (hencode n) hQ))

/-- Concrete-to-asymptotic bridge: via `Game.IndistinguishableWithin.indistinguishable`, if every
adversary in `Admissible` obeys a polynomially bounded `ROWithinFamilyQueries` schedule and
`1 / |Key n|` is negligible, then `roRealExperiment (prependKey (encode n))` and
`roIdealExperiment` are asymptotically `Game.Indistinguishable`. -/
theorem roPrependKey_indistinguishable_of_queryBounded
    {Key X M T : ℕ → Type} [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    {encode : ∀ n, Key n → X n → M n} (hencode : ∀ n, Function.Injective2 (encode n))
    (hkey : Negligible fun n => (Fintype.card (Key n) : ℝ≥0)⁻¹)
    {Admissible : (∀ n, ROAdversary (X n) (T n) (M n) (T n)) → Prop}
    (hsched : ∀ A, Admissible A →
      ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, ROWithinFamilyQueries n (Q n) A) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (roRealExperiment (prependKey (encode n)) (A n)))
      (fun A n => ProbComp.eval (roIdealExperiment (A n)))
      Admissible := by
  refine (roPrependKey_indistinguishableWithin_family hencode).indistinguishable
    PolynomiallyBounded hsched fun Q hQ => ?_
  have hmul : Negligible fun n => (Q n : ℝ≥0) * (Fintype.card (Key n) : ℝ≥0)⁻¹ :=
    hkey.polynomiallyBounded_mul hQ
  exact negligible_of_le hmul fun n => (min_le_right _ _).trans_eq (div_eq_mul_inv _ _)

/-! ### Sharp key-search / query-exhaustion and zero-query collapse attacks -/

/-- Recursive random-oracle scan testing whether `O(encode k x₀) = y` for any `k ∈ keys`. -/
def roKeySearchLoop {Key X M T : Type} [DecidableEq T]
    (encode : Key → X → M) (x₀ : X) (y : T) : List Key → ROAdversary X T M T
  | [] => (pure false : ProbOracleComp (ROSpec X T M T) Bool)
  | k :: rest => (do
    let t ← ProbOracleComp.query (spec := ROSpec X T M T) (Sum.inr (encode k x₀))
    if t = y then pure true else roKeySearchLoop encode x₀ y rest :
    ProbOracleComp (ROSpec X T M T) Bool)

/-- `keys.length`-RO-query key-search distinguisher: makes one free `F(x₀)` query and probes
`O(encode k x₀)` for every `k ∈ keys`, matching `(keys.length / |Key|) * (1 - |T|⁻¹)^keys.length`.
-/
def roKeySearchDistinguisher {Key X M T : Type} [DecidableEq T]
    (encode : Key → X → M) (x₀ : X) (keys : List Key) : ROAdversary X T M T := (do
  let y ← ProbOracleComp.query (spec := ROSpec X T M T) (Sum.inl x₀)
  roKeySearchLoop encode x₀ y keys : ProbOracleComp (ROSpec X T M T) Bool)

/-- `roKeySearchLoop` makes at most `keys.length` random-oracle queries. -/
private theorem isOracleQueryBounded_roKeySearchLoop
    {Key X M T : Type} [DecidableEq T]
    (encode : Key → X → M) (x₀ : X) (y : T) : ∀ keys : List Key,
    ROAdversary.IsOracleQueryBounded (roKeySearchLoop encode x₀ y keys) keys.length
  | [] => OracleComp.IsCostBounded.pure false 0
  | k :: rest => by
    have ih := isOracleQueryBounded_roKeySearchLoop encode x₀ y rest
    rw [roKeySearchLoop]
    have hcont : ∀ t : T,
        ROAdversary.IsOracleQueryBounded
          (if t = y then (pure true : ProbOracleComp (ROSpec X T M T) Bool)
       else roKeySearchLoop encode x₀ y rest) rest.length := by
      intro t
      split_ifs
      · exact (OracleComp.IsCostBounded.pure true 0).mono (Nat.zero_le _)
      · exact ih
    have hq := ProbOracleComp.isCostBounded_query (spec := ROSpec X T M T)
      (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inr (encode k x₀))
    simpa [ROAdversary.IsOracleQueryBounded, List.length_cons, Nat.add_comm] using hq.bind hcont

/-- `roKeySearchDistinguisher` has exact random-oracle query budget `keys.length`. -/
theorem roWithinQueries_roKeySearchDistinguisher
    {Key X M : Type} (T : Type) [DecidableEq T]
    (encode : Key → X → M) (x₀ : X) (keys : List Key) (n : ℕ) :
    ROWithinQueries n keys.length (roKeySearchDistinguisher (T := T) encode x₀ keys) := by
  rw [ROWithinQueries, ROAdversary.IsOracleQueryBounded, roKeySearchDistinguisher]
  have hq := ProbOracleComp.isCostBounded_query (spec := ROSpec X T M T)
    (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inl x₀)
  simpa using hq.bind (fun y => isOracleQueryBounded_roKeySearchLoop encode x₀ y keys)

/-- Interpreting `roKeySearchLoop` against deterministic `(g, O)` returns `true` iff some
`k ∈ keys` satisfies `O (encode k x₀) = y`. -/
private theorem interpret_roKeySearchLoop
    {Key X M T : Type} [DecidableEq T]
    (encode : Key → X → M) (x₀ : X) (g : X → T) (O : M → T) (y : T) : ∀ keys : List Key,
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle
        (OracleComp.sumHandler (fun x => PMF.pure (g x)) (fun m => PMF.pure (O m))))
      (roKeySearchLoop encode x₀ y keys) =
      PMF.pure (decide (∃ k ∈ keys, O (encode k x₀) = y))
  | [] => by simp [roKeySearchLoop]
  | k :: rest => by
    have ih := interpret_roKeySearchLoop encode x₀ g O y rest
    simp only [roKeySearchLoop, OracleComp.interpret_bind]
    by_cases h : O (encode k x₀) = y
    · simp [h]
    · simp [h, ih]

/-- For a finite domain `I`, the uniform probability that a random `h : I → T` avoids `y : T`
everywhere on `I` is `((Fintype.card T : ℝ≥0∞) - 1) / Fintype.card T` raised to `|I|`. -/
private theorem uniform_avoid_prob
    {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T] [DecidableEq T] (y : T) :
    ((PMF.uniformOfFintype (I → T)).bind fun h =>
      PMF.pure (decide (∃ i : I, h i = y))) true =
      1 - (((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞)) ^ Fintype.card I := by
  let g : (I → T) → Bool := fun h => decide (∃ i : I, h i = y)
  have hsum : ((PMF.uniformOfFintype (I → T)).map g) false +
      ((PMF.uniformOfFintype (I → T)).map g) true = 1 := by
    rw [← tsum_bool]
    exact PMF.tsum_coe _
  have hfalse : ((PMF.uniformOfFintype (I → T)).map g) false =
      (((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞)) ^ Fintype.card I := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, eq_comm (a := false), ← Finset.sum_filter, g]
    let e : {h : I → T // ∀ i, h i ≠ y} ≃ (I → {t : T // t ≠ y}) :=
      { toFun := fun h i => ⟨h.val i, h.property i⟩
        invFun := fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard :
        ((Finset.univ : Finset (I → T)).filter fun h =>
          decide (∃ i, h i = y) = false).card =
          (Fintype.card T - 1) ^ Fintype.card I := by
      have heq : ((Finset.univ : Finset (I → T)).filter fun h =>
          decide (∃ i, h i = y) = false) =
          (Finset.univ.filter fun h : I → T => ∀ i, h i ≠ y) := by
        ext h; simp
      rw [heq, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
        Fintype.card_subtype_compl]
      simp
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Fintype.card_fun, Nat.cast_pow, Nat.cast_pow,
      ← div_eq_mul_inv, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
      ← ENNReal.div_rpow_of_nonneg _ _ (Nat.cast_nonneg _), ENNReal.rpow_natCast]
    congr 2
    have h1 : 1 ≤ Fintype.card T := Fintype.card_pos
    exact ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top (by exact_mod_cast Nat.sub_add_cancel h1)
  have hne_top : ((PMF.uniformOfFintype (I → T)).map g) false ≠ ⊤ := PMF.apply_ne_top _ _
  have htrue : ((PMF.uniformOfFintype (I → T)).map g) true =
      1 - ((PMF.uniformOfFintype (I → T)).map g) false :=
    ENNReal.eq_sub_of_add_eq hne_top (by rwa [add_comm])
  simpa [PMF.map, Function.comp_def, g] using htrue.trans (by rw [hfalse])

/-- Exact ideal-experiment acceptance probability of `roKeySearchDistinguisher` along an injective
key-encoding list `keys`. -/
private theorem eval_roIdeal_roKeySearchDistinguisher
    {Key X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T] [DecidableEq T]
    [Fintype X] [DecidableEq X]
    {encode : Key → X → M} (hencode : Function.Injective2 encode) (x₀ : X)
    {keys : List Key} (hnd : keys.Nodup) :
    ProbComp.eval (roIdealExperiment (roKeySearchDistinguisher (T := T) encode x₀ keys)) true =
      1 - (((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞)) ^ keys.length := by
  let I : Finset M := (keys.map (fun k => encode k x₀)).toFinset
  have hndM : (keys.map (fun k => encode k x₀)).Nodup :=
    hnd.map fun _ _ h => (hencode h).1
  have hIcard : I.card = keys.length := by
    rw [List.toFinset_card_of_nodup hndM, List.length_map]
  have hmem : ∀ (O : M → T) (y : T),
      decide (∃ k ∈ keys, O (encode k x₀) = y) = decide (∃ i : I, I.restrict O i = y) := by
    intro O y
    by_cases h : ∃ k ∈ keys, O (encode k x₀) = y
    · have h' : ∃ i : I, I.restrict O i = y := by
        rcases h with ⟨k, hk, hOk⟩
        exact ⟨⟨encode k x₀, List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩)⟩, hOk⟩
      rw [decide_eq_true h, decide_eq_true h']
    · have h' : ¬ ∃ i : I, I.restrict O i = y := by
        rintro ⟨⟨m, hm⟩, hOm⟩
        rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨k, hk, rfl⟩
        exact h ⟨k, hk, hOm⟩
      rw [decide_eq_false h, decide_eq_false h']
  rw [eval_roIdealExperiment]
  have hbind : ∀ (O : M → T) (f : X → T),
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (OracleComp.sumHandler (fun x => PMF.pure (f x)) (fun m => PMF.pure (O m))))
        (roKeySearchDistinguisher encode x₀ keys) =
        PMF.pure (decide (∃ i : I, I.restrict O i = f x₀)) := by
    intro O f
    unfold roKeySearchDistinguisher
    rw [OracleComp.interpret_bind, ProbOracleComp.query, OracleComp.interpret_query]
    dsimp only [OracleComp.sumHandler]
    change PMF.bind (PMF.pure (f x₀)) _ = _
    rw [PMF.pure_bind, interpret_roKeySearchLoop]
    exact congrArg PMF.pure (hmem O (f x₀))
  simp_rw [hbind, PMF.bind_comm (PMF.uniformOfFintype (M → T))]
  have hinner : ∀ f : X → T,
      ((PMF.uniformOfFintype (M → T)).bind fun O =>
        PMF.pure (decide (∃ i : I, I.restrict O i = f x₀))) true =
        1 - (((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞)) ^ keys.length := by
    intro f
    calc ((PMF.uniformOfFintype (M → T)).bind fun O =>
          PMF.pure (decide (∃ i : I, I.restrict O i = f x₀))) true
        = ((PMF.uniformOfFintype (I → T)).bind fun h =>
            PMF.pure (decide (∃ i : I, h i = f x₀))) true := by
            simpa using congrFun (congrArg DFunLike.coe
              (Probability.PMF.uniformOfFintype_pi_bind_restrict (π := fun _ : M => T) I
                (fun h => PMF.pure (decide (∃ i : I, h i = f x₀))))) true
      _ = 1 - (((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞)) ^ keys.length := by
            simpa [Fintype.card_coe, hIcard] using uniform_avoid_prob (I := I) (f x₀)
  rw [PMF.bind_apply, tsum_fintype]
  simp only [hinner, ← Finset.sum_mul, PMF.uniformOfFintype_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

/-- Exact real-experiment acceptance probability conditioned on `key* ∉ keys`, matching the ideal
avoidance expression. -/
private theorem roReal_miss_prob_eq
    {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T] [DecidableEq T]
    (I : Finset M) {mStar : M} (hmStar : mStar ∉ I) :
    ((PMF.uniformOfFintype (M → T)).bind fun O =>
      PMF.pure (decide (∃ i : I, O i.val = O mStar))) true =
      1 - (((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞)) ^ I.card := by
  let I' : Finset M := insert mStar I
  let e : (I' → T) ≃ T × (I → T) :=
    { toFun := fun h =>
        (h ⟨mStar, Finset.mem_insert_self mStar I⟩,
          fun i => h ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
      invFun := fun p j =>
        if h : j.val = mStar then p.1
        else p.2 ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left h⟩
      left_inv := fun h => by
        funext j
        rcases j with ⟨m, hm⟩
        by_cases hjm : m = mStar
        · subst hjm; simp
        · simp [hjm]
      right_inv := fun ⟨y, h₀⟩ => by
        ext1
        · simp
        · funext i
          have hne : i.val ≠ mStar := fun h => hmStar (h ▸ i.property)
          simp [hne] }
  have hrewrite : ∀ O : M → T,
      (∃ i : I, O i.val = O mStar) ↔
        (∃ i : I, (e (I'.restrict O)).2 i = (e (I'.restrict O)).1) := fun _ => Iff.rfl
  calc ((PMF.uniformOfFintype (M → T)).bind fun O =>
        PMF.pure (decide (∃ i : I, O i.val = O mStar))) true
      = ((PMF.uniformOfFintype (M → T)).bind fun O =>
          PMF.pure (decide (∃ i : I, (e (I'.restrict O)).2 i = (e (I'.restrict O)).1))) true := by
          simp_rw [hrewrite]
    _ = ((PMF.uniformOfFintype (I' → T)).bind fun h =>
          PMF.pure (decide (∃ i : I, (e h).2 i = (e h).1))) true := by
          simpa using congrFun (congrArg DFunLike.coe
            (Probability.PMF.uniformOfFintype_pi_bind_restrict (π := fun _ : M => T) I'
              (fun h => PMF.pure (decide (∃ i : I, (e h).2 i = (e h).1))))) true
    _ = ((PMF.uniformOfFintype (T × (I → T))).bind fun p =>
          PMF.pure (decide (∃ i : I, p.2 i = p.1))) true := by
          rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
          rfl
    _ = ((PMF.uniformOfFintype T).bind fun y =>
          (PMF.uniformOfFintype (I → T)).bind fun h =>
            PMF.pure (decide (∃ i : I, h i = y))) true := by
          rw [← Probability.PMF.uniformOfFintype_prod]
          simp [PMF.bind_bind, PMF.bind_map]
    _ = 1 - (((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞)) ^ I.card := by
          rw [PMF.bind_apply, tsum_fintype]
          have hconst : ∀ y : T,
              ((PMF.uniformOfFintype (I → T)).bind fun h =>
                PMF.pure (decide (∃ i : I, h i = y))) true =
                1 - (((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞)) ^ I.card :=
            fun y => by simpa [Fintype.card_coe] using uniform_avoid_prob (I := I) y
          simp_rw [hconst, ← Finset.sum_mul, PMF.uniformOfFintype_apply, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), one_mul]

private theorem miss_prob_toReal (T : Type) [Fintype T] [Nonempty T] (k : ℕ) :
    (1 - (((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞)) ^ k).toReal =
      1 - (1 - (Fintype.card T : ℝ)⁻¹) ^ k := by
  have hTpos : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiv1 : ((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞) ≤ 1 :=
    (ENNReal.div_le_div_right tsub_le_self _).trans ENNReal.div_self_le_one
  have hle1 : (((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞)) ^ k ≤ 1 :=
    pow_le_one' hdiv1 k
  rw [ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_sub_of_le (by exact_mod_cast Fintype.card_pos)
      (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast, ENNReal.toReal_one]
  congr 2
  field_simp [hTpos]

/-- Helper splitting uniform key sum into keys inside vs outside `keys`. -/
private theorem sum_key_split_real {Key : Type} [Fintype Key] [DecidableEq Key]
    (keys : List Key) (hnd : keys.Nodup) (p_miss : ℝ≥0∞) :
    (∑ kStar : Key, (Fintype.card Key : ℝ≥0∞)⁻¹ *
        (if kStar ∈ keys then (1 : ℝ≥0∞) else p_miss)) =
      (keys.length : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ +
        ((Fintype.card Key - keys.length : ℕ) : ℝ≥0∞) *
          (Fintype.card Key : ℝ≥0∞)⁻¹ * p_miss := by
  let S : Finset Key := keys.toFinset
  have hScard : S.card = keys.length := List.toFinset_card_of_nodup hnd
  have heqite : ∀ kStar : Key,
      (Fintype.card Key : ℝ≥0∞)⁻¹ * (if kStar ∈ keys then (1 : ℝ≥0∞) else p_miss) =
        if kStar ∈ S then (Fintype.card Key : ℝ≥0∞)⁻¹ * 1
        else (Fintype.card Key : ℝ≥0∞)⁻¹ * p_miss := fun kStar => by
    by_cases h : kStar ∈ keys <;> simp [S, h]
  have hsplit : (∑ kStar : Key, if kStar ∈ S then (Fintype.card Key : ℝ≥0∞)⁻¹ * 1
      else (Fintype.card Key : ℝ≥0∞)⁻¹ * p_miss) =
      (∑ kStar ∈ S, (Fintype.card Key : ℝ≥0∞)⁻¹ * 1) +
        ∑ kStar ∈ Sᶜ, (Fintype.card Key : ℝ≥0∞)⁻¹ * p_miss := by
    rw [← Finset.sum_add_sum_compl S]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => by simp [hk])
      (Finset.sum_congr rfl fun k hk => by simp only [Finset.mem_compl] at hk; simp [hk])
  simp_rw [heqite, hsplit]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_compl, mul_assoc, hScard]

/-- Deterministic oracle interpretation of `roKeySearchDistinguisher` under `(O, kStar)`. -/
private theorem eval_roKeySearchDistinguisher_inner
    {Key X M T : Type} [DecidableEq M] [DecidableEq T]
    (encode : Key → X → M) (x₀ : X) (keys : List Key) (O : M → T) (kStar : Key) :
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifOracle
        (OracleComp.sumHandler (fun x => PMF.pure (prependKey encode O kStar x))
          (fun m => PMF.pure (O m))))
      (roKeySearchDistinguisher encode x₀ keys) =
      PMF.pure (decide (∃ i : (keys.map (fun k => encode k x₀)).toFinset,
        O i.val = O (encode kStar x₀))) := by
  classical
  let I : Finset M := (keys.map (fun k => encode k x₀)).toFinset
  have hmem : ∀ y : T, decide (∃ k ∈ keys, O (encode k x₀) = y) = decide (∃ i : I, O i.val = y) :=
    fun y => by
      by_cases h : ∃ k ∈ keys, O (encode k x₀) = y
      · rcases h with ⟨k, hk, hOk⟩
        have h' : ∃ i : I, O i.val = y :=
          ⟨⟨encode k x₀, List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩)⟩, hOk⟩
        rw [decide_eq_true ⟨k, hk, hOk⟩, decide_eq_true h']
      · have h' : ¬ ∃ i : I, O i.val = y := by
          rintro ⟨⟨m, hm⟩, hOm⟩
          rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨k, hk, rfl⟩
          exact h ⟨k, hk, hOm⟩
        rw [decide_eq_false h, decide_eq_false h']
  unfold roKeySearchDistinguisher
  rw [OracleComp.interpret_bind, ProbOracleComp.query, OracleComp.interpret_query]
  dsimp only [OracleComp.sumHandler]
  change PMF.bind (PMF.pure (prependKey encode O kStar x₀)) _ = _
  rw [PMF.pure_bind, interpret_roKeySearchLoop, prependKey_apply]
  exact congrArg PMF.pure (hmem (O (encode kStar x₀)))

/-- Exact real-experiment acceptance probability of `roKeySearchDistinguisher`. -/
private theorem eval_roReal_roKeySearchDistinguisher
    {Key X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T] [DecidableEq T]
    [Fintype Key] [Nonempty Key]
    {encode : Key → X → M} (hencode : Function.Injective2 encode) (x₀ : X)
    {keys : List Key} (hnd : keys.Nodup) :
    (ProbComp.eval (roRealExperiment (prependKey encode)
        (roKeySearchDistinguisher (T := T) encode x₀ keys)) true).toReal =
      (keys.length : ℝ) / (Fintype.card Key : ℝ) +
        (1 - (keys.length : ℝ) / (Fintype.card Key : ℝ)) *
          (1 - (1 - (Fintype.card T : ℝ)⁻¹) ^ keys.length) := by
  classical
  let I : Finset M := (keys.map (fun k => encode k x₀)).toFinset
  have hIcard : I.card = keys.length := by
    rw [List.toFinset_card_of_nodup (hnd.map fun _ _ h => (hencode h).1), List.length_map]
  rw [eval_roRealExperiment]
  have hbind : ∀ (O : M → T) (kStar : Key),
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (OracleComp.sumHandler (fun x => PMF.pure (prependKey encode O kStar x))
            (fun m => PMF.pure (O m))))
        (roKeySearchDistinguisher encode x₀ keys) =
        PMF.pure (decide (∃ i : I, O i.val = O (encode kStar x₀))) :=
    fun O kStar => by simpa [I] using eval_roKeySearchDistinguisher_inner encode x₀ keys O kStar
  simp_rw [hbind, PMF.bind_comm (PMF.uniformOfFintype (M → T))]
  let p_miss : ℝ≥0∞ :=
    1 - (((Fintype.card T : ℝ≥0∞) - 1) / (Fintype.card T : ℝ≥0∞)) ^ keys.length
  have hterm : ∀ kStar : Key,
      ((PMF.uniformOfFintype (M → T)).bind fun O =>
        PMF.pure (decide (∃ i : I, O i.val = O (encode kStar x₀)))) true =
        if kStar ∈ keys then 1 else p_miss := by
    intro kStar
    split_ifs with hk
    · have hex : ∀ O : M → T,
          decide (∃ i : I, O i.val = O (encode kStar x₀)) = true := fun O =>
        decide_eq_true ⟨⟨encode kStar x₀,
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨kStar, hk, rfl⟩)⟩, rfl⟩
      rw [show (fun O => PMF.pure (decide (∃ i : I, O i.val = O (encode kStar x₀)))) =
        (fun _ : M → T => PMF.pure true) from funext fun O => congrArg PMF.pure (hex O)]
      simp [PMF.bind_const]
    · have hmStar : encode kStar x₀ ∉ I := by
        intro hmemI
        rcases List.mem_map.mp (List.mem_toFinset.mp hmemI) with ⟨k, hk', heq⟩
        exact hk ((hencode heq).1 ▸ hk')
      simpa [p_miss, hIcard] using roReal_miss_prob_eq (T := T) I hmStar
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [PMF.uniformOfFintype_apply, hterm, sum_key_split_real keys hnd p_miss]
  have hp_top : p_miss ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have hKey_ne : (Fintype.card Key : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ENNReal.toReal_add
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr hKey_ne))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr hKey_ne)) hp_top)]
  have hS_le : keys.length ≤ Fintype.card Key := by
    simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ keys.toFinset
  have hcard_pos : (Fintype.card Key : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, miss_prob_toReal T keys.length, Nat.cast_sub hS_le]
  field_simp

/-- **Exact key-search / query-exhaustion theorem:** under `Function.Injective2 encode` and
`keys.Nodup`, the `keys.length`-RO-query distinguisher `roKeySearchDistinguisher encode x₀ keys`
achieves exact advantage `(keys.length / |Key|) * (1 - |T|⁻¹)^keys.length`. -/
theorem roAdvantage_roKeySearchDistinguisher
    {Key X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T] [DecidableEq T]
    [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} (hencode : Function.Injective2 encode) (x₀ : X)
    {keys : List Key} (hnd : keys.Nodup) :
    (roAdvantage (prependKey encode) (roKeySearchDistinguisher (T := T) encode x₀ keys) : ℝ) =
      ((keys.length : ℝ) / (Fintype.card Key : ℝ)) *
        (1 - (Fintype.card T : ℝ)⁻¹) ^ keys.length := by
  classical
  rw [roAdvantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    eval_roReal_roKeySearchDistinguisher hencode x₀ hnd,
    eval_roIdeal_roKeySearchDistinguisher hencode x₀ hnd, miss_prob_toReal T keys.length]
  have hdiff :
      ((keys.length : ℝ) / (Fintype.card Key : ℝ) +
          (1 - (keys.length : ℝ) / (Fintype.card Key : ℝ)) *
            (1 - (1 - (Fintype.card T : ℝ)⁻¹) ^ keys.length)) -
        (1 - (1 - (Fintype.card T : ℝ)⁻¹) ^ keys.length) =
        ((keys.length : ℝ) / (Fintype.card Key : ℝ)) *
          (1 - (Fintype.card T : ℝ)⁻¹) ^ keys.length := by ring
  rw [hdiff, abs_of_nonneg]
  refine mul_nonneg (by positivity) (pow_nonneg ?_ _)
  have h1 : (Fintype.card T : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  linarith

/-- Concrete refutation over arbitrary `{Within}` via `roKeySearchDistinguisher`: any error bound
strictly below `(keys.length / |Key|) * (1 - |T|⁻¹)^keys.length` fails
`Game.IndistinguishableWithin`. -/
theorem not_roPrependKey_indistinguishableWithin_of_keySearch
    {Key X M T Resource : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T]
    [DecidableEq T] [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} (hencode : Function.Injective2 encode) (x₀ : X)
    {keys : List Key} (hnd : keys.Nodup)
    {Within : ℕ → Resource → ROAdversary X T M T → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r, Within n r (roKeySearchDistinguisher encode x₀ keys) ∧
      (ε n r : ℝ) < ((keys.length : ℝ) / (Fintype.card Key : ℝ)) *
        (1 - (Fintype.card T : ℝ)⁻¹) ^ keys.length) :
    ¬ Game.IndistinguishableWithin
        (fun A _ => ProbComp.eval (roRealExperiment (prependKey encode) A))
        (fun A _ => ProbComp.eval (roIdealExperiment A))
        Within ε := by
  intro h
  rcases hadm with ⟨n, r, hw, hlt⟩
  have hbound : (roAdvantage (prependKey encode)
      (roKeySearchDistinguisher encode x₀ keys) : ℝ) ≤ (ε n r : ℝ) :=
    NNReal.coe_le_coe.mpr (h n r (roKeySearchDistinguisher encode x₀ keys) hw)
  rw [roAdvantage_roKeySearchDistinguisher hencode x₀ hnd] at hbound
  exact not_lt_of_ge hbound hlt

/-- `0`-RO-query collision distinguisher probing `F(x₀)` and `F(x₁)`. -/
def roCollapseDistinguisher {X Y M T : Type} [DecidableEq Y] (x₀ x₁ : X) :
    ROAdversary X Y M T := (do
  let y₀ ← ProbOracleComp.query (spec := ROSpec X Y M T) (Sum.inl x₀)
  let y₁ ← ProbOracleComp.query (spec := ROSpec X Y M T) (Sum.inl x₁)
  pure (decide (y₀ = y₁)) : ProbOracleComp (ROSpec X Y M T) Bool)

/-- `roCollapseDistinguisher` makes zero random-oracle queries. -/
theorem roWithinQueries_roCollapseDistinguisher
    {X : Type} (Y M T : Type) [DecidableEq Y] (x₀ x₁ : X) (n : ℕ) :
    ROWithinQueries n 0 (roCollapseDistinguisher (M := M) (T := T) (Y := Y) x₀ x₁) := by
  rw [ROWithinQueries, ROAdversary.IsOracleQueryBounded, roCollapseDistinguisher]
  have hq0 := ProbOracleComp.isCostBounded_query (spec := ROSpec X Y M T)
    (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inl x₀)
  have hq1 := ProbOracleComp.isCostBounded_query (spec := ROSpec X Y M T)
    (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inl x₁)
  simpa using hq0.bind fun _ => hq1.bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Helper computing `Pr[h p₀ = h p₁] = |T|⁻¹` on a two-point domain `I`. -/
private theorem uniform_two_point_collision_prob
    {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T] [DecidableEq T]
    {p₀ p₁ : I} (hp_ne : p₀ ≠ p₁) (hcard : Fintype.card I = 2)
    (hcover : ∀ i : I, i = p₀ ∨ i = p₁) :
    ((PMF.uniformOfFintype (I → T)).bind fun h =>
      PMF.pure (decide (h p₀ = h p₁))) true = (Fintype.card T : ℝ≥0∞)⁻¹ := by
  let e : (I → T) ≃ T × T :=
    { toFun := fun h => (h p₀, h p₁)
      invFun := fun (a, b) i => if i = p₀ then a else b
      left_inv := fun h => by
        funext i
        rcases hcover i with rfl | rfl
        · simp
        · simp [hp_ne.symm]
      right_inv := fun (a, b) => by simp [hp_ne.symm] }
  have hfilter_card :
      ((Finset.univ : Finset (I → T)).filter fun h => h p₀ = h p₁).card = Fintype.card T := by
    let s : Finset (T × T) := Finset.univ.filter fun p => p.1 = p.2
    have hs : s.card = Fintype.card T := by
      have : s = Finset.univ.image (fun t : T => (t, t)) := by ext ⟨a, b⟩; simp [s, eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]
    rw [← hs]
    refine Finset.card_bij (fun h _ => e h) ?_ (fun _ _ _ _ heq => e.injective heq) ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, e] at hh ⊢
      exact hh
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hp ⊢
      simp [e, hp_ne.symm, hp]
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, eq_comm (a := true),
    decide_eq_true_eq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hfilter_card,
    Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, hcard]
  rw [pow_two, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

/-- Ideal-experiment acceptance probability of `roCollapseDistinguisher` is `|T|⁻¹`. -/
private theorem eval_roIdeal_roCollapseDistinguisher
    {X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T] [DecidableEq T]
    [Fintype X] [DecidableEq X] {x₀ x₁ : X} (hne : x₀ ≠ x₁) :
    ProbComp.eval (roIdealExperiment
      (roCollapseDistinguisher (M := M) (T := T) (Y := T) x₀ x₁)) true =
      (Fintype.card T : ℝ≥0∞)⁻¹ := by
  rw [eval_roIdealExperiment]
  let I : Finset X := {x₀, x₁}
  have hcard : Fintype.card I = 2 := by rw [Fintype.card_coe, Finset.card_pair hne]
  let p₀ : I := ⟨x₀, Finset.mem_insert_self x₀ {x₁}⟩
  let p₁ : I := ⟨x₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self x₁)⟩
  have hp_ne : p₀ ≠ p₁ := fun h => hne (congrArg Subtype.val h)
  have hcover : ∀ i : I, i = p₀ ∨ i = p₁ := fun i => by
    rcases Finset.mem_insert.mp i.property with h0 | h1
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h1))
  have hI : ∀ (O : M → T) (f : X → T),
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (OracleComp.sumHandler (fun x => PMF.pure (f x)) (fun m => PMF.pure (O m))))
        (roCollapseDistinguisher x₀ x₁) =
          PMF.pure (decide (I.restrict f p₀ = I.restrict f p₁)) := by
    intro O f
    rw [roCollapseDistinguisher]
    by_cases h : f x₀ = f x₁ <;>
      simp [OracleComp.sumHandler, ProbOracleComp.query, Finset.restrict, p₀, p₁, h]
  have hO : ∀ O : M → T,
      ((PMF.uniformOfFintype (X → T)).bind fun f =>
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle
            (OracleComp.sumHandler (fun x => PMF.pure (f x)) (fun m => PMF.pure (O m))))
          (roCollapseDistinguisher x₀ x₁)) true = (Fintype.card T : ℝ≥0∞)⁻¹ := by
    intro O
    calc ((PMF.uniformOfFintype (X → T)).bind fun f =>
          OracleComp.interpret _ (roCollapseDistinguisher x₀ x₁)) true
        = ((PMF.uniformOfFintype (X → T)).bind fun f =>
            PMF.pure (decide (I.restrict f p₀ = I.restrict f p₁))) true := by simp_rw [hI O]
      _ = ((PMF.uniformOfFintype (I → T)).bind fun h =>
            PMF.pure (decide (h p₀ = h p₁))) true := by
            simpa using congrFun (congrArg DFunLike.coe
              (Probability.PMF.uniformOfFintype_pi_bind_restrict (π := fun _ : X => T) I
                (fun h => PMF.pure (decide (h p₀ = h p₁))))) true
      _ = (Fintype.card T : ℝ≥0∞)⁻¹ := uniform_two_point_collision_prob hp_ne hcard hcover
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [hO, ← Finset.sum_mul, PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

/-- When `encode k x₀ = encode k x₁` across all keys (`x₀ ≠ x₁`), the `0`-RO-query distinguisher
`roCollapseDistinguisher x₀ x₁` achieves exact advantage `1 - |T|⁻¹`. -/
theorem roAdvantage_roCollapseDistinguisher
    {Key X M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T] [DecidableEq T]
    [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    (hcoll : ∀ k : Key, encode k x₀ = encode k x₁) :
    (roAdvantage (prependKey encode)
      (roCollapseDistinguisher (Y := T) (M := M) (T := T) x₀ x₁) : ℝ) =
      1 - (Fintype.card T : ℝ)⁻¹ := by
  have hreal : ProbComp.eval (roRealExperiment (prependKey encode)
      (roCollapseDistinguisher (Y := T) (M := M) (T := T) x₀ x₁)) = PMF.pure true := by
    rw [eval_roRealExperiment]
    have hex : ∀ (O : M → T) (k : Key),
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle
            (OracleComp.sumHandler (fun x => PMF.pure (O (encode k x)))
              (fun m => PMF.pure (O m))))
          (roCollapseDistinguisher (Y := T) (M := M) (T := T) x₀ x₁) = PMF.pure true := by
      intro O k
      rw [roCollapseDistinguisher, OracleComp.interpret_bind, ProbOracleComp.query,
        OracleComp.interpret_query]
      simp [OracleComp.sumHandler, ProbOracleComp.query, hcoll k]
    simp only [prependKey_apply, hex, PMF.bind_const]
  rw [roAdvantage, hreal, Game.coe_advantage_pure_true_left,
    eval_roIdeal_roCollapseDistinguisher (M := M) hne, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Concrete zero-query non-injectivity refutation over arbitrary `{Within}` via
`roCollapseDistinguisher`. -/
theorem not_roPrependKey_indistinguishableWithin_of_collapse
    {Key X M T Resource : Type} [Fintype M] [DecidableEq M] [Fintype T] [Nonempty T]
    [DecidableEq T] [Fintype Key] [Nonempty Key] [Fintype X] [DecidableEq X]
    {encode : Key → X → M} {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    (hcoll : ∀ k : Key, encode k x₀ = encode k x₁)
    {Within : ℕ → Resource → ROAdversary X T M T → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hadm : ∃ n r, Within n r (roCollapseDistinguisher x₀ x₁) ∧
      (ε n r : ℝ) < 1 - (Fintype.card T : ℝ)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A _ => ProbComp.eval (roRealExperiment (prependKey encode) A))
        (fun A _ => ProbComp.eval (roIdealExperiment A))
        Within ε := by
  intro h
  rcases hadm with ⟨n, r, hw, hlt⟩
  have hbound : (roAdvantage (prependKey encode) (roCollapseDistinguisher x₀ x₁) : ℝ) ≤
      (ε n r : ℝ) :=
    NNReal.coe_le_coe.mpr (h n r (roCollapseDistinguisher x₀ x₁) hw)
  rw [roAdvantage_roCollapseDistinguisher hne hcoll] at hbound
  exact not_lt_of_ge hbound hlt

end Cslib.Crypto.PRF
