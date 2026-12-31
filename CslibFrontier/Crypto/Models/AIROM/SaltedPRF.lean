/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Trace
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Auxiliary-Input Random Oracle Model (`AI-ROM`): Salted Keyed PRFs

This module formalizes concrete `BF-ROM` and `AI-ROM` distinguishing bounds for a salted keyed
random-oracle PRF `F(a, k, x) = H (a, k, x)` against a uniform random function `f : X -> R`
using the Coretti-Dodis-Guo-Steinberger presampling engine in
`CslibFrontier.Crypto.Models.AIROM.Core`, together with an unsalted fixed-advice separation witness
showing that salting is necessary when advice suffices to summarize the key-table at a challenge
input.

## Main definitions

* `Cslib.Crypto.AIROM.saltedPRFEval`: keyed salted evaluation `H (a, k, x)`.
* `Cslib.Crypto.AIROM.saltedPRFRounds`: adaptive multi-round PRF distinguisher runner.
* `Cslib.Crypto.AIROM.saltedPRFRealExp`, `Cslib.Crypto.AIROM.saltedPRFIdealExp`: adaptive
  `Q`-query real and ideal salted PRF experiments.
* `Cslib.Crypto.AIROM.saltedPRFRealGame`, `Cslib.Crypto.AIROM.saltedPRFIdealGame`: the
  corresponding `AI-ROM` games.
* `Cslib.Crypto.AIROM.unsaltedTableAdversary`: zero-RO-query preprocessing adversary against the
  unsalted (`Salt = Unit`) construction whenever `|Key -> R| <= 2 ^ S`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedPRF_le`: concrete `(P, T)`-`BF-ROM` distinguishing bound
  `P / (|Salt| * |Key|) + ((Q + 1) * T) / |Key|`.
* `Cslib.Crypto.AIROM.airom_saltedPRF_le`: concrete `(S, T)`-`AI-ROM` distinguishing bound via
  CDGS bit-fixing presampling.
* `Cslib.Crypto.AIROM.negligible_airom_saltedPRF`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedPRF_zeroRO`: asymptotic `Negligible` PRF security
  in the `AI-ROM` (both general poly-bounded queries with `2 ^ n <= |Key n|`, and zero-RO-query
  security from `2 ^ n <= |Salt n| * |Key n|` alone).
* `Cslib.Crypto.AIROM.advantage_unsaltedTableAdversary_ge`: general lower bound
  `1 - |Key| / |R|` on the unsalted attack advantage.
* `Cslib.Crypto.AIROM.unsalted_salted_prf_separation`: concrete separation witness at
  `(Key, X, R, S, T, Q) = (BitString 2, Unit, BitString 4, 16, 0, 1)` where unsalted has advantage
  `>= 3 / 4` while salted (`Salt = BitString 16`) has advantage `< 1 / 8`.
-/

public section

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Salted Keyed PRF Experiments and Query Bounds -/

section Experiments

/-- Keyed salted random-oracle evaluation `H (a, k, x)`. -/
@[expose] def saltedPRFEval {Salt Key X R : Type}
    (H : (Salt × Key × X) → R) (a : Salt) (k : Key) (x : X) : R :=
  H (a, k, x)

/-- Evaluate `saltedPRFEval` at `(a, k, x)`. -/
@[simp] theorem saltedPRFEval_apply {Salt Key X R : Type}
    (H : (Salt × Key × X) → R) (a : Salt) (k : Key) (x : X) :
    saltedPRFEval H a k x = H (a, k, x) := rfl

/-- Adaptive multi-round PRF distinguisher runner: given an evaluation oracle `evalPRF`, public
salt `a`, and online adversary `B`, executes up to `q` adaptive rounds. On each step `B (a, hist)`
either halts with a Boolean guess `Sum.inr b` or submits a PRF query `Sum.inl x`, appending
`(x, y)` to `hist`. If all `q` steps request queries without halting, returns `false`. -/
@[expose] noncomputable def saltedPRFRounds {Salt Key X R : Type}
    (evalPRF : X → ProbOracleComp (fun _ : Salt × Key × X => R) R)
    (a : Salt)
    (B : Salt × List (X × R) → ProbOracleComp (fun _ : Salt × Key × X => R) (X ⊕ Bool)) :
    ℕ → List (X × R) → ProbOracleComp (fun _ : Salt × Key × X => R) Bool
  | 0, _ => pure false
  | q + 1, hist => do
    match ← B (a, hist) with
    | .inr b => pure b
    | .inl x => do
      let y ← evalPRF x
      saltedPRFRounds evalPRF a B q (hist ++ [(x, y)])

/-- Real salted PRF experiment: sample uniform salt `a` and key `k`, and run up to `Q` adaptive
PRF queries to `x => H (a, k, x)` plus a final decision round (`Q + 1` steps total). -/
@[expose] noncomputable def saltedPRFRealExp {Salt Key X R : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Key] [Nonempty Key]
    (Q : ℕ)
    (B : Salt × List (X × R) → ProbOracleComp (fun _ : Salt × Key × X => R) (X ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × Key × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ Key)
  saltedPRFRounds (fun x => ProbOracleComp.query (a, k, x)) a B (Q + 1) []

/-- Ideal salted PRF experiment: sample uniform salt `a` and uniform random function `f : X -> R`,
and run up to `Q` adaptive PRF queries to `f` plus a final decision round (`Q + 1` steps total).
-/
@[expose] noncomputable def saltedPRFIdealExp {Salt Key X R : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (Q : ℕ)
    (B : Salt × List (X × R) → ProbOracleComp (fun _ : Salt × Key × X => R) (X ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × Key × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let f ← ProbOracleComp.sample ($ᵗ (X → R))
  saltedPRFRounds (fun x => pure (f x)) a B (Q + 1) []

/-- The `AI-ROM` real salted PRF game. -/
@[expose] noncomputable def saltedPRFRealGame {Salt Key X R : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (Q : ℕ) {S : ℕ}
    (A : AIROMAdversary (Salt × Key × X) R S (Salt × List (X × R)) (X ⊕ Bool)) : Game :=
  airomGame (saltedPRFRealExp Q) A

/-- The `AI-ROM` ideal salted PRF game. -/
@[expose] noncomputable def saltedPRFIdealGame {Salt Key X R : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Key] [DecidableEq Key]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (Q : ℕ) {S : ℕ}
    (A : AIROMAdversary (Salt × Key × X) R S (Salt × List (X × R)) (X ⊕ Bool)) : Game :=
  airomGame (saltedPRFIdealExp Q) A

/-- Query bound for `saltedPRFRounds`: `q` steps of a `T`-query adversary and `d`-query PRF oracle
use at most `q * (T + d)` random-oracle queries. -/
theorem isQueryBounded_saltedPRFRounds {Salt Key X R : Type}
    {evalPRF : X → ProbOracleComp (fun _ : Salt × Key × X => R) R}
    {a : Salt}
    {B : Salt × List (X × R) → ProbOracleComp (fun _ : Salt × Key × X => R) (X ⊕ Bool)}
    {T d : ℕ} (hB : ∀ c, (B c).IsQueryBounded T) (hE : ∀ x, (evalPRF x).IsQueryBounded d) :
    ∀ q hist, (saltedPRFRounds evalPRF a B q hist).IsQueryBounded (q * (T + d))
  | 0, _ => by
    simp only [saltedPRFRounds, Nat.zero_mul]
    exact OracleComp.IsCostBounded.pure false 0
  | q + 1, hist => by
    unfold saltedPRFRounds
    have ih := isQueryBounded_saltedPRFRounds (a := a) hB hE q
    have hcont : ∀ r : X ⊕ Bool, (match r with
        | .inr b => (pure b : ProbOracleComp (fun _ : Salt × Key × X => R) Bool)
        | .inl x => evalPRF x >>= fun y =>
            saltedPRFRounds evalPRF a B q (hist ++ [(x, y)])).IsQueryBounded
        (d + q * (T + d)) := fun r => by
      cases r with
      | inr b => exact (OracleComp.IsCostBounded.pure b 0).mono (Nat.zero_le _)
      | inl x => exact (hE x).bind fun y => ih (hist ++ [(x, y)])
    exact ((hB (a, hist)).bind hcont).mono (by rw [Nat.succ_mul]; omega)

/-- `saltedPRFRealExp Q` amplifies a `T`-query online algorithm to `(Q + 1) * (T + 1)` oracle
queries. -/
theorem isQueryBounded_saltedPRFRealExp {Salt Key X R : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Key] [Nonempty Key]
    (Q : ℕ) {T : ℕ}
    {B : Salt × List (X × R) → ProbOracleComp (fun _ : Salt × Key × X => R) (X ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPRFRealExp Q B).IsQueryBounded ((Q + 1) * (T + 1)) := by
  unfold saltedPRFRealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Key)).bind fun k =>
      isQueryBounded_saltedPRFRounds hB (fun x => IsQueryBounded.query (a, k, x))
        (Q + 1) []).mono (by omega)

/-- `saltedPRFIdealExp Q` amplifies a `T`-query online algorithm to `(Q + 1) * T` oracle
queries. -/
theorem isQueryBounded_saltedPRFIdealExp {Salt Key X R : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (Q : ℕ) {T : ℕ}
    {B : Salt × List (X × R) → ProbOracleComp (fun _ : Salt × Key × X => R) (X ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPRFIdealExp Q B).IsQueryBounded ((Q + 1) * T) := by
  unfold saltedPRFIdealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (X → R))).bind fun f =>
      isQueryBounded_saltedPRFRounds hB (fun x => OracleComp.IsCostBounded.pure (f x) 0)
        (Q + 1) []).mono (by simp)

end Experiments

/-! ### Bit-Fixing Oracle Resampling and `BF-ROM` Salted PRF Bound -/

section BFROMBound

private theorem bitFixingOracle_toPMF_eq_of_mem_support {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle D R P) {H₁ H₂ : D → R}
    (h₁ : H₁ ∈ O.toPMF.support) (h₂ : H₂ ∈ O.toPMF.support) :
    O.toPMF H₁ = O.toPMF H₂ := by
  classical
  let J : Finset D := Finset.univ.filter (· ∉ O.fixed)
  have hJI : Disjoint J O.fixed := by
    rw [Finset.disjoint_left]
    intro d hd
    exact (Finset.mem_filter.mp hd).2
  have hcyl (H : D → R) (hH : H ∈ O.toPMF.support) :
      Pr[O.toPMF, {H' | ∀ d ∈ J, H' d = H d}] = (O.toPMF H).toReal := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_eq_single H]
    · simp only [Set.mem_ofPred_eq, implies_true, ↓reduceIte]
    · intro H' _ hne
      by_cases hJ' : ∀ d ∈ J, H' d = H d
      · have hnot : H' ∉ O.toPMF.support := by
          intro hsupp
          apply hne
          funext d
          by_cases hd : d ∈ O.fixed
          · rw [(O.mem_support_toPMF_iff H').mp hsupp d hd,
              (O.mem_support_toPMF_iff H).mp hH d hd]
          · exact hJ' d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩)
        have hmem : H' ∈ {H' | ∀ d ∈ J, H' d = H d} := hJ'
        rw [ite_eq_left hmem, (O.toPMF.apply_eq_zero_iff H').mpr hnot, ENNReal.toReal_zero]
      · have hnotmem : H' ∉ {H' | ∀ d ∈ J, H' d = H d} := hJ'
        rw [ite_eq_right hnotmem]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hr₁ := (hcyl H₁ h₁).symm.trans (O.toPMF_cylinder_toReal hJI H₁)
  have hr₂ := (hcyl H₂ h₂).symm.trans (O.toPMF_cylinder_toReal hJI H₂)
  exact (ENNReal.toReal_eq_toReal_iff' (O.toPMF.apply_ne_top H₁)
    (O.toPMF.apply_ne_top H₂)).mp (hr₁.trans hr₂.symm)

private theorem bitFixingOracle_toPMF_extend_eq {D X R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle D R P) {e : X → D}
    (hdisj : ∀ x : X, e x ∉ O.fixed) (H : D → R) (f : X → R) :
    O.toPMF (Function.extend e f H) = O.toPMF H := by
  classical
  have hiff : Function.extend e f H ∈ O.toPMF.support ↔ H ∈ O.toPMF.support := by
    simp only [O.mem_support_toPMF_iff]
    refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
    · have hne : ¬ ∃ x : X, e x = d := fun ⟨x, hx⟩ => hdisj x (hx ▸ hd)
      simpa only [Function.extend_apply' _ _ _ hne] using h d hd
    · have hne : ¬ ∃ x : X, e x = d := fun ⟨x, hx⟩ => hdisj x (hx ▸ hd)
      simpa only [Function.extend_apply' _ _ _ hne] using h d hd
  by_cases hH : H ∈ O.toPMF.support
  · exact bitFixingOracle_toPMF_eq_of_mem_support O (hiff.mpr hH) hH
  · rw [(O.toPMF.apply_eq_zero_iff _).mpr (mt hiff.mp hH),
      (O.toPMF.apply_eq_zero_iff _).mpr hH]

private theorem bitFixingOracle_toPMF_bind_extend {D X R : Type}
    [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle D R P) {e : X → D}
    (he : Function.Injective e) (hdisj : ∀ x : X, e x ∉ O.fixed) :
    (O.toPMF.bind fun H => (PMF.uniformOfFintype (X → R)).map fun f =>
      Function.extend e f H) = O.toPMF := by
  classical
  let swapFn : (D → R) × (X → R) → (D → R) × (X → R) :=
    fun p => (Function.extend e p.2 p.1, p.1 ∘ e)
  have hinv : Function.Involutive swapFn := by
    rintro ⟨H, f⟩
    ext d
    · dsimp only [swapFn]
      by_cases hd : ∃ x : X, e x = d
      · obtain ⟨x, rfl⟩ := hd
        rw [he.extend_apply]
        rfl
      · rw [Function.extend_apply' _ _ _ hd, Function.extend_apply' _ _ _ hd]
    · exact congrFun (Function.extend_comp he f H) d
  ext H'
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Probability.PMF.uniformOfFintype_apply]
  have hmul : ∀ H : D → R,
      O.toPMF H * (∑ f : X → R,
        if H' = Function.extend e f H then (Fintype.card (X → R) : ℝ≥0∞)⁻¹ else 0) =
      ∑ f : X → R,
        if H' = Function.extend e f H then
          O.toPMF H * (Fintype.card (X → R) : ℝ≥0∞)⁻¹ else 0 := fun H => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
  simp_rw [hmul]
  have hsum :
      ∑ p : (D → R) × (X → R), (if H' = Function.extend e p.2 p.1 then
          O.toPMF p.1 * (Fintype.card (X → R) : ℝ≥0∞)⁻¹ else 0) =
        ∑ p : (D → R) × (X → R), (if H' = p.1 then
          O.toPMF p.1 * (Fintype.card (X → R) : ℝ≥0∞)⁻¹ else 0) := by
    let perm : Equiv.Perm ((D → R) × (X → R)) := hinv.toPerm
    refine Fintype.sum_equiv perm _ _ fun ⟨H, f⟩ => ?_
    have hfst : (perm (H, f)).fst = Function.extend e f H := rfl
    by_cases h : H' = Function.extend e f H
    · rw [ite_eq_left h]
      have h' : H' = (perm (H, f)).fst := hfst ▸ h
      rw [ite_eq_left h', hfst, bitFixingOracle_toPMF_extend_eq O hdisj H f]
    · rw [ite_eq_right h]
      have h' : H' ≠ (perm (H, f)).fst := hfst ▸ h
      rw [ite_eq_right h']
  rw [← Fintype.sum_prod_type', hsum, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single H']
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_left_comm,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]
  · intro H _ hne
    simp [hne.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem saltedPRFRounds_run_query_eq_pure {Salt Key X R : Type}
    (a : Salt) (k : Key) (f : X → R) (H' : (Salt × Key × X) → R)
    (hH' : ∀ x : X, H' (a, k, x) = f x)
    (B : Salt × List (X × R) → ProbOracleComp (fun _ : Salt × Key × X => R) (X ⊕ Bool)) :
    ∀ q hist,
      (saltedPRFRounds (fun x => ProbOracleComp.query (a, k, x)) a B q hist).run
          (fun d => pure (H' d)) =
        (saltedPRFRounds (fun x => pure (f x)) a B q hist).run (fun d => pure (H' d))
  | 0, _ => rfl
  | q + 1, hist => by
    simp only [saltedPRFRounds, run_bind]
    congr 1
    funext r
    cases r with
    | inr b => rfl
    | inl x =>
      simp only [run_bind, run_query, pure_bind, hH' x]
      exact saltedPRFRounds_run_query_eq_pure a k f H' hH' B q (hist ++ [(x, f x)])

private theorem bfrom_saltedPRFRealExp_eq_mixed {Salt Key X R : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (Q : ℕ) {P : ℕ} (O : BitFixingOracle (Salt × Key × X) R P)
    (B : Salt × List (X × R) → ProbOracleComp (fun _ : Salt × Key × X => R) (X ⊕ Bool)) :
    let badSK : Finset (Salt × Key) := O.fixed.image fun p => (p.1, p.2.1)
    bfromGame O (saltedPRFRealExp Q) B =
      (PMF.uniformOfFintype (Salt × Key)).bind fun ak =>
        if ak ∈ badSK then
          O.toPMF.bind fun H =>
            ProbComp.eval
              ((saltedPRFRounds (fun x => ProbOracleComp.query (ak.1, ak.2, x))
                ak.1 B (Q + 1) []).run fun q => pure (H q))
        else
          O.toPMF.bind fun H => (PMF.uniformOfFintype (X → R)).bind fun f =>
            ProbComp.eval
              ((saltedPRFRounds (fun x => pure (f x)) ak.1 B (Q + 1) []).run fun q =>
                pure (Function.extend (fun x : X => (ak.1, ak.2, x)) f H q)) := by
  intro badSK
  have hreal : bfromGame O (saltedPRFRealExp Q) B =
      (PMF.uniformOfFintype (Salt × Key)).bind fun ak =>
        O.toPMF.bind fun H =>
          ProbComp.eval
            ((saltedPRFRounds (fun x => ProbOracleComp.query (ak.1, ak.2, x))
              ak.1 B (Q + 1) []).run fun q => pure (H q)) := by
    simp only [bfromGame, evalAgainstOracle, saltedPRFRealExp, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun a => ?_)
    exact PMF.bind_comm _ _ _
  rw [hreal]
  refine congrArg (PMF.bind _) (funext fun ⟨a, k⟩ => ?_)
  by_cases hak : (a, k) ∈ badSK
  · simp [hak]
  · simp only [hak, ↓reduceIte]
    have hdisj : ∀ x : X, (a, k, x) ∉ O.fixed := fun x hx =>
      hak (Finset.mem_image.mpr ⟨(a, k, x), hx, rfl⟩)
    have he : Function.Injective (fun x : X => (a, k, x)) := fun _ _ h =>
      (Prod.mk.inj (Prod.mk.inj h).2).2
    conv_lhs =>
      rw [← bitFixingOracle_toPMF_bind_extend O he hdisj]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg O.toPMF.bind (funext fun H => congrArg _ (funext fun f => ?_))
    rw [saltedPRFRounds_run_query_eq_pure a k f (Function.extend (fun x : X => (a, k, x)) f H)
      (fun x => he.extend_apply f H x)]

private theorem bfrom_saltedPRFIdealExp_eq {Salt Key X R : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Key] [DecidableEq Key]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (Q : ℕ) {P : ℕ} (O : BitFixingOracle (Salt × Key × X) R P)
    (B : Salt × List (X × R) → ProbOracleComp (fun _ : Salt × Key × X => R) (X ⊕ Bool)) :
    bfromGame O (saltedPRFIdealExp Q) B =
      (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H => (PMF.uniformOfFintype (X → R)).bind fun f =>
          ProbComp.eval
            ((saltedPRFRounds (fun x => pure (f x)) a B (Q + 1) []).run fun q => pure (H q)) := by
  simp only [bfromGame, evalAgainstOracle, saltedPRFIdealExp, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]

private noncomputable def emitSaltKey {Salt Key X : Type} [DecidableEq Salt]
    (a : Salt) (q : Salt × Key × X) : List Key :=
  if q.1 = a then [q.2.1] else []

private theorem identicalUntilBad_salted_extend {Salt Key X R : Type} [DecidableEq Salt]
    (a : Salt) (k : Key) (f : X → R) (H : (Salt × Key × X) → R) :
    let h1 := OracleComp.traceHandler
      (fun q => PMF.pure (Function.extend (fun x : X => (a, k, x)) f H q))
      (fun q _ => emitSaltKey a q)
    let h2 := OracleComp.traceHandler (fun q => PMF.pure (H q)) (fun q _ => emitSaltKey a q)
    ProbOracleComp.IdenticalUntilBad h1 h2 (fun log => k ∈ log) := by
  intro h1 h2
  refine (OracleComp.identicalUntilBad_traceHandler _ _ (fun q _ => emitSaltKey a q)
    (k ∈ ·) (fun h hk => h hk) fun q _ hq => ?_).probOracleComp
  have hne : ¬ ∃ x : X, (a, k, x) = q := by
    rintro ⟨x, rfl⟩
    exact hq (by simp [emitSaltKey])
  rw [Function.extend_apply' _ _ _ hne]

private theorem sum_toOuterMeasure_saltKey_mem_le {Salt Key X R α : Type}
    [DecidableEq Salt] [Fintype Key]
    (a : Salt) (H : (Salt × Key × X) → R)
    {prog : ProbOracleComp (fun _ : Salt × Key × X => R) α} {K : ℕ}
    (hK : prog.IsQueryBounded K) (c : ℝ≥0∞) :
    ∑ k : Key, c * (ProbOracleComp.runWith
      (OracleComp.traceHandler (fun q => PMF.pure (H q)) (fun q _ => emitSaltKey a q))
      prog []).toOuterMeasure {z | k ∈ z.2} ≤ K * c := by
  classical
  set P := ProbOracleComp.runWith
    (OracleComp.traceHandler (fun q => PMF.pure (H q)) (fun q _ => emitSaltKey a q)) prog []
  calc ∑ k : Key, c * P.toOuterMeasure {z | k ∈ z.2}
      = ∑' z, ∑ k : Key, c * Set.indicator {z : α × List Key | k ∈ z.2} P z := by
        simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        exact (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
    _ ≤ ∑' z, P z * (K * c) := tsum_le_tsum fun z => by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← List.mem_toFinset, mul_ite, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        by_cases hz : P z = 0
        · simp [hz]
        · have hlen : z.2.toFinset.card ≤ K := (List.toFinset_card_le _).trans <| by
            simpa using ProbOracleComp.length_le_of_mem_support_runWith_traceHandler hK
              (fun q => PMF.pure (H q)) (fun q _ => emitSaltKey a q)
              (fun q _ => by dsimp only [emitSaltKey]; split_ifs <;> simp)
              ((PMF.mem_support_iff _ _).mpr hz)
          calc (z.2.toFinset.card : ℝ≥0∞) * (c * P z) ≤ K * (c * P z) := by gcongr
            _ = P z * (K * c) := by ring
    _ = K * c := by rw [ENNReal.tsum_mul_right, P.tsum_coe, one_mul]

private theorem advantage_bind_salted_extend_le {Salt Key X R : Type}
    [Fintype Key] [Nonempty Key]
    (a : Salt) (f : X → R) (H : (Salt × Key × X) → R)
    {prog : ProbOracleComp (fun _ : Salt × Key × X => R) Bool} {K : ℕ}
    (hK : prog.IsQueryBounded K) :
    (Game.advantage
      ((PMF.uniformOfFintype Key).bind fun k =>
        ProbComp.eval (prog.run fun q => pure (Function.extend (fun x : X => (a, k, x)) f H q)))
      (ProbComp.eval (prog.run fun q => pure (H q))) : ℝ) ≤
      (K : ℝ) / (Fintype.card Key : ℝ) := by
  classical
  set G1 : Key → Game := fun k =>
    ProbComp.eval (prog.run fun q => pure (Function.extend (fun x : X => (a, k, x)) f H q))
  set G2 : Game := ProbComp.eval (prog.run fun q => pure (H q))
  set u := PMF.uniformOfFintype Key
  have hsum : ∑' k : Key, u k * (ProbOracleComp.runWith
      (OracleComp.traceHandler (fun q => PMF.pure (H q)) (fun q _ => emitSaltKey a q))
      prog []).toOuterMeasure {z | k ∈ z.2} ≤
      (K : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype]
    simp only [u, Probability.PMF.uniformOfFintype_apply]
    exact sum_toOuterMeasure_saltKey_mem_le a H hK _
  have hadv : (Game.advantage (u.bind G1) G2 : ℝ≥0∞) ≤
      (K : ℝ≥0∞) * (Fintype.card Key : ℝ≥0∞)⁻¹ := by
    rw [← PMF.bind_const u G2]
    refine (Game.coe_advantage_bind_le_affine_tsum u G1 _ (b := 0) (c := 1) fun k _ => ?_).trans
      (by simpa only [zero_add, one_mul] using hsum)
    have hub := identicalUntilBad_salted_extend a k f H
    have hclose := (hub.closeTo_run prog []).map Prod.fst
    rw [hub.bad_eq, ProbOracleComp.runWith_traceHandler_map_fst,
      ProbOracleComp.runWith_traceHandler_map_fst,
      ProbOracleComp.interpret_pure_eq_eval_run,
      ProbOracleComp.interpret_pure_eq_eval_run] at hclose
    simpa only [zero_add, one_mul] using Game.closeTo_iff_coe_advantage_le.mp hclose
  ennreal_to_real at hadv
  simpa only [div_eq_mul_inv] using hadv

/-- **BF-ROM Salted Keyed PRF Bound.** Against any `P`-bit-fixing oracle `O` on
`(Salt x Key x X) -> R`, every adaptive `(Q + 1)`-round PRF distinguisher whose online calls make
at most `T` random-oracle queries has distinguishing advantage at most
`P / (|Salt| * |Key|) + ((Q + 1) * T) / |Key|`. -/
theorem bfrom_saltedPRF_le {Salt Key X R : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (Q : ℕ) {P T : ℕ} (O : BitFixingOracle (Salt × Key × X) R P)
    (B : Salt × List (X × R) → ProbOracleComp (fun _ : Salt × Key × X => R) (X ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedPRFRealExp Q) B)
      (bfromGame O (saltedPRFIdealExp Q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
        (((Q + 1) * T : ℕ) : ℝ) / (Fintype.card Key : ℝ) := by
  let badSK : Finset (Salt × Key) := O.fixed.image fun p => (p.1, p.2.1)
  let mid : Game := (PMF.uniformOfFintype (Salt × Key)).bind fun ak =>
    O.toPMF.bind fun H => (PMF.uniformOfFintype (X → R)).bind fun f =>
      ProbComp.eval ((saltedPRFRounds (fun x => pure (f x)) ak.1 B (Q + 1) []).run fun q =>
        pure (Function.extend (fun x : X => (ak.1, ak.2, x)) f H q))
  have hop1 : (Game.advantage (bfromGame O (saltedPRFRealExp Q) B) mid : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) := by
    rw [bfrom_saltedPRFRealExp_eq_mixed Q O B]
    have hbad := Game.advantage_bind_uniformOfFintype_of_notMem_le badSK
      (fun ak => if ak ∈ badSK then
        O.toPMF.bind fun H => ProbComp.eval
          ((saltedPRFRounds (fun x => ProbOracleComp.query (ak.1, ak.2, x))
            ak.1 B (Q + 1) []).run fun q => pure (H q))
      else
        O.toPMF.bind fun H => (PMF.uniformOfFintype (X → R)).bind fun f =>
          ProbComp.eval ((saltedPRFRounds (fun x => pure (f x)) ak.1 B (Q + 1) []).run fun q =>
            pure (Function.extend (fun x : X => (ak.1, ak.2, x)) f H q)))
      (fun ak => O.toPMF.bind fun H => (PMF.uniformOfFintype (X → R)).bind fun f =>
        ProbComp.eval ((saltedPRFRounds (fun x => pure (f x)) ak.1 B (Q + 1) []).run fun q =>
          pure (Function.extend (fun x : X => (ak.1, ak.2, x)) f H q)))
      fun ak hak => by simp [hak]
    have hbadR := NNReal.coe_le_coe.mpr hbad
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, Fintype.card_prod,
      Nat.cast_mul] at hbadR
    refine hbadR.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (Finset.card_image_le (f := fun p : Salt × Key × X => (p.1, p.2.1))).trans
      O.card_le
  have hop2 : (Game.advantage mid (bfromGame O (saltedPRFIdealExp Q) B) : ℝ) ≤
      (((Q + 1) * T : ℕ) : ℝ) / (Fintype.card Key : ℝ) := by
    have hmid_eq : mid = (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H => (PMF.uniformOfFintype (X → R)).bind fun f =>
          (PMF.uniformOfFintype Key).bind fun k =>
            ProbComp.eval ((saltedPRFRounds (fun x => pure (f x)) a B (Q + 1) []).run fun q =>
              pure (Function.extend (fun x : X => (a, k, x)) f H q)) := by
      dsimp only [mid]
      rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
      simp only [PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun a => ?_)
      rw [PMF.bind_comm]
      refine congrArg O.toPMF.bind (funext fun H => ?_)
      exact PMF.bind_comm _ _ _
    rw [hmid_eq, bfrom_saltedPRFIdealExp_eq Q O B]
    refine Game.advantage_bind_le _ _ _ fun a =>
      Game.advantage_bind_le _ _ _ fun H =>
        Game.advantage_bind_le _ _ _ fun f => ?_
    exact advantage_bind_salted_extend_le a f H
      ((isQueryBounded_saltedPRFRounds hB (fun x => OracleComp.IsCostBounded.pure (f x) 0)
        (Q + 1) []).mono (by simp))
  have htri := NNReal.coe_le_coe.mpr
    (Game.advantage_triangle (bfromGame O (saltedPRFRealExp Q) B) mid
      (bfromGame O (saltedPRFIdealExp Q) B))
  rw [NNReal.coe_add] at htri
  exact htri.trans (add_le_add hop1 hop2)

end BFROMBound

/-! ### `AI-ROM` Presampling Bound and Asymptotic Salted PRF Security -/

section AIROMBound

/-- **AI-ROM Salted Keyed PRF Bound.** Every `(S, T)`-`AI-ROM` adversary interacting for up to
`Q + 1` rounds (`Q` adaptive PRF queries plus a final decision) distinguishes `H(a, k, x)` from a
uniform random function `f : X -> R` with advantage at most
`P / (|Salt| * |Key|) + ((Q + 1) * T) / |Key|` plus
`2 * log 2 * (S + slack) * ((Q + 1) * (T + 1)) / P + 2 ^ (-slack)` for every `P >= 1` and
`slack > 0`. -/
theorem airom_saltedPRF_le {Salt Key X R : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (Q : ℕ) {S T P : ℕ}
    (A : AIROMAdversary (Salt × Key × X) R S (Salt × List (X × R)) (X ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedPRFRealGame Q A) (saltedPRFIdealGame Q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Key : ℝ)) +
        (((Q + 1) * T : ℕ) : ℝ) / (Fintype.card Key : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((Q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  unfold saltedPRFRealGame saltedPRFIdealGame
  exact airom_to_bfrom_distinguish_of_le (saltedPRFRealExp Q) (saltedPRFIdealExp Q)
    (fun _ hB => isQueryBounded_saltedPRFRealExp Q hB)
    (fun _ hB => (isQueryBounded_saltedPRFIdealExp Q hB).mono (by
      exact Nat.mul_le_mul_left (Q + 1) (Nat.le_succ T)))
    A hA hP hslack (fun O σ => bfrom_saltedPRF_le Q O (A.online σ) (hA.online_bounded σ))

/-- **Asymptotic `AI-ROM` Salted Keyed PRF Security.** Any `(S n, T n)`-`AI-ROM` adversary family
making polynomially many PRF queries `Q n` with polynomially bounded advice `S n` and per-round RO
queries `T n` has negligible distinguishing advantage whenever `2 ^ n <= |Key n|`. -/
theorem negligible_airom_saltedPRF {Salt Key X R : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)] [∀ n, DecidableEq (Key n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    {S T Q : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hQ : PolynomiallyBounded Q) (hcardKey : ∀ n, 2 ^ n ≤ Fintype.card (Key n))
    (A : ∀ n, AIROMAdversary (Salt n × Key n × X n) (R n) (S n)
      (Salt n × List (X n × R n)) (X n ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedPRFRealGame (Q n) (A n))
      (saltedPRFIdealGame (Q n) (A n))) := by
  let c : ℝ≥0 := Real.toNNReal (2 * Real.log 2)
  let poly : ℕ → ℕ := fun n =>
    (Q n + 1) * T n + (S n + (n + 1)) * ((Q n + 1) * (T n + 1))
  have hpoly : PolynomiallyBounded poly :=
    ((hQ.add (.const 1)).mul hT).add
      ((hS.add (PolynomiallyBounded.id.add (.const 1))).mul
        ((hQ.add (.const 1)).mul (hT.add (.const 1))))
  have hle : ∀ n,
      Game.advantage (saltedPRFRealGame (Q n) (A n)) (saltedPRFIdealGame (Q n) (A n)) ≤
        ((1 + c : ℝ≥0) * ((poly n : ℝ≥0) + 1)) / (2 : ℝ≥0) ^ (n / 2) +
          ((2 : ℝ≥0) ^ (n + 1))⁻¹ := fun n => by
    rw [← NNReal.coe_le_coe]
    have hbound := airom_saltedPRF_le (Q n) (A n) (hA n) (P := 2 ^ (n / 2))
      Nat.one_le_two_pow (slack := (n + 1 : ℕ)) (by positivity)
    have hSalt1 : (1 : ℝ) ≤ Fintype.card (Salt n) := by
      exact_mod_cast Fintype.card_pos (α := Salt n)
    have hKeyPow : (2 : ℝ) ^ (n / 2) ≤ Fintype.card (Key n) := by
      have h1 : (2 : ℕ) ^ (n / 2) ≤ 2 ^ n :=
        Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self n 2)
      exact_mod_cast h1.trans (hcardKey n)
    have h2pow : ((2 ^ (n / 2) : ℕ) : ℝ) = (2 : ℝ) ^ (n / 2) := by push_cast; rfl
    have hslack : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have hc_eq : (c : ℝ) = 2 * Real.log 2 :=
      Real.coe_toNNReal _ (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
    have ht1 : (2 : ℝ) ^ (n / 2) /
        ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Key n) : ℝ)) ≤ 1 / (2 : ℝ) ^ (n / 2) := by
      calc (2 : ℝ) ^ (n / 2) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Key n) : ℝ))
          ≤ (2 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n := by
            gcongr
            calc (2 : ℝ) ^ n ≤ (Fintype.card (Key n) : ℝ) := by exact_mod_cast hcardKey n
              _ ≤ (Fintype.card (Salt n) : ℝ) * (Fintype.card (Key n) : ℝ) :=
                le_mul_of_one_le_left (by positivity) hSalt1
        _ ≤ 1 / (2 : ℝ) ^ (n / 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
    have ht2 : (((Q n + 1) * T n : ℕ) : ℝ) / (Fintype.card (Key n) : ℝ) ≤
        (((Q n + 1) * T n : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by gcongr
    have ht3 : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        (((Q n + 1) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) =
        (c : ℝ) * (((S n + (n + 1)) * ((Q n + 1) * (T n + 1)) : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
      rw [hc_eq]; push_cast; ring
    have hrhs :
        (((((1 + c : ℝ≥0) * ((poly n : ℝ≥0) + 1)) / (2 : ℝ≥0) ^ (n / 2) +
          ((2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ≥0)) : ℝ) =
        (1 + (c : ℝ)) * ((poly n : ℝ) + 1) / (2 : ℝ) ^ (n / 2) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
      simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_one,
        NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    have hpoly_eq : (poly n : ℝ) = (((Q n + 1) * T n : ℕ) : ℝ) +
        (((S n + (n + 1)) * ((Q n + 1) * (T n + 1)) : ℕ) : ℝ) := by
      dsimp only [poly]; push_cast; ring
    have hnum : (1 : ℝ) + (((Q n + 1) * T n : ℕ) : ℝ) +
        (c : ℝ) * (((S n + (n + 1)) * ((Q n + 1) * (T n + 1)) : ℕ) : ℝ) ≤
        (1 + (c : ℝ)) * ((poly n : ℝ) + 1) := by
      have h1 : (0 : ℝ) ≤ (c : ℝ) := c.coe_nonneg
      have h2 : (0 : ℝ) ≤ (((Q n + 1) * T n : ℕ) : ℝ) := by positivity
      have h3 : (0 : ℝ) ≤ (((S n + (n + 1)) * ((Q n + 1) * (T n + 1)) : ℕ) : ℝ) := by positivity
      rw [hpoly_eq]
      nlinarith
    rw [h2pow, hslack, ht3] at hbound
    rw [hrhs]
    calc (Game.advantage (saltedPRFRealGame (Q n) (A n)) (saltedPRFIdealGame (Q n) (A n)) : ℝ)
        ≤ 1 / (2 : ℝ) ^ (n / 2) + (((Q n + 1) * T n : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) +
            (c : ℝ) * (((S n + (n + 1)) * ((Q n + 1) * (T n + 1)) : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) +
            ((2 : ℝ) ^ (n + 1))⁻¹ := by linarith
      _ = (1 + (((Q n + 1) * T n : ℕ) : ℝ) +
            (c : ℝ) * (((S n + (n + 1)) * ((Q n + 1) * (T n + 1)) : ℕ) : ℝ)) /
              (2 : ℝ) ^ (n / 2) + ((2 : ℝ) ^ (n + 1))⁻¹ := by ring
      _ ≤ (1 + (c : ℝ)) * ((poly n : ℝ) + 1) / (2 : ℝ) ^ (n / 2) +
            ((2 : ℝ) ^ (n + 1))⁻¹ := by gcongr
  negligible using hle

/-- **Asymptotic `AI-ROM` Zero-RO-Query Salted PRF Security (Even for Small Keys).** When the
online distinguisher makes `0` random-oracle queries (`T n = 0`), any `(S n, 0)`-`AI-ROM` adversary
making `Q n` PRF queries has negligible advantage whenever `2 ^ n <= |Salt n| * |Key n|`. Notice
that `|Key n|` alone need not grow exponentially: salting amortizes the advice `S n` across
`|Salt n| * |Key n|`. -/
theorem negligible_airom_saltedPRF_zeroRO {Salt Key X R : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)] [∀ n, DecidableEq (Key n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    {S Q : ℕ → ℕ} (hS : PolynomiallyBounded S) (hQ : PolynomiallyBounded Q)
    (hcardSK : ∀ n, 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (Key n))
    (A : ∀ n, AIROMAdversary (Salt n × Key n × X n) (R n) (S n)
      (Salt n × List (X n × R n)) (X n ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible (fun n => Game.advantage (saltedPRFRealGame (Q n) (A n))
      (saltedPRFIdealGame (Q n) (A n))) := by
  let c : ℝ≥0 := Real.toNNReal (2 * Real.log 2)
  let poly : ℕ → ℕ := fun n => (S n + (n + 1)) * (Q n + 1)
  have hpoly : PolynomiallyBounded poly :=
    (hS.add (PolynomiallyBounded.id.add (.const 1))).mul (hQ.add (.const 1))
  have hle : ∀ n,
      Game.advantage (saltedPRFRealGame (Q n) (A n)) (saltedPRFIdealGame (Q n) (A n)) ≤
        (1 + c * (poly n : ℝ≥0)) / (2 : ℝ≥0) ^ (n / 2) + ((2 : ℝ≥0) ^ (n + 1))⁻¹ := fun n => by
    rw [← NNReal.coe_le_coe]
    have hbound := airom_saltedPRF_le (Q n) (A n) (hA n) (P := 2 ^ (n / 2))
      Nat.one_le_two_pow (slack := (n + 1 : ℕ)) (by positivity)
    have hc_eq : (c : ℝ) = 2 * Real.log 2 :=
      Real.coe_toNNReal _ (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
    have h2pow : ((2 ^ (n / 2) : ℕ) : ℝ) = (2 : ℝ) ^ (n / 2) := by push_cast; rfl
    have hslack : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have hSK : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * (Fintype.card (Key n) : ℝ) := by
      exact_mod_cast hcardSK n
    have ht1 : (2 : ℝ) ^ (n / 2) /
        ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Key n) : ℝ)) ≤ 1 / (2 : ℝ) ^ (n / 2) := by
      calc (2 : ℝ) ^ (n / 2) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Key n) : ℝ))
          ≤ (2 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n := by gcongr
        _ ≤ 1 / (2 : ℝ) ^ (n / 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        (((Q n + 1) * (0 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) =
        (c : ℝ) * (poly n : ℝ) / (2 : ℝ) ^ (n / 2) := by
      rw [hc_eq]; dsimp only [poly]; push_cast; ring
    have hrhs :
        (((1 + c * (poly n : ℝ≥0)) / (2 : ℝ≥0) ^ (n / 2) + ((2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ≥0) : ℝ) =
        (1 + (c : ℝ) * (poly n : ℝ)) / (2 : ℝ) ^ (n / 2) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
      simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_one,
        NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    rw [h2pow, hslack, Nat.mul_zero, Nat.cast_zero, zero_div, add_zero, h3] at hbound
    rw [hrhs]
    linarith [show (1 + (c : ℝ) * (poly n : ℝ)) / (2 : ℝ) ^ (n / 2) =
      1 / (2 : ℝ) ^ (n / 2) + (c : ℝ) * (poly n : ℝ) / (2 : ℝ) ^ (n / 2) by ring]
  negligible using hle

end AIROMBound

/-! ### Unsalted Fixed-Advice Separation Witness -/

section Separation

/-- Zero-RO-query preprocessing adversary against the unsalted (`Salt = Unit`) PRF construction:
when `|Key -> R| <= 2 ^ S`, `preprocess H` encodes the column `k => H ((), k, x0)` into `S` advice
bits, and `online` queries the PRF once at `x0` and checks whether the reply lies in the stored
column image. -/
@[expose] noncomputable def unsaltedTableAdversary {Key X R : Type}
    [Fintype Key] [DecidableEq Key] [Fintype R] [Nonempty R] [DecidableEq R]
    (x₀ : X) {S : ℕ} (hS : Fintype.card (Key → R) ≤ 2 ^ S) :
    AIROMAdversary (Unit × Key × X) R S (Unit × List (X × R)) (X ⊕ Bool) :=
  open scoped Classical in
  let hcard : Fintype.card (Key → R) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (Key → R) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let dec : BitString S → (Key → R) := Function.invFun emb
  { preprocess := fun H => emb fun k => H ((), k, x₀)
    online := fun σ (_, hist) =>
      match hist with
      | [] => pure (Sum.inl x₀)
      | (_, y) :: _ => pure (Sum.inr (decide (∃ k : Key, dec σ k = y))) }

/-- `unsaltedTableAdversary` makes zero random-oracle queries. -/
@[simp] theorem unsaltedTableAdversary_isQueryBounded {Key X R : Type}
    [Fintype Key] [DecidableEq Key] [Fintype R] [Nonempty R] [DecidableEq R]
    (x₀ : X) {S : ℕ} (hS : Fintype.card (Key → R) ≤ 2 ^ S) :
    (unsaltedTableAdversary x₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ (_, hist) => by
    cases hist <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem ideal_tableHit_prob_le {Key X R : Type}
    [Fintype Key] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]
    (x₀ : X) (decH : Key → R) :
    Pr[(PMF.uniformOfFintype (X → R)).bind fun f =>
        PMF.pure (decide (∃ k : Key, decH k = f x₀))] ≤
      (Fintype.card Key : ℝ) / (Fintype.card R : ℝ) := by
  let img : Finset R := Finset.univ.image decH
  rw [Probability.PMF.bind_uniformOfFintype_pi_eval (ι := X) (α := R) x₀
    fun y => PMF.pure (decide (∃ k : Key, decH k = y)), Probability.PMF.bind_apply_toReal]
  simp only [Probability.PMF.uniformOfFintype_apply_toReal]
  have hreal_hit :
      ∑ y : R, (Fintype.card R : ℝ)⁻¹ *
          (PMF.pure (decide (∃ k : Key, decH k = y)) true).toReal =
        (img.card : ℝ) / (Fintype.card R : ℝ) := by
    rw [← Finset.mul_sum]
    have hsum : ∑ y : R, (PMF.pure (decide (∃ k : Key, decH k = y)) true).toReal =
        ∑ y : R, if y ∈ img then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ img
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy
        have hex : ∃ k' : Key, decH k' = y := ⟨k, hk⟩
        simp [PMF.pure_apply, hy, hex]
      · have hnex : ¬ ∃ k' : Key, decH k' = y := fun ⟨k, hk⟩ =>
          hy (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
        simp [PMF.pure_apply, hy, hnex]
    rw [hsum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      inv_mul_eq_div]
  rw [hreal_hit]
  gcongr
  exact_mod_cast (Finset.card_image_le (f := decH)).trans_eq Finset.card_univ

/-- **Unsalted Fixed-Advice Table Attack Lower Bound.** Whenever `|Key -> R| <= 2 ^ S`, the
zero-RO-query 1-PRF-query adversary `unsaltedTableAdversary` achieves distinguishing advantage at
least `1 - |Key| / |R|` against the unsalted (`Salt = Unit`) construction. -/
theorem advantage_unsaltedTableAdversary_ge {Key X R : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]
    (x₀ : X) {S : ℕ} (hS : Fintype.card (Key → R) ≤ 2 ^ S) :
    1 - (Fintype.card Key : ℝ) / (Fintype.card R : ℝ) ≤
      (Game.advantage (saltedPRFRealGame 1 (unsaltedTableAdversary x₀ hS))
        (saltedPRFIdealGame 1 (unsaltedTableAdversary x₀ hS)) : ℝ) := by
  classical
  let A := unsaltedTableAdversary x₀ hS
  have hcard : Fintype.card (Key → R) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (Key → R) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  have hunit : PMF.uniformOfFintype Unit = PMF.pure () :=
    PMF.ext fun u => by simp [PMF.uniformOfFintype_apply, PMF.pure_apply, Subsingleton.elim u ()]
  have hreal_eq : saltedPRFRealGame 1 A = PMF.pure true := by
    simp only [saltedPRFRealGame, airomGame, saltedPRFRealExp, saltedPRFRounds, A,
      unsaltedTableAdversary, run_bind, run_sample, run_query, run_pure, pure_bind,
      List.nil_append, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hunit,
      PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun k _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv := Function.leftInverse_invFun emb.injective (fun k' => H ((), k', x₀))
    change PMF.pure (decide (∃ k', Function.invFun (⇑emb) (emb fun k'' => H ((), k'', x₀)) k' =
      H ((), k, x₀))) = PMF.pure true
    rw [hinv]
    exact congrArg PMF.pure (decide_eq_true ⟨k, rfl⟩)
  have hreal_succ : (1 : ℝ) ≤ (Game.succProbability (saltedPRFRealGame 1 A) : ℝ) := by
    rw [hreal_eq]
    simp [Game.succProbability]
  have hideal_succ :
      (Game.succProbability (saltedPRFIdealGame 1 A) : ℝ) ≤
        (Fintype.card Key : ℝ) / (Fintype.card R : ℝ) := by
    rw [Game.coe_succProbability]
    simp only [saltedPRFIdealGame, airomGame, saltedPRFIdealExp, saltedPRFRounds, A,
      unsaltedTableAdversary, run_bind, run_sample, run_pure, pure_bind, List.nil_append,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hunit, PMF.pure_bind]
    rw [Probability.PMF.bind_apply_toReal]
    calc ∑ H : (Unit × Key × X) → R,
          ((uniformOracle (Unit × Key × X) R) H).toReal *
            Pr[(PMF.uniformOfFintype (X → R)).bind fun f =>
              PMF.pure (decide (∃ k : Key,
                Function.invFun (⇑emb) (emb fun k' => H ((), k', x₀)) k = f x₀))]
        ≤ ∑ H : (Unit × Key × X) → R,
            ((uniformOracle (Unit × Key × X) R) H).toReal *
              ((Fintype.card Key : ℝ) / (Fintype.card R : ℝ)) := by
          refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact ideal_tableHit_prob_le x₀ _
      _ = (Fintype.card Key : ℝ) / (Fintype.card R : ℝ) := by
          rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  exact Game.sub_le_coe_advantage_of_le hreal_succ hideal_succ

/-- **Unsalted vs Salted Fixed-Advice Separation Witness.** At `(Key, X, R, S, T, Q) =
(BitString 2, Unit, BitString 4, 16, 0, 1)`:
1. Without salting (`Salt = Unit`), there exists a `0`-RO-query `(16, 0)`-`AI-ROM` adversary
   distinguishing `H(k, x)` from a uniform random function with advantage at least `3 / 4`.
2. With salting (`Salt = BitString 16`), every `0`-RO-query `(16, 0)`-`AI-ROM` adversary has
   distinguishing advantage strictly less than `1 / 8`. -/
theorem unsalted_salted_prf_separation :
    (∃ A : AIROMAdversary (Unit × BitString 2 × Unit) (BitString 4) 16
        (Unit × List (Unit × BitString 4)) (Unit ⊕ Bool),
      A.IsQueryBounded 0 ∧
      (3 / 4 : ℝ) ≤ (Game.advantage (saltedPRFRealGame 1 A) (saltedPRFIdealGame 1 A) : ℝ)) ∧
    (∀ A : AIROMAdversary (BitString 16 × BitString 2 × Unit) (BitString 4) 16
        (BitString 16 × List (Unit × BitString 4)) (Unit ⊕ Bool),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedPRFRealGame 1 A) (saltedPRFIdealGame 1 A) : ℝ) < 1 / 8) := by
  refine ⟨?_, ?_⟩
  · have hS : Fintype.card (BitString 2 → BitString 4) ≤ 2 ^ 16 := by simp [BitString]
    refine ⟨unsaltedTableAdversary () hS, unsaltedTableAdversary_isQueryBounded () hS, ?_⟩
    have hadv := advantage_unsaltedTableAdversary_ge (Key := BitString 2) (X := Unit)
      (R := BitString 4) () hS
    have hcardK : (Fintype.card (BitString 2) : ℝ) = 4 := by norm_num [BitString]
    have hcardR : (Fintype.card (BitString 4) : ℝ) = 16 := by norm_num [BitString]
    rw [hcardK, hcardR] at hadv
    linarith
  · intro A hA
    have hbound := airom_saltedPRF_le 1 A hA (P := 2048) (by decide) (slack := 5) (by norm_num)
    have hcardS : (Fintype.card (BitString 16) : ℝ) = 65536 := by norm_num [BitString]
    have hcardK : (Fintype.card (BitString 2) : ℝ) = 4 := by norm_num [BitString]
    have hlog : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp two_pos).mpr
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hcardS, hcardK, h2pow] at hbound
    simp only [Nat.cast_ofNat, Nat.zero_add, mul_one] at hbound
    linarith

/-- Concrete `saltedPRFRealExp != saltedPRFIdealExp` non-vacuity witness on `BitString 1`:
under the constant-zero oracle, the 1-PRF-query zero-RO-query algorithm testing `y = 0` accepts
with probability `1` in `saltedPRFRealExp` vs `1 / 2` in `saltedPRFIdealExp`. -/
private example :
    saltedPRFRealExp (Salt := BitString 1) (Key := BitString 1) (X := Unit) (R := BitString 1) 1 ≠
      saltedPRFIdealExp 1 := by
  intro heq
  let zero1 : BitString 1 := fun _ => false
  let H₀ : (BitString 1 × BitString 1 × Unit) → BitString 1 := fun _ => zero1
  let B₀ : BitString 1 × List (Unit × BitString 1) →
      ProbOracleComp (fun _ : BitString 1 × BitString 1 × Unit => BitString 1) (Unit ⊕ Bool) :=
    fun p =>
      match p.2 with
      | [] => pure (Sum.inl ())
      | (_, y) :: _ => pure (Sum.inr (decide (y = zero1)))
  have hprob := congrArg (fun exp => Pr[evalAgainstOracle (PMF.pure H₀) (exp B₀)]) heq
  have hreal : Pr[evalAgainstOracle (PMF.pure H₀) (saltedPRFRealExp 1 B₀)] = 1 := by
    simp [evalAgainstOracle, saltedPRFRealExp, saltedPRFRounds, B₀, H₀, PMF.pure_bind,
      ProbComp.eval_uniform]
  have hideal : Pr[evalAgainstOracle (PMF.pure H₀) (saltedPRFIdealExp 1 B₀)] = 1 / 2 := by
    simp only [evalAgainstOracle, saltedPRFIdealExp, saltedPRFRounds, B₀, run_bind, run_sample,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.pure_bind, PMF.bind_const,
      Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal]
    let f0 : Unit → BitString 1 := fun _ => zero1
    rw [Finset.sum_eq_single f0]
    · simp [f0, BitString, PMF.pure_apply]
    · intro f _ hne
      have hne0 : f () ≠ zero1 := fun h => hne (funext fun () => h)
      simp [PMF.pure_apply, hne0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hreal, hideal] at hprob
  norm_num at hprob

end Separation

end Cslib.Crypto.AIROM
