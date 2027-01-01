/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCTR.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSymEnc
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Random-Oracle Multi-Block CTR-Mode Encryption: `BF-ROM` and `AI-ROM` Bounds

Concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` IND$-CPA and left-vs-right IND-CPA bounds for
salted `L`-block CTR encryption over `BitString m`, plus asymptotic `Negligible` security for
canonical `n`-bit parameters (`Salt n = K n = Nonce n = BitString n`, `m n = n`, `S n <= 2 ^ n`).

The `BF-ROM` bounds reduce to `CslibFrontier.Crypto.Models.AIROM.SaltedSymEnc` via
`ProbOracleComp.simulate` and a currying equivalence that groups the `L` counter blocks under each
`(a, k, iv)` into a single `BitString (L * m)` word. Under a `P`-bit-fixing oracle `O` on
`Salt x K x Nonce x Fin L`, at most `P` triples `(a, k, iv)` contain a fixed counter block, and
all remaining triples remain independent and uniform in `BitString (L * m)` (using
`Cslib.Probability.PMF.pi_uniformOfFintype`). The `AI-ROM` lifts invoke
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_exp_of_le` directly with the exact CTR experiment
query bound `(q + 1) * T + q * L`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedCTRRealRand_le`: `(P, T)`-`BF-ROM` IND$-CPA bound
  `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 / |Nonce|`.
* `Cslib.Crypto.AIROM.bfrom_saltedCTRLR_le`: `(P, T)`-`BF-ROM` LR IND-CPA bound
  `P / (|Salt| * |K|) + 2 * ((q + 1) * T) / |K| + q.choose 2 / |Nonce|`.
* `Cslib.Crypto.AIROM.airom_saltedCTRRealRand_le`,
  `Cslib.Crypto.AIROM.airom_saltedCTRRealRand_le_sqrt`: concrete and balanced square-root
  `(S, T)`-`AI-ROM` IND$-CPA bounds.
* `Cslib.Crypto.AIROM.airom_saltedCTRLR_le`,
  `Cslib.Crypto.AIROM.airom_saltedCTRLR_le_sqrt`: concrete and balanced square-root
  `(S, T)`-`AI-ROM` LR IND-CPA bounds.
* `Cslib.Crypto.AIROM.negligible_airom_saltedCTRRealRand`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedCTRLR`: asymptotic `Negligible` security.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Block Currying and Bit-Fixing Pushforward -/

private def blockEquiv (L m : ℕ) : (Fin L → BitString m) ≃ BitString (L * m) :=
  (Equiv.curry (Fin L) (Fin m) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

private theorem blockEquiv_add {L m : ℕ} (x y : Fin L → BitString m) :
    blockEquiv L m (x + y) = blockEquiv L m x + blockEquiv L m y :=
  funext fun _ => rfl

private def curryOracle {Salt K Nonce : Type} (L m : ℕ) :
    (Salt × K × Nonce × Fin L → BitString m) ≃ (Salt × K × Nonce → BitString (L * m)) where
  toFun H t := blockEquiv L m fun i => H (t.1, t.2.1, t.2.2, i)
  invFun H' x := (blockEquiv L m).symm (H' (x.1, x.2.1, x.2.2.1)) x.2.2.2
  left_inv H := funext fun ⟨a, k, iv, i⟩ => by
    change (blockEquiv L m).symm (blockEquiv L m fun j => H (a, k, iv, j)) i = H (a, k, iv, i)
    rw [Equiv.symm_apply_apply]
  right_inv H' := funext fun ⟨a, k, iv⟩ => by
    change blockEquiv L m (fun i => (blockEquiv L m).symm (H' (a, k, iv)) i) = H' (a, k, iv)
    exact (blockEquiv L m).apply_symm_apply (H' (a, k, iv))

private theorem bfo_toPMF_apply {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle D R P) (H : D → R) :
    O.toPMF H = ∏ d : D,
      (if d ∈ O.fixed then PMF.pure (O.vals d) else PMF.uniformOfFintype R) (H d) := by
  classical
  by_cases hH : ∀ d ∈ O.fixed, H d = O.vals d
  · have hset : O.toPMF.toOuterMeasure {H' | ∀ x ∈ O.fixedᶜ, H' x = H x} = O.toPMF H := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_single H]
      · simp
      · intro H' hne
        by_cases hmem : ∀ x ∈ O.fixedᶜ, H' x = H x
        · have hnot : H' ∉ O.toPMF.support := fun hs => hne (funext fun x =>
            if hx : x ∈ O.fixed then
              ((O.mem_support_toPMF_iff H').mp hs x hx).trans (hH x hx).symm
            else hmem x (Finset.mem_compl.mpr hx))
          rw [Set.indicator_of_mem hmem, (PMF.apply_eq_zero_iff O.toPMF H').mpr hnot]
        · rw [Set.indicator_of_notMem hmem]
    have htr := O.toPMF_cylinder_toReal
      (Finset.disjoint_left.mpr fun _ hx => Finset.mem_compl.mp hx) H
    rw [hset, one_div] at htr
    have hpos : (Fintype.card R : ℝ≥0∞) ^ O.fixedᶜ.card ≠ 0 := by
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hL : O.toPMF H = ((Fintype.card R : ℝ≥0∞) ^ O.fixedᶜ.card)⁻¹ :=
      (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (ENNReal.inv_ne_top.mpr hpos)).mp
        (by simpa [ENNReal.toReal_inv, ENNReal.toReal_pow] using htr)
    rw [hL]
    calc ((Fintype.card R : ℝ≥0∞) ^ O.fixedᶜ.card)⁻¹
        = ∏ d : D, if d ∈ O.fixed then (1 : ℝ≥0∞) else (Fintype.card R : ℝ≥0∞)⁻¹ := by
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
            show Finset.univ.filter (fun d => d ∉ O.fixed) = O.fixedᶜ by ext d; simp,
            ← ENNReal.inv_pow]
      _ = _ := Finset.prod_congr rfl fun d _ => by
          by_cases hd : d ∈ O.fixed
          · simp [hd, hH d hd]
          · simp [hd, PMF.uniformOfFintype_apply]
  · push Not at hH
    obtain ⟨d, hd, hne⟩ := hH
    have hnot : H ∉ O.toPMF.support := fun hs => hne ((O.mem_support_toPMF_iff H).mp hs d hd)
    rw [(PMF.apply_eq_zero_iff O.toPMF H).mpr hnot]
    exact (Finset.prod_eq_zero (Finset.mem_univ d) (by simp [hd, PMF.pure_apply, hne])).symm

private theorem pmf_pi_bind_fix_subset {D R : Type} [Fintype D] [DecidableEq D]
    [Finite R] (r : D → PMF R) (u : PMF R) (I : Finset D)
    (hfree : ∀ d, d ∉ I → r d = u) :
    ((Probability.PMF.pi r).bind fun v =>
      Probability.PMF.pi fun d => if d ∈ I then PMF.pure (v d) else u) =
      Probability.PMF.pi r := by
  let _ : Fintype R := Fintype.ofFinite R
  ext H
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun d y => r d y * (if d ∈ I then PMF.pure y else u) (H d))]
  refine Finset.prod_congr rfl fun d _ => ?_
  by_cases hd : d ∈ I
  · simp only [hd, ↓reduceIte, PMF.pure_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (H d)]
    · simp
    · intro y _ hy
      simp [hy.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hd, ↓reduceIte, ← Finset.sum_mul, hfree d hd]
    rw [show (∑ y : R, u y) = 1 by simpa [tsum_fintype] using u.tsum_coe, one_mul]

private theorem map_curryOracle_eq_pi {Salt K Nonce : Type} {L m P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype Nonce] [DecidableEq Nonce]
    (O : BitFixingOracle (Salt × K × Nonce × Fin L) (BitString m) P) :
    let q (t : Salt × K × Nonce) : PMF (BitString (L * m)) :=
      (Probability.PMF.pi fun i : Fin L =>
        if (t.1, t.2.1, t.2.2, i) ∈ O.fixed then PMF.pure (O.vals (t.1, t.2.1, t.2.2, i))
        else PMF.uniformOfFintype (BitString m)).map (blockEquiv L m)
    O.toPMF.map (curryOracle L m) = Probability.PMF.pi q := by
  intro q
  let eD : Salt × K × Nonce × Fin L ≃ (Salt × K × Nonce) × Fin L :=
    ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2),
      fun _ => rfl, fun _ => rfl⟩
  ext H'
  rw [PMF.map_apply, tsum_eq_single ((curryOracle L m).symm H')]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, bfo_toPMF_apply, Probability.PMF.pi_apply]
    refine (Fintype.prod_equiv eD _ (fun p =>
      (if (p.1.1, p.1.2.1, p.1.2.2, p.2) ∈ O.fixed then
        PMF.pure (O.vals (p.1.1, p.1.2.1, p.1.2.2, p.2))
      else PMF.uniformOfFintype (BitString m)) ((blockEquiv L m).symm (H' p.1) p.2))
      fun _ => rfl).trans ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun t _ => ?_
    dsimp only [q]
    rw [PMF.map_apply, tsum_eq_single ((blockEquiv L m).symm (H' t))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, Probability.PMF.pi_apply]
    · intro f hf
      simp [show H' t ≠ blockEquiv L m f from fun h => hf ((Equiv.symm_apply_eq _).mpr h).symm]
  · intro H hH
    simp [show H' ≠ curryOracle L m H from fun h => hH ((Equiv.symm_apply_eq _).mpr h).symm]

private theorem map_curryOracle_eq_bind_bfo {Salt K Nonce : Type} {L m P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype Nonce] [DecidableEq Nonce]
    (O : BitFixingOracle (Salt × K × Nonce × Fin L) (BitString m) P) :
    let badT : Finset (Salt × K × Nonce) := O.fixed.image fun x => (x.1, x.2.1, x.2.2.1)
    let hcard : badT.card ≤ P := Finset.card_image_le.trans O.card_le
    O.toPMF.map (curryOracle L m) =
      (O.toPMF.map (curryOracle L m)).bind fun v =>
        (⟨badT, hcard, v⟩ : BitFixingOracle (Salt × K × Nonce) (BitString (L * m)) P).toPMF := by
  intro badT hcard
  let q (t : Salt × K × Nonce) : PMF (BitString (L * m)) :=
    (Probability.PMF.pi fun i : Fin L =>
      if (t.1, t.2.1, t.2.2, i) ∈ O.fixed then PMF.pure (O.vals (t.1, t.2.1, t.2.2, i))
      else PMF.uniformOfFintype (BitString m)).map (blockEquiv L m)
  rw [map_curryOracle_eq_pi O]
  have hbfo (v : Salt × K × Nonce → BitString (L * m)) :
      (⟨badT, hcard, v⟩ : BitFixingOracle (Salt × K × Nonce) (BitString (L * m)) P).toPMF =
        Probability.PMF.pi fun d =>
          if d ∈ badT then PMF.pure (v d) else PMF.uniformOfFintype (BitString (L * m)) := by
    ext H'
    rw [bfo_toPMF_apply, Probability.PMF.pi_apply]
  simp_rw [hbfo]
  exact (pmf_pi_bind_fix_subset q (PMF.uniformOfFintype (BitString (L * m))) badT fun t ht => by
    have hnot (i : Fin L) : (t.1, t.2.1, t.2.2, i) ∉ O.fixed := fun hi =>
      ht (Finset.mem_image.mpr ⟨(t.1, t.2.1, t.2.2, i), hi, rfl⟩)
    simp only [q, hnot, ↓reduceIte, Probability.PMF.pi_uniformOfFintype,
      Probability.PMF.uniformOfFintype_map_equiv]).symm

/-! ### Reduction from Multi-Block CTR to Single-Block `SaltedSymEnc` -/

private noncomputable def liftCTRAdv {Salt K Nonce Req Req' State : Type} {L m : ℕ}
    (encReq : Req → Req')
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool)) :
    Salt × Option (State × Nonce × BitString (L * m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce => BitString (L * m)) ((Req' × State) ⊕ Bool) :=
  fun (a, st) =>
    let st' := st.map fun (s, iv, ct) => (s, iv, (blockEquiv L m).symm ct)
    let resp := ProbOracleComp.simulate
      (fun q : Salt × K × Nonce × Fin L =>
        (fun w => (blockEquiv L m).symm w q.2.2.2) <$> ProbOracleComp.query (q.1, q.2.1, q.2.2.1))
      (B (a, st'))
    (fun r => match r with
      | Sum.inl (req, s) => Sum.inl (encReq req, s)
      | Sum.inr b => Sum.inr b) <$> resp

private theorem isQueryBounded_liftCTRAdv {Salt K Nonce Req Req' State : Type} {L m T : ℕ}
    (encReq : Req → Req')
    {B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (liftCTRAdv encReq B c).IsQueryBounded T := fun (a, st) => by
  have hh (q : Salt × K × Nonce × Fin L) :
      ((fun w : BitString (L * m) => (blockEquiv L m).symm w q.2.2.2) <$>
        ProbOracleComp.query (spec := fun _ : Salt × K × Nonce => BitString (L * m))
          (q.1, q.2.1, q.2.2.1)).IsQueryBounded 1 :=
    (IsQueryBounded.query (q.1, q.2.1, q.2.2.1)).bind fun _ => .pure _ 0
  dsimp only [liftCTRAdv]
  rw [map_eq_bind_pure_comp]
  exact (((hB _).simulate hh).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero _).le

private theorem run_liftCTRAdv {Salt K Nonce Req Req' State : Type} {L m : ℕ}
    (encReq : Req → Req')
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool))
    (H : Salt × K × Nonce × Fin L → BitString m) (a : Salt)
    (st : Option (State × Nonce × (Fin L → BitString m))) :
    ((liftCTRAdv encReq B (a, st.map fun (s, iv, ct) => (s, iv, blockEquiv L m ct))).run
      fun x => pure (curryOracle L m H x)) =
      (fun r => match r with
        | Sum.inl (req, s) => Sum.inl (encReq req, s)
        | Sum.inr b => Sum.inr b) <$> ((B (a, st)).run fun x => pure (H x)) := by
  have hst : (st.map fun (s, iv, ct) => (s, iv, blockEquiv L m ct)).map
      (fun (s, iv, ct) => (s, iv, (blockEquiv L m).symm ct)) = st := by
    cases st <;> simp
  simp only [liftCTRAdv, hst, ProbOracleComp.run_map, ProbOracleComp.run_simulate]
  congr 1
  have horacle : (fun q : Salt × K × Nonce × Fin L =>
      (((fun w => (blockEquiv L m).symm w q.2.2.2) <$>
        ProbOracleComp.query (spec := fun _ : Salt × K × Nonce => BitString (L * m))
          (q.1, q.2.1, q.2.2.1)).run fun x => pure (curryOracle L m H x))) =
      fun q => pure (H q) := funext fun ⟨a', k', iv', i'⟩ => by
    simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure]
    change pure ((blockEquiv L m).symm (blockEquiv L m fun j => H (a', k', iv', j)) i') = _
    rw [Equiv.symm_apply_apply]
  exact congrArg (fun o => (B (a, st)).run o) horacle

private theorem eval_realLoop_eq_symEnc {Salt K Nonce Req Req' State : Type} {L m : ℕ}
    [Fintype Nonce] [Nonempty Nonce] (encReq : Req → Req')
    (sel : Req → Fin L → BitString m) (sel' : Req' → BitString (L * m))
    (hsel : ∀ req, sel' (encReq req) = blockEquiv L m (sel req))
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool))
    (H : Salt × K × Nonce × Fin L → BitString m) (a : Salt) (k : K) :
    ∀ (r : ℕ) (st : Option (State × Nonce × (Fin L → BitString m))),
      ProbComp.eval ((saltedCTRRealLoop sel a k B r st).run fun x => pure (H x)) =
        ProbComp.eval ((saltedSymEncRealLoop sel' a k (liftCTRAdv encReq B) r
          (st.map fun (s, iv, ct) => (s, iv, blockEquiv L m ct))).run
            fun x => pure (curryOracle L m H x))
  | 0, st => by
    unfold saltedCTRRealLoop saltedSymEncRealLoop
    simp only [ProbOracleComp.run_bind, run_liftCTRAdv, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> rfl)
  | r' + 1, st => by
    unfold saltedCTRRealLoop saltedSymEncRealLoop
    simp only [ProbOracleComp.run_bind, run_liftCTRAdv, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr b => rfl
    | inl p =>
      simp only [ProbOracleComp.run_sample, ProbOracleComp.run_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, run_ctrPadQueries, ProbOracleComp.run_query, pure_bind]
      refine congrArg (PMF.bind (PMF.uniformOfFintype Nonce)) (funext fun iv => ?_)
      have hct : blockEquiv L m (fun i => sel p.1 i +
          ((List.finRange L).map fun j => H (a, k, iv, j)).getD i.val 0) =
          sel' (encReq p.1) + curryOracle L m H (a, k, iv) := by
        simp_rw [getD_map_finRange]
        rw [hsel p.1]
        exact blockEquiv_add (sel p.1) (fun j => H (a, k, iv, j))
      simpa only [Option.map_some, hct] using
        eval_realLoop_eq_symEnc encReq sel sel' hsel B H a k r'
          (some (p.2, (iv, fun i => sel p.1 i +
            ((List.finRange L).map fun j => H (a, k, iv, j)).getD i.val 0)))

private theorem eval_randLoop_eq_symEnc {Salt K Nonce Req Req' State : Type} {L m : ℕ}
    [Fintype Nonce] [Nonempty Nonce] (encReq : Req → Req')
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool))
    (H : Salt × K × Nonce × Fin L → BitString m) (a : Salt) :
    ∀ (r : ℕ) (st : Option (State × Nonce × (Fin L → BitString m))),
      ProbComp.eval ((saltedCTRRandLoop a B r st).run fun x => pure (H x)) =
        ProbComp.eval ((saltedSymEncRandLoop a (liftCTRAdv encReq B) r
          (st.map fun (s, iv, ct) => (s, iv, blockEquiv L m ct))).run
            fun x => pure (curryOracle L m H x))
  | 0, st => by
    unfold saltedCTRRandLoop saltedSymEncRandLoop
    simp only [ProbOracleComp.run_bind, run_liftCTRAdv, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> rfl)
  | r' + 1, st => by
    unfold saltedCTRRandLoop saltedSymEncRandLoop
    simp only [ProbOracleComp.run_bind, run_liftCTRAdv, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr b => rfl
    | inl p =>
      simp only [ProbOracleComp.run_sample, ProbOracleComp.run_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      refine congrArg (PMF.bind (PMF.uniformOfFintype Nonce)) (funext fun iv => ?_)
      rw [← Probability.PMF.uniformOfFintype_map_equiv (blockEquiv L m), PMF.bind_map]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin L → BitString m))) (funext fun ct => ?_)
      simpa only [Function.comp_def, Option.map_some] using
        eval_randLoop_eq_symEnc encReq B H a r' (some (p.2, (iv, ct)))

private theorem bfrom_eq_bind_curry {Salt K Nonce : Type} {L m P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype Nonce] [DecidableEq Nonce]
    (O : BitFixingOracle (Salt × K × Nonce × Fin L) (BitString m) P)
    (e1 : ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) Bool)
    (e2 : ProbOracleComp (fun _ : Salt × K × Nonce => BitString (L * m)) Bool)
    (he : ∀ H, ProbComp.eval (e1.run fun x => pure (H x)) =
      ProbComp.eval (e2.run fun x => pure (curryOracle L m H x))) :
    let badT : Finset (Salt × K × Nonce) := O.fixed.image fun x => (x.1, x.2.1, x.2.2.1)
    let hcard : badT.card ≤ P := Finset.card_image_le.trans O.card_le
    evalAgainstOracle O.toPMF e1 =
      (O.toPMF.map (curryOracle L m)).bind fun v =>
        evalAgainstOracle
          (⟨badT, hcard, v⟩ : BitFixingOracle (Salt × K × Nonce) (BitString (L * m)) P).toPMF
          e2 := by
  intro badT hcard
  have h1 : evalAgainstOracle O.toPMF e1 =
      (O.toPMF.map (curryOracle L m)).bind fun H' =>
        ProbComp.eval (e2.run fun x => pure (H' x)) := by
    simp only [evalAgainstOracle, he, PMF.bind_map, Function.comp_def]
  rw [h1]
  conv_lhs => rw [map_curryOracle_eq_bind_bfo O]
  simp only [PMF.bind_bind, evalAgainstOracle]
  rfl

/-! ### Sharp `BF-ROM` and `AI-ROM` Bounds -/

section MainBounds

variable {Salt K Nonce State : Type} {L m : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Nonce] [Nonempty Nonce] [DecidableEq Nonce]

/-- **BF-ROM Salted Multi-Block CTR IND$-CPA Bound.** Valid for all `P, q, T, L, m : Nat`. -/
public theorem bfrom_saltedCTRRealRand_le {P q T : ℕ}
    (O : BitFixingOracle (Salt × K × Nonce × Fin L) (BitString m) P)
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        (((Fin L → BitString m) × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCTRRealExp q) B)
      (bfromGame O (saltedCTRRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ) := by
  let B' := liftCTRAdv (blockEquiv L m) B
  have hreal := bfrom_eq_bind_curry O (saltedCTRRealExp q B) (saltedSymEncRealExp q B') fun H => by
    simp only [saltedCTRRealExp, saltedSymEncRealExp, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun k =>
      eval_realLoop_eq_symEnc (blockEquiv L m) id id (fun _ => rfl) B H a k q none))
  have hrand := bfrom_eq_bind_curry O (saltedCTRRandExp q B) (saltedSymEncRandExp q B') fun H => by
    simp only [saltedCTRRandExp, saltedSymEncRandExp, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact congrArg (PMF.bind _) (funext fun a =>
      eval_randLoop_eq_symEnc (blockEquiv L m) B H a q none)
  rw [bfromGame_eq, bfromGame_eq, hreal, hrand]
  exact Game.advantage_bind_le _ _ _ fun v =>
    bfrom_saltedSymEncRealRand_le _ B' (isQueryBounded_liftCTRAdv (blockEquiv L m) hB)

/-- **BF-ROM Salted Multi-Block CTR Left-vs-Right IND-CPA Bound.** Valid for all `P, q, T, L, m`.
-/
public theorem bfrom_saltedCTRLR_le {P q T : ℕ}
    (O : BitFixingOracle (Salt × K × Nonce × Fin L) (BitString m) P)
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        ((((Fin L → BitString m) × (Fin L → BitString m)) × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCTRLRExp q false) B)
      (bfromGame O (saltedCTRLRExp q true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ) := by
  let encPair (p : (Fin L → BitString m) × (Fin L → BitString m)) :=
    (blockEquiv L m p.1, blockEquiv L m p.2)
  let B' := liftCTRAdv encPair B
  have heq (side : Bool) := bfrom_eq_bind_curry O (saltedCTRLRExp q side B)
    (saltedSymEncLRExp q side B') fun H => by
      simp only [saltedCTRLRExp, saltedSymEncLRExp, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun k =>
        eval_realLoop_eq_symEnc encPair (fun p => if side then p.2 else p.1)
          (fun p => if side then p.2 else p.1) (fun p => by cases side <;> rfl) B H a k q none))
  rw [bfromGame_eq, bfromGame_eq, heq false, heq true]
  exact Game.advantage_bind_le _ _ _ fun v =>
    bfrom_saltedSymEncLR_le _ B' (isQueryBounded_liftCTRAdv encPair hB)

/-- **AI-ROM Salted Multi-Block CTR IND$-CPA Bound.** -/
public theorem airom_saltedCTRRealRand_le {S q T P : ℕ}
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      (((Fin L → BitString m) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCTRRealGame q A) (saltedCTRRandGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * L : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedCTRRealExp q) (saltedCTRRandExp q)
    (fun _ hB => isQueryBounded_saltedCTRRealExp hB)
    (fun _ hB => (isQueryBounded_saltedCTRRandExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedCTRRealRand_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Multi-Block CTR Left-vs-Right IND-CPA Bound.** -/
public theorem airom_saltedCTRLR_le {S q T P : ℕ}
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      ((((Fin L → BitString m) × (Fin L → BitString m)) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCTRLRGame q false A) (saltedCTRLRGame q true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * L : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedCTRLRExp q false) (saltedCTRLRExp q true)
    (fun _ hB => isQueryBounded_saltedCTRLRExp false hB)
    (fun _ hB => isQueryBounded_saltedCTRLRExp true hB)
    A hA hP hslack fun O σ => bfrom_saltedCTRLR_le O (A.online σ) (hA.online_bounded σ)

private theorem airom_ctr_sqrt_of_exp_le {S q T L Scard Kcard Ncard : ℕ} {c slack adv : ℝ}
    (hScard : 0 < Scard) (hKcard : 0 < Kcard) (hslack : 0 < slack)
    (hbd : ∀ P : ℕ, 1 ≤ P →
      adv ≤ (P : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) + (q.choose 2 : ℝ) / (Ncard : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q * L : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack)) :
    let T_exp : ℝ := (((q + 1) * T + q * L : ℕ) : ℝ)
    let SK : ℝ := (Scard : ℝ) * (Kcard : ℝ)
    adv ≤ (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
      1 / SK + c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) +
      (q.choose 2 : ℝ) / (Ncard : ℝ) + (2 : ℝ) ^ (-slack) := by
  intro T_exp SK
  set num : ℝ := ((S : ℝ) + slack) * T_exp
  set P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
  have hSK_pos : 0 < SK := by positivity
  have hnum_nn : 0 ≤ num := by positivity
  have h1 := hbd P (le_max_left _ _)
  have hlin : 1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ))) ≤
      Real.log 2 * num / (P : ℝ) := by
    have h := Real.add_one_le_exp (-(Real.log 2 * num / (P : ℝ)))
    have harg : Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ) = Real.log 2 * num / (P : ℝ) := by
      dsimp only [num]; ring
    linarith [harg ▸ h]
  have hP_ge : Real.sqrt (num * SK) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P : ℝ) ≤ Real.sqrt (num * SK) + 1 := by
    rw [show (P : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num * SK)) : ℝ) by simp [P]]
    exact max_le (by linarith [Real.sqrt_nonneg (num * SK)])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hterm1 : (P : ℝ) / SK ≤ Real.sqrt (num / SK) + 1 / SK := by
    refine (div_le_div_of_nonneg_right hP_le hSK_pos.le).trans_eq ?_
    rw [add_div, Real.sqrt_div hnum_nn, Real.sqrt_mul hnum_nn]
    have hs : 0 < Real.sqrt SK := Real.sqrt_pos.mpr hSK_pos
    field_simp [hs.ne', hSK_pos.ne']
    rw [mul_add, mul_left_comm, Real.mul_self_sqrt hSK_pos.le, mul_one]
  have hterm2 : 2 * (Real.log 2 * num / (P : ℝ)) ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    by_cases hnum0 : num = 0
    · simp [hnum0]
    · have hnum_pos : 0 < num := lt_of_le_of_ne hnum_nn (Ne.symm hnum0)
      have hdiv : num / (P : ℝ) ≤ Real.sqrt (num / SK) :=
        (div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr (mul_pos hnum_pos hSK_pos))
          hP_ge).trans_eq <| by
          rw [Real.sqrt_mul hnum_nn, Real.sqrt_div hnum_nn]
          field_simp [(Real.sqrt_pos.mpr hnum_pos).ne', (Real.sqrt_pos.mpr hSK_pos).ne']
          rw [Real.sq_sqrt hnum_pos.le]
      calc 2 * (Real.log 2 * num / (P : ℝ)) = 2 * Real.log 2 * (num / (P : ℝ)) := by ring
        _ ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by gcongr
  linarith

/-- **Balanced Square-Root `AI-ROM` IND$-CPA Bound** for salted `L`-block CTR mode. -/
public theorem airom_saltedCTRRealRand_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      (((Fin L → BitString m) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q * L : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedCTRRealGame q A) (saltedCTRRandGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ) + (2 : ℝ) ^ (-slack) := by
  simpa only [one_mul] using
    airom_ctr_sqrt_of_exp_le (c := 1) (L := L) Fintype.card_pos Fintype.card_pos hslack
      fun P hP => by
        simpa only [one_mul] using
          airom_saltedCTRRealRand_le (q := q) (P := P) A hA hP hslack

/-- **Balanced Square-Root `AI-ROM` LR IND-CPA Bound** for salted `L`-block CTR mode. -/
public theorem airom_saltedCTRLR_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      ((((Fin L → BitString m) × (Fin L → BitString m)) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q * L : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedCTRLRGame q false A) (saltedCTRLRGame q true A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + 2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card Nonce : ℝ) + (2 : ℝ) ^ (-slack) :=
  airom_ctr_sqrt_of_exp_le (c := 2) (L := L) Fintype.card_pos Fintype.card_pos hslack
    fun P hP => by
      simpa only [mul_div_assoc] using airom_saltedCTRLR_le (q := q) (P := P) A hA hP hslack

end MainBounds

/-! ### Asymptotic `AI-ROM` Security -/

private theorem airom_ctr_asymp_step {S q T L Scard Kcard Ncard n : ℕ} {c adv : ℝ}
    (hc : 0 ≤ c) (hS_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard) (hN : 2 ^ n ≤ Ncard)
    (hbd : ∀ P : ℕ, 1 ≤ P →
      adv ≤ (P : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) + (q.choose 2 : ℝ) / (Ncard : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q * L : ℕ) : ℝ) /
            (P : ℝ)))) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (((q + 1) * T + q * L : ℕ) : ℝ)) +
      (1 + c * ((q + 1) * T : ℕ) + (q * q : ℕ)) / (2 : ℝ) ^ n +
      ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hK_pos : 0 < Kcard := Nat.lt_of_lt_of_le (by positivity) hK
  have hsqrt := airom_ctr_sqrt_of_exp_le hS_pos hK_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) hbd
  dsimp only at hsqrt
  have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_left Kcard hS_pos)
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by linarith [Real.log_two_lt_one]
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q * L : ℕ) : ℝ) /
      ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) *
        (((q + 1) * T + q * L : ℕ) : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
    gcongr
  have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have h1_le : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have hK_le : c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) ≤
      c * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hK
  have hN_le : (q.choose 2 : ℝ) / (Ncard : ℝ) ≤ ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    have hch : q.choose 2 ≤ q * q := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left q (Nat.sub_le q 1))
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hch) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hN))
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  linarith [show 1 / (2 : ℝ) ^ n + c * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n +
      ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n =
      (1 + c * ((q + 1) * T : ℕ) + (q * q : ℕ)) / (2 : ℝ) ^ n by ring]

section Asymptotic

variable {Salt K Nonce State : ℕ → Type} {L m S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
  [∀ n, Fintype (Nonce n)] [∀ n, Nonempty (Nonce n)] [∀ n, DecidableEq (Nonce n)]

/-- **Asymptotic `AI-ROM` IND$-CPA Security** for salted multi-block CTR mode. -/
public theorem negligible_airom_saltedCTRRealRand
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hN : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Nonce n))
    (A : ∀ n, AIROMAdversary (Salt n × K n × Nonce n × Fin (L n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × Nonce n × (Fin (L n) → BitString (m n))))
      (((Fin (L n) → BitString (m n)) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedCTRRealGame (q n) (A n))
      (saltedCTRRandGame (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + q n * L n
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n + q n * q n
  have hpoly1 : PolynomiallyBounded poly1 := ((hq.add (.const 1)).mul hT).add (hq.mul hL)
  have hpoly2 : PolynomiallyBounded poly2 :=
    ((PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)).add (hq.mul hq)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedCTRRealGame (q n) (A n))
        (saltedCTRRandGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hN] with n hKn hRn
    exact (airom_ctr_asymp_step (c := 1) (L := L n) zero_le_one Fintype.card_pos hKn hRn
      fun P hP => by
        simpa only [Nat.cast_mul, one_mul] using
          airom_saltedCTRRealRand_le (q := q n) (P := P) (A n) (hA n) hP
            (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)).trans_eq
      (by simp only [poly1, poly2]; push_cast; ring)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Left-vs-Right IND-CPA Security** for salted multi-block CTR mode. -/
public theorem negligible_airom_saltedCTRLR
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hN : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Nonce n))
    (A : ∀ n, AIROMAdversary (Salt n × K n × Nonce n × Fin (L n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × Nonce n × (Fin (L n) → BitString (m n))))
      ((((Fin (L n) → BitString (m n)) × (Fin (L n) → BitString (m n))) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedCTRLRGame (q n) false (A n))
      (saltedCTRLRGame (q n) true (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + q n * L n
  let poly2 : ℕ → ℕ := fun n => 1 + 2 * ((q n + 1) * T n) + q n * q n
  have hpoly1 : PolynomiallyBounded poly1 := ((hq.add (.const 1)).mul hT).add (hq.mul hL)
  have hpoly2 : PolynomiallyBounded poly2 :=
    ((PolynomiallyBounded.const 1).add
      ((PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul hT))).add (hq.mul hq)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedCTRLRGame (q n) false (A n))
        (saltedCTRLRGame (q n) true (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hN] with n hKn hRn
    exact (airom_ctr_asymp_step (c := 2) (L := L n) zero_le_two Fintype.card_pos hKn hRn
      fun P hP => by
        simpa only [Nat.cast_mul, mul_div_assoc] using
          airom_saltedCTRLR_le (q := q n) (P := P) (A n) (hA n) hP
            (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)).trans_eq
      (by simp only [poly1, poly2]; push_cast; ring)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

/-! ### Non-Vacuity Witnesses -/

private example {State : ℕ → Type}
    (S q T L : ℕ → ℕ)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hS : ∀ n, S n ≤ 2 ^ n)
    (A : ∀ n, AIROMAdversary (BitString n × BitString n × BitString n × Fin (L n)) (BitString n)
      (S n) (BitString n × Option (State n × BitString n × (Fin (L n) → BitString n)))
      (((Fin (L n) → BitString n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedCTRRealGame (q n) (A n))
      (saltedCTRRandGame (q n) (A n))) := by
  have hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (BitString n) : ℝ≥0))) := by
    have hinv : Negligible (fun n => ((2 : ℝ≥0) ^ n)⁻¹) := negligible_inv_two_pow
    refine negligible_of_le hinv fun n => ?_
    have hc : (Fintype.card (BitString n) : ℝ≥0) = (2 : ℝ≥0) ^ n := by simp [BitString]
    rw [hc]
    have hSn : (S n : ℝ≥0) ≤ (2 : ℝ≥0) ^ n := by exact_mod_cast hS n
    calc (S n : ℝ≥0) / ((2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n)
        ≤ (2 : ℝ≥0) ^ n / ((2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n) := by gcongr
      _ = ((2 : ℝ≥0) ^ n)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact negligible_airom_saltedCTRRealRand hq hT hL hSK
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString]) A hA

end Asymptotic

private example :
    let O : BitFixingOracle (BitString 8 × BitString 8 × BitString 6 × Fin 2) (BitString 4) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    let B (_ : BitString 8 × Option (Unit × BitString 6 × (Fin 2 → BitString 4))) :
        ProbOracleComp (fun _ : BitString 8 × BitString 8 × BitString 6 × Fin 2 => BitString 4)
          (((Fin 2 → BitString 4) × Unit) ⊕ Bool) := pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedCTRRealExp 0) B)
      (bfromGame O (saltedCTRRandExp 0) B) : ℝ) ≤ 0 := by
  intro O B
  refine (bfrom_saltedCTRRealRand_le (T := 0) O B fun _ => .pure _ 0).trans_eq ?_
  simp

private example :
    let O : BitFixingOracle (BitString 8 × BitString 8 × BitString 6 × Fin 0) (BitString 0) 2 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B (_ : BitString 8 × Option (Unit × BitString 6 × (Fin 0 → BitString 0))) :
        ProbOracleComp (fun _ : BitString 8 × BitString 8 × BitString 6 × Fin 0 => BitString 0)
          ((((Fin 0 → BitString 0) × (Fin 0 → BitString 0)) × Unit) ⊕ Bool) := pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedCTRLRExp 2 false) B)
      (bfromGame O (saltedCTRLRExp 2 true) B) : ℝ) ≤ 2 / 65536 + 1 / 64 := by
  intro O B
  refine (bfrom_saltedCTRLR_le (T := 0) O B fun _ => .pure _ 0).trans_eq ?_
  simp [BitString]
  norm_num

end Cslib.Crypto.AIROM
