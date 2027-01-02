/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.Slice
public import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith

/-!
# Shared Salt-Split, Forking, and Jensen Steps for Salted FROST Reductions

Generic helpers shared by the `EUF-CMA` and `EUF-KOA` `BF-ROM` reductions for salted FROST:

* `forkExtractGame`: the fork-and-extract discrete-log check on an oracle program.
* `toReal_le_fork_extract`: the forking lemma specialised to Schnorr-style extraction.
* `salt_split_sqrt_le`: good-salt decoupling with per-`(a, H0)` square-root bounds, averaged by
  Jensen's inequality over the base oracle and the salt.
* `bfrom_fork_sqrt_le`: the full key / randomness / salt averaging step, including the
  reparameterisation of the randomness by uniformly distributed shares.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedFROST.Internal

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Fork-and-Extract Game -/

section Fork

variable {F Party G M : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Fork-and-extract discrete-log game on an oracle program returning `(index, (R, z, m))`:
fork the program and check that `((z1 - z2) * (h j - h' j)^-1)` times `g` equals `pk`. -/
@[expose] noncomputable def forkExtractGame {S : Type} (g pk : G) (first : PMF S) (Q : ℕ)
    (prog : S → OracleComp (fun _ : FrostROInput Party G M => F) (Option ℕ × (G × F × M))) :
    PMF Bool :=
  first.bind fun s =>
    (PMF.uniformOfFintype (Fin Q → F)).bind fun h =>
      (PMF.uniformOfFintype (Fin Q → F)).bind fun h' =>
        match Probability.Forking.onTapes (OracleComp.forkingAlgorithm (0 : F) Q prog) s h h' with
        | none => PMF.pure false
        | some (j, ((_, (_, z1, _)), _), ((_, (_, z2, _)), _)) =>
          PMF.pure (decide (((z1 - z2) * (h j - h' j)⁻¹) • g = pk))

omit [Field F] [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] in
private theorem onTapes_eq_some {S β : Type} {Q : ℕ} {A : S → (Fin Q → F) → Option (Fin Q) × β}
    {s : S} {h h' : Fin Q → F} {j : Fin Q} {out out' : β}
    (hres : Probability.Forking.onTapes A s h h' = some (j, out, out')) :
    A s h = (some j, out) ∧ A s (Probability.Forking.splice j h h') = (some j, out') ∧
      h j ≠ h' j := by
  rcases hA : A s h with ⟨_ | j', o⟩
  · simp [Probability.Forking.onTapes, hA] at hres
  · simp only [Probability.Forking.onTapes, hA] at hres
    split_ifs at hres with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres
    exact ⟨rfl, Prod.ext hc.1 rfl, hc.2⟩

omit [Fintype F] [DecidableEq G] in
private theorem extract_of_onTapes {S : Type} {g pk : G} {Q : ℕ}
    {prog : S → OracleComp (fun _ : FrostROInput Party G M => F) (Option ℕ × (G × F × M))}
    (hspec : ∀ (s : S) (h : Fin Q → F) (j : Fin Q) (R : G) (z : F) (m : M)
      (qs : List (FrostROInput Party G M)),
      OracleComp.runWithAnswers (0 : F) (prog s) (List.ofFn h) = ((some j.val, (R, z, m)), qs) →
      qs[j.val]? = some (.sig pk R m) ∧ z • g = R + h j • pk)
    {s : S} {h h' : Fin Q → F} {j : Fin Q} {pos1 pos2 : Option ℕ} {R1 R2 : G} {z1 z2 : F}
    {m1 m2 : M} {qs1 qs2 : List (FrostROInput Party G M)}
    (hres : Probability.Forking.onTapes (OracleComp.forkingAlgorithm (0 : F) Q prog) s h h' =
      some (j, ((pos1, (R1, z1, m1)), qs1), ((pos2, (R2, z2, m2)), qs2))) :
    ((z1 - z2) * (h j - h' j)⁻¹) • g = pk := by
  obtain ⟨h1, h2, hne⟩ := onTapes_eq_some hres
  simp only [OracleComp.forkingAlgorithm, Prod.mk.injEq] at h1 h2
  obtain ⟨hv1, hrun1⟩ := h1
  obtain ⟨hv2, hrun2⟩ := h2
  rw [hrun1] at hv1
  rw [hrun2] at hv2
  have hp1 : pos1 = some j.val := (OracleComp.validIndex_eq_some hv1).1
  have hp2 : pos2 = some j.val := (OracleComp.validIndex_eq_some hv2).1
  subst hp1 hp2
  obtain ⟨hq1, hz1⟩ := hspec s h j R1 z1 m1 qs1 hrun1
  obtain ⟨hq2, hz2⟩ := hspec s _ j R2 z2 m2 qs2 hrun2
  have hsp : Probability.Forking.splice j h h' j = h' j := by simp [Probability.Forking.splice]
  have htake := OracleComp.take_runWithAnswers (0 : F) (prog s) (n := j.val)
    (answers := List.ofFn h) (answers' := List.ofFn (Probability.Forking.splice j h h'))
    (by rw [Probability.Forking.ofFn_splice, List.take_left' (by simp [Nat.le_of_lt j.isLt])])
  rw [hrun1, hrun2] at htake
  have hq : qs1[j.val]? = qs2[j.val]? := by
    simpa only [List.getElem?_take, Nat.lt_succ_self, ite_true] using congrArg (·[j.val]?) htake
  rw [hq1, hq2] at hq
  simp only [Option.some.injEq, FrostROInput.sig.injEq, true_and] at hq
  obtain ⟨rfl, -⟩ := hq
  have hsub : (z1 - z2) • g = (h j - h' j) • pk := by
    rw [sub_smul, hz1, hz2, hsp, sub_smul]
    abel
  rw [mul_comm, mul_smul, hsub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]

private theorem fork_isSome_le_extract {S : Type} (g pk : G) (first : PMF S) {Q : ℕ}
    (prog : S → OracleComp (fun _ : FrostROInput Party G M => F) (Option ℕ × (G × F × M)))
    (hspec : ∀ (s : S) (h : Fin Q → F) (j : Fin Q) (R : G) (z : F) (m : M)
      (qs : List (FrostROInput Party G M)),
      OracleComp.runWithAnswers (0 : F) (prog s) (List.ofFn h) = ((some j.val, (R, z, m)), qs) →
      qs[j.val]? = some (.sig pk R m) ∧ z • g = R + h j • pk) :
    (Probability.Forking.fork first (OracleComp.forkingAlgorithm (0 : F) Q prog)).map
      Option.isSome true ≤ forkExtractGame g pk first Q prog true := by
  simp only [Probability.Forking.fork, forkExtractGame, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun s _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun h _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun h' _ => ?_
  cases hres : Probability.Forking.onTapes (OracleComp.forkingAlgorithm (0 : F) Q prog) s h h' with
  | none => simp
  | some t =>
    obtain ⟨j, ⟨⟨pos1, R1, z1, m1⟩, qs1⟩, ⟨⟨pos2, R2, z2, m2⟩, qs2⟩⟩ := t
    simp [extract_of_onTapes hspec hres]

/-- **Forking step for Schnorr-style extraction.** If an event has probability at most the
acceptance probability of a `Q`-query program whose named query is `.sig pk R m` with
`z g = R + (h j) pk` (scalar actions), then the event has real probability at most
`Q / |F| + sqrt(Q * Pr[forkExtractGame])`. -/
theorem toReal_le_fork_extract {S : Type} (g pk : G) (first : PMF S)
    (prog : S → OracleComp (fun _ : FrostROInput Party G M => F) (Option ℕ × (G × F × M)))
    {Q : ℕ} (hq : ∀ s, (prog s).IsQueryBounded Q)
    (hspec : ∀ (s : S) (h : Fin Q → F) (j : Fin Q) (R : G) (z : F) (m : M)
      (qs : List (FrostROInput Party G M)),
      OracleComp.runWithAnswers (0 : F) (prog s) (List.ofFn h) = ((some j.val, (R, z, m)), qs) →
      qs[j.val]? = some (.sig pk R m) ∧ z • g = R + h j • pk)
    {p : ENNReal}
    (hacc : p ≤ first.bind (fun s =>
      ((OracleComp.interpret OracleComp.countingUniform (prog s)).run 0).bind fun run =>
        PMF.pure (OracleComp.validIndex Q run.2 (OracleComp.forkNamedPosition run)).isSome) true) :
    p.toReal ≤ (Q : ℝ) / (Fintype.card F : ℝ) +
      Real.sqrt ((Q : ℝ) * (forkExtractGame g pk first Q prog true).toReal) := by
  have h := OracleComp.toReal_le_add_sqrt_fork_of_le first prog (0 : F) hq (ε := 0)
    ENNReal.zero_ne_top (by simpa using hacc) (fork_isSome_le_extract g pk first prog hspec)
    (PMF.apply_ne_top _ _)
  simpa using h

end Fork

/-! ### Salt Split and Jensen Averaging -/

section Average

variable {Party G Salt M F : Type}
  [Fintype Party] [DecidableEq Party] [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype F] [Nonempty F] {P : ℕ}

omit [Fintype Party] [DecidableEq Party] [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype F] [Nonempty F] in
/-- Evaluating a program that first samples uniformly averages over the sample. -/
theorem evalAgainstOracle_sample_bind {α : Type} [Fintype α] [Nonempty α]
    (μ : PMF (Salt × FrostROInput Party G M → F))
    (k : α → ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) Bool) :
    evalAgainstOracle μ (ProbOracleComp.sample ($ᵗ α) >>= k) =
      (PMF.uniformOfFintype α).bind fun a => evalAgainstOracle μ (k a) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact PMF.bind_comm _ _ _

/-- **Good-salt decoupling with square-root bounds.** If every good salt `a` and base oracle `H0`
satisfy `Pr[slice] <= c + sqrt(k * Pr[good a H0])` over a fresh salt-`a` slice, then the
salt-averaged game is at most `P / |Salt| + c + sqrt(k * Pr[avg of good])`. -/
theorem salt_split_sqrt_le (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    (body : Salt → ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) Bool)
    (good : Salt → (Salt × FrostROInput Party G M → F) → PMF Bool) {c k : ℝ}
    (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hgood : ∀ a H0, (((PMF.uniformOfFintype (FrostROInput Party G M → F)).bind fun h =>
        ProbComp.eval ((body a).run fun x => pure (plantFrostSlice a H0 h x))) true).toReal ≤
      c + Real.sqrt (k * (good a H0 true).toReal)) :
    (((PMF.uniformOfFintype Salt).bind fun a => evalAgainstOracle O.toPMF (body a)) true).toReal ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + c + Real.sqrt (k *
        (((PMF.uniformOfFintype Salt).bind fun a => O.toPMF.bind (good a)) true).toReal) := by
  classical
  let bad : Finset Salt := Finset.image Prod.fst O.fixed
  have hterm (a : Salt) : (evalAgainstOracle O.toPMF (body a) true).toReal -
      (if a ∈ bad then 1 else 0) ≤ c + Real.sqrt (k * ((O.toPMF.bind (good a)) true).toReal) := by
    by_cases ha : a ∈ bad
    · simp only [ha, ↓reduceIte]
      linarith [Probability.PMF.toReal_apply_le_one (evalAgainstOracle O.toPMF (body a)) true,
        Real.sqrt_nonneg (k * ((O.toPMF.bind (good a)) true).toReal)]
    · simp only [ha, ↓reduceIte, sub_zero]
      rw [evalAgainstOracle, ← O.toPMF_bind_bind_extend
        (e := fun x : FrostROInput Party G M => (a, x)) (fun _ _ h => by simpa using h)
        (fun x hx => ha (Finset.mem_image.mpr ⟨(a, x), hx, rfl⟩))]
      exact Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ true true hk
        fun H0 _ => hgood a H0
  have hbad : ∑ a, ((PMF.uniformOfFintype Salt) a).toReal * (if a ∈ bad then (1 : ℝ) else 0) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
    simp only [Probability.PMF.uniformOfFintype_apply_toReal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    gcongr
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  have hj := Probability.PMF.tsum_toReal_mul_le_add_sqrt_of_support
    (PMF.uniformOfFintype Salt) hk Summable.of_finite (fun _ => ENNReal.toReal_nonneg)
    (fun _ => Probability.PMF.toReal_apply_le_one _ _) fun a _ => hterm a
  simp only [tsum_fintype] at hj
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  have hsplit : ∑ a, ((PMF.uniformOfFintype Salt) a).toReal *
        (evalAgainstOracle O.toPMF (body a) true).toReal =
      ∑ a, ((PMF.uniformOfFintype Salt) a).toReal * (if a ∈ bad then (1 : ℝ) else 0) +
        ∑ a, ((PMF.uniformOfFintype Salt) a).toReal *
          ((evalAgainstOracle O.toPMF (body a) true).toReal - (if a ∈ bad then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- **Shared key / randomness / salt averaging step.** Slice bounds of the form
`c + sqrt(Q * Pr[inner k a H0 (sigma k r)])` average, through good-salt decoupling,
reparameterisation of the randomness by uniformly distributed shares `sigma k`, and Jensen's
inequality, to `P / |Salt| + c + sqrt(Q * Pr[D])`. -/
theorem bfrom_fork_sqrt_le {K R Sh : Type} [Fintype K] [Nonempty K] [Fintype R] [Nonempty R]
    [Fintype Sh] [Nonempty Sh] (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    (body : K → R → Salt → ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) Bool)
    (σ : K → R → Sh) (hσ : ∀ k, (PMF.uniformOfFintype R).map (σ k) = PMF.uniformOfFintype Sh)
    (inner : K → Salt → (Salt × FrostROInput Party G M → F) → Sh → PMF Bool) {D : PMF Bool}
    (hD : D = (PMF.uniformOfFintype K).bind fun k => (PMF.uniformOfFintype Salt).bind fun a =>
      O.toPMF.bind fun H0 => (PMF.uniformOfFintype Sh).bind (inner k a H0))
    {c Q : ℝ} (hc : 0 ≤ c) (hQ : 0 ≤ Q)
    (hgood : ∀ k r a H0, (((PMF.uniformOfFintype (FrostROInput Party G M → F)).bind fun h =>
        ProbComp.eval ((body k r a).run fun x => pure (plantFrostSlice a H0 h x))) true).toReal ≤
      c + Real.sqrt (Q * (inner k a H0 (σ k r) true).toReal)) :
    (evalAgainstOracle O.toPMF (do
      let k ← ProbOracleComp.sample ($ᵗ K)
      let r ← ProbOracleComp.sample ($ᵗ R)
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      body k r a) true).toReal ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + c + Real.sqrt (Q * (D true).toReal) := by
  subst hD
  simp only [evalAgainstOracle_sample_bind]
  refine Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ true true hQ fun k _ => ?_
  have hR : ((PMF.uniformOfFintype Salt).bind fun a => O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype Sh).bind (inner k a H0)) = (PMF.uniformOfFintype R).bind fun r =>
      (PMF.uniformOfFintype Salt).bind fun a => O.toPMF.bind fun H0 => inner k a H0 (σ k r) := by
    rw [← hσ k]
    simp only [PMF.bind_map, Function.comp_def]
    calc _ = (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype R).bind fun r =>
          O.toPMF.bind fun H0 => inner k a H0 (σ k r) :=
          congrArg _ (funext fun a => PMF.bind_comm _ _ _)
      _ = _ := PMF.bind_comm _ _ _
  rw [hR]
  exact Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ true true hQ fun r _ =>
    salt_split_sqrt_le O (body k r) (fun a H0 => inner k a H0 (σ k r)) hc hQ (hgood k r)

end Average

end Cslib.Crypto.AIROM.SaltedFROST.Internal
