/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Games
import CslibFrontier.Crypto.Models.AIROM.SaltFresh
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Unconditional `T = 0` `(P, 0)`-`BF-ROM` Bounds for Salted EdDSA

For any online adversary making `T = 0` random-oracle queries per round and any `q`-signing-query
budget, proves sharp unconditional `(P, 0)`-`BF-ROM` unforgeability bounds for both `EUF-CMA` and
`SUF-CMA`:

`(Game.succProbability (bfromGame O (eddsaSufCmaExp g q) B) : Real) <=
  P_chal / (|Salt| * |F^x|) + 1 / |F|`,

where `P_chal = (O.fixed.filter fun d => d.isRight = true).card <= P`. In particular, this is at
most `P / |Salt| + 1 / |F|`. At `T = 0`, the adversary never queries `H_nonce`, so the nonce-seed
hitting term `((q + 1) * T) / |Seed|` vanishes identically.

Reuses `Cslib.Crypto.AIROM.BitFixingOracle.toPMF_bind_bind_extend` (`Core.lean`),
`Cslib.Crypto.AIROM.avg_le_of_bad` (`SaltFresh.lean`), and
`Cslib.Crypto.AIROM.cylinderAcc_blindMacLoop_le` (`SaltedSlice.lean`).

## Main results

* `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_le_eddsaSufCma`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.airom_eddsaEufCma_le_eddsaSufCma`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_zero_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_zero_le_simple`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_zero_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_zero_le_simple`.
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

open Cslib.Probability
open scoped Probability

section ZeroQuery

variable {Salt Seed G M F State : Type}
  [AddCommGroup G] [Field F] [Fintype F] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]

/-- Counting bound: at most `P_chal` pairs `(a, sk) : Salt x F^x` have a challenge coordinate
`Sum.inr (a, R, sk * g, m)` inside `O.fixed`. -/
private theorem card_badChalPairs_le {Salt Seed G M F : Type} {P : ℕ}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Fintype G] [DecidableEq F]
    {g : G} (hg : g ≠ 0) (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P) :
    (open scoped Classical in Finset.univ.filter fun p : Salt × Fˣ =>
      ∃ (R : G) (m : M), Sum.inr (p.1, R, (p.2 : F) • g, m) ∈ O.fixed).card ≤
      (O.fixed.filter fun d => d.isRight = true).card := by
  classical
  let pick : {p : Salt × Fˣ // ∃ R m, Sum.inr (p.1, R, (p.2 : F) • g, m) ∈ O.fixed} →
      O.fixed.filter (fun d => d.isRight = true) := fun ⟨p, hm⟩ =>
    ⟨.inr (p.1, hm.choose, (p.2 : F) • g, hm.choose_spec.choose),
      Finset.mem_filter.mpr ⟨hm.choose_spec.choose_spec, rfl⟩⟩
  refine (Fintype.card_of_subtype _ fun _ => by simp).symm.trans_le
    ((Fintype.card_le_of_injective pick fun ⟨p₁, _⟩ ⟨p₂, _⟩ h => ?_).trans_eq (Fintype.card_coe _))
  obtain ⟨h1, -, hpk, -⟩ : p₁.1 = p₂.1 ∧ _ ∧ (p₁.2 : F) • g = (p₂.2 : F) • g ∧ _ := by
    simpa [pick] using congrArg Subtype.val h
  exact Subtype.ext (Prod.ext h1 (Units.ext (sub_eq_zero.mp
    ((smul_eq_zero.mp (by rw [sub_smul, hpk, sub_self])).resolve_right hg))))

/-- Reconstruct an EdDSA adversary state from `(state, msg, challenge)` using background oracle
`H₀`. -/
private def decodeEddsaSt (g : G) (a : Salt) (sk : Fˣ) (skSeed : Seed)
    (H₀ : EddsaDomain Salt Seed G M → F) :
    Option ((State × M) × F) → Option (State × EddsaSig G F)
  | none => none
  | some ((s, m), c) =>
    let r := H₀ (.inl (a, skSeed, m))
    some (s, ⟨r • g, r + c * (sk : F)⟩)

/-- Adapt a `0`-query EdDSA online adversary to a `blindMacLoop` step over challenge domain
`G x M`. -/
private noncomputable def eddsaBlindMacStep (g : G) (a : Salt) (sk : Fˣ) (skSeed : Seed)
    (H₀ : EddsaDomain Salt Seed G M → F) (B : EddsaOnline Salt Seed G M F State) :
    Option ((State × M) × F) → ProbComp (((G × M) × (State × M)) ⊕ ((G × M) × F)) := fun st => do
  let pk := (sk : F) • g
  match ← (B ⟨a, pk, decodeEddsaSt g a sk skSeed H₀ st⟩).run fun d => pure (H₀ d) with
  | .sign m s' => return .inl ((H₀ (.inl (a, skSeed, m)) • g, m), (s', m))
  | .forge m sig =>
    let t := open scoped Classical in
      if h : ∃ c : F, sig.s • g = sig.R + c • pk then h.choose else 0
    return .inr ((sig.R, m), t)

/-- Pointwise forgery implication from `(m, sig)`-fresh EdDSA verification to challenge-fresh MAC
verification over `G x M`. -/
private theorem forge_pure_le_mac {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G] [DecidableEq M] [DecidableEq F]
    {g : G} (hg : g ≠ 0) (a : Salt) (sk : Fˣ) (skSeed : Seed)
    (H₀ : EddsaDomain Salt Seed G M → F) (hC : G × M → F)
    (log : List (M × EddsaSig G F))
    (hlog : ∀ p ∈ log, p.2 = ⟨H₀ (.inl (a, skSeed, p.1)) • g,
      H₀ (.inl (a, skSeed, p.1)) + hC (p.2.R, p.1) * (sk : F)⟩) (m : M) (sig : EddsaSig G F) :
    ((PMF.pure (decide ((m, sig) ∉ log) &&
        decide ((sk : F) • g ≠ 0 ∧ sig.s • g = sig.R + hC (sig.R, m) • ((sk : F) • g))) :
        PMF Bool) true) ≤
    ((PMF.pure (decide ((sig.R, m) ∉ log.map fun p => (p.2.R, p.1)) ∧
        hC (sig.R, m) = (open scoped Classical in
          if h : ∃ c : F, sig.s • g = sig.R + c • ((sk : F) • g)
          then h.choose else 0)) : PMF Bool) true) := by
  classical
  have hpk : (sk : F) • g ≠ 0 := smul_ne_zero sk.ne_zero hg
  by_cases hw : (m, sig) ∉ log ∧ sig.s • g = sig.R + hC (sig.R, m) • ((sk : F) • g)
  · have hex : ∃ c : F, sig.s • g = sig.R + c • ((sk : F) • g) := ⟨_, hw.2⟩
    have hc : hC (sig.R, m) = hex.choose := sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [sub_smul, sub_eq_zero.mpr (add_left_cancel
        (hw.2.symm.trans hex.choose_spec))])).resolve_right hpk)
    have hnm : (sig.R, m) ∉ log.map fun p => (p.2.R, p.1) := fun hmem => by
      obtain ⟨⟨m', sig'⟩, hpl, heq⟩ := List.mem_map.mp hmem
      obtain ⟨hR, rfl⟩ := Prod.mk.inj heq
      have hp' := hlog (m', sig') hpl
      have hs : sig.s = sig'.s := by
        rw [congrArg EddsaSig.s hp', hR]
        exact sub_eq_zero.mp ((smul_eq_zero.mp (by
          rw [sub_smul, hw.2, hR.symm, congrArg EddsaSig.R hp', add_smul, mul_smul,
            sub_self])).resolve_right hg)
      exact hw.1 (EddsaSig.ext hR.symm hs ▸ hpl)
    rw [PMF.pure_apply, PMF.pure_apply, dite_eq_left hex,
      ite_eq_left (Eq.symm (by simp [hw.1, hpk, hw.2])),
      ite_eq_left (Eq.symm (by simp [hnm, hc]))]
  · have hf : (decide ((m, sig) ∉ log) &&
        decide ((sk : F) • g ≠ 0 ∧ sig.s • g = sig.R + hC (sig.R, m) • ((sk : F) • g))) = false :=
      Bool.eq_false_iff.mpr fun h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hw ⟨h.1, h.2.2⟩
    rw [hf, PMF.pure_apply, ite_eq_right (by decide)]
    exact zero_le

omit [Fintype Salt] [DecidableEq Salt] [Fintype Seed] [DecidableEq Seed]
  [Nonempty Salt] [Nonempty Seed] [Fintype G] [Fintype M] in
/-- Under a `0`-query adversary and `g != 0`, running `eddsaDetForgeLoop true` with resampled
challenge slice `hC` has acceptance probability at most `blindMacLoop` over `G x M`. -/
private theorem prob_detSufLoop_extend_le_blindMacLoop {g : G} (hg : g ≠ 0) (a : Salt) (sk : Fˣ)
    (skSeed : Seed) {B : EddsaOnline Salt Seed G M F State} (hB : ∀ c, (B c).IsQueryBounded 0)
    (H₀ : EddsaDomain Salt Seed G M → F) (hC : G × M → F) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (stM : Option ((State × M) × F)),
      (∀ p ∈ log, p.2 = ⟨H₀ (.inl (a, skSeed, p.1)) • g,
        H₀ (.inl (a, skSeed, p.1)) + hC (p.2.R, p.1) * (sk : F)⟩) →
      Pr[(eddsaDetForgeLoop true g a (sk : F) skSeed B rem log
            (decodeEddsaSt g a sk skSeed H₀ stM)).run
          fun d => pure (Function.extend (fun p : G × M => .inr (a, p.1, (sk : F) • g, p.2))
            hC H₀ d)] ≤
      Pr[(blindMacLoop (eddsaBlindMacStep g a sk skSeed H₀ B) rem
            (log.map fun p => (p.2.R, p.1)) stM).run fun p => pure (hC p)] := by
  classical
  let e : G × M → EddsaDomain Salt Seed G M := fun p => .inr (a, p.1, (sk : F) • g, p.2)
  have he : Function.Injective e := fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa [e] using h
  have hext (R : G) (m : M) :
      Function.extend (fun p : G × M => Sum.inr (a, p.1, (sk : F) • g, p.2))
        hC H₀ (.inr (a, R, (sk : F) • g, m)) = hC (R, m) :=
    he.extend_apply hC H₀ (R, m)
  have hbind (stM : Option ((State × M) × F)) (dK : EddsaQuery G M F State → PMF Bool)
      (bK : (((G × M) × (State × M)) ⊕ ((G × M) × F)) → PMF Bool)
      (h : ∀ r, dK r true ≤ (bK (match r with
        | .sign m s' => .inl ((H₀ (.inl (a, skSeed, m)) • g, m), (s', m))
        | .forge m sig => .inr ((sig.R, m),
            if hc : ∃ c : F, sig.s • g = sig.R + c • ((sk : F) • g) then hc.choose else 0))) true) :
      ((ProbComp.eval ((B ⟨a, (sk : F) • g, decodeEddsaSt g a sk skSeed H₀ stM⟩).run
          fun d => pure (Function.extend e hC H₀ d))).bind dK true).toReal ≤
      ((ProbComp.eval (eddsaBlindMacStep g a sk skSeed H₀ B stM)).bind bK true).toReal := by
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [eddsaBlindMacStep, ProbOracleComp.eval_run_eq_of_isQueryBounded_zero (hB _) _ H₀,
      ProbComp.eval_bind, PMF.bind_bind, PMF.bind_apply, PMF.bind_apply]
    exact tsum_le_tsum fun r => mul_le_mul_of_nonneg_left
      (by cases r <;> simpa [ProbComp.eval_pure, PMF.pure_bind] using h _) zero_le
  intro rem
  induction rem with
  | zero =>
    intro log stM hlog
    rw [eddsaDetForgeLoop, blindMacLoop, ProbOracleComp.run_bind, ProbOracleComp.run_bind,
      ProbComp.eval_bind, ProbComp.eval_bind, ProbOracleComp.run_sample]
    refine hbind stM _ _ fun
      | .sign _ _ => by simp [ProbComp.eval_pure]
      | .forge m sig => by
        simpa only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
          pure_bind, ProbComp.eval_pure, checkEddsaFresh, ↓reduceIte,
          hext sig.R m, decide_eq_true_eq] using
            (by convert forge_pure_le_mac hg a sk skSeed H₀ hC log hlog m sig
                simp only [decide_eq_true_eq])
  | succ rem ih =>
    intro log stM hlog
    rw [eddsaDetForgeLoop, blindMacLoop, ProbOracleComp.run_bind, ProbOracleComp.run_bind,
      ProbComp.eval_bind, ProbComp.eval_bind, ProbOracleComp.run_sample]
    refine hbind stM _ _ fun
      | .forge m sig => by
        simpa only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
          pure_bind, ProbComp.eval_pure, checkEddsaFresh, ↓reduceIte,
          hext sig.R m, decide_eq_true_eq] using
            (by convert forge_pure_le_mac hg a sk skSeed H₀ hC log hlog m sig
                simp only [decide_eq_true_eq])
      | .sign m s' => by
        have hinl : Function.extend (fun p : G × M => Sum.inr (a, p.1, (sk : F) • g, p.2))
            hC H₀ (.inl (a, skSeed, m)) = H₀ (.inl (a, skSeed, m)) :=
          Function.extend_apply' _ _ _ (by simp)
        simpa only [ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind, hinl,
          hext _ m, decodeEddsaSt, List.map_cons] using
          (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
            (ih ((m, ⟨H₀ (.inl (a, skSeed, m)) • g,
              H₀ (.inl (a, skSeed, m)) + hC (H₀ (.inl (a, skSeed, m)) • g, m) * (sk : F)⟩) :: log)
              (some ((s', m), hC (H₀ (.inl (a, skSeed, m)) • g, m)))
              fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hlog p))

/-- Sharp unconditional `(P, 0)`-`BF-ROM` `SUF-CMA` bound for deterministic-nonce salted EdDSA:
`(Game.succProbability (bfromGame O (eddsaSufCmaExp g q) B) : Real) <=
  P_chal / (|Salt| * |F^x|) + 1 / |F|`.

Proof rationale (>100L combined across single-use private helpers: 152L chain, 0 standalone >60L):
Bridges `(m, sig)`-fresh EdDSA verification under a `0`-query adversary directly to
`SaltedSlice.blindMacLoop` over challenge pairs `(R, m)` without duplicating cylinder induction.
- *Route:* average over `(a, sk)` and `skSeed`, apply `SaltFresh.avg_le_of_bad` with
  `card_badChalPairs_le`, and resample unfixed `(a, sk)` challenge slices with
  `BitFixingOracle.toPMF_bind_bind_extend`.
- *Facts:* `prob_detSufLoop_extend_le_blindMacLoop` (using `forge_pure_le_mac` and
  `eval_run_eq_of_isQueryBounded_zero`) and `SaltedSlice.cylinderAcc_blindMacLoop_le`.
- *Tactics:* `PMF.bind_comm`, `sum_uniformOfFintype_toReal_mul_eq_div`, and induction on `rem`. -/
public theorem bfrom_eddsaSufCma_zero_le {P q : ℕ} {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (eddsaSufCmaExp g q) B) : ℝ) ≤
      ((O.fixed.filter fun d => d.isRight = true).card : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card Fˣ : ℝ)) + 1 / (Fintype.card F : ℝ) := by
  classical
  let bad := Finset.univ.filter fun p : Salt × Fˣ =>
    ∃ (R : G) (m : M), Sum.inr (p.1, R, (p.2 : F) • g, m) ∈ O.fixed
  have hfree (a : Salt) (sk : Fˣ) (s : Seed) (hbad : (a, sk) ∉ bad) :
      Pr[evalAgainstOracle O.toPMF (eddsaDetForgeLoop true g a (sk : F) s B q [] none)] ≤
        1 / (Fintype.card F : ℝ) := by
    let e : G × M → EddsaDomain Salt Seed G M := fun p => .inr (a, p.1, (sk : F) • g, p.2)
    have hrew := (O.toPMF_bind_bind_extend (e := e) (fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa [e] using h)
      (fun p hp => hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, p.2, hp⟩))
      fun H => ProbComp.eval
        ((eddsaDetForgeLoop true g a (sk : F) s B q [] none).run fun d => pure (H d))).symm
    rw [evalAgainstOracle, congrArg (fun ν : PMF Bool => (ν true).toReal) hrew,
      Probability.PMF.bind_apply_toReal]
    refine (Finset.sum_le_sum fun H₀ _ => mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
    rw [Probability.PMF.bind_apply_toReal]
    refine (Finset.sum_le_sum fun hC _ => mul_le_mul_of_nonneg_left
      (prob_detSufLoop_extend_le_blindMacLoop hg a sk s hB H₀ hC q [] none (by simp))
      ENNReal.toReal_nonneg).trans ?_
    rw [← Probability.PMF.bind_apply_toReal]
    simpa only [List.map_nil, List.toFinset_nil, Finset.card_empty, pow_zero, div_one, mul_one,
      cylinderAcc_empty, evalAgainstOracle] using
      cylinderAcc_blindMacLoop_le (eddsaBlindMacStep g a sk s H₀ B) q [] none (fun _ => 0)
  have hSeed (p : Salt × Fˣ) (c : ℝ) (hc : ∀ s : Seed,
      Pr[evalAgainstOracle O.toPMF (eddsaDetForgeLoop true g p.1 (p.2 : F) s B q [] none)] ≤ c) :
      (Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed,
        Pr[evalAgainstOracle O.toPMF (eddsaDetForgeLoop true g p.1 (p.2 : F) s B q [] none)] ≤ c :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hc s) (by positivity)).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  have hswap {α : Type} [Fintype α] [Nonempty α]
      (k : α → (EddsaDomain Salt Seed G M → F) → PMF Bool) :
      ((O.toPMF.bind fun H => (PMF.uniformOfFintype α).bind fun x => k x H) true).toReal =
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, ((O.toPMF.bind (k x)) true).toReal := by
    rw [PMF.bind_comm O.toPMF, Probability.PMF.bind_apply_toReal,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, eddsaSufCmaExp]
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  rw [hswap]
  simp_rw [hswap]
  rw [show (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card Fˣ : ℝ)⁻¹ * ∑ sk : Fˣ,
        (Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed,
          ((O.toPMF.bind fun H =>
            ProbComp.eval ((eddsaDetForgeLoop true g a (sk : F) s B q [] none).run
              fun d => pure (H d))) true).toReal =
      (Fintype.card (Salt × Fˣ) : ℝ)⁻¹ * ∑ p : Salt × Fˣ, (Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed,
        Pr[evalAgainstOracle O.toPMF (eddsaDetForgeLoop true g p.1 (p.2 : F) s B q [] none)] by
    simp_rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, mul_assoc,
      Finset.mul_sum]; rfl]
  simpa only [Fintype.card_prod, Nat.cast_mul] using avg_le_of_bad (Salt := Salt × Fˣ) bad
    (by convert card_badChalPairs_le hg O)
    (fun p : Salt × Fˣ => (Fintype.card Seed : ℝ)⁻¹ * ∑ s : Seed,
      Pr[evalAgainstOracle O.toPMF (eddsaDetForgeLoop true g p.1 (p.2 : F) s B q [] none)])
    (ε := 1 / (Fintype.card F : ℝ)) (by positivity)
    (fun p => hSeed p 1 fun _ => Probability.PMF.toReal_apply_le_one _ true)
    (fun p hp => hSeed p _ fun s => hfree p.1 p.2 s hp)

/-- Simplified unconditional `(P, 0)`-`BF-ROM` `SUF-CMA` bound `P / |Salt| + 1 / |F|`. -/
public theorem bfrom_eddsaSufCma_zero_le_simple {P q : ℕ} {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (eddsaSufCmaExp g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ) := by
  have hF : (1 : ℝ) ≤ (Fintype.card Fˣ : ℝ) := by exact_mod_cast Fintype.card_pos (α := Fˣ)
  have hc : ((O.fixed.filter fun d => d.isRight = true).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans O.card_le
  have hfrac : ((O.fixed.filter fun d => d.isRight = true).card : ℝ) /
      ((Fintype.card Salt : ℝ) * (Fintype.card Fˣ : ℝ)) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) :=
    (div_le_div_of_nonneg_right hc (by positivity)).trans <| by
      simpa only [mul_one] using div_le_div_of_nonneg_left (Nat.cast_nonneg P)
        (by positivity) (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _))
  exact (bfrom_eddsaSufCma_zero_le (q := q) hg O B hB).trans (add_le_add hfrac le_rfl)

/-- Message freshness implies `(message, signature)` pair freshness, so `EUF-CMA <= SUF-CMA`. -/
private theorem prob_detEufLoop_le_detSufLoop {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (B : EddsaOnline Salt Seed G M F State) (H : EddsaDomain Salt Seed G M → F) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F)),
      Pr[(eddsaDetForgeLoop false g a sk skSeed B rem log st).run fun d => pure (H d)] ≤
      Pr[(eddsaDetForgeLoop true g a sk skSeed B rem log st).run fun d => pure (H d)] := by
  have hforge (m : M) (sig : EddsaSig G F) (log : List (M × EddsaSig G F)) :
      let pk := sk • g
      let c := H (.inr (a, sig.R, pk, m))
      ((PMF.pure (checkEddsaFresh false log m sig &&
        decide (pk ≠ 0 ∧ sig.s • g = sig.R + c • pk)) : PMF Bool) true) ≤
      ((PMF.pure (checkEddsaFresh true log m sig &&
        decide (pk ≠ 0 ∧ sig.s • g = sig.R + c • pk)) : PMF Bool) true) := by
    simp only [PMF.pure_apply, checkEddsaFresh, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : m ∉ log.map Prod.fst
    · have hp : (m, sig) ∉ log := fun h => hm (List.mem_map.mpr ⟨(m, sig), h, rfl⟩)
      simp [hm, hp]
    · simp only [hm, decide_false, Bool.false_and]
      exact zero_le
  intro rem
  induction rem with
  | zero =>
    intro log st
    unfold eddsaDetForgeLoop
    rw [ProbOracleComp.run_bind, ProbOracleComp.run_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun resp => mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | sign _ _ => exact le_rfl
    | forge m sig => simpa [ProbOracleComp.run_bind, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, pure_bind, ProbComp.eval_pure] using hforge m sig log
  | succ rem ih =>
    intro log st
    unfold eddsaDetForgeLoop
    rw [ProbOracleComp.run_bind, ProbOracleComp.run_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun resp => mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | forge m sig => simpa [ProbOracleComp.run_bind, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, pure_bind, ProbComp.eval_pure] using hforge m sig log
    | sign m st' =>
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind]
      exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp (ih _ _)

/-- `EUF-CMA` success probability is bounded above by `SUF-CMA` success probability under every
`P`-bit-fixing oracle. -/
public theorem bfrom_eddsaEufCma_le_eddsaSufCma {P q : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) :
    (Game.succProbability (bfromGame O (eddsaEufCmaExp g q) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (eddsaSufCmaExp g q) B) : ℝ) := by
  rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame, bfromGame,
    evalAgainstOracle, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Probability.PMF.bind_apply_toReal]
  refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [eddsaEufCmaExp, eddsaSufCmaExp, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.probability_bind]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun sk _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun skSeed _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact prob_detEufLoop_le_detSufLoop g a (sk : F) skSeed B H q [] none

/-- `EUF-CMA` success probability is bounded above by `SUF-CMA` success probability in `AI-ROM`. -/
public theorem airom_eddsaEufCma_le_eddsaSufCma {S q : ℕ} (g : G)
    (A : EddsaAdversary Salt Seed G M F State S) :
    Game.succProbability (eddsaEufCmaGame g q A) ≤
      Game.succProbability (eddsaSufCmaGame g q A) := by
  have hr : (Game.succProbability (eddsaEufCmaGame g q A) : ℝ) ≤
      (Game.succProbability (eddsaSufCmaGame g q A) : ℝ) := by
    simp only [eddsaEufCmaGame, eddsaSufCmaGame, airomGame, Game.coe_succProbability,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simp only [eddsaEufCmaExp, eddsaSufCmaExp, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbComp.probability_bind]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine Finset.sum_le_sum fun sk _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine Finset.sum_le_sum fun skSeed _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact prob_detEufLoop_le_detSufLoop g a (sk : F) skSeed (A.online (A.preprocess H)) H q [] none
  exact_mod_cast hr

/-- Sharp unconditional `(P, 0)`-`BF-ROM` `EUF-CMA` bound for deterministic-nonce salted EdDSA. -/
public theorem bfrom_eddsaEufCma_zero_le {P q : ℕ} {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (eddsaEufCmaExp g q) B) : ℝ) ≤
      ((O.fixed.filter fun d => d.isRight = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Fˣ : ℝ)) + 1 / (Fintype.card F : ℝ) :=
  (bfrom_eddsaEufCma_le_eddsaSufCma g O B).trans (bfrom_eddsaSufCma_zero_le hg O B hB)

/-- Simplified unconditional `(P, 0)`-`BF-ROM` `EUF-CMA` bound `P / |Salt| + 1 / |F|`. -/
public theorem bfrom_eddsaEufCma_zero_le_simple {P q : ℕ} {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (eddsaEufCmaExp g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ) :=
  (bfrom_eddsaEufCma_le_eddsaSufCma g O B).trans (bfrom_eddsaSufCma_zero_le_simple hg O B hB)

end ZeroQuery

end Cslib.Crypto.AIROM.SaltedEdDSA
