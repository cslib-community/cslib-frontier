/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.SlicePatch
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional `T = 0` `(P, 0)`-`BF-ROM` Bounds for Salted EdDSA

For any online adversary making `T = 0` random-oracle queries per round and any `q`-signing-query
budget, proves sharp unconditional `(P, 0)`-`BF-ROM` unforgeability bounds for both `EUF-CMA` and
`SUF-CMA` (and for both deterministic-nonce and memoized randomized-nonce variants):

`Pr[bfromGame O (eddsaSufCmaExp g q) B] <= P_chal / (|Salt| * |F^x|) + 1 / |F|`.
In particular this is at most `P / |Salt| + 1 / |F|`.

where `P_chal = (O.fixed.filter fun d => d.isRight = true).card <= P`. At `T = 0`, the adversary
never queries `H_nonce`, so the nonce-seed hitting term `((q + 1) * T) / |Seed|` vanishes
identically.

## Main results

* `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_zero_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_zero_le_simple`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_zero_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_zero_le_simple`.
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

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
    {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P) :
    (open scoped Classical in Finset.univ.filter fun p : Salt × Fˣ =>
      ∃ (R : G) (m : M), Sum.inr (p.1, R, (p.2 : F) • g, m) ∈ O.fixed).card ≤
      (O.fixed.filter fun d => d.isRight = true).card := by
  classical
  let bad := Finset.univ.filter fun p : Salt × Fˣ =>
    ∃ (R : G) (m : M), Sum.inr (p.1, R, (p.2 : F) • g, m) ∈ O.fixed
  let pick : bad → O.fixed.filter (fun d => d.isRight = true) := fun ⟨p, hp⟩ =>
    let hm := (Finset.mem_filter.mp hp).2
    ⟨Sum.inr (p.1, Classical.choose hm, (p.2 : F) • g, Classical.choose (Classical.choose_spec hm)),
      Finset.mem_filter.mpr ⟨Classical.choose_spec (Classical.choose_spec hm), rfl⟩⟩
  refine (Fintype.card_coe _).symm.trans_le ((Fintype.card_le_of_injective pick
    fun ⟨p₁, _⟩ ⟨p₂, _⟩ h => ?_).trans_eq (Fintype.card_coe _))
  have hv := (by simpa [pick] using congrArg Subtype.val h :
    p₁.1 = p₂.1 ∧ _ ∧ (p₁.2 : F) • g = (p₂.2 : F) • g ∧ _)
  have h0 : ((p₁.2 : F) - (p₂.2 : F)) • g = 0 := by rw [sub_smul, hv.2.2.1, sub_self]
  exact Subtype.ext (Prod.ext hv.1 (Units.ext
    (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hg))))

/-- Variant of `eddsaDetForgeLoop` with a fixed nonce function `f : M -> F` (never querying
`H_nonce`). -/
private def fixedNonceSufLoop (g : G) (a : Salt) (sk : F) (f : M → F)
    (B : EddsaOnline Salt Seed G M F State) :
    ℕ → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool
  | rem, log, st => do
    let pk := sk • g
    match ← B ⟨a, pk, st⟩ with
    | .forge m sig =>
      let c ← ProbOracleComp.query (.inr (a, sig.R, pk, m))
      return decide ((m, sig) ∉ log) && decide (pk ≠ 0 ∧ sig.s • g = sig.R + c • pk)
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let R := f m • g
        let c ← ProbOracleComp.query (.inr (a, R, pk, m))
        let sig : EddsaSig G F := ⟨R, f m + c * sk⟩
        fixedNonceSufLoop g a sk f B rem' ((m, sig) :: log) (some (st', sig))

/-- On a fixed oracle whose `H_nonce` values equal `f`, `eddsaDetForgeLoop true` matches
`fixedNonceSufLoop`. -/
private theorem prob_detSufLoop_eq_fixedNonce {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Module F G]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (B : EddsaOnline Salt Seed G M F State) (H : EddsaDomain Salt Seed G M → F) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F)),
      ProbComp.eval ((eddsaDetForgeLoop true g a sk skSeed B rem log st).run fun d => pure (H d)) =
      ProbComp.eval ((fixedNonceSufLoop g a sk (fun m => H (.inl (a, skSeed, m))) B rem log st).run
        fun d => pure (H d))
  | 0, log, st => by
    rw [eddsaDetForgeLoop, fixedNonceSufLoop, ProbOracleComp.run_bind, ProbOracleComp.run_bind,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun resp _ => ?_
    cases resp <;> simp [checkEddsaFresh]
  | rem + 1, log, st => by
    rw [eddsaDetForgeLoop, fixedNonceSufLoop, ProbOracleComp.run_bind, ProbOracleComp.run_bind,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun resp _ => ?_
    cases resp with
    | forge m sig => simp [checkEddsaFresh]
    | sign m st' =>
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind]
      exact prob_detSufLoop_eq_fixedNonce g a sk skSeed B H rem _ _

omit [AddCommGroup G] [Module F G] [Nonempty Salt] [Nonempty Seed] in
/-- Helper: propagate a `cylinderAcc` upper bound past a `0`-query computation `B c`. -/
private theorem cylinderAcc_bind_zero_le {P : ℕ}
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    {p : ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) (EddsaQuery G M F State)}
    (hq : p.IsQueryBounded 0)
    (k : EddsaQuery G M F State → ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool)
    (K : Finset (EddsaDomain Salt Seed G M)) (w : EddsaDomain Salt Seed G M → F) {b : ℝ}
    (hk : ∀ resp, cylinderAcc O.toPMF K w (k resp) ≤ b) :
    cylinderAcc O.toPMF K w (p >>= k) ≤ b := by
  generalize hm : (0 : ℕ) = m at hq
  induction hq with
  | pure resp _ => simpa using hk resp
  | liftBind s cont _ _ ih =>
    cases s with
    | inl n =>
      simp only [Sum.elim_inl, add_zero] at hm
      rw [bind_assoc, cylinderAcc_query_inl]
      have hsum : ∑ v : Fin (n + 1), cylinderAcc O.toPMF K w (cont v >>= k) ≤
          ∑ _v : Fin (n + 1), b :=
        Finset.sum_le_sum fun v _ => ih v hm
      calc ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v, cylinderAcc O.toPMF K w (cont v >>= k)
          ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) * b := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Finset.sum_const, nsmul_eq_mul] using hsum) (by positivity)
        _ = b := by rw [inv_mul_cancel₀ (by positivity), one_mul]
    | inr _ => simp at hm

omit [Nonempty Salt] [Nonempty Seed] in
/-- Helper: bound a single `.forge m sig` step inside `cylinderAcc` under a challenge-free slice. -/
private theorem cylinderAcc_forge_zero_le {P : ℕ} {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (a : Salt) (sk : Fˣ) (f : M → F)
    (hfree : ∀ (R : G) (m : M), Sum.inr (a, R, (sk : F) • g, m) ∉ O.fixed)
    {J : Finset (EddsaDomain Salt Seed G M)} {z : EddsaDomain Salt Seed G M → F}
    {log : List (M × EddsaSig G F)}
    (hJI : Disjoint J O.fixed)
    (hJlog : ∀ d ∈ J, ∃ (R : G) (m : M), d = .inr (a, R, (sk : F) • g, m) ∧
      R = f m • g ∧ (m, ⟨R, f m + z d * (sk : F)⟩) ∈ log)
    (m : M) (sig : EddsaSig G F) :
    cylinderAcc O.toPMF J z
      (ProbOracleComp.query (.inr (a, sig.R, (sk : F) • g, m)) >>= fun c =>
        pure (decide ((m, sig) ∉ log) &&
          decide ((sk : F) • g ≠ 0 ∧ sig.s • g = sig.R + c • ((sk : F) • g)))) ≤
      (1 / (Fintype.card F : ℝ)) * (1 / (Fintype.card F : ℝ) ^ J.card) := by
  classical
  have hpk_ne : (sk : F) • g ≠ 0 := smul_ne_zero sk.ne_zero hg
  let d : EddsaDomain Salt Seed G M := .inr (a, sig.R, (sk : F) • g, m)
  by_cases hdJ : d ∈ J
  · change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr d) >>= fun c =>
        pure (decide ((m, sig) ∉ log) &&
          decide ((sk : F) • g ≠ 0 ∧ sig.s • g = sig.R + c • ((sk : F) • g)))) ≤ _
    rw [cylinderAcc_query_inr_mem O.toPMF z hdJ]
    obtain ⟨R', m', hd_eq, hRfm, hmem⟩ := hJlog d hdJ
    simp only [d, Sum.inr.injEq, Prod.mk.injEq] at hd_eq
    rcases hd_eq with ⟨-, hReq, -, hmeq⟩
    subst hReq hmeq
    have hfalse : (decide ((m, sig) ∉ log) &&
        decide ((sk : F) • g ≠ 0 ∧ sig.s • g = sig.R + z d • ((sk : F) • g))) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h0 : (sig.s - (f m + z d * (sk : F))) • g = 0 := by
        rw [sub_smul, h.2.2, hRfm, add_smul, mul_smul, sub_self]
      have hseq := sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hg)
      exact h.1 ((by
        cases sig
        exact congrArg (EddsaSig.mk _) hseq :
        sig = ⟨sig.R, f m + z d * (sk : F)⟩) ▸ hmem)
    rw [hfalse, cylinderAcc_pure_false]
    positivity
  · have hhit := cylinderAcc_query_inr_hit_le O (n := 0) (z := z) hJI (hfree sig.R m) hdJ
      (fun c : F => sig.s • g = sig.R + c • ((sk : F) • g))
      (fun c₁ c₂ h₁ h₂ => sub_eq_zero.mp ((smul_eq_zero.mp (by
        rw [sub_smul]
        exact sub_eq_zero.mpr (add_left_cancel (h₁.symm.trans h₂)))).resolve_right hpk_ne))
      (fun _ => pure false)
      (fun _ _ => by simp only [cylinderAcc_pure_false, Nat.cast_zero, zero_div, zero_mul, le_rfl])
    refine (?_ : cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr d) >>= fun c =>
      pure (decide ((m, sig) ∉ log) &&
        decide ((sk : F) • g ≠ 0 ∧ sig.s • g = sig.R + c • ((sk : F) • g)))) ≤
      cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr d) >>= fun c =>
        open Classical in if sig.s • g = sig.R + c • ((sk : F) • g)
          then pure true else pure false)).trans (by
      dsimp only [d]
      convert hhit using 1
      · congr 2
        funext c
        split_ifs <;> rfl
      · simp only [Nat.zero_add, Nat.cast_one])
    rw [cylinderAcc_split_coord O.toPMF z hdJ, cylinderAcc_split_coord O.toPMF z hdJ]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hH : sig.s • g = sig.R + c • ((sk : F) • g)
    · by_cases hnm : (m, sig) ∉ log
      · simp only [hH, hnm, hpk_ne, decide_true, ne_eq, not_false_eq_true, and_self,
          Bool.and_self, ↓reduceIte, le_rfl]
      · simp only [hH, hnm, decide_false, Bool.false_and, ↓reduceIte,
          cylinderAcc_pure_false, cylinderAcc_pure_true]
        exact ENNReal.toReal_nonneg
    · simp only [hH, and_false, decide_false, Bool.and_false, ↓reduceIte,
        cylinderAcc_pure_false, le_rfl]

omit [Nonempty Salt] [Nonempty Seed] in
/-- On a challenge-free `(a, sk)` slice and any fixed nonce function `f : M -> F`, a `T = 0`
online adversary wins `fixedNonceSufLoop` with probability at most `1 / |F|`. -/
private theorem cylinderAcc_fixedNonceSufLoop_zero_le {P : ℕ} {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (a : Salt) (sk : Fˣ) (f : M → F)
    (hfree : ∀ (R : G) (m : M), Sum.inr (a, R, (sk : F) • g, m) ∉ O.fixed)
    {B : EddsaOnline Salt Seed G M F State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (J : Finset (EddsaDomain Salt Seed G M)) (z : EddsaDomain Salt Seed G M → F)
      (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F)),
      Disjoint J O.fixed →
      (∀ d ∈ J, ∃ (R : G) (m : M), d = .inr (a, R, (sk : F) • g, m) ∧
        R = f m • g ∧ (m, ⟨R, f m + z d * (sk : F)⟩) ∈ log) →
      cylinderAcc O.toPMF J z (fixedNonceSufLoop g a (sk : F) f B rem log st) ≤
        (1 / (Fintype.card F : ℝ)) * (1 / (Fintype.card F : ℝ) ^ J.card)
  | 0, J, z, log, st, hJI, hJlog => by
    unfold fixedNonceSufLoop
    refine cylinderAcc_bind_zero_le O (hB _) _ J z fun resp => ?_
    cases resp with
    | sign _ _ =>
      simp only [cylinderAcc_pure_false]
      positivity
    | forge m sig => exact cylinderAcc_forge_zero_le hg O a sk f hfree hJI hJlog m sig
  | rem + 1, J, z, log, st, hJI, hJlog => by
    unfold fixedNonceSufLoop
    refine cylinderAcc_bind_zero_le O (hB _) _ J z fun resp => ?_
    cases resp with
    | forge m sig => exact cylinderAcc_forge_zero_le hg O a sk f hfree hJI hJlog m sig
    | sign m st' =>
      let R := f m • g
      let d : EddsaDomain Salt Seed G M := .inr (a, R, (sk : F) • g, m)
      by_cases hdJ : d ∈ J
      · change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr d) >>= fun c => _) ≤ _
        rw [cylinderAcc_query_inr_mem O.toPMF z hdJ]
        refine cylinderAcc_fixedNonceSufLoop_zero_le hg O a sk f hfree hB rem J z _ _ hJI ?_
        intro d' hd'
        obtain ⟨R', m', heq, hRfm, hm'⟩ := hJlog d' hd'
        exact ⟨R', m', heq, hRfm, List.mem_cons_of_mem _ hm'⟩
      · change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr d) >>= fun c => _) ≤ _
        rw [cylinderAcc_split_coord O.toPMF z hdJ]
        have hsum : ∑ c : F, cylinderAcc O.toPMF (insert d J) (Function.update z d c)
            (fixedNonceSufLoop g a (sk : F) f B rem
              ((m, ⟨R, f m + c * (sk : F)⟩) :: log) (some (st', ⟨R, f m + c * (sk : F)⟩))) ≤
          ∑ _c : F, (1 / (Fintype.card F : ℝ)) *
            (1 / (Fintype.card F : ℝ) ^ (J.card + 1)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hJI' : Disjoint (insert d J) O.fixed :=
            Finset.disjoint_insert_left.mpr ⟨hfree R m, hJI⟩
          have hJlog' : ∀ d' ∈ insert d J, ∃ (R' : G) (m' : M),
              d' = .inr (a, R', (sk : F) • g, m') ∧ R' = f m' • g ∧
              (m', ⟨R', f m' + Function.update z d c d' * (sk : F)⟩) ∈
                (m, ⟨R, f m + c * (sk : F)⟩) :: log := by
            intro d' hd'
            rcases Finset.mem_insert.mp hd' with rfl | hdJ'
            · exact ⟨R, m, rfl, rfl, by simp [List.mem_cons]⟩
            · obtain ⟨R', m', heq, hRfm, hm'⟩ := hJlog d' hdJ'
              have hne : d' ≠ d := fun h => hdJ (h ▸ hdJ')
              exact ⟨R', m', heq, hRfm, by simp [hne, List.mem_cons, hm']⟩
          simpa only [Finset.card_insert_of_notMem hdJ] using
            cylinderAcc_fixedNonceSufLoop_zero_le hg O a sk f hfree hB rem (insert d J)
              (Function.update z d c) _ _ hJI' hJlog'
        refine hsum.trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hF : (Fintype.card F : ℝ) ≠ 0 := by positivity
        rw [pow_succ]
        field_simp [hF]

/-- On a `0`-query online adversary, `fixedNonceSufLoop` never reads `H_nonce` coordinates. -/
private theorem fixedNonceSufLoop_eval_indep_inl {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Module F G]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    {g : G} {a : Salt} {sk : F} {B : EddsaOnline Salt Seed G M F State}
    (hB : ∀ c, (B c).IsQueryBounded 0)
    (f : M → F) (hN₁ hN₂ : Salt × Seed × M → F) (hC : Salt × G × G × M → F) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F)),
      ProbComp.eval ((fixedNonceSufLoop g a sk f B rem log st).run
        fun d => pure (Sum.elim hN₁ hC d)) =
      ProbComp.eval ((fixedNonceSufLoop g a sk f B rem log st).run
        fun d => pure (Sum.elim hN₂ hC d))
  | 0, _, _ => by
    unfold fixedNonceSufLoop
    simp only [ProbOracleComp.run_bind, ProbComp.eval_bind,
      ProbOracleComp.eval_run_eq_of_isQueryBounded_zero (hB _)
        (Sum.elim hN₁ hC) (Sum.elim hN₂ hC)]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun r _ => by cases r <;> simp
  | rem + 1, _, _ => by
    unfold fixedNonceSufLoop
    simp only [ProbOracleComp.run_bind, ProbComp.eval_bind,
      ProbOracleComp.eval_run_eq_of_isQueryBounded_zero (hB _)
        (Sum.elim hN₁ hC) (Sum.elim hN₂ hC)]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun r _ => by
      cases r with
      | forge _ _ => simp
      | sign _ _ => simpa [ProbOracleComp.run_query] using
          fixedNonceSufLoop_eval_indep_inl hB f hN₁ hN₂ hC rem _ _

omit [Nonempty Salt] [Nonempty Seed] in
/-- Split a bit-fixing oracle `O` on the `H_chal` / `H_nonce` partition: conditioning on any fixed
`H_nonce` slice preserves the exact distribution of all unfixed `H_chal` coordinates. -/
private theorem prob_detSufLoop_zero_free_le {P q : ℕ} {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (a : Salt) (sk : Fˣ) (skSeed : Seed)
    (hfree : ∀ (R : G) (m : M), Sum.inr (a, R, (sk : F) • g, m) ∉ O.fixed)
    {B : EddsaOnline Salt Seed G M F State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Pr[O.toPMF.bind fun H =>
      ProbComp.eval ((eddsaDetForgeLoop true g a (sk : F) skSeed B q [] none).run
        fun d => pure (H d))] ≤
      1 / (Fintype.card F : ℝ) := by
  classical
  let O_chal : BitFixingOracle (EddsaDomain Salt Seed G M) F P :=
    ⟨O.fixed.filter fun d => d.isRight = true, (Finset.card_filter_le _ _).trans O.card_le, O.vals⟩
  let pN : Salt × Seed × M → PMF F := fun t =>
    if Sum.inl t ∈ O.fixed then PMF.pure (O.vals (.inl t)) else PMF.uniformOfFintype F
  let pC : Salt × G × G × M → PMF F := fun t =>
    if Sum.inr t ∈ O.fixed then PMF.pure (O.vals (.inr t)) else PMF.uniformOfFintype F
  have hsplit (O' : BitFixingOracle (EddsaDomain Salt Seed G M) F P) (qN : Salt × Seed × M → PMF F)
      (h : (fun d => if d ∈ O'.fixed then PMF.pure (O'.vals d) else PMF.uniformOfFintype F) =
        Sum.elim qN pC) : O'.toPMF = (Probability.PMF.pi qN).bind fun hN =>
        (Probability.PMF.pi pC).map fun hC => Sum.elim hN hC := by
    rw [BitFixingOracle.toPMF_eq_pi, h]
    exact pi_sum_eq_bind qN pC
  rw [hsplit O pN (funext fun d => by cases d <;> rfl), PMF.bind_bind]
  simp_rw [PMF.bind_map]
  rw [Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun hN _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  have hfeq : ((Probability.PMF.pi pC).bind fun hC => ProbComp.eval
      ((eddsaDetForgeLoop true g a (sk : F) skSeed B q [] none).run fun d =>
        pure (Sum.elim hN hC d))) =
      O_chal.toPMF.bind fun H => ProbComp.eval ((fixedNonceSufLoop g a (sk : F)
        (fun m => hN (a, skSeed, m)) B q [] none).run fun d => pure (H d)) := by
    rw [hsplit O_chal (fun _ => PMF.uniformOfFintype F) (funext fun d => by
      cases d <;> simp [O_chal, pC]), PMF.bind_bind]
    simp_rw [PMF.bind_map]
    exact (PMF.bind_const (Probability.PMF.pi fun _ : Salt × Seed × M =>
      PMF.uniformOfFintype F) _).symm.trans (Probability.PMF.bind_congr_on_support _ _ _
        fun hN' _ => Probability.PMF.bind_congr_on_support _ _ _ fun hC _ =>
          (prob_detSufLoop_eq_fixedNonce g a (sk : F) skSeed B (Sum.elim hN hC) q [] none).trans
            (fixedNonceSufLoop_eval_indep_inl hB _ hN hN' hC q [] none))
  change ((Probability.PMF.pi pC).bind (fun hC => ProbComp.eval
    ((eddsaDetForgeLoop true g a (sk : F) skSeed B q [] none).run fun d =>
      pure (Sum.elim hN hC d))) true).toReal ≤ _
  rw [hfeq]
  have hcyl := cylinderAcc_fixedNonceSufLoop_zero_le hg O_chal a sk
    (fun m => hN (a, skSeed, m)) (fun R m hm => hfree R m (Finset.mem_filter.mp hm).1) hB q ∅
    (fun _ => 0) [] none (Finset.disjoint_empty_left _) (by simp)
  rw [Finset.card_empty, pow_zero, div_one, mul_one, cylinderAcc_empty] at hcyl
  simpa [evalAgainstOracle, Probability.PMF.bind_apply_toReal] using hcyl

/-- Sharp unconditional `(P, 0)`-`BF-ROM` `SUF-CMA` bound for deterministic-nonce salted EdDSA:
`Pr[bfromGame O (eddsaSufCmaExp g q) B] <= P_chal / (|Salt| * |F^x|) + 1 / |F|`. -/
public theorem bfrom_eddsaSufCma_zero_le {P q : ℕ} {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (eddsaSufCmaExp g q) B) : ℝ) ≤
      ((O.fixed.filter fun d => d.isRight = true).card : ℝ) /
        ((Fintype.card Salt : ℝ) * (Fintype.card Fˣ : ℝ)) + 1 / (Fintype.card F : ℝ) := by
  classical
  let bad := Finset.univ.filter fun p : Salt × Fˣ =>
    ∃ (R : G) (m : M), Sum.inr (p.1, R, (p.2 : F) • g, m) ∈ O.fixed
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, eddsaSufCmaExp]
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  rw [PMF.bind_comm,
    Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
      (PMF.bind_comm _ _ _).trans (Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
        PMF.bind_comm _ _ _),
    Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (show
      (((PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype Seed).bind fun skSeed =>
        O.toPMF.bind fun H => ProbComp.eval ((eddsaDetForgeLoop true g a (sk : F) skSeed B q []
          none).run fun d => pure (H d))) true).toReal ≤
      ∑ sk : Fˣ, ((PMF.uniformOfFintype Fˣ) sk).toReal *
        ((if (a, sk) ∈ bad then (1 : ℝ) else 0) + 1 / (Fintype.card F : ℝ)) from by
    rw [Probability.PMF.bind_apply_toReal]
    exact Finset.sum_le_sum fun sk _ => mul_le_mul_of_nonneg_left (show _ ≤
        (if (a, sk) ∈ bad then (1 : ℝ) else 0) + 1 / (Fintype.card F : ℝ) from by
      by_cases hbad : (a, sk) ∈ bad
      · simp only [hbad, ↓reduceIte]
        linarith [Probability.PMF.toReal_apply_le_one ((PMF.uniformOfFintype Seed).bind fun s =>
          O.toPMF.bind fun H => ProbComp.eval ((eddsaDetForgeLoop true g a (sk : F) s B q []
            none).run fun d => pure (H d))) true, show (0 : ℝ) ≤ 1 / Fintype.card F by positivity]
      · simp only [hbad, ↓reduceIte, zero_add]
        rw [Probability.PMF.bind_apply_toReal]
        exact (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (prob_detSufLoop_zero_free_le (q := q) hg O a sk s
            (fun R m hm => hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, m, hm⟩)) hB)
          ENNReal.toReal_nonneg).trans_eq
          (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (PMF.uniformOfFintype Seed),
            one_mul]))
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans ?_
  calc ∑ a : Salt, ((PMF.uniformOfFintype Salt) a).toReal *
        ∑ sk : Fˣ, ((PMF.uniformOfFintype Fˣ) sk).toReal *
          ((if (a, sk) ∈ bad then (1 : ℝ) else 0) + 1 / (Fintype.card F : ℝ))
      = (bad.card : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Fˣ : ℝ)) +
          1 / (Fintype.card F : ℝ) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ← Finset.mul_sum, ← Fintype.sum_prod_type', mul_ite, mul_one, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        field_simp
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (by convert card_badChalPairs_le hg O)) (by positivity)) le_rfl

/-- Simplified unconditional `(P, 0)`-`BF-ROM` `SUF-CMA` bound `P / |Salt| + 1 / |F|`. -/
public theorem bfrom_eddsaSufCma_zero_le_simple {P q : ℕ} {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (eddsaSufCmaExp g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ) := by
  linarith [bfrom_eddsaSufCma_zero_le (q := q) hg O B hB,
    card_filter_div_prod_le (A := Salt) (B := Fˣ) O Sum.isRight]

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
