/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.LazyEngine
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.TwoChan
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Unconditional Tag-Linkability of Salted Traceable Ring Signatures in `BF-ROM` and `AI-ROM`

This module proves unconditional (information-theoretic, zero computational assumption)
tag-linkability for the salted Fujisaki-Suzuki traceable ring signature:

* `bfrom_saltedTrsTagLink_le`: for prime `q`, `n < q`, nonzero generator `g`, and every `T`-query
  online adversary `B`,
  `Pr[bfromGame O (saltedTrsTagLinkExperiment q n g) B] <= P / |Salt| + (T + (n + 1)) / q`,
  valid at all boundaries `P = 0`, `T = 0`, and `|Salt| = 1`.
* `airom_saltedTrsTagLink_le`, `airom_saltedTrsTagLink_le_two`, `airom_saltedTrsTagLink_zero_le`:
  concrete `(S, T)`-`AI-ROM` bounds (with `hP : 1 <= P` and `hslack : 0 < slack`) and the junk-free
  `S = 0` pure-ROM corollary `<= (T + (n + 1)) / q`.
* `negligible_airom_saltedTrsTagLink`: sharp `Filter.Eventually` asymptotic `Negligible` theorem
  requiring only `PolynomiallyBounded n`, `PolynomiallyBounded T`, `Negligible (S / |Salt|)`,
  `Negligible (1 / q)`, and eventually prime `q k`, `n k < q k`, `g k != 0`, and
  `(A k).IsQueryBounded (T k)`.

## Proof outline

Condition on a fresh salt `a` (losing at most `P / |Salt|`) and resample the challenge-oracle
coordinates `(a, inr ch)` via `bind_resample_chal`. Fixing all other coordinates `(H0, f1)` fixes
`H_1(a, tag)` and `H_2(a, tag, m)` identically. By `saltedTrs_unique_chal_of_not_binds`, every
challenge query `ch` whose `(tag, a1)` is unbound admits at most one satisfying scalar `c : ZMod q`.
By `exists_not_binds_of_pairwise_independent`, any `n + 1` verifying pairwise-independent
signatures on an `n`-member ring contain at least one unbound signature whose verification queries
that unique bad scalar. Running the lazy uniform oracle with `memoizeFreshLatch` bounds the
winning probability by `(T + (n + 1)) / q`.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unbound-Challenge Soundness Predicate -/

section TagLinkProof

variable {Salt Issue M G : Type} {q n : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

omit [Fintype Salt] [Nonempty Salt] [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime] in
private theorem isQueryBounded_routeChalSnd (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) (d : SaltedTRSDomain Salt Issue M G n) :
    (routeChalSnd a H₀ f₁ d).IsQueryBounded 1 := by
  rcases d with ⟨a', _ | ch⟩
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · by_cases ha : a' = a
    · simp only [routeChalSnd, ha, ↓reduceIte, map_eq_pure_bind]
      exact ((IsQueryBounded.query ch).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · simp only [routeChalSnd, ha, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

omit [Fintype Salt] [Nonempty Salt] [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime] in
private theorem isQueryBounded_queryFin_base (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) :
    ∀ {m : ℕ} (f : Fin m → SaltedTRSBaseQuery Issue M G n),
      (ProbOracleComp.simulate (routeChalSnd a H₀ f₁)
        (queryFin (R := SaltedTRSOut G q) fun i => (a, .inl (f i)))).IsQueryBounded 0
  | 0, _ => by
    simp only [queryFin, ProbOracleComp.simulate_pure]
    exact OracleComp.IsCostBounded.pure _ 0
  | _ + 1, f => by
    simp only [queryFin, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      routeChalSnd, ProbOracleComp.simulate_pure, pure_bind]
    exact ((isQueryBounded_queryFin_base a H₀ f₁ fun i => f i.succ).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

omit [Fintype Salt] [Nonempty Salt] [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [Fintype G] [Fact q.Prime] in
private theorem isQueryBounded_simulate_tagLink {T : ℕ} (g : G) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    {B : SaltedTRSTagLinkOnline Salt Issue M G q n} (hB : ∀ a, (B a).IsQueryBounded T) :
    (ProbOracleComp.simulate (routeChalSnd a H₀ f₁)
      (saltedTrsTagLinkBody g B a)).IsQueryBounded (T + (n + 1)) := by
  have hroute := isQueryBounded_routeChalSnd a H₀ f₁
  rw [saltedTrsTagLinkBody, ProbOracleComp.simulate_bind]
  refine (IsQueryBounded.simulate hroute (hB a)).bind fun out => ?_
  simp only [saltedTrsTagLinkCheck, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    routeChalSnd, ProbOracleComp.simulate_pure, pure_bind]
  exact ((isQueryBounded_queryFin_base a H₀ f₁ _).bind fun a0s =>
    (IsQueryBounded.simulate hroute (isQueryBounded_queryFin _)).bind fun cs =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

omit [Fintype Salt] [Nonempty Salt] [Fintype Issue] [Fintype M] [Fintype G] in
private theorem tagLink_clean_false {g : G} (hg : g ≠ 0) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSTagLinkOnline Salt Issue M G q n) (res : Bool)
    (c' : List (SaltedTRSChalQuery Issue M G n × ZMod q))
    (hmem : (res, (c', false)) ∈ (ProbOracleComp.runWith
      (memoizeFreshLatch fun (_ : List _) => isUnboundHit g H₀ a)
      (ProbOracleComp.simulate (routeChalSnd a H₀ f₁) (saltedTrsTagLinkBody g B a))
      ([], false)).support) : res = false := by
  let prog := ProbOracleComp.simulate (routeChalSnd a H₀ f₁) (saltedTrsTagLinkBody g B a)
  let bad := fun (_ : List (SaltedTRSChalQuery Issue M G n × ZMod q)) => isUnboundHit g H₀ a
  have hclean := mem_support_memoizeFreshLatch_inv bad
    (fun c => ∀ p ∈ c, isUnboundHit g H₀ a p.1 p.2 = false)
    (fun c k v hc _ hbf p hp => by
      rcases List.mem_cons.mp hp with rfl | hpc <;> [exact hbf; exact hc p hpc])
    prog [] false (fun _ p hp => absurd hp List.not_mem_nil) hmem
  have hdrop : (res, c') ∈ (ProbOracleComp.runWith
      (memoize fun _ => PMF.uniformOfFintype (ZMod q)) prog []).support := by
    rw [← runWith_memoizeFreshLatch_map_drop bad prog [] false, PMF.mem_support_map_iff]
    exact ⟨(res, (c', false)), hmem, rfl⟩
  cases res with
  | false => rfl
  | true =>
    exfalso
    simp only [prog, saltedTrsTagLinkBody, ProbOracleComp.simulate_bind, saltedTrsTagLinkCheck,
      ProbOracleComp.simulate_query, routeChalSnd, ProbOracleComp.simulate_pure, pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff] at hdrop
    obtain ⟨⟨out, c₁⟩, -, hrest⟩ := hdrop
    obtain ⟨⟨a0s, c₁'⟩, ha0s, hrest2⟩ := hrest
    rw [run_queryFin_base_eq, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha0s
    obtain ⟨rfl, rfl⟩ := ha0s
    obtain ⟨⟨cs, c₂⟩, hcs, hchk⟩ := hrest2
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hchk
    obtain ⟨hchk, rfl⟩ := hchk
    have hchk' := hchk.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk'
    obtain ⟨k, hnb⟩ := exists_not_binds_of_pairwise_independent hg (trsTagBase H₀ a out.tag) out.tag
      (fun k => trsMsgBase H₀ a out.tag (out.msgs k)) out.sigs hchk'.2
    obtain ⟨_, _, hlu_eq, _⟩ :=
      List.lookup_eq_some_iff.mp (run_queryFin_chal_support a H₀ f₁ _ c₁' hcs k)
    have hf := hclean _ (hlu_eq ▸ List.mem_append_right _ List.mem_cons_self)
    have ht : isUnboundHit g H₀ a ⟨out.tag, out.msgs k, (out.sigs k).a1,
        trsCommitG g out.tag (out.sigs k),
        trsCommitH (trsTagBase H₀ a out.tag) (trsMsgBase H₀ a out.tag (out.msgs k)) (out.sigs k)⟩
        (cs k).2 = true := by
      simp only [isUnboundHit, decide_eq_true_eq]
      exact ⟨hnb, (out.sigs k).chal, (out.sigs k).resp, (hchk'.1 k).symm, rfl, rfl⟩
    exact Bool.noConfusion (ht.symm.trans hf)

omit [Fintype Salt] [Nonempty Salt] in
private theorem tagLink_fresh_le {g : G} (hg : g ≠ 0) (a : Salt)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) {T : ℕ}
    {B : SaltedTRSTagLinkOnline Salt Issue M G q n} (hB : ∀ a, (B a).IsQueryBounded T) :
    Pr[(uniformOracle (SaltedTRSChalQuery Issue M G n) (ZMod q)).bind fun f₂ =>
      ProbComp.eval ((saltedTrsTagLinkBody g B a).run fun d => pure (plantChal a H₀ f₁ f₂ d))] ≤
      ((T + (n + 1) : ℕ) : ℝ) / (q : ℝ) := by
  let prog := ProbOracleComp.simulate (routeChalSnd a H₀ f₁) (saltedTrsTagLinkBody g B a)
  have hrew : ∀ f₂, ProbComp.eval ((saltedTrsTagLinkBody g B a).run
      fun d => pure (plantChal a H₀ f₁ f₂ d)) = ProbComp.eval (prog.run fun ch => pure (f₂ ch)) :=
    fun f₂ => congrArg ProbComp.eval (run_simulate_routeChalSnd a H₀ f₁ f₂ _).symm
  simp_rw [hrew]
  rw [bind_uniform_eq_memoize prog]
  change (Game.succProbability _ : ℝ) ≤ _
  refine (prob_memoize_le_of_latch_flag (fun (_ : List _) => isUnboundHit g H₀ a) (fun r _ => r)
    prog (tagLink_clean_false hg a H₀ f₁ B)).trans ?_
  refine (prob_memoizeFreshLatch_le _ (δ := fun _ => 1 / (q : ℝ)) (fun _ => by positivity)
    (fun _ ch => prob_isUnboundHit_le g H₀ a ch) prog
    (isQueryBounded_simulate_tagLink g a H₀ f₁ hB)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]

/-! ### Public `BF-ROM`, `AI-ROM`, and Asymptotic Tag-Linkability Theorems -/

/-- **Unconditional `(P, T)`-`BF-ROM` tag-linkability.** Every `T`-query online adversary breaks
tag-linkability with probability at most `P / |Salt| + (T + (n + 1)) / q`, with no computational
assumption. -/
public theorem bfrom_saltedTrsTagLink_le {P T : ℕ} {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSTagLinkOnline Salt Issue M G q n) (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedTrsTagLinkExperiment q n g) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + (n + 1) : ℕ) : ℝ) / (q : ℝ) := by
  rw [Game.coe_succProbability, bfromGame, saltedTrsTagLinkExperiment]
  refine bfrom_trs_search_le O _ (by positivity) fun a ha => ?_
  rw [evalAgainstOracle, bind_resample_chal O ha, Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le _ _ _ fun H₀ => ?_
  rw [Probability.PMF.bind_apply_toReal]
  exact Probability.PMF.sum_mul_le _ _ _ fun f₁ => tagLink_fresh_le hg a H₀ f₁ hB

/-- **Unconditional `(S, T)`-`AI-ROM` tag-linkability** (multiplicative search form, `1 <= P`,
`0 < slack`). -/
public theorem airom_saltedTrsTagLink_le {S T P : ℕ} {g : G} (hg : g ≠ 0)
    (A : SaltedTRSTagLinkAdversary Salt Issue M G q n S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedTrsTagLinkGame q n g A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + (2 * n + 3) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + (n + 1) : ℕ) : ℝ) / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedTrsTagLinkExperiment q n g)
    (fun _ hB => isQueryBounded_saltedTrsTagLinkExperiment g hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedTrsTagLink_le hg O (A.online σ) (hA.online_bounded σ)

/-- **Unconditional `(S, T)`-`AI-ROM` tag-linkability** (factor-2 specialization when
`(S + slack) * (T + (2 * n + 3)) <= P`). -/
public theorem airom_saltedTrsTagLink_le_two {S T P : ℕ} {g : G} (hg : g ≠ 0)
    (A : SaltedTRSTagLinkAdversary Salt Issue M G q n S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + (2 * n + 3) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedTrsTagLinkGame q n g A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + (n + 1) : ℕ) : ℝ) / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedTrsTagLinkExperiment q n g)
    (fun _ hB => isQueryBounded_saltedTrsTagLinkExperiment g hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedTrsTagLink_le hg O (A.online σ) (hA.online_bounded σ)

/-- **Pure-ROM (`S = 0`) tag-linkability corollary.** Junk-free bound without `P` or `slack`. -/
public theorem airom_saltedTrsTagLink_zero_le {T : ℕ} {g : G} (hg : g ≠ 0)
    (A : SaltedTRSTagLinkAdversary Salt Issue M G q n 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedTrsTagLinkGame q n g A) : ℝ) ≤
      ((T + (n + 1) : ℕ) : ℝ) / (q : ℝ) := by
  let v₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q := fun _ => (0, 0)
  rw [saltedTrsTagLinkGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedTrsTagLink_le (P := 0) hg ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0)
      (hA.online_bounded Fin.elim0)

end TagLinkProof

/-- **Asymptotic unconditional `AI-ROM` tag-linkability.** Uses no computational assumption;
requires only `PolynomiallyBounded n`, `PolynomiallyBounded T`, `Negligible (S / |Salt|)`,
`Negligible (1 / q)`, and eventually `g k != 0` and `(A k).IsQueryBounded (T k)`. -/
public theorem negligible_airom_saltedTrsTagLink
    {Salt Issue M G : ℕ → Type} {q n S T : ℕ → ℕ}
    [∀ k, Fintype (Salt k)] [∀ k, Nonempty (Salt k)] [∀ k, DecidableEq (Salt k)]
    [∀ k, Fintype (Issue k)] [∀ k, DecidableEq (Issue k)]
    [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    [∀ k, AddCommGroup (G k)] [∀ k, Fintype (G k)] [∀ k, DecidableEq (G k)]
    [∀ k, Module (ZMod (q k)) (G k)] [∀ k, Fact (q k).Prime]
    (g : ∀ k, G k) (hg : ∀ᶠ k in Filter.atTop, g k ≠ 0)
    (hn : PolynomiallyBounded n) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun k => (S k : ℝ≥0) / (Fintype.card (Salt k) : ℝ≥0))
    (hq : Negligible fun k => (1 : ℝ≥0) / (q k : ℝ≥0))
    (A : ∀ k, SaltedTRSTagLinkAdversary (Salt k) (Issue k) (M k) (G k) (q k) (n k) (S k))
    (hA : ∀ᶠ k in Filter.atTop, (A k).IsQueryBounded (T k)) :
    Negligible fun k => Game.succProbability (saltedTrsTagLinkGame (q k) (n k) (g k) (A k)) := by
  let rest : ℕ → ℝ≥0 := fun k => ((T k + (n k + 1) : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / (q k : ℝ≥0))
  have hrest : Negligible rest := by negligible
  refine negligible_trs_search (S := S) (T_exp := fun k => T k + (2 * n k + 3))
    (saltCard := fun k => Fintype.card (Salt k)) (by fun_prop) hSalt hrest ?_ ?_
  · filter_upwards [hg, hA] with k hgk hAk hS0
    have h0 : ∀ {s : ℕ} (hs : s = 0)
        (Ak : SaltedTRSTagLinkAdversary (Salt k) (Issue k) (M k) (G k) (q k) (n k) s),
        Ak.IsQueryBounded (T k) →
        (Game.succProbability (saltedTrsTagLinkGame (q k) (n k) (g k) Ak) : ℝ) ≤ (rest k : ℝ) := by
      rintro _ rfl Ak hAk'
      simpa only [rest, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast,
        mul_one_div] using airom_saltedTrsTagLink_zero_le hgk Ak hAk'
    exact h0 hS0 (A k) hAk
  · filter_upwards [hg, hA] with k hgk hAk _
    have h := airom_saltedTrsTagLink_le_two (P := trsSearchBudget (S k) (T k + (2 * n k + 3)) k)
      hgk (A k) hAk (slack := ((k + 1 : ℕ) : ℝ)) (by positivity)
      (by simp [trsSearchBudget])
    simpa only [rest, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast,
      mul_one_div] using h

/-! ### Probabilistic Tracing Correctness under a Uniform Random Oracle -/

section ProbTrace

variable {Salt Issue M G : Type} {q n : ℕ}
  [Fintype Salt] [DecidableEq Salt] [Fintype Issue] [DecidableEq Issue]
  [Fintype M] [DecidableEq M] [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Module (ZMod q) G] [Fact q.Prime]

omit [Module (ZMod q) G] in
private theorem prob_uniformOracle_pair_fst_eq {x₁ x₂ : SaltedTRSDomain Salt Issue M G n}
    (hx : x₁ ≠ x₂) (target : G → G) :
    Pr[uniformOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q),
      {H | (H x₂).1 = target (H x₁).1}] = 1 / (Fintype.card G : ℝ) := by
  have hev : {H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q |
      (H x₂).1 = target (H x₁).1} =
      (fun H => ({x₁, x₂} : Finset _).restrict H) ⁻¹'
        {r | (r ⟨x₂, by simp⟩).1 = target (r ⟨x₁, by simp⟩).1} := rfl
  let F : Finset (({x₁, x₂} : Finset _) → SaltedTRSOut G q) :=
    {r | r ∈ {r | (r ⟨x₂, by simp⟩).1 = target (r ⟨x₁, by simp⟩).1}}
  let e : F ≃ G × ZMod q × ZMod q :=
    { toFun := fun r =>
        ((r.val ⟨x₁, by simp⟩).1, (r.val ⟨x₁, by simp⟩).2, (r.val ⟨x₂, by simp⟩).2)
      invFun := fun ⟨h, s₁, s₂⟩ =>
        ⟨fun k => if k.val = x₁ then (h, s₁) else (target h, s₂), by simp [F, hx.symm]⟩
      left_inv := fun ⟨r, hr⟩ => by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr
        refine Subtype.ext (funext fun ⟨k, hk⟩ => ?_)
        rcases Finset.mem_insert.mp hk with rfl | h2
        · simp
        · rcases Finset.mem_singleton.mp h2 with rfl
          exact Prod.ext (by simp [hx.symm, hr]) (by simp [hx.symm])
      right_inv := fun ⟨_, _, _⟩ => by simp [hx.symm] }
  have hcard : F.card = Fintype.card G * q ^ 2 := by
    rw [← Fintype.card_coe, Fintype.card_congr e]
    simp [ZMod.card, sq]
  rw [uniformOracle, hev, ← PMF.toOuterMeasure_map_apply,
    Probability.PMF.uniformOfFintype_pi_map_restrict,
    Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun,
    Fintype.card_coe, Finset.card_pair hx, Fintype.card_prod, ZMod.card,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  change (F.card : ℝ) * (((Fintype.card G * q) ^ 2 : ℕ) : ℝ)⁻¹ = 1 / (Fintype.card G : ℝ)
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  rw [hcard]
  push_cast
  field_simp [hq]

/-- Under a uniform random oracle, two honest signatures by the same signer on distinct messages
`m_1 != m_2` fail to trace as `accused (tag.ring pi)` with probability at most `1 / |G|`. -/
public theorem prob_saltedTrsTrace_sign_diff_msg_ne_accused_le (hnq : n < q) (g : G) (a : Salt)
    (tag : SaltedTRSTag Issue G n) {m₁ m₂ : M} (hm : m₁ ≠ m₂) (π : Fin n) (sk : ZMod q)
    (c₁ c₂ : SaltedTRSSignCoins q n) :
    Pr[uniformOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q),
      {H | saltedTrsTrace H a tag m₁ (saltedTrsSign g H a tag m₁ π sk c₁)
        m₂ (saltedTrsSign g H a tag m₂ π sk c₂) ≠ .accused (tag.ring π)}] ≤
      1 / (Fintype.card G : ℝ) := by
  let x₁ : SaltedTRSDomain Salt Issue M G n := (a, .inl (.inr (tag, m₁)))
  let x₂ : SaltedTRSDomain Salt Issue M G n := (a, .inl (.inr (tag, m₂)))
  have hx : x₁ ≠ x₂ := fun h => hm (by dsimp [x₁, x₂] at h; cases h; rfl)
  have hsub : {H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q |
      saltedTrsTrace H a tag m₁ (saltedTrsSign g H a tag m₁ π sk c₁)
        m₂ (saltedTrsSign g H a tag m₂ π sk c₂) ≠ .accused (tag.ring π)} ⊆
      {H | (H x₂).1 = id (H x₁).1} := fun H hH => by
    by_contra hne
    exact hH (saltedTrsTrace_sign_sign_diff_msg hnq g H a tag m₁ m₂ π sk c₁ c₂ (Ne.symm hne))
  let μ := uniformOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q)
  have hnt : μ.toOuterMeasure {H | (H x₂).1 = id (H x₁).1} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq μ.tsum_coe)
  exact (ENNReal.toReal_mono hnt (μ.toOuterMeasure.mono hsub)).trans_eq
    (prob_uniformOracle_pair_fst_eq hx id)

/-- Under a uniform random oracle, two honest signatures by distinct signers on the same message
fail to trace as `independent` with probability at most `1 / |G|`. -/
public theorem prob_saltedTrsTrace_sign_diff_signer_same_msg_ne_indep_le (hnq : n < q) (g : G)
    (a : Salt) (tag : SaltedTRSTag Issue G n) (m : M) {π₁ π₂ : Fin n} (hπ : π₁ ≠ π₂)
    (sk₁ sk₂ : ZMod q) (c₁ c₂ : SaltedTRSSignCoins q n) :
    Pr[uniformOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q),
      {H | saltedTrsTrace H a tag m (saltedTrsSign g H a tag m π₁ sk₁ c₁)
        m (saltedTrsSign g H a tag m π₂ sk₂ c₂) ≠ .independent}] ≤
      1 / (Fintype.card G : ℝ) := by
  let x₁ : SaltedTRSDomain Salt Issue M G n := (a, .inl (.inl tag))
  let x₂ : SaltedTRSDomain Salt Issue M G n := (a, .inl (.inr (tag, m)))
  let d : ZMod q := trsPoint q π₂ - trsPoint q π₁
  have hd : d ≠ 0 := sub_ne_zero.mpr fun h => hπ (trsPoint_injective hnq h.symm)
  let target (h : G) : G := d⁻¹ • (trsPoint q π₂ • (sk₁ • h) - trsPoint q π₁ • (sk₂ • h))
  have hsub : {H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q |
      saltedTrsTrace H a tag m (saltedTrsSign g H a tag m π₁ sk₁ c₁)
        m (saltedTrsSign g H a tag m π₂ sk₂ c₂) ≠ .independent} ⊆
      {H | (H x₂).1 = target (H x₁).1} := fun H hH => by
    by_contra hne
    refine hH (saltedTrsTrace_sign_sign_diff_signer_same_msg hnq g H a tag m sk₁ sk₂ c₁ c₂ ?_)
    intro heq
    exact hne (by
      change trsMsgBase H a tag m =
        d⁻¹ • (trsPoint q π₂ • sk₁ • trsTagBase H a tag - trsPoint q π₁ • sk₂ • trsTagBase H a tag)
      rw [← heq]
      exact (inv_smul_smul₀ hd _).symm)
  let μ := uniformOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q)
  have hnt : μ.toOuterMeasure {H | (H x₂).1 = target (H x₁).1} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq μ.tsum_coe)
  exact (ENNReal.toReal_mono hnt (μ.toOuterMeasure.mono hsub)).trans_eq
    (prob_uniformOracle_pair_fst_eq (fun h => by dsimp [x₁, x₂] at h; cases h) target)

end ProbTrace

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
