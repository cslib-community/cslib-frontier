/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazyBridge
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect

/-!
# Loop-Level Lazy-to-Eager Simulation Coupling for Salted PoP-BLS

Internal helper proving `compileBLSLoopOpt_le_compileSim` (coupling `compileBLSLoopOpt` under
`blsTrackPlant (PMF.pure y)` with `compileSimWithPoP` under `RandomOracle.answer`).
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped ENNReal NNReal Probability

section CompileCoupling

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

private theorem checkPoPsQ_planted_eq [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] [DecidableEq Gₜ]
    (y : G₀) (idx : ℕ) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (a : Salt) (pk₁ : G₁)
    (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀) (pops : G₁ → G₀) :
    ∀ (pks : List G₁) (st0 : BLSPlantState M G₁ G₀) {v st'},
      (v, st') ∈ (ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
        (checkPoPsQ pair g₁ a pk₁ H0 hStar pops pks) st0).support →
      st'.planted = st0.planted
  | [], st0, _, _, hm => by
    simp only [checkPoPsQ, runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact congrArg BLSPlantState.planted hm.2
  | pk :: rest, st0, _, _, hm => by
    simp only [checkPoPsQ, runWith_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨_, st1⟩, hq, hm1⟩ := hm
    obtain ⟨⟨_, st2⟩, hrest, hm2⟩ := hm1
    simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm2
    have hp1 : st1.planted = st0.planted := by
      dsimp only [routePopQ] at hq
      split_ifs at hq
      · simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
        exact congrArg BLSPlantState.planted hq.2
      · simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
        exact congrArg BLSPlantState.planted hq.2
      · simp only [runWith_query] at hq
        cases hc : st0.cache (.inr pk) with
        | none =>
          simp only [blsTrackPlant, hc, PMF.mem_support_map_iff, Prod.mk.injEq] at hq
          obtain ⟨_, _, _, rfl⟩ := hq
          rfl
        | some _ =>
          simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
          exact congrArg BLSPlantState.planted hq.2
    exact (congrArg BLSPlantState.planted hm2.2).trans
      ((checkPoPsQ_planted_eq y idx pair g₁ a pk₁ H0 hStar pops rest st1 hrest).trans hp1)

omit [AddCommGroup G₁] in
private theorem blsTrackPlant_aborted_mono [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    (y : G₀) (idx : ℕ) (p : ProbOracleComp (fun _ : PopQ M G₁ => G₀) (Option M))
    (s2 : BLSPlantState M G₁ G₀) (ha : s2.aborted = true)
    {res s3} (hm : (res, s3) ∈
      (ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx) p s2).support) :
    s3.aborted = true := by
  induction p using OracleComp.induction generalizing s2 with
  | pure _ =>
    simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hm.2 ▸ ha
  | query_bind q cont ih =>
    rcases q with n | x
    · rw [PFunctor.FreeM.bind_eq_bind, show OracleComp.query (Sum.inl n) >>= cont =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= cont by
            rw [ProbOracleComp.sample_unifFin],
        runWith_sample_bind, PMF.mem_support_bind_iff] at hm
      obtain ⟨u, _, hm'⟩ := hm
      exact ih u s2 ha hm'
    · change (res, s3) ∈ (ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
          (ProbOracleComp.query x >>= cont) s2).support at hm
      simp only [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hm
      obtain ⟨⟨u, s2'⟩, hstep, hm'⟩ := hm
      have ha' : s2'.aborted = true := by
        rcases x with ⟨isS, x'⟩ | pk
        · cases isS
          · cases hc : s2.cache (.inl x') with
            | none =>
              by_cases hhit : s2.planted.isNone ∧ s2.roList.length = idx
              · simp only [blsTrackPlant, hc, hhit, and_self, ↓reduceIte, PMF.mem_support_map_iff,
                  Prod.mk.injEq] at hstep
                obtain ⟨_, _, _, rfl⟩ := hstep
                exact ha
              · simp only [blsTrackPlant, hc, hhit, ↓reduceIte, PMF.mem_support_map_iff,
                  Prod.mk.injEq] at hstep
                obtain ⟨_, _, _, rfl⟩ := hstep
                exact ha
            | some _ =>
              simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
              exact hstep.2 ▸ ha
          · cases hc : s2.cache (.inl x') with
            | none =>
              simp only [blsTrackPlant, hc, PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
              obtain ⟨_, _, _, rfl⟩ := hstep
              simp [ha]
            | some _ =>
              simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
              exact hstep.2 ▸ (by simp [ha])
        · cases hc : s2.cache (.inr pk) with
          | none =>
            simp only [blsTrackPlant, hc, PMF.mem_support_map_iff, Prod.mk.injEq] at hstep
            obtain ⟨_, _, _, rfl⟩ := hstep
            exact ha
          | some _ =>
            simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
            exact hstep.2 ▸ ha
      exact ih u s2' ha' hm'

private theorem map_fst_bind_and_true {α σ : Type}
    (μ : PMF α) (ν : α → PMF (Bool × σ)) (pred : α → Bool) :
    ((μ.bind fun p => (ν p).bind fun q => PMF.pure (pred p && q.1, q.2)).map Prod.fst) true =
      ∑' p, μ p * ∑' q, ν p q * (pred p && q.1).toNat := by
  classical
  simp only [PMF.map_apply, PMF.bind_apply]
  calc ∑' a : Bool × σ,
        (@ite ENNReal (true = a.1) (Classical.propDecidable _)
          (∑' p, μ p * ∑' q, ν p q * PMF.pure (pred p && q.1, q.2) a) 0)
      = ∑' a : Bool × σ, ∑' p, μ p * ∑' q, ν p q *
          (@ite ENNReal (true = a.1) (Classical.propDecidable _)
            (PMF.pure (pred p && q.1, q.2) a) 0) :=
        tsum_congr fun a => by by_cases ha : true = a.1 <;> simp [ha]
    _ = ∑' p, ∑' a : Bool × σ, μ p * ∑' q, ν p q *
          (@ite ENNReal (true = a.1) (Classical.propDecidable _)
            (PMF.pure (pred p && q.1, q.2) a) 0) := tsum_comm
    _ = ∑' p, μ p * ∑' q, ν p q * (pred p && q.1).toNat :=
      tsum_congr fun p => by
        rw [ENNReal.tsum_mul_left]
        refine congrArg (_ * ·) ?_
        rw [tsum_comm]
        refine tsum_congr fun q => ?_
        rw [ENNReal.tsum_mul_left]
        refine congrArg (_ * ·) ?_
        cases pred p && q.1
        · simp [PMF.pure_apply]
        · simp only [Bool.toNat_true, Nat.cast_one]
          rw [tsum_eq_single (true, q.2)]
          · simp [PMF.pure_apply]
          · intro i hi
            by_cases hi1 : i.1 = true <;> simp [PMF.pure_apply, hi1, hi]

private theorem checkPoPs_le_sim [Fintype F] [DecidableEq F] [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] [DecidableEq Gₜ]
    {g₀ : G₀} (hg₀ : Function.Bijective fun k : F => k • g₀) {y : G₀} (hy : y ≠ 0)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (a : Salt) (pk₁ : G₁)
    (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F) (idx : ℕ) (pops : G₁ → G₀) :
    ∀ (pks : List G₁), (∀ pk ∈ pks, pk ≠ pk₁) →
      ∀ (s : BLSPlantState M G₁ G₀) (c : RandomOracle.Cache (SimResp F M G₁))
        (sim : SaltedFdhSimState M), simRel g₀ y s c sim →
      ((ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
          (checkPoPsQ pair g₁ a pk₁ H0 (rStar • g₀) pops pks) s).map Prod.fst) true ≤
      ((ProbOracleComp.runWith
          (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)))
          (checkPoPsSim pair g₁ y pops pks) c).map Prod.fst) true
  | [], _, _, _, _, _ => by simp [checkPoPsQ, checkPoPsSim, runWith_pure]
  | pk :: rest, hpks, s, c, sim, hrel => by
    have hne : pk ≠ pk₁ := hpks pk List.mem_cons_self
    have hstepL : ((ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
        (checkPoPsQ pair g₁ a pk₁ H0 (rStar • g₀) pops (pk :: rest)) s).map Prod.fst) true =
        ∑' p : G₀ × BLSPlantState M G₁ G₀,
          blsTrackPlant (PMF.pure y) idx (.inr pk) s p *
            ∑' q : Bool × BLSPlantState M G₁ G₀,
              ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
                (checkPoPsQ pair g₁ a pk₁ H0 (rStar • g₀) pops rest) p.2 q *
                (decide (pair (pops pk) g₁ = pair p.1 pk) && q.1).toNat := by
      simpa only [checkPoPsQ, routePopQ, ne_eq, not_true_eq_false, hne, ↓reduceIte,
        runWith_bind, runWith_query, runWith_pure] using
        map_fst_bind_and_true (blsTrackPlant (PMF.pure y) idx (.inr pk) s)
          (fun p => ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
            (checkPoPsQ pair g₁ a pk₁ H0 (rStar • g₀) pops rest) p.2)
          (fun p => decide (pair (pops pk) g₁ = pair p.1 pk))
    have hstepR : ((ProbOracleComp.runWith
        (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)))
        (checkPoPsSim pair g₁ y pops (pk :: rest)) c).map Prod.fst) true =
        ∑' p : Fˣ × RandomOracle.Cache (SimResp F M G₁),
          RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)) (.inr pk) c p *
            ∑' q : Bool × RandomOracle.Cache (SimResp F M G₁),
              ProbOracleComp.runWith
                (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)))
                (checkPoPsSim pair g₁ y pops rest) p.2 q *
                (decide (pair (pops pk) g₁ = pair ((p.1 : F) • y) pk) && q.1).toNat := by
      simpa only [checkPoPsSim, runWith_bind, runWith_query, runWith_pure] using
        map_fst_bind_and_true
          (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)) (.inr pk) c)
          (fun p => ProbOracleComp.runWith
            (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)))
            (checkPoPsSim pair g₁ y pops rest) p.2)
          (fun p => decide (pair (pops pk) g₁ = pair ((p.1 : F) • y) pk))
    rw [hstepL, hstepR]
    refine simStep_pop_le hg₀ hy idx pk s c sim hrel
      (fun v s' => ∑' q : Bool × BLSPlantState M G₁ G₀,
        ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
          (checkPoPsQ pair g₁ a pk₁ H0 (rStar • g₀) pops rest) s' q *
          (decide (pair (pops pk) g₁ = pair v pk) && q.1).toNat)
      (fun v c' => ∑' q : Bool × RandomOracle.Cache (SimResp F M G₁),
        ProbOracleComp.runWith
          (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)))
          (checkPoPsSim pair g₁ y pops rest) c' q *
          (decide (pair (pops pk) g₁ = pair v pk) && q.1).toNat)
      fun v s' c' hr _ => ?_
    by_cases hv : pair (pops pk) g₁ = pair v pk
    · simp only [hv, decide_true, Bool.true_and, ← map_fst_true_eq_tsum_toNat]
      exact checkPoPs_le_sim hg₀ hy pair g₁ a pk₁ H0 rStar idx pops rest
        (fun p hp => hpks p (List.mem_cons_of_mem pk hp)) s' c' sim hr
    · simp [hv]

private theorem forge_branch_le [Fintype F] [DecidableEq F] [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] [DecidableEq Gₜ]
    {g₀ : G₀} (hg₀ : Function.Bijective fun k : F => k • g₀) {y : G₀} (hy : y ≠ 0)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F) (idx : ℕ) (log : List M)
    (m : M) (signers : List G₁) (sig : SaltedBLSPoPSig Salt G₀) (pops : G₁ → G₀)
    (s1 : BLSPlantState M G₁ G₀) (c1 : RandomOracle.Cache (SimResp F M G₁))
    (sim1 : SaltedFdhSimState M) (hrel1 : simRel g₀ y s1 c1 sim1) :
    ∑' p : Option M × BLSPlantState M G₁ G₀,
        ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
          (ProbOracleComp.query (.inl (false, m)) >>= fun h =>
            if decide (m ∉ log ∧ sig.salt = a ∧ sk • g₁ ∈ signers ∧ signers.Nodup ∧
                signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair h signers.sum) then
              checkPoPsQ pair g₁ a (sk • g₁) H0 (rStar • g₀) pops (signers.erase (sk • g₁)) >>=
                fun ok => pure (if ok then some m else none)
            else pure none) s1 p *
          (match p.1 with
          | none => 0
          | some x => if p.2.planted = some (x, y) ∧ ¬p.2.aborted then 1 else 0) ≤
      ∑' q : Bool × RandomOracle.Cache (SimResp F M G₁),
        ProbOracleComp.runWith
          (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)))
          ((routeSimPop g₀ a (sk • g₁) H0 rStar y idx (a, .inl m)).run sim1 >>= fun (h, sim'') =>
            if decide (m ∉ log ∧ sig.salt = a ∧ sk • g₁ ∈ signers ∧ signers.Nodup ∧
                signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair h signers.sum ∧
                sim''.planted = some m) then
              checkPoPsSim pair g₁ y pops (signers.erase (sk • g₁))
            else pure false) c1 q * (if q.1 then 1 else 0) := by
  simp only [runWith_bind, runWith_query, Probability.PMF.tsum_bind_mul]
  let okR h (s2 : SaltedFdhSimState M) := decide (m ∉ log ∧ sig.salt = a ∧ sk • g₁ ∈ signers ∧
    signers.Nodup ∧ signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair h signers.sum ∧
    s2.planted = some m)
  let fL h s2 := ∑' p : Option M × BLSPlantState M G₁ G₀,
    ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
      (if decide (m ∉ log ∧ sig.salt = a ∧ sk • g₁ ∈ signers ∧ signers.Nodup ∧
          signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair h signers.sum) then
        checkPoPsQ pair g₁ a (sk • g₁) H0 (rStar • g₀) pops (signers.erase (sk • g₁)) >>=
          fun ok => pure (if ok then some m else none)
      else pure none) s2 p *
      match p.1 with
      | none => 0
      | some x => if p.2.planted = some (x, y) ∧ ¬p.2.aborted then 1 else 0
  let fR h c2 s2 := ∑' q : Bool × RandomOracle.Cache (SimResp F M G₁),
    ProbOracleComp.runWith (RandomOracle.answer fun q => PMF.uniformOfFintype (SimResp F M G₁ q))
      (if okR h s2 then checkPoPsSim pair g₁ y pops (signers.erase (sk • g₁))
        else pure false) c2 q * (if q.1 then 1 else 0)
  refine (simStep_ro_le hg₀ idx m s1 c1 sim1 hrel1 fL fR fun h s2 c2 sim2 hrel2 _ => ?_).trans_eq
    ?_
  · dsimp only [fL, fR, okR]
    by_cases hbase : m ∉ log ∧ sig.salt = a ∧ sk • g₁ ∈ signers ∧ signers.Nodup ∧
        signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair h signers.sum
    · by_cases hpl : sim2.planted = some m
      · have hne_all : ∀ pk ∈ signers.erase (sk • g₁), pk ≠ sk • g₁ := fun pk hpk heq =>
          (List.nodup_cons.mp (heq ▸ (List.perm_cons_erase hbase.2.2.1).nodup_iff.mp
            hbase.2.2.2.1)).1 hpk
        have hbase2 := And.intro hbase.1 (And.intro hbase.2.1 (And.intro hbase.2.2.1
          (And.intro hbase.2.2.2.1 (And.intro hbase.2.2.2.2.1 (And.intro hbase.2.2.2.2.2 hpl)))))
        simp only [decide_eq_true hbase, ↓reduceIte, decide_eq_true hbase2,
          runWith_bind, runWith_pure, Probability.PMF.tsum_bind_mul,
          Probability.PMF.tsum_pure_mul]
        have hck := checkPoPs_le_sim hg₀ hy pair g₁ a (sk • g₁) H0 rStar idx pops
          (signers.erase (sk • g₁)) hne_all s2 c2 sim2 hrel2
        rw [map_fst_true_eq_tsum_ite, map_fst_true_eq_tsum_ite] at hck
        refine le_trans (tsum_le_tsum fun q => mul_le_mul_of_nonneg_left (by
            cases q.1
            · simp
            · dsimp only
              by_cases hq : q.2.planted = some (m, y) ∧ q.2.aborted = false <;> simp [hq])
          zero_le) hck
      · simp only [decide_eq_true hbase, ↓reduceIte,
          runWith_bind, runWith_pure, Probability.PMF.tsum_bind_mul, Probability.PMF.tsum_pure_mul]
        have hpl_s2 : s2.planted ≠ some (m, y) := mt (simRel_planted_some_iff hrel2 m).mp hpl
        refine (tsum_eq_zero_iff.mpr fun ⟨ok, st'⟩ => ?_).le.trans zero_le
        by_cases hck : (ok, st') ∈ (ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
            (checkPoPsQ pair g₁ a (sk • g₁) H0 (rStar • g₀) pops (signers.erase (sk • g₁)))
            s2).support
        · have hpe := checkPoPsQ_planted_eq y idx pair g₁ a (sk • g₁) H0 (rStar • g₀) pops _ s2 hck
          cases ok <;> simp [hpe, hpl_s2]
        · exact mul_eq_zero_of_left (by simpa [PMF.mem_support_iff] using hck) _
    · simp [hbase, runWith_pure]
  · simp only [routeSimPop, StateT.run, ne_eq, not_true_eq_false, ↓reduceIte,
      runWith_bind, runWith_query, Probability.PMF.tsum_bind_mul]
    exact tsum_congr fun p => congrArg (_ * ·) (by
      cases sim1.planted <;> (dsimp only; split_ifs <;> simp [runWith_pure, fR, okR]))

private theorem sign_branch_planted_zero [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] [DecidableEq Gₜ]
    {y : G₀} (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F) (idx : ℕ)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) (rem' : ℕ) (log : List M)
    (m : M) (st' : State) (s1 : BLSPlantState M G₁ G₀) (hpl_s1 : s1.planted = some (m, y)) :
    (∑' p : Option M × BLSPlantState M G₁ G₀,
      ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
        (ProbOracleComp.query (Sum.inl (true, m)) >>= fun h =>
          compileBLSLoopOpt pair g₁ k sk a H0 (rStar • g₀) B rem' (m :: log)
            (some (st', sk • h))) s1 p *
        match p.1 with
        | none => 0
        | some x => if p.2.planted = some (x, y) ∧ ¬p.2.aborted then 1 else 0) = 0 := by
  refine tsum_eq_zero_iff.mpr fun p => ?_
  by_cases hp : p ∈ (ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
      (ProbOracleComp.query (.inl (true, m)) >>= fun u =>
        compileBLSLoopOpt pair g₁ k sk a H0 (rStar • g₀) B rem' (m :: log)
          (some (st', sk • u))) s1).support
  · simp only [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hp
    obtain ⟨⟨u, s2⟩, hq, hm⟩ := hp
    have hab2 : s2.aborted = true := by
      cases hc : s1.cache (.inl m) with
      | none =>
        simp only [blsTrackPlant, hc, PMF.mem_support_map_iff, Prod.mk.injEq] at hq
        obtain ⟨_, _, _, rfl⟩ := hq
        simp [hpl_s1]
      | some _ =>
        simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
        rcases hq with ⟨_, rfl⟩
        simp [hpl_s1]
    have ha := blsTrackPlant_aborted_mono y idx _ s2 hab2 hm
    cases p.1 <;> simp [ha]
  · exact mul_eq_zero_of_left
      (by simpa [PMF.mem_support_iff, or_iff_not_imp_left] using hp) _

private theorem sign_branch_le [Fintype F] [DecidableEq F] [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] [DecidableEq Gₜ]
    {g₀ : G₀} (hg₀ : Function.Bijective fun k : F => k • g₀) {y : G₀}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F) (idx : ℕ)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) (rem' : ℕ) (log : List M)
    (m : M) (st' : State) (s1 : BLSPlantState M G₁ G₀)
    (c1 : RandomOracle.Cache (SimResp F M G₁)) (sim1 : SaltedFdhSimState M)
    (hrel1 : simRel g₀ y s1 c1 sim1)
    (ih : ∀ (st : Option (State × G₀)) (s : BLSPlantState M G₁ G₀)
        (c : RandomOracle.Cache (SimResp F M G₁)) (sim : SaltedFdhSimState M),
      simRel g₀ y s c sim →
      (∑' p : Option M × BLSPlantState M G₁ G₀,
        ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
          (compileBLSLoopOpt pair g₁ k sk a H0 (rStar • g₀) B rem' (m :: log) st) s p *
          match p.1 with
          | none => 0
          | some x => if p.2.planted = some (x, y) ∧ ¬p.2.aborted then 1 else 0) ≤
      ((ProbOracleComp.runWith
          (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)))
          (compileSimWithPoP pair g₀ g₁ k sk a H0 rStar y idx B rem' (m :: log) st sim) c).map
          Prod.fst) true) :
    (∑' p : Option M × BLSPlantState M G₁ G₀,
      ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
        (ProbOracleComp.query (Sum.inl (true, m)) >>= fun h =>
          compileBLSLoopOpt pair g₁ k sk a H0 (rStar • g₀) B rem' (m :: log)
            (some (st', sk • h))) s1 p *
        match p.1 with
        | none => 0
        | some x => if p.2.planted = some (x, y) ∧ ¬p.2.aborted then 1 else 0) ≤
    ((ProbOracleComp.runWith
        (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)))
        (if sim1.planted = some m then pure false
         else ProbOracleComp.query (Sum.inl m) >>= fun r =>
           compileSimWithPoP pair g₀ g₁ k sk a H0 rStar y idx B rem' (m :: log)
             (some (st', r • (sk • g₀))) ⟨m :: sim1.seen, sim1.roCount, sim1.planted⟩) c1).map
        Prod.fst) true := by
  by_cases hpl : sim1.planted = some m
  · exact (sign_branch_planted_zero g₀ pair g₁ k sk a H0 rStar idx B rem' log m st' s1
      ((simRel_planted_some_iff hrel1 m).mpr hpl)).le.trans zero_le
  · simp only [hpl, ↓reduceIte, runWith_bind, runWith_query]
    rw [Probability.PMF.tsum_bind_mul, PMF.map_bind, PMF.bind_apply]
    obtain ⟨hro1, hplf1, hply1, hps1, hcs1, hcc1, hcv1, hcp1⟩ := hrel1
    by_cases hm : m ∈ sim1.seen
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hcs1 m).mpr hm)
      obtain ⟨rv, hrv⟩ := Option.isSome_iff_exists.mp ((hcc1 m).mpr hm)
      have hveq : v = rv • g₀ := by
        have h := hcv1 m hm
        rw [hv, hrv] at h
        simpa [hpl] using h
      simp only [blsTrackPlant, hv, RandomOracle.answer, hrv, Probability.PMF.tsum_pure_mul, hveq,
        smul_comm sk rv g₀]
      refine le_trans (tsum_congr fun ⟨o, _⟩ => by cases o <;> simp).le
        (ih (some (st', rv • (sk • g₀)))
          ⟨s1.cache, s1.roList, m :: s1.signed, s1.planted,
            s1.aborted || (s1.planted.map Prod.fst == some m)⟩
          c1 ⟨m :: sim1.seen, sim1.roCount, sim1.planted⟩ ?_)
      exact ⟨hro1, hplf1, hply1, fun x hx => List.mem_cons_of_mem m (hps1 x hx),
        fun x => ⟨fun hx => List.mem_cons_of_mem m ((hcs1 x).mp hx),
          fun hx => (hcs1 x).mpr ((List.mem_cons.mp hx).elim (· ▸ hm) id)⟩,
        fun x => ⟨fun hx => List.mem_cons_of_mem m ((hcc1 x).mp hx),
          fun hx => (hcc1 x).mpr ((List.mem_cons.mp hx).elim (· ▸ hm) id)⟩,
        fun x hx => hcv1 x ((List.mem_cons.mp hx).elim (· ▸ hm) id), hcp1⟩
    · have hcs_none : s1.cache (.inl m) = none :=
        Option.not_isSome_iff_eq_none.mp fun h => hm ((hcs1 m).mp h)
      have hcc_none : c1 (.inl m) = none :=
        Option.not_isSome_iff_eq_none.mp fun h => hm ((hcc1 m).mp h)
      simp only [blsTrackPlant, hcs_none, RandomOracle.answer, hcc_none,
        Probability.PMF.tsum_map_mul]
      rw [← map_smul_eq_uniform hg₀, Probability.PMF.tsum_map_mul]
      refine tsum_le_tsum fun r => mul_le_mul_of_nonneg_left ?_ zero_le
      rw [smul_comm sk r g₀]
      refine le_trans (tsum_congr fun ⟨o, _⟩ => by cases o <;> simp).le
        (ih (some (st', r • (sk • g₀)))
          ⟨Function.update s1.cache (.inl m) (some (r • g₀)), s1.roList,
            m :: s1.signed, s1.planted, s1.aborted || (s1.planted.map Prod.fst == some m)⟩
          (Function.update c1 (.inl m) (some r))
          ⟨m :: sim1.seen, sim1.roCount, sim1.planted⟩ ?_)
      exact simRel_insert_msg ⟨hro1, hplf1, hply1, hps1, hcs1, hcc1, hcv1, hcp1⟩
        m r (r • g₀) s1.roList sim1.roCount s1.planted sim1.planted
          (s1.aborted || (s1.planted.map Prod.fst == some m))
        hro1 hplf1 hply1 (fun _ hx => hx) (fun _ hx => Or.inl hx) (by simp [hpl])
        (fun x hx => List.mem_cons_of_mem m (hps1 x hx))

/-- Coupling inequality between `compileBLSLoopOpt` (under `blsTrackPlant (PMF.pure y)`) and
`compileSimWithPoP` (under `RandomOracle.answer`). -/
public theorem compileBLSLoopOpt_le_compileSim [Fintype F] [DecidableEq F]
    [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] [DecidableEq Gₜ]
    {g₀ : G₀} (hg₀ : Function.Bijective fun k : F => k • g₀) {y : G₀} (hy : y ≠ 0)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (rStar : F) (idx : ℕ)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀))
      (s : BLSPlantState M G₁ G₀) (c : RandomOracle.Cache (SimResp F M G₁))
      (sim : SaltedFdhSimState M), simRel g₀ y s c sim →
      (∑' p : Option M × BLSPlantState M G₁ G₀,
        ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
          (compileBLSLoopOpt pair g₁ k sk a H0 (rStar • g₀) B rem log st) s p *
          match p.1 with
          | none => 0
          | some m => if p.2.planted = some (m, y) ∧ ¬p.2.aborted then 1 else 0) ≤
      ((ProbOracleComp.runWith
          (RandomOracle.answer (fun q => PMF.uniformOfFintype (SimResp F M G₁ q)))
          (compileSimWithPoP pair g₀ g₁ k sk a H0 rStar y idx B rem log st sim) c).map
          Prod.fst) true
  | rem, log, st, s, c, sim, hrel => by
    rw [compileBLSLoopOpt, compileSimWithPoP, runWith_bind, runWith_bind,
      Probability.PMF.tsum_bind_mul, PMF.map_bind, PMF.bind_apply,
      show sk • (rStar • g₀) = rStar • (sk • g₀) from smul_comm sk rStar g₀]
    refine runProgSim_le hg₀ hy a (sk • g₁) H0 rStar idx
      (B ⟨sk • g₁, rStar • (sk • g₀), a, st⟩) s c sim hrel
      (fun resp s1 => ∑' p : Option M × BLSPlantState M G₁ G₀,
        ProbOracleComp.runWith (blsTrackPlant (PMF.pure y) idx)
          (match resp with
          | .forge m signers sig pops =>
            ProbOracleComp.query (.inl (false, m)) >>= fun h =>
              if decide (m ∉ log ∧ sig.salt = a ∧ sk • g₁ ∈ signers ∧ signers.Nodup ∧
                  signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair h signers.sum) then
                checkPoPsQ pair g₁ a (sk • g₁) H0 (rStar • g₀) pops (signers.erase (sk • g₁)) >>=
                  fun ok => pure (if ok then some m else none)
              else pure none
          | .sign m st' => match rem with
            | 0 => pure none
            | rem' + 1 => ProbOracleComp.query (.inl (true, m)) >>= fun h =>
                compileBLSLoopOpt pair g₁ k sk a H0 (rStar • g₀) B rem' (m :: log)
                  (some (st', sk • h))) s1 p *
          match p.1 with
          | none => 0
          | some m => if p.2.planted = some (m, y) ∧ ¬p.2.aborted then 1 else 0)
      (fun resp c1 sim1 => ((ProbOracleComp.runWith
          (RandomOracle.answer fun q => PMF.uniformOfFintype (SimResp F M G₁ q))
          (match resp with
          | .forge m signers sig pops =>
            routeSimPop g₀ a (sk • g₁) H0 rStar y idx (a, .inl m) sim1 >>= fun (h, sim') =>
              if decide (m ∉ log ∧ sig.salt = a ∧ sk • g₁ ∈ signers ∧ signers.Nodup ∧
                  signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair h signers.sum ∧
                  sim'.planted = some m) then
                checkPoPsSim pair g₁ y pops (signers.erase (sk • g₁))
              else pure false
          | .sign m st' => match rem with
            | 0 => pure false
            | rem' + 1 => if sim1.planted = some m then pure false
              else ProbOracleComp.query (.inl m) >>= fun r =>
                compileSimWithPoP pair g₀ g₁ k sk a H0 rStar y idx B rem' (m :: log)
                  (some (st', r • (sk • g₀))) ⟨m :: sim1.seen, sim1.roCount, sim1.planted⟩) c1).map
          Prod.fst) true)
      fun resp s1 c1 sim1 hrel1 _ => ?_
    cases resp with
    | forge m signers sig pops =>
      rw [map_fst_true_eq_tsum_ite]
      exact forge_branch_le hg₀ hy pair g₁ k sk a H0 rStar idx log m signers sig pops
        s1 c1 sim1 hrel1
    | sign m st' =>
      cases rem with
      | zero => simp [runWith_pure]
      | succ rem' =>
        exact sign_branch_le hg₀ pair g₁ k sk a H0 rStar idx B rem' log m st' s1 c1 sim1 hrel1
          fun st'' s' c' sim' hr' =>
            compileBLSLoopOpt_le_compileSim hg₀ hy pair g₁ k sk a H0 rStar idx B rem' (m :: log)
              st'' s' c' sim' hr'

end CompileCoupling

end Cslib.Crypto.AIROM.SaltedBLSPoP
