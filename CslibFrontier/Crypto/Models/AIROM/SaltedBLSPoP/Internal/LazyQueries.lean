/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazyBridge
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect

/-!
# Query-Support Lemmas for `compileBLSLoopOpt`

Internal helper proving:
* `compileBLSLoopOpt_win_mem_roList`: any winning message `some m` was previously queried as a
  non-signing message hash (`m` in `s'.roList`) and never signed (`m` not in `s'.signed`).
* `queriesSatisfy_compile_no_pkStar`: `compileBLSLoopOpt` never queries `Sum.inr (sk * g1)` when
  `pk1 = sk * g1` is routed through `hStar` and cosigner PoPs are checked on `signers.erase pk1`.
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

section NonSignQueries

variable {F G₀ G₁ Gₜ Salt M State : Type}

private def isNonSignQ : PopQ M G₁ → Bool
  | .inl (true, _) => false
  | _ => true

private theorem blsTrackPlant_signed_eq [AddCommGroup G₀] [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    (dY : PMF G₀) (targetIdx : ℕ) {q : PopQ M G₁} (hq : isNonSignQ q = true)
    {st st' : BLSPlantState M G₁ G₀} {v : G₀}
    (hmem : (v, st') ∈ (blsTrackPlant dY targetIdx q st).support) :
    st'.signed = st.signed := by
  rcases q with ⟨isS, m⟩ | pk
  · cases isS
    · cases hc : st.cache (.inl m) with
      | some _ =>
        simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        exact congrArg BLSPlantState.signed hmem.2
      | none =>
        by_cases hhit : st.planted.isNone ∧ st.roList.length = targetIdx
        · simp only [blsTrackPlant, hc, hhit, and_self, ↓reduceIte, PMF.mem_support_map_iff,
            Prod.mk.injEq] at hmem
          obtain ⟨_, _, _, rfl⟩ := hmem
          rfl
        · simp only [blsTrackPlant, hc, hhit, ↓reduceIte, PMF.mem_support_map_iff,
            Prod.mk.injEq] at hmem
          obtain ⟨_, _, _, rfl⟩ := hmem
          rfl
    · cases hq
  · cases hc : st.cache (.inr pk) with
    | some _ =>
      simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      exact congrArg BLSPlantState.signed hmem.2
    | none =>
      simp only [blsTrackPlant, hc, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
      obtain ⟨_, _, _, rfl⟩ := hmem
      rfl

private theorem runWith_blsTrackPlant_signed_eq [AddCommGroup G₀] [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    (dY : PMF G₀) (targetIdx : ℕ) {α : Type}
    (p : ProbOracleComp (fun _ : PopQ M G₁ => G₀) α)
    (hq : ProbOracleComp.QueriesSatisfy (fun q => isNonSignQ q = true) p)
    (s : BLSPlantState M G₁ G₀) {v : α} {s' : BLSPlantState M G₁ G₀}
    (hmem : (v, s') ∈ (ProbOracleComp.runWith (blsTrackPlant dY targetIdx) p s).support) :
    s'.signed = s.signed := by
  induction p using OracleComp.induction generalizing s with
  | pure _ =>
    simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact congrArg BLSPlantState.signed hmem.2
  | query_bind q cont ih =>
    have hqb := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
    rcases q with n | x
    · rw [PFunctor.FreeM.bind_eq_bind, show OracleComp.query (Sum.inl n) >>= cont =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= cont by
            rw [ProbOracleComp.sample_unifFin],
        runWith_sample_bind, PMF.mem_support_bind_iff] at hmem
      obtain ⟨a, _, hm⟩ := hmem
      exact ih a (hqb.2 a) s hm
    · change (v, s') ∈ (ProbOracleComp.runWith (blsTrackPlant dY targetIdx)
          (ProbOracleComp.query x >>= cont) s).support at hmem
      simp only [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hmem
      obtain ⟨⟨u, s1⟩, hstep, hm⟩ := hmem
      exact (ih u (hqb.2 u) s1 hm).trans (blsTrackPlant_signed_eq dY targetIdx hqb.1 hstep)

private theorem blsTrackPlant_ro_cache_isSome [AddCommGroup G₀] [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    (dY : PMF G₀) (targetIdx : ℕ) (m : M)
    {s1 s2 : BLSPlantState M G₁ G₀} {y : G₀}
    (hq : (y, s2) ∈ (blsTrackPlant dY targetIdx (.inl (false, m)) s1).support) :
    (s2.cache (.inl m)).isSome := by
  cases hc : s1.cache (.inl m) <;> simp only [blsTrackPlant, hc] at hq
  · by_cases hhit : s1.planted.isNone ∧ s1.roList.length = targetIdx
    · simp only [hhit, and_self, ↓reduceIte, PMF.mem_support_map_iff,
        Prod.mk.injEq] at hq
      obtain ⟨_, _, _, rfl⟩ := hq
      simp
    · simp only [hhit, ↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq] at hq
      obtain ⟨_, _, _, rfl⟩ := hq
      simp
  · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
    rcases hq with ⟨_, rfl⟩
    simp [hc]

private theorem blsTrackPlant_sign_signed [AddCommGroup G₀] [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    (dY : PMF G₀) (targetIdx : ℕ) (ms : M)
    {s1 s2 : BLSPlantState M G₁ G₀} {y : G₀}
    (hq : (y, s2) ∈ (blsTrackPlant dY targetIdx (.inl (true, ms)) s1).support) :
    s2.signed = ms :: s1.signed := by
  cases hc : s1.cache (.inl ms) with
  | none =>
    simp only [blsTrackPlant, hc, PMF.mem_support_map_iff, Prod.mk.injEq] at hq
    obtain ⟨_, _, _, rfl⟩ := hq
    rfl
  | some _ =>
    simp only [blsTrackPlant, hc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hq
    rcases hq with ⟨_, rfl⟩
    rfl

private theorem queriesSatisfy_routePopQ [DecidableEq Salt] [DecidableEq G₁]
    {P : PopQ M G₁ → Prop} (hro : ∀ m, P (.inl (false, m)))
    (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀)
    (hpop : ∀ pk, pk ≠ pk₁ → P (.inr pk)) (x : Salt × (M ⊕ G₁)) :
    ProbOracleComp.QueriesSatisfy P (routePopQ a pk₁ H0 hStar x) := by
  rcases x with ⟨a', m | pk⟩
  · dsimp only [routePopQ]
    split_ifs
    · exact OracleComp.QueriesSatisfy.pure _
    · exact OracleComp.QueriesSatisfy.query (hro m)
  · dsimp only [routePopQ]
    split_ifs with h1 h2
    · exact OracleComp.QueriesSatisfy.pure _
    · exact OracleComp.QueriesSatisfy.pure _
    · exact OracleComp.QueriesSatisfy.query (hpop pk h2)

end NonSignQueries

section CompileQueries

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

private theorem queriesSatisfy_checkPoPsQ [DecidableEq Salt] [DecidableEq G₁] [DecidableEq Gₜ]
    {P : PopQ M G₁ → Prop}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (a : Salt) (pk₁ : G₁)
    (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀) (pops : G₁ → G₀) :
    ∀ pks : List G₁, (∀ pk ∈ pks, pk ≠ pk₁ → P (.inr pk)) →
      (∀ pk ∈ pks, pk ≠ pk₁) →
      ProbOracleComp.QueriesSatisfy P (checkPoPsQ pair g₁ a pk₁ H0 hStar pops pks)
  | [], _, _ => OracleComp.QueriesSatisfy.pure true
  | pk :: rest, hpop, hne => by
    have hpk := hne pk List.mem_cons_self
    have hq : ProbOracleComp.QueriesSatisfy P (routePopQ a pk₁ H0 hStar (a, .inr pk)) := by
      dsimp only [routePopQ]
      simp only [ne_eq, not_true_eq_false, hpk, ↓reduceIte]
      exact OracleComp.QueriesSatisfy.query (hpop pk List.mem_cons_self hpk)
    exact OracleComp.QueriesSatisfy.bind hq fun _ =>
      OracleComp.QueriesSatisfy.bind
        (queriesSatisfy_checkPoPsQ pair g₁ a pk₁ H0 hStar pops rest
          (fun x hx => hpop x (List.mem_cons_of_mem pk hx))
          (fun x hx => hne x (List.mem_cons_of_mem pk hx)))
        fun _ => OracleComp.QueriesSatisfy.pure _

/-- Any winning message `some m` emitted by `compileBLSLoopOpt` appears in `roList` and not in
`signed`. -/
public theorem compileBLSLoopOpt_win_mem_roList [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] [DecidableEq Gₜ] [DecidableEq G₀]
    {T : ℕ} (dY : PMF G₀) (targetIdx : ℕ)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)) (s : BLSPlantState M G₁ G₀)
      (_ : PlantInv targetIdx s) (_ : s.signed = log) {m : M} {s' : BLSPlantState M G₁ G₀},
      (some m, s') ∈ (ProbOracleComp.runWith (blsTrackPlant dY targetIdx)
        (compileBLSLoopOpt pair g₁ k sk a H0 hStar B rem log st) s).support →
      m ∈ s'.roList ∧ m ∉ s'.signed
  | rem, log, st, s, hinv, hlog, m, s', hmem => by
    rw [compileBLSLoopOpt, runWith_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨resp, s1⟩, hBmem, hcont⟩ := hmem
    have hs1_eq := runWith_blsTrackPlant_signed_eq dY targetIdx _
      (ProbOracleComp.queriesSatisfy_simulate
        (queriesSatisfy_routePopQ (fun _ => rfl) a (sk • g₁) H0 hStar (fun _ _ => rfl)) _)
      s hBmem
    have hs1_inv := (runWith_blsTrackPlant_inv dY targetIdx _
      (ProbOracleComp.isCostBounded_simulate (isCostBounded_routePopQ isROSigCost
        (fun q => by
          rcases q with ⟨b, _⟩ | _
          · cases b <;> simp [isROSigCost]
          · simp [isROSigCost])
        a (sk • g₁) H0 hStar) (hB _)) s hinv hBmem).1
    cases resp with
    | forge mf signers sig pops =>
      simp only [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hcont
      obtain ⟨⟨y, s2⟩, hq, hcont2⟩ := hcont
      obtain ⟨hs2_inv, _, _, _⟩ :=
        blsTrackPlant_step_inv dY targetIdx (.inl (false, mf)) s1 s2 y hs1_inv hq
      have hs2_signed : s2.signed = log :=
        (blsTrackPlant_signed_eq dY targetIdx rfl hq).trans (hs1_eq.trans hlog)
      have hcache := blsTrackPlant_ro_cache_isSome dY targetIdx mf hq
      split_ifs at hcont2 with hbase
      · simp only [runWith_bind, runWith_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hcont2
        obtain ⟨⟨ok, s3⟩, hck, hres⟩ := hcont2
        cases ok
        · simp at hres
        · simp only [↓reduceIte, Option.some.injEq] at hres
          rcases hres with ⟨rfl, rfl⟩
          rcases of_decide_eq_true hbase with ⟨hmnlog, _, hmem_s, hnodup, _⟩
          have hne_all : ∀ pk ∈ signers.erase (sk • g₁), pk ≠ sk • g₁ := fun pk hpk heq =>
            (List.nodup_cons.mp (heq ▸ (List.perm_cons_erase hmem_s).nodup_iff.mp hnodup)).1 hpk
          have hs3_eq := runWith_blsTrackPlant_signed_eq dY targetIdx _
            (queriesSatisfy_checkPoPsQ pair g₁ a (sk • g₁) H0 hStar pops _
              (fun _ _ _ => rfl) hne_all) s2 hck
          have hmem_ro : m ∈ s2.roList :=
            (hs2_inv.1 m hcache).resolve_right (hs2_signed ▸ hmnlog)
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem_ro
          obtain ⟨_, _, hprefix, _⟩ := runWith_blsTrackPlant_inv dY targetIdx _
            (isCostBounded_checkPoPsQ_ro pair g₁ a (sk • g₁) H0 hStar pops _) s2 hs2_inv hck
          refine ⟨List.mem_of_getElem?
              (hprefix i m (by simp [List.getElem?_eq_getElem hi, hget])), ?_⟩
          rw [hs3_eq, hs2_signed]
          exact hmnlog
      · simp [runWith_pure] at hcont2
    | sign ms st' =>
      cases rem with
      | zero => simp [runWith_pure] at hcont
      | succ rem' =>
        simp only [runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hcont
        obtain ⟨⟨y, s2⟩, hq, hcont2⟩ := hcont
        obtain ⟨hs2_inv, _, _, _⟩ :=
          blsTrackPlant_step_inv dY targetIdx (.inl (true, ms)) s1 s2 y hs1_inv hq
        have hs2_signed : s2.signed = ms :: log :=
          (blsTrackPlant_sign_signed dY targetIdx ms hq).trans (by rw [hs1_eq, hlog])
        exact compileBLSLoopOpt_win_mem_roList dY targetIdx pair g₁ k sk a H0 hStar hB rem'
          (ms :: log) (some (st', sk • y)) s2 hs2_inv hs2_signed hcont2

/-- `compileBLSLoopOpt` never queries `PopQ.inr (sk * g1)`. -/
public theorem queriesSatisfy_compile_no_pkStar [DecidableEq Salt] [DecidableEq M]
    [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (k : ℕ) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)),
      ProbOracleComp.QueriesSatisfy (fun q => q ≠ .inr (sk • g₁))
        (compileBLSLoopOpt pair g₁ k sk a H0 hStar B rem log st)
  | rem, log, st => by
    rw [compileBLSLoopOpt]
    refine OracleComp.QueriesSatisfy.bind
      (ProbOracleComp.queriesSatisfy_simulate
        (queriesSatisfy_routePopQ (fun _ => by simp) a _ H0 _
          (fun _ hpk heq => hpk (Sum.inr.inj heq))) _)
      fun resp => ?_
    cases resp with
    | forge m signers sig pops =>
      refine OracleComp.QueriesSatisfy.bind
        (OracleComp.QueriesSatisfy.query (by simp)) fun _ => ?_
      dsimp only
      split_ifs with hbase
      · rcases of_decide_eq_true hbase with ⟨_, _, hmem_s, hnodup, _⟩
        have hne_all : ∀ pk ∈ signers.erase (sk • g₁), pk ≠ sk • g₁ := fun pk hpk heq =>
          (List.nodup_cons.mp (heq ▸ (List.perm_cons_erase hmem_s).nodup_iff.mp hnodup)).1 hpk
        exact OracleComp.QueriesSatisfy.bind
          (queriesSatisfy_checkPoPsQ pair g₁ a (sk • g₁) H0 hStar pops _
            (fun _ _ hpk heq => hpk (Sum.inr.inj heq)) hne_all)
          fun _ => OracleComp.QueriesSatisfy.pure _
      · exact OracleComp.QueriesSatisfy.pure _
    | sign m st' =>
      cases rem with
      | zero => exact OracleComp.QueriesSatisfy.pure _
      | succ rem' =>
        exact OracleComp.QueriesSatisfy.bind
          (OracleComp.QueriesSatisfy.query (by simp))
          fun _ => queriesSatisfy_compile_no_pkStar pair g₁ k sk a H0 hStar B rem' _ _

omit [AddCommGroup G₁] in
private theorem prob_compile_nz_eq_outer [Fintype G₀] [Nonempty G₀]
    [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀]
    (prog : ProbOracleComp (fun _ : PopQ M G₁ => G₀) (Option M)) :
    let s₀ : BLSPlantState M G₁ G₀ := ⟨fun _ => none, [], [], none, false⟩
    ((ProbOracleComp.runWith (RandomOracle.answer (popDistNZ M G₁ G₀))
      (ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (spec := fun _ : M ⊕ G₁ => G₀) (collapsePopQ q)) prog)
      (fun _ => none)).map (Option.isSome ∘ Prod.fst)) true =
    (ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) 0) prog s₀).toOuterMeasure
      {p | p.1.isSome = true} := by
  intro s₀
  rw [← PMF.map_comp, ← runWith_blsTrackPlant_map_cache 0 prog s₀, PMF.map_comp,
    Function.comp_def, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  rfl

/-- Union bound reducing a winning `compileBLSLoopOpt` run under `popDistNZ` to the sum over
planting indices `idx : Fin ((q + 1) * (T + 1))` where the winning message was planted and not
aborted. -/
public theorem prob_compile_eq_sum_idx_le [Fintype G₀] [Nonempty G₀]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] [DecidableEq Gₜ]
    {k q T : ℕ} (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : F) (a : Salt)
    (H0 : Salt × (M ⊕ G₁) → G₀) (hStar : G₀)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ((ProbOracleComp.runWith (RandomOracle.answer (popDistNZ M G₁ G₀))
        (ProbOracleComp.simulate
          (fun q => ProbOracleComp.query (spec := fun _ : M ⊕ G₁ => G₀) (collapsePopQ q))
          (compileBLSLoopOpt pair g₁ k sk a H0 hStar B q [] none))
        (fun _ => none)).map (Option.isSome ∘ Prod.fst)) true ≤
      ∑ idx : Fin ((q + 1) * (T + 1)),
        ∑' p : Option M × BLSPlantState M G₁ G₀,
          ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) idx.val)
            (compileBLSLoopOpt pair g₁ k sk a H0 hStar B q [] none)
            ⟨fun _ => none, [], [], none, false⟩ p *
            match p.1 with
            | none => 0
            | some m => if p.2.planted.map Prod.fst = some m ∧ ¬p.2.aborted then 1 else 0 := by
  let prog := compileBLSLoopOpt pair g₁ k sk a H0 hStar B q [] none
  let s₀ : BLSPlantState M G₁ G₀ := ⟨fun _ => none, [], [], none, false⟩
  let μ := ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) 0) prog s₀
  have hro := isCostBounded_compile_ro pair g₁ k sk a H0 hStar hB q [] none
  let E (idx : Fin ((q + 1) * (T + 1))) : Set (Option M × BLSPlantState M G₁ G₀) :=
    {p | ∃ m, p.1 = some m ∧ p.2.roList[idx.val]? = some m}
  have hsub : {p | p.1.isSome = true} ∩ μ.support ⊆ ⋃ idx : Fin ((q + 1) * (T + 1)), E idx := by
    rintro ⟨o, s'⟩ ⟨ho, hsupp⟩
    cases o with
    | none => simp at ho
    | some m =>
      obtain ⟨_, hlen, _⟩ := runWith_blsTrackPlant_inv (PMF.uniformOfFintype G₀) 0 prog hro s₀
        (empty_plantInv 0) hsupp
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (compileBLSLoopOpt_win_mem_roList
        (PMF.uniformOfFintype G₀) 0 pair g₁ k sk a H0 hStar hB q [] none s₀
        (empty_plantInv 0) rfl hsupp).1
      exact Set.mem_iUnion.mpr ⟨⟨i, lt_of_lt_of_le hi (by simpa [s₀] using hlen)⟩,
        m, rfl, by simp [List.getElem?_eq_getElem hi, hget]⟩
  rw [prob_compile_nz_eq_outer prog]
  refine ((Probability.PMF.toOuterMeasure_congr_on_support μ
      (t := {p | p.1.isSome = true} ∩ μ.support) fun _ hs => by simp [hs]).trans_le
    ((MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_iUnion_fintype_le _ _))).trans
    (Finset.sum_le_sum fun idx _ => ?_)
  let pred : Option M × (RandomOracle.Cache (fun _ : M ⊕ G₁ => G₀) × List M × List M) → ENNReal :=
    fun (o, _, ro, _) => match o with | none => 0 | some m => if ro[idx.val]? = some m then 1 else 0
  rw [show μ.toOuterMeasure (E idx) =
      ∑' q, (μ.map fun (v, s') => (v, s'.cache, s'.roList, s'.signed)) q * pred q by
    rw [Probability.PMF.tsum_map_mul, PMF.toOuterMeasure_apply]
    exact tsum_congr fun ⟨o, _⟩ => by cases o <;> simp [E, pred, Set.indicator],
    ← runWith_blsTrackPlant_forget idx.val prog s₀, Probability.PMF.tsum_map_mul]
  refine tsum_le_tsum fun ⟨o, st'⟩ => ?_
  by_cases hp : (o, st') ∈ (ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) idx.val)
      prog s₀).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    cases o with
    | none => simp [pred]
    | some m =>
      by_cases hget : st'.roList[idx.val]? = some m
      · obtain ⟨⟨_, _, _, _, hplant, habort⟩, _⟩ :=
          runWith_blsTrackPlant_inv (PMF.uniformOfFintype G₀) idx.val prog hro s₀
            (empty_plantInv idx.val) hp
        obtain ⟨v, hv⟩ := hplant m hget
        have hns := (compileBLSLoopOpt_win_mem_roList (PMF.uniformOfFintype G₀) idx.val
          pair g₁ k sk a H0 hStar hB q [] none s₀ (empty_plantInv idx.val) rfl hp).2
        have hnab : st'.aborted = false := by
          cases ha : st'.aborted with
          | false => rfl
          | true =>
            obtain ⟨_, _, hpl', hm'⟩ := habort ha
            exact absurd hm' ((Prod.mk.inj (Option.some.inj (hv.symm.trans hpl'))).1 ▸ hns)
        simp [pred, hget, hv, hnab]
      · simp [pred, hget]
  · rw [show (ProbOracleComp.runWith (blsTrackPlant (PMF.uniformOfFintype G₀) idx.val)
      prog s₀) (o, st') = 0 by simpa only [PMF.mem_support_iff, not_not] using hp]
    simp only [zero_mul, le_refl]

end CompileQueries

end Cslib.Crypto.AIROM.SaltedBLSPoP
