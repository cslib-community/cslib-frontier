/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Uniform -- shake: keep

/-!
# Internal Aggregate-to-FDH Adapter and Slice Decomposition

Internal proof scaffolding for `CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Reduction`
(not re-exported by the public umbrella `SaltedAggregateSig.lean`). Provides:

* The BLS keyed permutation `blsPerm` and pairing/homomorphism identities.
* Good-salt slice decomposition (`aggAssemble`, `toPMF_bind_aggAssemble`).
* The query-preserving aggregate-to-FDH adapter (`AggFdhState`, `aggRoHandler`, `aggStepToFdh`,
  `aggToFdh`, `isQueryBounded_aggToFdh`) and real-execution loop equivalence
  (`eval_aggLoop_eq_fdh`).
-/

namespace Cslib.Crypto.AIROM.SaltedAggregateSig

open Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH

/-! ### BLS Keyed Permutation, Pairing Helpers, and Slice Decomposition -/

section Helpers

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Keyed scalar-multiplication bijection on `G0` for nonzero secret key `sk : F*`. -/
@[expose] public def blsPerm (sk : Fˣ) : G₀ ≃ G₀ where
  toFun σ := (sk : F)⁻¹ • σ
  invFun h := (sk : F) • h
  left_inv σ := by
    simp [← mul_smul]
  right_inv h := by
    simp [← mul_smul]

private theorem blsPerm_symm_apply (sk : Fˣ) (h : G₀) : (blsPerm sk).symm h = (sk : F) • h := rfl

/-- Characterization of `blsPerm sk s = h` as `s = sk * h`. -/
public theorem blsPerm_eq_iff (sk : Fˣ) (σ h : G₀) :
    σ = (sk : F) • h ↔ blsPerm sk σ = h :=
  ⟨fun heq => by
      rw [blsPerm, Equiv.coe_fn_mk, heq, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul],
    fun heq => by
      rw [← heq, blsPerm, Equiv.coe_fn_mk, ← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul]⟩

/-- `psi (k * g1) = k * g0` from `pair (psi pk) g1 = pair g0 pk` and injectivity of `pair . g1`. -/
public theorem psi_smul_g₁ {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    {ψ : G₁ →ₗ[F] G₀} (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk) (k : F) :
    ψ (k • g₁) = k • g₀ := by
  apply hpair
  dsimp only
  rw [hψ (k • g₁), map_smul, LinearMap.map_smul₂]

/-- Assemble the aggregate random oracle from off-salt `H0`, non-challenge scalar table `rOther`,
and challenge-key oracle `hHon`. -/
@[expose] public def aggAssemble [DecidableEq Salt] [DecidableEq G₁] (g₀ : G₀) (pk₁ : G₁)
    (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    (hHon : Unit × M → G₀) : Salt × SaltedAggEntry G₁ M → G₀ :=
  fun (a', e) =>
    if a' ≠ a then H0 (a', e)
    else if e.pk = pk₁ then hHon ((), e.msg)
    else rOther e • g₀

omit [AddCommGroup G₁] [Module F G₁] in
private theorem extend_extend_eq_aggAssemble [DecidableEq Salt] [DecidableEq G₁]
    (g₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (rOther : SaltedAggEntry G₁ M → F) (hHon : Unit × M → G₀) :
    Function.extend (fun e : SaltedAggEntry G₁ M => (a, e))
      (Function.extend (fun p : Unit × M => (⟨pk₁, p.2⟩ : SaltedAggEntry G₁ M))
        hHon (fun e => rOther e • g₀)) H0 =
      aggAssemble g₀ pk₁ a H0 rOther hHon := by
  funext ⟨a', e⟩
  by_cases ha : a' = a
  · subst ha
    have hinj1 : Function.Injective (fun e : SaltedAggEntry G₁ M => (a', e)) :=
      fun _ _ h => by simpa using h
    rw [hinj1.extend_apply]
    simp only [aggAssemble, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases hpk : e.pk = pk₁
    · have hinj2 : Function.Injective (fun p : Unit × M => (⟨pk₁, p.2⟩ : SaltedAggEntry G₁ M)) :=
        fun ⟨(), _⟩ ⟨(), _⟩ h => congrArg (Prod.mk ()) (congrArg SaltedAggEntry.msg h)
      have he : e = ⟨pk₁, e.msg⟩ := by
        cases e
        cases hpk
        rfl
      rw [ite_eq_left hpk]
      conv_lhs => rw [he]
      exact hinj2.extend_apply hHon (fun e => rOther e • g₀) ((), e.msg)
    · have hnot : ¬ ∃ p : Unit × M, (⟨pk₁, p.2⟩ : SaltedAggEntry G₁ M) = e := by
        rintro ⟨_, hp⟩
        exact hpk (congrArg SaltedAggEntry.pk hp).symm
      rw [ite_eq_right hpk, Function.extend_apply' _ _ _ hnot]
  · have hnot : ¬ ∃ e' : SaltedAggEntry G₁ M, (a, e') = (a', e) := by
      rintro ⟨_, he⟩
      exact ha (congrArg Prod.fst he).symm
    simp [aggAssemble, ha, Function.extend_apply' _ _ _ hnot]

omit [AddCommGroup G₁] [Module F G₁] in
/-- Good-salt decomposition of `O.toPMF` into `(H0, rOther, hHon)` via `aggAssemble`. -/
public theorem toPMF_bind_aggAssemble {β : Type} [Fintype F] [Fintype G₀] [Fintype G₁]
    [DecidableEq G₁] [Fintype Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (pk₁ : G₁) (a : Salt)
    (ha : a ∉ O.fixed.image Prod.fst) (k : (Salt × SaltedAggEntry G₁ M → G₀) → PMF β) :
    O.toPMF.bind k =
      O.toPMF.bind fun H0 =>
        (uniformOracle (SaltedAggEntry G₁ M) F).bind fun rOther =>
          (uniformOracle (Unit × M) G₀).bind fun hHon =>
            k (aggAssemble g₀ pk₁ a H0 rOther hHon) := by
  have h1 := (O.toPMF_bind_bind_extend (e := fun e : SaltedAggEntry G₁ M => (a, e))
    (fun _ _ h => by simpa using h)
    (fun e hm => ha (Finset.mem_image.mpr ⟨(a, e), hm, rfl⟩)) k).symm
  refine h1.trans (congrArg (PMF.bind O.toPMF) (funext fun H0 => ?_))
  let O_s : BitFixingOracle (SaltedAggEntry G₁ M) G₀ 0 := ⟨∅, le_rfl, fun _ => 0⟩
  have hslice := (O_s.toPMF_bind_bind_extend
    (e := fun p : Unit × M => (⟨pk₁, p.2⟩ : SaltedAggEntry G₁ M))
    (fun ⟨(), _⟩ ⟨(), _⟩ h => congrArg (Prod.mk ()) (congrArg SaltedAggEntry.msg h))
    (fun _ h => by simp [O_s] at h)
    fun f => k (Function.extend (fun e : SaltedAggEntry G₁ M => (a, e)) f H0)).symm
  rw [BitFixingOracle.toPMF_empty_eq_uniformOracle] at hslice
  refine hslice.trans ?_
  let eqv := Equiv.arrowCongr (Equiv.refl (SaltedAggEntry G₁ M))
    (Equiv.ofBijective (fun c : F => c • g₀) hg₀)
  rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv eqv, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun rOther => congrArg (PMF.bind _) (funext fun hHon => ?_))
  have hfun : (eqv rOther : SaltedAggEntry G₁ M → G₀) = fun e => rOther e • g₀ :=
    funext fun _ => rfl
  change k (Function.extend _ (Function.extend _ hHon (eqv rOther)) H0) = _
  rw [hfun, extend_extend_eq_aggAssemble]

end Helpers

/-- Evaluating `saltedAggQueryList` against a deterministic oracle `fun x => pure (H x)`. -/
public theorem run_saltedAggQueryList {G₀ G₁ Salt M : Type}
    (a : Salt) (H : Salt × SaltedAggEntry G₁ M → G₀) :
    ∀ items : List (SaltedAggEntry G₁ M),
      (saltedAggQueryList a items).run (fun x => pure (H x)) =
        pure (items.map fun e => (e, H (a, e)))
  | [] => rfl
  | _ :: rest => by simp [saltedAggQueryList, run_saltedAggQueryList a H rest]

/-! ### List Partition, Peeling Algebra, and Aggregate-to-FDH Adapter -/

section Adapter

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Look up the recorded honest signature element for `m` in `signedLog`. -/
@[expose] public def lookupSig [DecidableEq M] (signedLog : List (M × G₀)) (m : M) : G₀ :=
  ((signedLog.find? fun p => decide (p.1 = m)).map Prod.snd).getD 0

/-- Consistency of `lookupSig` against any value map `val` preserved on `signedLog`. -/
public theorem lookupSig_eq_of_inv [DecidableEq M] (val : M → G₀)
    {signedLog : List (M × G₀)} (hinv : ∀ p ∈ signedLog, p.2 = val p.1)
    {m : M} (hm : m ∈ signedLog.map Prod.fst) :
    lookupSig signedLog m = val m := by
  have hex : ∃ p ∈ signedLog, decide (p.1 = m) = true := by
    rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
    exact ⟨p, hp, by simp⟩
  rcases Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex) with ⟨p, hp⟩
  have hmem := List.mem_of_find?_eq_some hp
  have heq : p.1 = m := by simpa using List.find?_some hp
  simp only [lookupSig, hp, Option.map_some, Option.getD_some]
  exact (hinv p hmem).trans (congrArg val heq)

omit [AddCommGroup G₁] in
/-- Partition an entry list into non-challenge, signed-challenge, and fresh-challenge entries. -/
public theorem perm_partition_three [DecidableEq G₁] [DecidableEq M]
    (pk₁ : G₁) (log : List M) :
    ∀ xs : List (SaltedAggEntry G₁ M),
      xs.Perm ((xs.filter fun e => decide (e.pk ≠ pk₁)) ++
        (xs.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∈ log)) ++
        (xs.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∉ log)))
  | [] => .nil
  | e :: xs => by
    have ih := perm_partition_three pk₁ log xs
    by_cases hpk : e.pk = pk₁
    · by_cases hm : e.msg ∈ log
      · simp only [List.filter_cons, hpk, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, hm, and_self, decide_true, and_false]
        exact (ih.cons e).trans ((List.perm_middle.symm.append_right _).trans (by
          simp [List.append_assoc]))
      · simp only [List.filter_cons, hpk, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, hm, and_false, not_false_eq_true, and_self, decide_true]
        exact (ih.cons e).trans List.perm_middle.symm
    · simp only [List.filter_cons, hpk, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        false_and, decide_false, Bool.false_eq_true, List.cons_append]
      exact ih.cons e

/-- Sum of simulated `rOther e * psi e.pk` terms over non-challenge entries in `rest`. -/
@[expose] public def aggOtherSum [DecidableEq G₁] (ψ : G₁ →ₗ[F] G₀) (pk₁ : G₁)
    (rOther : SaltedAggEntry G₁ M → F) (rest : List (SaltedAggEntry G₁ M)) : G₀ :=
  ((rest.filter fun e => decide (e.pk ≠ pk₁)).map fun e => rOther e • ψ e.pk).sum

/-- Sum of previously logged signature elements over already-signed challenge entries in `rest`. -/
@[expose] public def aggSignedSum [DecidableEq G₁] [DecidableEq M] (pk₁ : G₁)
    (signedLog : List (M × G₀)) (rest : List (SaltedAggEntry G₁ M)) : G₀ :=
  ((rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∈ signedLog.map Prod.fst)).map fun e =>
    lookupSig signedLog e.msg).sum

/-- Extra fresh challenge-key messages in `rest` not yet present in `log`. -/
@[expose] public def aggExtraMsgs [DecidableEq G₁] [DecidableEq M] (pk₁ : G₁) (log : List M)
    (rest : List (SaltedAggEntry G₁ M)) : List M :=
  (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∉ log)).map SaltedAggEntry.msg

/-- Splitting `aggOtherSum + aggSignedSum + extra` through any additive homomorphism `phi`. -/
public theorem aggSplitSum_eq {G : Type} [AddCommMonoid G] [DecidableEq G₁] [DecidableEq M]
    (phi : G₀ →+ G) (ψ : G₁ →ₗ[F] G₀) (pk₁ : G₁) (rOther : SaltedAggEntry G₁ M → F)
    (signedLog : List (M × G₀)) (val : M → G₀)
    (hinv : ∀ p ∈ signedLog, p.2 = val p.1) (g : SaltedAggEntry G₁ M → G)
    (hother : ∀ e, e.pk ≠ pk₁ → phi (rOther e • ψ e.pk) = g e)
    (hchal : ∀ e, e.pk = pk₁ → phi (val e.msg) = g e)
    (rest : List (SaltedAggEntry G₁ M)) :
    phi (aggOtherSum ψ pk₁ rOther rest + aggSignedSum pk₁ signedLog rest +
      ((aggExtraMsgs pk₁ (signedLog.map Prod.fst) rest).map val).sum) =
      (rest.map g).sum := by
  let log := signedLog.map Prod.fst
  have hmap (xs : List (SaltedAggEntry G₁ M)) (f : SaltedAggEntry G₁ M → G₀)
      (hf : ∀ e ∈ xs, phi (f e) = g e) : phi (xs.map f).sum = (xs.map g).sum :=
    (map_list_sum phi _).trans (congrArg List.sum (List.map_map.trans (List.map_congr_left hf)))
  rw [map_add, map_add, aggOtherSum, aggSignedSum,
    hmap _ (fun e => rOther e • ψ e.pk) (fun e he =>
      hother e (of_decide_eq_true (List.mem_filter.mp he).2)),
    hmap _ (fun e => lookupSig signedLog e.msg) (fun e he => by
      have hc := of_decide_eq_true (List.mem_filter.mp he).2
      rw [lookupSig_eq_of_inv val hinv hc.2]
      exact hchal e hc.1),
    aggExtraMsgs, List.map_map,
    hmap _ (val ∘ SaltedAggEntry.msg) (fun e he =>
      hchal e (of_decide_eq_true (List.mem_filter.mp he).2).1),
    ← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append]
  exact (((perm_partition_three pk₁ log rest).map g).sum_eq).symm

omit [AddCommGroup G₁] in
/-- Membership, freshness, and length bounds for `saltedAggFindTarget pk1 log items = some mStar`.
-/
public theorem findTarget_some_props [DecidableEq G₁] [DecidableEq M] {pk₁ : G₁} {log : List M}
    {items : List (SaltedAggEntry G₁ M)} {maxAgg : ℕ} {mStar : M}
    (hlen : items.length ≤ maxAgg) (hnodup : items.Nodup)
    (hfind : saltedAggFindTarget pk₁ log items = some mStar) :
    (⟨pk₁, mStar⟩ : SaltedAggEntry G₁ M) ∈ items ∧
      mStar ∉ log ∧
      (aggExtraMsgs pk₁ log (items.erase ⟨pk₁, mStar⟩)).length ≤ maxAgg - 1 ∧
      mStar ∉ aggExtraMsgs pk₁ log (items.erase ⟨pk₁, mStar⟩) := by
  unfold saltedAggFindTarget at hfind
  rcases Option.map_eq_some_iff.mp hfind with ⟨eStar, he, rfl⟩
  have hc : eStar.pk = pk₁ ∧ eStar.msg ∉ log := by simpa using List.find?_some he
  have heq : eStar = ⟨pk₁, eStar.msg⟩ := by
    cases eStar
    cases hc.1
    rfl
  have hmem : (⟨pk₁, eStar.msg⟩ : SaltedAggEntry G₁ M) ∈ items := heq ▸ List.mem_of_find?_eq_some he
  have hrestLen : (items.erase ⟨pk₁, eStar.msg⟩).length ≤ maxAgg - 1 := by
    rw [List.length_erase_of_mem hmem]
    omega
  refine ⟨hmem, hc.2, by simpa [aggExtraMsgs] using (List.length_filter_le _ _).trans hrestLen,
    fun hin => ?_⟩
  rcases List.mem_map.mp hin with ⟨e, heF, hme⟩
  have hpk : e.pk = pk₁ := (of_decide_eq_true (List.mem_filter.mp heF).2).1
  have he' : e = ⟨pk₁, eStar.msg⟩ := by
    cases e
    cases hpk
    cases hme
    rfl
  exact List.Nodup.not_mem_erase hnodup (he' ▸ (List.mem_filter.mp heF).1)

/-- Internal state machine for the aggregate-to-FDH adapter `aggToFdh`. -/
public inductive AggFdhState (M G₀ State : Type) where
  /-- Waiting for the FDH signing oracle reply on `msg` during `B`'s signing phase. -/
  | waitSign (bRem : ℕ) (signedLog : List (M × G₀)) (msg : M) (bState : State)
  /-- Peeling extra fresh `(pk1, m')` entries off `acc` before forging on `target`. -/
  | peel (target : M) (acc : G₀) (pending : List M)
  /-- Cleanly aborting to `false` by exhausting remaining FDH rounds with `dummy`. -/
  | abort (dummy : M)

/-- Oracle-substitution handler forwarding salt-`a`, key-`pk1` queries to `Unit x M -> G0`. -/
@[expose] public def aggRoHandler [DecidableEq Salt] [DecidableEq G₁]
    (g₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (rOther : SaltedAggEntry G₁ M → F) :
    (Salt × SaltedAggEntry G₁ M) → ProbOracleComp (fun _ : Unit × M => G₀) G₀ :=
  fun (a', e) =>
    if a' ≠ a then pure (H0 (a', e))
    else if e.pk = pk₁ then ProbOracleComp.query ((), e.msg)
    else pure (rOther e • g₀)

/-- Initial peeled accumulator before peeling fresh challenge-key entries in `rest`. -/
@[expose] public noncomputable def aggForgeAcc [DecidableEq G₁] [DecidableEq M]
    (ψ : G₁ →ₗ[F] G₀) (pk₁ : G₁) (rOther : SaltedAggEntry G₁ M → F)
    (signedLog : List (M × G₀)) (rest : List (SaltedAggEntry G₁ M)) (elem : G₀) : G₀ :=
  elem - aggOtherSum ψ pk₁ rOther rest - aggSignedSum pk₁ signedLog rest

/-- Next FDH query during aggregate peeling: forge directly when `pend = []`, else peel head. -/
@[expose] public def fdhPeelQuery {M G₀ State : Type} (target : M) (acc : G₀) :
    List M → SaltedFdhQuery M Unit G₀ (AggFdhState M G₀ State)
  | [] => .forge target ⟨(), acc⟩
  | m' :: rest => .sign m' (.peel target acc rest)

/-- Translate a candidate aggregate forgery `(items, sig)` into an FDH query (either direct
forgery, first peel-off signing query, or abort). -/
@[expose] public noncomputable def aggForgeQuery [DecidableEq Salt] [DecidableEq G₁]
    [DecidableEq M] (ψ : G₁ →ₗ[F] G₀) (pk₁ : G₁) (maxAgg : ℕ) (m0 : M) (a : Salt)
    (rOther : SaltedAggEntry G₁ M → F) (signedLog : List (M × G₀))
    (items : List (SaltedAggEntry G₁ M)) (sig : SaltedAggSig Salt G₀) :
    SaltedFdhQuery M Unit G₀ (AggFdhState M G₀ State) :=
  let log := signedLog.map Prod.fst
  if items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a then
    match saltedAggFindTarget pk₁ log items with
    | none => .sign m0 (.abort m0)
    | some mStar =>
      let rest := items.erase ⟨pk₁, mStar⟩
      fdhPeelQuery mStar (aggForgeAcc ψ pk₁ rOther signedLog rest sig.elem)
        (aggExtraMsgs pk₁ log rest)
  else .sign m0 (.abort m0)

/-- One main-phase round of the aggregate-to-FDH adapter `aggToFdh`. -/
@[expose] public noncomputable def aggStepToFdh [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (pk₁ : G₁) (maxAgg : ℕ) (m0 : M) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (bRem : ℕ) (signedLog : List (M × G₀))
    (bReply : Option (State × G₀)) :
    ProbOracleComp (fun _ : Unit × M => G₀)
      (SaltedFdhQuery M Unit G₀ (AggFdhState M G₀ State)) :=
  (B ⟨pk₁, a, bReply⟩).simulate (aggRoHandler g₀ pk₁ a H0 rOther) >>= fun
    | .sign m st' =>
      match bRem with
      | 0 => pure (.sign m (.abort m))
      | bRem' + 1 => pure (.sign m (.waitSign bRem' signedLog m st'))
    | .forge items sig => pure (aggForgeQuery ψ pk₁ maxAgg m0 a rOther signedLog items sig)

/-- Query-preserving aggregate-to-FDH adapter targeting `SaltedFDH.saltedFdhExp (Salt := Unit)`. -/
@[expose] public noncomputable def aggToFdh [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q : ℕ) (m0 : M) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    (B : SaltedAggOnline G₁ Salt M G₀ State)
    (c : SaltedFdhChallenge Fˣ Unit G₀ (AggFdhState M G₀ State)) :
    ProbOracleComp (fun _ : Unit × M => G₀)
      (SaltedFdhQuery M Unit G₀ (AggFdhState M G₀ State)) :=
  let pk₁ := (c.pk : F) • g₁
  match c.reply with
  | none => aggStepToFdh g₀ ψ pk₁ maxAgg m0 a H0 rOther B q [] none
  | some (.waitSign bRem signedLog m st', sig) =>
    aggStepToFdh g₀ ψ pk₁ maxAgg m0 a H0 rOther B bRem ((m, sig.preimage) :: signedLog)
      (some (st', sig.preimage))
  | some (.peel target acc pend, sig) =>
    pure (fdhPeelQuery target (acc - sig.preimage) pend)
  | some (.abort dummy, _) => pure (.sign dummy (.abort dummy))

private theorem isQueryBounded_aggStepToFdh [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    {T : ℕ} (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (pk₁ : G₁) (maxAgg : ℕ) (m0 : M) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    {B : SaltedAggOnline G₁ Salt M G₀ State} (hB : ∀ c, (B c).IsQueryBounded T)
    (bRem : ℕ) (signedLog : List (M × G₀)) (bReply : Option (State × G₀)) :
    (aggStepToFdh g₀ ψ pk₁ maxAgg m0 a H0 rOther B bRem signedLog bReply).IsQueryBounded T := by
  have hsim : ((B ⟨pk₁, a, bReply⟩).simulate (aggRoHandler g₀ pk₁ a H0 rOther)).IsQueryBounded T :=
    (hB _).simulate fun ⟨a', e⟩ => by
      dsimp only [aggRoHandler]
      split_ifs
      · exact .pure _ 1
      · exact IsQueryBounded.query ((), e.msg)
      · exact .pure _ 1
  refine (hsim.bind (m := 0) fun resp => ?_).mono (Nat.add_zero T).le
  cases resp with
  | sign m st' => cases bRem <;> exact .pure _ 0
  | forge items sig => exact .pure _ 0

/-- `aggToFdh` preserves the exact per-round query bound `T` (including `T = 0`). -/
public theorem isQueryBounded_aggToFdh [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    {T : ℕ} (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q : ℕ) (m0 : M) (a : Salt)
    (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
    {B : SaltedAggOnline G₁ Salt M G₀ State} (hB : ∀ c, (B c).IsQueryBounded T)
    (c : SaltedFdhChallenge Fˣ Unit G₀ (AggFdhState M G₀ State)) :
    (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B c).IsQueryBounded T := by
  unfold aggToFdh
  cases c.reply with
  | none => exact isQueryBounded_aggStepToFdh g₀ ψ _ maxAgg m0 a H0 rOther hB q [] none
  | some p =>
    rcases p with ⟨st, sig⟩
    cases st with
    | waitSign bRem signedLog m st' =>
      exact isQueryBounded_aggStepToFdh g₀ ψ _ maxAgg m0 a H0 rOther hB bRem _ _
    | peel target acc pend =>
      cases pend with
      | nil => exact .pure _ T
      | cons _ _ => exact .pure _ T
    | abort dummy => exact .pure _ T

end Adapter

/-- Any `AggFdhState`-driven `saltedFdhLoop` in state `.abort dummy` evaluates to
`PMF.pure false`. -/
public theorem saltedFdhLoop_abort {PK Salt M X State : Type} [DecidableEq Salt] [DecidableEq M]
    [DecidableEq X] (f : PK → X ≃ X) (pk : PK) (a : Salt) (H : Salt × M → X)
    (B : SaltedFdhChallenge PK Salt X (AggFdhState M X State) →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X (AggFdhState M X State)))
    (habort : ∀ d sig, B ⟨pk, a, some (.abort d, sig)⟩ = pure (.sign d (.abort d))) (dummy : M) :
    ∀ (r : ℕ) (log : List M) (sig : SaltedFdhSig Salt X),
      ProbComp.eval ((saltedFdhLoop f pk a B r log (some (.abort dummy, sig))).run fun u =>
          pure (H u)) =
        PMF.pure false
  | 0, _, _ => by simp [saltedFdhLoop, habort, run_pure, ProbComp.eval_pure]
  | r' + 1, _, _ => by
    rw [saltedFdhLoop, habort]
    simpa [run_bind, pure_bind, run_query] using
      saltedFdhLoop_abort f pk a H B habort dummy r' _ _

/-- Any `AggFdhState`-driven `saltedFdhLoop` in state `.peel target acc pend` peels `pend` from
`acc - sig.preimage` and checks `f pk (...) = H ((), target)`. -/
public theorem saltedFdhLoop_peel {PK M X State : Type} [AddCommGroup X] [DecidableEq M]
    [DecidableEq X] (f : PK → X ≃ X) (pk : PK) (H : Unit × M → X)
    (B : SaltedFdhChallenge PK Unit X (AggFdhState M X State) →
      ProbOracleComp (fun _ : Unit × M => X) (SaltedFdhQuery M Unit X (AggFdhState M X State)))
    (hpeel : ∀ t acc pend sig,
      B ⟨pk, (), some (.peel t acc pend, sig)⟩ = pure (fdhPeelQuery t (acc - sig.preimage) pend))
    (target : M) :
    ∀ (pend : List M) (r : ℕ) (log : List M) (acc : X) (sig : SaltedFdhSig Unit X),
      pend.length ≤ r → target ∉ log → target ∉ pend →
      ProbComp.eval ((saltedFdhLoop f pk () B r log (some (.peel target acc pend, sig))).run
          fun u => pure (H u)) =
        PMF.pure (decide (f pk (acc - sig.preimage -
          (pend.map fun m => (f pk).symm (H ((), m))).sum) = H ((), target)))
  | [], _, log, _, _, _, hlog, _ => by
    rw [saltedFdhLoop, hpeel]
    simp [fdhPeelQuery, run_query, ProbComp.eval_pure, hlog]
  | _ :: _, 0, _, _, _, hlen, _, _ => by simp at hlen
  | m' :: rest, r' + 1, log, acc, sig, hlen, hlog, hpend => by
    rw [saltedFdhLoop, hpeel]
    simp only [fdhPeelQuery, run_bind, pure_bind, run_query]
    have hlog' : target ∉ m' :: log := by
      simp [show target ≠ m' from fun h => hpend (h ▸ .head _), hlog]
    simpa [sub_sub, add_assoc] using saltedFdhLoop_peel f pk H B hpeel target rest r' (m' :: log)
      (acc - sig.preimage) ⟨(), (f pk).symm (H ((), m'))⟩ (by simpa using hlen) hlog'
      (fun h => hpend (.tail _ h))

section LoopEquiv

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [AddCommGroup G₀] [Module F G₀] [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M] [DecidableEq G₀] [DecidableEq Gₜ]
  {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁} {ψ : G₁ →ₗ[F] G₀}
  {maxAgg q : ℕ} {m0 : M} {a : Salt} {H0 : Salt × SaltedAggEntry G₁ M → G₀}
  {rOther : SaltedAggEntry G₁ M → F} {hHon : Unit × M → G₀} {sk : Fˣ}
  {B : SaltedAggOnline G₁ Salt M G₀ State}

local notation "fdhB" => aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B
local notation "asmH" => aggAssemble g₀ ((sk : F) • g₁) a H0 rOther hHon
local notation "pkSk" => (sk : F) • g₁

omit [DecidableEq G₀] [DecidableEq Gₜ] in
private theorem forge_peel_iff (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk) {signedLog : List (M × G₀)}
    (hinv : ∀ p ∈ signedLog, p.2 = (sk : F) • hHon ((), p.1))
    {items rest : List (SaltedAggEntry G₁ M)} {mStar : M}
    (hperm : items.Perm (⟨pkSk, mStar⟩ :: rest)) (elem : G₀) :
    blsPerm sk (aggForgeAcc ψ pkSk rOther signedLog rest elem -
      ((aggExtraMsgs pkSk (signedLog.map Prod.fst) rest).map fun m =>
        (sk : F) • hHon ((), m)).sum) = hHon ((), mStar) ↔
      pair elem g₁ = (items.map fun e => pair (asmH (a, e)) e.pk).sum := by
  let g (e : SaltedAggEntry G₁ M) := pair (asmH (a, e)) e.pk
  have hsum := aggSplitSum_eq (pair.flip g₁).toAddMonoidHom ψ pkSk rOther signedLog
    (fun m => (sk : F) • hHon ((), m)) hinv g
    (fun e hne => by simp [aggAssemble, g, hne, hψ])
    (fun e heq => by simp [aggAssemble, g, heq, map_smul]) rest
  change pair _ g₁ = (rest.map g).sum at hsum
  have hitems : (items.map g).sum = pair (hHon ((), mStar)) pkSk + (rest.map g).sum := by
    simpa [aggAssemble, g] using (hperm.map g).sum_eq
  rw [← blsPerm_eq_iff sk, ← hpair.eq_iff, aggForgeAcc, sub_sub, sub_sub, ← add_assoc,
    map_sub, LinearMap.sub_apply, hsum, hitems, sub_eq_iff_eq_add]
  simp [map_smul]

private theorem eval_aggLoop_eq_fdhAux
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk) :
    ∀ (bRem : ℕ) (signedLog : List (M × G₀)) (bReply : Option (State × G₀))
      (fdhReply : Option (AggFdhState M G₀ State × SaltedFdhSig Unit G₀)),
      (∀ p ∈ signedLog, p.2 = (sk : F) • hHon ((), p.1)) →
      fdhB ⟨sk, (), fdhReply⟩ = aggStepToFdh g₀ ψ pkSk maxAgg m0 a H0 rOther B bRem signedLog
        bReply →
      ProbComp.eval ((saltedAggLoop pair g₁ maxAgg (sk : F) a B bRem
          (signedLog.map Prod.fst) bReply).run fun x => pure (asmH x)) =
        ProbComp.eval ((saltedFdhLoop blsPerm sk () fdhB (bRem + (maxAgg - 1))
          (signedLog.map Prod.fst) fdhReply).run fun u => pure (hHon u))
  | bRem, signedLog, bReply, fdhReply, hinv, hstep => by
    have hro : (fun x => (aggRoHandler g₀ pkSk a H0 rOther x).run fun u => pure (hHon u)) =
        fun x => pure (asmH x) := funext fun ⟨_, _⟩ => by
      dsimp only [aggRoHandler, aggAssemble]
      split_ifs <;> rfl
    rw [saltedAggLoop, saltedFdhLoop, hstep, aggStepToFdh, bind_assoc, run_bind, run_bind,
      run_simulate, hro, ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | sign m st' => cases bRem with
      | zero =>
        cases maxAgg - 1 <;>
          simp [pure_bind, run_pure, run_bind, run_query, ProbComp.eval_pure,
            saltedFdhLoop_abort blsPerm sk () hHon fdhB (fun _ _ => rfl)]
      | succ bRem' =>
        simp only [pure_bind, show bRem' + 1 + (maxAgg - 1) = (bRem' + (maxAgg - 1)) + 1 by omega,
          run_bind, run_query, aggAssemble, ne_eq, not_true_eq_false, ↓reduceIte,
          blsPerm_symm_apply]
        exact eval_aggLoop_eq_fdhAux hpair hψ bRem' ((m, (sk : F) • hHon ((), m)) :: signedLog)
          _ _ (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hinv p)) rfl
    | forge items sig =>
      simp only [pure_bind, aggForgeQuery]
      by_cases hcond : items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a
      · obtain ⟨hlen, hnodup, hsalt⟩ := hcond
        simp only [hlen, hnodup, hsalt, true_and, and_true, ↓reduceIte]
        cases hfind : saltedAggFindTarget pkSk (signedLog.map Prod.fst) items with
        | none =>
          cases bRem + (maxAgg - 1) <;>
            simp [run_pure, run_bind, run_query, ProbComp.eval_pure,
              saltedFdhLoop_abort blsPerm sk () hHon fdhB (fun _ _ => rfl)]
        | some mStar =>
          obtain ⟨h1, h2, h3, h4⟩ := findTarget_some_props hlen hnodup hfind
          have hpeel := saltedFdhLoop_peel blsPerm sk hHon fdhB (fun _ _ _ _ => rfl) mStar
            _ (bRem + (maxAgg - 1)) (signedLog.map Prod.fst)
            (aggForgeAcc ψ pkSk rOther signedLog (items.erase ⟨pkSk, mStar⟩) sig.elem)
            ⟨(), 0⟩ (by omega) h2 h4
          rw [saltedFdhLoop, aggToFdh] at hpeel
          simp only [sub_zero, pure_bind, true_and] at hpeel
          simp only [Option.isSome_some, ↓reduceIte, run_bind, run_saltedAggQueryList, pure_bind,
            run_pure, List.map_map, ProbComp.eval_pure, Function.comp_def]
          rw [hpeel]
          simp only [blsPerm_symm_apply]
          exact congrArg PMF.pure (decide_eq_decide.mpr
            (forge_peel_iff hpair hψ hinv (List.perm_cons_erase h1) sig.elem).symm)
      · rw [ite_eq_right hcond, ite_eq_right fun ⟨h1, h2, h3, _⟩ => hcond ⟨h1, h2, h3⟩]
        cases bRem + (maxAgg - 1) <;>
          simp [run_pure, run_bind, run_query, ProbComp.eval_pure,
            saltedFdhLoop_abort blsPerm sk () hHon fdhB (fun _ _ => rfl)]

end LoopEquiv

/-- Exact initial-state distributional equivalence between `saltedAggLoop` under `aggAssemble` and
`saltedFdhLoop` driven by `aggToFdh`. -/
public theorem eval_aggLoop_eq_fdh {F G₀ G₁ Gₜ Salt M State : Type}
    [Field F] [AddCommGroup G₀] [Module F G₀] [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ]
    [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M] [DecidableEq G₀] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    {ψ : G₁ →ₗ[F] G₀} (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (maxAgg q : ℕ) (m0 : M) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (rOther : SaltedAggEntry G₁ M → F) (hHon : Unit × M → G₀) (sk : Fˣ)
    (B : SaltedAggOnline G₁ Salt M G₀ State) :
    ProbComp.eval ((saltedAggLoop pair g₁ maxAgg (sk : F) a B q [] none).run fun x =>
        pure (aggAssemble g₀ ((sk : F) • g₁) a H0 rOther hHon x)) =
      ProbComp.eval ((saltedFdhLoop blsPerm sk () (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)
          (q + (maxAgg - 1)) [] none).run fun u => pure (hHon u)) :=
  eval_aggLoop_eq_fdhAux hpair hψ q [] none none (by simp) rfl

end Cslib.Crypto.AIROM.SaltedAggregateSig
