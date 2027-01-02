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
  (`eval_aggLoop_eq_fdhCont`).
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

private theorem pair_eq_iff_blsPerm_eq {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (sk : Fˣ) (σ h : G₀) :
    pair σ g₁ = pair h ((sk : F) • g₁) ↔ blsPerm sk σ = h := by
  rw [map_smul, ← LinearMap.map_smul₂, hpair.eq_iff]
  exact blsPerm_eq_iff sk σ h

/-- `psi (k * g1) = k * g0` from `pair (psi pk) g1 = pair g0 pk` and injectivity of `pair . g1`. -/
public theorem psi_smul_g₁ {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    {ψ : G₁ →ₗ[F] G₀} (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk) (k : F) :
    ψ (k • g₁) = k • g₀ := by
  apply hpair
  dsimp only
  rw [hψ (k • g₁), map_smul, LinearMap.map_smul₂]

private theorem pair_smul_psi {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    {ψ : G₁ →ₗ[F] G₀} (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk) (c : F) (pk : G₁) :
    pair (c • ψ pk) g₁ = pair (c • g₀) pk := by
  rw [LinearMap.map_smul₂, hψ pk, LinearMap.map_smul₂]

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

omit [AddCommGroup G₁] in
/-- Membership, freshness, and length bounds for `saltedAggFindTarget pk1 log items = some mStar`.
-/
public theorem findTarget_some_props [DecidableEq G₁] [DecidableEq M] {pk₁ : G₁} {log : List M}
    {items : List (SaltedAggEntry G₁ M)} {maxAgg : ℕ} {mStar : M}
    (hlen : items.length ≤ maxAgg) (hnodup : items.Nodup)
    (hfind : saltedAggFindTarget pk₁ log items = some mStar) :
    (⟨pk₁, mStar⟩ : SaltedAggEntry G₁ M) ∈ items ∧
      mStar ∉ log ∧
      ((items.erase ⟨pk₁, mStar⟩).filter fun e => decide (e.pk = pk₁ ∧ e.msg ∉ log)).length ≤
        maxAgg - 1 ∧
      mStar ∉ ((items.erase ⟨pk₁, mStar⟩).filter fun e =>
        decide (e.pk = pk₁ ∧ e.msg ∉ log)).map SaltedAggEntry.msg := by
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
  refine ⟨hmem, hc.2, (List.length_filter_le _ _).trans hrestLen, fun hin => ?_⟩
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
      let otherSum := ((rest.filter fun e => decide (e.pk ≠ pk₁)).map fun e =>
        rOther e • ψ e.pk).sum
      let signedSum := ((rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∈ log)).map fun e =>
        lookupSig signedLog e.msg).sum
      let extra := (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∉ log)).map SaltedAggEntry.msg
      let acc0 := sig.elem - otherSum - signedSum
      match extra with
      | [] => .forge mStar ⟨(), acc0⟩
      | m' :: pend => .sign m' (.peel mStar acc0 pend)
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
    let acc' := acc - sig.preimage
    match pend with
    | [] => pure (.forge target ⟨(), acc'⟩)
    | m' :: rest => pure (.sign m' (.peel target acc' rest))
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
    | peel target acc pend => cases pend <;> exact .pure _ T
    | abort dummy => exact .pure _ T

omit [AddCommGroup G₁] [Module F G₁] in
private theorem run_simulate_aggRoHandler [DecidableEq Salt] [DecidableEq G₁] {α : Type}
    (g₀ : G₀) (pk₁ : G₁) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (rOther : SaltedAggEntry G₁ M → F) (hHon : Unit × M → G₀)
    (p : ProbOracleComp (fun _ : Salt × SaltedAggEntry G₁ M => G₀) α) :
    (p.simulate (aggRoHandler g₀ pk₁ a H0 rOther)).run (fun u => pure (hHon u)) =
      p.run (fun x => pure (aggAssemble g₀ pk₁ a H0 rOther hHon x)) := by
  rw [ProbOracleComp.run, ProbOracleComp.run, interpret_simulate]
  congr 1
  funext q
  cases q with
  | inl n => rfl
  | inr x =>
    rcases x with ⟨a', e⟩
    dsimp only [OracleComp.sumHandler, aggRoHandler, aggAssemble]
    split_ifs <;> rfl

omit [AddCommGroup G₀] [AddCommGroup G₁] in
private theorem run_saltedAggQueryList (a : Salt) (H : Salt × SaltedAggEntry G₁ M → G₀) :
    ∀ items : List (SaltedAggEntry G₁ M),
      (saltedAggQueryList a items).run (fun x => pure (H x)) =
        pure (items.map fun e => (e, H (a, e)))
  | [] => rfl
  | e :: rest => by
    simp only [saltedAggQueryList, run_bind, run_query, pure_bind, run_saltedAggQueryList a H rest,
      run_pure, List.map_cons]

section LoopEquiv

variable [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M] [DecidableEq G₀]
  (g₀ : G₀) (ψ : G₁ →ₗ[F] G₀) (g₁ : G₁) (maxAgg q : ℕ) (m0 : M) (a : Salt)
  (H0 : Salt × SaltedAggEntry G₁ M → G₀) (rOther : SaltedAggEntry G₁ M → F)
  (B : SaltedAggOnline G₁ Salt M G₀ State) (sk : Fˣ) (hHon : Unit × M → G₀)

private theorem eval_fdhLoop_abort (dummy : M) :
    ∀ (r : ℕ) (log : List M) (sig : SaltedFdhSig Unit G₀),
      ProbComp.eval ((saltedFdhLoop blsPerm sk () (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B) r
        log (some (.abort dummy, sig))).run fun u => pure (hHon u)) = PMF.pure false
  | 0, _, _ => by
    rw [saltedFdhLoop, aggToFdh]
    simp [run_pure, ProbComp.eval_pure]
  | r' + 1, _, _ => by
    rw [saltedFdhLoop, aggToFdh]
    simp only [run_bind, pure_bind, run_query]
    exact eval_fdhLoop_abort dummy r' _ _

private theorem eval_fdhCont_abort (dummy : M) (n : ℕ) (log : List M) :
    PMF.pure false = ProbComp.eval ((match n with
      | 0 => pure false
      | k + 1 => ProbOracleComp.query ((), dummy) >>= fun y =>
          saltedFdhLoop blsPerm sk () (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B) k (dummy :: log)
            (some (.abort dummy, ⟨(), (blsPerm sk).symm y⟩))).run fun u => pure (hHon u)) := by
  cases n with
  | zero => simp [run_pure, ProbComp.eval_pure]
  | succ k =>
    simp only [run_bind, run_query, pure_bind]
    exact (eval_fdhLoop_abort g₀ ψ g₁ maxAgg q m0 a H0 rOther B sk hHon dummy k _ _).symm

private theorem eval_fdhLoop_peel (target : M) :
    ∀ (pend : List M) (r : ℕ) (log : List M) (acc : G₀) (sig : SaltedFdhSig Unit G₀),
      pend.length ≤ r → target ∉ log → target ∉ pend →
      ProbComp.eval ((saltedFdhLoop blsPerm sk () (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B) r
        log (some (.peel target acc pend, sig))).run fun u => pure (hHon u)) =
        PMF.pure (decide (blsPerm sk (acc - sig.preimage -
          (pend.map fun m => (sk : F) • hHon ((), m)).sum) = hHon ((), target)))
  | [], _, log, _, _, _, hlog, _ => by
    rw [saltedFdhLoop, aggToFdh]
    simp [run_query, ProbComp.eval_pure, hlog]
  | _ :: _, 0, _, _, _, hlen, _, _ => by simp at hlen
  | m' :: rest, r' + 1, log, acc, sig, hlen, hlog, hpend => by
    have hne : target ≠ m' := fun h => hpend (h ▸ List.mem_cons_self)
    have hnot : target ∉ rest := fun h => hpend (List.mem_cons_of_mem m' h)
    rw [saltedFdhLoop, aggToFdh]
    simp only [run_bind, pure_bind, run_query, blsPerm_symm_apply]
    refine (eval_fdhLoop_peel target rest r' (m' :: log)
      (acc - sig.preimage) ⟨(), (sk : F) • hHon ((), m')⟩ (by simpa using hlen)
      (by simp [hne, hlog]) hnot).trans ?_
    dsimp only
    simp only [List.map_cons, List.sum_cons, sub_sub, add_assoc]

end LoopEquiv

private theorem pair_map_sum {α : Type} (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (xs : List α) (f : α → G₀) (g : α → Gₜ) (hfg : ∀ x ∈ xs, pair (f x) g₁ = g x) :
    pair (xs.map f).sum g₁ = (xs.map g).sum := by
  change pair.flip g₁ (xs.map f).sum = _
  rw [map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x hx => hfg x hx)

private theorem forge_peel_iff [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    {ψ : G₁ →ₗ[F] G₀} (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (sk : Fˣ) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (rOther : SaltedAggEntry G₁ M → F) (hHon : Unit × M → G₀)
    {signedLog : List (M × G₀)} (hinv : ∀ p ∈ signedLog, p.2 = (sk : F) • hHon ((), p.1))
    {items : List (SaltedAggEntry G₁ M)} {mStar : M}
    (hmem : (⟨(sk : F) • g₁, mStar⟩ : SaltedAggEntry G₁ M) ∈ items) (elem : G₀) :
    (blsPerm sk (elem -
      (((items.erase ⟨(sk : F) • g₁, mStar⟩).filter fun e => decide (e.pk ≠ (sk : F) • g₁)).map
        fun e => rOther e • ψ e.pk).sum -
      (((items.erase ⟨(sk : F) • g₁, mStar⟩).filter fun e =>
        decide (e.pk = (sk : F) • g₁ ∧ e.msg ∈ signedLog.map Prod.fst)).map
        fun e => lookupSig signedLog e.msg).sum -
      ((((items.erase ⟨(sk : F) • g₁, mStar⟩).filter fun e =>
        decide (e.pk = (sk : F) • g₁ ∧ e.msg ∉ signedLog.map Prod.fst)).map
        SaltedAggEntry.msg).map fun m => (sk : F) • hHon ((), m)).sum) = hHon ((), mStar)) ↔
      pair elem g₁ = (items.map fun e =>
        pair (aggAssemble g₀ ((sk : F) • g₁) a H0 rOther hHon (a, e)) e.pk).sum := by
  let pk₁ := (sk : F) • g₁
  let log := signedLog.map Prod.fst
  let rest := items.erase ⟨pk₁, mStar⟩
  let g : SaltedAggEntry G₁ M → Gₜ := fun e =>
    pair (aggAssemble g₀ pk₁ a H0 rOther hHon (a, e)) e.pk
  have hp1 := pair_map_sum pair g₁ (rest.filter fun e => decide (e.pk ≠ pk₁))
    (fun e => rOther e • ψ e.pk) g fun e he => by
      simp only [aggAssemble, ne_eq, not_true_eq_false, ↓reduceIte, g,
        of_decide_eq_true (List.mem_filter.mp he).2]
      exact pair_smul_psi hψ (rOther e) e.pk
  have hp2 := pair_map_sum pair g₁ (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∈ log))
    (fun e => lookupSig signedLog e.msg) g fun e he => by
      have hc : e.pk = pk₁ ∧ e.msg ∈ log := of_decide_eq_true (List.mem_filter.mp he).2
      simp only [aggAssemble, ne_eq, not_true_eq_false, ↓reduceIte, hc.1, g,
        lookupSig_eq_of_inv (fun m => (sk : F) • hHon ((), m)) hinv hc.2, map_smul,
        LinearMap.smul_apply, pk₁]
  have hp3 := pair_map_sum pair g₁ (rest.filter fun e => decide (e.pk = pk₁ ∧ e.msg ∉ log))
    (fun e => (sk : F) • hHon ((), e.msg)) g fun e he => by
      have hc : e.pk = pk₁ ∧ e.msg ∉ log := of_decide_eq_true (List.mem_filter.mp he).2
      simp only [aggAssemble, ne_eq, not_true_eq_false, ↓reduceIte, hc.1, g, map_smul,
        LinearMap.smul_apply, pk₁]
  have hit : (items.map g).sum = pair (hHon ((), mStar)) pk₁ + (rest.map g).sum := by
    simpa [aggAssemble, rest, pk₁, g] using ((List.perm_cons_erase hmem).map g).sum_eq
  rw [← pair_eq_iff_blsPerm_eq hpair sk, sub_sub, sub_sub, ← add_assoc, map_sub,
    LinearMap.sub_apply, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, List.map_map,
    hp1, hp2, show (fun m => (sk : F) • hHon ((), m)) ∘ SaltedAggEntry.msg =
      fun e => (sk : F) • hHon ((), e.msg) from rfl,
    hp3, ← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append,
    (((perm_partition_three pk₁ log rest).map g).sum_eq).symm, hit, sub_eq_iff_eq_add]

private theorem eval_aggForge_eq_fdhCont [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq G₀] [DecidableEq Gₜ] {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    {ψ : G₁ →ₗ[F] G₀} (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (maxAgg q : ℕ) (m0 : M) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (rOther : SaltedAggEntry G₁ M → F) (hHon : Unit × M → G₀) (sk : Fˣ)
    (B : SaltedAggOnline G₁ Salt M G₀ State) (bRem : ℕ) {signedLog : List (M × G₀)}
    (hinv : ∀ p ∈ signedLog, p.2 = (sk : F) • hHon ((), p.1))
    (items : List (SaltedAggEntry G₁ M)) (sig : SaltedAggSig Salt G₀) :
    let pk₁ := (sk : F) • g₁
    let log := signedLog.map Prod.fst
    ProbComp.eval ((if items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a ∧
        (saltedAggFindTarget pk₁ log items).isSome then
      saltedAggQueryList a items >>= fun hs =>
        pure (decide (pair sig.elem g₁ = (hs.map fun (e, h) => pair h e.pk).sum))
      else pure false).run fun x => pure (aggAssemble g₀ pk₁ a H0 rOther hHon x)) =
      ProbComp.eval ((pure (aggForgeQuery (State := State) ψ pk₁ maxAgg m0 a rOther signedLog items
          sig) >>= fun
          | .forge m s => ProbOracleComp.query ((), m) >>= fun y =>
              pure (decide (m ∉ log ∧ s.salt = () ∧ blsPerm sk s.preimage = y))
          | .sign m st' => match bRem + (maxAgg - 1) with
            | 0 => pure false
            | k + 1 => ProbOracleComp.query ((), m) >>= fun y =>
                saltedFdhLoop blsPerm sk () (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)
                  k (m :: log) (some (st', ⟨(), (blsPerm sk).symm y⟩))).run
        fun u => pure (hHon u)) := by
  intro pk₁ log
  dsimp only [aggForgeQuery]
  by_cases hcond : items.length ≤ maxAgg ∧ items.Nodup ∧ sig.salt = a
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨hlenI, hnodupI, hsaltI⟩
    cases hfind : saltedAggFindTarget pk₁ log items with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte, pure_bind, run_pure,
        ProbComp.eval_pure]
      exact eval_fdhCont_abort g₀ ψ g₁ maxAgg q m0 a H0 rOther B sk hHon m0 _ log
    | some mStar =>
      obtain ⟨hmem, hmLog, hfilLen, hnotExtra⟩ := findTarget_some_props hlenI hnodupI hfind
      have hiff := forge_peel_iff hpair hψ sk a H0 rOther hHon hinv hmem sig.elem
      simp only [hlenI, hnodupI, hsaltI, Option.isSome_some, and_self, ↓reduceIte, run_bind,
        run_saltedAggQueryList, pure_bind, run_pure, List.map_map, ProbComp.eval_pure]
      cases hextra : ((items.erase ⟨pk₁, mStar⟩).filter fun e =>
          decide (e.pk = pk₁ ∧ e.msg ∉ log)).map SaltedAggEntry.msg with
      | nil =>
        simp only [pure_bind, run_bind, run_query, run_pure, ProbComp.eval_pure, hmLog,
          not_false_eq_true, true_and, Function.comp_def]
        rw [hextra, List.map_nil, List.sum_nil, sub_zero] at hiff
        exact congrArg PMF.pure (decide_eq_decide.mpr hiff.symm)
      | cons m' pend =>
        have h1 := congrArg List.length hextra
        rw [List.length_map, List.length_cons] at h1
        rw [hextra] at hnotExtra
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bRem + (maxAgg - 1) ≠ 0)
        rw [hk]
        simp only [pure_bind, run_bind, run_query, blsPerm_symm_apply]
        rw [eval_fdhLoop_peel g₀ ψ g₁ maxAgg q m0 a H0 rOther B sk hHon mStar pend k (m' :: log) _ _
          (by omega)
          (fun h => (List.mem_cons.mp h).elim (fun he => hnotExtra (he ▸ List.mem_cons_self)) hmLog)
          (fun h => hnotExtra (List.mem_cons_of_mem m' h)), Function.comp_def]
        rw [hextra, List.map_cons, List.sum_cons, ← sub_sub] at hiff
        exact congrArg PMF.pure (decide_eq_decide.mpr hiff.symm)
  · rw [ite_eq_right hcond, ite_eq_right fun ⟨h1, h2, h3, _⟩ => hcond ⟨h1, h2, h3⟩]
    simp only [pure_bind, run_pure, ProbComp.eval_pure]
    exact eval_fdhCont_abort g₀ ψ g₁ maxAgg q m0 a H0 rOther B sk hHon m0 _ log

/-- Exact distributional equivalence between `saltedAggLoop` under `aggAssemble` and `saltedFdhLoop`
driven by `aggToFdh`. -/
public theorem eval_aggLoop_eq_fdhCont [DecidableEq Salt] [DecidableEq G₁] [DecidableEq M]
    [DecidableEq G₀] [DecidableEq Gₜ] {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    {ψ : G₁ →ₗ[F] G₀} (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (maxAgg q : ℕ) (m0 : M) (a : Salt) (H0 : Salt × SaltedAggEntry G₁ M → G₀)
    (rOther : SaltedAggEntry G₁ M → F) (hHon : Unit × M → G₀) (sk : Fˣ)
    (B : SaltedAggOnline G₁ Salt M G₀ State) :
    ∀ (bRem : ℕ) (signedLog : List (M × G₀)) (bReply : Option (State × G₀)),
      (∀ p ∈ signedLog, p.2 = (sk : F) • hHon ((), p.1)) →
      ProbComp.eval ((saltedAggLoop pair g₁ maxAgg (sk : F) a B bRem
          (signedLog.map Prod.fst) bReply).run fun x =>
            pure (aggAssemble g₀ ((sk : F) • g₁) a H0 rOther hHon x)) =
        ProbComp.eval ((aggStepToFdh g₀ ψ ((sk : F) • g₁) maxAgg m0 a H0 rOther B bRem signedLog
            bReply >>= fun
          | .forge m sig => ProbOracleComp.query ((), m) >>= fun y =>
              pure (decide (m ∉ signedLog.map Prod.fst ∧ sig.salt = () ∧
                blsPerm sk sig.preimage = y))
          | .sign m st' => match bRem + (maxAgg - 1) with
            | 0 => pure false
            | k + 1 => ProbOracleComp.query ((), m) >>= fun y =>
                saltedFdhLoop blsPerm sk () (aggToFdh g₀ ψ g₁ maxAgg q m0 a H0 rOther B)
                  k (m :: signedLog.map Prod.fst) (some (st', ⟨(), (blsPerm sk).symm y⟩))).run
          fun u => pure (hHon u))
  | bRem, signedLog, bReply, hinv => by
    rw [saltedAggLoop, aggStepToFdh, bind_assoc, run_bind, run_bind, run_simulate_aggRoHandler,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | forge items sig =>
      exact eval_aggForge_eq_fdhCont hpair hψ maxAgg q m0 a H0 rOther hHon sk B bRem hinv items sig
    | sign m st' =>
      cases bRem with
      | zero =>
        simp only [pure_bind, run_pure, ProbComp.eval_pure]
        exact eval_fdhCont_abort g₀ ψ g₁ maxAgg q m0 a H0 rOther B sk hHon m _ _
      | succ bRem' =>
        rw [show bRem' + 1 + (maxAgg - 1) = (bRem' + (maxAgg - 1)) + 1 by omega]
        simp only [pure_bind, run_bind, run_query, aggAssemble, ne_eq, not_true_eq_false,
          ↓reduceIte, blsPerm_symm_apply]
        rw [saltedFdhLoop, aggToFdh]
        refine (eval_aggLoop_eq_fdhCont hpair hψ maxAgg q m0 a H0 rOther hHon sk B bRem'
          ((m, (sk : F) • hHon ((), m)) :: signedLog) (some (st', (sk : F) • hHon ((), m)))
          fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ rfl) (hinv p)).trans ?_
        congr 3
        funext resp'
        cases resp' with
        | forge _ _ => rfl
        | sign _ _ => cases (bRem' + (maxAgg - 1)) <;> rfl

end Adapter

end Cslib.Crypto.AIROM.SaltedAggregateSig
