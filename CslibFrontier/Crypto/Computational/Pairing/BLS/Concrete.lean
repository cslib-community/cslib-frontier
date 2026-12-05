/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security and sharpness for BLS signatures

Concrete finite-resource bounds (`Game.SuccWithin`) and sharpness attacks for Boneh–Lynn–Shacham
signatures ([BonehShoup2023], Section 15.5), building on
`CslibFrontier/Crypto/Computational/Pairing/BLS.lean` and
`CslibFrontier/Crypto/Computational/Pairing/BLSSecurity.lean`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.blsTyped_sufCma_succWithin_iff_eufCma_succWithin` and
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNative_sufCma_succWithin_iff_eufCma_succWithin`:
  concrete SUF-CMA / EUF-CMA equivalences for typed and native BLS over arbitrary `{Within}`.
* `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeEufCma_succWithin_of_typed` and
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeSufCma_succWithin_of_typed`: concrete
  native-to-typed BLS reductions with exact `1 / 2 ^ n` key-sampling loss over arbitrary `{Within}`.
* `Cslib.Crypto.PairingGroupFamily.blsTypedEufCma_zeroSign_succWithin_of_coCdh`,
  `Cslib.Crypto.PairingGroupFamily.blsTypedSufCma_zeroSign_succWithin_of_coCdh`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeEufCma_zeroSign_succWithin_of_coCdh`, and
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeSufCma_zeroSign_succWithin_of_coCdh`:
  concrete abort-free Co-CDH reductions for zero-signing-query BLS forgers over arbitrary
  `{Within}` with exact `(maxQro n r + 1)` loss (plus `1 / 2 ^ n` for native schemes).
* `Cslib.Crypto.DecodablePairingGroupFamily.blsNative_eufCma_of_coCdh_succWithin` and
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNative_sufCma_of_coCdh_succWithin`: concrete-to-
  asymptotic recovery of `EUFCMA` and `SUFCMA`.
* Exact lower bounds and `= 1` attacks over arbitrary `{Within}`: `0`-query zero-signature guesser
  (`1 / q`), zero-secret-key EUF-CMA forgery (`= 1`), two-signer rogue-key aggregate forgery
  (`= 1`), and collapsed-hash EUF-CMA forgery (`= 1`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5 (pp. 627–635).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability
open scoped ENNReal NNReal

namespace PairingGroupFamily

open Protocols.ROMSignature

/-- Setup-lifted EUF-CMA game for the typed BLS scheme `P.blsTypedROMScheme`. -/
noncomputable def blsTypedEufCmaGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => eufCmaGame (P.blsTypedROMScheme d) (A n d)

/-- Setup-lifted SUF-CMA game for the typed BLS scheme `P.blsTypedROMScheme`. -/
noncomputable def blsTypedSufCmaGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => sufCmaGame (P.blsTypedROMScheme d) (A n d)

/-- Typed BLS SUF-CMA and EUF-CMA define identical games after setup. -/
theorem blsTypedSufCmaGame_eq_eufCmaGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) :
    P.blsTypedSufCmaGame setup A n = P.blsTypedEufCmaGame setup A n := by
  simp only [blsTypedSufCmaGame, blsTypedEufCmaGame,
    P.sufCmaGame_blsTypedROMScheme_eq_eufCmaGame]

/-- Concrete equivalence between typed BLS SUF-CMA and EUF-CMA over arbitrary `{Within}`. -/
theorem blsTyped_sufCma_succWithin_iff_eufCma_succWithin (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → (d : P.G₀.Desc) →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (P.blsTypedSufCmaGame setup) Within ε ↔
      Game.SuccWithin (P.blsTypedEufCmaGame setup) Within ε := by
  simp only [Game.SuccWithin, P.blsTypedSufCmaGame_eq_eufCmaGame]

/-- Typed BLS forger whose private coins come from an explicit `ProbComp` sampler and whose signing
and hash query caps `(Qs n, Qro n)` are tracked explicitly. -/
structure BLSTypedProbForger (P : PairingGroupFamily) where
  /-- The forger's private coin type. -/
  Coins : ℕ → P.G₀.Desc → Type
  /-- Efficiently samplable private coins. -/
  coins : (n : ℕ) → (d : P.G₀.Desc) → ProbComp (Coins n d)
  /-- Forger oracle program taking `pk ∈ G₁` and private coins. -/
  forge : (n : ℕ) → (d : P.G₀.Desc) → P.G₁.Carrier d → Coins n d →
    OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d)
  /-- Signing query cap per security parameter. -/
  Qs : ℕ → ℕ
  /-- Random-oracle query cap per security parameter. -/
  Qro : ℕ → ℕ

/-- View a `BLSTypedProbForger` at `(n, d)` as a `Forger`. -/
noncomputable def BLSTypedProbForger.toForger {P : PairingGroupFamily} (F : BLSTypedProbForger P)
    (n : ℕ) (d : P.G₀.Desc) :
    Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  Coins := F.Coins n d
  coins := ProbComp.eval (F.coins n d)
  forge := F.forge n d

/-- One deterministic step of the zero-signing-query banked hash table. -/
def zsStep {H : Type} (val : H) (q : List Bool)
    (st : List (List Bool × (H × ℕ)) × ℕ) : H × (List (List Bool × (H × ℕ)) × ℕ) :=
  match st.1.lookup q with
  | some entry => (entry.1, (st.1, st.2 + 1))
  | none => (val, ((q, (val, st.2)) :: st.1, st.2 + 1))

/-- Deterministic indexed hash-table handler for zero-signing-query BLS reductions. -/
def zsStepHandler {H : Type} (fallback : H) (vals : List H) (q : List Bool) :
    StateT (List (List Bool × (H × ℕ)) × ℕ) Id H :=
  fun st => zsStep (vals.getD st.2 fallback) q st

/-- Reduce a zero-signing-query BLS forger program plus its verification hash call to a single
random-oracle program returning `((msg, sig), H(msg))`. -/
def zeroSignRoProg {H : Type} [Zero H]
    (p : OracleComp (ForgerSpec (List Bool) (List Bool) H H) (List Bool × H)) :
    OracleComp (fun _ : List Bool => H) ((List Bool × H) × H) := do
  let msig ← OracleComp.interpret
    (OracleComp.sumHandler (fun _ => pure 0) (fun q => OracleComp.query q)) p
  let h ← OracleComp.query msig.1
  return (msig, h)

private theorem isQueryBounded_zeroSign_inner {H : Type} [Zero H]
    {p : OracleComp (ForgerSpec (List Bool) (List Bool) H H) (List Bool × H)} {Qro : ℕ}
    (hp : OracleComp.IsCostBounded hashCost p Qro) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun _ => pure 0) (fun q => OracleComp.query q)) p).IsQueryBounded
      Qro := by
  induction hp with
  | pure a m => exact .pure a m
  | liftBind q cont m _ ih =>
    cases q with
    | inl x =>
      simp only [hashCost, Nat.add_zero, OracleComp.interpret_bind, OracleComp.interpret_query,
        pure_bind]
      exact ih 0
    | inr x =>
      simp only [hashCost, OracleComp.interpret_bind, OracleComp.interpret_query]
      exact .liftBind x _ m ih

private theorem isQueryBounded_zeroSignRoProg {H : Type} [Zero H]
    {p : OracleComp (ForgerSpec (List Bool) (List Bool) H H) (List Bool × H)} {Qro : ℕ}
    (hp : OracleComp.IsCostBounded hashCost p Qro) :
    (zeroSignRoProg p).IsQueryBounded (Qro + 1) := by
  refine ((isQueryBounded_zeroSign_inner hp).bind fun msig =>
    (OracleComp.IsCostBounded.query msig.1).bind fun h =>
      OracleComp.IsCostBounded.pure (msig, h) 0).mono (by omega)

private theorem interpret_zeroSignRoProg_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (α : ZMod (P.G₀.order d))
    {p : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d)}
    (hp : OracleComp.IsCostBounded signingCost p 0) (cache : List (List Bool × P.G₀.Carrier d)) :
    (((OracleComp.interpret (handler (P.blsTypedROMScheme d) α) p).run (cache, [])).bind
        fun forged =>
          ((OracleComp.interpret (oracle (P.G₀.Carrier d))
            ((P.blsTypedROMScheme d).verify (α • P.G₁.generator d) forged.1.1 forged.1.2)).run
            forged.2.1).bind fun verified =>
              PMF.pure (verified.1 && !(forged.2.2.contains forged.1.1))) =
      ((OracleComp.interpret (oracle (P.G₀.Carrier d)) (zeroSignRoProg p)).run cache).map
        fun ((msig, h), _) =>
          decide (P.pair d h (α • P.G₁.generator d) = P.pair d msig.2 (P.G₁.generator d)) := by
  induction p using OracleComp.induction generalizing cache with
  | pure msig =>
    simp only [zeroSignRoProg, blsTypedROMScheme, interp_norm, List.contains_nil,
      Bool.not_false, Bool.and_true, pmf_norm]
  | query_bind q cont ih =>
    rw [show PFunctor.FreeM.bind (OracleComp.query q) cont = PFunctor.FreeM.liftBind q cont
          from rfl,
      OracleComp.IsCostBounded.liftBind_iff] at hp
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl m => exact absurd hp.1 (by simp [signingCost])
    | inr x =>
      simp only [zeroSignRoProg, interp_norm, handler]
      dsimp only [StateT.run]
      simp only [pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨h, c'⟩ _ => ?_
      have hih := ih h (hp.2 h) c'
      simp only [zeroSignRoProg, interp_norm, pmf_norm, PMF.map_bind] at hih
      dsimp only [StateT.run] at hih
      exact hih

private theorem zsStepHandler_eq_withSampleList {H γ : Type} (fallback : H) (all : List H)
    (prog : OracleComp (fun _ : List Bool => H) γ) (table : List (List Bool × (H × ℕ)))
    (k : ℕ) :
    PMF.pure ((OracleComp.interpret (zsStepHandler fallback all) prog).run (table, k)) =
      ((OracleComp.interpret (OracleComp.withSampleList (spec := fun _ : List Bool => H)
          (m := PMF) fallback fun val q st => PMF.pure (zsStep val q st))
        prog).run ((table, k), all.drop k)).map fun (a, st, _) => (a, st) := by
  induction prog using OracleComp.induction generalizing table k with
  | pure a => simp only [interp_norm, pmf_norm]; rfl
  | query_bind q cont ih =>
    have hbind : PFunctor.FreeM.bind (OracleComp.query (spec := fun _ : List Bool => H) q) cont =
        (OracleComp.query q >>= cont) := rfl
    rw [hbind]
    have hhead : (all.drop k).headD fallback = all.getD k fallback := by
      rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
    simp only [interp_norm]
    dsimp only [zsStepHandler, OracleComp.withSampleList, StateT.run]
    simp only [pmf_norm, hhead, List.tail_drop]
    cases hlook : table.lookup q <;>
      simp only [zsStep, hlook, pmf_norm] <;> exact ih _ _ (k + 1)

private theorem interpret_online_zsStep_eq_oracle {H γ : Type} [Fintype H] [Nonempty H]
    (prog : OracleComp (fun _ : List Bool => H) γ)
    (table : List (List Bool × (H × ℕ))) (k : ℕ) :
    ((OracleComp.interpret (m := StateT (List (List Bool × (H × ℕ)) × ℕ) PMF)
        (fun q st => (PMF.uniformOfFintype H).bind fun val => PMF.pure (zsStep val q st))
        prog).run (table, k)).map
      (fun (a, st) => (a, st.1.map fun (key, v, _) => (key, v))) =
      (OracleComp.interpret (oracle H) prog).run (table.map fun (key, v, _) => (key, v)) := by
  induction prog using OracleComp.induction generalizing table k with
  | pure a => simp [interp_norm, pmf_norm]
  | query_bind q cont ih =>
    have hbind : PFunctor.FreeM.bind (OracleComp.query (spec := fun _ : List Bool => H) q) cont =
        (OracleComp.query q >>= cont) := rfl
    rw [hbind]
    simp only [interp_norm, pmf_norm]
    have hlook := (List.lookup_beq_congr List.instBEq instBEqOfDecidableEq q _).symm.trans
      (List.lookup_map_snd table Prod.fst q)
    cases htab : table.lookup q with
    | some entry =>
      simp only [htab] at hlook
      rw [run_oracle_of_lookup_eq_some hlook]
      dsimp only [StateT.run]
      simp only [zsStep, htab, pmf_norm, PMF.bind_const]
      exact ih entry.1 table (k + 1)
    | none =>
      simp only [htab] at hlook
      rw [run_oracle_of_lookup_eq_none hlook]
      dsimp only [StateT.run]
      simp only [zsStep, htab, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun val _ => ih val ((q, (val, k)) :: table) (k + 1)

private theorem run_interpret_oracle_map_fst_eq_iid_zsStep {H γ : Type} [Fintype H] [Nonempty H]
    (fallback : H) {prog : OracleComp (fun _ : List Bool => H) γ} {K : ℕ}
    (hprog : prog.IsQueryBounded K) :
    ((OracleComp.interpret (oracle H) prog).run []).map Prod.fst =
      (PMF.iid (PMF.uniformOfFintype H) K).map fun hs =>
        ((OracleComp.interpret (zsStepHandler fallback (List.ofFn hs)) prog).run ([], 0)).1 := by
  have hon := congrArg (PMF.map Prod.fst) (interpret_online_zsStep_eq_oracle prog [] 0)
  have hpre := congrArg (PMF.map Prod.fst) (hprog.run_interpret_presample
    (PMF.uniformOfFintype H) fallback (fun val q st => PMF.pure (zsStep val q st)) ([], 0))
  simp only [List.map_nil, pmf_norm] at hon hpre
  rw [← hon, ← hpre]
  refine PMF.bind_congr_on_support _ _ _ fun hs _ => ?_
  have hdet := congrArg (PMF.map Prod.fst)
    (zsStepHandler_eq_withSampleList fallback (List.ofFn hs) prog [] 0)
  simpa only [List.drop_zero, pmf_norm] using hdet.symm

private def ZsInv {H : Type} (fallback : H) (vals : List H)
    (table : List (List Bool × (H × ℕ))) (cnt : ℕ) : Prop :=
  ∀ q h i, table.lookup q = some (h, i) → i < cnt ∧ h = vals.getD i fallback

private theorem zsStep_inv_step {H : Type} (fallback : H) (vals : List H) (x : List Bool)
    {table : List (List Bool × (H × ℕ))} {cnt : ℕ} (hinv : ZsInv fallback vals table cnt) :
    let r := zsStepHandler fallback vals x (table, cnt)
    ZsInv fallback vals r.2.1 r.2.2 ∧
      (∃ i, r.2.1.lookup x = some (r.1, i) ∧ r.1 = vals.getD i fallback ∧ i < cnt + 1) ∧
      r.2.2 = cnt + 1 := by
  dsimp only [zsStepHandler, zsStep]
  cases hlook : table.lookup x with
  | some entry =>
    have hlt := hinv x entry.1 entry.2 hlook
    refine ⟨fun q h i hq => ⟨Nat.lt_succ_of_lt (hinv q h i hq).1, (hinv q h i hq).2⟩,
      ⟨entry.2, hlook, hlt.2, Nat.lt_succ_of_lt hlt.1⟩, rfl⟩
  | none =>
    refine ⟨fun q h i hq => ?_, ⟨cnt, by simp, rfl, Nat.lt_succ_self _⟩, rfl⟩
    rw [List.lookup_cons_eq_ite] at hq
    split_ifs at hq with heq
    · cases hq; exact ⟨Nat.lt_succ_self _, rfl⟩
    · exact ⟨Nat.lt_succ_of_lt (hinv q h i hq).1, (hinv q h i hq).2⟩

private theorem zsStep_inv_of_isQueryBounded {H γ : Type} (fallback : H) (vals : List H)
    {prog : OracleComp (fun _ : List Bool => H) γ} {B : ℕ} (hprog : prog.IsQueryBounded B)
    (table : List (List Bool × (H × ℕ))) (cnt : ℕ) (hinv : ZsInv fallback vals table cnt) :
    let r := (OracleComp.interpret (zsStepHandler fallback vals) prog).run (table, cnt)
    ZsInv fallback vals r.2.1 r.2.2 ∧ r.2.2 ≤ cnt + B := by
  induction hprog generalizing table cnt with
  | pure a B => exact ⟨hinv, Nat.le_add_right cnt B⟩
  | liftBind x cont B _ ih =>
    obtain ⟨hstep_inv, _, hcnt⟩ := zsStep_inv_step fallback vals x hinv
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    dsimp only [Bind.bind, StateT.run]
    have hih := ih (zsStepHandler fallback vals x (table, cnt)).1
      (zsStepHandler fallback vals x (table, cnt)).2.1
      (zsStepHandler fallback vals x (table, cnt)).2.2 hstep_inv
    dsimp only [StateT.run] at hih
    have hst : (zsStepHandler fallback vals x (table, cnt)).2 =
        ((zsStepHandler fallback vals x (table, cnt)).2.1,
         (zsStepHandler fallback vals x (table, cnt)).2.2) := rfl
    rw [hst]
    exact ⟨hih.1, hih.2.trans (by rw [hcnt]; omega)⟩

private theorem zsStep_zeroSignRoProg_lookup {H : Type} [Zero H] {Qro : ℕ}
    (hs : Fin (Qro + 1) → H)
    {p : OracleComp (ForgerSpec (List Bool) (List Bool) H H) (List Bool × H)}
    (hp : OracleComp.IsCostBounded hashCost p Qro) :
    let res := (OracleComp.interpret (zsStepHandler 0 (List.ofFn hs)) (zeroSignRoProg p)).run
      ([], 0)
    ∃ i : Fin (Qro + 1), res.2.1.lookup res.1.1.1 = some (res.1.2, i.val) ∧ res.1.2 = hs i := by
  let inner := OracleComp.interpret
    (OracleComp.sumHandler (fun _ => pure 0) (fun q => OracleComp.query q)) p
  have hinner : inner.IsQueryBounded Qro := isQueryBounded_zeroSign_inner hp
  have h0 : ZsInv (0 : H) (List.ofFn hs) [] 0 := fun _ _ _ h => by simp at h
  obtain ⟨hinv1, hcnt1⟩ := zsStep_inv_of_isQueryBounded (0 : H) (List.ofFn hs) hinner [] 0 h0
  set r1 := (OracleComp.interpret (zsStepHandler (0 : H) (List.ofFn hs)) inner).run ([], 0)
  obtain ⟨_, ⟨i, hlook, hval, hilt⟩, _⟩ :=
    zsStep_inv_step (0 : H) (List.ofFn hs) r1.1.1 hinv1
  have hi : i < Qro + 1 := lt_of_lt_of_le hilt (Nat.add_le_add_right (by omega) 1)
  have hget : (List.ofFn hs).getD i 0 = hs ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hi]
  have hrun : (OracleComp.interpret (zsStepHandler 0 (List.ofFn hs)) (zeroSignRoProg p)).run
      ([], 0) =
      let s := zsStepHandler 0 (List.ofFn hs) r1.1.1 r1.2
      ((r1.1, s.1), s.2) := by
    simp only [zeroSignRoProg, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind]
    rfl
  refine ⟨⟨i, hi⟩, ?_, ?_⟩
  · rw [hrun]; exact hlook
  · rw [hrun, ← hget]; exact hval

private noncomputable def zsMaskEquiv (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β : ZMod (P.G₀.order d)) {K : ℕ} (iStar : Fin K) :
    (Fin K → ZMod (P.G₀.order d)) ≃ (Fin K → P.G₀.Carrier d) :=
  let e₀ := Equiv.ofBijective _ (P.G₀.smul_generator_bijective d)
  let addβ : ZMod (P.G₀.order d) ≃ ZMod (P.G₀.order d) :=
    { toFun := fun x => β + x
      invFun := fun x => x - β
      left_inv := fun x => add_sub_cancel_left β x
      right_inv := fun x => add_sub_cancel β x }
  Equiv.piCongrRight fun k => if k = iStar then addβ.trans e₀ else e₀

private theorem zsMaskEquiv_apply (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β : ZMod (P.G₀.order d)) {K : ℕ} (iStar : Fin K)
    (rhos : Fin K → ZMod (P.G₀.order d)) (k : Fin K) :
    zsMaskEquiv P d β iStar rhos k =
      if k = iStar then β • P.G₀.generator d + rhos k • P.G₀.generator d
      else rhos k • P.G₀.generator d := by
  dsimp only [zsMaskEquiv, Equiv.piCongrRight, Equiv.coe_fn_mk, Pi.map]
  split_ifs with hk
  · dsimp only [Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.coe_fn_mk]
    rw [add_smul]
  · rfl

private theorem zsMaskEquiv_symm_at_iStar (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β : ZMod (P.G₀.order d)) {K : ℕ} (iStar : Fin K) (hs : Fin K → P.G₀.Carrier d) :
    (zsMaskEquiv P d β iStar).symm hs iStar =
      (Equiv.ofBijective _ (P.G₀.smul_generator_bijective d)).symm (hs iStar) - β := by
  let e₀ := Equiv.ofBijective _ (P.G₀.smul_generator_bijective d)
  have h1 := congrFun ((zsMaskEquiv P d β iStar).apply_symm_apply hs) iStar
  simp only [zsMaskEquiv_apply, ↓reduceIte, ← add_smul] at h1
  have h2 : hs iStar = (e₀.symm (hs iStar)) • P.G₀.generator d :=
    (e₀.apply_symm_apply (hs iStar)).symm
  rw [h2] at h1
  exact eq_sub_of_add_eq' (P.G₀.smul_generator_injective d h1)

private theorem zs_recovery_on_hit (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α β : ZMod (P.G₀.order d)) {K : ℕ} (iStar : Fin K) (hs : Fin K → P.G₀.Carrier d)
    (σ h : P.G₀.Carrier d) (hh : hs iStar = h)
    (hpair : P.pair d h (α • P.G₁.generator d) = P.pair d σ (P.G₁.generator d)) :
    σ - ((zsMaskEquiv P d β iStar).symm hs iStar) • (α • P.G₀.generator d) =
      (α * β) • P.G₀.generator d := by
  let e₀ := Equiv.ofBijective _ (P.G₀.smul_generator_bijective d)
  set γ : ZMod (P.G₀.order d) := e₀.symm (hs iStar)
  have hγ : hs iStar = γ • P.G₀.generator d := (e₀.apply_symm_apply (hs iStar)).symm
  have hσ : σ = (α * γ) • P.G₀.generator d := by
    have hpair' : P.pair d (γ • P.G₀.generator d) (α • P.G₁.generator d) =
        P.pair d (α • (γ • P.G₀.generator d)) (P.G₁.generator d) := by
      simp [map_smul, LinearMap.smul_apply, smul_comm α γ]
    have huniq := P.blsTypedROMScheme_unique d (α • P.G₁.generator d) h σ
      (α • (γ • P.G₀.generator d)) hpair (by simpa only [← hh, hγ] using hpair')
    simpa only [smul_smul] using huniq
  rw [zsMaskEquiv_symm_at_iStar, hσ, smul_smul, ← sub_smul]
  congr 1
  ring

/-- Explicit abort-free Co-CDH adversary induced by a zero-signing-query `BLSTypedProbForger`
with exact `Fin (F.Qro n + 1)` index guessing. -/
noncomputable def BLSTypedProbForger.toZeroSignCoCDHAdversary {P : PairingGroupFamily}
    (F : BLSTypedProbForger P) : P.G₀.CoCDHAdversary P.G₁ :=
  fun n d u₀ u₁ v₀ => do
    let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let K := F.Qro n + 1
    let s ← F.coins n d
    let iStar ← ProbComp.uniform (Fin K)
    let rhos ← OracleComp.replicate K (ProbComp.uniform (ZMod (P.G₀.order d)))
    let hs : Fin K → P.G₀.Carrier d := fun k =>
      if k = iStar then v₀ + rhos.getD k.val 0 • P.G₀.generator d
      else rhos.getD k.val 0 • P.G₀.generator d
    let sig := match (OracleComp.interpret (zsStepHandler 0 (List.ofFn hs))
        (zeroSignRoProg (F.forge n d u₁ s))).run ([], 0) with
      | (((_, s'), _), _) => s'
    return sig - rhos.getD iStar.val 0 • u₀

private theorem coCdhExperiment_toZeroSignCoCDHAdversary_eq (P : PairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (F : BLSTypedProbForger P) (n : ℕ) :
    let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let _ : Nonempty (P.G₀.Carrier d) := ⟨P.G₀.generator d⟩
    ProbComp.eval (Cslib.Crypto.coCdhExperiment (P.G₀.order d) (P.G₀.generator d)
        (P.G₁.generator d) (F.toZeroSignCoCDHAdversary n d)) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (ProbComp.eval (F.coins n d)).bind fun s =>
            (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) (F.Qro n + 1)).bind fun hs =>
              (PMF.uniformOfFintype (Fin (F.Qro n + 1))).map fun iStar =>
                let res := (OracleComp.interpret (zsStepHandler 0 (List.ofFn hs))
                  (zeroSignRoProg (F.forge n d (α • P.G₁.generator d) s))).run ([], 0)
                decide (res.1.1.2 - ((zsMaskEquiv P d β iStar).symm hs iStar) •
                  (α • P.G₀.generator d) = (α * β) • P.G₀.generator d) := by
  let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let _ : Nonempty (P.G₀.Carrier d) := ⟨P.G₀.generator d⟩
  dsimp only [Cslib.Crypto.coCdhExperiment, BLSTypedProbForger.toZeroSignCoCDHAdversary]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun α _ =>
    PMF.bind_congr_on_support _ _ _ fun β _ =>
      PMF.bind_congr_on_support _ _ _ fun s _ => ?_
  have hinner (iStar : Fin (F.Qro n + 1)) :
      (ProbComp.eval (OracleComp.replicate (F.Qro n + 1)
          (ProbComp.uniform (ZMod (P.G₀.order d))))).bind (fun rhos =>
        PMF.pure (decide (
          let hs : Fin (F.Qro n + 1) → P.G₀.Carrier d := fun k =>
            if k = iStar then β • P.G₀.generator d + rhos.getD k.val 0 • P.G₀.generator d
            else rhos.getD k.val 0 • P.G₀.generator d
          let sig := match (OracleComp.interpret (zsStepHandler 0 (List.ofFn hs))
              (zeroSignRoProg (F.forge n d (α • P.G₁.generator d) s))).run ([], 0) with
            | (((_, s'), _), _) => s'
          sig - rhos.getD iStar.val 0 • (α • P.G₀.generator d) =
            (α * β) • P.G₀.generator d))) =
      (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) (F.Qro n + 1)).bind fun hs =>
        PMF.pure (
          let res := (OracleComp.interpret (zsStepHandler 0 (List.ofFn hs))
            (zeroSignRoProg (F.forge n d (α • P.G₁.generator d) s))).run ([], 0)
          decide (res.1.1.2 - ((zsMaskEquiv P d β iStar).symm hs iStar) •
            (α • P.G₀.generator d) = (α * β) • P.G₀.generator d)) := by
    rw [ProbComp.eval_replicate_iid (F.Qro n + 1), ProbComp.eval_uniform, PMF.bind_map]
    rw [PMF.iid_uniformOfFintype, PMF.iid_uniformOfFintype]
    refine PMF.uniformOfFintype_bind_bijective (zsMaskEquiv P d β iStar).bijective fun rhos => ?_
    have hhs : (fun k : Fin (F.Qro n + 1) =>
        if k = iStar then β • P.G₀.generator d + (List.ofFn rhos).getD k.val 0 • P.G₀.generator d
        else (List.ofFn rhos).getD k.val 0 • P.G₀.generator d) =
        zsMaskEquiv P d β iStar rhos := by
      funext k
      have hget : (List.ofFn rhos).getD k.val 0 = rhos k := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [k.isLt]
      rw [hget, zsMaskEquiv_apply]
    have hgetStar : (List.ofFn rhos).getD iStar.val 0 = rhos iStar := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [iStar.isLt]
    simp only [Function.comp_def, hhs, hgetStar, Equiv.symm_apply_apply]
    rcases (OracleComp.interpret (zsStepHandler 0 (List.ofFn (zsMaskEquiv P d β iStar rhos)))
      (zeroSignRoProg (F.forge n d (α • P.G₁.generator d) s))).run ([], 0) with ⟨⟨⟨_, _⟩, _⟩, _⟩
    rfl
  dsimp only at hinner ⊢
  refine (PMF.bind_congr_on_support _ _ _ fun iStar _ => hinner iStar).trans ?_
  rw [PMF.bind_comm]
  rfl

private theorem eufCmaGame_blsTypedROMScheme_zeroSign_eq (P : PairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (F : BLSTypedProbForger P) (n : ℕ)
    (hcb : (F.toForger n d).CallBounded 0 (F.Qro n)) :
    let _ : Nonempty (P.G₀.Carrier d) := ⟨P.G₀.generator d⟩
    eufCmaGame (P.blsTypedROMScheme d) (F.toForger n d) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (ProbComp.eval (F.coins n d)).bind fun s =>
          (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) (F.Qro n + 1)).map fun hs =>
            let res := (OracleComp.interpret (zsStepHandler 0 (List.ofFn hs))
              (zeroSignRoProg (F.forge n d (α • P.G₁.generator d) s))).run ([], 0)
            decide (P.pair d res.1.2 (α • P.G₁.generator d) =
              P.pair d res.1.1.2 (P.G₁.generator d)) := by
  let _ : Nonempty (P.G₀.Carrier d) := ⟨P.G₀.generator d⟩
  unfold eufCmaGame
  rw [show (P.blsTypedROMScheme d).keyGen =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun α => (α • P.G₁.generator d, α) from rfl]
  simp only [BLSTypedProbForger.toForger, PMF.monad_bind_eq_bind, PMF.bind_map,
    PMF.monad_pure_eq_pure]
  refine PMF.bind_congr_on_support _ _ _ fun α _ =>
    PMF.bind_congr_on_support _ _ _ fun s _ => ?_
  dsimp only
  have hc := hcb (α • P.G₁.generator d) s
  dsimp only [BLSTypedProbForger.toForger] at hc
  have hcontainsMsg := @List.contains_beq_congr (List Bool) List.instBEq _ instBEqOfDecidableEq _
  simp only [← hcontainsMsg]
  rw [interpret_zeroSignRoProg_eq P d α hc.1 []]
  have hqb : (zeroSignRoProg (F.forge n d (α • P.G₁.generator d) s)).IsQueryBounded (F.Qro n + 1) :=
    isQueryBounded_zeroSignRoProg hc.2
  have hpre := run_interpret_oracle_map_fst_eq_iid_zsStep (0 : P.G₀.Carrier d) hqb
  simpa only [PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map fun ⟨⟨_, sig⟩, h⟩ =>
      decide (P.pair d h (α • P.G₁.generator d) = P.pair d sig (P.G₁.generator d))) hpre

private theorem zs_pointwise_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    (F : BLSTypedProbForger P) (n : ℕ) (s : F.Coins n d)
    (hcb : (F.toForger n d).CallBounded 0 (F.Qro n))
    (α β : ZMod (P.G₀.order d)) (hs : Fin (F.Qro n + 1) → P.G₀.Carrier d) :
    let res := (OracleComp.interpret (zsStepHandler 0 (List.ofFn hs))
      (zeroSignRoProg (F.forge n d (α • P.G₁.generator d) s))).run ([], 0)
    (PMF.pure (decide (P.pair d res.1.2 (α • P.G₁.generator d) =
      P.pair d res.1.1.2 (P.G₁.generator d)))) true ≤
      ((F.Qro n : ℝ≥0∞) + 1) *
        ((PMF.uniformOfFintype (Fin (F.Qro n + 1))).map fun iStar =>
          decide (res.1.1.2 - ((zsMaskEquiv P d β iStar).symm hs iStar) •
            (α • P.G₀.generator d) = (α * β) • P.G₀.generator d)) true := by
  intro res
  simp only [PMF.pure_apply, PMF.map_apply]
  by_cases hwin : P.pair d res.1.2 (α • P.G₁.generator d) =
      P.pair d res.1.1.2 (P.G₁.generator d)
  · simp only [hwin, decide_true, ↓reduceIte]
    obtain ⟨i₀, _, hh⟩ := zsStep_zeroSignRoProg_lookup hs (hcb _ s).2
    have hrec : decide (res.1.1.2 - ((zsMaskEquiv P d β i₀).symm hs i₀) •
        (α • P.G₀.generator d) = (α * β) • P.G₀.generator d) = true :=
      decide_eq_true (zs_recovery_on_hit P d α β i₀ hs res.1.1.2 res.1.2 hh.symm hwin)
    have hmul : ((F.Qro n : ℝ≥0∞) + 1) * ((F.Qro n : ℝ≥0∞) + 1)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by positivity) (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,
        ENNReal.one_ne_top⟩)
    refine le_of_eq_of_le hmul.symm ?_
    refine mul_le_mul_of_nonneg_left ?_ (zero_le : 0 ≤ (_ : ℝ≥0∞))
    refine le_trans ?_ (le_tsum _ i₀)
    simp only [hrec, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one, le_refl]
  · simp only [hwin, decide_false]
    exact bot_le

private theorem succProbability_blsTypedROMScheme_zeroSign_le (P : PairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (F : BLSTypedProbForger P) (n : ℕ)
    (hcb : (F.toForger n d).CallBounded 0 (F.Qro n)) :
    let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    eufCmaGame (P.blsTypedROMScheme d) (F.toForger n d) true ≤
      ((F.Qro n : ℝ≥0∞) + 1) *
        (ProbComp.eval (Cslib.Crypto.coCdhExperiment (P.G₀.order d) (P.G₀.generator d)
          (P.G₁.generator d) (F.toZeroSignCoCDHAdversary n d))) true := by
  let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let _ : Nonempty (P.G₀.Carrier d) := ⟨P.G₀.generator d⟩
  have hco := coCdhExperiment_toZeroSignCoCDHAdversary_eq P d F n
  dsimp only at hco ⊢
  rw [eufCmaGame_blsTypedROMScheme_zeroSign_eq P d F n hcb, hco]
  have hβ_const :
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (ProbComp.eval (F.coins n d)).bind fun s =>
          (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) (F.Qro n + 1)).map fun hs =>
            let res := (OracleComp.interpret (zsStepHandler 0 (List.ofFn hs))
              (zeroSignRoProg (F.forge n d (α • P.G₁.generator d) s))).run ([], 0)
            decide (P.pair d res.1.2 (α • P.G₁.generator d) =
              P.pair d res.1.1.2 (P.G₁.generator d))) true =
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun _ =>
          (ProbComp.eval (F.coins n d)).bind fun s =>
            (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) (F.Qro n + 1)).bind fun hs =>
              PMF.pure (
                let res := (OracleComp.interpret (zsStepHandler 0 (List.ofFn hs))
                  (zeroSignRoProg (F.forge n d (α • P.G₁.generator d) s))).run ([], 0)
                decide (P.pair d res.1.2 (α • P.G₁.generator d) =
                  P.pair d res.1.1.2 (P.G₁.generator d)))) true := by
    refine congrArg (· true) (PMF.bind_congr_on_support _ _ _ fun α _ => ?_)
    exact (PMF.bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order d))) _).symm
  rw [hβ_const]
  simp only [PMF.bind_apply]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun α => ?_
  rw [mul_left_comm ((F.Qro n : ℝ≥0∞) + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le : 0 ≤ (_ : ℝ≥0∞))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun β => ?_
  rw [mul_left_comm ((F.Qro n : ℝ≥0∞) + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le : 0 ≤ (_ : ℝ≥0∞))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun s => ?_
  rw [mul_left_comm ((F.Qro n : ℝ≥0∞) + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le : 0 ≤ (_ : ℝ≥0∞))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun hs => ?_
  rw [mul_left_comm ((F.Qro n : ℝ≥0∞) + 1)]
  exact mul_le_mul_of_nonneg_left (zs_pointwise_le P d F n s hcb α β hs)
    (zero_le : 0 ≤ (_ : ℝ≥0∞))

/-- **Concrete abort-free Co-CDH reduction for zero-signing-query typed BLS EUF-CMA**: over
arbitrary `{WithinAdv}` and `{WithinForger}`, if every target forger makes `0` signing queries and
at most `maxQro n r` hash queries, EUF-CMA success is at most `(maxQro n r + 1) * ε n r`. -/
theorem blsTypedEufCma_zeroSign_succWithin_of_coCdh {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    {WithinAdv : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {WithinForger : ℕ → Resource → BLSTypedProbForger P → Prop}
    {ε : ℕ → Resource → ℝ≥0} {maxQro : ℕ → Resource → ℕ}
    (hcoCdh : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) WithinAdv ε)
    (hzero : ∀ n r F, WithinForger n r F →
      F.Qro n ≤ maxQro n r ∧
        (∀ d ∈ (setup n).support, (F.toForger n d).CallBounded 0 (F.Qro n)) ∧
        WithinAdv n r F.toZeroSignCoCDHAdversary) :
    Game.SuccWithin (fun F n => P.blsTypedEufCmaGame setup (fun m d => F.toForger m d) n)
      WithinForger (fun n r => ((maxQro n r : ℝ≥0) + 1) * ε n r) := by
  intro n r F hw
  obtain ⟨hqro, hcb, hadv⟩ := hzero n r F hw
  have hco := hcoCdh n r F.toZeroSignCoCDHAdversary hadv
  apply ENNReal.coe_le_coe.mp
  rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_natCast,
    Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  change (P.blsTypedEufCmaGame setup (fun m d => F.toForger m d) n) true ≤ _
  have hsum : (P.blsTypedEufCmaGame setup (fun m d => F.toForger m d) n) true ≤
      ((F.Qro n : ℝ≥0∞) + 1) * P.G₀.coCdhGame P.G₁ setup F.toZeroSignCoCDHAdversary n true := by
    simp only [blsTypedEufCmaGame, PrimeOrderGroupFamily.coCdhGame, Game.withSetup,
      PMF.bind_apply, ← ENNReal.tsum_mul_left]
    simp_rw [mul_left_comm ((F.Qro n : ℝ≥0∞) + 1)]
    exact Probability.PMF.tsum_mul_mono_support (setup n) fun d hd =>
      succProbability_blsTypedROMScheme_zeroSign_le P d F n (hcb d hd)
  refine hsum.trans ?_
  have hq : (F.Qro n : ℝ≥0∞) + 1 ≤ (maxQro n r : ℝ≥0∞) + 1 := by
    exact_mod_cast Nat.succ_le_succ hqro
  have hco' : P.G₀.coCdhGame P.G₁ setup F.toZeroSignCoCDHAdversary n true ≤ (ε n r : ℝ≥0∞) := by
    rw [Game.succProbability, ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hco
    exact hco
  exact mul_le_mul' hq hco'

/-- **Concrete abort-free Co-CDH reduction for zero-signing-query typed BLS SUF-CMA**, inheriting
the exact `(maxQro n r + 1) * ε n r` bound via unique signatures. -/
theorem blsTypedSufCma_zeroSign_succWithin_of_coCdh {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    {WithinAdv : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {WithinForger : ℕ → Resource → BLSTypedProbForger P → Prop}
    {ε : ℕ → Resource → ℝ≥0} {maxQro : ℕ → Resource → ℕ}
    (hcoCdh : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) WithinAdv ε)
    (hzero : ∀ n r F, WithinForger n r F →
      F.Qro n ≤ maxQro n r ∧
        (∀ d ∈ (setup n).support, (F.toForger n d).CallBounded 0 (F.Qro n)) ∧
        WithinAdv n r F.toZeroSignCoCDHAdversary) :
    Game.SuccWithin (fun F n => P.blsTypedSufCmaGame setup (fun m d => F.toForger m d) n)
      WithinForger (fun n r => ((maxQro n r : ℝ≥0) + 1) * ε n r) := by
  simpa only [blsTypedSufCmaGame_eq_eufCmaGame] using
    blsTypedEufCma_zeroSign_succWithin_of_coCdh hcoCdh hzero

/-! ### Concrete-to-asymptotic recovery -/

/-- Recover asymptotic `CoCDH` from any concrete `Game.SuccWithin` bound on `coCdhGame` along
negligible schedules covering every uniform strict-PPT adversary. -/
theorem coCdh_of_succWithin {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {Resource : Type*} {Within : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) Within ε)
    (hsched : ∀ A : P.G₀.CoCDHAdversary P.G₁, A.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    P.G₀.CoCDH P.G₁ setup :=
  (h.indistinguishable_pure_false PolyResource hsched hneg).negligible_succProbability

/-- Along any schedule where `(maxQro n (r n) + 1) * ε n (r n)` is negligible, typed BLS EUF-CMA
success is negligible. -/
theorem blsTypedEufCma_negligible_of_zeroSign_succWithin {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*} {Within : ℕ → Resource → BLSTypedProbForger P → Prop}
    {ε : ℕ → Resource → ℝ≥0} {maxQro : ℕ → Resource → ℕ}
    (h : Game.SuccWithin (fun F n => P.blsTypedEufCmaGame setup (fun m d => F.toForger m d) n)
      Within (fun n r => ((maxQro n r : ℝ≥0) + 1) * ε n r))
    (F : BLSTypedProbForger P) (r : ℕ → Resource) (hw : ∀ n, Within n (r n) F)
    (hneg : Negligible fun n => ((maxQro n (r n) : ℝ≥0) + 1) * ε n (r n)) :
    Negligible fun n =>
      Game.succProbability (P.blsTypedEufCmaGame setup (fun m d => F.toForger m d) n) :=
  negligible_of_le hneg fun n => h n (r n) F (hw n)

end PairingGroupFamily

namespace DecodablePairingGroupFamily

open PairingGroupFamily Protocols.ROMSignature

/-- Concrete equivalence between SUF-CMA and EUF-CMA for `blsNativeROMScheme` over arbitrary
resource predicates `{Within}`. -/
theorem blsNative_sufCma_succWithin_iff_eufCma_succWithin (P : DecodablePairingGroupFamily)
    (desc : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (desc n))]
    {Resource : Type*}
    (Within : ℕ → Resource → (List Bool → WordOracleComp Bool (List Bool × List Bool)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (fun A n => wordSufCmaGame
        ⟨P.G₀.encode (desc n), P.G₀.encode_injective _⟩ (P.blsNativeROMScheme n (desc n)) A)
      Within ε ↔
    Game.SuccWithin (fun A n => wordEufCmaGame
        ⟨P.G₀.encode (desc n), P.G₀.encode_injective _⟩ (P.blsNativeROMScheme n (desc n)) A)
      Within ε := by
  simp only [Game.SuccWithin, P.wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame]

/-- Setup-lifted EUF-CMA game for the native word-level BLS scheme `P.blsNativeROMScheme`. -/
noncomputable def blsNativeEufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => eufCmaGame (P.blsNativeROMScheme n d) (A n d)

/-- Setup-lifted SUF-CMA game for the native word-level BLS scheme `P.blsNativeROMScheme`. -/
noncomputable def blsNativeSufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) : Game :=
  (setup n).bind fun d => sufCmaGame (P.blsNativeROMScheme n d) (A n d)

/-- Lift a native word-level BLS forger `A` to a typed BLS forger by encoding public keys and
signing-oracle responses and decoding the candidate forgery signature via `P.decode₀`. -/
noncomputable def blsNativeDecodedForger (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) :
    Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  Coins := A.Coins
  coins := A.coins
  forge u s :=
    Prod.map id (fun sigWord => (P.decode₀ d sigWord).getD 0) <$>
      OracleComp.interpret
        (OracleComp.sumHandler
          (fun msg => P.G₀.encode d <$>
            OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
              (P.G₀.Carrier d) (P.G₀.Carrier d)) (Sum.inl msg))
          (fun q => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
              (P.G₀.Carrier d) (P.G₀.Carrier d)) (Sum.inr q)))
        (A.forge (P.G₁.encode d u) s)

/-- Decoding a native word-level BLS forger preserves signing and hash query caps. -/
theorem callBounded_blsNativeDecodedForger (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (P.blsNativeDecodedForger d A).CallBounded Qs Qro := by
  intro u s
  let route : (q : List Bool ⊕ List Bool) →
      OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
        (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q) :=
    OracleComp.sumHandler
      (fun msg => P.G₀.encode d <$> OracleComp.query (Sum.inl msg))
      (fun q => OracleComp.query (Sum.inr q))
  have hroute (cost : List Bool ⊕ List Bool → ℕ) (q : List Bool ⊕ List Bool) :
      OracleComp.IsCostBounded cost (route q) (cost q) := by
    cases q
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
    · exact .query _
  exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (.interpret (hroute _) (hA _ s).1),
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (.interpret (hroute _) (hA _ s).2)⟩

private theorem blsNativeROMScheme_sign_verifies_conc (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (α : ZMod (P.G₀.order d)) (m : List Bool)
    (cache : List (List Bool × P.G₀.Carrier d))
    (res : List Bool × List (List Bool × P.G₀.Carrier d))
    (hres : res ∈ ((OracleComp.interpret (oracle (P.G₀.Carrier d))
      ((P.blsNativeROMScheme n d).sign (P.G₁.toFamily.encScalar d α) m ())).run cache).support) :
    ∃ h, @List.lookup _ _ instBEqOfDecidableEq m res.2 = some h ∧
      (P.isElem₀ (d, res.1) &&
        decide (P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d (α • P.G₁.generator d)) =
          P.pairEncoded (d, res.1, P.G₁.encode d (P.G₁.generator d)))) = true := by
  have hsk : (Turing.MultiTapeTM.ofBits (P.G₁.toFamily.encScalar d α) : ZMod (P.G₀.order d)) = α :=
    (congrArg Nat.cast (Turing.MultiTapeTM.Decoder.nat.decode_enc α.val)).trans
      (ZMod.natCast_zmod_val α)
  supp_cases hres [blsNativeROMScheme, interp_norm] with ⟨r, hr, rfl⟩
  refine ⟨r.1, lookup_of_mem_support_oracle hr, ?_⟩
  simp only [isElem₀, P.G₀.smul_encode, hsk, P.pairEncoded_encode, map_smul,
    LinearMap.smul_apply, decide_true, Bool.and_true]
  exact DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (α • r.1)

private theorem blsNative_sufCma_worldRealize_eq_eufCma
    (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (α : ZMod (P.G₀.order d))
    (forger : ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
      (List Bool × List Bool)) :
    Interactive.World.eval (world (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d α))
      (worldRealize (P.blsNativeROMScheme n d) (P.G₁.encode d (α • P.G₁.generator d)) forger
        (fun verified msig pairs => verified && !pairs.contains msig)) =
    Interactive.World.eval (world (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d α))
      (worldRealize (P.blsNativeROMScheme n d) (P.G₁.encode d (α • P.G₁.generator d)) forger
        (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg)) := by
  let pred : P.G₀.Carrier d → List Bool → Bool := fun h sig =>
    P.isElem₀ (d, sig) &&
      decide (P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d (α • P.G₁.generator d)) =
        P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d)))
  rw [eval_world_worldRealize, eval_world_worldRealize]
  simp only [pmf_norm]
  have hlogged :
      ∀ res ∈ (ProbOracleComp.runWith
          (forgerWorldImpl (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d α))
          (runLoggedForger forger) []).support,
        ∀ p ∈ res.1.2, ∃ d₀, res.2.lookup p.1 = some d₀ ∧ pred d₀ p.2 = true := by
    intro res hres
    supp_cases hres [runLoggedForger, ProbOracleComp.runWith_run_interpret] with
      ⟨⟨msig, pairs, cache⟩, hmem, rfl⟩
    refine ProbOracleComp.runWith_invariant _
      (fun st : List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier d) =>
        ∀ p ∈ st.1, ∃ d₀, st.2.lookup p.1 = some d₀ ∧ pred d₀ p.2 = true)
      (fun q state hs a st' hstep => ?_) forger ([], []) (fun _ h => by cases h)
      msig (pairs, cache) hmem
    rcases q with m | x
    · supp_cases hstep [logSigning, StateT.run, forgerWorldImpl, runWith_norm] with
        ⟨_, ⟨⟨sig, cache₁⟩, ⟨coins, _, hsig⟩, rfl⟩, ⟨rfl, rfl⟩⟩
      rintro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · dsimp only
        rw [List.lookup_beq_congr List.instBEq instBEqOfDecidableEq m cache₁]
        exact P.blsNativeROMScheme_sign_verifies_conc n d α m state.2 (sig, cache₁) hsig
      · obtain ⟨d₀, hd₀, hpred⟩ := hs p hp
        rw [List.lookup_beq_congr List.instBEq instBEqOfDecidableEq p.1 cache₁]
        rw [List.lookup_beq_congr List.instBEq instBEqOfDecidableEq p.1 state.2] at hd₀
        exact ⟨d₀, (interpret_oracle_mono_and_replay
          ((P.blsNativeROMScheme n d).sign _ m coins) hsig).1 p.1 d₀ hd₀, hpred⟩
    · supp_cases hstep
        [logSigning, StateT.run, forgerWorldImpl, OracleComp.sumHandler, runWith_norm]
        with ⟨_, ⟨⟨d₀, cache₁⟩, hd₀, rfl⟩, ⟨rfl, rfl⟩⟩
      rintro p hp
      obtain ⟨dp, hdp, hpred⟩ := hs p hp
      rw [List.lookup_beq_congr List.instBEq instBEqOfDecidableEq p.1 cache₁]
      rw [List.lookup_beq_congr List.instBEq instBEqOfDecidableEq p.1 state.2] at hdp
      exact ⟨dp, (lookup_mono_of_mem_support_oracle hd₀).1 p.1 dp hdp, hpred⟩
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨msg, sig⟩, pairs⟩, cache⟩ hmem => ?_
  refine PMF.bind_congr_on_support _ _ _ fun verified hver => ?_
  supp_cases hver [blsNativeROMScheme, interp_norm] with ⟨⟨h, cache'⟩, hd, rfl⟩
  cases hpred : pred h sig
  · dsimp only [pred] at hpred
    simp only [hpred, Bool.false_and]
  · dsimp only [pred] at hpred
    simp only [hpred, Bool.true_and]
    congr 2
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_map, Prod.exists]
    refine ⟨fun hm => ⟨msg, sig, hm, rfl⟩, ?_⟩
    rintro ⟨m', sig₀, hpMem, rfl⟩
    obtain ⟨d₀, hd₀, hpred₀⟩ := hlogged _ hmem (m', sig₀) hpMem
    rw [List.lookup_beq_congr List.instBEq instBEqOfDecidableEq m' cache] at hd₀
    supp_cases hd [run_oracle_of_lookup_eq_some hd₀]
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hpred hpred₀
    simpa only [P.blsNativeROMScheme_unique_of_canonical d (α • P.G₁.generator d) h sig sig₀
      hpred hpred₀] using hpMem

/-- Native BLS SUF-CMA and EUF-CMA `Forger` games define identical games after setup. -/
theorem blsNativeSufCmaGame_eq_eufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (A : ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
    (n : ℕ) :
    P.blsNativeSufCmaGame setup A n = P.blsNativeEufCmaGame setup A n := by
  refine congrArg ((setup n).bind ·) (funext fun d => ?_)
  rw [eufCmaGame_eq_worldGame]
  unfold sufCmaGame
  peel_binds keys s
  supp_cases keys_mem [blsNativeROMScheme, PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with
    ⟨α, -, rfl⟩
  change ZMod (P.G₀.order d) at α
  have hcontains := @List.contains_beq_congr (List Bool × List Bool)
    (@instBEqProd _ _ List.instBEq List.instBEq) _
    (@instBEqProd _ _ instBEqOfDecidableEq instBEqOfDecidableEq) _
  have hcontainsMsg := @List.contains_beq_congr (List Bool) List.instBEq _ instBEqOfDecidableEq _
  simpa only [hcontains, hcontainsMsg] using P.blsNative_sufCma_worldRealize_eq_eufCma n d α
    (liftOracleForger ((A n d).forge (P.G₁.encode d (α • P.G₁.generator d)) s))

/-- Concrete equivalence between native BLS SUF-CMA and EUF-CMA `Forger` games over arbitrary
`{Within}`. -/
theorem blsNativeGame_sufCma_succWithin_iff_eufCma (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → (d : P.G₀.Desc) →
      Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (P.blsNativeSufCmaGame setup) Within ε ↔
      Game.SuccWithin (P.blsNativeEufCmaGame setup) Within ε := by
  simp only [Game.SuccWithin, P.blsNativeSufCmaGame_eq_eufCmaGame]

private theorem interpret_handler_blsNative_eq_decoded_conc (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (α : ZMod (P.G₀.order d))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
      (List Bool × List Bool))
    (state : List (List Bool × P.G₀.Carrier d) × List (List Bool)) :
    (OracleComp.interpret
        (handler (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d α)) prog).run state =
      ((OracleComp.interpret (handler (P.toPairingGroupFamily.blsTypedROMScheme d) α)
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun msg => P.G₀.encode d <$>
              OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
                (P.G₀.Carrier d) (P.G₀.Carrier d)) (Sum.inl msg))
            (fun q => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
                (P.G₀.Carrier d) (P.G₀.Carrier d)) (Sum.inr q)))
          prog)).run state) := by
  have hsk : (Turing.MultiTapeTM.ofBits (P.G₁.toFamily.encScalar d α) : ZMod (P.G₀.order d)) = α :=
    (congrArg Nat.cast (Turing.MultiTapeTM.Decoder.nat.decode_enc α.val)).trans
      (ZMod.natCast_zmod_val α)
  induction prog using OracleComp.induction generalizing state with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl m =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        OracleComp.interpret_map, handler, blsNativeROMScheme,
        PairingGroupFamily.blsTypedROMScheme, StateT.run_map, PMF.monad_pure_eq_pure,
        PMF.monad_bind_eq_bind, PMF.bind_const]
      dsimp only [StateT.run, OracleComp.sumHandler_inl]
      simp only [PMF.monad_map_eq_map, PMF.bind_map, PMF.map_bind, Function.comp_def]
      simp_rw [show ∀ x : P.G₀.Carrier d × List (List Bool × P.G₀.Carrier d) × List (List Bool),
            PMF.map
              (fun p : P.G₀.Carrier d × List (List Bool × P.G₀.Carrier d) × List (List Bool) =>
                (P.G₀.encode d p.1, p.2))
              (PMF.pure x) = PMF.pure (P.G₀.encode d x.1, x.2)
          from fun _ => PMF.pure_bind _ _]
      simp only [PMF.bind_bind, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      simpa only [StateT.run, blsNativeROMScheme, PairingGroupFamily.blsTypedROMScheme, hsk,
        P.G₀.smul_encode] using ih (P.G₀.encode d (α • r.1)) (r.2, m :: state.2)
    | inr x =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind, handler,
        PMF.monad_bind_eq_bind]
      dsimp only [StateT.run, OracleComp.sumHandler_inr]
      simp only [PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 (r.2, state.2)

private theorem eufCmaGame_idealBLS_le_decoded (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) :
    let idealScheme : Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (P.G₀.Carrier d) :=
      { P.blsNativeROMScheme n d with keyGen := P.G₁.toFamily.schnorrIdealKeyGen d }
    Game.succProbability (eufCmaGame idealScheme A) ≤
      Game.succProbability (eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme d)
        (P.blsNativeDecodedForger d A)) := by
  intro idealScheme
  apply Game.succProbability_mono
  unfold eufCmaGame
  have hkg : idealScheme.keyGen = P.G₁.toFamily.schnorrIdealKeyGen d := rfl
  rw [hkg]
  dsimp only [PrimeOrderGroupFamily.schnorrIdealKeyGen,
    PairingGroupFamily.blsTypedROMScheme, blsNativeDecodedForger,
    PrimeOrderGroupFamily.Companion.toFamily]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun α _ =>
    PMF.bind_apply_mono_on_support _ _ fun s _ => ?_
  have hhand : handler idealScheme = handler (P.blsNativeROMScheme n d) := rfl
  dsimp only
  rw [hhand, interpret_handler_blsNative_eq_decoded_conc]
  simp only [OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun forged _ => ?_
  dsimp only [idealScheme, blsNativeROMScheme, PairingGroupFamily.blsTypedROMScheme]
  simp only [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map,
    PMF.monad_map_eq_map, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun r _ => ?_
  dsimp only [Function.comp_def, Prod.map, id_eq]
  simp only [PMF.monad_pure_eq_pure, PMF.pure_apply]
  split_ifs with hwin1 hwin2 hwin2'
  · exact le_rfl
  · exfalso
    simp only [eq_comm (a := true), Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, decide_eq_true_eq] at hwin1
    obtain ⟨⟨helem, hpair⟩, hfresh⟩ := hwin1
    obtain ⟨σ', hdec, hσ⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem helem
    let σ : P.G₀.Carrier d := σ'
    change P.G₀.encode d σ = _ at hσ
    rw [← hσ, P.pairEncoded_encode, P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff] at hpair
    change P.decode₀ d forged.1.2 = some σ at hdec
    exact hwin2 (by simp [List.contains_eq_mem, hdec, hpair, hfresh])
  · exact zero_le
  · exact zero_le

private theorem succProbability_eufCmaGame_blsNativeROMScheme_le (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) :
    eufCmaGame (P.blsNativeROMScheme n d) A true ≤
      eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme d) (P.blsNativeDecodedForger d A) true +
        (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let idealScheme : Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (P.G₀.Carrier d) :=
    { P.blsNativeROMScheme n d with keyGen := P.G₁.toFamily.schnorrIdealKeyGen d }
  have hcloseGame : CloseTo (eufCmaGame (P.blsNativeROMScheme n d) A) (eufCmaGame idealScheme A)
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) :=
    (P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).symm.bind_left _
  have hadv := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hcloseGame))
  have hideal :
      Game.succProbability (eufCmaGame idealScheme A) ≤
        Game.succProbability (eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme d)
          (P.blsNativeDecodedForger d A)) :=
    eufCmaGame_idealBLS_le_decoded P n d A
  have hreal : (Game.succProbability (eufCmaGame (P.blsNativeROMScheme n d) A) : ℝ) ≤
      (Game.succProbability (eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme d)
        (P.blsNativeDecodedForger d A)) : ℝ) + ((1 : ℝ≥0) / 2 ^ n : ℝ) :=
    hadv.trans (add_le_add (NNReal.coe_le_coe.mpr hideal) le_rfl)
  have hnn : Game.succProbability (eufCmaGame (P.blsNativeROMScheme n d) A) ≤
      Game.succProbability (eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme d)
        (P.blsNativeDecodedForger d A)) + (1 : ℝ≥0) / 2 ^ n :=
    NNReal.coe_le_coe.mp (by
      simpa only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow,
        NNReal.coe_ofNat] using hreal)
  have hcoe := ENNReal.coe_le_coe.mpr hnn
  rw [ENNReal.coe_add, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hcoe
  exact hcoe

/-- **Concrete native-to-typed BLS EUF-CMA reduction** over arbitrary `{WithinNative}` and
`{WithinTyped}` with exact `1 / 2 ^ n` key-sampling loss (`closeTo_schnorrSigKeyGen`). -/
theorem blsNativeEufCma_succWithin_of_typed (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    {WithinNative : ℕ → Resource →
      (ℕ → (d : P.G₀.Desc) →
        Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) → Prop}
    {WithinTyped : ℕ → Resource →
      (ℕ → (d : P.G₀.Desc) →
        Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (htyped : Game.SuccWithin (P.toPairingGroupFamily.blsTypedEufCmaGame setup) WithinTyped ε)
    (hlift : ∀ n r A, WithinNative n r A →
      WithinTyped n r (fun m d => P.blsNativeDecodedForger d (A m d))) :
    Game.SuccWithin (P.blsNativeEufCmaGame setup) WithinNative
      (fun n r => ε n r + 1 / 2 ^ n) := by
  intro n r A hw
  have htyp := htyped n r _ (hlift n r A hw)
  apply ENNReal.coe_le_coe.mp
  rw [ENNReal.coe_add, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  change (P.blsNativeEufCmaGame setup A n) true ≤ _
  have hsum : (P.blsNativeEufCmaGame setup A n) true ≤
      (P.toPairingGroupFamily.blsTypedEufCmaGame setup
        (fun m d => P.blsNativeDecodedForger d (A m d)) n) true +
        (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simp only [blsNativeEufCmaGame, PairingGroupFamily.blsTypedEufCmaGame, PMF.bind_apply]
    refine (Probability.PMF.tsum_mul_mono_support (setup n) (g := fun d =>
      1 * eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme d)
        (P.blsNativeDecodedForger d (A n d)) true + (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
      fun d _ => by simpa only [one_mul] using
        succProbability_eufCmaGame_blsNativeROMScheme_le P n d (A n d)).trans_eq ?_
    simpa only [one_mul] using Probability.PMF.tsum_mul_affine (setup n)
      (fun d => eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme d)
        (P.blsNativeDecodedForger d (A n d)) true) 1 (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)
  have htyp' : (P.toPairingGroupFamily.blsTypedEufCmaGame setup
      (fun m d => P.blsNativeDecodedForger d (A m d)) n) true ≤ (ε n r : ℝ≥0∞) := by
    rw [Game.succProbability, ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at htyp
    exact htyp
  exact hsum.trans (add_le_add htyp' le_rfl)

/-- **Concrete native-to-typed BLS SUF-CMA reduction** over arbitrary `{WithinNative}` and
`{WithinTyped}` with exact `1 / 2 ^ n` key-sampling loss. -/
theorem blsNativeSufCma_succWithin_of_typed (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    {WithinNative : ℕ → Resource →
      (ℕ → (d : P.G₀.Desc) →
        Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) → Prop}
    {WithinTyped : ℕ → Resource →
      (ℕ → (d : P.G₀.Desc) →
        Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (htyped : Game.SuccWithin (P.toPairingGroupFamily.blsTypedSufCmaGame setup) WithinTyped ε)
    (hlift : ∀ n r A, WithinNative n r A →
      WithinTyped n r (fun m d => P.blsNativeDecodedForger d (A m d))) :
    Game.SuccWithin (P.blsNativeSufCmaGame setup) WithinNative
      (fun n r => ε n r + 1 / 2 ^ n) := by
  rw [blsNativeGame_sufCma_succWithin_iff_eufCma]
  rw [blsTyped_sufCma_succWithin_iff_eufCma_succWithin] at htyped
  exact blsNativeEufCma_succWithin_of_typed P setup htyped hlift

/-- Native word-level BLS forger whose private coins come from an explicit `ProbComp` sampler and
whose signing and hash query caps `(Qs n, Qro n)` are tracked explicitly. -/
structure BLSNativeProbForger (P : DecodablePairingGroupFamily) where
  /-- The forger's private coin type. -/
  Coins : ℕ → P.G₀.Desc → Type
  /-- Efficiently samplable private coins. -/
  coins : (n : ℕ) → (d : P.G₀.Desc) → ProbComp (Coins n d)
  /-- Forger oracle program taking `pkWords : List Bool` and private coins. -/
  forge : (n : ℕ) → (d : P.G₀.Desc) → List Bool → Coins n d →
    OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
      (List Bool × List Bool)
  /-- Signing query cap per security parameter. -/
  Qs : ℕ → ℕ
  /-- Random-oracle query cap per security parameter. -/
  Qro : ℕ → ℕ

/-- View a `BLSNativeProbForger` at `(n, d)` as a `Forger`. -/
noncomputable def BLSNativeProbForger.toForger {P : DecodablePairingGroupFamily}
    (F : BLSNativeProbForger P) (n : ℕ) (d : P.G₀.Desc) :
    Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) where
  Coins := F.Coins n d
  coins := ProbComp.eval (F.coins n d)
  forge := F.forge n d

/-- Lift a `BLSNativeProbForger` to a `BLSTypedProbForger` via `blsNativeDecodedForger`. -/
noncomputable def BLSNativeProbForger.toTyped {P : DecodablePairingGroupFamily}
    (F : BLSNativeProbForger P) : BLSTypedProbForger P.toPairingGroupFamily where
  Coins := F.Coins
  coins := F.coins
  forge n d := (P.blsNativeDecodedForger d (F.toForger n d)).forge
  Qs := F.Qs
  Qro := F.Qro

/-- **Concrete abort-free Co-CDH reduction for zero-signing-query native BLS EUF-CMA** over
arbitrary `{WithinAdv}` and `{WithinForger}`, with exact `(maxQro n r + 1) * ε n r + 1 / 2 ^ n`
loss. -/
theorem blsNativeEufCma_zeroSign_succWithin_of_coCdh {P : DecodablePairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    {WithinAdv : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {WithinForger : ℕ → Resource → BLSNativeProbForger P → Prop}
    {ε : ℕ → Resource → ℝ≥0} {maxQro : ℕ → Resource → ℕ}
    (hcoCdh : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) WithinAdv ε)
    (hzero : ∀ n r F, WithinForger n r F →
      F.Qro n ≤ maxQro n r ∧
        (∀ d ∈ (setup n).support, (F.toForger n d).CallBounded 0 (F.Qro n)) ∧
        WithinAdv n r F.toTyped.toZeroSignCoCDHAdversary) :
    Game.SuccWithin (fun F n => P.blsNativeEufCmaGame setup (fun m d => F.toForger m d) n)
      WithinForger (fun n r => ((maxQro n r : ℝ≥0) + 1) * ε n r + 1 / 2 ^ n) := by
  let WithinTyped : ℕ → Resource → BLSTypedProbForger P.toPairingGroupFamily → Prop :=
    fun n r G => ∃ F, WithinForger n r F ∧ G = F.toTyped
  have htyped := PairingGroupFamily.blsTypedEufCma_zeroSign_succWithin_of_coCdh hcoCdh
    (WithinForger := WithinTyped) (maxQro := maxQro) fun n r G ⟨F, hw, hG⟩ => by
      subst hG
      obtain ⟨hqro, hcb, hadv⟩ := hzero n r F hw
      exact ⟨hqro, fun d hd => P.callBounded_blsNativeDecodedForger d (hcb d hd), hadv⟩
  have hred := blsNativeEufCma_succWithin_of_typed P setup
    (WithinNative := fun n r A => ∃ F, WithinForger n r F ∧
      A = fun m d => F.toForger m d)
    (WithinTyped := fun n r A => ∃ G, WithinTyped n r G ∧
      A = fun m d => G.toForger m d)
    (ε := fun n r => ((maxQro n r : ℝ≥0) + 1) * ε n r)
    (fun n r _ ⟨G, hG, hA⟩ => by subst hA; exact htyped n r G hG)
    (fun n r _ ⟨F, hF, hA⟩ => ⟨F.toTyped, ⟨F, hF, rfl⟩, by subst hA; rfl⟩)
  exact fun n r F hw => hred n r (fun m d => F.toForger m d) ⟨F, hw, rfl⟩

/-- **Concrete abort-free Co-CDH reduction for zero-signing-query native BLS SUF-CMA**, inheriting
the exact `(maxQro n r + 1) * ε n r + 1 / 2 ^ n` bound via unique signatures. -/
theorem blsNativeSufCma_zeroSign_succWithin_of_coCdh {P : DecodablePairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    {Resource : Type*}
    {WithinAdv : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {WithinForger : ℕ → Resource → BLSNativeProbForger P → Prop}
    {ε : ℕ → Resource → ℝ≥0} {maxQro : ℕ → Resource → ℕ}
    (hcoCdh : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) WithinAdv ε)
    (hzero : ∀ n r F, WithinForger n r F →
      F.Qro n ≤ maxQro n r ∧
        (∀ d ∈ (setup n).support, (F.toForger n d).CallBounded 0 (F.Qro n)) ∧
        WithinAdv n r F.toTyped.toZeroSignCoCDHAdversary) :
    Game.SuccWithin (fun F n => P.blsNativeSufCmaGame setup (fun m d => F.toForger m d) n)
      WithinForger (fun n r => ((maxQro n r : ℝ≥0) + 1) * ε n r + 1 / 2 ^ n) := by
  simpa only [blsNativeSufCmaGame_eq_eufCmaGame] using
    blsNativeEufCma_zeroSign_succWithin_of_coCdh hcoCdh hzero

/-- Recover asymptotic `EUFCMA` of `blsNativeROMScheme` directly from a concrete
`Game.SuccWithin` bound on `coCdhGame`. -/
theorem blsNative_eufCma_of_coCdh_succWithin (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {Resource : Type*}
    {Within : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n)) Within ε)
    (hsched : ∀ A : P.G₀.CoCDHAdversary P.G₁, A.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    EUFCMA
      (fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n => P.blsNativeROMScheme n (description n)) :=
  PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme P
    (coCdh_of_succWithin PolyResource h hsched hneg) hdescription

/-- Recover asymptotic `SUFCMA` of `blsNativeROMScheme` directly from a concrete
`Game.SuccWithin` bound on `coCdhGame`. -/
theorem blsNative_sufCma_of_coCdh_succWithin (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {Resource : Type*}
    {Within : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n)) Within ε)
    (hsched : ∀ A : P.G₀.CoCDHAdversary P.G₁, A.IsPPT →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible fun n => ε n (r n)) :
    SUFCMA
      (fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n => P.blsNativeROMScheme n (description n)) :=
  PrimeOrderGroupFamily.CoCDH.sufCma_blsNativeROMScheme P
    (coCdh_of_succWithin PolyResource h hsched hneg) hdescription

end DecodablePairingGroupFamily

namespace PairingGroupFamily

open Protocols.ROMSignature

/-! ### Exact lower bounds and `= 1` forgery attacks -/

/-- The `0`-query dummy forger outputting `(mStar, 0)` on every public key. -/
noncomputable def blsZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) (mStar : List Bool) :
    Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := pure (mStar, 0)

/-- `blsZeroSigForger` makes zero signing and zero hash queries. -/
theorem callBounded_blsZeroSigForger (P : PairingGroupFamily) (d : P.G₀.Desc) (mStar : List Bool) :
    (P.blsZeroSigForger d mStar).CallBounded 0 0 := fun _ _ =>
  ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- Universal `0`-query lower bound on `blsTypedROMScheme`: whenever the uniformly sampled secret
key equals `0` (`pk = 0`), `(mStar, 0)` verifies unconditionally, so `blsZeroSigForger` wins with
probability at least `(P.G₀.order d)⁻¹`. -/
theorem succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_ge (P : PairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (mStar : List Bool) :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (eufCmaGame (P.blsTypedROMScheme d) (P.blsZeroSigForger d mStar)) := by
  let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hzeroRun :
      (PMF.uniformOfFintype (P.G₀.Carrier d)).map (fun h =>
        decide (P.pair d h ((0 : ZMod (P.G₀.order d)) • P.G₁.generator d) =
          P.pair d 0 (P.G₁.generator d))) = PMF.pure true := by
    simp only [zero_smul, map_zero, LinearMap.zero_apply, decide_true]
    exact PMF.map_const _ true
  have heq : eufCmaGame (P.blsTypedROMScheme d) (P.blsZeroSigForger d mStar) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (P.G₀.Carrier d)).map fun h =>
          decide (P.pair d h (α • P.G₁.generator d) = P.pair d 0 (P.G₁.generator d)) := by
    simp only [eufCmaGame, blsTypedROMScheme, blsZeroSigForger, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def, PMF.pure_bind,
      OracleComp.interpret_pure, StateT.run_pure, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, run_oracle_of_lookup_eq_none List.lookup_nil,
      List.contains_nil, Bool.not_false, Bool.and_true]
    refine congrArg ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind ·) (funext fun α => ?_)
    dsimp only [Functor.map, StateT.run]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  rw [Game.succProbability, heq, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_inv (by exact_mod_cast (P.G₀.prime_order d).ne_zero), ENNReal.coe_natCast,
    PMF.bind_apply]
  refine le_trans ?_ (le_tsum (fun α => (PMF.uniformOfFintype (ZMod (P.G₀.order d))) α *
    ((PMF.uniformOfFintype (P.G₀.Carrier d)).map fun h =>
      decide (P.pair d h (α • P.G₁.generator d) = P.pair d 0 (P.G₁.generator d))) true)
    (0 : ZMod (P.G₀.order d)))
  rw [PMF.uniformOfFintype_apply, ZMod.card, hzeroRun, PMF.pure_apply_self, mul_one]

/-- Refutation of any concrete `Game.SuccWithin` claim on typed BLS whose bound falls below
`(P.G₀.order d)⁻¹` when the `0`-query dummy forger is admissible. -/
theorem not_blsTypedEufCma_succWithin_of_lt_inv_order {P : PairingGroupFamily}
    {d : P.G₀.Desc} [∀ d', Fintype (P.G₀.Carrier d')] {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → (d' : P.G₀.Desc) →
      Forger (P.G₁.Carrier d') (List Bool) (P.G₀.Carrier d') (List Bool)
        (P.G₀.Carrier d')) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (mStar : List Bool) (n : ℕ) (r : Resource)
    (hw : Within n r (fun _ d' => P.blsZeroSigForger d' mStar))
    (hε : ε n r < (P.G₀.order d : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (P.blsTypedEufCmaGame (fun _ => PMF.pure d)) Within ε := by
  intro h
  have hle := h n r (fun _ d' => P.blsZeroSigForger d' mStar) hw
  simp only [blsTypedEufCmaGame, PMF.pure_bind] at hle
  exact not_lt_of_ge ((P.succProbability_eufCmaGame_blsTypedROMScheme_zeroSig_ge d mStar).trans hle)
    hε

/-- Known/zero secret-key BLS EUF-CMA game (`sk = 0`, `pk = 0`). -/
noncomputable def blsZeroKeyEufCmaGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)]
    (A : Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d)) :
    Game :=
  let zeroScheme : Scheme (P.G₁.Carrier d) (ZMod (P.G₀.order d)) (List Bool)
      (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) :=
    { (P.blsTypedROMScheme d) with keyGen := PMF.pure (0, 0) }
  eufCmaGame zeroScheme A

/-- With `sk = 0`, `blsZeroSigForger` forges on `mStar` with exact probability `1`. -/
theorem succProbability_blsZeroKeyEufCmaGame_eq_one (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (mStar : List Bool) :
    Game.succProbability (P.blsZeroKeyEufCmaGame d (P.blsZeroSigForger d mStar)) = 1 := by
  have hgame : P.blsZeroKeyEufCmaGame d (P.blsZeroSigForger d mStar) = PMF.pure true := by
    simp only [blsZeroKeyEufCmaGame, eufCmaGame, blsTypedROMScheme, blsZeroSigForger,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure, PMF.pure_bind,
      OracleComp.interpret_pure, StateT.run_pure, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, run_oracle_of_lookup_eq_none List.lookup_nil,
      List.contains_nil, Bool.not_false, Bool.and_true, map_zero, LinearMap.zero_apply, decide_true]
    dsimp only [Functor.map, StateT.run]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    exact PMF.bind_const _ (PMF.pure true)
  rw [hgame]
  simp [Game.succProbability]

/-- Concrete refutation over arbitrary `{Within}` against zero-secret-key BLS (`ε < 1`). -/
theorem not_blsZeroKeyEufCma_succWithin {P : PairingGroupFamily} {d : P.G₀.Desc}
    [Fintype (P.G₀.Carrier d)] {Resource : Type*}
    {Within : ℕ → Resource →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (mStar : List Bool) (n : ℕ) (r : Resource)
    (hw : Within n r (P.blsZeroSigForger d mStar)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A _ => P.blsZeroKeyEufCmaGame d A) Within ε := by
  intro h
  exact absurd ((P.succProbability_blsZeroKeyEufCmaGame_eq_one d mStar).symm.trans_le
    (h n r _ hw)) (not_le_of_gt hε)

/-- Naive multi-signer BLS aggregate verification without proofs of possession
([BonehShoup2023], Section 15.5.2, p. 634): checks `e(h, ∑ pks) = e(σ, g₁)`. -/
def blsNaiveAggregateVerify (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pks : List (P.G₁.Carrier d)) (h σ : P.G₀.Carrier d) : Bool :=
  decide (P.pair d h pks.sum = P.pair d σ (P.G₁.generator d))

/-- Rogue-key adversary against naive aggregate BLS (`pk_rogue = β • g₁ - pk₀`, forged signature
`β • H(mStar)`). -/
structure BLSRogueKeyAdversary (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Chooses rogue key and queries `OracleComp` hash oracle to produce `(pk₁, m, σ)`. -/
  attack : P.G₁.Carrier d →
    OracleComp (fun _ : List Bool => P.G₀.Carrier d)
      (P.G₁.Carrier d × List Bool × P.G₀.Carrier d)

/-- Rogue-key aggregate BLS game: honest signer 0 uses `blsTypedROMScheme.keyGen`; adversary gets
`pk₀`, interacts with the shared random oracle `H`, outputs `(pk₁, m, σ)`, and wins iff
`blsNaiveAggregateVerify P d [pk₀, pk₁] H(m) σ = true`. -/
noncomputable def blsRogueKeyGame (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (A : BLSRogueKeyAdversary P d) : Game := do
  let (pk₀, _) ← (P.blsTypedROMScheme d).keyGen
  let ((pk₁, m, σ), cache) ← (OracleComp.interpret (oracle (P.G₀.Carrier d)) (A.attack pk₀)).run []
  let (h, _) ← (oracle (P.G₀.Carrier d) m).run cache
  return P.blsNaiveAggregateVerify d [pk₀, pk₁] h σ

/-- Concrete rogue-key adversary parameterized by `(mStar, β)`. -/
def blsRogueKeyAttack (P : PairingGroupFamily) (d : P.G₀.Desc) (mStar : List Bool)
    (β : ZMod (P.G₀.order d)) : BLSRogueKeyAdversary P d where
  attack pk₀ := do
    let h ← OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) mStar
    return (β • P.G₁.generator d - pk₀, mStar, β • h)

/-- **Exact `= 1` rogue-key attack against naive aggregate BLS** ([BonehShoup2023], Section 15.5.2,
p. 634): `blsRogueKeyAttack P d mStar β` succeeds with probability `1` for every `(mStar, β)` and
every pairing group `P`. -/
theorem succProbability_blsRogueKeyGame_eq_one (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (mStar : List Bool) (β : ZMod (P.G₀.order d)) :
    Game.succProbability (P.blsRogueKeyGame d (P.blsRogueKeyAttack d mStar β)) = 1 := by
  let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hinner : ∀ (α : ZMod (P.G₀.order d)) (h : P.G₀.Carrier d),
      ((oracle (P.G₀.Carrier d) mStar).run [(mStar, h)]).bind (fun h' =>
        PMF.pure (P.blsNaiveAggregateVerify d
          [α • P.G₁.generator d, β • P.G₁.generator d - α • P.G₁.generator d]
          h'.fst (β • h))) = PMF.pure true := fun α h => by
    rw [run_oracle_of_lookup_eq_some (c := h) (by simp), PMF.pure_bind]
    simp [blsNaiveAggregateVerify, map_smul, LinearMap.smul_apply]
  have hgame : P.blsRogueKeyGame d (P.blsRogueKeyAttack d mStar β) = PMF.pure true := by
    simp only [blsRogueKeyGame, blsTypedROMScheme, blsRogueKeyAttack,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, run_oracle_of_lookup_eq_none List.lookup_nil]
    rw [PMF.bind_map]
    simp only [PMF.bind_bind, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun α _ => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun h _ => ?_).trans
      (PMF.bind_const _ _)
    exact hinner α h
  rw [hgame]
  simp [Game.succProbability]

/-- Concrete refutation over arbitrary `{Within}` against naive aggregate BLS (`ε < 1`). -/
theorem not_blsRogueKey_succWithin {P : PairingGroupFamily} {d : P.G₀.Desc}
    [Fintype (P.G₀.Carrier d)] {Resource : Type*}
    {Within : ℕ → Resource → BLSRogueKeyAdversary P d → Prop}
    {ε : ℕ → Resource → ℝ≥0} (mStar : List Bool) (β : ZMod (P.G₀.order d))
    (n : ℕ) (r : Resource) (hw : Within n r (P.blsRogueKeyAttack d mStar β)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A _ => P.blsRogueKeyGame d A) Within ε := by
  intro h
  exact absurd ((P.succProbability_blsRogueKeyGame_eq_one d mStar β).symm.trans_le (h n r _ hw))
    (not_le_of_gt hε)

/-- Deterministic-hash BLS scheme using an arbitrary public hash `H : List Bool → G₀` in place of a
random oracle. -/
noncomputable def blsFixedHashScheme (P : PairingGroupFamily) (d : P.G₀.Desc)
    (H : List Bool → P.G₀.Carrier d) :
    Scheme (P.G₁.Carrier d) (ZMod (P.G₀.order d)) (List Bool)
      (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  keyGen := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun α => (α • P.G₁.generator d, α)
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign α msg _ := pure (α • H msg)
  verify u msg σ := pure (decide (P.pair d (H msg) u = P.pair d σ (P.G₁.generator d)))

/-- `1`-signing-query forger exploiting a hash collision `H m₀ = H m₁` (`m₀ ≠ m₁`). -/
noncomputable def blsCollapsedHashForger (P : PairingGroupFamily) (d : P.G₀.Desc)
    (m₀ m₁ : List Bool) :
    Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := do
    let σ ← OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inl m₀)
    return (m₁, σ)

/-- **Exact `= 1` EUF-CMA attack when the hash collapses two distinct messages (`H m₀ = H m₁`)**:
a `1`-query forger wins against `blsFixedHashScheme P d H` with probability `1`. -/
theorem succProbability_blsFixedHashScheme_collapsed_eq_one (P : PairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (H : List Bool → P.G₀.Carrier d)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (hcoll : H m₀ = H m₁) :
    Game.succProbability (eufCmaGame (P.blsFixedHashScheme d H)
      (P.blsCollapsedHashForger d m₀ m₁)) = 1 := by
  let _ : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hgame : eufCmaGame (P.blsFixedHashScheme d H)
      (P.blsCollapsedHashForger d m₀ m₁) = PMF.pure true := by
    simp only [eufCmaGame, blsFixedHashScheme, blsCollapsedHashForger, handler,
      Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure, PMF.bind_map,
      Function.comp_def, PMF.pure_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
    have hnot : [m₀].contains m₁ = false := by simp [List.contains_eq_mem, hne.symm]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun α _ => ?_).trans
      (PMF.bind_const _ _)
    dsimp only [StateT.run]
    simp [PMF.pure_bind, hcoll, map_smul, hne.symm]
  rw [hgame]
  simp [Game.succProbability]

/-- Concrete refutation over arbitrary `{Within}` against collapsed-hash BLS (`ε < 1`). -/
theorem not_blsFixedHashScheme_collapsed_succWithin {P : PairingGroupFamily} {d : P.G₀.Desc}
    [Fintype (P.G₀.Carrier d)] (H : List Bool → P.G₀.Carrier d)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (hcoll : H m₀ = H m₁)
    {Resource : Type*}
    {Within : ℕ → Resource →
      Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (P.blsCollapsedHashForger d m₀ m₁)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A _ => eufCmaGame (P.blsFixedHashScheme d H) A) Within ε := by
  intro h
  exact absurd ((P.succProbability_blsFixedHashScheme_collapsed_eq_one d H hne hcoll).symm.trans_le
    (h n r _ hw)) (not_le_of_gt hε)

end PairingGroupFamily

end Cslib.Crypto
