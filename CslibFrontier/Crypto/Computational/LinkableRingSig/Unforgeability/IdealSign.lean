/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.IdealSignCache
import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.IdealSignSim
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive Ideal Signing Closeness and Generic Game Replacement for Word-Level LSAG

This module lifts single-signature ideal simulation closeness (`IdealSignSim`) to adaptive
multi-query executions of `lsagRestrictedWordROHandler` versus `lsagRestrictedIdealROHandler`,
proves key-generation closeness (`closeTo_lsagKeysGen_ideal`) and generic real-to-ideal game
closeness (`closeTo_lsagGenericGame_ideal`), and instantiates the template for both EUF-CMA and
computational `t`-linkability.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagGenericGameReal`, `lsagGenericGameIdeal`:
  unified real and ideal word-ROM game templates instantiated by both EUF-CMA and linkability.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagEufCmaAcceptFunc`, `lsagLinkabilityAcceptOk`,
  `lsagLinkabilityAcceptFunc`, `lsagVerifyListProg`: functional-state acceptance predicates and
  multi-signature verification program.

## Main results

* `runWith_lsagRestrictedIdealROHandler_congr_state`: output-distribution invariance under
  lookup-equivalent oracle states.
* `closeTo_bind_lsagSignWord_lsagSignIdeal`: single-signature ideal simulation closeness.
* `table_length_runWith_lsagSignWord_le`, `table_length_runWith_lsagRestrictedWordROHandler_le`:
  table-length growth bounds under `lsagSignWord` and `lsagRestrictedWordROHandler`.
* `closeTo_bind_lsagRestrictedWordROHandler_ideal`: multi-query adaptive handler replacement.
* `closeTo_lsagKeysGen_ideal`, `closeTo_lsagGenericGame_ideal`: key-generation and full
  real-to-ideal game closeness bounds.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace DecodablePrimeOrderGroupFamily

/-! #### Functional restricted ideal handler and multi-query adaptive closeness -/

/-- Functional-cache restricted ideal word-ROM handler mirroring `lsagRestrictedIdealROHandler`. -/
private noncomputable def lsagRestrictedIdealFuncROHandler (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (pkList : List (List Bool))
    (beta : ZMod (F.order d)) (forbid : List Bool → Bool) :
    Bool × List Bool → StateT LSAGFuncState PMF (List Bool)
  | (true, x), st => do
    let res ← lsagHashStepFunc m x st.cache
    return (res.1, { st with cache := res.2 })
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if forbid (req.ring.getD req.signerIdx []) then PMF.pure ([], st)
    else if F.lsagSignPrecheck d hWord req.ring req.signerIdx then
      let pk := req.ring.getD req.signerIdx []
      if pkList.contains pk then do
        let keyImage := F.smul (d, beta.val, pk)
        let res ← lsagSignIdealFunc ⟨d, m, hWord, keyImage, req.ring, req.msg⟩ st.cache
        return (encWordLSAGSig res.1,
          { cache := res.2
            signedPairs := (req.ring, req.msg) :: st.signedPairs
            signedHonestKeys := pk :: st.signedHonestKeys })
      else
        PMF.pure ([], st)
    else
      PMF.pure ([], st)

private theorem lsagRestrictedIdealROHandler_toFunc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (pkList : List (List Bool))
    (beta : ZMod (F.order d)) (forbid : List Bool → Bool)
    (q : Bool × List Bool) (st : LSAGOracleState) :
    (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid q st).map
        (Prod.map id lsagStateToFunc) =
      lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid q (lsagStateToFunc st) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagRestrictedIdealROHandler, lsagIdealROHandler,
      lsagRestrictedIdealFuncROHandler, lsagStateToFunc]
    split_ifs
    · simp [PMF.pure_map, lsagStateToFunc]
    · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      rw [← lsagSignIdeal_toFunc ⟨d, m, hWord, _, _, _⟩ st.table, PMF.bind_map, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun res => ?_)
      simp [PMF.pure_map, lsagStateToFunc]
    · simp [PMF.pure_map, lsagStateToFunc]
    · simp [PMF.pure_map, lsagStateToFunc]
  · dsimp only [lsagRestrictedIdealROHandler, lsagIdealROHandler,
      lsagRestrictedIdealFuncROHandler, lsagStateToFunc]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [← lsagHashStep_toFunc m word st.table, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun res => ?_)
    simp [PMF.pure_map, lsagStateToFunc]

private theorem runWith_lsagHashStep_toFunc {α : Type} (m : ℕ)
    (program : FunctionOracleComp Bool α) (table : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      program table).map (Prod.map id fun tbl y => tbl.lookup y) =
      ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStepFunc m q.2 s)
        program (fun y => table.lookup y) :=
  ProbOracleComp.runWith_map_state _ _ (fun tbl y => tbl.lookup y)
    (fun q s => lsagHashStep_toFunc m q.2 s) program table

/-- Running a function oracle program with `lsagRestrictedIdealROHandler` gives the same marginal
output distribution for any two oracle states with equal lookup tables, signed pairs, and signed
honest keys. -/
theorem runWith_lsagRestrictedIdealROHandler_congr_state {α : Type}
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (pkList : List (List Bool)) (beta : ZMod (F.order d)) (forbid : List Bool → Bool)
    (program : FunctionOracleComp Bool α) {s₁ s₂ : LSAGOracleState}
    (htbl : (fun y => s₁.table.lookup y) = fun y => s₂.table.lookup y)
    (hpairs : s₁.signedPairs = s₂.signedPairs)
    (hkeys : s₁.signedHonestKeys = s₂.signedHonestKeys) :
    (ProbOracleComp.runWith
      (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) program s₁).map Prod.fst =
      (ProbOracleComp.runWith
        (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) program s₂).map Prod.fst := by
  have hrun : ∀ s, (ProbOracleComp.runWith
      (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) program s).map Prod.fst =
      (ProbOracleComp.runWith
        (lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid) program
        (lsagStateToFunc s)).map Prod.fst := fun s => by
    rw [← ProbOracleComp.runWith_map_state _ _ lsagStateToFunc
      (fun q st => F.lsagRestrictedIdealROHandler_toFunc d m hWord pkList beta forbid q st),
      PMF.map_comp]
    rfl
  have hst : lsagStateToFunc s₁ = lsagStateToFunc s₂ := by
    ext <;> simp [lsagStateToFunc, htbl, hpairs, hkeys]
  rw [hrun s₁, hrun s₂, hst]

private theorem isBoundedCache_lsagHashStep {m b : ℕ} {x : List Bool}
    {table : List (List Bool × List Bool)} (hc : IsBoundedCache b (fun y => table.lookup y))
    {ans : List Bool} {table' : List (List Bool × List Bool)}
    (hmem : (ans, table') ∈ (lsagHashStep m x table).support) :
    IsBoundedCache (b + 1) (fun y => table'.lookup y) := by
  dsimp only [lsagHashStep] at hmem
  cases hlu : table.lookup x with
  | some a =>
    rw [hlu, PMF.support_pure] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    exact isBoundedCache_mono (Nat.le_succ b) hc
  | none =>
    rw [hlu, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨c, _, hcEq⟩
    cases hcEq
    rw [Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate]
    exact isBoundedCache_update hc x (List.ofFn c)

private theorem isQueryBounded_iterate {α Query : Type} {spec : Query → Type} {k : ℕ}
    (step : α → ProbOracleComp spec α) (hstep : ∀ a, ProbOracleComp.IsQueryBounded (step a) k) :
    ∀ steps init, ProbOracleComp.IsQueryBounded (OracleComp.iterate steps step init) (steps * k)
  | 0, init => by
    dsimp only [OracleComp.iterate]
    rw [Nat.zero_mul]
    exact IsCostBounded.pure init 0
  | steps + 1, init => by
    rw [OracleComp.iterate_succ_bind, show (steps + 1) * k = k + steps * k by ring]
    exact IsCostBounded.bind (hstep init) (fun a => isQueryBounded_iterate step hstep steps a)

private theorem isQueryBounded_lsagSignStep (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (signerIdx : ℕ) (sWords : List (List Bool))
    (state : ℕ × List Bool × List Bool) :
    ProbOracleComp.IsQueryBounded
      (F.lsagSignStep d m hWord keyImage ring msg signerIdx sWords state) 1 := by
  dsimp only [lsagSignStep]
  refine IsCostBounded.mono ?_ (show 1 + 0 ≤ 1 by omega)
  exact IsCostBounded.bind
    ((isCostBounded_map_iff (List.take m) _ 1).mpr
      (ProbOracleComp.isCostBounded_query (fun _ => 1) _))
    fun _ => IsCostBounded.pure _ 0

private theorem isQueryBounded_lsagSignWord (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (hWord : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (signerIdx : ℕ) (skWord : List Bool) :
    ProbOracleComp.IsQueryBounded
      (F.lsagSignWord n d m hWord ring msg signerIdx skWord) (max 1 ring.length) := by
  dsimp only [lsagSignWord]
  by_cases hpre : F.lsagSignPrecheck d hWord ring signerIdx = true
  · simp only [hpre, ite_true, lsagSignLoop]
    have hpos : 0 < ring.length := by
      simp only [lsagSignPrecheck, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hpre
      rcases hpre with ⟨⟨⟨_, hne⟩, _⟩, _⟩
      exact List.length_pos_of_ne_nil hne
    have hsamp : ProbOracleComp.IsQueryBounded
        (ProbOracleComp.sample (spec := fun _ : Bool × List Bool => List Bool)
          (F.lsagSignSampleCoins n d ring.length)) 0 :=
      ProbOracleComp.isCostBounded_sample (fun _ => 1) (F.lsagSignSampleCoins n d ring.length)
    refine IsCostBounded.mono ?_
      (show 0 + (1 + (ring.length - 1) * 1) ≤ max 1 ring.length by omega)
    exact IsCostBounded.bind hsamp (m := 1 + (ring.length - 1) * 1) fun coins =>
      IsCostBounded.bind
        ((isCostBounded_map_iff (List.take m) _ 1).mpr
          (ProbOracleComp.isCostBounded_query (fun _ => 1) _))
        (m := (ring.length - 1) * 1) fun _ =>
          (isCostBounded_map_iff _ _ ((ring.length - 1) * 1)).mpr
            (isQueryBounded_iterate (k := 1) _
              (F.isQueryBounded_lsagSignStep d m hWord (F.lsagKeyImage d hWord skWord)
                ring msg signerIdx coins.2)
              (ring.length - 1) _)
  · simp only [hpre]
    exact IsCostBounded.pure _ _

private theorem isBoundedCache_runWith_lsagHashStep {α : Type} {m b k : ℕ}
    {p : FunctionOracleComp Bool α} (hp : ProbOracleComp.IsQueryBounded p k)
    {table : List (List Bool × List Bool)} (hc : IsBoundedCache b (fun y => table.lookup y))
    {a : α} {table' : List (List Bool × List Bool)}
    (hmem : (a, table') ∈ (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s) p table).support) :
    IsBoundedCache (b + k) (fun y => table'.lookup y) := by
  simpa only [mul_one] using runWith_queryBounded_invariant (σ := List (List Bool × List Bool))
    (stepMax := 1) (P := fun _ => True)
    (Inv := fun b (tbl : List (List Bool × List Bool)) => IsBoundedCache b (fun y => tbl.lookup y))
    (fun hle ht => isBoundedCache_mono hle ht)
    (fun ht _ hst => isBoundedCache_lsagHashStep ht hst)
    hp (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _) hc hmem

private theorem isBoundedCache_lsagRestrictedWordROHandler (F : DecodablePrimeOrderGroupFamily)
    {n m b ringMax : ℕ} {d : F.Desc} {hWord : List Bool}
    {keyPairs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    {q : Bool × List Bool} {st : LSAGOracleState}
    (hc : IsBoundedCache b (fun y => st.table.lookup y))
    (hring : q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)
    {ans : List Bool} {st' : LSAGOracleState}
    (hmem : (ans, st') ∈
      (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid q st).support) :
    IsBoundedCache (b + max 1 ringMax) (fun y => st'.table.lookup y) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler] at hmem
    split_ifs at hmem with hforb hpre
    · rw [PMF.support_pure] at hmem
      obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
      exact isBoundedCache_mono (Nat.le_add_right b _) hc
    · split at hmem
      · supp_cases hmem with ⟨⟨sig, tbl'⟩, hrun, _, rfl⟩
        have hb := isBoundedCache_runWith_lsagHashStep
          (F.isQueryBounded_lsagSignWord n d m hWord _ _ _ _) hc hrun
        exact isBoundedCache_mono (Nat.add_le_add_left (max_le_max le_rfl (hring rfl)) b) hb
      · rw [PMF.support_pure] at hmem
        obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
        exact isBoundedCache_mono (Nat.le_add_right b _) hc
    · rw [PMF.support_pure] at hmem
      obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
      exact isBoundedCache_mono (Nat.le_add_right b _) hc
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler] at hmem
    supp_cases hmem with ⟨⟨res, tbl'⟩, hstep, _, rfl⟩
    exact isBoundedCache_mono (Nat.add_le_add_left (le_max_left 1 ringMax) b)
      (isBoundedCache_lsagHashStep hc hstep)

private theorem find?_keyPairs_iff_contains (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {L : ℕ} (sks : Fin L → ZMod (F.order d)) (pk : List Bool) :
    let keyPairs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    (keyPairs.find? (fun p => p.1 == pk) = none → pkList.contains pk = false) ∧
      (∀ pk' skWord, keyPairs.find? (fun p => p.1 == pk) = some (pk', skWord) →
        pkList.contains pk = true ∧ ∃ π : Fin L,
          pk = F.encode d (sks π • F.generator d) ∧ skWord = (sks π).val.bits) := by
  intro keyPairs pkList
  constructor
  · intro hnone
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
    rintro ⟨pair, hpair, hpk⟩
    have hfalse := List.find?_eq_none.mp hnone pair hpair
    rw [hpk, beq_self_eq_true] at hfalse
    exact hfalse rfl
  · intro pk' skWord hsome
    have hmem := List.mem_of_find?_eq_some hsome
    have hpkEq : pk' = pk := beq_iff_eq.mp (by simpa using List.find?_some hsome)
    have hcon : pkList.contains pk = true :=
      List.contains_iff_mem.mpr (hpkEq ▸ List.mem_map.mpr ⟨(pk', skWord), hmem, rfl⟩)
    rcases List.mem_ofFn.mp hmem with ⟨π, hpi⟩
    exact ⟨hcon, π, hpkEq.symm.trans (congrArg Prod.fst hpi.symm), congrArg Prod.snd hpi.symm⟩

private theorem closeTo_lsagRestrictedWordROHandler_step (F : DecodablePrimeOrderGroupFamily)
    {n m b ringMax L : ℕ} (d : F.Desc) (beta : ZMod (F.order d))
    (sks : Fin L → ZMod (F.order d)) (forbid : List Bool → Bool)
    (q : Bool × List Bool) (st : LSAGOracleState)
    (hc : IsBoundedCache b (fun y => st.table.lookup y))
    (hring : q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    CloseTo
      ((F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid q st).map
        (Prod.map id lsagStateToFunc))
      (lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid q (lsagStateToFunc st))
      ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ringMax * (b + ringMax) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) : ℝ≥0∞) := by
  intro hWord keyPairs pkList
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler, lsagRestrictedIdealFuncROHandler]
    let req := decoderWordLSAGSignReq.decode word
    let pk := req.ring.getD req.signerIdx []
    split_ifs with hforb hpre hcon
    · rw [PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
    · cases hfind : keyPairs.find? (fun p => p.1 == pk) with
      | none =>
        have hfalse := (F.find?_keyPairs_iff_contains d sks pk).1 hfind
        change pkList.contains pk = true at hcon
        rw [hfalse] at hcon
        exact False.elim (Bool.false_ne_true hcon)
      | some p =>
        rcases p with ⟨pk', skWord⟩
        obtain ⟨_, π, hpkF, hskF⟩ := (F.find?_keyPairs_iff_contains d sks pk).2 pk' skWord hfind
        have hlt : req.signerIdx < req.ring.length := by
          simp only [lsagSignPrecheck, Bool.and_eq_true, decide_eq_true_eq] at hpre
          exact hpre.1.2
        have : NeZero req.ring.length := ⟨Nat.ne_zero_of_lt hlt⟩
        have hkeyImg : F.encode d (sks π • (beta • F.generator d)) = F.smul (d, beta.val, pk) := by
          rw [← mul_smul, mul_comm, mul_smul, hpkF, F.smul_encode, ZMod.natCast_zmod_val]
        let mkFunc : WordLSAGSig × (List Bool → Option (List Bool)) → List Bool × LSAGFuncState :=
          fun res => (encWordLSAGSig res.1,
            { cache := res.2, signedPairs := (req.ring, req.msg) :: st.signedPairs,
              signedHonestKeys := pk :: st.signedHonestKeys })
        have hsign := (closeTo_lsagSignWord_lsagSignIdealFunc F (n := n) (m := m) (b := b)
          (beta • F.generator d) (sks π) req.ring req.msg ⟨req.signerIdx, hlt⟩ hpkF hpre st.table
          hc).map mkFunc
        have hlen : req.ring.length ≤ ringMax := hring rfl
        rw [PMF.map_comp, ← hskF, hkeyImg] at hsign
        have hmono : CloseTo _ _ _ := hsign.mono (ENNReal.coe_le_coe.mpr (by gcongr :
          ((req.ring.length + 1 : ℕ) : ℝ≥0) / 2 ^ n +
            ((req.ring.length * (b + req.ring.length) : ℕ) : ℝ≥0) / F.order d ≤
          ((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n +
            ((ringMax * (b + ringMax) : ℕ) : ℝ≥0) / F.order d))
        simpa only [pmf_norm, Function.comp_def, Prod.map, id_eq, mkFunc, lsagStateToFunc,
          PMF.map] using hmono
    · cases hfind : keyPairs.find? (fun p => p.1 == pk) with
      | none =>
        rw [PMF.pure_map]
        exact (CloseTo.refl _).mono zero_le
      | some p =>
        rcases p with ⟨pk', skWord⟩
        exact absurd ((F.find?_keyPairs_iff_contains d sks pk).2 pk' skWord hfind).1 hcon
    · rw [PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler,
      lsagRestrictedIdealFuncROHandler, lsagStateToFunc]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [← lsagHashStep_toFunc m word st.table, PMF.bind_map, PMF.map_bind]
    simp only [PMF.pure_map, Function.comp_def, Prod.map, id_eq]
    exact (CloseTo.refl _).mono zero_le

private theorem closeTo_runWith_boundedCache {α σ₁ σ₂ : Type}
    (h1 : Bool × List Bool → StateT σ₁ PMF (List Bool))
    (h2 : Bool × List Bool → StateT σ₂ PMF (List Bool))
    (repr : σ₁ → σ₂) (inv : ℕ → σ₁ → Prop) (P : Bool × List Bool → Prop)
    (stepMax : ℕ) (err : ℕ → ℝ≥0) (hmono : ∀ b₁ b₂, b₁ ≤ b₂ → err b₁ ≤ err b₂)
    (hstep : ∀ q s b, inv b s → P q → CloseTo ((h1 q s).map (Prod.map id repr)) (h2 q (repr s))
      (err b : ℝ≥0∞))
    (hpres : ∀ q s b a s', inv b s → P q → (a, s') ∈ (h1 q s).support → inv (b + stepMax) s')
    (prog : FunctionOracleComp Bool α) {Q : ℕ} (hd : prog.IsQueryBounded Q)
    (hq : prog.QueriesSatisfy P) :
    ∀ b s, inv b s →
      CloseTo ((ProbOracleComp.runWith h1 prog s).map (Prod.map id repr))
        (ProbOracleComp.runWith h2 prog (repr s))
        ((((Q : ℕ) : ℝ≥0) * err (b + Q * stepMax) : ℝ≥0) : ℝ≥0∞) := by
  induction hd with
  | pure x N =>
    intro b s _
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact (CloseTo.refl _).mono zero_le
  | liftBind q cont N _ ih =>
    intro b s hs
    cases q with
    | inl r =>
      have hq' := (OracleComp.QueriesSatisfy.liftBind_iff.mp hq).2
      change CloseTo
        ((ProbOracleComp.runWith h1 (ProbOracleComp.sample (ProbComp.unifFin r) >>= cont) s).map
          (Prod.map id repr))
        (ProbOracleComp.runWith h2 (ProbOracleComp.sample (ProbComp.unifFin r) >>= cont) (repr s))
        _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
        PMF.map_bind]
      exact CloseTo.bind_right _ fun ans _ => ih ans (hq' ans) b s hs
    | inr req =>
      obtain ⟨hreq, hcontQ⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
      change CloseTo
        ((ProbOracleComp.runWith h1 (ProbOracleComp.query req >>= cont) s).map (Prod.map id repr))
        (ProbOracleComp.runWith h2 (ProbOracleComp.query req >>= cont) (repr s)) _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      have hcont : ∀ p ∈ (h1 req s).support,
          CloseTo ((ProbOracleComp.runWith h1 (cont p.1) p.2).map (Prod.map id repr))
            (ProbOracleComp.runWith h2 (cont p.1) (repr p.2))
            ((((N : ℕ) : ℝ≥0) * err ((b + stepMax) + N * stepMax) : ℝ≥0) : ℝ≥0∞) := fun p hp =>
        ih p.1 (hcontQ p.1) (b + stepMax) p.2 (hpres req s b p.1 p.2 hs hreq hp)
      have h2bind := (hstep req s b hs hreq).bind_left fun y =>
        ProbOracleComp.runWith h2 (cont y.1) y.2
      rw [PMF.bind_map] at h2bind
      refine ((CloseTo.bind_right (h1 req s) hcont).trans h2bind).mono ?_
      have hsum : b + stepMax + N * stepMax = b + (N + 1) * stepMax := by ring
      have herr := hmono b (b + (N + 1) * stepMax) (Nat.le_add_right _ _)
      rw [hsum, ← ENNReal.coe_add]
      refine ENNReal.coe_le_coe.mpr ?_
      calc ((N : ℕ) : ℝ≥0) * err _ + err b
          ≤ ((N : ℕ) : ℝ≥0) * err _ + err _ := add_le_add_right herr _
        _ = ((N + 1 : ℕ) : ℝ≥0) * err _ := by
            simp only [Sum.elim_inr]
            push_cast
            ring

/-- Replace word-level LSAG signing (`lsagSignWord`) by ideal key-less simulation
(`lsagSignIdeal`) inside any continuation `cont` that depends on the random-oracle table only
through `table.lookup`. -/
theorem closeTo_bind_lsagSignWord_lsagSignIdeal {β : Type}
    (F : DecodablePrimeOrderGroupFamily) {n m : ℕ} {d : F.Desc}
    (h : F.Carrier d) (sk : ZMod (F.order d))
    (ring : List (List Bool)) (msg : List Bool) (π : Fin ring.length)
    (hpk : ring.getD π.val [] = F.encode d (sk • F.generator d))
    (hpre : F.lsagSignPrecheck d (F.encode d h) ring π.val = true)
    (table : List (List Bool × List Bool))
    (cont : WordLSAGSig → List (List Bool × List Bool) → PMF β)
    (hinv : ∀ sig t₁ t₂, (fun y => t₁.lookup y) = (fun y => t₂.lookup y) →
      cont sig t₁ = cont sig t₂) :
    CloseTo
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagSignWord n d m (F.encode d h) ring msg π.val sk.val.bits) table).bind
          fun p => cont p.1 p.2)
      ((F.lsagSignIdeal d m (F.encode d h) (F.encode d (sk • h)) ring msg table).bind
          fun p => cont p.1 p.2)
      (((ring.length + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ring.length * (table.length + ring.length) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) := by
  have : NeZero ring.length := ⟨π.pos.ne'⟩
  have hclose := F.closeTo_lsagSignWord_lsagSignIdealFunc (n := n) (m := m)
    (b := table.length) h sk ring msg π hpk hpre table (isBoundedCache_of_table_length_le table)
  have hmap := lsagSignIdeal_toFunc
    (⟨d, m, F.encode d h, F.encode d (sk • h), ring, msg⟩ : LSAGSignCtx F) table
  exact closeTo_bind_of_map_eq (fun (t : List (List Bool × List Bool)) y => t.lookup y)
    hclose hmap (fun p => cont p.1 p.2) hinv

/-- Running `lsagSignWord` under `lsagHashStep` grows the random-oracle table by at most
`max 1 ring.length`. -/
theorem table_length_runWith_lsagSignWord_le (F : DecodablePrimeOrderGroupFamily)
    {n m : ℕ} {d : F.Desc} {hWord : List Bool} {ring : List (List Bool)} {msg : List Bool}
    {idx : ℕ} {skWord : List Bool} {table : List (List Bool × List Bool)}
    {sig : WordLSAGSig} {table' : List (List Bool × List Bool)}
    (hmem : (sig, table') ∈ (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagSignWord n d m hWord ring msg idx skWord) table).support) :
    table'.length ≤ table.length + max 1 ring.length := by
  simpa only [mul_one] using runWith_queryBounded_invariant (stepMax := 1)
    (P := fun _ => True) (Inv := fun b t => t.length ≤ b)
    (fun hle ht => ht.trans hle)
    (fun ht _ hst => (table_length_lsagHashStep_le hst).trans (by omega))
    (F.isQueryBounded_lsagSignWord n d m hWord ring msg idx skWord)
    (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _) le_rfl hmem

/-- Single-step `table.length` growth under `lsagRestrictedWordROHandler`. -/
private theorem table_length_lsagRestrictedWordROHandler_step
    (F : DecodablePrimeOrderGroupFamily) {n m ringMax : ℕ} {d : F.Desc}
    {hWord : List Bool} {keyPairs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    {req : Bool × List Bool}
    (hreq : req.1 = false → (decoderWordLSAGSignReq.decode req.2).ring.length ≤ ringMax)
    {st : LSAGOracleState} {ans : List Bool} {st₁ : LSAGOracleState}
    (hstep : (ans, st₁) ∈
      (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid req st).support) :
    st₁.table.length ≤ st.table.length + max 1 ringMax := by
  rcases req with ⟨_ | _, word⟩
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler] at hstep
    split_ifs at hstep
    · rw [PMF.support_pure] at hstep
      obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
      exact Nat.le_add_right _ _
    · split at hstep
      · supp_cases hstep with ⟨⟨sig, tbl'⟩, hrun, _, rfl⟩
        have hs := F.table_length_runWith_lsagSignWord_le hrun
        have hl := hreq rfl
        dsimp only at hs hl ⊢
        omega
      · rw [PMF.support_pure] at hstep
        obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
        exact Nat.le_add_right _ _
    · rw [PMF.support_pure] at hstep
      obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
      exact Nat.le_add_right _ _
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler] at hstep
    supp_cases hstep with ⟨⟨_, tbl'⟩, hrun, _, rfl⟩
    have hs := table_length_lsagHashStep_le hrun
    dsimp only at hs ⊢
    omega

/-- Running a query-bounded program with `lsagRestrictedWordROHandler` grows `table.length` by at
most `Q * max 1 ringMax`. -/
theorem table_length_runWith_lsagRestrictedWordROHandler_le {α : Type}
    (F : DecodablePrimeOrderGroupFamily) {n m ringMax Q : ℕ} {d : F.Desc}
    {hWord : List Bool} {keyPairs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    {prog : FunctionOracleComp Bool α} (hd : prog.IsQueryBounded Q)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax))
    {st : LSAGOracleState} {a : α} {st' : LSAGOracleState}
    (hmem : (a, st') ∈ (ProbOracleComp.runWith
      (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid) prog st).support) :
    st'.table.length ≤ st.table.length + Q * max 1 ringMax :=
  runWith_queryBounded_invariant (stepMax := max 1 ringMax)
    (Inv := fun b s => s.table.length ≤ b)
    (fun hle hs => hs.trans hle)
    (fun hs hq' hst => (F.table_length_lsagRestrictedWordROHandler_step hq' hst).trans (by omega))
    hd hq le_rfl hmem

/-- Replace `lsagRestrictedWordROHandler` by `lsagRestrictedIdealROHandler` inside any continuation
`cont` that depends on `LSAGOracleState` only through `table.lookup`, `signedPairs`, and
`signedHonestKeys`. -/
theorem closeTo_bind_lsagRestrictedWordROHandler_ideal {α β : Type}
    (F : DecodablePrimeOrderGroupFamily) {n m ringMax L Q b : ℕ}
    (d : F.Desc) (beta : ZMod (F.order d)) (sks : Fin L → ZMod (F.order d))
    (forbid : List Bool → Bool) (prog : FunctionOracleComp Bool α)
    (hd : prog.IsQueryBounded Q)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax))
    (st : LSAGOracleState) (htbl : st.table.length ≤ b)
    (cont : α × LSAGOracleState → PMF β)
    (hinv : ∀ a s₁ s₂, (fun y => s₁.table.lookup y) = (fun y => s₂.table.lookup y) →
      s₁.signedPairs = s₂.signedPairs → s₁.signedHonestKeys = s₂.signedHonestKeys →
      cont (a, s₁) = cont (a, s₂)) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    let stepMax := max 1 ringMax
    let err : ℝ≥0 := ((Q : ℕ) : ℝ≥0) *
      ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((ringMax * (b + Q * stepMax + ringMax) : ℕ) : ℝ≥0) / F.order d)
    CloseTo
      ((ProbOracleComp.runWith (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid)
        prog st).bind cont)
      ((ProbOracleComp.runWith (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid)
        prog st).bind cont)
      err := by
  intro hWord keyPairs pkList stepMax err
  have : Nonempty LSAGOracleState := ⟨{}⟩
  have hrun := closeTo_runWith_boundedCache
    (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid)
    (lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid) lsagStateToFunc
    (fun b' s => IsBoundedCache b' (fun y => s.table.lookup y))
    (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)
    stepMax (fun b' => ((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n +
      ((ringMax * (b' + ringMax) : ℕ) : ℝ≥0) / F.order d)
    (fun _ _ h => by gcongr)
    (fun q s b' hb hq' => F.closeTo_lsagRestrictedWordROHandler_step (n := n) (m := m) d beta sks
      forbid q s hb hq')
    (fun q s b' a s' hb hq' hmem => F.isBoundedCache_lsagRestrictedWordROHandler hb hq' hmem)
    prog hd hq b st (isBoundedCache_mono htbl (isBoundedCache_of_table_length_le st.table))
  have htoFunc : (ProbOracleComp.runWith
      (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) prog st).map
        (Prod.map id lsagStateToFunc) =
      ProbOracleComp.runWith
        (lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid) prog
        (lsagStateToFunc st) :=
    ProbOracleComp.runWith_map_state _ _ lsagStateToFunc
      (fun q s => F.lsagRestrictedIdealROHandler_toFunc d m hWord pkList beta forbid q s) prog st
  exact closeTo_bind_of_map_eq lsagStateToFunc hrun htoFunc cont fun a s₁ s₂ hEq =>
    hinv a s₁ s₂ (congrArg LSAGFuncState.cache hEq) (congrArg LSAGFuncState.signedPairs hEq)
      (congrArg LSAGFuncState.signedHonestKeys hEq)


/-! ### Key generation and generic real-to-ideal game closeness -/

/-- Replace `lsagKeysGen k n d` by `k` ideal uniform `ZMod (F.order d)` keypairs within
`k / 2 ^ n`. -/
theorem closeTo_lsagKeysGen_ideal (F : DecodablePrimeOrderGroupFamily)
    (k n : ℕ) (d : F.Desc) :
    CloseTo
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sks =>
        List.ofFn fun i : Fin k => (F.encode d (sks i • F.generator d), (sks i).val.bits))
      (ProbComp.eval (F.lsagKeysGen k n d))
      (((k : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  have hrep := CloseTo.iid_replicate (F.closeTo_schnorrSigKeyGen n d) k
  rw [lsagKeysGen]
  have hid : (PMF.iid (F.schnorrIdealKeyGen d) k).map List.ofFn =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sks =>
        List.ofFn fun i : Fin k => (F.encode d (sks i • F.generator d), (sks i).val.bits) := by
    rw [PrimeOrderGroupFamily.schnorrIdealKeyGen, PMF.iid_map, PMF.map_comp]
    rfl
  rw [← hid]
  refine hrep.mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div]

/-- Generic real word-ROM game template for LSAG EUF-CMA and computational linkability. -/
@[expose] noncomputable def lsagGenericGameReal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (n : ℕ) : Game := do
  let d ← setup n
  let hWord ← ProbComp.eval (F.lsagTagBaseGen n d)
  let keyPairs ← ProbComp.eval (F.lsagKeysGen (ringSize n) n d)
  let pkList := keyPairs.map Prod.fst
  let res ← ProbOracleComp.runWith
    (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (verifyProg res.1 (chalBits n) d hWord) res.2.table
  return accept d pkList res.1 res.2 ver.1

/-- Generic ideal word-ROM game template using uniform `(β, sks)` and `lsagIdealROHandler`. -/
@[expose] noncomputable def lsagGenericGameIdeal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (n : ℕ) : Game := do
  let d ← setup n
  let beta ← PMF.uniformOfFintype (ZMod (F.order d))
  let hWord := F.encode d (beta • F.generator d)
  let sks ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)
  let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
  let res ← ProbOracleComp.runWith
    (F.lsagIdealROHandler d (chalBits n) hWord pkList beta)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (verifyProg res.1 (chalBits n) d hWord) res.2.table
  return accept d pkList res.1 res.2 ver.1

/-- Post-verification continuation depends on `LSAGOracleState` only through `lsagStateToFunc`. -/
private theorem lsagPostVerify_congr_state {Out Ver : Type} (F : DecodablePrimeOrderGroupFamily)
    (m : ℕ) (d : F.Desc) (hWord : List Bool) (pkList : List (List Bool))
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (haccept : ∀ out st ver, accept d pkList out st ver =
      acceptFunc d pkList out (lsagStateToFunc st) ver)
    (out : Out) (s₁ s₂ : LSAGOracleState)
    (htbl : (fun y => s₁.table.lookup y) = fun y => s₂.table.lookup y)
    (hpairs : s₁.signedPairs = s₂.signedPairs)
    (hkeys : s₁.signedHonestKeys = s₂.signedHonestKeys) :
    ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (verifyProg out m d hWord) s₁.table).bind fun ver =>
        PMF.pure (accept d pkList out s₁ ver.1)) =
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) s₂.table).bind fun ver =>
          PMF.pure (accept d pkList out s₂ ver.1)) := by
  have hto (s : LSAGOracleState) :
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) s.table).bind fun ver =>
          PMF.pure (accept d pkList out s ver.1)) =
        (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStepFunc m q.2 s)
          (verifyProg out m d hWord) (lsagStateToFunc s).cache).map
            (fun ver => acceptFunc d pkList out (lsagStateToFunc s) ver.1) := by
    dsimp only [lsagStateToFunc]
    rw [← runWith_lsagHashStep_toFunc, PMF.map_comp, ← PMF.bind_pure_comp]
    congr 1 with ver
    simp [Function.comp_def, Prod.map, haccept, lsagStateToFunc]
  have hst : lsagStateToFunc s₁ = lsagStateToFunc s₂ := by
    ext <;> simp [lsagStateToFunc, htbl, hpairs, hkeys]
  rw [hto s₁, hto s₂, hst]

/-- Bounded statistical closeness between `lsagGenericGameReal` and `lsagGenericGameIdeal`. -/
theorem closeTo_lsagGenericGame_ideal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (haccept : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptFunc d pkList out (lsagStateToFunc st) ver)
    (n : ℕ) (Q ringMax : ℕ)
    (hQ : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded Q ∧
        (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
          (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax))
    (qMin : ℕ) (hqMin : ∀ d ∈ (setup n).support, qMin ≤ F.order d) (hqPos : 0 < qMin) :
    let stepMax := max 1 ringMax
    let err : ℝ≥0 := ((1 + ringSize n : ℕ) : ℝ≥0) / 2 ^ n +
      ((Q : ℕ) : ℝ≥0) * ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((ringMax * (Q * stepMax + ringMax) : ℕ) : ℝ≥0) / qMin)
    CloseTo
      (F.lsagGenericGameReal setup ringSize chalBits program verifyProg accept n)
      (F.lsagGenericGameIdeal setup ringSize chalBits program verifyProg accept n)
      err := by
  intro stepMax err
  unfold lsagGenericGameReal lsagGenericGameIdeal
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  peel_binds d
  have hord : (qMin : ℝ≥0) ≤ F.order d := Nat.cast_le.mpr (hqMin d d_mem)
  let cont (hWord : List Bool) (pkList : List (List Bool)) (res : Out × LSAGOracleState) : Game :=
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
      (verifyProg res.1 (chalBits n) d hWord) res.2.table).bind fun ver =>
      PMF.pure (accept d pkList res.1 res.2 ver.1)
  have htag : ProbComp.eval (F.lsagTagBaseGen n d) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        (fun beta => F.encode d (beta • F.generator d)) := by
    simp only [lsagTagBaseGen, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, Function.comp_def,
      F.smul_encode, PMF.map]
  rw [htag, PMF.bind_map]
  let realRun (beta : ZMod (F.order d)) (keyPairs : List (List Bool × List Bool)) : Game :=
    let hWord := F.encode d (beta • F.generator d)
    let pkList := keyPairs.map Prod.fst
    (ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
      (program (n, ⟨d, hWord, pkList⟩)) {}).bind (cont hWord pkList)
  have hpkMap (sks : Fin (ringSize n) → ZMod (F.order d)) :
      (List.ofFn fun i : Fin (ringSize n) =>
        (F.encode d (sks i • F.generator d), (sks i).val.bits)).map Prod.fst =
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d) := by
    simp [Function.comp_def]
  have h1 := ((F.closeTo_uniform_sampleExp n d).symm).bind_left fun beta =>
    (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).bind (realRun beta)
  have h2 := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun beta _ =>
    ((F.closeTo_lsagKeysGen_ideal (ringSize n) n d).symm).bind_left (realRun beta)
  have h3 := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun beta _ =>
    CloseTo.bind_right (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n))
      fun sks _ => by
        let hWord := F.encode d (beta • F.generator d)
        let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
        obtain ⟨hqb1, hqb2⟩ := hQ d d_mem hWord pkList
        have hr := F.closeTo_bind_lsagRestrictedWordROHandler_ideal (n := n) (m := chalBits n)
          (ringMax := ringMax) (b := 0) d beta sks (fun _ => false)
          (program (n, ⟨d, hWord, pkList⟩)) hqb1 hqb2 {} le_rfl (cont hWord pkList)
          fun out s₁ s₂ ht hp hk =>
            F.lsagPostVerify_congr_state (chalBits n) d hWord pkList verifyProg acceptFunc accept
              (haccept d pkList) out s₁ s₂ ht hp hk
        simpa only [lsagRestrictedWordROHandler_false, lsagRestrictedIdealROHandler_false,
          hpkMap, zero_add] using hr
  simp only [PMF.bind_map, Function.comp_def, realRun, hpkMap] at h2
  have htot := (h1.trans h2).trans h3
  refine htot.mono ?_
  rw [← ENNReal.coe_add, ← ENNReal.coe_add]
  refine ENNReal.coe_le_coe.mpr ?_
  have hdiv : ((ringMax * (Q * stepMax + ringMax) : ℕ) : ℝ≥0) / F.order d ≤
      ((ringMax * (Q * stepMax + ringMax) : ℕ) : ℝ≥0) / qMin :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hqPos) hord
  dsimp only [err]
  rw [show ((1 + ringSize n : ℕ) : ℝ≥0) / 2 ^ n = 1 / 2 ^ n + (ringSize n : ℝ≥0) / 2 ^ n by
    rw [Nat.cast_add, Nat.cast_one, add_div]]
  gcongr

/-! ### Instantiations for EUF-CMA and computational linkability -/

/-- Functional-state view of `lsagEufCmaAccept`. -/
@[expose] def lsagEufCmaAcceptFunc (pkList : List (List Bool)) (fg : WordLSAGForge)
    (st : LSAGFuncState) (verifyOk : Bool) : Bool :=
  verifyOk && fg.ring.all (fun pk => pkList.contains pk) &&
    !st.signedPairs.contains (fg.ring, fg.msg)

/-- `lsagEufCmaGame` is definitionally an instance of `lsagGenericGameReal`. -/
theorem lsagEufCmaGame_eq_genericReal (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge) (n : ℕ) :
    F.lsagEufCmaGame setup ringSize chalBits program n =
      F.lsagGenericGameReal setup ringSize chalBits program
        (fun fg m d hWord => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        (fun _ pkList fg st ok => lsagEufCmaAccept pkList fg st ok) n :=
  rfl

/-- Linkability acceptance check taking the already-aggregated verification Boolean `ok`. -/
@[expose] def lsagLinkabilityAcceptOk (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pkList : List (List Bool)) (out : WordLSAGLinkOut)
    (st : LSAGOracleState) (ok : Bool) : Bool :=
  let corruptPks := out.corruptKeys.map Prod.fst
  F.lsagValidCorruptPairs d out.corruptKeys && ok &&
    out.sigs.all (fun fg => fg.ring.all fun pk =>
      pkList.contains pk || corruptPks.contains pk) &&
    lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) &&
    decide (out.corruptKeys.length + st.signedHonestKeys.dedup.length < out.sigs.length)

/-- Functional-state view of `lsagLinkabilityAcceptOk`. -/
@[expose] def lsagLinkabilityAcceptFunc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pkList : List (List Bool)) (out : WordLSAGLinkOut)
    (st : LSAGFuncState) (ok : Bool) : Bool :=
  let corruptPks := out.corruptKeys.map Prod.fst
  F.lsagValidCorruptPairs d out.corruptKeys && ok &&
    out.sigs.all (fun fg => fg.ring.all fun pk =>
      pkList.contains pk || corruptPks.contains pk) &&
    lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) &&
    decide (out.corruptKeys.length + st.signedHonestKeys.dedup.length < out.sigs.length)

/-- Verification oracle program checking every signature in `out.sigs`. -/
@[expose] noncomputable def lsagVerifyListProg (F : DecodablePrimeOrderGroupFamily)
    (out : WordLSAGLinkOut) (m : ℕ) (d : F.Desc) (hWord : List Bool) :
    FunctionOracleComp Bool (List Bool) :=
  out.sigs.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig

private theorem lsagVerifyListProg_length (F : DecodablePrimeOrderGroupFamily) {Store : Type}
    (oracle : Bool × List Bool → StateT Store PMF (List Bool))
    (out : WordLSAGLinkOut) (m : ℕ) (d : F.Desc) (hWord : List Bool) (st : Store)
    {res : List Bool × Store}
    (hmem : res ∈ (ProbOracleComp.runWith oracle
      (F.lsagVerifyListProg out m d hWord) st).support) :
    res.1.length = out.sigs.length := by
  suffices ∀ (l : List WordLSAGForge) (st0 : Store) (r : List Bool × Store),
      r ∈ (ProbOracleComp.runWith oracle
        (l.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) st0).support →
        r.1.length = l.length from this out.sigs st res hmem
  intro l
  induction l with
  | nil =>
    intro st0 r hr
    simp only [List.mapM_nil, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hr
    rw [hr]
    rfl
  | cons hd tl ih =>
    intro st0 r hr
    simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨r1, _, ⟨r2, hr2, rfl⟩⟩
    simp [ih r1.2 r2 hr2]

/-- `lsagLinkabilityGame` coincides with `lsagGenericGameReal` instantiated with
`lsagVerifyListProg` and `lsagLinkabilityAcceptOk`. -/
theorem lsagLinkabilityGame_eq_genericReal (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut) (n : ℕ) :
    F.lsagLinkabilityGame setup ringSize chalBits program n =
      F.lsagGenericGameReal setup ringSize chalBits program
        F.lsagVerifyListProg (fun d pkList out st ver =>
          F.lsagLinkabilityAcceptOk d pkList out st (ver.all id)) n := by
  unfold lsagLinkabilityGame lsagGenericGameReal lsagVerifyListProg
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  peel_binds d hWord keyPairs res ver
  have hlen := F.lsagVerifyListProg_length _ res.1 (chalBits n) d _ res.2.table ver_mem
  simp only [lsagLinkabilityAccept, lsagLinkabilityAcceptOk, hlen, beq_self_eq_true, Bool.and_true]

/-- `lsagLinkabilityAcceptOk` agrees with `lsagLinkabilityAcceptFunc` through `lsagStateToFunc`. -/
theorem lsagLinkabilityAcceptOk_eq_func (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pkList : List (List Bool)) (out : WordLSAGLinkOut)
    (st : LSAGOracleState) (ok : Bool) :
    F.lsagLinkabilityAcceptOk d pkList out st ok =
      F.lsagLinkabilityAcceptFunc d pkList out (lsagStateToFunc st) ok :=
  rfl

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
