/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.BalanceDefs
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Shared Salt-Slice Decoupling and Memo-Table Simulation for Salted RingCT

Provides shared proof infrastructure reused by both the `BF-ROM` balance/spend forking reductions
(`BalanceSlice.lean`, `BalanceFork.lean`) and the `BF-ROM` signer-anonymity DDH reduction
(`Anon.lean`):
* `combineSlice` and `bitFixing_bind_good_salt`: decoupling an unfixed salt slice of a
  `BitFixingOracle` into independent uniform `(H_p, H_c)` slices.
* `ringCTMemo_table_props`, `ringCTMemo_lookup_eq_getElem`, `eval_memo_countingUniform_eq_lazy`,
  and `eval_memo_complete_eq`: exact invariants and lazy-completion law for `ringCTMemoHandler`.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section SharedHelpers

variable {q n k : ℕ} {Salt G M : Type} [AddCommGroup G] [Module (ZMod q) G]

/-! ### Salt-Slice Combining and Decoupling -/

/-- Unified oracle combining an off-slice table `H0` with fresh salt-`a` `H_p` and `H_c` slices. -/
@[expose] public noncomputable def combineSlice (e : G ≃ ZMod q) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) : RingCTDomain Salt G M q n k → G :=
  Function.extend (fun u : G ⊕ RingCTChalInput G M q n k => (a, u))
    (Sum.elim hp (fun ctx => e.symm (hc ctx))) H0

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Evaluation of `combineSlice` on a salt-`a` hash-to-point input. -/
@[simp] public theorem combineSlice_inl (e : G ≃ ZMod q) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) (pk : G) :
    combineSlice e a H0 hp hc (a, .inl pk) = hp pk := by
  simpa [combineSlice] using
    (Prod.mk_right_injective a).extend_apply
      (Sum.elim hp (fun ctx => e.symm (hc ctx))) H0 (.inl pk)

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Evaluation of `combineSlice` on a salt-`a` challenge-hash input. -/
@[simp] public theorem combineSlice_inr (e : G ≃ ZMod q) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) (ctx : RingCTChalInput G M q n k) :
    combineSlice e a H0 hp hc (a, .inr ctx) = e.symm (hc ctx) := by
  simpa [combineSlice] using
    (Prod.mk_right_injective a).extend_apply
      (Sum.elim hp (fun ctx => e.symm (hc ctx))) H0 (.inr ctx)

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Evaluation of `combineSlice` outside salt `a`. -/
public theorem combineSlice_ne (e : G ≃ ZMod q) {a a' : Salt} (hne : a' ≠ a)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) (u : G ⊕ RingCTChalInput G M q n k) :
    combineSlice e a H0 hp hc (a', u) = H0 (a', u) :=
  Function.extend_apply' _ _ _ fun ⟨_, hu⟩ => hne (congrArg Prod.fst hu).symm

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Decouple an unfixed salt `a` of a `P`-bit-fixing oracle into independent uniform `H_p` and
`H_c` slices. -/
public theorem bitFixing_bind_good_salt [Fact q.Prime]
    [Fintype Salt] [DecidableEq Salt]
    [Fintype G] [Nonempty G] [DecidableEq G]
    [Fintype M] [DecidableEq M] {P : ℕ}
    (e : G ≃ ZMod q) (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P) {a : Salt}
    (ha : a ∉ O.fixed.image Prod.fst) {α : Type}
    (f : (RingCTDomain Salt G M q n k → G) → PMF α) :
    O.toPMF.bind f =
      O.toPMF.bind fun H0 =>
      (PMF.uniformOfFintype (G → G)).bind fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).bind fun hc =>
        f (combineSlice e a H0 hp hc) := by
  have hdec := (BitFixingOracle.toPMF_bind_bind_extend O
    (N := G ⊕ RingCTChalInput G M q n k)
    (e := fun u => (a, u)) (Prod.mk_right_injective a)
    (fun u hm => ha (Finset.mem_image.mpr ⟨(a, u), hm, rfl⟩)) f).symm
  let equiv : (G → G) × (RingCTChalInput G M q n k → ZMod q) ≃
      (G ⊕ RingCTChalInput G M q n k → G) :=
    { toFun := fun p => Sum.elim p.1 (fun ctx => e.symm (p.2 ctx))
      invFun := fun g => (fun pk => g (.inl pk), fun ctx => e (g (.inr ctx)))
      left_inv := fun ⟨_, _⟩ => by ext <;> simp
      right_inv := fun g => by funext u; cases u <;> simp }
  have hprod : (PMF.uniformOfFintype (G → G)).bind (fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).map fun hc => (hp, hc)) =
      PMF.uniformOfFintype ((G → G) × (RingCTChalInput G M q n k → ZMod q)) := by
    ext ⟨fp, fc⟩
    have hG : ((Fintype.card G : ℝ≥0∞) ^ Fintype.card G) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hGt : ((Fintype.card G : ℝ≥0∞) ^ Fintype.card G) ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
      Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card,
      Prod.mk.injEq, Nat.cast_mul, Nat.cast_pow, ENNReal.mul_inv (Or.inl hG) (Or.inl hGt)]
    simp [ite_and]
  have hmap : (PMF.uniformOfFintype (G → G)).bind (fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).map fun hc => equiv (hp, hc)) =
      (PMF.uniformOfFintype ((G → G) × (RingCTChalInput G M q n k → ZMod q))).map equiv := by
    rw [← hprod, PMF.map_bind]
    simp [PMF.map_comp, Function.comp_def]
  have hu : (PMF.uniformOfFintype (G → G)).bind (fun hp =>
      (PMF.uniformOfFintype (RingCTChalInput G M q n k → ZMod q)).map fun hc => equiv (hp, hc)) =
      uniformOracle (G ⊕ RingCTChalInput G M q n k) G :=
    hmap.trans (Probability.PMF.uniformOfFintype_map_equiv equiv)
  rw [hdec]
  congr 1 with H0 : 1
  rw [← hu, PMF.bind_bind]
  congr 1 with hp : 1
  rw [PMF.bind_map]
  rfl

/-! ### Memo-Table Invariants and Lazy-Completion Law -/

private theorem lookup_append_singleton_of_none {α β : Type} [DecidableEq α]
    {tbl : List (α × β)} {x : α} (y : β) (hx : tbl.lookup x = none) :
    (tbl ++ [(x, y)]).lookup x = some y := by
  induction tbl with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩
    simp only [List.cons_append, List.lookup_cons] at hx ⊢
    by_cases h : x == k0
    · simp [h] at hx
    · simp only [h] at hx ⊢
      exact ih hx

private theorem lookup_append_singleton_ne {α β : Type} [DecidableEq α]
    {tbl : List (α × β)} {x z : α} (y : β) (hne : z ≠ x) :
    (tbl ++ [(x, y)]).lookup z = tbl.lookup z := by
  induction tbl with
  | nil => simp [hne]
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩
    simp only [List.cons_append, List.lookup_cons]
    by_cases h : z == k0
    · simp [h]
    · simp [h, ih]

private theorem lookup_eq_of_getElem?_eq_some {α β : Type} [DecidableEq α] :
    ∀ {tbl : List (α × β)} {pos : ℕ} {x : α} {y : β},
      (tbl.map Prod.fst).Nodup → tbl[pos]? = some (x, y) → tbl.lookup x = some y
  | [], _, _, _, _, h => by simp at h
  | (_, _) :: _, 0, _, _, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | (a, _) :: rest, pos + 1, x, y, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hrest : rest.lookup x = some y :=
      lookup_eq_of_getElem?_eq_some hnd.2 (by simpa using h)
    have hne : x ≠ a := fun hx => by
      subst hx
      obtain ⟨l1, l2, hl, _⟩ := List.lookup_eq_some_iff.mp hrest
      exact hnd.1 (by simp [hl])
    simp [List.lookup_cons, beq_false_of_ne hne, hrest]

private theorem ofList_append_singleton_of_none {α β : Type} [DecidableEq α]
    {tbl : List (α × β)} {x : α} (y : β) (hx : tbl.lookup x = none) :
    RandomOracle.ofList (tbl ++ [(x, y)]) = Function.update (RandomOracle.ofList tbl) x y := by
  funext z
  by_cases h : z = x
  · subst h
    simp [RandomOracle.ofList, lookup_append_singleton_of_none y hx]
  · simp [RandomOracle.ofList, lookup_append_singleton_ne y h, h]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem run_memoHandler_inl [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (pk : G) (tbl : List (RingCTChalInput G M q n k × ZMod q)) :
    (ringCTMemoHandler e a H0 hp (a, .inl pk)).run tbl = pure (hp pk, tbl) := by
  simp [ringCTMemoHandler, StateT.run]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem run_memoHandler_inr_some [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (ctx : RingCTChalInput G M q n k) (tbl : List (RingCTChalInput G M q n k × ZMod q))
    {c : ZMod q} (hlk : tbl.lookup ctx = some c) :
    (ringCTMemoHandler e a H0 hp (a, .inr ctx)).run tbl = pure (e.symm c, tbl) := by
  simp [ringCTMemoHandler, StateT.run, hlk]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem run_memoHandler_inr_none [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (ctx : RingCTChalInput G M q n k) (tbl : List (RingCTChalInput G M q n k × ZMod q))
    (hlk : tbl.lookup ctx = none) :
    (ringCTMemoHandler e a H0 hp (a, .inr ctx)).run tbl =
      OracleComp.query ctx >>= fun c => pure (e.symm c, tbl ++ [(ctx, c)]) := by
  simp only [ringCTMemoHandler, StateT.run, hlk, ↓reduceIte]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem run_memoHandler_ne [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    (e : G ≃ ZMod q) {a a' : Salt} (hne : a' ≠ a) (H0 : RingCTDomain Salt G M q n k → G)
    (hp : G → G) (u : G ⊕ RingCTChalInput G M q n k)
    (tbl : List (RingCTChalInput G M q n k × ZMod q)) :
    (ringCTMemoHandler e a H0 hp (a', u)).run tbl = pure (H0 (a', u), tbl) := by
  simp [ringCTMemoHandler, StateT.run, hne]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem memo_table_props_cons_none [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    {β : Type} (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (ctx : RingCTChalInput G M q n k)
    (cont : G → OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (tbl₀ : List (RingCTChalInput G M q n k × ZMod q)) (ans : List (ZMod q))
    (hlk : tbl₀.lookup ctx = none)
    (ih : ∀ r, (r = OracleComp.runWithAnswers (0 : ZMod q)
        ((OracleComp.interpret (ringCTMemoHandler e a H0 hp) (cont (e.symm (ans.headD 0)))).run
          (tbl₀ ++ [(ctx, ans.headD 0)])) ans.tail) →
      (r.1.2.map Prod.fst).Nodup ∧
        (∀ i < (tbl₀ ++ [(ctx, ans.headD 0)]).length,
          r.1.2[i]? = (tbl₀ ++ [(ctx, ans.headD 0)])[i]?) ∧
        (∀ i (hi : i < r.2.length),
          r.1.2[(tbl₀ ++ [(ctx, ans.headD 0)]).length + i]? = some (r.2[i], ans.tail.getD i 0)) ∧
        r.1.2.length = (tbl₀ ++ [(ctx, ans.headD 0)]).length + r.2.length) :
    let r := OracleComp.runWithAnswers (0 : ZMod q)
      (((ringCTMemoHandler e a H0 hp (a, .inr ctx)).run tbl₀ >>=
        fun x => (OracleComp.interpret (ringCTMemoHandler e a H0 hp) (cont x.1)).run x.2)) ans
    (r.1.2.map Prod.fst).Nodup ∧
      (∀ i < tbl₀.length, r.1.2[i]? = tbl₀[i]?) ∧
      (∀ i (hi : i < r.2.length), r.1.2[tbl₀.length + i]? = some (r.2[i], ans.getD i 0)) ∧
      r.1.2.length = tbl₀.length + r.2.length := by
  let c0 := ans.headD 0
  let tbl₁ := tbl₀ ++ [(ctx, c0)]
  obtain ⟨hnd', hpre, hnew, hlen⟩ := ih _ rfl
  rw [run_memoHandler_inr_none _ _ _ _ _ _ hlk, bind_assoc]
  simp only [pure_bind, OracleComp.runWithAnswers_query_bind, List.length_cons]
  have hlen1 : tbl₁.length = tbl₀.length + 1 := by simp [tbl₁]
  refine ⟨hnd', fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hpre i (by simp; omega)]; simp [List.getElem?_append_left hi]
  · cases i with
    | zero =>
      have hp0 := hpre tbl₀.length (by simp)
      have hc0 : ans.head?.getD 0 = ans[0]?.getD 0 := by cases ans <;> simp
      rw [List.getElem?_append_right le_rfl] at hp0
      simpa [hc0] using hp0
    | succ i' =>
      have hstep' := hnew i' (by omega)
      have hidx : tbl₁.length + i' = tbl₀.length + (i' + 1) := by omega
      have htail : ans.tail.getD i' 0 = ans.getD (i' + 1) 0 := by cases ans <;> simp
      rw [show (tbl₀ ++ [(ctx, ans.headD 0)]).length = tbl₁.length from rfl, hidx, htail] at hstep'
      exact hstep'
  · rw [show (tbl₀ ++ [(ctx, ans.headD 0)]).length = tbl₁.length from rfl] at hlen; omega

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Invariants of the chronological memo table produced by `ringCTMemoHandler` under
`OracleComp.runWithAnswers`: unique keys, preserved prefix, exact `(query, answer)` mapping for
new entries, and exact length `tbl0.length + qs.length`. -/
public theorem ringCTMemo_table_props [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    {β : Type} (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (tbl₀ : List (RingCTChalInput G M q n k × ZMod q)) (ans : List (ZMod q))
    (hnd : (tbl₀.map Prod.fst).Nodup) :
    let ((_, tbl), qs) := OracleComp.runWithAnswers (0 : ZMod q)
      ((OracleComp.interpret (ringCTMemoHandler e a H0 hp) prog).run tbl₀) ans
    (tbl.map Prod.fst).Nodup ∧
      (∀ i < tbl₀.length, tbl[i]? = tbl₀[i]?) ∧
      (∀ i (hi : i < qs.length), tbl[tbl₀.length + i]? = some (qs[i], ans.getD i 0)) ∧
      tbl.length = tbl₀.length + qs.length := by
  induction prog generalizing tbl₀ ans with
  | pure _ => simp [hnd]
  | liftBind d cont ih =>
    rcases d with ⟨d1, d2⟩
    have hstep : PFunctor.FreeM.liftBind (d1, d2) cont =
        (OracleComp.query (spec := fun _ : RingCTDomain Salt G M q n k => G) (d1, d2)) >>= cont :=
      rfl
    rw [hstep, OracleComp.interpret_bind, StateT.run_bind, OracleComp.interpret_query]
    by_cases ha : d1 = a
    · subst ha
      cases d2 with
      | inl pk =>
        rw [run_memoHandler_inl, pure_bind]; exact ih (hp pk) tbl₀ ans hnd
      | inr ctx =>
        cases hlk : tbl₀.lookup ctx with
        | some c =>
          rw [run_memoHandler_inr_some _ _ _ _ _ _ hlk, pure_bind]
          exact ih (e.symm c) tbl₀ ans hnd
        | none =>
          have hnotmem : ctx ∉ tbl₀.map Prod.fst := fun hm => by
            rw [List.lookup_eq_none_iff] at hlk
            obtain ⟨⟨k', v'⟩, hkv, hk'⟩ := List.mem_map.mp hm
            exact (bne_iff_ne.mp (hlk (k', v') hkv)) hk'.symm
          have hnd₁ : ((tbl₀ ++ [(ctx, ans.headD 0)]).map Prod.fst).Nodup := by
            simp only [List.map_append, List.map_singleton, List.nodup_append,
              List.nodup_singleton, true_and, hnd]
            intro x hx y hy hxy
            exact hnotmem ((List.mem_singleton.mp hy) ▸ hxy ▸ hx)
          exact memo_table_props_cons_none e d1 H0 hp ctx cont tbl₀ ans hlk fun _ hr =>
            hr ▸ ih (e.symm (ans.headD 0)) (tbl₀ ++ [(ctx, ans.headD 0)]) ans.tail hnd₁
    · rw [run_memoHandler_ne _ ha, pure_bind]; exact ih (H0 (d1, d2)) tbl₀ ans hnd

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Unique-key tables make `ringCTFindPos` agree with `List.lookup`. -/
public theorem ringCTMemo_lookup_eq_getElem [DecidableEq G] [DecidableEq M]
    {tbl : List (RingCTChalInput G M q n k × ZMod q)} {x : RingCTChalInput G M q n k}
    {pos : ℕ} (hnd : (tbl.map Prod.fst).Nodup) (hpos : ringCTFindPos tbl x = some pos) :
    ∃ y, tbl[pos]? = some (x, y) ∧ tbl.lookup x = some y := by
  obtain ⟨y, hy⟩ := getElem?_of_ringCTFindPos hpos
  exact ⟨y, hy, lookup_eq_of_getElem?_eq_some hnd hy⟩

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Exact simulation law: running `ringCTMemoHandler` under `countingUniform` yields the same
`(result, ofList table)` law as running against a lazy `RandomOracle.answer` oracle. -/
public theorem eval_memo_countingUniform_eq_lazy [Fact q.Prime]
    [DecidableEq Salt] [DecidableEq G] [DecidableEq M] {β : Type}
    (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (tbl : List (RingCTChalInput G M q n k × ZMod q)) (c0 : ℕ) :
    ((OracleComp.interpret OracleComp.countingUniform
        ((OracleComp.interpret (ringCTMemoHandler e a H0 hp) prog).run tbl)).run c0).map
      (fun p => let ((res, tbl'), _) := p; (res, RandomOracle.ofList tbl')) =
    OracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype (ZMod q))
      (OracleComp.interpret (fun d =>
        if d.1 = a then
          match d.2 with
          | .inl pk => pure (hp pk)
          | .inr ctx => e.symm <$> OracleComp.query ctx
        else pure (H0 d)) prog) (RandomOracle.ofList tbl) := by
  induction prog generalizing c0 tbl with
  | pure x => simp [OracleComp.runWith]
  | liftBind d cont ih =>
    rcases d with ⟨d1, d2⟩
    have hstep : PFunctor.FreeM.liftBind (d1, d2) cont =
        (OracleComp.query (spec := fun _ : RingCTDomain Salt G M q n k => G) (d1, d2)) >>= cont :=
      rfl
    rw [hstep, OracleComp.interpret_bind, OracleComp.interpret_bind, StateT.run_bind,
      OracleComp.interpret_bind, StateT.run_bind, OracleComp.runWith_bind,
      OracleComp.interpret_query]
    by_cases ha : d1 = a
    · subst ha
      cases d2 with
      | inl pk =>
        rw [run_memoHandler_inl, OracleComp.interpret_pure, StateT.run_pure, pure_bind]
        simpa [OracleComp.runWith_pure] using ih (hp pk) tbl c0
      | inr ctx =>
        cases hlk : tbl.lookup ctx with
        | some c =>
          have hsome : RandomOracle.ofList tbl ctx = some c := hlk
          rw [run_memoHandler_inr_some _ _ _ _ _ _ hlk, OracleComp.interpret_pure,
            StateT.run_pure, pure_bind]
          simpa [OracleComp.interpret_query, RandomOracle.answer, hsome,
            OracleComp.runWith_map, OracleComp.runWith_query] using ih (e.symm c) tbl c0
        | none =>
          have hnone : RandomOracle.ofList tbl ctx = none := hlk
          have hcu : (OracleComp.countingUniform ctx).run c0 =
              (PMF.uniformOfFintype (ZMod q)).map (·, c0 + 1) := rfl
          rw [run_memoHandler_inr_none _ _ _ _ _ _ hlk, OracleComp.interpret_bind,
            OracleComp.interpret_query, StateT.run_bind, hcu]
          simp only [OracleComp.interpret_pure, StateT.run_pure, OracleComp.interpret_query,
            OracleComp.runWith_map, OracleComp.runWith_query, RandomOracle.answer, hnone,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
            PMF.bind_bind, PMF.pure_bind, Function.comp_def, ite_true]
          congr 1 with c : 1
          simpa [ofList_append_singleton_of_none c hlk] using
            ih (e.symm c) (tbl ++ [(ctx, c)]) (c0 + 1)
    · rw [run_memoHandler_ne _ ha, OracleComp.interpret_pure, StateT.run_pure, pure_bind]
      simpa [ha, OracleComp.runWith_pure] using ih (H0 (d1, d2)) tbl c0

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Exact completion law linking `ringCTMemoHandler` under `countingUniform` to a complete uniform
`H_c` slice extending `RandomOracle.ofList tbl`. -/
public theorem eval_memo_complete_eq [Fact q.Prime]
    [DecidableEq Salt] [Fintype G] [DecidableEq G]
    [Fintype M] [DecidableEq M] {β : Type}
    (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
    (tbl : List (RingCTChalInput G M q n k × ZMod q)) :
    (((OracleComp.interpret OracleComp.countingUniform
        ((OracleComp.interpret (ringCTMemoHandler e a H0 hp) prog).run tbl)).run 0).bind fun p =>
      let ((res, tbl'), _) := p
      (RandomOracle.complete (fun _ : RingCTChalInput G M q n k => PMF.uniformOfFintype (ZMod q))
        (RandomOracle.ofList tbl')).map (res, ·)) =
    (RandomOracle.complete (fun _ : RingCTChalInput G M q n k => PMF.uniformOfFintype (ZMod q))
      (RandomOracle.ofList tbl)).bind fun hc =>
      (OracleComp.interpret (fun d =>
        PMF.pure (combineSlice e a H0 hp hc d)) prog).map (·, hc) := by
  have h1 := eval_memo_countingUniform_eq_lazy e a H0 hp prog tbl 0
  have h2 := RandomOracle.run_interpret_answer_complete
    (fun _ : RingCTChalInput G M q n k => PMF.uniformOfFintype (ZMod q))
    (OracleComp.interpret (fun d =>
      if d.1 = a then
        match d.2 with
        | .inl pk => pure (hp pk)
        | .inr ctx => e.symm <$> OracleComp.query ctx
      else pure (H0 d)) prog) (RandomOracle.ofList tbl)
  have hsim (hc : RingCTChalInput G M q n k → ZMod q) :
      OracleComp.interpret (fun ctx => PMF.pure (hc ctx))
        (OracleComp.interpret (fun d =>
          if d.1 = a then
            match d.2 with
            | .inl pk => pure (hp pk)
            | .inr ctx => e.symm <$> OracleComp.query ctx
          else pure (H0 d)) prog) =
      OracleComp.interpret (fun d => PMF.pure (combineSlice e a H0 hp hc d)) prog := by
    rw [OracleComp.interpret_interpret]
    congr 1 with d : 1
    rcases d with ⟨a', u⟩
    by_cases ha : a' = a
    · subst ha; cases u <;> simp
    · simp [ha, combineSlice_ne e ha]
  calc _ = (((OracleComp.interpret OracleComp.countingUniform
          ((OracleComp.interpret (ringCTMemoHandler e a H0 hp) prog).run tbl)).run 0).map
          (fun p => (p.1.1, RandomOracle.ofList p.1.2))).bind fun (x, c) =>
        (RandomOracle.complete (fun _ => PMF.uniformOfFintype (ZMod q)) c).map (x, ·) := by
          simp [PMF.bind_map, Function.comp_def]
    _ = _ := by
          rw [h1, OracleComp.runWith_eq_run_interpret]
          simpa only [hsim, PMF.monad_bind_eq_bind] using h2

end SharedHelpers

end Cslib.Crypto.AIROM.SaltedRingCT
