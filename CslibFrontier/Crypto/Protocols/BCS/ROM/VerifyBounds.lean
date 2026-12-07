/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.ROM.State
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.OfFn

/-!
# Verifier query-cost bounds and support invariants for `bcsVerifyROM`

Proves per-channel query-cost bounds (`IsCostBounded`) for `bcsChallengesProg` and `bcsVerifyROM`
together with support invariants connecting accepting `bcsVerifyROM` runs under `bcsMemoize` in a
good state to doomed IOP transcripts accepted by `iopVerify` ([BenSassonChiesaSpooner2016]; compare
[ChiesaYogev2024], Construction 25.1.1 and Lemma 18.5.7).

## Main definitions

* `Cslib.Crypto.Protocols.BCS.bcsOpeningsMerkleQueries`: total Merkle hash query budget required to
  verify a list of `MerkleOpening`s.

## Main results

* `Cslib.Crypto.Protocols.BCS.isQueryBounded_bcsChallengesProg`,
  `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsFSCost_bcsVerifyROM`: Fiat–Shamir query-count bounds
  for `bcsChallengesProg` and `bcsVerifyROM`.
* `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsMTCost_bcsVerifyROM`,
  `Cslib.Crypto.Protocols.BCS.isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le`: Merkle hash
  query-count bounds for `bcsVerifyROM` in terms of `bcsOpeningsMerkleQueries` or uniform query and
  opening-path bounds.
* `Cslib.Crypto.Protocols.BCS.validFSChain_of_mem_support_bcsChallengesProg`,
  `Cslib.Crypto.Protocols.BCS.exists_validFSChain_and_iopVerify_of_mem_support_bcsVerifyROM`,
  `Cslib.Crypto.Protocols.BCS.exists_doomed_and_iopVerify_of_mem_support_bcsVerifyROM`: support
  invariants linking `bcsChallengesProg` and accepting `bcsVerifyROM` executions to recorded
  Fiat–Shamir chains and accepting `iopVerify` transcripts.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Chapter 18 (Lemma 18.5.7) and Chapter 25 (Construction 25.1.1).
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib.Crypto Turing.MultiTapeTM Cslib.Probability Cslib.OracleComp

section CostBounds

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- `bcsChallengesProg x roots` makes at most `r` Fiat–Shamir queries. -/
theorem isQueryBounded_bcsChallengesProg (x : Stmt) (roots : Fin r → List Bool) :
    IsQueryBounded (bcsChallengesProg (Chal := Chal) x roots) r := by
  induction r with
  | zero =>
    rw [bcsChallengesProg_zero]
    exact .pure Fin.elim0 0
  | succ r ih =>
    rw [bcsChallengesProg_succ]
    simpa only [Nat.add_zero, bind_assoc] using
      (ih (Fin.init roots)).bind fun prev =>
        (IsCostBounded.query (cost := fun _ => 1)
          (x, List.ofFn roots, List.ofFn prev)).bind fun c =>
            IsCostBounded.pure (Fin.snoc prev c : Fin (r + 1) → Chal) 0

/-- `bcsVerifyROM iop encSym x prf` makes at most `r` Fiat–Shamir queries for every statement `x`
and proof `prf`. -/
theorem isCostBounded_bcsFSCost_bcsVerifyROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) :
    IsCostBounded bcsFSCost (bcsVerifyROM iop encSym x prf) r := by
  unfold bcsVerifyROM
  simpa only [Nat.add_zero] using
    ((isQueryBounded_bcsChallengesProg x prf.roots).liftRight fun _ => le_rfl).bind fun chals =>
      IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl)
        (bcsVerifyOpeningsProg iop encSym x prf chals)

/-- Total number of Merkle hash queries needed to verify every opening in `openings` (one leaf hash
plus `path.length` internal-node hashes per opening). -/
@[expose] def bcsOpeningsMerkleQueries {Sym : Type} (openings : List (MerkleOpening Sym)) : ℕ :=
  (openings.map fun o => o.path.length + 1).sum

private theorem isQueryBounded_zip_mapM_merkleVerifyProg (encSym : Sym → List Bool)
    (roots : Fin r → List Bool) (qs : List (Fin r × Fin (2 ^ d)))
    (ops : List (MerkleOpening Sym)) :
    IsQueryBounded
      ((qs.zip ops).mapM fun ((j, idx), ⟨val, path⟩) =>
        merkleVerifyProg d (roots j) idx.val (encSym val) path)
      (((qs.zip ops).map fun (_, o) => o.path.length + 1).sum) := by
  induction qs generalizing ops with
  | nil => exact .pure [] 0
  | cons q qs' ih =>
    cases ops with
    | nil => exact .pure [] 0
    | cons op ops' =>
      simpa only [List.zip_cons_cons, List.mapM_cons, List.map_cons, List.sum_cons,
        Nat.add_zero] using
        (isQueryBounded_merkleVerifyProg d (roots q.1) q.2.val (encSym op.leaf) op.path).bind
          fun c => (ih ops').bind fun cs => IsCostBounded.pure (c :: cs) 0

private theorem isCostBounded_bcsMTCost_bcsVerifyROM_of_le
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) {B : ℕ}
    (hB : ∀ chals,
      (((iop.queries x chals).zip prf.openings).map fun (_, o) => o.path.length + 1).sum ≤ B) :
    IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) B := by
  unfold bcsVerifyROM
  simpa only [Nat.zero_add] using
    (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl)
      (bcsChallengesProg x prf.roots)).bind fun chals =>
      IsCostBounded.liftLeft (cost₁ := fun _ => 1)
        (program := bcsVerifyOpeningsProg iop encSym x prf chals) (by
          unfold bcsVerifyOpeningsProg
          simpa only [Nat.add_zero] using
            ((isQueryBounded_zip_mapM_merkleVerifyProg encSym prf.roots (iop.queries x chals)
              prf.openings).mono (hB chals)).bind fun _ => IsCostBounded.pure _ 0)
        fun _ => le_rfl

/-- `bcsVerifyROM iop encSym x prf` makes at most `bcsOpeningsMerkleQueries prf.openings` Merkle
hash queries, independently of the random Fiat–Shamir challenges. -/
theorem isCostBounded_bcsMTCost_bcsVerifyROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) :
    IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf)
      (bcsOpeningsMerkleQueries prf.openings) := by
  refine isCostBounded_bcsMTCost_bcsVerifyROM_of_le iop encSym x prf fun chals => ?_
  suffices ∀ (qs : List (Fin r × Fin (2 ^ d))) (ops : List (MerkleOpening Sym)),
      ((qs.zip ops).map fun (_, o) => o.path.length + 1).sum ≤ bcsOpeningsMerkleQueries ops from
    this _ _
  intro qs
  induction qs with
  | nil => exact fun _ => Nat.zero_le _
  | cons _ _ ih => exact fun | [] => le_rfl | _ :: _ => Nat.add_le_add_left (ih _) _

/-- If `iop.queries x chals` makes at most `q_iop` oracle queries for every `chals` and every
authentication path in `prf.openings` has length at most `L_path`, then
`bcsVerifyROM iop encSym x prf` makes at most `q_iop * (L_path + 1)` Merkle hash queries. -/
theorem isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (x : Stmt) (prf : BCSProof r Sym) {q_iop L_path : ℕ}
    (hqs : ∀ chals, (iop.queries x chals).length ≤ q_iop)
    (hops : ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    IsCostBounded bcsMTCost (bcsVerifyROM iop encSym x prf) (q_iop * (L_path + 1)) := by
  refine isCostBounded_bcsMTCost_bcsVerifyROM_of_le iop encSym x prf fun chals => ?_
  calc (((iop.queries x chals).zip prf.openings).map fun (_, o) => o.path.length + 1).sum
      ≤ ((iop.queries x chals).zip prf.openings).length * (L_path + 1) := by
        simpa [List.length_map] using List.sum_le_length_nsmul
          (((iop.queries x chals).zip prf.openings).map fun (_, o) => o.path.length + 1)
          (L_path + 1) fun _ hx => by
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            exact Nat.add_le_add_right (hops p.2 (List.of_mem_zip hp).2) 1
    _ ≤ q_iop * (L_path + 1) := by
        rw [List.length_zip]
        exact Nat.mul_le_mul_right _ ((Nat.min_le_left _ _).trans (hqs _))

end CostBounds

/-! #### Support invariants of `bcsMemoize`, `bcsChallengesProg`, and `bcsVerifyROM` -/

section SupportInvariants

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Any outcome `(chals, tr_FS')` in the support of `bcsChallengesProg x roots` under memoized
uniform challenges records a valid Fiat–Shamir chain for `x`, `List.ofFn roots`, and
`List.ofFn chals` in `tr_FS'`. -/
theorem validFSChain_of_mem_support_bcsChallengesProg
    [BEq Stmt] [LawfulBEq Stmt] [BEq Chal] [LawfulBEq Chal] [Fintype Chal] [Nonempty Chal]
    (x : Stmt) (roots : Fin r → List Bool)
    {tr_FS tr_FS' : List (BCSFSQuery Stmt Chal × Chal)} {chals : Fin r → Chal}
    (hmem : (chals, tr_FS') ∈
      ((OracleComp.interpret (memoize (fun _ : BCSFSQuery Stmt Chal => PMF.uniformOfFintype Chal))
        (bcsChallengesProg x roots)).run tr_FS).support) :
    ValidFSChain tr_FS' x (List.ofFn roots) (List.ofFn chals) := by
  induction r generalizing tr_FS tr_FS' with
  | zero =>
    supp_cases hmem [bcsChallengesProg_zero, run_interpret_pure]
    exact ⟨by simp, fun _ hi => by simp at hi⟩
  | succ r ih =>
    supp_cases hmem [bcsChallengesProg_succ, run_interpret_bind, run_interpret_query,
      run_interpret_pure] with ⟨⟨prev, tr_FS₁⟩, hprev, ⟨c, tr_FS₂⟩, hc, rfl, rfl⟩
    obtain ⟨_, hsteps_prev⟩ := ih (Fin.init roots) hprev
    have ⟨hc_mem, hsub₂⟩ :
        ((x, List.ofFn roots, List.ofFn prev), c) ∈ tr_FS' ∧ ∀ e ∈ tr_FS₁, e ∈ tr_FS' := by
      supp_cases hc [RandomOracle.mem_support_memoize_iff] with ⟨h₁, rfl⟩ | ⟨-, -, rfl⟩
      · obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp h₁
        exact ⟨by simp [hlist], fun _ h => h⟩
      · exact ⟨List.mem_cons_self .., fun _ h => List.mem_cons_of_mem _ h⟩
    have hroots : List.ofFn roots = List.ofFn (Fin.init roots) ++ [roots (Fin.last r)] :=
      List.ofFn_succ_last
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.length_ofFn] at hi
    by_cases hir : i < r
    · simpa only [hroots, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last,
        List.take_append_of_le_length (by simp [Nat.succ_le_of_lt hir] :
          i + 1 ≤ (List.ofFn (Fin.init roots)).length),
        List.take_append_of_le_length (by simp [hir.le] : i ≤ (List.ofFn prev).length),
        List.getElem_append_left (by simpa using hir : i < (List.ofFn prev).length)] using
          hsub₂ _ (hsteps_prev i (by simpa using hir))
    · obtain rfl : i = r := by omega
      rw [List.take_of_length_le (by simp)]
      simpa only [List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last,
        List.take_left' (by simp : (List.ofFn prev).length = i),
        List.getElem_append_right (by simp : (List.ofFn prev).length ≤ i),
        List.length_ofFn, Nat.sub_self, List.getElem_singleton] using hc_mem

/-- Single-step lookup preservation for `memoize` on arbitrary initial association lists (without
requiring `Nodup` keys or support invariants). -/
private theorem mem_support_memoize_lookup {Query Value : Type} [BEq Query] [LawfulBEq Query]
    (dist : Query → PMF Value) (q : Query) {tr tr₁ : List (Query × Value)} {ans : Value}
    (hmem : (ans, tr₁) ∈ (memoize dist q tr).support) :
    tr₁.lookup q = some ans ∧ ∀ k v, tr.lookup k = some v → tr₁.lookup k = some v := by
  supp_cases hmem [RandomOracle.mem_support_memoize_iff] with ⟨hlk, rfl⟩ | ⟨hlk, -, rfl⟩
  · exact ⟨hlk, fun _ _ h => h⟩
  · refine ⟨by simp, fun k v hk => ?_⟩
    have hne : (k == q) = false :=
      beq_eq_false_iff_ne.mpr fun h => by subst h; simp [hlk] at hk
    simpa [List.lookup_cons, hne] using hk

/-- Multi-step lookup monotonicity and pure simulation for `memoize` on arbitrary initial
association lists. -/
private theorem mem_support_run_memoize_lookup {Query Value α : Type} [BEq Query] [LawfulBEq Query]
    (dist : Query → PMF Value) (prog : OracleComp (fun _ : Query => Value) α)
    {tr tr' : List (Query × Value)} {res : α}
    (hmem : (res, tr') ∈ ((OracleComp.interpret (memoize dist) prog).run tr).support) :
    (∀ k v, tr.lookup k = some v → tr'.lookup k = some v) ∧
      (∀ h : Query → Value, (∀ k v, tr'.lookup k = some v → h k = v) →
        res = OracleComp.evalPure h prog) := by
  induction prog using OracleComp.induction generalizing tr with
  | pure a =>
    supp_cases hmem [run_interpret_pure] with ⟨rfl, rfl⟩
    exact ⟨fun _ _ h => h, fun _ _ => rfl⟩
  | query_bind q cont ih =>
    rw [← OracleComp.runWith_eq_run_interpret] at hmem
    supp_cases hmem [OracleComp.runWith_freeMBind, OracleComp.runWith_query]
      with ⟨⟨ans, tr₁⟩, hans, hcont⟩
    obtain ⟨hq_lk, hsub₁⟩ := mem_support_memoize_lookup dist q hans
    rw [OracleComp.runWith_eq_run_interpret] at hcont
    obtain ⟨hsub₂, heval⟩ := ih ans hcont
    refine ⟨fun k v h => hsub₂ k v (hsub₁ k v h), fun h hh => ?_⟩
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.evalPure_bind, OracleComp.evalPure_query,
      hh q ans (hsub₂ q ans hq_lk)]
    exact heval h hh

private theorem mem_support_foldlM_merkleInputsStepProg_lookup
    (dist : List Bool → PMF (List Bool)) (path : List (List Bool)) (init : List (List Bool) × ℕ)
    (hinit : init.1 ≠ []) {tr tr' : List (List Bool × List Bool)} {out : List (List Bool) × ℕ}
    (htail : ∀ q ∈ init.1.tail, ∃ v, tr.lookup q = some v)
    (hmem : (out, tr') ∈ ((OracleComp.interpret (memoize dist)
      (path.foldlM merkleInputsStepProg init)).run tr).support) :
    out.1 ≠ [] ∧ ∀ q ∈ out.1.tail, ∃ v, tr'.lookup q = some v := by
  induction path generalizing init tr with
  | nil =>
    supp_cases hmem [List.foldlM_nil, run_interpret_pure] with ⟨rfl, rfl⟩
    exact ⟨hinit, htail⟩
  | cons sibling rest ih =>
    supp_cases hmem [List.foldlM_cons, merkleInputsStepProg, run_interpret_bind,
      run_interpret_query, run_interpret_pure] with ⟨_, ⟨⟨node, tr₁⟩, hnode, rfl⟩, hrest⟩
    obtain ⟨hq_lk, hsub₁⟩ := mem_support_memoize_lookup dist (init.1.headD []) hnode
    refine ih _ (List.cons_ne_nil _ _) (fun q hq => ?_) hrest
    cases hl : init.1 with
    | nil => exact absurd hl hinit
    | cons hd tl =>
      simp only [hl] at hq hq_lk htail
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨node, hq_lk⟩
      · obtain ⟨v, hv⟩ := htail q hq
        exact ⟨v, hsub₁ q v hv⟩

private theorem pathLookup_of_mem_support_merkleVerifyProg (dist : List Bool → PMF (List Bool))
    (d : ℕ) (root : List Bool) (i : ℕ) (leaf : List Bool) (path : List (List Bool))
    {tr tr' : List (List Bool × List Bool)} {ok : Bool}
    (hmem : (ok, tr') ∈
      ((OracleComp.interpret (memoize dist)
        (merkleVerifyProg d root i leaf path)).run tr).support)
    {h : List Bool → List Bool} (hh : ∀ k v, tr'.lookup k = some v → h k = v) :
    ∀ q ∈ merkleInputs (fun _ => h) [] leaf i path, ∃ v, tr'.lookup q = some v := by
  supp_cases hmem [merkleVerifyProg, merkleRootOfPathProg, merkleInputsProg,
    run_interpret_bind, run_interpret_query, run_interpret_pure]
    with ⟨⟨cand, tr₂⟩, ⟨_, ⟨⟨⟨inputs, pos⟩, tr₁⟩, hfold, rfl⟩, hcand⟩, rfl, rfl⟩
  obtain ⟨_, heval₁⟩ := mem_support_run_memoize_lookup dist _ hfold
  obtain ⟨hhead_lk, hsub₂⟩ := mem_support_memoize_lookup dist (inputs.headD []) hcand
  have hinputs_eq : inputs = merkleInputs (fun _ => h) [] leaf i path := by
    have heq := congrArg Prod.fst (heval₁ h fun k v hk => hh k v (hsub₂ k v hk))
    simpa [merkleInputs, evalPure_merkleInputsStepProg] using heq
  obtain ⟨hne, htail⟩ := mem_support_foldlM_merkleInputsStepProg_lookup dist path ([leaf], i)
    (List.cons_ne_nil _ _) (by simp) hfold
  intro q hq
  rw [← hinputs_eq] at hq
  cases hl : inputs with
  | nil => exact absurd hl hne
  | cons hd tl =>
    simp only [hl] at hq hhead_lk htail
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨cand, hhead_lk⟩
    · obtain ⟨v, hv⟩ := htail q hq
      exact ⟨v, hsub₂ q v hv⟩

private theorem pathLookup_of_mem_support_mapM_merkleVerifyProg
    {dist : List Bool → PMF (List Bool)} (roots : Fin r → List Bool) (encSym : Sym → List Bool)
    {items : List ((Fin r × Fin (2 ^ d)) × MerkleOpening Sym)}
    {tr tr' : List (List Bool × List Bool)} {checks : List Bool}
    (hmem : (checks, tr') ∈ ((OracleComp.interpret (memoize dist)
      (items.mapM fun ((j, idx), ⟨val, path⟩) =>
        merkleVerifyProg d (roots j) idx.val (encSym val) path)).run tr).support)
    {h : List Bool → List Bool} (hh : ∀ k v, tr'.lookup k = some v → h k = v) :
    ∀ j idx val path, ((j, idx), ⟨val, path⟩) ∈ items →
      ∀ q ∈ merkleInputs (fun _ => h) [] (encSym val) idx.val path,
        ∃ v, tr'.lookup q = some v := by
  induction items generalizing tr checks with
  | nil =>
    intro _ _ _ _ hb
    cases hb
  | cons b items ih =>
    rcases b with ⟨⟨j₀, idx₀⟩, ⟨val₀, path₀⟩⟩
    supp_cases hmem [List.mapM_cons, run_interpret_bind, run_interpret_pure]
      with ⟨⟨c, tr₁⟩, hc, ⟨cs, tr₂⟩, hcs, rfl, rfl⟩
    obtain ⟨hsub₂, -⟩ := mem_support_run_memoize_lookup dist _ hcs
    have hhd := pathLookup_of_mem_support_merkleVerifyProg dist d (roots j₀) idx₀.val
      (encSym val₀) path₀ hc fun k v hk => hh k v (hsub₂ k v hk)
    intro j idx val path hb q hq
    rcases List.mem_cons.mp hb with heq | htl
    · cases heq
      obtain ⟨v, hv⟩ := hhd q hq
      exact ⟨v, hsub₂ q v hv⟩
    · exact ih hcs j idx val path htl q hq

/-- Core trace soundness/consistency lemma for `bcsVerifyROM`: when `bcsVerifyROM iop encSym x prf`
runs from any trace state `(tr_MT₁, tr_FS₁)` and returns `(true, (tr_MT₃, tr_FS₂))`, if
`TraceCollisionFree tr_MT₃` holds, then there exists a challenge vector `chals : Fin r → Chal` such
that `ValidFSChain tr_FS₂ x (List.ofFn prf.roots) (List.ofFn chals)` holds and `iopVerify` accepts
`bcsExtractOracles decSym defaultSym tr_MT₃ d prf.roots` at `chals`. -/
theorem exists_validFSChain_and_iopVerify_of_mem_support_bcsVerifyROM
    [BEq Stmt] [LawfulBEq Stmt] [BEq Chal] [LawfulBEq Chal] [Fintype Chal] [Nonempty Chal]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    (x : Stmt) (prf : BCSProof r Sym)
    {tr_MT₁ tr_MT₃ : List (List Bool × List Bool)}
    {tr_FS₁ tr_FS₂ : List (BCSFSQuery Stmt Chal × Chal)}
    (hmem : (true, (tr_MT₃, tr_FS₂)) ∈
      ((OracleComp.interpret (bcsMemoize σ) (bcsVerifyROM iop encSym x prf)).run
        (tr_MT₁, tr_FS₁)).support)
    (hfree : TraceCollisionFree tr_MT₃) :
    ∃ chals : Fin r → Chal,
      ValidFSChain tr_FS₂ x (List.ofFn prf.roots) (List.ofFn chals) ∧
      iopVerify iop x chals (bcsExtractOracles decSym defaultSym tr_MT₃ d prf.roots) = true := by
  supp_cases hmem [bcsVerifyROM, run_interpret_bind,
    RandomOracle.run_interpret_memoizeSum_liftRight] with
    ⟨_, ⟨⟨chals', tr_FS₂'⟩, hch_mem, rfl⟩, hMT_call⟩
  supp_cases hMT_call [RandomOracle.run_interpret_memoizeSum_liftLeft] with
    ⟨⟨_, tr_MT₃'⟩, hmt_mem, rfl, rfl, rfl⟩
  refine ⟨chals', validFSChain_of_mem_support_bcsChallengesProg x prf.roots hch_mem, ?_⟩
  let dChal : Chal := Classical.choice ‹Nonempty Chal›
  let hFS : Stmt → List (List Bool) → Chal :=
    fun _ rts => if h : rts.length - 1 < r then chals' ⟨rts.length - 1, h⟩ else dChal
  have hchals_eq : chals' = bcsChallenge hFS x prf.roots :=
    funext fun j => by simp [bcsChallenge, hFS, rootPrefix, j.isLt]
  let h : List Bool → List Bool := fun q => (tr_MT₃'.lookup q).getD []
  have hh : ∀ k v, tr_MT₃'.lookup k = some v → h k = v := fun k v hv => by simp [h, hv]
  have heval_MT := (mem_support_run_memoize_lookup _ _ hmt_mem).2 h hh
  supp_cases hmt_mem [bcsVerifyOpeningsProg, run_interpret_bind, run_interpret_pure] with
    ⟨⟨_, _⟩, hchecks, -, rfl⟩
  rw [hchals_eq]
  refine iopVerify_bcsExtractOracles_of_bcsVerify (H := fun _ => h) (k := []) hdec defaultSym hfree
    (fun j idx val path hq q hq' => ?_) ?_
  · obtain ⟨v, hv⟩ := pathLookup_of_mem_support_mapM_merkleVerifyProg prf.roots encSym hchecks hh
      j idx val path (hchals_eq ▸ hq) q hq'
    obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hv
    dsimp only
    rw [hh q v hv]
    simp [hlist]
  · simpa only [bcsVerify, evalPure_bcsVerifyOpeningsProg, hchals_eq] using heval_MT.symm

/-- An accepting verification that ends in a good state yields a doomed accepted IOP transcript:
if `bcsVerifyROM iop encSym x prf` accepts from `st₁` and ends in `st₃`, `BCSGoodState` on `S`
holds at `st₃`, and `x ∈ S`, then for some challenges the transcript extracted from `st₃` is a
valid Fiat–Shamir chain, is doomed, and is accepted by `iopVerify`. -/
theorem exists_doomed_and_iopVerify_of_mem_support_bcsVerifyROM
    [BEq Stmt] [LawfulBEq Stmt] [BEq Chal] [LawfulBEq Chal] [Fintype Chal] [Nonempty Chal]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {S : Set Stmt} {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {x : Stmt} {prf : BCSProof r Sym}
    {st₁ st₃ : BCSTraceState Stmt Chal}
    (hV : (true, st₃) ∈
      ((OracleComp.interpret (bcsMemoize σ) (bcsVerifyROM iop encSym x prf)).run st₁).support)
    (hgood : BCSGoodState r d S doomed decSym defaultSym st₃) (hx : x ∈ S) :
    ∃ chals : Fin r → Chal,
      ValidFSChain st₃.2 x (List.ofFn prf.roots) (List.ofFn chals) ∧
      doomed x (List.ofFn fun j : Fin r =>
        (bcsExtractOracles decSym defaultSym st₃.1 d prf.roots j, chals j)) ∧
      iopVerify iop x chals (bcsExtractOracles decSym defaultSym st₃.1 d prf.roots) = true := by
  obtain ⟨chals, hchain, hacc⟩ :=
    exists_validFSChain_and_iopVerify_of_mem_support_bcsVerifyROM iop hdec defaultSym σ x prf
      hV hgood.1
  exact ⟨chals, hchain, bcsExtractTranscript_ofFn .. ▸
    hgood.2 x hx _ _ (by simp) hchain, hacc⟩

end SupportInvariants

end Cslib.Crypto.Protocols.BCS
