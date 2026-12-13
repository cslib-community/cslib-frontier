/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification.HighGirthDetector
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
public import CslibFrontier.Probability.KWiseIndependent.Polynomial
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Foundations.Combinatorics.Subsets.PermImageCount
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
import CslibFrontier.Languages.Probabilistic.RandomPermutation.ExtPermsCard
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polylogarithmic-Seed Almost `k`-Wise Independent Permutations (CLY22 §2.4, §3.2)

This module constructs an explicit `polylog(N)`-seed `k`-wise almost-independent permutation family
over `ZMod p × ZMod p` by iterating 3-round Luby–Rackoff Feistel networks instantiated with `r`-wise
independent degree-`< r` polynomial round functions over `ZMod p` (Kaplan–Naor–Reingold / CLY22
Theorem 2.8 + amplification by composition):

1. **Zero PRF advantage for `k`-wise independent hash functions
   (`prfAdvantage_eq_zero_of_isKWiseIndependentHash`):**
   Every adaptive `Q`-query PRF adversary (`Q ≤ k`) has `0` distinguishing advantage between a
   `k`-wise independent family and a uniformly random function.
2. **Single 3-round Feistel permutation (`feistel3_polyHash_prpAdvantage_le`,
   `feistel3_polyHash_tuple_dist_le`):**
   Combining `LubyRackoff.prpAdvantage_feistel3Cipher_le` with
   `isKWiseIndependentHash_polynomialHash` (`3 * k ≤ r`) shows that `3` independent degree-`< r`
   polynomials over `ZMod p` induce `k`-tuples
   within statistical distance `δ ≤ 2 * k.choose 2 / p + k.choose 2 / p ^ 2` of a uniform `k`-tuple
   of distinct elements.
3. **Iterated error amplification (`feistel3IterPerm`, `feistel3IterPerm_tuple_dist_le`,
   `feistel3IterPerm_eulerian_prob_le`):**
   Composing `t` independent 3-round Feistel permutations shrinks the `k`-tuple statistical distance
   exponentially to `(1 / 2) * (2 * δ) ^ t` using only `3 * r * t * ⌈log₂ p⌉` random bits, yielding
   an Eulerian miss probability bound for the high-girth 1-detector.

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
* E. Kaplan, M. Naor, and O. Reingold, *Derandomized Constructions of `k`-Wise (Almost) Independent
  Permutations*, Algorithmica 55(1), 2009.
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Cslib.RandomPermutation
open Finset
open scoped NNReal ENNReal Cslib.Probability.PMF

section KWisePRF

open Classical in
private theorem dens_filter_restrict_insert_sum {ι X Y : Type} [Fintype ι]
    [DecidableEq X] [Fintype Y] (h : ι → X → Y) (T : Finset X) (q : X) (hq : q ∉ T) (g : T → Y)
    (f : ι → Bool) :
    Finset.dens (Finset.univ.filter fun i : ι => T.restrict (h i) = g ∧ f i = true) =
      ∑ y : Y, Finset.dens (Finset.univ.filter fun i : ι =>
        (insert q T).restrict (h i) =
          (fun x : ↥(insert q T) => if hx : x.val ∈ T then g ⟨x.val, hx⟩ else y) ∧
          f i = true) := by
  let gExt : Y → ↥(insert q T) → Y := fun y x =>
    if hx : x.val ∈ T then g ⟨x.val, hx⟩ else y
  have hiff : ∀ i y, ((insert q T).restrict (h i) = gExt y) ↔
      (T.restrict (h i) = g ∧ h i q = y) := by
    intro i y
    constructor
    · intro heq
      refine ⟨funext fun ⟨x, hx⟩ => ?_, ?_⟩
      · have hx' := congrFun heq ⟨x, Finset.mem_insert_of_mem hx⟩
        simpa [Finset.restrict, gExt, hx] using hx'
      · have hq' := congrFun heq ⟨q, Finset.mem_insert_self q T⟩
        simpa [Finset.restrict, gExt, hq] using hq'
    · rintro ⟨hT, hqval⟩
      funext ⟨x, hx⟩
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · simpa [Finset.restrict, gExt, hq] using hqval
      · simpa [Finset.restrict, gExt, hxT] using congrFun hT ⟨x, hxT⟩
  have hbi : (Finset.univ.filter fun i : ι => T.restrict (h i) = g ∧ f i = true) =
      Finset.univ.biUnion fun y : Y => Finset.univ.filter fun i : ι =>
        (insert q T).restrict (h i) = gExt y ∧ f i = true := by
    ext i
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, hiff]
    exact ⟨fun ⟨hT, hf⟩ => ⟨h i q, ⟨hT, rfl⟩, hf⟩, fun ⟨_, ⟨hT, _⟩, hf⟩ => ⟨hT, hf⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Y) fun y =>
      Finset.univ.filter fun i : ι => (insert q T).restrict (h i) = gExt y ∧ f i = true := by
    intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (hiff i y₁).mp (mem_filter.mp hi₁).2.1
    have h2 := (hiff i y₂).mp (mem_filter.mp hi₂).2.1
    exact hne (h1.2.symm.trans h2.2)
  rw [Finset.dens, hbi, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
  rfl

open Classical in
private theorem oracleComp_evalPure_dens_eq_of_isKWiseIndependentHash
    {Key D R : Type} [Fintype Key] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    [Nonempty R] {k Q : ℕ} {h : Key → D → R} (hh : IsKWiseIndependentHash k h)
    {prog : OracleComp (fun _ : D => R) Bool} (hQ : prog.IsQueryBounded Q)
    (T : Finset D) (hk : #T + Q ≤ k) (g : T → R) :
    Finset.dens (Finset.univ.filter fun key : Key =>
        T.restrict (h key) = g ∧ OracleComp.evalPure (h key) prog = true) =
      Finset.dens (Finset.univ.filter fun f : D → R =>
        T.restrict f = g ∧ OracleComp.evalPure f prog = true) := by
  have := hh.nonempty
  induction hQ generalizing T g with
  | pure a n =>
    by_cases ha : a = true
    · subst ha
      simpa only [OracleComp.evalPure_pure, and_true, id_eq] using
        (hh.dens_filter_restrict_eq (by omega) g).trans
          ((isKWiseIndependentHash_id (X := D) (Y := R) k).dens_filter_restrict_eq
            (by omega) g).symm
    · simp [ha, OracleComp.evalPure_pure]
  | liftBind q cont n _ ih =>
    by_cases hq : q ∈ T
    · have hred : ∀ (ι : Type) [Fintype ι] (fn : ι → D → R),
          (Finset.univ.filter fun i : ι => T.restrict (fn i) = g ∧
            OracleComp.evalPure (fn i) (OracleComp.query q >>= cont) = true) =
          Finset.univ.filter fun i : ι =>
            T.restrict (fn i) = g ∧ OracleComp.evalPure (fn i) (cont (g ⟨q, hq⟩)) = true := by
        intro ι _ fn
        ext i
        simp only [mem_filter, mem_univ, true_and, OracleComp.evalPure_bind,
          OracleComp.evalPure_query]
        constructor <;> rintro ⟨hT, hev⟩ <;> refine ⟨hT, ?_⟩
        · have hq' := congrFun hT ⟨q, hq⟩; dsimp [Finset.restrict] at hq'; rwa [hq'] at hev
        · have hq' := congrFun hT ⟨q, hq⟩; dsimp [Finset.restrict] at hq'; rwa [← hq'] at hev
      rw [hred Key h, hred (D → R) (fun f : D → R => f)]
      exact ih (g ⟨q, hq⟩) T (by omega) g
    · have hd1 : Finset.dens (Finset.univ.filter fun key : Key =>
            T.restrict (h key) = g ∧
              OracleComp.evalPure (h key) (OracleComp.query q >>= cont) = true) =
          ∑ y : R, Finset.dens (Finset.univ.filter fun key : Key =>
            (insert q T).restrict (h key) =
              (fun x : ↥(insert q T) => if hx : x.val ∈ T then g ⟨x.val, hx⟩ else y) ∧
              OracleComp.evalPure (h key) (OracleComp.query q >>= cont) = true) := by
        convert dens_filter_restrict_insert_sum h T q hq g fun key =>
          OracleComp.evalPure (h key) (OracleComp.query q >>= cont)
      have hd2 : Finset.dens (Finset.univ.filter fun f : D → R =>
            T.restrict f = g ∧ OracleComp.evalPure f (OracleComp.query q >>= cont) = true) =
          ∑ y : R, Finset.dens (Finset.univ.filter fun f : D → R =>
            (insert q T).restrict f =
              (fun x : ↥(insert q T) => if hx : x.val ∈ T then g ⟨x.val, hx⟩ else y) ∧
              OracleComp.evalPure f (OracleComp.query q >>= cont) = true) := by
        convert dens_filter_restrict_insert_sum (fun f : D → R => f) T q hq g fun f =>
          OracleComp.evalPure f (OracleComp.query q >>= cont)
      refine hd1.trans ((Finset.sum_congr rfl fun y _ => ?_).trans hd2.symm)
      let gExt : ↥(insert q T) → R := fun x => if hx : x.val ∈ T then g ⟨x.val, hx⟩ else y
      have hsub : ∀ (ι : Type) [Fintype ι] (fn : ι → D → R),
          (Finset.univ.filter fun i : ι => (insert q T).restrict (fn i) = gExt ∧
            OracleComp.evalPure (fn i) (OracleComp.query q >>= cont) = true) =
          Finset.univ.filter fun i : ι => (insert q T).restrict (fn i) = gExt ∧
            OracleComp.evalPure (fn i) (cont y) = true := by
        intro ι _ fn; ext i
        simp only [mem_filter, mem_univ, true_and, OracleComp.evalPure_bind,
          OracleComp.evalPure_query]
        constructor <;> rintro ⟨hT, hev⟩ <;> refine ⟨hT, ?_⟩
        · have hq' := congrFun hT ⟨q, Finset.mem_insert_self q T⟩
          dsimp only [Finset.restrict, gExt] at hq'
          simp only [hq, ↓reduceDIte] at hq'
          rwa [hq'] at hev
        · have hq' := congrFun hT ⟨q, Finset.mem_insert_self q T⟩
          dsimp only [Finset.restrict, gExt] at hq'
          simp only [hq, ↓reduceDIte] at hq'
          rwa [← hq'] at hev
      have hi1 : Finset.dens (Finset.univ.filter fun key : Key =>
            (insert q T).restrict (h key) = gExt ∧
              OracleComp.evalPure (h key) (OracleComp.query q >>= cont) = true) =
          Finset.dens (Finset.univ.filter fun key : Key =>
            (insert q T).restrict (h key) = gExt ∧
              OracleComp.evalPure (h key) (cont y) = true) := by
        convert congrArg Finset.dens (hsub Key h)
      have hi2 : Finset.dens (Finset.univ.filter fun f : D → R =>
            (insert q T).restrict f = gExt ∧
              OracleComp.evalPure f (OracleComp.query q >>= cont) = true) =
          Finset.dens (Finset.univ.filter fun f : D → R =>
            (insert q T).restrict f = gExt ∧
              OracleComp.evalPure f (cont y) = true) := by
        convert congrArg Finset.dens (hsub (D → R) (fun f : D → R => f))
      exact hi1.trans ((ih y (insert q T)
        (by rw [Finset.card_insert_of_notMem hq]; omega) gExt).trans hi2.symm)

open Classical in
private theorem bind_interpret_pure_apply_true {ι D R : Type} [Fintype ι] [Nonempty ι]
    (fn : ι → D → R) (prog : OracleComp (fun _ : D => R) Bool) :
    (((PMF.uniformOfFintype ι).bind fun i => OracleComp.interpret
        (fun q => PMF.pure (fn i q)) prog) true).toReal =
      (Finset.dens (Finset.univ.filter fun i : ι =>
        (∅ : Finset D).restrict (fn i) = (fun x => (notMem_empty _ x.property).elim) ∧
          OracleComp.evalPure (fn i) prog = true) : ℝ) := by
  have hid : ∀ i : ι, OracleComp.interpret (fun q => PMF.pure (fn i q)) prog =
      PMF.pure (OracleComp.evalPure (fn i) prog) := fun i => by
    simpa using OracleComp.interpret_pure_eq_evalPure (m := PMF) (fn i) prog
  simp_rw [hid]
  rw [Probability.PMF.bind_apply_toReal]
  have hfilt : (∑ i : ι, (PMF.uniformOfFintype ι i).toReal *
        (PMF.pure (OracleComp.evalPure (fn i) prog) true).toReal) =
      ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ *
        (if OracleComp.evalPure (fn i) prog = true then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      PMF.pure_apply]
    cases OracleComp.evalPure (fn i) prog <;> simp
  have hsub : (Finset.univ.filter fun i : ι => OracleComp.evalPure (fn i) prog = true) =
      Finset.univ.filter fun i : ι =>
        (∅ : Finset D).restrict (fn i) = (fun x => (notMem_empty _ x.property).elim) ∧
          OracleComp.evalPure (fn i) prog = true := by
    ext i
    simp only [mem_filter, mem_univ, true_and, iff_and_self]
    intro _
    funext ⟨x, hx⟩
    exact (notMem_empty _ hx).elim
  rw [hfilt, ← Finset.mul_sum, Finset.sum_boole, hsub, Finset.dens,
    NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, inv_mul_eq_div]

open Classical in
/-- Every adaptive `Q`-query PRF adversary (`Q ≤ k`) has `0` distinguishing advantage between a
`k`-wise independent hash family and a truly random function. -/
theorem prfAdvantage_eq_zero_of_isKWiseIndependentHash
    {Key D R : Type} [Fintype Key] [Nonempty Key] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] [Nonempty R] {k Q : ℕ} {h : Key → D → R}
    (hh : IsKWiseIndependentHash k h) {A : PRF.Adversary D R}
    (hQ : A.IsQueryBounded Q) (hQk : Q ≤ k) :
    PRF.advantage h A = 0 := by
  rw [PRF.advantage, PRF.eval_realExperiment, PRF.eval_idealExperiment,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind (PMF.uniformOfFintype Key) h A,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind
      (PMF.uniformOfFintype (D → R)) (fun f => f) A]
  have hzero : (Game.advantage
      ((ProbOracleComp.coinLaw A).bind fun ω => (PMF.uniformOfFintype Key).bind fun key =>
        OracleComp.interpret (fun q => PMF.pure (h key q)) (ProbOracleComp.fixCoins A ω))
      ((ProbOracleComp.coinLaw A).bind fun ω => (PMF.uniformOfFintype (D → R)).bind fun f =>
        OracleComp.interpret (fun q => PMF.pure (f q)) (ProbOracleComp.fixCoins A ω)) : ℝ) ≤ 0 := by
    refine Game.advantage_bind_le _ _ _ fun ω => ?_
    have hd := oracleComp_evalPure_dens_eq_of_isKWiseIndependentHash hh
      (ProbOracleComp.isQueryBounded_fixCoins hQ ω) ∅ (by simpa using hQk)
      (fun x => (notMem_empty _ x.property).elim)
    rw [Game.coe_advantage]
    change |((_ : PMF Bool) true).toReal - ((_ : PMF Bool) true).toReal| ≤ 0
    rw [bind_interpret_pure_apply_true h (ProbOracleComp.fixCoins A ω),
      bind_interpret_pure_apply_true (fun f : D → R => f) (ProbOracleComp.fixCoins A ω)]
    convert (show |(0 : ℝ)| ≤ 0 by simp) using 2
    rw [sub_eq_zero]
    exact_mod_cast hd
  exact NNReal.coe_eq_zero.mp (le_antisymm hzero (NNReal.coe_nonneg _))

end KWisePRF

section FeistelPolyTuple

private noncomputable def tupleQueryAux {D : Type} {k : ℕ} (x : Fin k ↪ D) :
    (m : ℕ) → m ≤ k → ProbOracleComp (fun _ : D => D) (Fin m → D)
  | 0, _ => pure Fin.elim0
  | m + 1, hm => do
    let prev ← tupleQueryAux x m (Nat.le_of_succ_le hm)
    let val ← ProbOracleComp.query (spec := fun _ : D => D) (x ⟨m, hm⟩)
    pure (Fin.snoc (α := fun _ => D) prev val)

private theorem isQueryBounded_tupleQueryAux {D : Type} {k : ℕ} (x : Fin k ↪ D) :
    ∀ (m : ℕ) (hm : m ≤ k), (tupleQueryAux x m hm).IsQueryBounded m
  | 0, _ => .pure _ 0
  | m + 1, hm => by
    have h1 := isQueryBounded_tupleQueryAux x m (Nat.le_of_succ_le hm)
    have h2 : (ProbOracleComp.query (spec := fun _ : D => D) (x ⟨m, hm⟩)).IsQueryBounded 1 :=
      OracleComp.IsCostBounded.query (Sum.inr (x ⟨m, hm⟩))
    exact OracleComp.IsCostBounded.bind h1 fun prev =>
      OracleComp.IsCostBounded.bind h2 fun val => .pure _ 0

private theorem interpret_tupleQueryAux {D : Type} {k : ℕ} (x : Fin k ↪ D) (π : D → D) :
    ∀ (m : ℕ) (hm : m ≤ k),
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (π q))
        (tupleQueryAux x m hm) =
        PMF.pure (fun i : Fin m => π (x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩))
  | 0, _ => by
    simp only [tupleQueryAux, OracleComp.interpret_pure]
    congr 1; funext i; exact Fin.elim0 i
  | m + 1, hm => by
    have ih := interpret_tupleQueryAux x π m (Nat.le_of_succ_le hm)
    change OracleComp.interpret _ (tupleQueryAux x m _ >>= fun prev =>
      ProbOracleComp.query (x ⟨m, hm⟩) >>= fun val =>
        pure (Fin.snoc (α := fun _ => D) prev val)) = _
    rw [OracleComp.interpret_bind, ih, Probability.PMF.monad_bind_eq_bind, PMF.pure_bind,
      OracleComp.interpret_bind]
    have hq : OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (π q))
        (ProbOracleComp.query (spec := fun _ : D => D) (x ⟨m, hm⟩)) =
        PMF.pure (π (x ⟨m, hm⟩)) := by
      change OracleComp.interpret _ (OracleComp.query (Sum.inr (x ⟨m, hm⟩))) = _
      rw [OracleComp.interpret_query]
    rw [hq, Probability.PMF.monad_bind_eq_bind, PMF.pure_bind, OracleComp.interpret_pure]
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp

open Classical in
private noncomputable def tupleDistinguisher {D : Type} {k : ℕ} (x : Fin k ↪ D)
    (S : Finset (Fin k → D)) : ProbOracleComp (fun _ : D => D) Bool := do
  let ys ← tupleQueryAux x k le_rfl
  pure (decide (ys ∈ S))

private theorem isQueryBounded_tupleDistinguisher {D : Type} {k : ℕ} (x : Fin k ↪ D)
    (S : Finset (Fin k → D)) :
    (tupleDistinguisher x S).IsQueryBounded k :=
  OracleComp.IsCostBounded.bind (isQueryBounded_tupleQueryAux x k le_rfl) fun _ => .pure _ 0

open Classical in
private theorem eval_tupleDistinguisher {D : Type} {k : ℕ} (x : Fin k ↪ D)
    (S : Finset (Fin k → D)) (π : D → D) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (π q))
        (tupleDistinguisher x S) =
      PMF.pure (decide ((fun i : Fin k => π (x i)) ∈ S)) := by
  change OracleComp.interpret _ (tupleQueryAux x k le_rfl >>= _) = _
  rw [OracleComp.interpret_bind, interpret_tupleQueryAux, Probability.PMF.monad_bind_eq_bind,
    PMF.pure_bind, OracleComp.interpret_pure]
  rfl

open Classical in
/-- Over a finite type `α`, applying a uniformly random permutation to a fixed `k`-tuple of
distinct elements yields a uniformly random `k`-tuple of distinct elements. -/
theorem uniformPerm_map_embedding_eq_uniform {α : Type} [Fintype α] [DecidableEq α]
    {k : ℕ} (x : Fin k ↪ α) :
    let _ : Nonempty (Fin k ↪ α) := ⟨x⟩
    (PMF.uniformOfFintype (Equiv.Perm α)).map (fun π => x.trans π.toEmbedding) =
      PMF.uniformOfFintype (Fin k ↪ α) := by
  let _ : Nonempty (Fin k ↪ α) := ⟨x⟩
  intro _
  ext e
  have hfib : (Finset.univ.filter fun π : Equiv.Perm α => e = x.trans π.toEmbedding).card =
      (extPerms (List.ofFn fun i => (x i, e i))).card := by
    rw [extPerms_ofFn_eq]
    congr 1; ext π
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h i => by rw [h]; simp, fun h => by ext i; simp [h i]⟩
  have hsum := sum_card_extPerms_ofFn x
  have hconst : ∀ e' : Fin k ↪ α, (extPerms (List.ofFn fun i => (x i, e' i))).card =
      (extPerms (List.ofFn fun i => (x i, e i))).card := fun e' => card_extPerms_ofFn_eq x e' e
  simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hMpos : 0 < Fintype.card (Fin k ↪ α) := Fintype.card_pos
  have hNpos : 0 < Fintype.card (Equiv.Perm α) := Fintype.card_pos
  have hprod : (Fintype.card (Fin k ↪ α) : ℝ) *
      ((extPerms (List.ofFn fun i => (x i, e i))).card : ℝ) =
      (Fintype.card (Equiv.Perm α) : ℝ) := by
    rw [Fintype.card_perm]; exact_mod_cast hsum
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply,
    ← ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr fun _ _ => by
      split_ifs <;> simp) (ENNReal.inv_ne_top.mpr (by positivity))]
  have hsum_real : (∑ π : Equiv.Perm α,
        if e = x.trans π.toEmbedding then (PMF.uniformOfFintype (Equiv.Perm α)) π else 0).toReal =
      ((extPerms (List.ofFn fun i => (x i, e i))).card : ℝ) /
        (Fintype.card (Equiv.Perm α) : ℝ) := by
    rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
    simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero, PMF.uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    have hfib' : #{π : Equiv.Perm α | e = x.trans π.toEmbedding} =
        #(extPerms (List.ofFn fun i => (x i, e i))) := by convert hfib
    rw [hfib', div_eq_mul_inv]
  have hdiv_eq : ((extPerms (List.ofFn fun i => (x i, e i))).card : ℝ) /
      (Fintype.card (Equiv.Perm α) : ℝ) = (Fintype.card (Fin k ↪ α) : ℝ)⁻¹ := by
    rw [div_eq_iff (by positivity)]
    calc
      ((extPerms (List.ofFn fun i => (x i, e i))).card : ℝ)
        = (Fintype.card (Fin k ↪ α) : ℝ)⁻¹ *
            ((Fintype.card (Fin k ↪ α) : ℝ) *
              ((extPerms (List.ofFn fun i => (x i, e i))).card : ℝ)) := by field_simp
      _ = _ := by rw [hprod]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  convert hsum_real.trans hdiv_eq

/-- **3-round Luby–Rackoff with `r`-wise independent polynomial round functions (`ZMod p`):**
every adaptive `Q`-query PRP adversary (`3 * Q ≤ r`) has distinguishing advantage at most
`2 * Q.choose 2 / p + Q.choose 2 / p ^ 2`. -/
theorem feistel3_polyHash_prpAdvantage_le (p r : ℕ) [Fact p.Prime]
    {A : PRF.Adversary (ZMod p × ZMod p) (ZMod p × ZMod p)} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) (h3Q : 3 * Q ≤ r) :
    (PRP.advantage
        (LubyRackoff.feistel3Cipher (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p)) A : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * (p : ℝ)⁻¹ + (Q.choose 2 : ℝ) * ((p : ℝ)⁻¹) ^ 2 := by
  have hprp := LubyRackoff.prpAdvantage_feistel3Cipher_le
    (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) hQ
  have hzero : ∀ j : ℕ, (PRF.advantage (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p)
      (LubyRackoff.feistel3Reduction _ j A) : ℝ) = 0 := fun j => by
    have hb := LubyRackoff.isQueryBounded_feistel3Reduction
      (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) j hQ
    simpa using congrArg NNReal.toReal
      (prfAdvantage_eq_zero_of_isKWiseIndependentHash
        (isKWiseIndependentHash_polynomialHash r) hb h3Q)
  simp only [hzero, Finset.sum_const_zero, zero_add, ZMod.card] at hprp
  exact hprp

open Classical in
private theorem map_toOuterMeasure_toReal_eq_sum_ite {ι Ω : Type*} [Fintype ι] [Finite Ω]
    (μ : PMF ι) (f : ι → Ω) (E : Finset Ω) :
    ((μ.map f).toOuterMeasure (E : Set Ω)).toReal =
      ∑ i : ι, if f i ∈ E then (μ i).toReal else 0 := by
  have := Fintype.ofFinite Ω
  rw [Probability.PMF.toOuterMeasure_apply_toReal]
  have hmap : ∀ y : Ω, ((μ.map f) y).toReal =
      ∑ i : ι, if y = f i then (μ i).toReal else 0 := fun y => by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun i _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
  refine (Finset.sum_congr (g := fun y : Ω =>
      ∑ i : ι, if y ∈ E ∧ y = f i then (μ i).toReal else 0) rfl fun y _ => ?_).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_))
  · by_cases hy : y ∈ E
    · simp only [Finset.mem_coe, hy, ↓reduceIte, true_and, hmap y]
    · simp only [Finset.mem_coe, hy, ↓reduceIte, false_and, Finset.sum_const_zero]
  · by_cases hi : f i ∈ E
    · have : (∑ y : Ω, if y ∈ E ∧ y = f i then (μ i).toReal else 0) = (μ i).toReal := by
        rw [Finset.sum_eq_single (f i)]
        · simp [hi]
        · intro y _ hy; simp [hy]
        · simp
      simp [hi, this]
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ => ite_eq_right_iff.mpr fun ⟨hy, he⟩ => (hi (he ▸ hy)).elim

open Classical in
private theorem map_perm_toOuterMeasure_toReal {ι D : Type} [Finite ι] [Finite D]
    {k : ℕ} (μ : PMF ι) (permOf : ι → Equiv.Perm D) (x : Fin k ↪ D)
    (E : Finset (Fin k ↪ D)) :
    let S : Finset (Fin k → D) := E.image fun y : Fin k ↪ D => (y : Fin k → D)
    ((μ.bind fun i => OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (permOf i q))
        (tupleDistinguisher x S)) true).toReal =
      ((μ.map fun i => x.trans (permOf i).toEmbedding).toOuterMeasure
        (E : Set (Fin k ↪ D))).toReal := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite D
  intro S
  simp_rw [eval_tupleDistinguisher]
  rw [Probability.PMF.bind_apply_toReal, map_toOuterMeasure_toReal_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ => ?_
  have him : (fun j : Fin k => permOf i (x j)) ∈ S ↔ x.trans (permOf i).toEmbedding ∈ E := by
    simp only [S, mem_image]
    constructor
    · rintro ⟨y, hy, hyEq⟩
      convert hy using 1; ext j; exact (congrFun hyEq j).symm
    · intro hy; exact ⟨x.trans (permOf i).toEmbedding, hy, rfl⟩
  by_cases hi : x.trans (permOf i).toEmbedding ∈ E
  · simp [him.mpr hi, PMF.pure_apply, hi]
  · simp [mt him.mp hi, PMF.pure_apply, hi]

open Classical in
private theorem tuple_dist_le_prpAdvantage {Key D : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] {k : ℕ} (cipher : Key → Equiv.Perm D) (x : Fin k ↪ D) :
    let _ : Nonempty (Fin k ↪ D) := ⟨x⟩
    let μ := (PMF.uniformOfFintype Key).map fun key => x.trans (cipher key).toEmbedding
    let q := PMF.uniformOfFintype (Fin k ↪ D)
    let E : Finset (Fin k ↪ D) := Finset.univ.filter fun y => (q y).toReal < (μ y).toReal
    let S : Finset (Fin k → D) := E.image fun y : Fin k ↪ D => ⇑y
    dist μ q ≤ (PRP.advantage cipher (tupleDistinguisher x S) : ℝ) := by
  intro _ μ q E S
  have hreal : (ProbComp.eval (PRP.realExperiment cipher (tupleDistinguisher x S)) true).toReal =
      (μ.toOuterMeasure (E : Set _)).toReal := by
    rw [PRP.realExperiment, PRF.eval_realExperiment]
    convert map_perm_toOuterMeasure_toReal (PMF.uniformOfFintype Key) cipher x E
  have hideal : (ProbComp.eval (PRP.idealExperiment (tupleDistinguisher x S)) true).toReal =
      (q.toOuterMeasure (E : Set _)).toReal := by
    rw [PRP.eval_idealExperiment]
    have hq := map_perm_toOuterMeasure_toReal (PMF.uniformOfFintype (Equiv.Perm D)) id x E
    have hmap_q : (PMF.uniformOfFintype (Equiv.Perm D)).map
        (fun i : Equiv.Perm D => x.trans (id i).toEmbedding) = q :=
      uniformPerm_map_embedding_eq_uniform x
    rw [hmap_q] at hq
    convert hq; rfl
  have hE_eq : {a | (q a).toReal < (μ a).toReal} = (E : Set _) := by
    ext a; simp [E]
  have hsub_le : dist μ q ≤
      |(ProbComp.eval (PRP.realExperiment cipher (tupleDistinguisher x S)) true).toReal -
        (ProbComp.eval (PRP.idealExperiment (tupleDistinguisher x S)) true).toReal| := by
    rw [Probability.PMF.dist_eq_toOuterMeasure_toReal_sub, hE_eq, ← hreal, ← hideal]
    exact le_abs_self _
  rw [PRP.advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  exact hsub_le

open Classical in
/-- **Single 3-round Feistel `k`-tuple distance bound:** over `ZMod p × ZMod p`, mapping a
`k`-tuple of distinct inputs (`3 * k ≤ r`) through 3-round Feistel with degree-`< r` polynomial
round functions yields a distribution within statistical distance
`2 * k.choose 2 / p + k.choose 2 / p ^ 2` of a uniform `k`-tuple of distinct elements. -/
theorem feistel3_polyHash_tuple_dist_le (p r k : ℕ) [Fact p.Prime] (h3k : 3 * k ≤ r)
    (x : Fin k ↪ ZMod p × ZMod p) :
    let _ : Nonempty (Fin k ↪ ZMod p × ZMod p) := ⟨x⟩
    let F := (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p)
    dist ((PMF.uniformOfFintype (Fin 3 → Fin r → ZMod p)).map fun keys =>
        x.trans (LubyRackoff.feistel3Cipher F keys).toEmbedding)
      (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) ≤
      2 * (k.choose 2 : ℝ) / p + (k.choose 2 : ℝ) / p ^ 2 := by
  intro _ F
  let cipher := LubyRackoff.feistel3Cipher F
  let μ := (PMF.uniformOfFintype (Fin 3 → Fin r → ZMod p)).map fun keys =>
    x.trans (cipher keys).toEmbedding
  let q := PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)
  let S : Finset (Fin k → ZMod p × ZMod p) :=
    (Finset.univ.filter fun y => (q y).toReal < (μ y).toReal).image fun y : Fin k ↪ _ => ⇑y
  have hdist := tuple_dist_le_prpAdvantage cipher x
  have hadv := feistel3_polyHash_prpAdvantage_le p r (isQueryBounded_tupleDistinguisher x S) h3k
  simpa only [div_eq_mul_inv, inv_pow] using hdist.trans hadv

end FeistelPolyTuple

section IteratedFeistel

/-- Composing `t` independent 3-round Feistel networks over `ZMod p × ZMod p`, each driven by
`3` degree-`< r` polynomials over `ZMod p`. -/
def feistel3IterPerm (p r : ℕ) [Fact p.Prime] :
    (t : ℕ) → (Fin t → Fin 3 → Fin r → ZMod p) → Equiv.Perm (ZMod p × ZMod p)
  | 0, _ => 1
  | t + 1, ks =>
    LubyRackoff.feistel3Cipher (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) (ks 0) *
      feistel3IterPerm p r t (Fin.tail ks)

private theorem dist_bind_stationary_le_two_mul {Ω : Type*} [Fintype Ω] (μ q : PMF Ω)
    (K : Ω → PMF Ω) (hq : q.bind K = q) {δ : ℝ} (hK : ∀ y : Ω, dist (K y) q ≤ δ) :
    dist (μ.bind K) q ≤ 2 * dist μ q * δ := by
  have hδ : 0 ≤ δ := by
    obtain ⟨y, _⟩ := q.support_nonempty; exact dist_nonneg.trans (hK y)
  have hpt : ∀ z : Ω, ((μ.bind K) z).toReal - (q z).toReal =
      ∑ y : Ω, ((μ y).toReal - (q y).toReal) * ((K y z).toReal - (q z).toReal) := by
    intro z
    have hq_eq : (q z).toReal = ∑ y : Ω, (q y).toReal * (K y z).toReal := by
      rw [← Probability.PMF.bind_apply_toReal q K z, hq]
    have hconst : ∑ y : Ω, ((μ y).toReal - (q y).toReal) * (q z).toReal = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Probability.PMF.sum_toReal,
        Probability.PMF.sum_toReal, sub_self, zero_mul]
    calc
      ((μ.bind K) z).toReal - (q z).toReal
        = ∑ y : Ω, (μ y).toReal * (K y z).toReal - ∑ y : Ω, (q y).toReal * (K y z).toReal -
            ∑ y : Ω, ((μ y).toReal - (q y).toReal) * (q z).toReal := by
          have hbind := Probability.PMF.bind_apply_toReal μ K z
          linarith [hq_eq, hconst, hbind]
      _ = ∑ y : Ω, ((μ y).toReal - (q y).toReal) * ((K y z).toReal - (q z).toReal) := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
  have hsum : ∑ z : Ω, |((μ.bind K) z).toReal - (q z).toReal| ≤
      ∑ y : Ω, |(μ y).toReal - (q y).toReal| * (2 * δ) := by
    calc
      ∑ z : Ω, |((μ.bind K) z).toReal - (q z).toReal|
        = ∑ z : Ω, |∑ y : Ω, ((μ y).toReal - (q y).toReal) * ((K y z).toReal - (q z).toReal)| :=
            Finset.sum_congr rfl fun z _ => congrArg abs (hpt z)
      _ ≤ ∑ z : Ω, ∑ y : Ω, |((μ y).toReal - (q y).toReal) * ((K y z).toReal - (q z).toReal)| :=
            Finset.sum_le_sum fun z _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Ω, |(μ y).toReal - (q y).toReal| * ∑ z : Ω, |(K y z).toReal - (q z).toReal| := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
            simp_rw [abs_mul, ← Finset.mul_sum]
      _ ≤ ∑ y : Ω, |(μ y).toReal - (q y).toReal| * (2 * δ) := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hKy := hK y; rw [Probability.PMF.dist_eq] at hKy; linarith
  rw [Probability.PMF.dist_eq, Probability.PMF.dist_eq, ← Finset.sum_mul] at *
  linarith

open Classical in
private theorem uniformOfFintype_embedding_bind_permMap {D ι : Type} [Fintype D]
    {k : ℕ} (ν : PMF ι) (f : ι → Equiv.Perm D) (x : Fin k ↪ D) :
    let _ : Nonempty (Fin k ↪ D) := ⟨x⟩
    (PMF.uniformOfFintype (Fin k ↪ D)).bind
        (fun y => ν.map fun i => y.trans (f i).toEmbedding) =
      PMF.uniformOfFintype (Fin k ↪ D) := by
  let _ : Nonempty (Fin k ↪ D) := ⟨x⟩
  intro _
  have key : ∀ i : ι, (PMF.uniformOfFintype (Fin k ↪ D)).map
      (fun y => y.trans (f i).toEmbedding) = PMF.uniformOfFintype (Fin k ↪ D) := fun i => by
    let e : (Fin k ↪ D) ≃ (Fin k ↪ D) :=
      { toFun := fun y => y.trans (f i).toEmbedding
        invFun := fun y => y.trans (f i).symm.toEmbedding
        left_inv := fun y => by ext j; simp
        right_inv := fun y => by ext j; simp }
    exact Probability.PMF.uniformOfFintype_map_equiv e
  have hcomm : (PMF.uniformOfFintype (Fin k ↪ D)).bind
      (fun y => ν.map fun i => y.trans (f i).toEmbedding) =
      ν.bind fun i => (PMF.uniformOfFintype (Fin k ↪ D)).map
        fun y => y.trans (f i).toEmbedding :=
    PMF.bind_comm _ _ _
  rw [hcomm]
  simp_rw [key, PMF.bind_const]

open Classical in
private theorem feistel3IterPerm_map_succ {p r t k : ℕ} [Fact p.Prime]
    (x : Fin k ↪ ZMod p × ZMod p) :
    (PMF.uniformOfFintype (Fin (t + 1) → Fin 3 → Fin r → ZMod p)).map
        (fun ks => x.trans (feistel3IterPerm p r (t + 1) ks).toEmbedding) =
      ((PMF.uniformOfFintype (Fin t → Fin 3 → Fin r → ZMod p)).map
        (fun ks => x.trans (feistel3IterPerm p r t ks).toEmbedding)).bind
          (fun y => (PMF.uniformOfFintype (Fin 3 → Fin r → ZMod p)).map
            fun k0 => y.trans (LubyRackoff.feistel3Cipher
              (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) k0).toEmbedding) := by
  let K3 := Fin 3 → Fin r → ZMod p
  let e : K3 × (Fin t → K3) ≃ (Fin (t + 1) → K3) :=
    { toFun := fun ⟨a, g⟩ => Fin.cons a g
      invFun := fun g => (g 0, Fin.tail g)
      left_inv := fun ⟨a, g⟩ => by ext i <;> simp
      right_inv := fun g => Fin.cons_self_tail g }
  have he : (PMF.uniformOfFintype (K3 × (Fin t → K3))).map e =
      PMF.uniformOfFintype (Fin (t + 1) → K3) :=
    Probability.PMF.uniformOfFintype_map_equiv e
  rw [← he, PMF.map_comp]
  ext z
  simp only [PMF.map_apply, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply,
    Fintype.card_prod, Function.comp_apply, Fintype.sum_prod_type]
  have hlhs : (∑ a : K3, ∑ b : Fin t → K3,
        if z = x.trans (feistel3IterPerm p r (t + 1) (e (a, b))).toEmbedding
        then ((Fintype.card K3 * Fintype.card (Fin t → K3) : ℕ) : ENNReal)⁻¹ else 0) =
      ∑ b : Fin t → K3, ∑ a : K3,
        if z = x.trans (feistel3IterPerm p r (t + 1) (e (a, b))).toEmbedding
        then (Fintype.card (Fin t → K3) : ENNReal)⁻¹ * (Fintype.card K3 : ENNReal)⁻¹ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · have h1 : (Fintype.card K3 : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl h1) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    · rfl
  have hrhs : (∑ y : Fin k ↪ ZMod p × ZMod p,
        (∑ ks : Fin t → K3, if y = x.trans (feistel3IterPerm p r t ks).toEmbedding
            then (Fintype.card (Fin t → K3) : ENNReal)⁻¹ else 0) *
          (∑ k0 : K3, if z = y.trans (LubyRackoff.feistel3Cipher
              (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) k0).toEmbedding
            then (Fintype.card K3 : ENNReal)⁻¹ else 0)) =
      ∑ ks : Fin t → K3, ∑ k0 : K3,
        if z = x.trans (feistel3IterPerm p r (t + 1) (e (k0, ks))).toEmbedding
        then (Fintype.card (Fin t → K3) : ENNReal)⁻¹ * (Fintype.card K3 : ENNReal)⁻¹ else 0 := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ks _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k0 _ => ?_
    rw [Finset.sum_eq_single (x.trans (feistel3IterPerm p r t ks).toEmbedding)]
    · have heq : (x.trans (feistel3IterPerm p r t ks).toEmbedding).trans
            (LubyRackoff.feistel3Cipher
              (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) k0).toEmbedding =
          x.trans (feistel3IterPerm p r (t + 1) (e (k0, ks))).toEmbedding := by
        refine DFunLike.ext _ _ fun i => ?_
        simp [feistel3IterPerm, e, Equiv.Perm.mul_apply]
      rw [heq]
      by_cases h : z = x.trans (feistel3IterPerm p r (t + 1) (e (k0, ks))).toEmbedding <;>
        simp [h]
    · intro y _ hy; simp [hy]
    · simp
  exact hlhs.trans hrhs.symm

open Classical in
/-- **Iterated Luby–Rackoff `k`-tuple distance bound:** composing `t ≥ 1` independent 3-round
Feistel permutations (`3 * k ≤ r`) reduces the statistical distance of any `k`-tuple from uniform
to `(1 / 2) * (2 * δ) ^ t`, where `δ = 2 * k.choose 2 / p + k.choose 2 / p ^ 2`. -/
theorem feistel3IterPerm_tuple_dist_le (p r t k : ℕ) [Fact p.Prime] (ht : 1 ≤ t) (h3k : 3 * k ≤ r)
    (x : Fin k ↪ ZMod p × ZMod p) :
    let _ : Nonempty (Fin k ↪ ZMod p × ZMod p) := ⟨x⟩
    let δ : ℝ := 2 * (k.choose 2 : ℝ) / p + (k.choose 2 : ℝ) / p ^ 2
    dist ((PMF.uniformOfFintype (Fin t → Fin 3 → Fin r → ZMod p)).map fun ks =>
        x.trans (feistel3IterPerm p r t ks).toEmbedding)
      (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) ≤
      (1 / 2 : ℝ) * (2 * δ) ^ t := by
  let _ : Nonempty (Fin k ↪ ZMod p × ZMod p) := ⟨x⟩
  intro _ δ
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      let e1 : (Fin 3 → Fin r → ZMod p) ≃ (Fin 1 → Fin 3 → Fin r → ZMod p) :=
        (Equiv.funUnique (Fin 1) (Fin 3 → Fin r → ZMod p)).symm
      rw [← Probability.PMF.uniformOfFintype_map_equiv e1, PMF.map_comp]
      have h1 : ((fun ks : Fin 1 → Fin 3 → Fin r → ZMod p =>
            x.trans (feistel3IterPerm p r 1 ks).toEmbedding) ∘ e1) =
          fun k0 => x.trans (LubyRackoff.feistel3Cipher
            (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) k0).toEmbedding := by
        funext k0
        dsimp [Function.comp_def]
        rw [feistel3IterPerm, feistel3IterPerm, mul_one]
        rfl
      rw [h1]
      exact (feistel3_polyHash_tuple_dist_le p r k h3k x).trans_eq (by ring)
    · have ih_t := ih (Nat.one_le_iff_ne_zero.mpr ht0)
      rw [feistel3IterPerm_map_succ x]
      let K : (Fin k ↪ ZMod p × ZMod p) → PMF (Fin k ↪ ZMod p × ZMod p) := fun y =>
        (PMF.uniformOfFintype (Fin 3 → Fin r → ZMod p)).map fun k0 =>
          y.trans (LubyRackoff.feistel3Cipher
            (polynomialHash : (Fin r → ZMod p) → ZMod p → ZMod p) k0).toEmbedding
      have hstep := dist_bind_stationary_le_two_mul
        ((PMF.uniformOfFintype (Fin t → Fin 3 → Fin r → ZMod p)).map fun ks =>
          x.trans (feistel3IterPerm p r t ks).toEmbedding)
        (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) K
        (uniformOfFintype_embedding_bind_permMap _ _ x)
        (fun y => feistel3_polyHash_tuple_dist_le p r k h3k y)
      calc
        dist _ (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p))
          ≤ 2 * dist _ (PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)) * δ := hstep
        _ ≤ 2 * ((1 / 2 : ℝ) * (2 * δ) ^ t) * δ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih_t (by norm_num))
              (by positivity)
        _ = (1 / 2 : ℝ) * (2 * δ) ^ (t + 1) := by rw [pow_succ]; ring

open Classical in
private theorem toOuterMeasure_toReal_le_add_dist {Ω : Type*} [Fintype Ω] (μ q : PMF Ω)
    (E : Finset Ω) :
    (μ.toOuterMeasure (E : Set Ω)).toReal ≤ (q.toOuterMeasure (E : Set Ω)).toReal + dist μ q := by
  rw [Probability.PMF.toOuterMeasure_apply_toReal, Probability.PMF.toOuterMeasure_apply_toReal,
    Probability.PMF.dist_eq_sum_max_sub_zero]
  simp only [Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]
  have h1 : ∑ a ∈ E, (μ a).toReal - ∑ a ∈ E, (q a).toReal ≤
      ∑ a, max ((μ a).toReal - (q a).toReal) 0 := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ a ∈ E, ((μ a).toReal - (q a).toReal)
        ≤ ∑ a ∈ E, max ((μ a).toReal - (q a).toReal) 0 :=
          Finset.sum_le_sum fun a _ => le_max_left _ _
      _ ≤ ∑ a : Ω, max ((μ a).toReal - (q a).toReal) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun a _ _ => le_max_right _ _
  linarith

open Classical in
private theorem perm_eulerian_fraction_le {n m g r_bound : ℕ} {G : SimpleGraph (Fin m)}
    (hcyc : (g : ℕ∞) ≤ G.egirth) (hg : 3 ≤ g) {edgeMap : Fin n → Sym2 (Fin m)}
    (hinj : Function.Injective edgeMap) (hmem : ∀ e', edgeMap e' ∈ G.edgeSet)
    {S_x : Finset (Fin n)} (hg_le : g ≤ S_x.card) (hkr : S_x.card ≤ r_bound) :
    ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        IsEulerianEdgeSet edgeMap (S_x.image (τ : Fin n → Fin n))).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      1 / (((n - r_bound + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) := by
  let k := S_x.card
  let E_k := Finset.univ.filter fun U : Finset (Fin n) => U.card = k ∧ IsEulerianEdgeSet edgeMap U
  let D_set := Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
    IsEulerianEdgeSet edgeMap (S_x.image (τ : Fin n → Fin n))
  have hD_le : D_set.card ≤ E_k.card * (k.factorial * (n - k).factorial) :=
    (Finset.perm_image_card_eq_subset_card_mul S_x rfl (IsEulerianEdgeSet edgeMap)).le
  let α := (g - 1) / 2
  have hk_le : k ≤ n := by simpa only [Fintype.card_fin] using S_x.card_le_univ
  have hEk := card_eulerian_subsets_le hcyc hinj hmem (by omega) hg_le hk_le
  have hch_mono : (n - r_bound + α).choose α ≤ (n - k + α).choose α :=
    Nat.choose_le_choose α (by omega)
  have hchoose_mul : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
    simpa [mul_comm, mul_assoc] using Nat.choose_mul_factorial_mul_factorial hk_le
  have hD_nat : D_set.card * (n - r_bound + α).choose α ≤ n.factorial := by
    calc
      D_set.card * (n - r_bound + α).choose α
        ≤ (E_k.card * (n - r_bound + α).choose α) * (k.factorial * (n - k).factorial) := by
            have := Nat.mul_le_mul_right ((n - r_bound + α).choose α) hD_le; nlinarith
      _ ≤ (E_k.card * (n - k + α).choose α) * (k.factorial * (n - k).factorial) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch_mono)
      _ ≤ n.choose k * (k.factorial * (n - k).factorial) := Nat.mul_le_mul_right _ hEk
      _ = n.factorial := hchoose_mul
  have hch_pos : (0 : ℝ) < ((n - r_bound + α).choose α : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left _ _))
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ hperm_pos hch_pos, Fintype.card_perm, Fintype.card_fin]
  cast_nlinarith [hD_nat]

open Classical in
private theorem uniform_embedding_eulerian_prob_le {p m g r_bound : ℕ} [Fact p.Prime]
    (e : Fin (p ^ 2) ≃ ZMod p × ZMod p) {G : SimpleGraph (Fin m)} (hcyc : (g : ℕ∞) ≤ G.egirth)
    (hg : 3 ≤ g) {edgeMap : Fin (p ^ 2) → Sym2 (Fin m)} (hinj : Function.Injective edgeMap)
    (hmem : ∀ e', edgeMap e' ∈ G.edgeSet) {S_x : Finset (Fin (p ^ 2))}
    (hg_le : g ≤ S_x.card) (hkr : S_x.card ≤ r_bound) :
    let k := S_x.card
    let x := (S_x.orderEmbOfFin rfl).toEmbedding.trans e.toEmbedding
    let E : Finset (Fin k ↪ ZMod p × ZMod p) := Finset.univ.filter fun y =>
      IsEulerianEdgeSet edgeMap (Finset.univ.image fun i : Fin k => e.symm (y i))
    let _ : Nonempty (Fin k ↪ ZMod p × ZMod p) := ⟨x⟩
    ((PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)).toOuterMeasure (E : Set _)).toReal ≤
      1 / (((p ^ 2 - r_bound + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) := by
  intro k x E _
  rw [← uniformPerm_map_embedding_eq_uniform x, map_toOuterMeasure_toReal_eq_sum_ite]
  have himg : ∀ π : Equiv.Perm (ZMod p × ZMod p),
      (Finset.univ.image fun i : Fin k => e.symm (π (x i))) =
        (S_x.image e).image (e.symm ∘ π) := by
    intro π; ext a
    simp only [mem_image, mem_univ, true_and, x]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e (S_x.orderEmbOfFin rfl i), ⟨_, S_x.orderEmbOfFin_mem rfl i, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨j, hj, rfl⟩, rfl⟩
      have hj' : j ∈ (S_x : Set (Fin (p ^ 2))) := hj
      rw [← Finset.range_orderEmbOfFin S_x rfl] at hj'
      obtain ⟨i, hi⟩ := hj'
      exact ⟨i, by simp [hi]⟩
  have hfilt : (Finset.univ.filter fun π : Equiv.Perm (ZMod p × ZMod p) =>
        x.trans π.toEmbedding ∈ E) =
      Finset.univ.filter fun π : Equiv.Perm (ZMod p × ZMod p) =>
        IsEulerianEdgeSet edgeMap ((S_x.image e).image (e.symm ∘ π)) := by
    ext π; simp [E, himg π]
  have hsum_eq : (∑ π : Equiv.Perm (ZMod p × ZMod p), if x.trans π.toEmbedding ∈ E then
        (PMF.uniformOfFintype (Equiv.Perm (ZMod p × ZMod p)) π).toReal else 0) =
      ((Finset.univ.filter fun π : Equiv.Perm (ZMod p × ZMod p) =>
          IsEulerianEdgeSet edgeMap ((S_x.image e).image (e.symm ∘ π))).card : ℝ) /
        (Fintype.card (Equiv.Perm (ZMod p × ZMod p)) : ℝ) := by
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hbij : (Finset.univ.filter fun π : Equiv.Perm (ZMod p × ZMod p) =>
        IsEulerianEdgeSet edgeMap ((S_x.image e).image (e.symm ∘ π))).card =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin (p ^ 2)) =>
        IsEulerianEdgeSet edgeMap (S_x.image (τ : Fin (p ^ 2) → Fin (p ^ 2)))).card := by
    refine Finset.card_equiv (Equiv.permCongr e.symm) fun π => ?_
    have heq : (S_x.image e).image (e.symm ∘ π) = S_x.image (⇑(e.symm.permCongr π)) := by
      rw [Finset.image_image]; refine Finset.image_congr fun i _ => ?_
      simp [Equiv.permCongr_apply]
    simp [heq]
  have hcard : Fintype.card (Equiv.Perm (ZMod p × ZMod p)) =
      Fintype.card (Equiv.Perm (Fin (p ^ 2))) := by
    simp [Fintype.card_perm, Fintype.card_prod, ZMod.card, sq]
  refine le_trans (le_of_eq ?_) (perm_eulerian_fraction_le hcyc hg hinj hmem hg_le hkr)
  have hgoal : (∑ π : Equiv.Perm (ZMod p × ZMod p), if x.trans π.toEmbedding ∈ E then
        (PMF.uniformOfFintype (Equiv.Perm (ZMod p × ZMod p)) π).toReal else 0) =
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin (p ^ 2)) =>
          IsEulerianEdgeSet edgeMap (S_x.image (τ : Fin (p ^ 2) → Fin (p ^ 2)))).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin (p ^ 2))) : ℝ) := by
    rw [← hbij, ← hcard]
    convert hsum_eq
  convert hgoal

open Classical in
/-- **Iterated Luby–Rackoff Eulerian miss bound:** for a high-girth 1-detector on `Fin (p ^ 2)`
and any nonempty difference set `S_x` of size at most `r_bound` (`3 * r_bound ≤ rPoly`, `t ≥ 1`),
the probability that `feistel3IterPerm p rPoly t ks` maps `S_x` to an Eulerian edge subset is at
most `1 / (p ^ 2 - r_bound + α).choose α + (1 / 2) * (2 * δ) ^ t`. -/
theorem feistel3IterPerm_eulerian_prob_le {p m g r_bound rPoly t : ℕ} [Fact p.Prime]
    (e : Fin (p ^ 2) ≃ ZMod p × ZMod p) {G : SimpleGraph (Fin m)} (hcyc : (g : ℕ∞) ≤ G.egirth)
    (hg : 3 ≤ g) {edgeMap : Fin (p ^ 2) → Sym2 (Fin m)} (hinj : Function.Injective edgeMap)
    (hmem : ∀ e', edgeMap e' ∈ G.edgeSet) {S_x : Finset (Fin (p ^ 2))}
    (hSx_ne : S_x.Nonempty) (ht : 1 ≤ t) (hkr : S_x.card ≤ r_bound) (h3r : 3 * r_bound ≤ rPoly) :
    ((Finset.univ.filter fun ks : Fin t → Fin 3 → Fin rPoly → ZMod p =>
        IsEulerianEdgeSet edgeMap
          (S_x.image fun i => e.symm (feistel3IterPerm p rPoly t ks (e i)))).card : ℝ) /
        (Fintype.card (Fin t → Fin 3 → Fin rPoly → ZMod p) : ℝ) ≤
      1 / (((p ^ 2 - r_bound + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
        (1 / 2 : ℝ) * (2 * (2 * (r_bound.choose 2 : ℝ) / p +
          (r_bound.choose 2 : ℝ) / p ^ 2)) ^ t := by
  by_cases hkg : S_x.card < g
  · have hemp : (Finset.univ.filter fun ks : Fin t → Fin 3 → Fin rPoly → ZMod p =>
        IsEulerianEdgeSet edgeMap
          (S_x.image fun i => e.symm (feistel3IterPerm p rPoly t ks (e i)))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ks _ heul
      have hinj_map : Function.Injective fun i : Fin (p ^ 2) =>
          e.symm (feistel3IterPerm p rPoly t ks (e i)) :=
        e.symm.injective.comp ((feistel3IterPerm p rPoly t ks).injective.comp e.injective)
      have hlt : (S_x.image fun i => e.symm (feistel3IterPerm p rPoly t ks (e i))).card < g := by
        rwa [Finset.card_image_of_injective S_x hinj_map]
      exact not_isEulerian_of_card_lt_girth hcyc hinj hmem
        (hSx_ne.image fun i => e.symm (feistel3IterPerm p rPoly t ks (e i))) hlt heul
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  · have hg_le : g ≤ S_x.card := le_of_not_gt hkg
    let k := S_x.card
    let x := (S_x.orderEmbOfFin rfl).toEmbedding.trans e.toEmbedding
    let E : Finset (Fin k ↪ ZMod p × ZMod p) := Finset.univ.filter fun y =>
      IsEulerianEdgeSet edgeMap (Finset.univ.image fun i : Fin k => e.symm (y i))
    let _ : Nonempty (Fin k ↪ ZMod p × ZMod p) := ⟨x⟩
    let μ := (PMF.uniformOfFintype (Fin t → Fin 3 → Fin rPoly → ZMod p)).map fun ks =>
      x.trans (feistel3IterPerm p rPoly t ks).toEmbedding
    let q := PMF.uniformOfFintype (Fin k ↪ ZMod p × ZMod p)
    have himg : ∀ ks, (S_x.image fun i => e.symm (feistel3IterPerm p rPoly t ks (e i))) =
        Finset.univ.image fun i : Fin k =>
          e.symm ((x.trans (feistel3IterPerm p rPoly t ks).toEmbedding) i) := by
      intro ks; ext a
      simp only [mem_image, mem_univ, true_and, x]
      refine ⟨fun ⟨j, hj, h⟩ => ?_,
        fun ⟨i, h⟩ => ⟨S_x.orderEmbOfFin rfl i, S_x.orderEmbOfFin_mem rfl i, h⟩⟩
      have hj' : j ∈ (S_x : Set (Fin (p ^ 2))) := hj
      rw [← Finset.range_orderEmbOfFin S_x rfl] at hj'
      obtain ⟨i, hi⟩ := hj'; exact ⟨i, by simp [hi, h]⟩
    have hμ_eq : ((Finset.univ.filter fun ks : Fin t → Fin 3 → Fin rPoly → ZMod p =>
          IsEulerianEdgeSet edgeMap
            (S_x.image fun i => e.symm (feistel3IterPerm p rPoly t ks (e i)))).card : ℝ) /
          (Fintype.card (Fin t → Fin 3 → Fin rPoly → ZMod p) : ℝ) =
        (μ.toOuterMeasure (E : Set _)).toReal := by
      rw [map_toOuterMeasure_toReal_eq_sum_ite]
      have hfilt : (Finset.univ.filter fun ks : Fin t → Fin 3 → Fin rPoly → ZMod p =>
            IsEulerianEdgeSet edgeMap
              (S_x.image fun i => e.symm (feistel3IterPerm p rPoly t ks (e i)))) =
          Finset.univ.filter fun ks => x.trans (feistel3IterPerm p rPoly t ks).toEmbedding ∈ E := by
        ext ks; simp [E, himg ks]
      simp only [hfilt, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hdist_k := feistel3IterPerm_tuple_dist_le p rPoly t k ht
      ((Nat.mul_le_mul_left 3 hkr).trans h3r) x
    have hch_le : (k.choose 2 : ℝ) ≤ (r_bound.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 hkr
    have hδ_le : 2 * (k.choose 2 : ℝ) / p + (k.choose 2 : ℝ) / p ^ 2 ≤
        2 * (r_bound.choose 2 : ℝ) / p + (r_bound.choose 2 : ℝ) / p ^ 2 := by gcongr
    have hpow_le : (1 / 2 : ℝ) * (2 * (2 * (k.choose 2 : ℝ) / p + (k.choose 2 : ℝ) / p ^ 2)) ^ t ≤
        (1 / 2 : ℝ) * (2 * (2 * (r_bound.choose 2 : ℝ) / p +
          (r_bound.choose 2 : ℝ) / p ^ 2)) ^ t := by gcongr
    rw [hμ_eq]
    exact (toOuterMeasure_toReal_le_add_dist μ q E).trans
      (add_le_add (uniform_embedding_eulerian_prob_le e hcyc hg hinj hmem hg_le hkr)
        (hdist_k.trans hpow_le))

end IteratedFeistel

end Cslib.MCSP.SharpMagnification
