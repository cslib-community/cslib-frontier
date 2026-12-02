/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin

/-!
# Aggregate Message Authentication Codes

Algebraic completeness, multi-query random-function unforgeability, and structural cancellation
boundaries for Katz–Lindell aggregate MACs over an additive commutative group of tags.

In the aggregate MAC construction of Katz and Lindell (Journal of Cryptology, 2008), each entry
consists of a key-or-sender identifier `key : K` and a message `msg : M`, and an aggregate tag for
a batch of entries `Fin n → Entry K M` is the sum of the individual tags in a finite additive
commutative group `T`.

## Main definitions

* `Cslib.Crypto.Primitives.AggregateMAC.Entry`: key-message pair authenticated in a batch.
* `Cslib.Crypto.Primitives.AggregateMAC.aggMac`: sum of entry tags over a finite batch.
* `Cslib.Crypto.Primitives.AggregateMAC.aggVerify`: acceptance predicate checking whether a
  candidate tag equals `aggMac`.
* `Cslib.Crypto.Primitives.AggregateMAC.entryCount`: multiplicity of an entry in a batch.
* `Cslib.Crypto.Primitives.AggregateMAC.Forgery`: adaptive batch length, entry vector, and candidate
  tag produced by an adversary.
* `Cslib.Crypto.Primitives.AggregateMAC.consistentFuns`: random-function family agreeing with a
  fixed transcript of oracle responses on a finite query set.

## Main results

* `Cslib.Crypto.Primitives.AggregateMAC.aggVerify_sum_of_valid`: aggregating individually valid tags
  satisfies `aggVerify`.
* `Cslib.Crypto.Primitives.AggregateMAC.aggMac_append`: aggregation commutes with batch
  concatenation via `Fin.addCases`.
* `Cslib.Crypto.Primitives.AggregateMAC.aggMac_comp_equiv` and
  `Cslib.Crypto.Primitives.AggregateMAC.aggVerify_comp_equiv`: aggregation and verification are
  invariant under reordering batch entries.
* `Cslib.Crypto.Primitives.AggregateMAC.aggMac_update`: updating a single oracle entry shifts
  `aggMac` by `entryCount` times the new tag while fixing all remaining entries.
* `Cslib.Crypto.Primitives.AggregateMAC.eval_aggVerify_update_uniform`: resampling one entry with
  multiplicity coprime to `Fintype.card T` succeeds with probability `(Fintype.card T)⁻¹`.
* `Cslib.Crypto.Primitives.AggregateMAC.eval_aggVerify_randomOracle_eq` and
  `Cslib.Crypto.Primitives.AggregateMAC.eval_aggVerify_randomOracle_unique_eq`: adaptive
  adversaries retaining an unqueried entry of coprime multiplicity (in particular, multiplicity
  `1`) forge with exact probability `(Fintype.card T)⁻¹`.
* `Cslib.Crypto.Primitives.AggregateMAC.consistentFuns_nonempty` and
  `Cslib.Crypto.Primitives.AggregateMAC.eval_aggVerify_cond_randomOracle_eq`: conditioned on any
  consistent query transcript, verifying a batch with an unqueried coprime-multiplicity entry has
  exact probability `(Fintype.card T)⁻¹`.
* `Cslib.Crypto.Primitives.AggregateMAC.aggMac_dup_eq_zero`,
  `Cslib.Crypto.Primitives.AggregateMAC.eval_aggVerify_dup_eq_one`, and
  `Cslib.Crypto.Primitives.AggregateMAC.aggVerify_cancel_middle`: negative boundaries in groups of
  exponent two, where duplicating an unqueried entry produces tag `0`, forges with probability `1`,
  and overlapping batches cancel their shared sub-batch.

## Scope

This module formalizes algebraic correctness, single-point coprime resampling, unconditional
random-function forgery probabilities (joint and transcript-conditioned), and structural
characteristic-two cancellation attacks. Computational reductions from pseudorandom functions or
base MAC EUF-CMA security are out of scope.
-/

public section

namespace Cslib.Crypto.Primitives.AggregateMAC

open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset uniformOfFintype_map_equiv
  toOuterMeasure_uniformOfFintype uniformOfFintype_bind_bind_adaptiveUpdate
  uniformOfFintype_bind_bind_fst_equiv uniformOfFintype_finset_map_val)

variable {K M T : Type*}

/-! ### Entries, Aggregation, and Verification -/

/-- A key-message entry authenticated inside an aggregate MAC batch. -/
structure Entry (K M : Type*) where
  /-- Key identifier (or secret key) associated with the entry. -/
  key : K
  /-- Authenticated message payload. -/
  msg : M

instance [DecidableEq K] [DecidableEq M] : DecidableEq (Entry K M) :=
  fun a b =>
    match a, b with
    | ⟨k₁, m₁⟩, ⟨k₂, m₂⟩ =>
      if hk : k₁ = k₂ then
        if hm : m₁ = m₂ then isTrue (by subst hk; subst hm; rfl)
        else isFalse (fun h => hm (congrArg Entry.msg h))
      else isFalse (fun h => hk (congrArg Entry.key h))

instance [Fintype K] [Fintype M] : Fintype (Entry K M) :=
  Fintype.ofEquiv (K × M)
    { toFun := fun p => match p with | (k, m) => ⟨k, m⟩
      invFun := fun e => (e.key, e.msg)
      left_inv := fun p => match p with | (_, _) => rfl
      right_inv := fun _ => rfl }

/-- Aggregate MAC tag obtained by summing individual tags over a batch of entries. -/
@[expose] def aggMac [AddCommMonoid T] (eval : Entry K M → T) {n : ℕ}
    (entries : Fin n → Entry K M) : T :=
  ∑ i : Fin n, eval (entries i)

/-- Verification predicate checking whether a candidate tag matches `aggMac`. -/
@[expose] def aggVerify [AddCommMonoid T] (eval : Entry K M → T) {n : ℕ}
    (entries : Fin n → Entry K M) (tag : T) : Prop :=
  aggMac eval entries = tag

instance [AddCommMonoid T] [DecidableEq T] (eval : Entry K M → T) {n : ℕ}
    (entries : Fin n → Entry K M) (tag : T) : Decidable (aggVerify eval entries tag) :=
  inferInstanceAs (Decidable (aggMac eval entries = tag))

/-- Multiplicity of an entry `e` inside a finite batch `entries`. -/
@[expose] def entryCount [DecidableEq K] [DecidableEq M] {n : ℕ}
    (entries : Fin n → Entry K M) (e : Entry K M) : ℕ :=
  (Finset.univ.filter fun i => entries i = e).card

/-- Aggregating individually valid tags always passes aggregate verification. -/
theorem aggVerify_sum_of_valid [AddCommMonoid T] (eval : Entry K M → T) {n : ℕ}
    (entries : Fin n → Entry K M) (tags : Fin n → T)
    (h : ∀ i, tags i = eval (entries i)) :
    aggVerify eval entries (∑ i, tags i) :=
  Finset.sum_congr rfl fun i _ => (h i).symm

/-- Concatenating two entry batches adds their aggregate tags. -/
theorem aggMac_append [AddCommMonoid T] (eval : Entry K M → T) {m n : ℕ}
    (lhs : Fin m → Entry K M) (rhs : Fin n → Entry K M) :
    aggMac eval (Fin.addCases lhs rhs) = aggMac eval lhs + aggMac eval rhs := by
  simp only [aggMac, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

/-- Reindexing a batch by an equivalence leaves its aggregate tag unchanged. -/
theorem aggMac_comp_equiv [AddCommMonoid T] (eval : Entry K M → T) {m n : ℕ}
    (e : Fin m ≃ Fin n) (entries : Fin n → Entry K M) :
    aggMac eval (entries ∘ e) = aggMac eval entries :=
  Equiv.sum_comp e (fun i => eval (entries i))

/-- Verification is invariant under reordering a batch along an equivalence. -/
theorem aggVerify_comp_equiv [AddCommMonoid T] (eval : Entry K M → T) {m n : ℕ}
    (e : Fin m ≃ Fin n) (entries : Fin n → Entry K M) (tag : T) :
    aggVerify eval (entries ∘ e) tag ↔ aggVerify eval entries tag := by
  simp only [aggVerify, aggMac_comp_equiv]

/-- Updating the oracle at `eStar` to `t` replaces its contribution by `entryCount • t` while
keeping the sum over all entries distinct from `eStar` unchanged. -/
theorem aggMac_update [AddCommMonoid T] [DecidableEq K] [DecidableEq M]
    (eval : Entry K M → T) (eStar : Entry K M) (t : T) {n : ℕ}
    (entries : Fin n → Entry K M) :
    aggMac (Function.update eval eStar t) entries =
      entryCount entries eStar • t +
        ∑ i ∈ Finset.univ.filter (fun i => entries i ≠ eStar), eval (entries i) := by
  classical
  have hsplit :
      (∑ i : Fin n, Function.update eval eStar t (entries i)) =
        (∑ i ∈ Finset.univ.filter (fun i => entries i = eStar),
          Function.update eval eStar t (entries i)) +
          ∑ i ∈ Finset.univ.filter (fun i => ¬ entries i = eStar),
            Function.update eval eStar t (entries i) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => entries i = eStar)
      (fun i => Function.update eval eStar t (entries i))).symm
  rw [aggMac, hsplit]
  congr 1
  · calc
      (∑ i ∈ Finset.univ.filter (fun i => entries i = eStar),
          Function.update eval eStar t (entries i))
          = ∑ _i ∈ Finset.univ.filter (fun i => entries i = eStar), t := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [(Finset.mem_filter.mp hi).right]
      _ = entryCount entries eStar • t := by
            simp [entryCount]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [Function.update_of_ne (Finset.mem_filter.mp hi).right]

/-! ### Coprime Finite-Group Scaling and Single-Point Uniformity -/

private theorem injective_nsmul_add [AddCommGroup T] [Fintype T]
    (c : ℕ) (hc : Nat.Coprime c (Fintype.card T)) (offset : T) :
    Function.Injective (fun t : T => c • t + offset) := by
  intro t₁ t₂ h
  have hmul : c • t₁ = c • t₂ := add_right_cancel h
  have hcard : ∀ t : T, Fintype.card T • t = 0 := fun t => by
    rw [← Nat.card_eq_fintype_card, card_nsmul_eq_zero']
  have hbez : (1 : ℤ) = (c : ℤ) * c.gcdA (Fintype.card T) +
      (Fintype.card T : ℤ) * c.gcdB (Fintype.card T) := by
    have hg := Nat.gcd_eq_gcd_ab c (Fintype.card T)
    rw [hc.gcd_eq_one] at hg
    simpa using hg
  have hrecon : ∀ t : T, t = c.gcdB (Fintype.card T) • (Fintype.card T • t) +
      c.gcdA (Fintype.card T) • (c • t) := fun t => by
    calc
      t = (1 : ℤ) • t := (one_zsmul t).symm
      _ = ((c : ℤ) * c.gcdA (Fintype.card T) +
            (Fintype.card T : ℤ) * c.gcdB (Fintype.card T)) • t := by rw [hbez]
      _ = ((c : ℤ) * c.gcdA (Fintype.card T)) • t +
            ((Fintype.card T : ℤ) * c.gcdB (Fintype.card T)) • t := add_zsmul _ _ _
      _ = (c.gcdA (Fintype.card T) * (c : ℤ)) • t +
            (c.gcdB (Fintype.card T) * (Fintype.card T : ℤ)) • t := by
            simp only [mul_comm]
      _ = c.gcdA (Fintype.card T) • ((c : ℤ) • t) +
            c.gcdB (Fintype.card T) • ((Fintype.card T : ℤ) • t) := by
            simp only [mul_zsmul]
      _ = c.gcdB (Fintype.card T) • (Fintype.card T • t) +
            c.gcdA (Fintype.card T) • (c • t) := by
            rw [add_comm]
            simp only [natCast_zsmul]
  rw [hrecon t₁, hrecon t₂, hcard t₁, hcard t₂, hmul]

private noncomputable def coprimeAffineEquiv [AddCommGroup T] [Fintype T]
    (c : ℕ) (hc : Nat.Coprime c (Fintype.card T)) (offset : T) : T ≃ T :=
  Equiv.ofBijective (fun t => c • t + offset)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective_nsmul_add c hc offset, rfl⟩)

private theorem map_aggMac_update_uniform [AddCommGroup T] [Fintype T]
    [DecidableEq K] [DecidableEq M]
    (eval : Entry K M → T) (eStar : Entry K M) {n : ℕ}
    (entries : Fin n → Entry K M)
    (hc : Nat.Coprime (entryCount entries eStar) (Fintype.card T)) :
    (uniformOfFintype T).map (fun t => aggMac (Function.update eval eStar t) entries) =
      uniformOfFintype T := by
  let offset := ∑ i ∈ Finset.univ.filter (fun i => entries i ≠ eStar), eval (entries i)
  have hfn : (fun t => aggMac (Function.update eval eStar t) entries) =
      coprimeAffineEquiv (entryCount entries eStar) hc offset := by
    funext t
    exact aggMac_update eval eStar t entries
  rw [hfn]
  exact uniformOfFintype_map_equiv _

/-- Resampling a single entry `eStar` whose batch multiplicity is coprime to `Fintype.card T`
makes verification against any fixed tag succeed with exact probability `(Fintype.card T)⁻¹`. -/
theorem eval_aggVerify_update_uniform [AddCommGroup T] [Fintype T]
    [DecidableEq K] [DecidableEq M]
    (eval : Entry K M → T) (eStar : Entry K M) {n : ℕ}
    (entries : Fin n → Entry K M) (tag : T)
    (hc : Nat.Coprime (entryCount entries eStar) (Fintype.card T)) :
    (uniformOfFintype T).toOuterMeasure
      {t | aggVerify (Function.update eval eStar t) entries tag} =
      (Fintype.card T : ℝ≥0∞)⁻¹ := by
  classical
  let g : T → T := fun t => aggMac (Function.update eval eStar t) entries
  have hset : {t | aggVerify (Function.update eval eStar t) entries tag} = g ⁻¹' {tag} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, map_aggMac_update_uniform eval eStar entries hc,
    toOuterMeasure_uniformOfFintype]
  have hfilter : Finset.univ.filter (fun t : T => t ∈ ({tag} : Set T)) = {tag} := by
    ext t
    simp
  rw [hfilter, Finset.card_singleton, Nat.cast_one, one_mul]

/-! ### Unconditional Multi-Query Random-Function Security -/

/-- Adaptive forgery attempt specifying a batch size, entry sequence, and candidate tag. -/
structure Forgery (K M T : Type*) where
  /-- Number of entries in the forged batch. -/
  size : ℕ
  /-- Batch entries submitted for aggregate verification. -/
  entries : Fin size → Entry K M
  /-- Candidate aggregate tag. -/
  tag : T

/-- Random functions agreeing with oracle responses `v` on all entries in `S`. -/
@[expose] def consistentFuns [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
    [Fintype T] [DecidableEq T] (S : Finset (Entry K M)) (v : (q : S) → T) :
    Finset (Entry K M → T) :=
  Finset.univ.filter fun f => S.restrict f = v

/-- The set of random functions consistent with a transcript `v` on `S` is nonempty. -/
theorem consistentFuns_nonempty [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
    [Zero T] [Fintype T] [DecidableEq T] (S : Finset (Entry K M)) (v : (q : S) → T) :
    (consistentFuns S v).Nonempty := by
  refine ⟨fun e => if h : e ∈ S then v ⟨e, h⟩ else 0, ?_⟩
  rw [consistentFuns, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  ext ⟨e, he⟩
  simp [Finset.restrict, he]

private theorem toOuterMeasure_eq_map_decide_true {α : Type*} (p : PMF α)
    (P : α → Prop) [DecidablePred P] :
    p.toOuterMeasure {a | P a} = (p.map (fun a => decide (P a))) true := by
  rw [PMF.toOuterMeasure_apply, PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : P a <;> simp [ha]

private theorem bind_update_verify_eq_inv [AddCommGroup T] [Fintype T] [DecidableEq T]
    [DecidableEq K] [DecidableEq M]
    (p : PMF (Entry K M → T))
    (pick : (Entry K M → T) → Entry K M)
    (target : (Entry K M → T) → Forgery K M T)
    (hcop : ∀ f, Nat.Coprime (entryCount (target f).entries (pick f)) (Fintype.card T)) :
    (p.bind fun f => (uniformOfFintype T).bind fun t =>
      PMF.pure (decide (aggVerify (Function.update f (pick f) t)
        (target f).entries (target f).tag))) true =
      (Fintype.card T : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_apply]
  have hinner : ∀ f : Entry K M → T,
      ((uniformOfFintype T).bind fun t =>
        PMF.pure (decide (aggVerify (Function.update f (pick f) t)
          (target f).entries (target f).tag))) true =
        (Fintype.card T : ℝ≥0∞)⁻¹ := by
    intro f
    rw [show (fun t => PMF.pure (decide (aggVerify (Function.update f (pick f) t)
        (target f).entries (target f).tag))) =
        PMF.pure ∘ (fun t => decide (aggVerify (Function.update f (pick f) t)
          (target f).entries (target f).tag)) from rfl,
      PMF.bind_pure_comp,
      ← toOuterMeasure_eq_map_decide_true (uniformOfFintype T)
        (fun t => aggVerify (Function.update f (pick f) t) (target f).entries (target f).tag)]
    exact eval_aggVerify_update_uniform f (pick f) (target f).entries (target f).tag (hcop f)
  simp only [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Any adaptive adversary querying `queries` whose forged batch retains an unqueried entry
`pickFresh` of multiplicity coprime to `Fintype.card T` forges with exact probability
`(Fintype.card T)⁻¹` over a uniform random function `Entry K M → T`. -/
theorem eval_aggVerify_randomOracle_eq [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
    [AddCommGroup T] [Fintype T]
    (queries : Finset (Entry K M))
    (A : ((q : queries) → T) → Forgery K M T)
    (pickFresh : ((q : queries) → T) → Entry K M)
    (hfresh : ∀ v, pickFresh v ∉ queries)
    (hcop : ∀ v, Nat.Coprime (entryCount (A v).entries (pickFresh v)) (Fintype.card T)) :
    (uniformOfFintype (Entry K M → T)).toOuterMeasure
      {f | aggVerify f (A (queries.restrict f)).entries (A (queries.restrict f)).tag} =
      (Fintype.card T : ℝ≥0∞)⁻¹ := by
  classical
  let p : (Entry K M → T) → Entry K M := fun f => pickFresh (queries.restrict f)
  let target : (Entry K M → T) → Forgery K M T := fun f => A (queries.restrict f)
  have hres : ∀ f t, queries.restrict (Function.update f (p f) t) = queries.restrict f := by
    intro f t
    ext ⟨e, he⟩
    change Function.update f (pickFresh (queries.restrict f)) t e = f e
    rw [Function.update_of_ne (ne_of_mem_of_not_mem he (hfresh _))]
  have hp : ∀ f t, p (Function.update f (p f) t) = p f := fun f t => by
    simp only [p, hres f t]
  let g : (Entry K M → T) → PMF Bool := fun f =>
    PMF.pure (decide (aggVerify f (target f).entries (target f).tag))
  have hadapt := uniformOfFintype_bind_bind_adaptiveUpdate p hp g
  rw [toOuterMeasure_eq_map_decide_true, ← PMF.bind_pure_comp]
  change ((uniformOfFintype (Entry K M → T)).bind g) true = (Fintype.card T : ℝ≥0∞)⁻¹
  rw [← hadapt]
  have hsimp :
      ((uniformOfFintype (Entry K M → T)).bind fun f =>
        (uniformOfFintype T).bind fun t => g (Function.update f (p f) t)) =
        (uniformOfFintype (Entry K M → T)).bind fun f =>
          (uniformOfFintype T).bind fun t =>
            PMF.pure (decide (aggVerify (Function.update f (p f) t)
              (target f).entries (target f).tag)) := by
    refine congrArg (PMF.bind _) (funext fun f => congrArg (PMF.bind _) (funext fun t => ?_))
    refine congrArg PMF.pure (decide_eq_decide.mpr ?_)
    dsimp only [target]
    rw [hres f t]
  rw [hsimp]
  exact bind_update_verify_eq_inv (uniformOfFintype (Entry K M → T)) p target
    fun f => hcop (queries.restrict f)

/-- Specialization of `eval_aggVerify_randomOracle_eq` when the unqueried entry occurs once. -/
theorem eval_aggVerify_randomOracle_unique_eq [Fintype K] [Fintype M]
    [DecidableEq K] [DecidableEq M] [AddCommGroup T] [Fintype T]
    (queries : Finset (Entry K M))
    (A : ((q : queries) → T) → Forgery K M T)
    (pickFresh : ((q : queries) → T) → Entry K M)
    (hfresh : ∀ v, pickFresh v ∉ queries)
    (huniq : ∀ v, entryCount (A v).entries (pickFresh v) = 1) :
    (uniformOfFintype (Entry K M → T)).toOuterMeasure
      {f | aggVerify f (A (queries.restrict f)).entries (A (queries.restrict f)).tag} =
      (Fintype.card T : ℝ≥0∞)⁻¹ :=
  eval_aggVerify_randomOracle_eq queries A pickFresh hfresh fun v => by
    rw [huniq v]
    exact Nat.coprime_one_left _

/-- Conditioned on any fixed query transcript `(S, v)`, verifying a batch containing an unqueried
entry `eStar ∉ S` of coprime multiplicity succeeds with exact probability `(Fintype.card T)⁻¹`. -/
theorem eval_aggVerify_cond_randomOracle_eq [Fintype K] [Fintype M]
    [DecidableEq K] [DecidableEq M] [AddCommGroup T] [Fintype T] [DecidableEq T]
    (S : Finset (Entry K M)) (v : (q : S) → T)
    (attempt : Forgery K M T) (eStar : Entry K M) (heStar : eStar ∉ S)
    (hcop : Nat.Coprime (entryCount attempt.entries eStar) (Fintype.card T)) :
    (uniformOfFinset (consistentFuns S v) (consistentFuns_nonempty S v)).toOuterMeasure
      {f | aggVerify f attempt.entries attempt.tag} =
      (Fintype.card T : ℝ≥0∞)⁻¹ := by
  have hne : (consistentFuns S v).Nonempty := consistentFuns_nonempty S v
  have : Nonempty (consistentFuns S v) := Finset.nonempty_coe_sort.mpr hne
  have hmem : ∀ f : consistentFuns S v, ∀ t : T,
      Function.update f.val eStar t ∈ consistentFuns S v := by
    intro f t
    have hf : S.restrict f.val = v := by
      simpa only [consistentFuns, Finset.mem_filter, Finset.mem_univ, true_and] using f.property
    have hrest : S.restrict (Function.update f.val eStar t) = S.restrict f.val := by
      ext ⟨e, he⟩
      change Function.update f.val eStar t e = f.val e
      rw [Function.update_of_ne (ne_of_mem_of_not_mem he heStar)]
    simp only [consistentFuns, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hrest.trans hf
  let swap : consistentFuns S v × T → consistentFuns S v × T := fun p =>
    match p with
    | (f, t) => (⟨Function.update f.val eStar t, hmem f t⟩, f.val eStar)
  have hswap : Function.Involutive swap := by
    rintro ⟨⟨f, hf⟩, t⟩
    apply Prod.ext
    · apply Subtype.ext
      simp [swap, Function.update_idem, Function.update_eq_self]
    · simp [swap, Function.update_self]
  let g : consistentFuns S v → PMF Bool := fun f =>
    PMF.pure (decide (aggVerify f.val attempt.entries attempt.tag))
  have heq := uniformOfFintype_bind_bind_fst_equiv hswap.toPerm g
  have hmap := uniformOfFintype_finset_map_val (consistentFuns S v)
  rw [toOuterMeasure_eq_map_decide_true, ← hmap, PMF.map_comp, ← PMF.bind_pure_comp]
  change ((uniformOfFintype (consistentFuns S v)).bind g) true = (Fintype.card T : ℝ≥0∞)⁻¹
  rw [← heq]
  dsimp only [g, Function.Involutive.toPerm, Equiv.coe_fn_mk, swap]
  have hlift := bind_update_verify_eq_inv
    (uniformOfFinset (consistentFuns S v) hne)
    (fun _ => eStar) (fun _ => attempt) (fun _ => hcop)
  rw [← hmap, PMF.bind_map] at hlift
  exact hlift

/-! ### Negative Structural Boundaries in Groups of Exponent Two -/

/-- Duplicating any entry in a group where `∀ x, x + x = 0` produces a zero aggregate tag. -/
theorem aggMac_dup_eq_zero [AddCommMonoid T] (htwo : ∀ x : T, x + x = 0)
    (eval : Entry K M → T) (e : Entry K M) :
    aggMac eval (fun _ : Fin 2 => e) = 0 := by
  simp only [aggMac, Fin.sum_univ_two]
  exact htwo (eval e)

/-- In a group where `∀ x, x + x = 0`, an adversary that never queries `e` still forges on the
duplicated pair `[e, e]` with tag `0` with probability `1`. -/
theorem eval_aggVerify_dup_eq_one [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
    [AddCommMonoid T] [Fintype T]
    (htwo : ∀ x : T, x + x = 0) (e : Entry K M) :
    (uniformOfFintype (Entry K M → T)).toOuterMeasure
      {f | aggVerify f (fun _ : Fin 2 => e) 0} = 1 := by
  classical
  have hall : {f : Entry K M → T | aggVerify f (fun _ : Fin 2 => e) 0} = Set.univ := by
    ext f
    simp [aggVerify, aggMac_dup_eq_zero htwo f e]
  rw [hall, toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- In a group where `∀ x, x + x = 0`, valid tags `τ₁` for `lhs ++ shared` and `τ₂` for
`shared ++ rhs` combine to `τ₁ + τ₂` as a valid tag for `lhs ++ rhs`. -/
theorem aggVerify_cancel_middle [AddCommGroup T] (htwo : ∀ x : T, x + x = 0)
    (eval : Entry K M → T) {m k n : ℕ}
    (lhs : Fin m → Entry K M) (shared : Fin k → Entry K M) (rhs : Fin n → Entry K M)
    {τ₁ τ₂ : T}
    (h₁ : aggVerify eval (Fin.addCases lhs shared) τ₁)
    (h₂ : aggVerify eval (Fin.addCases shared rhs) τ₂) :
    aggVerify eval (Fin.addCases lhs rhs) (τ₁ + τ₂) := by
  have hsum₁ : aggMac eval lhs + aggMac eval shared = τ₁ := by
    simpa [aggVerify, aggMac_append] using h₁
  have hsum₂ : aggMac eval shared + aggMac eval rhs = τ₂ := by
    simpa [aggVerify, aggMac_append] using h₂
  rw [aggVerify, aggMac_append, ← hsum₁, ← hsum₂]
  calc
    aggMac eval lhs + aggMac eval rhs
        = aggMac eval lhs + (0 + aggMac eval rhs) := by rw [zero_add]
    _ = aggMac eval lhs + ((aggMac eval shared + aggMac eval shared) + aggMac eval rhs) := by
          rw [htwo (aggMac eval shared)]
    _ = (aggMac eval lhs + aggMac eval shared) + (aggMac eval shared + aggMac eval rhs) := by
          abel

end Cslib.Crypto.Primitives.AggregateMAC
