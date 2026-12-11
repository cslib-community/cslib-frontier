/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.OrderOfElement

/-!
# Aggregate Message Authentication Codes: ideal random-function core

Algebraic completeness, ideal random-function unforgeability under static query sets, and
structural cancellation boundaries for additive aggregate MACs over a finite additive commutative
group of tags.

In additive tag aggregation (after Katz and Lindell, *Aggregate Message Authentication Codes*,
CT-RSA 2008), each entry consists of a key-or-sender identifier `key : K` and a message `msg : M`,
and an aggregate tag for a batch `Fin n → Entry K M` is the sum of individual tags in a finite
additive commutative group `T`. Here the underlying MAC is idealized as a uniform random function
`Entry K M → T`, and an adversary `A : ((q : queries) → T) → Forgery K M T` submits a forgery
as a deterministic function of the oracle transcript on a static (non-adaptive) query set
`queries : Finset (Entry K M)` (full adaptive/computational aggregate-MAC EUF-CMA reductions and
concrete query-bounded reductions are tracked in #5293, #640, and #4088; see
`CslibFrontier.Crypto.Computational.AggregateMAC.Security` for a restricted signing-only PRF
step).

## Main definitions

* `Cslib.Crypto.Primitives.AggregateMAC.Entry`: key-message pair authenticated in a batch.
* `Cslib.Crypto.Primitives.AggregateMAC.aggMac`: sum of entry tags over a finite batch.
* `Cslib.Crypto.Primitives.AggregateMAC.aggVerify`: acceptance predicate checking whether a
  candidate tag equals `aggMac`.
* `Cslib.Crypto.Primitives.AggregateMAC.entryCount`: multiplicity of an entry in a batch.
* `Cslib.Crypto.Primitives.AggregateMAC.Forgery`: forgery attempt specifying a batch size, entry
  sequence, and candidate tag.
* `Cslib.Crypto.Primitives.AggregateMAC.consistentFuns`: random-function family agreeing with a
  fixed transcript of oracle responses on a finite query set.

## Main results

* `Cslib.Crypto.Primitives.AggregateMAC.aggMac_update`: updating a single oracle entry shifts
  `aggMac` by `entryCount` times the new tag while fixing all remaining entries.
* `Cslib.Crypto.Primitives.AggregateMAC.eval_aggVerify_update_uniform`: resampling one entry with
  multiplicity coprime to `Fintype.card T` succeeds with probability `(Fintype.card T)⁻¹`.
* `Cslib.Crypto.Primitives.AggregateMAC.eval_aggVerify_randomOracle_eq`: a deterministic adversary
  with a static query set whose forged batch always retains an unqueried entry `pickFresh v` of
  coprime multiplicity forges with exact probability `(Fintype.card T)⁻¹`.
* `Cslib.Crypto.Primitives.AggregateMAC.eval_aggVerify_cond_randomOracle_eq`: conditioned on any
  consistent static query transcript `(S, v)`, verifying a batch with an unqueried
  coprime-multiplicity entry has exact probability `(Fintype.card T)⁻¹`.
* `Cslib.Crypto.Primitives.AggregateMAC.eval_aggVerify_dup_eq_one` and
  `Cslib.Crypto.Primitives.AggregateMAC.aggVerify_cancel_middle`: negative boundaries in groups of
  exponent two, where duplicating an unqueried entry forges tag `0` with probability `1` and
  overlapping batches cancel their shared sub-batch.

Supporting algebraic and interface lemmas:
`Cslib.Crypto.Primitives.AggregateMAC.aggVerify_sum_of_valid`,
`Cslib.Crypto.Primitives.AggregateMAC.aggMac_append`, and
`Cslib.Crypto.Primitives.AggregateMAC.consistentFuns_nonempty`.

## Scope

This module models algebraic correctness, single-point coprime resampling, unconditional ideal
random-function forgery probabilities for static query sets (joint and transcript-conditioned),
and characteristic-two cancellation attacks. Restricted signing-only adaptive `ProbOracleComp`
PRF reductions live in `CslibFrontier.Crypto.Computational.AggregateMAC.Security`; full
computational EUF-CMA reductions from arbitrary base MACs with adaptive key corruption and
polynomially varying senders, concrete query-bounded reductions, and existential-freshness
`≤ (Fintype.card T)⁻¹` bounds remain open (#5293, #640, #4088). No `references.bib` entry is
added here and no section or theorem locators are cited.

## References

* Jonathan Katz and Yehuda Lindell, *Aggregate Message Authentication Codes*, in *Topics in
  Cryptology – CT-RSA 2008*, LNCS vol. 4964, Springer, 2008.
-/

@[expose] public section

namespace Cslib.Crypto.Primitives.AggregateMAC

open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset uniformOfFintype_map_equiv
  uniformOfFintype_bind_bind_adaptiveUpdate uniformOfFintype_bind_bind_fst_equiv
  uniformOfFintype_finset_map_val)

variable {K M T : Type*}

/-! ### Entries, Aggregation, and Verification -/

/-- A key-message entry authenticated inside an aggregate MAC batch. -/
structure Entry (K M : Type*) where
  /-- Key identifier (or secret key) associated with the entry. -/
  key : K
  /-- Authenticated message payload. -/
  msg : M
  deriving DecidableEq

instance [Fintype K] [Fintype M] : Fintype (Entry K M) :=
  Fintype.ofEquiv (K × M)
    { toFun := fun p => match p with | (k, m) => ⟨k, m⟩
      invFun := fun e => (e.key, e.msg)
      left_inv := fun p => match p with | (_, _) => rfl
      right_inv := fun _ => rfl }

/-- Aggregate MAC tag obtained by summing individual tags over a batch of entries. -/
def aggMac [AddCommMonoid T] (eval : Entry K M → T) {n : ℕ}
    (entries : Fin n → Entry K M) : T :=
  ∑ i : Fin n, eval (entries i)

/-- Verification predicate checking whether a candidate tag matches `aggMac`. -/
def aggVerify [AddCommMonoid T] (eval : Entry K M → T) {n : ℕ}
    (entries : Fin n → Entry K M) (tag : T) : Prop :=
  aggMac eval entries = tag

instance [AddCommMonoid T] [DecidableEq T] (eval : Entry K M → T) {n : ℕ}
    (entries : Fin n → Entry K M) (tag : T) : Decidable (aggVerify eval entries tag) :=
  inferInstanceAs (Decidable (aggMac eval entries = tag))

/-- Multiplicity of an entry `e` inside a finite batch `entries`. -/
def entryCount [DecidableEq K] [DecidableEq M] {n : ℕ}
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

private theorem map_aggMac_update_uniform [AddCommGroup T] [Fintype T]
    [DecidableEq K] [DecidableEq M]
    (eval : Entry K M → T) (eStar : Entry K M) {n : ℕ}
    (entries : Fin n → Entry K M)
    (hc : Nat.Coprime (entryCount entries eStar) (Fintype.card T)) :
    (uniformOfFintype T).map (fun t => aggMac (Function.update eval eStar t) entries) =
      uniformOfFintype T := by
  have hcard : Nat.Coprime (Nat.card T) (entryCount entries eStar) := by
    rw [Nat.card_eq_fintype_card]
    exact hc.symm
  have hfn :
      (fun t => aggMac (Function.update eval eStar t) entries) =
        ((Equiv.ofBijective (fun t : T => entryCount entries eStar • t)
            (Nat.Coprime.nsmul_right_bijective hcard)).trans
          (Equiv.addRight
            (∑ i ∈ Finset.univ.filter (fun i => entries i ≠ eStar), eval (entries i)))) := by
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
  have hset :
      {t | aggVerify (Function.update eval eStar t) entries tag} =
        (fun t => aggMac (Function.update eval eStar t) entries) ⁻¹' {tag} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, map_aggMac_update_uniform eval eStar entries hc,
    PMF.toOuterMeasure_apply_singleton, Cslib.Probability.PMF.uniformOfFintype_apply]

/-! ### Unconditional Multi-Query Random-Function Security -/

/-- Forgery attempt specifying a batch size, entry sequence, and candidate tag. -/
structure Forgery (K M T : Type*) where
  /-- Number of entries in the forged batch. -/
  size : ℕ
  /-- Batch entries submitted for aggregate verification. -/
  entries : Fin size → Entry K M
  /-- Candidate aggregate tag. -/
  tag : T

/-- Random functions agreeing with oracle responses `v` on all entries in `S`. -/
def consistentFuns [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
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

private theorem restrict_update_of_notMem [DecidableEq K] [DecidableEq M]
    (S : Finset (Entry K M)) (f : Entry K M → T) {eStar : Entry K M} (heStar : eStar ∉ S)
    (t : T) :
    S.restrict (Function.update f eStar t) = S.restrict f := by
  ext ⟨e, he⟩
  exact Function.update_of_ne (ne_of_mem_of_not_mem he heStar) t f

private theorem bind_update_verify_eq_inv [AddCommGroup T] [Fintype T] [DecidableEq T]
    [DecidableEq K] [DecidableEq M]
    (p : PMF (Entry K M → T))
    (pick : (Entry K M → T) → Entry K M)
    (target : (Entry K M → T) → Forgery K M T)
    (hcop : ∀ f, Nat.Coprime (entryCount (target f).entries (pick f)) (Fintype.card T)) :
    (p.bind fun f => (uniformOfFintype T).bind fun t =>
      PMF.pure (decide (aggVerify (Function.update f (pick f) t)
        (target f).entries (target f).tag))) true =
      (Fintype.card T : ℝ≥0∞)⁻¹ :=
  Cslib.Probability.PMF.bind_apply_of_forall p fun f => by
    rw [Cslib.Probability.PMF.bind_pure_decide_apply_true]
    exact eval_aggVerify_update_uniform f (pick f) (target f).entries (target f).tag (hcop f)

/-- For any deterministic adversary `A` evaluated on the oracle transcript over a static query set
`queries`, if the forged batch always contains an unqueried entry `pickFresh v ∉ queries` of
multiplicity coprime to `Fintype.card T`, then `aggVerify` holds with exact probability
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
  have hres : ∀ f : Entry K M → T, ∀ t : T,
      queries.restrict (Function.update f (pickFresh (queries.restrict f)) t) =
        queries.restrict f :=
    fun f t => restrict_update_of_notMem queries f (hfresh _) t
  have hp : ∀ f : Entry K M → T, ∀ t : T,
      pickFresh (queries.restrict (Function.update f (pickFresh (queries.restrict f)) t)) =
        pickFresh (queries.restrict f) :=
    fun f t => by rw [hres f t]
  have hagg : ∀ f : Entry K M → T, ∀ t : T,
      aggVerify (Function.update f (pickFresh (queries.restrict f)) t)
        (A (queries.restrict (Function.update f (pickFresh (queries.restrict f)) t))).entries
        (A (queries.restrict (Function.update f (pickFresh (queries.restrict f)) t))).tag =
      aggVerify (Function.update f (pickFresh (queries.restrict f)) t)
        (A (queries.restrict f)).entries (A (queries.restrict f)).tag :=
    fun f t => congrArg
      (fun q => aggVerify (Function.update f (pickFresh (queries.restrict f)) t)
        (A q).entries (A q).tag)
      (hres f t)
  rw [← Cslib.Probability.PMF.bind_pure_decide_apply_true]
  rw [← uniformOfFintype_bind_bind_adaptiveUpdate (fun f => pickFresh (queries.restrict f)) hp
    (fun f => PMF.pure (decide (aggVerify f (A (queries.restrict f)).entries
      (A (queries.restrict f)).tag)))]
  simp_rw [hagg]
  exact bind_update_verify_eq_inv (uniformOfFintype (Entry K M → T))
    (fun f => pickFresh (queries.restrict f)) (fun f => A (queries.restrict f))
    fun f => hcop (queries.restrict f)

/-- Conditioned on any fixed static query transcript `(S, v)`, verifying a batch containing an
unqueried entry `eStar ∉ S` of coprime multiplicity succeeds with exact probability
`(Fintype.card T)⁻¹`. -/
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
    simp only [consistentFuns, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (restrict_update_of_notMem S f.val heStar t).trans hf
  let swap : consistentFuns S v × T → consistentFuns S v × T := fun p =>
    match p with
    | (f, t) => (⟨Function.update f.val eStar t, hmem f t⟩, f.val eStar)
  have hswap : Function.Involutive swap := by
    rintro ⟨⟨f, hf⟩, t⟩
    apply Prod.ext
    · apply Subtype.ext
      simp [swap, Function.update_idem, Function.update_eq_self]
    · simp [swap, Function.update_self]
  have hmap := uniformOfFintype_finset_map_val (consistentFuns S v)
  rw [← Cslib.Probability.PMF.bind_pure_decide_apply_true, ← hmap, PMF.bind_map]
  dsimp only [Function.comp_def]
  rw [← uniformOfFintype_bind_bind_fst_equiv hswap.toPerm fun f : consistentFuns S v =>
    PMF.pure (decide (aggVerify f.val attempt.entries attempt.tag))]
  have hlift := bind_update_verify_eq_inv
    (uniformOfFinset (consistentFuns S v) hne)
    (fun _ => eStar) (fun _ => attempt) (fun _ => hcop)
  rw [← hmap, PMF.bind_map] at hlift
  dsimp only [Function.comp_def] at hlift
  exact hlift

/-! ### Negative Structural Boundaries in Groups of Exponent Two -/

private theorem aggMac_dup_eq_zero [AddCommMonoid T] (htwo : ∀ x : T, x + x = 0)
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
      {f | aggVerify f (fun _ : Fin 2 => e) 0} = 1 :=
  (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun f _ => by
    simp only [Set.mem_ofPred_eq, aggVerify, aggMac_dup_eq_zero htwo f e]

/-- In a group where `∀ x, x + x = 0`, valid tags `τ₁` for `lhs ++ shared` and `τ₂` for
`shared ++ rhs` combine to `τ₁ + τ₂` as a valid tag for `lhs ++ rhs`. -/
theorem aggVerify_cancel_middle [AddCommMonoid T] (htwo : ∀ x : T, x + x = 0)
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
          rw [add_assoc (aggMac eval lhs), ← add_assoc (aggMac eval shared), add_assoc]

end Cslib.Crypto.Primitives.AggregateMAC
