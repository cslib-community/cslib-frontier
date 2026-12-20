/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators

/-!
# LT Codes: Bipartite Peeling Decoder, Soundness, Completeness, and Stopping Sets

This module formalizes the bipartite LT encoder (`ltEncode`) and iterative least-index degree-1
peeling decoder (`ltPeel`) [Luby2002] over any `[AddCommGroup F]`.

## Main definitions

* `LTCodedSymbol`, `ltEncode`: LT coded symbol record and bipartite linear encoding.
* `LTPeelState`, `ltPeelInit`, `ltRipple`, `ltPeelStep`, `ltPeelAt`, `ltPeel`: stateful least-index
  peeling decoder over coded symbol streams.
* `ltGraphRipple`, `ltPeelGraphStep`, `ltPeelGraphAt`, `ltPeelComplete`: pure-graph peeling
  schedule and completeness predicate.
* `IsStoppingSet`: standard erasure-channel nonempty stopping set predicate (not from [Luby2002]).

## Main results

* `ltPeel_sound`: every recovered symbol equals the true input `x i`.
* `card_ltPeelGraphAt_le_and_eq_iff`: cardinality bound and ripple-nonemptiness characterization
  for pure-graph peeling.
* `ltPeel_all_isSome_iff_ltPeelComplete`, `ltPeel_complete_iff_ripple_nonempty`: `ltPeel` recovers
  all `K` input symbols iff `ltPeelComplete G` holds iff the ripple stays nonempty at steps `< K`.
* `ltPeelComplete_iff_no_stoppingSet`: peeling-completeness of the canonical least-index
  `ltPeelGraphStep` schedule is equivalent to the absence of a nonempty stopping set.
* `ltEncode_injective_of_ltPeelComplete`: peeling completeness implies injectivity of the LT
  encoding payload map `x ↦ fun j => (ltEncode G x j).value`.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators

/-- A single LT coded symbol: its neighbor subset `neighbors ⊆ Fin K` and payload `value : F`. -/
@[ext]
structure LTCodedSymbol (K : ℕ) (F : Type*) where
  /-- Input indices summed into this coded symbol. -/
  neighbors : Finset (Fin K)
  /-- Coded symbol payload `∑ i ∈ neighbors, x i`. -/
  value : F
deriving DecidableEq

/-- LT encoding of input vector `x : Fin K → F` along bipartite neighbor sets
`G : Fin N → Finset (Fin K)` over any `[AddCommGroup F]`. -/
@[expose] def ltEncode {K N : ℕ} {F : Type*} [AddCommGroup F]
    (G : Fin N → Finset (Fin K)) (x : Fin K → F) : Fin N → LTCodedSymbol K F :=
  fun j => ⟨G j, ∑ i ∈ G j, x i⟩

/-- State of the iterative LT peeling decoder: partially recovered input symbols (`Option F`)
and residual coded symbols with recovered neighbors stripped and subtracted. -/
structure LTPeelState (K N : ℕ) (F : Type*) where
  /-- Currently recovered input values (`none` while unrecovered). -/
  recovered : Fin K → Option F
  /-- Residual coded symbols after subtracting recovered neighbors. -/
  residual : Fin N → LTCodedSymbol K F
deriving DecidableEq

/-- Initial peeling decoder state before any step is taken. -/
@[expose] def ltPeelInit {K N : ℕ} {F : Type*} (c : Fin N → LTCodedSymbol K F) :
    LTPeelState K N F :=
  ⟨fun _ => none, c⟩

/-- The **ripple** at peeling state `st`: input indices appearing as the unique remaining neighbor
of at least one residual coded symbol. -/
@[expose] def ltRipple {K N : ℕ} {F : Type*} (st : LTPeelState K N F) : Finset (Fin K) :=
  Finset.univ.filter fun i => ∃ j : Fin N, (st.residual j).neighbors = {i}

/-- One deterministic peeling step: if the ripple is nonempty, recover its least index `i` from
the least degree-1 equation `{i}` and strip `i` from all residual coded symbols; otherwise
leave the state unchanged. -/
@[expose] def ltPeelStep {K N : ℕ} {F : Type*} [AddCommGroup F]
    (st : LTPeelState K N F) : LTPeelState K N F :=
  if h : (ltRipple st).Nonempty then
    let i := (ltRipple st).min' h
    have hi : i ∈ ltRipple st := Finset.min'_mem _ h
    have hj : (Finset.univ.filter fun j : Fin N => (st.residual j).neighbors = {i}).Nonempty := by
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j := (Finset.univ.filter fun j : Fin N => (st.residual j).neighbors = {i}).min' hj
    let v := (st.residual j).value
    ⟨Function.update st.recovered i (some v),
      fun m =>
        if i ∈ (st.residual m).neighbors then
          ⟨(st.residual m).neighbors.erase i, (st.residual m).value - v⟩
        else st.residual m⟩
  else st

/-- The peeling decoder state after `r` steps. -/
@[expose] def ltPeelAt {K N : ℕ} {F : Type*} [AddCommGroup F]
    (c : Fin N → LTCodedSymbol K F) (r : ℕ) : LTPeelState K N F :=
  ltPeelStep^[r] (ltPeelInit c)

/-- The full `K`-step LT peeling decoder. -/
@[expose] def ltPeel {K N : ℕ} {F : Type*} [AddCommGroup F]
    (c : Fin N → LTCodedSymbol K F) : LTPeelState K N F :=
  ltPeelAt c K

/-- Pure graph ripple for neighbor sets `G` and already-processed input set `P`. -/
@[expose] def ltGraphRipple {K N : ℕ} (G : Fin N → Finset (Fin K))
    (P : Finset (Fin K)) : Finset (Fin K) :=
  Finset.univ.filter fun i => ∃ j : Fin N, G j \ P = {i}

/-- One deterministic pure-graph peeling step updating the processed input set `P`. -/
@[expose] def ltPeelGraphStep {K N : ℕ} (G : Fin N → Finset (Fin K))
    (P : Finset (Fin K)) : Finset (Fin K) :=
  if h : (ltGraphRipple G P).Nonempty then insert ((ltGraphRipple G P).min' h) P else P

/-- The processed input set after `r` pure-graph peeling steps. -/
@[expose] def ltPeelGraphAt {K N : ℕ} (G : Fin N → Finset (Fin K)) (r : ℕ) : Finset (Fin K) :=
  (ltPeelGraphStep G)^[r] ∅

/-- A bipartite LT graph `G` is **peeling-complete** if `K` peeling steps recover all `K`
input indices. -/
@[expose] def ltPeelComplete {K N : ℕ} (G : Fin N → Finset (Fin K)) : Prop :=
  ltPeelGraphAt G K = Finset.univ

/-- Every element of `ltGraphRipple G P` lies outside `P`. -/
private theorem not_mem_of_mem_ltGraphRipple {K N : ℕ} {G : Fin N → Finset (Fin K)}
    {P : Finset (Fin K)} {i : Fin K} (hi : i ∈ ltGraphRipple G P) : i ∉ P := by
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
  exact (Finset.mem_sdiff.mp (hj.symm ▸ Finset.mem_singleton_self i)).2

/-- Helper for stripping a single index `i₀` from a residual coded symbol. -/
private theorem residual_strip_eq {K : ℕ} {F : Type*} [AddCommGroup F]
    (S P : Finset (Fin K)) (x : Fin K → F) (i₀ : Fin K) :
    (if i₀ ∈ S \ P then
        (⟨(S \ P).erase i₀, (∑ k ∈ S \ P, x k) - x i₀⟩ : LTCodedSymbol K F)
      else ⟨S \ P, ∑ k ∈ S \ P, x k⟩) =
      ⟨S \ insert i₀ P, ∑ k ∈ S \ insert i₀ P, x k⟩ := by
  have hsdiff : (S \ P).erase i₀ = S \ insert i₀ P := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
    tauto
  by_cases hm : i₀ ∈ S \ P
  · simp only [hm, ↓reduceIte, hsdiff]
    congr 1
    rw [← hsdiff, ← Finset.add_sum_erase _ _ hm, add_sub_cancel_left]
  · simp only [hm, ↓reduceIte]
    rw [← Finset.erase_eq_of_notMem hm, hsdiff]

/-- Single-step invariant linking `ltPeelStep` to `ltPeelGraphStep`. -/
private theorem ltPeelStep_invariant {K N : ℕ} {F : Type*} [AddCommGroup F]
    (G : Fin N → Finset (Fin K)) (x : Fin K → F)
    (st : LTPeelState K N F) (P : Finset (Fin K))
    (hrec : ∀ i, st.recovered i = if i ∈ P then some (x i) else none)
    (hres : ∀ j, st.residual j = ⟨G j \ P, ∑ i ∈ G j \ P, x i⟩) :
    (∀ i, (ltPeelStep st).recovered i =
      if i ∈ ltPeelGraphStep G P then some (x i) else none) ∧
    (∀ j, (ltPeelStep st).residual j =
      ⟨G j \ ltPeelGraphStep G P, ∑ i ∈ G j \ ltPeelGraphStep G P, x i⟩) := by
  have hrip : ltRipple st = ltGraphRipple G P := by
    ext i
    simp only [ltRipple, ltGraphRipple, Finset.mem_filter, Finset.mem_univ, true_and, hres]
  unfold ltPeelStep ltPeelGraphStep
  by_cases hne : (ltGraphRipple G P).Nonempty
  · have hne' : (ltRipple st).Nonempty := hrip.symm ▸ hne
    simp only [hne, hne', ↓reduceDIte]
    set i₀ := (ltRipple st).min' hne'
    have hi₀_eq : i₀ = (ltGraphRipple G P).min' hne := by simp only [i₀, hrip]
    have hj_ne :
        (Finset.univ.filter fun j : Fin N => (st.residual j).neighbors = {i₀}).Nonempty := by
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ hne')).2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    set j₀ := (Finset.univ.filter fun j : Fin N => (st.residual j).neighbors = {i₀}).min' hj_ne
    have hj₀_nb : G j₀ \ P = {i₀} := by
      have hnb : (st.residual j₀).neighbors = {i₀} :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hj_ne)).2
      simpa [hres j₀] using hnb
    have hv : (st.residual j₀).value = x i₀ := by
      rw [hres j₀, hj₀_nb, Finset.sum_singleton]
    refine ⟨fun i => ?_, fun m => ?_⟩
    · rw [show ((ltRipple st).min' _) = i₀ from rfl, hv, ← hi₀_eq]
      by_cases hi : i = i₀
      · simp [hi]
      · simp [hi, hrec i]
    · rw [show ((ltRipple st).min' _) = i₀ from rfl, hv, hres m, ← hi₀_eq]
      exact residual_strip_eq (G m) P x i₀
  · have hne' : ¬ (ltRipple st).Nonempty := by rwa [hrip]
    simp only [hne, hne', ↓reduceDIte]
    exact ⟨hrec, hres⟩

/-- Combined inductive invariant linking `ltPeelAt (ltEncode G x) r` with `ltPeelGraphAt G r`. -/
private theorem ltPeelAt_invariant {K N : ℕ} {F : Type*} [AddCommGroup F]
    (G : Fin N → Finset (Fin K)) (x : Fin K → F) (r : ℕ) :
    (∀ i, (ltPeelAt (ltEncode G x) r).recovered i =
      if i ∈ ltPeelGraphAt G r then some (x i) else none) ∧
    (∀ j, (ltPeelAt (ltEncode G x) r).residual j =
      ⟨G j \ ltPeelGraphAt G r, ∑ i ∈ G j \ ltPeelGraphAt G r, x i⟩) := by
  induction r with
  | zero =>
    exact ⟨fun i => by simp [ltPeelAt, ltPeelInit, ltPeelGraphAt],
      fun j => by simp [ltPeelAt, ltPeelInit, ltPeelGraphAt, ltEncode]⟩
  | succ r ih =>
    rw [ltPeelAt, Function.iterate_succ_apply', ← ltPeelAt,
      ltPeelGraphAt, Function.iterate_succ_apply', ← ltPeelGraphAt]
    exact ltPeelStep_invariant G x _ _ ih.1 ih.2

/-- Soundness of `ltPeelAt`: every recovered symbol equals `x i`. -/
private theorem ltPeelAt_sound {K N : ℕ} {F : Type*} [AddCommGroup F]
    (G : Fin N → Finset (Fin K)) (x : Fin K → F) (r : ℕ) {i : Fin K} {v : F}
    (h : (ltPeelAt (ltEncode G x) r).recovered i = some v) : v = x i := by
  have hinv := (ltPeelAt_invariant G x r).1 i
  rw [hinv] at h
  split_ifs at h with hi
  exact (Option.some.inj h).symm

/-- **Soundness of full `ltPeel`**: every recovered symbol equals the true input `x i`. -/
theorem ltPeel_sound {K N : ℕ} {F : Type*} [AddCommGroup F]
    (G : Fin N → Finset (Fin K)) (x : Fin K → F) {i : Fin K} {v : F}
    (h : (ltPeel (ltEncode G x)).recovered i = some v) : v = x i :=
  ltPeelAt_sound G x K h

/-- Ripple equality between full peeling state and pure graph peeling state. -/
private theorem ltRipple_ltPeelAt_eq {K N : ℕ} {F : Type*} [AddCommGroup F]
    (G : Fin N → Finset (Fin K)) (x : Fin K → F) (r : ℕ) :
    ltRipple (ltPeelAt (ltEncode G x) r) = ltGraphRipple G (ltPeelGraphAt G r) := by
  ext i
  simp only [ltRipple, ltGraphRipple, Finset.mem_filter, Finset.mem_univ, true_and,
    (ltPeelAt_invariant G x r).2]

/-- Cardinality of `ltPeelGraphAt G r` is at most `r`, and equals `r` iff the ripple stayed
nonempty at every step `0 ≤ s < r`. -/
theorem card_ltPeelGraphAt_le_and_eq_iff {K N : ℕ} (G : Fin N → Finset (Fin K)) (r : ℕ) :
    (ltPeelGraphAt G r).card ≤ r ∧
      ((ltPeelGraphAt G r).card = r ↔ ∀ s < r, (ltGraphRipple G (ltPeelGraphAt G s)).Nonempty) := by
  induction r with
  | zero => simp [ltPeelGraphAt]
  | succ r ih =>
    rcases ih with ⟨hle, hiff⟩
    rw [ltPeelGraphAt, Function.iterate_succ_apply', ← ltPeelGraphAt]
    unfold ltPeelGraphStep
    by_cases hne : (ltGraphRipple G (ltPeelGraphAt G r)).Nonempty
    · simp only [hne, ↓reduceDIte]
      rw [Finset.card_insert_of_notMem (not_mem_of_mem_ltGraphRipple (Finset.min'_mem _ hne))]
      refine ⟨Nat.succ_le_succ hle, ⟨fun heq s hs => ?_, fun hall => ?_⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        · exact hiff.mp (Nat.succ.inj heq) s hlt
        · exact hne
      · exact congrArg Nat.succ (hiff.mpr fun s hs => hall s (Nat.lt_succ_of_lt hs))
    · simp only [hne, ↓reduceDIte]
      refine ⟨hle.trans (Nat.le_succ r), ⟨fun heq => by omega, fun hall => ?_⟩⟩
      exact absurd (hall r (Nat.lt_succ_self r)) hne

/-- `ltPeel (ltEncode G x)` recovers all `K` symbols iff `ltPeelComplete G`. -/
theorem ltPeel_all_isSome_iff_ltPeelComplete {K N : ℕ} {F : Type*} [AddCommGroup F]
    (G : Fin N → Finset (Fin K)) (x : Fin K → F) :
    (∀ i : Fin K, ((ltPeel (ltEncode G x)).recovered i).isSome) ↔ ltPeelComplete G := by
  have hrec := (ltPeelAt_invariant G x K).1
  constructor
  · intro hall
    ext i
    simp only [Finset.mem_univ, iff_true]
    have hi := hall i
    rw [ltPeel, hrec i] at hi
    split_ifs at hi with hmem
    · exact hmem
    · simp at hi
  · intro hcomp i
    rw [ltPeel, hrec i, hcomp]
    simp

/-- **Completeness iff Ripple Nonempty**: `ltPeel` recovers all `K` input symbols if and only if
the ripple is nonempty at every peeling step `0 ≤ r < K`. -/
theorem ltPeel_complete_iff_ripple_nonempty {K N : ℕ} {F : Type*} [AddCommGroup F]
    (G : Fin N → Finset (Fin K)) (x : Fin K → F) :
    (∀ i : Fin K, ((ltPeel (ltEncode G x)).recovered i).isSome) ↔
      ∀ r < K, (ltRipple (ltPeelAt (ltEncode G x) r)).Nonempty := by
  rw [ltPeel_all_isSome_iff_ltPeelComplete G x, ltPeelComplete]
  have hcard := (card_ltPeelGraphAt_le_and_eq_iff G K).2
  have heq_univ : ltPeelGraphAt G K = Finset.univ ↔ (ltPeelGraphAt G K).card = K := by
    constructor
    · intro h
      rw [h, Finset.card_univ, Fintype.card_fin]
    · intro h
      exact Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using h)
  rw [heq_univ, hcard]
  exact forall_congr' fun r => imp_congr_right fun _ => by rw [ltRipple_ltPeelAt_eq G x r]

/-- Standard erasure-channel **stopping set** for bipartite graph `G`: a nonempty subset
`U ⊆ Fin K` such that no coded symbol has degree `1` inside `U`. -/
@[expose] def IsStoppingSet {K N : ℕ} (G : Fin N → Finset (Fin K)) (U : Finset (Fin K)) : Prop :=
  U.Nonempty ∧ ∀ j : Fin N, (G j ∩ U).card ≠ 1

/-- Direct stopping-set disjointness invariant along `ltPeelGraphAt G r`. -/
private theorem disjoint_ltPeelGraphAt_of_isStoppingSet {K N : ℕ}
    {G : Fin N → Finset (Fin K)} {U : Finset (Fin K)} (hU : IsStoppingSet G U) (r : ℕ) :
    Disjoint (ltPeelGraphAt G r) U := by
  induction r with
  | zero => simp [ltPeelGraphAt]
  | succ r ih =>
    rw [ltPeelGraphAt, Function.iterate_succ_apply', ← ltPeelGraphAt, ltPeelGraphStep]
    by_cases hne : (ltGraphRipple G (ltPeelGraphAt G r)).Nonempty
    · simp only [hne, ↓reduceDIte, Finset.disjoint_insert_left]
      refine ⟨fun hi₀U => ?_, ih⟩
      set i₀ := (ltGraphRipple G (ltPeelGraphAt G r)).min' hne
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hcap : G j ∩ U = {i₀} := by
        ext k
        simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun ⟨hkG, hkU⟩ => Finset.mem_singleton.mp
          (hj ▸ Finset.mem_sdiff.mpr ⟨hkG, Finset.disjoint_right.mp ih hkU⟩),
          by
            rintro rfl
            exact ⟨(Finset.mem_sdiff.mp (hj.symm ▸ Finset.mem_singleton_self i₀)).1, hi₀U⟩⟩
      exact hU.2 j (by rw [hcap, Finset.card_singleton])
    · simp only [hne, ↓reduceDIte]
      exact ih

/-- **Stopping-Set Characterization of Least-Index Peeling**: peeling-completeness of the
canonical least-index `ltPeelGraphStep` schedule (`ltPeelComplete G`) holds iff `G` admits no
nonempty stopping set. -/
theorem ltPeelComplete_iff_no_stoppingSet {K N : ℕ} (G : Fin N → Finset (Fin K)) :
    ltPeelComplete G ↔ ∀ U : Finset (Fin K), ¬ IsStoppingSet G U := by
  refine ⟨fun hcomp U hU => ?_, fun hnostop => ?_⟩
  · have hdis := disjoint_ltPeelGraphAt_of_isStoppingSet hU K
    rw [hcomp] at hdis
    obtain ⟨u, hu⟩ := hU.1
    exact Finset.disjoint_left.mp hdis (Finset.mem_univ u) hu
  · rw [ltPeelComplete]
    by_contra hne_univ
    have hcard_lt : (ltPeelGraphAt G K).card < K := by
      have hle := (card_ltPeelGraphAt_le_and_eq_iff G K).1
      have hneq : (ltPeelGraphAt G K).card ≠ K := fun hc =>
        hne_univ (Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hc))
      omega
    have hnotall : ¬ ∀ s < K, (ltGraphRipple G (ltPeelGraphAt G s)).Nonempty := by
      intro hall
      have := (card_ltPeelGraphAt_le_and_eq_iff G K).2.mpr hall
      omega
    push Not at hnotall
    obtain ⟨s, hsK, hemp⟩ := hnotall
    set U := Finset.univ \ ltPeelGraphAt G s
    have hUcard : 0 < U.card := by
      have hle := (card_ltPeelGraphAt_le_and_eq_iff G s).1
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    refine hnostop U ⟨Finset.card_pos.mp hUcard, fun j hc1 => ?_⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
    have hdiff : G j \ ltPeelGraphAt G s = {i} := by
      rw [← hi]
      ext k
      simp [U]
    have him : i ∈ ltGraphRipple G (ltPeelGraphAt G s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hdiff⟩
    rw [hemp] at him
    exact Finset.notMem_empty i him

/-- Peeling-completeness implies injectivity of the LT payload map
`x ↦ fun j => (ltEncode G x j).value`. -/
theorem ltEncode_injective_of_ltPeelComplete {K N : ℕ} {F : Type*} [AddCommGroup F]
    {G : Fin N → Finset (Fin K)} (hG : ltPeelComplete G) :
    Function.Injective (fun x : Fin K → F => fun j : Fin N => (ltEncode G x j).value) := by
  intro x y hxy
  have henc : ltEncode G x = ltEncode G y := by
    funext j
    exact LTCodedSymbol.ext rfl (congrFun hxy j)
  funext i
  have hsome := (ltPeel_all_isSome_iff_ltPeelComplete G x).mpr hG i
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  exact (ltPeel_sound G x hv).symm.trans (ltPeel_sound G y (henc ▸ hv))

end Cslib.Code.LTCodes
