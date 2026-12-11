/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.DSDimension
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# List-DS Dimension, Vandermonde Duality, and Multiclass Compression Definitions

Core definitions and foundational bridges for `L`-list Daniely–Shalev-Shwartz (DS) dimension
([DanielyShalevShwartz2014]; [BrukhimCarmonDinurMoranYehudayoff2022]; Charikar and Pabst 2023),
one-inclusion hypergraph excess, discrete expected `L`-list error, generalized Hamming balls,
unordered and unlabeled list sample compression schemes, and the 5-concept `DS = 1` tree-embedding
obstruction.

## Main definitions

- `IsListPseudoCube L P`: `(L + 1)`-pseudo-cubes (coinciding with `IsPseudoCube` at `L = 1`).
- `ListDSShatters L C W`, `HasListDSDimLe L d C`: `L`-list DS shattering and dimension bound.
- `activeLabels`, `coordLabels`, `dropCoord`: label alphabets and coordinate projections.
- `listOneInclusionExcess L C`: total `L`-list one-inclusion hypergraph excess.
- `discreteExpectedListError D p A c`: expected `L`-list error under a discrete distribution.
- `listHammingBall m q d L`: generalized Hamming ball `B_{d, L}(m, q)`.
- `UnorderedListCompressionScheme`, `UnlabeledListCompressionScheme`: list compression schemes.
- `dsOneObstruction`, `IsSubtreeSet`: 5-concept `DS = 1` obstruction and induced subtree sets.

## Main results

- `isListPseudoCube_one_iff_isPseudoCube`, `listDSShatters_one_iff_dsShatters`,
  `hasListDSDimLe_one_iff_dsDim_le`: exact bridges between `L = 1` list-DS notions and canonical
  `IsPseudoCube`, `DSShatters`, and `dsDim` from
  `CslibFrontier/MachineLearning/PACLearning/DSDimension.lean`.
- `listDSShatters_map_of_embedding`: transfer of `L`-DS shattering along coordinate embeddings.
- `IsListPseudoCube.image_dropCoord`, `IsListPseudoCube.pow_card_le_card`: coordinate projection
  and `(L + 1) ^ |ι|` lower bound on `(L + 1)`-pseudo-cube cardinality.
- `sum_filter_card_le_eq_sum_range`, `sum_range_choose_lt_two_pow`: shared combinatorial helpers.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

/-! ### Core definitions -/

/-- A finite family `P` of labelings `ι → β` is an `(L + 1)`-pseudo-cube (or `L`-list
pseudo-cube) if it is nonempty and every `f ∈ P` and coordinate `i : ι` belongs to an
`i`-fiber of `P` of cardinality at least `L + 1`. For `L = 1` this coincides with
`IsPseudoCube` [DanielyShalevShwartz2014]. -/
@[expose] def IsListPseudoCube {ι β : Type*} (L : ℕ) (P : Finset (ι → β)) : Prop :=
  P.Nonempty ∧ ∀ f ∈ P, ∀ i : ι,
    ∃ S : Finset (ι → β), S ⊆ P ∧ L + 1 ≤ S.card ∧ ∀ g ∈ S, ∀ j, j ≠ i → g j = f j

/-- A concept class `C : ConceptClass α β` `L`-DS-shatters a finite set `W : Finset α` if its
restriction to `W` contains an `(L + 1)`-pseudo-cube. -/
@[expose] def ListDSShatters {α β : Type*} (L : ℕ) (C : ConceptClass α β) (W : Finset α) : Prop :=
  ∃ P : Finset (W → β), IsListPseudoCube L P ∧ ∀ f ∈ P, ∃ c ∈ C, ∀ x : W, c x.val = f x

/-- `C` has `L`-list DS dimension at most `d` if every `L`-DS-shattered finite set has
cardinality at most `d`. -/
@[expose] def HasListDSDimLe {α β : Type*} (L d : ℕ) (C : ConceptClass α β) : Prop :=
  ∀ W : Finset α, ListDSShatters L C W → W.card ≤ d

/-- The finite set of all labels appearing in a finite class `C : Finset (ι → β)`. -/
@[expose] def activeLabels {ι β : Type*} [Fintype ι] [DecidableEq β]
    (C : Finset (ι → β)) : Finset β :=
  C.biUnion fun f => Finset.univ.image f

/-- Coordinate-`i` active labels of `C`. -/
@[expose] def coordLabels {ι β : Type*} [DecidableEq β]
    (C : Finset (ι → β)) (i : ι) : Finset β :=
  C.image fun f => f i

/-- Restriction of `f : ι → β` to the complement of coordinate `i`. -/
@[expose] def dropCoord {ι β : Type*} (i : ι) (f : ι → β) : {j : ι // j ≠ i} → β :=
  fun j => f j.val

/-- Total `L`-list one-inclusion hypergraph excess of a finite class `C : Finset (ι → β)`:
the sum over all coordinates `i` and all `(iᶜ)`-prefixes `u` of `max(0, |fiber(i, u)| - L)`. -/
@[expose] noncomputable def listOneInclusionExcess {ι β : Type*} [Fintype ι] (L : ℕ)
    (C : Finset (ι → β)) : ℕ :=
  open Classical in
  ∑ i : ι, ∑ u ∈ C.image (dropCoord i),
    ((C.filter fun c => dropCoord i c = u).card - L)

/-- Unfolding lemma for `listOneInclusionExcess` under any `DecidableEq` instances on
`(iᶜ → β)`. -/
theorem listOneInclusionExcess_eq {ι β : Type*} [Fintype ι] (L : ℕ) (C : Finset (ι → β))
    [∀ i : ι, DecidableEq ({j : ι // j ≠ i} → β)] :
    listOneInclusionExcess L C =
      ∑ i : ι, ∑ u ∈ C.image (dropCoord i),
        ((C.filter fun c => dropCoord i c = u).card - L) := by
  unfold listOneInclusionExcess
  refine Finset.sum_congr rfl fun i _ => ?_
  convert rfl

/-- On any subset of a `dropCoord i`-fiber, the number of functions whose `i`-th label lies in `S`
is at most `S.card`. -/
theorem card_filter_eval_mem_le_of_dropCoord_eq {ι β : Type*} [DecidableEq β]
    {i : ι} {u : {j : ι // j ≠ i} → β} {fib : Finset (ι → β)}
    (hfib : ∀ f ∈ fib, dropCoord i f = u) (S : Finset β) :
    (fib.filter fun f => f i ∈ S).card ≤ S.card := by
  have hinj : Set.InjOn (fun f : ι → β => f i) ((fib.filter fun f => f i ∈ S) : Set _) := by
    intro f₁ hf₁ f₂ hf₂ hEq
    funext j
    by_cases hji : j = i
    · subst hji; exact hEq
    · exact (congrFun (hfib f₁ (Finset.mem_filter.mp hf₁).1) ⟨j, hji⟩).trans
        (congrFun (hfib f₂ (Finset.mem_filter.mp hf₂).1) ⟨j, hji⟩).symm
  calc (fib.filter fun f => f i ∈ S).card
      = ((fib.filter fun f => f i ∈ S).image fun f => f i).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ S.card := Finset.card_le_card fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨f, hf, rfl⟩
          exact (Finset.mem_filter.mp hf).2

/-- Filtering `s.attach` by a predicate depending only on `.val` preserves cardinality. -/
theorem card_attach_filter {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.attach.filter fun x => P x.val).card = (s.filter P).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx; exact Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
  · intro x₁ _ x₂ _ h; exact Subtype.ext h
  · intro x hx
    exact ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩

/-- Expected `L`-list error of a deterministic learner `A` on target `c` under a discrete
distribution `p : α → ℝ` supported on `D : Finset α`. -/
@[expose] noncomputable def discreteExpectedListError {α β : Type*} {m : ℕ}
    (D : Finset α) (p : α → ℝ)
    (A : LabeledSample α β m → α → Finset β) (c : α → β) : ℝ :=
  open Classical in
  ∑ x : Fin m → D, (∏ j : Fin m, p (x j).val) *
    ∑ z ∈ D, p z * if c z ∈ A (fun j => ((x j).val, c (x j).val)) z then 0 else 1

/-- Generalized Hamming ball `B_{d, L}(m, q) = {f : Fin m → Fin q | |{i | L ≤ f i}| ≤ d}`. -/
@[expose] def listHammingBall (m q d L : ℕ) : Finset (Fin m → Fin q) :=
  Finset.univ.filter fun f => (Finset.univ.filter fun i : Fin m => L ≤ (f i : ℕ)).card ≤ d

/-- An unordered `(L', k, B)`-list sample compression scheme for `C : ConceptClass α β`. -/
structure UnorderedListCompressionScheme {α β : Type*} [DecidableEq α] [DecidableEq β]
    (C : ConceptClass α β) (L' k B : ℕ) where
  /-- Reconstruction map sending a compressed labeled set and side-information tag to a list
  hypothesis. -/
  reconstruct : Finset (α × β) → Fin B → α → Finset β
  /-- Every reconstructed list has cardinality at most `L'`. -/
  list_card_le : ∀ (T : Finset (α × β)) (t : Fin B) (x : α), (reconstruct T t x).card ≤ L'
  /-- Every finite sample labeled by `c ∈ C` admits a size-`≤ k` subset and tag covering `c`. -/
  compress_exists : ∀ (U : Finset α) (c : α → β), c ∈ C →
    ∃ (S : Finset α) (t : Fin B), S ⊆ U ∧ S.card ≤ k ∧
      ∀ x ∈ U, c x ∈ reconstruct (S.image fun z => (z, c z)) t x

/-- An unlabeled `(L', k, B)`-list sample compression scheme for `C : ConceptClass α β`. -/
structure UnlabeledListCompressionScheme {α β : Type*} (C : ConceptClass α β) (L' k B : ℕ) where
  /-- Reconstruction map sending an unlabeled subset and side-information tag to a list
  hypothesis. -/
  reconstruct : Finset α → Fin B → α → Finset β
  /-- Every reconstructed list has cardinality at most `L'`. -/
  list_card_le : ∀ (S : Finset α) (t : Fin B) (x : α), (reconstruct S t x).card ≤ L'
  /-- Every finite sample labeled by `c ∈ C` admits an unlabeled size-`≤ k` subset and tag
  covering `c`. -/
  compress_exists : ∀ (U : Finset α) (c : α → β), c ∈ C →
    ∃ (S : Finset α) (t : Fin B), S ⊆ U ∧ S.card ≤ k ∧
      ∀ x ∈ U, c x ∈ reconstruct S t x

/-- Explicit 5-concept multiclass `DS = 1` obstruction against Buneman tree-embedding. -/
@[expose] def dsOneObstruction : Finset (Fin 3 → Fin 3) :=
  { ![0, 0, 1], ![0, 1, 0], ![2, 1, 2], ![2, 2, 1], ![2, 2, 2] }

/-- A subset `S : Set V` is induced-connected in a simple graph `T` if every two vertices in `S`
are joined by a walk in `T` whose support stays inside `S`. -/
@[expose] def IsSubtreeSet {V : Type*} (T : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ p : T.Walk u v, ∀ w ∈ p.support, w ∈ S

/-! ### Bridges to canonical `DSDimension` definitions (`L = 1`) -/

/-- A `1`-list pseudo-cube is precisely a Daniely–Shalev-Shwartz pseudo-cube (`IsPseudoCube`). -/
theorem isListPseudoCube_one_iff_isPseudoCube {ι β : Type*} {P : Finset (ι → β)} :
    IsListPseudoCube 1 P ↔ IsPseudoCube P := by
  classical
  constructor
  · rintro ⟨hPne, hPfib⟩
    refine ⟨hPne, fun f hfP i => ?_⟩
    obtain ⟨S, hSP, hScard, hSeq⟩ := hPfib f hfP i
    obtain ⟨g₁, hg₁S, g₂, hg₂S, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hne_i : g₁ i ≠ g₂ i := by
      intro hEq
      apply hne
      funext j
      by_cases hji : j = i
      · subst hji; exact hEq
      · exact (hSeq g₁ hg₁S j hji).trans (hSeq g₂ hg₂S j hji).symm
    by_cases h1 : g₁ i ≠ f i
    · exact ⟨g₁, hSP hg₁S, h1, hSeq g₁ hg₁S⟩
    · have h2 : g₂ i ≠ f i := fun heq => hne_i ((not_ne_iff.mp h1).trans heq.symm)
      exact ⟨g₂, hSP hg₂S, h2, hSeq g₂ hg₂S⟩
  · rintro ⟨hPne, hPnbr⟩
    refine ⟨hPne, fun f hfP i => ?_⟩
    obtain ⟨g, hgP, hgi, hgj⟩ := hPnbr f hfP i
    have hfg : f ≠ g := fun h => hgi (congrFun h.symm i)
    refine ⟨{f, g}, Finset.insert_subset hfP (Finset.singleton_subset_iff.mpr hgP), ?_, ?_⟩
    · rw [Finset.card_pair hfg]
    · intro h hh j hji
      rcases Finset.mem_insert.mp hh with rfl | hh'
      · rfl
      · rcases Finset.mem_singleton.mp hh' with rfl
        exact hgj j hji

/-- `1`-list DS shattering coincides with canonical `DSShatters` on finite sets. -/
theorem listDSShatters_one_iff_dsShatters {α β : Type*} {C : ConceptClass α β} {W : Finset α} :
    ListDSShatters 1 C W ↔ DSShatters C ↑W := by
  constructor
  · rintro ⟨P, hPcube, hPmem⟩
    refine ⟨P, fun f hf => ?_, isListPseudoCube_one_iff_isPseudoCube.mp hPcube⟩
    obtain ⟨c, hcC, hcf⟩ := hPmem f (Finset.mem_coe.mp hf)
    exact ⟨c, hcC, funext hcf⟩
  · rintro ⟨P, hPsub, hPcube⟩
    refine ⟨P, isListPseudoCube_one_iff_isPseudoCube.mpr hPcube, fun f hf => ?_⟩
    obtain ⟨c, hcC, hcf⟩ := hPsub (Finset.mem_coe.mpr hf)
    exact ⟨c, hcC, fun x => congrFun hcf x⟩

/-- `HasListDSDimLe 1 d C` is equivalent to `dsDim C ≤ d`. -/
theorem hasListDSDimLe_one_iff_dsDim_le {α β : Type*} {d : ℕ} {C : ConceptClass α β} :
    HasListDSDimLe 1 d C ↔ dsDim C ≤ d := by
  rw [HasListDSDimLe, dsDim_le_iff]
  constructor
  · intro h W hW
    exact Nat.cast_le.mpr (h W (listDSShatters_one_iff_dsShatters.mpr hW))
  · intro h W hW
    exact Nat.cast_le.mp (h W (listDSShatters_one_iff_dsShatters.mp hW))

/-! ### Shared combinatorial and pseudo-cube helpers -/

/-- Grouping a sum over subsets of cardinality at most `k` by subset size `r ≤ k`. -/
theorem sum_filter_card_le_eq_sum_range {ι : Type*} [Fintype ι]
    (k : ℕ) (g : ℕ → ℕ) :
    ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A => A.card ≤ k), g A.card =
      ∑ r ∈ Finset.range (k + 1), (Fintype.card ι).choose r * g r := by
  classical
  have hfib : (Finset.univ : Finset (Finset ι)).filter (fun A => A.card ≤ k) =
      (Finset.range (k + 1)).biUnion
        (fun r => (Finset.univ : Finset (Finset ι)).filter (fun A => A.card = r)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨A.card, h, rfl⟩, fun ⟨_, hr, hEq⟩ => hEq ▸ hr⟩
  rw [hfib, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A => A.card = r), g A.card =
        ∑ _A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A => A.card = r), g r :=
      Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
    rw [hconst, Finset.sum_const, smul_eq_mul]
    have hcard_r : ((Finset.univ : Finset (Finset ι)).filter (fun A => A.card = r)).card =
        (Fintype.card ι).choose r := by
      have hEq : (Finset.univ : Finset (Finset ι)).filter (fun A => A.card = r) =
          Finset.powersetCard r (Finset.univ : Finset ι) := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
      rw [hEq, Finset.card_powersetCard, Finset.card_univ]
    rw [hcard_r]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun A h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- For `k < n`, the truncated binomial sum `∑_{r ≤ k} C(n, r)` is strictly less than `2 ^ n`. -/
theorem sum_range_choose_lt_two_pow {n k : ℕ} (hk : k < n) :
    ∑ r ∈ Finset.range (k + 1), n.choose r < 2 ^ n := by
  rw [← Nat.sum_range_choose n]
  exact Finset.sum_lt_sum_of_subset (Finset.range_mono (by omega))
    (Finset.mem_range.mpr (Nat.lt_succ_self n))
    (by simp only [Finset.mem_range]; omega)
    (by simp only [Nat.choose_self, Nat.zero_lt_one])
    (fun _ _ _ => Nat.zero_le _)

/-- Transfer of `L`-DS shattering forward along any coordinate embedding `e : κ ↪ α`. -/
theorem listDSShatters_map_of_embedding {κ α β : Type*} {L : ℕ}
    {U : ConceptClass κ β} {C : ConceptClass α β} (e : κ ↪ α)
    (hUC : ∀ u ∈ U, ∃ c ∈ C, ∀ x : κ, c (e x) = u x) {W : Finset κ}
    (hW : ListDSShatters L U W) :
    ListDSShatters L C (W.map e) := by
  classical
  rcases hW with ⟨P, ⟨hPne, hPfib⟩, hPmem⟩
  let W' : Finset α := W.map e
  let eqv : W ≃ W' :=
    { toFun := fun x => ⟨e x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y =>
        ⟨(Finset.mem_map.mp y.property).choose,
          (Finset.mem_map.mp y.property).choose_spec.1⟩
      left_inv := fun x => by
        apply Subtype.ext
        have hmem : e x.val ∈ W.map e := Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩
        exact e.injective (Finset.mem_map.mp hmem).choose_spec.2
      right_inv := fun y => by
        apply Subtype.ext
        exact (Finset.mem_map.mp y.property).choose_spec.2 }
  have heqv_val : ∀ y : W', e (eqv.symm y).val = y.val := fun y =>
    (Finset.mem_map.mp y.property).choose_spec.2
  let mapFn : (W → β) → (W' → β) := fun f y => f (eqv.symm y)
  have hinj : Function.Injective mapFn := by
    intro f₁ f₂ h
    funext x
    simpa only [mapFn, Equiv.symm_apply_apply] using congrFun h (eqv x)
  refine ⟨P.image mapFn, ⟨hPne.image _, fun f' hf' y => ?_⟩, fun f' hf' => ?_⟩
  · rcases Finset.mem_image.mp hf' with ⟨f, hfP, rfl⟩
    obtain ⟨S, hSP, hScard, hSeq⟩ := hPfib f hfP (eqv.symm y)
    refine ⟨S.image mapFn, Finset.image_subset_image hSP, ?_, fun g' hg' w hw => ?_⟩
    · rwa [Finset.card_image_of_injective _ hinj]
    · rcases Finset.mem_image.mp hg' with ⟨g, hgS, rfl⟩
      refine hSeq g hgS (eqv.symm w) fun h => hw ?_
      simpa only [Equiv.apply_symm_apply] using congrArg eqv h
  · rcases Finset.mem_image.mp hf' with ⟨f, hfP, rfl⟩
    obtain ⟨u, huU, huf⟩ := hPmem f hfP
    obtain ⟨c, hcC, hcu⟩ := hUC u huU
    refine ⟨c, hcC, fun y => ?_⟩
    rw [← heqv_val y, hcu, huf]

/-- Dropping coordinate `i` does not increase `L`-list DS dimension. -/
theorem hasListDSDimLe_image_dropCoord {ι β : Type*}
    {L d : ℕ} {C : Finset (ι → β)} (hC : HasListDSDimLe L d (↑C : ConceptClass ι β)) (i : ι)
    [DecidableEq ({j : ι // j ≠ i} → β)] :
    HasListDSDimLe L d (↑(C.image (dropCoord i)) : ConceptClass {j : ι // j ≠ i} β) := by
  intro W hW
  have hsh := listDSShatters_map_of_embedding ⟨Subtype.val, Subtype.val_injective⟩
    (fun u hu => by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨c, hcC, rfl⟩
      exact ⟨c, Finset.mem_coe.mpr hcC, fun _ => rfl⟩) hW
  simpa only [Finset.card_map] using hC _ hsh

/-- Active labels of a coordinate projection lie inside the active labels of `C`. -/
theorem activeLabels_image_dropCoord_subset {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (C : Finset (ι → β)) (i : ι) [DecidableEq ({j : ι // j ≠ i} → β)] :
    activeLabels (C.image (dropCoord i)) ⊆ activeLabels C := by
  intro y hy
  rcases Finset.mem_biUnion.mp hy with ⟨u, hu, hyu⟩
  rcases Finset.mem_image.mp hu with ⟨c, hcC, rfl⟩
  rcases Finset.mem_image.mp hyu with ⟨j, _, rfl⟩
  exact Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_image.mpr ⟨j.val, Finset.mem_univ _, rfl⟩⟩

/-- Every `(L + 1)`-pseudo-cube `P ⊆ C` witnesses that `C` `L`-DS-shatters `Finset.univ`. -/
theorem listDSShatters_univ_of_isListPseudoCube {ι β : Type*} [Fintype ι]
    {L : ℕ} {C P : Finset (ι → β)} (hPC : P ⊆ C) (hP : IsListPseudoCube L P) :
    ListDSShatters L (↑C : ConceptClass ι β) Finset.univ := by
  classical
  let U : Finset ι := Finset.univ
  let mapFn : (ι → β) → (U → β) := fun f x => f x.val
  have hinj : Function.Injective mapFn := fun f₁ f₂ h =>
    funext fun i => congrFun h ⟨i, Finset.mem_univ i⟩
  refine ⟨P.image mapFn, ⟨hP.1.image _, fun f' hf' x => ?_⟩, fun f' hf' => ?_⟩
  · rcases Finset.mem_image.mp hf' with ⟨f, hfP, rfl⟩
    obtain ⟨S, hSP, hScard, hSeq⟩ := hP.2 f hfP x.val
    refine ⟨S.image mapFn, Finset.image_subset_image hSP, ?_, fun g' hg' y hy => ?_⟩
    · rwa [Finset.card_image_of_injective _ hinj]
    · rcases Finset.mem_image.mp hg' with ⟨g, hgS, rfl⟩
      exact hSeq g hgS y.val (fun h => hy (Subtype.ext h))
  · rcases Finset.mem_image.mp hf' with ⟨f, hfP, rfl⟩
    exact ⟨f, Finset.mem_coe.mpr (hPC hfP), fun _ => rfl⟩

/-- Dropping any coordinate of an `(L + 1)`-pseudo-cube preserves `IsListPseudoCube`. -/
theorem IsListPseudoCube.image_dropCoord {ι β : Type*} {L : ℕ} {P : Finset (ι → β)}
    (hP : IsListPseudoCube L P) (i : ι) [DecidableEq ({j : ι // j ≠ i} → β)] :
    IsListPseudoCube L (P.image (dropCoord i)) := by
  classical
  refine ⟨hP.1.image _, fun u hu j => ?_⟩
  rcases Finset.mem_image.mp hu with ⟨f, hfP, rfl⟩
  obtain ⟨S, hSP, hScard, hSeq⟩ := hP.2 f hfP j.val
  have hinjS : Set.InjOn (dropCoord i) (S : Set (ι → β)) := by
    intro g₁ hg₁ g₂ hg₂ hEq
    funext k
    by_cases hkj : k = j.val
    · subst hkj
      simpa only [dropCoord] using congrFun hEq j
    · exact (hSeq g₁ hg₁ k hkj).trans (hSeq g₂ hg₂ k hkj).symm
  refine ⟨S.image (dropCoord i), Finset.image_subset_image hSP, ?_, fun v hv k hk => ?_⟩
  · rwa [Finset.card_image_of_injOn hinjS]
  · rcases Finset.mem_image.mp hv with ⟨g, hgS, rfl⟩
    exact hSeq g hgS k.val (fun h => hk (Subtype.ext h))

private theorem isListPseudoCube_card_ge_aux {β : Type*} {L : ℕ} :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ (P : Finset (ι → β)), IsListPseudoCube L P → (L + 1) ^ n ≤ P.card := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ P hP
    simpa only [pow_zero, Nat.one_le_iff_ne_zero, Finset.card_ne_zero] using hP.1
  | succ m ih =>
    intro ι _ hcard P hP
    classical
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let ι' := {j : ι // j ≠ i₀}
    have hcard' : Fintype.card ι' = m := by
      have h1 := Fintype.card_subtype_compl (fun j : ι => j = i₀)
      have h2 : Fintype.card {j : ι // j = i₀} = 1 := Fintype.card_unique
      change Fintype.card {j : ι // ¬ j = i₀} = m
      omega
    let P' : Finset (ι' → β) := P.image (dropCoord i₀)
    have hP'cube : IsListPseudoCube L P' := hP.image_dropCoord i₀
    have hfib_ge : ∀ u ∈ P', L + 1 ≤ (P.filter fun f => dropCoord i₀ f = u).card := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨f, hfP, rfl⟩
      obtain ⟨S, hSP, hScard, hSeq⟩ := hP.2 f hfP i₀
      have hsub : S ⊆ P.filter (fun g => dropCoord i₀ g = dropCoord i₀ f) := fun g hgS =>
        Finset.mem_filter.mpr ⟨hSP hgS, funext fun j => hSeq g hgS j.val j.property⟩
      exact hScard.trans (Finset.card_le_card hsub)
    calc (L + 1) ^ (m + 1)
        = (L + 1) ^ m * (L + 1) := by ring
      _ ≤ P'.card * (L + 1) := Nat.mul_le_mul_right (L + 1) (ih hcard' P' hP'cube)
      _ = ∑ _u ∈ P', (L + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ P', (P.filter fun f => dropCoord i₀ f = u).card := Finset.sum_le_sum hfib_ge
      _ = P.card :=
          (Finset.card_eq_sum_card_fiberwise (f := dropCoord i₀) (s := P) (t := P')
            fun f hf => Finset.mem_image_of_mem _ hf).symm

/-- Every `(L + 1)`-pseudo-cube on a finite coordinate set `ι` has at least `(L + 1) ^ |ι|`
elements (generalizing `IsPseudoCube.two_pow_card_le_card`). -/
theorem IsListPseudoCube.pow_card_le_card {ι β : Type*} [Fintype ι] {L : ℕ}
    {P : Finset (ι → β)} (hP : IsListPseudoCube L P) :
    (L + 1) ^ Fintype.card ι ≤ P.card :=
  isListPseudoCube_card_ge_aux (Fintype.card ι) rfl P hP

end Cslib.MachineLearning.PACLearning
