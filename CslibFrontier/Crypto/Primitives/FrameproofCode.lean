/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Data.Fintype.Pi

/-!
# Collusion-secure fingerprinting: frameproof, IPP, and traceability codes

This module formalizes deterministic collusion-secure fingerprinting codes under the narrow-sense
marking assumption, following Chor–Fiat–Naor (CRYPTO 1994), Boneh–Shaw (CRYPTO 1995; IEEE Trans.
Inf. Theory 1998), and Hollmann–van Lint–Linnartz–Tolhuizen (1998).

Codewords are functions `ι → α` over an arbitrary coordinate index type `ι` and alphabet `α`
(specializing directly to `Fin ℓ → α`). Under the narrow-sense marking assumption, a coalition
`C : Finset (ι → α)` can produce a pirate word `w` (`InFeasibleSet C w`) if at every coordinate
`j : ι`, the symbol `w j` equals `u j` for some colluder `u ∈ C`. For finite `ι`,
`feasibleFinset C` enumerates all such words via `Fintype.piFinset`, with exact cardinality
`∏ j : ι, (C.image fun u => u j).card` (`card_feasibleFinset`).

The module establishes the classic three-level hierarchy of deterministic collusion resistance:

1. **`c`-frameproof (`IsFrameproof c Γ`)**: no coalition `C ⊆ Γ` of size at most `c` can produce a
   codeword `w ∈ Γ \ C` in its feasible set (`isFrameproof_iff_exists_sep_coord`,
   `isFrameproof_of_hammingDist`).
2. **`c`-IPP (`IsIPP c Γ`, Identifiable Parent Property)**: for every word `w` producible by some
   coalition of size at most `c`, there is a codeword `u ∈ Γ` lying in *every* such coalition
   (`IsIPP.isFrameproof` for `1 ≤ c`).
3. **`c`-TA (`IsTraceable c Γ`, Traceability)**: for every nonempty coalition `C ⊆ Γ` of size at
   most `c` and every `w` in its feasible set, every nearest codeword `u ∈ Γ` minimizing
   `hammingDist u w` belongs to `C` (`IsTraceable.isIPP`, `isTraceable_of_hammingDist`).

Using the repository's existing `Cslib.Code.reedSolomon` and
`Cslib.Code.le_hammingNorm_of_mem_reedSolomon` (`CslibFrontier.Foundations.Data.Code.ReedSolomon`),
the module instantiates both Hamming-distance criteria for arbitrary finite subcodes of
Reed–Solomon codes over any field `F` at distinct evaluation points `pts : ι → F`:
`c * (k - 1) < Fintype.card ι` implies `IsFrameproof c Γ` (`isFrameproof_reedSolomon`), and
`c ^ 2 * (k - 1) < Fintype.card ι` implies `IsTraceable c Γ` (`isTraceable_reedSolomon`).

## Scope

* All definitions use Mathlib's `hammingDist` and `Fintype.piFinset` and reuse
  `Cslib.Code.reedSolomon` directly without duplicating distance proofs.
* On an empty coordinate set (`IsEmpty ι`), the empty coalition satisfies `InFeasibleSet ∅ w`
  (`inFeasibleSet_empty_iff`), so `IsIPP c Γ` fails while `IsTraceable c Γ` quantifies only over
  coalitions with `1 ≤ C.card`; accordingly, `IsTraceable.isIPP` assumes `[Nonempty ι]`.
* Note that `IsTraceable` is monotone decreasing in `c` (`IsTraceable.anti_coalition`) but is not
  in general inherited by arbitrary subcodes (removing the nearest traitor can expose a closer
  innocent codeword), whereas `IsFrameproof` and `IsIPP` are inherited by both smaller coalitions
  and subcodes.
* This module covers deterministic combinatorial fingerprinting under the narrow-sense marking
  assumption only. It does not formalize randomized Boneh–Shaw or Tardos probabilistic codes,
  wide-sense marking assumptions (with erasure or arbitrary unreadable symbols), computational
  public-key traitor tracing, or PPT encodings.

## Main definitions

* `Cslib.Crypto.Primitives.FrameproofCode.InFeasibleSet`: narrow-sense marking assumption predicate
  `∀ j, ∃ u ∈ C, w j = u j`.
* `Cslib.Crypto.Primitives.FrameproofCode.feasibleFinset`: computable finite set of all words in
  the feasible set of `C`, defined via `Fintype.piFinset`.
* `Cslib.Crypto.Primitives.FrameproofCode.IsFrameproof`: `c`-frameproof code property.
* `Cslib.Crypto.Primitives.FrameproofCode.IsIPP`: `c`-identifiable parent property (`c`-IPP).
* `Cslib.Crypto.Primitives.FrameproofCode.IsTraceable`: `c`-traceability code property (`c`-TA).

## Main results

* `Cslib.Crypto.Primitives.FrameproofCode.mem_feasibleFinset`: membership in `feasibleFinset C` is
  equivalent to `InFeasibleSet C`.
* `Cslib.Crypto.Primitives.FrameproofCode.card_feasibleFinset`: exact cardinality
  `∏ j, (C.image fun u => u j).card` of `feasibleFinset C`.
* `Cslib.Crypto.Primitives.FrameproofCode.InFeasibleSet.mono`: monotonicity of `InFeasibleSet` in
  the coalition.
* `Cslib.Crypto.Primitives.FrameproofCode.inFeasibleSet_of_mem`: every member of `C` lies in its
  feasible set.
* `Cslib.Crypto.Primitives.FrameproofCode.inFeasibleSet_singleton_iff`: the feasible set of `{u}`
  contains only `u`.
* `Cslib.Crypto.Primitives.FrameproofCode.inFeasibleSet_empty_iff`: the empty coalition produces a
  word iff the coordinate type is empty.
* `Cslib.Crypto.Primitives.FrameproofCode.isFrameproof_iff_exists_sep_coord`: separating-coordinate
  characterization of `IsFrameproof`.
* `Cslib.Crypto.Primitives.FrameproofCode.IsFrameproof.anti_coalition`: `IsFrameproof` is preserved
  when decreasing `c`.
* `Cslib.Crypto.Primitives.FrameproofCode.IsFrameproof.anti_code`: subcodes inherit `IsFrameproof`.
* `Cslib.Crypto.Primitives.FrameproofCode.isFrameproof_of_hammingDist`: minimum Hamming distance
  `d` with `c * (|ι| - d) < |ι|` implies `IsFrameproof c Γ`.
* `Cslib.Crypto.Primitives.FrameproofCode.IsIPP.anti_coalition`: `IsIPP` is preserved when
  decreasing `c`.
* `Cslib.Crypto.Primitives.FrameproofCode.IsIPP.anti_code`: subcodes inherit `IsIPP`.
* `Cslib.Crypto.Primitives.FrameproofCode.IsIPP.isFrameproof`: every `c`-IPP code with `1 ≤ c` is
  `c`-frameproof.
* `Cslib.Crypto.Primitives.FrameproofCode.IsTraceable.anti_coalition`: `IsTraceable` is preserved
  when decreasing `c`.
* `Cslib.Crypto.Primitives.FrameproofCode.IsTraceable.isIPP`: over a nonempty coordinate set, every
  `c`-TA code is `c`-IPP.
* `Cslib.Crypto.Primitives.FrameproofCode.isTraceable_of_hammingDist`: Chor–Fiat–Naor criterion:
  minimum Hamming distance `d` with `c ^ 2 * (|ι| - d) < |ι|` implies `IsTraceable c Γ`.
* `Cslib.Crypto.Primitives.FrameproofCode.isFrameproof_reedSolomon`: Reed–Solomon subcodes with
  `c * (k - 1) < |ι|` are `c`-frameproof.
* `Cslib.Crypto.Primitives.FrameproofCode.isTraceable_reedSolomon`: Reed–Solomon subcodes with
  `c ^ 2 * (k - 1) < |ι|` are `c`-traceable.

## References

* D. Boneh and J. Shaw, *Collusion-Secure Fingerprinting for Digital Data*, CRYPTO 1995 and IEEE
  Transactions on Information Theory, 1998.
* B. Chor, A. Fiat, and M. Naor, *Tracing Traitors*, CRYPTO 1994.
* H. D. L. Hollmann, J. H. van Lint, J.-P. Linnartz, and L. M. G. M. Tolhuizen, *On Codes with the
  Identifiable Parent Property*, Journal of Combinatorial Theory, Series A, 1998.
-/

public section

namespace Cslib.Crypto.Primitives.FrameproofCode

open Finset

section Marking

variable {ι α : Type*}

/-- Narrow-sense marking assumption: `w` belongs to the feasible set (descendant set) of coalition
`C` if at every coordinate `j : ι`, `w j` matches some codeword `u ∈ C`. -/
@[expose] def InFeasibleSet (C : Finset (ι → α)) (w : ι → α) : Prop :=
  ∀ j : ι, ∃ u ∈ C, w j = u j

/-- Computable finite enumeration of the feasible set of `C` via `Fintype.piFinset`. -/
@[expose] def feasibleFinset [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (C : Finset (ι → α)) : Finset (ι → α) :=
  Fintype.piFinset fun j => C.image fun u => u j

/-- Membership in `feasibleFinset C` coincides with `InFeasibleSet C`. -/
theorem mem_feasibleFinset [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {C : Finset (ι → α)} {w : ι → α} :
    w ∈ feasibleFinset C ↔ InFeasibleSet C w := by
  simp only [feasibleFinset, Fintype.mem_piFinset, Finset.mem_image, InFeasibleSet, eq_comm]

/-- Exact cardinality of the feasible set: the product over coordinates of the number of distinct
symbols appearing in `C`. -/
theorem card_feasibleFinset [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (C : Finset (ι → α)) :
    (feasibleFinset C).card = ∏ j : ι, (C.image fun u => u j).card :=
  Fintype.card_piFinset _

/-- Enlarging a coalition enlarges its feasible set. -/
theorem InFeasibleSet.mono {C₁ C₂ : Finset (ι → α)} {w : ι → α}
    (hsub : C₁ ⊆ C₂) (hw : InFeasibleSet C₁ w) : InFeasibleSet C₂ w := by
  intro j
  obtain ⟨u, hu, hwu⟩ := hw j
  exact ⟨u, hsub hu, hwu⟩

/-- Every codeword in `C` belongs to the feasible set of `C`. -/
theorem inFeasibleSet_of_mem {C : Finset (ι → α)} {u : ι → α} (hu : u ∈ C) :
    InFeasibleSet C u :=
  fun _ => ⟨u, hu, rfl⟩

/-- The feasible set of a singleton coalition `{u}` consists solely of `u`. -/
theorem inFeasibleSet_singleton_iff {u w : ι → α} :
    InFeasibleSet {u} w ↔ w = u := by
  simp only [InFeasibleSet, Finset.mem_singleton, exists_eq_left]
  exact funext_iff.symm

/-- Under the narrow-sense marking assumption, the empty coalition produces a word if and only if
the coordinate index type is empty. -/
theorem inFeasibleSet_empty_iff {w : ι → α} :
    InFeasibleSet (∅ : Finset (ι → α)) w ↔ IsEmpty ι := by
  simp only [InFeasibleSet, Finset.notMem_empty, false_and, exists_false, isEmpty_iff]

end Marking

section Hierarchy

variable {ι α : Type*}

/-- A code `Γ` is `c`-frameproof if no coalition `C ⊆ Γ` of size at most `c` can produce a codeword
in `Γ \ C` under the narrow-sense marking assumption. -/
@[expose] def IsFrameproof (c : ℕ) (Γ : Finset (ι → α)) : Prop :=
  ∀ C ⊆ Γ, C.card ≤ c → ∀ w ∈ Γ, InFeasibleSet C w → w ∈ C

/-- A code `Γ` has the `c`-identifiable parent property (`c`-IPP) if every word producible by some
coalition `C ⊆ Γ` of size at most `c` has a parent `u ∈ Γ` common to *every* such coalition. -/
@[expose] def IsIPP (c : ℕ) (Γ : Finset (ι → α)) : Prop :=
  ∀ w : ι → α, (∃ C ⊆ Γ, C.card ≤ c ∧ InFeasibleSet C w) →
    ∃ u ∈ Γ, ∀ C ⊆ Γ, C.card ≤ c → InFeasibleSet C w → u ∈ C

/-- A code `Γ` is `c`-traceable (`c`-TA) if for every nonempty coalition `C ⊆ Γ` of size at most
`c` and every word `w` in its feasible set, every nearest codeword `u ∈ Γ` minimizing
`hammingDist u w` belongs to `C`. -/
@[expose] def IsTraceable [Fintype ι] [DecidableEq α] (c : ℕ) (Γ : Finset (ι → α)) : Prop :=
  ∀ C ⊆ Γ, 1 ≤ C.card → C.card ≤ c → ∀ w : ι → α, InFeasibleSet C w →
    ∀ u ∈ Γ, (∀ v ∈ Γ, hammingDist u w ≤ hammingDist v w) → u ∈ C

/-- Separating-coordinate characterization: `Γ` is `c`-frameproof iff for every codeword `u ∈ Γ`
and every coalition `C ⊆ Γ.erase u` of size at most `c`, some coordinate `j` separates `u` from
every `v ∈ C`. -/
theorem isFrameproof_iff_exists_sep_coord [DecidableEq (ι → α)] {c : ℕ} {Γ : Finset (ι → α)} :
    IsFrameproof c Γ ↔
      ∀ u ∈ Γ, ∀ C ⊆ Γ.erase u, C.card ≤ c → ∃ j : ι, ∀ v ∈ C, u j ≠ v j := by
  constructor
  · intro hfp u hu C hCsub hCcard
    by_contra h
    push Not at h
    have huC : u ∈ C := hfp C (hCsub.trans (Finset.erase_subset u Γ)) hCcard u hu h
    exact (Finset.mem_erase.mp (hCsub huC)).left rfl
  · intro hsep C hCsub hCcard w hwΓ hw
    by_contra hwC
    obtain ⟨j, hj⟩ := hsep w hwΓ C (Finset.subset_erase.mpr ⟨hCsub, hwC⟩) hCcard
    obtain ⟨v, hvC, hwv⟩ := hw j
    exact hj v hvC hwv

/-- Decreasing the coalition bound preserves `IsFrameproof`. -/
theorem IsFrameproof.anti_coalition {c₁ c₂ : ℕ} {Γ : Finset (ι → α)}
    (hc : c₁ ≤ c₂) (hfp : IsFrameproof c₂ Γ) : IsFrameproof c₁ Γ :=
  fun C hCsub hCcard => hfp C hCsub (hCcard.trans hc)

/-- Subcodes inherit `IsFrameproof`. -/
theorem IsFrameproof.anti_code {c : ℕ} {Γ₁ Γ₂ : Finset (ι → α)}
    (hsub : Γ₁ ⊆ Γ₂) (hfp : IsFrameproof c Γ₂) : IsFrameproof c Γ₁ :=
  fun C hCsub hCcard w hwΓ₁ hw => hfp C (hCsub.trans hsub) hCcard w (hsub hwΓ₁) hw

/-- Decreasing the coalition bound preserves `IsIPP`. -/
theorem IsIPP.anti_coalition {c₁ c₂ : ℕ} {Γ : Finset (ι → α)}
    (hc : c₁ ≤ c₂) (hipp : IsIPP c₂ Γ) : IsIPP c₁ Γ := by
  rintro w ⟨C, hCsub, hCcard, hw⟩
  obtain ⟨u, huΓ, hu⟩ := hipp w ⟨C, hCsub, hCcard.trans hc, hw⟩
  exact ⟨u, huΓ, fun C' hC'sub hC'card hw' => hu C' hC'sub (hC'card.trans hc) hw'⟩

/-- Subcodes inherit `IsIPP`. -/
theorem IsIPP.anti_code {c : ℕ} {Γ₁ Γ₂ : Finset (ι → α)}
    (hsub : Γ₁ ⊆ Γ₂) (hipp : IsIPP c Γ₂) : IsIPP c Γ₁ := by
  rintro w ⟨C₀, hC₀sub, hC₀card, hw₀⟩
  obtain ⟨u, -, hu⟩ := hipp w ⟨C₀, hC₀sub.trans hsub, hC₀card, hw₀⟩
  exact ⟨u, hC₀sub (hu C₀ (hC₀sub.trans hsub) hC₀card hw₀),
    fun C hCsub hCcard hw => hu C (hCsub.trans hsub) hCcard hw⟩

/-- Every `c`-IPP code with `1 ≤ c` is `c`-frameproof. -/
theorem IsIPP.isFrameproof {c : ℕ} {Γ : Finset (ι → α)}
    (hc : 1 ≤ c) (hipp : IsIPP c Γ) : IsFrameproof c Γ := by
  intro C hCsub hCcard w hwΓ hw
  obtain ⟨u, -, hu⟩ := hipp w ⟨C, hCsub, hCcard, hw⟩
  have huw : u ∈ ({w} : Finset (ι → α)) :=
    hu {w} (Finset.singleton_subset_iff.mpr hwΓ) (by simpa only [Finset.card_singleton] using hc)
      (inFeasibleSet_of_mem (Finset.mem_singleton_self w))
  rw [Finset.mem_singleton.mp huw] at hu
  exact hu C hCsub hCcard hw

/-- Decreasing the coalition bound preserves `IsTraceable`. -/
theorem IsTraceable.anti_coalition [Fintype ι] [DecidableEq α] {c₁ c₂ : ℕ} {Γ : Finset (ι → α)}
    (hc : c₁ ≤ c₂) (hta : IsTraceable c₂ Γ) : IsTraceable c₁ Γ :=
  fun C hCsub hCpos hCcard => hta C hCsub hCpos (hCcard.trans hc)

/-- Over a nonempty coordinate set, every `c`-traceable code has the `c`-identifiable parent
property (identifying any codeword minimizing Hamming distance to the pirate word). -/
theorem IsTraceable.isIPP [Fintype ι] [Nonempty ι] [DecidableEq α] {c : ℕ} {Γ : Finset (ι → α)}
    (hta : IsTraceable c Γ) : IsIPP c Γ := by
  rintro w ⟨C₀, hC₀sub, -, hw₀⟩
  obtain ⟨u₀, hu₀C₀, -⟩ := hw₀ (Classical.arbitrary ι)
  obtain ⟨u, huΓ, hmin⟩ :=
    Finset.exists_min_image Γ (fun x => hammingDist x w) ⟨u₀, hC₀sub hu₀C₀⟩
  refine ⟨u, huΓ, fun C hCsub hCcard hw => ?_⟩
  obtain ⟨v, hvC, -⟩ := hw (Classical.arbitrary ι)
  exact hta C hCsub (Finset.card_pos.mpr ⟨v, hvC⟩) hCcard w hw u huΓ hmin

end Hierarchy

section DistanceCriteria

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

private theorem card_filter_eq_add_hammingDist (u v : ι → α) :
    #{j : ι | u j = v j} + hammingDist u v = Fintype.card ι := by
  rw [hammingDist, ← Finset.card_univ]
  exact Finset.card_filter_add_card_filter_not _

private theorem card_filter_eq_le_sum_of_inFeasibleSet {C : Finset (ι → α)} {w : ι → α}
    (hw : InFeasibleSet C w) (u : ι → α) :
    #{j : ι | u j = w j} ≤ ∑ x ∈ C, #{j : ι | u j = x j} := by
  classical
  have hsub : Finset.univ.filter (fun j => u j = w j) ⊆
      C.biUnion fun x => Finset.univ.filter (fun j => u j = x j) := by
    intro j hj
    obtain ⟨x, hxC, hwx⟩ := hw j
    rw [Finset.mem_biUnion]
    exact ⟨x, hxC, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).right.trans
      hwx⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private theorem card_filter_eq_le_mul_of_not_mem {c d : ℕ} {Γ C : Finset (ι → α)}
    (hdist : ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y → d ≤ hammingDist x y)
    (hCsub : C ⊆ Γ) (hCcard : C.card ≤ c) {w : ι → α} (hw : InFeasibleSet C w)
    {u : ι → α} (huΓ : u ∈ Γ) (huC : u ∉ C) :
    #{j : ι | u j = w j} ≤ c * (Fintype.card ι - d) := by
  calc #{j : ι | u j = w j}
      ≤ ∑ x ∈ C, #{j : ι | u j = x j} := card_filter_eq_le_sum_of_inFeasibleSet hw u
    _ ≤ ∑ _x ∈ C, (Fintype.card ι - d) := Finset.sum_le_sum fun x hx => by
        have hd := hdist u huΓ x (hCsub hx) fun h => huC (h ▸ hx)
        have hsum := card_filter_eq_add_hammingDist u x
        omega
    _ = C.card * (Fintype.card ι - d) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ c * (Fintype.card ι - d) := Nat.mul_le_mul_right _ hCcard

/-- Hamming-distance sufficient condition for `c`-frameproof codes: if distinct codewords of `Γ`
have Hamming distance at least `d` and `c * (|ι| - d) < |ι|`, then `Γ` is `c`-frameproof. -/
theorem isFrameproof_of_hammingDist {c d : ℕ} {Γ : Finset (ι → α)}
    (hdist : ∀ u ∈ Γ, ∀ v ∈ Γ, u ≠ v → d ≤ hammingDist u v)
    (hbound : c * (Fintype.card ι - d) < Fintype.card ι) :
    IsFrameproof c Γ := by
  intro C hCsub hCcard w hwΓ hw
  by_contra hwC
  have hle := card_filter_eq_le_mul_of_not_mem hdist hCsub hCcard hw hwΓ hwC
  have hall : #{j : ι | w j = w j} = Fintype.card ι := by
    simp only [Finset.filter_true, Finset.card_univ]
  omega

/-- Chor–Fiat–Naor Hamming-distance criterion for `c`-traceability codes: if distinct codewords of
`Γ` have Hamming distance at least `d` and `c ^ 2 * (|ι| - d) < |ι|`, then `Γ` is `c`-traceable. -/
theorem isTraceable_of_hammingDist {c d : ℕ} {Γ : Finset (ι → α)}
    (hdist : ∀ u ∈ Γ, ∀ v ∈ Γ, u ≠ v → d ≤ hammingDist u v)
    (hbound : c ^ 2 * (Fintype.card ι - d) < Fintype.card ι) :
    IsTraceable c Γ := by
  intro C hCsub _ hCcard w hw u huΓ hmin
  by_contra huC
  have hex : ∃ v ∈ C, c * (Fintype.card ι - d) < #{j : ι | v j = w j} := by
    by_contra hno
    push Not at hno
    have hcov : Fintype.card ι ≤ ∑ x ∈ C, #{j : ι | x j = w j} := by
      have h1 := card_filter_eq_le_sum_of_inFeasibleSet hw w
      simp only [Finset.filter_true, Finset.card_univ] at h1
      refine h1.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
    have hsum : ∑ x ∈ C, #{j : ι | x j = w j} ≤ c ^ 2 * (Fintype.card ι - d) := by
      calc ∑ x ∈ C, #{j : ι | x j = w j}
          ≤ ∑ _x ∈ C, c * (Fintype.card ι - d) := Finset.sum_le_sum hno
        _ = C.card * (c * (Fintype.card ι - d)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ c * (c * (Fintype.card ι - d)) := Nat.mul_le_mul_right _ hCcard
        _ = c ^ 2 * (Fintype.card ι - d) := by rw [sq, mul_assoc]
    omega
  obtain ⟨v, hvC, hvg⟩ := hex
  have hdv : hammingDist u w ≤ hammingDist v w := hmin v (hCsub hvC)
  have hsu := card_filter_eq_add_hammingDist u w
  have hsv := card_filter_eq_add_hammingDist v w
  have hu_le := card_filter_eq_le_mul_of_not_mem hdist hCsub hCcard hw huΓ huC
  omega

end DistanceCriteria

section ReedSolomon

variable {F ι : Type*} [Field F]

private theorem le_hammingDist_of_mem_reedSolomon [Fintype ι] [DecidableEq F] {pts : ι → F}
    (hpts : Function.Injective pts) {k : ℕ} {Γ : Finset (ι → F)}
    (hΓ : ∀ u ∈ Γ, u ∈ Cslib.Code.reedSolomon pts k)
    {u v : ι → F} (hu : u ∈ Γ) (hv : v ∈ Γ) (huv : u ≠ v) :
    Fintype.card ι - k + 1 ≤ hammingDist u v := by
  rw [hammingDist_eq_hammingNorm, neg_add_eq_sub]
  exact Cslib.Code.le_hammingNorm_of_mem_reedSolomon hpts
    (Submodule.sub_mem _ (hΓ v hv) (hΓ u hu)) (sub_ne_zero.mpr huv.symm)

private theorem eq_zero_of_mem_reedSolomon_zero {pts : ι → F}
    {u : ι → F} (hu : u ∈ Cslib.Code.reedSolomon pts 0) : u = 0 := by
  obtain ⟨p, hp, rfl⟩ := Cslib.Code.mem_reedSolomon.mp hu
  have hp0 : p = 0 := Polynomial.degree_eq_bot.mp <| by
    cases hd : p.degree with
    | bot => rfl
    | coe n =>
      rw [hd] at hp
      exact absurd (WithBot.coe_lt_coe.mp hp) (Nat.not_lt_zero n)
  funext j
  simp only [hp0, Polynomial.eval_zero, Pi.zero_apply]

/-- Reed–Solomon `c`-frameproof criterion: any finite subcode `Γ` of `Cslib.Code.reedSolomon pts k`
at distinct evaluation points `pts : ι → F` with `c * (k - 1) < |ι|` is `c`-frameproof. -/
theorem isFrameproof_reedSolomon [Fintype ι] {pts : ι → F} (hpts : Function.Injective pts)
    {c k : ℕ} {Γ : Finset (ι → F)} (hΓ : ∀ u ∈ Γ, u ∈ Cslib.Code.reedSolomon pts k)
    (hbound : c * (k - 1) < Fintype.card ι) :
    IsFrameproof c Γ := by
  classical
  by_cases hc : c = 0
  · subst hc
    intro C _ hCcard w _ hw
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCcard)] at hw
    have hempty := inFeasibleSet_empty_iff.mp hw
    have hcard0 : Fintype.card ι = 0 := Fintype.card_eq_zero
    omega
  · by_cases hk : k = 0
    · subst hk
      intro C hCsub _ w hwΓ hw
      have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨u, huC, -⟩ := hw (Classical.arbitrary ι)
      have hu0 := eq_zero_of_mem_reedSolomon_zero (hΓ u (hCsub huC))
      have hw0 := eq_zero_of_mem_reedSolomon_zero (hΓ w hwΓ)
      rwa [hw0, ← hu0]
    · have hklt : k - 1 < Fintype.card ι :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left (k - 1) (Nat.pos_of_ne_zero hc)) hbound
      have hsub : Fintype.card ι - (Fintype.card ι - k + 1) = k - 1 := by omega
      exact isFrameproof_of_hammingDist (d := Fintype.card ι - k + 1)
        (fun _ hu _ hv huv => le_hammingDist_of_mem_reedSolomon hpts hΓ hu hv huv)
        (by rwa [hsub])

/-- Reed–Solomon `c`-traceability criterion: any finite subcode `Γ` of
`Cslib.Code.reedSolomon pts k` at distinct evaluation points `pts : ι → F` with
`c ^ 2 * (k - 1) < |ι|` is `c`-traceable. -/
theorem isTraceable_reedSolomon [Fintype ι] [DecidableEq F] {pts : ι → F}
    (hpts : Function.Injective pts) {c k : ℕ} {Γ : Finset (ι → F)}
    (hΓ : ∀ u ∈ Γ, u ∈ Cslib.Code.reedSolomon pts k)
    (hbound : c ^ 2 * (k - 1) < Fintype.card ι) :
    IsTraceable c Γ := by
  by_cases hc : c = 0
  · subst hc
    intro C _ hCpos hCcard
    omega
  · by_cases hk : k = 0
    · subst hk
      intro C hCsub hCpos _ _ _ u huΓ _
      obtain ⟨v, hvC⟩ := Finset.card_pos.mp hCpos
      have hv0 := eq_zero_of_mem_reedSolomon_zero (hΓ v (hCsub hvC))
      have hu0 := eq_zero_of_mem_reedSolomon_zero (hΓ u huΓ)
      rwa [hu0, ← hv0]
    · have hc2 : 0 < c ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hc)
      have hklt : k - 1 < Fintype.card ι :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left (k - 1) hc2) hbound
      have hsub : Fintype.card ι - (Fintype.card ι - k + 1) = k - 1 := by omega
      exact isTraceable_of_hammingDist (d := Fintype.card ι - k + 1)
        (fun _ hu _ hv huv => le_hammingDist_of_mem_reedSolomon hpts hΓ hu hv huv)
        (by rwa [hsub])

end ReedSolomon

end Cslib.Crypto.Primitives.FrameproofCode
