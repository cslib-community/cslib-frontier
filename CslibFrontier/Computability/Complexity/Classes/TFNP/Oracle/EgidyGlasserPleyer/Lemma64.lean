/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Lemma64.Approximation
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Lemma64.Conflict
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Lemma 64 of Egidy, Glaßer and Pleyer

The oracle construction of Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026] diagonalizes against
every polynomial-time transducer `F_j`. Its key lemma says that this is always possible without
losing safety:

**Lemma 64** [EgidyGlasserPleyer2026]. Let `(w, ϱ, Δ)` be safe and `j ∉ dom Δ`. There are
`w' ⊒ w` and `d ∈ D` such that `(w', ϱ, Δ ∪ {j ↦ d})` is safe.

This module proves it as `Cslib.Complexity.EgidyGlasserPleyer.Triple.Safe.exists_safe_update_delta`,
for `j ≥ 1` (the source's indices are positive, and validity asks `dom Δ ⊆ ℕ⁺`). The value `d` is a
search length, since the new triple is valid.

## The proof

Extend `w` by safety until `‖w‖ = d = s_m + 1` is large. The answers of `F_j^A(0^d)` are fixed by
an oracle `A ⊒ w` defined on `Σ<s_{m+n+1}` (`Lemma64.approx`, Definition 67) such that every small
set `Q ⊆ dom A` has a valid extension of `(w, ϱ, Δ)` agreeing with `A` on `Q` (Claim 71,
`Lemma64.realizable_approx`, by induction over the steps `A_0 ⊑ … ⊑ A_n = A`). For `Q` the
requests of `F_j^A(0^d)`, such an extension answers the output of `F_j` on `0^d`, which has length
`d`, *no* like `A_0`; so it defeats `F_j` at `d` (Claim 70), and Claim 36 gives safety.

The induction step for `Q ⊆ dom A_{i+1}` chooses for every `q ∈ Q` an assurance `τ_q ∈ D^w_ϱ(q)`
that answers `q` as `A_{i+1}`, so that the `τ_q` pairwise agree (Claims 72 to 79), and realizes
them together by a valid extension (Claim 80, `Triple.Safe.exists_extends_of_pairwise`).

## Constants

The source chooses the thresholds `r_i(n) = (26 p_j(n)²)^(k̂ - i) p_j(n)` (Definition 65) for the
Glock–Sudakov theorem (Lemma 57, parts of size `6 M`). The independent transversal here comes from
`Cslib.Combinatorics.SimpleGraph.exists_independent_transversal_of_sum_cross_degree_le`, which needs
parts of size `22 M`, so the thresholds are `r_i = (90 N²)^(n - i) N`, with `r_i = 90 N² r_{i+1}`.
Claim 75 then gives `r_i / (2 N) = 45 N r_{i+1}` assurances per word, Claim 76 prunes them to
`44 N r_{i+1}`, and Claim 77 uses `M = 2 N r_{i+1}`, so that `22 M = 44 N r_{i+1}`.

The source's bound `N = p_j(d)` is replaced by `N = s_{m+n+1}` with `n = ⌈log₂ j⌉ + 1` and
`A = A_n`, so that `dom A = Σ<N`: every assurance of a word of `dom A` has at most
`|u| / 2 + 1 ≤ N` words (Claim 48), and `F_j(0^d)` makes at most `p_j(d) < N` requests of length
less than `N` (Claim 10). This removes the source's index `k` of Eq. (10) and the case distinction
of Claim 68; `N` is still polynomial in `d` for fixed `j`, so the base condition (9),
`N r_0(d) < 2 ^ l(d) ≤ |S_d|`, holds for all large `d` (`exists_forall_lt_two_pow`).

Further deviations from the source in the definition of the `A_i` are listed in
`CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Lemma64.Approximation`.

## Main results

* `Lemma64.realizable_approx`: Claim 71.
* `Lemma64.diagonalizes_of_eqOn`: Claim 70.
* `Triple.Safe.exists_safe_update_delta`: Lemma 64.

## References

* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer.Lemma64

open OracleComp PartialOracle Triple

variable {t : Triple} {m : ℕ} {r : ℕ → ℕ}

/-! ### Assembling the assurances: Claims 78 to 80 -/

/-- **Claims 78 to 80** [EgidyGlasserPleyer2026]: let `τ_q ∈ D^w_ϱ(q)` answer `q` as `B`, for `q`
in a finite set `Q`, with at most `N` words each and `|Q| N < 2 ^ l(‖w‖)`. Suppose the `τ_q` for
`q ∈ Q̂` pairwise agree, and every other `τ_q` is defined only on a set `S` on which all `τ_q` agree
with `B`. Then some valid extension agrees with `B` on `Q`. -/
theorem realizable_of_assurances (ht : t.Safe) {B : PartialOracle} {Q Qh : Finset (List Bool)}
    {S : Set (List Bool)} {N : ℕ} (τ : List Bool → PartialOracle)
    (hmem : ∀ q ∈ Q, τ q ∈ assurances t q) (hval : ∀ q ∈ Q, τ q q = B q)
    (hB : ↑Q ⊆ B.dom) (hN : ∀ q ∈ Q, (τ q).dom.ncard ≤ N)
    (hbig : Q.card * N < 2 ^ solutionLength (domLength t.oracle))
    (hS : ∀ q ∈ Q, ∀ v ∈ S, v ∈ (τ q).dom → τ q v = B v)
    (heasy : ∀ q ∈ Q, q ∉ Qh → (τ q).dom ⊆ S)
    (hhard : ∀ q ∈ Qh, ∀ q' ∈ Qh, Set.EqOn (τ q) (τ q') ((τ q).dom ∩ (τ q').dom)) :
    Realizable t B ↑Q := by
  have hpair (q) (hq : q ∈ Q) (q') (hq' : q' ∈ Q) :
      Set.EqOn (τ q) (τ q') ((τ q).dom ∩ (τ q').dom) := fun v hv => by
    by_cases hqh : q ∈ Qh
    · by_cases hqh' : q' ∈ Qh
      · exact hhard q hqh q' hqh' hv
      · have hvS := heasy q' hq' hqh' hv.2
        rw [hS q hq v hvS hv.1, hS q' hq' v hvS hv.2]
    · have hvS := heasy q hq hqh hv.1
      rw [hS q hq v hvS hv.1, hS q' hq' v hvS hv.2]
  obtain ⟨w', hv, hle, hext⟩ := ht.exists_extends_of_pairwise hmem hpair
    ((Finset.sum_le_card_nsmul _ _ _ hN).trans_lt (by rwa [smul_eq_mul]))
  refine ⟨w', hv, hle, fun q hq => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hB hq)
  rw [hb, hext q hq ((hval q hq).trans hb)]

/-! ### The induction step of Claim 71 -/

/-- An assurance of a word of `dom A_i` is defined on at most `N` words, inside `dom A_i`, if
`s_{m+i+1} ≤ N`. -/
theorem assurance_bounds (ht : t.Valid) (hm : t.oracle.dom = {v | v.length ≤ stage m}) {i N : ℕ}
    (hN : stage (m + i + 1) ≤ N) {q : List Bool} (hq : q ∈ (approx t m r i).dom)
    {τ : PartialOracle} (hτ : τ ∈ assurances t q) :
    τ.dom.Finite ∧ τ.dom.ncard ≤ N ∧ τ.dom ⊆ (approx t m r i).dom := by
  have hsub := ht.dom_subset_of_mem_assurances hτ
  rw [dom_approx hm] at hq ⊢
  have h2 : 2 ≤ stage (m + i + 1) := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2
  refine ⟨(List.finite_length_le Bool q.length).subset hsub,
    (ht.ncard_dom_le_of_mem_assurances hτ).trans ?_, fun v hv => show v.length < _ from (hsub hv).trans_lt hq⟩
  simp only [Set.mem_ofPred_eq] at hq
  omega

open Classical in
/-- **Claims 75 and 76** [EgidyGlasserPleyer2026]: assume Claim 71 for `A_i`, with
`r_i = 90 N² r_{i+1}`. A word `q ∈ dom A_{i+1}` without an assurance agreeing with `A_{i+1}` has
`44 N r_{i+1}` assurances that answer `q` as `A_{i+1}`, agree with `A_{i+1}` on a given set `W` of
at most `N r_{i+1}` words, and of which at most one disagrees with `A_{i+1}` at each word. -/
theorem exists_assurances_eqOn (ht : t.Safe) (hm : t.oracle.dom = {v | v.length ≤ stage m})
    {i N : ℕ} (IH : ∀ Q : Finset (List Bool), ↑Q ⊆ (approx t m r i).dom → Q.card ≤ r i →
      Realizable t (approx t m r i) ↑Q) (hr : r i = 90 * N ^ 2 * r (i + 1))
    (hpos : 0 < N * r (i + 1)) {q : List Bool} (hq : q ∈ (approx t m r (i + 1)).dom)
    (hhard : ¬∃ τ ∈ assurances t q,
      Set.EqOn τ (approx t m r (i + 1)) (τ.dom ∩ (approx t m r (i + 1)).dom))
    (hNq : q.length / 2 + 1 ≤ N) {W : Finset (List Bool)} (hW : W.card ≤ N * r (i + 1)) :
    ∃ V : Finset PartialOracle, V.card = 44 * N * r (i + 1) ∧
      (∀ τ ∈ V, τ ∈ assurances t q ∧ τ q = approx t m r (i + 1) q) ∧
      (∀ u, (V.filter fun τ => u ∈ τ.dom ∧ τ u ≠ approx t m r (i + 1) u).card ≤ 1) ∧
      ∀ τ ∈ V, ∀ v ∈ W, v ∈ τ.dom → τ v = approx t m r (i + 1) v := by
  have hr2 : 2 ≤ r i := by
    rw [hr, show 90 * N ^ 2 * r (i + 1) = 90 * N * (N * r (i + 1)) by ring]
    have : 1 ≤ N := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
    nlinarith
  obtain ⟨T, hTc, hT, hbad⟩ := exists_assurances_card_eq ht hm IH hr2 hq hhard
    (c := 45 * N * r (i + 1)) hNq (le_of_eq (by rw [hr]; ring))
  have hT' := card_le_card_filter_eqOn_add T hbad W
  obtain ⟨V, hVT, hVc⟩ := Finset.exists_subset_card_eq (s := T.filter fun τ =>
    ∀ v ∈ W, v ∈ τ.dom → τ v = approx t m r (i + 1) v) (n := 44 * N * r (i + 1))
    (by rw [hTc] at hT'; nlinarith)
  refine ⟨V, hVc, fun τ hτ => hT τ (Finset.filter_subset _ _ (hVT hτ)), fun u => ?_,
    fun τ hτ => (Finset.mem_filter.1 (hVT hτ)).2⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _
    (hVT.trans (Finset.filter_subset _ _)))).trans (hbad u)

open Classical in
/-- **Claims 75 to 77** [EgidyGlasserPleyer2026]: assume Claim 71 for `A_i`, with
`r_i = 90 N² r_{i+1}`. Words `q ∈ Q̂ ⊆ dom A_{i+1}`, at most `r_{i+1}` of them and none with an
assurance agreeing with `A_{i+1}`, have pairwise agreeing assurances `g q` that answer `q` as
`A_{i+1}` and agree with `A_{i+1}` on a given set `W` of at most `N r_{i+1}` words. -/
theorem exists_pairwise_assurances (ht : t.Safe) (hm : t.oracle.dom = {v | v.length ≤ stage m})
    {i N : ℕ} (IH : ∀ Q : Finset (List Bool), ↑Q ⊆ (approx t m r i).dom → Q.card ≤ r i →
      Realizable t (approx t m r i) ↑Q) (hr : r i = 90 * N ^ 2 * r (i + 1))
    (hpos : 0 < N * r (i + 1)) {Qh : Finset (List Bool)}
    (hQh : ∀ q ∈ Qh, q ∈ (approx t m r (i + 1)).dom ∧ (¬∃ τ ∈ assurances t q,
      Set.EqOn τ (approx t m r (i + 1)) (τ.dom ∩ (approx t m r (i + 1)).dom)) ∧
      q.length / 2 + 1 ≤ N)
    (hbd : ∀ q ∈ Qh, ∀ τ ∈ assurances t q, τ.dom.Finite ∧ τ.dom.ncard ≤ N)
    (hQhc : Qh.card ≤ r (i + 1)) {W : Finset (List Bool)} (hW : W.card ≤ N * r (i + 1)) :
    ∃ g : List Bool → PartialOracle, (∀ q ∈ Qh, g q ∈ assurances t q ∧
      g q q = approx t m r (i + 1) q ∧ ∀ v ∈ W, v ∈ (g q).dom → g q v = approx t m r (i + 1) v) ∧
      ∀ q ∈ Qh, ∀ q' ∈ Qh, Set.EqOn (g q) (g q') ((g q).dom ∩ (g q').dom) := by
  have hfam (q : Qh) := exists_assurances_eqOn ht hm IH hr hpos (hQh q q.2).1 (hQh q q.2).2.1
    (hQh q q.2).2.2 hW
  choose V hVc hVmem hVbad hVW using hfam
  obtain ⟨f, hfV, hfpair⟩ := exists_pairwise_eqOn V hVc hpos (by simpa using hQhc)
    (fun q τ hτ => hbd q q.2 τ (hVmem q τ hτ).1) hVbad
  refine ⟨fun q => if h : q ∈ Qh then f ⟨q, h⟩ else fun _ => none, fun q hq => ?_,
    fun q hq q' hq' => ?_⟩
  · simp only [dite_eq_left hq]
    exact ⟨(hVmem ⟨q, hq⟩ _ (hfV _)).1, (hVmem ⟨q, hq⟩ _ (hfV _)).2, hVW ⟨q, hq⟩ _ (hfV _)⟩
  · simp only [dite_eq_left hq, dite_eq_left hq']
    exact hfpair _ _

open Classical in
/-- **The induction step of Claim 71** [EgidyGlasserPleyer2026]: if every set of at most `r_i`
words of `dom A_i` has a valid extension agreeing with `A_i` on it, then every set `Q` of at most
`r_{i+1}` words of `dom A_{i+1}` has one agreeing with `A_{i+1}`, for `r_i = 90 N² r_{i+1}`,
`s_{m+i+2} ≤ N` and `r_{i+1} N < 2 ^ l(‖w‖)`. The words with an assurance agreeing with `A_{i+1}`
keep it (Claim 72); the others get pairwise agreeing assurances that agree with `A_{i+1}` on the
domains of the former (Claims 75 to 77). -/
theorem realizable_succ (ht : t.Safe) (hm : t.oracle.dom = {v | v.length ≤ stage m}) {i N : ℕ}
    (IH : ∀ Q : Finset (List Bool), ↑Q ⊆ (approx t m r i).dom → Q.card ≤ r i →
      Realizable t (approx t m r i) ↑Q) (hr : r i = 90 * N ^ 2 * r (i + 1))
    (hN : stage (m + i + 2) ≤ N) (hr1 : 1 ≤ r (i + 1))
    (hbig : r (i + 1) * N < 2 ^ solutionLength (domLength t.oracle)) {Q : Finset (List Bool)}
    (hQ : ↑Q ⊆ (approx t m r (i + 1)).dom) (hQc : Q.card ≤ r (i + 1)) :
    Realizable t (approx t m r (i + 1)) ↑Q := by
  set B' := approx t m r (i + 1)
  have hN' : stage (m + (i + 1) + 1) ≤ N := by rwa [show m + (i + 1) + 1 = m + i + 2 by omega]
  have hbd (q) (hq : q ∈ Q) (τ) (hτ : τ ∈ assurances t q) :=
    assurance_bounds (r := r) ht.toValid hm hN' (hQ hq) hτ
  have hpos : 0 < N * r (i + 1) := Nat.mul_pos ((Nat.two_pow_pos _).trans_le hN) hr1
  have hNq (q) (hq : q ∈ Q) : q.length / 2 + 1 ≤ N := by
    have := hQ hq
    rw [dom_approx hm] at this
    have h2 : 2 ≤ stage (m + (i + 1) + 1) := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2
    simp only [Set.mem_ofPred_eq] at this
    omega
  have heasy (q : List Bool) : ∃ τ : PartialOracle,
      (∃ τ ∈ assurances t q, Set.EqOn τ B' (τ.dom ∩ B'.dom)) →
        τ ∈ assurances t q ∧ Set.EqOn τ B' (τ.dom ∩ B'.dom) := by
    by_cases h : ∃ τ ∈ assurances t q, Set.EqOn τ B' (τ.dom ∩ B'.dom)
    · obtain ⟨τ, h⟩ := h
      exact ⟨τ, fun _ => h⟩
    · exact ⟨fun _ => none, fun h' => absurd h' h⟩
  choose τe hτe using heasy
  set Qh := Q.filter fun q => ¬∃ τ ∈ assurances t q, Set.EqOn τ B' (τ.dom ∩ B'.dom)
  have hQe (q) (hq : q ∈ Q) (hqh : q ∉ Qh) :
      τe q ∈ assurances t q ∧ Set.EqOn (τe q) B' ((τe q).dom ∩ B'.dom) :=
    hτe q (by by_contra h; exact hqh (Finset.mem_filter.2 ⟨hq, h⟩))
  set S : Set (List Bool) := ⋃ q ∈ Q.filter (· ∉ Qh), (τe q).dom
  have hS (q) (hq : q ∈ Q.filter (· ∉ Qh)) := Finset.mem_filter.1 hq
  have hSfin : S.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun q hq =>
    (hbd q (hS q hq).1 _ (hQe q (hS q hq).1 (hS q hq).2).1).1
  have hW : hSfin.toFinset.card ≤ N * r (i + 1) := by
    rw [← Set.ncard_eq_toFinset_card S hSfin]
    refine (Finset.set_ncard_biUnion_le _ _).trans ((Finset.sum_le_card_nsmul _ _ N fun q hq =>
      (hbd q (hS q hq).1 _ (hQe q (hS q hq).1 (hS q hq).2).1).2.1).trans ?_)
    rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans hQc)
  obtain ⟨g, hg, hgpair⟩ := exists_pairwise_assurances ht hm IH hr hpos (Qh := Qh)
    (fun q hq => ⟨hQ (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2,
      hNq q (Finset.mem_filter.1 hq).1⟩)
    (fun q hq τ hτ => ⟨(hbd q (Finset.mem_filter.1 hq).1 τ hτ).1,
      (hbd q (Finset.mem_filter.1 hq).1 τ hτ).2.1⟩)
    ((Finset.card_filter_le _ _).trans hQc) hW
  set τ : List Bool → PartialOracle := fun q => if q ∈ Qh then g q else τe q
  have hmem (q) (hq : q ∈ Q) : τ q ∈ assurances t q := by
    by_cases hqh : q ∈ Qh
    · rw [show τ q = g q from ite_eq_left hqh]
      exact (hg q hqh).1
    · rw [show τ q = τe q from ite_eq_right hqh]
      exact (hQe q hq hqh).1
  refine realizable_of_assurances ht (Qh := Qh) (S := S) (N := N) τ hmem (fun q hq => ?_) hQ
    (fun q hq => (hbd q hq _ (hmem q hq)).2.1) ((Nat.mul_le_mul_right N hQc).trans_lt hbig)
    (fun q hq v hv hvq => ?_) (fun q hq hqh v hv => ?_) (fun q hq q' hq' => ?_)
  · by_cases hqh : q ∈ Qh
    · rw [show τ q = g q from ite_eq_left hqh]
      exact (hg q hqh).2.1
    · rw [show τ q = τe q from ite_eq_right hqh]
      exact (hQe q hq hqh).2 ⟨ht.toValid.mem_dom_of_mem_assurances (hQe q hq hqh).1, hQ hq⟩
  · by_cases hqh : q ∈ Qh
    · rw [show τ q = g q from ite_eq_left hqh] at hvq ⊢
      exact (hg q hqh).2.2 v (hSfin.mem_toFinset.2 hv) hvq
    · rw [show τ q = τe q from ite_eq_right hqh] at hvq ⊢
      exact (hQe q hq hqh).2 ⟨hvq, (hbd q hq _ (hQe q hq hqh).1).2.2 hvq⟩
  · rw [show τ q = τe q from ite_eq_right hqh] at hv
    exact Set.mem_iUnion₂.2 ⟨q, Finset.mem_filter.2 ⟨hq, hqh⟩, hv⟩
  · rw [show τ q = g q from ite_eq_left hq, show τ q' = g q' from ite_eq_left hq']
    exact hgpair q hq q' hq'

end Cslib.Complexity.EgidyGlasserPleyer.Lemma64
