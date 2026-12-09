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

Further deviations from the source in the definition of the `A_i` are listed in the module
documentation of the approximation module, where `Lemma64.approx` is defined.

## Main results

* `Lemma64.realizable_approx`: Claim 71.
* `Lemma64.diagonalizes_of_eqOn`: Claim 70.
* `Lemma64.exists_forall_lt_two_pow`: the base condition (9) holds for all large `d`.
* `Triple.Safe.exists_safe_update_delta`: Lemma 64.

Claims 75 to 80 enter through private lemmas of this module; the generic parts are
`Lemma64.exists_assurances_card_eq` (Claim 75), `Lemma64.card_le_card_filter_eqOn_add` (Claim 76),
`Lemma64.exists_pairwise_eqOn` (Claim 77) and `Triple.Safe.exists_extends_of_pairwise` (Claim 80).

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
private theorem realizable_of_assurances (ht : t.Safe) {B : PartialOracle}
    {Q Qh : Finset (List Bool)}
    {S : Set (List Bool)} {N : ℕ} (τ : List Bool → PartialOracle)
    (hmem : ∀ q ∈ Q, τ q ∈ assurances t q) (hval : ∀ q ∈ Q, τ q q = B q)
    (hB : ↑Q ⊆ B.dom) (hN : ∀ q ∈ Q, (τ q).dom.ncard ≤ N)
    (hbig : Q.card * N < 2 ^ solutionLength (domLength t.oracle).toNat)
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

/-- A word of `dom A_i` has `|q| / 2 + 1 ≤ N` if `s_{m+i+1} ≤ N`. -/
private theorem half_add_one_le (hm : t.oracle.dom = {v | v.length ≤ stage m}) {i N : ℕ}
    (hN : stage (m + i + 1) ≤ N) {q : List Bool} (hq : q ∈ (approx t m r i).dom) :
    q.length / 2 + 1 ≤ N := by
  rw [dom_approx hm] at hq
  have h2 : 2 ≤ stage (m + i + 1) := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2
  simp only [Set.mem_ofPred_eq] at hq
  omega

/-- An assurance of a word of `dom A_i` is defined on at most `N` words, inside `dom A_i`, if
`s_{m+i+1} ≤ N`. -/
private theorem assurance_bounds (ht : t.Valid) (hm : t.oracle.dom = {v | v.length ≤ stage m})
    {i N : ℕ} (hN : stage (m + i + 1) ≤ N) {q : List Bool} (hq : q ∈ (approx t m r i).dom)
    {τ : PartialOracle} (hτ : τ ∈ assurances t q) :
    τ.dom.Finite ∧ τ.dom.ncard ≤ N ∧ τ.dom ⊆ (approx t m r i).dom := by
  have hsub := ht.dom_subset_of_mem_assurances hτ
  have hNq := half_add_one_le hm hN hq
  rw [dom_approx hm] at hq ⊢
  exact ⟨(List.finite_length_le Bool q.length).subset hsub,
    (ht.ncard_dom_le_of_mem_assurances hτ).trans hNq,
    fun v hv => show v.length < _ from (hsub hv).trans_lt hq⟩

open Classical in
/-- **Claims 75 and 76** [EgidyGlasserPleyer2026]: assume Claim 71 for `A_i`, with
`r_i = 90 N² r_{i+1}`. A word `q ∈ dom A_{i+1}` without an assurance agreeing with `A_{i+1}` has
`44 N r_{i+1}` assurances that answer `q` as `A_{i+1}`, agree with `A_{i+1}` on a given set `W` of
at most `N r_{i+1}` words, and of which at most one disagrees with `A_{i+1}` at each word. -/
private theorem exists_assurances_eqOn (ht : t.Safe) (hm : t.oracle.dom = {v | v.length ≤ stage m})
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
private theorem exists_pairwise_assurances (ht : t.Safe)
    (hm : t.oracle.dom = {v | v.length ≤ stage m})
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
  have hfam (q : Qh) := exists_assurances_eqOn ht hm IH hr hpos (hQh q q.property).1
    (hQh q q.property).2.1 (hQh q q.property).2.2 hW
  choose V hVc hVmem hVbad hVW using hfam
  obtain ⟨f, hfV, hfpair⟩ := exists_pairwise_eqOn V hVc hpos (by simpa using hQhc)
    (fun q τ hτ => hbd q q.property τ (hVmem q τ hτ).1) hVbad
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
private theorem realizable_succ (ht : t.Safe) (hm : t.oracle.dom = {v | v.length ≤ stage m})
    {i N : ℕ}
    (IH : ∀ Q : Finset (List Bool), ↑Q ⊆ (approx t m r i).dom → Q.card ≤ r i →
      Realizable t (approx t m r i) ↑Q) (hr : r i = 90 * N ^ 2 * r (i + 1))
    (hN : stage (m + i + 2) ≤ N) (hr1 : 1 ≤ r (i + 1))
    (hbig : r (i + 1) * N < 2 ^ solutionLength (domLength t.oracle).toNat) {Q : Finset (List Bool)}
    (hQ : ↑Q ⊆ (approx t m r (i + 1)).dom) (hQc : Q.card ≤ r (i + 1)) :
    Realizable t (approx t m r (i + 1)) ↑Q := by
  set B' := approx t m r (i + 1)
  have hN' : stage (m + (i + 1) + 1) ≤ N := by rwa [show m + (i + 1) + 1 = m + i + 2 by omega]
  have hbd (q) (hq : q ∈ Q) (τ) (hτ : τ ∈ assurances t q) :=
    assurance_bounds (r := r) ht.toValid hm hN' (hQ hq) hτ
  have hpos : 0 < N * r (i + 1) := Nat.mul_pos ((Nat.two_pow_pos _).trans_le hN) hr1
  have hNq (q) (hq : q ∈ Q) : q.length / 2 + 1 ≤ N := half_add_one_le hm hN' (hQ hq)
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

/-! ### Claim 71 -/

/-- **The base case of Claim 71** [EgidyGlasserPleyer2026]: every set `Q ⊆ dom A_0` with
`|Q| N < 2 ^ l(‖w‖)` has a valid extension agreeing with `A_0` on `Q`. The source extends `w` by
one stage directly; here every `q ∈ Q` gets an assurance agreeing with `A_0` (Claim 72, Cases 1
and 2), and Claim 80 realizes them. -/
private theorem realizable_zero (ht : t.Safe) (hm : t.oracle.dom = {v | v.length ≤ stage m}) {N : ℕ}
    (hN : stage (m + 1) ≤ N) {Q : Finset (List Bool)} (hQ : ↑Q ⊆ (approx t m r 0).dom)
    (hbig : Q.card * N < 2 ^ solutionLength (domLength t.oracle).toNat) :
    Realizable t (approx t m r 0) ↑Q := by
  have heach (q : List Bool) : ∃ τ : PartialOracle, q ∈ (approx t m r 0).dom →
      τ ∈ assurances t q ∧ ∀ v ∈ τ.dom, τ v = approx t m r 0 v := by
    by_cases hq : q ∈ (approx t m r 0).dom
    swap
    · exact ⟨fun _ => none, fun h => absurd h hq⟩
    by_cases hqw : q ∈ t.oracle.dom
    · obtain ⟨τ, hτ⟩ := ht.assurances_nonempty hqw
      exact ⟨τ, fun _ => ⟨hτ, fun v hv => by
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv
        rw [hb, (extends_of_mem_assurances hτ hqw).trans (oracle_extends_approx 0) hb]⟩⟩
    have hlen : stage m < q.length ∧ q.length < stage (m + 1) := by
      rw [hm] at hqw
      rw [dom_approx hm] at hq
      simp only [Set.mem_ofPred_eq, not_le] at hqw hq
      exact ⟨hqw, hq⟩
    have hR : q ∉ requiredCodewords t.rho := by
      rintro ⟨j, u, -, rfl, -⟩
      have := eq_stage_of_mem_stages (length_code_mem_stages j u) hlen.1 hlen.2.le
      omega
    obtain ⟨τ, hτ, hdom, hτq⟩ := ht.exists_mem_assurances_eq_false hqw hR
    refine ⟨τ, fun _ => ⟨hτ, fun v hv => ?_⟩⟩
    obtain rfl : v = q := by rw [hdom] at hv; exact hv
    rw [hτq, approx_zero_of_notMem hqw hlen.2]
  choose τ hτ using heach
  have hN' : stage (m + 0 + 1) ≤ N := hN
  refine realizable_of_assurances ht (Qh := ∅) (S := (approx t m r 0).dom) (N := N) τ
    (fun q hq => (hτ q (hQ hq)).1) (fun q hq => (hτ q (hQ hq)).2 q
      (ht.toValid.mem_dom_of_mem_assurances (hτ q (hQ hq)).1)) hQ
    (fun q hq => (assurance_bounds ht.toValid hm hN' (hQ hq) (hτ q (hQ hq)).1).2.1) hbig
    (fun q hq v _ hv => (hτ q (hQ hq)).2 v hv)
    (fun q hq _ => (assurance_bounds ht.toValid hm hN' (hQ hq) (hτ q (hQ hq)).1).2.2) (by simp)

/-- **Claim 71** [EgidyGlasserPleyer2026]: let `(w, ϱ, Δ)` be safe with `dom w = Σ≤s_m`, and let
the thresholds satisfy `r_i = 90 N² r_{i+1}` and `r_i ≥ 1` for `i ≤ n`, with `s_{m+n+1} ≤ N` and
`r_0 N < 2 ^ l(‖w‖)`. Then for `i ≤ n`, every set of at most `r_i` words of `dom A_i` has a valid
extension of `(w, ϱ, Δ)` agreeing with `A_i` on it. -/
theorem realizable_approx (ht : t.Safe) (hm : t.oracle.dom = {v | v.length ≤ stage m})
    {n N : ℕ} (hN : stage (m + n + 1) ≤ N) (hr : ∀ i < n, r i = 90 * N ^ 2 * r (i + 1))
    (hr1 : ∀ i ≤ n, 1 ≤ r i) (hbig : r 0 * N < 2 ^ solutionLength (domLength t.oracle).toNat) :
    ∀ i ≤ n, ∀ Q : Finset (List Bool), ↑Q ⊆ (approx t m r i).dom → Q.card ≤ r i →
      Realizable t (approx t m r i) ↑Q := by
  have hN1 : 1 ≤ N := (Nat.two_pow_pos _).trans_le hN
  have hmono : ∀ i ≤ n, r i ≤ r 0 := fun i hi => by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      refine le_trans ?_ (ih (by omega))
      rw [hr i (by omega)]
      exact Nat.le_mul_of_pos_left _ (by positivity)
  intro i hi
  induction i with
  | zero =>
    exact fun Q hQ hQc => realizable_zero ht hm
      ((stage_strictMono.monotone (by omega)).trans hN) hQ
      ((Nat.mul_le_mul_right N hQc).trans_lt hbig)
  | succ i ih =>
    exact fun Q hQ hQc => realizable_succ ht hm (ih (by omega)) (hr i (by omega))
      ((stage_strictMono.monotone (by omega)).trans hN) (hr1 _ hi)
      ((Nat.mul_le_mul_right N (hmono _ hi)).trans_lt hbig) hQ hQc

/-! ### Claim 70 and Lemma 64 -/

/-- **Claim 70** [EgidyGlasserPleyer2026]: an oracle `w'` that agrees with `A` on the requests of
`F_j^A(0^d)`, all in `dom A`, defeats `F_j` at `d` (condition V5) if `A` answers the output of
`F_j^A(0^d)` *no*: the run of `F_j` on `0^d` against `w'` is the run against `A`. -/
theorem diagonalizes_of_eqOn {A w' : PartialOracle} {j d : ℕ}
    (hQ : ∀ q ∈ queriesWith (languageOracle A.toSet) (transducer j (List.replicate d false)),
      q.2 ∈ A.dom)
    (heq : ∀ q ∈ queriesWith (languageOracle A.toSet) (transducer j (List.replicate d false)),
      w' q.2 = A q.2)
    (hA : A (interpret (m := Id) (languageOracle A.toSet) (transducer j (List.replicate d false)))
      = some false) : Diagonalizes w' j d := by
  have h := interpret_congr_of_eqOn _ heq
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [h.2] at hq
    rw [mem_dom, heq q hq]
    exact hQ q hq
  · rw [h.1, heq _ (mem_queriesWith_transducer _ _ _), hA]

/-! ### The base condition (9) -/

/-- `(X + 1)² ≤ 2 ^ X + 1` for `X ≥ 6`. -/
private theorem sq_add_one_le_two_pow {X : ℕ} (hX : 6 ≤ X) : (X + 1) ^ 2 ≤ 2 ^ X + 1 := by
  induction X, hX using Nat.le_induction with
  | base => norm_num
  | succ X hX ih =>
    rw [show 2 ^ (X + 1) = 2 * 2 ^ X by ring]
    nlinarith [ih]

/-- `l(s_m + 1) ≥ (2 ^ m + 1)²` once `2 ^ m ≥ 6`. -/
private theorem sq_le_solutionLength {m : ℕ} (hm : 6 ≤ 2 ^ m) :
    (2 ^ m + 1) ^ 2 ≤ solutionLength (stage m + 1) := by
  have hclog : 2 ^ m + 1 ≤ Nat.clog 2 (stage m + 1) :=
    (Nat.lt_clog_iff_pow_lt one_lt_two).2 (Nat.lt_succ_self _)
  exact le_min (sq_add_one_le_two_pow hm) (Nat.pow_le_pow_left hclog 2)

/-- **The base condition (9)** [EgidyGlasserPleyer2026], with the thresholds of this proof: for
fixed `n` and `N = s_{m+n+1}`, `(90 N²)^n N · N < 2 ^ l(s_m + 1)` for all large `m`, since `N` is a
polynomial in `s_m` while `l(s_m + 1) ≥ (log₂ s_m)²`. -/
theorem exists_forall_lt_two_pow (n : ℕ) : ∃ m₀, ∀ m ≥ m₀,
    (90 * stage (m + n + 1) ^ 2) ^ n * stage (m + n + 1) * stage (m + n + 1) <
      2 ^ solutionLength (stage m + 1) := by
  set c := (2 * n + 2) * 2 ^ (n + 1) with hc
  refine ⟨7 * n + c + 6, fun m hm => ?_⟩
  set X := 2 ^ m
  have hX : 7 * n + c + 6 ≤ X := hm.trans Nat.lt_two_pow_self.le
  have hE : stage (m + n + 1) = 2 ^ (X * 2 ^ (n + 1)) := by
    rw [stage, show m + n + 1 = m + (n + 1) by omega, pow_add]
  calc (90 * stage (m + n + 1) ^ 2) ^ n * stage (m + n + 1) * stage (m + n + 1)
      ≤ (2 ^ 7 * stage (m + n + 1) ^ 2) ^ n * stage (m + n + 1) * stage (m + n + 1) := by
        gcongr; norm_num
    _ = 2 ^ (7 * n + X * c) := by rw [hE, hc, pow_add (2 : ℕ) (7 * n), pow_mul 2 7 n]; ring
    _ < 2 ^ ((X + 1) ^ 2) := Nat.pow_lt_pow_right one_lt_two (by nlinarith)
    _ ≤ 2 ^ solutionLength (stage m + 1) :=
        Nat.pow_le_pow_right two_pos (sq_le_solutionLength (by omega))

/-- Lemma 64 for a safe triple with `‖w‖ = s_m + 1` large enough for the base condition (9). -/
private theorem exists_safe_update_delta_of_dom {t : Triple} (ht : t.Safe) {j : ℕ} (hj : 1 ≤ j)
    (hjΔ : ¬(t.delta j).Dom) {m : ℕ} (hm : t.oracle.dom = {v | v.length ≤ stage m})
    (hbig : (90 * stage (m + (Nat.clog 2 j + 1) + 1) ^ 2) ^ (Nat.clog 2 j + 1) *
      stage (m + (Nat.clog 2 j + 1) + 1) * stage (m + (Nat.clog 2 j + 1) + 1) <
        2 ^ solutionLength (stage m + 1)) :
    ∃ w' : PartialOracle, t.oracle.Extends w' ∧
      ({ oracle := w', rho := t.rho,
         delta := Function.update t.delta j (Part.some (stage m + 1)) } : Triple).Safe := by
  set n := Nat.clog 2 j + 1
  set N := stage (m + n + 1)
  set r : ℕ → ℕ := fun i => (90 * N ^ 2) ^ (n - i) * N
  set A := approx t m r n
  set prog := transducer j (List.replicate (stage m + 1) false)
  have hN1 : 0 < N := Nat.two_pow_pos _
  have hlen (q) (hq : q ∈ queriesWith (languageOracle A.toSet) prog) : q.2.length < N :=
    (length_le_of_mem_queriesWith_transducer hj _ _ q hq).trans_lt (by
      simpa [N, n, show m + (Nat.clog 2 j + 1) + 1 = m + Nat.clog 2 j + 2 by omega] using
        timeBound_lt_stage j m)
  have hdomA : A.dom = {u | u.length < N} := dom_approx hm n
  set Q := ((queriesWith (languageOracle A.toSet) prog).map Prod.snd).toFinset
  have hQ : ↑Q ⊆ A.dom := fun v hv => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
    rw [hdomA]; exact hlen q hq
  have hQc : Q.card ≤ r n := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    refine (length_queriesWith_transducer_le _ _ _).trans ?_
    change _ ≤ (90 * N ^ 2) ^ (n - n) * N
    rw [Nat.sub_self, pow_zero, one_mul, List.length_replicate]
    exact (timeBound_lt_stage j m).le.trans (le_of_eq (congrArg stage (by omega)))
  obtain ⟨w', hv, hle, heq⟩ := realizable_approx ht hm (n := n) (N := N) le_rfl
    (fun i hi => by
      rw [show n - i = n - (i + 1) + 1 by omega, pow_succ]
      ring)
    (fun i _ => Nat.succ_le_of_lt (show 0 < (90 * N ^ 2) ^ (n - i) * N by positivity))
    (by rw [domLength_eq hm, ENat.toNat_natCast]; simpa [r] using hbig) n le_rfl Q hQ hQc
  have hz : (interpret (m := Id) (languageOracle A.toSet) prog).length = stage m + 1 :=
    (length_interpret_transducer _ j _).trans List.length_replicate
  have hzw : interpret (m := Id) (languageOracle A.toSet) prog ∉ t.oracle.dom := by
    intro h
    rw [hm] at h
    have : _ ≤ stage m := h
    omega
  have hdiag := diagonalizes_of_eqOn (w' := w') (A := A) (fun q hq => hQ (List.mem_toFinset.2
    (List.mem_map_of_mem hq))) (fun q hq => heq (List.mem_toFinset.2 (List.mem_map_of_mem hq)))
    ((extends_approx (Nat.zero_le n)) (approx_zero_of_notMem hzw (by
      rw [hz]; exact stage_add_one_lt_stage_succ m)))
  refine ⟨w', extends_of_le hle, (ht.of_le hv hle).withDelta (hv.withDelta ?_ ?_) ?_⟩
  · intro i d hd
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, Part.mem_some_iff] at hd
      exact ⟨hj, hd ▸ ⟨m, rfl⟩⟩
    · rw [Function.update_of_ne hij] at hd
      exact hv.delta_mem hd
  · intro i d hd
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, Part.mem_some_iff] at hd
      exact hd ▸ hdiag
    · rw [Function.update_of_ne hij] at hd
      exact hv.diagonalizes hd
  · intro i d hd
    have : i ≠ j := fun h => hjΔ (Part.dom_iff_mem.2 ⟨d, h ▸ hd⟩)
    rwa [Function.update_of_ne this]

end Cslib.Complexity.EgidyGlasserPleyer.Lemma64

namespace Cslib.Complexity.EgidyGlasserPleyer.Triple

/-- **Lemma 64** [EgidyGlasserPleyer2026]: let `(w, ϱ, Δ)` be safe and let `j ∉ dom Δ`, `j ≥ 1`.
There are `w' ⊒ w` and `d` such that `(w', ϱ, Δ ∪ {j ↦ d})` is safe. Validity of the new triple
makes `d` a search length and the run of `F_j^{w'}` on `0^d` definite with its output answered
*no*. -/
theorem Safe.exists_safe_update_delta {t : Triple} (ht : t.Safe) {j : ℕ} (hj : 1 ≤ j)
    (hjΔ : ¬(t.delta j).Dom) : ∃ (w' : PartialOracle) (d : ℕ), t.oracle.Extends w' ∧
      ({ oracle := w', rho := t.rho, delta := Function.update t.delta j (Part.some d) } :
        Triple).Safe := by
  obtain ⟨m₀, hm₀⟩ := Lemma64.exists_forall_lt_two_pow (Nat.clog 2 j + 1)
  obtain ⟨k, hk⟩ := ht.dom_eq
  obtain ⟨w₁, hv₁, hle₁, hdom₁⟩ := ht.exists_le_dom_eq hk (le_max_right m₀ k)
  obtain ⟨w', hext, hsafe⟩ := Lemma64.exists_safe_update_delta_of_dom (ht.of_le hv₁ hle₁) hj
    hjΔ hdom₁ (hm₀ _ (le_max_left m₀ k))
  exact ⟨w', _, (extends_of_le hle₁).trans hext, hsafe⟩

end Cslib.Complexity.EgidyGlasserPleyer.Triple
