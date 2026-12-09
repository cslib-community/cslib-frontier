/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Lemma64.Realization
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The approximations `A_i` in the proof of Lemma 64

The proof of Lemma 64 of Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026] fixes a safe triple
`(w, ϱ, Δ)` with `dom w = Σ≤s_m` and builds oracles `A_0 ⊑ A_1 ⊑ …` with `dom A_i = Σ<s_{m+i+1}`
(Definition 67). They need not be valid; what matters is that every small set `Q ⊆ dom A_i` has a
*`Q`-valid* extension of `(w, ϱ, Δ)`, one that agrees with `A_i` on `Q` (Definition 69, Claim 71).
This module defines the `A_i` and proves the claims about a single word that the induction step of
Claim 71 needs: Claims 72 to 75.

## The definition

`A_0` is `w`, answering *no* on the new words. `A_{i+1}` answers a word `u ∉ dom A_i` of length
less than `s_{m+i+2}` as follows (`approxBit`), with threshold `r = r_i`.

* A1, `u ∈ R_ϱ`: (a) if some assurance `τ ∈ D^w_ϱ(u)` agrees with `A_i`, by `τ(u)`, preferring
  *no*; (b, c) otherwise *yes* exactly when some `W ⊆ dom A_i` with `2 |W| ≤ r` forces it: every
  valid extension agreeing with `A_i` on `W` does not answer *no* at `u`.
* A2, `u ∉ R_ϱ`: *no*.

The source's choices of quasi-lexicographically minimal objects are replaced by choice and by the
existence statements above.

## Deviations from the source

* **Thresholds.** The source's rule A1b, defining `A_{i+1}`, uses sets of size `r_{i+1}(d) / 2`,
  while Claim 74 applies it with sets `W ⊆ dom A_i` of size `r_i(d) / 2`, as the induction needs.
  Here the threshold of the step from `A_i` to `A_{i+1}` is `r_i`.
* **Undefined answers.** The source's A1b asks that every `W`-valid extension answer *yes* at `u`,
  and Claim 74 concludes from the failure of such a condition that some `W`-valid extension answers
  *no*; but it may leave `u` undefined. Here "forces *yes*" means "does not answer *no*", and
  Claim 73 extends the `(L ∪ R)`-valid extension until it is defined at `u` (safety allows this).
* **Words from earlier steps.** The source's set `Q̂` of words defined by A1b or A1c may contain
  words of `dom A_i`, for which A1b at step `i + 1` says nothing. Here `Q̂` is the set of words of
  `Q` without an assurance agreeing with `A_{i+1}` (so Claim 72 holds by definition), and Claim 74
  is proved for words of `dom A_i` from the induction hypothesis of Claim 71 directly.

## Main definitions

* `Cslib.Complexity.EgidyGlasserPleyer.Lemma64.approxBit`: rules A1 and A2.
* `Cslib.Complexity.EgidyGlasserPleyer.Lemma64.approx`: `A_i` (Definition 67).
* `Cslib.Complexity.EgidyGlasserPleyer.Lemma64.Realizable`: a `Q`-valid extension exists
  (Definition 69).

## Main results

* `Lemma64.dom_approx`, `Lemma64.extends_approx`, `Lemma64.oracle_extends_approx`,
  `Lemma64.approx_zero_of_notMem`: the domains of the `A_i`, which extend each other and `w`.
* `Lemma64.hard_cases`: Claim 72, in contrapositive form.
* `Lemma64.exists_eq_approxBit`, `Lemma64.realizable_insert`: Claims 73 and 74.
* `Lemma64.exists_assurances_card_eq`: Claim 75.

## References

* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer.Lemma64

open PartialOracle Triple

/-! ### Definition 67 -/

open Classical in
/-- The answer of `A_{i+1}` at a word `u ∉ dom A_i` [EgidyGlasserPleyer2026, Definition 67, rules
A1 and A2], for `B = A_i` and the threshold `r = r_i`. -/
noncomputable def approxBit (t : Triple) (r : ℕ) (B : PartialOracle) (u : List Bool) : Bool :=
  if u ∈ requiredCodewords t.rho then
    if ∃ τ ∈ assurances t u, Set.EqOn τ B (τ.dom ∩ B.dom) then
      !decide (∃ τ ∈ assurances t u, Set.EqOn τ B (τ.dom ∩ B.dom) ∧ τ u = some false)
    else decide (∃ W : Finset (List Bool), ↑W ⊆ B.dom ∧ 2 * W.card ≤ r ∧
      ∀ w' : PartialOracle, ({ t with oracle := w' }).Valid → t ≤ { t with oracle := w' } →
        Set.EqOn w' B ↑W → w' u ≠ some false)
  else false

open Classical in
/-- The oracle `A_i` of [EgidyGlasserPleyer2026, Definition 67] for a triple `(w, ϱ, Δ)` with
`dom w = Σ≤s_m` and thresholds `r`: `A_0` answers `w` on `dom w` and *no* on the other words of
`Σ<s_{m+1}`; `A_{i+1}` extends `A_i` to `Σ<s_{m+i+2}` by `approxBit t (r i) A_i`. -/
noncomputable def approx (t : Triple) (m : ℕ) (r : ℕ → ℕ) : ℕ → PartialOracle
  | 0 => fun u => if u ∈ t.oracle.dom then t.oracle u
      else if u.length < stage (m + 1) then some false else none
  | i + 1 => fun u => if u ∈ (approx t m r i).dom then approx t m r i u
      else if u.length < stage (m + i + 2) then some (approxBit t (r i) (approx t m r i) u)
      else none

/-- A `Q`-valid extension of `(w, ϱ, Δ)` exists [EgidyGlasserPleyer2026, Definition 69]: a valid
extension `(w', ϱ, Δ)` that agrees with `B` on `Q`. -/
@[expose] def Realizable (t : Triple) (B : PartialOracle) (Q : Set (List Bool)) : Prop :=
  ∃ w' : PartialOracle, ({ t with oracle := w' }).Valid ∧ t ≤ { t with oracle := w' } ∧
    Set.EqOn w' B Q

variable {t : Triple} {m : ℕ} {r : ℕ → ℕ}

open Classical in
private theorem approx_zero_apply (u : List Bool) : approx t m r 0 u =
    if u ∈ t.oracle.dom then t.oracle u
    else if u.length < stage (m + 1) then some false else none := rfl

open Classical in
private theorem approx_succ_apply (i : ℕ) (u : List Bool) : approx t m r (i + 1) u =
    if u ∈ (approx t m r i).dom then approx t m r i u
    else if u.length < stage (m + i + 2) then some (approxBit t (r i) (approx t m r i) u)
    else none := rfl

theorem dom_approx (hm : t.oracle.dom = {v | v.length ≤ stage m}) (i : ℕ) :
    (approx t m r i).dom = {u | u.length < stage (m + i + 1)} := by
  induction i with
  | zero =>
    ext u
    rw [mem_dom, approx_zero_apply]
    by_cases hu : u ∈ t.oracle.dom
    · rw [ite_eq_left hu]
      refine iff_of_true hu ?_
      rw [hm] at hu
      exact hu.trans_lt (stage_strictMono (Nat.lt_succ_self m))
    · rw [ite_eq_right hu]
      split_ifs with h <;> simp [h]
  | succ i ih =>
    ext u
    rw [mem_dom, approx_succ_apply, show m + (i + 1) + 1 = m + i + 2 by omega]
    by_cases hu : u ∈ (approx t m r i).dom
    · rw [ite_eq_left hu]
      refine iff_of_true hu ?_
      rw [ih] at hu
      exact hu.trans (stage_strictMono (Nat.lt_succ_self _))
    · rw [ite_eq_right hu]
      split_ifs with h <;> simp [h]

/-- `A_{i+1}` extends `A_i`. -/
theorem extends_approx_succ (i : ℕ) : (approx t m r i).Extends (approx t m r (i + 1)) :=
  fun u b hu => by
    rw [approx_succ_apply, ite_eq_left (by simp [hu] : u ∈ (approx t m r i).dom), hu]

theorem extends_approx {i i' : ℕ} (h : i ≤ i') :
    (approx t m r i).Extends (approx t m r i') := by
  induction i', h using Nat.le_induction with
  | base => exact .refl _
  | succ i' _ ih => exact ih.trans (extends_approx_succ i')

/-- Every `A_i` extends `w`. -/
theorem oracle_extends_approx (i : ℕ) : t.oracle.Extends (approx t m r i) :=
  Extends.trans (fun u b hu => by
    rw [approx_zero_apply, ite_eq_left (by simp [hu] : u ∈ t.oracle.dom), hu])
    (extends_approx (Nat.zero_le i))

/-- `A_0` answers *no* on the words of `Σ<s_{m+1}` outside `dom w`. -/
theorem approx_zero_of_notMem {u : List Bool} (hu : u ∉ t.oracle.dom)
    (hlen : u.length < stage (m + 1)) : approx t m r 0 u = some false := by
  rw [approx_zero_apply, ite_eq_right hu, ite_eq_left hlen]

/-- `A_{i+1}` at a new word is given by `approxBit`. -/
private theorem approx_succ_of_notMem {i : ℕ} {u : List Bool} (hu : u ∉ (approx t m r i).dom)
    (hlen : u.length < stage (m + i + 2)) :
    approx t m r (i + 1) u = some (approxBit t (r i) (approx t m r i) u) := by
  rw [approx_succ_apply, ite_eq_right hu, ite_eq_left hlen]

/-- Agreement with `B` on a subset of `dom B` survives extension of the oracle. -/
private theorem eqOn_of_extends {w' w'' B : PartialOracle} {S : Set (List Bool)}
    (h : Set.EqOn w' B S)
    (hS : S ⊆ B.dom) (hext : w'.Extends w'') : Set.EqOn w'' B S := fun v hv => by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hS hv)
  rw [hb, hext ((h hv).trans hb)]

/-- `Q`-validity for `A_i` on `Q ⊆ dom A_i` is `Q`-validity for every extension of `A_i`. -/
private theorem Realizable.of_extends {B B' : PartialOracle} {Q : Set (List Bool)}
    (h : Realizable t B Q)
    (hQ : Q ⊆ B.dom) (hext : B.Extends B') : Realizable t B' Q := by
  obtain ⟨w', hv, hle, heq⟩ := h
  exact ⟨w', hv, hle, fun v hv => (heq hv).trans (extends_iff_eqOn.mp hext (hQ hv)).symm⟩

/-! ### Claims 72 to 74 -/

/-- Rule A1a [EgidyGlasserPleyer2026, Definition 67]: when an assurance of `u ∈ R_ϱ` agrees with
`B`, one of them answers `u` as `approxBit` does. -/
private theorem exists_eqOn_approxBit (ht : t.Valid) {s : ℕ} {B : PartialOracle} {u : List Bool}
    (hR : u ∈ requiredCodewords t.rho)
    (h : ∃ τ ∈ assurances t u, Set.EqOn τ B (τ.dom ∩ B.dom)) :
    ∃ τ ∈ assurances t u, Set.EqOn τ B (τ.dom ∩ B.dom) ∧ τ u = some (approxBit t s B u) := by
  classical
  rw [approxBit, ite_eq_left hR, ite_eq_left h]
  by_cases h0 : ∃ τ ∈ assurances t u, Set.EqOn τ B (τ.dom ∩ B.dom) ∧ τ u = some false
  · obtain ⟨τ, hτ, heq, hτu⟩ := id h0
    refine ⟨τ, hτ, heq, ?_⟩
    rw [hτu, decide_eq_true h0]
    rfl
  · obtain ⟨τ, hτ, heq⟩ := h
    refine ⟨τ, hτ, heq, ?_⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ht.mem_dom_of_mem_assurances hτ)
    cases b
    · exact absurd ⟨τ, hτ, heq, hb⟩ h0
    · rw [hb, decide_eq_false h0]
      rfl

/-- **Claim 72, contrapositive** [EgidyGlasserPleyer2026]: a word of `dom A_{i+1} \ dom A_i` with
no assurance agreeing with `A_{i+1}` is a required codeword of length `s_{m+i+1}`, defined by rule
A1b or A1c. The other rules give an agreeing assurance: A2 by
`Triple.Safe.exists_mem_assurances_eq_false`, and A1a because the chosen assurance agrees with
`A_i` on the words shorter than `s_{m+i+1}`. -/
theorem hard_cases (ht : t.Safe) (hm : t.oracle.dom = {v | v.length ≤ stage m}) {i : ℕ}
    {q : List Bool} (hq : q ∈ (approx t m r (i + 1)).dom) (hqB : q ∉ (approx t m r i).dom)
    (hhard : ¬∃ τ ∈ assurances t q,
      Set.EqOn τ (approx t m r (i + 1)) (τ.dom ∩ (approx t m r (i + 1)).dom)) :
    q ∈ requiredCodewords t.rho ∧ q.length = stage (m + i + 1) ∧
      ¬∃ τ ∈ assurances t q, Set.EqOn τ (approx t m r i) (τ.dom ∩ (approx t m r i).dom) := by
  have hge : stage (m + i + 1) ≤ q.length := by
    rw [dom_approx hm] at hqB; simpa using hqB
  have hlt : q.length < stage (m + i + 2) := by
    rw [dom_approx hm] at hq; simpa [show m + (i + 1) + 1 = m + i + 2 by omega] using hq
  have hval := approx_succ_of_notMem hqB hlt
  by_cases hR : q ∈ requiredCodewords t.rho
  swap
  · exfalso
    have hqw : q ∉ t.oracle.dom := fun h => hqB ((oracle_extends_approx i).dom_subset h)
    obtain ⟨τ, hτ, hdom, hτq⟩ := ht.exists_mem_assurances_eq_false hqw hR
    refine hhard ⟨τ, hτ, fun v hv => ?_⟩
    obtain rfl : v = q := by simpa [hdom] using hv.1
    rw [hτq, hval, approxBit, ite_eq_right hR]
  have hlen : q.length = stage (m + i + 1) := by
    obtain ⟨j, u, -, rfl, -⟩ := hR
    obtain ⟨n, hn⟩ := length_code_mem_stages j u
    rw [← hn] at hge hlt ⊢
    have := stage_strictMono.le_iff_le.1 hge
    have := stage_strictMono.lt_iff_lt.1 hlt
    rw [show n = m + i + 1 by omega]
  refine ⟨hR, hlen, fun h => hhard ?_⟩
  obtain ⟨τ, hτ, heq, hτq⟩ := exists_eqOn_approxBit (s := r i) ht.toValid hR h
  refine ⟨τ, hτ, fun v hv => ?_⟩
  by_cases hvq : v = q
  · subst hvq
    rw [hτq, hval]
  · have hvB : v ∈ (approx t m r i).dom := by
      rw [dom_approx hm, Set.mem_ofPred_eq, ← hlen]
      exact ht.toValid.length_lt_of_mem_assurances hτ hv.1 hvq
    exact (heq ⟨hv.1, hvB⟩).trans (extends_iff_eqOn.mp (extends_approx_succ i) hvB).symm

/-- **Claims 73 and 74, for rules A1b and A1c** [EgidyGlasserPleyer2026]: if every set of at most
`s` words of `dom B` has a valid extension agreeing with `B` on it, then for every `W ⊆ dom B` with
`2 |W| ≤ s` some valid extension agrees with `B` on `W` and answers `q` as rules A1b and A1c do. -/
theorem exists_eq_approxBit (ht : t.Safe) {s : ℕ} {B : PartialOracle} {q : List Bool}
    (hR : q ∈ requiredCodewords t.rho)
    (hno : ¬∃ τ ∈ assurances t q, Set.EqOn τ B (τ.dom ∩ B.dom))
    (IH : ∀ Q : Finset (List Bool), ↑Q ⊆ B.dom → Q.card ≤ s → Realizable t B ↑Q)
    {W : Finset (List Bool)} (hW : ↑W ⊆ B.dom) (hWc : 2 * W.card ≤ s) :
    ∃ w' : PartialOracle, ({ t with oracle := w' }).Valid ∧ t ≤ { t with oracle := w' } ∧
      Set.EqOn w' B ↑W ∧ w' q = some (approxBit t s B q) := by
  classical
  rw [approxBit, ite_eq_left hR, ite_eq_right hno]
  by_cases h0 : ∃ W0 : Finset (List Bool), ↑W0 ⊆ B.dom ∧ 2 * W0.card ≤ s ∧
      ∀ w' : PartialOracle, ({ t with oracle := w' }).Valid → t ≤ { t with oracle := w' } →
        Set.EqOn w' B ↑W0 → w' q ≠ some false
  · rw [decide_eq_true h0]
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    obtain ⟨W0, hW0, hW0c, hforce⟩ := h0
    have hsub : ↑(W0 ∪ W) ⊆ B.dom := by
      rw [Finset.coe_union]; exact Set.union_subset hW0 hW
    obtain ⟨w1, hv1, hle1, heq1⟩ := IH (W0 ∪ W) hsub ((Finset.card_union_le _ _).trans (by omega))
    obtain ⟨w2, hv2, hle2, hext, hq2⟩ := ht.exists_extends_mem_dom hv1 hle1 q
    have heq2 := eqOn_of_extends heq1 hsub hext
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hq2
    cases b
    · exact hforce w2 hv2 hle2 (heq2.mono (by simp)) hb
    · exact hcon w2 hv2 hle2 (heq2.mono (by simp)) hb
  · rw [decide_eq_false h0]
    simp only [not_exists, not_and, not_forall, not_not] at h0
    obtain ⟨w', hv, hle, heq, hq⟩ := h0 W hW hWc
    exact ⟨w', hv, hle, heq, hq⟩

/-- **Claim 74** [EgidyGlasserPleyer2026]: assume Claim 71 for `A_i` (the hypothesis `IH`). Let
`q ∈ dom A_{i+1}` have no assurance agreeing with `A_{i+1}`, and let `W` be a set of words shorter
than `q`, besides possibly `q`, with `2 |W \ {q}| ≤ r_i`. Then some valid extension agrees with
`A_{i+1}` on `W ∪ {q}`. -/
theorem realizable_insert (ht : t.Safe) (hm : t.oracle.dom = {v | v.length ≤ stage m}) {i : ℕ}
    (IH : ∀ Q : Finset (List Bool), ↑Q ⊆ (approx t m r i).dom → Q.card ≤ r i →
      Realizable t (approx t m r i) ↑Q) (hr : 2 ≤ r i) {q : List Bool}
    (hq : q ∈ (approx t m r (i + 1)).dom) (hhard : ¬∃ τ ∈ assurances t q,
      Set.EqOn τ (approx t m r (i + 1)) (τ.dom ∩ (approx t m r (i + 1)).dom))
    {W : Finset (List Bool)} (hW : ∀ v ∈ W, v ≠ q → v.length < q.length)
    (hWc : 2 * (W.erase q).card ≤ r i) : Realizable t (approx t m r (i + 1)) ↑(insert q W) := by
  classical
  have hins : insert q W = insert q (W.erase q) := by
    ext v; by_cases h : v = q <;> simp [h]
  by_cases hqB : q ∈ (approx t m r i).dom
  · have hsub : ↑(insert q W) ⊆ (approx t m r i).dom := fun v hv => by
      by_cases hvq : v = q
      · exact hvq ▸ hqB
      have hvW : v ∈ W := (Finset.mem_insert.1 hv).resolve_left hvq
      rw [dom_approx hm] at hqB ⊢
      exact (hW v hvW hvq).trans hqB
    refine (IH _ hsub ?_).of_extends hsub (extends_approx_succ i)
    rw [hins]
    exact (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨hR, hlen, hno⟩ := hard_cases ht hm hq hqB hhard
  have hW1 : ↑(W.erase q) ⊆ (approx t m r i).dom := fun v hv => by
    rw [Finset.mem_coe, Finset.mem_erase] at hv
    rw [dom_approx hm, Set.mem_ofPred_eq, ← hlen]
    exact hW v hv.2 hv.1
  obtain ⟨w', hv, hle, heq, hwq⟩ := exists_eq_approxBit ht hR hno IH hW1 hWc
  have hval := approx_succ_of_notMem (r := r) hqB (by
    rw [dom_approx hm] at hq; simpa [show m + (i + 1) + 1 = m + i + 2 by omega] using hq)
  refine ⟨w', hv, hle, fun v hv' => ?_⟩
  by_cases hvq : v = q
  · rw [hvq, hwq, hval]
  have hvW : v ∈ W.erase q := Finset.mem_erase.2 ⟨hvq, (Finset.mem_insert.1 hv').resolve_left hvq⟩
  exact (heq hvW).trans (extends_iff_eqOn.mp (extends_approx_succ i) (hW1 hvW)).symm

/-! ### Claim 75 -/

/-- One iteration of the proof of Claim 75 [EgidyGlasserPleyer2026]: given assurances `T` of a
word `q` without an assurance agreeing with `A_{i+1}`, few enough that `2 |T| N ≤ r_i`, some
assurance `τ ∉ T` of `q` answers `q` as `A_{i+1}` and agrees with `A_{i+1}` on the domains of the
members of `T`. It is an assurance for a valid extension that agrees with `A_{i+1}` on `q` and on
those domains (Claim 74). -/
private theorem exists_new_assurance (ht : t.Safe) (hm : t.oracle.dom = {v | v.length ≤ stage m})
    {i : ℕ} (IH : ∀ Q : Finset (List Bool), ↑Q ⊆ (approx t m r i).dom → Q.card ≤ r i →
      Realizable t (approx t m r i) ↑Q) (hr : 2 ≤ r i) {q : List Bool}
    (hq : q ∈ (approx t m r (i + 1)).dom) (hhard : ¬∃ τ ∈ assurances t q,
      Set.EqOn τ (approx t m r (i + 1)) (τ.dom ∩ (approx t m r (i + 1)).dom))
    {N : ℕ} (hN : q.length / 2 + 1 ≤ N) {T : Finset PartialOracle}
    (hT : ∀ τ ∈ T, τ ∈ assurances t q) (hc : 2 * T.card * N ≤ r i) :
    ∃ τ ∈ assurances t q, τ ∉ T ∧ τ q = approx t m r (i + 1) q ∧
      ∀ u ∈ τ.dom, (∃ τ' ∈ T, u ∈ τ'.dom) → τ u = approx t m r (i + 1) u := by
  classical
  set B' := approx t m r (i + 1)
  set S : Set (List Bool) := ⋃ τ ∈ T, τ.dom
  have hS : S.Finite := (List.finite_length_le Bool q.length).subset <|
    Set.iUnion₂_subset fun τ hτ => ht.toValid.dom_subset_of_mem_assurances (hT τ hτ)
  have hcard : 2 * (hS.toFinset.erase q).card ≤ r i := by
    refine le_trans ?_ hc
    rw [mul_assoc]
    refine Nat.mul_le_mul_left 2 ((Finset.card_erase_le).trans ?_)
    rw [← Set.ncard_eq_toFinset_card S hS]
    refine (Finset.set_ncard_biUnion_le T _).trans ?_
    refine (Finset.sum_le_sum fun τ hτ => ?_).trans_eq (Finset.sum_const_nat fun _ _ => rfl)
    exact (ht.toValid.ncard_dom_le_of_mem_assurances (hT τ hτ)).trans hN
  obtain ⟨w', hv, hle, heq⟩ := realizable_insert ht hm IH hr hq hhard
    (W := hS.toFinset) (fun v hv hvq => by
      obtain ⟨τ, hτ, hvτ⟩ := Set.mem_iUnion₂.1 (hS.mem_toFinset.1 hv)
      exact ht.toValid.length_lt_of_mem_assurances (hT τ hτ) hvτ hvq) hcard
  have hwq : w' q = B' q := heq (Finset.mem_insert_self _ _)
  have hqw : q ∈ w'.dom := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hq
    simp [hwq, hb]
  obtain ⟨τ, hτ'⟩ := hv.assurances_nonempty hqw
  have hτ := ht.toValid.assurances_subset_of_extends (extends_of_le hle) hv q hτ'
  have hτw : ∀ v ∈ τ.dom, τ v = w' v := fun v hv =>
    (extends_iff_eqOn.mp (extends_of_mem_assurances hτ' hqw) hv).symm
  have hagree : ∀ u ∈ τ.dom, (∃ τ' ∈ T, u ∈ τ'.dom) → τ u = B' u := fun u hu ⟨τ', hτ'T, hu'⟩ =>
    (hτw u hu).trans (heq (Finset.mem_insert_of_mem (hS.mem_toFinset.2
      (Set.mem_iUnion₂.2 ⟨τ', hτ'T, hu'⟩))))
  refine ⟨τ, hτ, fun hτT => hhard ⟨τ, hτ, fun u hu => hagree u hu.1 ⟨τ, hτT, hu.1⟩⟩,
    (hτw q (ht.toValid.mem_dom_of_mem_assurances hτ)).trans hwq, hagree⟩

open Classical in
/-- **Claim 75** [EgidyGlasserPleyer2026]: assume Claim 71 for `A_i`. A word `q ∈ dom A_{i+1}`
without an assurance agreeing with `A_{i+1}` has `c` assurances, for every `c` with
`2 c N ≤ r_i`, that answer `q` as `A_{i+1}` and of which, at every word `u`, at most one disagrees
with `A_{i+1}`. The source has `c = r_i / (2 p_j(d))`. -/
theorem exists_assurances_card_eq (ht : t.Safe) (hm : t.oracle.dom = {v | v.length ≤ stage m})
    {i : ℕ} (IH : ∀ Q : Finset (List Bool), ↑Q ⊆ (approx t m r i).dom → Q.card ≤ r i →
      Realizable t (approx t m r i) ↑Q) (hr : 2 ≤ r i) {q : List Bool}
    (hq : q ∈ (approx t m r (i + 1)).dom) (hhard : ¬∃ τ ∈ assurances t q,
      Set.EqOn τ (approx t m r (i + 1)) (τ.dom ∩ (approx t m r (i + 1)).dom))
    {N c : ℕ} (hN : q.length / 2 + 1 ≤ N) (hc : 2 * c * N ≤ r i) :
    ∃ T : Finset PartialOracle, T.card = c ∧
      (∀ τ ∈ T, τ ∈ assurances t q ∧ τ q = approx t m r (i + 1) q) ∧
      ∀ u, (T.filter fun τ => u ∈ τ.dom ∧ τ u ≠ approx t m r (i + 1) u).card ≤ 1 := by
  classical
  induction c with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ c ih =>
    obtain ⟨T, hcard, hT, hbad⟩ := ih (le_trans (by gcongr; omega) hc)
    obtain ⟨τ, hτ, hτT, hτq, hagree⟩ := exists_new_assurance ht hm IH hr hq hhard hN
      (fun τ hτ => (hT τ hτ).1) (le_trans (by rw [hcard]; gcongr; omega) hc)
    refine ⟨insert τ T, by rw [Finset.card_insert_of_notMem hτT, hcard],
      fun τ' hτ' => ?_, fun u => ?_⟩
    · rcases Finset.mem_insert.1 hτ' with rfl | hτ'
      exacts [⟨hτ, hτq⟩, hT τ' hτ']
    · rw [Finset.filter_insert]
      split_ifs with hu
      · have hempty : T.filter (fun τ => u ∈ τ.dom ∧ τ u ≠ approx t m r (i + 1) u) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun τ' hτ' hu' => hu.2 (hagree u hu.1 ⟨τ', hτ', hu'.1⟩)
        rw [hempty]
        simp
      · exact hbad u

end Cslib.Complexity.EgidyGlasserPleyer.Lemma64
