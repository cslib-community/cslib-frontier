/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ReadOnce
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Sources
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Benaloh–Leichter Secret Sharing Step for Monotone Boolean Formulas

This module formalizes an intermediate algebraic and information-theoretic step after Benaloh and
Leichter (CRYPTO 1988) toward #5684 for constant-free positive Boolean formulas
(`PosFormula n` from `CslibFrontier.Computability.Circuit.Boolean.ReadOnce`, whose parties are
`Fin n`) over an additive commutative group `G`, pending primary-source verification and
registration rather than claiming the finished cited endpoint.

Given a constant-free positive formula `F : PosFormula n` and secret `secret : G`:
* At an input leaf `.var i`, party `i` receives `secret` directly (zero random elements).
* At a disjunction `.or L R`, the same `secret` is shared independently under `L` and `R` (zero
  fresh random elements).
* At a conjunction `.and L R`, a mask `g : G` is chosen and `g` is shared under `L` while
  `secret - g` is shared under `R` (one random element `g`).

Consequently, each party `p : Fin n` holds exactly `F.partyLeafCount p` elements of `G` (at most
`1` when `F.IsReadOnce`), the total share vector across all parties has size `F.leafSize`, and
total randomness has size `F.numAnd` — in contrast to
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Generic.lean` (Construction 22.1),
where party `i`'s share carries one group element per authorized coalition containing `i`
(exponential in `n` even for a disjunction of `n` parties).

Over finite `G`, `uniformOfFintype (Randomness G F) ∈ SourceClass.translationInvariant (Randomness
G F)`, and `uniformScheme` instantiates the construction with uniform randomness. When `G` is
infinite and `F.numAnd ≥ 1`, `SourceClass.translationInvariant (Randomness G F) = ∅` (cf.
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Sources.lean`), so privacy
(`viewDist_eq_of_not_authorized` and `(scheme F G).view_indist`) holds vacuously there and only
correctness is nontrivial.

## Main definitions

* `Cslib.Circuits.Boolean.PosFormula.partyLeafCount`: number of occurrences of party `p` at the
  leaves of `F`.
* `Cslib.Circuits.Boolean.PosFormula.accessStructure`: monotone `AccessStructure (Fin n)`
  associated to `F` via `AccessStructure.ofSets`, `AccessStructure.inter`, and
  `AccessStructure.union`.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.Randomness`: coin-tree of `F.numAnd`
  elements of `G`.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.Share`: party `p`'s share tree for `F`
  over `G`.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.share`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct?`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct`: deterministic sharing and
  recursive formula reconstruction.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.scheme`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.uniformScheme`: intermediate
  `AccessScheme` instances over `SourceClass.translationInvariant` and `{uniformOfFintype}` (with
  `@[simp]` access equations `scheme_access` and `uniformScheme_access`).

## Main results

* `Cslib.Circuits.Boolean.PosFormula.sum_partyLeafCount`: party leaf counts sum to `F.leafSize`.
* `Cslib.Circuits.Boolean.PosFormula.IsReadOnce.partyLeafCount_le_one`: read-once formulas assign
  each party at most one leaf.
* `Cslib.Circuits.Boolean.PosFormula.authorized_accessStructure_iff`: coalition `S` is authorized
  iff `F.eval (fun i => decide (i ∈ S)) = true`.
* `Cslib.Circuits.Boolean.PosFormula.not_authorized_accessStructure_empty`: no positive Boolean
  formula authorizes `∅`.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.shareEquiv`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.randomnessEquiv`: exact share-count and
  randomness-count equivalences (`F.partyLeafCount p` and `F.numAnd`).
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.card_randomness`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.card_share`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.card_pi_share`: finite-group
  cardinalities `|G| ^ F.numAnd`, `|G| ^ F.partyLeafCount p`, and `|G| ^ F.leafSize`.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.share_add`: additive homomorphism of
  sharing in the randomness and secret.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct?_eq_none_of_eval_false`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct?_share_of_eval_true`: exact
  reconstruction on authorized coalitions and unconditional failure (`none`) on unauthorized
  coalitions.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct_share`,
  `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.reconstruct_share_add`: total
  reconstruction correctness and additive homomorphism on authorized coalitions.
* `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter.viewDist_eq_of_not_authorized`: exact
  `PMF` perfect privacy over any `P ∈ SourceClass.translationInvariant (Randomness G F)`
  (vacuous when `G` is infinite and `F.numAnd ≥ 1`).

## Scope

* **Intermediate step toward #5684:** This module captures the algebraic core for constant-free
  binary `.and`/`.or` `PosFormula n` over `[AddCommGroup G]`; no primary-source section,
  theorem, or page locators are claimed (`references.bib` and `register_result` entries remain
  pending primary-source verification), and Benaloh and Leichter's threshold-gate generalization
  over `ℤ_m` is not formalized here.
* **Empty coalition & infinite groups:** Constant formulas (`.const true` would authorize `∅`,
  precluding perfect correctness over a nontrivial secret space; see
  `not_perfectlyCorrect_of_authorized_empty` in
  `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Recognition.lean`) are excluded
  by `PosFormula`. When `G` is infinite and `F.numAnd ≥ 1`,
  `SourceClass.translationInvariant (Randomness G F) = ∅`, so privacy holds vacuously while
  correctness holds for every randomness tree.
* **Efficiency out of scope:** Explicit Word-RAM, multi-tape Turing machine, or circuit complexity
  bounds for sharing and reconstruction are not formalized here.

## References

* Josh Benaloh and Jerry Leichter, *Generalized Secret Sharing and Monotone Functions*, CRYPTO
  1988, LNCS 403, pp. 27–35.
-/

public section

namespace Cslib.Circuits.Boolean

namespace PosFormula

open Cslib.Crypto.Protocols.SecretSharing

variable {n : ℕ}

/-- Number of leaves labelled by variable `p` in a positive Boolean formula `F`. -/
@[expose] def partyLeafCount (p : Fin n) : PosFormula n → ℕ
  | .var i => if i = p then 1 else 0
  | .and L R => L.partyLeafCount p + R.partyLeafCount p
  | .or L R => L.partyLeafCount p + R.partyLeafCount p

/-- Party leaf counts vanish outside `F.leafSupport`. -/
private theorem partyLeafCount_eq_zero_of_not_mem_leafSupport {p : Fin n} :
    ∀ {F : PosFormula n}, p ∉ F.leafSupport → F.partyLeafCount p = 0
  | .var i, hp => by
      simp only [leafSupport_var, Finset.mem_singleton] at hp
      simp [partyLeafCount, Ne.symm hp]
  | .and L R, hp | .or L R, hp => by
      simp only [leafSupport_and, leafSupport_or, Finset.mem_union, not_or] at hp
      simp only [partyLeafCount, partyLeafCount_eq_zero_of_not_mem_leafSupport hp.left,
        partyLeafCount_eq_zero_of_not_mem_leafSupport hp.right, Nat.add_zero]

/-- In a read-once formula, every party occurs at most once at a leaf. -/
theorem IsReadOnce.partyLeafCount_le_one (p : Fin n) :
    ∀ {F : PosFormula n}, F.IsReadOnce → F.partyLeafCount p ≤ 1
  | .var i, _ => by
      by_cases h : i = p <;> simp [partyLeafCount, h]
  | .and L R, h | .or L R, h => by
      simp only [isReadOnce_and, isReadOnce_or] at h
      have hL := IsReadOnce.partyLeafCount_le_one p h.left
      have hR := IsReadOnce.partyLeafCount_le_one p h.right.left
      by_cases hpL : p ∈ L.leafSupport
      · have hpR : p ∉ R.leafSupport := Finset.disjoint_left.mp h.right.right hpL
        simp only [partyLeafCount, partyLeafCount_eq_zero_of_not_mem_leafSupport hpR, Nat.add_zero]
        exact hL
      · simp only [partyLeafCount, partyLeafCount_eq_zero_of_not_mem_leafSupport hpL, Nat.zero_add]
        exact hR

/-- Summing party leaf occurrences over all `p : Fin n` yields the total leaf count `F.leafSize`. -/
theorem sum_partyLeafCount : ∀ F : PosFormula n, ∑ p : Fin n, F.partyLeafCount p = F.leafSize
  | .var i => by
      simp [partyLeafCount, leafSize_var]
  | .and L R | .or L R => by
      simp only [partyLeafCount, leafSize_and, leafSize_or, Finset.sum_add_distrib]
      rw [sum_partyLeafCount L, sum_partyLeafCount R]

/-- The monotone `AccessStructure` defined by a positive Boolean formula `F`. -/
@[expose] def accessStructure : PosFormula n → AccessStructure (Fin n)
  | .var i => AccessStructure.ofSets {{i}}
  | .and L R => L.accessStructure.inter R.accessStructure
  | .or L R => L.accessStructure.union R.accessStructure

/-- Coalition `S` is authorized under `F.accessStructure` iff `F` evaluates to `true` on the
characteristic indicator of `S`. -/
@[simp]
theorem authorized_accessStructure_iff :
    ∀ (F : PosFormula n) (S : Finset (Fin n)),
      F.accessStructure.authorized S ↔ F.eval (fun i => decide (i ∈ S)) = true
  | .var i, S => by
      simp only [accessStructure, AccessStructure.ofSets_authorized_iff, eval_var,
        Set.mem_singleton_iff, exists_eq_left, Finset.singleton_subset_iff, decide_eq_true_eq]
  | .and L R, S => by
      simp only [accessStructure, AccessStructure.inter_authorized_iff, eval_and, Bool.and_eq_true]
      exact and_congr (authorized_accessStructure_iff L S) (authorized_accessStructure_iff R S)
  | .or L R, S => by
      simp only [accessStructure, AccessStructure.union_authorized_iff, eval_or, Bool.or_eq_true]
      exact or_congr (authorized_accessStructure_iff L S) (authorized_accessStructure_iff R S)

/-- No positive Boolean formula authorizes the empty coalition. -/
theorem not_authorized_accessStructure_empty :
    ∀ F : PosFormula n, ¬ F.accessStructure.authorized ∅
  | .var i => by simp [accessStructure]
  | .and L R => by
      rw [accessStructure, AccessStructure.inter_authorized_iff]
      exact fun h => not_authorized_accessStructure_empty L h.left
  | .or L R => by
      rw [accessStructure, AccessStructure.union_authorized_iff]
      exact fun h =>
        h.elim (not_authorized_accessStructure_empty L) (not_authorized_accessStructure_empty R)

end PosFormula

end Cslib.Circuits.Boolean

namespace Cslib.Crypto.Protocols.SecretSharing

namespace BenalohLeichter

open Cslib.Circuits.Boolean Cslib.Probability Cslib.Probability.PMF

universe u

section Core

variable {n : ℕ}

/-- Randomness consumed by Benaloh–Leichter sharing on `F`: one element of `G` per `and` gate. -/
@[expose] def Randomness (G : Type u) : PosFormula n → Type u
  | .var _ => PUnit
  | .and L R => G × Randomness G L × Randomness G R
  | .or L R => Randomness G L × Randomness G R

/-- Share tree held by party `p : Fin n` for formula `F` over secret group `G`: one `G` value
at each leaf belonging to `p`, and nothing (`PLift (i = p) → G` is subsingleton for `i ≠ p`) at
leaves belonging to other parties. -/
@[expose] def Share (G : Type u) (p : Fin n) : PosFormula n → Type u
  | .var i => PLift (i = p) → G
  | .and L R => Share G p L × Share G p R
  | .or L R => Share G p L × Share G p R

instance randomnessAddCommGroup {G : Type u} [AddCommGroup G] :
    (F : PosFormula n) → AddCommGroup (Randomness G F)
  | .var _ => inferInstanceAs (AddCommGroup PUnit)
  | .and L R =>
      @Prod.instAddCommGroup G (Randomness G L × Randomness G R) _
        (@Prod.instAddCommGroup (Randomness G L) (Randomness G R)
          (randomnessAddCommGroup L) (randomnessAddCommGroup R))
  | .or L R =>
      @Prod.instAddCommGroup (Randomness G L) (Randomness G R)
        (randomnessAddCommGroup L) (randomnessAddCommGroup R)

instance shareAddCommGroup {G : Type u} [AddCommGroup G] {p : Fin n} :
    (F : PosFormula n) → AddCommGroup (Share G p F)
  | .var i => @Pi.addCommGroup (PLift (i = p)) (fun _ => G) _
  | .and L R =>
      @Prod.instAddCommGroup (Share G p L) (Share G p R)
        (shareAddCommGroup L) (shareAddCommGroup R)
  | .or L R =>
      @Prod.instAddCommGroup (Share G p L) (Share G p R)
        (shareAddCommGroup L) (shareAddCommGroup R)

private def finArrowProdEquiv {A B G : Type u} {m₁ m₂ : ℕ}
    (eA : A ≃ (Fin m₁ → G)) (eB : B ≃ (Fin m₂ → G)) :
    (A × B) ≃ (Fin (m₁ + m₂) → G) :=
  ((Equiv.prodCongr eA eB).trans
    (Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂) G).symm).trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl G))

/-- Exact equivalence between `Randomness G F` and `Fin F.numAnd → G`. -/
def randomnessEquiv (G : Type u) : (F : PosFormula n) → Randomness G F ≃ (Fin F.numAnd → G)
  | .var _ =>
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => funext fun x => Fin.elim0 x }
  | .and L R =>
      let eHead : (G × (Fin (L.numAnd + R.numAnd) → G)) ≃ (Fin (L.numAnd + R.numAnd + 1) → G) :=
        { toFun := fun (g, f) => Fin.cons g f
          invFun := fun f => (f 0, Fin.tail f)
          left_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (by ext; simp)
          right_inv := fun f => Fin.cons_self_tail f }
      (Equiv.prodCongr (Equiv.refl G)
        (finArrowProdEquiv (randomnessEquiv G L) (randomnessEquiv G R))).trans eHead
  | .or L R => finArrowProdEquiv (randomnessEquiv G L) (randomnessEquiv G R)

instance randomnessFintype {G : Type u} [Fintype G] (F : PosFormula n) :
    Fintype (Randomness G F) :=
  Fintype.ofEquiv (Fin F.numAnd → G) (randomnessEquiv G F).symm

/-- Number of elements of `Randomness G F` for finite `G`. -/
theorem card_randomness (G : Type u) [Fintype G] (F : PosFormula n) :
    Fintype.card (Randomness G F) = Fintype.card G ^ F.numAnd := by
  rw [Fintype.card_congr (randomnessEquiv G F), Fintype.card_fun, Fintype.card_fin]

/-- Exact equivalence between party `p`'s share `Share G p F` and `Fin (F.partyLeafCount p) → G`. -/
def shareEquiv (G : Type u) :
    (F : PosFormula n) → (p : Fin n) → Share G p F ≃ (Fin (F.partyLeafCount p) → G)
  | .var i, p =>
      if h : i = p then
        have hcnt : PosFormula.partyLeafCount p (.var i) = 1 := by
          simp [PosFormula.partyLeafCount, h]
        let e0 : Share G p (.var i) ≃ (Fin 1 → G) :=
          { toFun := fun f _ => f ⟨h⟩
            invFun := fun g _ => g 0
            left_inv := fun f => funext fun x => congrArg f (Subsingleton.elim x ⟨h⟩)
            right_inv := fun g => funext fun k => congrArg g (Subsingleton.elim 0 k) }
        e0.trans
          { toFun := fun g k => g (k.cast hcnt)
            invFun := fun g k => g (k.cast hcnt.symm)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      else
        have hcnt : PosFormula.partyLeafCount p (.var i) = 0 := by
          simp [PosFormula.partyLeafCount, h]
        { toFun := fun _ k => Fin.elim0 (k.cast hcnt)
          invFun := fun _ ⟨hp⟩ => absurd hp h
          left_inv := fun _ => funext fun ⟨hp⟩ => absurd hp h
          right_inv := fun _ => funext fun k => Fin.elim0 (k.cast hcnt) }
  | .and L R, p | .or L R, p => finArrowProdEquiv (shareEquiv G L p) (shareEquiv G R p)

instance shareFintype {G : Type u} [Fintype G] {p : Fin n} (F : PosFormula n) :
    Fintype (Share G p F) :=
  Fintype.ofEquiv (Fin (F.partyLeafCount p) → G) (shareEquiv G F p).symm

/-- Number of elements of party `p`'s share space for finite `G`. -/
theorem card_share (G : Type u) [Fintype G] (F : PosFormula n) (p : Fin n) :
    Fintype.card (Share G p F) = Fintype.card G ^ F.partyLeafCount p := by
  rw [Fintype.card_congr (shareEquiv G F p), Fintype.card_fun, Fintype.card_fin]

/-- Total number of distinct share profiles across all parties equals `|G| ^ F.leafSize`. -/
theorem card_pi_share (G : Type u) [Fintype G] (F : PosFormula n) :
    Fintype.card ((p : Fin n) → Share G p F) = Fintype.card G ^ F.leafSize := by
  rw [Fintype.card_pi]
  simp only [card_share, Finset.prod_pow_eq_pow_sum, PosFormula.sum_partyLeafCount]

/-- Deterministic Benaloh–Leichter-style sharing map: given randomness `r : Randomness G F`,
`secret : G`, and party `p : Fin n`, returns party `p`'s share tree. -/
@[expose] def share {G : Type u} [AddCommGroup G] :
    {F : PosFormula n} → Randomness G F → G → (p : Fin n) → Share G p F
  | .var _, _, secret, _ => fun _ => secret
  | .and _ _, (g, rL, rR), secret, p => (share rL g p, share rR (secret - g) p)
  | .or _ _, (rL, rR), secret, p => (share rL secret p, share rR secret p)

/-- Sharing is additively homomorphic in the randomness and secret. -/
theorem share_add {G : Type u} [AddCommGroup G] :
    ∀ {F : PosFormula n} (r₁ r₂ : Randomness G F) (secret₁ secret₂ : G) (p : Fin n),
      share (F := F) (r₁ + r₂) (secret₁ + secret₂) p =
        share (F := F) r₁ secret₁ p + share (F := F) r₂ secret₂ p
  | .var _, _, _, _, _, _ => rfl
  | .and L R, ⟨g₁, rL₁, rR₁⟩, ⟨g₂, rL₂, rR₂⟩, secret₁, secret₂, p => by
      have ihL := share_add (F := L) rL₁ rL₂ g₁ g₂ p
      have ihR := share_add (F := R) rR₁ rR₂ (secret₁ - g₁) (secret₂ - g₂) p
      have hsub : secret₁ + secret₂ - (g₁ + g₂) = (secret₁ - g₁) + (secret₂ - g₂) := by abel
      refine Prod.ext ihL ?_
      change share (F := R) (rR₁ + rR₂) (secret₁ + secret₂ - (g₁ + g₂)) p =
        share (F := R) rR₁ (secret₁ - g₁) p + share (F := R) rR₂ (secret₂ - g₂) p
      rw [hsub, ihR]
  | .or L R, ⟨rL₁, rR₁⟩, ⟨rL₂, rR₂⟩, secret₁, secret₂, p =>
      Prod.ext (share_add (F := L) rL₁ rL₂ secret₁ secret₂ p)
        (share_add (F := R) rR₁ rR₂ secret₁ secret₂ p)

private theorem share_zero {G : Type u} [AddCommGroup G] (F : PosFormula n) (p : Fin n) :
    share (F := F) (0 : Randomness G F) 0 p = 0 := by
  have h := share_add (F := F) (0 : Randomness G F) 0 0 0 p
  rw [add_zero, add_zero] at h
  exact add_left_cancel
    (show share (F := F) 0 0 p + share (F := F) 0 0 p = share (F := F) 0 0 p + 0 by
      rw [add_zero]; exact h.symm)

/-- Partial recursive Benaloh–Leichter-style reconstruction for a coalition `S`: returns
`some secret` when `S` satisfies the formula, and `none` otherwise. -/
@[expose] def reconstruct? {G : Type u} [AddCommGroup G] :
    (F : PosFormula n) → (S : Finset (Fin n)) → ((p : S) → Share G p.val F) → Option G
  | .var i, S, v =>
      if hi : i ∈ S then some (v ⟨i, hi⟩ ⟨rfl⟩) else none
  | .and L R, S, v =>
      match reconstruct? L S (fun p => (v p).fst), reconstruct? R S (fun p => (v p).snd) with
      | some a, some b => some (a + b)
      | _, _ => none
  | .or L R, S, v =>
      match reconstruct? L S (fun p => (v p).fst) with
      | some a => some a
      | none => reconstruct? R S (fun p => (v p).snd)

/-- On any coalition where `F` evaluates to `false`, `reconstruct?` returns `none` unconditionally
for every coalitional view `v`. -/
theorem reconstruct?_eq_none_of_eval_false {G : Type u} [AddCommGroup G] :
    ∀ (F : PosFormula n) (S : Finset (Fin n)),
      F.eval (fun i => decide (i ∈ S)) = false →
      ∀ v : (p : S) → Share G p.val F, reconstruct? F S v = none
  | .var i, S, heval, v => by
      simp only [PosFormula.eval_var, decide_eq_false_iff_not] at heval
      simp [reconstruct?, heval]
  | .and L R, S, heval, v => by
      simp only [PosFormula.eval_and, Bool.and_eq_false_iff] at heval
      rcases heval with hL | hR
      · simp [reconstruct?, reconstruct?_eq_none_of_eval_false L S hL]
      · simp [reconstruct?, reconstruct?_eq_none_of_eval_false R S hR]
  | .or L R, S, heval, v => by
      simp only [PosFormula.eval_or, Bool.or_eq_false_iff] at heval
      simp [reconstruct?, reconstruct?_eq_none_of_eval_false L S heval.left,
        reconstruct?_eq_none_of_eval_false R S heval.right]

/-- On any authorized coalition `S`, `reconstruct?` recovers `secret` from the honest shares for
every randomness tree `r`. -/
theorem reconstruct?_share_of_eval_true {G : Type u} [AddCommGroup G] :
    ∀ (F : PosFormula n) (S : Finset (Fin n)),
      F.eval (fun i => decide (i ∈ S)) = true →
      ∀ (r : Randomness G F) (secret : G),
        reconstruct? F S (fun p => share r secret p.val) = some secret
  | .var i, S, heval, _, secret => by
      simp only [PosFormula.eval_var, decide_eq_true_eq] at heval
      simp [reconstruct?, share, heval]
  | .and L R, S, heval, ⟨g, rL, rR⟩, secret => by
      simp only [PosFormula.eval_and, Bool.and_eq_true] at heval
      have ihL := reconstruct?_share_of_eval_true L S heval.left rL g
      have ihR := reconstruct?_share_of_eval_true R S heval.right rR (secret - g)
      simp [reconstruct?, share, ihL, ihR]
  | .or L R, S, heval, ⟨rL, rR⟩, secret => by
      simp only [PosFormula.eval_or, Bool.or_eq_true] at heval
      by_cases hL : L.eval (fun i => decide (i ∈ S)) = true
      · simp [reconstruct?, share, reconstruct?_share_of_eval_true L S hL rL secret]
      · have hL_false : L.eval (fun i => decide (i ∈ S)) = false := Bool.eq_false_iff.mpr hL
        have hR : R.eval (fun i => decide (i ∈ S)) = true := heval.resolve_left hL
        simp [reconstruct?, share, reconstruct?_eq_none_of_eval_false L S hL_false,
          reconstruct?_share_of_eval_true R S hR rR secret]

/-- Total reconstruction combiner returning `0` when `reconstruct?` returns `none`, for
`AccessScheme` compatibility. -/
@[expose] def reconstruct {G : Type u} [AddCommGroup G] (F : PosFormula n) (S : Finset (Fin n))
    (v : (p : S) → Share G p.val F) : G :=
  (reconstruct? F S v).getD 0

/-- Intermediate Benaloh–Leichter step after CRYPTO 1988 (#5684): total reconstruction recovers
`secret` on every authorized coalition for every randomness tree `r`. -/
theorem reconstruct_share {G : Type u} [AddCommGroup G] {F : PosFormula n} {S : Finset (Fin n)}
    (hS : F.accessStructure.authorized S) (r : Randomness G F) (secret : G) :
    reconstruct F S (fun p => share r secret p.val) = secret := by
  rw [reconstruct, reconstruct?_share_of_eval_true F S
    ((PosFormula.authorized_accessStructure_iff F S).mp hS) r secret]
  rfl

/-- Additive reconstruction: reconstructing the pointwise sum of two authorized shares recovers
`secret₁ + secret₂`. -/
theorem reconstruct_share_add {G : Type u} [AddCommGroup G] {F : PosFormula n} {S : Finset (Fin n)}
    (hS : F.accessStructure.authorized S) (r₁ r₂ : Randomness G F) (secret₁ secret₂ : G) :
    reconstruct F S (fun p => share r₁ secret₁ p.val + share r₂ secret₂ p.val) =
      secret₁ + secret₂ := by
  simp_rw [← share_add]
  exact reconstruct_share hS (r₁ + r₂) (secret₁ + secret₂)

private theorem exists_randomness_null {G : Type u} [AddCommGroup G] :
    ∀ (F : PosFormula n) (S : Finset (Fin n)),
      F.eval (fun i => decide (i ∈ S)) = false →
      ∀ Δ : G, ∃ δ : Randomness G F, ∀ p ∈ S, share (F := F) δ Δ p = 0
  | .var i, S, heval, _ => by
      simp only [PosFormula.eval_var, decide_eq_false_iff_not] at heval
      refine ⟨PUnit.unit, fun p hp => ?_⟩
      funext ⟨h⟩
      exact absurd h (ne_of_mem_of_not_mem hp heval).symm
  | .or L R, S, heval, Δ => by
      simp only [PosFormula.eval_or, Bool.or_eq_false_iff] at heval
      obtain ⟨δL, hδL⟩ := exists_randomness_null L S heval.left Δ
      obtain ⟨δR, hδR⟩ := exists_randomness_null R S heval.right Δ
      exact ⟨(δL, δR), fun p hp => Prod.ext (hδL p hp) (hδR p hp)⟩
  | .and L R, S, heval, Δ => by
      simp only [PosFormula.eval_and, Bool.and_eq_false_iff] at heval
      rcases heval with hL | hR
      · obtain ⟨δL, hδL⟩ := exists_randomness_null L S hL Δ
        refine ⟨(Δ, δL, 0), fun p hp => Prod.ext (hδL p hp) ?_⟩
        change share (F := R) (0 : Randomness G R) (Δ - Δ) p = 0
        rw [sub_self]
        exact share_zero R p
      · obtain ⟨δR, hδR⟩ := exists_randomness_null R S hR Δ
        refine ⟨(0, 0, δR), fun p hp => Prod.ext ?_ ?_⟩
        · change share (F := L) (0 : Randomness G L) 0 p = 0
          exact share_zero L p
        · change share (F := R) δR (Δ - 0) p = 0
          rw [sub_zero]
          exact hδR p hp

/-- Intermediate Benaloh–Leichter step after CRYPTO 1988 (#5684): exact `PMF` perfect privacy
under any translation-invariant randomness distribution
`P ∈ SourceClass.translationInvariant (Randomness G F)`. When `G` is infinite and `F.numAnd ≥ 1`,
`SourceClass.translationInvariant (Randomness G F) = ∅` (cf.
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Sources.lean`), so privacy holds
vacuously and only correctness holds nontrivially. -/
theorem viewDist_eq_of_not_authorized {G : Type u} [AddCommGroup G] (F : PosFormula n)
    {P : PMF (Randomness G F)} (hP : P ∈ SourceClass.translationInvariant (Randomness G F))
    {S : Finset (Fin n)} (hS : ¬ F.accessStructure.authorized S) (secret₀ secret₁ : G) :
    AccessStructure.viewDistOf P (share (F := F)) S secret₀ =
      AccessStructure.viewDistOf P (share (F := F)) S secret₁ := by
  have heval : F.eval (fun i => decide (i ∈ S)) = false :=
    Bool.eq_false_iff.mpr fun ht =>
      hS ((PosFormula.authorized_accessStructure_iff F S).mpr ht)
  obtain ⟨δ, hδ⟩ := exists_randomness_null F S heval (secret₁ - secret₀)
  have hshift :
      ∀ r : Randomness G F,
        (fun p : S => share (F := F) r secret₀ p.val) =
          fun p : S => share (F := F) (r + δ) secret₁ p.val := by
    intro r
    funext p
    rw [show secret₁ = secret₀ + (secret₁ - secret₀) by abel,
      share_add, hδ p.val p.property, add_zero]
  exact AccessStructure.viewDistOf_eq_of_map_add_eq (hP δ) hshift

/-- Intermediate Benaloh–Leichter secret-sharing step for `F` packaged as an `AccessScheme` over
`SourceClass.translationInvariant (Randomness G F)`. Over finite `G`,
`SourceClass.translationInvariant (Randomness G F) = {uniformOfFintype}`; when `G` is infinite and
`F.numAnd ≥ 1`, `SourceClass.translationInvariant (Randomness G F) = ∅` (cf.
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Sources.lean`), so privacy
(`view_indist`) holds vacuously and only correctness holds nontrivially. Use `uniformScheme` over
finite `G`. -/
@[expose] noncomputable def scheme (F : PosFormula n) (G : Type u) [AddCommGroup G] :
    AccessScheme G (Randomness G F) (Fin n) (fun p => Share G p F) where
  access := F.accessStructure
  sources := SourceClass.translationInvariant (Randomness G F)
  share := share (F := F)
  reconstruct := reconstruct F
  correct r secret _ hS := reconstruct_share hS r secret
  view_indist _ hP _ hS := viewDist_eq_of_not_authorized F hP hS

/-- Canonical finite-group `AccessScheme` instance for Benaloh–Leichter secret sharing under uniform
randomness `uniformOfFintype (Randomness G F)`. -/
@[expose] noncomputable def uniformScheme (F : PosFormula n) (G : Type u)
    [AddCommGroup G] [Fintype G] :
    AccessScheme G (Randomness G F) (Fin n) (fun p => Share G p F) :=
  (scheme F G).monoSources
    (Set.singleton_subset_iff.mpr
      (SourceClass.uniformOfFintype_mem_translationInvariant (Randomness G F)))

@[simp]
theorem scheme_access (F : PosFormula n) (G : Type u) [AddCommGroup G] :
    (scheme F G).access = F.accessStructure :=
  rfl

@[simp]
theorem uniformScheme_access (F : PosFormula n) (G : Type u) [AddCommGroup G] [Fintype G] :
    (uniformScheme F G).access = F.accessStructure :=
  rfl

end Core

end BenalohLeichter

end Cslib.Crypto.Protocols.SecretSharing
