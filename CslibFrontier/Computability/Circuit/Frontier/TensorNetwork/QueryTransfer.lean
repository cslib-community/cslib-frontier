/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.StateTransfer
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Substitution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Lower bounds for a batch of queries made by a state transfer

A step emits a query in addition to a successor state. Leave all these wires open
until the chain is built. A single network for the product of query answers then
suffices, even if no internal subgraph corresponds to an individual query.

The query at a step can depend on the state. Summing query assignments in the same
order as the steps allows the one-step identity to apply without any independence
assumption on the queries.
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

variable {R : Type*} [CommSemiring R] {S I Q V E W F : Type}
  [Fintype S] [DecidableEq S] [Finite I] [Fintype Q] [DecidableEq Q]
  [Fintype V] [Fintype E] [DecidableEq E] [Fintype W] [Fintype F] [DecidableEq F]
  (A : OpenBitNetwork R (S ⊕ S ⊕ Q ⊕ I) V E) (B : OpenBitNetwork R S W F)
  (hA : A.Trivalent) (hB : B.Trivalent) (f : (I → Bool) → R) (g : (Q → Bool) → R)
  (step : ∀ z x, (∑ q, ∑ y, A.contraction (Sum.elim y (Sum.elim z (Sum.elim q x))) *
    (B.contraction y * g q)) = B.contraction z * f x)

include step in
private theorem sum_chain (t : ℕ) (z : S → Bool) (x : Fin t → I → Bool) :
    (∑ q : Fin t → Q → Bool, chainValue A B t z (fun j => Sum.elim (q j) (x j)) *
      ∏ j, g (q j)) = B.contraction z * ∏ j, f (x j) := by
  induction t generalizing z with
  | zero => simp [chainValue]
  | succ t ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Q → Bool)).sum_comp,
      Fintype.sum_prod_type, Fin.prod_univ_succ (fun j => f (x j)), ← mul_assoc, ← step,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Fin.consEquiv_apply, chainValue, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← mul_left_comm (g q) (B.contraction y), ← ih y (fun j => x j.succ)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm]

include hA hB step in
/-- Charge a single joint realization of all queries. Each query wire saves one unit
of volume when joined. The terminal network is needed only once. -/
public theorem exists_tensorPower_of_query_transfer
    (z : S → Bool) (hz : B.contraction z = 1) (t : ℕ)
    {D H : Type} [Fintype D] [Fintype H] [DecidableEq H]
    (C : OpenBitNetwork R (Fin t × Q) D H) (hC : C.Trivalent)
    (hc : ∀ u, C.contraction u = ∏ j, g (fun i => u (j, i))) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (N : OpenBitNetwork R (Fin t × I) U G), N.Trivalent ∧
        N.volume + (t + 1) * Nat.card S + t * Nat.card Q =
          t * A.volume + B.volume + C.volume ∧
        ∀ x, N.contraction x = ∏ j, f (fun i => x (j, i)) := by
  obtain ⟨_, _, _, _, _, M, hm, hv, he⟩ := exists_chainValue A B hA hB z t
  obtain ⟨P, hp, vp, ep⟩ := M.exists_reindex hm (Equiv.prodSumDistrib (Fin t) Q I).symm
  obtain ⟨D', hd, vd, ed⟩ := C.exists_reindex hC (Equiv.sumEmpty _ Empty)
  obtain ⟨_, _, _, _, _, L, hl, vl, el⟩ := exists_contract_pair P D' hp hd
  obtain ⟨N, hn, vn, en⟩ := L.exists_reindex hl (Equiv.sumEmpty _ Empty).symm
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, N, hn, ?_, fun x => ?_⟩
  · rw [Nat.card_prod, Nat.card_fin] at vl
    lia
  · have hs := sum_chain A B f g step t z (fun j i => x (j, i))
    rw [hz, one_mul] at hs
    rw [en, el, ← hs]
    refine Fintype.sum_equiv (Equiv.curry (Fin t) Q Bool) _ _ fun q => ?_
    rw [ep, he, ed, hc]
    refine congrArg₂ (· * ·) ?_ rfl
    apply congrArg (chainValue A B t z)
    funext j i
    cases i <;> rfl

include hA hB step in
/-- A lower bound on the joint target volume charges the joint query volume, after
deducting the steps and a single terminal cost. A realization of the query product
witnesses that its minimum is attained. -/
public theorem joint_query_bound [Fintype I]
    (z : S → Bool) (hz : B.contraction z = 1) (t : ℕ)
    {D H : Type} [Fintype D] [Fintype H] [DecidableEq H]
    (C : OpenBitNetwork R (Fin t × Q) D H) (hC : C.Trivalent)
    (hc : ∀ u, C.contraction u = ∏ j, g (fun i => u (j, i))) :
    minTrivalentVolume (fun u : Fin t × I → Bool => ∏ j, f (fun i => u (j, i))) +
      (t + 1) * Nat.card S + t * Nat.card Q ≤ t * A.volume + B.volume +
      minTrivalentVolume (fun u : Fin t × Q → Bool => ∏ j, g (fun i => u (j, i))) := by
  obtain ⟨_, _, _, _, _, D', hd, he, hv⟩ := exists_volume_eq_minTrivalentVolume _ C hC hc
  obtain ⟨_, _, _, _, _, N, hn, hnvol, hnval⟩ :=
    exists_tensorPower_of_query_transfer A B hA hB f g step z hz t D' hd he
  rw [← hv, ← hnvol]
  exact Nat.add_le_add (Nat.add_le_add (minTrivalentVolume_le _ N hn hnval) le_rfl) le_rfl

section Switch

variable {K : Type} {T : Type*} [CommRing T]

/-- Two differently classified patterns suffice to obtain one agreement. Complement the
predictions after XOR with the pattern of opposite label. No bound on the complexity of
the classifier is needed. -/
public theorem exists_agreement_of_error_label (truth pred : K → Bool) (label : (K → Bool) → Bool)
    (pattern : Bool → K → Bool) (hp : ∀ b, label (pattern b) = b) :
    ∃ i, truth i = (!(pred i ^^ pattern (!(label (fun j => truth j ^^ pred j))) i)) := by
  by_contra! h
  let e := fun j => truth j ^^ pred j
  have he : e = pattern (!(label e)) := by
    funext i
    have hi : truth i ≠ (!(pred i ^^ pattern (!(label e)) i)) := h i
    change (truth i ^^ pred i) = pattern (!(label e)) i
    revert hi
    generalize pattern (!(label e)) i = a
    cases truth i <;> cases pred i <;> cases a <;> decide
  have eq : label e = !(label e) := (congrArg label he).trans (hp _)
  cases h' : label e <;> simp [h'] at eq

/-- Interpolate between two transition rows with one query per term. The constant
term uses a fixed accepting query. The identity also holds when the two query
addresses coincide. -/
public theorem sum_querySwitch (g : (Q → Bool) → T) (dummy addr : Q → Bool)
    (hd : g dummy = 1) (b : Bool) (hb : g addr = if b then 1 else 0)
    (row : Bool → (S → Bool) → T) (terminal : (S → Bool) → T) :
    (∑ q, ∑ y, ((if q = dummy then row false y else 0) +
      (if q = addr then row true y - row false y else 0)) * (terminal y * g q)) =
      ∑ y, row b y * terminal y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hd, hb]
  cases b <;> simp [sub_mul]

/-- The two rows depend only on predictions and two fixed error patterns. Any
router correct under one agreement can use the test of the actual errors as its
single query. Neither the router nor its two masks need access to the truth bits. -/
public theorem sum_errorLabel (truth pred : K → Bool) (label : (K → Bool) → Bool)
    (pattern : Bool → K → Bool) (hp : ∀ b, label (pattern b) = b)
    (g : (Q → Bool) → T) (dummy addr : Q → Bool) (hd : g dummy = 1)
    (hg : g addr = if label (fun j => truth j ^^ pred j) then 1 else 0)
    (router : (K → Bool) → (S → Bool) → T) (terminal : (S → Bool) → T) (target : T)
    (correct : ∀ p, (∃ i, truth i = p i) → (∑ y, router p y * terminal y) = target) :
    let row := fun b => router (fun i => !(pred i ^^ pattern (!b) i))
    (∑ q, ∑ y, ((if q = dummy then row false y else 0) +
      (if q = addr then row true y - row false y else 0)) * (terminal y * g q)) =
        target := by
  intro row
  rw [sum_querySwitch g dummy addr hd _ hg row terminal]
  exact correct _ (exists_agreement_of_error_label truth pred label pattern hp)

end Switch

end Cslib.Circuits.Frontier.OpenBitNetwork
