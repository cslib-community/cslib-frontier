/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.SelfStabilization.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Enabled-move composite anonymous ring symmetry steps

This module formalizes deterministic uniform (anonymous) local ring protocols
(`UniformRingProtocol`) and `a`-periodic configurations (`IsRingPeriodic`), and establishes
scheduler-scoped enabled-move symmetry steps towards the composite-ring impossibility argument of
[Dijkstra][Dijkstra1973] (`EWD391`): on a composite ring of size `n = a * b` (`2 ≤ a`, `2 ≤ b`), no
uniform deterministic ring protocol self-stabilizes to unique-privilege states under arbitrary
enabled-move central (`π.centralLTS`) or simultaneous-subset (`π.distLTS`) schedules. `EWD391`'s
fair-command composite-ring endpoint (where every machine receives infinitely many adjustment
commands, permitting no-effect commands) remains open (#7291).

## Main definitions

* `Cslib.Distributed.SelfStabilization.UniformRingProtocol`,
  `Cslib.Distributed.SelfStabilization.IsRingPeriodic`: anonymous deterministic local ring
  protocols and `a`-periodic configurations.

## Main results

* `UniformRingProtocol.card_privilegedSet_dvd_of_isRingPeriodic`,
  `UniformRingProtocol.isRingPeriodic_distStep`,
  `not_uniform_enabledMove_selfStabilizing_composite_ring`,
  `not_uniform_distEnabledMove_selfStabilizing_composite_ring`:
  `b`-divisor privilege count on `a`-periodic configurations and scheduler-scoped enabled-move
  steps towards anonymous composite-ring impossibility on sizes `n = a * b` (`2 ≤ a`, `2 ≤ b`).

## References

* [E. W. Dijkstra, *Self-stabilization in Spite of Distributed Control* (EWD391)][Dijkstra1973]
* [E. W. Dijkstra, *Self-stabilizing Systems in Spite of Distributed Control*][Dijkstra1974]
-/

public section

namespace Cslib.Distributed.SelfStabilization

open Cslib

/-- A deterministic *uniform* (anonymous) local ring protocol over state space `State`, in which
every node executes the identical local privilege predicate and state-transition function on its
`(left, self, right)` neighbourhood (after [Dijkstra][Dijkstra1973]; [Dijkstra][Dijkstra1974],
pp. 643–644). -/
structure UniformRingProtocol (State : Type*) where
  /-- Boolean privilege predicate reading `(left, self, right)` neighbour states. -/
  privileged : State → State → State → Bool
  /-- Next local state upon moving, reading `(left, self, right)` neighbour states. -/
  step : State → State → State → State

/-- A ring configuration `s : Fin n → State` is `a`-periodic in residue classes when positions
congruent modulo `a` carry equal states. -/
@[expose] def IsRingPeriodic (a : ℕ) {n : ℕ} {State : Type*} (s : Fin n → State) : Prop :=
  ∀ i j : Fin n, i.val % a = j.val % a → s i = s j

private theorem mul_add_lt_mul {a b k r : ℕ} (hr : r < a) (hk : k < b) : a * k + r < a * b :=
  (Nat.add_lt_add_left hr _).trans_le
    ((Nat.mul_succ a k).symm.trans_le (Nat.mul_le_mul_left a hk))

/-- Decomposition of `Fin (a * b)` into `(residue mod a, quotient div a)`. -/
private def ringProdEquiv {a b : ℕ} (ha : 1 ≤ a) : Fin a × Fin b ≃ Fin (a * b) where
  toFun rq := ⟨a * rq.2.val + rq.1.val, mul_add_lt_mul rq.1.isLt rq.2.isLt⟩
  invFun i := (⟨i.val % a, Nat.mod_lt _ ha⟩, ⟨i.val / a, Nat.div_lt_of_lt_mul i.isLt⟩)
  left_inv := fun ⟨r, q⟩ => by
    ext
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    · dsimp only
      rw [Nat.mul_add_div ha, Nat.div_eq_of_lt r.isLt, add_zero]
  right_inv i := Fin.ext (Nat.div_add_mod i.val a)

private theorem fin_sub_one_val_mod {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) [NeZero (a * b)]
    (x : Fin (a * b)) : (x - 1).val % a = (x.val + (a - 1)) % a := by
  by_cases hx0 : x.val = 0
  · obtain rfl : x = 0 := Fin.ext hx0
    have h0 : ((0 : Fin (a * b)) - 1).val = a * b - 1 := by
      rw [zero_sub, Fin.val_neg', Fin.val_one']
      by_cases h1 : a * b = 1
      · simp [h1]
      · have hpos := NeZero.pos (a * b)
        rw [Nat.mod_eq_of_lt (by omega : 1 < a * b),
          Nat.mod_eq_of_lt (by omega : a * b - 1 < a * b)]
    have := Nat.le_mul_of_pos_right a hb
    rw [h0, Fin.val_zero, zero_add,
      show a * b - 1 = a - 1 + a * (b - 1) by
        rw [Nat.mul_sub_one]
        omega,
      Nat.add_mul_mod_self_left]
  · rw [Fin.val_sub_one_of_ne_zero fun h => hx0 (congrArg Fin.val h), ← Nat.add_mod_right,
      show x.val - 1 + a = x.val + (a - 1) by omega]

private theorem ringProdEquiv_ne_sub_one {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) [NeZero (a * b)]
    (r : Fin a) (k₁ k₂ : Fin b) :
    ringProdEquiv (by omega : 1 ≤ a) (r, k₁) ≠ ringProdEquiv (by omega : 1 ≤ a) (r, k₂) - 1 := by
  intro h
  have hv := congrArg (fun x : Fin (a * b) => x.val % a) h
  simp only [ringProdEquiv, Equiv.coe_fn_mk, fin_sub_one_val_mod (by omega : 1 ≤ a) hb, add_assoc,
    Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] at hv
  rw [Nat.add_mod_eq_ite, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt (by omega : a - 1 < a)] at hv
  split_ifs at hv <;> omega

namespace UniformRingProtocol

section Ring

variable {State : Type*} (π : UniformRingProtocol State)

/-- Whether node `i` is privileged in configuration `s`. -/
@[expose] def isPrivileged {n : ℕ} [NeZero n] (s : Fin n → State) (i : Fin n) : Bool :=
  π.privileged (s (i - 1)) (s i) (s (i + 1))

/-- Next state of node `i` in configuration `s`. -/
@[expose] def nextVal {n : ℕ} [NeZero n] (s : Fin n → State) (i : Fin n) : State :=
  π.step (s (i - 1)) (s i) (s (i + 1))

/-- Set of privileged nodes of `π` in configuration `s`. -/
@[expose] def privilegedSet {n : ℕ} [NeZero n] (s : Fin n → State) : Finset (Fin n) :=
  Finset.univ.filter fun i => π.isPrivileged s i = true

/-- Configurations in which *exactly one* node is privileged under `π`. -/
@[expose] def UniquePrivilege (n : ℕ) [NeZero n] : Set (Fin n → State) :=
  { s | (π.privilegedSet s).card = 1 }

/-- Enabled-move central-daemon labelled transition system of `π` on `Fin n`: transitions permit
only privileged moves, with no per-machine fairness obligation across residue classes. -/
@[expose] def centralLTS (n : ℕ) [NeZero n] : LTS (Fin n → State) (Fin n) where
  Tr s i s' := π.isPrivileged s i = true ∧ s' = Function.update s i (π.nextVal s i)

/-- Simultaneous atomic-subset enabled-move labelled transition system of `π` on `Fin n`: each
transition updates a nonempty set of privileged nodes atomically from the pre-step state. -/
@[expose] def distLTS (n : ℕ) [NeZero n] : LTS (Fin n → State) (Finset (Fin n)) where
  Tr s S s' :=
    S.Nonempty ∧ (∀ i ∈ S, π.isPrivileged s i = true) ∧
      s' = fun j => if j ∈ S then π.nextVal s j else s j

private theorem sub_one_mod_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) [NeZero (a * b)]
    {i j : Fin (a * b)} (hij : i.val % a = j.val % a) :
    (i - 1).val % a = (j - 1).val % a := by
  rw [fin_sub_one_val_mod ha hb, fin_sub_one_val_mod ha hb, ← Nat.mod_add_mod, hij, Nat.mod_add_mod]

private theorem add_one_mod_eq {a b : ℕ} [NeZero (a * b)]
    {i j : Fin (a * b)} (hij : i.val % a = j.val % a) :
    (i + 1).val % a = (j + 1).val % a := by
  have hmod (x : Fin (a * b)) : (x + 1).val % a = (x.val + 1) % a := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    by_cases hlast : x.val + 1 = a * b
    · rw [hlast, Nat.mod_self, Nat.zero_mod, Nat.mul_mod_right]
    · rw [Nat.mod_eq_of_lt (by
        have := x.isLt
        omega : x.val + 1 < a * b)]
  rw [hmod i, hmod j, ← Nat.mod_add_mod, hij, Nat.mod_add_mod]

private theorem isPrivileged_eq_of_isRingPeriodic {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (a * b)] {s : Fin (a * b) → State} (hper : IsRingPeriodic a s)
    {i j : Fin (a * b)} (hij : i.val % a = j.val % a) :
    π.isPrivileged s i = π.isPrivileged s j := by
  simp only [isPrivileged]
  rw [hper _ _ (sub_one_mod_eq ha hb hij), hper i j hij, hper _ _ (add_one_mod_eq hij)]

private theorem nextVal_eq_of_isRingPeriodic {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (a * b)] {s : Fin (a * b) → State} (hper : IsRingPeriodic a s)
    {i j : Fin (a * b)} (hij : i.val % a = j.val % a) :
    π.nextVal s i = π.nextVal s j := by
  simp only [nextVal]
  rw [hper _ _ (sub_one_mod_eq ha hb hij), hper i j hij, hper _ _ (add_one_mod_eq hij)]

/-- On a ring of size `a * b` (`1 ≤ a`, `1 ≤ b`), the number of privileged nodes in any
`a`-periodic configuration is divisible by `b`. -/
theorem card_privilegedSet_dvd_of_isRingPeriodic {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    [NeZero (a * b)] {s : Fin (a * b) → State} (hper : IsRingPeriodic a s) :
    b ∣ (π.privilegedSet s).card := by
  let eqv : Fin a × Fin b ≃ Fin (a * b) := ringProdEquiv ha
  have hcard : (π.privilegedSet s).card =
      ∑ i : Fin (a * b), if π.isPrivileged s i = true then 1 else 0 := by
    simp [privilegedSet]
  rw [hcard, ← Equiv.sum_comp eqv]
  have hconst : ∀ (r : Fin a) (q : Fin b),
      π.isPrivileged s (eqv (r, q)) = π.isPrivileged s (eqv (r, ⟨0, hb⟩)) := by
    intro r q
    apply π.isPrivileged_eq_of_isRingPeriodic ha hb hper
    simp only [eqv, ringProdEquiv, Equiv.coe_fn_mk]
    rw [Nat.mul_add_mod, Nat.mul_zero, zero_add]
  rw [Fintype.sum_prod_type]
  have hrow : ∑ r : Fin a, ∑ q : Fin b, (if π.isPrivileged s (eqv (r, q)) = true then 1 else 0) =
      b * ∑ r : Fin a, (if π.isPrivileged s (eqv (r, ⟨0, hb⟩)) = true then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : (∑ q : Fin b, if π.isPrivileged s (eqv (r, q)) = true then 1 else 0) =
        ∑ _q : Fin b, (if π.isPrivileged s (eqv (r, ⟨0, hb⟩)) = true then 1 else 0) :=
      Finset.sum_congr rfl fun q _ => by rw [hconst r q]
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hrow]
  exact dvd_mul_right b _

/-- Any distributed step whose firing set `S` is a union of `a`-residue classes preserves
`IsRingPeriodic a`. -/
theorem isRingPeriodic_distStep {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) [NeZero (a * b)]
    {s : Fin (a * b) → State} {S : Finset (Fin (a * b))}
    (hper : IsRingPeriodic a s)
    (hS : ∀ i j : Fin (a * b), i.val % a = j.val % a → (i ∈ S ↔ j ∈ S)) :
    IsRingPeriodic a (fun j => if j ∈ S then π.nextVal s j else s j) := by
  intro i j hij
  by_cases hi : i ∈ S
  · have hj : j ∈ S := (hS i j hij).mp hi
    simp [hi, hj, π.nextVal_eq_of_isRingPeriodic ha hb hper hij]
  · have hj : j ∉ S := mt (hS i j hij).mpr hi
    simp [hi, hj, hper i j hij]

end Ring

end UniformRingProtocol

/-- Partially swept configuration after firing the first `k` nodes of residue class `r` in `u`. -/
private def cosetSweep {State : Type*} {a b : ℕ} (ha : 1 ≤ a)
    (u : Fin (a * b) → State) (r : Fin a) (val : State) (k : ℕ) (j : Fin (a * b)) : State :=
  if ((ringProdEquiv ha).symm j).1 = r ∧ ((ringProdEquiv ha).symm j).2.val < k then val else u j

private theorem cosetSweep_step {State : Type*} {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    [NeZero (a * b)] (π : UniformRingProtocol State) {u : Fin (a * b) → State}
    (hper : IsRingPeriodic a u) {i₀ : Fin (a * b)} (hpriv₀ : π.isPrivileged u i₀ = true)
    (k : Fin b) :
    let ha1 : 1 ≤ a := by omega
    let r : Fin a := ((ringProdEquiv ha1).symm i₀).1
    (π.centralLTS (a * b)).Tr
      (cosetSweep ha1 u r (π.nextVal u i₀) k.val)
      (ringProdEquiv ha1 (r, k))
      (cosetSweep ha1 u r (π.nextVal u i₀) (k.val + 1)) := by
  intro ha1 r
  let eqv := ringProdEquiv (b := b) ha1
  let pk : Fin (a * b) := eqv (r, k)
  have hpk_symm : eqv.symm pk = (r, k) := eqv.symm_apply_apply (r, k)
  have hpk_mod : pk.val % a = i₀.val % a := by
    have := congrArg (fun p : Fin a × Fin b => p.1.val) hpk_symm
    simpa [eqv, ringProdEquiv, r] using this
  have hpk_same : cosetSweep ha1 u r (π.nextVal u i₀) k.val pk = u pk := by
    simp [cosetSweep, eqv, hpk_symm]
  have hnbor (x : Fin (a * b)) (hx : x = pk - 1 ∨ x = pk + 1) :
      cosetSweep ha1 u r (π.nextVal u i₀) k.val x = u x := by
    simp only [cosetSweep]
    split_ifs with hcond
    · exfalso
      have hx_eq : x = eqv (r, (eqv.symm x).2) := by
        rw [← hcond.1]
        exact (eqv.apply_symm_apply x).symm
      rcases hx with rfl | rfl
      · exact ringProdEquiv_ne_sub_one ha hb r (eqv.symm (pk - 1)).2 k hx_eq.symm
      · exact ringProdEquiv_ne_sub_one ha hb r k (eqv.symm (pk + 1)).2
          (by rw [← hx_eq, add_sub_cancel_right])
    · rfl
  have hpriv_pk : π.isPrivileged (cosetSweep ha1 u r (π.nextVal u i₀) k.val) pk = true := by
    rw [show π.isPrivileged (cosetSweep ha1 u r (π.nextVal u i₀) k.val) pk = π.isPrivileged u pk by
        simp only [UniformRingProtocol.isPrivileged, hnbor _ (.inl rfl), hpk_same,
          hnbor _ (.inr rfl)],
      π.isPrivileged_eq_of_isRingPeriodic ha1 hb hper hpk_mod, hpriv₀]
  have hnext_pk : π.nextVal (cosetSweep ha1 u r (π.nextVal u i₀) k.val) pk = π.nextVal u i₀ := by
    calc π.nextVal (cosetSweep ha1 u r (π.nextVal u i₀) k.val) pk
        = π.step (cosetSweep ha1 u r (π.nextVal u i₀) k.val (pk - 1))
            (cosetSweep ha1 u r (π.nextVal u i₀) k.val pk)
            (cosetSweep ha1 u r (π.nextVal u i₀) k.val (pk + 1)) := rfl
      _ = π.nextVal u pk := by
          rw [hnbor _ (.inl rfl), hpk_same, hnbor _ (.inr rfl)]
          rfl
      _ = π.nextVal u i₀ := π.nextVal_eq_of_isRingPeriodic ha1 hb hper hpk_mod
  refine ⟨hpriv_pk, funext fun j => ?_⟩
  by_cases hjp : j = pk
  · subst hjp
    rw [show ringProdEquiv ha1 (r, k) = pk from rfl, Function.update_self, hnext_pk]
    simp [cosetSweep, eqv, hpk_symm]
  · rw [Function.update_of_ne hjp]
    simp only [cosetSweep]
    by_cases hrj : (eqv.symm j).1 = r
    · have hne_k : (eqv.symm j).2 ≠ k := fun h =>
        hjp (by rw [← eqv.apply_symm_apply j, (Prod.ext hrj h : eqv.symm j = (r, k))])
      have hne_val : (eqv.symm j).2.val ≠ k.val := fun h => hne_k (Fin.ext h)
      simp [eqv, hrj, show ((eqv.symm j).2.val < k.val + 1) ↔ ((eqv.symm j).2.val < k.val) by omega]
    · simp [eqv, hrj]

/-- Scheduler-scoped enabled-move step towards the composite-ring symmetry argument of
[Dijkstra][Dijkstra1973] (`EWD391`), and not `EWD391`'s fair-command impossibility endpoint: on a
ring of composite size `a * b` (`2 ≤ a`, `2 ≤ b`) over a nonempty state type, no uniform
deterministic ring protocol satisfies `SelfStabilizing (π.centralLTS (a * b)) Legitimate` for any
`Legitimate ⊆ π.UniquePrivilege (a * b)`.

Because `2 ≤ a` and `2 ≤ b`, the `b` positions in any single modulo-`a` residue class have pairwise
ring distance at least `2`. Stepping an enabled residue class sequentially in `b`-move blocks
reaches a new `a`-periodic configuration every `b` moves while closure of `Legitimate` rules out
intermediate visits to `Legitimate`. Note that `π.centralLTS` permits only privileged moves with no
fairness obligation across residue classes, whereas `EWD391`'s daemon issues infinitely many
adjustment commands to every machine (permitting no-effect commands); `EWD391`'s fair-command
composite-ring endpoint remains open (#7291). -/
theorem not_uniform_enabledMove_selfStabilizing_composite_ring {State : Type*} [Nonempty State]
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) [NeZero (a * b)]
    (π : UniformRingProtocol State) {Legitimate : Set (Fin (a * b) → State)}
    (hleg : Legitimate ⊆ π.UniquePrivilege (a * b)) :
    ¬ SelfStabilizing (π.centralLTS (a * b)) Legitimate := by
  intro hss
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  let i₀Of (u : Fin (a * b) → State) : Fin (a * b) := (hss.exists_tr u).choose
  let rOf (u : Fin (a * b) → State) : Fin a := ((ringProdEquiv (b := b) ha1).symm (i₀Of u)).1
  let sweep (u : Fin (a * b) → State) (k : ℕ) := cosetSweep ha1 u (rOf u) (π.nextVal u (i₀Of u)) k
  let cosetNode (u : Fin (a * b) → State) (k : ℕ) : Fin (a * b) :=
    if hk : k < b then ringProdEquiv ha1 (rOf u, ⟨k, hk⟩) else ⟨0, NeZero.pos (a * b)⟩
  have hsweep_per {u : Fin (a * b) → State} (hper : IsRingPeriodic a u) :
      IsRingPeriodic a (sweep u b) := fun i j hij => by
    have hi : ((ringProdEquiv (b := b) ha1).symm i).2.val < b :=
      ((ringProdEquiv (b := b) ha1).symm i).2.isLt
    have hj : ((ringProdEquiv (b := b) ha1).symm j).2.val < b :=
      ((ringProdEquiv (b := b) ha1).symm j).2.isLt
    have h1 : ((ringProdEquiv (b := b) ha1).symm i).1 =
        ((ringProdEquiv (b := b) ha1).symm j).1 :=
      Fin.ext (by simpa [ringProdEquiv] using hij)
    simp only [sweep, cosetSweep, hi, hj, and_true, h1]
    split_ifs
    · rfl
    · exact hper i j hij
  have hsweep_step {u : Fin (a * b) → State} (hper : IsRingPeriodic a u) {k : ℕ} (hk : k < b) :
      (π.centralLTS (a * b)).Tr (sweep u k) (cosetNode u k) (sweep u (k + 1)) := by
    simp only [cosetNode, hk, ↓reduceDIte]
    exact cosetSweep_step ha hb1 π hper (hss.exists_tr u).choose_spec.choose_spec.1 ⟨k, hk⟩
  have hsweep_bad {u : Fin (a * b) → State} (hper : IsRingPeriodic a u) {k : ℕ} (hk : k < b) :
      sweep u k ∉ Legitimate := fun hleg_k => by
    have hmTr : ∀ d ≤ b, ∃ μs, (π.centralLTS (a * b)).MTr (sweep u (b - d)) μs (sweep u b) := by
      intro d
      induction d with
      | zero => exact fun _ => ⟨[], .refl⟩
      | succ d ih =>
        intro hd
        obtain ⟨μs, hmtr⟩ := ih (by omega)
        have htr := hsweep_step hper (k := b - (d + 1)) (by omega)
        exact ⟨_, .stepL (by rwa [show b - (d + 1) + 1 = b - d by omega] at htr) hmtr⟩
    obtain ⟨μs, hmtr⟩ := hmTr (b - k) (Nat.sub_le b k)
    have hdvd := π.card_privilegedSet_dvd_of_isRingPeriodic ha1 hb1 (hsweep_per hper)
    rw [hleg (hss.mTr_mem hleg_k (Nat.sub_sub_self hk.le ▸ hmtr))] at hdvd
    have := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  let PerState := { u : Fin (a * b) → State // IsRingPeriodic a u }
  let seqPer (m : ℕ) : PerState :=
    (fun p : PerState => ⟨sweep p.val b, hsweep_per p.property⟩)^[m]
      ⟨fun _ => Classical.arbitrary State, fun _ _ _ => rfl⟩
  exact not_selfStabilizing_of_block_exec (by omega : 0 < b)
    (fun m k => sweep (seqPer m).val k) (fun m k => cosetNode (seqPer m).val k)
    (fun m _ hk => hsweep_step (seqPer m).property hk)
    (fun m => funext fun j => by simp [sweep, cosetSweep, seqPer, Function.iterate_succ_apply'])
    (fun m _ hk => hsweep_bad (seqPer m).property hk) hss

/-- Scheduler-scoped enabled-move step towards [Dijkstra][Dijkstra1973] (`EWD391`) in the
simultaneous atomic-subset model `π.distLTS`, and not `EWD391`'s fair-command impossibility
endpoint: on a composite ring of size `a * b` (`2 ≤ a`, `2 ≤ b`) over a nonempty state type, no
uniform deterministic ring protocol satisfies `SelfStabilizing (π.distLTS (a * b)) Legitimate` for
any `Legitimate ⊆ π.UniquePrivilege (a * b)`. -/
theorem not_uniform_distEnabledMove_selfStabilizing_composite_ring {State : Type*} [Nonempty State]
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) [NeZero (a * b)]
    (π : UniformRingProtocol State) {Legitimate : Set (Fin (a * b) → State)}
    (hleg : Legitimate ⊆ π.UniquePrivilege (a * b)) :
    ¬ SelfStabilizing (π.distLTS (a * b)) Legitimate := by
  intro hss
  have hno_term_central : ∀ s, ¬ (π.centralLTS (a * b)).IsTerminal s := by
    intro s hterm
    obtain ⟨S, s', hne, hpriv, _⟩ := hss.exists_tr s
    obtain ⟨i, hi⟩ := hne
    exact hterm i (Function.update s i (π.nextVal s i)) ⟨hpriv i hi, rfl⟩
  have hsub : ∀ ⦃s i s'⦄, (π.centralLTS (a * b)).Tr s i s' →
      ∃ S, (π.distLTS (a * b)).Tr s S s' := by
    rintro s i _ ⟨hpriv, rfl⟩
    refine ⟨{i}, Finset.singleton_nonempty i, by simp [hpriv], ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  exact not_uniform_enabledMove_selfStabilizing_composite_ring ha hb π hleg
    (SelfStabilizing.of_subLTS hss hsub hno_term_central)

end Cslib.Distributed.SelfStabilization
