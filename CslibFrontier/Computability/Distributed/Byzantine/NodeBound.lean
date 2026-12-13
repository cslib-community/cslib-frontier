/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# The `3t + 1` node bound for Byzantine agreement

No deterministic synchronous protocol on `n` processes over a nontrivial value domain solves
Byzantine agreement against `t` Byzantine faults when `2 ≤ n ≤ 3t`, for any fixed decision round
`R` [Fischer, Lynch and Merritt, Theorem 1 and §3.1][FischerLynchMerritt1985]. The bound was first
proved by [Pease, Shostak and Lamport, §4][PeaseShostakLamport1980] for interactive consistency.
Protocols whose decision round depends on the run are not covered by `not_solvesByzantineAgreement`
(for finite message types they decide within a uniform bound by König's lemma; see
`CslibFrontier.Computability.Distributed.Byzantine.Basic`), though the underlying state-level
double-cover lemma `SyncProtocol.exists_hexagon_adv` holds simultaneously for all rounds `r` and
therefore also drives approximate agreement and run-dependent partial-synchrony lower bounds.

The proof is the covering argument of Fischer, Lynch and Merritt. Split the processes into groups
`A`, `B`, `C` of at most `t` processes each (`exists_three_partition`). Take two copies of the
network, the first with all inputs `v₀` and the second with all inputs `v₁`, and rewire them so
that every edge between `A` and `C` crosses from one copy to the other; when the groups are single
processes this is the hexagon `A₀ B₀ C₀ A₁ B₁ C₁`. Any two groups of one copy, adjacent in this
network, see exactly what they would see in a run of the original network in which the third group
is faulty and replays the messages of the network (`SyncProtocol.state_eq_coverState`). With `A`
faulty, validity forces `C₀` to decide `v₀`; with `C` faulty, `A₁` decides `v₁`; with `B` faulty,
`A₁` and `C₀` are the correct processes of one run, and agreement fails.

Unlike the source, the middle group `B` may be empty, so the argument also covers `n = 2`, where
it is the familiar two-process scenario. The bound is sharp: for `n ≤ 1` agreement is trivial,
and for `n > 3t` it is solved in `t + 1` rounds
(`CslibFrontier.Computability.Distributed.Byzantine.RecursiveOralMessages`).

## Main results

* `Cslib.Distributed.Byzantine.exists_three_partition`: splits any finite type with
  `2 ≤ |P| ≤ 3t` into three groups of size at most `t` with witnesses in groups `0` and `2`.
* `Cslib.Distributed.Byzantine.SyncProtocol.exists_hexagon_adv`: all-rounds, state-level FLM
  double-cover (hexagon) indistinguishability lemma for any `SyncProtocol`.
* `Cslib.Distributed.Byzantine.SyncProtocol.not_solvesByzantineAgreement_of_partition`: no protocol
  over a nontrivial value domain tolerates `t` faults when the processes split into three groups of
  at most `t`, the first and last nonempty.
* `Cslib.Distributed.Byzantine.SyncProtocol.not_solvesByzantineAgreement`: no protocol over a
  nontrivial value domain tolerates `t` faults when `2 ≤ n ≤ 3t`.
* `Cslib.Distributed.Byzantine.SyncProtocol.not_solvesByzantineAgreement_three`: three processes
  do not tolerate one fault (the hexagon argument).

## References

* [M. J. Fischer, N. A. Lynch, M. Merritt, *Easy impossibility proofs for distributed consensus
  problems*][FischerLynchMerritt1985]
* [M. Pease, R. Shostak, L. Lamport, *Reaching agreement in the presence of
  faults*][PeaseShostakLamport1980]
-/

public section

namespace Cslib.Distributed.Byzantine

/-- Split a finite process type `P` with `2 ≤ Fintype.card P ≤ 3 * t` into three groups of size at
most `t` by residue modulo `3`, with witnesses `a` in group `0` and `c` in group `2`. Group `1`
may be empty (when `Fintype.card P = 2`). -/
theorem exists_three_partition {P : Type*} [Fintype P] {t : ℕ}
    (h2 : 2 ≤ Fintype.card P) (h3 : Fintype.card P ≤ 3 * t) :
    ∃ (g : P → Fin 3) (a c : P),
      (∀ k : Fin 3, ({i | g i = k} : Finset P).card ≤ t) ∧ g a = 0 ∧ g c = 2 := by
  let e := Fintype.equivFin P
  let g : P → Fin 3 := fun i => ⟨2 * (e i : ℕ) % 3, Nat.mod_lt _ (by omega)⟩
  refine ⟨g, e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩, fun k => ?_, by simp [g], by simp [g]⟩
  calc ({i | g i = k} : Finset P).card
        ≤ (Finset.range t).card := Finset.card_le_card_of_injOn (fun i => (e i : ℕ) / 3) ?_ ?_
      _ = t := Finset.card_range t
  · intro i _
    simp only [Finset.coe_range, Set.mem_Iio]
    have := (e i).isLt
    omega
  · intro i hi j hj hij
    apply e.injective
    ext
    have hi' := congrArg Fin.val (Finset.mem_filter.mp hi).2
    have hj' := congrArg Fin.val (Finset.mem_filter.mp hj).2
    dsimp only [g] at hi' hj' hij
    omega

namespace SyncProtocol

variable {P S M : Type*} [DecidableEq P] [Fintype P]

/-- **The FLM double-cover (hexagon) lemma**
[Fischer, Lynch and Merritt, §3.1][FischerLynchMerritt1985]. For any three-group map
`g : P → Fin 3` and inputs `v₀ v₁ : In`, there exist adversary message tables `adv₀`, `adv₁`,
`adv₂` such that in every round `r`:

* every process in group `2` has the same state in the all-`v₀` run (group `0` faulty) as in the
  mixed run `fun j => if g j = 0 then v₁ else v₀` (group `1` faulty);
* every process in group `0` has the same state in the all-`v₁` run (group `2` faulty) as in the
  same mixed run (group `1` faulty). -/
theorem exists_hexagon_adv {In Out : Type*} (π : SyncProtocol P In Out S M)
    (g : P → Fin 3) (v₀ v₁ : In) :
    ∃ adv₀ adv₁ adv₂ : ℕ → P → P → M,
      (∀ r i, g i = 2 →
        π.state {j | g j = 0} adv₀ (fun _ => v₀) r i =
          π.state {j | g j = 1} adv₁ (fun j => if g j = 0 then v₁ else v₀) r i) ∧
      (∀ r i, g i = 0 →
        π.state {j | g j = 2} adv₂ (fun _ => v₁) r i =
          π.state {j | g j = 1} adv₁ (fun j => if g j = 0 then v₁ else v₀) r i) := by
  -- The double cover: node `(i, b)` runs process `i` on `v₁` if `b` else `v₀`, and edges between
  -- groups `0` and `2` cross between the two copies.
  let val : Bool → In := fun b => if b then v₁ else v₀
  let cross : P → P → Bool := fun i j => decide ((g i = 0 ∧ g j = 2) ∨ (g i = 2 ∧ g j = 0))
  let nbr : P × Bool → P → P × Bool := fun p j => (j, p.2 ^^ cross p.1 j)
  let cover := π.coverState Prod.fst (fun p => val p.2) nbr
  let adv : (P → Bool) → ℕ → P → P → M := fun σ r j i =>
    π.send r j (cover r (nbr (i, σ i) j)) i
  have hmem : ∀ k j, j ∉ ({i | g i = k} : Finset P) ↔ g j ≠ k := by grind
  have key : ∀ (k : Fin 3) (σ : P → Bool) (x : P → In),
      (∀ i, g i ≠ k → val (σ i) = x i) →
      (∀ i j, g i ≠ k → g j ≠ k → (σ i ^^ cross i j) = σ j) →
      ∀ r i, g i ≠ k → π.state {j | g j = k} (adv σ) x r i = cover r (i, σ i) :=
    fun k σ x hx hσ r i hi =>
      π.state_eq_coverState Prod.fst (fun p => val p.2) nbr _ (adv σ) x (fun i => (i, σ i))
        (fun _ _ => rfl) (fun i hi => hx i ((hmem k i).1 hi))
        (fun i hi j hj => Prod.ext rfl (hσ i j ((hmem k i).1 hi) ((hmem k j).1 hj)))
        (fun _ _ _ _ _ => rfl) r i ((hmem k i).2 hi)
  have hfin : ∀ u v : Fin 3, u ≠ 1 → v ≠ 1 →
      (decide (u = 0) ^^ decide ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))) = decide (v = 0) := by
    decide
  have h₁ := key 1 (fun j => decide (g j = 0)) (fun j => if g j = 0 then v₁ else v₀)
    (fun i _ => by by_cases hi : g i = 0 <;> simp [val, hi])
    (fun i j hi hj => hfin _ _ hi hj)
  refine ⟨adv (fun _ => false), adv (fun j => decide (g j = 0)), adv (fun _ => true), ?_, ?_⟩
  · intro r i hi
    have h₀ := key 0 (fun _ => false) (fun _ => v₀) (fun _ _ => rfl)
      (fun i j hi hj => by simp [cross, hi, hj]) r i (by simp [hi])
    exact h₀.trans ((h₁ r i (by simp [hi])).trans (by simp [hi])).symm
  · intro r i hi
    have h₂ := key 2 (fun _ => true) (fun _ => v₁) (fun _ _ => rfl)
      (fun i j hi hj => by simp [cross, hi, hj]) r i (by simp [hi])
    exact h₂.trans ((h₁ r i (by simp [hi])).trans (by simp [hi])).symm

/-- **The covering argument** [Fischer, Lynch and Merritt, §3.1][FischerLynchMerritt1985]. If the
processes split, by `g`, into three groups of at most `t` processes, the first containing `a` and
the last containing `c`, then no protocol over a nontrivial value domain `V` solves Byzantine
agreement against `t` faults, for any fixed decision round `R`. The middle group may be empty. -/
theorem not_solvesByzantineAgreement_of_partition {V : Type*} [Nontrivial V]
    (π : SyncProtocol P V V S M) {t R : ℕ} (g : P → Fin 3)
    (hcard : ∀ k, ({i | g i = k} : Finset P).card ≤ t) {a c : P} (ha : g a = 0) (hc : g c = 2) :
    ¬ π.SolvesByzantineAgreement t R := by
  intro h
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  obtain ⟨adv₀, adv₁, adv₂, hst₂, hst₀⟩ := π.exists_hexagon_adv g v₀ v₁
  have hmem : ∀ k j, j ∉ ({i | g i = k} : Finset P) ↔ g j ≠ k := by grind
  have h₀ := h.validity _ (hcard 0) adv₀ (fun _ => v₀) v₀ (fun _ _ => rfl)
    c ((hmem 0 c).2 (by simp [hc]))
  have h₂ := h.validity _ (hcard 2) adv₂ (fun _ => v₁) v₁ (fun _ _ => rfl)
    a ((hmem 2 a).2 (by simp [ha]))
  have h₁ := h.agreement _ (hcard 1) adv₁ (fun j => if g j = 0 then v₁ else v₀)
    c ((hmem 1 c).2 (by simp [hc])) a ((hmem 1 a).2 (by simp [ha]))
  simp only [decision] at h₀ h₁ h₂
  rw [← hst₂ R c hc, ← hst₀ R a ha, h₀, h₂] at h₁
  exact hne h₁

/-- **No Byzantine agreement with `n ≤ 3t` processes**
[Fischer, Lynch and Merritt, Theorem 1][FischerLynchMerritt1985]: a protocol on `n` processes over
a nontrivial value domain `V` with `2 ≤ n ≤ 3t` does not solve Byzantine agreement against `t`
faults, for any fixed decision round `R`. Protocols whose decision round depends on the run are
not covered; for finite message types this loses nothing (König's lemma). -/
theorem not_solvesByzantineAgreement {V : Type*} [Nontrivial V]
    (π : SyncProtocol P V V S M) {t R : ℕ} (h2 : 2 ≤ Fintype.card P)
    (h3 : Fintype.card P ≤ 3 * t) : ¬ π.SolvesByzantineAgreement t R := by
  obtain ⟨g, a, c, hcard, ha, hc⟩ := exists_three_partition h2 h3
  exact π.not_solvesByzantineAgreement_of_partition g hcard ha hc

/-- **The hexagon argument** [Fischer, Lynch and Merritt, §3.1][FischerLynchMerritt1985]: three
processes do not solve Byzantine agreement over a nontrivial value domain `V` against one fault,
for any fixed decision round `R`. -/
theorem not_solvesByzantineAgreement_three {V S M : Type*} [Nontrivial V]
    (π : SyncProtocol (Fin 3) V V S M) (R : ℕ) :
    ¬ π.SolvesByzantineAgreement 1 R :=
  π.not_solvesByzantineAgreement_of_partition (t := 1) id (by decide) (a := 0) (c := 2) rfl rfl

end SyncProtocol

end Cslib.Distributed.Byzantine
