/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.CNF.ImplicationChain
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# The propositional induction principle in polynomial calculus and Nullstellensatz

The `n`-step propositional induction principle `IND_{n+1}` ([BussPitassi1998], §2, p. 3) asserts
over `n + 1` Boolean variables `x₀, …, xₙ` that `x₀` holds, each `xᵢ` implies `xᵢ₊₁`
(`0 ≤ i < n`), and `¬xₙ` holds (`Cslib.Logic.PL.CNF.inductionCNF`). Its Boolean polynomial
translation `(CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R` gives the
equations `1 - X 0 = 0`, `X i * (1 - X (i + 1)) = 0`, `X n = 0`, and `X i ^ 2 - X i = 0`.

This module establishes the tight `O(1)` vs. `Θ(log n)` degree separation between dynamic
polynomial calculus (`PC`) and static Nullstellensatz (`NS`) over every nontrivial commutative
ring `R` (generalizing the arbitrary-field statements of [BussPitassi1998]):

* **Exact dynamic PC degree threshold (`2`):** forward propagation refutes `CNF.inductionCNF n` in
  degree `2` over every commutative ring (`Cslib.Logic.PL.PC.refutableInDegree_inductionCNF`),
  using zero Boolean axioms, while over any nontrivial commutative ring and `n ≥ 1` no degree-`1`
  PC refutation exists (`Cslib.Logic.PL.PC.refutableInDegree_inductionCNF_iff`).
* **Static Nullstellensatz logarithmic upper bound** (Theorem 1 of [BussPitassi1998], §4.1, p. 6):
  recursive midpoint bisection refutes `CNF.inductionCNF n` over every commutative ring in
  `NS.degree` at most `Nat.clog 2 n + 1` for `n ≥ 2` (and `2` for `n = 1`, `1` for `n = 0`),
  using zero Boolean axioms (`Cslib.Logic.PL.NS.refutableInDegree_inductionCNF`). Because
  [BussPitassi1998] measures multiplier degree `maxᵢ deg(Qᵢ)` while `Cslib.Logic.PL.NS.degree`
  measures `maxᵢ (deg(Pᵢ) + deg(Qᵢ))`, an `NS.degree` bound of `⌈log₂ n⌉ + 1` corresponds to
  multiplier degree at most `⌈log₂ n⌉` (indeed `⌈log₂ n⌉ - 1` on degree-2 axioms).
* **Characteristic-free static Nullstellensatz logarithmic lower bound** (Theorem 4 of
  [BussPitassi1998], §4.2, p. 7): a self-contained reversible 1D-chain pebbling `2 ^ q`
  reachability bound induces a characteristic-free linear functional (Nullstellensatz design)
  ruling out every static Nullstellensatz refutation of `NS.degree` at most `Nat.log 2 n` for all
  `n ≥ 1` over every nontrivial commutative ring
  (`Cslib.Logic.PL.NS.not_refutableInDegree_inductionCNF`).
* **Exact power-of-two static NS threshold:** for every `k ≥ 1`, the upper and lower bounds meet
  at `n = 2 ^ k`, pinning static Nullstellensatz refutability in degree `d` to `k + 1 ≤ d`
  (`Cslib.Logic.PL.NS.refutableInDegree_inductionCNF_pow_two_iff`).

## Main definitions

* `Cslib.Logic.PL.CNF.inductionCNF`: the `n`-step propositional induction contradiction on
  `Fin (n + 1)`, built from `Cslib.Logic.PL.CNF.implicationChain`.

## Main results

* `Cslib.Logic.PL.CNF.not_satisfiable_inductionCNF`: `CNF.inductionCNF n` is unsatisfiable.
* `Cslib.Logic.PL.PC.refutableInDegree_inductionCNF`,
  `Cslib.Logic.PL.PC.refutableInDegree_inductionCNF_iff`: exact PC degree threshold `2` for
  `n ≥ 1`.
* `Cslib.Logic.PL.NS.refutableInDegree_inductionCNF`: static NS degree upper bound
  `Nat.clog 2 n + 1` for `n ≥ 2` (Theorem 1 of [BussPitassi1998]).
* `Cslib.Logic.PL.NS.not_refutableInDegree_inductionCNF`: characteristic-free static NS degree
  lower bound `> Nat.log 2 n` for `n ≥ 1` (Theorem 4 of [BussPitassi1998]).
* `Cslib.Logic.PL.NS.refutableInDegree_inductionCNF_pow_two_iff`: exact `k + 1` static NS degree
  threshold at `n = 2 ^ k` (`k ≥ 1`).

## References

* [S. R. Buss, T. Pitassi, *Good Degree Bounds on Nullstellensatz Refutations of the Induction
  Principle*][BussPitassi1998]
-/

open MvPolynomial Cslib.Logic.PL.Algebraic

namespace Cslib.Logic.PL

/-! ### The propositional induction principle CNF and its Boolean polynomials -/

/-- The `n`-step propositional induction principle contradiction (`IND_{n+1}` of
[BussPitassi1998], §2, p. 3) over `n + 1` variables: `x₀`, the implication chain `xᵢ → xᵢ₊₁`
(`0 ≤ i < n`) from `Cslib.Logic.PL.CNF.implicationChain`, and `¬xₙ`. -/
@[expose] public def CNF.inductionCNF (n : ℕ) : CNF (Fin (n + 1)) :=
  [[(0, true)]] ++ CNF.implicationChain (List.finRange (n + 1)) ++ [[(Fin.last n, false)]]

/-- The `n`-step propositional induction principle is unsatisfiable. -/
public theorem CNF.not_satisfiable_inductionCNF (n : ℕ) : ¬ (CNF.inductionCNF n).Satisfiable := by
  rintro ⟨σ, hσ⟩
  simp only [CNF.inductionCNF, CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
    Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hσ
  obtain ⟨⟨h0, hchain⟩, hn⟩ := hσ
  rw [CNF.eval_implicationChain] at hchain
  have hprop : ∀ k : ℕ, (hk : k ≤ n) → σ ⟨k, by omega⟩ = true := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      exact hchain (⟨k, by omega⟩, ⟨k + 1, by omega⟩)
        (by
          rw [List.consecutivePairs, List.mem_iff_getElem]
          refine ⟨k, ?_, ?_⟩
          · simp only [List.length_zip, List.length_finRange, List.length_tail, Nat.add_sub_cancel]
            omega
          · simp only [List.getElem_zip, List.getElem_finRange, List.getElem_tail, Prod.mk.injEq]
            exact ⟨Fin.ext rfl, Fin.ext rfl⟩)
        (ih (by omega))
  have hlast : σ (Fin.last n) = true := hprop n le_rfl
  simp [hlast] at hn

section Axioms

variable {R : Type*} [CommRing R]

private theorem mem_consecutivePairs_finRange {n : ℕ} {a b : Fin (n + 1)} :
    (a, b) ∈ (List.finRange (n + 1)).consecutivePairs ↔ b.val = a.val + 1 := by
  rw [List.consecutivePairs, List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, hget⟩
    simp only [List.length_zip, List.length_finRange, List.length_tail, Nat.add_sub_cancel] at hk
    simp only [List.getElem_zip, List.getElem_finRange, List.getElem_tail, Prod.mk.injEq] at hget
    rw [← hget.1, ← hget.2]
    rfl
  · intro hab
    refine ⟨a.val, ?_, ?_⟩
    · simp only [List.length_zip, List.length_finRange, List.length_tail, Nat.add_sub_cancel]
      omega
    · simp only [List.getElem_zip, List.getElem_finRange, List.getElem_tail, Prod.mk.injEq]
      exact ⟨Fin.ext rfl, Fin.ext hab.symm⟩

private theorem toBoolPoly_source (n : ℕ) :
    Clause.toBoolPoly R ([(0, true)] : Clause (Fin (n + 1))) = 1 - X 0 := by
  simp [Literal.truthPoly]

private theorem toBoolPoly_sink (n : ℕ) :
    Clause.toBoolPoly R ([(Fin.last n, false)] : Clause (Fin (n + 1))) = X (Fin.last n) := by
  simp [Literal.truthPoly]

private theorem toBoolPoly_step {n : ℕ} (a b : Fin (n + 1)) :
    Clause.toBoolPoly R (Clause.imp [a] b) = X a * (1 - X b) := by
  simp [Clause.imp, Clause.impLits, Literal.truthPoly, Std.Sat.Literal.negate]

private theorem source_mem_inductionPolys (n : ℕ) :
    (1 - X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ∈
      (CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R := by
  refine List.mem_append_left _ (List.mem_map.2 ⟨[(0, true)], ?_, toBoolPoly_source n⟩)
  simp [CNF.inductionCNF]

private theorem sink_mem_inductionPolys (n : ℕ) :
    (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ∈
      (CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R := by
  refine List.mem_append_left _ (List.mem_map.2 ⟨[(Fin.last n, false)], ?_, toBoolPoly_sink n⟩)
  simp [CNF.inductionCNF]

private theorem step_mem_inductionPolys {n : ℕ} {a b : Fin (n + 1)} (hab : b.val = a.val + 1) :
    (X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R) ∈
      (CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R := by
  refine List.mem_append_left _ (List.mem_map.2 ⟨Clause.imp [a] b, ?_, toBoolPoly_step a b⟩)
  simp only [CNF.inductionCNF, CNF.implicationChain, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨(a, b), mem_consecutivePairs_finRange.2 hab, rfl⟩)

private theorem mem_inductionPolys_cases {n : ℕ} {f : MvPolynomial (Fin (n + 1)) R}
    (hf : f ∈ (CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) :
    f = 1 - X 0 ∨ f = X (Fin.last n) ∨
      (∃ a b : Fin (n + 1), b.val = a.val + 1 ∧ f = X a * (1 - X b)) ∨
      (∃ v : Fin (n + 1), f = boolAxiom v) := by
  rcases List.mem_append.1 hf with hcnf | hbool
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcnf
    simp only [CNF.inductionCNF, CNF.implicationChain, List.mem_append, List.mem_singleton,
      List.mem_map] at hc
    rcases hc with (rfl | ⟨⟨a, b⟩, hab, rfl⟩) | rfl
    · exact Or.inl (toBoolPoly_source n)
    · exact Or.inr (Or.inr (Or.inl
        ⟨a, b, mem_consecutivePairs_finRange.1 hab, toBoolPoly_step a b⟩))
    · exact Or.inr (Or.inl (toBoolPoly_sink n))
  · obtain ⟨v, hv⟩ := mem_boolAxioms.1 hbool
    exact Or.inr (Or.inr (Or.inr ⟨v, hv.symm⟩))

private theorem totalDegree_X_le {V : Type*} (v : V) :
    (X v : MvPolynomial V R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_one_sub_X_le {V : Type*} (v : V) :
    ((1 - X v : MvPolynomial V R)).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega) (totalDegree_X_le v))

private theorem totalDegree_step_le {n : ℕ} (a b : Fin (n + 1)) :
    ((X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R)).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le a) (totalDegree_one_sub_X_le b))

private theorem totalDegree_step_eq_two [Nontrivial R] {n : ℕ} {a b : Fin (n + 1)}
    (hab : b.val = a.val + 1) :
    ((X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R)).totalDegree = 2 := by
  have hne : a ≠ b := fun h => by subst h; omega
  refine le_antisymm (totalDegree_step_le a b) ?_
  let m : Fin (n + 1) →₀ ℕ := Finsupp.single a 1 + Finsupp.single b 1
  have hcoeff : ((X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R)).coeff m = -1 := by
    have hne_single : Finsupp.single a 1 ≠ m := by
      intro h
      have := congrArg (fun f => f b) h
      simp [m, hne.symm] at this
    rw [mul_sub, mul_one, show (X a - X a * X b : MvPolynomial (Fin (n + 1)) R).coeff m =
        (X a).coeff m - (X a * X b).coeff m from rfl]
    rw [X, coeff_monomial, ite_eq_right hne_single, zero_sub]
    rw [show (monomial (Finsupp.single a 1) (1 : R) * X b) = monomial m 1 by
      simp [m, X, monomial_mul_monomial]]
    simp
  have hmem : m ∈ ((X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R)).support :=
    mem_support_iff.2 (by rw [hcoeff]; exact neg_ne_zero.2 one_ne_zero)
  have hdeg : m.degree = 2 := by
    simp [m]
  exact hdeg ▸ le_totalDegree hmem

end Axioms

/-! ### Exact dynamic polynomial calculus degree threshold (`2`) -/

section PCBounds

variable {R : Type*} [CommRing R]

private theorem pc_derive_one_sub_X (n : ℕ) :
    ∀ k : ℕ, (hk : k ≤ n) →
      ∃ ls, PC.IsProof ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) ls ∧
        PC.degree ls ≤ 2 ∧ (1 - X ⟨k, by omega⟩ : MvPolynomial (Fin (n + 1)) R) ∈ ls := by
  let F := (CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[1 - X 0], PC.IsProof.mem PC.IsProof.nil (source_mem_inductionPolys n), ?_,
      List.mem_cons_self⟩
    rw [PC.degree_le_iff]
    intro p hp
    rcases List.mem_singleton.1 hp with rfl
    exact (totalDegree_one_sub_X_le _).trans (by omega)
  | succ k ih =>
    intro hk
    obtain ⟨ls, hls, hdeg, hmem⟩ := ih (by omega)
    let a : Fin (n + 1) := ⟨k, by omega⟩
    let b : Fin (n + 1) := ⟨k + 1, by omega⟩
    have h1 : PC.IsProof F ((X b * (1 - X a)) :: ls) := PC.IsProof.mulVar b hls hmem
    have h2 : PC.IsProof F ((C (1 : R) * (1 - X a) + C (-1 : R) * (X b * (1 - X a))) ::
        (X b * (1 - X a)) :: ls) :=
      PC.IsProof.linear 1 (-1) h1 (List.mem_cons_of_mem _ hmem) List.mem_cons_self
    have h3 : PC.IsProof F ((X a * (1 - X b)) ::
        (C (1 : R) * (1 - X a) + C (-1 : R) * (X b * (1 - X a))) :: (X b * (1 - X a)) :: ls) :=
      PC.IsProof.mem h2 (step_mem_inductionPolys (a := a) (b := b) rfl)
    have h4 : PC.IsProof F
        ((C (1 : R) * (C (1 : R) * (1 - X a) + C (-1 : R) * (X b * (1 - X a))) +
          C (1 : R) * (X a * (1 - X b))) :: (X a * (1 - X b)) ::
          (C (1 : R) * (1 - X a) + C (-1 : R) * (X b * (1 - X a))) :: (X b * (1 - X a)) :: ls) :=
      PC.IsProof.linear 1 1 h3 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    have heq : C (1 : R) * (C (1 : R) * (1 - X a) + C (-1 : R) * (X b * (1 - X a))) +
        C (1 : R) * (X a * (1 - X b)) = (1 - X b : MvPolynomial (Fin (n + 1)) R) := by
      simp only [map_one, map_neg, one_mul, neg_mul]; ring
    rw [heq] at h4
    refine ⟨_, h4, ?_, List.mem_cons_self⟩
    rw [PC.degree_le_iff] at hdeg ⊢
    have hXb := totalDegree_X_le (R := R) b
    have h1a := totalDegree_one_sub_X_le (R := R) a
    have h1b := totalDegree_one_sub_X_le (R := R) b
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | hp
    · exact h1b.trans (by omega)
    · exact totalDegree_step_le a b
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; omega)
      · exact (totalDegree_mul _ _).trans (by
          rw [totalDegree_C, zero_add]; exact (totalDegree_mul _ _).trans (by omega))
    · exact (totalDegree_mul _ _).trans (by omega)
    · exact hdeg p hp

/-- Dynamic polynomial calculus refutes the `n`-step induction principle in constant degree `2`
over every commutative ring `R`, without using any Boolean axioms. -/
public theorem PC.refutableInDegree_inductionCNF (n : ℕ) :
    PC.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) 2 := by
  let F := (CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R
  obtain ⟨ls, hls, hdeg, hmem⟩ := pc_derive_one_sub_X (R := R) n n le_rfl
  have h1 : PC.IsProof F (X (Fin.last n) :: ls) :=
    PC.IsProof.mem hls (sink_mem_inductionPolys n)
  have h2 : PC.IsProof F ((C (1 : R) * (1 - X (Fin.last n)) + C (1 : R) * X (Fin.last n)) ::
      X (Fin.last n) :: ls) :=
    PC.IsProof.linear 1 1 h1 (List.mem_cons_of_mem _ hmem) List.mem_cons_self
  have heq : C (1 : R) * (1 - X (Fin.last n)) + C (1 : R) * X (Fin.last n) =
      (1 : MvPolynomial (Fin (n + 1)) R) := by
    simp only [map_one, one_mul]; ring
  rw [heq] at h2
  refine ⟨_, h2, List.mem_cons_self, ?_⟩
  rw [PC.degree_le_iff] at hdeg ⊢
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | rfl | hp
  · simp
  · exact (totalDegree_X_le _).trans (by omega)
  · exact hdeg p hp

/-- Over any nontrivial commutative ring, the `n`-step induction principle (`n ≥ 1`) has no
degree-`1` polynomial calculus refutation: every step axiom has degree `2`, so only `1 - X 0`,
`X n`, and Boolean axioms can appear, and all of them vanish at `x₀ = 1, x₁ = … = xₙ = 0`. -/
public theorem PC.not_refutableInDegree_one_inductionCNF [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    ¬ PC.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) 1 := by
  rintro ⟨ls, hls, h1, hdeg⟩
  let σ : Fin (n + 1) → R := fun i => if i.val = 0 then 1 else 0
  have heval : ∀ {ls}, PC.IsProof
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) ls →
      PC.degree ls ≤ 1 → ∀ p ∈ ls, eval σ p = 0 := by
    intro ls hls
    induction hls with
    | nil => intro _ p hp; simp at hp
    | mem _ hf ih =>
      intro hdeg p hp
      rw [PC.degree_le_iff] at hdeg
      have hsub : PC.degree _ ≤ 1 :=
        PC.degree_le_iff.2 fun r hr => hdeg r (List.mem_cons_of_mem _ hr)
      rcases List.mem_cons.1 hp with rfl | hp
      · have hp1 : p.totalDegree ≤ 1 := hdeg p List.mem_cons_self
        rcases mem_inductionPolys_cases hf with rfl | rfl | ⟨a, b, hab, rfl⟩ | ⟨v, rfl⟩
        · simp [σ]
        · simp [σ, Fin.last, show n ≠ 0 by omega]
        · have := totalDegree_step_eq_two (R := R) hab; omega
        · by_cases hv : v.val = 0 <;> simp [boolAxiom, σ]
      · exact ih hsub p hp
    | linear a b _ hp hq ih =>
      intro hdeg r hr
      rw [PC.degree_le_iff] at hdeg
      have hsub : PC.degree _ ≤ 1 :=
        PC.degree_le_iff.2 fun s hs => hdeg s (List.mem_cons_of_mem _ hs)
      rcases List.mem_cons.1 hr with rfl | hr
      · simp [ih hsub _ hp, ih hsub _ hq]
      · exact ih hsub r hr
    | mulVar v _ hp ih =>
      intro hdeg r hr
      rw [PC.degree_le_iff] at hdeg
      have hsub : PC.degree _ ≤ 1 :=
        PC.degree_le_iff.2 fun s hs => hdeg s (List.mem_cons_of_mem _ hs)
      rcases List.mem_cons.1 hr with rfl | hr
      · simp [ih hsub _ hp]
      · exact ih hsub r hr
  have h0 := heval hls hdeg 1 h1
  simp at h0

/-- **Exact dynamic PC degree threshold for the induction principle:** for `n ≥ 1` over any
nontrivial commutative ring `R`, `CNF.inductionCNF n` is PC-refutable in degree `d` iff `2 ≤ d`. -/
public theorem PC.refutableInDegree_inductionCNF_iff [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) {d : ℕ} :
    PC.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) d ↔ 2 ≤ d := by
  constructor
  · intro h
    by_contra hlt
    exact PC.not_refutableInDegree_one_inductionCNF hn (h.mono (List.Subset.refl _) (by omega))
  · intro hd
    exact (PC.refutableInDegree_inductionCNF n).mono (List.Subset.refl _) hd

end PCBounds

/-! ### Static Nullstellensatz logarithmic upper bound (Buss–Pitassi 1998, Theorem 1) -/

section NSUpperBound

variable {R : Type*} [CommRing R]

private def NSDerivable {V : Type*} (F : List (MvPolynomial V R)) (d : ℕ)
    (q : MvPolynomial V R) : Prop :=
  ∃ P, NS.IsProof F P q ∧ NS.degree F P ≤ d

private theorem NSDerivable.mono {V : Type*} {F : List (MvPolynomial V R)} {d₁ d₂ : ℕ}
    {q : MvPolynomial V R} (hd : d₁ ≤ d₂) (h : NSDerivable F d₁ q) : NSDerivable F d₂ q := by
  obtain ⟨P, hP, hdeg⟩ := h
  exact ⟨P, hP, hdeg.trans hd⟩

private theorem NSDerivable.mem {V : Type*} {F : List (MvPolynomial V R)} {d : ℕ}
    {f : MvPolynomial V R} (hf : f ∈ F) (hdeg : f.totalDegree ≤ d) : NSDerivable F d f := by
  classical
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
  refine ⟨Pi.single i 1, NS.IsProof.single F i, NS.degree_le_iff.2 fun j hj => ?_⟩
  have hji : j = i := by
    by_contra hne
    exact hj (Pi.single_eq_of_ne hne 1)
  subst hji
  simpa [Pi.single_eq_same] using hdeg

private theorem NSDerivable.add {V : Type*} {F : List (MvPolynomial V R)} {d : ℕ}
    {p q : MvPolynomial V R} (hp : NSDerivable F d p) (hq : NSDerivable F d q) :
    NSDerivable F d (p + q) := by
  obtain ⟨P, hP, hdegP⟩ := hp
  obtain ⟨Q, hQ, hdegQ⟩ := hq
  refine ⟨fun i => P i + Q i, hP.add hQ, NS.degree_le_iff.2 fun i hi => ?_⟩
  rw [NS.degree_le_iff] at hdegP hdegQ
  by_cases hPi : P i = 0
  · rw [hPi, zero_add] at hi ⊢; exact hdegQ i hi
  · by_cases hQi : Q i = 0
    · rw [hQi, add_zero] at hi ⊢; exact hdegP i hi
    · exact (Nat.add_le_add_left (totalDegree_add _ _) _).trans
        (by have := hdegP i hPi; have := hdegQ i hQi; omega)

private theorem NSDerivable.mul_left {V : Type*} {F : List (MvPolynomial V R)} {d k : ℕ}
    {p q : MvPolynomial V R} (hp : p.totalDegree ≤ k) (hq : NSDerivable F d q) :
    NSDerivable F (d + k) (p * q) := by
  obtain ⟨Q, hQ, hdegQ⟩ := hq
  refine ⟨fun i => p * Q i, hQ.mul_left p, NS.degree_le_iff.2 fun i hi => ?_⟩
  have hQi : Q i ≠ 0 := right_ne_zero_of_mul hi
  have := (NS.degree_le_iff.1 hdegQ) i hQi
  have := totalDegree_mul p (Q i)
  omega

private theorem nsDerivable_step_interval (n : ℕ) :
    ∀ k : ℕ, ∀ a b : Fin (n + 1), a.val < b.val → b.val - a.val ≤ 2 ^ k →
      NSDerivable ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) (k + 2)
        (X a * (1 - X b)) := by
  intro k
  induction k with
  | zero =>
    intro a b hab hle
    have hstep : b.val = a.val + 1 := by simp only [pow_zero] at hle; omega
    exact NSDerivable.mem (step_mem_inductionPolys hstep) (totalDegree_step_le a b)
  | succ k ih =>
    intro a b hab hle
    by_cases hsmall : b.val - a.val ≤ 2 ^ k
    · exact (ih a b hab hsmall).mono (by omega)
    · let m : Fin (n + 1) := ⟨a.val + 2 ^ k, by omega⟩
      have hleft := ih a m (by dsimp [m]; have := Nat.one_le_pow k 2 (by decide); omega)
        (by dsimp [m]; omega)
      have hright := ih m b (by dsimp [m]; omega)
        (by dsimp [m]; rw [Nat.pow_succ] at hle; omega)
      have h1 := hleft.mul_left (totalDegree_one_sub_X_le b)
      have h2 := hright.mul_left (totalDegree_X_le a)
      have hcomb := (h1.add h2).mono (by omega : (k + 2) + 1 ≤ (k + 1) + 2)
      have hid : (1 - X b) * (X a * (1 - X m)) + X a * (X m * (1 - X b)) =
          (X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R) := by ring
      rwa [hid] at hcomb

private theorem nsDerivable_one_sub_X (n : ℕ) :
    ∀ k : ℕ, ∀ b : Fin (n + 1), b.val ≤ 2 ^ k →
      NSDerivable ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) (k + 2)
        (1 - X b) := by
  intro k
  induction k with
  | zero =>
    intro b hb
    by_cases hb0 : b.val = 0
    · have h0 : b = 0 := Fin.ext hb0
      subst h0
      exact NSDerivable.mem (source_mem_inductionPolys n)
        ((totalDegree_one_sub_X_le _).trans (by omega))
    · have hb1 : b.val = 1 := by simp only [pow_zero] at hb; omega
      have hsrc : NSDerivable _ 1 (1 - X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) :=
        NSDerivable.mem (source_mem_inductionPolys n) (totalDegree_one_sub_X_le _)
      have h1 := hsrc.mul_left (totalDegree_one_sub_X_le b)
      have h2 := nsDerivable_step_interval (R := R) n 0 0 b (by simp [hb1]) (by simp [hb1])
      have hcomb := h1.add h2
      have hid : (1 - X b) * (1 - X (0 : Fin (n + 1))) + X 0 * (1 - X b) =
          (1 - X b : MvPolynomial (Fin (n + 1)) R) := by ring
      rwa [hid] at hcomb
  | succ k ih =>
    intro b hb
    by_cases hsmall : b.val ≤ 2 ^ k
    · exact (ih b hsmall).mono (by omega)
    · let m : Fin (n + 1) := ⟨2 ^ k, by omega⟩
      have hleft := (ih m le_rfl).mul_left (totalDegree_one_sub_X_le b)
      have hright := (nsDerivable_step_interval (R := R) n k m b (by dsimp [m]; omega)
        (by dsimp [m]; rw [Nat.pow_succ] at hb; omega)).mono (by omega : k + 2 ≤ (k + 2) + 1)
      have hcomb := (hleft.add hright).mono (by omega : (k + 2) + 1 ≤ (k + 1) + 2)
      have hid : (1 - X b) * (1 - X m) + X m * (1 - X b) =
          (1 - X b : MvPolynomial (Fin (n + 1)) R) := by ring
      rwa [hid] at hcomb

private theorem nsDerivable_X (n : ℕ) :
    ∀ k : ℕ, ∀ a : Fin (n + 1), n - a.val ≤ 2 ^ k →
      NSDerivable ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) (k + 2)
        (X a) := by
  intro k
  induction k with
  | zero =>
    intro a ha
    by_cases han : a.val = n
    · have hlast : a = Fin.last n := Fin.ext han
      subst hlast
      exact NSDerivable.mem (sink_mem_inductionPolys n) ((totalDegree_X_le _).trans (by omega))
    · have hstep := nsDerivable_step_interval (R := R) n 0 a (Fin.last n)
        (by simp [Fin.last]; omega) (by simp [Fin.last] at ha ⊢; omega)
      have hsink : NSDerivable _ 1 (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) :=
        NSDerivable.mem (sink_mem_inductionPolys n) (totalDegree_X_le _)
      have h2 := hsink.mul_left (totalDegree_X_le a)
      have hcomb := hstep.add h2
      have hid : X a * (1 - X (Fin.last n)) + X a * X (Fin.last n) =
          (X a : MvPolynomial (Fin (n + 1)) R) := by ring
      rwa [hid] at hcomb
  | succ k ih =>
    intro a ha
    by_cases hsmall : n - a.val ≤ 2 ^ k
    · exact (ih a hsmall).mono (by omega)
    · let m : Fin (n + 1) := ⟨n - 2 ^ k, by omega⟩
      have hstep := (nsDerivable_step_interval (R := R) n k a m (by dsimp [m]; omega)
        (by dsimp [m]; rw [Nat.pow_succ] at ha; omega)).mono (by omega : k + 2 ≤ (k + 2) + 1)
      have hright := (ih m (by dsimp [m]; omega)).mul_left (totalDegree_X_le a)
      have hcomb := (hstep.add hright).mono (by omega : (k + 2) + 1 ≤ (k + 1) + 2)
      have hid : X a * (1 - X m) + X a * X m = (X a : MvPolynomial (Fin (n + 1)) R) := by ring
      rwa [hid] at hcomb

/-- **Theorem 1 of [BussPitassi1998]** (§4.1, p. 6): for `n ≥ 2`, the `n`-step induction principle
admits a static Nullstellensatz refutation of `NS.degree` at most `Nat.clog 2 n + 1` over every
commutative ring `R`, without using any Boolean axioms. -/
public theorem NS.refutableInDegree_inductionCNF {n : ℕ} (hn : 2 ≤ n) :
    NS.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) (Nat.clog 2 n + 1) := by
  have hclog : 1 ≤ Nat.clog 2 n := by
    by_contra hlt
    have hc0 : Nat.clog 2 n = 0 := by omega
    have hpow := Nat.le_pow_clog (by decide : 1 < 2) n
    rw [hc0, pow_zero] at hpow
    omega
  let k := Nat.clog 2 n - 1
  have hk_pow : n ≤ 2 * 2 ^ k := by
    have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    rwa [show Nat.clog 2 n = k + 1 by omega, Nat.pow_succ'] at hpow
  let m : Fin (n + 1) := ⟨n / 2, by omega⟩
  have h1 := nsDerivable_one_sub_X (R := R) n k m (by dsimp [m]; omega)
  have h2 := nsDerivable_X (R := R) n k m (by dsimp [m]; omega)
  have hcomb := h1.add h2
  have hid : (1 - X m) + X m = (1 : MvPolynomial (Fin (n + 1)) R) := by ring
  rw [hid, show k + 2 = Nat.clog 2 n + 1 by omega] at hcomb
  exact hcomb

end NSUpperBound

/-! ### Reversible 1D-chain pebbling and characteristic-free NS lower bound (Theorem 4) -/

section NSLowerBound

/-- One reversible pebbling transition on positive indices with pebble capacity at most `q`:
place or remove `1` unconditionally, or place/remove `i + 1` (`1 ≤ i`) while `i` holds a pebble. -/
private def ValidHStep (q : ℕ) (A B : Finset ℕ) : Prop :=
  A.card ≤ q ∧ B.card ≤ q ∧
    ((B = insert 1 A ∨ A = insert 1 B) ∨
      ∃ i : ℕ, 1 ≤ i ∧ ((i ∈ A ∧ B = insert (i + 1) A) ∨ (i ∈ B ∧ A = insert (i + 1) B)))

private theorem validHStep_symm {q : ℕ} {A B : Finset ℕ} (h : ValidHStep q A B) :
    ValidHStep q B A := by
  rcases h with ⟨hA, hB, (h1 | h1) | ⟨i, hi, (hs | hs)⟩⟩
  · exact ⟨hB, hA, Or.inl (Or.inr h1)⟩
  · exact ⟨hB, hA, Or.inl (Or.inl h1)⟩
  · exact ⟨hB, hA, Or.inr ⟨i, hi, Or.inr hs⟩⟩
  · exact ⟨hB, hA, Or.inr ⟨i, hi, Or.inl hs⟩⟩

/-- Reachability from `∅` in reversible 1D-chain pebbling of capacity `q`. -/
private inductive ReachH (q : ℕ) : Finset ℕ → Prop
  | empty : ReachH q ∅
  | step {A B : Finset ℕ} : ReachH q A → ValidHStep q A B → ReachH q B

private theorem reachH_iff_of_step {q : ℕ} {A B : Finset ℕ} (h : ValidHStep q A B) :
    ReachH q A ↔ ReachH q B :=
  ⟨fun hA => ReachH.step hA h, fun hB => ReachH.step hB (validHStep_symm h)⟩

private theorem reachH_card_le {q : ℕ} {T : Finset ℕ} (h : ReachH q T) : T.card ≤ q := by
  cases h with
  | empty => simp
  | step _ hs => exact hs.2.1

private theorem reachH_to_seq {q : ℕ} {T : Finset ℕ} (h : ReachH q T) :
    ∃ (len : ℕ) (cfg : ℕ → Finset ℕ),
      cfg 0 = ∅ ∧ cfg len = T ∧
      (∀ k ≤ len, (cfg k).card ≤ q) ∧
      (∀ k < len, ValidHStep q (cfg k) (cfg (k + 1))) := by
  induction h with
  | empty => exact ⟨0, fun _ => ∅, rfl, rfl, fun _ _ => by simp, fun _ hk => by omega⟩
  | @step A B _ hs ih =>
    obtain ⟨len, cfg, h0, hend, hcard, hstep⟩ := ih
    refine ⟨len + 1, fun k => if k ≤ len then cfg k else B, by simp [h0], by simp, ?_, ?_⟩
    · intro k hk
      dsimp only
      split_ifs with hkle
      · exact hcard k hkle
      · exact hs.2.1
    · intro k hk
      dsimp only
      by_cases hlt : k < len
      · simp [show k ≤ len by omega, show k + 1 ≤ len by omega, hstep k hlt]
      · have hkeq : k = len := by omega
        subst hkeq
        simpa [hend] using hs

private theorem exists_last_pred {P : ℕ → Prop} :
    ∀ n : ℕ, P 0 → ¬ P n → ∃ t < n, P t ∧ ∀ j, t < j → j ≤ n → ¬ P j := by
  classical
  intro n
  induction n with
  | zero => intro h0 hn; exact absurd h0 hn
  | succ n ih =>
    intro h0 hsn
    by_cases hn : P n
    · exact ⟨n, Nat.lt_succ_self n, hn, fun j hj1 hj2 => by
        have : j = n + 1 := by omega
        subst this; exact hsn⟩
    · obtain ⟨t, ht, hPt, hmax⟩ := ih h0 hn
      refine ⟨t, Nat.lt_succ_of_lt ht, hPt, fun j hj1 hj2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hj2 with rfl | hlt
      · exact hsn
      · exact hmax j hj1 (Nat.lt_succ_iff.1 hlt)

private theorem card_filter_le_pred {S : Finset ℕ} {P : ℕ → Prop} [DecidablePred P] {q : ℕ}
    (hcard : S.card ≤ q + 1) (hwit : ∃ y ∈ S, ¬ P y) : (S.filter P).card ≤ q := by
  rcases hwit with ⟨y, hyS, hny⟩
  have hsub : S.filter P ⊆ S.erase y := fun z hz => by
    rcases Finset.mem_filter.1 hz with ⟨hzS, hPz⟩
    exact Finset.mem_erase.2 ⟨fun hzy => hny (hzy ▸ hPz), hzS⟩
  have := Finset.card_erase_of_mem hyS
  exact (Finset.card_le_card hsub).trans (by omega)

private theorem validHStep_filter_le {q m : ℕ} {A B : Finset ℕ}
    (h1m : 1 ≤ m) (hA : (A.filter (· ≤ m)).card ≤ q) (hB : (B.filter (· ≤ m)).card ≤ q)
    (hs : ValidHStep (q + 1) A B) :
    A.filter (· ≤ m) = B.filter (· ≤ m) ∨ ValidHStep q (A.filter (· ≤ m)) (B.filter (· ≤ m)) := by
  have filt_ins_le (S : Finset ℕ) (x : ℕ) (hx : x ≤ m) :
      (insert x S).filter (· ≤ m) = insert x (S.filter (· ≤ m)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hzm⟩ => h.imp id (⟨·, hzm⟩),
      fun h => h.elim (fun hzx => ⟨Or.inl hzx, hzx ▸ hx⟩) fun ⟨hz, hzm⟩ => ⟨Or.inr hz, hzm⟩⟩
  have filt_ins_gt (S : Finset ℕ) (x : ℕ) (hx : m < x) :
      (insert x S).filter (· ≤ m) = S.filter (· ≤ m) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hzm⟩ => ⟨h.resolve_left (by omega), hzm⟩, fun ⟨hz, hzm⟩ => ⟨Or.inr hz, hzm⟩⟩
  rcases hs.2.2 with (rfl | rfl) | ⟨i, hi, (⟨hiA, rfl⟩ | ⟨hiB, rfl⟩)⟩
  · exact Or.inr ⟨hA, hB, Or.inl (Or.inl (filt_ins_le A 1 h1m))⟩
  · exact Or.inr ⟨hA, hB, Or.inl (Or.inr (filt_ins_le B 1 h1m))⟩
  · by_cases him : i + 1 ≤ m
    · exact Or.inr ⟨hA, hB, Or.inr ⟨i, hi, Or.inl ⟨Finset.mem_filter.2 ⟨hiA, by omega⟩,
        filt_ins_le A (i + 1) him⟩⟩⟩
    · exact Or.inl (filt_ins_gt A (i + 1) (by omega)).symm
  · by_cases him : i + 1 ≤ m
    · exact Or.inr ⟨hA, hB, Or.inr ⟨i, hi, Or.inr ⟨Finset.mem_filter.2 ⟨hiB, by omega⟩,
        filt_ins_le B (i + 1) him⟩⟩⟩
    · exact Or.inl (filt_ins_gt B (i + 1) (by omega))

private theorem validHStep_shift_gt {q m : ℕ} {A B : Finset ℕ}
    (h1m : 1 ≤ m)
    (hA : ((A.filter (m < ·)).image (· - m)).card ≤ q)
    (hB : ((B.filter (m < ·)).image (· - m)).card ≤ q)
    (hs : ValidHStep (q + 1) A B) :
    (A.filter (m < ·)).image (· - m) = (B.filter (m < ·)).image (· - m) ∨
      ValidHStep q ((A.filter (m < ·)).image (· - m)) ((B.filter (m < ·)).image (· - m)) := by
  let g (S : Finset ℕ) : Finset ℕ := (S.filter (m < ·)).image (· - m)
  have g_ins_le (S : Finset ℕ) (x : ℕ) (hx : x ≤ m) : g (insert x S) = g S := by
    dsimp only [g]; congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hmz⟩ => ⟨h.resolve_left (by omega), hmz⟩, fun ⟨hz, hmz⟩ => ⟨Or.inr hz, hmz⟩⟩
  have g_ins_gt (S : Finset ℕ) (x : ℕ) (hx : m < x) : g (insert x S) = insert (x - m) (g S) := by
    have hfilt : (insert x S).filter (m < ·) = insert x (S.filter (m < ·)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h, hmz⟩ => h.imp id (⟨·, hmz⟩),
        fun h => h.elim (fun hzx => ⟨Or.inl hzx, hzx ▸ hx⟩) fun ⟨hz, hmz⟩ => ⟨Or.inr hz, hmz⟩⟩
    dsimp only [g]
    rw [hfilt, Finset.image_insert]
  change g A = g B ∨ ValidHStep q (g A) (g B)
  rcases hs.2.2 with (rfl | rfl) | ⟨i, hi, (⟨hiA, rfl⟩ | ⟨hiB, rfl⟩)⟩
  · exact Or.inl (g_ins_le A 1 h1m).symm
  · exact Or.inl (g_ins_le B 1 h1m)
  · by_cases him : i + 1 ≤ m
    · exact Or.inl (g_ins_le A (i + 1) him).symm
    · by_cases heq : i = m
      · subst i
        exact Or.inr ⟨hA, hB, Or.inl (Or.inl (by
          rw [g_ins_gt A (m + 1) (by omega), Nat.add_sub_cancel_left]))⟩
      · exact Or.inr ⟨hA, hB, Or.inr ⟨i - m, by omega, Or.inl ⟨Finset.mem_image.2
          ⟨i, Finset.mem_filter.2 ⟨hiA, by omega⟩, rfl⟩, by
            rw [g_ins_gt A (i + 1) (by omega), show i + 1 - m = i - m + 1 by omega]⟩⟩⟩
  · by_cases him : i + 1 ≤ m
    · exact Or.inl (g_ins_le B (i + 1) him)
    · by_cases heq : i = m
      · subst i
        exact Or.inr ⟨hA, hB, Or.inl (Or.inr (by
          rw [g_ins_gt B (m + 1) (by omega), Nat.add_sub_cancel_left]))⟩
      · exact Or.inr ⟨hA, hB, Or.inr ⟨i - m, by omega, Or.inr ⟨Finset.mem_image.2
          ⟨i, Finset.mem_filter.2 ⟨hiB, by omega⟩, rfl⟩, by
            rw [g_ins_gt B (i + 1) (by omega), show i + 1 - m = i - m + 1 by omega]⟩⟩⟩

private theorem last_below_step_mem_and_card {q m : ℕ} {A B : Finset ℕ}
    (h1m : 1 ≤ m) (hA : ∀ z ∈ A, z ≤ m) (hB : ∃ y ∈ B, m < y) (hs : ValidHStep (q + 1) A B) :
    m ∈ A ∧ A.card ≤ q := by
  obtain ⟨y, hyB, hym⟩ := hB
  rcases hs.2.2 with (rfl | hAB) | ⟨i, _, (⟨hiA, rfl⟩ | ⟨_, hAB⟩)⟩
  · rcases Finset.mem_insert.1 hyB with rfl | hmem
    · omega
    · exact absurd (hA y hmem) (by omega)
  · exact absurd (hA y (hAB ▸ Finset.mem_insert_of_mem hyB)) (by omega)
  · rcases Finset.mem_insert.1 hyB with rfl | hmem
    · have him : i = m := by have := hA i hiA; omega
      subst i
      have hnotm : m + 1 ∉ A := fun h => absurd (hA (m + 1) h) (by omega)
      have := Finset.card_insert_of_notMem hnotm
      have := hs.2.1
      exact ⟨hiA, by omega⟩
    · exact absurd (hA y hmem) (by omega)
  · exact absurd (hA y (hAB ▸ Finset.mem_insert_of_mem hyB)) (by omega)

private theorem reachH_filter_le_of_empty {q m len t0 t : ℕ} {cfg : ℕ → Finset ℕ}
    (h1m : 1 ≤ m) (ht0 : t0 < t) (ht : t ≤ len)
    (hcard : ∀ k ≤ len, (cfg k).card ≤ q + 1)
    (hstep : ∀ k < len, ValidHStep (q + 1) (cfg k) (cfg (k + 1)))
    (hP0 : ∀ z ∈ cfg t0, z ≤ m) (hcard0 : (cfg t0).card ≤ q)
    (hgt : ∀ k, t0 < k → k ≤ len → ∃ y ∈ cfg k, m < y)
    (hempty : (cfg t).filter (· ≤ m) = ∅) : ReachH q (cfg t0) := by
  have hrev : ∀ j ≤ t - t0, ReachH q ((cfg (t - j)).filter (· ≤ m)) := by
    intro j
    induction j with
    | zero => intro _; simpa [hempty] using ReachH.empty
    | succ j ih =>
      intro hj
      set idx := t - (j + 1)
      have hprev := ih (by omega)
      have hfa : ((cfg idx).filter (· ≤ m)).card ≤ q := by
        by_cases h0 : idx = t0
        · rw [h0, Finset.filter_true_of_mem hP0]; exact hcard0
        · obtain ⟨y, hy, hym⟩ := hgt idx (by omega) (by omega)
          exact card_filter_le_pred (hcard idx (by omega)) ⟨y, hy, by omega⟩
      have hfb : ((cfg (idx + 1)).filter (· ≤ m)).card ≤ q := by
        obtain ⟨y, hy, hym⟩ := hgt (idx + 1) (by omega) (by omega)
        exact card_filter_le_pred (hcard (idx + 1) (by omega)) ⟨y, hy, by omega⟩
      have hfstep := validHStep_filter_le h1m hfa hfb (hstep idx (by omega))
      rw [show idx + 1 = t - j by omega] at hfstep
      rcases hfstep with heq | hsq
      · rw [heq]; exact hprev
      · exact (reachH_iff_of_step hsq).2 hprev
  have h0 := hrev (t - t0) le_rfl
  rwa [show t - (t - t0) = t0 by omega, Finset.filter_true_of_mem hP0] at h0

private theorem reachH_shift_gt {q m len t0 : ℕ} {cfg : ℕ → Finset ℕ}
    (h1m : 1 ≤ m) (ht0 : t0 ≤ len)
    (hcard : ∀ k ≤ len, (cfg k).card ≤ q + 1)
    (hstep : ∀ k < len, ValidHStep (q + 1) (cfg k) (cfg (k + 1)))
    (hP0 : ∀ z ∈ cfg t0, z ≤ m)
    (hstay : ∀ k, t0 < k → k ≤ len → ∃ y ∈ cfg k, y ≤ m) :
    ReachH q (((cfg len).filter (m < ·)).image (· - m)) := by
  let g (S : Finset ℕ) : Finset ℕ := (S.filter (m < ·)).image (· - m)
  have hg_card (k : ℕ) (hk1 : t0 ≤ k) (hk2 : k ≤ len) : (g (cfg k)).card ≤ q := by
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
    · have hem : (cfg t0).filter (m < ·) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun z hz => Nat.not_lt.2 (hP0 z hz)
      simp [g, hem]
    · obtain ⟨y, hy, hym⟩ := hstay k hlt hk2
      exact Finset.card_image_le.trans (card_filter_le_pred (P := (m < ·)) (hcard k hk2)
        ⟨y, hy, Nat.not_lt.2 hym⟩)
  have hfwd : ∀ j ≤ len - t0, ReachH q (g (cfg (t0 + j))) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hem : (cfg t0).filter (m < ·) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun z hz => Nat.not_lt.2 (hP0 z hz)
      simpa [g, hem] using ReachH.empty
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hgstep := validHStep_shift_gt h1m (hg_card (t0 + j) (by omega) (by omega))
        (hg_card (t0 + j + 1) (by omega) (by omega)) (hstep (t0 + j) (by omega))
      rw [show t0 + (j + 1) = t0 + j + 1 by omega]
      rcases hgstep with heq | hsq
      · dsimp only [g] at heq ⊢
        rw [← heq]
        exact hprev
      · exact ReachH.step hprev hsq
  simpa [show t0 + (len - t0) = len by omega] using hfwd (len - t0) le_rfl

/-- **Reversible 1D-chain pebbling height bound:** every configuration reachable from `∅` with
capacity `q` contains only indices strictly smaller than `2 ^ q`. -/
private theorem reversiblePebble_bound :
    ∀ (q : ℕ) (T : Finset ℕ), ReachH q T → ∀ x ∈ T, x < 2 ^ q := by
  intro q
  induction q with
  | zero =>
    intro T hT x hx
    have h0 : T = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (reachH_card_le hT))
    subst h0; simp at hx
  | succ q ih =>
    intro T hT x hx
    by_contra hnot
    let m : ℕ := 2 ^ q
    have h1m : 1 ≤ m := Nat.one_le_pow q 2 (by decide)
    have hpow : 2 ^ (q + 1) = 2 * m := by rw [Nat.pow_succ']
    obtain ⟨len, cfg, h0, hend, hcard, hstep⟩ := reachH_to_seq hT
    classical
    let P (k : ℕ) : Prop := ∀ z ∈ cfg k, z ≤ m
    have hP0 : P 0 := fun z hz => by simp [h0] at hz
    have hPlast : ¬ P len := fun h => by have := h x (hend ▸ hx); omega
    obtain ⟨t0, ht0, hPt0, hmax⟩ := exists_last_pred len hP0 hPlast
    have hgt (k : ℕ) (hk1 : t0 < k) (hk2 : k ≤ len) : ∃ y ∈ cfg k, m < y := by
      by_contra hnone; push Not at hnone; exact hmax k hk1 hk2 hnone
    obtain ⟨hm_in, hcard0⟩ := last_below_step_mem_and_card h1m hPt0
      (hgt (t0 + 1) (Nat.lt_succ_self t0) (by omega)) (hstep t0 ht0)
    by_cases hdrop : ∃ t, t0 < t ∧ t ≤ len ∧ (cfg t).filter (· ≤ m) = ∅
    · obtain ⟨t, ht1, ht2, hempty⟩ := hdrop
      have hreach := reachH_filter_le_of_empty h1m ht1 ht2 hcard hstep hPt0 hcard0 hgt hempty
      have := ih (cfg t0) hreach m hm_in
      omega
    · have hstay (k : ℕ) (hk1 : t0 < k) (hk2 : k ≤ len) : ∃ y ∈ cfg k, y ≤ m := by
        by_contra hnone; push Not at hnone
        exact hdrop ⟨k, hk1, hk2,
          Finset.filter_eq_empty_iff.2 fun z hz => Nat.not_le.2 (hnone z hz)⟩
      have hreach := reachH_shift_gt h1m (Nat.le_of_lt ht0) hcard hstep hPt0 hstay
      rw [hend] at hreach
      have hmem : x - m ∈ (T.filter (m < ·)).image (· - m) :=
        Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, by omega⟩, rfl⟩
      have := ih _ hreach (x - m) hmem
      omega

section Design

variable {R : Type*} [CommRing R]

private def monomSet {n : ℕ} (μ : Fin (n + 1) →₀ ℕ) : Finset ℕ :=
  (μ.support.image Fin.val).erase 0

/-- Characteristic-free Nullstellensatz design functional for `IND_{n+1}`: evaluates a polynomial
by summing coefficients over monomials whose positive-variable support is reachable in reversible
pebbling of capacity `d`. -/
private noncomputable def designEval (n d : ℕ) (p : MvPolynomial (Fin (n + 1)) R) : R :=
  open Classical in
  ∑ μ ∈ p.support, if ReachH d (monomSet μ) then p.coeff μ else 0

private theorem designEval_eq_sum_of_subset {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) R}
    {s : Finset (Fin (n + 1) →₀ ℕ)} (hs : p.support ⊆ s) :
    designEval n d p =
      open Classical in ∑ μ ∈ s, if ReachH d (monomSet μ) then p.coeff μ else 0 := by
  classical
  exact Finset.sum_subset hs fun μ _ hμ => by simp [notMem_support_iff.1 hμ]

private theorem designEval_add (n d : ℕ) (p q : MvPolynomial (Fin (n + 1)) R) :
    designEval n d (p + q) = designEval n d p + designEval n d q := by
  classical
  rw [designEval_eq_sum_of_subset support_add,
    designEval_eq_sum_of_subset Finset.subset_union_left,
    designEval_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [show (p + q).coeff μ = p.coeff μ + q.coeff μ from rfl]
  split_ifs <;> simp

private theorem designEval_sub (n d : ℕ) (p q : MvPolynomial (Fin (n + 1)) R) :
    designEval n d (p - q) = designEval n d p - designEval n d q := by
  have h := designEval_add n d (p - q) q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem designEval_sum {ι : Type*} (n d : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin (n + 1)) R) :
    designEval n d (∑ i ∈ s, f i) = ∑ i ∈ s, designEval n d (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [designEval]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, designEval_add, ih, Finset.sum_insert hi]

private theorem designEval_monomial (n d : ℕ) (μ : Fin (n + 1) →₀ ℕ) (c : R) :
    designEval n d (monomial μ c) = open Classical in if ReachH d (monomSet μ) then c else 0 := by
  classical
  by_cases hc : c = 0
  · simp [hc, designEval]
  · simp [designEval, support_monomial, hc]

private theorem designEval_one (n d : ℕ) :
    designEval n d (1 : MvPolynomial (Fin (n + 1)) R) = 1 := by
  classical
  rw [show (1 : MvPolynomial (Fin (n + 1)) R) = monomial 0 1 from rfl, designEval_monomial]
  have h0 : monomSet (0 : Fin (n + 1) →₀ ℕ) = ∅ := by simp [monomSet]
  rw [h0, ite_eq_left ReachH.empty]

private theorem designEval_mul_eq_sum (n d : ℕ) (g P : MvPolynomial (Fin (n + 1)) R) :
    designEval n d (g * P) =
      ∑ μ ∈ P.support, designEval n d (g * monomial μ (P.coeff μ)) := by
  conv_lhs => rw [P.as_sum, Finset.mul_sum, designEval_sum]

private theorem designEval_boolAxiom_mul (n d : ℕ) (v : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) R) :
    designEval n d (boolAxiom v * P) = 0 := by
  classical
  rw [designEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [boolAxiom, sub_mul, designEval_sub]
  have h2 : (X v ^ 2 : MvPolynomial (Fin (n + 1)) R) * monomial μ (P.coeff μ) =
      monomial (Finsupp.single v 2 + μ) (P.coeff μ) := by
    simp [X_pow_eq_monomial, monomial_mul_monomial]
  have h1 : (X v : MvPolynomial (Fin (n + 1)) R) * monomial μ (P.coeff μ) =
      monomial (Finsupp.single v 1 + μ) (P.coeff μ) := by
    simp [X, monomial_mul_monomial]
  have hsupp : (Finsupp.single v 2 + μ).support = (Finsupp.single v 1 + μ).support := by
    ext i
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hiv : v = i <;> simp [hiv]
  rw [h2, h1, designEval_monomial, designEval_monomial]
  have hset : monomSet (Finsupp.single v 2 + μ) = monomSet (Finsupp.single v 1 + μ) := by
    simp [monomSet, hsupp]
  rw [hset, sub_self]

private theorem designEval_source_mul (n d : ℕ) (P : MvPolynomial (Fin (n + 1)) R) :
    designEval n d ((1 - X 0) * P) = 0 := by
  classical
  rw [designEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [sub_mul, one_mul, designEval_sub]
  have h1 : (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) * monomial μ (P.coeff μ) =
      monomial (Finsupp.single 0 1 + μ) (P.coeff μ) := by
    simp [X, monomial_mul_monomial]
  have hset : monomSet (Finsupp.single 0 1 + μ) = monomSet μ := by
    ext k
    simp only [monomSet, Finset.mem_erase, Finset.mem_image, Finsupp.mem_support_iff,
      Finsupp.add_apply, Finsupp.single_apply]
    refine and_congr_right fun hk0 => exists_congr fun i => and_congr_left fun hik => ?_
    have hi0 : (0 : Fin (n + 1)) ≠ i := fun h => hk0 (h ▸ hik).symm
    simp [hi0]
  rw [h1, designEval_monomial, designEval_monomial, hset, sub_self]

private theorem designEval_sink_mul {n d : ℕ} (hpow : 2 ^ d ≤ n)
    (P : MvPolynomial (Fin (n + 1)) R) :
    designEval n d (X (Fin.last n) * P) = 0 := by
  classical
  rw [designEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  have h1 : (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) * monomial μ (P.coeff μ) =
      monomial (Finsupp.single (Fin.last n) 1 + μ) (P.coeff μ) := by
    simp [X, monomial_mul_monomial]
  rw [h1, designEval_monomial]
  have hnot : ¬ ReachH d (monomSet (Finsupp.single (Fin.last n) 1 + μ)) := fun hreach => by
    have h1n : 1 ≤ n := (Nat.one_le_pow d 2 (by decide)).trans hpow
    have hmem : n ∈ monomSet (Finsupp.single (Fin.last n) 1 + μ) :=
      Finset.mem_erase.2 ⟨by omega, Finset.mem_image.2 ⟨Fin.last n,
        Finsupp.mem_support_iff.2 (by simp), rfl⟩⟩
    have := reversiblePebble_bound d _ hreach n hmem
    omega
  exact ite_eq_right hnot

private theorem monomSet_add_single {n : ℕ} (v : Fin (n + 1)) (hv : 1 ≤ v.val)
    (μ : Fin (n + 1) →₀ ℕ) :
    monomSet (Finsupp.single v 1 + μ) = insert v.val (monomSet μ) := by
  ext k
  simp only [monomSet, Finset.mem_erase, Finset.mem_image, Finset.mem_insert,
    Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
  constructor
  · rintro ⟨hk0, i, hi, rfl⟩
    by_cases hvi : v = i
    · exact Or.inl (congrArg Fin.val hvi).symm
    · exact Or.inr ⟨hk0, i, by simpa [hvi] using hi, rfl⟩
  · rintro (rfl | ⟨hk0, i, hi, rfl⟩)
    · exact ⟨by omega, v, by simp, rfl⟩
    · refine ⟨hk0, i, ?_, rfl⟩
      by_cases hvi : v = i <;> simp [hvi, hi]

private theorem designEval_step_mul {n d : ℕ} {a b : Fin (n + 1)} (hab : b.val = a.val + 1)
    {P : MvPolynomial (Fin (n + 1)) R} (hdeg : P.totalDegree + 2 ≤ d) :
    designEval n d (X a * (1 - X b) * P) = 0 := by
  classical
  rw [designEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have h1 : (X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R) * monomial μ (P.coeff μ) =
      monomial (Finsupp.single a 1 + μ) (P.coeff μ) -
      monomial (Finsupp.single b 1 + (Finsupp.single a 1 + μ)) (P.coeff μ) := by
    rw [mul_sub, mul_one, sub_mul]
    congr 1
    · simp [X, monomial_mul_monomial]
    · rw [mul_assoc, mul_left_comm (X a) (X b)]
      simp [X, monomial_mul_monomial]
  rw [h1, designEval_sub, designEval_monomial, designEval_monomial]
  have hcard_μ : (monomSet μ).card ≤ d - 2 := by
    have h1 : (monomSet μ).card ≤ μ.support.card :=
      (Finset.card_erase_le).trans Finset.card_image_le
    have h2 : μ.support.card ≤ μ.degree := by
      change μ.support.card ≤ ∑ i ∈ μ.support, μ i
      simpa using Finset.sum_le_sum (s := μ.support) (f := fun _ => 1) (g := fun i => μ i)
        fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
    have h3 : μ.degree ≤ P.totalDegree := le_totalDegree hμ
    omega
  set A := monomSet (Finsupp.single a 1 + μ)
  set B := monomSet (Finsupp.single b 1 + (Finsupp.single a 1 + μ))
  have hB_eq : B = insert b.val A := monomSet_add_single b (by omega) _
  have hA_card : A.card ≤ d - 1 := by
    by_cases ha0 : a.val = 0
    · have ha : a = 0 := Fin.ext ha0
      have hset : A = monomSet μ := by
        subst ha; ext k
        simp only [A, monomSet, Finset.mem_erase, Finset.mem_image, Finsupp.mem_support_iff,
          Finsupp.add_apply, Finsupp.single_apply]
        refine and_congr_right fun hk0 => exists_congr fun i => and_congr_left fun hik => ?_
        have hi0 : (0 : Fin (n + 1)) ≠ i := fun h => hk0 (h ▸ hik).symm
        simp [hi0]
      rw [hset]
      omega
    · rw [show A = insert a.val (monomSet μ) from monomSet_add_single a (by omega) μ]
      exact (Finset.card_insert_le _ _).trans (by omega)
  have hB_card : B.card ≤ d := by
    rw [hB_eq]; exact (Finset.card_insert_le _ _).trans (by omega)
  have hstep : ValidHStep d A B := by
    refine ⟨by omega, hB_card, ?_⟩
    by_cases ha0 : a.val = 0
    · exact Or.inl (Or.inl (by rw [hB_eq, hab, ha0]))
    · have haA : a.val ∈ A := by
        rw [show A = insert a.val (monomSet μ) from monomSet_add_single a (by omega) μ]
        exact Finset.mem_insert_self _ _
      exact Or.inr ⟨a.val, by omega, Or.inl ⟨haA, by rw [hB_eq, hab]⟩⟩
  simp only [reachH_iff_of_step hstep, sub_self]

/-- **Theorem 4 of [BussPitassi1998]** (§4.2, p. 7, induction-principle lower bound): over any
nontrivial commutative ring `R`, the `n`-step induction principle (`n ≥ 1`) has no static
Nullstellensatz refutation of `NS.degree` at most `Nat.log 2 n`. -/
public theorem NS.not_refutableInDegree_inductionCNF [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    ¬ NS.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) (Nat.log 2 n) := by
  rintro ⟨P, hP, hdeg⟩
  set d := Nat.log 2 n
  have hpow : 2 ^ d ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hzero : designEval n d (1 : MvPolynomial (Fin (n + 1)) R) = 0 := by
    rw [← hP, designEval_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hPi : P i = 0
    · simp [hPi, designEval]
    · have hdi := (NS.degree_le_iff.1 hdeg) i hPi
      rcases mem_inductionPolys_cases (List.get_mem _ i) with
        heq | heq | ⟨a, b, hab, heq⟩ | ⟨v, heq⟩
      · rw [heq]; exact designEval_source_mul n d (P i)
      · rw [heq]; exact designEval_sink_mul hpow (P i)
      · rw [heq] at hdi ⊢
        rw [totalDegree_step_eq_two (R := R) hab] at hdi
        exact designEval_step_mul hab (by omega)
      · rw [heq]; exact designEval_boolAxiom_mul n d v (P i)
  rw [designEval_one] at hzero
  exact one_ne_zero hzero

/-- **Exact power-of-two static Nullstellensatz degree threshold for the induction principle:**
for every `k ≥ 1` and every nontrivial commutative ring `R`, `CNF.inductionCNF (2 ^ k)` has a
static Nullstellensatz refutation of `NS.degree` at most `d` iff `k + 1 ≤ d`. -/
public theorem NS.refutableInDegree_inductionCNF_pow_two_iff [Nontrivial R] {k : ℕ} (hk : 1 ≤ k)
    {d : ℕ} :
    NS.RefutableInDegree
      ((CNF.inductionCNF (2 ^ k)).toBoolPolys R ++ boolAxioms (Fin (2 ^ k + 1)) R) d ↔
        k + 1 ≤ d := by
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  constructor
  · intro h
    by_contra hlt
    have hle : d ≤ Nat.log 2 (2 ^ k) := by
      rw [Nat.log_pow (by decide)]; omega
    exact NS.not_refutableInDegree_inductionCNF (by omega) (h.mono (List.Subset.refl _) hle)
  · intro hd
    have hub := NS.refutableInDegree_inductionCNF (R := R) h2
    rw [Nat.clog_pow 2 k (by decide)] at hub
    exact hub.mono (List.Subset.refl _) hd

end Design

end NSLowerBound

end Cslib.Logic.PL
