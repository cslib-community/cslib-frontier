/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.CNF.ImplicationChain
import CslibFrontier.Computability.Pebbling.ReversiblePath
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# The propositional induction principle in polynomial calculus and Nullstellensatz

The `n`-step propositional induction principle `IND_{n+1}` ([BussPitassi1998], §2, p. 3) asserts
over `n + 1` Boolean variables `x₀, …, xₙ` that `x₀` holds, each `xᵢ` implies `xᵢ₊₁`
(`0 ≤ i < n`), and `¬xₙ` holds (`Cslib.Logic.PL.CNF.inductionCNF`). Its Boolean polynomial
translation `(CNF.inductionCNF n).toBoolPolys R` consists of `1 - X 0`, `X i * (1 - X (i + 1))`
for `0 ≤ i < n`, and `X n`, matching equations (1)–(3) of [BussPitassi1998], §2, p. 3, and
appending `boolAxioms (Fin (n + 1)) R` adds the Boolean axioms `X i ^ 2 - X i` (equation (4)).

This module establishes the tight `O(1)` vs. `Θ(log n)` degree separation between dynamic
polynomial calculus (`PC`) and static Nullstellensatz (`NS`) over every nontrivial commutative
ring `R` (generalizing the arbitrary-field statements of [BussPitassi1998]):

* **Exact dynamic PC degree threshold (`2`):** forward propagation refutes
  `(CNF.inductionCNF n).toBoolPolys R` in degree `2` over every commutative ring without Boolean
  axioms (`Cslib.Logic.PL.PC.refutableInDegree_inductionCNF`), while over any nontrivial
  commutative ring and `n ≥ 1` no degree-`1` PC refutation exists even with Boolean axioms
  (`Cslib.Logic.PL.PC.refutableInDegree_inductionCNF_iff`).
* **Static Nullstellensatz logarithmic upper bound** (Theorem 1 of [BussPitassi1998], §4.1, p. 6):
  recursive midpoint bisection refutes `(CNF.inductionCNF n).toBoolPolys R` over every commutative
  ring in `NS.degree` at most `Nat.clog 2 n + 1` for `n ≥ 2` without Boolean axioms
  (`Cslib.Logic.PL.NS.refutableInDegree_inductionCNF`). Because [BussPitassi1998] measures
  multiplier degree `maxᵢ deg(Qᵢ)` while `Cslib.Logic.PL.NS.degree` measures
  `maxᵢ (deg(Pᵢ) + deg(Qᵢ))`, an `NS.degree` bound of `Nat.clog 2 n + 1` implies multiplier degree
  at most `Nat.clog 2 n` (at most `Nat.clog 2 n - 1` on degree-`2` axioms). The hypothesis `2 ≤ n`
  is necessary because `n = 1` (`IND₂`) requires `NS.degree = 2` (multiplier degree `1`), whereas
  `Nat.clog 2 1 = 0`.
* **Characteristic-free static Nullstellensatz logarithmic lower bound** (`IND_{n+1}` consequence
  of Theorem 4 of [BussPitassi1998], §4.2, p. 7; the `NEARPHP_N` half of Theorem 4 is not
  formalized): Bennett's reversible path-pebbling lower bound
  (`Cslib.Pebbling.add_two_le_of_reversiblePebbleGame_pathDigraph_mTr` from
  `CslibFrontier.Computability.Pebbling.ReversiblePath`) induces a characteristic-free linear
  functional (Nullstellensatz design) ruling out every static Nullstellensatz refutation of
  `(CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R` of `NS.degree` at most
  `Nat.log 2 n` for all `n ≥ 1` over every nontrivial commutative ring
  (`Cslib.Logic.PL.NS.not_refutableInDegree_inductionCNF`). Compared to Buss–Pitassi's `NEARPHP_N`
  / block-respecting design lower bound (`⌊log₂(n + 1)⌋ - 1` multiplier degree for `IND_{n+1}`),
  the reversible path-pebbling proof matches or strengthens the bound whenever `n + 1` is not a
  power of `2`, and is weaker by `1` whenever `n = 2 ^ k - 1` (`k ≥ 2`), where
  `Nat.log 2 n = k - 1 < k = Nat.log 2 (n + 1)`.
* **Exact power-of-two static NS threshold:** for every `k ≥ 1`, the upper and lower bounds meet
  at `n = 2 ^ k`, pinning static Nullstellensatz refutability in degree `d` to `k + 1 ≤ d`
  (`Cslib.Logic.PL.NS.refutableInDegree_inductionCNF_pow_two_iff`).

## Main definitions

* `Cslib.Logic.PL.CNF.inductionCNF`: the `n`-step propositional induction contradiction on
  `Fin (n + 1)`, built from `Cslib.Logic.PL.CNF.implicationChain`.

## Main results

* `Cslib.Logic.PL.CNF.not_satisfiable_inductionCNF`: `CNF.inductionCNF n` is unsatisfiable.
* `Cslib.Logic.PL.PC.refutableInDegree_inductionCNF`,
  `Cslib.Logic.PL.PC.refutableInDegree_inductionCNF_iff`: degree-`2` Boolean-axiom-free PC
  refutation and exact PC degree threshold `2` for `n ≥ 1`.
* `Cslib.Logic.PL.NS.refutableInDegree_inductionCNF`: Boolean-axiom-free static NS degree upper
  bound `Nat.clog 2 n + 1` for `n ≥ 2` (Theorem 1 of [BussPitassi1998]).
* `Cslib.Logic.PL.NS.not_refutableInDegree_inductionCNF`: characteristic-free static NS degree
  lower bound `> Nat.log 2 n` for `n ≥ 1` (`IND_{n+1}` lower bound of Theorem 4 of
  [BussPitassi1998]).
* `Cslib.Logic.PL.NS.refutableInDegree_inductionCNF_pow_two_iff`: exact `k + 1` static NS degree
  threshold at `n = 2 ^ k` (`k ≥ 1`).

## References

* [S. R. Buss, T. Pitassi, *Good Degree Bounds on Nullstellensatz Refutations of the Induction
  Principle*][BussPitassi1998]
-/

open MvPolynomial Cslib.Logic.PL.Algebraic Cslib.Pebbling

namespace Cslib.Logic.PL

/-! ### The propositional induction principle CNF and its Boolean polynomials -/

/-- The `n`-step propositional induction principle contradiction (`IND_{n+1}` of
[BussPitassi1998], §2, p. 3) over `n + 1` variables: `x₀`, the implication chain `xᵢ → xᵢ₊₁`
(`0 ≤ i < n`) from `Cslib.Logic.PL.CNF.implicationChain`, and `¬xₙ`. -/
@[expose] public def CNF.inductionCNF (n : ℕ) : CNF (Fin (n + 1)) :=
  [[(0, true)]] ++ CNF.implicationChain (List.finRange (n + 1)) ++ [[(Fin.last n, false)]]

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

private theorem source_mem_toBoolPolys (n : ℕ) :
    (1 - X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ∈
      (CNF.inductionCNF n).toBoolPolys R := by
  refine List.mem_map.2 ⟨[(0, true)], ?_, toBoolPoly_source n⟩
  simp [CNF.inductionCNF]

private theorem sink_mem_toBoolPolys (n : ℕ) :
    (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ∈
      (CNF.inductionCNF n).toBoolPolys R := by
  refine List.mem_map.2 ⟨[(Fin.last n, false)], ?_, toBoolPoly_sink n⟩
  simp [CNF.inductionCNF]

private theorem step_mem_toBoolPolys {n : ℕ} {a b : Fin (n + 1)} (hab : b.val = a.val + 1) :
    (X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R) ∈
      (CNF.inductionCNF n).toBoolPolys R := by
  refine List.mem_map.2 ⟨Clause.imp [a] b, ?_, toBoolPoly_step a b⟩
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

private theorem totalDegree_step_le {n : ℕ} (a b : Fin (n + 1)) :
    ((X a * (1 - X b) : MvPolynomial (Fin (n + 1)) R)).totalDegree ≤ 2 :=
  totalDegree_mul_le (totalDegree_X_le a) (totalDegree_one_sub_X_le b)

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
  have hdeg : m.degree = 2 := by simp [m]
  exact hdeg ▸ le_totalDegree hmem

end Axioms

/-! ### Exact dynamic polynomial calculus degree threshold (`2`) and unsatisfiability -/

section PCBounds

variable {R : Type*} [CommRing R]

private theorem pc_derive_one_sub_X (n : ℕ) :
    ∀ k : ℕ, (hk : k ≤ n) →
      (1 - X ⟨k, by omega⟩ : MvPolynomial (Fin (n + 1)) R) ∈
        PC.derivable ((CNF.inductionCNF n).toBoolPolys R) 2 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact PC.mem_derivable_of_mem (source_mem_toBoolPolys n)
      ((totalDegree_one_sub_X_le _).trans (by omega))
  | succ k ih =>
    intro hk
    let a : Fin (n + 1) := ⟨k, by omega⟩
    let b : Fin (n + 1) := ⟨k + 1, by omega⟩
    have ha : (1 - X a : MvPolynomial (Fin (n + 1)) R) ∈
        PC.derivable ((CNF.inductionCNF n).toBoolPolys R) 2 := ih (by omega)
    have hba : X b * (1 - X a) ∈ PC.derivable ((CNF.inductionCNF n).toBoolPolys R) 2 :=
      PC.X_mul_mem_derivable ha
        (totalDegree_mul_le (totalDegree_X_le b) (totalDegree_one_sub_X_le a))
    have hstep : X a * (1 - X b) ∈ PC.derivable ((CNF.inductionCNF n).toBoolPolys R) 2 :=
      PC.mem_derivable_of_mem (step_mem_toBoolPolys (a := a) (b := b) rfl) (totalDegree_step_le a b)
    have hcomb := Submodule.add_mem _ (Submodule.sub_mem _ ha hba) hstep
    have hid : (1 - X a) - X b * (1 - X a) + X a * (1 - X b) =
        (1 - X b : MvPolynomial (Fin (n + 1)) R) := by ring
    rwa [hid] at hcomb

/-- Dynamic polynomial calculus refutes `(CNF.inductionCNF n).toBoolPolys R` in constant degree `2`
over every commutative ring `R`, without using any Boolean axioms. -/
public theorem PC.refutableInDegree_inductionCNF (n : ℕ) :
    PC.RefutableInDegree ((CNF.inductionCNF n).toBoolPolys R) 2 := by
  have hlast : (1 - X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ∈
      PC.derivable ((CNF.inductionCNF n).toBoolPolys R) 2 :=
    pc_derive_one_sub_X (R := R) n n le_rfl
  have hsink : (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ∈
      PC.derivable ((CNF.inductionCNF n).toBoolPolys R) 2 :=
    PC.mem_derivable_of_mem (sink_mem_toBoolPolys n) ((totalDegree_X_le _).trans (by omega))
  have h1 : (1 : MvPolynomial (Fin (n + 1)) R) ∈
      PC.derivable ((CNF.inductionCNF n).toBoolPolys R) 2 := by
    have h := Submodule.add_mem _ hlast hsink
    have hid : (1 - X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) + X (Fin.last n) = 1 := by ring
    rwa [hid] at h
  exact PC.exists_isProof_of_mem_derivable (sink_mem_toBoolPolys n)
    ((totalDegree_X_le _).trans (by omega)) h1

/-- The `n`-step propositional induction principle is unsatisfiable. -/
public theorem CNF.not_satisfiable_inductionCNF (n : ℕ) : ¬ (CNF.inductionCNF n).Satisfiable := by
  obtain ⟨ls, hls, h1, -⟩ :=
    (PC.refutableInDegree_inductionCNF (R := ℤ) n).mono (List.subset_append_left _ _) le_rfl
  exact CNF.not_satisfiable_of_pc hls h1

private theorem pc_not_refutableInDegree_one_inductionCNF [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    ¬ PC.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) 1 := by
  rintro ⟨ls, hls, h1, hdeg⟩
  let σ : Fin (n + 1) → R := fun i => if i.val = 0 then 1 else 0
  let M : Submodule R (MvPolynomial (Fin (n + 1)) R) :=
    LinearMap.ker (MvPolynomial.aeval σ).toLinearMap
  have hmem : (1 : MvPolynomial (Fin (n + 1)) R) ∈ M :=
    hls.mem_of_degree_le hdeg M
      (fun f hf hfd => by
        change MvPolynomial.aeval σ f = 0
        rcases mem_inductionPolys_cases hf with rfl | rfl | ⟨a, b, hab, rfl⟩ | ⟨v, rfl⟩
        · simp [σ]
        · simp [σ, Fin.last, show n ≠ 0 by omega]
        · have := totalDegree_step_eq_two (R := R) hab; omega
        · by_cases hv : v.val = 0 <;> simp [boolAxiom, σ])
      (fun v p hp _ => by
        change MvPolynomial.aeval σ (X v * p) = 0
        rw [map_mul, show MvPolynomial.aeval σ p = 0 from hp, mul_zero])
      1 h1
  change MvPolynomial.aeval σ (1 : MvPolynomial (Fin (n + 1)) R) = 0 at hmem
  simp at hmem

/-- **Exact dynamic PC degree threshold for the induction principle:** for `n ≥ 1` over any
nontrivial commutative ring `R`, `CNF.inductionCNF n` (with Boolean axioms) is PC-refutable in
degree `d` iff `2 ≤ d`. -/
public theorem PC.refutableInDegree_inductionCNF_iff [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) {d : ℕ} :
    PC.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) d ↔ 2 ≤ d := by
  constructor
  · intro h
    by_contra hlt
    exact pc_not_refutableInDegree_one_inductionCNF hn (h.mono (List.Subset.refl _) (by omega))
  · intro hd
    exact (PC.refutableInDegree_inductionCNF n).mono (List.subset_append_left _ _) hd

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
      NSDerivable ((CNF.inductionCNF n).toBoolPolys R) (k + 2) (X a * (1 - X b)) := by
  intro k
  induction k with
  | zero =>
    intro a b hab hle
    have hstep : b.val = a.val + 1 := by simp only [pow_zero] at hle; omega
    exact NSDerivable.mem (step_mem_toBoolPolys hstep) (totalDegree_step_le a b)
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
      NSDerivable ((CNF.inductionCNF n).toBoolPolys R) (k + 2) (1 - X b) := by
  intro k
  induction k with
  | zero =>
    intro b hb
    by_cases hb0 : b.val = 0
    · have h0 : b = 0 := Fin.ext hb0
      subst h0
      exact NSDerivable.mem (source_mem_toBoolPolys n)
        ((totalDegree_one_sub_X_le _).trans (by omega))
    · have hb1 : b.val = 1 := by simp only [pow_zero] at hb; omega
      have hsrc : NSDerivable _ 1 (1 - X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) :=
        NSDerivable.mem (source_mem_toBoolPolys n) (totalDegree_one_sub_X_le _)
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
      NSDerivable ((CNF.inductionCNF n).toBoolPolys R) (k + 2) (X a) := by
  intro k
  induction k with
  | zero =>
    intro a ha
    by_cases han : a.val = n
    · have hlast : a = Fin.last n := Fin.ext han
      subst hlast
      exact NSDerivable.mem (sink_mem_toBoolPolys n) ((totalDegree_X_le _).trans (by omega))
    · have hstep := nsDerivable_step_interval (R := R) n 0 a (Fin.last n)
        (by simp [Fin.last]; omega) (by simp [Fin.last] at ha ⊢; omega)
      have hsink : NSDerivable _ 1 (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) :=
        NSDerivable.mem (sink_mem_toBoolPolys n) (totalDegree_X_le _)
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

/-- **Theorem 1 of [BussPitassi1998]** (§4.1, p. 6): for `n ≥ 2`,
`(CNF.inductionCNF n).toBoolPolys R` admits a static Nullstellensatz refutation of `NS.degree` at
most `Nat.clog 2 n + 1` over every commutative ring `R`, without using any Boolean axioms.
The hypothesis `2 ≤ n` is sharp: for `n = 1` (`IND₂`), `Nat.clog 2 1 + 1 = 1` fails because every
refutation has `NS.degree ≥ 2` (multiplier degree `≥ 1`, whereas `⌈log₂(2 - 1)⌉ = 0`). -/
public theorem NS.refutableInDegree_inductionCNF {n : ℕ} (hn : 2 ≤ n) :
    NS.RefutableInDegree ((CNF.inductionCNF n).toBoolPolys R) (Nat.clog 2 n + 1) := by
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

/-! ### Characteristic-free static Nullstellensatz lower bound via reversible path pebbling -/

section NSLowerBound

variable {R : Type*} [CommRing R]

/-- Reachability of a pebble configuration on `pathDigraph` with at most `d` pebbles. -/
private def Reachable (d : ℕ) (C : Finset ℕ) : Prop :=
  ∃ ms, (reversiblePebbleGame pathDigraph d).MTr ∅ ms C

/-- Positive variable indices of a monomial shifted down by `1` to match `pathDigraph` (`0`-indexed
starting at variable `1`, with variable `0` acting as the permanent source). -/
private def monomSet {n : ℕ} (μ : Fin (n + 1) →₀ ℕ) : Finset ℕ :=
  (μ.support.filter (fun i : Fin (n + 1) => 0 < i.val)).image (fun i => i.val - 1)

private theorem monomSet_zero {n : ℕ} : monomSet (0 : Fin (n + 1) →₀ ℕ) = ∅ := by
  simp [monomSet]

private theorem monomSet_add_single_zero {n : ℕ} (μ : Fin (n + 1) →₀ ℕ) :
    monomSet (Finsupp.single 0 1 + μ) = monomSet μ := by
  ext k
  simp only [monomSet, Finset.mem_image, Finset.mem_filter, Finsupp.mem_support_iff,
    Finsupp.add_apply, Finsupp.single_apply]
  refine exists_congr fun i => and_congr_left fun _ => and_congr_left fun hi => ?_
  have hi0 : (0 : Fin (n + 1)) ≠ i := fun h => by subst h; simp at hi
  simp [hi0]

private theorem monomSet_add_single_pos {n : ℕ} (v : Fin (n + 1)) (hv : 0 < v.val)
    (μ : Fin (n + 1) →₀ ℕ) :
    monomSet (Finsupp.single v 1 + μ) = insert (v.val - 1) (monomSet μ) := by
  ext k
  simp only [monomSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
  constructor
  · rintro ⟨i, ⟨hi, hipos⟩, rfl⟩
    by_cases hvi : v = i
    · exact Or.inl (by subst hvi; rfl)
    · exact Or.inr ⟨i, ⟨by simpa [hvi] using hi, hipos⟩, rfl⟩
  · rintro (rfl | ⟨i, ⟨hi, hipos⟩, rfl⟩)
    · exact ⟨v, ⟨by simp, hv⟩, rfl⟩
    · refine ⟨i, ⟨?_, hipos⟩, rfl⟩
      by_cases hvi : v = i <;> simp [hvi, hi]

/-- Characteristic-free Nullstellensatz design functional for `IND_{n+1}`: the `R`-linear map
sending a monomial `μ` to `1` iff its shifted positive-variable support `monomSet μ` is reachable
in `reversiblePebbleGame pathDigraph d`, and `0` otherwise. -/
private noncomputable def designEval (n d : ℕ) : MvPolynomial (Fin (n + 1)) R →ₗ[R] R :=
  open Classical in
  (basisMonomials (Fin (n + 1)) R).constr R fun μ =>
    if Reachable d (monomSet μ) then (1 : R) else 0

private theorem designEval_monomial (n d : ℕ) (μ : Fin (n + 1) →₀ ℕ) (c : R) :
    designEval n d (monomial μ c) =
      open Classical in if Reachable d (monomSet μ) then c else 0 := by
  classical
  rw [show monomial μ c = c • basisMonomials (Fin (n + 1)) R μ by simp [smul_monomial],
    map_smul, designEval, Module.Basis.constr_basis, smul_eq_mul]
  split_ifs <;> simp

private theorem designEval_one (n d : ℕ) :
    designEval (R := R) n d 1 = 1 := by
  classical
  rw [show (1 : MvPolynomial (Fin (n + 1)) R) = monomial 0 1 from rfl, designEval_monomial,
    monomSet_zero, ite_eq_left ⟨[], .refl⟩]

private theorem designEval_mul_eq_sum (n d : ℕ) (g P : MvPolynomial (Fin (n + 1)) R) :
    designEval n d (g * P) =
      ∑ μ ∈ P.support, designEval n d (g * monomial μ (P.coeff μ)) := by
  conv_lhs => rw [P.as_sum, Finset.mul_sum, map_sum]

private theorem designEval_boolAxiom_mul (n d : ℕ) (v : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) R) :
    designEval n d (boolAxiom v * P) = 0 := by
  classical
  rw [designEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [boolAxiom, sub_mul, map_sub]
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
  rw [sub_mul, one_mul, map_sub]
  have h1 : (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) * monomial μ (P.coeff μ) =
      monomial (Finsupp.single 0 1 + μ) (P.coeff μ) := by
    simp [X, monomial_mul_monomial]
  rw [h1, designEval_monomial, designEval_monomial, monomSet_add_single_zero, sub_self]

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
  have hnot : ¬ Reachable d (monomSet (Finsupp.single (Fin.last n) 1 + μ)) := by
    rintro ⟨ms, hreach⟩
    have h1n : 1 ≤ n := (Nat.one_le_pow d 2 (by decide)).trans hpow
    have hmem : n - 1 ∈ monomSet (Finsupp.single (Fin.last n) 1 + μ) := by
      rw [monomSet_add_single_pos (Fin.last n) (by simp; omega)]
      exact Finset.mem_insert_self _ _
    have := add_two_le_of_reversiblePebbleGame_pathDigraph_mTr hreach hmem
    omega
  exact ite_eq_right hnot

private theorem reachable_iff_insert_of_revStep {d v : ℕ} {A : Finset ℕ}
    (hA : A.card ≤ d) (hB : (insert v A).card ≤ d)
    (hpred : ∀ u, pathDigraph.Adj u v → u ∈ A) :
    Reachable d A ↔ Reachable d (insert v A) := by
  by_cases hv : v ∈ A
  · rw [Finset.insert_eq_of_mem hv]
  · have hstep : RevStep pathDigraph A (.place v) (insert v A) := .place hv hpred
    have hback : RevStep pathDigraph (insert v A) (.remove v) A := hstep.swap pathDigraph_irrefl
    exact ⟨fun ⟨ms, hms⟩ => ⟨ms ++ [.place v], LTS.MTr.stepR _ hms ⟨hstep, hB⟩⟩,
      fun ⟨ms, hms⟩ => ⟨ms ++ [.remove v], LTS.MTr.stepR _ hms ⟨hback, hA⟩⟩⟩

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
  rw [h1, map_sub, designEval_monomial, designEval_monomial]
  have hcard_μ : (monomSet μ).card ≤ d - 2 := by
    have h1 : (monomSet μ).card ≤ μ.support.card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have h2 : μ.support.card ≤ μ.degree := by
      change μ.support.card ≤ ∑ i ∈ μ.support, μ i
      simpa using Finset.sum_le_sum (s := μ.support) (f := fun _ => 1) (g := fun i => μ i)
        fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
    have h3 : μ.degree ≤ P.totalDegree := le_totalDegree hμ
    omega
  set A := monomSet (Finsupp.single a 1 + μ)
  have hB_eq : monomSet (Finsupp.single b 1 + (Finsupp.single a 1 + μ)) = insert a.val A := by
    rw [monomSet_add_single_pos b (by omega), hab, Nat.add_sub_cancel]
  have hA_card : A.card ≤ d - 1 := by
    by_cases ha0 : a.val = 0
    · have ha : a = 0 := Fin.ext ha0
      rw [show A = monomSet μ by subst ha; exact monomSet_add_single_zero μ]
      omega
    · rw [show A = insert (a.val - 1) (monomSet μ) from monomSet_add_single_pos a (by omega) μ]
      exact (Finset.card_insert_le _ _).trans (by omega)
  have hB_card : (insert a.val A).card ≤ d := (Finset.card_insert_le _ _).trans (by omega)
  have hpred : ∀ u, pathDigraph.Adj u a.val → u ∈ A := by
    intro u hu
    rw [pathDigraph_adj] at hu
    have ha0 : 0 < a.val := by omega
    rw [show A = insert (a.val - 1) (monomSet μ) from monomSet_add_single_pos a ha0 μ]
    exact Finset.mem_insert.2 (.inl (by omega))
  rw [hB_eq, reachable_iff_insert_of_revStep (by omega) hB_card hpred, sub_self]

/-- **`IND_{n+1}` lower bound of Theorem 4 of [BussPitassi1998]** (§4.2, p. 7; the `NEARPHP_N` half
of Theorem 4 is not formalized): over any nontrivial commutative ring `R`, the `n`-step induction
principle (`n ≥ 1`, with Boolean axioms) has no static Nullstellensatz refutation of `NS.degree`
at most `Nat.log 2 n`.

Proved via Bennett's reversible path-pebbling lower bound
(`Cslib.Pebbling.add_two_le_of_reversiblePebbleGame_pathDigraph_mTr`) rather than Buss–Pitassi's
`NEARPHP_N` / block-respecting designs (§§4.2–6). In terms of Buss–Pitassi's multiplier degree
`m = maxᵢ deg(Qᵢ)`, since `NS.degree ≤ m + 2`, this implies `m ≥ Nat.log 2 n - 1`, which matches
(and on degree-`1` axioms strengthens) Theorem 4's `⌊log₂(n + 1)⌋ - 1` bound whenever `n + 1` is
not a power of `2`, and is weaker by `1` whenever `n = 2 ^ k - 1` (`k ≥ 2`). -/
public theorem NS.not_refutableInDegree_inductionCNF [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    ¬ NS.RefutableInDegree
      ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R) (Nat.log 2 n) := by
  rintro ⟨P, hP, hdeg⟩
  set d := Nat.log 2 n
  have hpow : 2 ^ d ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hzero : designEval (R := R) n d 1 = 0 := by
    rw [← hP, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hPi : P i = 0
    · simp [hPi]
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
for every `k ≥ 1` and every nontrivial commutative ring `R`, `CNF.inductionCNF (2 ^ k)` (with
Boolean axioms) has a static Nullstellensatz refutation of `NS.degree` at most `d` iff
`k + 1 ≤ d`. -/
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
    exact hub.mono (List.subset_append_left _ _) hd

end NSLowerBound

end Cslib.Logic.PL
