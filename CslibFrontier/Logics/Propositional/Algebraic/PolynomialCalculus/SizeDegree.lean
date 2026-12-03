/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Restriction
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.SubstituteOne
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The size–degree tradeoff of polynomial calculus

A polynomial calculus refutation of small size can be replaced by one of low degree
[ImpagliazzoPudlakSgall1999]. Let `F` be a system of polynomials over a commutative ring in `N`
variables, containing the Boolean axiom `X i ^ 2 - X i` of every variable, with all inputs of
degree at most `d₀`. If `F` has a refutation of size `S` (`Cslib.Logic.PL.PC.size`, the sum of the
numbers of monomials of the lines), then it has a refutation of degree at most
`d₀ + 2 ⌊√(N ln S)⌋ + 2`
(`Cslib.Logic.PL.PC.IsProof.refutableInDegree_add_sqrt_log_size`). Hence, if every refutation of
`F` has degree at least `D ≥ d₀ + 2`, every refutation has size at least
`exp ((D - d₀ - 2) ^ 2 / (4 N))` (`Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size`), and along any
family of systems with `D - d₀ → ∞` one has `(D - d₀) ^ 2 / N = O(ln S)`
(`Cslib.Logic.PL.PC.isBigO_sq_sub_div_card_log_size`).

**Polynomial calculus resolution.** PCR is polynomial calculus on the twin variables `Literal V`
with the inputs `Cslib.Logic.PL.PCR.axioms`, which contain the Boolean axiom of every literal
(`Cslib.Logic.PL.PCR.boolAxiom_mem_axioms`). So every statement here applies to PCR refutations,
with `N` the number of literals, that is, twice the number of original variables.

## Source mapping

Theorem numbers are those of the ECCC preprint TR97-042 of [ImpagliazzoPudlakSgall1999].

* Theorem 5.2 states that a refutation with `M` nonzero monomials of a system of degree at most
  `d` in `n` variables, with the Boolean axioms among the inputs, gives a refutation of degree
  `O(d + √(n log M))`. Here `M` is the size, which counts a monomial once for every line in which
  it occurs, and the bound has the explicit form above. The finite statement behind it,
  `Cslib.Logic.PL.PC.IsProof.refutableInDegree_of_card_mul_pow_lt`, counts only distinct monomials
  with many variables. Their number is at most the size, since distinct lines are already counted
  separately in it (`Cslib.Logic.PL.PC.sum_support_card_le_size`). The source states the same
  induction with the bound `1 + b - log_{1 - b/n} S`.
* Corollary 5.3 states `M ≥ 2 ^ Ω(d ^ 2 / n)` for systems of constant input degree whose minimum
  refutation degree is `d`. The asymptotic theorem here also allows the input degree to vary, with
  `D - d₀` in place of `d`.
* The coefficients of the source form a field; here they form a commutative ring.

The same relation, for polynomial calculus and PCR, is Theorem 2.3 of Mikša and Nordström
[MiksaNordstrom2024].

## Proof

Call a monomial *large* if it has at least `b` distinct variables. Induction on the set of variables
of the refutation. Without large monomials, multilinearization gives a refutation of degree
`max b d₀` (`Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt`). Otherwise some
variable `x` occurs in at least a `b / N` fraction of the large monomials. The restriction `x := 0`
removes these, and the restriction `x := 1` creates no new large monomials. Both restrictions have
fewer variables, and `Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update` combines their
refutations, at the price of one degree for every removal.

## Main results

* `Cslib.Logic.PL.PC.IsProof.refutableInDegree_of_card_mul_pow_lt`: if `M` large monomials
  satisfy `M (N - b) ^ k < N ^ k`, there is a refutation of degree `max b d₀ + k`.
* `Cslib.Logic.PL.PC.IsProof.refutableInDegree_add_sqrt_log_size`: Theorem 5.2 of the source,
  with explicit constants.
* `Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size`: the size lower bound from a degree lower bound.
* `Cslib.Logic.PL.PC.isBigO_sq_sub_div_card_log_size`: Corollary 5.3 of the source.

## References

* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024]
-/

public section

namespace Cslib.Logic.PL.PC

open Finset MvPolynomial Cslib.Logic.PL.Algebraic Filter Asymptotics

variable {σ R : Type*} [CommRing R]

/-- Some variable occurs in a large fraction of a set of monomials with many variables. -/
private theorem exists_mul_card_le_mul_card_filter [DecidableEq σ] {A : Finset σ}
    {M : Finset (σ →₀ ℕ)} {b : ℕ} (hM : M.Nonempty)
    (h : ∀ m ∈ M, b ≤ #m.support ∧ m.support ⊆ A) (hb : b ≠ 0) :
    ∃ x ∈ A, b * #M ≤ #A * #{m ∈ M | x ∈ m.support} := by
  have hA : A.Nonempty := by
    obtain ⟨m, hm⟩ := hM
    exact (card_pos.1 ((Nat.pos_of_ne_zero hb).trans_le (h m hm).1)).mono (h m hm).2
  have hsum : #M * b ≤ ∑ x ∈ A, #{m ∈ M | x ∈ m.support} := by
    refine le_of_le_of_eq ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := A) (t := M) fun x m => x ∈ m.support).symm
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun m hm => ?_
    rw [bipartiteBelow, filter_mem_eq_inter, inter_eq_right.2 (h m hm).2]
    exact (h m hm).1
  refine exists_le_of_sum_le hA ?_
  rw [sum_const, smul_eq_mul, ← mul_sum, Nat.mul_comm b]
  exact Nat.mul_le_mul_left _ hsum

open scoped Classical in
/-- The data of the induction pass to the restriction of a variable to a constant. -/
private theorem restrict_aeval_update [DecidableEq σ] {F ls : List (MvPolynomial σ R)}
    {A : Finset σ} {M : Finset (σ →₀ ℕ)} {b d₀ : ℕ} (x : σ) (c : R) (h : IsProof F ls)
    (h1 : 1 ∈ ls) (hvars : ∀ p ∈ ls, ∀ m ∈ p.support, m.support ⊆ A)
    (hbool : ∀ y ∈ A, boolAxiom y ∈ F) (hF : ∀ f ∈ F, f.totalDegree ≤ d₀)
    (hM : ∀ p ∈ ls, ∀ m ∈ p.support, b ≤ #m.support → m ∈ M) :
    let ρ := aeval (R := R) (Function.update (X : σ → MvPolynomial σ R) x (C c))
    IsProof (F.map ρ) (ls.map ρ) ∧ 1 ∈ ls.map ρ ∧
      (∀ p ∈ ls.map ρ, ∀ m ∈ p.support, m.support ⊆ A.erase x) ∧
      (∀ y ∈ A.erase x, boolAxiom y ∈ F.map ρ) ∧ (∀ f ∈ F.map ρ, f.totalDegree ≤ d₀) ∧
      ∀ p ∈ ls.map ρ, ∀ m ∈ p.support, b ≤ #m.support →
        m ∈ (M.filter fun n : σ →₀ ℕ => c ^ n x ≠ 0).image (Finsupp.erase x) := by
  intro ρ
  have hg : ∀ v, (∃ w, Function.update (X : σ → MvPolynomial σ R) x (C c) v = X w) ∨
      ∃ a, Function.update (X : σ → MvPolynomial σ R) x (C c) v = C a := fun v => by
    rcases eq_or_ne v x with rfl | hv
    · exact .inr ⟨c, Function.update_self ..⟩
    · exact .inl ⟨v, Function.update_of_ne hv ..⟩
  refine ⟨h.map_aeval hg, List.mem_map.2 ⟨1, h1, map_one ρ⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_map]
    intro p hp m hm
    obtain ⟨n, hn, rfl, -⟩ := exists_mem_support_of_mem_support_aeval_update_X_C hm
    rw [Finsupp.support_erase]
    exact erase_subset_erase x (hvars p hp n hn)
  · intro y hy
    obtain ⟨hyx, hyA⟩ := mem_erase.1 hy
    refine List.mem_map.2 ⟨_, hbool y hyA, ?_⟩
    simp [ρ, boolAxiom, Function.update_of_ne hyx]
  · simp only [List.forall_mem_map]
    refine fun f hf => (totalDegree_aeval_le (fun v => ?_) f).trans (hF f hf)
    rcases hg v with ⟨w, hw⟩ | ⟨a, ha⟩
    · exact hw ▸ totalDegree_X_le w
    · simp [ha]
  · simp only [List.forall_mem_map]
    intro p hp m hm hb
    obtain ⟨n, hn, rfl, hc⟩ := exists_mem_support_of_mem_support_aeval_update_X_C hm
    refine mem_image_of_mem _ (mem_filter.2 ⟨hM p hp n hn (hb.trans (card_le_card ?_)), hc⟩)
    rw [Finsupp.support_erase]
    exact erase_subset x _

/-- Removing the share `b / N` from a count makes up for one factor `1 - b / N`. -/
private theorem mul_pow_lt_pow_of_mul_le {N b k s t : ℕ} (h : t * N ≤ (N - b) * s)
    (hs : s * (N - b) ^ (k + 1) < N ^ (k + 1)) : t * (N - b) ^ k < N ^ k := by
  refine Nat.lt_of_mul_lt_mul_right (a := N) (lt_of_le_of_lt ?_ (pow_succ N k ▸ hs))
  rw [Nat.mul_right_comm, pow_succ', ← Nat.mul_assoc, Nat.mul_comm s]
  exact Nat.mul_le_mul_right _ h

/-- The induction behind the tradeoff, over the set `A` of variables of the refutation, with the
number `N` of variables of the original system fixed. -/
private theorem refutableInDegree_of_vars_subset {N b d₀ : ℕ} (A : Finset σ) (hAN : #A ≤ N)
    {F ls : List (MvPolynomial σ R)} {M : Finset (σ →₀ ℕ)} {k : ℕ} (h : IsProof F ls)
    (h1 : 1 ∈ ls) (hvars : ∀ p ∈ ls, ∀ m ∈ p.support, m.support ⊆ A)
    (hbool : ∀ x ∈ A, boolAxiom x ∈ F) (hF : ∀ f ∈ F, f.totalDegree ≤ d₀)
    (hM : ∀ p ∈ ls, ∀ m ∈ p.support, b ≤ #m.support → m ∈ M) (hlt : #M * (N - b) ^ k < N ^ k) :
    RefutableInDegree F (max b d₀ + k) := by
  classical
  induction A using Finset.strongInduction generalizing F ls M k with
  | H A ih =>
    -- keep the large monomials in the variables of `A`
    set L := {m ∈ M | b ≤ #m.support ∧ m.support ⊆ A} with hLdef
    have hL : ∀ p ∈ ls, ∀ m ∈ p.support, b ≤ #m.support → m ∈ L := fun p hp m hm hb =>
      mem_filter.2 ⟨hM p hp m hm hb, hb, hvars p hp m hm⟩
    have hLlt : #L * (N - b) ^ k < N ^ k :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_filter_le _ _)) hlt
    rcases L.eq_empty_or_nonempty with hempty | hne
    · obtain ⟨ms, hms, h1ms, hd⟩ := h.exists_degree_le_of_card_support_lt (b := b) (d := d₀) h1
        (fun p hp m hm => not_le.1 fun hb => by simpa [hempty] using hL p hp m hm hb)
        (fun p hp x hx => by
          obtain ⟨m, hm, hxm⟩ := (mem_vars_iff_mem_support x).1 hx
          exact hbool x (hvars p hp m hm hxm))
        hF (by simp)
      exact ⟨ms, hms, h1ms, hd.trans (Nat.le_add_right _ _)⟩
    have hLA : ∀ m ∈ L, b ≤ #m.support ∧ m.support ⊆ A := fun m hm => (mem_filter.1 hm).2
    have hpow : (N - b) ^ k < N ^ k :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hne.card_pos) hLlt
    have hb : b ≠ 0 := by rintro rfl; simp at hpow
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hpow)
    obtain ⟨x, hx, hcount⟩ := exists_mul_card_le_mul_card_filter hne hLA hb
    -- both restrictions of `x` satisfy the hypotheses again, in the variables `A.erase x`
    have step : ∀ (c : R) (j : ℕ),
        #((L.filter fun m : σ →₀ ℕ => c ^ m x ≠ 0).image (Finsupp.erase x)) * (N - b) ^ j <
          N ^ j →
        RefutableInDegree (F.map (aeval (Function.update (X : σ → MvPolynomial σ R) x (C c))))
          (max b d₀ + j) := fun c j hj => by
      obtain ⟨hp, h1', hv, hbl, hdg, hcov⟩ :=
        restrict_aeval_update x c h h1 hvars hbool hF hL
      exact ih _ (erase_ssubset hx) ((card_le_card (erase_subset _ _)).trans hAN) hp h1' hv hbl
        hdg hcov hj
    have h₀ := step 0 k <| by
      refine mul_pow_lt_pow_of_mul_le (s := #L) ?_ hLlt
      have hsub : #((L.filter fun m : σ →₀ ℕ => (0 : R) ^ m x ≠ 0).image (Finsupp.erase x)) ≤
          #{m ∈ L | x ∉ m.support} := by
        refine card_image_le.trans (card_le_card (monotone_filter_right _ fun m _ hm => ?_))
        exact fun hmem => hm (zero_pow (Finsupp.mem_support_iff.1 hmem))
      refine (Nat.mul_le_mul_right N hsub).trans ?_
      have hsplit := card_filter_add_card_filter_not (s := L) fun m => x ∈ m.support
      have hshare := hcount.trans (Nat.mul_le_mul_right _ hAN)
      rw [← hsplit, Nat.mul_add] at hshare
      rw [← hsplit, Nat.sub_mul, Nat.mul_add, Nat.mul_comm #{m ∈ L | x ∉ m.support},
        Nat.mul_add]
      omega
    have h₁ := step 1 (k + 1) <|
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_image_le.trans (card_filter_le _ _))) hLlt
    rw [C_0] at h₀
    rw [C_1] at h₁
    exact .of_aeval_update (hbool x hx)
      (fun f hf => (hF f hf).trans (Nat.le_add_right_of_le (le_max_right b d₀))) h₀ h₁

/-- **The size–degree tradeoff, finite form** (the induction in the proof of Theorem 5.2 of the
ECCC preprint TR97-042 of [ImpagliazzoPudlakSgall1999]). Let `F` contain the Boolean axiom of each
of its `N` variables and have inputs of degree at most `d₀`, and let `M` contain every monomial
with at least `b` distinct variables that occurs in a line of a given refutation. If
`#M * (N - b) ^ k < N ^ k`, then `F` is refutable in degree `max b d₀ + k`. -/
theorem IsProof.refutableInDegree_of_card_mul_pow_lt [Fintype σ] {F ls : List (MvPolynomial σ R)}
    {M : Finset (σ →₀ ℕ)} {b k d₀ : ℕ} (h : IsProof F ls) (h1 : 1 ∈ ls)
    (hbool : ∀ x, boolAxiom x ∈ F) (hF : ∀ f ∈ F, f.totalDegree ≤ d₀)
    (hM : ∀ p ∈ ls, ∀ m ∈ p.support, b ≤ #m.support → m ∈ M)
    (hlt : #M * (Fintype.card σ - b) ^ k < Fintype.card σ ^ k) :
    RefutableInDegree F (max b d₀ + k) :=
  refutableInDegree_of_vars_subset univ card_univ.le h h1 (fun _ _ _ _ => subset_univ _)
    (fun x _ => hbool x) hF hM hlt

private theorem mul_sub_pow_lt_pow {S N b k : ℕ} (hS : 0 < S) (hN : 0 < N) (hb : b ≤ N)
    (h : N * Real.log S < b * k) : S * (N - b) ^ k < N ^ k := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hnonneg : (0 : ℝ) ≤ 1 - b / N := by
    rw [sub_nonneg, div_le_one hN']
    exact Nat.cast_le.2 hb
  have hlt : (S : ℝ) * (1 - b / N) ^ k < 1 := calc
    _ ≤ (S : ℝ) * Real.exp (-(b / N)) ^ k := by
      gcongr
      exact Real.one_sub_le_exp_neg _
    _ = Real.exp (Real.log S + k * -(b / N)) := by
      rw [Real.exp_add, Real.exp_log (Nat.cast_pos.2 hS), Real.exp_natCast_mul]
    _ < 1 := by
      rw [Real.exp_lt_one_iff, mul_neg, ← sub_eq_add_neg, sub_neg, mul_div_assoc',
        lt_div_iff₀ hN', mul_comm, mul_comm (k : ℝ)]
      exact h
  have heq : ((N - b : ℕ) : ℝ) = N * (1 - b / N) := by
    rw [Nat.cast_sub hb, mul_sub, mul_one, mul_div_cancel₀ _ hN'.ne']
  have : (S : ℝ) * ((N - b : ℕ) : ℝ) ^ k < (N : ℝ) ^ k := by
    rw [heq, mul_pow, mul_left_comm]
    exact mul_lt_of_lt_one_right (pow_pos hN' k) hlt
  exact_mod_cast this

/-- **The size–degree tradeoff** (Theorem 5.2 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999], with explicit constants). Let `F` contain the Boolean axiom of each of
its `N` variables and have inputs of degree at most `d₀`. A refutation of size `S` gives a
refutation of degree at most `d₀ + 2 ⌊√(N ln S)⌋ + 2`. -/
theorem IsProof.refutableInDegree_add_sqrt_log_size [Fintype σ] {F ls : List (MvPolynomial σ R)}
    {d₀ : ℕ} (h : IsProof F ls) (h1 : 1 ∈ ls) (hbool : ∀ x, boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d₀) :
    RefutableInDegree F (d₀ + 2 * ⌊√(Fintype.card σ * Real.log (size ls))⌋₊ + 2) := by
  classical
  set t := ⌊√(Fintype.card σ * Real.log (size ls))⌋₊ with ht
  set M := {m ∈ ls.toFinset.biUnion support | t + 1 ≤ #m.support} with hMdef
  have hM : ∀ p ∈ ls, ∀ m ∈ p.support, t + 1 ≤ #m.support → m ∈ M := fun p hp m hm hb =>
    mem_filter.2 ⟨mem_biUnion.2 ⟨p, List.mem_toFinset.2 hp, hm⟩, hb⟩
  suffices ∃ k ≤ t + 1, #M * (Fintype.card σ - (t + 1)) ^ k < Fintype.card σ ^ k by
    obtain ⟨k, hk, hlt⟩ := this
    obtain ⟨ms, hms, h1ms, hd⟩ := h.refutableInDegree_of_card_mul_pow_lt h1 hbool hF hM hlt
    exact ⟨ms, hms, h1ms, hd.trans (by omega)⟩
  rcases M.eq_empty_or_nonempty with hempty | hne
  · exact ⟨0, Nat.zero_le _, by simp [hempty]⟩
  have hMS : #M ≤ size ls := (card_filter_le _ _).trans
    (card_biUnion_le.trans (sum_support_card_le_size _ fun p hp => List.mem_toFinset.1 hp))
  have hbN : t + 1 ≤ Fintype.card σ := by
    obtain ⟨m, hm⟩ := hne
    exact (mem_filter.1 hm).2.trans (card_le_univ _)
  have hS : 0 < size ls := hne.card_pos.trans_le hMS
  refine ⟨t + 1, le_rfl, lt_of_le_of_lt (Nat.mul_le_mul_right _ hMS)
    (mul_sub_pow_lt_pow hS (t.succ_pos.trans_le hbN) hbN ?_)⟩
  have := (Real.sqrt_lt' (by positivity)).1
    (Nat.lt_floor_add_one √(Fintype.card σ * Real.log (size ls)))
  rw [← ht, sq] at this
  exact_mod_cast this

/-- **Size lower bounds from degree lower bounds** (Corollary 5.3 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999], with explicit constants). Let `F` contain the Boolean axiom of each
of its `N` variables and have inputs of degree at most `d₀`, and suppose every refutation of `F`
has degree at least `D ≥ d₀ + 2`. Then every refutation of `F` has size at least
`exp ((D - d₀ - 2) ^ 2 / (4 N))`. -/
theorem IsProof.exp_sq_div_le_size [Fintype σ] {F ls : List (MvPolynomial σ R)} {d₀ D : ℕ}
    (h : IsProof F ls) (h1 : 1 ∈ ls) (hbool : ∀ x, boolAxiom x ∈ F)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d₀) (hD : ∀ e, RefutableInDegree F e → D ≤ e)
    (hgap : d₀ + 2 ≤ D) :
    Real.exp (((D : ℝ) - d₀ - 2) ^ 2 / (4 * Fintype.card σ)) ≤ size ls := by
  have hS : 0 < size ls := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hdeg : degree ls ≤ 0 := degree_le_iff.2 fun p hp => by
      have := sum_support_card_le_size (ls := ls) {p} (by simpa using hp)
      rw [sum_singleton, h0, Nat.le_zero, card_eq_zero, support_eq_empty] at this
      simp [this]
    have := hD 0 ⟨ls, h, h1, hdeg⟩
    omega
  have hup := hD _ (h.refutableInDegree_add_sqrt_log_size h1 hbool hF)
  have hlog : 0 ≤ Real.log (size ls) := Real.log_natCast_nonneg _
  set t := ⌊√(Fintype.card σ * Real.log (size ls))⌋₊
  have ht : (t : ℝ) ≤ √(Fintype.card σ * Real.log (size ls)) := Nat.floor_le (Real.sqrt_nonneg _)
  have hupper : (D : ℝ) - d₀ - 2 ≤ 2 * √(Fintype.card σ * Real.log (size ls)) := by
    have : (D : ℝ) ≤ d₀ + 2 * t + 2 := by exact_mod_cast hup
    linarith
  have hlower : (0 : ℝ) ≤ D - d₀ - 2 := by
    have : (d₀ : ℝ) + 2 ≤ D := by exact_mod_cast hgap
    linarith
  have hsq := pow_le_pow_left₀ hlower hupper 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hlog), ← mul_assoc,
    mul_comm _ (Real.log _)] at hsq
  refine (Real.exp_le_exp.2 (div_le_of_le_mul₀ (by positivity) hlog ?_)).trans_eq
    (Real.exp_log (Nat.cast_pos.2 hS))
  linarith

/-- **The size–degree tradeoff, asymptotically** (Corollary 5.3 of the ECCC preprint TR97-042 of
[ImpagliazzoPudlakSgall1999]). Consider a family of systems containing the Boolean axioms of their
variables, with inputs of degree at most `d₀ i`, all of whose refutations have degree at least
`D i`, and given refutations of them. If `D i - d₀ i → ∞`, then `(D - d₀) ^ 2 / N = O(ln S)`, where
`N i` is the number of variables and `S i` the size of the refutation. -/
theorem isBigO_sq_sub_div_card_log_size {ι : Type*} {l : Filter ι} {σ R : ι → Type*}
    [∀ i, Fintype (σ i)] [∀ i, CommRing (R i)] {F ls : ∀ i, List (MvPolynomial (σ i) (R i))}
    {d₀ D : ι → ℕ} (h : ∀ i, IsProof (F i) (ls i)) (h1 : ∀ i, 1 ∈ ls i)
    (hbool : ∀ i x, boolAxiom x ∈ F i) (hF : ∀ i, ∀ f ∈ F i, f.totalDegree ≤ d₀ i)
    (hD : ∀ i e, RefutableInDegree (F i) e → D i ≤ e)
    (hgap : Tendsto (fun i => D i - d₀ i) l atTop) :
    (fun i => ((D i : ℝ) - d₀ i) ^ 2 / Fintype.card (σ i)) =O[l]
      fun i => Real.log (size (ls i)) := by
  refine IsBigO.of_bound 16 ?_
  filter_upwards [hgap.eventually_ge_atTop 4] with i hi
  have hlow := (h i).exp_sq_div_le_size (h1 i) (hbool i) (hF i) (hD i) (by omega)
  rw [← Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlow)] at hlow
  have h4 : (d₀ i : ℝ) + 4 ≤ D i := by exact_mod_cast (show d₀ i + 4 ≤ D i by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
  have hsq : ((D i : ℝ) - d₀ i) ^ 2 ≤ 4 * ((D i : ℝ) - d₀ i - 2) ^ 2 := by nlinarith
  calc _ ≤ 4 * ((D i : ℝ) - d₀ i - 2) ^ 2 / Fintype.card (σ i) :=
        div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)
    _ = 16 * (((D i : ℝ) - d₀ i - 2) ^ 2 / (4 * Fintype.card (σ i))) := by ring
    _ ≤ 16 * Real.log (size (ls i)) := mul_le_mul_of_nonneg_left hlow (by norm_num)

end Cslib.Logic.PL.PC
