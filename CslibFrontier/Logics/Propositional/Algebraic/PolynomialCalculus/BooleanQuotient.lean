/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Restriction

/-!
# Polynomial calculus on the Boolean cube

Many sources compute polynomial calculus in the quotient by the Boolean identities
`X i ^ 2 - X i`, which is the ring of functions on the cube `{0, 1} ^ V`
(`Cslib.BitString.boolQuotientAlgEquiv`). A line is then a function, and its degree is that of its
multilinear form (`Cslib.BitString.lowDegree`). This is the setting of Section 2 of the ECCC
preprint TR26-316 [AlekseevGryaznovItsyksonPitassiRobereTzameret2026].

`Cslib.Logic.PL.PC.cubeDerivable F k` is the least submodule of functions that contains the axioms
in `F` of degree at most `k` and is closed under multiplication by a variable while the degree
stays at most `k`. It formalizes the set `D_k(F)` of Section 4 of that report, the polynomials
with a derivation from `F` of degree at most `k`, as a closure: no separate system of derivations
on the cube is defined, and a refutation of degree at most `k` there means that this submodule
contains the constant `1`. The report's background axioms are not part of it; they are treated in
`CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PseudoReduction`.

The formal system `Cslib.Logic.PL.PC.IsProof`, which takes the Boolean axioms as inputs and bounds
the total degree of the formal polynomials, matches it up to one degree.

* A formal derivation of degree at most `k` is, line by line, a derivation of degree at most `k`
  on the cube (`Cslib.Logic.PL.PC.IsProof.evalCubeHom_mem_cubeDerivable`,
  `Cslib.Logic.PL.PC.RefutableInDegree.one_mem_cubeDerivable`).
* A function derivable in degree `k` on the cube is represented by a polynomial of degree at most
  `k` that is formally derivable in degree `k + 1`, when the inputs have degree at most `k + 1`
  (`Cslib.Logic.PL.PC.exists_mem_derivable_of_mem_cubeDerivable`,
  `Cslib.Logic.PL.PC.RefutableInDegree.of_one_mem_cubeDerivable`). The extra degree pays for
  multiplying a multilinear representative by a variable before the Boolean axioms reduce it.

## Main definitions

* `Cslib.Logic.PL.PC.cubeDerivable`: the functions derivable in a given degree.

## Main results

* `Cslib.Logic.PL.PC.cubeDerivable_le`: induction over derivations.
* `Cslib.Logic.PL.PC.mul_mem_cubeDerivable`: multiplication by a function of small degree.
* `Cslib.Logic.PL.PC.RefutableInDegree.one_mem_cubeDerivable`: formal refutations of degree `k`
  give refutations of degree `k` on the cube.
* `Cslib.Logic.PL.PC.RefutableInDegree.of_one_mem_cubeDerivable`: refutations of degree `k` on the
  cube give formal refutations of degree `k + 1`.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
-/

public section

namespace Cslib.Logic.PL.PC

open MvPolynomial Cslib.BitString Cslib.Logic.PL.Algebraic

variable {V R : Type*} [CommRing R] {F : Set ((V → Bool) → R)} {k : ℕ}

/-- The functions **derivable from `F` in degree `k`** on the cube: the least submodule containing
the axioms in `F` of degree at most `k` and closed under multiplication by a variable while the
degree stays at most `k`. This is polynomial calculus of degree `k` in the Boolean quotient. -/
def cubeDerivable (F : Set ((V → Bool) → R)) (k : ℕ) : Submodule R ((V → Bool) → R) :=
  sInf {M | (∀ f ∈ F, f ∈ lowDegree R V k → f ∈ M) ∧
    ∀ i, ∀ p ∈ M, (fun x => bitVal R (x i)) * p ∈ lowDegree R V k →
      (fun x => bitVal R (x i)) * p ∈ M}

/-- **Induction over derivations**: a submodule containing the axioms of degree at most `k` and
closed under the multiplication rule up to degree `k` contains every function derivable in degree
`k`. -/
theorem cubeDerivable_le {M : Submodule R ((V → Bool) → R)}
    (hF : ∀ f ∈ F, f ∈ lowDegree R V k → f ∈ M)
    (hX : ∀ i, ∀ p ∈ M, (fun x => bitVal R (x i)) * p ∈ lowDegree R V k →
      (fun x => bitVal R (x i)) * p ∈ M) : cubeDerivable F k ≤ M :=
  sInf_le ⟨hF, hX⟩

/-- An axiom of degree at most `k` is derivable in degree `k`. -/
theorem mem_cubeDerivable_of_mem {f : (V → Bool) → R} (hf : f ∈ F) (hd : f ∈ lowDegree R V k) :
    f ∈ cubeDerivable F k :=
  Submodule.mem_sInf.2 fun _ hM => hM.1 f hf hd

/-- **The multiplication rule**: a derivable function can be multiplied by a variable while the
degree stays at most `k`. -/
theorem bitVal_mul_mem_cubeDerivable {i : V} {p : (V → Bool) → R} (hp : p ∈ cubeDerivable F k)
    (hd : (fun x => bitVal R (x i)) * p ∈ lowDegree R V k) :
    (fun x => bitVal R (x i)) * p ∈ cubeDerivable F k :=
  Submodule.mem_sInf.2 fun M hM => hM.2 i p (Submodule.mem_sInf.1 hp M hM) hd

/-- A function derivable in degree `k` has degree at most `k`. -/
theorem cubeDerivable_le_lowDegree : cubeDerivable F k ≤ lowDegree R V k :=
  cubeDerivable_le (fun _ _ h => h) fun _ _ _ h => h

/-- Derivability is monotone in the axioms and in the degree. -/
theorem cubeDerivable_mono {G : Set ((V → Bool) → R)} {l : ℕ} (hF : F ⊆ G) (hk : k ≤ l) :
    cubeDerivable F k ≤ cubeDerivable G l :=
  cubeDerivable_le (fun _ hf hd => mem_cubeDerivable_of_mem (hF hf) (lowDegree_mono hk hd))
    fun _ _ hp hd => bitVal_mul_mem_cubeDerivable hp (lowDegree_mono hk hd)

/-- A derivable function of degree at most `a` can be multiplied by any function of degree at most
`b` when `a + b ≤ k`. -/
theorem mul_mem_cubeDerivable {a b : ℕ} {p h : (V → Bool) → R} (hp : p ∈ cubeDerivable F k)
    (hpa : p ∈ lowDegree R V a) (hh : h ∈ lowDegree R V b) (hab : a + b ≤ k) :
    h * p ∈ cubeDerivable F k := by
  classical
  refine (Submodule.span_le.2 ?_ :
    lowDegree R V b ≤ (cubeDerivable F k).comap (LinearMap.mulRight R p)) hh
  rintro _ ⟨S, hS, rfl⟩
  change monomial R S * p ∈ cubeDerivable F k
  replace hS : S.card ≤ b := hS
  induction S using Finset.induction_on with
  | empty => rwa [monomial_empty, one_mul]
  | insert i T hi ih =>
    have heq : monomial R (insert i T) * p =
        (fun x => bitVal R (x i)) * (monomial R T * p) := by
      rw [← mul_assoc, ← monomial_singleton, BitString.monomial_mul, Finset.insert_eq]
    have hdeg : monomial R (insert i T) * p ∈ lowDegree R V k :=
      lowDegree_mono (by omega) (mul_mem_lowDegree (monomial_mem_lowDegree hS) hpa)
    rw [heq] at hdeg ⊢
    exact bitVal_mul_mem_cubeDerivable
      (ih ((Finset.card_le_card (Finset.subset_insert i T)).trans hS)) hdeg

/-! ### The formal system with Boolean axioms -/

private theorem mem_lowDegree_iff_exists_totalDegree_le {f : (V → Bool) → R} :
    f ∈ lowDegree R V k ↔ ∃ p : MvPolynomial V R, p.totalDegree ≤ k ∧ evalCubeHom V R p = f := by
  rw [lowDegree_eq_map_restrictTotalDegree]
  simp only [Submodule.mem_map, mem_restrictTotalDegree]
  rfl

private theorem evalCubeHom_X_mul (i : V) (p : MvPolynomial V R) :
    evalCubeHom V R (X i * p) = (fun x => bitVal R (x i)) * evalCubeHom V R p := by
  rw [map_mul, evalCubeHom, aeval_X]

variable [Fintype V] {G : List (MvPolynomial V R)}

/-- **Formal derivations are derivations on the cube.** In a polynomial calculus proof of degree at
most `k` from the inputs `G` and the Boolean axioms, every line is, as a function on the cube,
derivable in degree `k` from the functions of the inputs in `G`. -/
theorem IsProof.evalCubeHom_mem_cubeDerivable {ls : List (MvPolynomial V R)}
    (h : IsProof (G ++ boolAxioms V R) ls) (hd : degree ls ≤ k) :
    ∀ p ∈ ls, evalCubeHom V R p ∈ cubeDerivable (evalCubeHom V R '' {g | g ∈ G}) k := by
  refine h.mem_of_degree_le hd ((cubeDerivable _ k).comap (evalCubeHom V R).toLinearMap)
    (fun f hf hfd => ?_) fun i p hp hpd => ?_
  · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply]
    rcases List.mem_append.1 hf with hf | hf
    · exact mem_cubeDerivable_of_mem ⟨f, hf, rfl⟩
        (mem_lowDegree_iff_exists_totalDegree_le.2 ⟨f, hfd, rfl⟩)
    · obtain ⟨i, rfl⟩ := mem_boolAxioms.1 hf
      have : evalCubeHom V R (boolAxiom i) = 0 := funext fun x => by
        rw [evalCubeHom_apply, eval_boolAxiom, Pi.zero_apply]
      rw [this]
      exact zero_mem _
  · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply] at hp ⊢
    have hmem : evalCubeHom V R (X i * p) ∈ lowDegree R V k :=
      mem_lowDegree_iff_exists_totalDegree_le.2 ⟨_, hpd, rfl⟩
    rw [evalCubeHom_X_mul] at hmem ⊢
    exact bitVal_mul_mem_cubeDerivable hp hmem

/-- A formal polynomial calculus refutation of degree at most `k`, from the inputs `G` and the
Boolean axioms, gives a refutation of degree at most `k` on the cube. -/
theorem RefutableInDegree.one_mem_cubeDerivable
    (h : RefutableInDegree (G ++ boolAxioms V R) k) :
    (1 : (V → Bool) → R) ∈ cubeDerivable (evalCubeHom V R '' {g | g ∈ G}) k := by
  obtain ⟨ls, hls, h1, hd⟩ := h
  simpa using hls.evalCubeHom_mem_cubeDerivable hd 1 h1

private theorem mem_derivable_of_evalCubeHom_eq {p q : MvPolynomial V R} {d : ℕ}
    (hp : p ∈ derivable (G ++ boolAxioms V R) d) (hpd : p.totalDegree ≤ d) (hqd : q.totalDegree ≤ d)
    (h : evalCubeHom V R q = evalCubeHom V R p) : q ∈ derivable (G ++ boolAxioms V R) d := by
  have := sub_mem_derivable_of_forall_eval_bitPoint (F := G ++ boolAxioms V R)
    (fun i => List.mem_append_right _ (boolAxiom_mem_boolAxioms i)) hqd hpd
    fun x => by simpa only [evalCubeHom_apply] using congrFun h x
  simpa using add_mem this hp

/-- **Derivations on the cube are formal derivations with one more degree.** Suppose the inputs in
`G` have degree at most `k + 1`. A function derivable in degree `k` from the functions of `G` is the
function of a polynomial of degree at most `k` that is derivable from `G` and the Boolean axioms in
degree `k + 1`. -/
theorem exists_mem_derivable_of_mem_cubeDerivable (hG : ∀ g ∈ G, g.totalDegree ≤ k + 1)
    {f : (V → Bool) → R} (hf : f ∈ cubeDerivable (evalCubeHom V R '' {g | g ∈ G}) k) :
    ∃ p ∈ derivable (G ++ boolAxioms V R) (k + 1), p.totalDegree ≤ k ∧ evalCubeHom V R p = f := by
  suffices cubeDerivable (evalCubeHom V R '' {g | g ∈ G}) k ≤
      (derivable (G ++ boolAxioms V R) (k + 1) ⊓ restrictTotalDegree V R k).map
        (evalCubeHom V R).toLinearMap by
    obtain ⟨p, hp, rfl⟩ := this hf
    exact ⟨p, hp.1, (mem_restrictTotalDegree _ _ _).1 hp.2, rfl⟩
  refine cubeDerivable_le (fun f hf hfd => ?_) fun i f hf hfd => ?_
  · obtain ⟨g, hg, rfl⟩ := hf
    obtain ⟨q, hq, hqg⟩ := mem_lowDegree_iff_exists_totalDegree_le.1 hfd
    refine ⟨q, ⟨?_, (mem_restrictTotalDegree _ _ _).2 hq⟩, hqg⟩
    exact mem_derivable_of_evalCubeHom_eq
      (mem_derivable_of_mem (List.mem_append_left _ hg) (hG g hg)) (hG g hg)
      (hq.trans k.le_succ) hqg
  · obtain ⟨p, ⟨hp, hpd⟩, rfl⟩ := hf
    replace hpd := (mem_restrictTotalDegree _ _ _).1 hpd
    obtain ⟨q, hq, hqg⟩ := mem_lowDegree_iff_exists_totalDegree_le.1 hfd
    refine ⟨q, ⟨?_, (mem_restrictTotalDegree _ _ _).2 hq⟩, hqg⟩
    have hXp : (X i * p).totalDegree ≤ k + 1 := by
      have hX : (X i : MvPolynomial V R).totalDegree ≤ 1 :=
        (totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl)
      exact (totalDegree_mul _ _).trans (by omega)
    exact mem_derivable_of_evalCubeHom_eq (X_mul_mem_derivable hp hXp) hXp (hq.trans k.le_succ)
      (hqg.trans (evalCubeHom_X_mul i p).symm)

/-- A refutation of degree at most `k` on the cube, from the functions of inputs `G` of degree at
most `k + 1`, gives a formal polynomial calculus refutation of `G` with the Boolean axioms of
degree at most `k + 1`. -/
theorem RefutableInDegree.of_one_mem_cubeDerivable [Nontrivial R]
    (hG : ∀ g ∈ G, g.totalDegree ≤ k + 1)
    (h : (1 : (V → Bool) → R) ∈ cubeDerivable (evalCubeHom V R '' {g | g ∈ G}) k) :
    RefutableInDegree (G ++ boolAxioms V R) (k + 1) := by
  obtain ⟨p, hp, hpd, h1⟩ := exists_mem_derivable_of_mem_cubeDerivable hG h
  have : (1 : MvPolynomial V R) ∈ derivable (G ++ boolAxioms V R) (k + 1) :=
    mem_derivable_of_evalCubeHom_eq hp (hpd.trans k.le_succ) (by simp) (by rw [h1, map_one])
  exact (mem_derivable.1 this).resolve_left one_ne_zero

end Cslib.Logic.PL.PC
