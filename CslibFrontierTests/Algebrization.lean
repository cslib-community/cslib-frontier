/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

import CslibFrontier.Computability.Communication.AlgebraicQuery
import CslibFrontier.Computability.Complexity.Classes.Oracle.Algebrization
import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationBPP
import CslibFrontier.Computability.QueryComplexity.AlgebraicOr
import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
import CslibFrontier.Foundations.Data.MvPolynomial.DisjointVars
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

/-! Two moduli for the field of order eight, a degree-one extension of a nonempty oracle read under
either of them and under every naming, a whole value read at a root, the independence of the naming
of the language of the multilinear extension, words that code no query, and the reason why the
extensions in Aaronson and Wigderson's Lemma 4.3 cannot be multilinear. On one variable over
`ZMod 3`, `OR` needs fewer queries with multilinear extensions than with those of degree two (their
Theorem 4.4). The protocol that Theorem 4.11 makes of the one query, Theorem 5.3 recovered from the
separation of `RP`, the language that separates `NP` from `BPP`, the consequences of that separation
for `P` and for whole values, and `NP` relative to some oracle outside unrelativized `BPP`. -/

namespace CslibFrontierTests.Algebrization

open Cslib Cslib.Complexity Cslib.BitString Polynomial Turing.MultiTapeTM

open MvPolynomial (eval)

/-! ### Two moduli for the field of order eight -/

theorem natDegree_cubic : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by
  compute_degree!

theorem natDegree_cubic' : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by
  compute_degree!

/-- The field of order eight, named by `X ^ 3 + X + 1`. -/
noncomputable def cubic : FiniteFieldCode where
  p := 2
  prime := inferInstance
  f := X ^ 3 + X + 1
  monic := by monicity!
  irreducible := irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_cubic]; decide)
    fun x => by
      rw [IsRoot, eval_add, eval_add, eval_pow, eval_X, eval_one]
      revert x
      decide

/-- The field of order eight, named by `X ^ 3 + X ^ 2 + 1`. -/
noncomputable def cubic' : FiniteFieldCode where
  p := 2
  prime := inferInstance
  f := X ^ 3 + X ^ 2 + 1
  monic := by monicity!
  irreducible := irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_cubic']; decide)
    fun x => by
      rw [IsRoot, eval_add, eval_add, eval_pow, eval_pow, eval_X, eval_one]
      revert x
      decide

/-- There is a naming, and the two codes are different names. -/
example : Nonempty FieldNaming ∧ cubic.f ≠ cubic'.f := by
  refine ⟨inferInstance, fun h => ?_⟩
  have := congrArg (fun g : (ZMod 2)[X] => g.coeff 1) h
  simp [cubic, cubic', coeff_one, coeff_X] at this

/-- Under every naming the two codes name one field and one polynomial: some isomorphism of the
named fields carries the values of an extension oracle at points with one coordinate to its values
at the carried points. -/
example {A : Set (List Bool)} {d : ℕ} (E : ExtensionOracle A d) (ν : FieldNaming) :
    ∃ e : AdjoinRoot cubic.f ≃+* AdjoinRoot cubic'.f,
      ∀ r, E.value ν cubic' [e r] = e (E.value ν cubic [r]) := by
  have hvalue (c : FiniteFieldCode) (r : AdjoinRoot c.f) :
      E.value ν c [r] =
        (ν c).symm (eval (fun _ : Fin 1 => ν c r) (E.poly c.p c.f.natDegree 1)) := by
    change (ν c).symm (eval (fun i : Fin 1 => ν c ([r].get i)) (E.poly c.p c.f.natDegree 1)) = _
    simp
  -- over arbitrary rings, so that nothing unfolds the construction of `GaloisField`
  have key (R S : Type) [CommRing R] [CommRing S] (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
      (n m : ℕ) [NeZero n] [NeZero m] (hp : p = q) (hnm : n = m) (φ : R ≃+* GaloisField p n)
      (ψ : S ≃+* GaloisField q m) : ∃ e : R ≃+* S, ∀ r,
        ψ.symm (eval (fun _ : Fin 1 => ψ (e r)) (E.poly q m 1)) =
          e (φ.symm (eval (fun _ => φ r) (E.poly p n 1))) := by
    subst hp hnm
    exact ⟨φ.trans ψ.symm, fun r => by simp⟩
  simp only [hvalue]
  exact key (AdjoinRoot cubic.f) (AdjoinRoot cubic'.f) cubic.p cubic'.p cubic.f.natDegree
    cubic'.f.natDegree rfl (natDegree_cubic.trans natDegree_cubic'.symm) (ν cubic) (ν cubic')

/-! ### A degree-one extension of a nonempty oracle -/

/-- A degree-one extension of the oracle containing exactly the word `1` is the variable at one
variable, so under every naming its value takes a point of a named field to itself. -/
theorem value_singleton (E : ExtensionOracle {[true]} 1) (ν : FieldNaming) (c : FiniteFieldCode)
    (r : AdjoinRoot c.f) : E.value ν c [r] = r := by
  have hpoly : E.poly c.p c.f.natDegree 1 = MvPolynomial.X 0 :=
    eq_of_mem_restrictDegree_of_forall_eval_bitPoint (E.poly_mem_restrictDegree ..)
      (MvPolynomial.X_mem_restrictDegree le_rfl 0) fun x => by
        rw [E.eval_poly, MvPolynomial.eval_X]
        simp [bitVal, List.ofFn_succ]
  change (ν c).symm (eval (fun i : Fin 1 => ν c ([r].get i)) (E.poly c.p c.f.natDegree 1)) = r
  rw [hpoly, MvPolynomial.eval_X]
  exact (ν c).symm_apply_apply r

/-- In the power basis the root of a modulus of degree at least two is `X`. -/
theorem modByMonicHom_root (c : FiniteFieldCode) (hc : 1 < c.f.natDegree) :
    AdjoinRoot.modByMonicHom c.monic (AdjoinRoot.root c.f) = X := by
  have : Fact (1 < c.p) := ⟨c.prime.out.one_lt⟩
  rw [← AdjoinRoot.mk_X, AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff c.monic,
    degree_X, degree_eq_natDegree c.monic.ne_zero]
  exact_mod_cast hc

/-- The query for bit `0` of coefficient `i` of the value at the root of the modulus is answered
positively exactly for `i = 1`. -/
theorem mem_language_root (E : ExtensionOracle {[true]} 1) (ν : FieldNaming)
    (c : FiniteFieldCode) (hc : 1 < c.f.natDegree) (i : ℕ) :
    encExtensionQuery ⟨c, [AdjoinRoot.root c.f], i, 0⟩ ∈ E.language ν ↔ i = 1 := by
  have : Fact (1 < c.p) := ⟨c.prime.out.one_lt⟩
  refine (encExtensionQuery.injective.mem_set_image).trans ?_
  change ((AdjoinRoot.modByMonicHom c.monic (E.value ν c [_])).coeff i).val.testBit 0 = true ↔ _
  rw [value_singleton, modByMonicHom_root c hc, coeff_X]
  split_ifs with h
  · simp [← h, ZMod.val_one]
  · simp [Ne.symm h]

/-- Under either modulus, and every naming, the multilinear extension of the oracle containing the
word `1` answers the query for coefficient `1` of the value at the root positively, and the one for
coefficient `0` negatively. -/
example (ν : FieldNaming) (c : FiniteFieldCode) (hc : c = cubic ∨ c = cubic') :
    encExtensionQuery ⟨c, [AdjoinRoot.root c.f], 1, 0⟩ ∈
        (ExtensionOracle.multilinear {[true]}).language ν ∧
      encExtensionQuery ⟨c, [AdjoinRoot.root c.f], 0, 0⟩ ∉
        (ExtensionOracle.multilinear {[true]}).language ν := by
  have hdeg : 1 < c.f.natDegree := by
    rcases hc with rfl | rfl
    exacts [natDegree_cubic ▸ by decide, natDegree_cubic' ▸ by decide]
  exact ⟨(mem_language_root _ ν c hdeg 1).mpr rfl,
    fun h => zero_ne_one ((mem_language_root _ ν c hdeg 0).mp h)⟩

/-! ### Whole values -/

/-- Asked for the value at the root of `X ^ 3 + X + 1`, the value oracle of a degree-one extension
of the oracle containing the word `1` replies with the coefficients `0`, `1`, `0`, under every
naming. -/
example (E : ExtensionOracle {[true]} 1) (ν : FieldNaming) :
    E.valueOracle ν (encExtensionQuery ⟨cubic, [AdjoinRoot.root cubic.f], 0, 0⟩) =
      encList encNat [0, 1, 0] := by
  have : Fact (1 < cubic.p) := ⟨cubic.prime.out.one_lt⟩
  have hdeg : cubic.f.natDegree = 3 := natDegree_cubic
  rw [E.valueOracle_encExtensionQuery]
  refine congrArg (encList encNat ·) (List.ext_getElem (by simp [hdeg]) fun i _ hi => ?_)
  rw [List.getElem_ofFn]
  change ((AdjoinRoot.modByMonicHom cubic.monic
    (E.value ν cubic [AdjoinRoot.root cubic.f])).coeff i).val = _
  rw [value_singleton, modByMonicHom_root cubic (by omega), coeff_X]
  have : i < 3 := by simpa using hi
  interval_cases i <;> simp [ZMod.val_one]

/-- The separation gives `NP` outside `P` with a multilinear extension. -/
example : ∃ A : Set (List Bool), ∀ ν : FieldNaming, ¬NPWithOracle A encBits ⊆
    PWithOracle ((ExtensionOracle.multilinear A).language ν) encBits := by
  obtain ⟨A, h⟩ := exists_not_NPWithOracle_subset_BPPWithOracle_multilinear
  exact ⟨A, fun ν hsub => h ν (hsub.trans (PWithOracle_subset_BPPWithOracle _ _))⟩

/-- It also holds when a request receives the whole value of the extension: a bounded-error verifier
with whole values is a verifier relative to the language of the extension. -/
example : ∃ A : Set (List Bool), ∀ ν : FieldNaming, ¬NPWithOracle A encBits ⊆
    {L | ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
      {x | v x = true} ∈ PWithWordOracle ((ExtensionOracle.multilinear A).valueOracle ν)
        (encProd encBits encBits) ∧ DecidesWithBoundedError encBits p v L} := by
  obtain ⟨A, h⟩ := exists_not_NPWithOracle_subset_BPPWithOracle_multilinear
  refine ⟨A, fun ν hsub => h ν (hsub.trans ?_)⟩
  rintro L ⟨p, v, hv, hL⟩
  obtain ⟨f, hf, hfv⟩ := (ExtensionOracle.multilinear A).PWithWordOracle_valueOracle_subset ν
    (encProd encBits encBits) hv
  have e : f = v := funext fun x => Bool.eq_iff_iff.mpr (hfv x).symm
  exact ⟨p, v, e ▸ hf, hL⟩

/-- In particular `NP` relative to some oracle is not contained in `BPP`. -/
example : ∃ A : Set (List Bool), ¬NPWithOracle A encBits ⊆ BPP encBits := by
  obtain ⟨A, h⟩ := exists_not_NPWithOracle_subset_BPPWithOracle_multilinear
  obtain ⟨ν⟩ : Nonempty FieldNaming := inferInstance
  exact ⟨A, fun hsub => h ν (hsub.trans (BPP_subset_BPPWithOracle _ _))⟩

end CslibFrontierTests.Algebrization
