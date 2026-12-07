/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Languages.Probabilistic.QueriesWith
import CslibFrontier.Foundations.BooleanAnalysis.MultiquadraticExtension

/-!
# The algebraic query complexity of `OR`

A **deterministic algebraic query algorithm** ([AaronsonWigderson2009], Definition 4.1) reads a
Boolean function `f` on the cube `{0, 1} ^ σ` through a polynomial over a field `F` that extends
`f`, with degree at most `c` in each variable: it asks for the values of the polynomial at points of
`F ^ σ`, adaptively. Here it is a program `Cslib.OracleComp` whose requests are points and whose
answers are field elements. Theorem 4.4 of the source says that for `c = 2`, over every field,
deciding whether `f` takes the value `true` needs as many queries as without the extension:
`2 ^ n` on `n = |σ|` variables.

The source's Definition 4.1 speaks of finite field extensions; Theorem 4.4 is stated, and proved
here, over every field. The fields are those of the lowest universe.

For the lower bound, answer every request with `0`. If fewer than `2 ^ n` points are requested,
then by Lemma 4.3 of the source (the case of one field of
`Cslib.BitString.exists_card_le_forall_exists_mem_restrictDegree_two`) some point of the cube can
be switched on by a polynomial of degree at most two in each variable that vanishes at all of them.
The program cannot tell this function from the zero function. For the upper bound, ask for the
values at the `2 ^ n` points of the cube.

## Main definitions

* `Cslib.BitString.ComputesFromExtensions`: a program computes a property of Boolean functions
  from their extensions of degree at most `c` in each variable.
* `Cslib.BitString.algebraicQueryComplexity`: the deterministic algebraic query complexity.

## Main results

* `Cslib.BitString.algebraicQueryComplexity_two_or`: Theorem 4.4, `D_{F,2}(OR) = 2 ^ n`.

## References

* [S. Aaronson and A. Wigderson, *Algebrization: a new barrier in complexity theory*]
  [AaronsonWigderson2009], Definition 4.1, Lemma 4.3 and Theorem 4.4.
-/

public section

open MvPolynomial

namespace Cslib.BitString

variable {σ F : Type} [Field F]

/-- The program **computes `g` from extensions** of degree at most `c` in each variable
([AaronsonWigderson2009], Definition 4.1): for every Boolean function `f` on the cube and every
such polynomial `p` over `F` extending `f`, the program, answered at each requested point with the
value of `p` there, returns `g f`. -/
@[expose] def ComputesFromExtensions (c : ℕ) (g : ((σ → Bool) → Bool) → Bool)
    (program : OracleComp (fun _ : σ → F => F) Bool) : Prop :=
  ∀ (f : (σ → Bool) → Bool) (p : MvPolynomial σ F), p ∈ restrictDegree σ F c →
    (∀ x, eval (bitPoint x) p = bitVal F (f x)) →
      OracleComp.interpret (m := Id) ((fun y => eval y p) : (σ → F) → F) program = g f

/-- The **deterministic algebraic query complexity** `D_{F,c}(g)` ([AaronsonWigderson2009],
Definition 4.1): the least `t` such that some program computes `g` from extensions of degree at most
`c` in each variable and requests at most `t` points on each of them. It is `0` if no program
computes `g`. -/
@[expose] noncomputable def algebraicQueryComplexity (σ F : Type) [Field F] (c : ℕ)
    (g : ((σ → Bool) → Bool) → Bool) : ℕ :=
  sInf {t | ∃ program : OracleComp (fun _ : σ → F => F) Bool, ComputesFromExtensions c g program ∧
    ∀ (f : (σ → Bool) → Bool) (p : MvPolynomial σ F), p ∈ restrictDegree σ F c →
      (∀ x, eval (bitPoint x) p = bitVal F (f x)) →
        (OracleComp.queriesWith ((fun y => eval y p) : (σ → F) → F) program).length ≤ t}

/-- A program that decides `OR` from extensions of degree at most two in each variable requests at
least `2 ^ |σ|` points when every answer is `0`. -/
private theorem two_pow_card_le_length_queriesWith_zero [Fintype σ]
    {program : OracleComp (fun _ : σ → F => F) Bool} {g : ((σ → Bool) → Bool) → Bool}
    (hg : ∀ f, g f = true ↔ ∃ x, f x = true) (h : ComputesFromExtensions 2 g program) :
    2 ^ Fintype.card σ ≤ (OracleComp.queriesWith (fun _ => (0 : F)) program).length := by
  classical
  by_contra hlt
  set Y := (OracleComp.queriesWith (fun _ => (0 : F)) program).toFinset with hY
  have hcard : Y.card < 2 ^ Fintype.card σ := (List.toFinset_card_le _).trans_lt (not_le.1 hlt)
  -- Lemma 4.3: some point of the cube can be switched on without changing any answer
  obtain ⟨B, hB, h43⟩ := exists_card_le_forall_exists_mem_restrictDegree_two (ι := Unit)
    (F := fun _ => F) (fun _ : σ → Bool => false) (fun _ => 0) (fun _ => zero_mem _)
    (fun _ _ => by simp [bitVal]) (fun _ => Y) Y.card fun s => by
      simpa using Nat.mul_le_mul_right Y.card (Finset.card_le_univ s)
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := Finset.univ)
    (by simpa using hB.trans_lt hcard)
  obtain ⟨p', hp'⟩ := h43 (fun x => decide (x = w)) fun x hx =>
    decide_eq_false fun hxw : x = w => hw (hxw ▸ hx)
  obtain ⟨hdeg, hcube, hY0⟩ := hp' ()
  have hsame := (OracleComp.interpret_id_congr (fun _ => (0 : F))
    ((fun y => eval y (p' ())) : (σ → F) → F) program
    fun y hy => (hY0 y (List.mem_toFinset.2 hy)).trans (map_zero _)).1
  have hzero : OracleComp.interpret (m := Id) (fun _ => (0 : F)) program =
      g fun _ => false := by
    simpa using h (fun _ => false) 0 (zero_mem _) fun _ => by simp [bitVal]
  have hone : g (fun x => decide (x = w)) = true := (hg _).2 ⟨w, by simp⟩
  have hfalse : ¬g (fun _ => false) = true := fun ht => by simpa using (hg _).1 ht
  exact hfalse (hzero.symm.trans (hsame.symm.trans ((h _ _ hdeg hcube).trans hone)))

open Classical in
/-- Asking for the values at a list of points, stopping at the first value `1`, finds whether there
is one, with at most one request for each point. -/
private theorem exists_program_any_eq_one (l : List (σ → F)) :
    ∃ program : OracleComp (fun _ : σ → F => F) Bool, ∀ answer : (σ → F) → F,
      (OracleComp.interpret (m := Id) answer program = true ↔ ∃ y ∈ l, answer y = 1) ∧
        (OracleComp.queriesWith answer program).length ≤ l.length := by
  induction l with
  | nil => exact ⟨pure false, fun _ => ⟨iff_of_false Bool.false_ne_true (by simp), le_rfl⟩⟩
  | cons y l ih =>
    obtain ⟨rest, h⟩ := ih
    refine ⟨OracleComp.query y >>= fun a : F => if a = 1 then pure true else rest,
      fun answer => ?_⟩
    rw [OracleComp.interpret_id_query_bind, OracleComp.queriesWith_query_bind]
    by_cases hy : answer y = 1
    · rw [ite_eq_left hy]
      exact ⟨iff_of_true rfl ⟨y, List.mem_cons_self, hy⟩, by simp⟩
    · rw [ite_eq_right hy]
      exact ⟨(h answer).1.trans (by simp [hy]), Nat.succ_le_succ (h answer).2⟩

/-- **Aaronson–Wigderson, Theorem 4.4** [AaronsonWigderson2009]: over every field, the
deterministic algebraic query complexity of `OR` for extensions of degree at most two in each
variable is `2 ^ n`, where `n = |σ|` is the number of variables. -/
theorem algebraicQueryComplexity_two_or (σ F : Type) [Fintype σ] [DecidableEq σ] [Field F] :
    algebraicQueryComplexity σ F 2 (fun f => decide (∃ x, f x = true)) = 2 ^ Fintype.card σ := by
  obtain ⟨program, h⟩ := exists_program_any_eq_one
    ((Finset.univ : Finset (σ → Bool)).toList.map (bitPoint (R := F)))
  have hlen : ((Finset.univ : Finset (σ → Bool)).toList.map (bitPoint (R := F))).length =
      2 ^ Fintype.card σ := by
    simp
  have hmem : 2 ^ Fintype.card σ ∈ {t | ∃ program : OracleComp (fun _ : σ → F => F) Bool,
      ComputesFromExtensions 2 (fun f => decide (∃ x, f x = true)) program ∧
        ∀ (f : (σ → Bool) → Bool) (p : MvPolynomial σ F), p ∈ restrictDegree σ F 2 →
          (∀ x, eval (bitPoint x) p = bitVal F (f x)) →
            (OracleComp.queriesWith ((fun y => eval y p) : (σ → F) → F) program).length ≤ t} := by
    refine ⟨program, fun f p _ hp => ?_, fun _ p _ _ => hlen ▸ (h _).2⟩
    rw [Bool.eq_iff_iff, (h _).1, decide_eq_true_eq]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, exists_exists_eq_and]
    exact exists_congr fun x => by rw [hp]; cases f x <;> simp [bitVal]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun t ⟨program, hc, ht⟩ => ?_)
  have h0 := ht (fun _ => false) 0 (zero_mem _) fun _ => by simp [bitVal]
  simp only [map_zero] at h0
  exact (two_pow_card_le_length_queriesWith_zero (fun _ => decide_eq_true_iff) hc).trans h0

end Cslib.BitString
