/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePiPrimitives
import CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Ternary indicators in binary field coordinates

Three univariate Lagrange indicators give a polynomial for one specified tuple of alphabet
symbols. The compiler sums these indicators over the rejecting tuples and places the factors
in the requested answer slots. For distinct slots each occupied variable has the individual
degree bound of the three formal variables in [BenSassonSudan2008], §5.2, pp. 582–583,
equation (5.5). For repeated slots the bound counts each factor placed in that slot. The
source-predicate tabulation and interpolation across addresses remain open under #8457.

## Main definitions

* `Cslib.PCP.ternaryPredicateTerms`: compile a local predicate from its rejecting tuples.

## Main results

* `Cslib.PCP.eval_polynomialOfTerms_ternaryPredicateTerms`: evaluation on the alphabet grid
  returns one exactly on the rejecting tuples and zero elsewhere.
* `Cslib.PCP.degreeOf_ternaryPredicateTerms_le`: bounds each answer degree in the compiled
  predicate by the slot multiplicity times the univariate degree bound.
* `Cslib.PCP.degreeOf_ternaryPredicateTerms_le_of_injective`: for distinct answer slots,
  each individual degree is at most the alphabet size minus one.
* `Cslib.PCP.computableInPolyTime_ternaryPredicateTerms`: the predicate compiler takes
  polynomial time in the framed inputs.
-/

public section

namespace Cslib.PCP

open BinaryField Turing.MultiTapeTM ComputableInPolyTime

private def indicatorTerms (tail : List Bool) (alphabet : List (List Bool)) (slot symbol : ℕ) :
    List PolynomialTerm :=
  let values := (List.range alphabet.length).map fun i => if symbol == i then [true] else []
  PolynomialTerm.ofCoefficients slot (interpolateWords tail alphabet values)

private theorem eval_indicatorTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (slot symbol : ℕ) (sample : Fin alphabet.length)
    (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true])))
    (hdistinct : Function.Injective fun i : Fin alphabet.length =>
      fieldOfBits (modulusBasis tail) (alphabet.getD i []))
    (hx : x slot = fieldOfBits (modulusBasis tail) (alphabet.getD sample [])) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (indicatorTerms tail alphabet slot symbol)) = if sample.val = symbol then 1 else 0 := by
  let values := (List.range alphabet.length).map fun i => if symbol == i then [true] else []
  rw [indicatorTerms, polynomialOfTerms_ofCoefficients]
  change MvPolynomial.eval x (Polynomial.toMvPolynomial slot _) = _
  rw [MvPolynomial.eval_toMvPolynomial, hx,
    eval_interpolateWords tail alphabet values hdistinct sample]
  dsimp only [values]
  rw [List.getD_map_range _ _ sample.isLt]
  simp only [beq_iff_eq]
  by_cases h : sample.val = symbol
  · simp [h, fieldOfBits_modulusBasis_one]
  · simp [h, Ne.symm h, fieldOfBits_nil]

private theorem polyTime_indicatorTerms {I : Type} {enc : I ↪ List Bool}
    {tail : I → List Bool} {alphabet : I → List (List Bool)} {slot symbol : I → ℕ}
    (htail : ComputableInPolyTime tail enc encBits)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hslot : ComputableInPolyTime slot enc encNat)
    (hsymbol : ComputableInPolyTime symbol enc encUnary) :
    ComputableInPolyTime (fun x => indicatorTerms (tail x) (alphabet x) (slot x) (symbol x))
      enc (encList PolynomialTerm.enc) := by
  have hvalues := mapWith (encB := encBits)
    (ite' (unary_beq (fst encUnary encUnary) (snd encUnary encUnary))
      (const ([true] : List Bool)) (const ([] : List Bool)))
    hsymbol (unary_range' halphabet.length_list')
  exact computableInPolyTime_ofCoefficients hslot
    (computableInPolyTime_interpolateWords htail halphabet hvalues)

/-- Compile an indicator of one ternary tuple. The three slots are binary indices, and each
symbol is a unary index into the explicit alphabet. -/
private def ternaryIndicatorTerms (table : List (List (List Bool))) (tail : List Bool)
    (alphabet : List (List Bool))
    (slots symbols : Fin 3 → ℕ) : List PolynomialTerm :=
  let factor := fun i => indicatorTerms tail alphabet (slots i) (symbols i)
  mulTerms table (mulTerms table (factor 0) (factor 1)) (factor 2)

/-- At a tuple of decoded alphabet symbols, evaluation is the indicator of the compiled tuple. -/
private theorem eval_polynomialOfTerms_ternaryIndicatorTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (slots symbols : Fin 3 → ℕ) (sample : Fin 3 → Fin alphabet.length)
    (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true])))
    (hdistinct : Function.Injective fun i : Fin alphabet.length =>
      fieldOfBits (modulusBasis tail) (alphabet.getD i []))
    (hx : ∀ i, x (slots i) = fieldOfBits (modulusBasis tail) (alphabet.getD (sample i) [])) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (ternaryIndicatorTerms (powerMulTable (tail ++ [true])) tail alphabet slots symbols)) =
      if ∀ i, (sample i).val = symbols i then 1 else 0 := by
  have heval (i : Fin 3) := eval_indicatorTerms tail alphabet (slots i) (symbols i) (sample i)
    x hdistinct (hx i)
  simp only [ternaryIndicatorTerms, polynomialOfTerms_mulTerms (isMulTable_modulusBasis tail),
    map_mul, heval]
  have hprod := Fintype.prod_boole (M₀ := AdjoinRoot (polyOfBits (tail ++ [true])))
    (p := fun i : Fin 3 => (sample i).val = symbols i)
  rw [Fin.prod_univ_three] at hprod
  exact hprod.trans (by split_ifs <;> rfl)

/-- Compiling the ternary indicator takes polynomial time in the framed inputs. -/
private theorem computableInPolyTime_ternaryIndicatorTerms {I : Type} {enc : I ↪ List Bool}
    {table : I → List (List (List Bool))}
    {tail : I → List Bool} {alphabet : I → List (List Bool)} {slots symbols : I → Fin 3 → ℕ}
    (htable : ComputableInPolyTime table enc encTable)
    (htail : ComputableInPolyTime tail enc encBits)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hslots : ComputableInPolyTime slots enc (encPi encNat))
    (hsymbols : ComputableInPolyTime symbols enc (encPi encUnary)) :
    ComputableInPolyTime
      (fun x => ternaryIndicatorTerms (table x) (tail x) (alphabet x) (slots x) (symbols x))
      enc (encList PolynomialTerm.enc) := by
  have hfactor (i : Fin 3) := polyTime_indicatorTerms htail halphabet
    ((pi_apply encNat i).comp hslots) ((pi_apply encUnary i).comp hsymbols)
  exact computableInPolyTime_mulTerms htable
    (computableInPolyTime_mulTerms htable (hfactor 0) (hfactor 1)) (hfactor 2)

/-- Compile the sum of the indicators for the listed rejecting tuples. The tuple coordinates
are indices into the alphabet. Each rejecting tuple should be listed once. Rows with an index
outside the alphabet have no effect at tuples drawn from the alphabet. -/
def ternaryPredicateTerms (tail : List Bool) (alphabet : List (List Bool))
    (slots : Fin 3 → ℕ) (rejecting : List (Fin 3 → ℕ)) : List PolynomialTerm :=
  let table := powerMulTable (tail ++ [true])
  rejecting.flatMap (ternaryIndicatorTerms table tail alphabet slots)

/-- For distinct rejecting tuples, the polynomial is one on the listed tuples and zero on
every other tuple of decoded alphabet symbols. -/
theorem eval_polynomialOfTerms_ternaryPredicateTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (slots : Fin 3 → ℕ) (rejecting : List (Fin 3 → ℕ)) (hnodup : rejecting.Nodup)
    (sample : Fin 3 → Fin alphabet.length) (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true])))
    (hdistinct : Function.Injective fun i : Fin alphabet.length =>
      fieldOfBits (modulusBasis tail) (alphabet.getD i []))
    (hx : ∀ i, x (slots i) = fieldOfBits (modulusBasis tail) (alphabet.getD (sample i) [])) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (ternaryPredicateTerms tail alphabet slots rejecting)) =
      if (fun i => (sample i).val) ∈ rejecting then 1 else 0 := by
  classical
  rw [ternaryPredicateTerms, polynomialOfTerms_flatMap, ← List.sum_toFinset _ hnodup, map_sum]
  simp only [eval_polynomialOfTerms_ternaryIndicatorTerms tail alphabet slots _ sample x
    hdistinct hx, ← funext_iff, Finset.sum_ite_eq, List.mem_toFinset]

/-- Each occurrence of slot `j` contributes at most the alphabet size minus one to its degree. -/
theorem degreeOf_ternaryPredicateTerms_le (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (slots : Fin 3 → ℕ) (rejecting : List (Fin 3 → ℕ)) (j : ℕ) :
    (polynomialOfTerms (modulusBasis tail)
      (ternaryPredicateTerms tail alphabet slots rejecting)).degreeOf j ≤
      (Finset.univ.filter (fun i => j = slots i)).card * (alphabet.length - 1) := by
  have hfactor (slot symbol : ℕ) :
      (polynomialOfTerms (modulusBasis tail) (indicatorTerms tail alphabet slot symbol)).degreeOf j
        ≤ if j = slot then alphabet.length - 1 else 0 := by
    rw [indicatorTerms, polynomialOfTerms_ofCoefficients]
    change (Polynomial.toMvPolynomial slot _).degreeOf j ≤ _
    refine (MvPolynomial.degreeOf_toMvPolynomial_le _ slot j).trans ?_
    split_ifs
    · exact Polynomial.natDegree_le_pred_of_degree_lt (degree_interpolateWords_lt _ _ _)
    · exact Nat.zero_le _
  have hbudget :
      (∑ i : Fin 3, if j = slots i then alphabet.length - 1 else 0) =
        (Finset.univ.filter (fun i => j = slots i)).card * (alphabet.length - 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
  have hrow (symbols : Fin 3 → ℕ) :
      (polynomialOfTerms (modulusBasis tail) (ternaryIndicatorTerms
        (powerMulTable (tail ++ [true])) tail alphabet slots symbols)).degreeOf j ≤
        (Finset.univ.filter (fun i => j = slots i)).card * (alphabet.length - 1) := by
    simp only [ternaryIndicatorTerms, polynomialOfTerms_mulTerms (isMulTable_modulusBasis tail)]
    let factor (i : Fin 3) :=
      polynomialOfTerms (modulusBasis tail) (indicatorTerms tail alphabet (slots i) (symbols i))
    change (factor 0 * factor 1 * factor 2).degreeOf j ≤ _
    rw [← Fin.prod_univ_three factor, ← hbudget]
    exact (MvPolynomial.degreeOf_prod_le j _ factor).trans
      (Finset.sum_le_sum fun i _ => hfactor (slots i) (symbols i))
  rw [ternaryPredicateTerms, polynomialOfTerms_flatMap, ← Fin.sum_univ_fun_getElem]
  exact (MvPolynomial.degreeOf_sum_le j _ _).trans
    (Finset.sup_le fun i _ => hrow rejecting[i])

/-- Placing the three variables in distinct slots preserves the individual degree bound of the
local predicate polynomial. -/
theorem degreeOf_ternaryPredicateTerms_le_of_injective (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (slots : Fin 3 → ℕ) (hslots : Function.Injective slots)
    (rejecting : List (Fin 3 → ℕ)) (j : ℕ) :
    (polynomialOfTerms (modulusBasis tail)
      (ternaryPredicateTerms tail alphabet slots rejecting)).degreeOf j ≤ alphabet.length - 1 := by
  have hcard : (Finset.univ.filter fun i => j = slots i).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi k hk => hslots ?_
    exact (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hk).2
  exact (degreeOf_ternaryPredicateTerms_le tail alphabet slots rejecting j).trans
    ((Nat.mul_le_mul_right _ hcard).trans_eq (one_mul _))

/-- Compiling the predicate takes polynomial time in the explicit alphabet and the framed
list of rejecting tuples, with unary symbol indices and binary slots. -/
@[fun_prop]
theorem computableInPolyTime_ternaryPredicateTerms {I : Type} {enc : I ↪ List Bool}
    {tail : I → List Bool} {alphabet : I → List (List Bool)} {slots : I → Fin 3 → ℕ}
    {rejecting : I → List (Fin 3 → ℕ)}
    (htail : ComputableInPolyTime tail enc encBits)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hslots : ComputableInPolyTime slots enc (encPi encNat))
    (hrejecting : ComputableInPolyTime rejecting enc (encList (encPi encUnary))) :
    ComputableInPolyTime
      (fun x => ternaryPredicateTerms (tail x) (alphabet x) (slots x) (rejecting x))
      enc (encList PolynomialTerm.enc) := by
  let tuple := encPi (Index := Fin 3) encUnary
  let params := encProd encTable
    (encProd encBits (encProd (encList encBits) (encPi (Index := Fin 3) encNat)))
  let hin := fst params tuple
  have htable := computableInPolyTime_powerMulTable.comp (bitsAppend htail (const [true]))
  have hfixed := htable.prod (htail.prod (halphabet.prod hslots))
  refine flatMapWith (encP := params) (encA := tuple)
    (f := fun p => ternaryIndicatorTerms p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
    (par := fun x => (powerMulTable (tail x ++ [true]), tail x, alphabet x, slots x))
    (list := rejecting) ?_ hfixed hrejecting
  exact computableInPolyTime_ternaryIndicatorTerms (enc := encProd params tuple)
    (table := fun p => p.1.1) (tail := fun p => p.1.2.1) (alphabet := fun p => p.1.2.2.1)
    (slots := fun p => p.1.2.2.2) (symbols := Prod.snd)
    hin.fst' hin.snd'.fst' hin.snd'.snd'.fst' hin.snd'.snd'.snd' (snd params tuple)

end Cslib.PCP
