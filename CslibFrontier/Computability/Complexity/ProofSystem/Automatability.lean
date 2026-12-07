/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.DisjointPairs
public import CslibFrontier.Computability.Complexity.ProofSystem.Razborov
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.P.Complement
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.Enumeration

/-!
# Automatability, Weak Automatability, and Pudlák's Equivalence

A Cook–Reckhow refutation system `S : ProofSystem encCNF UNSAT` is *automatable*
(`Cslib.Complexity.ProofSystem.IsAutomatable`) when a polynomial-time algorithm maps every
yes-instance `⟨φ, b⟩` of Razborov's canonical disjoint `NP` pair `S.canonicalPair` — encoded with
`φ` in `encCNF` and `b` in unary via `encCanonicalPairUnary` — to an `S`-refutation of `φ`
[Bonet, Pitassi and Raz][BonetPitassiRaz2000], [Atserias and Bonet][AtseriasBonet2004]. Because the
proof-length target `b` is presented in unary, any polynomial-time automating algorithm produces
proofs of length polynomial in `|encCNF φ| + b`
(`Cslib.Complexity.ProofSystem.IsAutomatable.exists_poly_length_le`), matching the standard proof
complexity requirement that proof search runs in time polynomial in the formula size plus the
shortest existing `S`-refutation length.

A proof system `S` is *weakly automatable* (`Cslib.Complexity.ProofSystem.IsWeaklyAutomatable`)
when some automatable proof system `T` simulates `S` [Atserias and Bonet][AtseriasBonet2004].
**Pudlák's theorem**
(`Cslib.Complexity.ProofSystem.isWeaklyAutomatable_iff_canonicalPair_mem_PromiseP`,
[Pudlák][Pudlak2003], [Atserias and Bonet][AtseriasBonet2004]) characterizes weak automatability
via promise complexity: `S` is weakly automatable if and only if `S.canonicalPair` lies
in `PromiseP encCanonicalPairUnary`. In particular, any weakly automatable polynomially bounded
proof system puts `SAT` into `P`
(`Cslib.Complexity.ProofSystem.PolynomiallyBounded.SAT_mem_P_of_isWeaklyAutomatable`), whereas the
exponentially long exhaustive refutation system `Cslib.Complexity.ProofSystem.unsatExhaustive` is
unconditionally automatable (`Cslib.Complexity.ProofSystem.unsatExhaustive_isAutomatable`).

## Main definitions

* `Cslib.Complexity.ProofSystem.IsAutomatable`: polynomial-time proof search on
  `S.canonicalPair.yes` [BonetPitassiRaz2000].
* `Cslib.Complexity.ProofSystem.IsWeaklyAutomatable`: simulation by an automatable proof system
  [AtseriasBonet2004].
* `Cslib.Complexity.ProofSystem.unsatExhaustive`: canonical exhaustive refutation system on
  `UNSAT`, serving as an unconditional witness for `IsAutomatable`.

## Main results

* `Cslib.Complexity.ProofSystem.IsAutomatable.exists_poly_length_le`: automating algorithms emit
  proofs of length polynomial in `|encCNF x.formula| + x.bound`.
* `Cslib.Complexity.ProofSystem.IsAutomatable.isWeaklyAutomatable`,
  `Cslib.Complexity.ProofSystem.IsAutomatable.canonicalPair_mem_PromiseP`,
  `Cslib.Complexity.ProofSystem.IsWeaklyAutomatable.of_simulates`: basic closure properties.
* `Cslib.Complexity.ProofSystem.isWeaklyAutomatable_iff_canonicalPair_mem_PromiseP`: **Pudlák's
  theorem** equating weak automatability of `S` with `S.canonicalPair ∈ PromiseP` [Pudlak2003],
  [AtseriasBonet2004].
* `Cslib.Complexity.ProofSystem.PolynomiallyBounded.SAT_mem_P_of_isWeaklyAutomatable`: a
  polynomially bounded weakly automatable system implies `SAT ∈ P`.
* `Cslib.Complexity.ProofSystem.ofDecider_isAutomatable`,
  `Cslib.Complexity.ProofSystem.unsatExhaustive_isAutomatable`: decidable and exhaustive
  automatability witnesses.

## References

* [A. Atserias, M. L. Bonet, *On the automatizability of resolution and related propositional
  proof systems*][AtseriasBonet2004]
* [M. L. Bonet, T. Pitassi, R. Raz, *On interpolation and automatization for Frege
  systems*][BonetPitassiRaz2000]
* [P. Pudlák, *On reducibility and symmetry of disjoint NP pairs*][Pudlak2003]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The CNF formula containing the empty clause `[[]]` is unsatisfiable. -/
theorem empty_clause_mem_UNSAT : ([[]] : CNF ℕ) ∈ UNSAT :=
  fun ⟨_, h⟩ => by simp at h

private theorem empty_cnf_mem_SAT : ([] : CNF ℕ) ∈ SAT :=
  ⟨fun _ => false, rfl⟩

namespace ProofSystem

/-! ### Automatability, weak automatability, and Pudlák's theorem -/

/-- A Cook–Reckhow refutation system `S` for `UNSAT` is **automatable**
[BonetPitassiRaz2000, Section 2], [AtseriasBonet2004, Section 2] if a polynomial-time algorithm maps
every yes-instance `⟨φ, b⟩` of `S.canonicalPair` (where `φ` has an `S`-proof of length at most `b`,
with the target budget `b` presented in unary `1^b`) to a valid `S`-proof of `φ`. Passing `(φ, 1^b)`
is the standard finite-input formulation equivalent by doubling search on `b` to running in time
polynomial in `|encCNF φ| + min_{|π| : S π = φ} |π|`. -/
@[expose] def IsAutomatable (S : ProofSystem encCNF UNSAT) : Prop :=
  ∃ A : CanonicalPairInstance → List Bool,
    ComputableInPolyTime A encCanonicalPairUnary encBits ∧
      ∀ x ∈ S.canonicalPair.yes, S (A x) = x.formula

/-- Any polynomial-time automating algorithm produces proofs whose bit-length is bounded by a
polynomial in `|encCNF x.formula| + x.bound`. -/
theorem IsAutomatable.exists_poly_length_le {S : ProofSystem encCNF UNSAT} (hS : S.IsAutomatable) :
    ∃ A : CanonicalPairInstance → List Bool,
      ComputableInPolyTime A encCanonicalPairUnary encBits ∧
        ∃ p : Polynomial ℕ, ∀ x ∈ S.canonicalPair.yes,
          S (A x) = x.formula ∧
            (A x).length ≤ p.eval ((encCNF x.formula).length + x.bound) := by
  obtain ⟨A, hA, hAyes⟩ := hS
  obtain ⟨c, d, hlen⟩ := hA.polyBounded_length.exists_le
  let p : Polynomial ℕ := .C c * (2 * .X + 2) ^ d
  refine ⟨A, hA, p, fun x hx => ⟨hAyes x hx, (hlen x).trans ?_⟩⟩
  have henc : (encCanonicalPairUnary x).length + 1 ≤
      2 * ((encCNF x.formula).length + x.bound) + 2 := by
    simp only [encCanonicalPairUnary_apply, encCanonicalPairUnaryFields, length_encProd,
      encUnary_apply, List.length_replicate]
    omega
  simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left henc d)

/-- A Cook–Reckhow refutation system `S` for `UNSAT` is **weakly automatable**
[AtseriasBonet2004] if some automatable refutation system `T` simulates `S`. -/
@[expose] def IsWeaklyAutomatable (S : ProofSystem encCNF UNSAT) : Prop :=
  ∃ T : ProofSystem encCNF UNSAT, T.Simulates S ∧ T.IsAutomatable

/-- Every automatable proof system is weakly automatable. -/
theorem IsAutomatable.isWeaklyAutomatable {S : ProofSystem encCNF UNSAT} (hS : S.IsAutomatable) :
    S.IsWeaklyAutomatable :=
  ⟨S, .refl, hS⟩

/-- Weak automatability transfers downward along simulation: if `T` is weakly automatable and
simulates `S`, then `S` is weakly automatable. -/
theorem IsWeaklyAutomatable.of_simulates {S T : ProofSystem encCNF UNSAT}
    (hT : T.IsWeaklyAutomatable) (hTS : T.Simulates S) : S.IsWeaklyAutomatable :=
  let ⟨U, hUT, hU⟩ := hT
  ⟨U, hUT.trans hTS, hU⟩

/-- If `S` is automatable, its canonical disjoint `NP` pair lies in `PromiseP`: run the automating
algorithm and check whether `S` outputs the target formula. -/
theorem IsAutomatable.canonicalPair_mem_PromiseP {S : ProofSystem encCNF UNSAT}
    (hS : S.IsAutomatable) : S.canonicalPair ∈ PromiseP encCanonicalPairUnary := by
  obtain ⟨A, hA, hAyes⟩ := hS
  refine mem_PromiseP_iff.2 ⟨fun x => decide (S (A x) = x.formula),
    decide_eq' (S.computable.comp hA) (encCanonicalPairUnary_formula_polyTime id'),
    fun x hx => decide_eq_true (hAyes x hx), fun x hx => ?_⟩
  rw [no_canonicalPair] at hx
  rw [decide_eq_false_iff_not]
  intro heq
  exact (heq ▸ S.mem (A x)) hx

/-- **Pudlák's Theorem** [Pudlak2003], [AtseriasBonet2004]: a Cook–Reckhow refutation system `S` is
weakly automatable if and only if its canonical disjoint `NP` pair lies in `PromiseP`. -/
theorem isWeaklyAutomatable_iff_canonicalPair_mem_PromiseP {S : ProofSystem encCNF UNSAT} :
    S.IsWeaklyAutomatable ↔ S.canonicalPair ∈ PromiseP encCanonicalPairUnary := by
  constructor
  · rintro ⟨T, hTS, hT⟩
    exact hTS.canonicalPair_reducible.mem_PromiseP hT.canonicalPair_mem_PromiseP
  · intro hsep
    obtain ⟨sep, hsepPoly, hyes, hno⟩ := mem_PromiseP_iff.1 hsep
    let sep' : CanonicalPairInstance → Bool := fun x =>
      decide (x.formula = [[]]) || (List.range (x.bound + 1)).any fun b => sep ⟨x.formula, b⟩
    have hrange : ComputableInPolyTime (fun x : CanonicalPairInstance => List.range (x.bound + 1))
        encCanonicalPairUnary (encList encUnary) := by
      have hsucc : ComputableInPolyTime (fun x : CanonicalPairInstance => x.bound + 1)
          encCanonicalPairUnary encUnary := by
        have hb := encCanonicalPairUnary_bound_polyTime (id' (encIn := encCanonicalPairUnary))
        fun_prop
      exact range.comp hsucc
    have htest : ComputableInPolyTime
        (fun p : CanonicalPairInstance × ℕ => sep ⟨p.1.formula, p.2⟩)
        (encProd encCanonicalPairUnary encUnary) encBool :=
      hsepPoly.comp (encCanonicalPairUnary_mk_polyTime
        (encCanonicalPairUnary_formula_polyTime (fst encCanonicalPairUnary encUnary))
        (snd encCanonicalPairUnary encUnary))
    have hsep' : ComputableInPolyTime sep' encCanonicalPairUnary encBool :=
      bool_or' (decide_eq' (encCanonicalPairUnary_formula_polyTime id') (const [[]]))
        (anyWithInput hrange htest)
    have hsep'_unsat : ∀ y : CanonicalPairInstance, sep' y = true → y.formula ∈ UNSAT := by
      intro y hy
      simp only [sep', Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hy
      rcases hy with heq | ⟨b, _, hb⟩
      · exact heq ▸ empty_clause_mem_UNSAT
      · intro hsat
        have hmem_no : (⟨y.formula, b⟩ : CanonicalPairInstance) ∈ S.canonicalPair.no := by
          rw [no_canonicalPair]
          exact hsat
        have hf : sep ⟨y.formula, b⟩ = false := hno ⟨y.formula, b⟩ hmem_no
        exact Bool.false_ne_true (hf.symm.trans hb)
    have hsep'_mono : ∀ {φ : CNF ℕ} {b₁ b₂ : ℕ}, b₁ ≤ b₂ →
        sep' ⟨φ, b₁⟩ = true → sep' ⟨φ, b₂⟩ = true := by
      intro φ b₁ b₂ hle h₁
      simp only [sep', Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_range] at h₁ ⊢
      rcases h₁ with heq | ⟨b, hb, hsep_b⟩
      · exact Or.inl heq
      · exact Or.inr ⟨b, by omega, hsep_b⟩
    have hsep'_proof : ∀ π : List Bool, sep' ⟨S π, π.length⟩ = true := by
      intro π
      have hmem : (⟨S π, π.length⟩ : CanonicalPairInstance) ∈ S.canonicalPair.yes := by
        rw [yes_canonicalPair]
        exact ⟨π, rfl, le_rfl⟩
      simp only [sep', Bool.or_eq_true, List.any_eq_true, List.mem_range]
      exact Or.inr ⟨π.length, Nat.lt_succ_self _, hyes _ hmem⟩
    have hb_le : ∀ z : CanonicalPairInstance, z.bound ≤ (encCanonicalPairUnary z).length :=
      fun z => by
        simpa only [encUnary_apply, List.length_replicate] using
          encCanonicalPairUnary_bound_length_le z
    let validCert : List Bool → Bool := fun π =>
      let y := decoderCanonicalPairUnary.decode π
      decide (y.bound ≤ π.length) && sep' y
    have hvalid : ComputableInPolyTime validCert encBits encBool :=
      bool_and'
        (unary_le'
          (encCanonicalPairUnary_bound_polyTime decoderCanonicalPairUnary.computableInPolyTime)
          length_bits)
        (hsep'.comp decoderCanonicalPairUnary.computableInPolyTime)
    let T : ProofSystem encCNF UNSAT :=
      { toFun := fun π =>
          if validCert π then (decoderCanonicalPairUnary.decode π).formula else [[]]
        computable := hvalid.ite'
          (encCanonicalPairUnary_formula_polyTime decoderCanonicalPairUnary.computableInPolyTime)
          (const [[]])
        range_eq := by
          refine Set.Subset.antisymm ?_ fun φ hφ => ?_
          · rintro _ ⟨π, rfl⟩
            dsimp only
            split_ifs with h
            · simp only [validCert, Bool.and_eq_true] at h
              exact hsep'_unsat _ h.2
            · exact empty_clause_mem_UNSAT
          · obtain ⟨π₀, hπ₀⟩ := S.exists_eq hφ
            refine ⟨encCanonicalPairUnary ⟨φ, π₀.length⟩, ?_⟩
            dsimp only
            have hok : sep' ⟨φ, π₀.length⟩ = true := hπ₀ ▸ hsep'_proof π₀
            have hv : validCert (encCanonicalPairUnary ⟨φ, π₀.length⟩) = true := by
              simp only [validCert, decoderCanonicalPairUnary.decode_enc,
                decide_eq_true (hb_le ⟨φ, π₀.length⟩), hok, Bool.and_self]
            simp only [hv, ↓reduceIte, decoderCanonicalPairUnary.decode_enc] }
    have hPSim : T.PSimulates S := by
      refine ⟨fun π => encCanonicalPairUnary ⟨S π, π.length⟩,
        (encCanonicalPairUnary_mk_polyTime S.computable length_bits).of_enc_eq fun _ => rfl,
        fun π => ?_⟩
      change (if validCert (encCanonicalPairUnary ⟨S π, π.length⟩) then _ else [[]]) = S π
      have hv : validCert (encCanonicalPairUnary ⟨S π, π.length⟩) = true := by
        simp only [validCert, decoderCanonicalPairUnary.decode_enc,
          decide_eq_true (hb_le ⟨S π, π.length⟩), hsep'_proof π, Bool.and_self]
      simp only [hv, ↓reduceIte, decoderCanonicalPairUnary.decode_enc]
    refine ⟨T, hPSim.simulates, encCanonicalPairUnary,
      id'.of_enc_eq fun _ => rfl, fun x hx => ?_⟩
    rw [yes_canonicalPair] at hx
    obtain ⟨π, hTπ, hlen⟩ := hx
    change (if validCert (encCanonicalPairUnary x) then _ else [[]]) = x.formula
    rw [decoderCanonicalPairUnary.decode_enc]
    by_cases htriv : x.formula = [[]]
    · simp only [htriv, ite_self]
    · change (if validCert π then
        (decoderCanonicalPairUnary.decode π).formula else [[]]) = x.formula at hTπ
      split_ifs at hTπ with hdec
      · simp only [validCert, Bool.and_eq_true, decide_eq_true_eq] at hdec
        have hbound : (decoderCanonicalPairUnary.decode π).bound ≤ x.bound := hdec.1.trans hlen
        have hx_ok : sep' x = true := by
          cases x with
          | mk formula bound =>
            dsimp only at hTπ hbound ⊢
            rw [← hTπ]
            exact hsep'_mono hbound hdec.2
        have hv : validCert (encCanonicalPairUnary x) = true := by
          simp only [validCert, decoderCanonicalPairUnary.decode_enc,
            decide_eq_true (hb_le x), hx_ok, Bool.and_self]
        simp only [hv, ↓reduceIte]
      · exact absurd hTπ.symm htriv

/-- If `S` is polynomially bounded and weakly automatable, then `SAT ∈ P`
[BonetPitassiRaz2000], [Pudlak2003]. -/
theorem PolynomiallyBounded.SAT_mem_P_of_isWeaklyAutomatable {S : ProofSystem encCNF UNSAT}
    (hpb : S.PolynomiallyBounded) (hwa : S.IsWeaklyAutomatable) :
    SAT ∈ Cslib.Complexity.P encCNF :=
  hpb.SAT_mem_P_of_canonicalPair_mem_PromiseP
    (isWeaklyAutomatable_iff_canonicalPair_mem_PromiseP.1 hwa)

/-! ### Concrete witnesses of `IsAutomatable` -/

/-- Any `ofDecider` proof system on `UNSAT` (built from a hypothetical polynomial-time decider `d`
for `UNSAT`) is automatable via `x ↦ encCNF x.formula`. -/
theorem ofDecider_isAutomatable {d : CNF ℕ → Bool}
    (hd : ComputableInPolyTime d encCNF encBool) (hL : ∀ φ, φ ∈ UNSAT ↔ d φ = true)
    {φ₀ : CNF ℕ} (hφ₀ : φ₀ ∈ UNSAT) :
    (ofDecider cnfDecoder hd hL hφ₀).IsAutomatable := by
  refine ⟨fun x => encCNF x.formula,
    encoding_comp (encCanonicalPairUnary_formula_polyTime id'), fun x hx => ?_⟩
  rw [yes_canonicalPair] at hx
  obtain ⟨π, hπ, _⟩ := hx
  exact ofDecider_enc cnfDecoder hd hL hφ₀ (hπ ▸ (ofDecider cnfDecoder hd hL hφ₀).mem π)

private theorem isVerifier_UNSAT_compl :
    IsVerifier encCNF Polynomial.X SAT.verifier UNSATᶜ := by
  simpa only [← compl_SAT, compl_compl] using SAT.isVerifier

private def unsatExhaustiveAccepts (π : List Bool) : Bool :=
  decide ((encCNF (verifierInstance cnfDecoder π)).length ≤ Nat.log 2 π.length) &&
    (BitString.enumList
      (min (encCNF (verifierInstance cnfDecoder π)).length (Nat.log 2 π.length))).all
        fun w => !SAT.verifier (verifierInstance cnfDecoder π, w)

private theorem computableInPolyTime_unsatExhaustiveAccepts :
    ComputableInPolyTime unsatExhaustiveAccepts encBits encBool := by
  have hi : ComputableInPolyTime (verifierInstance cnfDecoder) encBits encCNF :=
    cnfDecoder.computableInPolyTime.comp undelimit
  have hlen : ComputableInPolyTime
      (fun π => (encCNF (verifierInstance cnfDecoder π)).length) encBits encUnary :=
    (encoding_length encCNF).comp hi
  have hlog : ComputableInPolyTime (fun π : List Bool => Nat.log 2 π.length) encBits encUnary :=
    ComputableInPolyTime.unary_log_two.comp length_bits
  have henum : ComputableInPolyTime
      (fun π => BitString.enumList
        (min (encCNF (verifierInstance cnfDecoder π)).length (Nat.log 2 π.length)))
      encBits (encList encBits) :=
    bitsEnumList_of_le_mul_log (c := 1) (unary_min' hlen hlog) fun π => by
      simp only [encBits_apply, one_mul]
      exact (min_le_right _ _).trans (Nat.le_succ _)
  have htest : ComputableInPolyTime
      (fun q : List Bool × List Bool => !SAT.verifier (verifierInstance cnfDecoder q.1, q.2))
      (encProd encBits encBits) encBool :=
    bool_not.comp (SAT.computableInPolyTime_verifier.comp ((hi.comp (fst _ _)).prod (snd _ _)))
  exact bool_and' (ComputableInPolyTime.unary_le' hlen hlog) (allWithInput henum htest)

private theorem mem_of_unsatExhaustiveAccepts {π : List Bool}
    (h : unsatExhaustiveAccepts π = true) : verifierInstance cnfDecoder π ∈ UNSAT := by
  simp only [unsatExhaustiveAccepts, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  by_contra hnot
  obtain ⟨w, hw, hVw⟩ := (isVerifier_UNSAT_compl _).1 hnot
  simp only [Polynomial.eval_X] at hw
  exact Bool.false_ne_true ((h.2 w
    (by rw [min_eq_left h.1, BitString.mem_enumList, hw])).symm.trans hVw)

private theorem unsatExhaustiveAccepts_delimit_append_replicate {φ : CNF ℕ} (hφ : φ ∈ UNSAT) :
    unsatExhaustiveAccepts
      (delimit (encCNF φ) ++ List.replicate (2 ^ (encCNF φ).length) false) = true := by
  set m := (encCNF φ).length
  have hi : verifierInstance cnfDecoder
      (delimit (encCNF φ) ++ List.replicate (2 ^ m) false) = φ := by
    rw [verifierInstance, undelimit_delimit_append, cnfDecoder.decode_enc]
  have hm : m ≤ Nat.log 2 (delimit (encCNF φ) ++ List.replicate (2 ^ m) false).length :=
    Nat.le_log_of_pow_le (by decide) (by simp)
  simp only [unsatExhaustiveAccepts, hi, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  refine ⟨hm, fun w hw => by_contra fun hVw => ?_⟩
  rw [min_eq_left hm, BitString.mem_enumList] at hw
  exact (isVerifier_UNSAT_compl φ).2
    ⟨w, by simpa only [Polynomial.eval_X] using hw, by simpa using hVw⟩ hφ

/-- The canonical exhaustive truth-table refutation system on `UNSAT`. -/
noncomputable def unsatExhaustive : ProofSystem encCNF UNSAT where
  toFun π := if unsatExhaustiveAccepts π then verifierInstance cnfDecoder π else [[]]
  computable := computableInPolyTime_unsatExhaustiveAccepts.ite'
    (cnfDecoder.computableInPolyTime.comp undelimit) (const [[]])
  range_eq := by
    refine Set.Subset.antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with h
      · exact mem_of_unsatExhaustiveAccepts h
      · exact empty_clause_mem_UNSAT
    · refine ⟨delimit (encCNF φ) ++ List.replicate (2 ^ (encCNF φ).length) false, ?_⟩
      simp only [unsatExhaustiveAccepts_delimit_append_replicate hφ, ↓reduceIte,
        verifierInstance, undelimit_delimit_append, cnfDecoder.decode_enc]

private theorem unsatExhaustive_delimit_append_replicate {φ : CNF ℕ} (hφ : φ ∈ UNSAT) :
    unsatExhaustive (delimit (encCNF φ) ++ List.replicate (2 ^ (encCNF φ).length) false) = φ := by
  change (if _ then _ else _) = φ
  simp only [unsatExhaustiveAccepts_delimit_append_replicate hφ, ↓reduceIte, verifierInstance,
    undelimit_delimit_append, cnfDecoder.decode_enc]

private theorem length_le_log_of_unsatExhaustive_eq_of_ne {π : List Bool} {φ : CNF ℕ}
    (hπ : unsatExhaustive π = φ) (hne : φ ≠ [[]]) :
    (encCNF φ).length ≤ Nat.log 2 π.length := by
  change (if unsatExhaustiveAccepts π then verifierInstance cnfDecoder π else [[]]) = φ at hπ
  split_ifs at hπ with hacc
  · rw [← hπ]
    simp only [unsatExhaustiveAccepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact hacc.1
  · exact absurd hπ.symm hne

/-- **Unconditional automatability of `unsatExhaustive`**: because `x.bound` is given in unary and
every non-default `unsatExhaustive`-proof of `φ` has length at least `2 ^ |encCNF φ|`, padding the
framed encoding of `x.formula` with `2 ^ min |encCNF x.formula| ⌊log₂ x.bound⌋` zero bits runs in
polynomial time and recovers a valid proof on every yes-instance. -/
theorem unsatExhaustive_isAutomatable : unsatExhaustive.IsAutomatable := by
  let cap : CanonicalPairInstance → ℕ := fun x =>
    min (encCNF x.formula).length (Nat.log 2 x.bound)
  have hcap : ComputableInPolyTime cap encCanonicalPairUnary encUnary :=
    unary_min' ((encoding_length encCNF).comp (encCanonicalPairUnary_formula_polyTime id'))
      (unary_log_two.comp (encCanonicalPairUnary_bound_polyTime id'))
  have henum : ComputableInPolyTime (fun x => BitString.enumList (cap x))
      encCanonicalPairUnary (encList encBits) := by
    refine bitsEnumList_of_le_mul_log (c := 1) hcap fun x => ?_
    simp only [cap, one_mul]
    have hbnd : x.bound ≤ (encCanonicalPairUnary x).length := by
      simpa only [encUnary_apply, List.length_replicate] using
        encCanonicalPairUnary_bound_length_le x
    exact (min_le_right _ _).trans ((Nat.log_mono_right hbnd).trans (Nat.le_succ _))
  have hpow : ComputableInPolyTime (fun x => 2 ^ cap x) encCanonicalPairUnary encUnary := by
    simpa only [Function.comp_def, BitString.length_enumList] using
      (length_list encBits).comp henum
  let A : CanonicalPairInstance → List Bool := fun x =>
    if decide (x.formula = [[]]) then []
    else delimit (encCNF x.formula) ++ List.replicate (2 ^ cap x) false
  have hA : ComputableInPolyTime A encCanonicalPairUnary encBits :=
    (decide_eq' (encCanonicalPairUnary_formula_polyTime id') (const [[]])).ite'
      (const [])
      (bitsAppend ((bitsFrame encCNF).comp (encCanonicalPairUnary_formula_polyTime id'))
        ((bitsReplicate false).comp hpow))
  refine ⟨A, hA, fun x hx => ?_⟩
  rw [yes_canonicalPair] at hx
  obtain ⟨π, hπ, hlen⟩ := hx
  dsimp only [A]
  split_ifs with htriv
  · rw [decide_eq_true_eq] at htriv
    rw [htriv]
    by_contra hne
    have hlog := length_le_log_of_unsatExhaustive_eq_of_ne rfl hne
    simp only [List.length_nil, Nat.log_zero_right, Nat.le_zero,
      List.length_eq_zero_iff] at hlog
    have hnil : unsatExhaustive [] = [] := encCNF.injective hlog
    exact (hnil ▸ unsatExhaustive.mem []) empty_cnf_mem_SAT
  · rw [decide_eq_true_eq] at htriv
    have hlog : (encCNF x.formula).length ≤ Nat.log 2 π.length :=
      length_le_log_of_unsatExhaustive_eq_of_ne hπ htriv
    have hcap_eq : cap x = (encCNF x.formula).length :=
      min_eq_left (hlog.trans (Nat.log_mono_right hlen))
    have hmem : x.formula ∈ UNSAT := hπ ▸ unsatExhaustive.mem π
    rw [hcap_eq]
    exact unsatExhaustive_delimit_append_replicate hmem

end ProofSystem

end Cslib.Complexity
