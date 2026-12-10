/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Proof systems

A *proof system* for a set `L` in the sense of [Cook and Reckhow][CookReckhow1979] is a function,
computable in polynomial time, from words onto `L` (`Cslib.Complexity.ProofSystem`). A word `π` is
a proof of `P π`: every word proves a member of `L`, and every member of `L` has a proof. A proof
system is *polynomially bounded* when every member has a proof of length polynomial in its own
length (`Cslib.Complexity.ProofSystem.PolynomiallyBounded`).

Proof systems are compared by simulation: `Q` *simulates* `P` when every proof for `P` can be
replaced by a proof for `Q` of the same member that is at most polynomially longer, and `Q`
*p-simulates* `P` when the replacement is computed in polynomial time. Simulation transfers
polynomial bounds (`Cslib.Complexity.ProofSystem.PolynomiallyBounded.of_simulates`).

A set with a polynomially bounded proof system is in `NP`, since a short proof is a certificate
checked by computing the member it proves. Conversely, a nonempty set in `NP` whose encoding has a
decoder has a polynomially bounded proof system: a proof is an encoded instance followed by a
witness for it in a polynomially balanced witness set in `P`, and any other word proves a fixed
member
(`Cslib.Complexity.ProofSystem.exists_polynomiallyBounded_iff_mem_NP`). Applied to a
`coNP`-complete set, this is the theorem of Cook and Reckhow: `coNP ⊆ NP` exactly when that set has
a polynomially bounded proof system. For the unsatisfiable formulas in conjunctive normal form,
which are `coNP`-complete by the Cook–Levin theorem, this reads: `NP = coNP` exactly when some
propositional refutation system is polynomially bounded
(`Cslib.Complexity.ProofSystem.NP_eq_coNP_iff_exists_polynomiallyBounded`).

Proofs are words over `Bool`, as in [CookReckhow1979]. The witness-set construction uses a total
decoder: even a malformed word can decode to an instance with a witness. It proves that instance
when the decoded pair is in the witness set, and a fixed member otherwise.

## Main definitions

* `Cslib.Complexity.ProofSystem`: Cook–Reckhow proof systems.
* `Cslib.Complexity.ProofSystem.PolynomiallyBounded`: polynomially bounded proof systems.
* `Cslib.Complexity.ProofSystem.Simulates`, `Cslib.Complexity.ProofSystem.PSimulates`:
  simulation and p-simulation.
* `Cslib.Complexity.ProofSystem.ofWitnessSet`: the proof system of a witness set in `P`.

## Main results

* `Cslib.Complexity.ProofSystem.PSimulates.simulates`: p-simulation implies simulation; both are
  preorders.
* `Cslib.Complexity.ProofSystem.PolynomiallyBounded.of_simulates`: a proof system simulating a
  polynomially bounded one is polynomially bounded.
* `Cslib.Complexity.ProofSystem.exists_polynomiallyBounded_iff_mem_NP`: a nonempty set with a
  decodable encoding has a polynomially bounded proof system exactly when it is in `NP`.
* `Cslib.Complexity.ProofSystem.coNP_subset_NP_iff_exists_polynomiallyBounded`: `coNP ⊆ NP`
  exactly when a `coNP`-complete set has a polynomially bounded proof system.
* `Cslib.Complexity.ProofSystem.NP_eq_coNP_iff_exists_polynomiallyBounded`: `NP = coNP` exactly
  when `UNSAT` has a polynomially bounded proof system ([CookReckhow1979];
  [Goldreich, Theorem B.13][Goldreich2007DraftR6]).

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, May 2007 draft `r6.pdf`,
  Appendix B.4][Goldreich2007DraftR6], Definition B.12 and Theorem B.13 (printed p. 527,
  PDF p. 19)
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {L : Set α}

/-- A **proof system** for `L` [CookReckhow1979]: a function, computable in polynomial time, from
words onto `L`. A word `π` is a proof of `P π`; every word proves a member of `L`, and every member
of `L` has a proof. -/
structure ProofSystem (enc : α ↪ List Bool) (L : Set α) where
  /-- The member of `L` that a word proves. -/
  toFun : List Bool → α
  /-- The member a proof proves is computed in polynomial time. -/
  computable : ComputableInPolyTime toFun encBits enc
  /-- The proved members are exactly the members of `L`. -/
  range_eq : Set.range toFun = L

namespace ProofSystem

instance : CoeFun (ProofSystem enc L) fun _ => List Bool → α := ⟨toFun⟩

/-- **Soundness**: every word proves a member of `L`. -/
theorem mem (P : ProofSystem enc L) (π : List Bool) : P π ∈ L :=
  P.range_eq.subset ⟨π, rfl⟩

/-- **Completeness**: every member of `L` has a proof. -/
theorem exists_eq (P : ProofSystem enc L) {a : α} (ha : a ∈ L) : ∃ π, P π = a :=
  P.range_eq.symm.subset ha

/-- A set with a proof system is nonempty. -/
theorem nonempty (P : ProofSystem enc L) : L.Nonempty := ⟨P [], P.mem []⟩

/-! ### Polynomial bounds and simulations -/

/-- `P` is **polynomially bounded** [CookReckhow1979]: for a polynomial `p`, every member `a` of
`L` has a proof of length at most `p (enc a).length`. -/
def PolynomiallyBounded (P : ProofSystem enc L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ a ∈ L, ∃ π, P π = a ∧ π.length ≤ p.eval (enc a).length

/-- `Q` **simulates** `P`: for a polynomial `p`, every proof `π` for `P` can be replaced by a proof
for `Q` of the same member, of length at most `p π.length`. -/
def Simulates (Q P : ProofSystem enc L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ π, ∃ π', Q π' = P π ∧ π'.length ≤ p.eval π.length

/-- `Q` **p-simulates** `P` [CookReckhow1979]: a function computable in polynomial time translates
every proof for `P` into a proof for `Q` of the same member. -/
def PSimulates (Q P : ProofSystem enc L) : Prop :=
  ∃ t : List Bool → List Bool, ComputableInPolyTime t encBits encBits ∧ ∀ π, Q (t π) = P π

namespace Simulates

variable {P Q R : ProofSystem enc L}

/-- Every proof system simulates itself. -/
@[refl]
theorem refl : P.Simulates P := ⟨.X, fun π => ⟨π, rfl, by simp⟩⟩

/-- Simulation is transitive. -/
@[trans]
theorem trans (hRQ : R.Simulates Q) (hQP : Q.Simulates P) : R.Simulates P := by
  obtain ⟨q, hq⟩ := hRQ
  obtain ⟨p, hp⟩ := hQP
  refine ⟨q.comp p, fun π => ?_⟩
  obtain ⟨π', hπ', hlen'⟩ := hp π
  obtain ⟨π'', hπ'', hlen''⟩ := hq π'
  exact ⟨π'', hπ''.trans hπ', by
    rw [Polynomial.eval_comp]
    exact hlen''.trans (q.eval_mono hlen')⟩

end Simulates

namespace PSimulates

variable {P Q R : ProofSystem enc L}

/-- Every proof system p-simulates itself. -/
@[refl]
theorem refl : P.PSimulates P := ⟨id, .id', fun _ => rfl⟩

/-- p-simulation is transitive. -/
@[trans]
theorem trans (hRQ : R.PSimulates Q) (hQP : Q.PSimulates P) : R.PSimulates P := by
  obtain ⟨t, ht, hRQ⟩ := hRQ
  obtain ⟨u, hu, hQP⟩ := hQP
  exact ⟨t ∘ u, ht.comp hu, fun π => (hRQ (u π)).trans (hQP π)⟩

/-- **p-simulation implies simulation**: a translation computed in polynomial time produces proofs
of polynomial length. -/
theorem simulates (h : Q.PSimulates P) : Q.Simulates P := by
  obtain ⟨t, ht, htQP⟩ := h
  obtain ⟨c, d, hle⟩ := ht.polyBounded_length.exists_le
  exact ⟨.C c * (.X + 1) ^ d, fun π => ⟨t π, htQP π, by simpa using hle π⟩⟩

end PSimulates

/-- **Simulation transfers polynomial bounds**: a proof system simulating a polynomially bounded
proof system is polynomially bounded. -/
theorem PolynomiallyBounded.of_simulates {P Q : ProofSystem enc L} (hP : P.PolynomiallyBounded)
    (hQP : Q.Simulates P) : Q.PolynomiallyBounded := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQP
  refine ⟨q.comp p, fun a ha => ?_⟩
  obtain ⟨π, rfl, hlen⟩ := hp a ha
  obtain ⟨π', hπ', hlen'⟩ := hq π
  exact ⟨π', hπ', by
    rw [Polynomial.eval_comp]
    exact hlen'.trans (q.eval_mono hlen)⟩

/-! ### Polynomially bounded proof systems and `NP` -/

/-- **A set with a polynomially bounded proof system is in `NP`**: a short proof is a certificate,
checked by computing the member it proves. -/
theorem PolynomiallyBounded.mem_NP {P : ProofSystem enc L} (hP : P.PolynomiallyBounded) :
    L ∈ NP enc := by
  classical
  obtain ⟨p, hp⟩ := hP
  have hcheck : ComputableInPolyTime (fun x : α × List Bool => decide (P x.2 = x.1))
      (encProd enc encBits) encBool :=
    decide_eq' (P.computable.comp (snd enc encBits)) (fst enc encBits)
  exact mem_NP_of_check Decoder.bits hcheck (fun a π h => (of_decide_eq_true h : P π = a) ▸ P.mem π)
    fun a ha => (hp a ha).imp fun _ h => ⟨decide_eq_true h.1, h.2⟩

section OfWitnessSet

variable {W : Set (α × List Bool)}

/-- The instance a word presents: the decoding of its first frame. -/
def verifierInstance (D : Decoder enc) (π : List Bool) : α := D.decode (undelimit π)

theorem verifierInstance_delimit_append (D : Decoder enc) (a : α) (w : List Bool) :
    verifierInstance D (delimit (enc a) ++ w) = a := by
  rw [verifierInstance, undelimit_delimit_append, D.decode_enc]

open Classical in
/-- Whether a word is an instance followed by a witness for it in `W`: the decoding of its first
frame and the rest of the word form a pair in `W`. -/
noncomputable def witnessAccepts (D : Decoder enc) (W : Set (α × List Bool)) (π : List Bool) :
    Bool :=
  decide ((verifierInstance D π, dropDelimited π) ∈ W)

open Classical in
theorem witnessAccepts_eq_true_iff (D : Decoder enc) (π : List Bool) :
    witnessAccepts D W π = true ↔ (verifierInstance D π, dropDelimited π) ∈ W :=
  decide_eq_true_iff

theorem computableInPolyTime_witnessAccepts (D : Decoder enc) (hW : W ∈ P (encProd enc encBits)) :
    ComputableInPolyTime (witnessAccepts D W) encBits encBool :=
  (computableInPolyTime_decide_of_mem_P hW).comp
    ((D.computableInPolyTime.comp undelimit).prod dropDelimited)

/-- The **proof system of a witness set** `W` in `P` with projection `L`, with a default member
`a₀`. Each word is decoded into an instance and a witness using the total decoder `D`,
`undelimit` and `dropDelimited`. It proves the decoded instance if the pair is in `W`; otherwise
it proves `a₀`. A malformed frame can pass this check. -/
noncomputable def ofWitnessSet (D : Decoder enc) (hW : W ∈ P (encProd enc encBits))
    (hWL : Prod.fst '' W = L) {a₀ : α} (ha₀ : a₀ ∈ L) : ProofSystem enc L where
  toFun π := if witnessAccepts D W π then verifierInstance D π else a₀
  computable := (computableInPolyTime_witnessAccepts D hW).ite'
    (D.computableInPolyTime.comp undelimit) (const a₀)
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with h
      · exact hWL ▸ ⟨_, (witnessAccepts_eq_true_iff D π).1 h, rfl⟩
      · exact ha₀
    · obtain ⟨⟨b, w⟩, hw, rfl⟩ := hWL ▸ ha
      refine ⟨delimit (enc b) ++ w, ?_⟩
      simp only [witnessAccepts, verifierInstance_delimit_append, dropDelimited_delimit_append, hw,
        decide_true, ↓reduceIte]

/-- A framed encoded instance followed by a witness for it proves that instance. -/
theorem ofWitnessSet_delimit_append (D : Decoder enc) (hW : W ∈ P (encProd enc encBits))
    (hWL : Prod.fst '' W = L) {a₀ : α} (ha₀ : a₀ ∈ L) {a : α} {w : List Bool} (hw : (a, w) ∈ W) :
    ofWitnessSet D hW hWL ha₀ (delimit (enc a) ++ w) = a := by
  change (if witnessAccepts D W _ then _ else _) = a
  simp only [witnessAccepts, verifierInstance_delimit_append, dropDelimited_delimit_append, hw,
    decide_true, ↓reduceIte]

/-- The proof system of a polynomially balanced witness set is polynomially bounded: an instance
`a` with a witness `w` has the proof `delimit (enc a) ++ w`. -/
theorem polynomiallyBounded_ofWitnessSet (D : Decoder enc) (hW : W ∈ P (encProd enc encBits))
    (hWL : Prod.fst '' W = L) {a₀ : α} (ha₀ : a₀ ∈ L) (hbal : PolyBalanced enc W) :
    (ofWitnessSet D hW hWL ha₀).PolynomiallyBounded := by
  obtain ⟨q, hq⟩ := hbal.exists_polynomial
  refine ⟨2 * .X + 1 + q, fun a ha => ?_⟩
  obtain ⟨⟨_, w⟩, hw, rfl⟩ := hWL ▸ ha
  refine ⟨_, ofWitnessSet_delimit_append D hW hWL ha₀ hw, ?_⟩
  simpa [length_delimit] using hq _ hw

end OfWitnessSet

/-- **A set is in `NP` exactly when it has a polynomially bounded proof system**
[CookReckhow1979], for nonempty sets whose encoding has a decoder. -/
theorem exists_polynomiallyBounded_iff_mem_NP (D : Decoder enc) (hL : L.Nonempty) :
    (∃ P : ProofSystem enc L, P.PolynomiallyBounded) ↔ L ∈ NP enc := by
  refine ⟨fun ⟨_, hP⟩ => hP.mem_NP, fun ⟨W, hbal, hW, hWL⟩ => ?_⟩
  obtain ⟨a₀, ha₀⟩ := hL
  exact ⟨_, polynomiallyBounded_ofWitnessSet D hW hWL ha₀ hbal⟩

/-! ### The theorem of Cook and Reckhow -/

/-- **Cook and Reckhow, for `coNP`-complete sets** [CookReckhow1979]: `coNP ⊆ NP`, for problems
with every encoding of their instances, exactly when a nonempty `coNP`-complete set with a
decodable encoding has a polynomially bounded proof system. -/
theorem coNP_subset_NP_iff_exists_polynomiallyBounded {β : Type} {encB : β ↪ List Bool}
    {B : Set β} (hB : coNPComplete encB B) (D : Decoder encB) (hne : B.Nonempty) :
    (∀ {γ : Type} (encC : γ ↪ List Bool), coNP encC ⊆ NP encC) ↔
      ∃ P : ProofSystem encB B, P.PolynomiallyBounded := by
  rw [exists_polynomiallyBounded_iff_mem_NP D hne]
  exact ⟨fun h => h encB hB.1, fun h _ encC _ hA => (hB.2 encC _ hA).mem_NP h⟩

/-- **The theorem of Cook and Reckhow** ([CookReckhow1979];
[Goldreich, Appendix B.4, Theorem B.13 with Definition B.12][Goldreich2007DraftR6], printed
p. 527 / PDF p. 19), for refutations: `NP = coNP`, for problems with every encoding of their
instances, exactly when some proof system for the unsatisfiable formulas in conjunctive normal
form is polynomially bounded.

Compared with [Goldreich2007DraftR6], which states Theorem B.13 for propositional tautologies and
verifier-style proof systems (Definition B.12): proofs here refute unsatisfiable CNF formulas
(the refutation view adopted later in Appendix B.4), proof systems are Cook–Reckhow
polynomial-time surjections onto the set (`ProofSystem`), and `PolynomiallyBounded` bounds a
shortest proof of each member by a polynomial in its encoded length. -/
theorem NP_eq_coNP_iff_exists_polynomiallyBounded :
    (∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC) ↔
      ∃ P : ProofSystem encCNF UNSAT, P.PolynomiallyBounded := by
  rw [NP_eq_coNP_iff_coNP_subset_NP]
  exact coNP_subset_NP_iff_exists_polynomiallyBounded CookLevin.UNSAT_coNPComplete cnfDecoder
    ⟨[[]], fun ⟨_, h⟩ => by simp at h⟩

end ProofSystem

end Cslib.Complexity
