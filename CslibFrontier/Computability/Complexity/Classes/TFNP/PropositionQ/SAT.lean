/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ
public import CslibFrontier.Computability.Complexity.Problems.SAT.Relation
import CslibFrontier.Computability.Complexity.CookLevin.Levin
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
import CslibFrontier.Tactic.PolyTime

/-!
# Q and satisfying assignments

Characterizations of Proposition Q through `SAT` ([FennerFortnowNaikRogers2003], 1995 version,
Theorem 1):

* Q holds exactly when, for every set `S ⊆ SAT` in `P`, satisfying assignments of the formulas in
  `S` are computable in polynomial time (`Cslib.Complexity.propositionQ_iff_SAT`, (1) ⇔ (4));
* Q holds exactly when, for every NP machine accepting `SAT`, its accepting computations are
  translated into satisfying assignments in polynomial time
  (`Cslib.Complexity.propositionQ_iff_SAT_translate`, (1) ⇔ (6)).

A satisfying assignment is a witness of `Cslib.Complexity.SAT.npRelation`, and an NP machine
accepting `SAT` is an NP relation over formulas with language `SAT`. Both are proved through the
cycle (1) ⇒ (6) ⇒ (4) ⇒ (1).

The source derives (1) from either condition through the range of Cook's reduction, which it notes
is in `P`. Here the Cook–Levin reduction `Cslib.Complexity.CookLevin.SAT_levinHard` is padded
instead: the formula for `x` is padded with `x` by `Cslib.Complexity.SAT.pad`, which adds a
tautological clause from which `Cslib.Complexity.SAT.unpad` reads `x` back. Padding changes neither
satisfiability nor the meaning of assignments, so the padded formulas form a set in `P` from which
the source's argument goes through; a witness for the padded formula is turned into one for the
unpadded formula by `Cslib.Complexity.SAT.padCertificate`.

Q is assumed relative to an oracle in `P`, which includes the unrelativized statement, since `SAT`
and its witnesses are unrelativized.

Theorem numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; in the 2003 journal version,
Theorem 1 is Theorem 2.

## Main results

* `Cslib.Complexity.propositionQ_iff_SAT`, `Cslib.Complexity.propositionQ_iff_SAT_translate`.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Logic.PL

/-- **The padded Cook–Levin reduction.** For an NP relation `M` over words whose language is
everything, some polynomial-time map `pad` takes words to formulas recognized by a polynomial-time
test `inS` that only accepts satisfiable formulas, and a polynomial-time map `back` takes every
witness of `pad x` for `SAT` to a witness of `x` for `M`. -/
private theorem exists_padded {M : NPRelation encBits} (hM : ∀ x, x ∈ M.language) :
    ∃ (pad : List Bool → CNF ℕ) (inS : CNF ℕ → Bool) (back : List Bool × List Bool → List Bool),
      ComputableInPolyTime pad encBits encCNF ∧ ComputableInPolyTime inS encCNF encBool ∧
      ComputableInPolyTime back (encProd encBits encBits) encBits ∧
      (∀ ψ, inS ψ = true → ψ ∈ SAT) ∧ (∀ x, inS (pad x) = true) ∧
      ∀ x w, SAT.npRelation.IsWitness (pad x) w → M.IsWitness x (back (x, w)) := by
  classical
  obtain ⟨r⟩ := CookLevin.SAT_levinHard encBits M
  have hto := r.computableInPolyTime_toFun
  have hpad : ComputableInPolyTime (fun x => SAT.pad (r.toFun x) x) encBits encCNF :=
    SAT.computableInPolyTime_pad.comp' (hto.prod ComputableInPolyTime.id')
  have hback := r.computableInPolyTime_backwardWitness
  have hσ : ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ =>
      SAT.assignment (SAT.pad (r.toFun p.1.1) p.1.1) p.1.2 p.2)
      (encProd (encProd encBits encBits) encNat) encBool :=
    SAT.computableInPolyTime_assignment.comp' (((hpad.comp' ((ComputableInPolyTime.fst _ _).comp'
      (.fst _ _))).prod ((ComputableInPolyTime.snd _ _).comp' (.fst _ _))).prod (.snd _ _))
  refine ⟨fun x => SAT.pad (r.toFun x) x,
    fun ψ => decide (SAT.pad (r.toFun (SAT.unpad ψ)) (SAT.unpad ψ) = ψ),
    fun xw => r.backwardWitness (xw.1, SAT.padCertificate (r.toFun xw.1)
      ((r.toFun xw.1).vars.map (SAT.assignment (SAT.pad (r.toFun xw.1) xw.1) xw.2))),
    hpad, decide_eq' (hpad.comp' SAT.computableInPolyTime_unpad) ComputableInPolyTime.id',
    hback.comp' ((ComputableInPolyTime.fst _ _).prod (SAT.computableInPolyTime_padCertificate
      (hto.comp' (.fst _ _)) (mapToBitsWithInput
        (SAT.computableInPolyTime_vars.comp' (hto.comp' (.fst _ _))) hσ))),
    fun ψ hψ => ?_, fun x => by simp [SAT.unpad_pad],
    fun x w hw => r.isWitness_backwardWitness x _ (SAT.isWitness_padCertificate ?_)⟩
  · rw [← of_decide_eq_true hψ]
    have := (r.mem_language_iff (SAT.unpad ψ)).1 (hM _)
    rw [SAT.language_npRelation] at this
    exact (SAT.satisfiable_pad _ _).2 this
  · simpa only [SAT.eval_pad] using SAT.eval_assignment_of_isWitness hw

/-- **(4) ⇒ (1).** If satisfying assignments of every polynomial-time subset of `SAT` are
computable in polynomial time, then Q holds: apply this to the padded Cook–Levin formulas. -/
private theorem propositionQ_of_SAT {O : Set (List Bool)} (hO : O ∈ P encBits)
    (h : ∀ S ∈ P encCNF, S ⊆ SAT → ∃ g : CNF ℕ → List Bool,
      ComputableInPolyTime g encCNF encBits ∧ ∀ φ ∈ S, SAT.npRelation.IsWitness φ (g φ)) :
    PropositionQ O := by
  refine propositionQ_iff_verifier.2 fun p V hV hVu => ?_
  let M : NPRelation encBits := ⟨p, V, hV.computableInPolyTime hO⟩
  obtain ⟨pad, inS, back, hpad, hinS, hback, hSAT, hmem, hwit⟩ :=
    exists_padded (M := M) hVu
  obtain ⟨g, hg, hgS⟩ := h {ψ | inS ψ = true} ⟨inS, hinS, fun _ => Iff.rfl⟩ hSAT
  refine ⟨fun x => back (x, g (pad x)), ?_, fun x => hwit x _ (hgS _ (hmem x))⟩
  exact (hback.comp' (ComputableInPolyTime.id'.prod (hg.comp' hpad)))
    |>.computableInPolyTimeWithOracle O

/-- **(6) ⇒ (4).** If accepting computations of every NP machine accepting `SAT` translate into
satisfying assignments, then so do those of the machine that also accepts the formulas of a
polynomial-time subset `S ⊆ SAT` with any certificate, which gives assignments for `S`. -/
private theorem exists_SAT_witness_of_translate
    (h : ∀ R : NPRelation encCNF, R.language = SAT → ∃ f : CNF ℕ × List Bool → List Bool,
      ComputableInPolyTime f (encProd encCNF encBits) encBits ∧
        ∀ φ c, R.IsWitness φ c → SAT.npRelation.IsWitness φ (f (φ, c)))
    {S : Set (CNF ℕ)} (hS : S ∈ P encCNF) (hSSAT : S ⊆ SAT) :
    ∃ g : CNF ℕ → List Bool, ComputableInPolyTime g encCNF encBits ∧
      ∀ φ ∈ S, SAT.npRelation.IsWitness φ (g φ) := by
  obtain ⟨dS, hdS, hSd⟩ := hS
  have hver := SAT.computableInPolyTime_verifier
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    ComputableInPolyTime.id'.encoding_comp
  let R : NPRelation encCNF := ⟨Polynomial.X, fun ψc => dS ψc.1 || SAT.verifier ψc, by fun_prop⟩
  have hR : R.language = SAT := by
    ext ψ
    rw [← SAT.language_npRelation]
    constructor
    · rintro ⟨c, hcl, hc⟩
      rcases Bool.or_eq_true_iff.1 hc with hc | hc
      · exact SAT.language_npRelation ▸ hSSAT ((hSd ψ).2 hc)
      · exact ⟨c, SAT.isWitness_npRelation_iff.2 ⟨by simpa [R] using hcl, hc⟩⟩
    · rintro ⟨c, hc⟩
      obtain ⟨hcl, hc⟩ := SAT.isWitness_npRelation_iff.1 hc
      exact ⟨c, by simpa [R] using hcl, by simp [R, hc]⟩
  obtain ⟨f, hf, hfR⟩ := h R hR
  refine ⟨fun φ => f (φ, List.replicate (encCNF φ).length false),
    hf.comp' (ComputableInPolyTime.id'.prod (by fun_prop)), fun φ hφ => hfR _ _ ?_⟩
  simp [R, NPRelation.isWitness_iff, (hSd φ).1 hφ]

/-- **Q holds exactly when accepting computations of NP machines accepting `SAT` translate into
satisfying assignments** ([FennerFortnowNaikRogers2003], 1995 version, Theorem 1, (1) ⇔ (6)), for Q
relative to an oracle in `P`, in particular without an oracle. An NP machine accepting `SAT` is an
NP relation over formulas whose language is `SAT`. -/
theorem propositionQ_iff_SAT_translate {O : Set (List Bool)} (hO : O ∈ P encBits) :
    PropositionQ O ↔ ∀ R : NPRelation encCNF, R.language = SAT →
      ∃ f : CNF ℕ × List Bool → List Bool,
        ComputableInPolyTime f (encProd encCNF encBits) encBits ∧
          ∀ φ c, R.IsWitness φ c → SAT.npRelation.IsWitness φ (f (φ, c)) := by
  classical
  refine ⟨fun hQ R hR => ?_,
    fun h => propositionQ_of_SAT hO fun _ => exists_SAT_witness_of_translate h⟩
  have hdec := cnfDecoder.computableInPolyTime
  have hver := SAT.computableInPolyTime_verifier
  have hRv := R.computableInPolyTime_verifier
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    ComputableInPolyTime.id'.encoding_comp
  -- At `delimit (encCNF φ) ++ c`: a satisfying assignment of `φ` when `c` is accepted.
  let φ' : List Bool → CNF ℕ := fun y => cnfDecoder.decode (undelimit y)
  have hφ' : ComputableInPolyTime φ' encBits encCNF := hdec.comp' (by fun_prop)
  have hencφ' : ComputableInPolyTime (fun y => encCNF (φ' y)) encBits encBits :=
    hφ'.encoding_comp
  have hlen : ComputableInPolyTime (fun yw : List Bool × List Bool =>
      decide ((dropDelimited yw.1).length = R.certLength.eval (encCNF (φ' yw.1)).length))
      (encProd encBits encBits) encBool :=
    decide_eq' (encB := encUnary) (by fun_prop) (by fun_prop)
  let T : List Bool → List Bool → Prop := fun y w => w.length = (undelimit y).length ∧
    (encCNF (φ' y) = undelimit y ∧ R.IsWitness (φ' y) (dropDelimited y) →
      SAT.verifier (φ' y, w) = true)
  have hT : T ∈ TFNPWithOracle O encBits := by
    refine ⟨mem_FNPWithOracle.2
        ⟨⟨Polynomial.X, fun y w h => by simpa [h.1] using Encoding.length_undelimit_le y⟩,
      fun yw => decide (yw.2.length = (undelimit yw.1).length) &&
        (!(decide (encCNF (φ' yw.1) = undelimit yw.1) &&
          decide ((dropDelimited yw.1).length = R.certLength.eval (encCNF (φ' yw.1)).length) &&
          R.verifier (φ' yw.1, dropDelimited yw.1)) || SAT.verifier (φ' yw.1, yw.2)),
      (by fun_prop : ComputableInPolyTime _ (encProd encBits encBits) encBool)
        |>.computableInPolyTimeWithOracle O, fun y w => ?_⟩, fun y => ?_⟩
    · simp only [T, NPRelation.isWitness_iff, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
      tauto
    · by_cases hc : encCNF (φ' y) = undelimit y ∧ R.IsWitness (φ' y) (dropDelimited y)
      · obtain ⟨w, hw⟩ : φ' y ∈ SAT.npRelation.language := by
          rw [SAT.language_npRelation, ← hR]
          exact ⟨_, hc.2⟩
        rw [SAT.isWitness_npRelation_iff, hc.1] at hw
        exact ⟨w, hw.1, fun _ => hw.2⟩
      · exact ⟨List.replicate (undelimit y).length false, by simp, fun h => absurd h hc⟩
  obtain ⟨g, hg, hgT⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hT.1 hT.2).1
    (propositionQ_iff_TFNP_subset_FPSearch.1 hQ hT)
  refine ⟨fun φc => g (delimit (encCNF φc.1) ++ φc.2),
    (hg.computableInPolyTime hO).comp' (by fun_prop), fun φ c hc => ?_⟩
  have := hgT (delimit (encCNF φ) ++ c)
  simp only [T, φ', undelimit_delimit_append, dropDelimited_delimit_append,
    cnfDecoder.decode_enc, true_and] at this
  exact SAT.isWitness_npRelation_iff.2 ⟨this.1, this.2 hc⟩

/-- **Q holds exactly when satisfying assignments of a polynomial-time subset of `SAT` are
computable in polynomial time** ([FennerFortnowNaikRogers2003], 1995 version, Theorem 1, (1) ⇔ (4)),
for Q relative to an oracle in `P`, in particular without an oracle. -/
theorem propositionQ_iff_SAT {O : Set (List Bool)} (hO : O ∈ P encBits) :
    PropositionQ O ↔ ∀ S ∈ P encCNF, S ⊆ SAT →
      ∃ g : CNF ℕ → List Bool, ComputableInPolyTime g encCNF encBits ∧
        ∀ φ ∈ S, SAT.npRelation.IsWitness φ (g φ) :=
  ⟨fun hQ _ hS hSSAT =>
    exists_SAT_witness_of_translate ((propositionQ_iff_SAT_translate hO).1 hQ) hS hSSAT,
    propositionQ_of_SAT hO⟩

end Cslib.Complexity
