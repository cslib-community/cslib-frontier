/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ
public import CslibFrontier.Computability.Complexity.Problems.SAT.Relation
public import CslibFrontier.Computability.Complexity.CookLevin.Levin
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Tactic.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength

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
accepting `SAT` is an NP relation over formulas with language `SAT`.

The source derives Q from either condition through the range of Cook's reduction, which it notes
is in `P`. Here the Cook–Levin reduction `Cslib.Complexity.CookLevin.SAT_levinHard` is padded
instead: the formula `φ` for `x` is followed by a three-literal marker clause and one two-literal
clause for each bit of `x`, all tautologies on a variable `φ` already uses. Padding changes neither
satisfiability nor the meaning of certificates, `x` is read back from the clauses after the last
marker, and the padded formulas therefore form a set in `P` from which the source's argument goes
through.

Q is assumed relative to an oracle in `P`, which includes the unrelativized statement, since `SAT`
and its witnesses are unrelativized.

Theorem, lemma and proposition numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; in the 2003 journal version, Theorems
1 and 3 are Theorems 2 and 4.

## Main results

* `Cslib.Complexity.propositionQ_iff_SAT`, `Cslib.Complexity.propositionQ_iff_SAT_translate`.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Logic.PL

/-! ### Padding a formula with a word -/

/-- The marker clause on `v`: a tautology with three literals. -/
private def markerClause (v : ℕ) : Clause ℕ := [(v, true), (v, false), (v, true)]

/-- The clause of the bit `b` on `v`: a tautology with two literals, starting with `(v, b)`. -/
private def bitClause (v : ℕ) (b : Bool) : Clause ℕ := [(v, b), (v, !b)]

/-- The formula `φ` padded with the word `x`, on the first variable of `φ`. -/
private def padCNF (φ : CNF ℕ) (x : List Bool) : CNF ℕ :=
  φ ++ markerClause (φ.vars.headD 0) :: x.map (bitClause (φ.vars.headD 0))

/-- The word read back from the clauses after the last clause that does not have two literals. -/
private def unpadCNF (ψ : CNF ℕ) : List Bool :=
  ((ψ.reverse.takeWhile fun c => c.length == 2).reverse).map fun c => (c.headD (0, false)).2

private theorem unpadCNF_padCNF (φ : CNF ℕ) (x : List Bool) : unpadCNF (padCNF φ x) = x := by
  unfold unpadCNF padCNF
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos
    (by
      intro c hc
      simp only [List.mem_reverse, List.mem_map] at hc
      obtain ⟨b, -, rfl⟩ := hc
      rfl)]
  simp [markerClause, bitClause, Function.comp_def]

/-- Padding adds only tautologies. -/
private theorem eval_padCNF (σ : ℕ → Bool) (φ : CNF ℕ) (x : List Bool) :
    (padCNF φ x).eval σ = φ.eval σ := by
  simp [padCNF, CNF.eval, Clause.eval, Literal.eval, markerClause, bitClause]

private theorem satisfiable_padCNF {φ : CNF ℕ} (hφ : φ.Satisfiable) (x : List Bool) :
    (padCNF φ x).Satisfiable :=
  let ⟨σ, hσ⟩ := hφ
  ⟨σ, by rw [eval_padCNF, hσ]⟩

/-- A certificate cut or padded with `false` to length `k`. -/
private def fitCert (k : ℕ) (w : List Bool) : List Bool :=
  w.take k ++ List.replicate (k - w.length) false

private theorem length_fitCert (k : ℕ) (w : List Bool) : (fitCert k w).length = k := by
  simp only [fitCert, List.length_append, List.length_take, List.length_replicate]
  omega

/-- Below `k`, a fitted certificate reads like the certificate. -/
private theorem getD_fitCert {k i : ℕ} (hi : i < k) (w : List Bool) :
    (fitCert k w).getD i false = w.getD i false := by
  simp only [fitCert, List.getD_eq_getElem?_getD]
  by_cases hw : i < w.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hi]
  · have h1 : (w.take k).length ≤ i := by simp only [List.length_take]; omega
    rw [List.getElem?_append_right h1, List.getElem?_eq_none (l := w) (by omega)]
    simp only [List.getElem?_replicate]
    split_ifs <;> rfl

/-- **Padding keeps certificates.** A certificate accepted for the padded formula, fitted to the
length of the formula, is accepted for the formula. -/
private theorem verifier_fitCert_of_padCNF {φ : CNF ℕ} {x w : List Bool}
    (h : SAT.verifier (padCNF φ x, w) = true) :
    SAT.verifier (φ, fitCert (encCNF φ).length w) = true := by
  have hpad : (padCNF φ x).vars = φ.vars ++ CNF.vars (markerClause (φ.vars.headD 0) ::
      x.map (bitClause (φ.vars.headD 0))) := by
    simp only [padCNF, CNF.vars, List.flatten_append, List.map_append]
  have hvars : ∀ v ∈ φ.vars, SAT.assignment (padCNF φ x) w v =
      SAT.assignment φ (fitCert (encCNF φ).length w) v := by
    intro v hv
    have hlt : φ.vars.idxOf v < (encCNF φ).length :=
      (List.idxOf_lt_length_iff.2 hv).trans_le (SAT.length_vars_le φ)
    simp only [SAT.assignment, hpad, List.idxOf_append_of_mem hv, getD_fitCert hlt]
  simp only [SAT.verifier] at h ⊢
  rw [← CNF.eval_congr hvars, ← eval_padCNF _ φ x]
  exact h

private theorem computableInPolyTime_padCNF :
    ComputableInPolyTime (fun p : CNF ℕ × List Bool => padCNF p.1 p.2)
      (encProd encCNF encBits) encCNF := by
  polytime [padCNF, markerClause, bitClause]

private theorem computableInPolyTime_unpadCNF : ComputableInPolyTime unpadCNF encCNF encBits := by
  polytime [unpadCNF]

private theorem computableInPolyTime_fitCert :
    ComputableInPolyTime (fun p : ℕ × List Bool => fitCert p.1 p.2)
      (encProd encUnary encBits) encBits := by
  polytime [fitCert]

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
  have hpad : ComputableInPolyTime (fun x => padCNF (r.toFun x) x) encBits encCNF :=
    computableInPolyTime_padCNF.comp' (hto.prod ComputableInPolyTime.id')
  have hunpad := computableInPolyTime_unpadCNF
  have hback := r.computableInPolyTime_backwardWitness
  have hfit := computableInPolyTime_fitCert
  have hencto : ComputableInPolyTime (fun x => encCNF (r.toFun x)) encBits encBits :=
    hto.encoding_comp
  refine ⟨fun x => padCNF (r.toFun x) x,
    fun ψ => decide (padCNF (r.toFun (unpadCNF ψ)) (unpadCNF ψ) = ψ),
    fun xw => r.backwardWitness (xw.1, fitCert (encCNF (r.toFun xw.1)).length xw.2),
    hpad, ComputableInPolyTime.decide_eq' (hpad.comp' hunpad) ComputableInPolyTime.id',
    by fun_prop, fun ψ hψ => ?_, fun x => by simp [unpadCNF_padCNF],
    fun x w hw => r.isWitness_backwardWitness x _ ⟨?_, ?_⟩⟩
  · rw [← of_decide_eq_true hψ]
    have := (r.mem_language_iff (unpadCNF ψ)).1 (hM _)
    rw [SAT.language_npRelation] at this
    exact satisfiable_padCNF this _
  · simp only [SAT.npRelation_certLength, Polynomial.eval_X, length_fitCert]
  · exact verifier_fitCert_of_padCNF hw.2

/-- **Q holds exactly when satisfying assignments of a polynomial-time subset of `SAT` are
computable in polynomial time** ([FennerFortnowNaikRogers2003], 1995 version, Theorem 1, (1) ⇔ (4)),
for Q relative to an oracle in `P`, in particular without an oracle. -/
theorem propositionQ_iff_SAT {O : Set (List Bool)} (hO : O ∈ P encBits) :
    PropositionQ O ↔ ∀ S ∈ P encCNF, S ⊆ SAT →
      ∃ g : CNF ℕ → List Bool, ComputableInPolyTime g encCNF encBits ∧
        ∀ φ ∈ S, SAT.npRelation.IsWitness φ (g φ) := by
  classical
  constructor
  · rintro hQ S ⟨dS, hdS, hSd⟩ hSSAT
    have hdec := cnfDecoder.computableInPolyTime
    have hver := SAT.computableInPolyTime_verifier
    have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
      ComputableInPolyTime.id'.encoding_comp
    -- At the word `y`: a satisfying assignment of the formula `y` encodes, when it is in `S`.
    let R : List Bool → List Bool → Prop := fun y w =>
      w.length = y.length ∧ (encCNF (cnfDecoder.decode y) = y ∧
        dS (cnfDecoder.decode y) = true → SAT.verifier (cnfDecoder.decode y, w) = true)
    have hR : R ∈ TFNPWithOracle O encBits := by
      refine ⟨⟨⟨Polynomial.X, fun y w h => by simp [h.1]⟩,
        fun yw => decide (yw.2.length = yw.1.length) &&
          (!(decide (encCNF (cnfDecoder.decode yw.1) = yw.1) &&
            dS (cnfDecoder.decode yw.1)) || SAT.verifier (cnfDecoder.decode yw.1, yw.2)),
        (by fun_prop : ComputableInPolyTime _ (encProd encBits encBits) encBool)
          |>.computableInPolyTimeWithOracle O, fun y w => ?_⟩, fun y => ?_⟩
      · simp only [R, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          by_cases hy : encCNF (cnfDecoder.decode y) = y ∧ dS (cnfDecoder.decode y) = true
          · exact .inr (h2 hy)
          · rw [not_and_or, Bool.not_eq_true] at hy
            exact .inl hy
        · rintro ⟨h1, (h2 | h2) | h2⟩
          · exact ⟨h1, fun h => absurd h.1 h2⟩
          · exact ⟨h1, fun h => by simp [h.2] at h2⟩
          · exact ⟨h1, fun _ => h2⟩
      · by_cases hy : encCNF (cnfDecoder.decode y) = y ∧ dS (cnfDecoder.decode y) = true
        · have hsat : cnfDecoder.decode y ∈ SAT.npRelation.language := by
            rw [SAT.language_npRelation]
            exact hSSAT ((hSd _).2 hy.2)
          obtain ⟨w, hwl, hw⟩ := hsat
          refine ⟨w, ?_, fun _ => hw⟩
          simpa [hy.1] using hwl
        · exact ⟨List.replicate y.length false, by simp, fun h => absurd h hy⟩
    obtain ⟨g, hg, hgR⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hR.1 hR.2).1
      (propositionQ_iff_TFNP_subset_FPSearch.1 hQ hR)
    refine ⟨fun φ => g (encCNF φ), (hg.computableInPolyTime hO).comp' henc, fun φ hφ => ?_⟩
    have := hgR (encCNF φ)
    simp only [R, cnfDecoder.decode_enc, true_and] at this
    exact ⟨by simpa using this.1, this.2 ((hSd φ).1 hφ)⟩
  · intro h p V hV hVu
    let M : NPRelation encBits := ⟨p, V, hV.computableInPolyTime hO⟩
    obtain ⟨pad, inS, back, hpad, hinS, hback, hSAT, hmem, hwit⟩ :=
      exists_padded (M := M) fun x => (hVu x).1 trivial
    obtain ⟨g, hg, hgS⟩ := h {ψ | inS ψ = true} ⟨inS, hinS, fun _ => Iff.rfl⟩ hSAT
    refine ⟨fun x => back (x, g (pad x)), ?_, fun x => hwit x _ (hgS _ (hmem x))⟩
    exact (hback.comp' (ComputableInPolyTime.id'.prod (hg.comp' hpad)))
      |>.computableInPolyTimeWithOracle O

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
  constructor
  · intro hQ R hR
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
    let T : List Bool → List Bool → Prop := fun y w =>
      w.length = (encCNF (φ' y)).length ∧
        (R.IsWitness (φ' y) (dropDelimited y) → SAT.verifier (φ' y, w) = true)
    have ha : ComputableInPolyTime (fun yw : List Bool × List Bool =>
        decide (yw.2.length = (encCNF (φ' yw.1)).length)) (encProd encBits encBits) encBool := by
      fun_prop
    have hb : ComputableInPolyTime (fun yw : List Bool × List Bool =>
        decide ((dropDelimited yw.1).length = R.certLength.eval (encCNF (φ' yw.1)).length))
        (encProd encBits encBits) encBool := by
      have hlen : ComputableInPolyTime (fun yw : List Bool × List Bool =>
          R.certLength.eval (encCNF (φ' yw.1)).length) (encProd encBits encBits) encUnary := by
        fun_prop
      exact ComputableInPolyTime.decide_eq' (encB := encUnary) (by fun_prop) hlen
    have hc : ComputableInPolyTime (fun yw : List Bool × List Bool =>
        R.verifier (φ' yw.1, dropDelimited yw.1)) (encProd encBits encBits) encBool :=
      hRv.comp' (by fun_prop)
    have hd : ComputableInPolyTime (fun yw : List Bool × List Bool =>
        SAT.verifier (φ' yw.1, yw.2)) (encProd encBits encBits) encBool :=
      hver.comp' (by fun_prop)
    have hT : T ∈ TFNPWithOracle O encBits := by
      obtain ⟨q, hq⟩ := hdec.exists_polynomial_eval_length_le Polynomial.X
      refine ⟨⟨⟨q, fun y w h => ?_⟩,
        fun yw => decide (yw.2.length = (encCNF (φ' yw.1)).length) &&
          (!(decide ((dropDelimited yw.1).length =
              R.certLength.eval (encCNF (φ' yw.1)).length) &&
            R.verifier (φ' yw.1, dropDelimited yw.1)) || SAT.verifier (φ' yw.1, yw.2)),
        (by fun_prop : ComputableInPolyTime _ (encProd encBits encBits) encBool)
          |>.computableInPolyTimeWithOracle O, fun y w => ?_⟩, fun y => ?_⟩
      · have := hq (undelimit y)
        have hu := Encoding.length_undelimit_le y
        simp only [Polynomial.eval_X, encBits, Function.Embedding.refl_apply] at this ⊢
        rw [h.1]
        exact this.trans (Polynomial.eval_mono q hu)
      · simp only [T, NPRelation.IsWitness, Bool.and_eq_true, decide_eq_true_eq,
          Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          by_cases hc : (dropDelimited y).length = R.certLength.eval (encCNF (φ' y)).length ∧
              R.verifier (φ' y, dropDelimited y) = true
          · exact .inr (h2 hc)
          · rw [not_and_or, Bool.not_eq_true] at hc
            exact .inl hc
        · rintro ⟨h1, (h2 | h2) | h2⟩
          · exact ⟨h1, fun h => absurd h.1 h2⟩
          · exact ⟨h1, fun h => by simp [h.2] at h2⟩
          · exact ⟨h1, fun _ => h2⟩
      · by_cases hc : R.IsWitness (φ' y) (dropDelimited y)
        · have hsat : φ' y ∈ SAT.npRelation.language := by
            rw [SAT.language_npRelation, ← hR]
            exact ⟨_, hc⟩
          obtain ⟨w, hwl, hw⟩ := hsat
          exact ⟨w, by simpa using hwl, fun _ => hw⟩
        · exact ⟨List.replicate (encCNF (φ' y)).length false, by simp, fun h => absurd h hc⟩
    obtain ⟨g, hg, hgT⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hT.1 hT.2).1
      (propositionQ_iff_TFNP_subset_FPSearch.1 hQ hT)
    refine ⟨fun φc => g (delimit (encCNF φc.1) ++ φc.2),
      (hg.computableInPolyTime hO).comp' (by fun_prop), fun φ c hc => ?_⟩
    have := hgT (delimit (encCNF φ) ++ c)
    simp only [T, φ', undelimit_delimit_append, dropDelimited_delimit_append,
      cnfDecoder.decode_enc] at this
    exact ⟨by simpa using this.1, this.2 hc⟩
  · intro h p V hV hVu
    let M : NPRelation encBits := ⟨p, V, hV.computableInPolyTime hO⟩
    obtain ⟨pad, inS, back, hpad, hinS, hback, hSAT, hmem, hwit⟩ :=
      exists_padded (M := M) fun x => (hVu x).1 trivial
    have hver := SAT.computableInPolyTime_verifier
    -- The machine accepting `SAT` that also accepts the padded formulas with any certificate.
    let R : NPRelation encCNF := ⟨Polynomial.X, fun ψc => inS ψc.1 || SAT.verifier ψc,
      by fun_prop⟩
    have hR : R.language = SAT := by
      ext ψ
      constructor
      · rintro ⟨c, hcl, hc⟩
        rcases Bool.or_eq_true_iff.1 hc with hc | hc
        · exact hSAT ψ hc
        · rw [← SAT.language_npRelation]
          exact ⟨c, by simpa [R] using hcl, hc⟩
      · intro hψ
        rw [← SAT.language_npRelation] at hψ
        obtain ⟨c, hcl, hc⟩ := hψ
        refine ⟨c, by simpa [R] using hcl, ?_⟩
        simp only [R, Bool.or_eq_true]
        exact .inr hc
    obtain ⟨f, hf, hfR⟩ := h R hR
    let c₀ : List Bool → List Bool := fun x => List.replicate (encCNF (pad x)).length false
    refine ⟨fun x => back (x, f (pad x, c₀ x)), ?_, fun x => hwit x _ (hfR _ _ ⟨?_, ?_⟩)⟩
    · have hencp : ComputableInPolyTime (fun x => encCNF (pad x)) encBits encBits :=
        hpad.encoding_comp
      have hc₀ : ComputableInPolyTime c₀ encBits encBits := by
        unfold c₀
        fun_prop
      exact (hback.comp' (ComputableInPolyTime.id'.prod (hf.comp' (hpad.prod hc₀))))
        |>.computableInPolyTimeWithOracle O
    · simp [R, c₀]
    · simp [R, hmem]

end Cslib.Complexity
