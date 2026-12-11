/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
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
# Q, Q′, and satisfying assignments

Characterizations of Propositions Q and Q′ through `SAT` ([FennerFortnowNaikRogers2003], 1995
version, Theorems 1 and 3):

* Q holds exactly when, for every set `S ⊆ SAT` in `P`, satisfying assignments of the formulas in
  `S` are computable in polynomial time (`Cslib.Complexity.propositionQ_iff_SAT`, Theorem 1,
  (1) ⇔ (4));
* Q holds exactly when, for every NP machine accepting `SAT`, its accepting computations are
  translated into satisfying assignments in polynomial time
  (`Cslib.Complexity.propositionQ_iff_SAT_translate`, Theorem 1, (1) ⇔ (6));
* Q′ holds exactly when, for every set `S ⊆ SAT` in `P`, the first bit of a satisfying assignment
  of each formula in `S` is computable in polynomial time (`Cslib.Complexity.propositionQ'_iff_SAT`,
  Theorem 3, (1) ⇔ (4));
* Q′ holds exactly when, for every NP machine accepting `SAT`, its accepting computations are
  translated in polynomial time into the first bit of a satisfying assignment
  (`Cslib.Complexity.propositionQ'_iff_SAT_translate`, Theorem 3, (1) ⇔ (5)).

A satisfying assignment is a witness of `Cslib.Complexity.SAT.npRelation`, and an NP machine
accepting `SAT` is an NP relation over formulas with language `SAT`. Every witness of `φ` for
`SAT.npRelation` has length `(encCNF φ).length ≥ 1`, so `w.take 1` is always a single bit; for
every formula with at least one variable, that bit is the truth value of its first occurring
variable. Both pairs of equivalences are proved through the cycles (1) ⇒ (6) ⇒ (4) ⇒ (1) and
(1) ⇒ (5) ⇒ (4) ⇒ (1).

The source derives (1) from either condition through the range of Cook's reduction, which it notes
is in `P`. Here the Cook–Levin formula `Cslib.Complexity.CookLevin.reduce` for `x` is first padded
with `x` by `Cslib.Complexity.SAT.pad` and then preceded by a tautological clause on the first
certificate variable `(CookLevin.Var.cert 0).index`. Neither clause changes satisfiability or the
meaning of assignments on the tableau variables; `Cslib.Complexity.SAT.unpad` on the tail reads `x`
back, so the padded formulas form a set in `P`, and putting the first certificate variable at
occurrence index `0` makes bit `0` of every `SAT` witness equal to the first certificate bit of
the corresponding witness of the original NP relation.

Q and Q′ are stated relative to an oracle in `P`, which includes the unrelativized statements,
since `SAT` and its witnesses are unrelativized.

Theorem numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; in the 2003 journal version,
Theorems 1 and 3 are Theorems 2 and 4.

## Main results

* `Cslib.Complexity.propositionQ_iff_SAT`, `Cslib.Complexity.propositionQ_iff_SAT_translate`.
* `Cslib.Complexity.propositionQ'_iff_SAT`, `Cslib.Complexity.propositionQ'_iff_SAT_translate`.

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
witness of `pad x` for `SAT` to a witness of `x` for `M` whose first bit agrees with the `SAT`
witness whenever certificates of `x` are nonempty. -/
private theorem exists_padded {M : NPRelation encBits} (hM : ∀ x, x ∈ M.language) :
    ∃ (pad : List Bool → CNF ℕ) (inS : CNF ℕ → Bool) (back : List Bool × List Bool → List Bool),
      ComputableInPolyTime pad encBits encCNF ∧ ComputableInPolyTime inS encCNF encBool ∧
      ComputableInPolyTime back (encProd encBits encBits) encBits ∧
      (∀ ψ, inS ψ = true → ψ ∈ SAT) ∧ (∀ x, inS (pad x) = true) ∧
      (∀ x w, SAT.npRelation.IsWitness (pad x) w → M.IsWitness x (back (x, w))) ∧
      ∀ x w, SAT.npRelation.IsWitness (pad x) w → M.certLength.eval x.length ≠ 0 →
        (back (x, w)).take 1 = w.take 1 := by
  obtain ⟨t, _, ht, -, k, State, hfin, tm, htm⟩ := M.computableInPolyTime_verifier
  obtain ⟨c, d, ht⟩ := polynomiallyBounded_iff_le.mp ht
  have := Fintype.ofFinite State
  classical
  have hrun : CookLevin.RunsVerifier M tm c d :=
    fun a w _ => (htm (a, w)).runFrom_of_le (ht _)
  let v₀ : ℕ := (CookLevin.Var.cert (k := k) (State := State) 0).index
  let lead : Clause ℕ := [(v₀, true), (v₀, false)]
  let red : List Bool → CNF ℕ := CookLevin.reduce tm M.certLength c d encBits
  let pad : List Bool → CNF ℕ := fun x => lead :: SAT.pad (red x) x
  let inS : CNF ℕ → Bool := fun ψ => decide (pad (SAT.unpad ψ.tail) = ψ)
  let back : List Bool × List Bool → List Bool := fun xw =>
    CookLevin.certWord (SAT.assignment (pad xw.1) xw.2 ∘ CookLevin.Var.index (k := k)
      (State := State)) (M.certLength.eval xw.1.length)
  have hpad : ComputableInPolyTime pad encBits encCNF :=
    (ComputableInPolyTime.cons _).comp' ((ComputableInPolyTime.const lead).prod
      (SAT.computableInPolyTime_pad.comp'
        ((CookLevin.computableInPolyTime_reduce tm M.certLength c d encBits).prod .id')))
  have hback : ComputableInPolyTime back (encProd encBits encBits) encBits := by
    have := SAT.computableInPolyTime_assignment
    have := @CookLevin.computableInPolyTime_index k State _
    have := @CookLevin.computableInPolyTime_cert k State _
    polytime [back, CookLevin.certWord]
  have heval_pad (σ : ℕ → Bool) (x : List Bool) : (pad x).eval σ = (red x).eval σ := by
    simp only [pad, CNF.eval_cons, SAT.eval_pad]
    cases h : σ v₀ <;> simp [lead, h]
  refine ⟨pad, inS, back, hpad,
    decide_eq' (hpad.comp' (SAT.computableInPolyTime_unpad.comp' (ComputableInPolyTime.listTail _)))
      .id',
    hback, fun ψ hψ => ?_, fun x => by simp [inS, pad, SAT.unpad_pad], fun x w hw => ?_,
    fun x w hw hne => ?_⟩
  · rw [← of_decide_eq_true hψ]
    obtain ⟨σ, hσ⟩ : red (SAT.unpad ψ.tail) ∈ SAT :=
      (CookLevin.reduce_mem_SAT_iff (fun _ => Iff.rfl) (SAT.unpad ψ.tail)
        (hrun (SAT.unpad ψ.tail))).2 (hM _)
    exact ⟨σ, by rwa [heval_pad]⟩
  · have hτ : (red x).eval (SAT.assignment (pad x) w) = true :=
      (heval_pad _ x).symm.trans (SAT.eval_assignment_of_isWitness hw)
    dsimp only [red] at hτ
    rw [CookLevin.reduce, CNF.eval_relabel] at hτ
    have hz : (back (x, w)).length = M.certLength.eval x.length := CookLevin.length_certWord _ _
    obtain ⟨-, hout⟩ := CookLevin.exists_eval_tableau_iff.1
      ⟨_, by rw [hz], hz.symm ▸ hτ⟩
    obtain ⟨-, hout'⟩ := hrun x (back (x, w)) hz
    rw [length_encProd, encProd_apply] at hout'
    simp only [encBits_apply] at hout hout'
    exact ⟨hz, List.head_eq_of_cons_eq (hout' ▸ hout)⟩
  · have hpos : 0 < w.length := by
      have hle := SAT.length_vars_le (pad x)
      have hv : 0 < (pad x).vars.length := by simp [pad, lead, CNF.vars]
      rw [(SAT.isWitness_npRelation_iff.1 hw).1]
      omega
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hidx : (pad x).vars.idxOf v₀ = 0 := by simp [pad, lead, CNF.vars]
    simp [back, CookLevin.certWord, hm, List.range_succ_eq_map, SAT.assignment, v₀, hidx]

/-- **(4) ⇒ (1) for Q.** If satisfying assignments of every polynomial-time subset of `SAT` are
computable in polynomial time, then Q holds: apply this to the padded Cook–Levin formulas. -/
private theorem propositionQ_of_SAT {O : Set (List Bool)} (hO : O ∈ P encBits)
    (h : ∀ S ∈ P encCNF, S ⊆ SAT → ∃ g : CNF ℕ → List Bool,
      ComputableInPolyTime g encCNF encBits ∧ ∀ φ ∈ S, SAT.npRelation.IsWitness φ (g φ)) :
    PropositionQ O := by
  refine propositionQ_iff_verifier.2 fun p V hV hVu => ?_
  let M : NPRelation encBits := ⟨p, V, hV.computableInPolyTime hO⟩
  obtain ⟨pad, inS, back, hpad, hinS, hback, hSAT, hmem, hwit, -⟩ :=
    exists_padded (M := M) hVu
  obtain ⟨g, hg, hgS⟩ := h {ψ | inS ψ = true} ⟨inS, hinS, fun _ => Iff.rfl⟩ hSAT
  refine ⟨fun x => back (x, g (pad x)), ?_, fun x => hwit x _ (hgS _ (hmem x))⟩
  exact (hback.comp' (ComputableInPolyTime.id'.prod (hg.comp' hpad)))
    |>.computableInPolyTimeWithOracle O

/-- **(4) ⇒ (1) for Q′.** If the first bit of a satisfying assignment of every polynomial-time
subset of `SAT` is computable in polynomial time, then Q′ holds: apply this to the padded
Cook–Levin formulas, whose first variable is the first certificate bit. -/
private theorem propositionQ'_of_SAT {O : Set (List Bool)} (hO : O ∈ P encBits)
    (h : ∀ S ∈ P encCNF, S ⊆ SAT → ∃ g : CNF ℕ → List Bool,
      ComputableInPolyTime g encCNF encBits ∧
        ∀ φ ∈ S, ∃ w, SAT.npRelation.IsWitness φ w ∧ w.take 1 = g φ) :
    PropositionQ' O := by
  refine propositionQ'_iff_verifier.2 fun p V hV hVu => ?_
  let M : NPRelation encBits := ⟨p, V, hV.computableInPolyTime hO⟩
  obtain ⟨pad, inS, back, hpad, hinS, -, hSAT, hmem, hwit, hbit⟩ :=
    exists_padded (M := M) hVu
  obtain ⟨g, hg, hgS⟩ := h {ψ | inS ψ = true} ⟨inS, hinS, fun _ => Iff.rfl⟩ hSAT
  refine ⟨fun x => if decide (p.eval x.length = 0) then [] else g (pad x), ?_, fun x => ?_⟩
  · have h0 : ComputableInPolyTime (fun x : List Bool => decide (p.eval x.length = 0))
        encBits encBool := by fun_prop
    exact (ComputableInPolyTime.ite' h0 (ComputableInPolyTime.const ([] : List Bool))
      (hg.comp' hpad)).computableInPolyTimeWithOracle O
  · by_cases hp : p.eval x.length = 0
    · obtain ⟨w, hw⟩ := hVu x
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa [hp] using hw.1)
      exact ⟨w, hw, by simp [hp, hnil]⟩
    · obtain ⟨w, hw, hwg⟩ := hgS (pad x) (hmem x)
      exact ⟨back (x, w), hwit x w hw, by simp [hbit x w hw hp, hwg, hp]⟩

/-- A polynomial-time subset `S ⊆ SAT` gives an NP relation with language `SAT` that also accepts
every formula in `S` with the all-`false` certificate of length `(encCNF φ).length`. -/
private theorem exists_npRelation_SAT_of_P {S : Set (CNF ℕ)} (hS : S ∈ P encCNF)
    (hSSAT : S ⊆ SAT) :
    ∃ R : NPRelation encCNF, R.language = SAT ∧
      ∀ φ ∈ S, R.IsWitness φ (List.replicate (encCNF φ).length false) := by
  obtain ⟨dS, hdS, hSd⟩ := hS
  have hver := SAT.computableInPolyTime_verifier
  let R : NPRelation encCNF := ⟨Polynomial.X, fun ψc => dS ψc.1 || SAT.verifier ψc, by fun_prop⟩
  refine ⟨R, ?_, fun φ hφ => by simp [R, NPRelation.isWitness_iff, (hSd φ).1 hφ]⟩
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

/-- **(6) ⇒ (4) for Q.** If accepting computations of every NP machine accepting `SAT` translate
into satisfying assignments, then satisfying assignments of every polynomial-time subset of `SAT`
are computable in polynomial time. -/
private theorem exists_SAT_witness_of_translate
    (h : ∀ R : NPRelation encCNF, R.language = SAT → ∃ f : CNF ℕ × List Bool → List Bool,
      ComputableInPolyTime f (encProd encCNF encBits) encBits ∧
        ∀ φ c, R.IsWitness φ c → SAT.npRelation.IsWitness φ (f (φ, c)))
    {S : Set (CNF ℕ)} (hS : S ∈ P encCNF) (hSSAT : S ⊆ SAT) :
    ∃ g : CNF ℕ → List Bool, ComputableInPolyTime g encCNF encBits ∧
      ∀ φ ∈ S, SAT.npRelation.IsWitness φ (g φ) := by
  obtain ⟨R, hR, hRw⟩ := exists_npRelation_SAT_of_P hS hSSAT
  obtain ⟨f, hf, hfR⟩ := h R hR
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    ComputableInPolyTime.id'.encoding_comp
  exact ⟨fun φ => f (φ, List.replicate (encCNF φ).length false),
    hf.comp' (ComputableInPolyTime.id'.prod (by fun_prop)), fun φ hφ => hfR _ _ (hRw φ hφ)⟩

/-- **(5) ⇒ (4) for Q′.** If accepting computations of every NP machine accepting `SAT` translate
into the first bit of a satisfying assignment, then the same holds for every polynomial-time subset
of `SAT`. -/
private theorem exists_SAT_firstBit_of_translate
    (h : ∀ R : NPRelation encCNF, R.language = SAT → ∃ f : CNF ℕ × List Bool → List Bool,
      ComputableInPolyTime f (encProd encCNF encBits) encBits ∧
        ∀ φ c, R.IsWitness φ c → ∃ w, SAT.npRelation.IsWitness φ w ∧ w.take 1 = f (φ, c))
    {S : Set (CNF ℕ)} (hS : S ∈ P encCNF) (hSSAT : S ⊆ SAT) :
    ∃ g : CNF ℕ → List Bool, ComputableInPolyTime g encCNF encBits ∧
      ∀ φ ∈ S, ∃ w, SAT.npRelation.IsWitness φ w ∧ w.take 1 = g φ := by
  obtain ⟨R, hR, hRw⟩ := exists_npRelation_SAT_of_P hS hSSAT
  obtain ⟨f, hf, hfR⟩ := h R hR
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    ComputableInPolyTime.id'.encoding_comp
  exact ⟨fun φ => f (φ, List.replicate (encCNF φ).length false),
    hf.comp' (ComputableInPolyTime.id'.prod (by fun_prop)), fun φ hφ => hfR _ _ (hRw φ hφ)⟩

/-- At `delimit (encCNF φ) ++ c`, a solution is a `SAT` witness of `φ` when `c` is accepted by `R`,
and any word of length `(undelimit y).length` otherwise. -/
private def satTranslateRel (R : NPRelation encCNF) (y w : List Bool) : Prop :=
  let φ := cnfDecoder.decode (undelimit y)
  w.length = (undelimit y).length ∧
    (encCNF φ = undelimit y ∧ R.IsWitness φ (dropDelimited y) → SAT.verifier (φ, w) = true)

private theorem satTranslateRel_mem_TFNPWithOracle {O : Set (List Bool)} {R : NPRelation encCNF}
    (hR : R.language = SAT) : satTranslateRel R ∈ TFNPWithOracle O encBits := by
  classical
  have hdec := cnfDecoder.computableInPolyTime
  have hver := SAT.computableInPolyTime_verifier
  have hRv := R.computableInPolyTime_verifier
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    ComputableInPolyTime.id'.encoding_comp
  let φ' : List Bool → CNF ℕ := fun y => cnfDecoder.decode (undelimit y)
  have hφ' : ComputableInPolyTime φ' encBits encCNF := hdec.comp' (by fun_prop)
  have hencφ' : ComputableInPolyTime (fun y => encCNF (φ' y)) encBits encBits :=
    hφ'.encoding_comp
  have hlen : ComputableInPolyTime (fun yw : List Bool × List Bool =>
      decide ((dropDelimited yw.1).length = R.certLength.eval (encCNF (φ' yw.1)).length))
      (encProd encBits encBits) encBool :=
    decide_eq' (encB := encUnary) (by fun_prop) (by fun_prop)
  refine ⟨mem_FNPWithOracle.2
      ⟨⟨Polynomial.X, fun y w h => by simpa [h.1] using Encoding.length_undelimit_le y⟩,
    fun yw => decide (yw.2.length = (undelimit yw.1).length) &&
      (!(decide (encCNF (φ' yw.1) = undelimit yw.1) &&
        decide ((dropDelimited yw.1).length = R.certLength.eval (encCNF (φ' yw.1)).length) &&
        R.verifier (φ' yw.1, dropDelimited yw.1)) || SAT.verifier (φ' yw.1, yw.2)),
    (by fun_prop : ComputableInPolyTime _ (encProd encBits encBits) encBool)
      |>.computableInPolyTimeWithOracle O, fun y w => ?_⟩, fun y => ?_⟩
  · simp only [satTranslateRel, φ', NPRelation.isWitness_iff, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
    tauto
  · by_cases hc : encCNF (φ' y) = undelimit y ∧ R.IsWitness (φ' y) (dropDelimited y)
    · obtain ⟨w, hw⟩ : φ' y ∈ SAT.npRelation.language := by
        rw [SAT.language_npRelation, ← hR]
        exact ⟨_, hc.2⟩
      rw [SAT.isWitness_npRelation_iff, hc.1] at hw
      exact ⟨w, hw.1, fun _ => hw.2⟩
    · exact ⟨List.replicate (undelimit y).length false, by simp, fun h => absurd h hc⟩

/-- **Q holds exactly when accepting computations of NP machines accepting `SAT` translate into
satisfying assignments** ([FennerFortnowNaikRogers2003], 1995 version, Theorem 1, (1) ⇔ (6)), for Q
relative to an oracle in `P`, in particular without an oracle. An NP machine accepting `SAT` is an
NP relation over formulas whose language is `SAT`. -/
theorem propositionQ_iff_SAT_translate {O : Set (List Bool)} (hO : O ∈ P encBits) :
    PropositionQ O ↔ ∀ R : NPRelation encCNF, R.language = SAT →
      ∃ f : CNF ℕ × List Bool → List Bool,
        ComputableInPolyTime f (encProd encCNF encBits) encBits ∧
          ∀ φ c, R.IsWitness φ c → SAT.npRelation.IsWitness φ (f (φ, c)) := by
  refine ⟨fun hQ R hR => ?_,
    fun h => propositionQ_of_SAT hO fun _ => exists_SAT_witness_of_translate h⟩
  have hT : satTranslateRel R ∈ TFNPWithOracle O encBits := satTranslateRel_mem_TFNPWithOracle hR
  obtain ⟨g, hg, hgT⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hT.1 hT.2).1
    (propositionQ_iff_TFNP_subset_FPSearch.1 hQ hT)
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    ComputableInPolyTime.id'.encoding_comp
  refine ⟨fun φc => g (delimit (encCNF φc.1) ++ φc.2),
    (hg.computableInPolyTime hO).comp' (by fun_prop), fun φ c hc => ?_⟩
  have := hgT (delimit (encCNF φ) ++ c)
  simp only [satTranslateRel, undelimit_delimit_append, dropDelimited_delimit_append,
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

/-- **Q′ holds exactly when accepting computations of NP machines accepting `SAT` translate into
the first bit of a satisfying assignment** ([FennerFortnowNaikRogers2003], 1995 version, Theorem 3,
(1) ⇔ (5)), for Q′ relative to an oracle in `P`, in particular without an oracle. An NP machine
accepting `SAT` is an NP relation over formulas whose language is `SAT`. -/
theorem propositionQ'_iff_SAT_translate {O : Set (List Bool)} (hO : O ∈ P encBits) :
    PropositionQ' O ↔ ∀ R : NPRelation encCNF, R.language = SAT →
      ∃ f : CNF ℕ × List Bool → List Bool,
        ComputableInPolyTime f (encProd encCNF encBits) encBits ∧
          ∀ φ c, R.IsWitness φ c → ∃ w, SAT.npRelation.IsWitness φ w ∧ w.take 1 = f (φ, c) := by
  refine ⟨fun hQ R hR => ?_,
    fun h => propositionQ'_of_SAT hO fun _ => exists_SAT_firstBit_of_translate h⟩
  obtain ⟨g, hg, hgT⟩ := propositionQ'_iff_TFNP.1 hQ _ (satTranslateRel_mem_TFNPWithOracle hR)
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    ComputableInPolyTime.id'.encoding_comp
  refine ⟨fun φc => g (delimit (encCNF φc.1) ++ φc.2),
    (hg.computableInPolyTime hO).comp' (by fun_prop), fun φ c hc => ?_⟩
  obtain ⟨w, hw, hwg⟩ := hgT (delimit (encCNF φ) ++ c)
  simp only [satTranslateRel, undelimit_delimit_append, dropDelimited_delimit_append,
    cnfDecoder.decode_enc, true_and] at hw
  exact ⟨w, SAT.isWitness_npRelation_iff.2 ⟨hw.1, hw.2 hc⟩, hwg⟩

/-- **Q′ holds exactly when the first bit of a satisfying assignment of a polynomial-time subset of
`SAT` is computable in polynomial time** ([FennerFortnowNaikRogers2003], 1995 version, Theorem 3,
(1) ⇔ (4)), for Q′ relative to an oracle in `P`, in particular without an oracle. -/
theorem propositionQ'_iff_SAT {O : Set (List Bool)} (hO : O ∈ P encBits) :
    PropositionQ' O ↔ ∀ S ∈ P encCNF, S ⊆ SAT →
      ∃ g : CNF ℕ → List Bool, ComputableInPolyTime g encCNF encBits ∧
        ∀ φ ∈ S, ∃ w, SAT.npRelation.IsWitness φ w ∧ w.take 1 = g φ :=
  ⟨fun hQ _ hS hSSAT =>
    exists_SAT_firstBit_of_translate ((propositionQ'_iff_SAT_translate hO).1 hQ) hS hSSAT,
    propositionQ'_of_SAT hO⟩

end Cslib.Complexity
