/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ
public import CslibFrontier.Computability.Complexity.Classes.NP.Relation
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.TFNP.SearchToDecision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength

/-!
# Q and Q′ for pairs of NP machines

Characterizations of Propositions Q and Q′ (`Cslib.Complexity.PropositionQ`,
`Cslib.Complexity.PropositionQ'`) by translations between the accepting computations of NP
machines [FennerFortnowNaikRogers2003], relative to every oracle language `A`. An NP machine is a
verifier `V` with certificates of length `p`, and its accepting computations on `x` are the
certificates `c` with `verifierSearch encBits p V x c`.

* Q holds exactly when, for NP machines `M` and `N` with `L(M) ⊆ L(N)`, an accepting computation of
  `M` on `x` is translated in polynomial time into one of `N` on `x`
  (`Cslib.Complexity.propositionQ_iff_translate`, Theorem 1, (1) ⇔ (7)).
* Q holds exactly when, for every problem `L` in `P` and every NP machine accepting `L`, an
  accepting computation on members of `L` is computable in polynomial time
  (`Cslib.Complexity.propositionQ_iff_P`, Theorem 1, (1) ⇔ (8)).
* Q′ holds exactly when the translation of the first item can be done for the first bit
  (`Cslib.Complexity.propositionQ'_iff_translate`, Theorem 3, (1) ⇔ (6)).
* Q holds exactly when every Karp reduction between NP relations is a Levin reduction: a
  polynomial-time map takes witnesses of `x` to witnesses of its image
  (`Cslib.Complexity.propositionQ_iff_levin`, Corollary 2), for Q relative to an oracle in `P`.
* If `P = NP`, then Q holds relative to every oracle in `P`, in particular without an oracle
  (`Cslib.Complexity.propositionQ_of_NP_subset_P`, Proposition 9 (iii)): search reduces to
  decision (`Cslib.Complexity.FNP_subset_FPSearch_of_NP_subset_P`).

A pair `(x, c)` is presented to a solver for instances in `List Bool` as the word
`encProd encBits encBits (x, c) = delimit x ++ c`, which `undelimit` and `dropDelimited` take
apart.

Theorem, lemma and proposition numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; in the 2003 journal version, Theorems
1 and 3 are Theorems 2 and 4.

## Main results

* `Cslib.Complexity.propositionQ_iff_translate`, `Cslib.Complexity.propositionQ_iff_P`,
  `Cslib.Complexity.propositionQ'_iff_translate`.
* `Cslib.Complexity.propositionQ_iff_levin`, `Cslib.Complexity.propositionQ_of_NP_subset_P`.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {A : Set (List Bool)}

/-- The word of a pair is computed in polynomial time from the pair. -/
private theorem computableInPolyTime_encPair :
    ComputableInPolyTime (fun xc : List Bool × List Bool => delimit xc.1 ++ xc.2)
      (encProd encBits encBits) encBits :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

/-- The NP machine that accepts every input with the empty certificate. -/
private theorem verifierSearch_trivial (x : List Bool) :
    verifierSearch encBits 0 (fun _ => true) x [] := ⟨by simp, rfl⟩

/-- For machines `M` and `N` with `L(M) ⊆ L(N)`, the relation between words `delimit x ++ c` and
certificates `d` of `N` on `x` of the right length that are accepted when `c` is accepted by `M`
is a total search problem in `TFNP` relative to `A`. -/
private theorem translate_mem_TFNPWithOracle {pM pN : Polynomial ℕ}
    {VM VN : List Bool × List Bool → Bool}
    (hVM : ComputableInPolyTimeWithOracle A VM (encProd encBits encBits) encBool)
    (hVN : ComputableInPolyTimeWithOracle A VN (encProd encBits encBits) encBool)
    (hMN : ∀ x c, verifierSearch encBits pM VM x c → ∃ d, verifierSearch encBits pN VN x d) :
    (fun y d => d.length = pN.eval (undelimit y).length ∧
      (verifierSearch encBits pM VM (undelimit y) (dropDelimited y) →
        VN (undelimit y, d) = true)) ∈ TFNPWithOracle A encBits := by
  refine ⟨⟨⟨pN, fun y d h => h.1.le.trans (pN.eval_mono (Encoding.length_undelimit_le y))⟩,
    fun yd => decide (yd.2.length = pN.eval (undelimit yd.1).length) &&
      (!(decide ((dropDelimited yd.1).length = pM.eval (undelimit yd.1).length) &&
        VM (undelimit yd.1, dropDelimited yd.1)) || VN (undelimit yd.1, yd.2)), ?_,
    fun y d => ?_⟩, fun y => ?_⟩
  · exact ((hVM.preprocess (input := encProd encBits encBits)
      (g := fun yd : List Bool × List Bool => (undelimit yd.1, dropDelimited yd.1))
      (by fun_prop)).prod (hVN.preprocess (input := encProd encBits encBits)
      (g := fun yd : List Bool × List Bool => (undelimit yd.1, yd.2)) (by fun_prop))).map_with
      (output := encBool) (g := fun yd bb =>
        decide (yd.2.length = pN.eval (undelimit yd.1).length) &&
          (!(decide ((dropDelimited yd.1).length = pM.eval (undelimit yd.1).length) && bb.1) ||
            bb.2)) (by fun_prop)
  · simp only [verifierSearch, encBits, Function.Embedding.refl_apply, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_cases hM : (dropDelimited y).length = pM.eval (undelimit y).length ∧
          VM (undelimit y, dropDelimited y) = true
      · exact .inr (h2 hM)
      · rw [not_and_or, Bool.not_eq_true] at hM
        exact .inl hM
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun hM => ?_⟩
      rcases h2 with h2 | h2
      · rcases h2 with h2 | h2
        · exact absurd hM.1 h2
        · simp [hM.2] at h2
      · exact h2
  · by_cases hM : verifierSearch encBits pM VM (undelimit y) (dropDelimited y)
    · obtain ⟨d, hd⟩ := hMN _ _ hM
      exact ⟨d, hd.1, fun _ => hd.2⟩
    · exact ⟨List.replicate (pN.eval (undelimit y).length) false, by simp, fun h => absurd h hM⟩

/-- **Q holds exactly when accepting computations translate between NP machines**, relative to
every oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 1, (1) ⇔ (7)): for NP machines
`M` and `N` with `L(M) ⊆ L(N)`, some function computable in polynomial time maps every accepting
computation `c` of `M` on `x`, together with `x`, to an accepting computation of `N` on `x`. -/
theorem propositionQ_iff_translate :
    PropositionQ A ↔ ∀ (pM pN : Polynomial ℕ) (VM VN : List Bool × List Bool → Bool),
      ComputableInPolyTimeWithOracle A VM (encProd encBits encBits) encBool →
      ComputableInPolyTimeWithOracle A VN (encProd encBits encBits) encBool →
      (∀ x c, verifierSearch encBits pM VM x c → ∃ d, verifierSearch encBits pN VN x d) →
        ∃ f : List Bool × List Bool → List Bool,
          ComputableInPolyTimeWithOracle A f (encProd encBits encBits) encBits ∧
            ∀ x c, verifierSearch encBits pM VM x c →
              verifierSearch encBits pN VN x (f (x, c)) := by
  constructor
  · intro hQ pM pN VM VN hVM hVN hMN
    have hT := translate_mem_TFNPWithOracle hVM hVN hMN
    obtain ⟨g, hg, hgR⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hT.1 hT.2).1
      (propositionQ_iff_TFNP_subset_FPSearch.1 hQ hT)
    refine ⟨fun xc => g (delimit xc.1 ++ xc.2),
      hg.preprocess computableInPolyTime_encPair, fun x c hc => ?_⟩
    have := hgR (delimit x ++ c)
    simp only [undelimit_delimit_append, dropDelimited_delimit_append] at this
    exact ⟨this.1, this.2 hc⟩
  · intro h pN VN hVN hVu
    obtain ⟨f, hf, hfN⟩ := h 0 pN (fun _ => true) VN
      ((ComputableInPolyTime.const true).computableInPolyTimeWithOracle A) hVN
      fun x _ _ => (hVu x).1 trivial
    exact ⟨fun x => f (x, []), hf.preprocess (by fun_prop),
      fun x => hfN x [] (verifierSearch_trivial x)⟩

/-- **Q holds exactly when NP machines for problems in `P` have accepting computations computable in
polynomial time**, relative to every oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 1,
(1) ⇔ (8)). -/
theorem propositionQ_iff_P :
    PropositionQ A ↔ ∀ L ∈ PWithOracle A encBits, ∀ (p : Polynomial ℕ)
      (V : List Bool × List Bool → Bool),
      ComputableInPolyTimeWithOracle A V (encProd encBits encBits) encBool →
      IsVerifier encBits p V L →
        ∃ f : List Bool → List Bool, ComputableInPolyTimeWithOracle A f encBits encBits ∧
          ∀ x ∈ L, verifierSearch encBits p V x (f x) := by
  constructor
  · rintro hQ L ⟨dL, hdL, hL⟩ p V hV hVL
    -- Certificates of the right length, accepted when `x ∈ L`.
    have hT : (fun x d => d.length = p.eval x.length ∧ (x ∈ L → V (x, d) = true)) ∈
        TFNPWithOracle A encBits := by
      refine ⟨⟨⟨p, fun x d h => h.1.le⟩,
        fun xd => decide (xd.2.length = p.eval xd.1.length) && (!dL xd.1 || V xd), ?_,
        fun x d => ?_⟩, fun x => ?_⟩
      · exact ((hdL.preprocess (input := encProd encBits encBits)
          (g := fun xd : List Bool × List Bool => xd.1) (by fun_prop)).prod hV).map_with
          (output := encBool) (g := fun xd bb => decide (xd.2.length = p.eval xd.1.length) &&
            (!bb.1 || bb.2)) (by fun_prop)
      · simp only [hL, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by cases hx : dL x <;> simp_all⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun hx => h2.resolve_left (by simp [hx])⟩
      · by_cases hx : x ∈ L
        · obtain ⟨d, hd, hVd⟩ := (hVL x).1 hx
          exact ⟨d, hd, fun _ => hVd⟩
        · exact ⟨List.replicate (p.eval x.length) false, by simp, fun h => absurd h hx⟩
    obtain ⟨f, hf, hfR⟩ := (mem_FPSearchWithOracle_iff_polyTimeSelectable hT.1 hT.2).1
      (propositionQ_iff_TFNP_subset_FPSearch.1 hQ hT)
    exact ⟨f, hf, fun x hx => ⟨(hfR x).1, (hfR x).2 hx⟩⟩
  · intro h p V hV hVu
    obtain ⟨f, hf, hfV⟩ := h Set.univ
      ⟨fun _ => true, (ComputableInPolyTime.const true).computableInPolyTimeWithOracle A,
        fun _ => by simp⟩ p V hV hVu
    exact ⟨f, hf, fun x => hfV x trivial⟩

/-- **Q′ holds exactly when the first bit of an accepting computation translates between NP
machines**, relative to every oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 3, (1) ⇔
(6)): for NP machines `M` and `N` with `L(M) ⊆ L(N)`, some function computable in polynomial time
maps every accepting computation `c` of `M` on `x`, together with `x`, to the first bit of an
accepting computation of `N` on `x`. -/
theorem propositionQ'_iff_translate :
    PropositionQ' A ↔ ∀ (pM pN : Polynomial ℕ) (VM VN : List Bool × List Bool → Bool),
      ComputableInPolyTimeWithOracle A VM (encProd encBits encBits) encBool →
      ComputableInPolyTimeWithOracle A VN (encProd encBits encBits) encBool →
      (∀ x c, verifierSearch encBits pM VM x c → ∃ d, verifierSearch encBits pN VN x d) →
        ∃ f : List Bool × List Bool → List Bool,
          ComputableInPolyTimeWithOracle A f (encProd encBits encBits) encBits ∧
            ∀ x c, verifierSearch encBits pM VM x c →
              ∃ d, verifierSearch encBits pN VN x d ∧ d.take 1 = f (x, c) := by
  constructor
  · intro hQ pM pN VM VN hVM hVN hMN
    obtain ⟨g, hg, hgR⟩ := propositionQ'_iff_TFNP.1 hQ _
      (translate_mem_TFNPWithOracle hVM hVN hMN)
    refine ⟨fun xc => g (delimit xc.1 ++ xc.2),
      hg.preprocess computableInPolyTime_encPair, fun x c hc => ?_⟩
    obtain ⟨d, hd, hdg⟩ := hgR (delimit x ++ c)
    simp only [undelimit_delimit_append, dropDelimited_delimit_append] at hd
    exact ⟨d, ⟨hd.1, hd.2 hc⟩, hdg⟩
  · intro h pN VN hVN hVu
    obtain ⟨f, hf, hfN⟩ := h 0 pN (fun _ => true) VN
      ((ComputableInPolyTime.const true).computableInPolyTimeWithOracle A) hVN
      fun x _ _ => (hVu x).1 trivial
    exact ⟨fun x => f (x, []), hf.preprocess (by fun_prop),
      fun x => hfN x [] (verifierSearch_trivial x)⟩

/-- **If `P = NP`, then Q holds** relative to every oracle in `P`, in particular without an oracle
([FennerFortnowNaikRogers2003], 1995 version, Proposition 9 (iii)). An oracle in `P` adds nothing to
polynomial time, and search reduces to decision. -/
theorem propositionQ_of_NP_subset_P (h : ∀ {α : Type} (enc : α ↪ List Bool), NP enc ⊆ P enc)
    (hA : A ∈ P encBits) : PropositionQ A := by
  refine propositionQ_iff_TFNP_subset_FPSearch.2 fun R ⟨⟨hp, V, hV, hRV⟩, htot⟩ => ?_
  have hR : R ∈ FNP encBits := ⟨hp, V, hV.computableInPolyTime hA, hRV⟩
  obtain ⟨-, f, hf, hsolve⟩ := FNP_subset_FPSearch_of_NP_subset_P (h _) hR
  exact ⟨⟨hp, V, hV, hRV⟩, f, hf.computableInPolyTimeWithOracle A, hsolve⟩

/-- **Q holds exactly when Karp reductions are Levin reductions** ([FennerFortnowNaikRogers2003],
1995 version, Corollary 2), for Q relative to an oracle in `P`, in particular without an oracle: for
NP relations `R` and `S` and a polynomial-time many-one reduction `f` of the language of `R` to that
of `S`, some polynomial-time map takes every witness of `x` for `R` to a witness of `f x` for `S`.
-/
theorem propositionQ_iff_levin {O : Set (List Bool)} (hO : O ∈ P encBits) :
    PropositionQ O ↔ ∀ (R S : NPRelation encBits) (f : List Bool → List Bool),
      ComputableInPolyTime f encBits encBits → (∀ x, x ∈ R.language ↔ f x ∈ S.language) →
        ∃ g : List Bool × List Bool → List Bool,
          ComputableInPolyTime g (encProd encBits encBits) encBits ∧
            ∀ x w, R.IsWitness x w → S.IsWitness (f x) (g (x, w)) := by
  constructor
  · intro hQ R S f hf hRS
    -- `N` verifies `S` at `f x` with certificates padded to a polynomial of `|x|`.
    obtain ⟨q, hq⟩ := hf.exists_polynomial_eval_length_le S.certLength
    have hk : ComputableInPolyTime (fun x : List Bool => S.certLength.eval (f x).length)
        encBits encUnary := by fun_prop
    obtain ⟨h, hh, hhN⟩ := propositionQ_iff_translate.1 hQ R.certLength q R.verifier
      (fun xd => S.verifier (f xd.1, xd.2.take (S.certLength.eval (f xd.1).length)))
      (R.computableInPolyTime_verifier.computableInPolyTimeWithOracle O)
      ((S.computableInPolyTime_verifier.comp' (by fun_prop)).computableInPolyTimeWithOracle O)
      fun x c hc => by
        obtain ⟨d, hd⟩ := (hRS x).1 ⟨c, hc⟩
        have hdl : d.length = S.certLength.eval (f x).length := hd.1
        have hqx : S.certLength.eval (f x).length ≤ q.eval x.length := hq x
        refine ⟨d ++ List.replicate (q.eval x.length - d.length) false, ?_, ?_⟩
        · change (d ++ _).length = q.eval x.length
          simp only [List.length_append, List.length_replicate]
          omega
        · change S.verifier (f x, (d ++ _).take (S.certLength.eval (f x).length)) = true
          rw [← hdl, List.take_left' rfl]
          exact hd.2
    refine ⟨fun xw => (h xw).take (S.certLength.eval (f xw.1).length),
      by have hh' := hh.computableInPolyTime hO; fun_prop, fun x w hw => ⟨?_, (hhN x w hw).2⟩⟩
    have hqx : S.certLength.eval (f x).length ≤ q.eval x.length := hq x
    have hlen : (h (x, w)).length = q.eval x.length := (hhN x w hw).1
    change ((h (x, w)).take (S.certLength.eval (f x).length)).length =
      S.certLength.eval (f x).length
    simp only [List.length_take, hlen]
    omega
  · intro h p V hV hVu
    let T : NPRelation encBits := ⟨0, fun _ => true, ComputableInPolyTime.const true⟩
    let S : NPRelation encBits := ⟨p, V, hV.computableInPolyTime hO⟩
    obtain ⟨g, hg, hgS⟩ := h T S id ComputableInPolyTime.id' fun x =>
      ⟨fun _ => (hVu x).1 trivial, fun _ => ⟨[], by simp [T, NPRelation.IsWitness]⟩⟩
    refine ⟨fun x => g (x, []), (hg.comp' (by fun_prop)).computableInPolyTimeWithOracle O,
      fun x => hgS x [] (by simp [T, NPRelation.IsWitness])⟩

end Cslib.Complexity
