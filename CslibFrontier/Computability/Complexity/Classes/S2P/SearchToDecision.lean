/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.S2P
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP
public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
public import CslibFrontier.Foundations.Data.BitString.List

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.PH.OracleTranscript
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Ring

/-!
# Search versus Decision for `S₂P`: Equivalence with `TFNP^NP`

Lance Fortnow ([Fortnow][Fortnow2025]) showed that while the decision problem for symmetric
alternation `S₂P` lies in `ZPP^NP` ([Cai][Cai2007], formalized in `S2P.ZPPNP`), the witness
*search* problem for `S₂P` is equivalent to `TFNP^NP`, the class of total search problems
verifiable in polynomial time with an `NP` oracle:

1. **Definitions (`s2pYesWitness`, `s2pNoWitness`, `s2pSearch`, `s2pSearchUntagged`, `S2PSearch`,
   `TFNPNP`):** For an `S₂P` verifier `(p, q, V)`, the search problem `s2pSearch enc p q V` is the
   canonical disjoint sum (`searchSum`) of irrefutable YES witnesses `true :: y` (`∀ z, V(a, y ++ z)
   = true`) and irrefutable NO witnesses `false :: z` (`∀ y, V(a, y ++ z) = false`). When `p = q`,
   evaluating `V(a, w ++ w)` distinguishes YES from NO witnesses in polynomial time, giving mutual
   `SearchReducible` equivalence with the untagged relation `s2pSearchUntagged`. The class
   `TFNPNP enc := ⋃ O ∈ NP encBits, TFNPWithOracle O enc` collapses via Cook–Levin to
   `TFNPWithOracle (encCNF '' SAT) enc` (`TFNPNP_eq_TFNPWithOracle_image_SAT`).
2. **`S₂P`-Search `⊆ TFNP^NP` (`S2PSearch_subset_TFNPNP`, [Fortnow][Fortnow2025], Section 3.1):**
   Totality is immediate from `IsS2PVerifier`, and checking whether a claimed `y` or `z` is
   irrefutable is a `coNP` predicate on `(a, w)`, hence decidable in `P^{encCNF '' SAT}`.
3. **`TFNP^NP` reduces to `S₂P`-Search (`exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP`,
   [Fortnow][Fortnow2025], Section 3.2):** Given `R ∈ TFNPNP enc` verified by a polynomial-time
   machine `machine` with oracle `O ∈ NP`, we build a polynomial-time `S₂P` predicate
   `fortnowVerifier` whose first player supplies a candidate solution `y`, the oracle reply
   transcript `tr` of `machine` on `(a, y)`, and `NP` witnesses certifying every `true` reply,
   while the second player supplies a step index `j` and a candidate `NP` witness `w'` attempting
   to refute a `false` reply. Totality of `R` yields an irrefutable Player-1 strategy on every
   instance, and any irrefutable Player-1 strategy certifies both `oracleTranscriptYes` and
   `oracleTranscriptNo`, recovering a valid `y` satisfying `R a y`.
4. **Relativized `P^{ZPP^A} ⊆ ZPP^A` and `P^{S₂P} ⊆ ZPP^NP`:** Replacing each query of a
   deterministic `T(n)`-step oracle machine by `T(n) + 1` independent runs of a zero-error
   `A`-oracle decider yields a zero-error `A`-oracle decider (`T ≤ 2 ^ T` gives failure
   probability `≤ 1 / 2`). Combined with Cai's theorem `S₂P ⊆ ZPP^NP` (`S2P_subset_ZPPNP`), this
   gives `P^{S₂P} ⊆ ZPP^NP` (`PWithOracle_subset_ZPPNP_of_mem_S2P`).
5. **Search-to-decision collapse**
   (`SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_reduces_to_S2P`,
   `SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_subset_ZPPSearchNP`): For any `L ∈ Σ₂P ∩
   Π₂P`, finding either a `Σ₂` witness for `a ∈ L` or a `Σ₂` witness for `a ∉ L` lies in `TFNP^NP`,
   hence reduces to `S₂P`-Search ([Fortnow][Fortnow2025], Corollary). Thus if search reduces to
   decision for `S₂P` (either via polynomial-time `S₂P`-oracle solvers or via `ZPP^NP` search
   solvers), then `Σ₂P ∩ Π₂P ⊆ ZPP^NP`.

## Main definitions

* `Cslib.Complexity.s2pYesWitness`, `Cslib.Complexity.s2pNoWitness`,
  `Cslib.Complexity.s2pSearch`, `Cslib.Complexity.s2pSearchUntagged`, `Cslib.Complexity.S2PSearch`.
* `Cslib.Complexity.TFNPNP`: `⋃ O ∈ NP encBits, TFNPWithOracle O enc`.
* `Cslib.Complexity.fortnowVerifier`: the `S₂P` game verifier reducing a `TFNP^NP` relation to
  `S₂P`-Search.
* `Cslib.Complexity.zppMultiQuery`, `Cslib.Complexity.zppMachineStep`: amplified zero-error oracle
  queries and simulated oracle-machine steps.
* `Cslib.Complexity.SolvesSearchWithZeroError`, `Cslib.Complexity.ZPPSearchWithOracle`,
  `Cslib.Complexity.ZPPSearchNP`.

## Main results

* `Cslib.Complexity.TFNPNP_eq_TFNPWithOracle_image_SAT`: Cook–Levin collapse of `TFNP^NP`.
* `Cslib.Complexity.S2PSearch_subset_TFNPNP`: every `S₂P`-Search problem lies in `TFNP^NP`.
* `Cslib.Complexity.exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP`: every `TFNP^NP` problem
  search-reduces to an `S₂P`-Search problem.
* `Cslib.Complexity.mem_TFNPNP_iff_exists_mem_S2PSearch_searchReducible`: exact equivalence
  between `TFNP^NP` and `S₂P`-Search.
* `Cslib.Complexity.PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle`,
  `Cslib.Complexity.PWithOracle_subset_ZPPNP_of_mem_S2P`: `P^{ZPP^A} ⊆ ZPP^A` and
  `P^{S₂P} ⊆ ZPP^NP`.
* `Cslib.Complexity.SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_reduces_to_S2P`,
  `Cslib.Complexity.SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_subset_ZPPSearchNP`:
  if search reduces to decision for `S₂P`, then `Σ₂P ∩ Π₂P ⊆ ZPP^NP`.

## References

* [L. Fortnow, *Search versus Decision for `S₂P`*][Fortnow2025]
* [J.-Y. Cai, *`S₂^p ⊆ ZPP^{NP}`*][Cai2007]
* [N. Megiddo and C. H. Papadimitriou, *On total functions, existence theorems and computational
  complexity*][MegiddoPapadimitriou1991]
-/

public section

namespace Cslib.Complexity

open Finset Probability _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool}

/-! ### Part 1: `S₂P`-Search and `TFNP^NP` definitions -/

/-- An irrefutable YES witness `y` for the `S₂P` verifier `(p, q, V)` on instance `a`:
`y` has length `p(|enc a|)` and beats every NO challenge `z` of length `q(|enc a|)`. -/
@[expose] def s2pYesWitness (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V : α × List Bool → Bool) (a : α) (y : List Bool) : Prop :=
  y.length = p.eval (enc a).length ∧
    ∀ z : List Bool, z.length = q.eval (enc a).length → V (a, y ++ z) = true

/-- An irrefutable NO witness `z` for the `S₂P` verifier `(p, q, V)` on instance `a`:
`z` has length `q(|enc a|)` and refutes every YES claim `y` of length `p(|enc a|)`. -/
@[expose] def s2pNoWitness (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V : α × List Bool → Bool) (a : α) (z : List Bool) : Prop :=
  z.length = q.eval (enc a).length ∧
    ∀ y : List Bool, y.length = p.eval (enc a).length → V (a, y ++ z) = false

/-- The `S₂P`-Search relation of a verifier `(p, q, V)`: solutions are tagged via `searchSum` as
`true :: y` for an irrefutable YES witness `y` or `false :: z` for an irrefutable NO witness `z`
([Fortnow][Fortnow2025], Definition 2). -/
@[expose] def s2pSearch (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V : α × List Bool → Bool) : α → List Bool → Prop :=
  searchSum (s2pYesWitness enc p q V) (s2pNoWitness enc p q V)

/-- Equal-length untagged `S₂P`-Search relation: output either an irrefutable YES witness `y` or an
irrefutable NO witness `z` of length `p(|enc a|)` ([Fortnow][Fortnow2025], Definition 2). -/
@[expose] def s2pSearchUntagged (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → Bool) (a : α) (w : List Bool) : Prop :=
  s2pYesWitness enc p p V a w ∨ s2pNoWitness enc p p V a w

/-- The class of `S₂P`-Search problems for instance encoding `enc`: relations `s2pSearch enc p q V`
induced by polynomial-time `S₂P` verifiers `(p, q, V)` ([Fortnow][Fortnow2025]). -/
@[expose] def S2PSearch (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool) (A : Set α),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧
      IsS2PVerifier enc p q V A ∧ R = s2pSearch enc p q V}

/-- The class `TFNP^NP` of total search problems verifiable in polynomial time with an `NP` oracle
on bit strings ([Fortnow][Fortnow2025], Definition 3). -/
@[expose] def TFNPNP (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  ⋃ O ∈ NP encBits, TFNPWithOracle O enc

@[simp]
theorem s2pSearch_nil {p q : Polynomial ℕ} {V : α × List Bool → Bool} {a : α} :
    ¬s2pSearch enc p q V a [] :=
  searchSum_nil

@[simp, scoped grind =]
theorem s2pSearch_true_cons {p q : Polynomial ℕ} {V : α × List Bool → Bool} {a : α}
    {y : List Bool} : s2pSearch enc p q V a (true :: y) ↔ s2pYesWitness enc p q V a y :=
  searchSum_true_cons

@[simp, scoped grind =]
theorem s2pSearch_false_cons {p q : Polynomial ℕ} {V : α × List Bool → Bool} {a : α}
    {z : List Bool} : s2pSearch enc p q V a (false :: z) ↔ s2pNoWitness enc p q V a z :=
  searchSum_false_cons

/-- Membership characterization for `S2PSearch`. -/
theorem mem_S2PSearch {R : α → List Bool → Prop} :
    R ∈ S2PSearch enc ↔ ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool) (A : Set α),
      ComputableInPolyTime V (encProd enc encBits) encBool ∧
        IsS2PVerifier enc p q V A ∧ R = s2pSearch enc p q V :=
  Iff.rfl

/-- Membership characterization for `TFNPNP`. -/
theorem mem_TFNPNP {R : α → List Bool → Prop} :
    R ∈ TFNPNP enc ↔ ∃ O ∈ NP encBits, R ∈ TFNPWithOracle O enc := by
  simp only [TFNPNP, Set.mem_iUnion, exists_prop]

/-- No instance can simultaneously admit both an irrefutable YES witness and an irrefutable NO
witness for the same verifier `(p, q, V)`. -/
theorem not_s2pYesWitness_and_s2pNoWitness {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    {a : α} {y z : List Bool}
    (hy : s2pYesWitness enc p q V a y) (hz : s2pNoWitness enc p q V a z) : False :=
  Bool.noConfusion ((hy.2 z hz.1).symm.trans (hz.2 y hy.1))

/-- The YES-witness and NO-witness domains of any verifier are disjoint. -/
theorem disjoint_searchDomain_s2pYesWitness_s2pNoWitness (enc : α ↪ List Bool)
    (p q : Polynomial ℕ) (V : α × List Bool → Bool) :
    Disjoint (searchDomain (s2pYesWitness enc p q V)) (searchDomain (s2pNoWitness enc p q V)) :=
  Set.disjoint_left.2 fun _ ⟨_, hy⟩ ⟨_, hz⟩ => not_s2pYesWitness_and_s2pNoWitness hy hz

/-- For an `S₂P` verifier of `A`, the domain of `s2pYesWitness` is `A`. -/
theorem searchDomain_s2pYesWitness_of_isS2PVerifier {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} {A : Set α} (hS : IsS2PVerifier enc p q V A) :
    searchDomain (s2pYesWitness enc p q V) = A := by
  ext a
  refine ⟨fun ⟨y, hy⟩ => by_contra fun ha => ?_, (hS a).1⟩
  obtain ⟨z, hz⟩ := (hS a).2 ha
  exact not_s2pYesWitness_and_s2pNoWitness hy hz

/-- For an `S₂P` verifier of `A`, the domain of `s2pNoWitness` is `Aᶜ`. -/
theorem searchDomain_s2pNoWitness_of_isS2PVerifier {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} {A : Set α} (hS : IsS2PVerifier enc p q V A) :
    searchDomain (s2pNoWitness enc p q V) = Aᶜ := by
  ext a
  refine ⟨fun ⟨z, hz⟩ ha => ?_, (hS a).2⟩
  obtain ⟨y, hy⟩ := (hS a).1 ha
  exact not_s2pYesWitness_and_s2pNoWitness hy hz

/-- The `S₂P`-Search relation of an `S₂P` verifier is total. -/
theorem isTotalSearch_s2pSearch {p q : Polynomial ℕ} {V : α × List Bool → Bool} {A : Set α}
    (hS : IsS2PVerifier enc p q V A) : IsTotalSearch (s2pSearch enc p q V) :=
  isTotalSearch_searchSum fun a => by
    rw [searchDomain_s2pYesWitness_of_isS2PVerifier hS,
      searchDomain_s2pNoWitness_of_isS2PVerifier hS]
    exact em _

/-- A verifier `(p, q, V)` is an `S₂P` verifier for some language `A` if and only if its search
relation `s2pSearch enc p q V` is total. -/
theorem isTotalSearch_s2pSearch_iff_exists_isS2PVerifier {p q : Polynomial ℕ}
    {V : α × List Bool → Bool} :
    IsTotalSearch (s2pSearch enc p q V) ↔ ∃ A : Set α, IsS2PVerifier enc p q V A := by
  refine ⟨fun htot => ⟨searchDomain (s2pYesWitness enc p q V),
      fun a => ⟨fun ha => ha, fun ha => ?_⟩⟩,
    fun ⟨_, hS⟩ => isTotalSearch_s2pSearch hS⟩
  obtain ⟨w, hw⟩ := htot a
  rcases w with _ | ⟨_ | _, u⟩
  · exact hw.elim
  · exact ⟨u, hw⟩
  · exact (ha ⟨u, hw⟩).elim

/-- For an equal-length polynomial-time verifier `(p, p, V)`, tagged `s2pSearch` reduces to untagged
`s2pSearchUntagged` by testing `V (a, w ++ w)` to recover the tag bit. -/
theorem searchReducible_s2pSearch_s2pSearchUntagged {p : Polynomial ℕ}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    SearchReducible enc enc (s2pSearch enc p p V) (s2pSearchUntagged enc p V) := by
  refine ⟨id, fun x => V (x.1, x.2 ++ x.2) :: x.2, .id', by polytime, fun a ⟨w, hw⟩ => ?_,
    fun a w hw => ?_⟩
  · rcases w with _ | ⟨_ | _, u⟩
    · exact hw.elim
    · exact ⟨u, .inr hw⟩
    · exact ⟨u, .inl hw⟩
  · rcases hw with hy | hz
    · dsimp only [id] at hy ⊢
      rw [hy.2 w hy.1]
      exact hy
    · dsimp only [id] at hz ⊢
      rw [hz.2 w hz.1]
      exact hz

/-- For an equal-length verifier `(p, p, V)`, untagged `s2pSearchUntagged` reduces to tagged
`s2pSearch` by dropping the leading tag bit. -/
theorem searchReducible_s2pSearchUntagged_s2pSearch {p : Polynomial ℕ}
    {V : α × List Bool → Bool} :
    SearchReducible enc enc (s2pSearchUntagged enc p V) (s2pSearch enc p p V) := by
  refine ⟨id, fun x => x.2.tail, .id', by fun_prop, fun a ⟨w, hw⟩ => ?_, fun a w hw => ?_⟩
  · rcases hw with hy | hz
    · exact ⟨true :: w, hy⟩
    · exact ⟨false :: w, hz⟩
  · rcases w with _ | ⟨_ | _, u⟩
    · exact hw.elim
    · exact .inr hw
    · exact .inl hw

/-- `FNP` relative to an oracle is monotone under polynomial-time reductions of the oracle. -/
theorem PolyTimeReducible.FNPWithOracle_subset {O₁ O₂ : Set (List Bool)}
    (hO : PolyTimeReducible encBits encBits O₁ O₂) (enc : α ↪ List Bool) :
    FNPWithOracle O₁ enc ⊆ FNPWithOracle O₂ enc :=
  fun _ ⟨hbal, hP⟩ => ⟨hbal, hO.PWithOracle_subset (encProd enc encBits) hP⟩

/-- `TFNP` relative to an oracle is monotone under polynomial-time reductions of the oracle. -/
theorem PolyTimeReducible.TFNPWithOracle_subset {O₁ O₂ : Set (List Bool)}
    (hO : PolyTimeReducible encBits encBits O₁ O₂) (enc : α ↪ List Bool) :
    TFNPWithOracle O₁ enc ⊆ TFNPWithOracle O₂ enc :=
  fun _ ⟨hFNP, htot⟩ => ⟨hO.FNPWithOracle_subset enc hFNP, htot⟩

/-- Every `TFNP` relation belongs to `TFNP^NP`. -/
theorem TFNP_subset_TFNPNP (enc : α ↪ List Bool) : TFNP enc ⊆ TFNPNP enc := by
  intro R ⟨⟨hbal, hP⟩, htot⟩
  exact mem_TFNPNP.2 ⟨encCNF '' SAT, image_SAT_mem_NP,
    ⟨hbal, P_subset_PWithOracle (encCNF '' SAT) (encProd enc encBits) hP⟩, htot⟩

/-- By Cook–Levin, `TFNP^NP` collapses to `TFNP` with the single oracle `encCNF '' SAT`. -/
theorem TFNPNP_eq_TFNPWithOracle_image_SAT (enc : α ↪ List Bool) :
    TFNPNP enc = TFNPWithOracle (encCNF '' SAT) enc := by
  refine Set.Subset.antisymm (fun R hR => ?_)
    (Set.subset_biUnion_of_mem (u := fun O => TFNPWithOracle O enc) image_SAT_mem_NP)
  obtain ⟨O, hO, hRO⟩ := mem_TFNPNP.1 hR
  obtain ⟨f, hf, hfO⟩ := CookLevin.SAT_npHard encBits O hO
  have hred : PolyTimeReducible encBits encBits O (encCNF '' SAT) :=
    ⟨fun w => encCNF (f w), hf.encoding_comp, fun w => by
      rw [hfO w]
      exact ⟨fun h => ⟨f w, h, rfl⟩, fun ⟨_, h, he⟩ => encCNF.injective he ▸ h⟩⟩
  exact hred.TFNPWithOracle_subset enc hRO

/-! ### Part 2: `S₂P`-Search `⊆ TFNP^NP` -/

/-- Every `coNP` problem is decidable in polynomial time with oracle `encCNF '' SAT`. -/
theorem coNP_subset_PWithOracle_image_SAT (enc : α ↪ List Bool) :
    coNP enc ⊆ PWithOracle (encCNF '' SAT) enc := by
  intro L hL
  obtain ⟨f, hf, hfL⟩ := CookLevin.SAT_npHard enc Lᶜ hL
  have hred : PolyTimeReducible enc encBits Lᶜ (encCNF '' SAT) :=
    ⟨fun a => encCNF (f a), hf.encoding_comp, fun a => by
      rw [hfL a]
      exact ⟨fun h => ⟨f a, h, rfl⟩, fun ⟨_, h, he⟩ => encCNF.injective he ▸ h⟩⟩
  have hc : Lᶜ ∈ PWithOracle (encCNF '' SAT) enc :=
    hred.mem_PWithOracle (mem_PWithOracle_self (encCNF '' SAT))
  simpa only [compl_compl] using compl_mem_PWithOracle hc

/-- Shared `coNP` membership lemma for universal fixed-length bit-witness relations: checking that
`w` has length `p(|a|)` and passes a polynomial-time predicate `W ((a, w), u)` for all `u` of
length `q(|a|)` lies in `coNP`. -/
private theorem searchGraph_universalBitWitness_mem_coNP {p q : Polynomial ℕ}
    {W : (α × List Bool) × List Bool → Bool}
    (hW : ComputableInPolyTime W (encProd (encProd enc encBits) encBits) encBool) :
    searchGraph (fun a w => w.length = p.eval (enc a).length ∧
        ∀ u : List Bool, u.length = q.eval (enc a).length → W ((a, w), u) = true) ∈
      coNP (encProd enc encBits) := by
  rw [mem_coNP, mem_NP]
  let Vref : (α × List Bool) × List Bool → Bool := fun x =>
    !(x.1.2.length == p.eval (enc x.1.1).length) ||
      !W ((x.1.1, x.1.2), x.2.take (q.eval (enc x.1.1).length))
  have hVref : ComputableInPolyTime Vref (encProd (encProd enc encBits) encBits) encBool := by
    have _ : ComputableInPolyTime (fun a : α => (enc a).length) enc encUnary := encoding_length enc
    polytime [Vref]
  refine ⟨q, Vref, hVref, fun ⟨a, w⟩ => ?_⟩
  have hq_le : q.eval (enc a).length ≤ q.eval (encProd enc encBits (a, w)).length :=
    q.eval_mono (length_le_encProd_left enc encBits (a, w))
  simp only [Set.mem_compl_iff, mem_searchGraph, Vref, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, not_and, not_forall]
  constructor
  · intro h
    by_cases hlen : w.length = p.eval (enc a).length
    · obtain ⟨u, hu, hWu⟩ := h hlen
      refine ⟨u ++ List.replicate (q.eval (encProd enc encBits (a, w)).length - u.length) false,
        by simp only [List.length_append, List.length_replicate, hu]; omega, Or.inr ?_⟩
      rw [List.take_left' hu]
      exact Bool.eq_false_iff.2 hWu
    · exact ⟨List.replicate (q.eval (encProd enc encBits (a, w)).length) false, by simp,
        Or.inl hlen⟩
  · rintro ⟨u', hu', hlen | hWu⟩ hlen'
    · exact (hlen hlen').elim
    · refine ⟨u'.take (q.eval (enc a).length), by rw [List.length_take, hu']; omega, ?_⟩
      simp [hWu]

/-- Verifying an irrefutable YES witness `s2pYesWitness` is a `coNP` problem on instance–witness
pairs. -/
theorem searchGraph_s2pYesWitness_mem_coNP {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    searchGraph (s2pYesWitness enc p q V) ∈ coNP (encProd enc encBits) :=
  searchGraph_universalBitWitness_mem_coNP (p := p) (q := q)
    (W := fun x : (α × List Bool) × List Bool => V (x.1.1, x.1.2 ++ x.2)) (by polytime)

/-- Verifying an irrefutable NO witness `s2pNoWitness` is a `coNP` problem on instance–witness
pairs. -/
theorem searchGraph_s2pNoWitness_mem_coNP {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    searchGraph (s2pNoWitness enc p q V) ∈ coNP (encProd enc encBits) := by
  have hmem := searchGraph_universalBitWitness_mem_coNP (enc := enc) (p := q) (q := p)
    (W := fun x : (α × List Bool) × List Bool => !V (x.1.1, x.2 ++ x.1.2)) (by polytime)
  have heq : s2pNoWitness enc p q V = fun a z => z.length = q.eval (enc a).length ∧
      ∀ y : List Bool, y.length = p.eval (enc a).length → !V (a, y ++ z) = true := by
    funext a z; simp [s2pNoWitness]
  rwa [heq]

/-- The YES-witness search relation of any polynomial-time verifier belongs to
`FNPWithOracle (encCNF '' SAT)`. -/
theorem s2pYesWitness_mem_FNPWithOracle_image_SAT {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    s2pYesWitness enc p q V ∈ FNPWithOracle (encCNF '' SAT) enc :=
  ⟨polyBalanced_searchGraph_iff.2 ⟨p, fun _ _ h => h.1.le⟩,
    coNP_subset_PWithOracle_image_SAT (encProd enc encBits) (searchGraph_s2pYesWitness_mem_coNP hV)⟩

/-- The NO-witness search relation of any polynomial-time verifier belongs to
`FNPWithOracle (encCNF '' SAT)`. -/
theorem s2pNoWitness_mem_FNPWithOracle_image_SAT {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    s2pNoWitness enc p q V ∈ FNPWithOracle (encCNF '' SAT) enc :=
  ⟨polyBalanced_searchGraph_iff.2 ⟨q, fun _ _ h => h.1.le⟩,
    coNP_subset_PWithOracle_image_SAT (encProd enc encBits) (searchGraph_s2pNoWitness_mem_coNP hV)⟩

/-- Every `S₂P`-Search relation belongs to `TFNPWithOracle (encCNF '' SAT)`
([Fortnow][Fortnow2025], Section 3.1). -/
theorem s2pSearch_mem_TFNPWithOracle_image_SAT {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    {A : Set α} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (hS : IsS2PVerifier enc p q V A) :
    s2pSearch enc p q V ∈ TFNPWithOracle (encCNF '' SAT) enc :=
  ⟨searchSum_mem_FNPWithOracle (s2pYesWitness_mem_FNPWithOracle_image_SAT hV)
      (s2pNoWitness_mem_FNPWithOracle_image_SAT hV),
    isTotalSearch_s2pSearch hS⟩

/-- **`S₂P`-Search `⊆ TFNP^NP`** ([Fortnow][Fortnow2025], Section 3.1). -/
theorem S2PSearch_subset_TFNPNP (enc : α ↪ List Bool) : S2PSearch enc ⊆ TFNPNP enc := by
  rintro R ⟨p, q, V, A, hV, hS, rfl⟩
  rw [TFNPNP_eq_TFNPWithOracle_image_SAT]
  exact s2pSearch_mem_TFNPWithOracle_image_SAT hV hS

/-! ### Part 3: `TFNP^NP` reduces to `S₂P`-Search -/

/-- The `S₂P` game verifier of Fortnow ([Fortnow][Fortnow2025], Section 3.2) reducing a `TFNP^NP`
relation verified by `machine` (with `NP`-oracle verifier `V_O`) to `S₂P`-Search.

Player 1's move `Y` (length `(2 * p + 1 + T + T * W_O)(|enc a|)`) encodes:
* a delimited candidate solution `y` (`|y| ≤ p(|enc a|)`) in the first `2 * p(|enc a|) + 1` bits,
* an oracle reply transcript `tr` of length `T₀(|encProd(a, y)|) ≤ T(|enc a|)` in the next
  `T(|enc a|)` bits, and
* `T(|enc a|)` witness rows of width `W_O(|enc a|)` certifying every `true` reply in `tr`.

Player 2's move `Z` (length `(T + W_O)(|enc a|)`) encodes:
* a step index `j` (as the count of `true` bits in the first `T(|enc a|)` bits), and
* a candidate `NP` witness `w'` (the remaining `W_O(|enc a|)` bits) attempting to refute a `false`
  reply at step `j`. -/
@[expose] noncomputable def fortnowVerifier {t m : ℕ}
    (machine : MultiTapePTM t Bool (Fin m) Unit) (enc : α ↪ List Bool)
    (p T₀ T q_O W_O : Polynomial ℕ) (V_O : List Bool × List Bool → Bool)
    (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let yLen := (2 * p + 1).eval n
  let pY := (2 * p + 1 + T + T * W_O).eval n
  let Y := x.2.take pY
  let Z := x.2.drop pY
  let y := undelimit (Y.take yLen)
  let xIn := encProd enc encBits (x.1, y)
  let tAct := T₀.eval xIn.length
  let tr := (Y.drop yLen).take tAct
  let wits := Y.drop ((2 * p + 1 + T).eval n)
  let j := (Z.take (T.eval n)).count true
  let w' := Z.drop (T.eval n)
  let cond1 := decide (y.length ≤ p.eval n) && decide (machine.replayOutput xIn tr = encBool true)
  let cond2 := (List.range tAct).all fun i =>
    !tr.getD i false ||
      ((machine.pendingQuery (machine.replayPrefix xIn tr i)).isSome &&
        V_O (machine.pendingRequest (machine.replayPrefix xIn tr i),
          (BitString.listRow (W_O.eval n) i wits).take
            (q_O.eval (machine.pendingRequest (machine.replayPrefix xIn tr i)).length)))
  let cond3 :=
    !(decide (j < tAct) && !tr.getD j false &&
      (machine.pendingQuery (machine.replayPrefix xIn tr j)).isSome) ||
      !V_O (machine.pendingRequest (machine.replayPrefix xIn tr j),
        w'.take (q_O.eval (machine.pendingRequest (machine.replayPrefix xIn tr j)).length))
  cond1 && cond2 && cond3

/-- `fortnowVerifier` is computable in polynomial time whenever `V_O` is. -/
theorem computableInPolyTime_fortnowVerifier {t m : ℕ}
    (machine : MultiTapePTM t Bool (Fin m) Unit) (enc : α ↪ List Bool)
    (p T₀ T q_O W_O : Polynomial ℕ) {V_O : List Bool × List Bool → Bool}
    (hV_O : ComputableInPolyTime V_O (encProd encBits encBits) encBool) :
    ComputableInPolyTime (fortnowVerifier machine enc p T₀ T q_O W_O V_O)
      (encProd enc encBits) encBool := by
  have hlen : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
      (encProd enc encBits) encUnary := (encoding_length enc).comp (fst enc encBits)
  let getY (x : α × List Bool) : List Bool :=
    x.2.take ((2 * p + 1 + T + T * W_O).eval (enc x.1).length)
  let getZ (x : α × List Bool) : List Bool :=
    x.2.drop ((2 * p + 1 + T + T * W_O).eval (enc x.1).length)
  let gety (x : α × List Bool) : List Bool :=
    undelimit ((getY x).take ((2 * p + 1).eval (enc x.1).length))
  let getXIn (x : α × List Bool) : List Bool := encProd enc encBits (x.1, gety x)
  let getTr (x : α × List Bool) : List Bool :=
    ((getY x).drop ((2 * p + 1).eval (enc x.1).length)).take (T₀.eval (getXIn x).length)
  let getWits (x : α × List Bool) : List Bool :=
    (getY x).drop ((2 * p + 1 + T).eval (enc x.1).length)
  let getJ (x : α × List Bool) : ℕ := ((getZ x).take (T.eval (enc x.1).length)).count true
  have hY : ComputableInPolyTime getY (encProd enc encBits) encBits :=
    bitsTakeWithInput (snd _ _) ((unary_eval (2 * p + 1 + T + T * W_O)).comp hlen)
  have hZ : ComputableInPolyTime getZ (encProd enc encBits) encBits :=
    bitsDropWithInput (snd _ _) ((unary_eval (2 * p + 1 + T + T * W_O)).comp hlen)
  have hy : ComputableInPolyTime gety (encProd enc encBits) encBits :=
    ComputableInPolyTime.undelimit.comp (bitsTakeWithInput hY ((unary_eval (2 * p + 1)).comp hlen))
  have hxIn : ComputableInPolyTime getXIn (encProd enc encBits) encBits :=
    ((fst enc encBits).prod hy).encoding_comp
  have htAct : ComputableInPolyTime (fun x : α × List Bool => T₀.eval (getXIn x).length)
      (encProd enc encBits) encUnary := (unary_eval T₀).comp (length_bits_comp hxIn)
  have htr : ComputableInPolyTime getTr (encProd enc encBits) encBits :=
    bitsTakeWithInput (bitsDropWithInput hY ((unary_eval (2 * p + 1)).comp hlen)) htAct
  have hwits : ComputableInPolyTime getWits (encProd enc encBits) encBits :=
    bitsDropWithInput hY ((unary_eval (2 * p + 1 + T)).comp hlen)
  have hj : ComputableInPolyTime getJ (encProd enc encBits) encUnary :=
    bitsCountWithInput (bitsTakeWithInput hZ ((unary_eval T).comp hlen)) (.const true)
  have hargI : ComputableInPolyTime (fun q : (α × List Bool) × ℕ => ((getXIn q.1, getTr q.1), q.2))
      (encProd (encProd enc encBits) encUnary) (encProd (encProd encBits encBits) encUnary) :=
    ((hxIn.comp (fst _ _)).prod (htr.comp (fst _ _))).prod (snd _ _)
  have hargJ : ComputableInPolyTime (fun x : α × List Bool => ((getXIn x, getTr x), getJ x))
      (encProd enc encBits) (encProd (encProd encBits encBits) encUnary) :=
    (hxIn.prod htr).prod hj
  have hcond1 : ComputableInPolyTime (fun x : α × List Bool =>
      decide ((gety x).length ≤ p.eval (enc x.1).length) &&
        decide (machine.replayOutput (getXIn x) (getTr x) = encBool true))
      (encProd enc encBits) encBool := by
    have _ := unary_le' (length_bits_comp hy) ((unary_eval p).comp hlen)
    have _ := machine.computableInPolyTime_replayOutput.comp (hxIn.prod htr)
    polytime
  have hcond2 : ComputableInPolyTime (fun x : α × List Bool =>
      (List.range (T₀.eval (getXIn x).length)).all fun i =>
        !(getTr x).getD i false ||
          ((machine.pendingQuery (machine.replayPrefix (getXIn x) (getTr x) i)).isSome &&
            V_O (machine.pendingRequest (machine.replayPrefix (getXIn x) (getTr x) i),
              (BitString.listRow (W_O.eval (enc x.1).length) i (getWits x)).take
                (q_O.eval (machine.pendingRequest
                  (machine.replayPrefix (getXIn x) (getTr x) i)).length))))
      (encProd enc encBits) encBool := by
    have hqI := machine.replayPrefix_isQuery_pt.comp hargI
    have hreqI := machine.replayPrefix_pendingRequest_pt.comp hargI
    have hrowI : ComputableInPolyTime (fun q : (α × List Bool) × ℕ =>
        BitString.listRow (W_O.eval (enc q.1.1).length) q.2 (getWits q.1))
        (encProd (encProd enc encBits) encUnary) encBits :=
      bitsRowWithInput (((unary_eval W_O).comp hlen).comp (fst _ _)) (snd _ _)
        (hwits.comp (fst _ _))
    have hwI := bitsTakeWithInput hrowI ((unary_eval q_O).comp (length_bits_comp hreqI))
    have hVOI := hV_O.comp (hreqI.prod hwI)
    have hbitI := bitsGetDWithInput (htr.comp (fst _ _)) (snd _ _) false
    have _ := bool_or' (bool_not.comp hbitI) (bool_and' hqI hVOI)
    polytime
  have hcond3 : ComputableInPolyTime (fun x : α × List Bool =>
      !(decide (getJ x < T₀.eval (getXIn x).length) && !(getTr x).getD (getJ x) false &&
        (machine.pendingQuery (machine.replayPrefix (getXIn x) (getTr x) (getJ x))).isSome) ||
        !V_O (machine.pendingRequest (machine.replayPrefix (getXIn x) (getTr x) (getJ x)),
          ((getZ x).drop (T.eval (enc x.1).length)).take (q_O.eval
            (machine.pendingRequest (machine.replayPrefix (getXIn x) (getTr x) (getJ x))).length)))
      (encProd enc encBits) encBool := by
    have hqJ := machine.replayPrefix_isQuery_pt.comp hargJ
    have hreqJ := machine.replayPrefix_pendingRequest_pt.comp hargJ
    have hw' := bitsDropWithInput hZ ((unary_eval T).comp hlen)
    have hwJ := bitsTakeWithInput hw' ((unary_eval q_O).comp (length_bits_comp hreqJ))
    have hVOJ := hV_O.comp (hreqJ.prod hwJ)
    have hbitJ := bitsGetDWithInput htr hj false
    have hltJ := unary_lt' hj htAct
    exact bool_or' (bool_not.comp (bool_and' (bool_and' hltJ (bool_not.comp hbitJ)) hqJ))
      (bool_not.comp hVOJ)
  exact bool_and' (bool_and' hcond1 hcond2) hcond3

/-- Uniform query-clock and oracle-witness upper bounds for `fortnowVerifier` when
`y.length ≤ p(|enc a|)`. -/
theorem fortnow_clock_and_wit_le {t m : ℕ}
    (machine : MultiTapePTM t Bool (Fin m) Unit) (enc : α ↪ List Bool)
    (p T₀ q_O : Polynomial ℕ) (a : α) {y : List Bool} (hy : y.length ≤ p.eval (enc a).length)
    (tr : List Bool) {i : ℕ}
    (hi : i < T₀.eval (encProd enc encBits (a, y)).length) :
    let T : Polynomial ℕ := T₀.comp (2 * Polynomial.X + 1 + p)
    let W_O : Polynomial ℕ := q_O.comp (2 * Polynomial.X + 1 + p + T)
    T₀.eval (encProd enc encBits (a, y)).length ≤ T.eval (enc a).length ∧
      q_O.eval (machine.pendingRequest
        (machine.replayPrefix (encProd enc encBits (a, y)) tr i)).length ≤
        W_O.eval (enc a).length := by
  intro T W_O
  have hxIn_le : (encProd enc encBits (a, y)).length ≤
      (2 * Polynomial.X + 1 + p).eval (enc a).length := by
    simp only [encProd_apply, List.length_append, length_delimit, encBits_apply,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    omega
  have hT_le : T₀.eval (encProd enc encBits (a, y)).length ≤ T.eval (enc a).length := by
    simpa only [T, Polynomial.eval_comp] using T₀.eval_mono hxIn_le
  refine ⟨hT_le, ?_⟩
  have hreq := machine.length_pendingRequest_replayPrefix_le (encProd enc encBits (a, y)) tr i
  simp only [W_O, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
  exact q_O.eval_mono (by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one] at hxIn_le
    omega)

open Classical in
/-- Completeness of `fortnowVerifier`: any valid solution `y` (with `y.length ≤ p(|enc a|)`) whose
canonical `O`-oracle replay accepts yields an irrefutable Player-1 strategy `Y` beating every
Player-2 move `Z`. -/
theorem fortnowVerifier_yes {t m : ℕ} (machine : MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {p T₀ q_O : Polynomial ℕ} {V_O : List Bool × List Bool → Bool}
    (hVer_O : ∀ q, q ∈ O ↔ ∃ w : List Bool, w.length = q_O.eval q.length ∧ V_O (q, w) = true)
    (a : α) {y : List Bool} (hy : y.length ≤ p.eval (enc a).length)
    (hout : machine.replayOutput (encProd enc encBits (a, y))
      (machine.oracleReplies (fun q => decide (q ∈ O))
        (T₀.eval (encProd enc encBits (a, y)).length) (encProd enc encBits (a, y))) =
      encBool true) :
    let T : Polynomial ℕ := T₀.comp (2 * Polynomial.X + 1 + p)
    let W_O : Polynomial ℕ := q_O.comp (2 * Polynomial.X + 1 + p + T)
    let pY : Polynomial ℕ := 2 * p + 1 + T + T * W_O
    let qZ : Polynomial ℕ := T + W_O
    ∃ Y : List Bool,
      s2pYesWitness enc pY qZ (fortnowVerifier machine enc p T₀ T q_O W_O V_O) a Y := by
  intro T W_O pY qZ
  let n := (enc a).length
  let xIn := encProd enc encBits (a, y)
  let tAct := T₀.eval xIn.length
  let trStar := machine.oracleReplies (fun q => decide (q ∈ O)) tAct xIn
  have htr_len : trStar.length = tAct := machine.length_oracleReplies _ _ _
  have hT_le : tAct ≤ T.eval n := by
    have hx : xIn.length ≤ (2 * Polynomial.X + 1 + p).eval n := by
      simp only [xIn, n, encProd_apply, List.length_append, length_delimit, encBits_apply,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      omega
    simpa only [tAct, T, Polynomial.eval_comp] using T₀.eval_mono hx
  have hcanon : (xIn, trStar) ∈
      oracleTranscriptYes machine encBits O ∩ oracleTranscriptNo machine encBits O :=
    mem_oracleTranscriptYes_inter_oracleTranscriptNo.2 (by rw [htr_len]; rfl)
  let rowOf (i : Fin (T.eval n)) : List Bool :=
    if h : i.val < tAct ∧ trStar.getD i.val false = true then
      let w := Classical.choose
        ((hVer_O _).1 (mem_oracleTranscriptYes.1 hcanon.1 i.val (htr_len.symm ▸ h.1) h.2).2)
      w ++ List.replicate (W_O.eval n - w.length) false
    else List.replicate (W_O.eval n) false
  have hrow_len (i : Fin (T.eval n)) : (rowOf i).length = W_O.eval n := by
    dsimp only [rowOf]
    split_ifs with h
    · have hw := (Classical.choose_spec ((hVer_O _).1
        (mem_oracleTranscriptYes.1 hcanon.1 i.val (htr_len.symm ▸ h.1) h.2).2)).1
      have hle := (fortnow_clock_and_wit_le machine enc p T₀ q_O a hy trStar h.1).2
      rw [List.length_append, List.length_replicate, hw]; exact Nat.add_sub_of_le hle
    · simp
  let yBlock := delimit y ++ List.replicate ((2 * p + 1).eval n - (delimit y).length) false
  let trBlock := trStar ++ List.replicate (T.eval n - tAct) false
  let witsStar := (List.ofFn rowOf).flatten
  have hyBlock_len : yBlock.length = (2 * p + 1).eval n := by
    simp only [yBlock, n, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    enc_len
  have htrBlock_len : trBlock.length = T.eval n := by
    simp only [trBlock, List.length_append, List.length_replicate, htr_len]; omega
  have hwits_len : witsStar.length = T.eval n * W_O.eval n := by
    rw [List.length_flatten, List.map_ofFn]; simp [Function.comp_def, hrow_len]
  have hY_len : (yBlock ++ trBlock ++ witsStar).length = pY.eval n := by
    simp only [List.length_append, hyBlock_len, htrBlock_len, hwits_len, pY, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
  refine ⟨yBlock ++ trBlock ++ witsStar, hY_len, fun Z hZ => ?_⟩
  have hy_dec : undelimit ((yBlock ++ trBlock ++ witsStar).take ((2 * p + 1).eval n)) = y := by
    rw [List.append_assoc, List.take_left' hyBlock_len, undelimit_delimit_append]
  have htr_dec :
      ((yBlock ++ trBlock ++ witsStar).drop ((2 * p + 1).eval n)).take tAct = trStar := by
    rw [List.append_assoc, List.drop_left' hyBlock_len, List.append_assoc, List.take_left' htr_len]
  have hwits_dec : (yBlock ++ trBlock ++ witsStar).drop ((2 * p + 1 + T).eval n) = witsStar := by
    have hlen2 : (yBlock ++ trBlock).length = (2 * p + 1 + T).eval n := by
      simp only [List.length_append, hyBlock_len, htrBlock_len, Polynomial.eval_add]
    exact List.drop_left' hlen2
  unfold fortnowVerifier
  dsimp only
  rw [List.take_left' hY_len, List.drop_left' hY_len, hy_dec, htr_dec, hwits_dec]
  simp only [hy, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨hout, fun i hi => ?_⟩, ?_⟩
  · by_cases hbit : trStar.getD i false = true
    · right
      have hyes := mem_oracleTranscriptYes.1 hcanon.1 i (htr_len.symm ▸ hi) hbit
      have hspec := Classical.choose_spec ((hVer_O _).1 hyes.2)
      have hspec1 : (Classical.choose ((hVer_O _).1 hyes.2)).length =
          q_O.eval (machine.pendingRequest (machine.replayPrefix xIn trStar i)).length := by
        simpa only [encBits_apply] using hspec.1
      refine ⟨hyes.1, ?_⟩
      rw [BitString.listRow_flatten_ofFn rowOf hrow_len ⟨i, hi.trans_le hT_le⟩]
      dsimp only [rowOf]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hi, hbit⟩), List.take_left' hspec1]
      exact hspec.2
    · exact Or.inl (Bool.eq_false_iff.2 hbit)
  · by_cases hcond : ((Z.take (T.eval n)).count true < tAct ∧
        trStar.getD ((Z.take (T.eval n)).count true) false = false) ∧
        (machine.pendingQuery
          (machine.replayPrefix xIn trStar ((Z.take (T.eval n)).count true))).isSome = true
    · right
      have hno := mem_oracleTranscriptNo.1 hcanon.2 _ (htr_len.symm ▸ hcond.1.1) hcond.1.2 hcond.2
      have hle : q_O.eval (machine.pendingRequest
          (machine.replayPrefix xIn trStar ((Z.take (T.eval n)).count true))).length ≤
          W_O.eval n :=
        (fortnow_clock_and_wit_le machine enc p T₀ q_O a hy trStar hcond.1.1).2
      have hw'_len : (Z.drop (T.eval n)).length = W_O.eval n := by
        rw [List.length_drop, hZ]; simp only [qZ, n, Polynomial.eval_add]; omega
      exact Bool.eq_false_iff.2 fun hVO => hno ((hVer_O _).2
        ⟨(Z.drop (T.eval n)).take _,
          by rw [List.length_take, hw'_len]; exact Nat.min_eq_left hle, hVO⟩)
    · left
      exact Bool.eq_false_iff.2 fun h => hcond (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        exact h)

open Classical in
/-- Soundness of `fortnowVerifier`: any irrefutable Player-1 strategy `Y` decodes to a solution `y`
satisfying `y.length ≤ p(|enc a|)` and accepted by `machine` on the true `O`-oracle transcript. -/
theorem fortnowVerifier_sound {t m : ℕ} (machine : MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {p T₀ q_O : Polynomial ℕ} {V_O : List Bool × List Bool → Bool}
    (hVer_O : ∀ q, q ∈ O ↔ ∃ w : List Bool, w.length = q_O.eval q.length ∧ V_O (q, w) = true)
    (a : α) {Y : List Bool}
    (hY : s2pYesWitness enc
      (2 * p + 1 + T₀.comp (2 * Polynomial.X + 1 + p) +
        T₀.comp (2 * Polynomial.X + 1 + p) *
          q_O.comp (2 * Polynomial.X + 1 + p + T₀.comp (2 * Polynomial.X + 1 + p)))
      (T₀.comp (2 * Polynomial.X + 1 + p) +
        q_O.comp (2 * Polynomial.X + 1 + p + T₀.comp (2 * Polynomial.X + 1 + p)))
      (fortnowVerifier machine enc p T₀ (T₀.comp (2 * Polynomial.X + 1 + p)) q_O
        (q_O.comp (2 * Polynomial.X + 1 + p + T₀.comp (2 * Polynomial.X + 1 + p))) V_O) a Y) :
    let y := undelimit (Y.take ((2 * p + 1).eval (enc a).length))
    y.length ≤ p.eval (enc a).length ∧
      machine.replayOutput (encProd enc encBits (a, y))
        (machine.oracleReplies (fun q => decide (q ∈ O))
          (T₀.eval (encProd enc encBits (a, y)).length) (encProd enc encBits (a, y))) =
        encBool true := by
  intro y
  let T : Polynomial ℕ := T₀.comp (2 * Polynomial.X + 1 + p)
  let W_O : Polynomial ℕ := q_O.comp (2 * Polynomial.X + 1 + p + T)
  let pY : Polynomial ℕ := 2 * p + 1 + T + T * W_O
  let qZ : Polynomial ℕ := T + W_O
  let xIn := encProd enc encBits (a, y)
  let tAct := T₀.eval xIn.length
  let tr := (Y.drop ((2 * p + 1).eval (enc a).length)).take tAct
  have hY_len : Y.length = pY.eval (enc a).length := hY.1
  have hZ0 := hY.2 (List.replicate (qZ.eval (enc a).length) false) (List.length_replicate)
  unfold fortnowVerifier at hZ0
  dsimp only at hZ0
  rw [List.take_left' hY_len] at hZ0
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at hZ0
  have hy_le : y.length ≤ p.eval (enc a).length := hZ0.1.1.1
  have hT_le : tAct ≤ T.eval (enc a).length := by
    have hx : xIn.length ≤ (2 * Polynomial.X + 1 + p).eval (enc a).length := by
      simp only [xIn, encProd_apply, List.length_append, length_delimit, encBits_apply,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      omega
    simpa only [tAct, T, Polynomial.eval_comp] using T₀.eval_mono hx
  have htr_len : tr.length = tAct := by
    rw [List.length_take, List.length_drop, hY_len]
    simp only [pY, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    omega
  have hYes : (xIn, tr) ∈ oracleTranscriptYes machine encBits O := by
    rw [mem_oracleTranscriptYes]
    intro i hi hbit
    have hiT : i < tAct := htr_len ▸ hi
    have hstep := hZ0.1.2 i hiT
    rw [hbit] at hstep
    simp only [Bool.true_eq_false, false_or] at hstep
    have hle : q_O.eval (machine.pendingRequest (machine.replayPrefix xIn tr i)).length ≤
        W_O.eval (enc a).length :=
      (fortnow_clock_and_wit_le machine enc p T₀ q_O a hy_le tr hiT).2
    refine ⟨hstep.1, (hVer_O _).2 ⟨_, ?_, hstep.2⟩⟩
    rw [List.length_take, BitString.length_listRow]
    exact Nat.min_eq_left hle
  have hNo : (xIn, tr) ∈ oracleTranscriptNo machine encBits O := by
    rw [mem_oracleTranscriptNo]
    intro j hj hbit hq hmem
    have hjT : j < tAct := htr_len ▸ hj
    obtain ⟨w, hw_len, hw_val⟩ := (hVer_O _).1 hmem
    simp only [encBits_apply] at hw_len hw_val hq
    have hle : q_O.eval (machine.pendingRequest (machine.replayPrefix xIn tr j)).length ≤
        W_O.eval (enc a).length :=
      (fortnow_clock_and_wit_le machine enc p T₀ q_O a hy_le tr hjT).2
    let jBits := List.replicate j true ++ List.replicate (T.eval (enc a).length - j) false
    let wPad := w ++ List.replicate (W_O.eval (enc a).length - w.length) false
    have hjBits_len : jBits.length = T.eval (enc a).length := by
      simp only [jBits, List.length_append, List.length_replicate]; omega
    have hwPad_len : wPad.length = W_O.eval (enc a).length := by
      rw [List.length_append, List.length_replicate, hw_len]; exact Nat.add_sub_of_le hle
    have hZ_len : (jBits ++ wPad).length = qZ.eval (enc a).length := by
      simp only [List.length_append, hjBits_len, hwPad_len, qZ, Polynomial.eval_add]
    have hZj := hY.2 (jBits ++ wPad) hZ_len
    unfold fortnowVerifier at hZj
    dsimp only at hZj
    rw [List.take_left' hY_len, List.drop_left' hY_len,
      List.take_left' hjBits_len, List.drop_left' hjBits_len] at hZj
    have hcount : jBits.count true = j := by
      simp [jBits, List.count_append, List.count_replicate]
    rw [hcount] at hZj
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hZj
    have h3 := hZj.2
    rw [List.take_left' hw_len, hw_val] at h3
    change (decide (j < tAct) && !tr.getD j false &&
        (machine.pendingQuery (machine.replayPrefix xIn tr j)).isSome) = false ∨
      true = false at h3
    simp only [hjT, decide_true, hbit, Bool.not_false, hq, Bool.and_self,
      Bool.true_eq_false, or_self] at h3
  have hcanon : tr = machine.oracleReplies (fun q => decide (q ∈ O)) tAct xIn := by
    have hc := (mem_oracleTranscriptYes_inter_oracleTranscriptNo (machine := machine)
      (enc := encBits) (A := O) (x := (xIn, tr))).1 ⟨hYes, hNo⟩
    simpa only [encBits_apply, htr_len] using hc
  exact ⟨hy_le, hcanon ▸ hZ0.1.1.2⟩

/-- **Every `TFNP^NP` relation search-reduces to an `S₂P`-Search relation**
([Fortnow][Fortnow2025], Section 3.2). -/
theorem exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP {R : α → List Bool → Prop}
    (hR : R ∈ TFNPNP enc) :
    ∃ S ∈ S2PSearch enc, SearchReducible enc enc R S := by
  classical
  obtain ⟨O, hO, hRFNP, htot⟩ := mem_TFNPNP.1 hR
  obtain ⟨q_O, V_O, hV_O, hVer_O⟩ := mem_NP.1 hO
  obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := mem_FNPWithOracle.1 hRFNP
  obtain ⟨t, m, machine, T₀, hout⟩ := hV.exists_replayOutput
  set T : Polynomial ℕ := T₀.comp (2 * Polynomial.X + 1 + p)
  set W_O : Polynomial ℕ := q_O.comp (2 * Polynomial.X + 1 + p + T)
  set pY : Polynomial ℕ := 2 * p + 1 + T + T * W_O
  set qZ : Polynomial ℕ := T + W_O
  set Q := fortnowVerifier machine enc p T₀ T q_O W_O V_O
  have hS : IsS2PVerifier enc pY qZ Q Set.univ := fun a => ⟨fun _ => by
    obtain ⟨y, hy⟩ := htot a
    have hVtrue : V (a, y) = true := (hRV a y).1 hy
    exact fortnowVerifier_yes machine hVer_O a (hp a y hy) (hVtrue ▸ hout (a, y)),
    fun h => (h (Set.mem_univ a)).elim⟩
  have hQ_pt : ComputableInPolyTime Q (encProd enc encBits) encBool :=
    computableInPolyTime_fortnowVerifier machine enc p T₀ T q_O W_O hV_O
  have hg_pt : ComputableInPolyTime
      (fun x : α × List Bool => undelimit (x.2.tail.take ((2 * p + 1).eval (enc x.1).length)))
      (encProd enc encBits) encBits := by
    have _ : ComputableInPolyTime (fun a : α => (enc a).length) enc encUnary := encoding_length enc
    exact ComputableInPolyTime.undelimit.comp (by polytime)
  refine ⟨s2pSearch enc pY qZ Q, ⟨pY, qZ, Q, Set.univ, hQ_pt, hS, rfl⟩,
    SearchReducible.of_isTotalSearch (isTotalSearch_s2pSearch hS) .id' hg_pt fun a W hW => ?_⟩
  rcases W with _ | ⟨_ | _, Y⟩
  · exact hW.elim
  · obtain ⟨Ystar, hYstar⟩ := (hS a).1 (Set.mem_univ a)
    exact (not_s2pYesWitness_and_s2pNoWitness hYstar hW).elim
  · have hsound := fortnowVerifier_sound machine hVer_O a hW
    have hVy : encBool (V (a, undelimit (Y.take ((2 * p + 1).eval (enc a).length)))) =
        encBool true :=
      (hout _).symm.trans hsound.2
    exact (hRV a _).2 (encBool.injective hVy)

/-- **Fortnow's equivalence (`S₂P`-Search `≡ TFNP^NP`)** ([Fortnow][Fortnow2025], Theorem 1):
a search problem `R` belongs to `TFNP^NP` if and only if it is verifiable in `P^SAT` with
polynomially bounded witnesses and search-reduces to an `S₂P`-Search problem. -/
theorem mem_TFNPNP_iff_exists_mem_S2PSearch_searchReducible {R : α → List Bool → Prop} :
    R ∈ TFNPNP enc ↔
      R ∈ FNPWithOracle (encCNF '' SAT) enc ∧ ∃ S ∈ S2PSearch enc, SearchReducible enc enc R S := by
  refine ⟨fun hR => ⟨(TFNPNP_eq_TFNPWithOracle_image_SAT enc ▸ hR).1,
      exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP hR⟩,
    fun ⟨hFNP, S, hS, hred⟩ => ?_⟩
  rw [TFNPNP_eq_TFNPWithOracle_image_SAT]
  have hS_tot : IsTotalSearch S := (S2PSearch_subset_TFNPNP enc hS |> fun h =>
    (TFNPNP_eq_TFNPWithOracle_image_SAT enc ▸ h).2)
  exact ⟨hFNP, hred.isTotalSearch hS_tot⟩

/-! ### Part 4: Relativized `P^{ZPP^A} ⊆ ZPP^A` and `P^{S₂P} ⊆ ZPP^NP` -/

/-- One trial of a repeated zero-error oracle query: once a `some b` answer is found, preserve it;
otherwise evaluate `VO` on the `i`-th coin block truncated to `pO(|q|)`. -/
@[expose] def zppMultiStep (pO : Polynomial ℕ) (M : ℕ) (VO : List Bool × List Bool → Option Bool)
    (q block : List Bool) (st : Option Bool × ℕ) : Option Bool × ℕ :=
  match st.1 with
  | some b => (some b, st.2 + 1)
  | none => (VO (q, (BitString.listRow M st.2 block).take (pO.eval q.length)), st.2 + 1)

/-- Repeated zero-error query over `K` independent `M`-bit coin blocks. -/
@[expose] def zppMultiQuery (pO : Polynomial ℕ) (M K : ℕ) (VO : List Bool × List Bool → Option Bool)
    (q block : List Bool) : Option Bool :=
  ((zppMultiStep pO M VO q block)^[K] (none, 0)).1

/-- The trial counter of `zppMultiStep` advances by `1` at every iteration. -/
@[simp, scoped grind =]
theorem zppMultiStep_snd (pO : Polynomial ℕ) (M : ℕ)
    (VO : List Bool × List Bool → Option Bool) (q block : List Bool) (st : Option Bool × ℕ)
    (k : ℕ) : ((zppMultiStep pO M VO q block)^[k] st).2 = st.2 + k := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    rcases st with ⟨_ | b, j⟩ <;> simp [zppMultiStep] <;> omega

/-- Zero-error soundness of `zppMultiQuery`: any `some b` result agrees with `q ∈ O`. -/
theorem zppMultiQuery_sound {O : Set (List Bool)} {pO : Polynomial ℕ} {M K : ℕ}
    {VO : List Bool × List Bool → Option Bool}
    (hdec : DecidesWithZeroError encBits pO VO O) {q block : List Bool}
    (hM : pO.eval q.length ≤ M) {b : Bool}
    (hb : zppMultiQuery pO M K VO q block = some b) : b = true ↔ q ∈ O := by
  have hstep : ∀ k (st : Option Bool × ℕ),
      (∀ b₀, st.1 = some b₀ → (b₀ = true ↔ q ∈ O)) →
      ∀ b₁, ((zppMultiStep pO M VO q block)^[k] st).1 = some b₁ → (b₁ = true ↔ q ∈ O) := by
    intro k
    induction k with
    | zero => intro st hst b₁ hb₁; exact hst b₁ hb₁
    | succ k ih =>
      intro st hst b₁ hb₁
      rw [Function.iterate_succ_apply] at hb₁
      refine ih _ ?_ b₁ hb₁
      intro b₀ hb₀
      rcases st with ⟨_ | b', j⟩
      · simp only [zppMultiStep] at hb₀
        have hlen : ((BitString.listRow M j block).take (pO.eval q.length)).length =
            pO.eval q.length := by
          rw [List.length_take, BitString.length_listRow]; omega
        obtain ⟨r, hr⟩ : ∃ r : Fin (pO.eval q.length) → Bool,
            List.ofFn r = (BitString.listRow M j block).take (pO.eval q.length) :=
          ⟨fun i => ((BitString.listRow M j block).take (pO.eval q.length))[i.val]'(by omega),
            List.ext_getElem (by simp [hlen]) (by simp)⟩
        exact (hdec q).1 r b₀ (hr ▸ hb₀)
      · simp only [zppMultiStep, Option.some.injEq] at hb₀
        exact hb₀ ▸ hst b' rfl
  exact hstep K (none, 0) (fun _ h => by cases h) b hb

/-- `zppMultiQuery` returns `none` if and only if every trial block returns `none`. -/
theorem zppMultiQuery_eq_none_iff {pO : Polynomial ℕ} {M K : ℕ}
    {VO : List Bool × List Bool → Option Bool} (q block : List Bool) :
    zppMultiQuery pO M K VO q block = none ↔
      ∀ i < K, VO (q, (BitString.listRow M i block).take (pO.eval q.length)) = none := by
  have haux : ∀ k (st : Option Bool × ℕ),
      ((zppMultiStep pO M VO q block)^[k] st).1 = none ↔
        st.1 = none ∧ ∀ i, st.2 ≤ i → i < st.2 + k →
          VO (q, (BitString.listRow M i block).take (pO.eval q.length)) = none := by
    intro k
    induction k with
    | zero =>
      intro st; simp only [Function.iterate_zero, id_eq, add_zero, iff_self_and]
      intro _ i h1 h2; omega
    | succ k ih =>
      intro st
      rw [Function.iterate_succ_apply, ih]
      rcases st with ⟨_ | b, j⟩
      · simp only [zppMultiStep, true_and]
        refine ⟨fun ⟨hcur, hrest⟩ i hi1 hi2 => ?_,
          fun hall => ⟨hall j le_rfl (by omega), fun i hi1 hi2 => hall i (by omega) (by omega)⟩⟩
        rcases eq_or_lt_of_le hi1 with rfl | hlt
        · exact hcur
        · exact hrest i hlt (by omega)
      · simp [zppMultiStep]
  simpa [zppMultiQuery] using haux K (none, 0)

/-- Independent-block failure bound for `zppMultiQuery`: `K` independent trials miss an answer on at
most a `2 ^ (-K)` fraction of `K * M`-bit blocks. -/
theorem two_pow_mul_card_zppMultiQuery_none_le {O : Set (List Bool)} {pO : Polynomial ℕ}
    {M K : ℕ} {VO : List Bool × List Bool → Option Bool}
    (hdec : DecidesWithZeroError encBits pO VO O) {q : List Bool}
    (hM : pO.eval q.length ≤ M) :
    2 ^ K * #{x : BitString (K * M) | zppMultiQuery pO M K VO q (List.ofFn x) = none} ≤
      2 ^ (K * M) := by
  let g (s : BitString M) : Prop := VO (q, (List.ofFn s).take (pO.eval q.length)) = none
  have hg : 2 * #{s : BitString M | g s} ≤ 2 ^ M := by
    have htake : #{s : BitString M |
        (VO (q, (List.ofFn s).take (pO.eval q.length))).isSome = true} =
        2 ^ (M - pO.eval q.length) *
          acceptCount (fun x => (VO x).isSome) q (pO.eval q.length) := by
      simpa only [acceptCount] using
        BitString.card_filter_take hM (fun w => (VO (q, w)).isSome = true)
    have hsum : #{s : BitString M | g s} +
        #{s : BitString M | (VO (q, (List.ofFn s).take (pO.eval q.length))).isSome = true} =
        2 ^ M := by
      have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (BitString M))) g
      have hnot : #{s : BitString M | ¬g s} =
          #{s : BitString M | (VO (q, (List.ofFn s).take (pO.eval q.length))).isSome = true} := by
        congr 1; ext s; simp [g, Option.isSome_iff_ne_none]
      rw [← hnot, hc, Finset.card_univ, BitString.card]
    have h2 : 2 ^ M ≤ 2 *
        #{s : BitString M | (VO (q, (List.ofFn s).take (pO.eval q.length))).isSome = true} := by
      rw [htake]
      calc 2 ^ M = 2 ^ (M - pO.eval q.length + pO.eval q.length) := by rw [Nat.sub_add_cancel hM]
        _ = 2 ^ (M - pO.eval q.length) * 2 ^ pO.eval q.length := pow_add _ _ _
        _ ≤ 2 ^ (M - pO.eval q.length) *
              (2 * acceptCount (fun x => (VO x).isSome) q (pO.eval q.length)) :=
            Nat.mul_le_mul_left _ (hdec q).2
        _ = 2 * (2 ^ (M - pO.eval q.length) *
              acceptCount (fun x => (VO x).isSome) q (pO.eval q.length)) := by ring
    omega
  have heq : #{x : BitString (K * M) | zppMultiQuery pO M K VO q (List.ofFn x) = none} =
      #{x : BitString (K * M) | ∀ i : Fin K, g (BitString.block x i)} := by
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, zppMultiQuery_eq_none_iff, g]
    exact ⟨fun h i => by
        simpa only [BitString.listRow_eq_ofFn M i (List.ofFn x),
          BitString.ofList_ofFn] using h i.val i.isLt,
      fun h i hi => by
        simpa only [BitString.listRow_eq_ofFn M (⟨i, hi⟩ : Fin K) (List.ofFn x),
          BitString.ofList_ofFn] using h ⟨i, hi⟩⟩
  rw [heq]
  exact BitString.two_pow_mul_card_filter_forall_block_le g hg

/-- Simulation state for `zppMachineStep`: current machine configuration, whether all simulated
oracle queries so far returned a definite answer, and the step counter. -/
@[ext]
structure ZppMachineState (k m : ℕ) where
  /-- Current finite multi-tape PTM configuration. -/
  cfg : FiniteConfig k Bool (Fin m) Unit
  /-- Whether every simulated oracle query so far returned `some b`. -/
  ok : Bool
  /-- Number of simulated machine steps elapsed. -/
  step : ℕ

noncomputable section

/-- Encoding of `ZppMachineState k m` as the framed tuple `(cfg, ok, step)`. -/
enc_structure encZppMachineState (k : ℕ) (m : ℕ) : ZppMachineState k m where
  cfg : (encFiniteConfig : FiniteConfig k Bool (Fin m) Unit ↪ List Bool),
  ok : encBool,
  step : encUnary

end

/-- One simulated instruction of a finite oracle machine `machine`, replacing each query by
`zppMultiQuery` on the `st.step`-th coin block and tracking whether every query so far returned
`some`. -/
@[expose] def zppMachineStep {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (pO : Polynomial ℕ) (M K : ℕ) (VO : List Bool × List Bool → Option Bool) (r : List Bool)
    (st : ZppMachineState k m) : ZppMachineState k m :=
  if !st.ok then ⟨st.cfg, false, st.step + 1⟩
  else if (machine.pendingQuery st.cfg).isSome then
    match zppMultiQuery pO M K VO (machine.pendingRequest st.cfg)
        (BitString.listRow (K * M) st.step r) with
    | some b => ⟨machine.receiveBit (st.cfg, b), true, st.step + 1⟩
    | none => ⟨st.cfg, false, st.step + 1⟩
  else ⟨machine.localStep st.cfg, true, st.step + 1⟩

/-- The step counter of `zppMachineStep` advances by `1` at every iteration. -/
@[simp, scoped grind =]
theorem zppMachineStep_step {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (pO : Polynomial ℕ) (M K : ℕ) (VO : List Bool × List Bool → Option Bool) (r : List Bool)
    (st : ZppMachineState k m) (t : ℕ) :
    ((zppMachineStep machine pO M K VO r)^[t] st).step = st.step + t := by
  induction t generalizing st with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    unfold zppMachineStep
    split_ifs
    · dsimp only; omega
    · split <;> dsimp only <;> omega
    · dsimp only; omega

/-- `t` steps of `zppMachineStep` depend only on the `t` coin blocks starting at `st.step`. -/
theorem zppMachineStep_of_prefix {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (pO : Polynomial ℕ) (M K : ℕ) (VO : List Bool × List Bool → Option Bool)
    {r₁ r₂ : List Bool} (t : ℕ) (st : ZppMachineState k m)
    (hpref : ∀ i < t, BitString.listRow (K * M) (st.step + i) r₁ =
      BitString.listRow (K * M) (st.step + i) r₂) :
    (zppMachineStep machine pO M K VO r₁)^[t] st =
      (zppMachineStep machine pO M K VO r₂)^[t] st := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h0 : BitString.listRow (K * M) st.step r₁ = BitString.listRow (K * M) st.step r₂ := by
      simpa using hpref 0 (Nat.zero_lt_succ t)
    have hstep : zppMachineStep machine pO M K VO r₁ st =
        zppMachineStep machine pO M K VO r₂ st := by
      simp only [zppMachineStep, h0]
    rw [hstep]
    refine ih _ fun i hi => ?_
    have hst : (zppMachineStep machine pO M K VO r₂ st).step = st.step + 1 :=
      zppMachineStep_step machine pO M K VO r₂ st 1
    rw [hst, Nat.add_assoc, Nat.add_comm 1 i]
    exact hpref (i + 1) (Nat.add_lt_add_right hi 1)

open Classical in
/-- Soundness and space bound of `zppMachineStep`: whenever all simulated queries succeed
(`res.ok = true`), the simulated configuration agrees exactly with `machine` under the true
`O`-oracle. -/
theorem zppMachineStep_sound {O : Set (List Bool)} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {pO : Polynomial ℕ} {M K T : ℕ}
    {VO : List Bool × List Bool → Option Bool}
    (hdec : DecidesWithZeroError encBits pO VO O) (input : List Bool)
    (hM : ∀ len ≤ input.length + T, pO.eval len ≤ M) (r : List Bool) :
    ∀ t ≤ T,
      let res := (zppMachineStep machine pO M K VO r)^[t]
        ⟨FiniteConfig.init machine.initial input, true, 0⟩
      FiniteConfig.SpaceBound input.length t 1 res.cfg ∧
        (res.ok = true →
          res.cfg = (machine.answerStep (languageOracle O))^[t]
            (FiniteConfig.init machine.initial input)) := by
  intro t ht
  induction t with
  | zero => exact ⟨FiniteConfig.spaceBound_init _ _ _, fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨hsb, hok⟩ := ih (Nat.le_of_succ_le ht)
    set prev := (zppMachineStep machine pO M K VO r)^[t]
      ⟨FiniteConfig.init machine.initial input, true, 0⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change FiniteConfig.SpaceBound input.length (t + 1) 1
        (zppMachineStep machine pO M K VO r prev).cfg ∧
      ((zppMachineStep machine pO M K VO r prev).ok = true →
        (zppMachineStep machine pO M K VO r prev).cfg =
          machine.answerStep (languageOracle O)
            ((machine.answerStep (languageOracle O))^[t]
              (FiniteConfig.init machine.initial input)))
    unfold zppMachineStep
    by_cases hprev : prev.ok = true
    · simp only [hprev, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hq : (machine.pendingQuery prev.cfg).isSome = true
      · simp only [hq, ↓reduceIte]
        have hreq_le : (machine.pendingRequest prev.cfg).length ≤ input.length + T := by
          have := machine.length_pendingRequest_le hsb; omega
        cases hres : zppMultiQuery pO M K VO (machine.pendingRequest prev.cfg)
            (BitString.listRow (K * M) prev.step r) with
        | none =>
          exact ⟨hsb.mono le_rfl (Nat.le_succ t) le_rfl, fun h => by simp at h⟩
        | some b =>
          have hb_iff := zppMultiQuery_sound hdec (hM _ hreq_le) hres
          have hbit : b = decide (machine.pendingRequest prev.cfg ∈ O) := by
            cases b <;> simp_all
          have hsb' : FiniteConfig.SpaceBound input.length (t + 1) 1
              (machine.receiveBit (prev.cfg, b)) := by
            have hstep := machine.spaceBound_answerStep (fun _ => b) hsb
            rw [machine.answerStep_bit (fun _ => b)] at hstep
            simpa [hq] using hstep
          refine ⟨hsb', fun _ => ?_⟩
          have hcfg := hok hprev
          have hlo : languageOracle O = (fun q : Unit × List Bool => [decide (q.2 ∈ O)]) :=
            funext fun _ => rfl
          rw [hcfg, hlo, machine.answerStep_bit (fun q => decide (q ∈ O))]
          have hq' : (machine.pendingQuery
              ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[t]
                (FiniteConfig.init machine.initial input))).isSome = true := by
            rw [← hlo, ← hcfg]; exact hq
          simp only [hq', ↓reduceIte]
          exact congrArg machine.receiveBit (Prod.ext rfl (by rw [← hlo, ← hcfg]; exact hbit))
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        have hsb' : FiniteConfig.SpaceBound input.length (t + 1) 1
            (machine.localStep prev.cfg) := by
          have hstep := machine.spaceBound_answerStep (fun _ => false) hsb
          rw [machine.answerStep_bit (fun _ => false)] at hstep
          simpa [hq] using hstep
        refine ⟨hsb', fun _ => ?_⟩
        have hcfg := hok hprev
        have hlo : languageOracle O = (fun q : Unit × List Bool => [decide (q.2 ∈ O)]) :=
          funext fun _ => rfl
        rw [hcfg, hlo, machine.answerStep_bit (fun q => decide (q ∈ O))]
        have hq' : ¬(machine.pendingQuery
            ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[t]
              (FiniteConfig.init machine.initial input))).isSome = true := by
          rw [← hlo, ← hcfg]; exact hq
        simp only [hq', Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.eq_false_iff.2 hprev, Bool.not_false, ↓reduceIte]
      exact ⟨hsb.mono le_rfl (Nat.le_succ t) le_rfl, fun h => by simp at h⟩

/-- Per-prefix failure-count bound for one step of `zppMachineStep` on a fresh `K * M`-bit block. -/
theorem card_zppMachineStep_next_fail_le {O : Set (List Bool)} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {pO : Polynomial ℕ} {M K T t : ℕ}
    {VO : List Bool × List Bool → Option Bool}
    (hdec : DecidesWithZeroError encBits pO VO O) (input : List Bool)
    (hM : ∀ len ≤ input.length + T, pO.eval len ≤ M) (ht : t ≤ T)
    (u : BitString (t * (K * M))) :
    let B := K * M
    let st := (zppMachineStep machine pO M K VO (List.ofFn u))^[t]
      ⟨FiniteConfig.init machine.initial input, true, 0⟩
    2 ^ K * #{v : BitString B |
        (zppMachineStep machine pO M K VO (List.ofFn u ++ List.ofFn v) st).ok = false} ≤
      if st.ok = false then 2 ^ K * 2 ^ B else 2 ^ B := by
  intro B st
  have hstep_eq : st.step = t := by simp [st]
  have hsb : FiniteConfig.SpaceBound input.length t 1 st.cfg :=
    (zppMachineStep_sound machine hdec input hM (List.ofFn u) t ht).1
  by_cases hst : st.ok = false
  · simp only [hst, ↓reduceIte]
    exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans_eq (by simp))
  · simp only [hst]
    have hst' : st.ok = true := Bool.eq_true_of_not_eq_false hst
    by_cases hq : (machine.pendingQuery st.cfg).isSome = true
    · have hreq_le : (machine.pendingRequest st.cfg).length ≤ input.length + T := by
        have := machine.length_pendingRequest_le hsb; omega
      have hsub : #{v : BitString B |
          (zppMachineStep machine pO M K VO (List.ofFn u ++ List.ofFn v) st).ok = false} ≤
          #{v : BitString B |
            zppMultiQuery pO M K VO (machine.pendingRequest st.cfg) (List.ofFn v) = none} := by
        refine Finset.card_le_card fun v hv => ?_
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        have hrow :
            BitString.listRow (K * M) st.step (List.ofFn u ++ List.ofFn v) = List.ofFn v := by
          rw [hstep_eq, BitString.listRow, List.drop_append_of_le_length (by simp),
            List.drop_of_length_le (by simp), List.nil_append,
            List.take_append_of_le_length (by simp [B]), List.take_of_length_le (by simp [B])]
        unfold zppMachineStep at hv
        simp only [hst', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hq, hrow] at hv
        cases hres : zppMultiQuery pO M K VO (machine.pendingRequest st.cfg) (List.ofFn v) with
        | none => rfl
        | some b => simp [hres] at hv
      exact (Nat.mul_le_mul_left _ hsub).trans
        (two_pow_mul_card_zppMultiQuery_none_le hdec (hM _ hreq_le))
    · have hzero : #{v : BitString B |
          (zppMachineStep machine pO M K VO (List.ofFn u ++ List.ofFn v) st).ok = false} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _
        unfold zppMachineStep
        simp [hst', hq]
      rw [hzero]; simp

/-- Union bound over `t ≤ T` steps of `zppMachineStep`: the fraction of coin strings on which any
simulated query returns `none` is at most `t / 2 ^ K`. -/
theorem zppMachineStep_fail_bound {O : Set (List Bool)} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {pO : Polynomial ℕ} {M K T : ℕ}
    {VO : List Bool × List Bool → Option Bool}
    (hdec : DecidesWithZeroError encBits pO VO O) (input : List Bool)
    (hM : ∀ len ≤ input.length + T, pO.eval len ≤ M) :
    ∀ t ≤ T,
      2 ^ K * #{r : BitString (t * (K * M)) |
        ((zppMachineStep machine pO M K VO (List.ofFn r))^[t]
          ⟨FiniteConfig.init machine.initial input, true, 0⟩).ok = false} ≤
        t * 2 ^ (t * (K * M)) := by
  set B := K * M
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep_len : (t + 1) * B = t * B + B := Nat.succ_mul t B
    have hcard : #{r : BitString ((t + 1) * B) |
        ((zppMachineStep machine pO M K VO (List.ofFn r))^[t + 1]
          ⟨FiniteConfig.init machine.initial input, true, 0⟩).ok = false} =
        ∑ u : BitString (t * B), #{v : BitString B |
          (zppMachineStep machine pO M K VO (List.ofFn u ++ List.ofFn v)
            ((zppMachineStep machine pO M K VO (List.ofFn u))^[t]
              ⟨FiniteConfig.init machine.initial input, true, 0⟩)).ok = false} := by
      have hcast := BitString.card_filter_ofFn_add (t * B) B fun u w =>
        ((zppMachineStep machine pO M K VO (u ++ w))^[t + 1]
          ⟨FiniteConfig.init machine.initial input, true, 0⟩).ok = false
      have heq1 : #{r : BitString ((t + 1) * B) |
          ((zppMachineStep machine pO M K VO (List.ofFn r))^[t + 1]
            ⟨FiniteConfig.init machine.initial input, true, 0⟩).ok = false} =
          #{r : BitString (t * B + B) |
            ((zppMachineStep machine pO M K VO
              ((List.ofFn r).take (t * B) ++ (List.ofFn r).drop (t * B)))^[t + 1]
              ⟨FiniteConfig.init machine.initial input, true, 0⟩).ok = false} := by
        refine Finset.card_bij (fun r _ => r ∘ Fin.cast hstep_len.symm)
          (fun r hr => ?_) (fun r₁ _ r₂ _ h => ?_) (fun r hr => ?_)
        · simp only [mem_filter, mem_univ, true_and, List.take_append_drop] at hr ⊢
          have hof : List.ofFn (r ∘ Fin.cast hstep_len.symm) = List.ofFn r :=
            List.ext_getElem (by simp [hstep_len]) (by simp)
          simpa only [hof] using hr
        · funext i; simpa using congrFun h (Fin.cast hstep_len i)
        · refine ⟨r ∘ Fin.cast hstep_len, ?_, by funext i; simp⟩
          simp only [mem_filter, mem_univ, true_and, List.take_append_drop] at hr ⊢
          have hof : List.ofFn (r ∘ Fin.cast hstep_len) = List.ofFn r :=
            List.ext_getElem (by simp [hstep_len]) (by simp)
          simpa only [hof] using hr
      rw [heq1, hcast]
      refine Finset.sum_congr rfl fun u _ =>
        congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
      rw [Function.iterate_succ_apply']
      have hpref := zppMachineStep_of_prefix machine pO M K VO t
        ⟨FiniteConfig.init machine.initial input, true, 0⟩
        (r₁ := List.ofFn u ++ List.ofFn v) (r₂ := List.ofFn u) fun i hi => by
          simp only [zero_add, BitString.listRow]
          have h1 : i * B ≤ (List.ofFn u).length := by
            rw [List.length_ofFn]; exact Nat.mul_le_mul_right B (Nat.le_of_lt hi)
          have h2 : B ≤ ((List.ofFn u).drop (i * B)).length := by
            rw [List.length_drop, List.length_ofFn]
            have h3 : (i + 1) * B ≤ t * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hi)
            rw [Nat.succ_mul] at h3; omega
          rw [List.drop_append_of_le_length h1, List.append_assoc,
            List.take_append_of_le_length h2, List.take_append_of_le_length h2]
      rw [hpref]
    rw [hcard, Finset.mul_sum]
    calc ∑ u : BitString (t * B),
            2 ^ K * #{v : BitString B |
              (zppMachineStep machine pO M K VO (List.ofFn u ++ List.ofFn v)
                ((zppMachineStep machine pO M K VO (List.ofFn u))^[t]
                  ⟨FiniteConfig.init machine.initial input, true, 0⟩)).ok = false}
        ≤ ∑ u : BitString (t * B),
            (if ((zppMachineStep machine pO M K VO (List.ofFn u))^[t]
                  ⟨FiniteConfig.init machine.initial input, true, 0⟩).ok = false
              then 2 ^ K * 2 ^ B else 2 ^ B) :=
          Finset.sum_le_sum fun u _ =>
            card_zppMachineStep_next_fail_le machine hdec input hM (Nat.le_of_succ_le ht) u
      _ ≤ (∑ u : BitString (t * B),
            (if ((zppMachineStep machine pO M K VO (List.ofFn u))^[t]
                  ⟨FiniteConfig.init machine.initial input, true, 0⟩).ok = false
              then 2 ^ K * 2 ^ B else 0)) +
          ∑ _u : BitString (t * B), 2 ^ B := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs <;> simp
      _ = 2 ^ K * #{u : BitString (t * B) |
            ((zppMachineStep machine pO M K VO (List.ofFn u))^[t]
              ⟨FiniteConfig.init machine.initial input, true, 0⟩).ok = false} * 2 ^ B +
          2 ^ (t * B) * 2 ^ B := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            Finset.sum_const, Finset.card_univ, BitString.card, smul_eq_mul]
          ring
      _ ≤ (t * 2 ^ (t * B)) * 2 ^ B + 2 ^ (t * B) * 2 ^ B :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le ht))) _
      _ = (t + 1) * 2 ^ ((t + 1) * B) := by
          rw [hstep_len, pow_add]; ring

attribute [local fun_prop] MultiTapePTM.pendingQuery_pt MultiTapePTM.pendingRequest_pt
  MultiTapePTM.receiveBit_pt MultiTapePTM.localStep_pt

/-- Oracle-program step for `zppMultiQuery`. -/
private def zppMultiStepProg (pO : Polynomial ℕ) (Mfn : α → ℕ)
    (progV : List Bool × List Bool → WordQueryComp Unit (Option Bool))
    (x : ((α × List Bool) × List Bool) × (Option Bool × ℕ)) :
    WordQueryComp Unit (Option Bool × ℕ) :=
  if x.2.1.isSome then pure (x.2.1, x.2.2 + 1)
  else (fun o => (o, x.2.2 + 1)) <$>
    progV (x.1.1.2, (BitString.listRow (Mfn x.1.1.1) x.2.2 x.1.2).take (pO.eval x.1.1.2.length))

/-- Oracle-program realization of `zppMultiQuery` relative to `A`. -/
theorem isOraclePolyTimeOn_zppMultiQuery {A : Set (List Bool)} {pO : Polynomial ℕ}
    {VO : List Bool × List Bool → Option Bool}
    (hVO : ComputableInPolyTimeWithOracle A VO (encProd encBits encBits) (encOption encBool))
    (Mfn Kfn : α → ℕ) (hM : ComputableInPolyTime Mfn enc encUnary)
    (hK : ComputableInPolyTime Kfn enc encUnary) :
    ∃ prog : (α × List Bool) × List Bool → WordQueryComp Unit (Option Bool),
      IsOraclePolyTimeOn (encProd (encProd enc encBits) encBits) (encOption encBool) prog ∧
      ∀ a q block, OracleComp.interpret (m := Id) (languageOracle A) (prog ((a, q), block)) =
        zppMultiQuery pO (Mfn a) (Kfn a) VO q block := by
  obtain ⟨progV, hprogV, hVO_eq⟩ := hVO
  have hstep_ppt : IsOraclePPTOn
      (encProd (encProd (encProd enc encBits) encBits) (encProd (encOption encBool) encUnary))
      (encProd (encOption encBool) encUnary)
      (fun x => OracleComp.interpret ProbOracleComp.query (zppMultiStepProg pO Mfn progV x)) := by
    have hpre : ComputableInPolyTime
        (fun x : ((α × List Bool) × List Bool) × (Option Bool × ℕ) =>
          (x.1.1.2, (BitString.listRow (Mfn x.1.1.1) x.2.2 x.1.2).take (pO.eval x.1.1.2.length)))
        (encProd (encProd (encProd enc encBits) encBits) (encProd (encOption encBool) encUnary))
        (encProd encBits encBits) := by polytime
    have hcall := hprogV.isOraclePPTOn.preprocess hpre
    have hrew : (fun x : ((α × List Bool) × List Bool) × (Option Bool × ℕ) =>
        OracleComp.interpret ProbOracleComp.query (zppMultiStepProg pO Mfn progV x)) =
        fun x => if x.2.1.isSome then pure (x.2.1, x.2.2 + 1) else
          (fun o => (o, x.2.2 + 1)) <$>
            OracleComp.interpret ProbOracleComp.query
              (progV (x.1.1.2, (BitString.listRow (Mfn x.1.1.1) x.2.2 x.1.2).take
                (pO.eval x.1.1.2.length))) := by
      funext x; simp only [zppMultiStepProg]; split_ifs <;> simp [OracleComp.interpret_map]
    rw [hrew]; realize_ppt
  have hK_pb : PolyBounded (fun x : (α × List Bool) × List Bool =>
      (encProd (encProd enc encBits) encBits x).length) (fun x => Kfn x.1.1) := by
    have h1 := (hK.comp
      ((fst enc encBits).comp (fst (encProd enc encBits) encBits))).polyBounded_length
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using h1
  have hsz : PolyBounded (fun x : (α × List Bool) × List Bool =>
      (encProd (encProd enc encBits) encBits x).length) (fun x => 5 + Kfn x.1.1) := by
    growth_poly
  have hit := (IsOraclePPTOn.iterateWith_spec
    (step := fun x st =>
      OracleComp.interpret ProbOracleComp.query (zppMultiStepProg pO Mfn progV (x, st)))
    (hcount := hK.comp ((fst enc encBits).comp (fst (encProd enc encBits) encBits)))
    (hinitial := ComputableInPolyTime.const (none, 0)) (hstep := hstep_ppt)
    (invariant := fun _ i st => st.2 = i) (hbase := fun _ => rfl)
    (hpreserve := fun x i st _ hst next hnext => by
      dsimp only [zppMultiStepProg] at hnext
      split_ifs at hnext
      · rw [OracleComp.eq_of_mem_supportWith_pure hnext]; exact congrArg (· + 1) hst
      · rw [OracleComp.interpret_map] at hnext
        obtain ⟨o, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        exact congrArg (· + 1) hst)
    (hsize := hsz)
    (hbound := fun x i st hi hst => by
      simp only [Function.comp_def] at hi
      simp only [encProd_apply, List.length_append, length_delimit, encUnary_apply,
        List.length_replicate, hst]
      cases st.1 <;> simp <;> omega)).1
  refine ⟨fun x => Prod.fst <$>
      OracleComp.iterate (Kfn x.1.1) (fun st => zppMultiStepProg pO Mfn progV (x, st)) (none, 0),
    IsOraclePPTOn.isOraclePolyTimeOn (by
      simp only [OracleComp.interpret_map, OracleComp.interpret_iterate]
      exact hit.map (by fun_prop)),
    fun a q block => ?_⟩
  rw [OracleComp.interpret_map, OracleComp.interpret_id_iterate]
  have heq : (fun st => OracleComp.interpret (m := Id) (languageOracle A)
      (zppMultiStepProg pO Mfn progV (((a, q), block), st))) =
      zppMultiStep pO (Mfn a) VO q block := by
    funext st
    rcases st with ⟨_ | b, i⟩
    · simp only [zppMultiStepProg, zppMultiStep, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        OracleComp.interpret_map, hVO_eq]; rfl
    · simp only [zppMultiStepProg, zppMultiStep, Option.isSome_some, ↓reduceIte,
        OracleComp.interpret_pure]; rfl
  exact congrArg (fun f => (f^[Kfn a] (none, 0)).1) heq

/-- Oracle-program step for `zppMachineStep`: advances one instruction of `machine` by calling
`progQ` on the `st.step`-th coin block whenever a query is pending and all previous queries
succeeded. -/
@[expose] def zppMachineStepProg {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (enc : α ↪ List Bool) (Mpoly Kpoly : Polynomial ℕ)
    (progQ : (α × List Bool) × List Bool → WordQueryComp Unit (Option Bool))
    (a : α) (r : List Bool) (st : ZppMachineState k m) :
    WordQueryComp Unit (ZppMachineState k m) :=
  if !st.ok then pure ⟨st.cfg, false, st.step + 1⟩
  else if (machine.pendingQuery st.cfg).isSome then
    (fun o => o.elim ⟨st.cfg, false, st.step + 1⟩
      (fun b => ⟨machine.receiveBit (st.cfg, b), true, st.step + 1⟩)) <$>
      progQ ((a, machine.pendingRequest st.cfg),
        BitString.listRow (Kpoly.eval (enc a).length * Mpoly.eval (enc a).length) st.step r)
  else pure ⟨machine.localStep st.cfg, true, st.step + 1⟩

/-- `zppMachineStepProg` is oracle-PPT whenever `progQ` is oracle polynomial-time. -/
theorem isOraclePPTOn_zppMachineStepProg {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (enc : α ↪ List Bool) (Mpoly Kpoly : Polynomial ℕ)
    {progQ : (α × List Bool) × List Bool → WordQueryComp Unit (Option Bool)}
    (hprogQ : IsOraclePolyTimeOn (encProd (encProd enc encBits) encBits) (encOption encBool)
      progQ) :
    IsOraclePPTOn
      (encProd (encProd enc encBits) (encZppMachineState k m))
      (encZppMachineState k m)
      (fun ⟨⟨a, r⟩, st⟩ => OracleComp.interpret ProbOracleComp.query
        (zppMachineStepProg machine enc Mpoly Kpoly progQ a r st)) := by
  have hpre : ComputableInPolyTime
      (fun x : (α × List Bool) × ZppMachineState k m =>
        ((x.1.1, machine.pendingRequest x.2.cfg),
          BitString.listRow (Kpoly.eval (enc x.1.1).length * Mpoly.eval (enc x.1.1).length)
            x.2.step x.1.2))
      (encProd (encProd enc encBits) (encZppMachineState k m))
      (encProd (encProd enc encBits) encBits) := by polytime
  have hcall := hprogQ.isOraclePPTOn.preprocess hpre
  have hrew : (fun ⟨⟨a, r⟩, st⟩ => OracleComp.interpret ProbOracleComp.query
        (zppMachineStepProg machine enc Mpoly Kpoly progQ a r st)) =
      fun x : (α × List Bool) × ZppMachineState k m =>
        if !x.2.ok then pure ⟨x.2.cfg, false, x.2.step + 1⟩
        else if (machine.pendingQuery x.2.cfg).isSome then
          (fun o => o.elim ⟨x.2.cfg, false, x.2.step + 1⟩
            (fun b => ⟨machine.receiveBit (x.2.cfg, b), true, x.2.step + 1⟩)) <$>
            OracleComp.interpret ProbOracleComp.query
              (progQ ((x.1.1, machine.pendingRequest x.2.cfg),
                BitString.listRow (Kpoly.eval (enc x.1.1).length * Mpoly.eval (enc x.1.1).length)
                  x.2.step x.1.2))
        else pure ⟨machine.localStep x.2.cfg, true, x.2.step + 1⟩ := by
    funext ⟨⟨a, r⟩, st⟩
    simp only [zppMachineStepProg]
    split_ifs <;> simp [OracleComp.interpret_map]
  rw [hrew]
  realize_ppt

/-- Every outcome in the support of `zppMachineStepProg` advances the step counter by `1` and
preserves `FiniteConfig.SpaceBound`. -/
theorem spaceBound_of_mem_support_zppMachineStepProg {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (enc : α ↪ List Bool)
    (Mpoly Kpoly : Polynomial ℕ)
    (progQ : (α × List Bool) × List Bool → WordQueryComp Unit (Option Bool))
    {a : α} {r : List Bool} {i : ℕ} {st next : ZppMachineState k m}
    (hsb : FiniteConfig.SpaceBound (enc a).length i 1 st.cfg) (hst : st.step = i)
    (hnext : next ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query
      (zppMachineStepProg machine enc Mpoly Kpoly progQ a r st))) :
    FiniteConfig.SpaceBound (enc a).length (i + 1) 1 next.cfg ∧ next.step = i + 1 := by
  dsimp only [zppMachineStepProg] at hnext
  split_ifs at hnext with hok hq
  · rw [OracleComp.eq_of_mem_supportWith_pure hnext]
    exact ⟨hsb.mono le_rfl (Nat.le_succ i) le_rfl, congrArg (· + 1) hst⟩
  · rw [OracleComp.interpret_map] at hnext
    obtain ⟨o, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    cases o with
    | none => exact ⟨hsb.mono le_rfl (Nat.le_succ i) le_rfl, congrArg (· + 1) hst⟩
    | some b =>
      have hstep := machine.spaceBound_answerStep (fun _ => b) hsb
      rw [machine.answerStep_bit (fun _ => b)] at hstep
      exact ⟨by simpa [hq] using hstep, congrArg (· + 1) hst⟩
  · rw [OracleComp.eq_of_mem_supportWith_pure hnext]
    have hstep := machine.spaceBound_answerStep (fun _ => false) hsb
    rw [machine.answerStep_bit (fun _ => false)] at hstep
    exact ⟨by simpa [hq] using hstep, congrArg (· + 1) hst⟩

/-- Oracle-program realization of the `T`-step simulated machine `zppMachineStep`. -/
theorem computableInPolyTimeWithOracle_zppSim {A : Set (List Bool)} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (enc : α ↪ List Bool)
    (Tpoly pO : Polynomial ℕ) {VO : List Bool × List Bool → Option Bool}
    (hVO : ComputableInPolyTimeWithOracle A VO (encProd encBits encBits) (encOption encBool)) :
    let Mpoly : Polynomial ℕ := pO.comp (Polynomial.X + Tpoly)
    let Kpoly : Polynomial ℕ := Tpoly + 1
    ComputableInPolyTimeWithOracle A
      (fun x : α × List Bool =>
        let n := (enc x.1).length
        let res := (zppMachineStep machine pO (Mpoly.eval n) (Kpoly.eval n) VO x.2)^[Tpoly.eval n]
          ⟨FiniteConfig.init machine.initial (enc x.1), true, 0⟩
        if res.ok then some (res.cfg.tapes.output.headD false) else none)
      (encProd enc encBits) (encOption encBool) := by
  intro Mpoly Kpoly
  have hlen : ComputableInPolyTime (fun a : α => (enc a).length) enc encUnary := encoding_length enc
  obtain ⟨progQ, hprogQ, hQ_eq⟩ := isOraclePolyTimeOn_zppMultiQuery (enc := enc) (pO := pO) hVO
    (fun a => Mpoly.eval (enc a).length) (fun a => Kpoly.eval (enc a).length)
    (by polytime) (by polytime)
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hT_pb : PolyBounded (fun x : α × List Bool => (encProd enc encBits x).length)
      (fun x => Tpoly.eval (enc x.1).length) := by
    have h1 := (by polytime : ComputableInPolyTime
      (fun x : α × List Bool => Tpoly.eval (enc x.1).length)
      (encProd enc encBits) encUnary).polyBounded_length
    simpa only [encUnary_apply, List.length_replicate] using h1
  have hlen_pb : PolyBounded (fun x : α × List Bool => (encProd enc encBits x).length)
      (fun x => (enc x.1).length) :=
    PolyBounded.self.mono fun x => length_le_encProd_left enc encBits x
  have hsz : PolyBounded (fun x : α × List Bool => (encProd enc encBits x).length)
      (fun x => 2 * (cf * ((enc x.1).length + Tpoly.eval (enc x.1).length + 1 + 1)) + 4 +
        Tpoly.eval (enc x.1).length) := by growth_poly
  have hinit : ComputableInPolyTime
      (fun x : α × List Bool => (⟨FiniteConfig.init machine.initial (enc x.1), true, 0⟩ :
        ZppMachineState k m))
      (encProd enc encBits) (encZppMachineState k m) := by
    have _ : ComputableInPolyTime (fun x : α × List Bool => enc x.1)
        (encProd enc encBits) encBits :=
      (ComputableInPolyTime.of_eq (encIn := enc) (encOut := encBits) fun _ => rfl).comp
        (fst enc encBits)
    polytime
  have hit := (IsOraclePPTOn.iterateWith_spec
    (step := fun x st => OracleComp.interpret ProbOracleComp.query
      (zppMachineStepProg machine enc Mpoly Kpoly progQ x.1 x.2 st))
    (hcount := (by polytime : ComputableInPolyTime
      (fun x : α × List Bool => Tpoly.eval (enc x.1).length) (encProd enc encBits) encUnary))
    (hinitial := hinit)
    (hstep := isOraclePPTOn_zppMachineStepProg machine enc Mpoly Kpoly hprogQ)
    (invariant := fun x i st =>
      FiniteConfig.SpaceBound (enc x.1).length i 1 st.cfg ∧ st.step = i)
    (hbase := fun x => ⟨FiniteConfig.spaceBound_init _ _ _, rfl⟩)
    (hpreserve := fun _ _ _ _ ⟨hsb, hst⟩ _ hnext =>
      spaceBound_of_mem_support_zppMachineStepProg machine enc Mpoly Kpoly progQ hsb hst hnext)
    (hsize := hsz)
    (hbound := fun x i st hi ⟨hsb, hst⟩ => by
      have hle : (enc x.1).length + i + 1 + 1 ≤
          (enc x.1).length + Tpoly.eval (enc x.1).length + 1 + 1 := by omega
      have h1 := (hcf (enc x.1).length i 1 st.cfg hsb).trans (Nat.mul_le_mul_left cf hle)
      simp only [encZppMachineState_apply, encProd_apply, List.length_append, length_delimit,
        encBool_apply, List.length_singleton, encUnary_apply, List.length_replicate, hst]
      omega)).1
  refine ⟨fun x =>
      (fun st => if st.ok then some (st.cfg.tapes.output.headD false) else none) <$>
        OracleComp.iterate (Tpoly.eval (enc x.1).length)
          (fun st => zppMachineStepProg machine enc Mpoly Kpoly progQ x.1 x.2 st)
          ⟨FiniteConfig.init machine.initial (enc x.1), true, 0⟩,
    IsOraclePPTOn.isOraclePolyTimeOn (by
      simp only [OracleComp.interpret_map, OracleComp.interpret_iterate]
      exact hit.map (by polytime)),
    fun x => ?_⟩
  rw [OracleComp.interpret_map, OracleComp.interpret_id_iterate]
  have heq : (fun st => OracleComp.interpret (m := Id) (languageOracle A)
      (zppMachineStepProg machine enc Mpoly Kpoly progQ x.1 x.2 st)) =
      zppMachineStep machine pO (Mpoly.eval (enc x.1).length)
        (Kpoly.eval (enc x.1).length) VO x.2 := by
    funext st
    simp only [zppMachineStepProg, zppMachineStep]
    split_ifs <;> try rfl
    simp only [OracleComp.interpret_map, hQ_eq]
    cases zppMultiQuery pO (Mpoly.eval (enc x.1).length) (Kpoly.eval (enc x.1).length) VO
      (machine.pendingRequest st.cfg)
      (BitString.listRow (Kpoly.eval (enc x.1).length * Mpoly.eval (enc x.1).length)
        st.step x.2) <;> rfl
  exact congrArg (fun f =>
    let res := f^[Tpoly.eval (enc x.1).length]
      ⟨FiniteConfig.init machine.initial (enc x.1), true, 0⟩
    if res.ok then some (res.cfg.tapes.output.headD false) else none) heq

/-- **Relativized `P^{ZPP^A} ⊆ ZPP^A`**: any language decided deterministically in polynomial time
with an oracle `O ∈ ZPP^A` lies in `ZPP^A`. -/
theorem PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle {A O : Set (List Bool)}
    (hO : O ∈ ZPPWithOracle A encBits) (enc : α ↪ List Bool) :
    PWithOracle O enc ⊆ ZPPWithOracle A enc := by
  classical
  obtain ⟨pO, VO, hVO, hVO_dec⟩ := hO
  rintro L ⟨f, hf, hL⟩
  obtain ⟨program, hcert, hprogram⟩ := hf
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let Tpoly : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  let Mpoly : Polynomial ℕ := pO.comp (Polynomial.X + Tpoly)
  let Kpoly : Polynomial ℕ := Tpoly + 1
  let coinPoly : Polynomial ℕ := Tpoly * (Kpoly * Mpoly)
  have htrue (a : α) :
      ((machine.answerStep (languageOracle O))^[Tpoly.eval (enc a).length]
        (FiniteConfig.init machine.initial (enc a))).tapes.output.headD false = f a := by
    have hr := hrun a (languageOracle O)
    rw [hprogram a, machine.interpret_run_pure_false] at hr
    have hclock : Tpoly.eval (enc a).length = c * ((enc a).length + 1) ^ d := by simp [Tpoly]
    rw [hclock]
    simpa only [encBool_apply, List.headD_cons] using congrArg (fun w => w.headD false) hr
  refine ⟨coinPoly, fun x =>
      let n := (enc x.1).length
      let res := (zppMachineStep machine pO (Mpoly.eval n) (Kpoly.eval n) VO x.2)^[Tpoly.eval n]
        ⟨FiniteConfig.init machine.initial (enc x.1), true, 0⟩
      if res.ok then some (res.cfg.tapes.output.headD false) else none,
    computableInPolyTimeWithOracle_zppSim machine enc Tpoly pO hVO, fun a => ?_⟩
  let n := (enc a).length
  have hM : ∀ len ≤ n + Tpoly.eval n, pO.eval len ≤ Mpoly.eval n := fun len hlen => by
    simpa only [Mpoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using
      pO.eval_mono hlen
  have hcoin : coinPoly.eval n = Tpoly.eval n * (Kpoly.eval n * Mpoly.eval n) := by simp [coinPoly]
  constructor
  · intro r b hb
    dsimp only at hb
    split_ifs at hb with hok
    · cases Option.some_injective _ hb
      have hsound := (zppMachineStep_sound machine hVO_dec (enc a) hM (List.ofFn r)
        (Tpoly.eval n) le_rfl).2 hok
      rw [hsound, htrue a]
      exact (hL a).symm
  · have hfail := zppMachineStep_fail_bound (M := Mpoly.eval n) (K := Kpoly.eval n)
      (T := Tpoly.eval n) machine hVO_dec (enc a) hM (Tpoly.eval n) le_rfl
    have hK : Kpoly.eval n = Tpoly.eval n + 1 := by simp [Kpoly]
    have h2fail : 2 * #{r : BitString (Tpoly.eval n * (Kpoly.eval n * Mpoly.eval n)) |
        ((zppMachineStep machine pO (Mpoly.eval n) (Kpoly.eval n) VO (List.ofFn r))^[Tpoly.eval n]
          ⟨FiniteConfig.init machine.initial (enc a), true, 0⟩).ok = false} ≤
        2 ^ (Tpoly.eval n * (Kpoly.eval n * Mpoly.eval n)) := by
      have h1 : 2 ^ Tpoly.eval n *
          (2 * #{r : BitString (Tpoly.eval n * (Kpoly.eval n * Mpoly.eval n)) |
            ((zppMachineStep machine pO (Mpoly.eval n) (Kpoly.eval n) VO
              (List.ofFn r))^[Tpoly.eval n]
              ⟨FiniteConfig.init machine.initial (enc a), true, 0⟩).ok = false}) ≤
          2 ^ Tpoly.eval n * 2 ^ (Tpoly.eval n * (Kpoly.eval n * Mpoly.eval n)) := by
        calc 2 ^ Tpoly.eval n * (2 * _)
            = 2 ^ Kpoly.eval n * _ := by rw [hK, pow_succ]; ring
          _ ≤ Tpoly.eval n * 2 ^ (Tpoly.eval n * (Kpoly.eval n * Mpoly.eval n)) := hfail
          _ ≤ 2 ^ Tpoly.eval n * 2 ^ (Tpoly.eval n * (Kpoly.eval n * Mpoly.eval n)) :=
              Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
    rw [acceptCount, hcoin]
    dsimp only
    let P : BitString (Tpoly.eval n * (Kpoly.eval n * Mpoly.eval n)) → Prop := fun r =>
      ((zppMachineStep machine pO (Mpoly.eval n) (Kpoly.eval n) VO (List.ofFn r))^[Tpoly.eval n]
        ⟨FiniteConfig.init machine.initial (enc a), true, 0⟩).ok = true
    have hsum : #{r | P r} + #{r | ¬P r} = 2 ^ (Tpoly.eval n * (Kpoly.eval n * Mpoly.eval n)) := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, BitString.card]
    have hok_eq : #{r : BitString (Tpoly.eval n * (Kpoly.eval n * Mpoly.eval n)) |
        (if ((zppMachineStep machine pO (Mpoly.eval n) (Kpoly.eval n) VO
          (List.ofFn r))^[Tpoly.eval n]
          ⟨FiniteConfig.init machine.initial (enc a), true, 0⟩).ok = true
          then some (((zppMachineStep machine pO (Mpoly.eval n) (Kpoly.eval n) VO
            (List.ofFn r))^[Tpoly.eval n]
            ⟨FiniteConfig.init machine.initial (enc a), true, 0⟩).cfg.tapes.output.headD false)
          else none).isSome = true} = #{r | P r} :=
      congrArg Finset.card
        (Finset.filter_congr fun r _ => by dsimp only [P]; split_ifs <;> simp_all)
    have hno_eq : #{r | ¬P r} =
        #{r : BitString (Tpoly.eval n * (Kpoly.eval n * Mpoly.eval n)) |
          ((zppMachineStep machine pO (Mpoly.eval n) (Kpoly.eval n) VO (List.ofFn r))^[Tpoly.eval n]
            ⟨FiniteConfig.init machine.initial (enc a), true, 0⟩).ok = false} :=
      congrArg Finset.card (Finset.filter_congr fun r _ => by simp [P])
    rw [hok_eq]
    rw [hno_eq] at hsum
    omega

/-- **`P^{ZPP^NP} ⊆ ZPP^NP`**: deterministic polynomial time with a `ZPP^NP` oracle stays in
`ZPP^NP`. -/
theorem PWithOracle_subset_ZPPNP_of_mem_ZPPNP {O : Set (List Bool)} (hO : O ∈ ZPPNP encBits)
    (enc : α ↪ List Bool) : PWithOracle O enc ⊆ ZPPNP enc := by
  rw [ZPPNP_eq_ZPPWithOracle_image_SAT] at hO ⊢
  exact PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle hO enc

/-- **`P^{S₂P} ⊆ ZPP^NP`**: combining Cai's theorem (`S₂P ⊆ ZPP^NP`) with `P^{ZPP^NP} ⊆ ZPP^NP`
([Cai][Cai2007], [Fortnow][Fortnow2025]). -/
theorem PWithOracle_subset_ZPPNP_of_mem_S2P {O : Set (List Bool)} (hO : O ∈ S2P encBits)
    (enc : α ↪ List Bool) : PWithOracle O enc ⊆ ZPPNP enc :=
  PWithOracle_subset_ZPPNP_of_mem_ZPPNP (S2P_subset_ZPPNP encBits hO) enc

/-! ### Part 5: `Σ₂P ∩ Π₂P` witnesses and Fortnow's search-to-decision corollary -/

/-- Zero-error probabilistic search solver: every `some w` output is a valid solution of `R`, and
on every solvable instance at least half of the random strings of length `p(|enc a|)` yield a
solution. -/
@[expose] def SolvesSearchWithZeroError (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → Option (List Bool)) (R : α → List Bool → Prop) : Prop :=
  ∀ a, (∀ r : Fin (p.eval (enc a).length) → Bool, ∀ w, V (a, List.ofFn r) = some w → R a w) ∧
    (a ∈ searchDomain R →
      2 ^ p.eval (enc a).length ≤
        2 * acceptCount (fun x => (V x).isSome) a (p.eval (enc a).length))

/-- Search problems solved with zero error in probabilistic polynomial time relative to oracle
`O`. -/
@[expose] def ZPPSearchWithOracle (O : Set (List Bool)) (enc : α ↪ List Bool) :
    Set (α → List Bool → Prop) :=
  {R | ∃ (p : Polynomial ℕ) (V : α × List Bool → Option (List Bool)),
    ComputableInPolyTimeWithOracle O V (encProd enc encBits) (encOption encBits) ∧
      SolvesSearchWithZeroError enc p V R}

/-- Search problems solved with zero error in probabilistic polynomial time with an `NP` oracle. -/
@[expose] def ZPPSearchNP (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  ⋃ O ∈ NP encBits, ZPPSearchWithOracle O enc

/-- Membership characterization for `ZPPSearchNP`. -/
theorem mem_ZPPSearchNP {R : α → List Bool → Prop} :
    R ∈ ZPPSearchNP enc ↔ ∃ O ∈ NP encBits, R ∈ ZPPSearchWithOracle O enc := by
  simp only [ZPPSearchNP, Set.mem_iUnion, exists_prop]

/-- Pulling back a search solver along a search reduction `(f, g)`. -/
theorem solvesSearch_map_of_reduction {R : α → List Bool → Prop} {S : β → List Bool → Prop}
    {f : α → β} {g : α × List Bool → List Bool} {s : β → Option (List Bool)}
    (hdom : ∀ a, a ∈ searchDomain R → f a ∈ searchDomain S)
    (hsol : ∀ a w, S (f a) w → R a (g (a, w))) (hsolve : SolvesSearch S s) :
    SolvesSearch R fun a => (s (f a)).map fun w => g (a, w) := fun a => by
  cases hsa : s (f a) with
  | none =>
    exact ⟨fun _ h => by simp [hsa] at h, fun _ ha => hsolve.notMem hsa (hdom a ha)⟩
  | some w =>
    refine ⟨fun w' hw' => ?_, fun h => by simp [hsa] at h⟩
    simp only [hsa, Option.map_some, Option.some.injEq] at hw'
    exact hw' ▸ hsol a w (hsolve.rel hsa)

/-- `ZPPSearchWithOracle O` is closed backwards under polynomial-time search reductions. -/
theorem SearchReducible.mem_ZPPSearchWithOracle {O : Set (List Bool)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {R : α → List Bool → Prop} {S : β → List Bool → Prop}
    (hred : SearchReducible encA encB R S) (hS : S ∈ ZPPSearchWithOracle O encB) :
    R ∈ ZPPSearchWithOracle O encA := by
  rcases hred with ⟨f, g, hf, hg, hdom, hsol⟩
  rcases hS with ⟨p, V, hV, hsolve⟩
  obtain ⟨P₁, hP₁⟩ := hf.exists_polynomial_eval_length_le p
  have hprep : ComputableInPolyTime
      (fun x : α × List Bool => (f x.1, x.2.take (p.eval (encB (f x.1)).length)))
      (encProd encA encBits) (encProd encB encBits) := by
    have _ : ComputableInPolyTime (fun b : β => (encB b).length) encB encUnary :=
      encoding_length encB
    polytime
  refine ⟨P₁, fun x =>
      (V (f x.1, x.2.take (p.eval (encB (f x.1)).length))).map (fun w => g (x.1, w)),
    (hV.preprocess hprep).map_with
      (g := fun x o => o.map (fun w => g (x.1, w))) (by polytime), fun a => ?_⟩
  have hlen : p.eval (encB (f a)).length ≤ P₁.eval (encA a).length := hP₁ a
  constructor
  · intro r w hw
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hw
    obtain ⟨u, hu⟩ : ∃ u : Fin (p.eval (encB (f a)).length) → Bool,
        List.ofFn u = (List.ofFn r).take (p.eval (encB (f a)).length) :=
      ⟨fun i => r ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen⟩,
        List.ext_getElem (by simp [hlen]) (by simp)⟩
    exact hsol a v ((hsolve (f a)).1 u v (by simpa only [hu] using hv))
  · intro ha
    have htake : acceptCount
        (fun x => ((V (f x.1, x.2.take (p.eval (encB (f x.1)).length))).map
          (fun w => g (x.1, w))).isSome) a
        (P₁.eval (encA a).length) =
        2 ^ (P₁.eval (encA a).length - p.eval (encB (f a)).length) *
          acceptCount (fun x => (V x).isSome) (f a) (p.eval (encB (f a)).length) := by
      simpa only [acceptCount, Option.isSome_map] using
        BitString.card_filter_take hlen (fun w => (V (f a, w)).isSome = true)
    rw [htake]
    calc 2 ^ P₁.eval (encA a).length
        = 2 ^ (P₁.eval (encA a).length - p.eval (encB (f a)).length +
            p.eval (encB (f a)).length) := by rw [Nat.sub_add_cancel hlen]
      _ = 2 ^ (P₁.eval (encA a).length - p.eval (encB (f a)).length) *
            2 ^ p.eval (encB (f a)).length := pow_add _ _ _
      _ ≤ 2 ^ (P₁.eval (encA a).length - p.eval (encB (f a)).length) *
            (2 * acceptCount (fun x => (V x).isSome) (f a) (p.eval (encB (f a)).length)) :=
          Nat.mul_le_mul_left _ ((hsolve (f a)).2 (hdom a ha))
      _ = 2 * (2 ^ (P₁.eval (encA a).length - p.eval (encB (f a)).length) *
            acceptCount (fun x => (V x).isSome) (f a) (p.eval (encB (f a)).length)) := by ring

/-- `ZPPSearchNP` is closed backwards under polynomial-time search reductions. -/
theorem SearchReducible.mem_ZPPSearchNP {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {R : α → List Bool → Prop} {S : β → List Bool → Prop}
    (hred : SearchReducible encA encB R S) (hS : S ∈ ZPPSearchNP encB) :
    R ∈ ZPPSearchNP encA := by
  obtain ⟨O, hO, hSO⟩ := Cslib.Complexity.mem_ZPPSearchNP.1 hS
  exact Cslib.Complexity.mem_ZPPSearchNP.2 ⟨O, hO, hred.mem_ZPPSearchWithOracle hSO⟩

/-- **`S₂P`-Search `⊆ ZPPSearch^NP` iff `TFNP^NP ⊆ ZPPSearch^NP`** ([Fortnow][Fortnow2025]). -/
theorem S2PSearch_subset_ZPPSearchNP_iff_TFNPNP_subset_ZPPSearchNP (enc : α ↪ List Bool) :
    S2PSearch enc ⊆ ZPPSearchNP enc ↔ TFNPNP enc ⊆ ZPPSearchNP enc :=
  ⟨fun h _ hR =>
      let ⟨_, hS, hred⟩ := exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP hR
      hred.mem_ZPPSearchNP (h hS),
    (S2PSearch_subset_TFNPNP enc).trans⟩

/-- Every language in `Σ₂P ∩ Π₂P` induces a total disjoint-witness search problem in
`TFNPWithOracle (encCNF '' SAT)` (hence in `TFNP^NP`) ([Fortnow][Fortnow2025], Corollary). -/
theorem exists_searchSum_mem_TFNPNP_of_mem_SigmaP_two_inter_PiP_two {L : Set α}
    (hL : L ∈ SigmaP 2 enc ∩ PiP 2 enc) :
    ∃ R₁ R₂ : α → List Bool → Prop,
      searchDomain R₁ = L ∧ searchDomain R₂ = Lᶜ ∧
        searchSum R₁ R₂ ∈ TFNPNP enc := by
  obtain ⟨ps₁, V₁, hlen₁, hV₁, hA₁⟩ := hL.1
  obtain ⟨ps₂, V₂, hlen₂, hV₂, hA₂⟩ := compl_mem_SigmaP_iff.2 hL.2
  rcases ps₁ with _ | ⟨p₁, _ | ⟨q₁, _ | _⟩⟩ <;> simp at hlen₁
  rcases ps₂ with _ | ⟨p₂, _ | ⟨q₂, _ | _⟩⟩ <;> simp at hlen₂
  refine ⟨s2pYesWitness enc p₁ q₁ V₁, s2pYesWitness enc p₂ q₂ V₂, ?_, ?_, ?_⟩
  · ext a
    simpa only [mem_searchDomain, s2pYesWitness, List.map_cons, List.map_nil,
      alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil] using
      (hA₁ a).symm
  · ext a
    simpa only [mem_searchDomain, s2pYesWitness, List.map_cons, List.map_nil,
      alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil] using
      (hA₂ a).symm
  · rw [TFNPNP_eq_TFNPWithOracle_image_SAT]
    refine ⟨searchSum_mem_FNPWithOracle (s2pYesWitness_mem_FNPWithOracle_image_SAT hV₁)
        (s2pYesWitness_mem_FNPWithOracle_image_SAT hV₂), isTotalSearch_searchSum fun a => ?_⟩
    by_cases ha : a ∈ L
    · left
      simpa only [mem_searchDomain, s2pYesWitness, List.map_cons, List.map_nil,
        alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil] using
        (hA₁ a).1 ha
    · right
      simpa only [mem_searchDomain, s2pYesWitness, List.map_cons, List.map_nil,
        alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil] using
        (hA₂ a).1 ha

/-- A zero-error `ZPP^O` search solver for a total disjoint sum `searchSum R₁ R₂` with disjoint
domains decides `searchDomain R₁` in `ZPP^O`. -/
theorem searchDomain_mem_ZPPWithOracle_of_searchSum_mem_ZPPSearchWithOracle
    {O : Set (List Bool)} {R₁ R₂ : α → List Bool → Prop}
    (hRS : searchSum R₁ R₂ ∈ ZPPSearchWithOracle O enc)
    (htot : IsTotalSearch (searchSum R₁ R₂))
    (hdisj : Disjoint (searchDomain R₁) (searchDomain R₂)) :
    searchDomain R₁ ∈ ZPPWithOracle O enc := by
  obtain ⟨p, V, hV, hsolve⟩ := hRS
  refine ⟨p, fun x => (V x).map (fun w => w.headD false),
    hV.map (by polytime : ComputableInPolyTime (fun o : Option (List Bool) =>
      o.map (fun w => w.headD false)) (encOption encBits) (encOption encBool)),
    fun a => ⟨fun r b hb => ?_, ?_⟩⟩
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hb
    have hrel := (hsolve a).1 r w hw
    rcases w with _ | ⟨_ | _, u⟩
    · exact hrel.elim
    · exact ⟨(fun h => by cases h), fun h => (Set.disjoint_left.1 hdisj h ⟨u, hrel⟩).elim⟩
    · exact ⟨fun _ => ⟨u, hrel⟩, fun _ => rfl⟩
  · simpa only [acceptCount, Option.isSome_map] using (hsolve a).2 (htot a)

/-- **Fortnow's Corollary (`S₂P`-Search reduces to `S₂P` decision `⇒ Σ₂P ∩ Π₂P ⊆ ZPP^NP`)**
([Fortnow][Fortnow2025], Corollary): if every `S₂P`-Search problem is solved in polynomial time
with an `S₂P` decision oracle, then `Σ₂P ∩ Π₂P ⊆ ZPP^NP`. -/
theorem SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_reduces_to_S2P
    (hred : ∀ S ∈ S2PSearch enc, ∃ O ∈ S2P encBits, ∃ f : α → Option (List Bool),
      ComputableInPolyTimeWithOracle O f enc (encSilentOption encBits) ∧ SolvesSearch S f) :
    SigmaP 2 enc ∩ PiP 2 enc ⊆ ZPPNP enc := by
  intro L hL
  obtain ⟨R₁, R₂, hR₁, hR₂, hRS⟩ := exists_searchSum_mem_TFNPNP_of_mem_SigmaP_two_inter_PiP_two hL
  obtain ⟨S, hS, f, g, hf, hg, hdom, hsol⟩ :=
    exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP hRS
  obtain ⟨O, hO, s, hs, hsolve⟩ := hred S hS
  have hsolve' := solvesSearch_map_of_reduction hdom hsol hsolve
  have hLO : L ∈ PWithOracle O enc := by
    rw [← hR₁]
    refine ⟨fun a => (((s (f a)).map (fun w => g (a, w))).getD []).headD false,
      (hs.preprocess hf).map_with
        (g := fun a o => ((o.map (fun w => g (a, w))).getD []).headD false) (by polytime),
      hsolve'.mem_searchDomain_iff_headD (hR₁ ▸ hR₂ ▸ disjoint_compl_right)⟩
  exact PWithOracle_subset_ZPPNP_of_mem_S2P hO enc hLO

/-- **Fortnow's Corollary (`S₂P`-Search `⊆ ZPPSearch^NP ⇒ Σ₂P ∩ Π₂P ⊆ ZPP^NP`)**
([Fortnow][Fortnow2025], Corollary). -/
theorem SigmaP_two_inter_PiP_two_subset_ZPPNP_of_S2PSearch_subset_ZPPSearchNP
    (h : S2PSearch enc ⊆ ZPPSearchNP enc) :
    SigmaP 2 enc ∩ PiP 2 enc ⊆ ZPPNP enc := by
  intro L hL
  obtain ⟨R₁, R₂, hR₁, hR₂, hRS⟩ := exists_searchSum_mem_TFNPNP_of_mem_SigmaP_two_inter_PiP_two hL
  have htot : IsTotalSearch (searchSum R₁ R₂) :=
    (TFNPNP_eq_TFNPWithOracle_image_SAT enc ▸ hRS).2
  obtain ⟨O, hO, hRSO⟩ :=
    mem_ZPPSearchNP.1 ((S2PSearch_subset_ZPPSearchNP_iff_TFNPNP_subset_ZPPSearchNP enc).1 h hRS)
  exact mem_ZPPNP.2 ⟨O, hO,
    hR₁ ▸ searchDomain_mem_ZPPWithOracle_of_searchSum_mem_ZPPSearchWithOracle hRSO htot
      (hR₁ ▸ hR₂ ▸ disjoint_compl_right)⟩

/-- If every `S₂P`-Search problem is solvable in `FP^SAT`, then every `TFNP^NP` problem is solvable
in `FP^SAT`, and consequently `Σ₂P ∩ Π₂P ⊆ P^SAT`. -/
theorem SigmaP_two_inter_PiP_two_subset_PWithOracle_SAT_of_S2PSearch_subset_FPSearchSAT
    (h : S2PSearch enc ⊆ FPSearchWithOracle (encCNF '' SAT) enc) :
    SigmaP 2 enc ∩ PiP 2 enc ⊆ PWithOracle (encCNF '' SAT) enc := by
  intro L hL
  obtain ⟨R₁, R₂, hR₁, hR₂, hRS⟩ := exists_searchSum_mem_TFNPNP_of_mem_SigmaP_two_inter_PiP_two hL
  obtain ⟨S, hS, f, g, hf, hg, hdom, hsol⟩ :=
    exists_mem_S2PSearch_searchReducible_of_mem_TFNPNP hRS
  obtain ⟨-, s, hs, hsolve⟩ := h hS
  have hsolve' := solvesSearch_map_of_reduction hdom hsol hsolve
  rw [← hR₁]
  exact ⟨fun a => (((s (f a)).map (fun w => g (a, w))).getD []).headD false,
    (hs.preprocess hf).map_with
      (g := fun a o => ((o.map (fun w => g (a, w))).getD []).headD false) (by polytime),
    hsolve'.mem_searchDomain_iff_headD (hR₁ ▸ hR₂ ▸ disjoint_compl_right)⟩

end Cslib.Complexity
