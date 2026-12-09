/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Classical
public import CslibFrontier.Computability.Complexity.Classes.Oracle.CoNP
import CslibFrontier.Computability.Complexity.Classes.Oracle.Diagonal
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Algebra.MonoidAlgebra.Cardinal

/-!
# Relativized Arthur–Merlin games and `coNP` outside `AM`

[Fortnow and Sipser][FortnowSipser1988] show that bounded-round
interactive proofs (and public-coin Arthur–Merlin games in particular) cannot certify `coNP`
languages relative to every oracle: there exists an oracle `A` such that `coNP^A ⊄ AM^A`
(`Cslib.Complexity.exists_coNPWithOracle_not_subset_AMWithOracle`), demonstrating why the
sumcheck proof of `coNP ⊆ IP` (`IP = PSPACE`) had to use non-relativizing arithmetization.

We relativize `AM` (`Cslib.Complexity.AM`) directly on the canonical oracle machine model by
replacing `ComputableInPolyTime` with `ComputableInPolyTimeWithOracle A` while keeping the exact
two-thirds public-coin verifier predicate `Cslib.Complexity.IsArthurMerlinVerifier`
(`Cslib.Complexity.AMWithOracle`). Every `NP^A` language (zero random bits) and every `BPP^A`
language (zero witness bits) belongs to `AM^A`
(`Cslib.Complexity.NPWithOracle_subset_AMWithOracle`,
`Cslib.Complexity.BPPWithOracle_subset_AMWithOracle`).

To separate `coNP^A` from `AM^A`, we diagonalize `(unaryLengthLanguage A)ᶜ ∈ coNP^A` against all
candidate `AM` verifiers:
* Choose a fresh stage length `n` with `4 * clock(n) < 2 ^ n`, where `S` has no words of length
  `n`.
* If fewer than `2 / 3` of the `2 ^ R` coin strings `r` admit an accepting reply `y` against `S`,
  keep `S` unchanged and freeze all queries across `(r, y)`; then `1ⁿ ∈ (unaryLengthLanguage A)ᶜ`
  yet completeness `< 2 / 3` fails.
* Otherwise at least `2 / 3` of the coin strings `r` lie in `Good`, admitting some accepting reply
  `wit r` against `S`. Each `(r, wit r)` makes at most `clock(n)` queries, so double-counting pairs
  `(r ∈ Good, u ∈ {0, 1}ⁿ)` finds an `n`-bit word `w₀` queried by fewer than `1 / 4` of all `2 ^ R`
  coin strings. Inserting `w₀` into `A` puts `1ⁿ ∉ (unaryLengthLanguage A)ᶜ`, while at least
  `(2 / 3 - 1 / 4) = 5 / 12 > 1 / 3` of the coin strings still accept via `wit r`, defeating
  soundness!

## Main definitions

* `Cslib.Complexity.AMWithOracle`: two-message public-coin Arthur–Merlin proof systems relative to
  an oracle language.

## Main results

* `Cslib.Complexity.AM_subset_AMWithOracle`, `Cslib.Complexity.AMWithOracle_eq_AM`,
  `Cslib.Complexity.AMWithOracle_empty`: unrelativized inclusion, polynomial-time oracle lowness,
  and empty-oracle recovery.
* `Cslib.Complexity.NPWithOracle_subset_AMWithOracle`,
  `Cslib.Complexity.BPPWithOracle_subset_AMWithOracle`: `NP^A ⊆ AM^A` and `BPP^A ⊆ AM^A`.
* `Cslib.Complexity.exists_compl_unaryLengthLanguage_notMem_AMWithOracle`,
  `Cslib.Complexity.exists_coNPWithOracle_not_subset_AMWithOracle`: for some oracle `A`,
  `coNP^A ⊄ AM^A` ([Fortnow and Sipser][FortnowSipser1988]).

## References

* [L. Babai, *Trading group theory for randomness*][Babai1985]
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
* [L. Fortnow, M. Sipser, *Are There Interactive Protocols for co-NP Languages?*][FortnowSipser1988]
-/

public section

namespace Cslib.Complexity

open Finset _root_.Turing _root_.Turing.MultiTapeTM Probability

variable {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}

/-! ### `AM` relative to an oracle -/

/-- The Arthur–Merlin class `AM` relative to an oracle language `A`, with respect to the instance
encoding `enc`: Arthur flips `p(|enc a|)` public random bits `r`, Merlin replies with `q(|enc a|)`
witness bits `y`, and a deterministic polynomial-time oracle verifier `V^A(a, r ++ y)` accepts with
completeness `≥ 2 / 3` and soundness `≤ 1 / 3` [Babai1985] [BabaiMoran1988]. -/
@[expose]
def AMWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
      IsArthurMerlinVerifier enc p q V L}

/-- Unrelativized `AM` lies inside `AM` relative to every oracle. -/
theorem AM_subset_AMWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    AM enc ⊆ AMWithOracle A enc := fun _ ⟨p, q, V, hV, hL⟩ =>
  ⟨p, q, V, hV.computableInPolyTimeWithOracle A, hL⟩

/-- An oracle in `P` adds nothing to `AM`. -/
theorem AMWithOracle_eq_AM (hA : A ∈ P encBits) (enc : α ↪ List Bool) :
    AMWithOracle A enc = AM enc :=
  Set.Subset.antisymm
    (fun _ ⟨p, q, V, hV, hL⟩ => ⟨p, q, V, hV.computableInPolyTime hA, hL⟩)
    (AM_subset_AMWithOracle A enc)

/-- `AM` relative to the empty oracle is `AM`. -/
@[simp]
theorem AMWithOracle_empty (enc : α ↪ List Bool) :
    AMWithOracle ∅ enc = AM enc :=
  AMWithOracle_eq_AM empty_mem_P enc

/-- **`NP^A ⊆ AM^A`**: an `NP^A` verifier is an Arthur–Merlin verifier that flips zero coins. -/
theorem NPWithOracle_subset_AMWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    NPWithOracle A enc ⊆ AMWithOracle A enc := by
  rintro L ⟨q, V, hV, hL⟩
  refine ⟨0, q, V, hV, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨w, hwl, hVw⟩ := (hL a).mp ha
    have hg : ∀ r : Fin ((0 : Polynomial ℕ).eval (enc a).length) → Bool,
        ∃ y : Fin (q.eval (enc a).length) → Bool,
          V (a, List.ofFn r ++ List.ofFn y) = true := fun r => by
      refine ⟨BitString.ofList _ w, ?_⟩
      rw [List.eq_nil_of_length_eq_zero (by simp : (List.ofFn r).length = 0),
        List.nil_append, BitString.ofFn_ofList hwl, hVw]
    rw [filter_true_of_mem fun r _ => hg r]
    simp
  · have hg : ∀ r : Fin ((0 : Polynomial ℕ).eval (enc a).length) → Bool,
        ∀ y : Fin (q.eval (enc a).length) → Bool,
          V (a, List.ofFn r ++ List.ofFn y) = false := fun r y => by
      rw [List.eq_nil_of_length_eq_zero (by simp : (List.ofFn r).length = 0), List.nil_append]
      by_contra hVy
      exact ha ((hL a).mpr ⟨List.ofFn y, List.length_ofFn, Bool.eq_true_of_not_eq_false hVy⟩)
    rw [filter_true_of_mem fun r _ => hg r]
    simp

/-- **`BPP^A ⊆ AM^A`**: a bounded-error oracle decider is an Arthur–Merlin verifier reading an
empty Merlin reply. -/
theorem BPPWithOracle_subset_AMWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    BPPWithOracle A enc ⊆ AMWithOracle A enc := by
  rintro L ⟨p, V, hV, hL⟩
  have hnil (a : α) (y : Fin ((0 : Polynomial ℕ).eval (enc a).length) → Bool) :
      List.ofFn y = [] :=
    List.eq_nil_of_length_eq_zero (by simp)
  refine ⟨p, 0, V, hV, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have h1 := (hL a).1 ha
    dsimp only [BoundedErrorAt] at h1
    refine h1.trans (Nat.mul_le_mul_left 3 (card_le_card fun r hr => ?_))
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact ⟨fun _ => false, by simpa only [hnil, List.append_nil] using hr⟩
  · have h2 := (hL a).2 ha
    dsimp only [BoundedErrorAt] at h2
    refine h2.trans (Nat.mul_le_mul_left 3 (card_le_card fun r hr => ?_))
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    intro y
    simpa only [hnil, List.append_nil] using hr

/-! ### Fortnow–Sipser diagonalization (`coNP^A ⊄ AM^A`) -/

namespace FortnowSipser

/-- A candidate `AM` verifier on unary instances `1ⁿ`: finite-control oracle machine, clock
constants `c, d`, Arthur's random-bit polynomial `coinPoly`, and Merlin's reply polynomial
`replyPoly`. -/
private structure Candidate : Type where
  tapes : ℕ
  states : ℕ
  machine : MultiTapePTM tapes Bool (Fin states) Unit
  const : ℕ
  deg : ℕ
  coinPoly : Polynomial ℕ
  replyPoly : Polynomial ℕ

private theorem instCountableCandidate : Countable Candidate :=
  Function.Injective.countable
    (f := fun c : Candidate =>
      (⟨c.tapes, c.states, c.machine, c.const, c.deg, c.coinPoly, c.replyPoly⟩ :
        Σ k st : ℕ, MultiTapePTM k Bool (Fin st) Unit × ℕ × ℕ × Polynomial ℕ × Polynomial ℕ))
    fun a b h => by
      cases a; cases b
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [heq_eq_eq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl

attribute [local instance] instCountableCandidate

private def Candidate.clock (cand : Candidate) (n : ℕ) : ℕ :=
  cand.const * (2 * n + 1 + (cand.coinPoly.eval n + cand.replyPoly.eval n) + 1) ^ cand.deg

private def Candidate.acceptProg (cand : Candidate) (n : ℕ)
    (r : Fin (cand.coinPoly.eval n) → Bool) (y : Fin (cand.replyPoly.eval n) → Bool) :
    WordQueryComp Unit Bool :=
  (fun out => decide (out = [true])) <$>
    cand.machine.run (pure false) (fun op word => OracleComp.query (op, word))
      (cand.clock n)
      (encProd encBits encBits (List.replicate n true, List.ofFn r ++ List.ofFn y))

private theorem Candidate.length_queriesWith_le (cand : Candidate) (n : ℕ)
    (r : Fin (cand.coinPoly.eval n) → Bool) (y : Fin (cand.replyPoly.eval n) → Bool)
    (B : Set (List Bool)) :
    (OracleComp.queriesWith (languageOracle B) (cand.acceptProg n r y)).length ≤ cand.clock n := by
  simp only [acceptProg, MultiTapePTM.run, MultiTapePTM.runFrom, OracleComp.queriesWith_map]
  exact MultiTapeMachine.length_queriesWith_runConfigFrom_le cand.machine
    (fun choices => choices false) _ _ _

private theorem Candidate.eventually_four_mul_clock_lt (cand : Candidate) :
    ∀ᶠ n in Filter.atTop, 4 * cand.clock n < 2 ^ n :=
  PolynomiallyBounded.eventually_lt_two_pow (f := fun n => 4 * cand.clock n)
    (by unfold Candidate.clock; fun_prop)

/-- Double-counting lemma: if each witness `r ∈ Good` queries at most `K` words and `4 * K < 2 ^ n`,
some `n`-bit word `List.ofFn u₀` is queried by fewer than `(2 ^ R) / 4` members of `Good`. -/
private theorem exists_unpopular_word {R n K : ℕ} (Good : Finset (Fin R → Bool))
    (qList : (Fin R → Bool) → List (List Bool))
    (hq_len : ∀ r ∈ Good, (qList r).length ≤ K)
    (hK : 4 * K < 2 ^ n) :
    ∃ u₀ : Fin n → Bool,
      4 * (Good.filter (fun r => List.ofFn u₀ ∈ qList r)).card < 2 ^ R := by
  classical
  by_contra! hbad
  have hcard_r (r : Fin R → Bool) (hr : r ∈ Good) :
      (univ.filter (fun u : Fin n → Bool => List.ofFn u ∈ qList r)).card ≤ K := by
    have hsub : (univ.filter (fun u : Fin n → Bool => List.ofFn u ∈ qList r)).image List.ofFn ⊆
        (qList r).toFinset := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
      exact List.mem_toFinset.mpr (mem_filter.mp hu).2
    calc (univ.filter (fun u : Fin n → Bool => List.ofFn u ∈ qList r)).card
        = ((univ.filter (fun u : Fin n → Bool => List.ofFn u ∈ qList r)).image List.ofFn).card :=
          (card_image_of_injective _ List.ofFn_injective).symm
      _ ≤ (qList r).toFinset.card := card_le_card hsub
      _ ≤ (qList r).length := List.toFinset_card_le _
      _ ≤ K := hq_len r hr
  have hdouble :
      (∑ u : Fin n → Bool, (Good.filter (fun r => List.ofFn u ∈ qList r)).card) =
        ∑ r ∈ Good, (univ.filter (fun u : Fin n → Bool => List.ofFn u ∈ qList r)).card := by
    simp only [card_filter]
    exact sum_comm
  have hGood_le : Good.card ≤ 2 ^ R := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using card_le_univ Good
  have hupper :
      4 * (∑ u : Fin n → Bool, (Good.filter (fun r => List.ofFn u ∈ qList r)).card) ≤
        4 * K * 2 ^ R := by
    rw [hdouble]
    have hsum : ∑ r ∈ Good, (univ.filter (fun u : Fin n → Bool => List.ofFn u ∈ qList r)).card ≤
        Good.card * K := by
      calc ∑ r ∈ Good, (univ.filter (fun u : Fin n → Bool => List.ofFn u ∈ qList r)).card
          ≤ ∑ _r ∈ Good, K := sum_le_sum fun r hr => hcard_r r hr
        _ = Good.card * K := by simp
    calc 4 * ∑ r ∈ Good, (univ.filter (fun u : Fin n → Bool => List.ofFn u ∈ qList r)).card
        ≤ 4 * (Good.card * K) := Nat.mul_le_mul_left 4 hsum
      _ ≤ 4 * (2 ^ R * K) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right K hGood_le)
      _ = 4 * K * 2 ^ R := by ring
  have hlower :
      2 ^ n * 2 ^ R ≤
        4 * (∑ u : Fin n → Bool, (Good.filter (fun r => List.ofFn u ∈ qList r)).card) := by
    rw [mul_sum]
    calc 2 ^ n * 2 ^ R
        = ∑ _u : Fin n → Bool, 2 ^ R := by simp
      _ ≤ ∑ u : Fin n → Bool, 4 * (Good.filter (fun r => List.ofFn u ∈ qList r)).card :=
          sum_le_sum fun u _ => hbad u
  have hcontr : 2 ^ n * 2 ^ R ≤ 4 * K * 2 ^ R := hlower.trans hupper
  have hpos : 0 < 2 ^ R := Nat.two_pow_pos R
  have hle : 2 ^ n ≤ 4 * K := Nat.le_of_mul_le_mul_right hcontr hpos
  omega

open Classical in
/-- One stage defeats a candidate `AM` verifier claiming to decide `(unaryLengthLanguage B)ᶜ` on
`1ⁿ`. The oracle keeps from block `n` the words of length `n`. -/
private theorem stage (cand : Candidate) (b : ℕ → Set (List Bool)) (m : ℕ)
    (hb : ∀ k, m < k → b k = ∅) :
    ∃ (m' : ℕ) (b' : ℕ → Set (List Bool)), (∀ k, m' < k → b' k = ∅) ∧
      (∀ k ≤ m, b' k = b k) ∧
      ∀ c : ℕ → Set (List Bool), (∀ k ≤ m', c k = b' k) → ∃ n,
        ¬(((¬∃ v ∈ {v : List Bool | v ∈ c v.length}, v.length = n) →
            2 * 2 ^ cand.coinPoly.eval n ≤
              3 * (univ.filter fun r : Fin (cand.coinPoly.eval n) → Bool =>
                ∃ y : Fin (cand.replyPoly.eval n) → Bool,
                  OracleComp.interpret (m := Id) (languageOracle {v | v ∈ c v.length})
                    (cand.acceptProg n r y) = true).card) ∧
          ((∃ v ∈ {v : List Bool | v ∈ c v.length}, v.length = n) →
            2 * 2 ^ cand.coinPoly.eval n ≤
              3 * (univ.filter fun r : Fin (cand.coinPoly.eval n) → Bool =>
                ∀ y : Fin (cand.replyPoly.eval n) → Bool,
                  OracleComp.interpret (m := Id) (languageOracle {v | v ∈ c v.length})
                    (cand.acceptProg n r y) = false).card)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp cand.eventually_four_mul_clock_lt
  set n := max N (m + 1)
  have hmn : m < n := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
  have hclock : 4 * cand.clock n < 2 ^ n := hN n (le_max_left _ _)
  let S : Set (List Bool) := {v | v ∈ b v.length}
  let R := cand.coinPoly.eval n
  let Q := cand.replyPoly.eval n
  let Good : Finset (Fin R → Bool) := univ.filter fun r : Fin R → Bool =>
    ∃ y : Fin Q → Bool,
      OracleComp.interpret (m := Id) (languageOracle S) (cand.acceptProg n r y) = true
  by_cases hgood : 2 * 2 ^ R ≤ 3 * Good.card
  · let wit (r : Fin R → Bool) : Fin Q → Bool :=
      if hr : r ∈ Good then (mem_filter.mp hr).2.choose else fun _ => false
    have hwit (r : Fin R → Bool) (hr : r ∈ Good) :
        OracleComp.interpret (m := Id) (languageOracle S) (cand.acceptProg n r (wit r)) = true := by
      simpa only [wit, hr, ↓reduceDIte] using (mem_filter.mp hr).2.choose_spec
    let qList (r : Fin R → Bool) : List (List Bool) :=
      (OracleComp.queriesWith (languageOracle S) (cand.acceptProg n r (wit r))).map Prod.snd
    obtain ⟨u₀, hu₀⟩ := exists_unpopular_word Good qList
      (fun r _ => by simpa only [qList, List.length_map] using cand.length_queriesWith_le n r _ S)
      hclock
    set w₀ := List.ofFn u₀
    set m' := n + ∑ r : Fin R → Bool, ((qList r).map List.length).sum
    refine ⟨m', Function.update b n {w₀}, fun k hk => ?_,
      fun k hk => Function.update_of_ne (by omega) _ _, fun c hc => ⟨n, fun ⟨_, hsound⟩ => ?_⟩⟩
    · rw [Function.update_of_ne (by omega), hb k (by omega)]
    let B : Set (List Bool) := {v | v ∈ c v.length}
    have hw₀ : w₀ ∈ B := by
      change w₀ ∈ c w₀.length
      rw [show w₀.length = n from List.length_ofFn, hc n (by omega), Function.update_self]
      rfl
    have hrej := hsound ⟨w₀, hw₀, List.length_ofFn⟩
    let Surv := Good.filter (fun r => w₀ ∉ qList r)
    let RejB := univ.filter fun r : Fin R → Bool =>
      ∀ y : Fin Q → Bool,
        OracleComp.interpret (m := Id) (languageOracle B) (cand.acceptProg n r y) = false
    have hdisj : Disjoint Surv RejB := disjoint_left.mpr fun r hrS hrR => by
      obtain ⟨hrG, hnotq⟩ := mem_filter.mp hrS
      have hagree : ∀ q ∈ OracleComp.queriesWith (languageOracle S)
          (cand.acceptProg n r (wit r)), q.2 ∈ B ↔ q.2 ∈ S := fun q hq => by
        have hqr : q.2 ∈ qList r := List.mem_map_of_mem hq
        have hqlen : q.2.length ≤ ∑ r' : Fin R → Bool, ((qList r').map List.length).sum :=
          (List.le_sum_of_mem (List.mem_map_of_mem hqr)).trans
            (single_le_sum (f := fun r' => ((qList r').map List.length).sum)
              (fun _ _ => Nat.zero_le _) (mem_univ r))
        change q.2 ∈ c q.2.length ↔ q.2 ∈ b q.2.length
        rw [hc _ (by omega)]
        rcases eq_or_ne q.2.length n with hl | hl
        · have hne : q.2 ≠ w₀ := fun h => hnotq (h ▸ hqr)
          rw [hl, Function.update_self, hb n (by omega)]
          simp [hne]
        · rw [Function.update_of_ne hl]
      have haccB := (interpret_languageOracle_congr (cand.acceptProg n r (wit r)) hagree).1.trans
        (hwit r hrG)
      exact Bool.noConfusion (haccB.symm.trans ((mem_filter.mp hrR).2 (wit r)))
    have hunion : Surv.card + RejB.card ≤ 2 ^ R := by
      rw [← card_union_of_disjoint hdisj]
      simpa using card_le_univ (Surv ∪ RejB)
    have hpart := card_filter_add_card_filter_not (s := Good) (p := fun r => w₀ ∈ qList r)
    change (Good.filter (fun r => w₀ ∈ qList r)).card + Surv.card = Good.card at hpart
    change 4 * (Good.filter (fun r => w₀ ∈ qList r)).card < 2 ^ R at hu₀
    change 2 * 2 ^ R ≤ 3 * RejB.card at hrej
    omega
  · let qSum (r : Fin R → Bool) (y : Fin Q → Bool) : ℕ :=
      (((OracleComp.queriesWith (languageOracle S) (cand.acceptProg n r y)).map
        Prod.snd).map List.length).sum
    set m' := n + ∑ r : Fin R → Bool, ∑ y : Fin Q → Bool, qSum r y
    refine ⟨m', b, fun k hk => hb k (by omega), fun _ _ => rfl,
      fun c hc => ⟨n, fun ⟨hcomp, _⟩ => ?_⟩⟩
    set B : Set (List Bool) := {v | v ∈ c v.length}
    have hno : ¬∃ v ∈ B, v.length = n := by
      rintro ⟨v, hvB, hvn⟩
      change v ∈ c v.length at hvB
      rw [hvn, hc n (by omega), hb n (by omega)] at hvB
      exact hvB
    have hacc := hcomp hno
    have hsame (r : Fin R → Bool) (y : Fin Q → Bool) :
        OracleComp.interpret (m := Id) (languageOracle B) (cand.acceptProg n r y) =
          OracleComp.interpret (m := Id) (languageOracle S) (cand.acceptProg n r y) :=
      (interpret_languageOracle_congr (cand.acceptProg n r y) fun q hq => by
        have hqlen : q.2.length ≤ ∑ r' : Fin R → Bool, ∑ y' : Fin Q → Bool, qSum r' y' :=
          (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hq))).trans <|
            (single_le_sum (f := fun y' => qSum r y') (fun _ _ => Nat.zero_le _) (mem_univ y)).trans
              (single_le_sum (f := fun r' => ∑ y' : Fin Q → Bool, qSum r' y')
                (fun _ _ => Nat.zero_le _) (mem_univ r))
        change q.2 ∈ c q.2.length ↔ q.2 ∈ b q.2.length
        rw [hc _ (by omega)]).1
    simp_rw [hsame] at hacc
    exact hgood hacc

open Classical in
/-- Diagonalize across all candidate `AM` verifiers at once. -/
private theorem exists_oracle :
    ∃ A : Set (List Bool), ∀ cand : Candidate, ∃ n,
      ¬(((¬∃ v ∈ A, v.length = n) →
          2 * 2 ^ cand.coinPoly.eval n ≤
            3 * (univ.filter fun r : Fin (cand.coinPoly.eval n) → Bool =>
              ∃ y : Fin (cand.replyPoly.eval n) → Bool,
                OracleComp.interpret (m := Id) (languageOracle A)
                  (cand.acceptProg n r y) = true).card) ∧
        ((∃ v ∈ A, v.length = n) →
          2 * 2 ^ cand.coinPoly.eval n ≤
            3 * (univ.filter fun r : Fin (cand.coinPoly.eval n) → Bool =>
              ∀ y : Fin (cand.replyPoly.eval n) → Bool,
                OracleComp.interpret (m := Id) (languageOracle A)
                  (cand.acceptProg n r y) = false).card)) := by
  obtain ⟨b, hb⟩ :=
    exists_forall_of_blocks (Block := fun _ => Set (List Bool)) (fun _ => ∅) _ stage
  exact ⟨{v | v ∈ b v.length}, hb⟩

end FortnowSipser

open Classical FortnowSipser in
/-- **Fortnow–Sipser lower bound** [FortnowSipser1988]: for some oracle
language `A`, `(unaryLengthLanguage A)ᶜ` does not belong to `AM` relative to `A`. -/
theorem exists_compl_unaryLengthLanguage_notMem_AMWithOracle :
    ∃ A : Set (List Bool), (unaryLengthLanguage A)ᶜ ∉ AMWithOracle A encBits := by
  obtain ⟨A, hA⟩ := FortnowSipser.exists_oracle
  refine ⟨A, fun ⟨p, q, V, ⟨program, hcert, hprogram⟩, hV⟩ => ?_⟩
  obtain ⟨k, st, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  obtain ⟨n, hn⟩ := hA ⟨k, st, machine, c, d, p, q⟩
  apply hn
  have hspec := hV (List.replicate n true)
  have hrep_len : (encBits (List.replicate n true)).length = n := List.length_replicate
  rw [hrep_len, Set.mem_compl_iff, not_not, replicate_mem_unaryLengthLanguage] at hspec
  have hprog_eq (r : Fin (p.eval n) → Bool) (y : Fin (q.eval n) → Bool) :
      OracleComp.interpret (m := Id) (languageOracle A)
        (Candidate.acceptProg ⟨k, st, machine, c, d, p, q⟩ n r y) =
        V (List.replicate n true, List.ofFn r ++ List.ofFn y) := by
    have hout := hrun (List.replicate n true, List.ofFn r ++ List.ofFn y) (languageOracle A)
    have hlen : (encProd encBits encBits
        (List.replicate n true, List.ofFn r ++ List.ofFn y)).length =
        2 * n + 1 + (p.eval n + q.eval n) := by
      simp only [length_encProd, encBits, Function.Embedding.refl_apply, List.length_replicate,
        List.length_append, List.length_ofFn]
    rw [hlen, hprogram (List.replicate n true, List.ofFn r ++ List.ofFn y)] at hout
    simp only [Candidate.acceptProg, Candidate.clock, OracleComp.interpret_map, hout]
    change decide (encBool (V (List.replicate n true, List.ofFn r ++ List.ofFn y)) = [true]) = _
    cases V (List.replicate n true, List.ofFn r ++ List.ofFn y) <;> rfl
  simp_rw [hprog_eq]
  exact hspec

/-- **Fortnow–Sipser** [FortnowSipser1988]: relative to some oracle language
`A`, `coNP` is not contained in `AM`. -/
theorem exists_coNPWithOracle_not_subset_AMWithOracle :
    ∃ A : Set (List Bool), ¬coNPWithOracle A encBits ⊆ AMWithOracle A encBits := by
  obtain ⟨A, hA⟩ := exists_compl_unaryLengthLanguage_notMem_AMWithOracle
  refine ⟨A, fun hsub => hA (hsub ?_)⟩
  rw [compl_mem_coNPWithOracle]
  exact unaryLengthLanguage_mem_NPWithOracle A

end Cslib.Complexity
