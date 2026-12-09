/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

/-!
# ω-Automata Acceptance Hierarchy, Landweber Separation, Closure, and Lasso Decision

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
foundations of finite automata on infinite words `ℕ → α`:

1. **Acceptance Hierarchy & Separations:** `BuchiAutomaton`, `DetBuchiAutomaton`,
   `GenBuchiAutomaton` (with computable `DecidablePred` forwarding on `toBuchi`),
   `CoBuchiAutomaton`, `MullerAutomaton`, `ParityAutomaton`, `RabinAutomaton`, and
   `StreettAutomaton`; nondeterministic equivalence across all classes; Landweber's (1969)
   strict separation `DetBuchi ⊊ Buchi` (even over infinite state types) and dual strict
   separation `CoBuchi ⊊ Buchi`.
2. **Closure, Bounded Lasso Emptiness & Computable Decision:** Disjoint-sum union,
   ω-concatenation `L · (K \ {[]})^ω`, Choueka's (1974) `2 * |Q₁| * |Q₂|` binary intersection,
   sharp bounded lasso nonemptiness (`|u| ≤ |Q|`, `1 ≤ |v| ≤ max |Q| 1`), and computable Boolean
   nonemptiness decision `BuchiAutomaton.decideNonempty`.

Infinite words are represented directly as `ℕ → α` rather than importing upstream
`Cslib/Computability/Languages/OmegaLanguage.lean`, which pulls in `Real` via `MetricSpace.PiNat`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Automata.Omega

open Finset

/-! ### Part 1: Infinite words, infinity sets, lassos, and ω-concatenation -/

/-- An infinite ω-word over alphabet `α`. -/
abbrev OmegaWord (α : Type*) : Type _ := ℕ → α

/-- An ω-language (set of infinite words) over alphabet `α`. -/
abbrev OmegaLang (α : Type*) : Type _ := Set (OmegaWord α)

/-- A sequence `r : ℕ → Q` visits `F` infinitely often. -/
@[expose] def VisitsInf {Q : Type*} (r : ℕ → Q) (F : Set Q) : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, r k ∈ F

/-- Set of states occurring infinitely often along `r : ℕ → Q`. -/
@[expose] def infSet {Q : Type*} (r : ℕ → Q) : Set Q :=
  {q | ∀ N : ℕ, ∃ k ≥ N, r k = q}

/-- Prepend a finite prefix `u : List α` onto an infinite word `w`. -/
@[expose] def prependWord {α : Type*} (u : List α) (w : OmegaWord α) : OmegaWord α :=
  fun i => if h : i < u.length then u[i] else w (i - u.length)

/-- Infinite periodic repetition `v^ω` of a nonempty finite word `v`. -/
@[expose] def cycleWord {α : Type*} (v : List α) (hv : v ≠ []) : OmegaWord α :=
  fun i => v[i % v.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hv))

/-- Ultimately periodic lasso word `u ++ v^ω` for a finite stem `u` and nonempty loop `v`. -/
@[expose] def lassoWord {α : Type*} (u v : List α) (hv : v ≠ []) : OmegaWord α :=
  prependWord u (cycleWord v hv)

/-- ω-concatenation `L · K^ω`: words factored into a prefix in `L` followed by infinitely many
nonempty factors in `K`. -/
@[expose] def omegaConcat {α : Type*} (L K : Set (List α)) : OmegaLang α :=
  {w | ∃ (u : List α) (vs : ℕ → List α) (cut : ℕ → ℕ),
    u ∈ L ∧ (∀ m, vs m ∈ K ∧ vs m ≠ []) ∧
    cut 0 = u.length ∧ (∀ m, cut (m + 1) = cut m + (vs m).length) ∧
    (∀ (i : ℕ) (hi : i < u.length), w i = u[i]) ∧
    ∀ (m j : ℕ) (hj : j < (vs m).length), w (cut m + j) = (vs m)[j]}

/-- Over a finite state space, a sequence visits `F` infinitely often iff `infSet r ∩ F` is
nonempty. -/
theorem visitsInf_iff_infSet_inter {Q : Type*} [Finite Q] (r : ℕ → Q) (F : Set Q) :
    VisitsInf r F ↔ (infSet r ∩ F).Nonempty := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  constructor
  · intro hvis
    by_contra hne
    have hnot : ∀ q ∈ F, q ∉ infSet r := fun q hq hinf => hne ⟨q, hinf, hq⟩
    have hbound : ∀ q : Q, ∃ M : ℕ, q ∉ infSet r → ∀ k ≥ M, r k ≠ q := by
      intro q
      by_cases hq : q ∈ infSet r
      · exact ⟨0, fun h => (h hq).elim⟩
      · simp only [infSet, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hq
        obtain ⟨M, hM⟩ := hq
        exact ⟨M, fun _ => hM⟩
    choose M hM using hbound
    let N₀ : ℕ := univ.sup M
    obtain ⟨k, hk, hFk⟩ := hvis N₀
    have hkM : M (r k) ≤ k := le_trans (Finset.le_sup (mem_univ (r k))) hk
    exact hM (r k) (hnot (r k) hFk) k hkM rfl
  · rintro ⟨q, hinf, hqF⟩ N
    obtain ⟨k, hk, hreq⟩ := hinf N
    exact ⟨k, hk, hreq ▸ hqF⟩

/-- Eventually every position of a run over a finite type belongs to `infSet r`. -/
theorem eventually_mem_infSet {Q : Type*} [Finite Q] (r : ℕ → Q) :
    ∃ N : ℕ, ∀ k ≥ N, r k ∈ infSet r := by
  have hnot : ¬ VisitsInf r (infSet r)ᶜ := by
    rw [visitsInf_iff_infSet_inter]
    rintro ⟨q, hq, hnq⟩
    exact hnq hq
  simp only [VisitsInf, Set.mem_compl_iff, not_forall, not_exists, not_and, not_not] at hnot
  exact hnot

/-! ### Part 2: ω-automaton models and Landweber / co-Büchi separations -/

/-- Nondeterministic finite-word automaton (used for `L · K^ω` closure). -/
structure FinWordNFA (Q α : Type*) where
  /-- Initial states. -/
  init : Set Q
  /-- Nondeterministic transition relation. -/
  step : Q → α → Set Q
  /-- Accepting states. -/
  accept : Set Q

/-- Multi-step transition relation of a nondeterministic transition system on a finite word. -/
@[expose] def StepWord {Q α : Type*} (step : Q → α → Set Q) : Q → List α → Q → Prop
  | q, [], q' => q = q'
  | q, a :: u, q' => ∃ q₁ ∈ step q a, StepWord step q₁ u q'

/-- Finite-word language accepted by `M : FinWordNFA Q α`. -/
@[expose] def FinWordNFA.finLang {Q α : Type*} (M : FinWordNFA Q α) : Set (List α) :=
  {u | ∃ q₀ ∈ M.init, ∃ qf ∈ M.accept, StepWord M.step q₀ u qf}

/-- Nondeterministic Büchi automaton (NBA) over state type `Q` and alphabet `α`. -/
structure BuchiAutomaton (Q α : Type*) where
  /-- Initial states. -/
  init : Set Q
  /-- Transition relation `q -a-> q'`. -/
  step : Q → α → Set Q
  /-- Büchi accepting state set (visited infinitely often). -/
  accept : Set Q

/-- `r` is a valid infinite run of `A` on `w`. -/
@[expose] def BuchiAutomaton.IsRun {Q α : Type*} (A : BuchiAutomaton Q α)
    (w : OmegaWord α) (r : ℕ → Q) : Prop :=
  r 0 ∈ A.init ∧ ∀ k : ℕ, r (k + 1) ∈ A.step (r k) (w k)

/-- ω-language accepted by a nondeterministic Büchi automaton. -/
@[expose] def BuchiAutomaton.omegaLang {Q α : Type*} (A : BuchiAutomaton Q α) : OmegaLang α :=
  {w | ∃ r : ℕ → Q, A.IsRun w r ∧ VisitsInf r A.accept}

/-- Reindex the state space of an NBA along an equivalence `e : Q ≃ Q'`. -/
@[expose] def BuchiAutomaton.reindex {Q Q' α : Type*} (e : Q ≃ Q')
    (A : BuchiAutomaton Q α) : BuchiAutomaton Q' α where
  init := {q' | e.symm q' ∈ A.init}
  step q' a := {r' | e.symm r' ∈ A.step (e.symm q') a}
  accept := {q' | e.symm q' ∈ A.accept}

/-- Reindexing states preserves `omegaLang`. -/
@[simp] theorem BuchiAutomaton.reindex_omegaLang {Q Q' α : Type*} (e : Q ≃ Q')
    (A : BuchiAutomaton Q α) : (A.reindex e).omegaLang = A.omegaLang := by
  ext w
  constructor
  · rintro ⟨r, ⟨h0, hstep⟩, hinf⟩
    refine ⟨e.symm ∘ r, ⟨h0, hstep⟩, fun N => ?_⟩
    obtain ⟨k, hk, hacc⟩ := hinf N
    exact ⟨k, hk, hacc⟩
  · rintro ⟨r, ⟨h0, hstep⟩, hinf⟩
    refine ⟨e ∘ r, ⟨?_, fun k => ?_⟩, fun N => ?_⟩
    · simp only [reindex, Set.mem_ofPred_eq, Function.comp_apply, Equiv.symm_apply_apply]
      exact h0
    · simp only [reindex, Set.mem_ofPred_eq, Function.comp_apply, Equiv.symm_apply_apply]
      exact hstep k
    · obtain ⟨k, hk, hacc⟩ := hinf N
      refine ⟨k, hk, ?_⟩
      simp only [reindex, Set.mem_ofPred_eq, Function.comp_apply, Equiv.symm_apply_apply]
      exact hacc

/-- An ω-language is ω-regular if it is accepted by a finite-state `BuchiAutomaton`. -/
@[expose] def IsOmegaRegular {α : Type*} (L : OmegaLang α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : BuchiAutomaton Q α), A.omegaLang = L

/-- Deterministic Büchi automaton (DBA). -/
structure DetBuchiAutomaton (Q α : Type*) where
  /-- Unique initial state. -/
  init : Q
  /-- Deterministic transition function. -/
  step : Q → α → Q
  /-- Büchi accepting state set. -/
  accept : Set Q

/-- Unique infinite run of a DBA `D` on `w`. -/
@[expose] def DetBuchiAutomaton.run {Q α : Type*} (D : DetBuchiAutomaton Q α)
    (w : OmegaWord α) : ℕ → Q
  | 0 => D.init
  | k + 1 => D.step (D.run w k) (w k)

/-- ω-language accepted by a DBA. -/
@[expose] def DetBuchiAutomaton.omegaLang {Q α : Type*} (D : DetBuchiAutomaton Q α) :
    OmegaLang α :=
  {w | VisitsInf (D.run w) D.accept}

/-- View a DBA as an equivalent NBA on the same state type. -/
@[expose] def DetBuchiAutomaton.toBuchi {Q α : Type*} (D : DetBuchiAutomaton Q α) :
    BuchiAutomaton Q α where
  init := {q | q = D.init}
  step q a := {q' | q' = D.step q a}
  accept := D.accept

/-- `D.toBuchi` accepts the exact ω-language of `D`. -/
@[simp] theorem DetBuchiAutomaton.toBuchi_omegaLang {Q α : Type*} (D : DetBuchiAutomaton Q α) :
    D.toBuchi.omegaLang = D.omegaLang := by
  ext w
  constructor
  · rintro ⟨r, ⟨h0, hstep⟩, hinf⟩
    have hr : r = D.run w := by
      funext k
      induction k with
      | zero => exact h0
      | succ k ih =>
        calc
          r (k + 1) = D.step (r k) (w k) := hstep k
          _ = D.step (D.run w k) (w k) := by rw [ih]
    rw [hr] at hinf
    exact hinf
  · intro hinf
    exact ⟨D.run w, ⟨rfl, fun _ => rfl⟩, hinf⟩

/-- Nondeterministic generalized Büchi automaton (NGBA) with acceptance family `ι → Set Q`. -/
structure GenBuchiAutomaton (Q ι α : Type*) where
  /-- Initial states. -/
  init : Set Q
  /-- Transition relation. -/
  step : Q → α → Set Q
  /-- Indexed family of Büchi acceptance sets, each visited infinitely often. -/
  accept : ι → Set Q

/-- ω-language accepted by an NGBA. -/
@[expose] def GenBuchiAutomaton.omegaLang {Q ι α : Type*} (G : GenBuchiAutomaton Q ι α) :
    OmegaLang α :=
  {w | ∃ r : ℕ → Q, r 0 ∈ G.init ∧ (∀ k, r (k + 1) ∈ G.step (r k) (w k)) ∧
    ∀ i : ι, VisitsInf r (G.accept i)}

/-- Counting compilation of a `k`-condition NGBA into an equivalent NBA on `Q × Fin (k + 1)`
(uniform across `k = 0` and `k ≥ 1`, without `Classical`). -/
@[expose] def GenBuchiAutomaton.toBuchi {Q α : Type*} {k : ℕ}
    (G : GenBuchiAutomaton Q (Fin k) α) : BuchiAutomaton (Q × Fin (k + 1)) α where
  init := {s | s.1 ∈ G.init ∧ s.2.val = 0}
  step s a := {s' | s'.1 ∈ G.step s.1 a ∧
    if h : s.2.val < k then
      (s.1 ∈ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val + 1) ∨
      (s.1 ∉ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val)
    else s'.2.val = 0}
  accept := {s | s.2.val = k}

instance GenBuchiAutomaton.instDecidableInitToBuchi {Q α : Type*} {k : ℕ}
    (G : GenBuchiAutomaton Q (Fin k) α) [DecidablePred (· ∈ G.init)] :
    DecidablePred (· ∈ G.toBuchi.init) := fun s =>
  decidable_of_iff (s.1 ∈ G.init ∧ s.2.val = 0) (by simp only [toBuchi, Set.mem_ofPred_eq])

instance GenBuchiAutomaton.instDecidableAcceptToBuchi {Q α : Type*} {k : ℕ}
    (G : GenBuchiAutomaton Q (Fin k) α) :
    DecidablePred (· ∈ G.toBuchi.accept) := fun s =>
  decidable_of_iff (s.2.val = k) (by simp only [toBuchi, Set.mem_ofPred_eq])

instance GenBuchiAutomaton.instDecidableStepToBuchi {Q α : Type*} {k : ℕ}
    (G : GenBuchiAutomaton Q (Fin k) α) [∀ q a, DecidablePred (· ∈ G.step q a)]
    [∀ i, DecidablePred (· ∈ G.accept i)] (s : Q × Fin (k + 1)) (a : α) :
    DecidablePred (· ∈ G.toBuchi.step s a) := fun s' =>
  decidable_of_iff (s'.1 ∈ G.step s.1 a ∧
    if h : s.2.val < k then
      (s.1 ∈ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val + 1) ∨
      (s.1 ∉ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val)
    else s'.2.val = 0) (by simp only [toBuchi, Set.mem_ofPred_eq])

private theorem exists_counter_hit {c : ℕ → ℕ} {a b target : ℕ}
    (hab : a ≤ b) (hca : c a ≤ target) (hcb : target < c b)
    (hstep : ∀ t, a ≤ t → t < b → c t ≤ target → c (t + 1) ≤ c t + 1) :
    ∃ t, a ≤ t ∧ t < b ∧ c t = target ∧ c (t + 1) = target + 1 := by
  induction d : b - a generalizing a with
  | zero =>
    have heq : b = a := by omega
    subst heq
    omega
  | succ d ih =>
    by_cases h1 : c (a + 1) ≤ target
    · obtain ⟨t, hat, htb, hct, hct1⟩ := ih (by omega) h1 (fun t h1' h2' => hstep t (by omega) h2')
        (by omega)
      exact ⟨t, by omega, htb, hct, hct1⟩
    · have hle : c (a + 1) ≤ c a + 1 := hstep a le_rfl (by omega) hca
      exact ⟨a, le_rfl, by omega, by omega, by omega⟩

/-- Exact equivalence of `GenBuchiAutomaton.toBuchi` for every `k : ℕ`. -/
@[simp] theorem GenBuchiAutomaton.toBuchi_omegaLang {Q α : Type*} {k : ℕ}
    (G : GenBuchiAutomaton Q (Fin k) α) : G.toBuchi.omegaLang = G.omegaLang := by
  classical
  ext w
  constructor
  · rintro ⟨R, ⟨h0, hstep⟩, hinf⟩
    simp only [VisitsInf, toBuchi, Set.mem_ofPred_eq] at h0 hstep hinf
    refine ⟨fun n => (R n).1, h0.1, fun n => (hstep n).1, fun i N => ?_⟩
    obtain ⟨m₁, hm₁, hcm₁⟩ := hinf N
    have hcm₁_next : (R (m₁ + 1)).2.val = 0 := by
      have hs := (hstep m₁).2
      have hnot : ¬ (R m₁).2.val < k := by omega
      simp only [hnot, ↓reduceDIte] at hs
      exact hs
    obtain ⟨m₂, hm₂, hcm₂⟩ := hinf (m₁ + 1)
    have hstep_le : ∀ t, m₁ + 1 ≤ t → t < m₂ → (R t).2.val ≤ i.val →
        (R (t + 1)).2.val ≤ (R t).2.val + 1 := by
      intro t _ _ hle
      have hlt : (R t).2.val < k := lt_of_le_of_lt hle i.isLt
      have hs := (hstep t).2
      simp only [hlt, ↓reduceDIte] at hs
      rcases hs with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
    obtain ⟨t, ht1, _, hct, hct1⟩ := exists_counter_hit (c := fun n => (R n).2.val)
      (a := m₁ + 1) (b := m₂) (target := i.val) hm₂ (by omega) (by omega) hstep_le
    have hlt : (R t).2.val < k := by omega
    have hs := (hstep t).2
    simp only [hlt, ↓reduceDIte] at hs
    rcases hs with ⟨hacc, _⟩ | ⟨_, heq⟩
    · refine ⟨t, by omega, ?_⟩
      have hfin : (⟨(R t).2.val, hlt⟩ : Fin k) = i := Fin.ext hct
      rwa [hfin] at hacc
    · omega
  · rintro ⟨r, h0, hstep, hinf⟩
    let nextC : ℕ → Fin (k + 1) → Fin (k + 1) := fun n c =>
      if h : c.val < k then
        if r n ∈ G.accept ⟨c.val, h⟩ then ⟨c.val + 1, Nat.succ_lt_succ h⟩ else c
      else ⟨0, Nat.zero_lt_succ k⟩
    let c : ℕ → Fin (k + 1) := Nat.rec ⟨0, Nat.zero_lt_succ k⟩ nextC
    have hc_step : ∀ n, c (n + 1) = nextC n (c n) := fun _ => rfl
    refine ⟨fun n => (r n, c n), ⟨⟨h0, rfl⟩, fun n => ?_⟩, fun N => ?_⟩
    · refine ⟨hstep n, ?_⟩
      dsimp only
      rw [hc_step n]
      dsimp only [nextC]
      split_ifs with hlt hacc
      · exact Or.inl ⟨hacc, rfl⟩
      · exact Or.inr ⟨hacc, rfl⟩
      · rfl
    · have hreach : ∀ j : ℕ, j ≤ k → ∀ n : ℕ, (c n).val = k - j →
          ∃ m ≥ n, (c m).val = k := by
        intro j
        induction j with
        | zero =>
          intro _ n hn
          exact ⟨n, le_rfl, by omega⟩
        | succ j ih =>
          intro hjk n hn
          have hlt : (c n).val < k := by omega
          obtain ⟨t, htn, hacc⟩ := hinf ⟨(c n).val, hlt⟩ n
          have hwalk : ∀ d : ℕ, (c (n + d)).val = (c n).val ∨
              ∃ m ≥ n, (c m).val = (c n).val + 1 := by
            intro d
            induction d with
            | zero => exact Or.inl rfl
            | succ d ihd =>
              rcases ihd with heq | hex
              · have hlt' : (c (n + d)).val < k := by omega
                by_cases ha : r (n + d) ∈ G.accept ⟨(c (n + d)).val, hlt'⟩
                · right
                  refine ⟨n + d + 1, by omega, ?_⟩
                  rw [hc_step (n + d)]
                  simp only [nextC, hlt', ha, ↓reduceDIte, ↓reduceIte]
                  omega
                · left
                  rw [← Nat.add_assoc, hc_step (n + d)]
                  simp only [nextC, hlt', ha, ↓reduceDIte, ↓reduceIte]
                  exact heq
              · exact Or.inr hex
          have hinc : ∃ m ≥ n, (c m).val = (c n).val + 1 := by
            rcases hwalk (t - n) with heq | hex
            · have htn' : n + (t - n) = t := by omega
              rw [htn'] at heq
              refine ⟨t + 1, by omega, ?_⟩
              have hlt' : (c t).val < k := by omega
              have ha : r t ∈ G.accept ⟨(c t).val, hlt'⟩ := by
                have hfin : (⟨(c t).val, hlt'⟩ : Fin k) = ⟨(c n).val, hlt⟩ := Fin.ext heq
                rwa [hfin]
              rw [hc_step t]
              simp only [nextC, hlt', ha, ↓reduceDIte, ↓reduceIte]
              omega
            · exact hex
          obtain ⟨m, hmn, hcm⟩ := hinc
          obtain ⟨m', hm'm, hcm'⟩ := ih (by omega) m (by omega)
          exact ⟨m', le_trans hmn hm'm, hcm'⟩
      have hle : k - (c N).val ≤ k := Nat.sub_le k (c N).val
      have hlt : (c N).val ≤ k := Nat.lt_succ_iff.mp (c N).isLt
      exact hreach (k - (c N).val) hle N (by omega)

/-- Nondeterministic co-Büchi automaton: accepts iff some run eventually stays in `safe`. -/
structure CoBuchiAutomaton (Q α : Type*) where
  /-- Initial states. -/
  init : Set Q
  /-- Transition relation. -/
  step : Q → α → Set Q
  /-- Safe state set within which an accepting run must eventually remain. -/
  safe : Set Q

/-- ω-language accepted by a co-Büchi automaton. -/
@[expose] def CoBuchiAutomaton.omegaLang {Q α : Type*} (C : CoBuchiAutomaton Q α) :
    OmegaLang α :=
  {w | ∃ r : ℕ → Q, r 0 ∈ C.init ∧ (∀ k, r (k + 1) ∈ C.step (r k) (w k)) ∧
    ∃ N : ℕ, ∀ k ≥ N, r k ∈ C.safe}

/-- Compile a co-Büchi automaton on `Q` to an equivalent NBA on `Q × Bool` (`2 * |Q|` states). -/
@[expose] def CoBuchiAutomaton.toBuchi {Q α : Type*} (C : CoBuchiAutomaton Q α) :
    BuchiAutomaton (Q × Bool) α where
  init := {s | s.1 ∈ C.init ∧ (s.2 = false ∨ s.1 ∈ C.safe)}
  step s a := {s' | s'.1 ∈ C.step s.1 a ∧
    (if s.2 = false then s'.2 = false ∨ s'.1 ∈ C.safe else s'.2 = true ∧ s'.1 ∈ C.safe)}
  accept := {s | s.2 = true ∧ s.1 ∈ C.safe}

/-- `C.toBuchi` accepts the exact ω-language of `C`. -/
@[simp] theorem CoBuchiAutomaton.toBuchi_omegaLang {Q α : Type*} (C : CoBuchiAutomaton Q α) :
    C.toBuchi.omegaLang = C.omegaLang := by
  ext w
  constructor
  · rintro ⟨R, ⟨h0, hstep⟩, hinf⟩
    simp only [toBuchi, Set.mem_ofPred_eq] at h0 hstep hinf
    obtain ⟨N, _, hNtrue, hNsafe⟩ := hinf 0
    have hstay : ∀ d : ℕ, (R (N + d)).2 = true ∧ (R (N + d)).1 ∈ C.safe := by
      intro d
      induction d with
      | zero => exact ⟨hNtrue, hNsafe⟩
      | succ d ih =>
        have hs := (hstep (N + d)).2
        simp only [ih.1, Bool.true_eq_false, ↓reduceIte] at hs
        exact hs
    refine ⟨fun n => (R n).1, h0.1, fun n => (hstep n).1, N, fun k hk => ?_⟩
    have h := (hstay (k - N)).2
    have hk' : N + (k - N) = k := by omega
    rwa [hk'] at h
  · rintro ⟨r, h0, hstep, N, hsafe⟩
    refine ⟨fun n => (r n, decide (N ≤ n)), ⟨⟨h0, ?_⟩, fun n => ?_⟩, fun M => ?_⟩
    · by_cases hN : N ≤ 0
      · exact Or.inr (hsafe 0 hN)
      · exact Or.inl (decide_eq_false hN)
    · refine ⟨hstep n, ?_⟩
      by_cases hn : N ≤ n
      · have htrue : decide (N ≤ n) = true := decide_eq_true hn
        have htrue' : decide (N ≤ n + 1) = true := decide_eq_true (by omega)
        simp only [htrue, Bool.true_eq_false, ↓reduceIte, htrue', true_and]
        exact hsafe (n + 1) (by omega)
      · have hfalse : decide (N ≤ n) = false := decide_eq_false hn
        simp only [hfalse, ↓reduceIte]
        by_cases hn1 : N ≤ n + 1
        · exact Or.inr (hsafe (n + 1) hn1)
        · exact Or.inl (decide_eq_false hn1)
    · refine ⟨max M N, le_max_left M N, ?_, ?_⟩
      · exact decide_eq_true (le_max_right M N)
      · exact hsafe (max M N) (le_max_right M N)

/-- Nondeterministic Muller automaton with acceptance table `table : Set (Set Q)`. -/
structure MullerAutomaton (Q α : Type*) where
  /-- Initial states. -/
  init : Set Q
  /-- Transition relation. -/
  step : Q → α → Set Q
  /-- Family of exact infinity sets that cause acceptance. -/
  table : Set (Set Q)

/-- ω-language accepted by a Muller automaton. -/
@[expose] def MullerAutomaton.omegaLang {Q α : Type*} (M : MullerAutomaton Q α) : OmegaLang α :=
  {w | ∃ r : ℕ → Q, r 0 ∈ M.init ∧ (∀ k, r (k + 1) ∈ M.step (r k) (w k)) ∧ infSet r ∈ M.table}

/-- Nondeterministic max-parity automaton with priority map `prio : Q → ℕ`. -/
structure ParityAutomaton (Q α : Type*) where
  /-- Initial states. -/
  init : Set Q
  /-- Transition relation. -/
  step : Q → α → Set Q
  /-- Priority assigned to each state (accepts when max infinitely-occurring priority is even). -/
  prio : Q → ℕ

/-- ω-language accepted by a max-parity automaton. -/
@[expose] def ParityAutomaton.omegaLang {Q α : Type*} (P : ParityAutomaton Q α) : OmegaLang α :=
  {w | ∃ r : ℕ → Q, r 0 ∈ P.init ∧ (∀ k, r (k + 1) ∈ P.step (r k) (w k)) ∧
    ∃ p : ℕ, Even p ∧ (∀ N, ∃ k ≥ N, P.prio (r k) = p) ∧ ∃ N, ∀ k ≥ N, P.prio (r k) ≤ p}

/-- Nondeterministic Rabin automaton with acceptance pairs `(fin_i, inf_i)`. -/
structure RabinAutomaton (Q α : Type*) where
  /-- Initial states. -/
  init : Set Q
  /-- Transition relation. -/
  step : Q → α → Set Q
  /-- Rabin pairs `(fin, inf)`: accepts if some pair has `¬ VisitsInf r fin ∧ VisitsInf r inf`. -/
  pairs : List (Set Q × Set Q)

/-- ω-language accepted by a Rabin automaton. -/
@[expose] def RabinAutomaton.omegaLang {Q α : Type*} (R : RabinAutomaton Q α) : OmegaLang α :=
  {w | ∃ r : ℕ → Q, r 0 ∈ R.init ∧ (∀ k, r (k + 1) ∈ R.step (r k) (w k)) ∧
    ∃ p ∈ R.pairs, ¬ VisitsInf r p.1 ∧ VisitsInf r p.2}

/-- Nondeterministic Streett automaton with fairness pairs `(req_i, grant_i)`. -/
structure StreettAutomaton (Q α : Type*) where
  /-- Initial states. -/
  init : Set Q
  /-- Transition relation. -/
  step : Q → α → Set Q
  /-- Streett pairs `(req, grant)`: every pair satisfies `VisitsInf r req → VisitsInf r grant`. -/
  pairs : List (Set Q × Set Q)

/-- ω-language accepted by a Streett automaton. -/
@[expose] def StreettAutomaton.omegaLang {Q α : Type*} (S : StreettAutomaton Q α) : OmegaLang α :=
  {w | ∃ r : ℕ → Q, r 0 ∈ S.init ∧ (∀ k, r (k + 1) ∈ S.step (r k) (w k)) ∧
    ∀ p ∈ S.pairs, VisitsInf r p.1 → VisitsInf r p.2}

private theorem buchi_to_parity {Q α : Type*} (A : BuchiAutomaton Q α) :
    ∃ P : ParityAutomaton Q α, P.omegaLang = A.omegaLang := by
  classical
  refine ⟨⟨A.init, A.step, fun q => if q ∈ A.accept then 2 else 1⟩, ?_⟩
  ext w
  constructor
  · rintro ⟨r, h0, hstep, p, heven, hinf, _⟩
    refine ⟨r, ⟨h0, hstep⟩, fun N => ?_⟩
    obtain ⟨k, hk, hpk⟩ := hinf N
    refine ⟨k, hk, ?_⟩
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hpk
    rw [← hpk] at heven
    obtain ⟨m, hm⟩ := heven
    omega
  · rintro ⟨r, ⟨h0, hstep⟩, hinf⟩
    refine ⟨r, h0, hstep, 2, ⟨1, rfl⟩, fun N => ?_, 0, fun k _ => ?_⟩
    · obtain ⟨k, hk, hacc⟩ := hinf N
      exact ⟨k, hk, by simp only [hacc, ↓reduceIte]⟩
    · dsimp only
      split_ifs <;> omega

private theorem buchi_to_rabin {Q α : Type*} (A : BuchiAutomaton Q α) :
    ∃ R : RabinAutomaton Q α, R.omegaLang = A.omegaLang := by
  refine ⟨⟨A.init, A.step, [(∅, A.accept)]⟩, ?_⟩
  ext w
  constructor
  · rintro ⟨r, h0, hstep, p, hp, _, hinf⟩
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨r, ⟨h0, hstep⟩, hinf⟩
  · rintro ⟨r, ⟨h0, hstep⟩, hinf⟩
    refine ⟨r, h0, hstep, (∅, A.accept), List.mem_singleton_self _, ?_, hinf⟩
    intro hempty
    obtain ⟨_, _, hfalse⟩ := hempty 0
    exact hfalse

private theorem buchi_to_streett {Q α : Type*} (A : BuchiAutomaton Q α) :
    ∃ S : StreettAutomaton Q α, S.omegaLang = A.omegaLang := by
  refine ⟨⟨A.init, A.step, [(Set.univ, A.accept)]⟩, ?_⟩
  ext w
  constructor
  · rintro ⟨r, h0, hstep, hpair⟩
    exact ⟨r, ⟨h0, hstep⟩, hpair (Set.univ, A.accept) (List.mem_singleton_self _)
      (fun N => ⟨N, le_rfl, trivial⟩)⟩
  · rintro ⟨r, ⟨h0, hstep⟩, hinf⟩
    refine ⟨r, h0, hstep, fun p hp _ => ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    exact hinf

private theorem parity_to_rabin {Q α : Type*} [Finite Q] (P : ParityAutomaton Q α) :
    ∃ R : RabinAutomaton Q α, R.omegaLang = P.omegaLang := by
  have : Fintype Q := Fintype.ofFinite Q
  let M : ℕ := univ.sup P.prio
  let pairs : List (Set Q × Set Q) :=
    (List.range (M / 2 + 1)).map fun e => ({q | 2 * e < P.prio q}, {q | P.prio q = 2 * e})
  refine ⟨⟨P.init, P.step, pairs⟩, ?_⟩
  ext w
  constructor
  · rintro ⟨r, h0, hstep, p, hp, hnot, hinf⟩
    simp only [pairs, List.mem_map, List.mem_range] at hp
    obtain ⟨e, _, rfl⟩ := hp
    refine ⟨r, h0, hstep, 2 * e, ⟨e, by omega⟩, hinf, ?_⟩
    simp only [VisitsInf, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hnot
    exact hnot
  · rintro ⟨r, h0, hstep, p, ⟨e, he⟩, hinf, N, hle⟩
    have hp : p = 2 * e := by omega
    subst hp
    obtain ⟨k₀, _, hk₀⟩ := hinf 0
    have hleM : 2 * e ≤ M := hk₀ ▸ Finset.le_sup (mem_univ (r k₀))
    refine ⟨r, h0, hstep, ({q | 2 * e < P.prio q}, {q | P.prio q = 2 * e}), ?_, ?_, hinf⟩
    · simp only [pairs, List.mem_map, List.mem_range]
      exact ⟨e, by omega, rfl⟩
    · intro hvis
      obtain ⟨k, hk, hgt⟩ := hvis N
      exact absurd (hle k hk) (not_le.mpr hgt)

private theorem rabin_to_muller {Q α : Type*} [Finite Q] (R : RabinAutomaton Q α) :
    ∃ M : MullerAutomaton Q α, M.omegaLang = R.omegaLang := by
  refine ⟨⟨R.init, R.step,
    {S | ∃ p ∈ R.pairs, ¬ (S ∩ p.1).Nonempty ∧ (S ∩ p.2).Nonempty}⟩, ?_⟩
  ext w
  simp only [MullerAutomaton.omegaLang, RabinAutomaton.omegaLang, Set.mem_ofPred_eq,
    visitsInf_iff_infSet_inter]

private theorem streett_to_muller {Q α : Type*} [Finite Q] (S : StreettAutomaton Q α) :
    ∃ M : MullerAutomaton Q α, M.omegaLang = S.omegaLang := by
  refine ⟨⟨S.init, S.step,
    {T | ∀ p ∈ S.pairs, (T ∩ p.1).Nonempty → (T ∩ p.2).Nonempty}⟩, ?_⟩
  ext w
  simp only [MullerAutomaton.omegaLang, StreettAutomaton.omegaLang, Set.mem_ofPred_eq,
    visitsInf_iff_infSet_inter]

private theorem muller_to_buchi {Q : Type} [Finite Q] {α : Type*} (M : MullerAutomaton Q α) :
    IsOmegaRegular M.omegaLang := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let G : GenBuchiAutomaton (Q ⊕ (Finset Q × Q)) (Fin (Fintype.card Q)) α := {
    init := {s | match s with
      | .inl q => q ∈ M.init
      | .inr (F, q) => q ∈ M.init ∧ (F : Set Q) ∈ M.table ∧ q ∈ F}
    step := fun s a => {s' | match s, s' with
      | .inl q, .inl q' => q' ∈ M.step q a
      | .inl q, .inr (F, q') => q' ∈ M.step q a ∧ (F : Set Q) ∈ M.table ∧ q' ∈ F
      | .inr (F, q), .inr (F', q') => F' = F ∧ q' ∈ M.step q a ∧ q' ∈ F
      | .inr _, .inl _ => False}
    accept := fun i => {s | match s with
      | .inl _ => False
      | .inr (F, q) => e.symm i ∈ F → q = e.symm i}
  }
  refine ⟨(Q ⊕ (Finset Q × Q)) × Fin (Fintype.card Q + 1), inferInstance, G.toBuchi, ?_⟩
  rw [GenBuchiAutomaton.toBuchi_omegaLang]
  ext w
  constructor
  · rintro ⟨R, h0, hstep, hinf⟩
    let r : ℕ → Q := fun n => match R n with | .inl q => q | .inr (_, q) => q
    have hr0 : r 0 ∈ M.init := by
      rcases hR0 : R 0 with q | ⟨F, q⟩ <;> simp only [r, G, hR0, Set.mem_ofPred_eq] at h0 ⊢
      · exact h0
      · exact h0.1
    have hrstep : ∀ k, r (k + 1) ∈ M.step (r k) (w k) := by
      intro k
      have hs := hstep k
      rcases hRk : R k with q | ⟨F, q⟩ <;> rcases hRk1 : R (k + 1) with q' | ⟨F', q'⟩ <;>
        simp only [r, G, hRk, hRk1, Set.mem_ofPred_eq] at hs ⊢
      · exact hs
      · exact hs.1
      · exact hs.2.1
    have hinv : ∀ k F q, R k = .inr (F, q) → (F : Set Q) ∈ M.table ∧ q ∈ F := by
      intro k
      induction k with
      | zero =>
        intro F q hR0
        simp only [G, hR0, Set.mem_ofPred_eq] at h0
        exact h0.2
      | succ k ih =>
        intro F q hRk1
        have hs := hstep k
        rcases hRk : R k with q₀ | ⟨F₀, q₀⟩ <;>
          simp only [G, hRk, hRk1, Set.mem_ofPred_eq] at hs
        · exact hs.2
        · rcases hs with ⟨rfl, _, hqF⟩
          exact ⟨(ih F q₀ hRk).1, hqF⟩
    have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨r 0⟩
    obtain ⟨N₀, _, hacc0⟩ := hinf ⟨0, hpos⟩ 0
    rcases hRN0 : R N₀ with q | ⟨F, q⟩
    · simp only [G, hRN0, Set.mem_ofPred_eq] at hacc0
    · have hFmem : (F : Set Q) ∈ M.table := (hinv N₀ F q hRN0).1
      have hstay : ∀ d : ℕ, R (N₀ + d) = .inr (F, r (N₀ + d)) ∧ r (N₀ + d) ∈ F := by
        intro d
        induction d with
        | zero =>
          simp only [Nat.add_zero, r, hRN0]
          exact ⟨trivial, (hinv N₀ F q hRN0).2⟩
        | succ d ih =>
          have hs := hstep (N₀ + d)
          rcases hR1 : R (N₀ + d + 1) with q' | ⟨F', q'⟩ <;>
            simp only [G, ih.1, hR1, Set.mem_ofPred_eq] at hs
          rcases hs with ⟨rfl, _, hq'F⟩
          have hr' : r (N₀ + (d + 1)) = q' := by
            simp only [r, ← Nat.add_assoc, hR1]
          rw [hr']
          exact ⟨rfl, hq'F⟩
      have hinf_eq : infSet r = (F : Set Q) := by
        ext x
        constructor
        · intro hx
          obtain ⟨k, hk, hkx⟩ := hx N₀
          have h := (hstay (k - N₀)).2
          have hk' : N₀ + (k - N₀) = k := by omega
          rw [hk', hkx] at h
          exact h
        · intro hx N
          obtain ⟨k, hk, hacc⟩ := hinf (e x) (max N N₀)
          have hst := (hstay (k - N₀)).1
          have hk' : N₀ + (k - N₀) = k := by omega
          rw [hk'] at hst
          simp only [G, hst, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hacc
          exact ⟨k, le_trans (le_max_left N N₀) hk, hacc hx⟩
      exact ⟨r, hr0, hrstep, hinf_eq ▸ hFmem⟩
  · rintro ⟨r, h0, hstep, htable⟩
    obtain ⟨N₀, hN₀⟩ := eventually_mem_infSet r
    let F : Finset Q := univ.filter (· ∈ infSet r)
    have hFset : (F : Set Q) = infSet r := by
      ext q
      simp only [F, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have hFtable : (F : Set Q) ∈ M.table := hFset ▸ htable
    let R : ℕ → Q ⊕ (Finset Q × Q) := fun n =>
      if n < N₀ then .inl (r n) else .inr (F, r n)
    refine ⟨R, ?_, fun k => ?_, fun i N => ?_⟩
    · by_cases hlt : 0 < N₀
      · simp only [R, G, hlt, ↓reduceIte, Set.mem_ofPred_eq]
        exact h0
      · simp only [R, G, hlt, ↓reduceIte, Set.mem_ofPred_eq]
        refine ⟨h0, hFtable, ?_⟩
        rw [← Finset.mem_coe, hFset]
        exact hN₀ 0 (by omega)
    · by_cases hk : k < N₀
      · by_cases hk1 : k + 1 < N₀
        · simp only [R, G, hk, hk1, ↓reduceIte, Set.mem_ofPred_eq]
          exact hstep k
        · simp only [R, G, hk, hk1, ↓reduceIte, Set.mem_ofPred_eq]
          refine ⟨hstep k, hFtable, ?_⟩
          rw [← Finset.mem_coe, hFset]
          exact hN₀ (k + 1) (by omega)
      · have hk1 : ¬ k + 1 < N₀ := by omega
        simp only [R, G, hk, hk1, ↓reduceIte, Set.mem_ofPred_eq]
        refine ⟨trivial, hstep k, ?_⟩
        rw [← Finset.mem_coe, hFset]
        exact hN₀ (k + 1) (by omega)
    · by_cases hmem : e.symm i ∈ F
      · have hinf_i : e.symm i ∈ infSet r := hFset ▸ Finset.mem_coe.mpr hmem
        obtain ⟨k, hk, hreq⟩ := hinf_i (max N N₀)
        have hnot : ¬ k < N₀ := by omega
        refine ⟨k, le_trans (le_max_left N N₀) hk, ?_⟩
        simp only [R, G, hnot, ↓reduceIte, Set.mem_ofPred_eq]
        exact fun _ => hreq
      · refine ⟨max N N₀, le_max_left N N₀, ?_⟩
        have hnot : ¬ max N N₀ < N₀ := not_lt.mpr (le_max_right N N₀)
        simp only [R, G, hnot, ↓reduceIte, Set.mem_ofPred_eq]
        exact fun h => (hmem h).elim

/-- Exact equivalence of nondeterministic Büchi, parity, Rabin, Streett, and Muller automata with
`IsOmegaRegular` over any alphabet `α`. -/
theorem omegaAutomata_hierarchy_equiv {α : Type*} (L : OmegaLang α) :
    (IsOmegaRegular L ↔ ∃ (Q : Type) (_ : Fintype Q) (P : ParityAutomaton Q α), P.omegaLang = L) ∧
    (IsOmegaRegular L ↔ ∃ (Q : Type) (_ : Fintype Q) (R : RabinAutomaton Q α), R.omegaLang = L) ∧
    (IsOmegaRegular L ↔ ∃ (Q : Type) (_ : Fintype Q) (S : StreettAutomaton Q α), S.omegaLang = L) ∧
    (IsOmegaRegular L ↔ ∃ (Q : Type) (_ : Fintype Q) (M : MullerAutomaton Q α), M.omegaLang = L) :=
  by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨Q, hQ, A, rfl⟩
    obtain ⟨P, hP⟩ := buchi_to_parity A
    exact ⟨Q, hQ, P, hP⟩
  · rintro ⟨Q, hQ, P, rfl⟩
    obtain ⟨R, hR⟩ := parity_to_rabin P
    obtain ⟨M, hM⟩ := rabin_to_muller R
    rw [← hR, ← hM]
    exact muller_to_buchi M
  · rintro ⟨Q, hQ, A, rfl⟩
    obtain ⟨R, hR⟩ := buchi_to_rabin A
    exact ⟨Q, hQ, R, hR⟩
  · rintro ⟨Q, hQ, R, rfl⟩
    obtain ⟨M, hM⟩ := rabin_to_muller R
    rw [← hM]
    exact muller_to_buchi M
  · rintro ⟨Q, hQ, A, rfl⟩
    obtain ⟨S, hS⟩ := buchi_to_streett A
    exact ⟨Q, hQ, S, hS⟩
  · rintro ⟨Q, hQ, S, rfl⟩
    obtain ⟨M, hM⟩ := streett_to_muller S
    rw [← hM]
    exact muller_to_buchi M
  · rintro ⟨Q, hQ, A, rfl⟩
    obtain ⟨R, hR⟩ := buchi_to_rabin A
    obtain ⟨M, hM⟩ := rabin_to_muller R
    exact ⟨Q, hQ, M, hM.trans hR⟩
  · rintro ⟨Q, hQ, M, rfl⟩
    exact muller_to_buchi M

/-- Boolean ω-words with only finitely many `false`s (eventually all `true`). -/
@[expose] def eventuallyAllTrue : OmegaLang Bool :=
  {w | ∃ N : ℕ, ∀ k ≥ N, w k = true}

/-- Two-state NBA accepting `eventuallyAllTrue`. -/
@[expose] def eventuallyAllTrueNBA : BuchiAutomaton Bool Bool where
  init := {q | q = false}
  step q a := {q' |
    if q = false then q' = false ∨ (a = true ∧ q' = true) else a = true ∧ q' = true}
  accept := {q | q = true}

private theorem detBuchi_run_eq_of_prefix_eq {Q α : Type*} (D : DetBuchiAutomaton Q α)
    {w₁ w₂ : OmegaWord α} {n : ℕ} (h : ∀ i < n, w₁ i = w₂ i) :
    D.run w₁ n = D.run w₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [DetBuchiAutomaton.run]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- Landweber's separation (1969): `eventuallyAllTrue` is accepted by `eventuallyAllTrueNBA`,
yet by no `DetBuchiAutomaton Q Bool` (even with infinite `Q`). -/
theorem landweber_detBuchi_separation :
    eventuallyAllTrueNBA.omegaLang = eventuallyAllTrue ∧
    ∀ (Q : Type*) (D : DetBuchiAutomaton Q Bool), D.omegaLang ≠ eventuallyAllTrue := by
  constructor
  · ext w
    constructor
    · rintro ⟨r, ⟨_, hstep⟩, hinf⟩
      obtain ⟨N, _, hN⟩ := hinf 0
      simp only [eventuallyAllTrueNBA, Set.mem_ofPred_eq] at hN
      have hstay : ∀ d : ℕ, r (N + d) = true ∧ w (N + d) = true := by
        intro d
        induction d with
        | zero =>
          have hs := hstep N
          simp only [eventuallyAllTrueNBA, Set.mem_ofPred_eq, hN, Bool.true_eq_false,
            ↓reduceIte] at hs
          exact ⟨hN, hs.1⟩
        | succ d ih =>
          have hs := hstep (N + d)
          simp only [eventuallyAllTrueNBA, Set.mem_ofPred_eq, ih.1, Bool.true_eq_false,
            ↓reduceIte] at hs
          have hs1 := hstep (N + d + 1)
          simp only [eventuallyAllTrueNBA, Set.mem_ofPred_eq, hs.2, Bool.true_eq_false,
            ↓reduceIte] at hs1
          exact ⟨hs.2, hs1.1⟩
      refine ⟨N, fun k hk => ?_⟩
      have h := (hstay (k - N)).2
      have hk' : N + (k - N) = k := by omega
      rwa [hk'] at h
    · rintro ⟨N, htrue⟩
      refine ⟨fun k => decide (N + 1 ≤ k), ⟨?_, fun k => ?_⟩, fun M => ?_⟩
      · simp only [eventuallyAllTrueNBA, Set.mem_ofPred_eq, Nat.add_one_le_iff, Nat.not_lt_zero,
          decide_false]
      · by_cases hk : N + 1 ≤ k
        · have ht1 : decide (N + 1 ≤ k) = true := decide_eq_true hk
          have ht2 : decide (N + 1 ≤ k + 1) = true := decide_eq_true (by omega)
          simp only [eventuallyAllTrueNBA, Set.mem_ofPred_eq, ht1, ht2, Bool.true_eq_false,
            ↓reduceIte, and_true]
          exact htrue k (by omega)
        · have hf1 : decide (N + 1 ≤ k) = false := decide_eq_false hk
          simp only [eventuallyAllTrueNBA, Set.mem_ofPred_eq, hf1, ↓reduceIte]
          by_cases hk1 : N + 1 ≤ k + 1
          · exact Or.inr ⟨htrue k (by omega), decide_eq_true hk1⟩
          · exact Or.inl (decide_eq_false hk1)
      · exact ⟨max M (N + 1), le_max_left M (N + 1), decide_eq_true (le_max_right M (N + 1))⟩
  · intro Q D hD
    have hext : ∀ u : List Bool, ∃ k ≥ u.length,
        D.run (prependWord u (fun _ => true)) k ∈ D.accept := by
      intro u
      have hmem : prependWord u (fun _ => true) ∈ eventuallyAllTrue := by
        refine ⟨u.length, fun k hk => ?_⟩
        simp only [prependWord, not_lt.mpr hk, ↓reduceDIte]
      rw [← hD] at hmem
      exact hmem u.length
    choose hit hhit_ge hhit_acc using hext
    let nextPref : List Bool → List Bool := fun u =>
      u ++ List.replicate (hit u - u.length) true ++ [false]
    let pref : ℕ → List Bool := Nat.rec [] (fun _ u => nextPref u)
    have hpref_succ : ∀ n, pref (n + 1) = nextPref (pref n) := fun _ => rfl
    have hpref_len_succ : ∀ n, (pref (n + 1)).length = hit (pref n) + 1 := by
      intro n
      have hge := hhit_ge (pref n)
      simp only [hpref_succ, nextPref, List.length_append, List.length_replicate,
        List.length_singleton]
      omega
    have hpref_len_ge : ∀ n, n ≤ (pref n).length := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        have hge := hhit_ge (pref n)
        rw [hpref_len_succ]
        omega
    have hpref_mono_get : ∀ n d i (hi : i < (pref n).length) (hi' : i < (pref (n + d)).length),
        (pref (n + d))[i] = (pref n)[i] := by
      intro n d
      induction d with
      | zero => intro i _ _; rfl
      | succ d ih =>
        intro i hi hi'
        have hi_d : i < (pref (n + d)).length := by
          clear ih hi'
          induction d with
          | zero => exact hi
          | succ d ihd =>
            have hge := hhit_ge (pref (n + d))
            have hstep : (pref (n + d)).length < (pref (n + d + 1)).length := by
              rw [hpref_len_succ]
              omega
            exact lt_trans ihd hstep
        have hget : (pref (n + d + 1))[i] = (pref (n + d))[i] := by
          simp only [hpref_succ, nextPref, List.append_assoc]
          exact List.getElem_append_left hi_d
        simp only [← Nat.add_assoc]
        exact hget.trans (ih i hi hi_d)
    let w : OmegaWord Bool := fun i => (pref (i + 1))[i]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
      (hpref_len_ge (i + 1)))
    have hw_eq : ∀ n i (hi : i < (pref n).length), w i = (pref n)[i] := by
      intro n i hi
      by_cases hle : i + 1 ≤ n
      · have h := hpref_mono_get (i + 1) (n - (i + 1)) i
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hpref_len_ge (i + 1)))
          (by rwa [Nat.add_sub_of_le hle])
        have heq : i + 1 + (n - (i + 1)) = n := Nat.add_sub_of_le hle
        simpa only [w, heq] using h.symm
      · have hle' : n ≤ i + 1 := by omega
        have h := hpref_mono_get n (i + 1 - n) i hi (by
          rw [Nat.add_sub_of_le hle']
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hpref_len_ge (i + 1)))
        have heq : n + (i + 1 - n) = i + 1 := Nat.add_sub_of_le hle'
        simpa only [w, heq] using h
    have hw_acc : w ∈ D.omegaLang := by
      intro N
      refine ⟨hit (pref N), le_trans (hpref_len_ge N) (hhit_ge (pref N)), ?_⟩
      have hagree : ∀ i < hit (pref N), w i = prependWord (pref N) (fun _ => true) i := by
        intro i hi
        have hi_succ : i < (pref (N + 1)).length := by rw [hpref_len_succ]; omega
        rw [hw_eq (N + 1) i hi_succ]
        by_cases hiu : i < (pref N).length
        · simp only [prependWord, hiu, ↓reduceDIte, hpref_succ, nextPref, List.append_assoc]
          exact List.getElem_append_left hiu
        · simp only [prependWord, hiu, ↓reduceDIte, hpref_succ, nextPref]
          have hge := hhit_ge (pref N)
          have hlt_left :
              i < (pref N ++ List.replicate (hit (pref N) - (pref N).length) true).length := by
            simp only [List.length_append, List.length_replicate]
            omega
          rw [List.getElem_append_left hlt_left, List.getElem_append_right (not_lt.mp hiu),
            List.getElem_replicate]
      rw [detBuchi_run_eq_of_prefix_eq D hagree]
      exact hhit_acc (pref N)
    rw [hD] at hw_acc
    obtain ⟨N, hN⟩ := hw_acc
    have hidx : hit (pref N) < (pref (N + 1)).length := by rw [hpref_len_succ]; omega
    have hfalse : w (hit (pref N)) = false := by
      rw [hw_eq (N + 1) (hit (pref N)) hidx]
      have hge := hhit_ge (pref N)
      have hlen : (pref N ++ List.replicate (hit (pref N) - (pref N).length) true).length =
          hit (pref N) := by
        simp only [List.length_append, List.length_replicate]
        omega
      simp only [hpref_succ, nextPref]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem_singleton]
    have htrue : w (hit (pref N)) = true :=
      hN (hit (pref N)) (le_trans (hpref_len_ge N) (hhit_ge (pref N)))
    exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- Dual strict separation `CoBuchi ⊊ Buchi`: `{w : ℕ → Bool | ∀ N, ∃ k ≥ N, w k = true}` is
accepted by a 2-state DBA, yet by no finite-state `CoBuchiAutomaton`. -/
theorem coBuchi_strict_separation :
    (∃ D : DetBuchiAutomaton Bool Bool, D.omegaLang = {w | ∀ N : ℕ, ∃ k ≥ N, w k = true}) ∧
    ∀ (Q : Type*) [Fintype Q] (C : CoBuchiAutomaton Q Bool),
      C.omegaLang ≠ {w | ∀ N : ℕ, ∃ k ≥ N, w k = true} := by
  constructor
  · refine ⟨⟨false, fun _ a => a, {q | q = true}⟩, ?_⟩
    ext w
    constructor
    · intro hinf N
      obtain ⟨k, hk, hktrue⟩ := hinf (N + 1)
      cases k with
      | zero => omega
      | succ k => exact ⟨k, by omega, hktrue⟩
    · intro hinf N
      obtain ⟨k, hk, hktrue⟩ := hinf N
      exact ⟨k + 1, by omega, hktrue⟩
  · intro Q _ C hC
    let m : ℕ := Fintype.card Q
    let v : List Bool := true :: List.replicate m false
    have hv : v ≠ [] := List.cons_ne_nil _ _
    have hvlen : v.length = m + 1 := by
      simp only [v, List.length_cons, List.length_replicate]
    let w : OmegaWord Bool := cycleWord v hv
    have hw_in : w ∈ {w : OmegaWord Bool | ∀ N : ℕ, ∃ k ≥ N, w k = true} := by
      intro N
      refine ⟨N * (m + 1), Nat.le_mul_of_pos_right N (Nat.succ_pos m), ?_⟩
      simp only [w, cycleWord, hvlen, Nat.mul_mod_left, v, List.getElem_cons_zero]
    rw [← hC] at hw_in
    obtain ⟨r, hr0, hrstep, N, hsafe⟩ := hw_in
    let base : ℕ := N * (m + 1) + 1
    have hbase_ge : N ≤ base := by
      have : N ≤ N * (m + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos m)
      omega
    let f : Fin (m + 1) → Q := fun i => r (base + i.val)
    have hcard : Fintype.card Q < Fintype.card (Fin (m + 1)) := by
      simp only [Fintype.card_fin]
      omega
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hpair : ∃ a b : Fin (m + 1), a.val < b.val ∧ r (base + a.val) = r (base + b.val) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact ⟨i, j, hlt, hfeq⟩
      · exact ⟨j, i, hgt, hfeq.symm⟩
    obtain ⟨a, b, hab, hreq⟩ := hpair
    let p : ℕ := base + a.val
    let L : ℕ := b.val - a.val
    have hLpos : 0 < L := by omega
    have hreq' : r (p + L) = r p := by
      have heq : p + L = base + b.val := by omega
      rw [heq, hreq]
    let w' : OmegaWord Bool := fun k => if k < p then w k else false
    let r' : ℕ → Q := fun k => if k < p then r k else r (p + (k - p) % L)
    have hw'_false : ∀ d < L, w (p + d) = false := by
      intro d hd
      have hidx : (p + d) % v.length = a.val + d + 1 := by
        rw [hvlen]
        have heq : p + d = N * (m + 1) + (a.val + d + 1) := by omega
        rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [w, cycleWord, hidx, v, List.getElem_cons_succ, List.getElem_replicate]
    have hr'_in : w' ∈ C.omegaLang := by
      refine ⟨r', ?_, fun k => ?_, p, fun k hk => ?_⟩
      · have hp0 : 0 < p := by omega
        simp only [r', hp0, ↓reduceIte]
        exact hr0
      · by_cases hk : k < p
        · by_cases hk1 : k + 1 < p
          · simp only [r', w', hk, hk1, ↓reduceIte]
            exact hrstep k
          · have hkp : k + 1 = p := by omega
            simp only [r', w', hk, hk1, ↓reduceIte]
            rw [hkp, Nat.sub_self, Nat.zero_mod, Nat.add_zero, ← hkp]
            exact hrstep k
        · have hk1 : ¬ k + 1 < p := by omega
          simp only [r', w', hk, hk1, ↓reduceIte]
          let d := (k - p) % L
          have hd : d < L := Nat.mod_lt _ hLpos
          have hstep_d : r (p + d + 1) ∈ C.step (r (p + d)) false := by
            have hs := hrstep (p + d)
            rwa [hw'_false d hd] at hs
          have hmod_next : (k + 1 - p) % L = (d + 1) % L := by
            have heq : k + 1 - p = (k - p) + 1 := by omega
            rw [heq]
            simp only [d, Nat.mod_add_mod]
          rw [hmod_next]
          by_cases hd1 : d + 1 < L
          · rw [Nat.mod_eq_of_lt hd1]
            simpa only [Nat.add_assoc] using hstep_d
          · have hdL : d + 1 = L := by omega
            rw [hdL, Nat.mod_self, Nat.add_zero, ← hreq']
            have heqL : p + d + 1 = p + L := by omega
            rwa [heqL] at hstep_d
      · have hnot : ¬ k < p := not_lt.mpr hk
        simp only [r', hnot, ↓reduceIte]
        exact hsafe (p + (k - p) % L) (by omega)
    rw [hC] at hr'_in
    obtain ⟨k, hk, hktrue⟩ := hr'_in p
    have hnot : ¬ k < p := not_lt.mpr hk
    simp only [w', hnot, ↓reduceIte] at hktrue
    exact Bool.false_ne_true hktrue

/-! ### Part 3: Union, ω-concatenation, Choueka intersection, and sharp lasso emptiness -/

/-- Disjoint-sum NBA accepting `A₁.omegaLang ∪ A₂.omegaLang` on `Q₁ ⊕ Q₂`. -/
@[expose] def BuchiAutomaton.union {Q₁ Q₂ α : Type*}
    (A₁ : BuchiAutomaton Q₁ α) (A₂ : BuchiAutomaton Q₂ α) : BuchiAutomaton (Q₁ ⊕ Q₂) α where
  init := {s | Sum.elim (· ∈ A₁.init) (· ∈ A₂.init) s}
  step s a := {s' | match s, s' with
    | .inl q₁, .inl q₁' => q₁' ∈ A₁.step q₁ a
    | .inr q₂, .inr q₂' => q₂' ∈ A₂.step q₂ a
    | _, _ => False}
  accept := {s | Sum.elim (· ∈ A₁.accept) (· ∈ A₂.accept) s}

/-- `A₁.union A₂` accepts `A₁.omegaLang ∪ A₂.omegaLang`. -/
@[simp] theorem BuchiAutomaton.union_omegaLang {Q₁ Q₂ α : Type*}
    (A₁ : BuchiAutomaton Q₁ α) (A₂ : BuchiAutomaton Q₂ α) :
    (A₁.union A₂).omegaLang = A₁.omegaLang ∪ A₂.omegaLang := by
  ext w
  constructor
  · rintro ⟨R, ⟨h0, hstep⟩, hinf⟩
    rcases hR0 : R 0 with q₀ | q₀
    · left
      have hleft : ∀ k, ∃ q, R k = .inl q := by
        intro k
        induction k with
        | zero => exact ⟨q₀, hR0⟩
        | succ k ih =>
          obtain ⟨q, hRk⟩ := ih
          have hs := hstep k
          rcases hRk1 : R (k + 1) with q' | q' <;>
            simp only [union, Set.mem_ofPred_eq, hRk, hRk1] at hs
          exact ⟨q', rfl⟩
      choose r hr using hleft
      refine ⟨r, ⟨?_, fun k => ?_⟩, fun N => ?_⟩
      · have h := h0
        simp only [union, Set.mem_ofPred_eq, hr 0, Sum.elim_inl] at h
        exact h
      · have hs := hstep k
        simp only [union, Set.mem_ofPred_eq, hr k, hr (k + 1)] at hs
        exact hs
      · obtain ⟨k, hk, hacc⟩ := hinf N
        simp only [union, Set.mem_ofPred_eq, hr k, Sum.elim_inl] at hacc
        exact ⟨k, hk, hacc⟩
    · right
      have hright : ∀ k, ∃ q, R k = .inr q := by
        intro k
        induction k with
        | zero => exact ⟨q₀, hR0⟩
        | succ k ih =>
          obtain ⟨q, hRk⟩ := ih
          have hs := hstep k
          rcases hRk1 : R (k + 1) with q' | q' <;>
            simp only [union, Set.mem_ofPred_eq, hRk, hRk1] at hs
          exact ⟨q', rfl⟩
      choose r hr using hright
      refine ⟨r, ⟨?_, fun k => ?_⟩, fun N => ?_⟩
      · have h := h0
        simp only [union, Set.mem_ofPred_eq, hr 0, Sum.elim_inr] at h
        exact h
      · have hs := hstep k
        simp only [union, Set.mem_ofPred_eq, hr k, hr (k + 1)] at hs
        exact hs
      · obtain ⟨k, hk, hacc⟩ := hinf N
        simp only [union, Set.mem_ofPred_eq, hr k, Sum.elim_inr] at hacc
        exact ⟨k, hk, hacc⟩
  · rintro (⟨r, ⟨h0, hstep⟩, hinf⟩ | ⟨r, ⟨h0, hstep⟩, hinf⟩)
    · exact ⟨Sum.inl ∘ r, ⟨h0, hstep⟩, hinf⟩
    · exact ⟨Sum.inr ∘ r, ⟨h0, hstep⟩, hinf⟩

private theorem stepWord_iff_exists_run {Q α : Type*} (step : Q → α → Set Q)
    (q₀ : Q) (u : List α) (qf : Q) :
    StepWord step q₀ u qf ↔
      ∃ r : ℕ → Q, r 0 = q₀ ∧ r u.length = qf ∧
        ∀ (i : ℕ) (hi : i < u.length), r (i + 1) ∈ step (r i) u[i] := by
  induction u generalizing q₀ with
  | nil =>
    constructor
    · intro heq
      exact ⟨fun _ => q₀, rfl, heq, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    · rintro ⟨r, h0, hlen, _⟩
      exact h0.symm.trans hlen
  | cons a u ih =>
    constructor
    · rintro ⟨q₁, hq₁, hrest⟩
      obtain ⟨r, hr0, hrlen, hrstep⟩ := (ih q₁).mp hrest
      refine ⟨fun i => match i with | 0 => q₀ | i + 1 => r i, rfl, hrlen, fun i hi => ?_⟩
      cases i with
      | zero => simpa only [List.getElem_cons_zero, hr0] using hq₁
      | succ i => exact hrstep i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨r, hr0, hrlen, hrstep⟩
      refine ⟨r 1, ?_, (ih (r 1)).mpr ⟨fun i => r (i + 1), rfl, hrlen, fun i hi => ?_⟩⟩
      · simpa only [hr0, List.getElem_cons_zero] using hrstep 0 (Nat.zero_lt_succ _)
      · exact hrstep (i + 1) (Nat.succ_lt_succ hi)

private theorem stepWord_append {Q α : Type*} (step : Q → α → Set Q)
    {q₀ q₂ : Q} {u v : List α} :
    StepWord step q₀ (u ++ v) q₂ ↔ ∃ q₁, StepWord step q₀ u q₁ ∧ StepWord step q₁ v q₂ := by
  induction u generalizing q₀ with
  | nil =>
    simp only [List.nil_append, StepWord, exists_eq_left']
  | cons a u ih =>
    simp only [List.cons_append, StepWord]
    constructor
    · rintro ⟨q', hq', hrest⟩
      obtain ⟨q₁, hu, hv⟩ := ih.mp hrest
      exact ⟨q₁, ⟨q', hq', hu⟩, hv⟩
    · rintro ⟨q₁, ⟨q', hq', hu⟩, hv⟩
      exact ⟨q', hq', ih.mpr ⟨q₁, hu, hv⟩⟩

/-- NBA on `Q₁ ⊕ Option Q₂` accepting `omegaConcat M.finLang (N.finLang \ {[]})`. -/
@[expose] def BuchiAutomaton.ofOmegaConcat {Q₁ Q₂ α : Type*}
    (M : FinWordNFA Q₁ α) (N : FinWordNFA Q₂ α) : BuchiAutomaton (Q₁ ⊕ Option Q₂) α where
  init := {s | match s with
    | .inl q₁ => q₁ ∈ M.init
    | .inr none => ∃ q₀ ∈ M.init, q₀ ∈ M.accept
    | .inr (some _) => False}
  step s a := {s' | match s, s' with
    | .inl q₁, .inl q₁' => q₁' ∈ M.step q₁ a
    | .inl q₁, .inr none => ∃ qf ∈ M.step q₁ a, qf ∈ M.accept
    | .inr none, .inr (some q₂') => ∃ q₀ ∈ N.init, q₂' ∈ N.step q₀ a
    | .inr none, .inr none => ∃ q₀ ∈ N.init, ∃ qf ∈ N.step q₀ a, qf ∈ N.accept
    | .inr (some q₂), .inr (some q₂') => q₂' ∈ N.step q₂ a
    | .inr (some q₂), .inr none => ∃ qf ∈ N.step q₂ a, qf ∈ N.accept
    | _, _ => False}
  accept := {s | s = .inr none}

private theorem exists_cut_block {cut : ℕ → ℕ} (hstrict : ∀ m, cut m < cut (m + 1))
    {k : ℕ} (hk : cut 0 ≤ k) : ∃ m, cut m ≤ k ∧ k < cut (m + 1) := by
  have hge : ∀ m, cut 0 + m ≤ cut m := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      have := hstrict m
      omega
  have hbound : ∃ m, k < cut (m + 1) := ⟨k - cut 0, by
    have := hge (k - cut 0 + 1)
    omega⟩
  classical
  have hm : k < cut (Nat.find hbound + 1) := Nat.find_spec hbound
  cases hm_eq : Nat.find hbound with
  | zero =>
    rw [hm_eq] at hm
    exact ⟨0, hk, hm⟩
  | succ m =>
    rw [hm_eq] at hm
    have hnot : ¬ k < cut (m + 1) := Nat.find_min hbound (hm_eq ▸ Nat.lt_succ_self m)
    exact ⟨m + 1, not_lt.mp hnot, hm⟩

private theorem cut_block_unique {cut : ℕ → ℕ} (hstrict : ∀ m, cut m < cut (m + 1))
    {m₁ m₂ k : ℕ} (h₁ : cut m₁ ≤ k ∧ k < cut (m₁ + 1)) (h₂ : cut m₂ ≤ k ∧ k < cut (m₂ + 1)) :
    m₁ = m₂ := by
  have hmono : ∀ a b, a ≤ b → cut a ≤ cut b := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this
      exact le_rfl
    | succ b ih =>
      by_cases h : a ≤ b
      · exact le_trans (ih h) (le_of_lt (hstrict b))
      · have : a = b + 1 := by omega
        subst this
        exact le_rfl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono (m₁ + 1) m₂ hlt
    omega
  · have := hmono (m₂ + 1) m₁ hgt
    omega

/-- `ofOmegaConcat M N` accepts the exact ω-concatenation `M.finLang · (N.finLang \ {[]})^ω`. -/
@[simp] theorem BuchiAutomaton.ofOmegaConcat_omegaLang {Q₁ Q₂ α : Type*}
    (M : FinWordNFA Q₁ α) (N : FinWordNFA Q₂ α) :
    (BuchiAutomaton.ofOmegaConcat M N).omegaLang = omegaConcat M.finLang (N.finLang \ {[]}) := by
  classical
  ext w
  constructor
  · rintro ⟨R, ⟨h0, hstep⟩, hinf⟩
    have hex0 : ∃ k, R k = .inr none := by
      obtain ⟨k, _, hk⟩ := hinf 0
      exact ⟨k, hk⟩
    have hexNext : ∀ n, ∃ k, k ≥ n + 1 ∧ R k = .inr none := fun n => hinf (n + 1)
    let cut : ℕ → ℕ := Nat.rec (Nat.find hex0) (fun _ c => Nat.find (hexNext c))
    have hcut0_eq : R (cut 0) = .inr none := Nat.find_spec hex0
    have hcut0_min : ∀ t < cut 0, R t ≠ .inr none := fun t ht => Nat.find_min hex0 ht
    have hcut_succ_spec : ∀ m, cut (m + 1) ≥ cut m + 1 ∧ R (cut (m + 1)) = .inr none :=
      fun m => Nat.find_spec (hexNext (cut m))
    have hcut_eq : ∀ m, R (cut m) = .inr none := fun m =>
      match m with
      | 0 => hcut0_eq
      | m + 1 => (hcut_succ_spec m).2
    have hcut_min : ∀ m t, cut m < t → t < cut (m + 1) → R t ≠ .inr none := by
      intro m t hgt hlt hEq
      exact Nat.find_min (hexNext (cut m)) hlt ⟨hgt, hEq⟩
    let u : List α := List.ofFn (fun i : Fin (cut 0) => w i.val)
    let vs : ℕ → List α := fun m =>
      List.ofFn (fun j : Fin (cut (m + 1) - cut m) => w (cut m + j.val))
    refine ⟨u, vs, cut, ?_, fun m => ?_, ?_, fun m => ?_, fun i hi => ?_, fun m j hj => ?_⟩
    · cases hc0 : cut 0 with
      | zero =>
        have hR0 : R 0 = .inr none := hc0 ▸ hcut0_eq
        simp only [ofOmegaConcat, Set.mem_ofPred_eq, hR0] at h0
        obtain ⟨q₀, hq₀, hq₀acc⟩ := h0
        have hu_nil : u = [] := by simp only [u, hc0, List.ofFn_zero]
        rw [hu_nil]
        exact ⟨q₀, hq₀, q₀, hq₀acc, rfl⟩
      | succ c =>
        have hlt0 : 0 < cut 0 := by omega
        have hR0_ne : R 0 ≠ .inr none := hcut0_min 0 hlt0
        have hinl : ∀ t < cut 0, ∃ q₁, R t = .inl q₁ := by
          intro t
          induction t with
          | zero =>
            intro _
            rcases hR0 : R 0 with q₁ | o
            · exact ⟨q₁, rfl⟩
            · cases o with
              | none => exact (hR0_ne hR0).elim
              | some q₂ => simp only [ofOmegaConcat, Set.mem_ofPred_eq, hR0] at h0
          | succ t iht =>
            intro ht1
            obtain ⟨q₁, hRt⟩ := iht (Nat.lt_of_succ_lt ht1)
            have hs := hstep t
            have hne := hcut0_min (t + 1) ht1
            rcases hRt1 : R (t + 1) with q₁' | o
            · exact ⟨q₁', rfl⟩
            · cases o with
              | none => exact (hne hRt1).elim
              | some q₂' => simp only [ofOmegaConcat, Set.mem_ofPred_eq, hRt, hRt1] at hs
        have hlast_lt : c < cut 0 := by omega
        obtain ⟨qc, hRc⟩ := hinl c hlast_lt
        have hs_last := hstep c
        have hRsucc : R (c + 1) = .inr none := hc0 ▸ hcut0_eq
        simp only [ofOmegaConcat, Set.mem_ofPred_eq, hRc, hRsucc] at hs_last
        obtain ⟨qf, hqf_step, hqf_acc⟩ := hs_last
        obtain ⟨q₀, hR0⟩ := hinl 0 hlt0
        have hq₀_init : q₀ ∈ M.init := by
          simpa only [ofOmegaConcat, Set.mem_ofPred_eq, hR0] using h0
        refine ⟨q₀, hq₀_init, qf, hqf_acc, (stepWord_iff_exists_run M.step q₀ u qf).mpr ?_⟩
        let C0 : ℕ := cut 0
        let rM : ℕ → Q₁ := fun (i : ℕ) =>
          @dite Q₁ (i < C0) (Nat.decLt i C0) (fun hi => Classical.choose (hinl i hi)) (fun _ => qf)
        have hrM_lt : ∀ i (hi : i < C0), rM i = Classical.choose (hinl i hi) := fun i hi => by
          simp only [rM, hi, ↓reduceDIte]
        have hrM_ge : ∀ i, ¬ i < C0 → rM i = qf := fun i hi => by
          simp only [rM, hi, ↓reduceDIte]
        refine ⟨rM, ?_, ?_, fun i hi => ?_⟩
        · rw [hrM_lt 0 hlt0]
          have h := Classical.choose_spec (hinl 0 hlt0)
          exact Sum.inl.inj (hR0.symm.trans h).symm
        · have hulen : u.length = C0 := List.length_ofFn
          rw [hulen, hrM_ge C0 (lt_irrefl C0)]
        · have hulen : u.length = C0 := List.length_ofFn
          have hi' : i < C0 := hulen ▸ hi
          have hget : u[i] = w i := by simp only [u, List.getElem_ofFn]
          rw [hget, hrM_lt i hi']
          have hRi := Classical.choose_spec (hinl i hi')
          rcases lt_or_ge (i + 1) C0 with hi1 | hi1
          · rw [hrM_lt (i + 1) hi1]
            have hRi1 := Classical.choose_spec (hinl (i + 1) hi1)
            have hs := hstep i
            rw [hRi, hRi1] at hs
            exact hs
          · rw [hrM_ge (i + 1) (not_lt.mpr hi1)]
            have hic : i = c := by omega
            have hRc' : R i = .inl qc := by rw [hic]; exact hRc
            have hqeq : Classical.choose (hinl i hi') = qc :=
              Sum.inl.inj (hRc'.symm.trans hRi).symm
            rw [hqeq, hic]
            exact hqf_step
    · have hgt : cut m < cut (m + 1) := (hcut_succ_spec m).1
      have hlen : (vs m).length = cut (m + 1) - cut m := List.length_ofFn
      have hne_nil : vs m ≠ [] := by
        intro hnil
        rw [hnil] at hlen
        simp only [List.length_nil] at hlen
        omega
      refine ⟨⟨?_, hne_nil⟩, hne_nil⟩
      by_cases hone : cut (m + 1) - cut m = 1
      · have hs := hstep (cut m)
        have h1 : cut m + 1 = cut (m + 1) := by omega
        rw [h1, hcut_eq m, hcut_eq (m + 1)] at hs
        simp only [ofOmegaConcat, Set.mem_ofPred_eq] at hs
        obtain ⟨q₀, hq₀, qf, hqf_step, hqf_acc⟩ := hs
        have hvs1 : vs m = [w (cut m)] := by
          apply List.ext_getElem
          · simp only [hlen, hone, List.length_singleton]
          · intro j hj1 _
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [vs, List.getElem_ofFn, Nat.add_zero, List.getElem_singleton]
        rw [hvs1]
        exact ⟨q₀, hq₀, qf, hqf_acc, ⟨qf, hqf_step, rfl⟩⟩
      · have hge2 : 2 ≤ cut (m + 1) - cut m := by omega
        have hsome : ∀ j, 1 ≤ j → j < cut (m + 1) - cut m →
            ∃ q₂, R (cut m + j) = .inr (some q₂) := by
          intro j
          induction j with
          | zero => intro h; omega
          | succ j ihj =>
            intro _ hjlt
            have hne := hcut_min m (cut m + (j + 1)) (by omega) (by omega)
            cases j with
            | zero =>
              have hs := hstep (cut m)
              rw [hcut_eq m] at hs
              rcases hR1 : R (cut m + 1) with q₁ | o
              · simp only [ofOmegaConcat, Set.mem_ofPred_eq, hR1] at hs
              · cases o with
                | none => exact (hne hR1).elim
                | some q₂ => exact ⟨q₂, rfl⟩
            | succ j =>
              obtain ⟨q₂, hRj⟩ := ihj (by omega) (by omega)
              have hs := hstep (cut m + (j + 1))
              rw [hRj] at hs
              rcases hR1 : R (cut m + (j + 1) + 1) with q₁ | o
              · simp only [ofOmegaConcat, Set.mem_ofPred_eq, hR1] at hs
              · cases o with
                | none => exact (hne (by simpa only [Nat.add_assoc] using hR1)).elim
                | some q₂' => exact ⟨q₂', rfl⟩
        obtain ⟨q₁, hR1⟩ := hsome 1 le_rfl (by omega)
        have hs0 := hstep (cut m)
        rw [hcut_eq m, hR1] at hs0
        simp only [ofOmegaConcat, Set.mem_ofPred_eq] at hs0
        obtain ⟨q₀, hq₀_init, hq₁_step⟩ := hs0
        let L := cut (m + 1) - cut m
        obtain ⟨qlast, hRlast⟩ := hsome (L - 1) (by omega) (by omega)
        have hslast := hstep (cut m + (L - 1))
        have hlast_eq : cut m + (L - 1) + 1 = cut (m + 1) := by omega
        rw [hRlast, hlast_eq, hcut_eq (m + 1)] at hslast
        simp only [ofOmegaConcat, Set.mem_ofPred_eq] at hslast
        obtain ⟨qf, hqf_step, hqf_acc⟩ := hslast
        refine ⟨q₀, hq₀_init, qf, hqf_acc, (stepWord_iff_exists_run N.step q₀ (vs m) qf).mpr ?_⟩
        let rN : ℕ → Q₂ := fun (j : ℕ) =>
          if hj0 : j = 0 then q₀
          else if hj : j < L then Classical.choose (hsome j (by omega) hj)
          else qf
        refine ⟨rN, by simp only [rN, ↓reduceDIte], ?_, fun j hj => ?_⟩
        · have hL0 : ¬ L = 0 := by omega
          have hLlt : ¬ L < L := lt_irrefl L
          have hlenL : (vs m).length = L := hlen
          rw [hlenL]
          simp only [rN, hL0, hLlt, ↓reduceDIte]
        · have hjL : j < L := by omega
          have hget : (vs m)[j] = w (cut m + j) := by simp only [vs, List.getElem_ofFn]
          rw [hget]
          by_cases hj0 : j = 0
          · subst hj0
            have h1L : 1 < L := by omega
            have h01 : ¬ (0 + 1 = 0) := by omega
            simp only [rN, ↓reduceDIte, h01, h1L, Nat.add_zero]
            have hspec := Classical.choose_spec (hsome 1 (by omega) h1L)
            have heq : Classical.choose (hsome 1 (by omega) h1L) = q₁ :=
              Option.some.inj (Sum.inr.inj (hR1.symm.trans hspec).symm)
            simpa only [heq] using hq₁_step
          · have hspec := Classical.choose_spec (hsome j (by omega) hjL)
            by_cases hj1 : j + 1 < L
            · have hspec1 := Classical.choose_spec (hsome (j + 1) (by omega) hj1)
              have hs := hstep (cut m + j)
              have hne1 : ¬ j + 1 = 0 := by omega
              simp only [rN, hj0, hjL, hne1, hj1, ↓reduceDIte]
              have hspec1' : R (cut m + j + 1) = .inr (some (Classical.choose (hsome (j + 1)
                  (by omega) hj1))) := by simpa only [Nat.add_assoc] using hspec1
              rw [hspec, hspec1'] at hs
              exact hs
            · have hne1 : ¬ j + 1 = 0 := by omega
              simp only [rN, hj0, hjL, hne1, hj1, ↓reduceDIte]
              have hjeq : j = L - 1 := by omega
              have hRlast' : R (cut m + j) = .inr (some qlast) := by rw [hjeq]; exact hRlast
              have heq : Classical.choose (hsome j (by omega) hjL) = qlast :=
                Option.some.inj (Sum.inr.inj (hRlast'.symm.trans hspec).symm)
              rw [heq, hjeq]
              exact hqf_step
    · simp only [u, List.length_ofFn]
    · have hgt := (hcut_succ_spec m).1
      simp only [vs, List.length_ofFn]
      omega
    · simp only [u, List.getElem_ofFn]
    · simp only [vs, List.getElem_ofFn]
  · rintro ⟨u, vs, cut, hu, hvs, hcut0, hcut_succ, hwu, hwvs⟩
    obtain ⟨q₀, hq₀, qf, hqf, hstepU⟩ := hu
    obtain ⟨rU, hrU0, hrUlen, hrUstep⟩ := (stepWord_iff_exists_run M.step q₀ u qf).mp hstepU
    have hrunV : ∀ m, ∃ rV : ℕ → Q₂, rV 0 ∈ N.init ∧ rV (vs m).length ∈ N.accept ∧
        ∀ (j : ℕ) (hj : j < (vs m).length), rV (j + 1) ∈ N.step (rV j) (vs m)[j] := by
      intro m
      obtain ⟨p₀, hp₀, pf, hpf, hstepV⟩ := (hvs m).1.1
      obtain ⟨rV, hrV0, hrVlen, hrVstep⟩ := (stepWord_iff_exists_run N.step p₀ (vs m) pf).mp hstepV
      exact ⟨rV, hrV0.symm ▸ hp₀, hrVlen.symm ▸ hpf, hrVstep⟩
    choose rV hrV0 hrVlen hrVstep using hrunV
    have hstrict : ∀ m, cut m < cut (m + 1) := by
      intro m
      have hpos : 0 < (vs m).length := List.length_pos_iff.mpr (hvs m).2
      rw [hcut_succ m]
      omega
    have hge_cut : ∀ m, cut 0 + m ≤ cut m := by
      intro m
      induction m with
      | zero => omega
      | succ m ih =>
        have := hstrict m
        omega
    let R : ℕ → Q₁ ⊕ Option Q₂ := fun k =>
      if hk : k < cut 0 then .inl (rU k)
      else
        let m := Classical.choose (exists_cut_block hstrict (not_lt.mp hk))
        if k = cut m then .inr none else .inr (some (rV m (k - cut m)))
    have hR_block : ∀ m k, cut m ≤ k → k < cut (m + 1) →
        R k = if k = cut m then .inr none else .inr (some (rV m (k - cut m))) := by
      intro m k hmk hk1
      have hge0 : cut 0 ≤ k := le_trans (by have := hge_cut m; omega) hmk
      have hnot : ¬ k < cut 0 := not_lt.mpr hge0
      have hspec := Classical.choose_spec (exists_cut_block hstrict hge0)
      have hmeq : Classical.choose (exists_cut_block hstrict hge0) = m :=
        cut_block_unique hstrict hspec ⟨hmk, hk1⟩
      simp only [R, hnot, ↓reduceDIte, hmeq]
    refine ⟨R, ⟨?_, fun k => ?_⟩, fun K => ?_⟩
    · by_cases h0 : 0 < cut 0
      · simp only [R, ofOmegaConcat, Set.mem_ofPred_eq, h0, ↓reduceDIte, hrU0]
        exact hq₀
      · have hc0 : cut 0 = 0 := by omega
        have hR0 : R 0 = .inr none := by
          rw [hR_block 0 0 (by omega) (by have := hstrict 0; omega)]
          simp only [hc0, ↓reduceIte]
        have hul : u.length = 0 := by omega
        rw [hul] at hrUlen
        simp only [ofOmegaConcat, Set.mem_ofPred_eq, hR0]
        exact ⟨q₀, hq₀, (hrU0.symm.trans hrUlen) ▸ hqf⟩
    · by_cases hk : k < cut 0
      · have hku : k < u.length := hcut0 ▸ hk
        by_cases hk1 : k + 1 < cut 0
        · simp only [R, ofOmegaConcat, Set.mem_ofPred_eq, hk, hk1, ↓reduceDIte]
          rw [hwu k hku]
          exact hrUstep k hku
        · have hk1_eq : k + 1 = cut 0 := by omega
          have hR1 : R (k + 1) = .inr none := by
            rw [hR_block 0 (k + 1) (by omega) (by have := hstrict 0; omega)]
            simp only [hk1_eq, ↓reduceIte]
          simp only [R, ofOmegaConcat, Set.mem_ofPred_eq, hk, ↓reduceDIte, hR1]
          rw [hwu k hku]
          refine ⟨rU (k + 1), hrUstep k hku, ?_⟩
          have hlen : k + 1 = u.length := by omega
          rw [hlen, hrUlen]
          exact hqf
      · obtain ⟨m, hmk, hk1⟩ := exists_cut_block hstrict (not_lt.mp hk)
        have hRk := hR_block m k hmk hk1
        have hjlt : k - cut m < (vs m).length := by rw [hcut_succ m] at hk1; omega
        have hw_k : w k = (vs m)[k - cut m] := by
          have heq : cut m + (k - cut m) = k := by omega
          simpa only [heq] using hwvs m (k - cut m) hjlt
        have hstep_v : rV m ((k - cut m) + 1) ∈ N.step (rV m (k - cut m)) (w k) := by
          rw [hw_k]
          exact hrVstep m (k - cut m) hjlt
        by_cases hnext : k + 1 < cut (m + 1)
        · have hne : k + 1 ≠ cut m := by omega
          have hRk1 : R (k + 1) = .inr (some (rV m ((k - cut m) + 1))) := by
            have h := hR_block m (k + 1) (by omega) hnext
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at h
            have hsub : k + 1 - cut m = (k - cut m) + 1 := by omega
            rwa [hsub] at h
          by_cases hkeq : k = cut m
          · have hRk' : R k = .inr none := by
              rw [hRk, ite_eq_left_of_eq_true _ _ (eq_true hkeq)]
            have hsub0 : k - cut m = 0 := by omega
            simp only [ofOmegaConcat, Set.mem_ofPred_eq, hRk', hRk1]
            exact ⟨rV m 0, hrV0 m, by simpa only [hsub0] using hstep_v⟩
          · have hRk' : R k = .inr (some (rV m (k - cut m))) := by
              rw [hRk, ite_eq_right_of_eq_false _ _ (eq_false hkeq)]
            simp only [ofOmegaConcat, Set.mem_ofPred_eq, hRk', hRk1]
            exact hstep_v
        · have hk1_eq : k + 1 = cut (m + 1) := by omega
          have hRk1 : R (k + 1) = .inr none := by
            have h := hR_block (m + 1) (k + 1) (by omega) (by have := hstrict (m + 1); omega)
            rwa [ite_eq_left_of_eq_true _ _ (eq_true hk1_eq)] at h
          have hlen_eq : (k - cut m) + 1 = (vs m).length := by rw [hcut_succ m] at hk1_eq; omega
          have hacc_v : rV m ((k - cut m) + 1) ∈ N.accept := hlen_eq ▸ hrVlen m
          by_cases hkeq : k = cut m
          · have hRk' : R k = .inr none := by
              rw [hRk, ite_eq_left_of_eq_true _ _ (eq_true hkeq)]
            have hsub0 : k - cut m = 0 := by omega
            simp only [ofOmegaConcat, Set.mem_ofPred_eq, hRk', hRk1]
            exact ⟨rV m 0, hrV0 m, rV m 1, by simpa only [hsub0] using hstep_v,
              by simpa only [hsub0] using hacc_v⟩
          · have hRk' : R k = .inr (some (rV m (k - cut m))) := by
              rw [hRk, ite_eq_right_of_eq_false _ _ (eq_false hkeq)]
            simp only [ofOmegaConcat, Set.mem_ofPred_eq, hRk', hRk1]
            exact ⟨rV m ((k - cut m) + 1), hstep_v, hacc_v⟩
    · refine ⟨cut K, by have := hge_cut K; omega, ?_⟩
      rw [hR_block K (cut K) le_rfl (hstrict K)]
      simp only [ofOmegaConcat, Set.mem_ofPred_eq, ↓reduceIte]

/-- Choueka's (1974) 2-flag intersection NBA on `Q₁ × Q₂ × Bool` (`2 * |Q₁| * |Q₂|` states). -/
@[expose] def BuchiAutomaton.inter {Q₁ Q₂ α : Type*}
    (A₁ : BuchiAutomaton Q₁ α) (A₂ : BuchiAutomaton Q₂ α) :
    BuchiAutomaton (Q₁ × Q₂ × Bool) α where
  init := {s | match s with
    | (q₁, q₂, b) => q₁ ∈ A₁.init ∧ q₂ ∈ A₂.init ∧ b = false}
  step s a := {s' | match s, s' with
    | (q₁, q₂, b), (q₁', q₂', b') =>
      q₁' ∈ A₁.step q₁ a ∧ q₂' ∈ A₂.step q₂ a ∧
      if b = false then
        (q₁ ∈ A₁.accept ∧ b' = true) ∨ (q₁ ∉ A₁.accept ∧ b' = false)
      else
        (q₂ ∈ A₂.accept ∧ b' = false) ∨ (q₂ ∉ A₂.accept ∧ b' = true)}
  accept := {s | match s with
    | (_, q₂, b) => b = true ∧ q₂ ∈ A₂.accept}

/-- Exact correctness and state count `2 * |Q₁| * |Q₂|` of Choueka's binary intersection NBA. -/
theorem BuchiAutomaton.inter_omegaLang_and_card {Q₁ Q₂ α : Type*} [Fintype Q₁] [Fintype Q₂]
    (A₁ : BuchiAutomaton Q₁ α) (A₂ : BuchiAutomaton Q₂ α) :
    (A₁.inter A₂).omegaLang = A₁.omegaLang ∩ A₂.omegaLang ∧
    Fintype.card (Q₁ × Q₂ × Bool) = 2 * Fintype.card Q₁ * Fintype.card Q₂ := by
  classical
  constructor
  · ext w
    constructor
    · rintro ⟨R, ⟨h0, hstep⟩, hinf⟩
      simp only [inter, Set.mem_ofPred_eq] at h0 hstep hinf
      let r₁ : ℕ → Q₁ := fun n => (R n).1
      let r₂ : ℕ → Q₂ := fun n => (R n).2.1
      let b : ℕ → Bool := fun n => (R n).2.2
      refine ⟨⟨r₁, ⟨h0.1, fun k => (hstep k).1⟩, fun N => ?_⟩,
        ⟨r₂, ⟨h0.2.1, fun k => (hstep k).2.1⟩, fun N => ?_⟩⟩
      · obtain ⟨m₁, hm₁, hbm₁, hacc₂⟩ := hinf N
        have hbm₁_next : b (m₁ + 1) = false := by
          have hs := (hstep m₁).2.2
          simp only [b] at hbm₁ hacc₂ ⊢
          simp only [hbm₁, Bool.true_eq_false, ↓reduceIte] at hs
          rcases hs with ⟨_, hnext⟩ | ⟨hnot, _⟩
          · exact hnext
          · exact (hnot hacc₂).elim
        obtain ⟨m₂, hm₂, hbm₂, _⟩ := hinf (m₁ + 1)
        have hflip : ∀ d : ℕ, b (m₁ + 1 + d) = false ∨
            ∃ t, m₁ + 1 ≤ t ∧ t < m₁ + 1 + d ∧ b t = false ∧ b (t + 1) = true := by
          intro d
          induction d with
          | zero => exact Or.inl hbm₁_next
          | succ d ih =>
            rcases ih with hfalse | hex
            · cases hnext : b (m₁ + 1 + d + 1)
              · exact Or.inl rfl
              · exact Or.inr ⟨m₁ + 1 + d, by omega, by omega, hfalse, hnext⟩
            · obtain ⟨t, ht1, ht2, hbt, hbt1⟩ := hex
              exact Or.inr ⟨t, ht1, by omega, hbt, hbt1⟩
        rcases hflip (m₂ - (m₁ + 1)) with hfalse | ⟨t, ht1, _, hbt, hbt1⟩
        · have heq : m₁ + 1 + (m₂ - (m₁ + 1)) = m₂ := by omega
          rw [heq] at hfalse
          exact (Bool.false_ne_true (hfalse.symm.trans hbm₂)).elim
        · have hs := (hstep t).2.2
          simp only [b] at hbt hbt1
          simp only [hbt, ↓reduceIte] at hs
          rcases hs with ⟨hacc₁, _⟩ | ⟨_, hfalse⟩
          · exact ⟨t, by omega, hacc₁⟩
          · exact (Bool.false_ne_true (hfalse.symm.trans hbt1)).elim
      · obtain ⟨k, hk, _, hacc₂⟩ := hinf N
        exact ⟨k, hk, hacc₂⟩
    · rintro ⟨⟨r₁, ⟨h10, h1step⟩, h1inf⟩, ⟨r₂, ⟨h20, h2step⟩, h2inf⟩⟩
      let nextB : ℕ → Bool → Bool := fun n flag =>
        if flag = false then decide (r₁ n ∈ A₁.accept) else !decide (r₂ n ∈ A₂.accept)
      let b : ℕ → Bool := Nat.rec false nextB
      have hb_step : ∀ n, b (n + 1) = nextB n (b n) := fun _ => rfl
      refine ⟨fun n => (r₁ n, r₂ n, b n), ⟨⟨h10, h20, rfl⟩, fun n => ?_⟩, fun N => ?_⟩
      · refine ⟨h1step n, h2step n, ?_⟩
        rw [hb_step n]
        dsimp only [nextB]
        cases hb : b n
        · simp only [↓reduceIte]
          by_cases ha : r₁ n ∈ A₁.accept
          · exact Or.inl ⟨ha, decide_eq_true ha⟩
          · exact Or.inr ⟨ha, decide_eq_false ha⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          by_cases ha : r₂ n ∈ A₂.accept
          · exact Or.inl ⟨ha, by simp only [decide_eq_true ha, Bool.not_true]⟩
          · exact Or.inr ⟨ha, by simp only [decide_eq_false ha, Bool.not_false]⟩
      · have htrue_ge : ∃ k₁ ≥ N, b k₁ = true := by
          cases hbN : b N
          · obtain ⟨t, htN, hacc₁⟩ := h1inf N
            have hwalk : ∀ d : ℕ, b (N + d) = false ∨ ∃ k₁ ≥ N, b k₁ = true := by
              intro d
              induction d with
              | zero => exact Or.inl hbN
              | succ d ih =>
                rcases ih with hf | hex
                · cases hb1 : b (N + d + 1)
                  · exact Or.inl rfl
                  · exact Or.inr ⟨N + d + 1, by omega, hb1⟩
                · exact Or.inr hex
            rcases hwalk (t - N) with hf | hex
            · have heq : N + (t - N) = t := by omega
              rw [heq] at hf
              refine ⟨t + 1, by omega, ?_⟩
              rw [hb_step t]
              simp only [nextB, hf, ↓reduceIte, decide_eq_true hacc₁]
            · exact hex
          · exact ⟨N, le_rfl, hbN⟩
        obtain ⟨k₁, hk₁N, hbk₁⟩ := htrue_ge
        obtain ⟨t, htk₁, hacc₂⟩ := h2inf k₁
        have hwalk2 : ∀ d : ℕ, b (k₁ + d) = true ∨
            ∃ k ≥ k₁, b k = true ∧ r₂ k ∈ A₂.accept := by
          intro d
          induction d with
          | zero => exact Or.inl hbk₁
          | succ d ih =>
            rcases ih with ht | hex
            · by_cases ha : r₂ (k₁ + d) ∈ A₂.accept
              · exact Or.inr ⟨k₁ + d, by omega, ht, ha⟩
              · left
                rw [← Nat.add_assoc, hb_step (k₁ + d)]
                simp only [nextB, ht, Bool.true_eq_false, ↓reduceIte, decide_eq_false ha,
                  Bool.not_false]
            · exact Or.inr hex
        rcases hwalk2 (t - k₁) with ht | ⟨k, hk, hbk, hacc⟩
        · have heq : k₁ + (t - k₁) = t := by omega
          rw [heq] at ht
          exact ⟨t, le_trans hk₁N htk₁, ht, hacc₂⟩
        · exact ⟨k, le_trans hk₁N hk, hbk, hacc⟩
  · simp only [Fintype.card_prod, Fintype.card_bool]
    rw [Nat.mul_comm (Fintype.card Q₂) 2, ← Nat.mul_assoc, Nat.mul_comm (Fintype.card Q₁) 2]

private theorem exists_short_stepWord {Q α : Type*} [Fintype Q]
    (step : Q → α → Set Q) {q₀ qf : Q} {u : List α} (h : StepWord step q₀ u qf) :
    ∃ u' : List α, u'.length < Fintype.card Q ∧ StepWord step q₀ u' qf := by
  classical
  have hex : ∃ n : ℕ, ∃ u' : List α, u'.length = n ∧ StepWord step q₀ u' qf :=
    ⟨u.length, u, rfl, h⟩
  let n := Nat.find hex
  obtain ⟨u', hu'len, hu'step⟩ := Nat.find_spec hex
  refine ⟨u', ?_, hu'step⟩
  by_contra hge
  have hlt : Fintype.card Q < Fintype.card (Fin (u'.length + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨r, hr0, hrlen, hrstep⟩ := (stepWord_iff_exists_run step q₀ u' qf).mp hu'step
  let f : Fin (u'.length + 1) → Q := fun i => r i.val
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hpair : ∃ a b : Fin (u'.length + 1), a.val < b.val ∧ r a.val = r b.val := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h2
    · exact ⟨i, j, h1, hfeq⟩
    · exact ⟨j, i, h2, hfeq.symm⟩
  obtain ⟨a, b, hab, hrab⟩ := hpair
  let u'' : List α := u'.take a.val ++ u'.drop b.val
  have hu''len : u''.length < n := by
    simp only [u'', List.length_append, List.length_take, List.length_drop]
    omega
  have hu''step : StepWord step q₀ u'' qf := by
    rw [stepWord_iff_exists_run]
    let r' : ℕ → Q := fun k => if k < a.val then r k else r (b.val + (k - a.val))
    refine ⟨r', ?_, ?_, fun k hk => ?_⟩
    · by_cases ha0 : 0 < a.val
      · simp only [r', ha0, ↓reduceIte, hr0]
      · have ha : a.val = 0 := by omega
        simp only [r', ha, lt_irrefl, ↓reduceIte, Nat.sub_zero, Nat.add_zero, ← hrab, hr0]
    · have hlen'' : u''.length = a.val + (u'.length - b.val) := by
        simp only [u'', List.length_append, List.length_take, List.length_drop]
        omega
      have hnot : ¬ u''.length < a.val := by omega
      simp only [r', hnot, ↓reduceIte]
      have heq : b.val + (u''.length - a.val) = u'.length := by omega
      rw [heq, hrlen]
    · have htake_len : (u'.take a.val).length = a.val := by
        simp only [List.length_take]
        omega
      by_cases hk1 : k < a.val
      · have hget : u''[k] = u'[k]'(by omega) := by
          simp only [u'']
          rw [List.getElem_append_left (by omega), List.getElem_take]
        rw [hget]
        by_cases hk2 : k + 1 < a.val
        · simp only [r', hk1, hk2, ↓reduceIte]
          exact hrstep k (by omega)
        · have hka : k + 1 = a.val := by omega
          simp only [r', hk1, hk2, ↓reduceIte]
          rw [hka, Nat.sub_self, Nat.add_zero, ← hrab, ← hka]
          exact hrstep k (by omega)
      · have hnot1 : ¬ k + 1 < a.val := by omega
        simp only [r', hk1, hnot1, ↓reduceIte]
        have hget : u''[k] = u'[b.val + (k - a.val)]'(by
            simp only [u'', List.length_append, List.length_take, List.length_drop] at hk
            omega) := by
          simp only [u'']
          rw [List.getElem_append_right (by omega)]
          simp only [List.getElem_drop, htake_len]
        rw [hget]
        have hsub : b.val + (k + 1 - a.val) = b.val + (k - a.val) + 1 := by omega
        rw [hsub]
        exact hrstep (b.val + (k - a.val)) (by
          simp only [u'', List.length_append, List.length_take, List.length_drop] at hk
          omega)
  exact Nat.find_min hex hu''len ⟨u'', rfl, hu''step⟩

private theorem lassoWord_mem_of_stepWord {Q α : Type*} (A : BuchiAutomaton Q α)
    {q₀ qf : Q} (hq₀ : q₀ ∈ A.init) (hqf : qf ∈ A.accept)
    {u v : List α} (hv : v ≠ [])
    (hu : StepWord A.step q₀ u qf) (hvstep : StepWord A.step qf v qf) :
    lassoWord u v hv ∈ A.omegaLang := by
  obtain ⟨rU, hrU0, hrUlen, hrUstep⟩ := (stepWord_iff_exists_run A.step q₀ u qf).mp hu
  obtain ⟨rV, hrV0, hrVlen, hrVstep⟩ := (stepWord_iff_exists_run A.step qf v qf).mp hvstep
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  let r : ℕ → Q := fun k =>
    if k < u.length then rU k else rV ((k - u.length) % v.length)
  refine ⟨r, ⟨?_, fun k => ?_⟩, fun N => ?_⟩
  · by_cases h0 : 0 < u.length
    · simp only [r, h0, ↓reduceIte, hrU0]
      exact hq₀
    · have hu0 : u.length = 0 := by omega
      simp only [r, hu0, lt_irrefl, ↓reduceIte, Nat.sub_zero, Nat.zero_mod, hrV0]
      have heq : q₀ = qf := hrU0.symm.trans (hu0 ▸ hrUlen)
      exact heq ▸ hq₀
  · by_cases hk : k < u.length
    · have hget : lassoWord u v hv k = u[k] := by
        simp only [lassoWord, prependWord, hk, ↓reduceDIte]
      rw [hget]
      by_cases hk1 : k + 1 < u.length
      · simp only [r, hk, hk1, ↓reduceIte]
        exact hrUstep k hk
      · have hku : k + 1 = u.length := by omega
        simp only [r, hk, hk1, ↓reduceIte]
        rw [hku, Nat.sub_self, Nat.zero_mod, hrV0, ← hrUlen, ← hku]
        exact hrUstep k hk
    · have hk1 : ¬ k + 1 < u.length := by omega
      have hget : lassoWord u v hv k =
          v[(k - u.length) % v.length]'(Nat.mod_lt _ hvpos) := by
        simp only [lassoWord, prependWord, cycleWord, hk, ↓reduceDIte]
      rw [hget]
      simp only [r, hk, hk1, ↓reduceIte]
      let d := (k - u.length) % v.length
      have hd : d < v.length := Nat.mod_lt _ hvpos
      have hmod : (k + 1 - u.length) % v.length = (d + 1) % v.length := by
        have heq : k + 1 - u.length = (k - u.length) + 1 := by omega
        rw [heq]
        simp only [d, Nat.mod_add_mod]
      rw [hmod]
      by_cases hd1 : d + 1 < v.length
      · rw [Nat.mod_eq_of_lt hd1]
        exact hrVstep d hd
      · have hdlen : d + 1 = v.length := by omega
        rw [hdlen, Nat.mod_self, hrV0]
        have hs := hrVstep d hd
        rw [hdlen, hrVlen] at hs
        exact hs
  · refine ⟨u.length + N * v.length, by
      have : N ≤ N * v.length := Nat.le_mul_of_pos_right N hvpos
      omega, ?_⟩
    have hnot : ¬ u.length + N * v.length < u.length := by omega
    simp only [r, hnot, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_mod_left, hrV0]
    exact hqf

private theorem exists_lasso_stepWords_of_nonempty {Q α : Type*} [Fintype Q]
    (A : BuchiAutomaton Q α) (h : A.omegaLang.Nonempty) :
    ∃ (q₀ qf : Q) (u v : List α), q₀ ∈ A.init ∧ qf ∈ A.accept ∧ v ≠ [] ∧
      u.length < Fintype.card Q ∧ v.length ≤ Fintype.card Q ∧
      StepWord A.step q₀ u qf ∧ StepWord A.step qf v qf := by
  obtain ⟨w, r, ⟨h0, hstep⟩, hinf⟩ := h
  obtain ⟨qf, hqinf, hqf⟩ := (visitsInf_iff_infSet_inter r A.accept).mp hinf
  obtain ⟨i₁, _, hi₁⟩ := hqinf 0
  obtain ⟨i₂, hi₂ge, hi₂⟩ := hqinf (i₁ + 1)
  let u₀ : List α := List.ofFn (fun i : Fin i₁ => w i.val)
  have hu₀ : StepWord A.step (r 0) u₀ qf := by
    rw [stepWord_iff_exists_run]
    refine ⟨r, rfl, ?_, fun i hi => ?_⟩
    · simp only [u₀, List.length_ofFn, hi₁]
    · simp only [u₀, List.getElem_ofFn]
      exact hstep i
  obtain ⟨u, hulen, hustep⟩ := exists_short_stepWord A.step hu₀
  let v₁₀ : List α := List.ofFn (fun j : Fin (i₂ - (i₁ + 1)) => w (i₁ + 1 + j.val))
  have hv₁₀ : StepWord A.step (r (i₁ + 1)) v₁₀ qf := by
    rw [stepWord_iff_exists_run]
    refine ⟨fun j => r (i₁ + 1 + j), rfl, ?_, fun j hj => ?_⟩
    · simp only [v₁₀, List.length_ofFn]
      have heq : i₁ + 1 + (i₂ - (i₁ + 1)) = i₂ := by omega
      rw [heq, hi₂]
    · simp only [v₁₀, List.getElem_ofFn]
      simpa only [Nat.add_assoc] using hstep (i₁ + 1 + j)
  obtain ⟨v₁, hv₁len, hv₁step⟩ := exists_short_stepWord A.step hv₁₀
  refine ⟨r 0, qf, u, w i₁ :: v₁, h0, hqf, List.cons_ne_nil _ _, hulen, ?_, hustep, ?_⟩
  · simp only [List.length_cons]
    omega
  · exact ⟨r (i₁ + 1), hi₁ ▸ hstep i₁, hv₁step⟩

/-- Sharp bounded lasso emptiness theorem: a finite NBA is nonempty iff it accepts a lasso word
`u ++ v^ω` with `|u| ≤ |Q|` and `1 ≤ |v| ≤ max |Q| 1`. -/
theorem BuchiAutomaton.nonempty_iff_bounded_lasso {Q α : Type*} [Fintype Q]
    (A : BuchiAutomaton Q α) :
    A.omegaLang.Nonempty ↔
      ∃ (u v : List α) (hv : v ≠ []),
        u.length ≤ Fintype.card Q ∧ v.length ≤ max (Fintype.card Q) 1 ∧
        lassoWord u v hv ∈ A.omegaLang := by
  constructor
  · intro hne
    obtain ⟨q₀, qf, u, v, hq₀, hqf, hv, hulen, hvlen, hustep, hvstep⟩ :=
      exists_lasso_stepWords_of_nonempty A hne
    exact ⟨u, v, hv, le_of_lt hulen, le_trans hvlen (le_max_left _ _),
      lassoWord_mem_of_stepWord A hq₀ hqf hv hustep hvstep⟩
  · rintro ⟨u, v, hv, _, _, hmem⟩
    exact ⟨lassoWord u v hv, hmem⟩

/-- Bounded-step forward reachability closure of `S` in `A`. -/
@[expose] def BuchiAutomaton.reachIn {Q α : Type*} [Fintype Q] [DecidableEq Q] [Fintype α]
    (A : BuchiAutomaton Q α) [∀ q a, DecidablePred (· ∈ A.step q a)] :
    ℕ → Finset Q → Finset Q
  | 0, S => S
  | m + 1, S =>
    let R := A.reachIn m S
    R ∪ univ.filter fun q' => ∃ q ∈ R, ∃ a : α, q' ∈ A.step q a

private theorem mem_reachIn_iff {Q α : Type*} [Fintype Q] [DecidableEq Q] [Fintype α]
    (A : BuchiAutomaton Q α) [∀ q a, DecidablePred (· ∈ A.step q a)]
    (m : ℕ) (S : Finset Q) (q' : Q) :
    q' ∈ A.reachIn m S ↔ ∃ q ∈ S, ∃ u : List α, u.length ≤ m ∧ StepWord A.step q u q' := by
  induction m generalizing q' with
  | zero =>
    simp only [BuchiAutomaton.reachIn, Nat.le_zero]
    constructor
    · intro hq'
      exact ⟨q', hq', [], rfl, rfl⟩
    · rintro ⟨q, hqS, u, hu, hstep⟩
      have hnil : u = [] := List.eq_nil_of_length_eq_zero hu
      subst hnil
      exact hstep ▸ hqS
  | succ m ih =>
    simp only [BuchiAutomaton.reachIn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (hprev | ⟨q₁, hq₁, a, hstep1⟩)
      · obtain ⟨q, hqS, u, hulen, hstep⟩ := (ih q').mp hprev
        exact ⟨q, hqS, u, Nat.le_succ_of_le hulen, hstep⟩
      · obtain ⟨q, hqS, u, hulen, hstep⟩ := (ih q₁).mp hq₁
        refine ⟨q, hqS, u ++ [a], ?_, stepWord_append A.step |>.mpr ⟨q₁, hstep, ⟨q', hstep1, rfl⟩⟩⟩
        simp only [List.length_append, List.length_singleton]
        omega
    · rintro ⟨q, hqS, u, hulen, hstep⟩
      by_cases hle : u.length ≤ m
      · exact Or.inl ((ih q').mpr ⟨q, hqS, u, hle, hstep⟩)
      · rcases List.eq_nil_or_concat u with rfl | ⟨u₀, a, rfl⟩
        · simp only [List.length_nil] at hle
          omega
        · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hulen
          obtain ⟨q₁, hu₀, ha⟩ := (stepWord_append A.step).mp (by simpa only [List.concat_eq_append]
            using hstep)
          obtain ⟨q₂, hq₂, hq₂eq⟩ := ha
          subst hq₂eq
          exact Or.inr ⟨q₁, (ih q₁).mpr ⟨q, hqS, u₀, by omega, hu₀⟩, a, hq₂⟩

/-- Computable Boolean lasso-emptiness decision procedure for a finite NBA. -/
@[expose] def BuchiAutomaton.decideNonempty {Q α : Type*} [Fintype Q] [DecidableEq Q] [Fintype α]
    (A : BuchiAutomaton Q α) [DecidablePred (· ∈ A.init)] [DecidablePred (· ∈ A.accept)]
    [∀ q a, DecidablePred (· ∈ A.step q a)] : Bool :=
  let initR := A.reachIn (Fintype.card Q) (univ.filter (· ∈ A.init))
  decide <| ∃ qf ∈ initR, qf ∈ A.accept ∧
    qf ∈ A.reachIn (Fintype.card Q) (univ.filter fun q₁ => ∃ a : α, q₁ ∈ A.step qf a)

/-- Exact soundness and completeness of `BuchiAutomaton.decideNonempty`. -/
theorem BuchiAutomaton.decideNonempty_eq_true_iff {Q α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype α] (A : BuchiAutomaton Q α) [DecidablePred (· ∈ A.init)]
    [DecidablePred (· ∈ A.accept)] [∀ q a, DecidablePred (· ∈ A.step q a)] :
    A.decideNonempty = true ↔ A.omegaLang.Nonempty := by
  simp only [BuchiAutomaton.decideNonempty, decide_eq_true_eq, mem_reachIn_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨qf, ⟨q₀, hq₀, u, _, hustep⟩, hqf, ⟨q₁, ⟨a, hq₁⟩, v₁, _, hv₁step⟩⟩
    exact ⟨lassoWord u (a :: v₁) (List.cons_ne_nil _ _),
      lassoWord_mem_of_stepWord A hq₀ hqf (List.cons_ne_nil _ _) hustep ⟨q₁, hq₁, hv₁step⟩⟩
  · intro hne
    obtain ⟨q₀, qf, u, v, hq₀, hqf, hv, hulen, hvlen, hustep, hvstep⟩ :=
      exists_lasso_stepWords_of_nonempty A hne
    cases v with
    | nil => exact (hv rfl).elim
    | cons a v₁ =>
      obtain ⟨q₁, hq₁, hv₁step⟩ := hvstep
      simp only [List.length_cons] at hvlen
      exact ⟨qf, ⟨q₀, hq₀, u, le_of_lt hulen, hustep⟩, hqf,
        ⟨q₁, ⟨a, hq₁⟩, v₁, by omega, hv₁step⟩⟩

end Cslib.Automata.Omega
