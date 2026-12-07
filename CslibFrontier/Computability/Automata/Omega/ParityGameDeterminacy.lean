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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite Parity Games: Zielonka Positional Determinacy and Jurdziński Small Progress Measures

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of finite two-player turn-based infinite-duration max-parity games:

1. **Arenas, Strategies & Duality:** Sink-free arenas `ParityGame V`, `EvenWinsPlay`/`OddWinsPlay`,
   polarity-flipping `G.dual` (with `instDecidableRelDualAdj`), history-dependent vs positional
   strategies, and winning regions `winEven`/`winOdd`.
2. **Emerson–Jutla & McNaughton–Zielonka Uniform Positional Determinacy:** Exact partition
   `V = G.winEven ⊔ G.winOdd` with uniform positional winning strategies against all
   history-dependent opponent strategies ([EmersonJutla1991], [Mostowski1991], [McNaughton1993],
   [Zielonka1998]), paired with executable `ParityGame.zielonkaEven`.
3. **Jurdziński Small Parity Progress Measures & `NP ∩ coNP` Certificates:** Reverse-lex
   `ProgStep`/`progStepBool`, sharp odd-priority vertex bounds, strategy certificates, and
   computable polynomial-bit verifiers `verifyEvenCert`/`verifyOddCert` ([Jurdzinski1998],
   [Jurdzinski2000]).

## Main definitions

* `Cslib.Automata.Omega.ParityGame`: sink-free finite max-parity game arena.
* `Cslib.Automata.Omega.ParityGame.zielonkaOn`, `Cslib.Automata.Omega.ParityGame.zielonkaEven`:
  computable McNaughton–Zielonka recursive attractor solver.
* `Cslib.Automata.Omega.ProgStep`, `Cslib.Automata.Omega.progStepBool`,
  `Cslib.Automata.Omega.SmallMeasure`, `Cslib.Automata.Omega.ParityGame.IsSmallProgressMeasure`,
  `Cslib.Automata.Omega.ParityGame.verifyEvenCert`,
  `Cslib.Automata.Omega.ParityGame.verifyOddCert`: Jurdziński small progress measures and
  polynomial-bit Boolean verifiers.

## Main results

* `Cslib.Automata.Omega.ParityGame.evenWinsPlay_iff_limSup_and_not_odd`: finite-arena
  `limSupPrio` characterization and complementary winning conditions.
* `Cslib.Automata.Omega.ParityGame.positional_determinacy`: Emerson–Jutla / McNaughton–Zielonka
  uniform positional determinacy against arbitrary history-dependent opponent strategies.
* `Cslib.Automata.Omega.ParityGame.mem_zielonkaEven_iff`: exact soundness and completeness of
  the executable Zielonka solver.
* `Cslib.Automata.Omega.ParityGame.mem_winEven_iff_smallProgressMeasure`,
  `Cslib.Automata.Omega.ParityGame.posWinsEvenFrom_iff_strategyMeasure`: Jurdziński small
  progress measure and local strategy-verification characterizations.
* `Cslib.Automata.Omega.ParityGame.witness_certificate_dichotomy`: `NP ∩ coNP` short-certificate
  dichotomy with `|V| * (h * ⌈log₂(|V| + 1)⌉ + 1)` bit-length ceiling.

## References

* [EmersonJutla1991]
* [Mostowski1991]
* [McNaughton1993]
* [Zielonka1998]
* [Jurdzinski1998]
* [Jurdzinski2000]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Automata.Omega

open Finset

/-! ### Part 1: Sink-free parity game arenas, plays, duality, and strategies -/

/-- Two-player turn-based infinite-duration max-parity game on a sink-free arena `V`
(`owner = true` for Player Even, `owner = false` for Player Odd). -/
structure ParityGame (V : Type*) where
  /-- Legal directed move relation `adj u v`. -/
  adj : V → V → Prop
  /-- Every vertex has at least one legal outgoing move. -/
  sinkFree : ∀ u : V, ∃ v : V, adj u v
  /-- Vertex controller: `true` = Player Even, `false` = Player Odd. -/
  owner : V → Bool
  /-- Nonnegative integer priority of each vertex (max-infinitely-often convention). -/
  prio : V → ℕ

/-- Arbitrary history-dependent strategy mapping each nonempty play prefix to a next vertex. -/
abbrev HistStrategy (V : Type*) : Type _ := {l : List V // l ≠ []} → V

/-- Positional (memoryless) strategy mapping the current vertex directly to a next vertex. -/
abbrev PosStrategy (V : Type*) : Type _ := V → V

/-- Embed a positional strategy as a history-dependent strategy reading only the last vertex. -/
@[expose] def PosStrategy.toHist {V : Type*} (σ : PosStrategy V) : HistStrategy V :=
  fun h => σ (h.val.getLast h.property)

namespace ParityGame

/-- Player Even wins `π` when the maximum infinitely-occurring priority is even. -/
@[expose] def EvenWinsPlay {V : Type*} (G : ParityGame V) (π : ℕ → V) : Prop :=
  ∃ p : ℕ, Even p ∧ (∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = p) ∧ ∃ N : ℕ, ∀ k ≥ N, G.prio (π k) ≤ p

/-- Player Odd wins `π` when the maximum infinitely-occurring priority is odd. -/
@[expose] def OddWinsPlay {V : Type*} (G : ParityGame V) (π : ℕ → V) : Prop :=
  ∃ p : ℕ, Odd p ∧ (∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = p) ∧ ∃ N : ℕ, ∀ k ≥ N, G.prio (π k) ≤ p

open scoped Classical in
/-- Maximum priority occurring infinitely often along `π` in a finite parity game. -/
@[expose] noncomputable def limSupPrio {V : Type*} [Fintype V] (G : ParityGame V)
    (π : ℕ → V) : ℕ :=
  (univ.filter fun v : V => ∀ N : ℕ, ∃ k ≥ N, π k = v).sup G.prio

private theorem limSupPrio_spec {V : Type*} [Fintype V] (G : ParityGame V) (π : ℕ → V) :
    (∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = G.limSupPrio π) ∧
    ∃ N : ℕ, ∀ k ≥ N, G.prio (π k) ≤ G.limSupPrio π := by
  classical
  let infSet : Finset V := univ.filter fun v : V => ∀ N : ℕ, ∃ k ≥ N, π k = v
  have hfinBound : ∃ N₀ : ℕ, ∀ k ≥ N₀, π k ∈ infSet := by
    let finSet : Finset V := univ \ infSet
    have hex : ∀ v : V, ∃ M : ℕ, v ∈ finSet → ∀ k ≥ M, π k ≠ v := by
      intro v
      by_cases hv : v ∈ finSet
      · have hnot : ¬ ∀ N : ℕ, ∃ k ≥ N, π k = v := by
          intro h
          exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, h⟩)
        push Not at hnot
        obtain ⟨M, hM⟩ := hnot
        exact ⟨M, fun _ => hM⟩
      · exact ⟨0, fun h => absurd h hv⟩
    choose bound hbound using hex
    refine ⟨finSet.sup bound, fun k hk => ?_⟩
    by_contra hnot
    have hmem : π k ∈ finSet := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
    exact hbound (π k) hmem k (le_trans (le_sup hmem) hk) rfl
  obtain ⟨N₀, hN₀⟩ := hfinBound
  have hne : infSet.Nonempty := ⟨π N₀, hN₀ N₀ le_rfl⟩
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := exists_mem_eq_sup infSet hne G.prio
  refine ⟨fun N => ?_, N₀, fun k hk => le_sup (f := G.prio) (hN₀ k hk)⟩
  obtain ⟨k, hkN, hkv⟩ := (mem_filter.mp hv₀).2 N
  refine ⟨k, hkN, ?_⟩
  rw [hkv, ← hv₀_eq]
  rfl

private theorem eq_limSupPrio_of_spec {V : Type*} [Fintype V] (G : ParityGame V) (π : ℕ → V)
    {p : ℕ} (hinf : ∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = p)
    (hbd : ∃ N : ℕ, ∀ k ≥ N, G.prio (π k) ≤ p) :
    p = G.limSupPrio π := by
  obtain ⟨hinf', N₀, hbd'⟩ := G.limSupPrio_spec π
  obtain ⟨N₁, hbd₁⟩ := hbd
  obtain ⟨k₁, hk₁, hpk₁⟩ := hinf N₀
  obtain ⟨k₂, hk₂, hpk₂⟩ := hinf' N₁
  have hle1 : p ≤ G.limSupPrio π := hpk₁ ▸ hbd' k₁ hk₁
  have hle2 : G.limSupPrio π ≤ p := hpk₂ ▸ hbd₁ k₂ hk₂
  omega

/-- On a finite arena, `EvenWinsPlay` holds iff `Even (G.limSupPrio π)` iff `¬ G.OddWinsPlay π`. -/
theorem evenWinsPlay_iff_limSup_and_not_odd {V : Type*} [Fintype V] (G : ParityGame V)
    (π : ℕ → V) :
    (G.EvenWinsPlay π ↔ Even (G.limSupPrio π)) ∧
    (G.OddWinsPlay π ↔ Odd (G.limSupPrio π)) ∧
    (G.EvenWinsPlay π ↔ ¬ G.OddWinsPlay π) := by
  obtain ⟨hinf, hbd⟩ := G.limSupPrio_spec π
  have hpred : ∀ P : ℕ → Prop,
      (∃ p : ℕ, P p ∧ (∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = p) ∧
        ∃ N : ℕ, ∀ k ≥ N, G.prio (π k) ≤ p) ↔ P (G.limSupPrio π) := by
    intro P
    constructor
    · rintro ⟨p, hp, hi, hb⟩
      rwa [← G.eq_limSupPrio_of_spec π hi hb]
    · intro h
      exact ⟨G.limSupPrio π, h, hinf, hbd⟩
  have hE : G.EvenWinsPlay π ↔ Even (G.limSupPrio π) := hpred Even
  have hO : G.OddWinsPlay π ↔ Odd (G.limSupPrio π) := hpred Odd
  exact ⟨hE, hO, by rw [hE, hO, Nat.not_odd_iff_even]⟩

/-- Dual parity game swapping player owners and shifting all priorities by `+ 1`. -/
@[expose] def dual {V : Type*} (G : ParityGame V) : ParityGame V where
  adj := G.adj
  sinkFree := G.sinkFree
  owner v := !G.owner v
  prio v := G.prio v + 1

instance instDecidableRelDualAdj {V : Type*} (G : ParityGame V) [DecidableRel G.adj] :
    DecidableRel G.dual.adj := ‹DecidableRel G.adj›

/-- In `G.dual`, Player Even wins a play `π` iff Player Odd wins `π` in `G`. -/
@[simp] theorem dual_evenWinsPlay_iff {V : Type*} (G : ParityGame V) (π : ℕ → V) :
    G.dual.EvenWinsPlay π ↔ G.OddWinsPlay π := by
  constructor
  · rintro ⟨p, hp, hinf, N, hbd⟩
    obtain ⟨k, _, hpk⟩ := hinf 0
    have hp1 : 1 ≤ p := by
      simp only [dual] at hpk
      omega
    refine ⟨p - 1, ?_, fun M => ?_, N, fun j hj => ?_⟩
    · rcases hp with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    · obtain ⟨j, hj, hpj⟩ := hinf M
      refine ⟨j, hj, ?_⟩
      simp only [dual] at hpj
      omega
    · have := hbd j hj
      simp only [dual] at this
      omega
  · rintro ⟨p, hp, hinf, N, hbd⟩
    refine ⟨p + 1, ?_, fun M => ?_, N, fun j hj => ?_⟩
    · rcases hp with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩
    · obtain ⟨j, hj, hpj⟩ := hinf M
      exact ⟨j, hj, by simp only [dual, hpj]⟩
    · have := hbd j hj
      simp only [dual]
      omega

private theorem evenWinsPlay_shift_iff {V : Type*} (G : ParityGame V) (π : ℕ → V) (d : ℕ) :
    G.EvenWinsPlay (fun k => π (d + k)) ↔ G.EvenWinsPlay π := by
  constructor
  · rintro ⟨p, hp, hinf, N, hbd⟩
    refine ⟨p, hp, fun M => ?_, d + N, fun k hk => ?_⟩
    · obtain ⟨k, hk, hpk⟩ := hinf M
      exact ⟨d + k, by omega, hpk⟩
    · have h1 := hbd (k - d) (by omega)
      dsimp only at h1
      have heq : d + (k - d) = k := by omega
      rwa [heq] at h1
  · rintro ⟨p, hp, hinf, N, hbd⟩
    refine ⟨p, hp, fun M => ?_, N, fun k hk => hbd (d + k) (by omega)⟩
    obtain ⟨k, hk, hpk⟩ := hinf (d + M)
    have heq : d + (k - d) = k := by omega
    refine ⟨k - d, by omega, ?_⟩
    dsimp only
    rwa [heq]

private theorem oddWinsPlay_shift_iff {V : Type*} (G : ParityGame V) (π : ℕ → V) (d : ℕ) :
    G.OddWinsPlay (fun k => π (d + k)) ↔ G.OddWinsPlay π := by
  rw [← G.dual_evenWinsPlay_iff, ← G.dual_evenWinsPlay_iff]
  exact G.dual.evenWinsPlay_shift_iff π d

/-- A history-dependent strategy `σ` is legal for `plr` when all `plr`-moves follow `G.adj`. -/
@[expose] def IsLegalHist {V : Type*} (G : ParityGame V) (plr : Bool)
    (σ : HistStrategy V) : Prop :=
  ∀ h : {l : List V // l ≠ []},
    G.owner (h.val.getLast h.property) = plr → G.adj (h.val.getLast h.property) (σ h)

/-- A positional strategy `σ` is legal for `plr` if `G.adj u (σ u)` on all `plr`-vertices. -/
@[expose] def IsLegalPos {V : Type*} (G : ParityGame V) (plr : Bool)
    (σ : PosStrategy V) : Prop :=
  ∀ u : V, G.owner u = plr → G.adj u (σ u)

private theorem isLegalHist_toHist {V : Type*} {G : ParityGame V} {plr : Bool}
    {σ : PosStrategy V} (hσ : G.IsLegalPos plr σ) : G.IsLegalHist plr σ.toHist :=
  fun h ho => hσ (h.val.getLast h.property) ho

/-- Nonempty play prefix of length `k + 1` generated from `v₀` by `σ` (Even) and `τ` (Odd). -/
@[expose] def playPrefix {V : Type*} (G : ParityGame V) (σ τ : HistStrategy V) (v₀ : V) :
    ℕ → {l : List V // l ≠ []}
  | 0 => ⟨[v₀], List.cons_ne_nil v₀ []⟩
  | k + 1 =>
    let prev := G.playPrefix σ τ v₀ k
    let last := prev.val.getLast prev.property
    let nxt := if G.owner last = true then σ prev else τ prev
    ⟨prev.val ++ [nxt], List.append_ne_nil_of_right_ne_nil prev.val (List.cons_ne_nil nxt [])⟩

/-- Infinite play induced from initial vertex `v₀` by `σ` (Even) and `τ` (Odd). -/
@[expose] def playOf {V : Type*} (G : ParityGame V) (σ τ : HistStrategy V) (v₀ : V) (k : ℕ) : V :=
  let p := G.playPrefix σ τ v₀ k
  p.val.getLast p.property

private theorem playOf_zero {V : Type*} (G : ParityGame V) (σ τ : HistStrategy V) (v₀ : V) :
    G.playOf σ τ v₀ 0 = v₀ := rfl

/-- One-step recurrence for the infinite play `G.playOf σ τ v₀`. -/
theorem playOf_succ {V : Type*} (G : ParityGame V) (σ τ : HistStrategy V) (v₀ : V)
    (k : ℕ) :
    G.playOf σ τ v₀ (k + 1) =
      if G.owner (G.playOf σ τ v₀ k) = true then σ (G.playPrefix σ τ v₀ k)
      else τ (G.playPrefix σ τ v₀ k) := by
  simp only [playOf, playPrefix, List.getLast_append_singleton]
  rfl

private theorem playPrefix_succ_of_eq {V : Type*} (G₁ G₂ : ParityGame V)
    (σ₁ τ₁ σ₂ τ₂ : HistStrategy V) (v₁ v₂ : V) (k : ℕ)
    (hprev : G₁.playPrefix σ₁ τ₁ v₁ k = G₂.playPrefix σ₂ τ₂ v₂ k)
    (hnxt :
      (if G₁.owner ((G₁.playPrefix σ₁ τ₁ v₁ k).val.getLast
            (G₁.playPrefix σ₁ τ₁ v₁ k).property) = true
       then σ₁ (G₁.playPrefix σ₁ τ₁ v₁ k) else τ₁ (G₁.playPrefix σ₁ τ₁ v₁ k)) =
      (if G₂.owner ((G₂.playPrefix σ₂ τ₂ v₂ k).val.getLast
            (G₂.playPrefix σ₂ τ₂ v₂ k).property) = true
       then σ₂ (G₂.playPrefix σ₂ τ₂ v₂ k) else τ₂ (G₂.playPrefix σ₂ τ₂ v₂ k))) :
    G₁.playPrefix σ₁ τ₁ v₁ (k + 1) = G₂.playPrefix σ₂ τ₂ v₂ (k + 1) := by
  apply Subtype.ext
  dsimp only [playPrefix]
  rw [hnxt, hprev]

/-- Every transition along a play induced by legal strategies follows `G.adj`. -/
theorem playOf_adj {V : Type*} (G : ParityGame V) {σ τ : HistStrategy V}
    (hσ : G.IsLegalHist true σ) (hτ : G.IsLegalHist false τ) (v₀ : V) (k : ℕ) :
    G.adj (G.playOf σ τ v₀ k) (G.playOf σ τ v₀ (k + 1)) := by
  rw [playOf_succ]
  cases ho : G.owner (G.playOf σ τ v₀ k)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hτ (G.playPrefix σ τ v₀ k) ho
  · simp only [↓reduceIte]
    exact hσ (G.playPrefix σ τ v₀ k) ho

private theorem dual_playPrefix {V : Type*} (G : ParityGame V) (σ τ : HistStrategy V) (v₀ : V) :
    ∀ k : ℕ, G.dual.playPrefix τ σ v₀ k = G.playPrefix σ τ v₀ k
  | 0 => rfl
  | k + 1 => by
    have ih := G.dual_playPrefix σ τ v₀ k
    refine playPrefix_succ_of_eq G.dual G τ σ σ τ v₀ v₀ k ih ?_
    rw [ih]
    dsimp only [dual]
    have hbool : ∀ (b : Bool) (x y : V),
        (if (!b) = true then y else x) = (if b = true then x else y) := by
      intro b x y
      cases b <;> rfl
    exact hbool _ _ _

private theorem dual_playOf {V : Type*} (G : ParityGame V) (σ τ : HistStrategy V) (v₀ : V) :
    G.dual.playOf τ σ v₀ = G.playOf σ τ v₀ := by
  funext k
  simp only [playOf, G.dual_playPrefix]

/-- Positional strategy `σ` wins for Even from `v₀` against all history-dependent Odd strategies. -/
@[expose] def PosWinsEvenFrom {V : Type*} (G : ParityGame V) (σ : PosStrategy V) (v₀ : V) : Prop :=
  G.IsLegalPos true σ ∧
    ∀ τ : HistStrategy V, G.IsLegalHist false τ → G.EvenWinsPlay (G.playOf σ.toHist τ v₀)

/-- Positional strategy `τ` wins for Odd from `v₀` against all history-dependent Even strategies. -/
@[expose] def PosWinsOddFrom {V : Type*} (G : ParityGame V) (τ : PosStrategy V) (v₀ : V) : Prop :=
  G.IsLegalPos false τ ∧
    ∀ σ : HistStrategy V, G.IsLegalHist true σ → G.OddWinsPlay (G.playOf σ τ.toHist v₀)

/-- Player Even's winning region (over arbitrary history-dependent strategies). -/
@[expose] def winEven {V : Type*} (G : ParityGame V) : Set V :=
  {v₀ | ∃ σ : HistStrategy V, G.IsLegalHist true σ ∧
    ∀ τ : HistStrategy V, G.IsLegalHist false τ → G.EvenWinsPlay (G.playOf σ τ v₀)}

/-- Player Odd's winning region (over arbitrary history-dependent strategies). -/
@[expose] def winOdd {V : Type*} (G : ParityGame V) : Set V :=
  {v₀ | ∃ τ : HistStrategy V, G.IsLegalHist false τ ∧
    ∀ σ : HistStrategy V, G.IsLegalHist true σ → G.OddWinsPlay (G.playOf σ τ v₀)}

private theorem dual_winEven {V : Type*} (G : ParityGame V) :
    G.dual.winEven = G.winOdd := by
  ext v₀
  simp only [winEven, winOdd, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨τ, hτ, hwin⟩
    refine ⟨τ, fun h ho => hτ h ?_, fun σ hσ => ?_⟩
    · simp only [dual, ho]
      rfl
    · have hσ' : G.dual.IsLegalHist false σ := fun h ho => hσ h (by
        simp only [dual, Bool.not_eq_false'] at ho
        exact ho)
      have hw := hwin σ hσ'
      rwa [G.dual_playOf σ τ v₀, G.dual_evenWinsPlay_iff] at hw
  · rintro ⟨τ, hτ, hwin⟩
    refine ⟨τ, fun h ho => hτ h ?_, fun σ hσ => ?_⟩
    · simp only [dual, Bool.not_eq_true'] at ho
      exact ho
    · have hσ' : G.IsLegalHist true σ := fun h ho => hσ h (by
        simp only [dual, ho]
        rfl)
      rw [G.dual_playOf σ τ v₀, G.dual_evenWinsPlay_iff]
      exact hwin σ hσ'

/-! ### Part 2: Emerson–Jutla / McNaughton–Zielonka positional determinacy and solver -/

/-- Single-step controllable predecessor expansion inside subarena `U` for player `plr`. -/
@[expose] def finAttrStep {V : Type*} [DecidableEq V] (G : ParityGame V) [DecidableRel G.adj]
    (U : Finset V) (plr : Bool) (X : Finset V) : Finset V :=
  X ∪ (U \ X).filter fun u =>
    if G.owner u = plr then decide (∃ v ∈ X, G.adj u v)
    else decide (∀ v ∈ U, G.adj u v → v ∈ X)

/-- Computable `U.card`-step attractor of `X` for player `plr` inside finite subarena `U`. -/
@[expose] def finAttractor {V : Type*} [DecidableEq V] (G : ParityGame V) [DecidableRel G.adj]
    (U : Finset V) (plr : Bool) (X : Finset V) : Finset V :=
  (G.finAttrStep U plr)^[U.card] X

private theorem subset_finAttrStep {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] (U : Finset V) (plr : Bool) (X : Finset V) :
    X ⊆ G.finAttrStep U plr X :=
  subset_union_left

private theorem finAttrStep_subset {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) (hXU : X ⊆ U) :
    G.finAttrStep U plr X ⊆ U := by
  refine union_subset hXU (Subset.trans (filter_subset _ _) sdiff_subset)

private theorem subset_finAttrStep_iterate {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] (U : Finset V) (plr : Bool) (X : Finset V) :
    ∀ k : ℕ, X ⊆ (G.finAttrStep U plr)^[k] X
  | 0 => Subset.rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact Subset.trans (G.subset_finAttrStep_iterate U plr X k) (G.subset_finAttrStep U plr _)

private theorem finAttrStep_iterate_mono {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] (U : Finset V) (plr : Bool) (X : Finset V)
    {a b : ℕ} (hab : a ≤ b) :
    (G.finAttrStep U plr)^[a] X ⊆ (G.finAttrStep U plr)^[b] X := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact Subset.rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact Subset.trans (ih (Nat.le_add_right a d)) (G.subset_finAttrStep U plr _)

private theorem finAttrStep_iterate_subset {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) (hXU : X ⊆ U) :
    ∀ k : ℕ, (G.finAttrStep U plr)^[k] X ⊆ U
  | 0 => hXU
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact G.finAttrStep_subset plr (G.finAttrStep_iterate_subset plr hXU k)

private theorem subset_finAttractor {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] (U : Finset V) (plr : Bool) (X : Finset V) :
    X ⊆ G.finAttractor U plr X :=
  G.subset_finAttrStep_iterate U plr X U.card

private theorem finAttractor_subset {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) (hXU : X ⊆ U) :
    G.finAttractor U plr X ⊆ U :=
  G.finAttrStep_iterate_subset plr hXU U.card

private theorem finAttrStep_iterate_fixed {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) (hXU : X ⊆ U) :
    G.finAttrStep U plr (G.finAttractor U plr X) = G.finAttractor U plr X := by
  let f := G.finAttrStep U plr
  have hfixed_prop : ∀ k : ℕ, f (f^[k] X) = f^[k] X → ∀ m : ℕ, f^[k + m] X = f^[k] X := by
    intro k hk m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hk]
  suffices ∃ k ≤ U.card, f (f^[k] X) = f^[k] X by
    obtain ⟨k, hk, hfix⟩ := this
    have heq : f^[U.card] X = f^[k] X := by
      have := hfixed_prop k hfix (U.card - k)
      rwa [Nat.add_sub_of_le hk] at this
    change f (f^[U.card] X) = f^[U.card] X
    rw [heq, hfix]
  by_contra hno
  push Not at hno
  have hstrict : ∀ k ≤ U.card, k ≤ (f^[k] X).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hsub : f^[k] X ⊂ f^[k + 1] X := by
        rw [ssubset_iff_subset_ne, Function.iterate_succ_apply']
        exact ⟨G.subset_finAttrStep U plr _, Ne.symm (hno k (Nat.le_of_succ_le hk))⟩
      have hlt : (f^[k] X).card < (f^[k + 1] X).card := card_lt_card hsub
      have := ih (Nat.le_of_succ_le hk)
      omega
  have hle : (f^[U.card] X).card ≤ U.card := card_le_card (G.finAttrStep_iterate_subset plr hXU _)
  have heq_card : (f^[U.card] X).card = U.card := le_antisymm hle (hstrict U.card le_rfl)
  have heqU : f^[U.card] X = U := eq_of_subset_of_card_le (G.finAttrStep_iterate_subset plr hXU _)
    (by omega)
  have hfixU : f (f^[U.card] X) = f^[U.card] X := by
    rw [heqU]
    exact Subset.antisymm (G.finAttrStep_subset plr Subset.rfl) (G.subset_finAttrStep U plr U)
  exact hno U.card le_rfl hfixU

private theorem card_sdiff_finAttractor_lt {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) (hXU : X ⊆ U) (hX : X.Nonempty) :
    (U \ G.finAttractor U plr X).card < U.card := by
  obtain ⟨v, hv⟩ := hX
  exact card_lt_card
    (sdiff_ssubset (G.finAttractor_subset plr hXU) ⟨v, G.subset_finAttractor U plr X hv⟩)

/-- Computable McNaughton–Zielonka recursive attractor algorithm returning `(W_Even, W_Odd)` on
a finite subarena `U` (terminating strictly by `U.card`) ([McNaughton1993], [Zielonka1998]). -/
@[expose] def zielonkaOn {V : Type*} [DecidableEq V] (G : ParityGame V) [DecidableRel G.adj]
    (U : Finset V) : Finset V × Finset V :=
  if U.Nonempty then
    let d := U.sup G.prio
    let plr := decide (d % 2 = 0)
    let Pd := U.filter fun u => G.prio u = d
    let A := G.finAttractor U plr Pd
    let res₁ := G.zielonkaOn (U \ A)
    let W₁opp := (if plr = true then res₁.2 else res₁.1) ∩ U
    if W₁opp.Nonempty then
      let B := G.finAttractor U (!plr) W₁opp
      let res₂ := G.zielonkaOn (U \ B)
      if plr = true then (res₂.1, B ∪ res₂.2) else (B ∪ res₂.1, res₂.2)
    else
      if plr = true then (U, ∅) else (∅, U)
  else (∅, ∅)
termination_by U.card
decreasing_by
  · obtain ⟨v, hv, hvd⟩ := exists_mem_eq_sup U ‹U.Nonempty› G.prio
    exact G.card_sdiff_finAttractor_lt _ (filter_subset _ U) ⟨v, mem_filter.mpr ⟨hv, hvd.symm⟩⟩
  · exact G.card_sdiff_finAttractor_lt _ inter_subset_right ‹_›

/-- Computable Zielonka winning set for Player Even on the full finite arena `G`. -/
@[expose] def zielonkaEven {V : Type*} [Fintype V] [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] : Finset V :=
  (G.zielonkaOn univ).1

private def IsSubarena {V : Type*} (G : ParityGame V) (U : Finset V) : Prop :=
  ∀ u ∈ U, ∃ v ∈ U, G.adj u v

private def WinsPlay {V : Type*} (G : ParityGame V) (plr : Bool) (π : ℕ → V) : Prop :=
  if plr = true then G.EvenWinsPlay π else G.OddWinsPlay π

private theorem winsPlay_shift_iff {V : Type*} (G : ParityGame V) (plr : Bool) (π : ℕ → V)
    (d : ℕ) :
    G.WinsPlay plr (fun k => π (d + k)) ↔ G.WinsPlay plr π := by
  cases plr
  · exact G.oddWinsPlay_shift_iff π d
  · exact G.evenWinsPlay_shift_iff π d

private structure SubWin {V : Type*} (G : ParityGame V) (U : Finset V) (plr : Bool)
    (σ : PosStrategy V) (W : Finset V) : Prop where
  subset : W ⊆ U
  closed_own : ∀ u ∈ W, G.owner u = plr → G.adj u (σ u) ∧ σ u ∈ W
  closed_opp : ∀ u ∈ W, G.owner u ≠ plr → ∀ v ∈ U, G.adj u v → v ∈ W
  wins : ∀ v₀ ∈ W, ∀ π : ℕ → V,
    π 0 = v₀ →
    (∀ k : ℕ, π k ∈ U ∧ G.adj (π k) (π (k + 1))) →
    (∀ k : ℕ, G.owner (π k) = plr → π (k + 1) = σ (π k)) →
    G.WinsPlay plr π

private theorem subWin_empty {V : Type*} (G : ParityGame V) (U : Finset V) (q : Bool) :
    G.SubWin U q id ∅ where
  subset := empty_subset U
  closed_own := fun _ h => absurd h (notMem_empty _)
  closed_opp := fun _ h => absurd h (notMem_empty _)
  wins := fun _ h => absurd h (notMem_empty _)

private theorem sdiff_finAttractor_subarena {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (hU : G.IsSubarena U) (hXU : X ⊆ U) (plr : Bool) :
    G.IsSubarena (U \ G.finAttractor U plr X) ∧
    (∀ u ∈ U \ G.finAttractor U plr X, G.owner u = plr →
      ∀ v ∈ U, G.adj u v → v ∈ U \ G.finAttractor U plr X) := by
  let A := G.finAttractor U plr X
  have hfix : G.finAttrStep U plr A = A := G.finAttrStep_iterate_fixed plr hXU
  have hnot_in_step : ∀ u ∈ U \ A,
      (G.owner u = plr → ∀ v ∈ A, ¬ G.adj u v) ∧
      (G.owner u ≠ plr → ∃ v ∈ U, G.adj u v ∧ v ∉ A) := by
    intro u hu
    have huA : u ∉ A := (mem_sdiff.mp hu).2
    have hnot : u ∉ G.finAttrStep U plr A := by
      rw [hfix]
      exact huA
    simp only [finAttrStep, mem_union, mem_filter, hu, true_and, not_or] at hnot
    have hf := hnot.2
    constructor
    · intro ho v hv hadj
      simp only [ho, ↓reduceIte, decide_eq_true_eq] at hf
      exact hf ⟨v, hv, hadj⟩
    · intro ho
      simp only [ho, ↓reduceIte, decide_eq_true_eq] at hf
      push Not at hf
      exact hf
  refine ⟨fun u hu => ?_, fun u hu ho v hv hadj =>
    mem_sdiff.mpr ⟨hv, fun hvA => (hnot_in_step u hu).1 ho v hvA hadj⟩⟩
  by_cases ho : G.owner u = plr
  · obtain ⟨v, hvU, hadj⟩ := hU u (mem_sdiff.mp hu).1
    exact ⟨v, mem_sdiff.mpr ⟨hvU, fun hvA => (hnot_in_step u hu).1 ho v hvA hadj⟩, hadj⟩
  · obtain ⟨v, hvU, hadj, hvA⟩ := (hnot_in_step u hu).2 ho
    exact ⟨v, mem_sdiff.mpr ⟨hvU, hvA⟩, hadj⟩

private theorem finAttractor_layer {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) {u : V}
    (hu : u ∈ G.finAttractor U plr X \ X) :
    ∃ k < U.card, u ∈ (G.finAttrStep U plr)^[k + 1] X \ (G.finAttrStep U plr)^[k] X := by
  classical
  let f := G.finAttrStep U plr
  obtain ⟨huA, huX⟩ := mem_sdiff.mp hu
  have hex : ∃ k : ℕ, u ∈ f^[k] X := ⟨U.card, huA⟩
  have hm : u ∈ f^[Nat.find hex] X := Nat.find_spec hex
  have hm_le : Nat.find hex ≤ U.card := Nat.find_min' hex huA
  cases hfind : Nat.find hex with
  | zero =>
    rw [hfind] at hm
    exact absurd hm huX
  | succ k =>
    have hk_not : u ∉ f^[k] X := Nat.find_min hex (by omega)
    rw [hfind] at hm hm_le
    exact ⟨k, by omega, mem_sdiff.mpr ⟨hm, hk_not⟩⟩

private theorem exists_attractor_step_strategy {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) :
    ∃ σ : PosStrategy V,
      ∀ (k : ℕ) (u : V),
        u ∈ (G.finAttrStep U plr)^[k + 1] X \ (G.finAttrStep U plr)^[k] X →
        (G.owner u = plr → G.adj u (σ u) ∧ σ u ∈ (G.finAttrStep U plr)^[k] X) ∧
        (G.owner u ≠ plr → ∀ v ∈ U, G.adj u v → v ∈ (G.finAttrStep U plr)^[k] X) := by
  classical
  let f := G.finAttrStep U plr
  have hex_step : ∀ u : V, ∃ v : V,
      ∀ k : ℕ, u ∈ f^[k + 1] X \ f^[k] X → G.owner u = plr → G.adj u v ∧ v ∈ f^[k] X := by
    intro u
    by_cases h : ∃ k : ℕ, u ∈ f^[k + 1] X \ f^[k] X ∧ G.owner u = plr
    · let k₀ := Nat.find h
      have hk₀ : u ∈ f^[k₀ + 1] X \ f^[k₀] X ∧ G.owner u = plr := Nat.find_spec h
      have huniq : ∀ k : ℕ, u ∈ f^[k + 1] X \ f^[k] X → k = k₀ := by
        intro k hk
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (mem_sdiff.mp hk₀.1).2
            (G.finAttrStep_iterate_mono U plr X (Nat.succ_le_of_lt hlt) (mem_sdiff.mp hk).1)
        · exact (mem_sdiff.mp hk).2
            (G.finAttrStep_iterate_mono U plr X (Nat.succ_le_of_lt hgt) (mem_sdiff.mp hk₀.1).1)
      have hu_step : u ∈ f (f^[k₀] X) ∧ u ∉ f^[k₀] X := by
        have hm := mem_sdiff.mp hk₀.1
        rw [Function.iterate_succ_apply' f] at hm
        exact hm
      simp only [f, finAttrStep, mem_union, mem_filter, hu_step.2, false_or, hk₀.2,
        ↓reduceIte, decide_eq_true_eq] at hu_step
      obtain ⟨v, hv, hadj⟩ := hu_step.1.2
      refine ⟨v, fun k hk _ => ?_⟩
      rw [huniq k hk]
      exact ⟨hadj, hv⟩
    · exact ⟨u, fun k hk ho => absurd ⟨k, hk, ho⟩ h⟩
  choose σ hσ using hex_step
  refine ⟨σ, fun k u hu => ⟨hσ u k hu, fun ho v hvU hadj => ?_⟩⟩
  have hu_step : u ∈ f (f^[k] X) ∧ u ∉ f^[k] X := by
    have hm := mem_sdiff.mp hu
    rw [Function.iterate_succ_apply' f] at hm
    exact hm
  simp only [f, finAttrStep, mem_union, mem_filter, hu_step.2, false_or, ho, ↓reduceIte,
    decide_eq_true_eq] at hu_step
  exact hu_step.1.2 v hvU hadj

private theorem exists_attractor_strategy {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) :
    ∃ σ : PosStrategy V,
      (∀ u ∈ G.finAttractor U plr X \ X, G.owner u = plr →
        G.adj u (σ u) ∧ σ u ∈ G.finAttractor U plr X) ∧
      (∀ u ∈ G.finAttractor U plr X \ X, G.owner u ≠ plr →
        ∀ v ∈ U, G.adj u v → v ∈ G.finAttractor U plr X) ∧
      ∀ (π : ℕ → V),
        (∀ k : ℕ, π k ∈ U ∧ G.adj (π k) (π (k + 1))) →
        (∀ k : ℕ, π k ∈ G.finAttractor U plr X \ X → G.owner (π k) = plr → π (k + 1) = σ (π k)) →
        ∀ k₀ : ℕ, π k₀ ∈ G.finAttractor U plr X → ∃ k ≥ k₀, π k ∈ X := by
  let f := G.finAttrStep U plr
  let A := G.finAttractor U plr X
  obtain ⟨σ, hstep_dec⟩ := G.exists_attractor_step_strategy (U := U) (X := X) plr
  refine ⟨σ, fun u hu ho => ?_, fun u hu ho v hvU hadj => ?_, fun π hU hπ k₀ hk₀ => ?_⟩
  · obtain ⟨k, hk, huk⟩ := G.finAttractor_layer plr hu
    have ⟨hadj, hmem⟩ := (hstep_dec k u huk).1 ho
    exact ⟨hadj, G.finAttrStep_iterate_mono U plr X (Nat.le_of_lt hk) hmem⟩
  · obtain ⟨k, hk, huk⟩ := G.finAttractor_layer plr hu
    exact G.finAttrStep_iterate_mono U plr X (Nat.le_of_lt hk)
      ((hstep_dec k u huk).2 ho v hvU hadj)
  · suffices ∀ m ≤ U.card, ∀ k : ℕ, π k ∈ f^[m] X → ∃ j ≥ k, π j ∈ X by
      exact this U.card le_rfl k₀ hk₀
    intro m
    induction m with
    | zero =>
      intro _ k hk
      exact ⟨k, le_rfl, hk⟩
    | succ m ih =>
      intro hm k hk
      by_cases hprev : π k ∈ f^[m] X
      · exact ih (Nat.le_of_succ_le hm) k hprev
      · have huk : π k ∈ f^[m + 1] X \ f^[m] X := mem_sdiff.mpr ⟨hk, hprev⟩
        have huAX : π k ∈ A \ X := mem_sdiff.mpr
          ⟨G.finAttrStep_iterate_mono U plr X hm hk,
            fun hX => hprev (G.subset_finAttrStep_iterate U plr X m hX)⟩
        have hnext : π (k + 1) ∈ f^[m] X := by
          by_cases ho : G.owner (π k) = plr
          · rw [hπ k huAX ho]
            exact ((hstep_dec m (π k) huk).1 ho).2
          · exact (hstep_dec m (π k) huk).2 ho (π (k + 1)) (hU (k + 1)).1 (hU k).2
        obtain ⟨j, hj, hjX⟩ := ih (Nat.le_of_succ_le hm) (k + 1) hnext
        exact ⟨j, by omega, hjX⟩

private theorem subWin_lift_of_trap {V : Type*} [DecidableEq V] (G : ParityGame V)
    {U B W : Finset V} {plr : Bool} {σ : PosStrategy V}
    (hUB_trap : ∀ u ∈ U \ B, G.owner u = !plr → ∀ v ∈ U, G.adj u v → v ∈ U \ B)
    (hσ : G.SubWin (U \ B) plr σ W) :
    G.SubWin U plr σ W where
  subset := Subset.trans hσ.subset sdiff_subset
  closed_own := hσ.closed_own
  closed_opp := fun u hu ho v hvU hadj =>
    hσ.closed_opp u hu ho v (hUB_trap u (hσ.subset hu) (Bool.eq_not_of_ne ho) v hvU hadj) hadj
  wins := fun v₀ hv₀ π h0 hUπ hσπ => by
    have hstay : ∀ k : ℕ, π k ∈ W := by
      intro k
      induction k with
      | zero => exact h0 ▸ hv₀
      | succ k ihk =>
        by_cases ho : G.owner (π k) = plr
        · rw [hσπ k ho]
          exact (hσ.closed_own (π k) ihk ho).2
        · exact hσ.closed_opp (π k) ihk ho (π (k + 1))
            (hUB_trap (π k) (hσ.subset ihk) (Bool.eq_not_of_ne ho) (π (k + 1))
              (hUπ (k + 1)).1 (hUπ k).2) (hUπ k).2
    exact hσ.wins v₀ hv₀ π h0 (fun k => ⟨hσ.subset (hstay k), (hUπ k).2⟩) hσπ

private theorem subWin_combine_attractor_wins {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U A W₁ W₂ : Finset V} {plr : Bool} {τ₁ τ₂ σB : PosStrategy V}
    (hW₁_sub : W₁ ⊆ U \ A)
    (hW₁_closed_opp : ∀ u ∈ W₁, G.owner u ≠ !plr → ∀ v ∈ U, G.adj u v → v ∈ W₁)
    (hτ₁ : G.SubWin (U \ A) (!plr) τ₁ W₁)
    (hτ₂ : G.SubWin (U \ G.finAttractor U (!plr) W₁) (!plr) τ₂ W₂)
    (hσB_reach : ∀ (π : ℕ → V),
      (∀ k : ℕ, π k ∈ U ∧ G.adj (π k) (π (k + 1))) →
      (∀ k : ℕ, π k ∈ G.finAttractor U (!plr) W₁ \ W₁ →
        G.owner (π k) = !plr → π (k + 1) = σB (π k)) →
      ∀ k₀ : ℕ, π k₀ ∈ G.finAttractor U (!plr) W₁ → ∃ k ≥ k₀, π k ∈ W₁)
    {v₀ : V} (hv₀ : v₀ ∈ G.finAttractor U (!plr) W₁ ∪ W₂) {π : ℕ → V} (h0 : π 0 = v₀)
    (hUπ : ∀ k : ℕ, π k ∈ U ∧ G.adj (π k) (π (k + 1)))
    (hτπ : ∀ k : ℕ, G.owner (π k) = !plr →
      π (k + 1) = (if π k ∈ W₁ then τ₁ (π k)
        else if π k ∈ G.finAttractor U (!plr) W₁ then σB (π k) else τ₂ (π k))) :
    G.WinsPlay (!plr) π := by
  set B := G.finAttractor U (!plr) W₁
  by_cases hevB : ∃ k : ℕ, π k ∈ B
  · obtain ⟨k₀, hk₀⟩ := hevB
    have hconfB : ∀ k : ℕ, π k ∈ B \ W₁ → G.owner (π k) = !plr → π (k + 1) = σB (π k) := by
      intro k hk ho
      have ⟨hkB, hk1⟩ := mem_sdiff.mp hk
      rw [hτπ k ho]
      simp only [hk1, hkB, ↓reduceIte]
    obtain ⟨k₁, _, hk₁⟩ := hσB_reach π hUπ hconfB k₀ hk₀
    have hstay1 : ∀ j : ℕ, π (k₁ + j) ∈ W₁ := by
      intro j
      induction j with
      | zero => simpa only [Nat.add_zero] using hk₁
      | succ j ihj =>
        have hstep : k₁ + (j + 1) = (k₁ + j) + 1 := by omega
        rw [hstep]
        by_cases ho : G.owner (π (k₁ + j)) = !plr
        · rw [hτπ (k₁ + j) ho]
          simp only [ihj, ↓reduceIte]
          exact (hτ₁.closed_own _ ihj ho).2
        · exact hW₁_closed_opp _ ihj ho _ (hUπ (k₁ + j + 1)).1 (hUπ (k₁ + j)).2
    rw [← G.winsPlay_shift_iff (!plr) π k₁]
    refine hτ₁.wins (π k₁) hk₁ (fun j => π (k₁ + j)) rfl
      (fun j => ⟨hW₁_sub (hstay1 j), (hUπ (k₁ + j)).2⟩) (fun j ho => ?_)
    have hstep : k₁ + (j + 1) = (k₁ + j) + 1 := by omega
    rw [hstep, hτπ (k₁ + j) ho]
    simp only [hstay1 j, ↓reduceIte]
  · push Not at hevB
    have hv₀2 : v₀ ∈ W₂ := (mem_union.mp hv₀).resolve_left (h0 ▸ hevB 0)
    refine hτ₂.wins v₀ hv₀2 π h0
      (fun k => ⟨mem_sdiff.mpr ⟨(hUπ k).1, hevB k⟩, (hUπ k).2⟩) (fun k ho => ?_)
    rw [hτπ k ho]
    have hk1 : π k ∉ W₁ := fun h => hevB k (G.subset_finAttractor U (!plr) W₁ h)
    simp only [hk1, hevB k, ↓reduceIte]

private theorem subWin_combine_attractor {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U A W₁ W₂ : Finset V} {plr : Bool} {τ₁ τ₂ : PosStrategy V}
    (hW₁_sub : W₁ ⊆ U \ A)
    (hUA_trap : ∀ u ∈ U \ A, G.owner u = plr → ∀ v ∈ U, G.adj u v → v ∈ U \ A)
    (hτ₁ : G.SubWin (U \ A) (!plr) τ₁ W₁)
    (hτ₂ : G.SubWin (U \ G.finAttractor U (!plr) W₁) (!plr) τ₂ W₂) :
    ∃ τ : PosStrategy V, G.SubWin U (!plr) τ (G.finAttractor U (!plr) W₁ ∪ W₂) := by
  let B := G.finAttractor U (!plr) W₁
  have hB_sub : B ⊆ U := G.finAttractor_subset (!plr) (Subset.trans hW₁_sub sdiff_subset)
  obtain ⟨σB, hσB_own, hσB_opp, hσB_reach⟩ :=
    G.exists_attractor_strategy (U := U) (X := W₁) (!plr)
  let τ : PosStrategy V := fun u =>
    if u ∈ W₁ then τ₁ u else if u ∈ B then σB u else τ₂ u
  have hW₁_closed_opp : ∀ u ∈ W₁, G.owner u ≠ !plr → ∀ v ∈ U, G.adj u v → v ∈ W₁ := by
    intro u hu ho v hvU hadj
    have ho' : G.owner u = plr := by
      have := Bool.eq_not_of_ne ho
      rwa [Bool.not_not] at this
    exact hτ₁.closed_opp u hu ho v (hUA_trap u (hW₁_sub hu) ho' v hvU hadj) hadj
  refine ⟨τ, union_subset hB_sub (Subset.trans hτ₂.subset sdiff_subset), ?_, ?_, ?_⟩
  · intro u hu ho
    by_cases hu1 : u ∈ W₁
    · simp only [τ, hu1, ↓reduceIte]
      have ⟨hadj, hm⟩ := hτ₁.closed_own u hu1 ho
      exact ⟨hadj, mem_union_left _ (G.subset_finAttractor U (!plr) W₁ hm)⟩
    · by_cases huB : u ∈ B
      · simp only [τ, hu1, huB, ↓reduceIte]
        have ⟨hadj, hm⟩ := hσB_own u (mem_sdiff.mpr ⟨huB, hu1⟩) ho
        exact ⟨hadj, mem_union_left _ hm⟩
      · have hu2 : u ∈ W₂ := (mem_union.mp hu).resolve_left huB
        simp only [τ, hu1, huB, ↓reduceIte]
        have ⟨hadj, hm⟩ := hτ₂.closed_own u hu2 ho
        exact ⟨hadj, mem_union_right _ hm⟩
  · intro u hu ho v hvU hadj
    by_cases hu1 : u ∈ W₁
    · exact mem_union_left _
        (G.subset_finAttractor U (!plr) W₁ (hW₁_closed_opp u hu1 ho v hvU hadj))
    · by_cases huB : u ∈ B
      · exact mem_union_left _ (hσB_opp u (mem_sdiff.mpr ⟨huB, hu1⟩) ho v hvU hadj)
      · have hu2 : u ∈ W₂ := (mem_union.mp hu).resolve_left huB
        by_cases hvB : v ∈ B
        · exact mem_union_left _ hvB
        · exact mem_union_right _ (hτ₂.closed_opp u hu2 ho v (mem_sdiff.mpr ⟨hvU, hvB⟩) hadj)
  · intro _ hv₀ _ h0 hUπ hτπ
    exact G.subWin_combine_attractor_wins hW₁_sub hW₁_closed_opp hτ₁ hτ₂ hσB_reach hv₀ h0 hUπ hτπ

private theorem winsPlay_of_inf_max_prio {V : Type*} (G : ParityGame V) {U : Finset V}
    {π : ℕ → V} (hUπ : ∀ k : ℕ, π k ∈ U ∧ G.adj (π k) (π (k + 1)))
    (hinf : ∀ N : ℕ, ∃ k ≥ N, π k ∈ U.filter fun u => G.prio u = U.sup G.prio) :
    G.WinsPlay (decide (U.sup G.prio % 2 = 0)) π := by
  set d := U.sup G.prio
  have hprio_inf : ∀ N : ℕ, ∃ k ≥ N, G.prio (π k) = d := fun N => by
    obtain ⟨k, hkN, hkPd⟩ := hinf N
    exact ⟨k, hkN, (mem_filter.mp hkPd).2⟩
  have hprio_bd : ∃ N : ℕ, ∀ k ≥ N, G.prio (π k) ≤ d :=
    ⟨0, fun k _ => le_sup (f := G.prio) (hUπ k).1⟩
  by_cases hplr : decide (d % 2 = 0) = true
  · simp only [WinsPlay, hplr, ↓reduceIte, EvenWinsPlay]
    exact ⟨d, Nat.even_iff.mpr (of_decide_eq_true hplr), hprio_inf, hprio_bd⟩
  · have hplrF : decide (d % 2 = 0) = false := Bool.eq_false_iff.mpr hplr
    simp only [WinsPlay, hplrF, Bool.false_eq_true, ↓reduceIte, OddWinsPlay]
    have hne : d % 2 ≠ 0 := decide_eq_false_iff_not.mp hplrF
    exact ⟨d, Nat.odd_iff.mpr (by omega), hprio_inf, hprio_bd⟩

private theorem subWin_full_of_empty_opp {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U : Finset V} (hU_sub : G.IsSubarena U) {σ₁ : PosStrategy V}
    (hσ₁ : G.SubWin (U \ G.finAttractor U (decide (U.sup G.prio % 2 = 0))
        (U.filter fun u => G.prio u = U.sup G.prio))
      (decide (U.sup G.prio % 2 = 0)) σ₁
      (U \ G.finAttractor U (decide (U.sup G.prio % 2 = 0))
        (U.filter fun u => G.prio u = U.sup G.prio))) :
    ∃ σ : PosStrategy V, G.SubWin U (decide (U.sup G.prio % 2 = 0)) σ U := by
  classical
  let d := U.sup G.prio
  let plr := decide (d % 2 = 0)
  let Pd := U.filter fun u => G.prio u = d
  let A := G.finAttractor U plr Pd
  have hA_sub : A ⊆ U := G.finAttractor_subset plr (filter_subset _ U)
  obtain ⟨σA, hσA_own, _, hσA_reach⟩ := G.exists_attractor_strategy (U := U) (X := Pd) plr
  have hex_U : ∀ u : V, ∃ v : V, u ∈ U → v ∈ U ∧ G.adj u v := fun u =>
    if hu : u ∈ U then
      let ⟨v, hv, hadj⟩ := hU_sub u hu
      ⟨v, fun _ => ⟨hv, hadj⟩⟩
    else ⟨u, fun h => absurd h hu⟩
  choose fU hfU using hex_U
  let σ : PosStrategy V := fun u =>
    if u ∈ U \ A then σ₁ u else if u ∈ A \ Pd then σA u else fU u
  refine ⟨σ, Subset.rfl, fun u hu ho => ?_, fun _ _ _ v hv _ => hv,
    fun _ _ π _ hUπ hσπ => ?_⟩
  · by_cases huUA : u ∈ U \ A
    · simp only [σ, huUA, ↓reduceIte]
      have ⟨hadj, hm⟩ := hσ₁.closed_own u huUA ho
      exact ⟨hadj, sdiff_subset hm⟩
    · by_cases huAPd : u ∈ A \ Pd
      · simp only [σ, huUA, huAPd, ↓reduceIte]
        have ⟨hadj, hm⟩ := hσA_own u huAPd ho
        exact ⟨hadj, hA_sub hm⟩
      · simp only [σ, huUA, huAPd, ↓reduceIte]
        exact ⟨(hfU u hu).2, (hfU u hu).1⟩
  · by_cases hinf : ∀ N : ℕ, ∃ k ≥ N, π k ∈ Pd
    · exact G.winsPlay_of_inf_max_prio hUπ hinf
    · push Not at hinf
      obtain ⟨N, hN⟩ := hinf
      have hstayUA : ∀ k ≥ N, π k ∈ U \ A := by
        intro k hk
        refine mem_sdiff.mpr ⟨(hUπ k).1, fun hkA => ?_⟩
        have hconfA : ∀ j : ℕ, π j ∈ A \ Pd → G.owner (π j) = plr → π (j + 1) = σA (π j) := by
          intro j hj ho
          have hj_not : π j ∉ U \ A := fun h => (mem_sdiff.mp h).2 (mem_sdiff.mp hj).1
          rw [hσπ j ho]
          simp only [σ, hj_not, hj, ↓reduceIte]
        obtain ⟨j, hj, hjPd⟩ := hσA_reach π hUπ hconfA k hkA
        exact hN j (le_trans hk hj) hjPd
      rw [← G.winsPlay_shift_iff plr π N]
      refine hσ₁.wins (π N) (hstayUA N le_rfl) (fun j => π (N + j)) rfl
        (fun j => ⟨hstayUA (N + j) (by omega), (hUπ (N + j)).2⟩) (fun j ho => ?_)
      have hstep : N + (j + 1) = (N + j) + 1 := by omega
      rw [hstep, hσπ (N + j) ho]
      simp only [σ, hstayUA (N + j) (by omega), ↓reduceIte]

private theorem zielonka_step_nonempty {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U A B W₁ : Finset V} {plr : Bool} {res₂ : Finset V × Finset V}
    (hW₁_sub : W₁ ⊆ U \ A) (hB : B = G.finAttractor U (!plr) W₁)
    (hUA_trap : ∀ u ∈ U \ A, G.owner u = plr → ∀ v ∈ U, G.adj u v → v ∈ U \ A)
    (hUB_trap : ∀ u ∈ U \ B, G.owner u = !plr → ∀ v ∈ U, G.adj u v → v ∈ U \ B)
    (hW₁_win : ∃ τ₁ : PosStrategy V, G.SubWin (U \ A) (!plr) τ₁ W₁)
    (hdisj₂ : Disjoint res₂.1 res₂.2) (hunion₂ : res₂.1 ∪ res₂.2 = U \ B)
    (hwin₂E : ∃ σ₂E : PosStrategy V, G.SubWin (U \ B) true σ₂E res₂.1)
    (hwin₂O : ∃ σ₂O : PosStrategy V, G.SubWin (U \ B) false σ₂O res₂.2) :
    let out := if plr = true then (res₂.1, B ∪ res₂.2) else (B ∪ res₂.1, res₂.2)
    Disjoint out.1 out.2 ∧ out.1 ∪ out.2 = U ∧
      (∃ σ : PosStrategy V, G.SubWin U true σ out.1) ∧
      (∃ τ : PosStrategy V, G.SubWin U false τ out.2) := by
  subst hB
  obtain ⟨τ₁, hτ₁⟩ := hW₁_win
  obtain ⟨σ₂E, hσ₂E⟩ := hwin₂E
  obtain ⟨σ₂O, hσ₂O⟩ := hwin₂O
  have hB_sub : G.finAttractor U (!plr) W₁ ⊆ U :=
    G.finAttractor_subset (!plr) (Subset.trans hW₁_sub sdiff_subset)
  cases plr
  · simp only [Bool.not_false] at hUB_trap hunion₂ hτ₁ hσ₂E hσ₂O hB_sub
    dsimp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    have hdisj : Disjoint (G.finAttractor U true W₁ ∪ res₂.1) res₂.2 :=
      disjoint_union_left.mpr
        ⟨disjoint_of_subset_right hσ₂O.subset disjoint_sdiff_self_right, hdisj₂⟩
    have hunion : (G.finAttractor U true W₁ ∪ res₂.1) ∪ res₂.2 = U := by
      rw [union_assoc, hunion₂, union_sdiff_of_subset hB_sub]
    exact ⟨hdisj, hunion, G.subWin_combine_attractor (plr := false) hW₁_sub hUA_trap hτ₁ hσ₂E,
      ⟨σ₂O, G.subWin_lift_of_trap (plr := false) hUB_trap hσ₂O⟩⟩
  · simp only [Bool.not_true] at hUB_trap hunion₂ hτ₁ hσ₂E hσ₂O hB_sub
    dsimp only [↓reduceIte, Bool.not_true]
    have hdisj : Disjoint res₂.1 (G.finAttractor U false W₁ ∪ res₂.2) :=
      disjoint_union_right.mpr
        ⟨disjoint_of_subset_left hσ₂E.subset disjoint_sdiff_self_left, hdisj₂⟩
    have hunion : res₂.1 ∪ (G.finAttractor U false W₁ ∪ res₂.2) = U := by
      rw [union_left_comm, hunion₂, union_sdiff_of_subset hB_sub]
    exact ⟨hdisj, hunion, ⟨σ₂E, G.subWin_lift_of_trap (plr := true) hUB_trap hσ₂E⟩,
      G.subWin_combine_attractor (plr := true) hW₁_sub hUA_trap hτ₁ hσ₂O⟩

private theorem zielonka_step_empty {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U : Finset V} (hU_sub : G.IsSubarena U)
    {res₁ : Finset V × Finset V} {σ₁E σ₁O : PosStrategy V}
    (hunion₁ : res₁.1 ∪ res₁.2 =
      U \ G.finAttractor U (decide (U.sup G.prio % 2 = 0))
        (U.filter fun u => G.prio u = U.sup G.prio))
    (hwin₁E : G.SubWin (U \ G.finAttractor U (decide (U.sup G.prio % 2 = 0))
        (U.filter fun u => G.prio u = U.sup G.prio)) true σ₁E res₁.1)
    (hwin₁O : G.SubWin (U \ G.finAttractor U (decide (U.sup G.prio % 2 = 0))
        (U.filter fun u => G.prio u = U.sup G.prio)) false σ₁O res₁.2)
    (hW₁opp_empty : (if decide (U.sup G.prio % 2 = 0) = true then res₁.2 else res₁.1) = ∅) :
    let out := if decide (U.sup G.prio % 2 = 0) = true then (U, ∅) else (∅, U)
    Disjoint out.1 out.2 ∧ out.1 ∪ out.2 = U ∧
      (∃ σ : PosStrategy V, G.SubWin U true σ out.1) ∧
      (∃ τ : PosStrategy V, G.SubWin U false τ out.2) := by
  set plr := decide (U.sup G.prio % 2 = 0)
  set A := G.finAttractor U plr (U.filter fun u => G.prio u = U.sup G.prio)
  have hσ₁ : ∃ σ₁ : PosStrategy V, G.SubWin (U \ A) plr σ₁ (U \ A) := by
    cases hplr : plr
    · simp only [hplr, Bool.false_eq_true, ↓reduceIte] at hW₁opp_empty
      have heq : res₁.2 = U \ A := by simpa only [hW₁opp_empty, empty_union] using hunion₁
      exact ⟨σ₁O, heq ▸ hwin₁O⟩
    · simp only [hplr, ↓reduceIte] at hW₁opp_empty
      have heq : res₁.1 = U \ A := by simpa only [hW₁opp_empty, union_empty] using hunion₁
      exact ⟨σ₁E, heq ▸ hwin₁E⟩
  obtain ⟨σ₁, hσ₁⟩ := hσ₁
  obtain ⟨σ, hwin_U⟩ := G.subWin_full_of_empty_opp hU_sub hσ₁
  change G.SubWin U plr σ U at hwin_U
  cases hplr : plr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hplr] at hwin_U
    exact ⟨disjoint_empty_left U, empty_union U, ⟨id, G.subWin_empty U true⟩, ⟨σ, hwin_U⟩⟩
  · simp only [↓reduceIte]
    rw [hplr] at hwin_U
    exact ⟨disjoint_empty_right U, union_empty U, ⟨σ, hwin_U⟩, ⟨id, G.subWin_empty U false⟩⟩

private theorem zielonkaOn_spec {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] :
    ∀ U : Finset V, G.IsSubarena U →
      Disjoint (G.zielonkaOn U).1 (G.zielonkaOn U).2 ∧
      (G.zielonkaOn U).1 ∪ (G.zielonkaOn U).2 = U ∧
      (∃ σ : PosStrategy V, G.SubWin U true σ (G.zielonkaOn U).1) ∧
      (∃ τ : PosStrategy V, G.SubWin U false τ (G.zielonkaOn U).2) := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    intro hU_sub
    by_cases hU_ne : U.Nonempty
    · set d := U.sup G.prio
      set plr := decide (d % 2 = 0)
      set Pd := U.filter fun u => G.prio u = d
      set A := G.finAttractor U plr Pd
      have hPd_sub : Pd ⊆ U := filter_subset _ U
      have hA_card : (U \ A).card < n := by
        rw [← hcard]
        obtain ⟨v, hv, hvd⟩ := exists_mem_eq_sup U hU_ne G.prio
        exact G.card_sdiff_finAttractor_lt plr hPd_sub ⟨v, mem_filter.mpr ⟨hv, hvd.symm⟩⟩
      obtain ⟨hUA_sub, hUA_trap⟩ := G.sdiff_finAttractor_subarena hU_sub hPd_sub plr
      obtain ⟨_, hunion₁, ⟨σ₁E, hwin₁E⟩, ⟨σ₁O, hwin₁O⟩⟩ :=
        ih (U \ A).card hA_card (U \ A) rfl hUA_sub
      set res₁ := G.zielonkaOn (U \ A)
      set W₁opp := (if plr = true then res₁.2 else res₁.1) ∩ U
      have hW₁opp_eq : W₁opp = if plr = true then res₁.2 else res₁.1 := by
        refine inter_eq_left.mpr ?_
        cases plr
        · exact Subset.trans hwin₁E.subset sdiff_subset
        · exact Subset.trans hwin₁O.subset sdiff_subset
      have hW₁opp_sub : W₁opp ⊆ U \ A := by
        rw [hW₁opp_eq]
        cases plr
        · exact hwin₁E.subset
        · exact hwin₁O.subset
      have hW₁opp_win : ∃ τ₁ : PosStrategy V, G.SubWin (U \ A) (!plr) τ₁ W₁opp := by
        rw [hW₁opp_eq]
        cases plr
        · exact ⟨σ₁E, hwin₁E⟩
        · exact ⟨σ₁O, hwin₁O⟩
      by_cases hW_ne : W₁opp.Nonempty
      · set B := G.finAttractor U (!plr) W₁opp
        have hB_card : (U \ B).card < n := by
          rw [← hcard]
          exact G.card_sdiff_finAttractor_lt (!plr) (Subset.trans hW₁opp_sub sdiff_subset) hW_ne
        obtain ⟨hUB_sub, hUB_trap⟩ := G.sdiff_finAttractor_subarena hU_sub
          (Subset.trans hW₁opp_sub sdiff_subset) (!plr)
        obtain ⟨hdisj₂, hunion₂, hwin₂E, hwin₂O⟩ := ih (U \ B).card hB_card (U \ B) rfl hUB_sub
        rw [zielonkaOn, ite_eq_left hU_ne, ite_eq_left hW_ne]
        exact G.zielonka_step_nonempty hW₁opp_sub rfl hUA_trap hUB_trap hW₁opp_win
          hdisj₂ hunion₂ hwin₂E hwin₂O
      · rw [zielonkaOn, ite_eq_left hU_ne, ite_eq_right hW_ne]
        exact G.zielonka_step_empty hU_sub hunion₁ hwin₁E hwin₁O
          (hW₁opp_eq ▸ not_nonempty_iff_eq_empty.mp hW_ne)
    · rw [zielonkaOn, ite_eq_right hU_ne]
      have hU_empty : U = ∅ := not_nonempty_iff_eq_empty.mp hU_ne
      subst hU_empty
      exact ⟨disjoint_empty_left ∅, empty_union ∅,
        ⟨id, G.subWin_empty ∅ true⟩, ⟨id, G.subWin_empty ∅ false⟩⟩

private theorem playOf_posEven_succ {V : Type*} (G : ParityGame V) (σ : PosStrategy V)
    (τ : HistStrategy V) (v₀ : V) (k : ℕ)
    (ho : G.owner (G.playOf σ.toHist τ v₀ k) = true) :
    G.playOf σ.toHist τ v₀ (k + 1) = σ (G.playOf σ.toHist τ v₀ k) := by
  rw [playOf_succ, ite_eq_left ho]
  rfl

private theorem playOf_posOdd_succ {V : Type*} (G : ParityGame V) (σ : HistStrategy V)
    (τ : PosStrategy V) (v₀ : V) (k : ℕ)
    (ho : G.owner (G.playOf σ τ.toHist v₀ k) = false) :
    G.playOf σ τ.toHist v₀ (k + 1) = τ (G.playOf σ τ.toHist v₀ k) := by
  have hne : G.owner (G.playOf σ τ.toHist v₀ k) ≠ true := by
    rw [ho]
    exact Bool.false_ne_true
  rw [playOf_succ, ite_eq_right hne]
  rfl

private theorem extend_subWin_strategy {V : Type*} [Fintype V] (G : ParityGame V)
    {plr : Bool} {σ : PosStrategy V} {W : Finset V} (hW : G.SubWin univ plr σ W) :
    ∃ σ' : PosStrategy V, G.IsLegalPos plr σ' ∧
      ∀ v₀ ∈ W, ∀ π : ℕ → V,
        π 0 = v₀ →
        (∀ k : ℕ, G.adj (π k) (π (k + 1))) →
        (∀ k : ℕ, G.owner (π k) = plr → π (k + 1) = σ' (π k)) →
        G.WinsPlay plr π := by
  classical
  choose f_any hf_any using G.sinkFree
  let σ' : PosStrategy V := fun u => if u ∈ W then σ u else f_any u
  have hleg : G.IsLegalPos plr σ' := fun u ho => by
    by_cases hu : u ∈ W
    · simp only [σ', hu, ↓reduceIte]
      exact (hW.closed_own u hu ho).1
    · simp only [σ', hu, ↓reduceIte]
      exact hf_any u
  refine ⟨σ', hleg, fun v₀ hv₀ π h0 hadj hπ => ?_⟩
  have hUπ : ∀ k : ℕ, π k ∈ (univ : Finset V) ∧ G.adj (π k) (π (k + 1)) :=
    fun k => ⟨mem_univ _, hadj k⟩
  have hstay : ∀ k : ℕ, π k ∈ W := by
    intro k
    induction k with
    | zero => exact h0 ▸ hv₀
    | succ k ih =>
      by_cases ho : G.owner (π k) = plr
      · rw [hπ k ho]
        dsimp only [σ']
        rw [ite_eq_left ih]
        exact (hW.closed_own (π k) ih ho).2
      · exact hW.closed_opp (π k) ih ho (π (k + 1)) (mem_univ _) (hadj k)
  refine hW.wins v₀ hv₀ π h0 hUπ fun k ho => ?_
  rw [hπ k ho]
  dsimp only [σ']
  exact ite_eq_left (hstay k)

private theorem extend_subWin_to_posWinsEven {V : Type*} [Fintype V] (G : ParityGame V)
    {σ : PosStrategy V} {W : Finset V} (hW : G.SubWin univ true σ W) :
    ∃ σ_E : PosStrategy V, ∀ v ∈ W, G.PosWinsEvenFrom σ_E v := by
  obtain ⟨σ_E, hleg, hwin⟩ := G.extend_subWin_strategy hW
  exact ⟨σ_E, fun v₀ hv₀ => ⟨hleg, fun τ hτ =>
    hwin v₀ hv₀ (G.playOf σ_E.toHist τ v₀) rfl
      (G.playOf_adj (isLegalHist_toHist hleg) hτ v₀)
      (fun k ho => G.playOf_posEven_succ σ_E τ v₀ k ho)⟩⟩

private theorem extend_subWin_to_posWinsOdd {V : Type*} [Fintype V] (G : ParityGame V)
    {τ : PosStrategy V} {W : Finset V} (hW : G.SubWin univ false τ W) :
    ∃ τ_O : PosStrategy V, ∀ v ∈ W, G.PosWinsOddFrom τ_O v := by
  obtain ⟨τ_O, hleg, hwin⟩ := G.extend_subWin_strategy hW
  exact ⟨τ_O, fun v₀ hv₀ => ⟨hleg, fun σ hσ =>
    hwin v₀ hv₀ (G.playOf σ τ_O.toHist v₀) rfl
      (G.playOf_adj hσ (isLegalHist_toHist hleg) v₀)
      (fun k ho => G.playOf_posOdd_succ σ τ_O v₀ k ho)⟩⟩

private theorem finset_mem_iff_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V} {S T : Set V} (hunion : A ∪ B = univ)
    (hA : ∀ v ∈ A, v ∈ S) (hB : ∀ v ∈ B, v ∈ T) (hdisj : Disjoint S T) (v : V) :
    v ∈ A ↔ v ∈ S := by
  refine ⟨hA v, fun hv => ?_⟩
  rcases mem_union.mp (hunion.symm ▸ mem_univ v) with h1 | h2
  · exact h1
  · exact absurd (hB v h2) (Set.disjoint_left.mp hdisj hv)

private theorem disjoint_winEven_winOdd {V : Type*} [Finite V] (G : ParityGame V) :
    Disjoint G.winEven G.winOdd := by
  have : Fintype V := Fintype.ofFinite V
  rw [Set.disjoint_left]
  rintro v₀ ⟨σ, hσ, hwinE⟩ ⟨τ, hτ, hwinO⟩
  have hE := hwinE τ hτ
  have hO := hwinO σ hσ
  obtain ⟨_, _, hnotO⟩ := G.evenWinsPlay_iff_limSup_and_not_odd (G.playOf σ τ v₀)
  exact hnotO.mp hE hO

private theorem posWinsEvenFrom_mem_winEven {V : Type*} {G : ParityGame V} {σ : PosStrategy V}
    {v₀ : V} (h : G.PosWinsEvenFrom σ v₀) : v₀ ∈ G.winEven :=
  ⟨σ.toHist, isLegalHist_toHist h.1, h.2⟩

private theorem posWinsOddFrom_mem_winOdd {V : Type*} {G : ParityGame V} {τ : PosStrategy V}
    {v₀ : V} (h : G.PosWinsOddFrom τ v₀) : v₀ ∈ G.winOdd :=
  ⟨τ.toHist, isLegalHist_toHist h.1, h.2⟩

private theorem zielonkaOn_univ_char {V : Type*} [Fintype V] [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] :
    (∀ v : V, v ∈ (G.zielonkaOn univ).1 ↔ v ∈ G.winEven) ∧
    (∀ v : V, v ∈ (G.zielonkaOn univ).2 ↔ v ∈ G.winOdd) ∧
    (∃ σ_E : PosStrategy V, ∀ v ∈ G.winEven, G.PosWinsEvenFrom σ_E v) ∧
    (∃ τ_O : PosStrategy V, ∀ v ∈ G.winOdd, G.PosWinsOddFrom τ_O v) := by
  have huniv_sub : G.IsSubarena (univ : Finset V) := fun u _ =>
    let ⟨v, hadj⟩ := G.sinkFree u
    ⟨v, mem_univ v, hadj⟩
  obtain ⟨_, hunion, ⟨σ, hσ⟩, ⟨τ, hτ⟩⟩ := G.zielonkaOn_spec univ huniv_sub
  obtain ⟨σ_E, hσE⟩ := G.extend_subWin_to_posWinsEven hσ
  obtain ⟨τ_O, hτO⟩ := G.extend_subWin_to_posWinsOdd hτ
  have hdisj := G.disjoint_winEven_winOdd
  have hE_eq : ∀ v : V, v ∈ (G.zielonkaOn univ).1 ↔ v ∈ G.winEven :=
    finset_mem_iff_of_partition hunion
      (fun v hv => posWinsEvenFrom_mem_winEven (hσE v hv))
      (fun v hv => posWinsOddFrom_mem_winOdd (hτO v hv)) hdisj
  have hO_eq : ∀ v : V, v ∈ (G.zielonkaOn univ).2 ↔ v ∈ G.winOdd :=
    finset_mem_iff_of_partition
      (union_comm (G.zielonkaOn univ).1 (G.zielonkaOn univ).2 ▸ hunion)
      (fun v hv => posWinsOddFrom_mem_winOdd (hτO v hv))
      (fun v hv => posWinsEvenFrom_mem_winEven (hσE v hv)) hdisj.symm
  exact ⟨hE_eq, hO_eq,
    ⟨σ_E, fun v hv => hσE v ((hE_eq v).mpr hv)⟩,
    ⟨τ_O, fun v hv => hτO v ((hO_eq v).mpr hv)⟩⟩

/-- Uniform positional determinacy of finite parity games ([EmersonJutla1991], [Mostowski1991],
[McNaughton1993], [Zielonka1998]). -/
theorem positional_determinacy {V : Type*} [Finite V] (G : ParityGame V) :
    Disjoint G.winEven G.winOdd ∧
    G.winEven ∪ G.winOdd = Set.univ ∧
    (∃ σ_E : PosStrategy V, ∀ v ∈ G.winEven, G.PosWinsEvenFrom σ_E v) ∧
    (∃ τ_O : PosStrategy V, ∀ v ∈ G.winOdd, G.PosWinsOddFrom τ_O v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have huniv_sub : G.IsSubarena (univ : Finset V) := fun u _ =>
    let ⟨v, hadj⟩ := G.sinkFree u
    ⟨v, mem_univ v, hadj⟩
  obtain ⟨_, hunion, _, _⟩ := G.zielonkaOn_spec univ huniv_sub
  obtain ⟨hE_eq, hO_eq, hσE, hτO⟩ := G.zielonkaOn_univ_char
  refine ⟨G.disjoint_winEven_winOdd, ?_, hσE, hτO⟩
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases mem_union.mp (hunion.symm ▸ mem_univ v) with h1 | h2
  · exact Or.inl ((hE_eq v).mp h1)
  · exact Or.inr ((hO_eq v).mp h2)

/-- Exact soundness and completeness of the executable Zielonka solver `zielonkaEven`
([Zielonka1998]). -/
theorem mem_zielonkaEven_iff {V : Type*} [Fintype V] [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] (v : V) :
    (v ∈ G.zielonkaEven ↔ v ∈ G.winEven) ∧
    (v ∈ (G.zielonkaOn univ).2 ↔ v ∈ G.winOdd) := by
  obtain ⟨hE_eq, hO_eq, _, _⟩ := G.zielonkaOn_univ_char
  exact ⟨hE_eq v, hO_eq v⟩

end ParityGame

/-! ### Part 3: Jurdziński small parity progress measures and polynomial certificates -/

/-- Agreement of `h`-tuples on all odd-priority coordinates `2 * i + 1 ≥ p`. -/
@[expose] def tupleEqAbove {h : ℕ} (p : ℕ) (x y : Fin h → ℕ) : Prop :=
  ∀ i : Fin h, p ≤ 2 * i.val + 1 → x i = y i

/-- Strict reverse-lexicographic inequality `x <_p y` on coordinates `2 * i + 1 ≥ p`. -/
@[expose] def tupleLtAbove {h : ℕ} (p : ℕ) (x y : Fin h → ℕ) : Prop :=
  ∃ i : Fin h, p ≤ 2 * i.val + 1 ∧ x i < y i ∧ ∀ j : Fin h, i < j → x j = y j

/-- Weak reverse-lexicographic inequality `x ≤_p y` on coordinates `2 * i + 1 ≥ p`. -/
@[expose] def tupleLeAbove {h : ℕ} (p : ℕ) (x y : Fin h → ℕ) : Prop :=
  tupleEqAbove p x y ∨ tupleLtAbove p x y

/-- Jurdziński one-step edge progress relation (`none` represents the losing sentinel `⊤`)
([Jurdzinski2000]). -/
@[expose] def ProgStep {h : ℕ} (p : ℕ) : Option (Fin h → ℕ) → Option (Fin h → ℕ) → Prop
  | none, _ => True
  | some _, none => False
  | some x, some y => if p % 2 = 0 then tupleLeAbove p y x else tupleLtAbove p y x

/-- Computable Boolean evaluator for `ProgStep p a b`. -/
@[expose] def progStepBool {h : ℕ} (p : ℕ) : Option (Fin h → ℕ) → Option (Fin h → ℕ) → Bool
  | none, _ => true
  | some _, none => false
  | some x, some y =>
    let lt := (List.finRange h).any fun i =>
      decide (p ≤ 2 * i.val + 1 ∧ y i < x i) &&
        (List.finRange h).all fun j => decide (i < j → y j = x j)
    if p % 2 = 0 then
      lt || (List.finRange h).all fun i => decide (p ≤ 2 * i.val + 1 → y i = x i)
    else lt

/-- Exact equivalence between `progStepBool` and `ProgStep`. -/
@[simp] theorem progStepBool_eq_true_iff {h : ℕ} (p : ℕ) (a b : Option (Fin h → ℕ)) :
    progStepBool p a b = true ↔ ProgStep p a b := by
  cases a with
  | none => simp only [progStepBool, ProgStep]
  | some x =>
    cases b with
    | none => simp only [progStepBool, ProgStep, Bool.false_eq_true]
    | some y =>
      have hlt_iff :
          ((List.finRange h).any fun i =>
            decide (p ≤ 2 * i.val + 1 ∧ y i < x i) &&
              (List.finRange h).all fun j => decide (i < j → y j = x j)) = true ↔
          tupleLtAbove p y x := by
        simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
          decide_eq_true_eq, List.all_eq_true, true_implies, tupleLtAbove, and_assoc]
      have heq_iff :
          ((List.finRange h).all fun i => decide (p ≤ 2 * i.val + 1 → y i = x i)) = true ↔
          tupleEqAbove p y x := by
        simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
          tupleEqAbove]
      simp only [progStepBool, ProgStep]
      split_ifs
      · simp only [Bool.or_eq_true, hlt_iff, heq_iff, tupleLeAbove, or_comm]
      · exact hlt_iff

/-- Jurdziński small progress measure assigning each vertex `none` or `Fin h → Fin (|V| + 1)`. -/
abbrev SmallMeasure (V : Type*) [Fintype V] (h : ℕ) : Type _ :=
  V → Option (Fin h → Fin (Fintype.card V + 1))

/-- Cast a bounded tuple in `SmallMeasure V h` to `Option (Fin h → ℕ)`. -/
@[expose] def SmallMeasure.valAt {V : Type*} [Fintype V] {h : ℕ}
    (μ : SmallMeasure V h) (u : V) : Option (Fin h → ℕ) :=
  (μ u).map fun f i => (f i).val

private def tupleRankAbove {h : ℕ} (B i₀ : ℕ) (x : Fin h → ℕ) : ℕ :=
  ∑ j : Fin h, if i₀ ≤ j.val then x j * B ^ (j.val - i₀) else 0

private theorem sum_pow_lt_pow {B : ℕ} (hB : 1 ≤ B) :
    ∀ k : ℕ, ∑ t ∈ range k, (B - 1) * B ^ t < B ^ k
  | 0 => by simp only [range_zero, sum_empty, pow_zero, Nat.zero_lt_one]
  | k + 1 => by
    rw [sum_range_succ]
    have ih := sum_pow_lt_pow hB k
    have hmul : (B - 1) * B ^ k + B ^ k = B ^ (k + 1) := by
      rw [Nat.pow_succ']
      have hsub : B - 1 + 1 = B := Nat.sub_add_cancel hB
      calc (B - 1) * B ^ k + B ^ k = (B - 1 + 1) * B ^ k := by rw [Nat.add_mul, Nat.one_mul]
        _ = B * B ^ k := by rw [hsub]
    omega

private theorem tupleRankAbove_eq_of_eqAbove {h : ℕ} {B i₀ : ℕ} {x y : Fin h → ℕ}
    (hEq : tupleEqAbove (2 * i₀ + 1) x y) :
    tupleRankAbove B i₀ x = tupleRankAbove B i₀ y := by
  unfold tupleRankAbove
  refine sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [hEq j (by omega)]
  · rfl

private theorem tupleRankAbove_split {h : ℕ} (B i₀ : ℕ) (i : Fin h) (hi₀ : i₀ ≤ i.val)
    (z : Fin h → ℕ) :
    tupleRankAbove B i₀ z =
      (∑ j ∈ univ.filter fun j : Fin h => i₀ ≤ j.val ∧ j.val < i.val,
        z j * B ^ (j.val - i₀)) +
      z i * B ^ (i.val - i₀) +
      (∑ j ∈ univ.filter fun j : Fin h => i.val < j.val,
        z j * B ^ (j.val - i₀)) := by
  let lowSet : Finset (Fin h) := univ.filter fun j : Fin h => i₀ ≤ j.val ∧ j.val < i.val
  let hiSet : Finset (Fin h) := univ.filter fun j : Fin h => i.val < j.val
  unfold tupleRankAbove
  have h1 : ∀ j : Fin h,
      (if i₀ ≤ j.val then z j * B ^ (j.val - i₀) else 0) =
      (if j ∈ lowSet then z j * B ^ (j.val - i₀) else 0) +
      (if j = i then z j * B ^ (j.val - i₀) else 0) +
      (if j ∈ hiSet then z j * B ^ (j.val - i₀) else 0) := by
    intro j
    simp only [lowSet, hiSet, mem_filter, mem_univ, true_and]
    by_cases hji : j = i
    · subst hji
      simp only [hi₀, lt_irrefl, and_false, ↓reduceIte, zero_add, add_zero]
    · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
      by_cases hle : i₀ ≤ j.val
      · by_cases hlt : j.val < i.val
        · have hng : ¬ i.val < j.val := by omega
          simp only [hle, hlt, and_self, hji, hng, ↓reduceIte, add_zero]
        · have hgt : i.val < j.val := by omega
          simp only [hle, hlt, and_false, hji, hgt, ↓reduceIte, zero_add]
      · have hng : ¬ i.val < j.val := by omega
        simp only [hle, false_and, hji, hng, ↓reduceIte, add_zero]
  simp_rw [h1, sum_add_distrib]
  rw [Fintype.sum_ite_mem lowSet, Fintype.sum_ite_mem hiSet]
  simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  rfl

private theorem tupleRankAbove_low_lt {h : ℕ} {B i₀ : ℕ} (hB : 1 ≤ B) (i : Fin h)
    {x : Fin h → ℕ} (hx : ∀ j : Fin h, x j < B) :
    ∑ j ∈ univ.filter fun j : Fin h => i₀ ≤ j.val ∧ j.val < i.val,
      x j * B ^ (j.val - i₀) < B ^ (i.val - i₀) := by
  let lowSet : Finset (Fin h) := univ.filter fun j : Fin h => i₀ ≤ j.val ∧ j.val < i.val
  have hle1 : ∑ j ∈ lowSet, x j * B ^ (j.val - i₀) ≤
      ∑ j ∈ lowSet, (B - 1) * B ^ (j.val - i₀) := by
    refine sum_le_sum fun j _ => Nat.mul_le_mul_right _ ?_
    have := hx j
    omega
  have hmap : lowSet.image (fun j : Fin h => j.val - i₀) ⊆ range (i.val - i₀) := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    have ⟨h1, h2⟩ := (mem_filter.mp hj).2
    exact mem_range.mpr (by omega)
  have hsum_img : ∑ j ∈ lowSet, (B - 1) * B ^ (j.val - i₀) =
      ∑ t ∈ lowSet.image (fun j : Fin h => j.val - i₀), (B - 1) * B ^ t := by
    symm
    refine sum_image fun a ha b hb hab => ?_
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    exact Fin.ext (by omega)
  have hinj : ∑ j ∈ lowSet, (B - 1) * B ^ (j.val - i₀) ≤
      ∑ t ∈ range (i.val - i₀), (B - 1) * B ^ t := by
    rw [hsum_img]
    exact sum_le_sum_of_subset hmap
  exact Nat.lt_of_le_of_lt (le_trans hle1 hinj) (sum_pow_lt_pow hB (i.val - i₀))

private theorem tupleRankAbove_lt_of_ltAbove {h : ℕ} {B i₀ : ℕ} (hB : 1 ≤ B) {x y : Fin h → ℕ}
    (hx : ∀ j : Fin h, x j < B) (hLt : tupleLtAbove (2 * i₀ + 1) x y) :
    tupleRankAbove B i₀ x < tupleRankAbove B i₀ y := by
  obtain ⟨i, hi_ge, hxy_i, hhi⟩ := hLt
  have hi₀ : i₀ ≤ i.val := by omega
  rw [tupleRankAbove_split B i₀ i hi₀ x, tupleRankAbove_split B i₀ i hi₀ y]
  have hhi_eq :
      ∑ j ∈ univ.filter fun j : Fin h => i.val < j.val, x j * B ^ (j.val - i₀) =
      ∑ j ∈ univ.filter fun j : Fin h => i.val < j.val, y j * B ^ (j.val - i₀) := by
    refine sum_congr rfl fun j hj => ?_
    rw [hhi j (mem_filter.mp hj).2]
  rw [hhi_eq]
  have hlow_lt := tupleRankAbove_low_lt hB i hx (i₀ := i₀)
  have hmul_step : (x i + 1) * B ^ (i.val - i₀) ≤ y i * B ^ (i.val - i₀) :=
    Nat.mul_le_mul_right _ hxy_i
  have hadd : x i * B ^ (i.val - i₀) + B ^ (i.val - i₀) = (x i + 1) * B ^ (i.val - i₀) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Monotonicity of `tupleLeAbove` in the priority threshold. -/
theorem tupleLeAbove_mono {h : ℕ} {p q : ℕ} (hpq : p ≤ q) {x y : Fin h → ℕ}
    (hLe : tupleLeAbove p x y) : tupleLeAbove q x y := by
  rcases hLe with hEq | ⟨i, hip, hxy, hhi⟩
  · exact Or.inl fun j hj => hEq j (le_trans hpq hj)
  · by_cases hiq : q ≤ 2 * i.val + 1
    · exact Or.inr ⟨i, hiq, hxy, hhi⟩
    · exact Or.inl fun j hj => hhi j (Fin.lt_def.mpr (by omega))

private theorem tupleLtAbove_of_progStep_odd {h : ℕ} {i₀ : ℕ} {x y : Fin h → ℕ}
    (hStep : ProgStep (2 * i₀ + 1) (some x) (some y)) :
    tupleLtAbove (2 * i₀ + 1) y x := by
  have hodd : (2 * i₀ + 1) % 2 ≠ 0 := by omega
  simpa only [ProgStep, hodd, ↓reduceIte] using hStep

private theorem tupleLeAbove_of_progStep_le {h : ℕ} {p i₀ : ℕ} (hpi : p ≤ 2 * i₀ + 1)
    {x y : Fin h → ℕ} (hStep : ProgStep p (some x) (some y)) :
    tupleLeAbove (2 * i₀ + 1) y x := by
  simp only [ProgStep] at hStep
  split_ifs at hStep
  · exact tupleLeAbove_mono hpi hStep
  · exact tupleLeAbove_mono hpi (Or.inr hStep)

private theorem no_inf_strict_descent {R : ℕ → ℕ} {N : ℕ}
    (hmono : ∀ k ≥ N, R (k + 1) ≤ R k)
    (hstrict : ∀ M ≥ N, ∃ k ≥ M, R (k + 1) < R k) : False := by
  have hmono_ge : ∀ a b : ℕ, N ≤ a → a ≤ b → R b ≤ R a := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans (hmono (a + d) (by omega)) (ih (by omega))
  suffices ∀ m : ℕ, ∀ k ≥ N, R k = m → False from this (R N) N le_rfl rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hkN hRm
    obtain ⟨j, hjk, hjlt⟩ := hstrict k hkN
    have hle : R j ≤ R k := hmono_ge k j hkN hjk
    exact ih (R (j + 1)) (by omega) (j + 1) (by omega) rfl

namespace ParityGame

/-- `μ` is a valid Jurdziński small parity progress measure with sharp odd-priority caps
([Jurdzinski2000]). -/
@[expose] def IsSmallProgressMeasure {V : Type*} [Fintype V] (G : ParityGame V) (h : ℕ)
    (μ : SmallMeasure V h) : Prop :=
  (∀ (u : V) (f : Fin h → Fin (Fintype.card V + 1)) (i : Fin h),
    μ u = some f → (f i).val ≤ (univ.filter fun w : V => G.prio w = 2 * i.val + 1).card) ∧
  ∀ u : V,
    if G.owner u = true then ∃ v : V, G.adj u v ∧ ProgStep (G.prio u) (μ.valAt u) (μ.valAt v)
    else ∀ v : V, G.adj u v → ProgStep (G.prio u) (μ.valAt u) (μ.valAt v)

/-- Local strategy progress witness for a candidate positional Even strategy `σ`. -/
@[expose] def IsStrategyMeasure {V : Type*} [Fintype V] (G : ParityGame V) (h : ℕ)
    (σ : PosStrategy V) (μ : SmallMeasure V h) : Prop :=
  ∀ u : V,
    if G.owner u = true then ProgStep (G.prio u) (μ.valAt u) (μ.valAt (σ u))
    else ∀ v : V, G.adj u v → ProgStep (G.prio u) (μ.valAt u) (μ.valAt v)

private theorem strategyMeasure_play_step {V : Type*} [Fintype V] (G : ParityGame V) {h : ℕ}
    {σ : PosStrategy V} (hσ : G.IsLegalPos true σ) {τ : HistStrategy V}
    (hτ : G.IsLegalHist false τ) {μ : SmallMeasure V h} (hμ : G.IsStrategyMeasure h σ μ)
    {v₀ : V} (hv₀ : (μ v₀).isSome) :
    ∀ k : ℕ, (μ (G.playOf σ.toHist τ v₀ k)).isSome ∧
      ProgStep (G.prio (G.playOf σ.toHist τ v₀ k))
        (μ.valAt (G.playOf σ.toHist τ v₀ k)) (μ.valAt (G.playOf σ.toHist τ v₀ (k + 1))) := by
  let π := G.playOf σ.toHist τ v₀
  have hps_at : ∀ k : ℕ, ProgStep (G.prio (π k)) (μ.valAt (π k)) (μ.valAt (π (k + 1))) := by
    intro k
    have hloc := hμ (π k)
    by_cases ho : G.owner (π k) = true
    · rw [ite_eq_left ho] at hloc
      dsimp only [π] at ho ⊢
      rw [G.playOf_posEven_succ σ τ v₀ k ho]
      exact hloc
    · rw [ite_eq_right ho] at hloc
      exact hloc (π (k + 1)) (G.playOf_adj (isLegalHist_toHist hσ) hτ v₀ k)
  have hsome : ∀ k : ℕ, (μ (π k)).isSome := by
    intro k
    induction k with
    | zero => exact hv₀
    | succ k ih =>
      have hps := hps_at k
      cases hk : μ (π k) with
      | none => simp only [hk, Option.isSome_none, Bool.false_eq_true] at ih
      | some _ =>
        cases hk1 : μ (π (k + 1)) with
        | none =>
          simp only [SmallMeasure.valAt, hk, hk1, Option.map_some, Option.map_none, ProgStep] at hps
        | some _ => rfl
  exact fun k => ⟨hsome k, hps_at k⟩

/-- Any play admitting bounded `h`-tuples obeying `ProgStep` at every edge is won by Even. -/
theorem evenWinsPlay_of_bounded_progStep {V : Type*} [Finite V] (G : ParityGame V) {h B : ℕ}
    {π : ℕ → V} (valOf : ℕ → Fin h → ℕ) (hval_lt : ∀ k : ℕ, ∀ j : Fin h, valOf k j < B)
    (hstep : ∀ k : ℕ, ProgStep (G.prio (π k)) (some (valOf k)) (some (valOf (k + 1)))) :
    G.EvenWinsPlay π := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨_, _, hnotO⟩ := G.evenWinsPlay_iff_limSup_and_not_odd π
  rw [hnotO]
  rintro ⟨p, ⟨i₀, rfl⟩, hinf, N, hbd⟩
  obtain ⟨k₀, _, hpk₀⟩ := hinf 0
  have hps₀ := hstep k₀
  rw [hpk₀] at hps₀
  obtain ⟨j₀, _, _, _⟩ := tupleLtAbove_of_progStep_odd hps₀
  have hB : 1 ≤ B := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hval_lt 0 j₀))
  let R : ℕ → ℕ := fun k => tupleRankAbove B i₀ (valOf k)
  have hmono : ∀ k ≥ N, R (k + 1) ≤ R k := by
    intro k hk
    rcases tupleLeAbove_of_progStep_le (hbd k hk) (hstep k) with hEq | hLt
    · exact le_of_eq (tupleRankAbove_eq_of_eqAbove hEq)
    · exact le_of_lt (tupleRankAbove_lt_of_ltAbove hB (hval_lt (k + 1)) hLt)
  have hstrict : ∀ M ≥ N, ∃ k ≥ M, R (k + 1) < R k := by
    intro M _
    obtain ⟨k, hkM, hpk⟩ := hinf M
    have hps := hstep k
    rw [hpk] at hps
    exact ⟨k, hkM, tupleRankAbove_lt_of_ltAbove hB (hval_lt (k + 1))
      (tupleLtAbove_of_progStep_odd hps)⟩
  exact no_inf_strict_descent hmono hstrict

private theorem strategyMeasure_sound {V : Type*} [Fintype V] (G : ParityGame V) {h : ℕ}
    {σ : PosStrategy V} (hσ : G.IsLegalPos true σ)
    {μ : SmallMeasure V h} (hμ : G.IsStrategyMeasure h σ μ) {v₀ : V} (hv₀ : (μ v₀).isSome) :
    G.PosWinsEvenFrom σ v₀ := by
  refine ⟨hσ, fun τ hτ => ?_⟩
  let π := G.playOf σ.toHist τ v₀
  have hstep := G.strategyMeasure_play_step hσ hτ hμ hv₀
  let valOf : ℕ → Fin h → ℕ := fun k =>
    match μ (π k) with
    | none => fun _ => 0
    | some f => fun i => (f i).val
  have hval_lt : ∀ k : ℕ, ∀ j : Fin h, valOf k j < Fintype.card V + 1 := by
    intro k j
    dsimp only [valOf]
    cases μ (π k) with
    | none => exact Nat.succ_pos _
    | some f => exact (f j).isLt
  have hvalAt_eq : ∀ k : ℕ, μ.valAt (π k) = some (valOf k) := by
    intro k
    have hs : (μ (π k)).isSome := (hstep k).1
    dsimp only [valOf, SmallMeasure.valAt]
    cases hk : μ (π k) with
    | none => simp only [hk, Option.isSome_none, Bool.false_eq_true] at hs
    | some _ => rfl
  refine G.evenWinsPlay_of_bounded_progStep valOf hval_lt fun k => ?_
  have hps := (hstep k).2
  rwa [hvalAt_eq k, hvalAt_eq (k + 1)] at hps

private def shiftOddStrategy {V : Type*} [DecidableEq V] (f_any : V → V) (u v : V)
    (τ : HistStrategy V) : HistStrategy V :=
  fun h =>
    match h.val with
    | [] => v
    | [x] => if x = u then v else f_any x
    | _ :: a :: rest => τ ⟨a :: rest, List.cons_ne_nil a rest⟩

private theorem shiftOddStrategy_isLegal {V : Type*} [DecidableEq V] (G : ParityGame V)
    {f_any : V → V} (hf_any : ∀ x : V, G.adj x (f_any x)) {u v : V}
    (hOd : G.owner u = false → G.adj u v) {τ : HistStrategy V} (hτ : G.IsLegalHist false τ) :
    G.IsLegalHist false (shiftOddStrategy f_any u v τ) := by
  intro ⟨l, hl⟩ ho
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.getLast_singleton] at ho ⊢
      dsimp only [shiftOddStrategy]
      by_cases hxu : x = u
      · subst hxu
        simp only [↓reduceIte]
        exact hOd ho
      · simp only [hxu, ↓reduceIte]
        exact hf_any x
    | cons a rest =>
      simp only [List.getLast_cons (List.cons_ne_nil a rest)] at ho ⊢
      exact hτ ⟨a :: rest, List.cons_ne_nil a rest⟩ ho

private theorem shiftOddStrategy_playPrefix {V : Type*} [DecidableEq V] (G : ParityGame V)
    (f_any : V → V) (σ : PosStrategy V) (u v : V) (τ : HistStrategy V)
    (hEv : G.owner u = true → v = σ u) :
    ∀ k : ℕ,
      (G.playPrefix σ.toHist (shiftOddStrategy f_any u v τ) u (k + 1)).val =
        u :: (G.playPrefix σ.toHist τ v k).val
  | 0 => by
    change [u, if G.owner u = true then σ u else if u = u then v else f_any u] = [u, v]
    cases ho : G.owner u
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, hEv ho]
  | k + 1 => by
    let τ' := shiftOddStrategy f_any u v τ
    have ih : (G.playPrefix σ.toHist τ' u (k + 1)).val =
        u :: (G.playPrefix σ.toHist τ v k).val :=
      G.shiftOddStrategy_playPrefix f_any σ u v τ hEv k
    have hne := (G.playPrefix σ.toHist τ v k).property
    have hlast : (G.playPrefix σ.toHist τ' u (k + 1)).val.getLast
        (G.playPrefix σ.toHist τ' u (k + 1)).property =
        (G.playPrefix σ.toHist τ v k).val.getLast hne := by
      simp only [ih, List.getLast_cons hne]
    have hcons : τ' (G.playPrefix σ.toHist τ' u (k + 1)) = τ (G.playPrefix σ.toHist τ v k) := by
      rcases hq : G.playPrefix σ.toHist τ v k with ⟨ql, hql⟩
      cases ql with
      | nil => exact absurd rfl hql
      | cons a rest =>
        dsimp only [τ', shiftOddStrategy]
        rw [ih, hq]
    have hstep_nxt :
        (if G.owner ((G.playPrefix σ.toHist τ' u (k + 1)).val.getLast
            (G.playPrefix σ.toHist τ' u (k + 1)).property) = true
         then σ.toHist (G.playPrefix σ.toHist τ' u (k + 1))
         else τ' (G.playPrefix σ.toHist τ' u (k + 1))) =
        (if G.owner ((G.playPrefix σ.toHist τ v k).val.getLast hne) = true
         then σ.toHist (G.playPrefix σ.toHist τ v k)
         else τ (G.playPrefix σ.toHist τ v k)) := by
      rw [hlast]
      split_ifs
      · simp only [PosStrategy.toHist, hlast]
      · exact hcons
    change (G.playPrefix σ.toHist τ' u (k + 1)).val ++
        [if G.owner ((G.playPrefix σ.toHist τ' u (k + 1)).val.getLast
            (G.playPrefix σ.toHist τ' u (k + 1)).property) = true
         then σ.toHist (G.playPrefix σ.toHist τ' u (k + 1))
         else τ' (G.playPrefix σ.toHist τ' u (k + 1))] =
      u :: ((G.playPrefix σ.toHist τ v k).val ++
        [if G.owner ((G.playPrefix σ.toHist τ v k).val.getLast hne) = true
         then σ.toHist (G.playPrefix σ.toHist τ v k)
         else τ (G.playPrefix σ.toHist τ v k)])
    rw [hstep_nxt, ih, List.cons_append]

private theorem posWinsEvenFrom_of_step {V : Type*} {G : ParityGame V} {σ : PosStrategy V}
    {u v : V} (hu : G.PosWinsEvenFrom σ u) (hEv : G.owner u = true → v = σ u)
    (hOd : G.owner u = false → G.adj u v) :
    G.PosWinsEvenFrom σ v := by
  classical
  choose f_any hf_any using G.sinkFree
  refine ⟨hu.1, fun τ hτ => ?_⟩
  let τ' := shiftOddStrategy f_any u v τ
  have hτ' : G.IsLegalHist false τ' := G.shiftOddStrategy_isLegal hf_any hOd hτ
  have hw := (G.evenWinsPlay_shift_iff (G.playOf σ.toHist τ' u) 1).mpr (hu.2 τ' hτ')
  have heq : (fun k => G.playOf σ.toHist τ' u (1 + k)) = G.playOf σ.toHist τ v := by
    funext k
    rw [Nat.add_comm]
    have hpref : (G.playPrefix σ.toHist τ' u (k + 1)).val =
        u :: (G.playPrefix σ.toHist τ v k).val :=
      G.shiftOddStrategy_playPrefix f_any σ u v τ hEv k
    simp only [playOf, hpref, List.getLast_cons (G.playPrefix σ.toHist τ v k).property]
  rwa [heq] at hw

private theorem posWinsEvenFrom_step {V : Type*} {G : ParityGame V} {σ : PosStrategy V} {u : V}
    (hu : G.PosWinsEvenFrom σ u) :
    (G.owner u = true → G.PosWinsEvenFrom σ (σ u)) ∧
    (G.owner u = false → ∀ v : V, G.adj u v → G.PosWinsEvenFrom σ v) :=
  ⟨fun ho => posWinsEvenFrom_of_step hu (fun _ => rfl)
      (fun h => absurd (ho.symm.trans h) Bool.false_ne_true.symm),
   fun ho _ hadj => posWinsEvenFrom_of_step hu
      (fun h => absurd (ho.symm.trans h) Bool.false_ne_true) (fun _ => hadj)⟩

private inductive PathIn {V : Type*} (W : Finset V) (E : V → V → Prop) :
    V → List V → V → Prop
  | nil {u : V} : u ∈ W → PathIn W E u [] u
  | cons {u v w : V} {l : List V} :
      u ∈ W → E u v → PathIn W E v l w → PathIn W E u (u :: l) w

private theorem PathIn.mem_left {V : Type*} {W : Finset V} {E : V → V → Prop}
    {u w : V} {l : List V} (h : PathIn W E u l w) : u ∈ W := by
  cases h with
  | nil hu => exact hu
  | cons hu _ _ => exact hu

private theorem PathIn.mem_list {V : Type*} {W : Finset V} {E : V → V → Prop}
    {u w : V} {l : List V} (h : PathIn W E u l w) : ∀ x ∈ l, x ∈ W := by
  induction h with
  | nil _ =>
    intro x hx
    cases hx
  | cons hu _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hu
    · exact ih x hmem

private theorem PathIn.mono {V : Type*} {W₁ W₂ : Finset V} {E₁ E₂ : V → V → Prop}
    (hW : W₁ ⊆ W₂) (hE : ∀ u v, u ∈ W₁ → v ∈ W₁ → E₁ u v → E₂ u v)
    {u w : V} {l : List V} (h : PathIn W₁ E₁ u l w) : PathIn W₂ E₂ u l w := by
  induction h with
  | nil hu => exact .nil (hW hu)
  | cons hu he hrest ih => exact .cons (hW hu) (hE _ _ hu hrest.mem_left he) ih

private def NoOddCycle {V : Type*} (W : Finset V) (E : V → V → Prop) (prio : V → ℕ) : Prop :=
  ∀ (u : V) (l : List V), PathIn W E u l u → l ≠ [] →
    ∃ p : ℕ, Even p ∧ (∃ v ∈ l, prio v = p) ∧ ∀ v ∈ l, prio v ≤ p

private theorem exists_dup_of_not_nodup_filter {V : Type*} (L : List V) (q : V → Bool)
    (hdup : ¬ (L.filter q).Nodup) :
    ∃ (x : V) (pre mid suf : List V), L = pre ++ (x :: mid) ++ (x :: suf) ∧ q x = true := by
  induction L with
  | nil => exact absurd List.nodup_nil hdup
  | cons y ys ih =>
    simp only [List.filter_cons] at hdup
    split_ifs at hdup with hqy
    · rw [List.nodup_cons] at hdup
      by_cases hy_mem : y ∈ ys.filter q
      · obtain ⟨mid, suf, hys⟩ := List.append_of_mem (List.mem_filter.mp hy_mem).1
        refine ⟨y, [], mid, suf, ?_, hqy⟩
        rw [hys]
        simp only [List.nil_append, List.cons_append]
      · have hrest : ¬ (ys.filter q).Nodup := fun hnd_ys => hdup ⟨hy_mem, hnd_ys⟩
        obtain ⟨x, pre, mid, suf, hys, hqx⟩ := ih hrest
        refine ⟨x, y :: pre, mid, suf, ?_, hqx⟩
        rw [hys]
        simp only [List.cons_append]
    · obtain ⟨x, pre, mid, suf, hys, hqx⟩ := ih hdup
      refine ⟨x, y :: pre, mid, suf, ?_, hqx⟩
      rw [hys]
      simp only [List.cons_append]

private theorem PathIn.take_before {V : Type*} {W : Finset V} {E : V → V → Prop} {x : V}
    {c d : V} {M : List V} (hM : PathIn W E c M d) :
    ∀ (m s : List V), M = m ++ x :: s → PathIn W E c m x := by
  induction hM with
  | nil _ =>
    intro m s hm
    cases m <;> simp at hm
  | cons ha hae _ ihr =>
    intro m s hm
    cases m with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hm
      obtain ⟨rfl, _⟩ := hm
      exact .nil ha
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at hm
      obtain ⟨rfl, hys⟩ := hm
      exact .cons ha hae (ihr ys s hys)

private theorem PathIn.extract_cycle {V : Type*} {W : Finset V} {E : V → V → Prop} {x : V}
    {a b : V} {L : List V} (hp : PathIn W E a L b) :
    ∀ (pre mid suf : List V), L = pre ++ (x :: mid) ++ (x :: suf) →
      PathIn W E x (x :: mid) x := by
  induction hp with
  | nil _ =>
    intro pre mid suf h
    simp at h
  | cons hu he hrest ih =>
    intro pre mid suf h
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest_eq⟩ := h
      exact .cons hu he (hrest.take_before mid suf hrest_eq)
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact ih ys mid suf h.2

private theorem PathIn.count_filter_le_of_no_top_cycle {V : Type*}
    {W : Finset V} {E : V → V → Prop} {prio : V → ℕ} {pTop : ℕ}
    (hodd : Odd pTop) (hbd : ∀ u ∈ W, prio u ≤ pTop) (hno : NoOddCycle W E prio)
    {u w : V} {l : List V} (h : PathIn W E u l w) :
    (l.filter fun x => decide (prio x = pTop)).length ≤
      (W.filter fun x => prio x = pTop).card := by
  classical
  let fl := l.filter fun x => decide (prio x = pTop)
  have hnd : fl.Nodup := by
    by_contra hdup
    obtain ⟨x, pre, mid, suf, hl_eq, hx_dec⟩ := exists_dup_of_not_nodup_filter l _ hdup
    have hx_p : prio x = pTop := of_decide_eq_true hx_dec
    have hcyc := h.extract_cycle pre mid suf hl_eq
    obtain ⟨p, hp_even, ⟨v, hv, hvp⟩, hle⟩ := hno x (x :: mid) hcyc (List.cons_ne_nil _ _)
    have h1 : pTop ≤ p := hx_p ▸ hle x List.mem_cons_self
    have h2 : p ≤ pTop := hvp ▸ hbd v (hcyc.mem_list v hv)
    have hpeq : p = pTop := by omega
    exact (Nat.not_odd_iff_even.mpr hp_even) (hpeq ▸ hodd)
  have hsub : fl.toFinset ⊆ W.filter fun x => prio x = pTop := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have ⟨hxl, hxp⟩ := List.mem_filter.mp hx
    exact mem_filter.mpr ⟨h.mem_list x hxl, of_decide_eq_true hxp⟩
  calc fl.length = fl.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (W.filter fun x => prio x = pTop).card := card_le_card hsub

private theorem exists_maxTopCount {V : Type*} (W : Finset V) (E : V → V → Prop) (prio : V → ℕ)
    (pTop : ℕ) (hodd : Odd pTop) (hbd : ∀ u ∈ W, prio u ≤ pTop) (hno : NoOddCycle W E prio) :
    ∃ m : V → ℕ,
      (∀ u : V, m u ≤ (W.filter fun w => prio w = pTop).card) ∧
      (∀ {u v : V}, u ∈ W → v ∈ W → E u v →
        (prio u = pTop → m v < m u) ∧ (prio u ≠ pTop → m v ≤ m u)) := by
  classical
  let Wtop := W.filter fun w => prio w = pTop
  let countTop (l : List V) : ℕ := (l.filter fun x => decide (prio x = pTop)).length
  have hcnt_le : ∀ {u w : V} {l : List V}, PathIn W E u l w → countTop l ≤ Wtop.card :=
    fun hp => hp.count_filter_le_of_no_top_cycle hodd hbd hno
  let reachCounts (u : V) : Finset ℕ :=
    (range (Wtop.card + 1)).filter fun c => ∃ w l, PathIn W E u l w ∧ countTop l = c
  let m (u : V) : ℕ := (reachCounts u).sup id
  have hm_le : ∀ u : V, m u ≤ Wtop.card := fun u => by
    refine Finset.sup_le fun c hc => ?_
    have hlt : c < Wtop.card + 1 := mem_range.mp (mem_filter.mp hc).1
    dsimp only [id]
    omega
  have hm_mem : ∀ u ∈ W, m u ∈ reachCounts u := by
    intro u hu
    have h0 : 0 ∈ reachCounts u :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), u, [], .nil hu, rfl⟩
    obtain ⟨c, hc, hce⟩ := exists_mem_eq_sup (reachCounts u) ⟨0, h0⟩ id
    have heq : m u = c := hce
    exact heq ▸ hc
  have hm_ge_of_path : ∀ {u w : V} {l : List V}, PathIn W E u l w → countTop l ≤ m u := by
    intro u w l hp
    have hmem : countTop l ∈ reachCounts u :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hcnt_le hp)), w, l, hp, rfl⟩
    exact le_sup (f := id) hmem
  refine ⟨m, hm_le, fun {u v} hu hv he => ?_⟩
  obtain ⟨w, l, hp, hcnt⟩ := (mem_filter.mp (hm_mem v hv)).2
  have hge := hm_ge_of_path (.cons hu he hp)
  constructor
  · intro hpu
    have hstep : countTop (u :: l) = countTop l + 1 := by
      simp only [countTop, List.filter_cons, hpu, decide_true, ↓reduceIte, List.length_cons]
    omega
  · intro hpu
    have hstep : countTop (u :: l) = countTop l := by
      simp only [countTop, List.filter_cons, decide_eq_false hpu, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem noOddCycle_restrict_lt {V : Type*} {W Wc : Finset V} {E : V → V → Prop}
    {prio : V → ℕ} {h : ℕ} (hsub : Wc ⊆ W) (hno : NoOddCycle W E prio) :
    NoOddCycle Wc (fun u v => E u v ∧ prio u < 2 * h)
      (fun u => if prio u < 2 * h then prio u else 0) := by
  intro u l hpl hne
  have hplW : PathIn W E u l u := hpl.mono hsub (fun _ _ _ _ he => he.1)
  have hlt_all : ∀ {a b : V} {L : List V},
      PathIn Wc (fun u v => E u v ∧ prio u < 2 * h) a L b → ∀ x ∈ L, prio x < 2 * h := by
    intro a b L hL
    induction hL with
    | nil _ =>
      intro x hx
      cases hx
    | cons _ he _ ihL =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact he.2
      · exact ihL x hm
  obtain ⟨p, hp_ev, ⟨v, hv, hvp⟩, hbd⟩ := hno u l hplW hne
  refine ⟨p, hp_ev, ⟨v, hv, ?_⟩, fun x hx => ?_⟩
  · dsimp only
    rw [ite_eq_left (hlt_all hpl v hv)]
    exact hvp
  · dsimp only
    rw [ite_eq_left (hlt_all hpl x hx)]
    exact hbd x hx

private def snocFin {h B : ℕ} (f : Fin h → Fin B) (x : Fin B) : Fin (h + 1) → Fin B :=
  fun i => if hi : i.val < h then f ⟨i.val, hi⟩ else x

private theorem snocFin_lt {h B : ℕ} (f : Fin h → Fin B) (x : Fin B) (i : Fin (h + 1))
    (hi : i.val < h) : snocFin f x i = f ⟨i.val, hi⟩ := by
  dsimp only [snocFin]
  exact dite_eq_left hi

private theorem snocFin_last {h B : ℕ} (f : Fin h → Fin B) (x : Fin B) (i : Fin (h + 1))
    (hi : i.val = h) : snocFin f x i = x := by
  dsimp only [snocFin]
  exact dite_eq_right (by omega)

private theorem tupleLtAbove_snocFin_of_lt {h B : ℕ} {p : ℕ} (hp : p < 2 * (h + 1))
    {fu fv : Fin h → Fin B} {mu mv : Fin B} (hlt : mv.val < mu.val) :
    tupleLtAbove p (fun i => (snocFin fv mv i).val) (fun i => (snocFin fu mu i).val) := by
  refine ⟨⟨h, Nat.lt_succ_self h⟩, by dsimp only; omega, ?_,
    fun j hj => absurd hj (not_lt.mpr (Nat.lt_succ_iff.mp j.isLt))⟩
  dsimp only
  rw [snocFin_last fv mv ⟨h, Nat.lt_succ_self h⟩ rfl,
    snocFin_last fu mu ⟨h, Nat.lt_succ_self h⟩ rfl]
  exact hlt

private theorem progStep_snocFin_of_eq {h B : ℕ} {p : ℕ} {fu fv : Fin h → Fin B}
    {mu mv : Fin B} (hmeq : mv.val = mu.val)
    (hstep : ProgStep p (some fun i => (fu i).val) (some fun i => (fv i).val)) :
    ProgStep p (some fun i => (snocFin fu mu i).val) (some fun i => (snocFin fv mv i).val) := by
  have liftEq : tupleEqAbove p (fun i => (fv i).val) (fun i => (fu i).val) →
      tupleEqAbove p (fun i => (snocFin fv mv i).val) (fun i => (snocFin fu mu i).val) := by
    intro hEq i hi
    dsimp only
    by_cases hilt : i.val < h
    · rw [snocFin_lt fv mv i hilt, snocFin_lt fu mu i hilt]
      exact hEq ⟨i.val, hilt⟩ hi
    · have hieq : i.val = h := by
        have := i.isLt
        omega
      rw [snocFin_last fv mv i hieq, snocFin_last fu mu i hieq]
      exact hmeq
  have liftLt : tupleLtAbove p (fun i => (fv i).val) (fun i => (fu i).val) →
      tupleLtAbove p (fun i => (snocFin fv mv i).val) (fun i => (snocFin fu mu i).val) := by
    rintro ⟨i', hi', hlt', hhi'⟩
    refine ⟨⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩, hi', ?_, fun j hj => ?_⟩
    · dsimp only
      rw [snocFin_lt fv mv ⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩ i'.isLt,
        snocFin_lt fu mu ⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩ i'.isLt]
      exact hlt'
    · dsimp only
      by_cases hjlt : j.val < h
      · rw [snocFin_lt fv mv j hjlt, snocFin_lt fu mu j hjlt]
        exact hhi' ⟨j.val, hjlt⟩ hj
      · have hjeq : j.val = h := by
          have := j.isLt
          omega
        rw [snocFin_last fv mv j hjeq, snocFin_last fu mu j hjeq]
        exact hmeq
  simp only [ProgStep] at hstep ⊢
  split_ifs at hstep ⊢
  · rcases hstep with hEq | hLt
    · exact Or.inl (liftEq hEq)
    · exact Or.inr (liftLt hLt)
  · exact liftLt hstep

private theorem progStep_snocFin_edge {h B : ℕ} {p : ℕ} (hp : p < 2 * (h + 1))
    {fu fv : Fin h → Fin B} {mu mv : Fin B}
    (hodd_lt : p = 2 * h + 1 → mv.val < mu.val)
    (hother_le : p ≠ 2 * h + 1 → mv.val ≤ mu.val)
    (hlo : mv.val = mu.val → p < 2 * h →
      ProgStep p (some fun i => (fu i).val) (some fun i => (fv i).val)) :
    ProgStep p (some fun i => (snocFin fu mu i).val) (some fun i => (snocFin fv mv i).val) := by
  by_cases hpu_top : p = 2 * h + 1
  · have hodd : p % 2 ≠ 0 := by omega
    simp only [ProgStep, hodd, ↓reduceIte]
    exact tupleLtAbove_snocFin_of_lt hp (hodd_lt hpu_top)
  · rcases lt_or_eq_of_le (hother_le hpu_top) with hlt | hmeq
    · simp only [ProgStep]
      split_ifs
      · exact Or.inr (tupleLtAbove_snocFin_of_lt hp hlt)
      · exact tupleLtAbove_snocFin_of_lt hp hlt
    · by_cases hpu_eq : p = 2 * h
      · have heven : p % 2 = 0 := by omega
        simp only [ProgStep, heven, ↓reduceIte]
        refine Or.inl fun i hi => ?_
        have hieq : i.val = h := by
          have := i.isLt
          omega
        dsimp only
        rw [snocFin_last fv mv i hieq, snocFin_last fu mu i hieq]
        exact hmeq
      · exact progStep_snocFin_of_eq hmeq (hlo hmeq (by omega))

private theorem snocFin_cap {V : Type*} [Fintype V] {h : ℕ}
    {W : Finset V} {prio : V → ℕ} {m : V → ℕ} {u : V}
    {f₀ : Fin h → Fin (Fintype.card V + 1)} {mFin_u : Fin (Fintype.card V + 1)}
    (hm_val : mFin_u.val = m u)
    (hm_le : m u ≤ (W.filter fun w : V => prio w = 2 * h + 1).card)
    (hlo_cap : ∀ j : Fin h, (f₀ j).val ≤
      ((W.filter fun w => m w = m u).filter fun w =>
        (if prio w < 2 * h then prio w else 0) = 2 * j.val + 1).card)
    (i : Fin (h + 1)) :
    (snocFin f₀ mFin_u i).val ≤ (W.filter fun w : V => prio w = 2 * i.val + 1).card := by
  by_cases hi : i.val < h
  · rw [snocFin_lt f₀ mFin_u i hi]
    refine le_trans (hlo_cap ⟨i.val, hi⟩) (card_le_card fun w hw => ?_)
    have ⟨hwc, hwp⟩ := mem_filter.mp hw
    have hlt : prio w < 2 * h := by
      by_contra hge
      rw [ite_eq_right hge] at hwp
      omega
    rw [ite_eq_left hlt] at hwp
    exact mem_filter.mpr ⟨(mem_filter.mp hwc).1, hwp⟩
  · have hieq : i.val = h := by
      have := i.isLt
      omega
    rw [snocFin_last f₀ mFin_u i hieq, hm_val, hieq]
    exact hm_le

private theorem exists_progress_measure_slice {V : Type*} [Fintype V] {h : ℕ}
    {W : Finset V} {E : V → V → Prop} {prio : V → ℕ} {m : V → ℕ} (hno : NoOddCycle W E prio)
    (ih : ∀ (Wc : Finset V) (Ec : V → V → Prop) (prio' : V → ℕ),
      (∀ u ∈ Wc, prio' u < 2 * h) → NoOddCycle Wc Ec prio' →
      ∃ μ : SmallMeasure V h,
        (∀ u, (μ u).isSome ↔ u ∈ Wc) ∧
        (∀ (u : V) (f : Fin h → Fin (Fintype.card V + 1)) (i : Fin h),
          μ u = some f → (f i).val ≤ (Wc.filter fun w : V => prio' w = 2 * i.val + 1).card) ∧
        (∀ u ∈ Wc, ∀ v ∈ Wc, Ec u v → ProgStep (prio' u) (μ.valAt u) (μ.valAt v)))
    (c : ℕ) :
    let prio' : V → ℕ := fun u => if prio u < 2 * h then prio u else 0
    let Wc := W.filter fun w => m w = c
    ∃ μ_c : SmallMeasure V h,
      (∀ u, (μ_c u).isSome ↔ u ∈ Wc) ∧
      (∀ (u : V) (f : Fin h → Fin (Fintype.card V + 1)) (i : Fin h),
        μ_c u = some f → (f i).val ≤ (Wc.filter fun w => prio' w = 2 * i.val + 1).card) ∧
      (∀ u ∈ Wc, ∀ v ∈ Wc, (E u v ∧ prio u < 2 * h) →
        ProgStep (prio' u) (μ_c.valAt u) (μ_c.valAt v)) := by
  classical
  intro prio' Wc
  by_cases hh : h = 0
  · subst hh
    refine ⟨fun u => if u ∈ Wc then some Fin.elim0 else none, fun u => by
      by_cases hu : u ∈ Wc
      · simp only [hu, ↓reduceIte, Option.isSome_some]
      · simp only [hu, ↓reduceIte, Option.isSome_none, Bool.false_eq_true],
      fun _ _ i => i.elim0,
      fun _ _ _ _ ⟨_, hlt⟩ => absurd hlt (Nat.not_lt_zero _)⟩
  · have hPrio' : ∀ u ∈ Wc, prio' u < 2 * h := by
      intro u _
      dsimp only [prio']
      split_ifs with hlt
      · exact hlt
      · omega
    exact ih Wc (fun u v => E u v ∧ prio u < 2 * h) prio' hPrio'
      (noOddCycle_restrict_lt (filter_subset _ W) hno)

private theorem exists_progress_measure_of_noOddCycle {V : Type*} [Fintype V] :
    ∀ (h : ℕ) (W : Finset V) (E : V → V → Prop) (prio : V → ℕ),
      (∀ u ∈ W, prio u < 2 * h) →
      NoOddCycle W E prio →
      ∃ μ : SmallMeasure V h,
        (∀ u, (μ u).isSome ↔ u ∈ W) ∧
        (∀ (u : V) (f : Fin h → Fin (Fintype.card V + 1)) (i : Fin h),
          μ u = some f → (f i).val ≤ (W.filter fun w : V => prio w = 2 * i.val + 1).card) ∧
        (∀ u ∈ W, ∀ v ∈ W, E u v → ProgStep (prio u) (μ.valAt u) (μ.valAt v)) := by
  classical
  intro h
  induction h with
  | zero =>
    intro W E prio hPrio _
    have hW : W = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
      have := hPrio u hu
      omega
    subst hW
    refine ⟨fun _ => none, fun u => by simp, (fun _ _ _ h => by cases h),
      fun _ h => absurd h (notMem_empty _)⟩
  | succ h ih =>
    intro W E prio hPrio hno
    have hbd_top : ∀ u ∈ W, prio u ≤ 2 * h + 1 := fun u hu => by
      have := hPrio u hu
      omega
    obtain ⟨m, hm_le, hm_edge⟩ := exists_maxTopCount W E prio (2 * h + 1) ⟨h, rfl⟩ hbd_top hno
    choose μlo hμlo_some hμlo_cap hμlo_step using
      fun c => exists_progress_measure_slice (m := m) hno ih c
    let mFin (u : V) : Fin (Fintype.card V + 1) :=
      ⟨m u, Nat.lt_succ_of_le (le_trans (hm_le u) (card_le_univ _))⟩
    let μ : SmallMeasure V (h + 1) := fun u =>
      if u ∈ W then (μlo (m u) u).map fun f => snocFin f (mFin u) else none
    have hμ_eq : ∀ u ∈ W, ∃ f : Fin h → Fin (Fintype.card V + 1),
        μlo (m u) u = some f ∧ μ u = some (snocFin f (mFin u)) := by
      intro u hu
      have hsome := (hμlo_some (m u) u).mpr (mem_filter.mpr ⟨hu, rfl⟩)
      cases hval : μlo (m u) u with
      | none => simp only [hval, Option.isSome_none, Bool.false_eq_true] at hsome
      | some f => exact ⟨f, rfl, by simp only [μ, hu, ↓reduceIte, hval, Option.map_some]⟩
    refine ⟨μ, fun u => ?_, fun u f i huf => ?_, fun u hu v hv he => ?_⟩
    · constructor
      · intro hs
        by_contra hnot
        simp only [μ, hnot, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hs
      · intro hu
        obtain ⟨_, _, hμu⟩ := hμ_eq u hu
        rw [hμu]
        rfl
    · by_cases hu : u ∈ W
      · obtain ⟨f₀, hlo_eq, hμu⟩ := hμ_eq u hu
        rw [hμu, Option.some.injEq] at huf
        subst huf
        exact snocFin_cap rfl (hm_le u) (fun j => hμlo_cap (m u) u f₀ j hlo_eq) i
      · simp only [μ, hu, ↓reduceIte, reduceCtorEq] at huf
    · obtain ⟨fu, hfu_lo, hμu⟩ := hμ_eq u hu
      obtain ⟨fv, hfv_lo, hμv⟩ := hμ_eq v hv
      simp only [SmallMeasure.valAt, hμu, hμv, Option.map_some]
      refine progStep_snocFin_edge (hPrio u hu) (hm_edge hu hv he).1 (hm_edge hu hv he).2
        fun hmeq hpu_lt => ?_
      have hstep_lo := hμlo_step (m u) u (mem_filter.mpr ⟨hu, rfl⟩)
        v (mem_filter.mpr ⟨hv, hmeq⟩) ⟨he, hpu_lt⟩
      dsimp only at hstep_lo
      rw [ite_eq_left hpu_lt] at hstep_lo
      have hmeq' : m v = m u := hmeq
      have hlo_v : μlo (m u) v = some fv := by
        rw [← hmeq']
        exact hfv_lo
      simpa only [SmallMeasure.valAt, hfu_lo, hlo_v, Option.map_some] using hstep_lo

private theorem PathIn.getElem_chain {V : Type*} {W : Finset V} {E : V → V → Prop}
    {a b : V} {L : List V} (hL : PathIn W E a L b) :
    (∀ i : ℕ, (hi : i < L.length) →
      E (L[i]'hi) (if h' : i + 1 < L.length then L[i + 1]'h' else b)) ∧
    ∀ (hLne : L ≠ []), L[0]'(List.length_pos_of_ne_nil hLne) = a := by
  induction hL with
  | nil _ => exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun h => absurd rfl h⟩
  | @cons _ _ _ l_tl _ he hrest ih =>
    refine ⟨fun i hi => ?_, fun _ => rfl⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      split_ifs with h1
      · have hrest_ne : l_tl ≠ [] := by
          intro hnil
          simp only [hnil, List.length_cons, List.length_nil] at h1
          omega
        simpa only [List.getElem_cons_succ, ih.2 hrest_ne] using he
      · cases hrest with
        | nil _ => exact he
        | cons _ _ _ =>
          simp only [List.length_cons] at h1
          omega
    | succ i =>
      have hrec := ih.1 i (Nat.lt_of_succ_lt_succ hi)
      split_ifs with h1
      · have h1' : i + 1 < l_tl.length := Nat.lt_of_succ_lt_succ h1
        simpa only [List.getElem_cons_succ, h1', ↓reduceDIte] using hrec
      · have h1' : ¬ (i + 1 < l_tl.length) := fun hc => h1 (Nat.succ_lt_succ hc)
        simpa only [List.getElem_cons_succ, h1', ↓reduceDIte] using hrec

private theorem PathIn.cyclic_step {V : Type*} {W : Finset V} {E : V → V → Prop}
    {u : V} {l : List V} (hp : PathIn W E u l u) (hne : l ≠ []) (k : ℕ) :
    let hlen : 0 < l.length := List.length_pos_of_ne_nil hne
    E (l[k % l.length]'(Nat.mod_lt k hlen))
      (l[(k + 1) % l.length]'(Nat.mod_lt (k + 1) hlen)) := by
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
  have ⟨hch, h0⟩ := hp.getElem_chain
  have hstep := hch (k % l.length) (Nat.mod_lt k hlen)
  by_cases hlast : k % l.length + 1 < l.length
  · have hmod' : (k + 1) % l.length = k % l.length + 1 := by
      have hdiv := Nat.div_add_mod k l.length
      have : k + 1 = l.length * (k / l.length) + (k % l.length + 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
    simp only [hlast, ↓reduceDIte] at hstep
    simpa only [hmod'] using hstep
  · have hmod' : (k + 1) % l.length = 0 := by
      have hlt := Nat.mod_lt k hlen
      have hdiv := Nat.div_add_mod k l.length
      have : k + 1 = l.length * (k / l.length + 1) := by
        rw [Nat.mul_succ]
        omega
      rw [this, Nat.mul_mod_right]
    simp only [hlast, ↓reduceDIte] at hstep
    simpa only [hmod', h0 hne] using hstep

private theorem exists_legal_cyclic_play {V : Type*} (G : ParityGame V) {σ : PosStrategy V}
    {u : V} {l : List V} (hlen : 0 < l.length) (h0_eq : l[0]'hlen = u)
    (hstep_cycle : ∀ k : ℕ,
      let v := l[k % l.length]'(Nat.mod_lt k hlen)
      let w := l[(k + 1) % l.length]'(Nat.mod_lt (k + 1) hlen)
      if G.owner v = true then w = σ v else G.adj v w) :
    ∃ τ_leg : HistStrategy V, G.IsLegalHist false τ_leg ∧
      ∀ k : ℕ, G.playOf σ.toHist τ_leg u k = l[k % l.length]'(Nat.mod_lt k hlen) := by
  classical
  let τ : HistStrategy V := fun h => l[h.val.length % l.length]'(Nat.mod_lt _ hlen)
  have hlen_pref : ∀ k : ℕ, (G.playPrefix σ.toHist τ u k).val.length = k + 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [playPrefix, List.length_append, List.length_singleton, ih]
  have hplay : ∀ k : ℕ, G.playOf σ.toHist τ u k = l[k % l.length]'(Nat.mod_lt k hlen) := by
    intro k
    induction k with
    | zero => simp only [playOf_zero, Nat.zero_mod, h0_eq]
    | succ k ih =>
      have hst := hstep_cycle k
      by_cases ho : G.owner (G.playOf σ.toHist τ u k) = true
      · rw [G.playOf_posEven_succ σ τ u k ho, ih]
        rw [ih] at ho
        simp only [ho, ↓reduceIte] at hst
        exact hst.symm
      · rw [playOf_succ, ite_eq_right ho]
        simp only [τ, hlen_pref k]
  choose f_any hf_any using G.sinkFree
  let τ_leg : HistStrategy V := fun h =>
    if G.adj (h.val.getLast h.property) (τ h) then τ h else f_any (h.val.getLast h.property)
  have hτ_leg : G.IsLegalHist false τ_leg := by
    intro h _
    dsimp only [τ_leg]
    split_ifs with hadj
    · exact hadj
    · exact hf_any _
  have hpref_eq : ∀ k : ℕ, G.playPrefix σ.toHist τ_leg u k = G.playPrefix σ.toHist τ u k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hlast : (G.playPrefix σ.toHist τ u k).val.getLast
          (G.playPrefix σ.toHist τ u k).property = l[k % l.length]'(Nat.mod_lt k hlen) := hplay k
      refine playPrefix_succ_of_eq G G σ.toHist τ_leg σ.toHist τ u u k ih ?_
      rw [ih]
      by_cases ho : G.owner ((G.playPrefix σ.toHist τ u k).val.getLast
          (G.playPrefix σ.toHist τ u k).property) = true
      · simp only [ho, ↓reduceIte]
      · rw [ite_eq_right ho, ite_eq_right ho]
        dsimp only [τ_leg]
        have hst := hstep_cycle k
        rw [ite_eq_right (hlast ▸ ho)] at hst
        have hadj : G.adj ((G.playPrefix σ.toHist τ u k).val.getLast
            (G.playPrefix σ.toHist τ u k).property) (τ (G.playPrefix σ.toHist τ u k)) := by
          rw [hlast]
          simpa only [τ, hlen_pref k] using hst
        exact ite_eq_left hadj
  refine ⟨τ_leg, hτ_leg, fun k => ?_⟩
  have h1 : G.playOf σ.toHist τ_leg u k = G.playOf σ.toHist τ u k := by
    simp only [playOf, hpref_eq k]
  rw [h1, hplay k]

private theorem noOddCycle_of_posWinsEven {V : Type*}
    (G : ParityGame V) {σ : PosStrategy V} {W : Finset V}
    (hW : ∀ u ∈ W, G.PosWinsEvenFrom σ u) :
    NoOddCycle W (fun u v => if G.owner u = true then v = σ u else G.adj u v) G.prio := by
  intro u l hp hne
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
  have h0_eq : l[0]'hlen = u := hp.getElem_chain.2 hne
  obtain ⟨τ_leg, hτ_leg, hplay_leg⟩ :=
    G.exists_legal_cyclic_play hlen h0_eq (fun k => hp.cyclic_step hne k)
  obtain ⟨p, hp_ev, hinf, N, hbd⟩ := (hW u hp.mem_left).2 τ_leg hτ_leg
  refine ⟨p, hp_ev, ?_, fun v hv => ?_⟩
  · obtain ⟨k, _, hpk⟩ := hinf 0
    rw [hplay_leg k] at hpk
    exact ⟨l[k % l.length]'(Nat.mod_lt k hlen), List.getElem_mem _, hpk⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hk : N * l.length + i ≥ N := by
      have : N ≤ N * l.length := Nat.le_mul_of_pos_right N hlen
      omega
    have hmod : (N * l.length + i) % l.length = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    simpa only [hplay_leg, hmod] using hbd (N * l.length + i) hk

private theorem winEven_of_progress_step {V : Type*} [Fintype V] (G : ParityGame V) {h : ℕ}
    {μ : SmallMeasure V h} {v : V} (hv : (μ v).isSome)
    (hstep : ∀ u : V,
      if G.owner u = true then ∃ w : V, G.adj u w ∧ ProgStep (G.prio u) (μ.valAt u) (μ.valAt w)
      else ∀ w : V, G.adj u w → ProgStep (G.prio u) (μ.valAt u) (μ.valAt w)) :
    v ∈ G.winEven := by
  classical
  have hex_σ : ∀ u : V, ∃ w : V,
      G.owner u = true → G.adj u w ∧ ProgStep (G.prio u) (μ.valAt u) (μ.valAt w) := by
    intro u
    by_cases ho : G.owner u = true
    · have hu := hstep u
      rw [ite_eq_left ho] at hu
      obtain ⟨w, hadj, hps⟩ := hu
      exact ⟨w, fun _ => ⟨hadj, hps⟩⟩
    · exact ⟨u, fun hc => absurd hc ho⟩
  choose σ hσ using hex_σ
  have hstrat : G.IsStrategyMeasure h σ μ := fun u => by
    by_cases ho : G.owner u = true
    · rw [ite_eq_left ho]
      exact (hσ u ho).2
    · have hu := hstep u
      rw [ite_eq_right ho] at hu ⊢
      exact hu
  exact posWinsEvenFrom_mem_winEven
    (G.strategyMeasure_sound (fun u ho => (hσ u ho).1) hstrat hv)

private theorem exists_strategyMeasure_on_closed {V : Type*} [Fintype V] (G : ParityGame V)
    {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h) {σ : PosStrategy V} {W : Finset V}
    (hW : ∀ u ∈ W, G.PosWinsEvenFrom σ u)
    (hclosedE : ∀ u ∈ W, G.owner u = true → σ u ∈ W)
    (hclosedO : ∀ u ∈ W, G.owner u = false → ∀ w : V, G.adj u w → w ∈ W) :
    ∃ μ : SmallMeasure V h,
      (∀ u : V, (μ u).isSome ↔ u ∈ W) ∧
      (∀ (u : V) (f : Fin h → Fin (Fintype.card V + 1)) (i : Fin h),
        μ u = some f → (f i).val ≤ (univ.filter fun w : V => G.prio w = 2 * i.val + 1).card) ∧
      G.IsStrategyMeasure h σ μ := by
  classical
  have hno := G.noOddCycle_of_posWinsEven (σ := σ) (W := W) hW
  obtain ⟨μ, hsome, hcap, hstep⟩ := exists_progress_measure_of_noOddCycle h W
    (fun u w => if G.owner u = true then w = σ u else G.adj u w) G.prio
    (fun u _ => hPrio u) hno
  refine ⟨μ, hsome, fun u f i huf => le_trans (hcap u f i huf)
    (card_le_card (filter_subset_filter _ (subset_univ W))), fun u => ?_⟩
  by_cases huW : u ∈ W
  · by_cases ho : G.owner u = true
    · rw [ite_eq_left ho]
      exact hstep u huW (σ u) (hclosedE u huW ho) (by rw [ite_eq_left ho])
    · rw [ite_eq_right ho]
      intro w hadj
      have ho_f : G.owner u = false := Bool.eq_false_iff.mpr ho
      refine hstep u huW w (hclosedO u huW ho_f w hadj) ?_
      rw [ite_eq_right ho]
      exact hadj
  · have hnone : μ u = none := by
      have hnot : ¬ (μ u).isSome := fun hs => huW ((hsome u).mp hs)
      cases hmu : μ u with
      | none => rfl
      | some _ => simp only [hmu, Option.isSome_some, not_true_eq_false] at hnot
    have hAt : μ.valAt u = none := by simp only [SmallMeasure.valAt, hnone, Option.map_none]
    split_ifs <;> simp only [hAt, ProgStep, implies_true]

/-- Exact local strategy-verification equivalence via small progress measures ([Jurdzinski2000]). -/
theorem posWinsEvenFrom_iff_strategyMeasure {V : Type*} [Fintype V] (G : ParityGame V)
    {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h) (σ : PosStrategy V) (v : V) :
    G.PosWinsEvenFrom σ v ↔
      G.IsLegalPos true σ ∧ ∃ μ : SmallMeasure V h, G.IsStrategyMeasure h σ μ ∧ (μ v).isSome := by
  classical
  constructor
  · intro hwin
    let W : Finset V := univ.filter fun u : V => G.PosWinsEvenFrom σ u
    obtain ⟨μ, hsome, _, hstrat⟩ := G.exists_strategyMeasure_on_closed hPrio (σ := σ) (W := W)
      (fun _ hu => (mem_filter.mp hu).2)
      (fun _ hu ho => mem_filter.mpr ⟨mem_univ _, (posWinsEvenFrom_step (mem_filter.mp hu).2).1 ho⟩)
      (fun _ hu ho w hadj =>
        mem_filter.mpr ⟨mem_univ _, (posWinsEvenFrom_step (mem_filter.mp hu).2).2 ho w hadj⟩)
    exact ⟨hwin.1, μ, hstrat, (hsome v).mpr (mem_filter.mpr ⟨mem_univ v, hwin⟩)⟩
  · rintro ⟨hσ, μ, hμ, hv⟩
    exact G.strategyMeasure_sound hσ hμ hv

/-- Jurdziński small progress measure characterization of `G.winEven` ([Jurdzinski2000]). -/
theorem mem_winEven_iff_smallProgressMeasure {V : Type*} [Fintype V] (G : ParityGame V)
    {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h) (v : V) :
    v ∈ G.winEven ↔ ∃ μ : SmallMeasure V h, G.IsSmallProgressMeasure h μ ∧ (μ v).isSome := by
  classical
  constructor
  · intro hv
    obtain ⟨_, _, ⟨σ_E, hσE⟩, _⟩ := G.positional_determinacy
    let W : Finset V := univ.filter fun u : V => u ∈ G.winEven
    obtain ⟨μ, hsome, hcap, hstrat⟩ := G.exists_strategyMeasure_on_closed hPrio (σ := σ_E) (W := W)
      (fun u hu => hσE u (mem_filter.mp hu).2)
      (fun u hu ho => mem_filter.mpr ⟨mem_univ _,
        posWinsEvenFrom_mem_winEven ((posWinsEvenFrom_step (hσE u (mem_filter.mp hu).2)).1 ho)⟩)
      (fun u hu ho w hadj => mem_filter.mpr ⟨mem_univ _,
        posWinsEvenFrom_mem_winEven
          ((posWinsEvenFrom_step (hσE u (mem_filter.mp hu).2)).2 ho w hadj)⟩)
    refine ⟨μ, ⟨hcap, fun u => ?_⟩, (hsome v).mpr (mem_filter.mpr ⟨mem_univ v, hv⟩)⟩
    have hsu := hstrat u
    by_cases ho : G.owner u = true
    · rw [ite_eq_left ho] at hsu ⊢
      by_cases huW : u ∈ W
      · exact ⟨σ_E u, (hσE u (mem_filter.mp huW).2).1 u ho, hsu⟩
      · have hnone : μ u = none :=
          Option.not_isSome_iff_eq_none.mp fun hs => huW ((hsome u).mp hs)
        have hAt : μ.valAt u = none := by simp only [SmallMeasure.valAt, hnone, Option.map_none]
        obtain ⟨w, hadj⟩ := G.sinkFree u
        refine ⟨w, hadj, ?_⟩
        rw [hAt]
        trivial
    · rw [ite_eq_right ho] at hsu ⊢
      exact hsu
  · rintro ⟨μ, ⟨_, hstep⟩, hv⟩
    exact G.winEven_of_progress_step hv hstep

/-- Computable polynomial-step Boolean certificate verifier for `v ∈ G.winEven`. -/
@[expose] def verifyEvenCert {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    (h : ℕ) (v : V) (μ : SmallMeasure V h) : Bool :=
  (μ v).isSome && decide (∀ u : V,
    if G.owner u = true then
      ∃ w : V, G.adj u w ∧ progStepBool (G.prio u) (μ.valAt u) (μ.valAt w) = true
    else
      ∀ w : V, G.adj u w → progStepBool (G.prio u) (μ.valAt u) (μ.valAt w) = true)

/-- Computable polynomial-step Boolean certificate verifier for `v ∈ G.winOdd` (via `G.dual`). -/
@[expose] def verifyOddCert {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    (h : ℕ) (v : V) (μ : SmallMeasure V (h + 1)) : Bool :=
  G.dual.verifyEvenCert (h + 1) v μ

private theorem mem_winEven_iff_verifyEvenCert {V : Type*} [Fintype V] (G : ParityGame V)
    [DecidableRel G.adj] {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h) (v : V) :
    v ∈ G.winEven ↔ ∃ μ : SmallMeasure V h, G.verifyEvenCert h v μ = true := by
  classical
  constructor
  · intro hv
    obtain ⟨μ, ⟨_, hstep⟩, hvs⟩ := (G.mem_winEven_iff_smallProgressMeasure hPrio v).mp hv
    refine ⟨μ, ?_⟩
    simp only [verifyEvenCert, Bool.and_eq_true, hvs, true_and, decide_eq_true_eq]
    intro u
    have hu := hstep u
    split_ifs at hu ⊢
    · obtain ⟨w, hadj, hps⟩ := hu
      exact ⟨w, hadj, (progStepBool_eq_true_iff _ _ _).mpr hps⟩
    · intro w hadj
      exact (progStepBool_eq_true_iff _ _ _).mpr (hu w hadj)
  · rintro ⟨μ, hcert⟩
    simp only [verifyEvenCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
    obtain ⟨hvs, hstep⟩ := hcert
    refine G.winEven_of_progress_step hvs fun u => ?_
    have hu := hstep u
    split_ifs at hu ⊢
    · obtain ⟨w, hadj, hpb⟩ := hu
      exact ⟨w, hadj, (progStepBool_eq_true_iff _ _ _).mp hpb⟩
    · intro w hadj
      exact (progStepBool_eq_true_iff _ _ _).mp (hu w hadj)

/-- Combinatorial `NP ∩ coNP` short-certificate dichotomy ([Jurdzinski1998], [Jurdzinski2000]). -/
theorem witness_certificate_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (G : ParityGame V) [DecidableRel G.adj] {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h)
    (v : V) :
    (v ∈ G.winEven ↔ ∃ μ : SmallMeasure V h, G.verifyEvenCert h v μ = true) ∧
    (v ∈ G.winOdd ↔ ∃ μ : SmallMeasure V (h + 1), G.verifyOddCert h v μ = true) ∧
    ((∃ μ, G.verifyEvenCert h v μ = true) ↔ ¬ ∃ μ, G.verifyOddCert h v μ = true) ∧
    Nat.clog 2 (Fintype.card (SmallMeasure V h)) ≤
      Fintype.card V * (h * Nat.clog 2 (Fintype.card V + 1) + 1) := by
  have hE := G.mem_winEven_iff_verifyEvenCert hPrio v
  have hPrioDual : ∀ u : V, G.dual.prio u < 2 * (h + 1) := fun u => by
    have := hPrio u
    simp only [dual]
    omega
  have hO : v ∈ G.winOdd ↔ ∃ μ : SmallMeasure V (h + 1), G.verifyOddCert h v μ = true := by
    rw [← G.dual_winEven]
    exact G.dual.mem_winEven_iff_verifyEvenCert hPrioDual v
  obtain ⟨hdisj, hunion, _, _⟩ := G.positional_determinacy
  have hdich : (∃ μ, G.verifyEvenCert h v μ = true) ↔ ¬ ∃ μ, G.verifyOddCert h v μ = true := by
    rw [← hE, ← hO]
    constructor
    · intro hvE hvO
      exact Set.disjoint_left.mp hdisj hvE hvO
    · intro hnotO
      have hv_in : v ∈ G.winEven ∪ G.winOdd := hunion.symm ▸ Set.mem_univ v
      exact hv_in.resolve_right hnotO
  refine ⟨hE, hO, hdich, Nat.clog_le_of_le_pow ?_⟩
  have hcard_eq : Fintype.card (SmallMeasure V h) =
      ((Fintype.card V + 1) ^ h + 1) ^ Fintype.card V := by
    simp only [SmallMeasure, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  rw [hcard_eq, Nat.mul_comm (Fintype.card V), pow_mul]
  refine Nat.pow_le_pow_left ?_ (Fintype.card V)
  have hbase : Fintype.card V + 1 ≤ 2 ^ Nat.clog 2 (Fintype.card V + 1) :=
    Nat.le_pow_clog (by decide) _
  have hpow : (Fintype.card V + 1) ^ h ≤ 2 ^ (h * Nat.clog 2 (Fintype.card V + 1)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hbase h
  have h1 : 1 ≤ (Fintype.card V + 1) ^ h := Nat.one_le_pow h _ (Nat.succ_pos _)
  rw [Nat.pow_succ]
  omega

end ParityGame

end Cslib.Automata.Omega
