/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Tape.RunCount
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Tape.RunGood
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Tape.RunValue
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Tape.WordCode
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Uni.Automaton
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Uni.Det
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Uni.Exact
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Uni.Exist
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Uni.LenU
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Uni.SpecU2
import CslibFrontier.Foundations.Data.List.StairRefinement
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.List.ReduceOption

/-!
# Arithmetic-separation tape and universal-machine tests

Concrete positive/negative witnesses for the weighted-automaton / tape-channel, sorting,
clause-sum, binary-word, pointer-machine, and universal-program layers.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Tape

open Cslib.Automata.Weighted
open Cslib.BitString (binaryWord)
open Cslib.Circuits.Arithmetic
open Cslib.Circuits.Arithmetic.Separation
open Cslib.Circuits.Arithmetic.Separation.Tape
open Cslib.Circuits.Arithmetic.Separation.Uni
open List.RadixSort List.StairRefinement

/-! ### Rational series, staircase refinements, matched runs, and clause sums -/

/-- Evaluation of `Series.word` at matching and mismatched words. -/
example :
    (Series.word [true, false] : Series ℤ Bool) [true, false] = 1 ∧
      (Series.word [true, false] : Series ℤ Bool) [false, true] = 0 := by
  decide

/-- Concrete `2 × 2` staircase refinement of `[true, false] ++ [true] = [true] ++ [false, true]`. -/
example :
    let A : Fin 2 → List Bool := ![[true, false], [true]]
    let B : Fin 2 → List Bool := ![[true], [false, true]]
    let X : Fin 2 → Fin 2 → List Bool :=
      fun i j =>
        match i, j with
        | 0, 0 => [true]
        | 0, 1 => [false]
        | 1, 0 => []
        | 1, 1 => [true]
    IsRef A B X := by
  refine ⟨?_, ?_, ?_⟩
  · intro a a' b b' h1 h2 hlt
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> simp_all
  · intro a; fin_cases a <;> rfl
  · intro b; fin_cases b <;> rfl

/-- Anti-diagonal non-empty support fails `Stair` (negative check). -/
example :
    ¬ Stair (fun i j : Fin 2 =>
      match i, j with
      | 0, 1 => [true]
      | 1, 0 => [false]
      | _, _ => []) := by
  intro h
  have hle := h 0 1 1 0 (by simp) (by simp) (by decide)
  exact absurd hle (by decide)

/-- A balanced tape run matches equal words on both sides of `Unit` and the single input `u`. -/
example :
    let o : List (Letter Unit (Fin 1) Bool) :=
      [some (.tp () false, true), some (.tp () true, true), some (.inp 0, false), none]
    let u : Fin 1 → List Bool := fun _ => [false]
    Matched o u := by
  refine ⟨fun s => ?_, fun j => ?_⟩
  · cases s; simp [emit, proj]
  · fin_cases j; simp [emit, proj]

/-- Unbalanced tape run fails `Matched` (negative check). -/
example :
    ¬ Matched ([some (.tp () false, true)] : List (Letter Unit (Fin 1) Bool))
      (fun _ => []) := by
  rintro ⟨h1, -⟩
  have htp := h1 ()
  simp [emit, proj] at htp

/-- Every matched run yields a valid `Good` certificate when `N + t < M`. -/
example :
    let u : Fin 1 → List Bool := fun _ => [false]
    let o : Fin 3 → Letter Unit (Fin 1) Bool :=
      ![some (.tp () false, true), some (.tp () true, true), some (.inp 0, false)]
    let q : Fin 4 → Unit := fun _ => ()
    ∃ (P : Ch Unit (Fin 1) → Fin 4 → Fin 6) (c : Unit → Fin 6 → Option Bool),
      Good () () (code 2 u) o q P c := by
  refine exists_good (N := 2) (M := 6) (by decide) (by decide) ?_ rfl rfl
  refine ⟨fun s => ?_, fun j => ?_⟩
  · cases s; simp [emit, proj]
  · fin_cases j; simp [emit, proj]

/-- Hidden-variable and weighted-clause counts on small parameters. -/
example : Fintype.card (RunVar Unit 1 1 1) = 10 := by
  rw [RunVar.card]
  simp

example : Fintype.card (RunStep Bool Unit (Fin 2) 1 1) = 28 := by
  rw [RunStep.card, Fintype.card_option, Fintype.card_prod, Ch.card]
  simp

/-- The code of `[true]` on three places sets `(0, some true)` and `(1, none)` only,
while a family with two letters at place `0` is no code. -/
example :
    wordCode 3 [true] (0, some true) = true ∧
      wordCode 3 [true] (1, none) = true ∧
      wordCode 3 [true] (2, none) = false ∧
      ¬ IsWordCode (fun b : Fin 2 × Option Bool => decide (b.1 = 0)) := by
  decide

example : Finset.card {b | wordCode 3 [true] b = true} = 2 :=
  card_ones_wordCode [true] (by norm_num)

/-- Concrete clause sum on one input, one step, and two states. -/
example (mu : Letter Unit (Fin 1) Bool → Matrix (Fin 2) (Fin 2) ℤ) :
    domainClauseSum (runLits (Γ := Bool) (S := Unit) (n := 1) (t := 1) (M := 4) (N := 2) 0 1)
      (runWeights mu) (code 2 fun _ : Fin 1 => [true]) = runVal mu 0 1 1 fun _ => [true] :=
  runVal_eq_domainClauseSum mu 0 1 _ (by norm_num) (by decide)

/-! ### Radix sort, neighbour comparison, and `IMU` tape matching -/

example :
    let T : List (Fin 2 → Bool) := [![false, true], ![true, false]]
    let L : List (Fin 2 → Bool) := [![true, false], ![false, true], ![true, false]]
    chk none (srt [false, true]
      (T.map (fun x => (false, x)) ++ L.map fun x => (true, x)) 2) := by
  have hbs : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> simp
  have hnd : ([false, true] : List Bool).Nodup := by decide
  rw [chk_table hbs hnd]
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl <;> simp

example :
    ¬ chk none (srt [false, true]
      (([![false, false]]).map (fun x => (false, x)) ++
        ([![true, true]]).map fun x => (true, x)) 2) := by
  have hbs : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> simp
  have hnd : ([false, true] : List Bool).Nodup := by decide
  rw [chk_table hbs hnd]
  intro h
  have hmem : (![true, true] : Fin 2 → Bool) ∈ [![false, false]] := h _ (by simp)
  simp only [List.mem_singleton] at hmem
  have h0 := congrFun hmem 0
  contradiction

example :
    let l : List (Bool × ℕ) := [(false, 1), (true, 1), (false, 2)]
    ∃ y : XG ℕ, PlG y = l ∧ QlG y = l := by
  refine (exists_cmpG (by simp)).2 ?_
  simp [chkG]

example :
    ¬ ∃ y : XG ℕ, PlG y = [(true, 0)] ∧ QlG y = [(true, 0)] := by
  rw [exists_cmpG (by simp)]
  simp [chkG]

example :
    ∃ x : XU Unit Unit,
      IMU x (encW (recs 0
        (([(fun _ : Fin 1 => (.inl () : Bl Unit))]).map (fun k => (false, k)) ++
          ([(fun _ : Fin 1 => (.inl () : Bl Unit))]).map fun k => (true, k)))) :=
  (imu_table (M := Unit) [fun _ => .inl ()] [fun _ => .inl ()] (by simp)).2 fun _ hx => hx

example :
    ¬ ∃ x : XU Unit Unit,
      IMU x (encW (recs 0
        (([(fun _ : Fin 1 => (.inl () : Bl Unit))]).map (fun k => (false, k)) ++
          ([(fun _ : Fin 1 => (.inr (fun _ => false) : Bl Unit))]).map fun k => (true, k)))) := by
  rw [imu_table (M := Unit) _ _ (by simp)]
  intro h
  have hmem := h (fun _ => .inr (fun _ => false)) (by simp)
  have h0 := congrFun (List.mem_singleton.1 hmem) 0
  contradiction

/-! ### Binary words, pointer machines, universal rules, and evaluation -/

example : binaryWord 4 5 = [false, true, false, true] := by decide

/-- Maximal all-`true` word `[true, true]` admits no `false :: true^k` decomposition (negative). -/
example : ¬ ∃ u k, [true, true] = u ++ false :: List.replicate k true := by
  rintro ⟨u, k, h⟩
  have hmem : false ∈ [true, true] := by rw [h]; simp
  simp at hmem

private noncomputable def oneStepMach : Mach ℤ Bool Unit where
  Rl := Unit
  src := fun _ => false
  dst := fun _ => true
  rd := fun _ => none
  lk := fun _ => ()
  la := fun _ => 0
  ak := fun _ => ()
  af := fun _ _ => 0
  dr := fun _ _ => 0
  wt := fun _ => 3
  m0 := false
  mh := true
  kN := ()

private noncomputable def oneStep : oneStepMach.Step :=
  ((), fun i => if i = 8 then 1 else 0)

private theorem oneStep_gv : Mach.GV (σi oneStepMach []) [oneStep] := by
  rw [Mach.gv_iff (closed_σi oneStepMach [])]
  refine ⟨⟨rfl, ?_, rfl, ?_, by simp [oneStepMach, σi]⟩, rfl, rfl⟩
  · intro i
    fin_cases i <;> rfl
  · have hld : Mach.ld oneStep = ((), ![0, 0, 0, 0]) := by
      refine Prod.ext rfl (funext fun j => ?_)
      fin_cases j <;> rfl
    simp [σi, hld]

example : ¬ Mach.GV (P := oneStepMach) (σi oneStepMach []) [] := by
  rw [Mach.gv_iff (closed_σi oneStepMach [])]
  rintro ⟨h, _⟩
  exact Bool.false_ne_true h

example : ∃ x : XP oneStepMach,
    MX x [] ∧ x.steps.map nst = [oneStep] ∧
      ∑ s, (emX oneStepMach x (.tp s true)).length =
        tU (Fintype.card (Bl Unit)) 1 2 := by
  obtain ⟨x, hx, hmap⟩ := exists_MX oneStep_gv (by
    intro st hst i
    simp only [List.mem_singleton] at hst
    subst hst
    dsimp [oneStep]
    split_ifs <;> omega)
  have hsteps : x.steps.length = 1 := by
    have h := congrArg List.length hmap
    simpa using h
  have hsz : x.init.length + 1 = 2 := by
    have h := hx.size_eq
    rw [hsteps] at h
    have h2 : Nat.size (1 + 1) = 2 := by decide
    exact h.symm.trans h2
  refine ⟨x, hx, hmap, ?_⟩
  rw [hx.total, hsteps, hsz]

example : Mach.SumTo oneStepMach ⟨true, fun _ => 0, [], 0, []⟩ 1 0 :=
  Mach.SumTo.halt rfl rfl fun _ h => by cases h

/-! ### Universal machine rules and concrete plain evaluation -/

section UniEvalSection

open Interpreter

example :
    Fintype.card RecKind = 15 ∧
      nextRule ({[true]} : Finset (List Bool)) .eval .cons = some (.base .evalCons) ∧
      nextRule ({[true]} : Finset (List Bool)) .eval .nil = some (.base .evalNil) ∧
      nextRule ({[true]} : Finset (List Bool)) .parse .nil = none ∧
      prefixes ({[true]} : Finset (List Bool)) = {[], [true]} ∧
      (universalMachine (fun _ => (1 : ℤ)) ({[true]} : Finset (List Bool))).m0 = .start₀ ∧
      (universalMachine (fun _ => (1 : ℤ)) ({[true]} : Finset (List Bool))).mh = .halt :=
  ⟨by decide, rfl, rfl, rfl, by decide, rfl, rfl⟩

example :
    tbits (.cons .nil (.cons .nil .nil)) = [true, false, true, false, false] ∧
      nameLength {[true], [true, false, true]} = 3 ∧
      codeCost {[true], [true, false, true]} = 46 ∧
      runLength {[true], [true, false, true]} 5 7 = 3 * 7 + 46 * 5 + 10 :=
  ⟨rfl, by decide, by decide, by decide⟩

example (a : Tree) :
    Fm.ofTree (.cons (Tree.num 2) a) = .hd (Fm.ofTree a) ∧
      Fm.ofTree (.cons (Tree.num 11) a) = .fail := by
  simp [Fm.ofTree.eq_2]

private def θ₁ (q : List Bool) : ℤ := if q = [true] then 5 else 0

private theorem θ₁_eq_zero : ∀ q, q ∉ ({[true]} : Finset (List Bool)) → θ₁ q = 0 := by
  intro q hq
  rw [Finset.mem_singleton] at hq
  simp [θ₁, hq]

private def prog₁ : Fm := .theta (.quote (Tree.ofBits [true]))

private def z₁ : Tree := .cons prog₁.code .nil

private theorem ofTree_hd_z₁ : Fm.ofTree z₁.hd = prog₁ :=
  Fm.ofTree_code prog₁

private theorem ev₁ : Ev θ₁ prog₁ .nil [⟨2, θ₁ [true], [], .nil⟩] := by
  simpa [Run.det, prog₁] using
    (Ev.quote (θ := θ₁) (Tree.ofBits [true]) .nil).theta

private theorem plain₁ : Plain θ₁ 2 z₁ := by
  refine ⟨by rw [ofTree_hd_z₁]; exact ev₁.hl, fun r hr => ?_⟩
  rw [ofTree_hd_z₁, show z₁.tl = .nil from rfl, ev₁.evl, List.mem_singleton] at hr
  subst hr
  exact ⟨rfl, le_rfl⟩

private theorem pv₁ : pv θ₁ z₁ = θ₁ [true] := by
  rw [pv, ofTree_hd_z₁, show z₁.tl = .nil from rfl, ev₁.evl]
  simp [pval]

private theorem runLength₁ : z₁.size = 29 ∧ runLength {[true]} 2 z₁.size = 181 := by decide

example : ∃ R : Finset (List (universalMachine θ₁ {[true]}).Step),
    (∀ tr, tr ∈ R ↔ Mach.GV (initState {[true]} z₁) tr) ∧ ∑ tr ∈ R, Mach.wts tr = θ₁ [true] ∧
      ∀ tr ∈ R, tr.length ≤ 181 := by
  obtain ⟨R, h₁, h₂, h₃⟩ := exists_runs_universalMachine θ₁_eq_zero plain₁
  exact ⟨R, h₁, h₂.trans pv₁, fun tr htr => runLength₁.2 ▸ h₃ tr htr⟩

example : ∃ (S Γ Q : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Fintype Γ)
    (_ : DecidableEq Γ) (_ : Fintype Q) (_ : DecidableEq Q)
    (mu : Letter S Unit Γ → Matrix Q Q ℤ) (i e : Q) (bt : Bool → Γ) (C : ℕ), bt false ≠ bt true ∧
      ∀ t, 775 * C ≤ t → runVal mu i e t (fun _ => (tbits z₁).map bt) = θ₁ [true] := by
  obtain ⟨S, Γ, Q, iS, dS, iΓ, dΓ, iQ, dQ, mu, i, e, bt, C, hbt, hU⟩ :=
    exists_universal_automaton θ₁ ((Set.finite_singleton [true]).subset fun q hq =>
      by_contra fun h => hq (θ₁_eq_zero q (by simpa using h)))
  have hlg : lg (29 + 2) = 5 :=
    congrArg (· + 1) ((Nat.log_eq_iff (.inl (by decide))).2 ⟨by decide, by decide⟩)
  refine ⟨S, Γ, Q, iS, dS, iΓ, dΓ, iQ, dQ, mu, i, e, bt, C, hbt.ne Bool.false_ne_true,
    fun t ht => (hU 2 z₁ t plain₁ ?_).trans pv₁⟩
  rw [runLength₁.1, hlg]
  omega

end UniEvalSection

end CslibFrontierTests.Tape
