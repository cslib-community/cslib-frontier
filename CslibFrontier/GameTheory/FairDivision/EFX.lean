/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-!
# EFX and Pareto efficiency for additive goods

Allocations assign every good to exactly one agent. Utilities are sums of nonnegative integral
item values. The positive counterexample of [MahabadiRamakrishnanTarnawski2026], Theorem 1,
uses four agents and eight goods and rules out EFX and Pareto efficiency together.
The paper's parameterized approximate-EFX extension (Theorem 2) is outside this module.

`EFX` tests removal of every good in another agent's bundle; `ParetoOptimal` forbids
any allocation improving one agent without harming another.

## Main definitions

* `bundleValue`: an observer's additive value for a recipient's bundle.
* `EFX`: envy-freeness after removal of every single good, including zero-valued goods.
* `ParetoDominates`, `ParetoOptimal`: strict Pareto improvement and its absence.
* `PositiveCounterexample.values`: the strictly positive four-agent instance.

## Main results

* `PositiveCounterexample.efx_has_pareto_improvement`: every EFX allocation is dominated.
* `PositiveCounterexample.not_efx_and_paretoOptimal`: EFX and Pareto efficiency are incompatible.

## References

* [S. Mahabadi, P. Ramakrishnan and J. Tarnawski, *Pareto Inefficiency of EFX*]
  [MahabadiRamakrishnanTarnawski2026], Theorem 1 and Figure 2, submission PDF pp. 3 and 7.
-/

public section

namespace Cslib.FairDivision

open Finset

/-- The utility that observer `i` assigns to recipient `j`'s bundle. -/
@[expose] def bundleValue {Agent Good : Type*} [Fintype Good] [DecidableEq Agent]
    (v : Agent → Good → ℕ) (a : Good → Agent) (i j : Agent) : ℕ :=
  ∑ g, if a g = j then v i g else 0

/-- Envy-freeness after removing any single good from the envied bundle, including a good
valued zero by the observer. This is the stronger all-goods convention; it coincides with
positive-good-only EFX when all item values are positive, as in `PositiveCounterexample.values`.
See [MahabadiRamakrishnanTarnawski2026], footnote 1. -/
@[expose] def EFX {Agent Good : Type*} [Fintype Good] [DecidableEq Agent]
    (v : Agent → Good → ℕ) (a : Good → Agent) : Prop :=
  ∀ i j g, i ≠ j → a g = j → bundleValue v a i j - v i g ≤ bundleValue v a i i

/-- Every agent weakly improves, and some agent strictly improves. -/
@[expose] def ParetoDominates {Agent Good : Type*} [Fintype Good] [DecidableEq Agent]
    (v : Agent → Good → ℕ) (b a : Good → Agent) : Prop :=
  (∀ i, bundleValue v a i i ≤ bundleValue v b i i) ∧
    ∃ i, bundleValue v a i i < bundleValue v b i i

/-- No complete allocation Pareto dominates the given complete allocation. -/
@[expose] def ParetoOptimal {Agent Good : Type*} [Fintype Good] [DecidableEq Agent]
    (v : Agent → Good → ℕ) (a : Good → Agent) : Prop :=
  ¬ ∃ b, ParetoDominates v b a

/-- EFX is decidable for a finite instance. -/
instance {Agent Good : Type*} [Fintype Agent] [Fintype Good]
    [DecidableEq Agent] (v : Agent → Good → ℕ) (a : Good → Agent) :
    Decidable (EFX v a) := by
  unfold EFX
  infer_instance

/-- Pareto improvement between two allocations is decidable for a finite instance. -/
instance {Agent Good : Type*} [Fintype Agent] [Fintype Good]
    [DecidableEq Agent] (v : Agent → Good → ℕ) (a b : Good → Agent) :
    Decidable (ParetoDominates v b a) := by
  unfold ParetoDominates
  infer_instance

/-- Check a power-of-two interval by splitting it in half. The recursion depth is
logarithmic in the number of cases. -/
private def checkInterval (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, offset => test offset
  | depth + 1, offset =>
    checkInterval test depth offset && checkInterval test depth (offset + 2 ^ depth)

private theorem checkInterval_sound (test : ℕ → Bool) (depth offset i : ℕ)
    (hi : i < 2 ^ depth) (h : checkInterval test depth offset = true) :
    test (offset + i) = true := by
  induction depth generalizing offset i with
  | zero =>
    have he : i = 0 := by simpa using hi
    simpa [he, checkInterval] using h
  | succ depth ih =>
    rw [checkInterval, Bool.and_eq_true] at h
    by_cases hlt : i < 2 ^ depth
    · exact ih offset i hlt h.1
    · have hRest : i - 2 ^ depth < 2 ^ depth := by
        rw [pow_succ] at hi
        omega
      have he : offset + 2 ^ depth + (i - 2 ^ depth) = offset + i := by omega
      rw [← he]
      exact ih _ _ hRest h.2

namespace PositiveCounterexample

/-- The four-agent, eight-good valuation table of Mahabadi, Ramakrishnan and Tarnawski,
Theorem 1, submission PDF p. 3. Goods are ordered `x,y,a,b,c,d,p,q`. -/
@[expose] def values : Fin 4 → Fin 8 → ℕ :=
  ![![7, 6, 3, 3, 1, 1, 2, 1], ![6, 7, 1, 3, 3, 1, 1, 2],
    ![7, 6, 1, 1, 3, 3, 2, 1], ![6, 7, 3, 1, 1, 3, 1, 2]]

/-- Every good has strictly positive value for every agent. -/
theorem values_pos (i : Fin 4) (g : Fin 8) : 0 < values i g := by
  fin_cases i <;> fin_cases g <;> decide

private abbrev Allocation := Fin 8 → Fin 4

private def allocation (n : ℕ) : Allocation :=
  fun g => ⟨n / 4 ^ (g : ℕ) % 4, Nat.mod_lt _ (by decide)⟩

private def witnesses : List Allocation :=
  [![0, 2, 3, 1, 1, 3, 2, 1],
    ![2, 0, 3, 1, 1, 3, 0, 3],
    ![1, 3, 0, 0, 2, 2, 0, 1],
    ![1, 3, 0, 0, 2, 2, 2, 1],
    ![0, 2, 3, 1, 1, 3, 2, 3],
    ![2, 0, 3, 1, 1, 3, 0, 1],
    ![3, 1, 0, 0, 2, 2, 0, 3],
    ![3, 1, 0, 0, 2, 2, 2, 3],
    ![0, 1, 3, 0, 2, 2, 2, 3],
    ![0, 1, 3, 0, 2, 2, 3, 3],
    ![0, 1, 3, 1, 2, 2, 3, 3],
    ![0, 1, 3, 1, 2, 3, 2, 3],
    ![0, 2, 3, 1, 1, 3, 0, 3],
    ![0, 3, 0, 1, 2, 2, 2, 1],
    ![0, 3, 3, 1, 1, 2, 2, 1],
    ![0, 3, 3, 1, 1, 2, 2, 2],
    ![1, 3, 0, 0, 2, 2, 2, 3],
    ![2, 0, 3, 1, 1, 3, 2, 1],
    ![2, 0, 3, 1, 1, 3, 2, 3],
    ![2, 1, 0, 0, 1, 3, 3, 3],
    ![2, 1, 0, 0, 2, 3, 0, 3],
    ![2, 1, 3, 0, 1, 3, 0, 3],
    ![2, 3, 0, 0, 1, 2, 0, 1],
    ![2, 3, 0, 1, 1, 3, 0, 1]]

private def verified (n : ℕ) : Prop :=
  EFX values (allocation n) →
    witnesses.any (fun b => decide (ParetoDominates values b (allocation n))) = true

private instance (n : ℕ) : Decidable (verified n) := by
  unfold verified
  infer_instance

section FiniteCertificate

private def checked (offset : ℕ) : Bool :=
  checkInterval (fun i => decide (verified i)) 8 offset

private theorem block0 : checked (0 * 256) = true := by decide +kernel
private theorem block1 : checked (1 * 256) = true := by decide +kernel
private theorem block2 : checked (2 * 256) = true := by decide +kernel
private theorem block3 : checked (3 * 256) = true := by decide +kernel
private theorem block4 : checked (4 * 256) = true := by decide +kernel
private theorem block5 : checked (5 * 256) = true := by decide +kernel
private theorem block6 : checked (6 * 256) = true := by decide +kernel
private theorem block7 : checked (7 * 256) = true := by decide +kernel
private theorem block8 : checked (8 * 256) = true := by decide +kernel
private theorem block9 : checked (9 * 256) = true := by decide +kernel
private theorem block10 : checked (10 * 256) = true := by decide +kernel
private theorem block11 : checked (11 * 256) = true := by decide +kernel
private theorem block12 : checked (12 * 256) = true := by decide +kernel
private theorem block13 : checked (13 * 256) = true := by decide +kernel
private theorem block14 : checked (14 * 256) = true := by decide +kernel
private theorem block15 : checked (15 * 256) = true := by decide +kernel
private theorem block16 : checked (16 * 256) = true := by decide +kernel
private theorem block17 : checked (17 * 256) = true := by decide +kernel
private theorem block18 : checked (18 * 256) = true := by decide +kernel
private theorem block19 : checked (19 * 256) = true := by decide +kernel
private theorem block20 : checked (20 * 256) = true := by decide +kernel
private theorem block21 : checked (21 * 256) = true := by decide +kernel
private theorem block22 : checked (22 * 256) = true := by decide +kernel
private theorem block23 : checked (23 * 256) = true := by decide +kernel
private theorem block24 : checked (24 * 256) = true := by decide +kernel
private theorem block25 : checked (25 * 256) = true := by decide +kernel
private theorem block26 : checked (26 * 256) = true := by decide +kernel
private theorem block27 : checked (27 * 256) = true := by decide +kernel
private theorem block28 : checked (28 * 256) = true := by decide +kernel
private theorem block29 : checked (29 * 256) = true := by decide +kernel
private theorem block30 : checked (30 * 256) = true := by decide +kernel
private theorem block31 : checked (31 * 256) = true := by decide +kernel
private theorem block32 : checked (32 * 256) = true := by decide +kernel
private theorem block33 : checked (33 * 256) = true := by decide +kernel
private theorem block34 : checked (34 * 256) = true := by decide +kernel
private theorem block35 : checked (35 * 256) = true := by decide +kernel
private theorem block36 : checked (36 * 256) = true := by decide +kernel
private theorem block37 : checked (37 * 256) = true := by decide +kernel
private theorem block38 : checked (38 * 256) = true := by decide +kernel
private theorem block39 : checked (39 * 256) = true := by decide +kernel
private theorem block40 : checked (40 * 256) = true := by decide +kernel
private theorem block41 : checked (41 * 256) = true := by decide +kernel
private theorem block42 : checked (42 * 256) = true := by decide +kernel
private theorem block43 : checked (43 * 256) = true := by decide +kernel
private theorem block44 : checked (44 * 256) = true := by decide +kernel
private theorem block45 : checked (45 * 256) = true := by decide +kernel
private theorem block46 : checked (46 * 256) = true := by decide +kernel
private theorem block47 : checked (47 * 256) = true := by decide +kernel
private theorem block48 : checked (48 * 256) = true := by decide +kernel
private theorem block49 : checked (49 * 256) = true := by decide +kernel
private theorem block50 : checked (50 * 256) = true := by decide +kernel
private theorem block51 : checked (51 * 256) = true := by decide +kernel
private theorem block52 : checked (52 * 256) = true := by decide +kernel
private theorem block53 : checked (53 * 256) = true := by decide +kernel
private theorem block54 : checked (54 * 256) = true := by decide +kernel
private theorem block55 : checked (55 * 256) = true := by decide +kernel
private theorem block56 : checked (56 * 256) = true := by decide +kernel
private theorem block57 : checked (57 * 256) = true := by decide +kernel
private theorem block58 : checked (58 * 256) = true := by decide +kernel
private theorem block59 : checked (59 * 256) = true := by decide +kernel
private theorem block60 : checked (60 * 256) = true := by decide +kernel
private theorem block61 : checked (61 * 256) = true := by decide +kernel
private theorem block62 : checked (62 * 256) = true := by decide +kernel
private theorem block63 : checked (63 * 256) = true := by decide +kernel
private theorem block64 : checked (64 * 256) = true := by decide +kernel
private theorem block65 : checked (65 * 256) = true := by decide +kernel
private theorem block66 : checked (66 * 256) = true := by decide +kernel
private theorem block67 : checked (67 * 256) = true := by decide +kernel
private theorem block68 : checked (68 * 256) = true := by decide +kernel
private theorem block69 : checked (69 * 256) = true := by decide +kernel
private theorem block70 : checked (70 * 256) = true := by decide +kernel
private theorem block71 : checked (71 * 256) = true := by decide +kernel
private theorem block72 : checked (72 * 256) = true := by decide +kernel
private theorem block73 : checked (73 * 256) = true := by decide +kernel
private theorem block74 : checked (74 * 256) = true := by decide +kernel
private theorem block75 : checked (75 * 256) = true := by decide +kernel
private theorem block76 : checked (76 * 256) = true := by decide +kernel
private theorem block77 : checked (77 * 256) = true := by decide +kernel
private theorem block78 : checked (78 * 256) = true := by decide +kernel
private theorem block79 : checked (79 * 256) = true := by decide +kernel
private theorem block80 : checked (80 * 256) = true := by decide +kernel
private theorem block81 : checked (81 * 256) = true := by decide +kernel
private theorem block82 : checked (82 * 256) = true := by decide +kernel
private theorem block83 : checked (83 * 256) = true := by decide +kernel
private theorem block84 : checked (84 * 256) = true := by decide +kernel
private theorem block85 : checked (85 * 256) = true := by decide +kernel
private theorem block86 : checked (86 * 256) = true := by decide +kernel
private theorem block87 : checked (87 * 256) = true := by decide +kernel
private theorem block88 : checked (88 * 256) = true := by decide +kernel
private theorem block89 : checked (89 * 256) = true := by decide +kernel
private theorem block90 : checked (90 * 256) = true := by decide +kernel
private theorem block91 : checked (91 * 256) = true := by decide +kernel
private theorem block92 : checked (92 * 256) = true := by decide +kernel
private theorem block93 : checked (93 * 256) = true := by decide +kernel
private theorem block94 : checked (94 * 256) = true := by decide +kernel
private theorem block95 : checked (95 * 256) = true := by decide +kernel
private theorem block96 : checked (96 * 256) = true := by decide +kernel
private theorem block97 : checked (97 * 256) = true := by decide +kernel
private theorem block98 : checked (98 * 256) = true := by decide +kernel
private theorem block99 : checked (99 * 256) = true := by decide +kernel
private theorem block100 : checked (100 * 256) = true := by decide +kernel
private theorem block101 : checked (101 * 256) = true := by decide +kernel
private theorem block102 : checked (102 * 256) = true := by decide +kernel
private theorem block103 : checked (103 * 256) = true := by decide +kernel
private theorem block104 : checked (104 * 256) = true := by decide +kernel
private theorem block105 : checked (105 * 256) = true := by decide +kernel
private theorem block106 : checked (106 * 256) = true := by decide +kernel
private theorem block107 : checked (107 * 256) = true := by decide +kernel
private theorem block108 : checked (108 * 256) = true := by decide +kernel
private theorem block109 : checked (109 * 256) = true := by decide +kernel
private theorem block110 : checked (110 * 256) = true := by decide +kernel
private theorem block111 : checked (111 * 256) = true := by decide +kernel
private theorem block112 : checked (112 * 256) = true := by decide +kernel
private theorem block113 : checked (113 * 256) = true := by decide +kernel
private theorem block114 : checked (114 * 256) = true := by decide +kernel
private theorem block115 : checked (115 * 256) = true := by decide +kernel
private theorem block116 : checked (116 * 256) = true := by decide +kernel
private theorem block117 : checked (117 * 256) = true := by decide +kernel
private theorem block118 : checked (118 * 256) = true := by decide +kernel
private theorem block119 : checked (119 * 256) = true := by decide +kernel
private theorem block120 : checked (120 * 256) = true := by decide +kernel
private theorem block121 : checked (121 * 256) = true := by decide +kernel
private theorem block122 : checked (122 * 256) = true := by decide +kernel
private theorem block123 : checked (123 * 256) = true := by decide +kernel
private theorem block124 : checked (124 * 256) = true := by decide +kernel
private theorem block125 : checked (125 * 256) = true := by decide +kernel
private theorem block126 : checked (126 * 256) = true := by decide +kernel
private theorem block127 : checked (127 * 256) = true := by decide +kernel
private theorem block128 : checked (128 * 256) = true := by decide +kernel
private theorem block129 : checked (129 * 256) = true := by decide +kernel
private theorem block130 : checked (130 * 256) = true := by decide +kernel
private theorem block131 : checked (131 * 256) = true := by decide +kernel
private theorem block132 : checked (132 * 256) = true := by decide +kernel
private theorem block133 : checked (133 * 256) = true := by decide +kernel
private theorem block134 : checked (134 * 256) = true := by decide +kernel
private theorem block135 : checked (135 * 256) = true := by decide +kernel
private theorem block136 : checked (136 * 256) = true := by decide +kernel
private theorem block137 : checked (137 * 256) = true := by decide +kernel
private theorem block138 : checked (138 * 256) = true := by decide +kernel
private theorem block139 : checked (139 * 256) = true := by decide +kernel
private theorem block140 : checked (140 * 256) = true := by decide +kernel
private theorem block141 : checked (141 * 256) = true := by decide +kernel
private theorem block142 : checked (142 * 256) = true := by decide +kernel
private theorem block143 : checked (143 * 256) = true := by decide +kernel
private theorem block144 : checked (144 * 256) = true := by decide +kernel
private theorem block145 : checked (145 * 256) = true := by decide +kernel
private theorem block146 : checked (146 * 256) = true := by decide +kernel
private theorem block147 : checked (147 * 256) = true := by decide +kernel
private theorem block148 : checked (148 * 256) = true := by decide +kernel
private theorem block149 : checked (149 * 256) = true := by decide +kernel
private theorem block150 : checked (150 * 256) = true := by decide +kernel
private theorem block151 : checked (151 * 256) = true := by decide +kernel
private theorem block152 : checked (152 * 256) = true := by decide +kernel
private theorem block153 : checked (153 * 256) = true := by decide +kernel
private theorem block154 : checked (154 * 256) = true := by decide +kernel
private theorem block155 : checked (155 * 256) = true := by decide +kernel
private theorem block156 : checked (156 * 256) = true := by decide +kernel
private theorem block157 : checked (157 * 256) = true := by decide +kernel
private theorem block158 : checked (158 * 256) = true := by decide +kernel
private theorem block159 : checked (159 * 256) = true := by decide +kernel
private theorem block160 : checked (160 * 256) = true := by decide +kernel
private theorem block161 : checked (161 * 256) = true := by decide +kernel
private theorem block162 : checked (162 * 256) = true := by decide +kernel
private theorem block163 : checked (163 * 256) = true := by decide +kernel
private theorem block164 : checked (164 * 256) = true := by decide +kernel
private theorem block165 : checked (165 * 256) = true := by decide +kernel
private theorem block166 : checked (166 * 256) = true := by decide +kernel
private theorem block167 : checked (167 * 256) = true := by decide +kernel
private theorem block168 : checked (168 * 256) = true := by decide +kernel
private theorem block169 : checked (169 * 256) = true := by decide +kernel
private theorem block170 : checked (170 * 256) = true := by decide +kernel
private theorem block171 : checked (171 * 256) = true := by decide +kernel
private theorem block172 : checked (172 * 256) = true := by decide +kernel
private theorem block173 : checked (173 * 256) = true := by decide +kernel
private theorem block174 : checked (174 * 256) = true := by decide +kernel
private theorem block175 : checked (175 * 256) = true := by decide +kernel
private theorem block176 : checked (176 * 256) = true := by decide +kernel
private theorem block177 : checked (177 * 256) = true := by decide +kernel
private theorem block178 : checked (178 * 256) = true := by decide +kernel
private theorem block179 : checked (179 * 256) = true := by decide +kernel
private theorem block180 : checked (180 * 256) = true := by decide +kernel
private theorem block181 : checked (181 * 256) = true := by decide +kernel
private theorem block182 : checked (182 * 256) = true := by decide +kernel
private theorem block183 : checked (183 * 256) = true := by decide +kernel
private theorem block184 : checked (184 * 256) = true := by decide +kernel
private theorem block185 : checked (185 * 256) = true := by decide +kernel
private theorem block186 : checked (186 * 256) = true := by decide +kernel
private theorem block187 : checked (187 * 256) = true := by decide +kernel
private theorem block188 : checked (188 * 256) = true := by decide +kernel
private theorem block189 : checked (189 * 256) = true := by decide +kernel
private theorem block190 : checked (190 * 256) = true := by decide +kernel
private theorem block191 : checked (191 * 256) = true := by decide +kernel
private theorem block192 : checked (192 * 256) = true := by decide +kernel
private theorem block193 : checked (193 * 256) = true := by decide +kernel
private theorem block194 : checked (194 * 256) = true := by decide +kernel
private theorem block195 : checked (195 * 256) = true := by decide +kernel
private theorem block196 : checked (196 * 256) = true := by decide +kernel
private theorem block197 : checked (197 * 256) = true := by decide +kernel
private theorem block198 : checked (198 * 256) = true := by decide +kernel
private theorem block199 : checked (199 * 256) = true := by decide +kernel
private theorem block200 : checked (200 * 256) = true := by decide +kernel
private theorem block201 : checked (201 * 256) = true := by decide +kernel
private theorem block202 : checked (202 * 256) = true := by decide +kernel
private theorem block203 : checked (203 * 256) = true := by decide +kernel
private theorem block204 : checked (204 * 256) = true := by decide +kernel
private theorem block205 : checked (205 * 256) = true := by decide +kernel
private theorem block206 : checked (206 * 256) = true := by decide +kernel
private theorem block207 : checked (207 * 256) = true := by decide +kernel
private theorem block208 : checked (208 * 256) = true := by decide +kernel
private theorem block209 : checked (209 * 256) = true := by decide +kernel
private theorem block210 : checked (210 * 256) = true := by decide +kernel
private theorem block211 : checked (211 * 256) = true := by decide +kernel
private theorem block212 : checked (212 * 256) = true := by decide +kernel
private theorem block213 : checked (213 * 256) = true := by decide +kernel
private theorem block214 : checked (214 * 256) = true := by decide +kernel
private theorem block215 : checked (215 * 256) = true := by decide +kernel
private theorem block216 : checked (216 * 256) = true := by decide +kernel
private theorem block217 : checked (217 * 256) = true := by decide +kernel
private theorem block218 : checked (218 * 256) = true := by decide +kernel
private theorem block219 : checked (219 * 256) = true := by decide +kernel
private theorem block220 : checked (220 * 256) = true := by decide +kernel
private theorem block221 : checked (221 * 256) = true := by decide +kernel
private theorem block222 : checked (222 * 256) = true := by decide +kernel
private theorem block223 : checked (223 * 256) = true := by decide +kernel
private theorem block224 : checked (224 * 256) = true := by decide +kernel
private theorem block225 : checked (225 * 256) = true := by decide +kernel
private theorem block226 : checked (226 * 256) = true := by decide +kernel
private theorem block227 : checked (227 * 256) = true := by decide +kernel
private theorem block228 : checked (228 * 256) = true := by decide +kernel
private theorem block229 : checked (229 * 256) = true := by decide +kernel
private theorem block230 : checked (230 * 256) = true := by decide +kernel
private theorem block231 : checked (231 * 256) = true := by decide +kernel
private theorem block232 : checked (232 * 256) = true := by decide +kernel
private theorem block233 : checked (233 * 256) = true := by decide +kernel
private theorem block234 : checked (234 * 256) = true := by decide +kernel
private theorem block235 : checked (235 * 256) = true := by decide +kernel
private theorem block236 : checked (236 * 256) = true := by decide +kernel
private theorem block237 : checked (237 * 256) = true := by decide +kernel
private theorem block238 : checked (238 * 256) = true := by decide +kernel
private theorem block239 : checked (239 * 256) = true := by decide +kernel
private theorem block240 : checked (240 * 256) = true := by decide +kernel
private theorem block241 : checked (241 * 256) = true := by decide +kernel
private theorem block242 : checked (242 * 256) = true := by decide +kernel
private theorem block243 : checked (243 * 256) = true := by decide +kernel
private theorem block244 : checked (244 * 256) = true := by decide +kernel
private theorem block245 : checked (245 * 256) = true := by decide +kernel
private theorem block246 : checked (246 * 256) = true := by decide +kernel
private theorem block247 : checked (247 * 256) = true := by decide +kernel
private theorem block248 : checked (248 * 256) = true := by decide +kernel
private theorem block249 : checked (249 * 256) = true := by decide +kernel
private theorem block250 : checked (250 * 256) = true := by decide +kernel
private theorem block251 : checked (251 * 256) = true := by decide +kernel
private theorem block252 : checked (252 * 256) = true := by decide +kernel
private theorem block253 : checked (253 * 256) = true := by decide +kernel
private theorem block254 : checked (254 * 256) = true := by decide +kernel
private theorem block255 : checked (255 * 256) = true := by decide +kernel

end FiniteCertificate

private theorem verified_all (n : Fin 65536) : verified n.val := by
  have h : ∀ b : Fin 256, checked (b.val * 256) = true := by
    intro b
    fin_cases b
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15
    · exact block16
    · exact block17
    · exact block18
    · exact block19
    · exact block20
    · exact block21
    · exact block22
    · exact block23
    · exact block24
    · exact block25
    · exact block26
    · exact block27
    · exact block28
    · exact block29
    · exact block30
    · exact block31
    · exact block32
    · exact block33
    · exact block34
    · exact block35
    · exact block36
    · exact block37
    · exact block38
    · exact block39
    · exact block40
    · exact block41
    · exact block42
    · exact block43
    · exact block44
    · exact block45
    · exact block46
    · exact block47
    · exact block48
    · exact block49
    · exact block50
    · exact block51
    · exact block52
    · exact block53
    · exact block54
    · exact block55
    · exact block56
    · exact block57
    · exact block58
    · exact block59
    · exact block60
    · exact block61
    · exact block62
    · exact block63
    · exact block64
    · exact block65
    · exact block66
    · exact block67
    · exact block68
    · exact block69
    · exact block70
    · exact block71
    · exact block72
    · exact block73
    · exact block74
    · exact block75
    · exact block76
    · exact block77
    · exact block78
    · exact block79
    · exact block80
    · exact block81
    · exact block82
    · exact block83
    · exact block84
    · exact block85
    · exact block86
    · exact block87
    · exact block88
    · exact block89
    · exact block90
    · exact block91
    · exact block92
    · exact block93
    · exact block94
    · exact block95
    · exact block96
    · exact block97
    · exact block98
    · exact block99
    · exact block100
    · exact block101
    · exact block102
    · exact block103
    · exact block104
    · exact block105
    · exact block106
    · exact block107
    · exact block108
    · exact block109
    · exact block110
    · exact block111
    · exact block112
    · exact block113
    · exact block114
    · exact block115
    · exact block116
    · exact block117
    · exact block118
    · exact block119
    · exact block120
    · exact block121
    · exact block122
    · exact block123
    · exact block124
    · exact block125
    · exact block126
    · exact block127
    · exact block128
    · exact block129
    · exact block130
    · exact block131
    · exact block132
    · exact block133
    · exact block134
    · exact block135
    · exact block136
    · exact block137
    · exact block138
    · exact block139
    · exact block140
    · exact block141
    · exact block142
    · exact block143
    · exact block144
    · exact block145
    · exact block146
    · exact block147
    · exact block148
    · exact block149
    · exact block150
    · exact block151
    · exact block152
    · exact block153
    · exact block154
    · exact block155
    · exact block156
    · exact block157
    · exact block158
    · exact block159
    · exact block160
    · exact block161
    · exact block162
    · exact block163
    · exact block164
    · exact block165
    · exact block166
    · exact block167
    · exact block168
    · exact block169
    · exact block170
    · exact block171
    · exact block172
    · exact block173
    · exact block174
    · exact block175
    · exact block176
    · exact block177
    · exact block178
    · exact block179
    · exact block180
    · exact block181
    · exact block182
    · exact block183
    · exact block184
    · exact block185
    · exact block186
    · exact block187
    · exact block188
    · exact block189
    · exact block190
    · exact block191
    · exact block192
    · exact block193
    · exact block194
    · exact block195
    · exact block196
    · exact block197
    · exact block198
    · exact block199
    · exact block200
    · exact block201
    · exact block202
    · exact block203
    · exact block204
    · exact block205
    · exact block206
    · exact block207
    · exact block208
    · exact block209
    · exact block210
    · exact block211
    · exact block212
    · exact block213
    · exact block214
    · exact block215
    · exact block216
    · exact block217
    · exact block218
    · exact block219
    · exact block220
    · exact block221
    · exact block222
    · exact block223
    · exact block224
    · exact block225
    · exact block226
    · exact block227
    · exact block228
    · exact block229
    · exact block230
    · exact block231
    · exact block232
    · exact block233
    · exact block234
    · exact block235
    · exact block236
    · exact block237
    · exact block238
    · exact block239
    · exact block240
    · exact block241
    · exact block242
    · exact block243
    · exact block244
    · exact block245
    · exact block246
    · exact block247
    · exact block248
    · exact block249
    · exact block250
    · exact block251
    · exact block252
    · exact block253
    · exact block254
    · exact block255
  have h' := of_decide_eq_true (checkInterval_sound (fun i => decide (verified i)) 8
    (n.val / 256 * 256) (n.val % 256) (Nat.mod_lt _ (by decide)) (h ⟨n.val / 256, by omega⟩))
  change verified (n.val / 256 * 256 + n.val % 256) at h'
  have heq : n.val / 256 * 256 + n.val % 256 = n.val := by omega
  rwa [heq] at h'

/-- Every EFX allocation of the positive instance has a strict Pareto improvement.
This is Theorem 1 of [MahabadiRamakrishnanTarnawski2026], submission PDF p. 3;
all complete allocations are covered by a kernel-checked finite certificate. -/
theorem efx_has_pareto_improvement (a : Fin 8 → Fin 4) (ha : EFX values a) :
    ∃ b, ParetoDominates values b a := by
  have hid : allocation (finFunctionFinEquiv a).val = a := by
    exact finFunctionFinEquiv.symm_apply_apply a
  have hc := verified_all (finFunctionFinEquiv a)
  unfold verified at hc
  rw [hid] at hc
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp (hc ha)
  exact ⟨b, of_decide_eq_true hb⟩

/-- Positive additive valuations need not admit an allocation that is both EFX and Pareto
optimal. This theorem concerns EFX and efficiency together, not existence of EFX alone. -/
theorem not_efx_and_paretoOptimal (a : Fin 8 → Fin 4) :
    ¬ (EFX values a ∧ ParetoOptimal values a) := by
  rintro ⟨ha, hp⟩
  exact hp (efx_has_pareto_improvement a ha)

end PositiveCounterexample

end Cslib.FairDivision
