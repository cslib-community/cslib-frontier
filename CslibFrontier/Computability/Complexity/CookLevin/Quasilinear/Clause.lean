/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Layout
import Mathlib.Data.List.GetD

/-!
# The clauses of the quasilinear formula

The clauses of the quasilinear formula (`Cslib.Complexity.CookLevin.Quasilinear.Layout.clauseAt`)
come in two stretches. The switches of the sorting networks, which have one gate each and are by far
the most numerous constraints, come first: clause `i` among the first `4 · count switch` is slot
`i % 4` of the gate of switch `i / 4`. The clauses of the other constraints follow
(`Layout.blockClause`): clause `i` of these is slot `i % 4` of gate `i / 4 % G` of constraint
`i / 4 / G`, where `G` bounds the number of gates of a constraint (`Layout.G`); the constraint index
is read as the number of a `Family`, `· / MAXI`, and a constraint of it, `· % MAXI`. The constraints
and gates of a family number (`Layout.countAt`, `Layout.famGatesAt`) are those of the family with
that number, and none when there is no such family. Indices that name no gate give a tautology
(`Layout.tautClause`). Giving the switches a stretch of their own keeps the number of clauses within
a constant factor of the number of gates.

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.G`: a bound on the gates of a constraint other
  than a switch.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.countAt`, `Layout.famGatesAt`: the constraints
  of a family, given by its number.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.clauseAt`: clause `i` of the formula.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.inputIndex`: the time of the one input symbol that
  a clause can depend on (`Layout.clauseAt_eq_const`).
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.Logic.PL

namespace Layout

variable (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)

/-- A bound on the number of gates of a constraint other than a switch, for `R` allowed pairs. -/
def G (R : ℕ) : ℕ := Λ.A R + 8

/-- The number of bits of a clause index: enough for the `4 · count switch` clauses of the switches
and `28 · MAXI · G` indices for the other seven families. -/
def addressBits (R : ℕ) : ℕ :=
  Nat.clog 2 (4 * Λ.count .switch + 28 * Λ.MAXI * Λ.G R)

/-- The number of bits of a variable: enough for every variable below the last fresh one. -/
def variableBits (R : ℕ) : ℕ := Nat.clog 2 (Λ.AUX + 7 * Λ.MAXI * Λ.A R + 1)

/-- The tautology standing for unused clause indices. -/
def tautClause : Clause ℕ := [(0, true), (0, false), (0, false)]

/-- The number of constraints of the family with number `n`; `0` when there is no such family. -/
def countAt (n : ℕ) : ℕ := (Family.all.map Λ.count).getD n 0

/-- The gates defining the fresh variables of constraint `inst` of the family with number `n`;
none when there is no such family. -/
def famDefsAt (n inst : ℕ) : List Gate := (Family.all.map fun f => Λ.famDefs D X f inst).getD n []

/-- The assertion gates of constraint `inst` of the family with number `n`; none when there is no
such family. -/
def famConsAt (n inst : ℕ) : List Gate := (Family.all.map fun f => Λ.famCons D X f inst).getD n []

/-- All gates of constraint `inst` of the family with number `n`. -/
def famGatesAt (n inst : ℕ) : List Gate := Λ.famDefsAt D X n inst ++ Λ.famConsAt D X n inst

/-- Looking up a family by its number gives the family's constraints. -/
theorem countAt_index (fam : Family) : Λ.countAt fam.index = Λ.count fam := by
  cases fam <;> rfl

/-- Looking up a family by its number gives the family's defining gates. -/
private theorem famDefsAt_index (fam : Family) (inst : ℕ) :
    Λ.famDefsAt D X fam.index inst = Λ.famDefs D X fam inst := by
  cases fam <;> rfl

/-- Looking up a family by its number gives the family's assertion gates. -/
private theorem famConsAt_index (fam : Family) (inst : ℕ) :
    Λ.famConsAt D X fam.index inst = Λ.famCons D X fam inst := by
  cases fam <;> rfl

/-- Looking up a family by its number gives the family's gates. -/
theorem famGatesAt_index (fam : Family) (inst : ℕ) :
    Λ.famGatesAt D X fam.index inst = Λ.famGates D X fam inst := by
  rw [famGatesAt, famGates, famDefsAt_index, famConsAt_index]

/-- There is no constraint of a number that is no family's. -/
private theorem countAt_of_ge {n : ℕ} (hn : 8 ≤ n) : Λ.countAt n = 0 :=
  List.getD_eq_default _ _ (by simpa [Family.all] using hn)

/-- The numbers of constraints of the families, as an explicit list indexed by the family number.
-/
theorem countAt_eq_getD (n : ℕ) :
    Λ.countAt n = [1, 1, 1, Λ.N - 1, Λ.N, (Λ.N - 1) * Λ.k, Λ.k * Λ.N,
      Λ.k * Λ.L * Λ.N * Λ.P].getD n 0 :=
  rfl

/-- A number with a constraint is a family's number. -/
theorem lt_eight_of_lt_countAt {n inst : ℕ} (h : inst < Λ.countAt n) : n < 8 := by
  by_contra hn
  rw [Λ.countAt_of_ge (by omega)] at h
  omega

/-- Clause `i` of the stretch of blocks: slot `i % 4` of gate `i / 4 % G` of constraint `i / 4 / G`,
read as family number `· / MAXI` and constraint `· % MAXI`, or a tautology when no such gate
exists. -/
def blockClause (i : ℕ) : Clause ℕ :=
  if i / 4 / Λ.G D.pairs.length % Λ.MAXI < Λ.countAt (i / 4 / Λ.G D.pairs.length / Λ.MAXI) ∧
      i / 4 % Λ.G D.pairs.length < (Λ.famGatesAt D X (i / 4 / Λ.G D.pairs.length / Λ.MAXI)
        (i / 4 / Λ.G D.pairs.length % Λ.MAXI)).length then
    ((Λ.famGatesAt D X (i / 4 / Λ.G D.pairs.length / Λ.MAXI)
      (i / 4 / Λ.G D.pairs.length % Λ.MAXI)).getD (i / 4 % Λ.G D.pairs.length) default).clause
        (i % 4)
  else tautClause

/-- Clause `i` of the formula: among the first `4 · count switch`, slot `i % 4` of the gate of
switch `i / 4`; after them, the clauses of the blocks (`blockClause`). -/
def clauseAt (i : ℕ) : Clause ℕ :=
  if i < 4 * Λ.countAt Family.switch.index then
    ((Λ.famGatesAt D X Family.switch.index (i / 4)).getD 0 default).clause (i % 4)
  else Λ.blockClause D X (i - 4 * Λ.countAt Family.switch.index)

/-- The time whose input symbol clause `i` can depend on: the constraint of its family. -/
def inputIndex (i : ℕ) : ℕ :=
  (i - 4 * Λ.countAt Family.switch.index) / 4 / Λ.G D.pairs.length % Λ.MAXI

/-- The gates of constraint `inst` depend on the input only through its symbol at time `inst`. -/
private theorem famGatesAt_eq_const (n inst : ℕ) :
    Λ.famGatesAt D X n inst = Λ.famGatesAt D (fun _ => X inst) n inst := by
  unfold famGatesAt famDefsAt famConsAt Family.all
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> rfl

/-- **A clause depends on one input symbol**, the one at time `inputIndex D i`. -/
theorem clauseAt_eq_const (i : ℕ) :
    Λ.clauseAt D X i = Λ.clauseAt D (fun _ => X (Λ.inputIndex D i)) i := by
  have hsw : Λ.famGatesAt D X Family.switch.index (i / 4) =
      Λ.famGatesAt D (fun _ => X (Λ.inputIndex D i)) Family.switch.index (i / 4) := rfl
  have hbl : ∀ n, Λ.famGatesAt D X n (Λ.inputIndex D i) =
      Λ.famGatesAt D (fun _ => X (Λ.inputIndex D i)) n (Λ.inputIndex D i) := fun n =>
    Λ.famGatesAt_eq_const D X n _
  unfold clauseAt blockClause
  rw [hsw]
  exact if_congr Iff.rfl rfl (by simp only [← inputIndex.eq_def, hbl])

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
