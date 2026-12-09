/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Alternation.Space
public import CslibFrontier.Computability.Complexity.Classes.LogCFL
public import CslibFrontier.Computability.Complexity.Classes.P
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Circuit.Boolean.Tableau.LocalValueGame
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Space
import CslibFrontier.Computability.Machines.AuxPDA.SurfaceRadix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Comp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.MultiPass
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyZeroSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.AlternatingQueryMachine.Compiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.SpaceNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Foundations.Data.Fin.Embedding
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Size

/-!
# Cook's theorem (1971): `P = DetAuxPDASpace(O(log n)) = AuxPDASpace(O(log n))`

Formalizes Cook's classical characterization of deterministic polynomial time by unbounded-time
logarithmic-space auxiliary pushdown automata [Cook][Cook1971]:

$$\mathsf{P} = \mathsf{DetAuxPDASpace}(\log_2 n) = \mathsf{AuxPDASpace}(\log_2 n)$$

for every injective binary encoding `enc : α ↪ List Bool`, on canonical native `Turing.AuxPDA`
machines (stack uncharged, no explicit time bound beyond halting) and `Cslib.Complexity.P`.

## Proof architecture

1. **Upper bound (`AuxPDASpace(log₂ n) ⊆ AL ⊆ P`, valid even for non-halting recognizers):**
   Using `Turing.AuxPDA.SurfaceRadix.auxPDA_accepts_iff_exists_packedRealTree`, acceptance of a
   space-`O(log n)` `AuxPDA` reduces to the existence of a realizability tree on the
   `S = surfBound = poly(n)` packed surface configurations. A finite fixed-point argument shows
   that `S²` rounds of monotone closure over `Fin S × Fin S` already reach the least fixed point
   of `RealTree`. An `O(log n)`-bit `AlternatingQueryMachine` plays the `S²`-round realizability
   game (`pushPop` existentially, `trans` universally), placing every logspace `AuxPDA` recognizer
   in `AL` (`Cslib.Complexity.mem_AL_of_auxPDA_recognizesInSpace`), hence in `P` via `AL_subset_P`.
2. **Lower bound (`P ⊆ DetAuxPDASpace(log₂ n)`):**
   For any `A ∈ P enc`, the local circuit-value game on the `(n + 2) ^ D`-step tableau of a
   polynomial-time decider (`Cslib.Circuits.Boolean.Tableau.ValueGame`) evaluates wire claims
   where only `(wire, value, outcome)` vary across calls. We construct a
   generic deterministic pushdown query machine compiler into deterministic native `Turing.AuxPDA`
   (`Turing.AuxPDA.IsDeterministic`) using `passTM` and 3-bit flag dispatch, and evaluate the
   tableau game tree deterministically by depth-first search, serializing each parent's wire index
   LSB-first on the stack and reconstructing it MSB-first on pop via `2 * acc + b` in `O(log n)`
   work space.

## Main definitions

* `Turing.AuxPDA.IsDeterministic`: right-unique transition relation on `Turing.AuxPDA`.
* `Turing.AuxPDA.RecognizesInSpace`, `Turing.AuxPDA.DecidesInSpace`: space-only `AuxPDA`
  recognition and halting decision (stack uncharged, unbounded time).
* `Cslib.Complexity.AuxPDASpace`, `Cslib.Complexity.DetAuxPDASpace`: unbounded-time space-bounded
  nondeterministic and deterministic auxiliary pushdown complexity classes.

## Main results

* `Cslib.Complexity.DetAuxPDASpace_subset_AuxPDASpace`: deterministic `AuxPDA` space lies in
  nondeterministic `AuxPDA` space.
* `Cslib.Complexity.LogCFL_subset_AuxPDASpace_log`: polynomial-clock `LogCFL` lies in
  unbounded-time `AuxPDASpace(log₂ n)`.
* `Cslib.Complexity.mem_AL_of_auxPDA_recognizesInSpace`: every logspace `AuxPDA` recognizer
  (halting not required) lies in `AL`.
* `Cslib.Complexity.AuxPDASpace_log_subset_P`: **`AuxPDASpace(log₂ n) ⊆ P`**.
* `Cslib.Complexity.P_subset_DetAuxPDASpace_log`: **`P ⊆ DetAuxPDASpace(log₂ n)`**.
* `Cslib.Complexity.DetAuxPDASpace_log_eq_P`: **`DetAuxPDASpace(log₂ n) = P`** [Cook1971].
* `Cslib.Complexity.AuxPDASpace_log_eq_P`: **`AuxPDASpace(log₂ n) = P`** [Cook1971].
* `Cslib.Complexity.DetAuxPDASpace_log_eq_AuxPDASpace_log`:
  **`DetAuxPDASpace(log₂ n) = AuxPDASpace(log₂ n)`** [Cook1971].

## References

* [S. A. Cook, *Characterizations of Pushdown Machines in Terms of Time-Bounded Computers*,
  JACM 18(1), 1971][Cook1971]
* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
* [I. H. Sudborough, *On the tape complexity of deterministic context-free languages*]
  [Sudborough1978]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

/-! ### 1. Determinism and space-only predicates on `Turing.AuxPDA` -/

namespace Turing.AuxPDA

variable {k : ℕ} {Symbol StackSym State : Type*}

/-- An `AuxPDA` is deterministic when every local view `(q, input, work, top)` determines at most
one permitted action. -/
@[expose] def IsDeterministic (M : AuxPDA k Symbol StackSym State) : Prop :=
  ∀ q inp work top act₁ act₂,
    M.Tr q inp work top act₁ → M.Tr q inp work top act₂ → act₁ = act₂

/-- `M` recognizes `A` within work space `s` relative to `enc` (stack uncharged, no time or
halting bound on non-accepting branches). -/
@[expose] def RecognizesInSpace {α : Type*} (M : AuxPDA k Bool StackSym State)
    (enc : α ↪ List Bool) (A : Set α) (s : α → ℕ) : Prop :=
  ∀ a, M.RunsInSpace (enc a) (s a) ∧ (a ∈ A ↔ M.Accepts (enc a))

/-- `M` decides `A` within work space `s` relative to `enc` (stack uncharged): every prefix stays
within work space `s`, every branch halts in some finite time, and `M` accepts precisely `A`. -/
@[expose] def DecidesInSpace {α : Type*} (M : AuxPDA k Bool StackSym State)
    (enc : α ↪ List Bool) (A : Set α) (s : α → ℕ) : Prop :=
  M.RecognizesInSpace enc A s ∧ ∀ a, ∃ t, M.RunsInTime (enc a) t

private theorem IsDeterministic.step_unique {input : List Symbol}
    {M : AuxPDA k Symbol StackSym State} (hdet : M.IsDeterministic)
    {c c₁ c₂ : Cfg k Symbol StackSym State input}
    (h₁ : M.Step c c₁) (h₂ : M.Step c c₂) : c₁ = c₂ := by
  cases hs : c.tapes.state with
  | none =>
    exact ((step_of_halt hs).mp h₁).trans ((step_of_halt hs).mp h₂).symm
  | some q =>
    simp only [Step, hs] at h₁ h₂
    obtain ⟨act₁, htr₁, ha₁⟩ := h₁
    obtain ⟨act₂, htr₂, ha₂⟩ := h₂
    have heq := hdet q _ _ _ act₁ act₂ htr₁ htr₂
    subst heq
    exact Option.some.inj (ha₁.symm.trans ha₂)

private theorem IsDeterministic.compPath_eq_of_le {input : List Symbol}
    {M : AuxPDA k Symbol StackSym State} (hdet : M.IsDeterministic)
    (p q : M.ComputationPath input) (i : ℕ)
    (hp : i < p.length + 1) (hq : i < q.length + 1) :
    p.toRunPath ⟨i, hp⟩ = q.toRunPath ⟨i, hq⟩ := by
  induction i with
  | zero => exact p.head_eq.trans q.head_eq.symm
  | succ i ih =>
    have hsp := p.toRunPath.step ⟨i, by omega⟩
    have hsq := q.toRunPath.step ⟨i, by omega⟩
    have hprev := ih (by omega) (by omega)
    exact hdet.step_unique (hprev ▸ hsp) hsq

/-- For a deterministic `AuxPDA`, a single halting computation path `q` completely determines
work-tape space, halting time, and acceptance across all computation paths. -/
private theorem IsDeterministic.bounds_of_haltingPath {input : List Bool}
    {M : AuxPDA k Bool StackSym State} (hdet : M.IsDeterministic)
    (q : M.ComputationPath input) (hq : q.last.Halted) :
    M.RunsInSpace input q.space ∧ M.RunsInTime input q.time ∧
      (M.Accepts input ↔ q.last.tapes.output = [true]) := by
  have hmem (p : M.ComputationPath input) (i : Fin (p.length + 1)) :
      p.toRunPath i ∈ q.toRunPath := by
    by_cases hle : i.val < q.length + 1
    · rw [hdet.compPath_eq_of_le p q i.val i.isLt hle]
      exact ⟨⟨i.val, hle⟩, rfl⟩
    · have hqlt : q.length < p.length + 1 := by omega
      have hqlast : p.toRunPath ⟨q.length, hqlt⟩ = q.last :=
        hdet.compPath_eq_of_le p q q.length hqlt (Nat.lt_succ_self _)
      have hdrop : (p.toRunPath.take i).last = p.toRunPath ⟨q.length, hqlt⟩ :=
        RunPath.last_eq_of_halted (p.toRunPath.take i)
          ⟨q.length, by simp only [RelSeries.take]; omega⟩
          (by simpa only [RelSeries.take, hqlast] using hq)
      simp only [RelSeries.last_take] at hdrop
      rw [hdrop, hqlast]
      exact q.toRunPath.last_mem
  have hspace : M.RunsInSpace input q.space := fun p => by
    change ∑ j : Fin k, (RunPath.visitedByTapeHead p.toRunPath j).card ≤
      ∑ j : Fin k, (RunPath.visitedByTapeHead q.toRunPath j).card
    refine Finset.sum_le_sum fun j _ => Finset.card_le_card fun z hz => ?_
    obtain ⟨c, hc, rfl⟩ := (RunPath.mem_visitedByTapeHead p.toRunPath).mp hz
    obtain ⟨i, rfl⟩ := hc
    exact (RunPath.mem_visitedByTapeHead q.toRunPath).mpr ⟨_, hmem p i, rfl⟩
  have htime : M.RunsInTime input q.time := fun p hp => by
    have hqlt : q.length < p.length + 1 := by
      simp only [ComputationPath.time, RunPath.time] at hp; omega
    have hqlast : p.toRunPath ⟨q.length, hqlt⟩ = q.last :=
      hdet.compPath_eq_of_le p q q.length hqlt (Nat.lt_succ_self _)
    have hlast := RunPath.last_eq_of_halted p.toRunPath ⟨q.length, hqlt⟩ (hqlast ▸ hq)
    rw [hlast, hqlast]
    exact hq
  have hacc : M.Accepts input ↔ q.last.tapes.output = [true] := by
    constructor
    · rintro ⟨p, hphalt, hpout⟩
      by_cases hle : p.length ≤ q.length
      · have hplast : q.toRunPath ⟨p.length, by omega⟩ = p.last :=
          (hdet.compPath_eq_of_le p q p.length (Nat.lt_succ_self _) (by omega)).symm
        have hqeq := RunPath.last_eq_of_halted q.toRunPath ⟨p.length, by omega⟩ (hplast ▸ hphalt)
        rw [hqeq, hplast]
        exact hpout
      · have hqlast : p.toRunPath ⟨q.length, by omega⟩ = q.last :=
          hdet.compPath_eq_of_le p q q.length (by omega) (Nat.lt_succ_self _)
        have hpeq := RunPath.last_eq_of_halted p.toRunPath ⟨q.length, by omega⟩ (hqlast ▸ hq)
        rw [hpeq, hqlast] at hpout
        exact hpout
    · intro hout
      exact ⟨q, hq, hout⟩
  exact ⟨hspace, htime, hacc⟩

end Turing.AuxPDA

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
  _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
  Cslib.Circuits.Boolean.Tableau.ValueGame

variable {α : Type} {enc : α ↪ List Bool}

/-! ### 2. `AuxPDASpace` and `DetAuxPDASpace` -/

/-- **Nondeterministic space-bounded auxiliary pushdown complexity** [Cook1971]: languages decided
by a finite-state, finite-stack-alphabet binary `AuxPDA` within work space `O(s n)` (stack
uncharged, unbounded halting time). -/
@[expose] def AuxPDASpace (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (StackSym State : Type) (_ : Finite StackSym) (_ : Finite State)
    (M : AuxPDA k Bool StackSym State) (c₁ c₂ : ℕ),
    M.DecidesInSpace enc A fun a => c₁ * s (enc a).length + c₂}

/-- **Deterministic space-bounded auxiliary pushdown complexity** [Cook1971]: languages decided by
a deterministic finite-state, finite-stack-alphabet binary `AuxPDA` within work space `O(s n)`
(stack uncharged, unbounded halting time). -/
@[expose] def DetAuxPDASpace (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (StackSym State : Type) (_ : Finite StackSym) (_ : Finite State)
    (M : AuxPDA k Bool StackSym State) (c₁ c₂ : ℕ),
    M.IsDeterministic ∧ M.DecidesInSpace enc A fun a => c₁ * s (enc a).length + c₂}

/-- Deterministic `AuxPDA` space is contained in nondeterministic `AuxPDA` space. -/
theorem DetAuxPDASpace_subset_AuxPDASpace (s : ℕ → ℕ) :
    DetAuxPDASpace enc s ⊆ AuxPDASpace enc s := by
  rintro A ⟨k, StackSym, State, hst, hfin, M, c₁, c₂, -, hdec⟩
  exact ⟨k, StackSym, State, hst, hfin, M, c₁, c₂, hdec⟩

/-- Polynomial-clock `LogCFL` lies inside unbounded-time `AuxPDASpace(log₂ n)`. -/
theorem LogCFL_subset_AuxPDASpace_log : LogCFL enc ⊆ AuxPDASpace enc Nat.log2 := by
  rintro A ⟨k, StackSym, State, hst, hfin, M, c, t, -, hdec⟩
  refine ⟨k, StackSym, State, hst, hfin, M, c, c,
    fun a => ⟨(hdec a).1.mono (by dsimp only; rw [Nat.mul_add, Nat.mul_one]), (hdec a).2.2⟩,
    fun a => ⟨t a, (hdec a).2.1⟩⟩

/-! ### 3. Upper bound: `AuxPDASpace(O(log n)) ⊆ AL ⊆ P` via finite realizability closure -/

section UpperBound

/-- `r`-round monotone closure of `RealTree` on a finite vertex type `V`. -/
private def RealizableInRounds {V : Type*} (stay : V → V → Prop)
    (pp : V → V → V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v ∨ stay u v
  | r + 1, u, v =>
      RealizableInRounds stay pp r u v ∨
      (∃ u' v', pp u u' v' v ∧ RealizableInRounds stay pp r u' v') ∨
      (∃ m, RealizableInRounds stay pp r u m ∧ RealizableInRounds stay pp r m v)

private theorem realizableInRounds_mono {V : Type*} {stay : V → V → Prop}
    {pp : V → V → V → V → Prop} {r : ℕ} {u v : V}
    (h : RealizableInRounds stay pp r u v) : RealizableInRounds stay pp (r + 1) u v :=
  Or.inl h

private theorem realizableInRounds_zero_le {V : Type*} {stay : V → V → Prop}
    {pp : V → V → V → V → Prop} {u v : V} (m : ℕ)
    (h0 : RealizableInRounds stay pp 0 u v) : RealizableInRounds stay pp m u v := by
  induction m with
  | zero => exact h0
  | succ m ih => exact realizableInRounds_mono ih

private theorem realizableInRounds_to_realTree {V : Type*} {stay : V → V → Prop}
    {pp : V → V → V → V → Prop} {r : ℕ} {u v : V}
    (h : RealizableInRounds stay pp r u v) : Nonempty (RealTree stay pp u v) := by
  induction r generalizing u v with
  | zero =>
    rcases h with rfl | hstay
    · exact ⟨.refl u⟩
    · exact ⟨.stay hstay⟩
  | succ r ih =>
    rcases h with h | ⟨u', v', hpp, hsub⟩ | ⟨m, h₁, h₂⟩
    · exact ih h
    · obtain ⟨T⟩ := ih hsub
      exact ⟨.pushPop hpp T⟩
    · obtain ⟨T₁⟩ := ih h₁
      obtain ⟨T₂⟩ := ih h₂
      exact ⟨.trans T₁ T₂⟩

/-- **Finite fixed-point theorem for realizability trees**: over any finite vertex type `V`, a
pair `(u, v)` has a `RealTree` (of arbitrary size) iff it appears within `|V|²` monotone rounds. -/
private theorem nonempty_realTree_iff_realizableInRounds {V : Type*} [Fintype V]
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {u v : V} :
    Nonempty (RealTree stay pp u v) ↔
      RealizableInRounds stay pp (Fintype.card V * Fintype.card V) u v := by
  classical
  refine ⟨fun ⟨T⟩ => ?_, realizableInRounds_to_realTree⟩
  let P (r : ℕ) : Finset (V × V) :=
    Finset.univ.filter fun p => RealizableInRounds stay pp r p.1 p.2
  have hsub (r : ℕ) : P r ⊆ P (r + 1) := fun p hp => by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact realizableInRounds_mono hp
  have hfix_step (r : ℕ) (heq : P r = P (r + 1)) :
      ∀ a b, RealizableInRounds stay pp (r + 1) a b ↔ RealizableInRounds stay pp r a b := by
    intro a b
    have hmem : (a, b) ∈ P (r + 1) ↔ (a, b) ∈ P r := by rw [heq]
    simpa only [P, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  have hfix_propagate (r : ℕ) (heq : P r = P (r + 1)) : P (r + 1) = P (r + 2) := by
    ext ⟨a, b⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact realizableInRounds_mono
    · intro h
      have hs := hfix_step r heq
      rcases h with h | ⟨u', v', hpp, hsub'⟩ | ⟨m, h₁, h₂⟩
      · exact h
      · exact Or.inr (Or.inl ⟨u', v', hpp, (hs u' v').1 hsub'⟩)
      · exact Or.inr (Or.inr ⟨m, (hs a m).1 h₁, (hs m b).1 h₂⟩)
  have hclosed : P (Fintype.card V * Fintype.card V) =
      P (Fintype.card V * Fintype.card V + 1) := by
    by_contra hne
    have hstrict : ∀ j ≤ Fintype.card V * Fintype.card V, (P j).card < (P (j + 1)).card := by
      intro j hj
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨hsub j, fun heq => hne ?_⟩
      have hprop : ∀ m, P (j + m) = P (j + m + 1) := by
        intro m
        induction m with
        | zero => simpa using heq
        | succ m ihm => exact hfix_propagate (j + m) ihm
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
      simpa only [hm] using hprop m
    have hcard_ge : ∀ j ≤ Fintype.card V * Fintype.card V + 1, j ≤ (P j).card := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hstrict j (by omega)
        omega
    have hbig := hcard_ge (Fintype.card V * Fintype.card V + 1) le_rfl
    have hle : (P (Fintype.card V * Fintype.card V + 1)).card ≤
        Fintype.card V * Fintype.card V := by
      calc (P (Fintype.card V * Fintype.card V + 1)).card
          ≤ Fintype.card (V × V) := Finset.card_le_univ _
        _ = Fintype.card V * Fintype.card V := Fintype.card_prod V V
    omega
  have hstep := hfix_step (Fintype.card V * Fintype.card V) hclosed
  have hbase : ∀ a b, (a = b ∨ stay a b) →
      RealizableInRounds stay pp (Fintype.card V * Fintype.card V) a b :=
    fun _ _ hab => realizableInRounds_zero_le _ hab
  have htree : ∀ {a b}, RealTree stay pp a b →
      RealizableInRounds stay pp (Fintype.card V * Fintype.card V) a b := by
    intro a b T'
    induction T' with
    | refl a => exact hbase a a (Or.inl rfl)
    | stay hs => exact hbase _ _ (Or.inr hs)
    | pushPop hpp _ ih => exact (hstep _ _).1 (Or.inr (Or.inl ⟨_, _, hpp, ih⟩))
    | trans _ _ ihl ihr => exact (hstep _ _).1 (Or.inr (Or.inr ⟨_, ihl, ihr⟩))
  exact htree T

/-- Phases of the alternating logspace realizability game for an `AuxPDA`. -/
private inductive CookGamePhase where
  | guessAcc
  | dispatch
  | guessU'
  | guessV'
  | checkPP
  | guessM
  | splitTrans
  | done (ans : Bool)
  deriving DecidableEq

private instance : Fintype CookGamePhase where
  elems := {.guessAcc, .dispatch, .guessU', .guessV', .checkPP, .guessM, .splitTrans,
    .done false, .done true}
  complete x := by cases x with | done b => cases b <;> simp | _ => simp

/-- Abstract state of the alternating logspace realizability game (`O(log n)` bits). -/
private structure CookGameState where
  n : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  acc1 : ℕ
  acc2 : ℕ
  bitsLeft : ℕ
  phase : CookGamePhase
  savedBit : Bool

noncomputable section

private enc_structure encCookGameState : CookGameState where
  n : encNat, r : encNat, u : encNat, v : encNat, acc1 : encNat, acc2 : encNat,
  bitsLeft : encNat, phase : (encFinite CookGamePhase), savedBit : encBool

end

private def foldBits (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: bs => foldBits (2 * acc + b.toNat) bs

private theorem foldBits_append (acc : ℕ) (bs₁ bs₂ : List Bool) :
    foldBits acc (bs₁ ++ bs₂) = foldBits (foldBits acc bs₁) bs₂ := by
  induction bs₁ generalizing acc with
  | nil => rfl
  | cons b bs₁ ih => exact ih _

private theorem exists_foldBits_eq (k : ℕ) :
    ∀ x < 2 ^ k, ∃ bs : List Bool, bs.length = k ∧ foldBits 0 bs = x := by
  induction k with
  | zero =>
    intro x hx
    exact ⟨[], rfl, by simp only [pow_zero] at hx; simp only [foldBits]; omega⟩
  | succ k ih =>
    intro x hx
    have hdiv : x / 2 < 2 ^ k := by rw [pow_succ'] at hx; omega
    obtain ⟨bs, hlen, hval⟩ := ih (x / 2) hdiv
    refine ⟨bs ++ [decide (x % 2 = 1)], by simp [hlen], ?_⟩
    rw [foldBits_append, hval]
    simp only [foldBits]
    have hmod : (decide (x % 2 = 1)).toNat = x % 2 := by
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hmod]
    omega

section CookGame

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]
  (M : AuxPDA k Bool StackSym State) (c : ℕ)

private noncomputable abbrev cookS (n : ℕ) : ℕ :=
  surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n (c * (Nat.log2 n + 1))

private noncomputable def cookQuery (st : CookGameState) : ℕ :=
  let s := c * (Nat.log2 st.n + 1)
  match st.phase with
  | .dispatch => surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State) st.n s st.u
  | .checkPP =>
      surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State) st.n s st.acc2
  | _ => 0

private def cookHalted (st : CookGameState) : Bool :=
  match st.phase with
  | .done _ => true
  | _ => false

private def cookAccept (st : CookGameState) : Bool :=
  match st.phase with
  | .done true => true
  | _ => false

private def cookUniversal (st : CookGameState) : Bool :=
  match st.phase with
  | .splitTrans => true
  | _ => false

private noncomputable def cookNext
    (p : CookGameState × Option Bool × Bool) : CookGameState :=
  let st := p.1
  let bIn := p.2.1.getD false
  let ch := p.2.2
  let s := c * (Nat.log2 st.n + 1)
  let S := cookS (k := k) (StackSym := StackSym) (State := State) c st.n
  let B := Nat.size S
  let M' := M.withEmptyStackHalt
  match st.phase with
  | .guessAcc =>
    if st.bitsLeft = 0 then
      if st.acc1 < S ∧
          acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
            st.n s st.acc1 then
        { st with
          r := S * S
          u := startSurfID M' st.n s
          v := st.acc1
          acc1 := 0
          acc2 := 0
          bitsLeft := 0
          phase := .dispatch
          savedBit := false }
      else
        { st with phase := .done false }
    else
      { st with acc1 := 2 * st.acc1 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
  | .dispatch =>
    if st.u = st.v ∨ staySurfBool M' st.n s st.u st.v bIn then
      { st with phase := .done true }
    else if st.r = 0 then
      { st with phase := .done false }
    else if !ch then
      { st with
        r := st.r - 1
        acc1 := 0
        acc2 := 0
        bitsLeft := B
        phase := .guessU'
        savedBit := bIn }
    else
      { st with
        r := st.r - 1
        acc1 := 0
        acc2 := 0
        bitsLeft := B
        phase := .guessM
        savedBit := false }
  | .guessU' =>
    if st.bitsLeft = 0 then
      { st with acc2 := 0, bitsLeft := B, phase := .guessV' }
    else
      { st with acc1 := 2 * st.acc1 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
  | .guessV' =>
    if st.bitsLeft = 0 then
      { st with phase := .checkPP }
    else
      { st with acc2 := 2 * st.acc2 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
  | .checkPP =>
    if st.acc1 < S ∧ st.acc2 < S ∧
        pushPopSurfBool M' st.n s st.u st.acc1 st.acc2 st.v st.savedBit bIn then
      { st with
        u := st.acc1
        v := st.acc2
        acc1 := 0
        acc2 := 0
        bitsLeft := 0
        phase := .dispatch
        savedBit := false }
    else
      { st with phase := .done false }
  | .guessM =>
    if st.bitsLeft = 0 then
      if st.acc1 < S then
        { st with phase := .splitTrans }
      else
        { st with phase := .done false }
    else
      { st with acc1 := 2 * st.acc1 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
  | .splitTrans =>
    if !ch then
      { st with
        v := st.acc1
        acc1 := 0
        acc2 := 0
        bitsLeft := 0
        phase := .dispatch
        savedBit := false }
    else
      { st with
        u := st.acc1
        acc1 := 0
        acc2 := 0
        bitsLeft := 0
        phase := .dispatch
        savedBit := false }
  | .done ans => { st with phase := .done ans }

private noncomputable def cookStart (n : ℕ) : CookGameState where
  n := n
  r := 0
  u := 0
  v := 0
  acc1 := 0
  acc2 := 0
  bitsLeft := Nat.size (cookS (k := k) (StackSym := StackSym) (State := State) c n)
  phase := .guessAcc
  savedBit := false

private noncomputable def cookMachine : AlternatingQueryMachine CookGameState where
  init := cookStart (k := k) (StackSym := StackSym) (State := State) c 0
  query := cookQuery (k := k) (StackSym := StackSym) (State := State) c
  next := cookNext M c
  halted := cookHalted
  accept := cookAccept
  universal := cookUniversal

private theorem cookMachine_halted (st : CookGameState) :
    (cookMachine M c).halted st = cookHalted st := rfl

private theorem cookMachine_accept (st : CookGameState) :
    (cookMachine M c).accept st = cookAccept st := rfl

private theorem cookMachine_universal (st : CookGameState) :
    (cookMachine M c).universal st = cookUniversal st := rfl

private theorem cookMachine_query (st : CookGameState) :
    (cookMachine M c).query st =
      cookQuery (k := k) (StackSym := StackSym) (State := State) c st := rfl

private theorem cookMachine_next (p : CookGameState × Option Bool × Bool) :
    (cookMachine M c).next p = cookNext M c p := rfl

private noncomputable def cookRank (st : CookGameState) : ℕ :=
  let S := cookS (k := k) (StackSym := StackSym) (State := State) c st.n
  let B := Nat.size S
  let C := 2 * B + 5
  match st.phase with
  | .done _ => 0
  | .dispatch => st.r * C + 1
  | .checkPP => st.r * C + 2
  | .splitTrans => st.r * C + 2
  | .guessV' => st.r * C + 3 + st.bitsLeft
  | .guessM => st.r * C + 3 + st.bitsLeft
  | .guessU' => st.r * C + B + 4 + st.bitsLeft
  | .guessAcc => (S * S) * C + 2 + st.bitsLeft

/-- Invariant bounding every reachable state of `cookMachine` on inputs of length `n`. -/
private def CookInv (n : ℕ) (st : CookGameState) : Prop :=
  let S := cookS (k := k) (StackSym := StackSym) (State := State) c n
  let B := Nat.size S
  st.n = n ∧ st.r ≤ S * S ∧ st.u < S ∧ st.v < S ∧
    st.bitsLeft ≤ B ∧
    st.acc1 < 2 ^ B ∧
    st.acc2 < 2 ^ B ∧
    ((st.phase = .guessAcc ∨ st.phase = .guessU' ∨ st.phase = .guessM) →
      st.acc1 < 2 ^ (B - st.bitsLeft)) ∧
    (st.phase = .guessV' → st.acc2 < 2 ^ (B - st.bitsLeft)) ∧
    (st.phase = .splitTrans → st.acc1 < S)

private theorem cookInv_start (n : ℕ) :
    CookInv (k := k) (StackSym := StackSym) (State := State) c n
      (cookStart (k := k) (StackSym := StackSym) (State := State) c n) := by
  have hS : 0 < cookS (k := k) (StackSym := StackSym) (State := State) c n := surfBound_pos ..
  dsimp only [CookInv, cookStart]
  refine ⟨rfl, Nat.zero_le _, hS, hS, le_rfl, Nat.two_pow_pos _, Nat.two_pow_pos _,
    (fun _ => by simp only [Nat.sub_self, pow_zero, Nat.one_pos]),
    (fun h => by cases h), (fun h => by cases h)⟩

private theorem cookInv_mk_done {n : ℕ} {st : CookGameState}
    (hinv : CookInv (k := k) (StackSym := StackSym) (State := State) c n st) (ans : Bool) :
    CookInv (k := k) (StackSym := StackSym) (State := State) c n { st with phase := .done ans } ∧
    (cookHalted st = false →
      cookRank (k := k) (StackSym := StackSym) (State := State) c { st with phase := .done ans } <
        cookRank (k := k) (StackSym := StackSym) (State := State) c st) := by
  obtain ⟨hn, hr, hu, hv, hbl, ha1B, ha2B, -, -, -⟩ := hinv
  refine ⟨⟨hn, hr, hu, hv, hbl, ha1B, ha2B,
    (fun h => by rcases h with h | h | h <;> cases h),
    (fun h => by cases h), (fun h => by cases h)⟩, fun hlive => ?_⟩
  cases hp : st.phase <;> simp [cookHalted, cookRank, hp] at hlive ⊢

private theorem cookInv_mk_dispatch {n r' u' v' : ℕ}
    (hr' : r' ≤ cookS (k := k) (StackSym := StackSym) (State := State) c n *
      cookS (k := k) (StackSym := StackSym) (State := State) c n)
    (hu' : u' < cookS (k := k) (StackSym := StackSym) (State := State) c n)
    (hv' : v' < cookS (k := k) (StackSym := StackSym) (State := State) c n) :
    CookInv (k := k) (StackSym := StackSym) (State := State) c n
      { n, r := r', u := u', v := v', acc1 := 0, acc2 := 0, bitsLeft := 0,
        phase := .dispatch, savedBit := false } :=
  ⟨rfl, hr', hu', hv', Nat.zero_le _, Nat.two_pow_pos _, Nat.two_pow_pos _,
    (fun h => by rcases h with h | h | h <;> cases h),
    (fun h => by cases h), (fun h => by cases h)⟩

private theorem cookStep_shift_bound {B a bl : ℕ} (ch : Bool) (hbl_pos : 0 < bl) (hbl_le : bl ≤ B)
    (ha : a < 2 ^ (B - bl)) : 2 * a + ch.toNat < 2 ^ (B - (bl - 1)) := by
  have hpow : 2 ^ (B - (bl - 1)) = 2 * 2 ^ (B - bl) := by
    conv_lhs => rw [show B - (bl - 1) = (B - bl) + 1 by omega, pow_succ']
  have hch : ch.toNat ≤ 1 := by cases ch <;> decide
  omega

private theorem cookStep_preserves_dispatch {w : List Bool} {st : CookGameState}
    (hinv : CookInv (k := k) (StackSym := StackSym) (State := State) c w.length st)
    (hp : st.phase = .dispatch) (ch : Bool) :
    CookInv (k := k) (StackSym := StackSym) (State := State) c w.length
      ((cookMachine M c).step w st ch) ∧
    (cookHalted st = false →
      cookRank (k := k) (StackSym := StackSym) (State := State) c ((cookMachine M c).step w st ch) <
        cookRank (k := k) (StackSym := StackSym) (State := State) c st) := by
  have hlive : cookHalted st = false := by simp [cookHalted, hp]
  have hstep : (cookMachine M c).step w st ch =
      cookNext M c (st, w[cookQuery (k := k) (StackSym := StackSym) (State := State) c st]?,
        ch) := by
    simp only [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
      cookMachine, hlive, Bool.false_eq_true, ↓reduceIte]
  rw [hstep]
  dsimp only [cookNext]
  rw [hp, hinv.1]
  dsimp only
  by_cases hstay : st.u = st.v ∨
      staySurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1)) st.u st.v
        (w[cookQuery (k := k) (StackSym := StackSym) (State := State) c st]?.getD false) = true
  · simp only [hstay, ↓reduceIte]
    simpa [hinv.1] using cookInv_mk_done c hinv true
  · simp only [hstay, ↓reduceIte]
    by_cases hr0 : st.r = 0
    · simp only [hr0, ↓reduceIte]
      simpa [hinv.1, hr0] using cookInv_mk_done c hinv false
    · simp only [hr0, ↓reduceIte]
      have hinv' := hinv
      obtain ⟨hn, hr, hu, hv, -, -, -, -, -, -⟩ := hinv'
      set B := Nat.size (cookS (k := k) (StackSym := StackSym) (State := State) c w.length)
      have hrank_step : ∀ (ph : CookGamePhase) (sb : Bool),
          (ph = .guessU' ∨ ph = .guessM) →
          CookInv (k := k) (StackSym := StackSym) (State := State) c w.length
            { n := w.length, r := st.r - 1, u := st.u, v := st.v, acc1 := 0, acc2 := 0,
              bitsLeft := B, phase := ph, savedBit := sb } ∧
          (cookHalted st = false →
            cookRank (k := k) (StackSym := StackSym) (State := State) c
              { n := w.length, r := st.r - 1, u := st.u, v := st.v, acc1 := 0, acc2 := 0,
                bitsLeft := B, phase := ph, savedBit := sb } <
            cookRank (k := k) (StackSym := StackSym) (State := State) c st) := by
        intro ph sb hph
        refine ⟨⟨rfl, (Nat.sub_le _ _).trans hr, hu, hv, le_rfl, Nat.two_pow_pos _,
          Nat.two_pow_pos _, (fun _ => by simp),
          (fun h => by rcases hph with rfl | rfl <;> cases h),
          (fun h => by rcases hph with rfl | rfl <;> cases h)⟩, fun _ => ?_⟩
        have hr_eq : st.r = (st.r - 1) + 1 := by omega
        have hmul : ((st.r - 1) + 1) * (2 * B + 5) = (st.r - 1) * (2 * B + 5) + (2 * B + 5) := by
          ring
        rcases hph with rfl | rfl
        · simp only [cookRank, hp, hn]
          conv_rhs => rw [hr_eq]
          dsimp only [B] at hmul ⊢
          omega
        · simp only [cookRank, hp, hn]
          conv_rhs => rw [hr_eq]
          dsimp only [B] at hmul ⊢
          omega
      cases ch
      · simp only [Bool.not_false, ↓reduceIte]
        exact hrank_step .guessU' _ (Or.inl rfl)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hrank_step .guessM false (Or.inr rfl)

private theorem cookStep_preserves_guess {w : List Bool} {st : CookGameState}
    (hinv : CookInv (k := k) (StackSym := StackSym) (State := State) c w.length st)
    (hp : st.phase = .guessAcc ∨ st.phase = .guessU' ∨ st.phase = .guessV' ∨ st.phase = .guessM)
    (ch : Bool) :
    CookInv (k := k) (StackSym := StackSym) (State := State) c w.length
      ((cookMachine M c).step w st ch) ∧
    (cookHalted st = false →
      cookRank (k := k) (StackSym := StackSym) (State := State) c ((cookMachine M c).step w st ch) <
        cookRank (k := k) (StackSym := StackSym) (State := State) c st) := by
  have hinv' := hinv
  obtain ⟨hn, hr, hu, hv, hbl, ha1B, ha2B, ha1g, ha2g, -⟩ := hinv'
  have hlive : cookHalted st = false := by
    rcases hp with h | h | h | h <;> simp [cookHalted, h]
  have hstep : (cookMachine M c).step w st ch =
      cookNext M c (st, w[cookQuery (k := k) (StackSym := StackSym) (State := State) c st]?,
        ch) := by
    simp only [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
      cookMachine, hlive, Bool.false_eq_true, ↓reduceIte]
  rw [hstep]
  dsimp only [cookNext]
  rcases hp with hp | hp | hp | hp
  · rw [hp, hn]
    dsimp only
    by_cases hbl0 : st.bitsLeft = 0
    · simp only [hbl0, ↓reduceIte]
      by_cases hcond : st.acc1 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length ∧
          acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
            w.length (c * (Nat.log2 w.length + 1)) st.acc1 = true
      · simp only [hcond, and_self, ↓reduceIte]
        refine ⟨cookInv_mk_dispatch c le_rfl (startSurfID_lt _ _ _) hcond.1, fun _ => ?_⟩
        simp only [cookRank, hp, hbl0, hn]
        omega
      · simp only [hcond, ↓reduceIte]
        simpa [hn, hbl0] using cookInv_mk_done c hinv false
    · simp only [hbl0, ↓reduceIte]
      have h1 := cookStep_shift_bound ch (by omega) hbl (ha1g (Or.inl hp))
      refine ⟨⟨rfl, hr, hu, hv, (Nat.sub_le _ _).trans hbl,
        h1.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)), ha2B,
        (fun _ => h1), (fun h => by cases h), (fun h => by cases h)⟩, fun _ => ?_⟩
      simp only [cookRank, hp, hn]
      omega
  · rw [hp, hn]
    dsimp only
    by_cases hbl0 : st.bitsLeft = 0
    · simp only [hbl0, ↓reduceIte]
      refine ⟨⟨rfl, hr, hu, hv, le_rfl, ha1B, Nat.two_pow_pos _,
        (fun h => by rcases h with h | h | h <;> cases h),
        (fun _ => by simp), (fun h => by cases h)⟩, fun _ => ?_⟩
      simp only [cookRank, hp, hbl0, hn]
      omega
    · simp only [hbl0, ↓reduceIte]
      have h1 := cookStep_shift_bound ch (by omega) hbl (ha1g (Or.inr (Or.inl hp)))
      refine ⟨⟨rfl, hr, hu, hv, (Nat.sub_le _ _).trans hbl,
        h1.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)), ha2B,
        (fun _ => h1), (fun h => by cases h), (fun h => by cases h)⟩, fun _ => ?_⟩
      simp only [cookRank, hp, hn]
      omega
  · rw [hp, hn]
    dsimp only
    by_cases hbl0 : st.bitsLeft = 0
    · simp only [hbl0, ↓reduceIte]
      refine ⟨⟨rfl, hr, hu, hv, Nat.zero_le _, ha1B, ha2B,
        (fun h => by rcases h with h | h | h <;> cases h),
        (fun h => by cases h), (fun h => by cases h)⟩, fun _ => ?_⟩
      simp only [cookRank, hp, hbl0, hn]
      omega
    · simp only [hbl0, ↓reduceIte]
      have h2 := cookStep_shift_bound ch (by omega) hbl (ha2g hp)
      refine ⟨⟨rfl, hr, hu, hv, (Nat.sub_le _ _).trans hbl, ha1B,
        h2.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)),
        (fun h => by rcases h with h | h | h <;> cases h),
        (fun _ => h2), (fun h => by cases h)⟩, fun _ => ?_⟩
      simp only [cookRank, hp, hn]
      omega
  · rw [hp, hn]
    dsimp only
    by_cases hbl0 : st.bitsLeft = 0
    · simp only [hbl0, ↓reduceIte]
      by_cases hlt : st.acc1 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length
      · simp only [hlt, ↓reduceIte]
        refine ⟨⟨rfl, hr, hu, hv, Nat.zero_le _, ha1B, ha2B,
          (fun h => by rcases h with h | h | h <;> cases h),
          (fun h => by cases h), (fun _ => hlt)⟩, fun _ => ?_⟩
        simp only [cookRank, hp, hbl0, hn]
        omega
      · simp only [hlt, ↓reduceIte]
        simpa [hn, hbl0] using cookInv_mk_done c hinv false
    · simp only [hbl0, ↓reduceIte]
      have h1 := cookStep_shift_bound ch (by omega) hbl (ha1g (Or.inr (Or.inr hp)))
      refine ⟨⟨rfl, hr, hu, hv, (Nat.sub_le _ _).trans hbl,
        h1.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)), ha2B,
        (fun _ => h1), (fun h => by cases h), (fun h => by cases h)⟩, fun _ => ?_⟩
      simp only [cookRank, hp, hn]
      omega

private theorem cookStep_preserves {w : List Bool} {st : CookGameState}
    (hinv : CookInv (k := k) (StackSym := StackSym) (State := State) c w.length st) (ch : Bool) :
    CookInv (k := k) (StackSym := StackSym) (State := State) c w.length
      ((cookMachine M c).step w st ch) ∧
    (cookHalted st = false →
      cookRank (k := k) (StackSym := StackSym) (State := State) c ((cookMachine M c).step w st ch) <
        cookRank (k := k) (StackSym := StackSym) (State := State) c st) := by
  have hinv' := hinv
  obtain ⟨hn, hr, hu, hv, -, -, -, -, -, hsp⟩ := hinv'
  have hstep_eq (hlive : cookHalted st = false) :
      (cookMachine M c).step w st ch =
        cookNext M c (st, w[cookQuery (k := k) (StackSym := StackSym) (State := State) c st]?,
          ch) := by
    simp only [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
      cookMachine, hlive, Bool.false_eq_true, ↓reduceIte]
  cases hp : st.phase with
  | done ans =>
    have hhh : cookHalted st = true := by simp [cookHalted, hp]
    have hst_eq : (cookMachine M c).step w st ch = st := by
      simp [NondeterministicQueryMachine.step, cookMachine, hhh]
    rw [hst_eq]
    exact ⟨hinv, fun h => by rw [hhh] at h; cases h⟩
  | guessAcc => exact cookStep_preserves_guess M c hinv (Or.inl hp) ch
  | dispatch => exact cookStep_preserves_dispatch M c hinv hp ch
  | guessU' => exact cookStep_preserves_guess M c hinv (Or.inr (Or.inl hp)) ch
  | guessV' => exact cookStep_preserves_guess M c hinv (Or.inr (Or.inr (Or.inl hp))) ch
  | guessM => exact cookStep_preserves_guess M c hinv (Or.inr (Or.inr (Or.inr hp))) ch
  | checkPP =>
    rw [hstep_eq (by simp [cookHalted, hp])]
    dsimp only [cookNext]
    rw [hp, hn]
    dsimp only
    by_cases hcond : st.acc1 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length ∧
        st.acc2 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length ∧
        pushPopSurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1))
          st.u st.acc1 st.acc2 st.v st.savedBit
          (w[cookQuery (k := k) (StackSym := StackSym) (State := State) c st]?.getD false) = true
    · simp only [hcond, and_self, ↓reduceIte]
      refine ⟨cookInv_mk_dispatch c hr hcond.1 hcond.2.1, fun _ => ?_⟩
      simp only [cookRank, hp, hn]
      omega
    · simp only [hcond, ↓reduceIte]
      simpa [hn] using cookInv_mk_done c hinv false
  | splitTrans =>
    rw [hstep_eq (by simp [cookHalted, hp])]
    dsimp only [cookNext]
    rw [hp, hn]
    dsimp only
    have hm := hsp hp
    cases ch
    · simp only [Bool.not_false, ↓reduceIte]
      refine ⟨cookInv_mk_dispatch c hr hu hm, fun _ => ?_⟩
      simp only [cookRank, hp, hn]
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨cookInv_mk_dispatch c hr hm hv, fun _ => ?_⟩
      simp only [cookRank, hp, hn]
      omega

private theorem cookReplay_inv_and_rank {w : List Bool} (choices : List Bool) (st : CookGameState)
    (hinv : CookInv (k := k) (StackSym := StackSym) (State := State) c w.length st) :
    CookInv (k := k) (StackSym := StackSym) (State := State) c w.length
      ((cookMachine M c).replay w choices st) ∧
    (cookRank (k := k) (StackSym := StackSym) (State := State) c st ≤ choices.length →
      cookHalted ((cookMachine M c).replay w choices st) = true) := by
  induction choices generalizing st with
  | nil =>
    refine ⟨hinv, fun h0 => ?_⟩
    cases hp : st.phase <;> simp [cookRank, cookHalted, hp] at h0 ⊢
  | cons ch rest ih =>
    have h1 := cookStep_preserves M c hinv ch
    obtain ⟨hinv', hhalt'⟩ := ih _ h1.1
    refine ⟨hinv', fun hle => ?_⟩
    cases hhh : cookHalted st with
    | true =>
      rw [NondeterministicQueryMachine.replay_of_halted _ _ hhh]
      exact hhh
    | false =>
      have hdec := h1.2 hhh
      exact hhalt' (by simp only [List.length_cons] at hle; omega)

/-- Exact existential bit-guessing equivalence for any phase that shifts `bl` bits into a field. -/
private theorem acceptsFrom_guessLoop {w : List Bool}
    (mk : ℕ → ℕ → CookGameState)
    (hlive : ∀ acc bl, (cookMachine M c).halted (mk acc bl) = false)
    (hex : ∀ acc bl, (cookMachine M c).universal (mk acc bl) = false)
    (hstep : ∀ acc bl (ch : Bool),
      (cookMachine M c).step w (mk acc (bl + 1)) ch = mk (2 * acc + ch.toNat) bl) :
    ∀ bl acc,
      (cookMachine M c).AcceptsFrom w (mk acc bl) ↔
        ∃ bs : List Bool, bs.length = bl ∧
          (cookMachine M c).AcceptsFrom w (mk (foldBits acc bs) 0) := by
  intro bl
  induction bl with
  | zero =>
    intro acc
    exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨bs, hlen, h⟩ => by
      obtain rfl : bs = [] := List.length_eq_zero_iff.mp hlen; exact h⟩
  | succ bl ih =>
    intro acc
    rw [AlternatingQueryMachine.acceptsFrom_iff, hlive, hex]
    simp only [Bool.false_eq_true, ↓reduceIte, hstep]
    constructor
    · rintro ⟨ch, hch⟩
      obtain ⟨bs, hlen, hacc⟩ := (ih _).1 hch
      exact ⟨ch :: bs, by simp [hlen], hacc⟩
    · rintro ⟨bs, hlen, hacc⟩
      cases bs with
      | nil => simp at hlen
      | cons ch rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact ⟨ch, (ih _).2 ⟨rest, hlen, hacc⟩⟩

private theorem acceptsFrom_cookMachine_done {w : List Bool}
    (n r' u' v' a1 a2 bl : ℕ) (ans sb : Bool) :
    (cookMachine M c).AcceptsFrom w ⟨n, r', u', v', a1, a2, bl, .done ans, sb⟩ ↔ ans = true := by
  rw [AlternatingQueryMachine.acceptsFrom_iff]
  cases ans <;> simp [cookMachine_halted, cookMachine_accept, cookHalted, cookAccept]

/-- Sub-automaton specification for the `.guessU' → .guessV' → .checkPP` branch of `cookMachine`. -/
private theorem acceptsFrom_cookMachine_pushPop {w : List Bool} {r : ℕ}
    {P : Fin (cookS (k := k) (StackSym := StackSym) (State := State) c w.length) →
         Fin (cookS (k := k) (StackSym := StackSym) (State := State) c w.length) → Prop}
    (hdisp : ∀ a b, (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, a.val, b.val, 0, 0, 0, .dispatch, false⟩ ↔ P a b)
    (u v : Fin (cookS (k := k) (StackSym := StackSym) (State := State) c w.length)) :
    let S := cookS (k := k) (StackSym := StackSym) (State := State) c w.length
    let M' := M.withEmptyStackHalt
    let s := c * (Nat.log2 w.length + 1)
    let b1 := w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
      w.length s u.val) false
    (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, u.val, v.val, 0, 0, Nat.size S, .guessU', b1⟩ ↔
      ∃ u' v' : Fin S,
        pushPopSurfBool M' w.length s u.val u'.val v'.val v.val b1
          (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
            w.length s v'.val) false) = true ∧ P u' v' := by
  intro S M' s b1
  have hgetD (q : ℕ) : w[q]?.getD false = w.getD q false := (List.getD_eq_getElem?_getD ..).symm
  rw [acceptsFrom_guessLoop M c (w := w)
    (fun acc bl => ⟨w.length, r, u.val, v.val, acc, 0, bl, .guessU', b1⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun acc bl ch => by
      simp [NondeterministicQueryMachine.step, cookMachine_halted, cookMachine_next,
        cookHalted, cookNext])
    (Nat.size S) 0]
  have hgv (a1 : ℕ) :
      (cookMachine M c).AcceptsFrom w ⟨w.length, r, u.val, v.val, a1, 0, 0, .guessU', b1⟩ ↔
        ∃ bs2 : List Bool, bs2.length = Nat.size S ∧
          (cookMachine M c).AcceptsFrom w
            ⟨w.length, r, u.val, v.val, a1, foldBits 0 bs2, 0, .guessV', b1⟩ := by
    rw [AlternatingQueryMachine.acceptsFrom_iff]
    simp only [cookMachine_halted, cookMachine_universal, cookHalted, cookUniversal,
      Bool.false_eq_true, ↓reduceIte, NondeterministicQueryMachine.step, cookMachine_next,
      cookNext, exists_const]
    exact acceptsFrom_guessLoop M c (w := w)
      (fun acc bl => ⟨w.length, r, u.val, v.val, a1, acc, bl, .guessV', b1⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun acc bl ch => by
        simp [NondeterministicQueryMachine.step, cookMachine_halted, cookMachine_next,
          cookHalted, cookNext])
      (Nat.size S) 0
  have hchk (a1 a2 : ℕ) :
      (cookMachine M c).AcceptsFrom w ⟨w.length, r, u.val, v.val, a1, a2, 0, .guessV', b1⟩ ↔
        ∃ (h1 : a1 < S) (h2 : a2 < S),
          pushPopSurfBool M' w.length s u.val a1 a2 v.val b1
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length s a2) false) = true ∧ P ⟨a1, h1⟩ ⟨a2, h2⟩ := by
    rw [AlternatingQueryMachine.acceptsFrom_iff]
    simp only [cookMachine_halted, cookMachine_universal, cookHalted, cookUniversal,
      Bool.false_eq_true, ↓reduceIte, NondeterministicQueryMachine.step, cookMachine_next,
      cookNext, exists_const]
    rw [AlternatingQueryMachine.acceptsFrom_iff]
    simp only [cookMachine_halted, cookMachine_universal, cookHalted, cookUniversal,
      Bool.false_eq_true, ↓reduceIte, NondeterministicQueryMachine.step,
      NondeterministicQueryMachine.read, cookMachine_query, cookMachine_next, cookQuery,
      cookNext, hgetD, exists_const]
    by_cases hc : a1 < S ∧ a2 < S ∧
        pushPopSurfBool M' w.length s u.val a1 a2 v.val b1
          (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
            w.length s a2) false) = true
    · have hc' : a1 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length ∧
          a2 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length ∧
          pushPopSurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1))
            u.val a1 a2 v.val b1
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length (c * (Nat.log2 w.length + 1)) a2) false) = true := hc
      simp only [hc', and_self, ↓reduceIte]
      rw [hdisp ⟨a1, hc.1⟩ ⟨a2, hc.2.1⟩]
      exact ⟨fun h => ⟨hc.1, hc.2.1, hc.2.2, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    · have hc' : ¬(a1 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length ∧
          a2 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length ∧
          pushPopSurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1))
            u.val a1 a2 v.val b1
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length (c * (Nat.log2 w.length + 1)) a2) false) = true) := hc
      simp only [hc', ↓reduceIte, acceptsFrom_cookMachine_done]
      exact ⟨(fun h => by cases h), fun ⟨h1, h2, hpp', _⟩ => False.elim (hc ⟨h1, h2, hpp'⟩)⟩
  constructor
  · rintro ⟨bs1, -, h1⟩
    obtain ⟨bs2, -, h2⟩ := (hgv _).1 h1
    obtain ⟨hu', hv', hpp', hsub⟩ := (hchk _ _).1 h2
    exact ⟨⟨foldBits 0 bs1, hu'⟩, ⟨foldBits 0 bs2, hv'⟩, hpp', hsub⟩
  · rintro ⟨u', v', hpp', hsub⟩
    obtain ⟨bs1, hl1, hf1⟩ := exists_foldBits_eq (Nat.size S) u'.val
      (lt_trans u'.isLt (Nat.lt_size_self S))
    obtain ⟨bs2, hl2, hf2⟩ := exists_foldBits_eq (Nat.size S) v'.val
      (lt_trans v'.isLt (Nat.lt_size_self S))
    refine ⟨bs1, hl1, (hgv _).2 ⟨bs2, hl2, (hchk _ _).2 ?_⟩⟩
    exact ⟨hf1 ▸ u'.isLt, hf2 ▸ v'.isLt, by simpa only [hf1, hf2] using hpp',
      by simpa only [hf1, hf2] using hsub⟩

/-- Sub-automaton specification for the `.guessM → .splitTrans` branch of `cookMachine`. -/
private theorem acceptsFrom_cookMachine_trans {w : List Bool} {r : ℕ}
    {P : Fin (cookS (k := k) (StackSym := StackSym) (State := State) c w.length) →
         Fin (cookS (k := k) (StackSym := StackSym) (State := State) c w.length) → Prop}
    (hdisp : ∀ a b, (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, a.val, b.val, 0, 0, 0, .dispatch, false⟩ ↔ P a b)
    (u v : Fin (cookS (k := k) (StackSym := StackSym) (State := State) c w.length)) :
    let S := cookS (k := k) (StackSym := StackSym) (State := State) c w.length
    (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, u.val, v.val, 0, 0, Nat.size S, .guessM, false⟩ ↔
      ∃ m : Fin S, P u m ∧ P m v := by
  intro S
  rw [acceptsFrom_guessLoop M c (w := w)
    (fun acc bl => ⟨w.length, r, u.val, v.val, acc, 0, bl, .guessM, false⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun acc bl ch => by
      simp [NondeterministicQueryMachine.step, cookMachine_halted, cookMachine_next,
        cookHalted, cookNext])
    (Nat.size S) 0]
  have hsp (a1 : ℕ) :
      (cookMachine M c).AcceptsFrom w ⟨w.length, r, u.val, v.val, a1, 0, 0, .guessM, false⟩ ↔
        ∃ h1 : a1 < S, P u ⟨a1, h1⟩ ∧ P ⟨a1, h1⟩ v := by
    rw [AlternatingQueryMachine.acceptsFrom_iff]
    simp only [cookMachine_halted, cookMachine_universal, cookHalted, cookUniversal,
      Bool.false_eq_true, ↓reduceIte, NondeterministicQueryMachine.step, cookMachine_next,
      cookNext, exists_const]
    by_cases h1 : a1 < S
    · have h1' : a1 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length := h1
      simp only [h1', ↓reduceIte]
      rw [AlternatingQueryMachine.acceptsFrom_iff]
      simp only [cookMachine_halted, cookMachine_universal, cookHalted, cookUniversal,
        Bool.false_eq_true, ↓reduceIte, NondeterministicQueryMachine.step, cookMachine_next,
        cookNext, Bool.forall_bool, Bool.not_false, Bool.not_true]
      rw [hdisp u ⟨a1, h1⟩, hdisp ⟨a1, h1⟩ v]
      exact ⟨fun h => ⟨h1, h⟩, fun ⟨_, h⟩ => h⟩
    · have h1' : ¬(a1 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length) := h1
      simp only [h1', ↓reduceIte, acceptsFrom_cookMachine_done]
      exact ⟨(fun h => by cases h), fun ⟨h1', _⟩ => False.elim (h1 h1')⟩
  constructor
  · rintro ⟨bs, -, h1⟩
    obtain ⟨hm, hl, hr'⟩ := (hsp _).1 h1
    exact ⟨⟨foldBits 0 bs, hm⟩, hl, hr'⟩
  · rintro ⟨m, hl, hr'⟩
    obtain ⟨bs, hlen, hfb⟩ := exists_foldBits_eq (Nat.size S) m.val
      (lt_trans m.isLt (Nat.lt_size_self S))
    exact ⟨bs, hlen, (hsp _).2 ⟨hfb ▸ m.isLt, by simpa only [hfb] using hl,
      by simpa only [hfb] using hr'⟩⟩

private theorem acceptsFrom_cookMachine_dispatch_iff {w : List Bool} :
    let S := cookS (k := k) (StackSym := StackSym) (State := State) c w.length
    let M' := M.withEmptyStackHalt
    let s := c * (Nat.log2 w.length + 1)
    let stay : Fin S → Fin S → Prop := fun a b =>
      staySurfBool M' w.length s a.val b.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s a.val) false) = true
    let pp : Fin S → Fin S → Fin S → Fin S → Prop := fun a a' b' b =>
      pushPopSurfBool M' w.length s a.val a'.val b'.val b.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s a.val) false)
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s b'.val) false) = true
    ∀ (r : ℕ) (u v : Fin S),
      (cookMachine M c).AcceptsFrom w
        ⟨w.length, r, u.val, v.val, 0, 0, 0, .dispatch, false⟩ ↔
        RealizableInRounds stay pp r u v := by
  intro S M' s stay pp r
  have hgetD (q : ℕ) : w[q]?.getD false = w.getD q false := (List.getD_eq_getElem?_getD ..).symm
  induction r with
  | zero =>
    intro u v
    rw [AlternatingQueryMachine.acceptsFrom_iff]
    simp only [cookMachine_halted, cookMachine_universal, cookHalted, cookUniversal,
      Bool.false_eq_true, ↓reduceIte, NondeterministicQueryMachine.step,
      NondeterministicQueryMachine.read, cookMachine_query, cookMachine_next, cookQuery, cookNext,
      hgetD]
    by_cases hbase : u.val = v.val ∨ staySurfBool M' w.length s u.val v.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s u.val) false) = true
    · have hbase' : u.val = v.val ∨
          staySurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1)) u.val v.val
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length (c * (Nat.log2 w.length + 1)) u.val) false) = true := hbase
      simp only [hbase', ↓reduceIte, exists_const, acceptsFrom_cookMachine_done, true_iff,
        RealizableInRounds, stay]
      exact hbase.imp Fin.ext id
    · have hbase' : ¬(u.val = v.val ∨
          staySurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1)) u.val v.val
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length (c * (Nat.log2 w.length + 1)) u.val) false) = true) := hbase
      simp only [hbase', ↓reduceIte, exists_const, acceptsFrom_cookMachine_done, Bool.false_eq_true,
        false_iff, RealizableInRounds, stay]
      rintro (rfl | hs)
      · exact hbase (Or.inl rfl)
      · exact hbase (Or.inr hs)
  | succ r ih =>
    intro u v
    rw [AlternatingQueryMachine.acceptsFrom_iff]
    simp only [cookMachine_halted, cookMachine_universal, cookHalted, cookUniversal,
      Bool.false_eq_true, ↓reduceIte, NondeterministicQueryMachine.step,
      NondeterministicQueryMachine.read, cookMachine_query, cookMachine_next, cookQuery, cookNext,
      hgetD]
    by_cases hbase : u.val = v.val ∨ staySurfBool M' w.length s u.val v.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s u.val) false) = true
    · have hbase' : u.val = v.val ∨
          staySurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1)) u.val v.val
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length (c * (Nat.log2 w.length + 1)) u.val) false) = true := hbase
      simp only [hbase', ↓reduceIte, exists_const, acceptsFrom_cookMachine_done, true_iff]
      exact realizableInRounds_zero_le (r + 1) (hbase.imp Fin.ext id)
    · have hbase' : ¬(u.val = v.val ∨
          staySurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1)) u.val v.val
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length (c * (Nat.log2 w.length + 1)) u.val) false) = true) := hbase
      simp only [hbase', ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Bool.exists_bool, Bool.not_false, Bool.not_true, Bool.false_eq_true]
      set b1 := w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length s u.val) false
      change (cookMachine M c).AcceptsFrom w
          ⟨w.length, r, u.val, v.val, 0, 0, Nat.size S, .guessU', b1⟩ ∨
        (cookMachine M c).AcceptsFrom w
          ⟨w.length, r, u.val, v.val, 0, 0, Nat.size S, .guessM, false⟩ ↔ _
      have hpp := acceptsFrom_cookMachine_pushPop M c ih u v
      have htr := acceptsFrom_cookMachine_trans M c ih u v
      dsimp only at hpp htr
      rw [hpp, htr]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (hprev | hpp' | htr')
        · exact Or.inr ⟨u, realizableInRounds_zero_le r (Or.inl rfl), hprev⟩
        · exact Or.inl hpp'
        · exact Or.inr htr'

private theorem acceptsFrom_cookMachine_iff {w : List Bool}
    (hs : M.RunsInSpace w (c * (Nat.log2 w.length + 1))) :
    M.Accepts w ↔
      (cookMachine M c).AcceptsFrom w
        (cookStart (k := k) (StackSym := StackSym) (State := State) c w.length) := by
  set S := cookS (k := k) (StackSym := StackSym) (State := State) c w.length
  set M' := M.withEmptyStackHalt
  set s := c * (Nat.log2 w.length + 1)
  have hrt := auxPDA_accepts_iff_exists_packedRealTree M w hs
  dsimp only at hrt
  rw [hrt]
  have hga := acceptsFrom_guessLoop M c (w := w)
    (fun acc bl => ⟨w.length, 0, 0, 0, acc, 0, bl, .guessAcc, false⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun acc bl ch => by
      simp [NondeterministicQueryMachine.step, cookMachine, cookHalted, cookNext])
    (Nat.size S) 0
  have hchk (a1 : ℕ) :
      (cookMachine M c).AcceptsFrom w ⟨w.length, 0, 0, 0, a1, 0, 0, .guessAcc, false⟩ ↔
        ∃ h1 : a1 < S,
          acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) w.length s a1 =
            true ∧
          Nonempty (RealTree
            (fun (a b : Fin S) => staySurfBool M' w.length s a.val b.val
              (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
                w.length s a.val) false) = true)
            (fun (a a' b' b : Fin S) => pushPopSurfBool M' w.length s a.val a'.val b'.val b.val
              (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
                w.length s a.val) false)
              (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
                w.length s b'.val) false) = true)
            (⟨startSurfID M' w.length s, startSurfID_lt M' w.length s⟩ : Fin S)
            (⟨a1, h1⟩ : Fin S)) := by
    rw [AlternatingQueryMachine.acceptsFrom_iff]
    simp only [cookMachine_halted, cookMachine_universal, cookHalted, cookUniversal,
      Bool.false_eq_true, ↓reduceIte, NondeterministicQueryMachine.step, cookMachine_next,
      cookNext, exists_const]
    by_cases hc : a1 < S ∧
        acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) w.length s a1 = true
    · have hc' : a1 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length ∧
          acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) w.length
            (c * (Nat.log2 w.length + 1)) a1 = true := hc
      simp only [hc', and_self, ↓reduceIte]
      rw [acceptsFrom_cookMachine_dispatch_iff M c (S * S)
        ⟨startSurfID M' w.length s, startSurfID_lt M' w.length s⟩ ⟨a1, hc.1⟩]
      have hcard : Fintype.card (Fin S) * Fintype.card (Fin S) = S * S := by simp
      rw [← hcard, ← nonempty_realTree_iff_realizableInRounds]
      exact ⟨fun h => ⟨hc.1, hc.2, h⟩, fun ⟨_, _, h⟩ => h⟩
    · have hc' : ¬(a1 < cookS (k := k) (StackSym := StackSym) (State := State) c w.length ∧
          acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) w.length
            (c * (Nat.log2 w.length + 1)) a1 = true) := hc
      simp only [hc', ↓reduceIte, acceptsFrom_cookMachine_done]
      exact ⟨(fun h => by cases h), fun ⟨h1, hacc, _⟩ => False.elim (hc ⟨h1, hacc⟩)⟩
  change _ ↔ (cookMachine M c).AcceptsFrom w
    ⟨w.length, 0, 0, 0, 0, 0, Nat.size S, .guessAcc, false⟩
  rw [hga]
  constructor
  · rintro ⟨v, hacc, hT⟩
    obtain ⟨bs, hlen, hfb⟩ := exists_foldBits_eq (Nat.size S) v.val
      (lt_trans v.isLt (Nat.lt_size_self S))
    refine ⟨bs, hlen, (hchk _).2 ⟨hfb ▸ v.isLt, by simpa only [hfb] using hacc, ?_⟩⟩
    simpa only [hfb] using hT
  · rintro ⟨bs, -, h1⟩
    obtain ⟨hv, hacc, hT⟩ := (hchk _).1 h1
    exact ⟨⟨foldBits 0 bs, hv⟩, hacc, hT⟩

private theorem cookQuery_inSpace :
    ComputableInSpace (cookMachine M c).query encCookGameState encNat
      fun st => (encCookGameState st).length := by
  have hid := budget_id (enc := encCookGameState) (.refl _)
  have hn := encCookGameState_n_budget hid
  have hu := encCookGameState_u_budget hid
  have ha2 := encCookGameState_acc2_budget hid
  have hph := encCookGameState_phase_budget hid
  have hqu := surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := Option State) c hn hu
  have hqa2 := surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := Option State) c
    hn ha2
  have hdisp := budget_finite (encC := encBool) (fun p : CookGamePhase => decide (p = .dispatch))
    hph
  have hchk := budget_finite (encC := encBool) (fun p : CookGamePhase => decide (p = .checkPP)) hph
  refine (budget_ite hdisp hqu (budget_ite hchk hqa2 (budget_const 0))).of_enc_eq fun st => ?_
  congr 1
  cases hp : st.phase <;> simp [cookMachine, cookQuery, hp]

private theorem cookHalted_inSpace :
    ComputableInSpace (cookMachine M c).halted encCookGameState encBool
      fun st => (encCookGameState st).length := by
  have hph := encCookGameState_phase_budget (budget_id (enc := encCookGameState) (.refl _))
  exact (budget_finite (encC := encBool) (fun p : CookGamePhase => match p with
    | .done _ => true | _ => false) hph).of_enc_eq fun _ => rfl

private theorem cookAccept_inSpace :
    ComputableInSpace (cookMachine M c).accept encCookGameState encBool
      fun st => (encCookGameState st).length := by
  have hph := encCookGameState_phase_budget (budget_id (enc := encCookGameState) (.refl _))
  exact (budget_finite (encC := encBool) (fun p : CookGamePhase => match p with
    | .done true => true | _ => false) hph).of_enc_eq fun _ => rfl

private theorem cookUniversal_inSpace :
    ComputableInSpace (cookMachine M c).universal encCookGameState encBool
      fun st => (encCookGameState st).length := by
  have hph := encCookGameState_phase_budget (budget_id (enc := encCookGameState) (.refl _))
  exact (budget_finite (encC := encBool) (fun p : CookGamePhase => match p with
    | .splitTrans => true | _ => false) hph).of_enc_eq fun _ => rfl

private theorem cookNext_inSpace :
    ComputableInSpace (cookMachine M c).next
      (encProd encCookGameState NondeterministicQueryMachine.encReadChoice) encCookGameState
      fun p => (encProd encCookGameState NondeterministicQueryMachine.encReadChoice p).length := by
  have hst := ComputableInSpace.fst encCookGameState NondeterministicQueryMachine.encReadChoice
  have hrc := ComputableInSpace.snd encCookGameState NondeterministicQueryMachine.encReadChoice
  have hread := fst' hrc
  have hch := snd' hrc
  have hbIn := budget_optionGetD false hread
  have hchNat := budget_finite (encC := encNat) Bool.toNat hch
  have hn := encCookGameState_n_budget hst
  have hr := encCookGameState_r_budget hst
  have hu := encCookGameState_u_budget hst
  have hv := encCookGameState_v_budget hst
  have ha1 := encCookGameState_acc1_budget hst
  have ha2 := encCookGameState_acc2_budget hst
  have hbl := encCookGameState_bitsLeft_budget hst
  have hph := encCookGameState_phase_budget hst
  have hsb := encCookGameState_savedBit_budget hst
  have hS := surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) c hn
  have hB := budget_comp_linear natSize hS
  have hS2 := budget_natMul hS hS
  have hstartID := startSurfID_inSpace M.withEmptyStackHalt c hn
  have haccSurf := acceptSurfBool_inSpace (k := k) (StackSym := StackSym) (State' := Option State)
    c hn ha1
  have hstayF := staySurfBool_inSpace M.withEmptyStackHalt c false hn hu hv
  have hstayT := staySurfBool_inSpace M.withEmptyStackHalt c true hn hu hv
  have hstay := budget_ite hbIn hstayT hstayF
  have hppFF := pushPopSurfBool_inSpace M.withEmptyStackHalt c false false hn hu ha1 ha2 hv
  have hppFT := pushPopSurfBool_inSpace M.withEmptyStackHalt c false true hn hu ha1 ha2 hv
  have hppTF := pushPopSurfBool_inSpace M.withEmptyStackHalt c true false hn hu ha1 ha2 hv
  have hppTT := pushPopSurfBool_inSpace M.withEmptyStackHalt c true true hn hu ha1 ha2 hv
  have hpp := budget_ite hsb (budget_ite hbIn hppTT hppTF) (budget_ite hbIn hppFT hppFF)
  have hbl0 := budget_natIsZero hbl
  have hr0 := budget_natIsZero hr
  have hnotCh := budget_finite (encC := encBool) not hch
  have ha1_sh := budget_natAdd (budget_natMul (budget_const 2) ha1) hchNat
  have ha2_sh := budget_natAdd (budget_natMul (budget_const 2) ha2) hchNat
  have hbl_sub := budget_natSub hbl (budget_const 1)
  have hr_sub := budget_natSub hr (budget_const 1)
  have hdoneF := encCookGameState_mk_budget hn hr hu hv ha1 ha2 hbl
    (budget_const (encB := encFinite CookGamePhase) (.done false)) hsb
  have hdoneT := encCookGameState_mk_budget hn hr hu hv ha1 ha2 hbl
    (budget_const (encB := encFinite CookGamePhase) (.done true)) hsb
  have hbr_guessAcc := budget_ite hbl0
    (budget_ite (budget_boolAnd (budget_natLt ha1 hS) haccSurf)
      (encCookGameState_mk_budget hn hS2 hstartID ha1 (budget_const 0) (budget_const 0)
        (budget_const 0) (budget_const (encB := encFinite CookGamePhase) .dispatch)
        (budget_const false))
      hdoneF)
    (encCookGameState_mk_budget hn hr hu hv ha1_sh ha2 hbl_sub hph hsb)
  have hbr_dispatch := budget_ite (budget_boolOr (budget_natEq hu hv) hstay) hdoneT
    (budget_ite hr0 hdoneF
      (budget_ite hnotCh
        (encCookGameState_mk_budget hn hr_sub hu hv (budget_const 0) (budget_const 0) hB
          (budget_const (encB := encFinite CookGamePhase) .guessU') hbIn)
        (encCookGameState_mk_budget hn hr_sub hu hv (budget_const 0) (budget_const 0) hB
          (budget_const (encB := encFinite CookGamePhase) .guessM) (budget_const false))))
  have hbr_guessU' := budget_ite hbl0
    (encCookGameState_mk_budget hn hr hu hv ha1 (budget_const 0) hB
      (budget_const (encB := encFinite CookGamePhase) .guessV') hsb)
    (encCookGameState_mk_budget hn hr hu hv ha1_sh ha2 hbl_sub hph hsb)
  have hbr_guessV' := budget_ite hbl0
    (encCookGameState_mk_budget hn hr hu hv ha1 ha2 hbl
      (budget_const (encB := encFinite CookGamePhase) .checkPP) hsb)
    (encCookGameState_mk_budget hn hr hu hv ha1 ha2_sh hbl_sub hph hsb)
  have hbr_checkPP := budget_ite
    (budget_boolAnd (budget_natLt ha1 hS) (budget_boolAnd (budget_natLt ha2 hS) hpp))
    (encCookGameState_mk_budget hn hr ha1 ha2 (budget_const 0) (budget_const 0) (budget_const 0)
      (budget_const (encB := encFinite CookGamePhase) .dispatch) (budget_const false))
    hdoneF
  have hbr_guessM := budget_ite hbl0
    (budget_ite (budget_natLt ha1 hS)
      (encCookGameState_mk_budget hn hr hu hv ha1 ha2 hbl
        (budget_const (encB := encFinite CookGamePhase) .splitTrans) hsb)
      hdoneF)
    (encCookGameState_mk_budget hn hr hu hv ha1_sh ha2 hbl_sub hph hsb)
  have hbr_split := budget_ite hnotCh
    (encCookGameState_mk_budget hn hr hu ha1 (budget_const 0) (budget_const 0) (budget_const 0)
      (budget_const (encB := encFinite CookGamePhase) .dispatch) (budget_const false))
    (encCookGameState_mk_budget hn hr ha1 hv (budget_const 0) (budget_const 0) (budget_const 0)
      (budget_const (encB := encFinite CookGamePhase) .dispatch) (budget_const false))
  have isPh (q : CookGamePhase) :=
    budget_finite (encC := encBool) (fun p : CookGamePhase => decide (p = q)) hph
  have hcomb :=
    budget_ite (isPh .guessAcc) hbr_guessAcc
      (budget_ite (isPh .dispatch) hbr_dispatch
        (budget_ite (isPh .guessU') hbr_guessU'
          (budget_ite (isPh .guessV') hbr_guessV'
            (budget_ite (isPh .checkPP) hbr_checkPP
              (budget_ite (isPh .guessM) hbr_guessM
                (budget_ite (isPh .splitTrans) hbr_split hst))))))
  refine hcomb.of_enc_eq fun ⟨st, r, ch⟩ => ?_
  congr 1
  rcases st with ⟨n, r', u, v, a1, a2, bl, ph, sb⟩
  cases ph <;> cases sb <;> cases hr' : r.getD false <;>
    simp [cookMachine, cookNext, cookS, hr']

private theorem cookStart_inSpace (enc : α ↪ List Bool) :
    ComputableInSpace
      (fun a => cookStart (k := k) (StackSym := StackSym) (State := State) c (enc a).length)
      enc encCookGameState (fun a => Nat.log2 (enc a).length + 1) := by
  have hn := inputLength_inSpace enc
  have hS := surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) c hn
  have hB := budget_comp_linear natSize hS
  exact encCookGameState_mk_budget hn (budget_const 0) (budget_const 0) (budget_const 0)
    (budget_const 0) (budget_const 0) hB
    (budget_const (encB := encFinite CookGamePhase) .guessAcc) (budget_const false)

end CookGame

/-- **Every logarithmic-space `AuxPDA` recognizer lies in `AL`** (even without a halting
assumption on non-accepting branches): `S²`-round finite realizability closure on the `poly(n)`
packed surface configurations is played by an `O(log n)`-bit `AlternatingQueryMachine`. -/
theorem mem_AL_of_auxPDA_recognizesInSpace {k : ℕ} {StackSym State : Type}
    [Finite StackSym] [Finite State] {M : AuxPDA k Bool StackSym State} {A : Set α} {c : ℕ}
    (h : M.RecognizesInSpace enc A fun a => c * (Nat.log2 (enc a).length + 1)) :
    A ∈ AL enc := by
  classical
  let := Fintype.ofFinite StackSym
  let := Fintype.ofFinite State
  obtain ⟨K, hK⟩ := size_poly_le_mul_log
    (polynomiallyBounded_surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) c)
  have hsize : ∃ C, ∀ a (choices : List Bool),
      (encCookGameState ((cookMachine M c).replay (enc a) choices
        (cookStart (k := k) (StackSym := StackSym) (State := State) c (enc a).length))).length ≤
        C * (Nat.log2 (enc a).length + 1) := by
    obtain ⟨cPh, hcPh⟩ : ∃ cPh, ∀ p : CookGamePhase, (encFinite CookGamePhase p).length ≤ cPh :=
      ⟨Finset.univ.sup fun p => (encFinite CookGamePhase p).length,
        fun p => Finset.le_sup (f := fun p => (encFinite CookGamePhase p).length)
          (Finset.mem_univ p)⟩
    refine ⟨100 * (K + 2) + 4 * cPh + 64, fun a choices => ?_⟩
    obtain ⟨hinv, -⟩ := cookReplay_inv_and_rank M c choices _ (cookInv_start c (enc a).length)
    obtain ⟨hn, hr, hu, hv, hbl, ha1B, ha2B, -, -, -⟩ := hinv
    set st := (cookMachine M c).replay (enc a) choices
      (cookStart (k := k) (StackSym := StackSym) (State := State) c (enc a).length)
    set n := (enc a).length
    set S := cookS (k := k) (StackSym := StackSym) (State := State) c n
    set L := Nat.log2 n + 1
    have hL : 1 ≤ L := Nat.succ_pos _
    have hB_le : Nat.size S ≤ K * L := by
      have h1 := hK n; rwa [← Nat.log2_eq_log_two] at h1
    have hsz_n : (encNat st.n).length ≤ L := by
      rw [hn, encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_log2_self
    have hsz_u : (encNat st.u).length ≤ K * L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_size hu.le).trans hB_le
    have hsz_v : (encNat st.v).length ≤ K * L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_size hv.le).trans hB_le
    have hsz_a1 : (encNat st.acc1).length ≤ K * L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr ha1B).trans hB_le
    have hsz_a2 : (encNat st.acc2).length ≤ K * L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr ha2B).trans hB_le
    have hsz_bl : (encNat st.bitsLeft).length ≤ K * L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact ((Nat.size_le.mpr Nat.lt_two_pow_self).trans hbl).trans hB_le
    have hsz_r : (encNat st.r).length ≤ 2 * (K * L) := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      have hlt : S * S < 2 ^ (2 * Nat.size S) := by
        rw [Nat.two_mul, pow_add]
        exact Nat.mul_lt_mul'' (Nat.lt_size_self S) (Nat.lt_size_self S)
      exact (lt_of_le_of_lt hr hlt).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hph_len := hcPh st.phase
    have hlin : 2 * L + 2 * (2 * (K * L)) + 10 * (K * L) + 2 * cPh + 16 ≤
        (100 * (K + 2) + 4 * cPh + 64) * L := by nlinarith
    enc_len [encCookGameState_apply, encBool_apply, List.length_singleton]
  exact AlternatingQueryMachine.exists_decidesInSpace (cookMachine M c)
    (cookQuery_inSpace M c) (cookNext_inSpace M c) (cookHalted_inSpace M c)
    (cookAccept_inSpace M c) (cookUniversal_inSpace M c)
    (fun a => cookStart (k := k) (StackSym := StackSym) (State := State) c (enc a).length)
    (fun a => cookRank (k := k) (StackSym := StackSym) (State := State) c
      (cookStart (k := k) (StackSym := StackSym) (State := State) c (enc a).length))
    (fun a choices hlen => (cookReplay_inv_and_rank M c choices _
      (cookInv_start c (enc a).length)).2 hlen)
    (fun a => (h a).2.trans (acceptsFrom_cookMachine_iff M c (h a).1))
    (fun a => Nat.log2 (enc a).length + 1) (fun _ => le_rfl)
    (cookStart_inSpace c enc) hsize

/-- **`AuxPDASpace(log₂ n) ⊆ P`** [Cook1971]: unbounded-time logarithmic-space auxiliary pushdown
automata accept only languages in deterministic polynomial time. -/
theorem AuxPDASpace_log_subset_P : AuxPDASpace enc Nat.log2 ⊆ P enc := by
  rintro A ⟨k, StackSym, State, hst, hfin, M, c₁, c₂, hrec, -⟩
  have hrec' : M.RecognizesInSpace enc A fun a => (c₁ + c₂) * (Nat.log2 (enc a).length + 1) :=
    fun a => ⟨(hrec a).1.mono (by nlinarith), (hrec a).2⟩
  exact AL_subset_P (mem_AL_of_auxPDA_recognizesInSpace hrec')

end UpperBound

/-! ### 4. Deterministic pushdown query machine compiler (`DetPushdownQueryMachine → DetAuxPDA`) -/

section DetPdaCompiler

open _root_.Turing.QueryMachine.Simulation

/-- Stack operations for a deterministic pushdown query machine over stack alphabet `Option Bool`
(`none` = frame delimiter, `some b` = bit `b`). -/
private inductive DetPdaOp where
  | halt
  | stay
  | pop
  | pushDelim
  | pushFalse
  | pushTrue
  deriving DecidableEq

private instance : Fintype DetPdaOp where
  elems := {.halt, .stay, .pop, .pushDelim, .pushFalse, .pushTrue}
  complete x := by cases x <;> simp

private def detPdaApply : DetPdaOp → List (Option Bool) → List (Option Bool)
  | .halt, st => st
  | .stay, st => st
  | .pop, st => st.tail
  | .pushDelim, st => none :: st
  | .pushFalse, st => some false :: st
  | .pushTrue, st => some true :: st

private def detFlagWord : DetPdaOp → List Bool
  | .halt => []
  | .stay => [false, false]
  | .pop => [false, true]
  | .pushDelim => [true, false]
  | .pushFalse => [true, true, false]
  | .pushTrue => [true, true, true]

private theorem detFlagWord_length_le (op : DetPdaOp) : (detFlagWord op).length ≤ 3 := by
  cases op <;> decide

/-- A deterministic pushdown query machine over abstract state `σ` and stack alphabet
`Option Bool`. -/
private structure DetPushdownQueryMachine (σ : Type) where
  init : σ
  query : σ → ℕ
  next : σ × Option Bool × Option (Option Bool) → σ
  pdaOp : σ → DetPdaOp
  accept : σ → Bool

namespace DetPushdownQueryMachine

private def halted {σ : Type} (M : DetPushdownQueryMachine σ) (s : σ) : Bool :=
  decide (M.pdaOp s = DetPdaOp.halt)

private def toQM {σ : Type} (M : DetPushdownQueryMachine σ) (top : Option (Option Bool)) :
    QueryMachine σ where
  init := M.init
  query := M.query
  next p := M.next (p.1, p.2, top)
  emit _ := []
  halted := M.halted
  finish s := [M.accept s]

private def step {σ : Type} (M : DetPushdownQueryMachine σ) (input : List Bool) (s : σ)
    (st : List (Option Bool)) : σ × List (Option Bool) :=
  if M.halted s then (s, st)
  else
    let s' := M.next (s, input[M.query s]?, st.head?)
    (s', detPdaApply (M.pdaOp s') st)

private def run {σ : Type} (M : DetPushdownQueryMachine σ) (input : List Bool) :
    ℕ → σ → List (Option Bool) → σ × List (Option Bool)
  | 0, s, st => (s, st)
  | n + 1, s, st =>
    let r := M.step input s st
    M.run input n r.1 r.2

private theorem run_add {σ : Type} (M : DetPushdownQueryMachine σ) (input : List Bool)
    (m n : ℕ) (s : σ) (st : List (Option Bool)) :
    M.run input (m + n) s st = M.run input n (M.run input m s st).1 (M.run input m s st).2 := by
  induction m generalizing s st with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add, run, run, ih]

private def Reachable {σ : Type} (M : DetPushdownQueryMachine σ) (input : List Bool)
    (start : σ) (s : σ) (st : List (Option Bool)) : Prop :=
  ∃ n, M.run input n start [] = (s, st)

private theorem reachable_init {σ : Type} (M : DetPushdownQueryMachine σ) (input : List Bool)
    (start : σ) : M.Reachable input start start [] := ⟨0, rfl⟩

private theorem reachable_step {σ : Type} (M : DetPushdownQueryMachine σ) {input : List Bool}
    {start s : σ} {st : List (Option Bool)} (hr : M.Reachable input start s st) :
    M.Reachable input start (M.step input s st).1 (M.step input s st).2 := by
  obtain ⟨n, hn⟩ := hr
  exact ⟨n + 1, by rw [M.run_add, hn]; rfl⟩

end DetPushdownQueryMachine

private inductive DetPdaState (SI : Type) (SP : Option (Option Bool) → Type) (SF : Type) where
  | init (q : SI)
  | dispatch
  | pass (top : Option (Option Bool)) (q : SP top)
  | check0
  | check1 (b0 : Bool)
  | check2
  | back1
  | back1Fail
  | finish (q : SF)

private instance {SI SF : Type} {SP : Option (Option Bool) → Type}
    [Finite SI] [∀ t, Finite (SP t)] [Finite SF] :
    Finite (DetPdaState SI SP SF) :=
  Finite.of_injective
    (fun q : DetPdaState SI SP SF => match q with
      | .init q => (Sum.inl q :
          SI ⊕ (Unit ⊕ ((Σ t : Option (Option Bool), SP t) ⊕
            (Unit ⊕ (Bool ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ SF))))))))
      | .dispatch => .inr (.inl ())
      | .pass t q => .inr (.inr (.inl ⟨t, q⟩))
      | .check0 => .inr (.inr (.inr (.inl ())))
      | .check1 b0 => .inr (.inr (.inr (.inr (.inl b0))))
      | .check2 => .inr (.inr (.inr (.inr (.inr (.inl ())))))
      | .back1 => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
      | .back1Fail => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
      | .finish q => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr q))))))))
    (by intro q q' h; cases q <;> cases q' <;> simp_all)

section NativeDetPda

variable {k : ℕ} {SI SF : Type} {SP : Option (Option Bool) → Type}
  (I : MultiTapeTM k Bool SI)
  (P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t))
  (F : MultiTapeTM k Bool SF) (C : Fin k)

private def detPdaRelabel {S S' : Type} (φ : Option S → Option S') (a : Turing.Action k Bool S) :
    AuxPDA.Action k Bool (Option Bool) S' :=
  ⟨⟨a.inputTape, a.workTapes, a.output, φ a.state⟩, .stay⟩

private def detPdaMove (move : SignType) (q : Option (DetPdaState SI SP SF))
    (sop : AuxPDA.StackOp (Option Bool)) :
    AuxPDA.Action k Bool (Option Bool) (DetPdaState SI SP SF) :=
  ⟨⟨0, Function.update (fun _ => (none, 0)) C (none, move), none, q⟩, sop⟩

private def detInitMap : Option SI → Option (DetPdaState SI SP SF) :=
  fun q => some (q.elim .check0 .init)

private def detPassMap (t : Option (Option Bool)) : Option (SP t) → Option (DetPdaState SI SP SF) :=
  fun q => some (q.elim .check0 (.pass t))

private def detFinishMap : Option SF → Option (DetPdaState SI SP SF) :=
  Option.map .finish

/-- Deterministic native `AuxPDA` executing `I`, then deterministic stack-aware passes `P top`
with 3-cell flag dispatch on tape `C`, and deterministic finalizer `F`. -/
private def detPdaMachine : AuxPDA k Bool (Option Bool) (DetPdaState SI SP SF) where
  q₀ := .init I.q₀
  Tr q inp work top act :=
    match q with
    | .init qI => act = detPdaRelabel detInitMap (I.tr qI inp work)
    | .dispatch => act = ⟨⟨0, fun _ => (none, 0), none, some (.pass top (P top).q₀)⟩, .stay⟩
    | .pass t qP => act = detPdaRelabel (detPassMap t) ((P t).tr qP inp work)
    | .check0 =>
      match work C with
      | none => act = ⟨⟨0, fun _ => (none, 0), none, some (.finish F.q₀)⟩, .stay⟩
      | some b0 => act = detPdaMove C .pos (some (.check1 b0)) .stay
    | .check1 false =>
      match work C with
      | some false => act = detPdaMove C .neg (some .dispatch) .stay
      | some true =>
        if top.isSome then act = detPdaMove C .neg (some .dispatch) .pop
        else act = detPdaMove C .neg (some (.finish F.q₀)) .stay
      | none => act = detPdaMove C .neg (some (.finish F.q₀)) .stay
    | .check1 true =>
      match work C with
      | some false => act = detPdaMove C .neg (some .dispatch) (.push none)
      | some true => act = detPdaMove C .pos (some .check2) .stay
      | none => act = detPdaMove C .neg (some (.finish F.q₀)) .stay
    | .check2 =>
      match work C with
      | some b2 => act = detPdaMove C .neg (some .back1) (.push (some b2))
      | none => act = detPdaMove C .neg (some .back1Fail) .stay
    | .back1 => act = detPdaMove C .neg (some .dispatch) .stay
    | .back1Fail => act = detPdaMove C .neg (some (.finish F.q₀)) .stay
    | .finish qF => act = detPdaRelabel detFinishMap (F.tr qF inp work)

private theorem detPdaMachine_isDeterministic : (detPdaMachine I P F C).IsDeterministic := by
  intro q inp work top act₁ act₂ h₁ h₂
  cases q with
  | init _ | dispatch | pass _ _ | back1 | back1Fail | finish _ => exact h₁.trans h₂.symm
  | check0 | check2 =>
    cases hw : work C <;> simp only [detPdaMachine, hw] at h₁ h₂ <;> exact h₁.trans h₂.symm
  | check1 b0 =>
    cases b0 <;> rcases hw : work C with _ | b1
    · simp only [detPdaMachine, hw] at h₁ h₂; exact h₁.trans h₂.symm
    · cases b1 <;> simp only [detPdaMachine, hw] at h₁ h₂
      · exact h₁.trans h₂.symm
      · split_ifs at h₁ h₂ <;> exact h₁.trans h₂.symm
    · simp only [detPdaMachine, hw] at h₁ h₂; exact h₁.trans h₂.symm
    · cases b1 <;> simp only [detPdaMachine, hw] at h₁ h₂ <;> exact h₁.trans h₂.symm

private theorem detPda_lift_routine {S : Type} {input : List Bool} {st : List (Option Bool)}
    {D : MultiTapeTM k Bool S} (φ : Option S → Option (DetPdaState SI SP SF))
    (hstep : ∀ c : Turing.Cfg k Bool S input, ¬c.Halted →
      (detPdaMachine I P F C).Step ⟨c.mapState φ, st⟩ ⟨(D.step c).mapState φ, st⟩)
    (q : RelSeries (D.runningStepRel input)) :
    ∃ p : (detPdaMachine I P F C).RunPath input,
      p.head = ⟨q.head.mapState φ, st⟩ ∧ p.last = ⟨q.last.mapState φ, st⟩ ∧
      ∀ c ∈ p, ∃ c₀ ∈ q, c.tapes.workTapePos = c₀.workTapePos := by
  refine ⟨⟨q.length, fun i => ⟨(q i).mapState φ, st⟩, fun i => ?_⟩, rfl, rfl,
    fun c hc => by rcases hc with ⟨i, hi⟩; exact ⟨q i, ⟨i, rfl⟩, by rw [← hi]; rfl⟩⟩
  have hs := q.step i
  rw [show q i.succ = D.step (q i.castSucc) from (MultiTapeTM.step_iff.mp hs.2).symm]
  exact hstep _ hs.1

private theorem detPdaStep_init {input : List Bool} (c : Turing.Cfg k Bool SI input)
    (h : ¬c.Halted) (st : List (Option Bool)) :
    (detPdaMachine I P F C).Step ⟨c.mapState detInitMap, st⟩
      ⟨(I.step c).mapState detInitMap, st⟩ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  simp only [AuxPDA.Step, detPdaMachine, Turing.Cfg.mapState, hq, detInitMap, Option.elim_some,
    AuxPDA.Action.apply?_eq_some_iff]
  refine ⟨detPdaRelabel detInitMap (I.tr q c.inputSymbol c.workTapeSymbols), rfl, st, rfl, ?_⟩
  congr 1; rw [MultiTapeTM.step_of_state hq]; rfl

private theorem detPdaStep_pass {input : List Bool} (t : Option (Option Bool))
    (c : Turing.Cfg k Bool (SP t) input) (h : ¬c.Halted) (st : List (Option Bool)) :
    (detPdaMachine I P F C).Step ⟨c.mapState (detPassMap t), st⟩
      ⟨((P t).step c).mapState (detPassMap t), st⟩ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  simp only [AuxPDA.Step, detPdaMachine, Turing.Cfg.mapState, hq, detPassMap, Option.elim_some,
    AuxPDA.Action.apply?_eq_some_iff]
  refine ⟨detPdaRelabel (detPassMap t) ((P t).tr q c.inputSymbol c.workTapeSymbols),
    rfl, st, rfl, ?_⟩
  congr 1; rw [MultiTapeTM.step_of_state hq]; rfl

private theorem detPdaStep_finish {input : List Bool} (c : Turing.Cfg k Bool SF input)
    (h : ¬c.Halted) (st : List (Option Bool)) :
    (detPdaMachine I P F C).Step ⟨c.mapState detFinishMap, st⟩
      ⟨(F.step c).mapState detFinishMap, st⟩ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  simp only [AuxPDA.Step, detPdaMachine, Turing.Cfg.mapState, hq, detFinishMap, Option.map_some,
    AuxPDA.Action.apply?_eq_some_iff]
  refine ⟨detPdaRelabel detFinishMap (F.tr q c.inputSymbol c.workTapeSymbols), rfl, st, rfl, ?_⟩
  congr 1; rw [MultiTapeTM.step_of_state hq]; rfl

private theorem detPdaStep_dispatch {input : List Bool} (ws : Fin k → List Bool) (out : List Bool)
    (st : List (Option Bool)) :
    (detPdaMachine I P F C).Step ⟨wordsCfg input (some .dispatch) ws out, st⟩
      ⟨wordsCfg input (some (.pass st.head? (P st.head?).q₀)) ws out, st⟩ := by
  simp only [AuxPDA.Step, detPdaMachine, AuxPDA.Cfg.topSym, wordsCfg,
    AuxPDA.Action.apply?_eq_some_iff]
  refine ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext ?_ rfl⟩
  tm_step []

private def detPdaCfgAt {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q : DetPdaState SI SP SF) (pos : ℤ) :
    Turing.Cfg k Bool (DetPdaState SI SP SF) input :=
  { wordsCfg input (some q) ws out with workTapePos := Function.update (fun _ => 0) C pos }

private theorem detPdaCfgAt_state {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q : DetPdaState SI SP SF) (pos : ℤ) :
    (detPdaCfgAt (SI := SI) (SP := SP) (SF := SF) (input := input) C ws out q pos).state =
      some q := rfl

private theorem detPdaCfgAt_zero {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q : DetPdaState SI SP SF) :
    detPdaCfgAt (SI := SI) (SP := SP) (SF := SF) (input := input) C ws out q 0 =
      wordsCfg input (some q) ws out := by
  refine Turing.Cfg.ext rfl rfl rfl (funext fun j => ?_) rfl
  simp only [detPdaCfgAt, wordsCfg]
  by_cases hj : j = C <;> simp [hj]

private theorem detPdaMove_apply_cfgAt {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q q' : DetPdaState SI SP SF) (pos : ℤ) (mv : SignType)
    (sop : AuxPDA.StackOp (Option Bool)) :
    (detPdaMove (SI := SI) (SP := SP) (SF := SF) C mv (some q') sop).tape.apply
        (detPdaCfgAt (input := input) C ws out q pos) =
      detPdaCfgAt (input := input) C ws out q' (pos + mv) := by
  refine Turing.Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_)
    (by simp [Turing.Action.apply, detPdaMove, detPdaCfgAt, wordsCfg])
  · simp only [Turing.Action.apply, detPdaMove, detPdaCfgAt, wordsCfg]
    by_cases hj : j = C <;> simp [hj]
  · simp only [Turing.Action.apply, detPdaMove, detPdaCfgAt, wordsCfg]
    by_cases hj : j = C <;> simp [hj]

private theorem detPdaCfgAt_workTapePos_mem {input : List Bool} (C : Fin k)
    (ws : Fin k → List Bool) (out : List Bool) (q : DetPdaState SI SP SF) {pos : ℤ}
    (hp : pos.natAbs ≤ 2) (i : Fin k) :
    (detPdaCfgAt (SI := SI) (SP := SP) (SF := SF) (input := input) C ws out q pos).workTapePos i ∈
      window 2 := by
  simp only [detPdaCfgAt, mem_window]
  by_cases hi : i = C <;> simp [hi, hp]

private theorem detPdaRun_check_twoStep {input : List Bool} (ws : Fin k → List Bool)
    (out : List Bool) (st st' : List (Option Bool)) (b0 : Bool)
    (hs1 : (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out .check0 0, st⟩
      ⟨detPdaCfgAt (input := input) C ws out (.check1 b0) 1, st⟩)
    (hs2 : (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out (.check1 b0) 1, st⟩
      ⟨detPdaCfgAt (input := input) C ws out .dispatch 0, st'⟩) :
    ∃ p : (detPdaMachine I P F C).RunPath input,
      p.head = ⟨wordsCfg input (some .check0) ws out, st⟩ ∧
      p.last = ⟨wordsCfg input (some .dispatch) ws out, st'⟩ ∧
      ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window 2 := by
  refine ⟨⟨2, ![⟨detPdaCfgAt (input := input) C ws out .check0 0, st⟩,
      ⟨detPdaCfgAt (input := input) C ws out (.check1 b0) 1, st⟩,
      ⟨detPdaCfgAt (input := input) C ws out .dispatch 0, st'⟩],
    fun i => by fin_cases i <;> [exact hs1; exact hs2]⟩,
    by simp [RelSeries.head, detPdaCfgAt_zero],
    by simp [RelSeries.last, Fin.last, detPdaCfgAt_zero], fun c ⟨i, hi⟩ j => ?_⟩
  rw [← hi]
  fin_cases i <;> exact detPdaCfgAt_workTapePos_mem C ws out _ (by decide) j

private theorem detPdaRun_check_pushBit {input : List Bool} (ws : Fin k → List Bool)
    (out : List Bool) (st : List (Option Bool)) (op : DetPdaOp) (hC : ws C = detFlagWord op)
    (b : Bool) (h0 : (detFlagWord op)[0]? = some true)
    (h1 : (detFlagWord op)[1]? = some true) (h2 : (detFlagWord op)[2]? = some b) :
    ∃ p : (detPdaMachine I P F C).RunPath input,
      p.head = ⟨wordsCfg input (some .check0) ws out, st⟩ ∧
      p.last = ⟨wordsCfg input (some .dispatch) ws out, some b :: st⟩ ∧
      ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window 2 := by
  have hsym0 (q : DetPdaState SI SP SF) :
      (detPdaCfgAt (input := input) C ws out q 0).workTapeSymbols C = (detFlagWord op)[0]? := by
    simp [Cfg.workTapeSymbols, detPdaCfgAt, wordsCfg, tapeOfList, hC]
  have hsym1 (q : DetPdaState SI SP SF) :
      (detPdaCfgAt (input := input) C ws out q 1).workTapeSymbols C = (detFlagWord op)[1]? := by
    simp [Cfg.workTapeSymbols, detPdaCfgAt, wordsCfg, tapeOfList, hC]
  have hsym2 (q : DetPdaState SI SP SF) :
      (detPdaCfgAt (input := input) C ws out q 2).workTapeSymbols C = (detFlagWord op)[2]? := by
    simp [Cfg.workTapeSymbols, detPdaCfgAt, wordsCfg, tapeOfList, hC]
  have hs1 : (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out .check0 0, st⟩
      ⟨detPdaCfgAt (input := input) C ws out (.check1 true) 1, st⟩ := by
    simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state, hsym0 .check0, h0,
      AuxPDA.Action.apply?_eq_some_iff]
    exact ⟨_, rfl, st, rfl,
      AuxPDA.Cfg.ext (detPdaMove_apply_cfgAt C ws out .check0 (.check1 true) 0 .pos .stay).symm rfl⟩
  have hs2 : (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out (.check1 true) 1, st⟩
      ⟨detPdaCfgAt (input := input) C ws out .check2 2, st⟩ := by
    simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state, hsym1 (.check1 true), h1,
      AuxPDA.Action.apply?_eq_some_iff]
    exact ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext
      (by simpa using (detPdaMove_apply_cfgAt C ws out (.check1 true) .check2 1 .pos .stay).symm)
      rfl⟩
  have hs3 : (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out .check2 2, st⟩
      ⟨detPdaCfgAt (input := input) C ws out .back1 1, some b :: st⟩ := by
    simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state, hsym2 .check2, h2,
      AuxPDA.Action.apply?_eq_some_iff]
    exact ⟨_, rfl, some b :: st, rfl, AuxPDA.Cfg.ext
      (by simpa using
        (detPdaMove_apply_cfgAt C ws out .check2 .back1 2 .neg (.push (some b))).symm) rfl⟩
  have hs4 : (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out .back1 1, some b :: st⟩
      ⟨detPdaCfgAt (input := input) C ws out .dispatch 0, some b :: st⟩ := by
    simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state, AuxPDA.Action.apply?_eq_some_iff]
    exact ⟨_, rfl, some b :: st, rfl, AuxPDA.Cfg.ext
      (by simpa using (detPdaMove_apply_cfgAt C ws out .back1 .dispatch 1 .neg .stay).symm) rfl⟩
  refine ⟨⟨4, ![⟨detPdaCfgAt (input := input) C ws out .check0 0, st⟩,
      ⟨detPdaCfgAt (input := input) C ws out (.check1 true) 1, st⟩,
      ⟨detPdaCfgAt (input := input) C ws out .check2 2, st⟩,
      ⟨detPdaCfgAt (input := input) C ws out .back1 1, some b :: st⟩,
      ⟨detPdaCfgAt (input := input) C ws out .dispatch 0, some b :: st⟩],
    fun i => by fin_cases i <;> [exact hs1; exact hs2; exact hs3; exact hs4]⟩,
    by simp [RelSeries.head, detPdaCfgAt_zero],
    by simp [RelSeries.last, Fin.last, detPdaCfgAt_zero], fun c ⟨i, hi⟩ j => ?_⟩
  rw [← hi]
  fin_cases i <;> exact detPdaCfgAt_workTapePos_mem C ws out _ (by decide) j

private theorem detPdaRun_check {input : List Bool} (ws : Fin k → List Bool) (out : List Bool)
    (st : List (Option Bool)) (op : DetPdaOp) (hC : ws C = detFlagWord op)
    (hpop : op = .pop → st ≠ []) :
    ∃ p : (detPdaMachine I P F C).RunPath input,
      p.head = ⟨wordsCfg input (some .check0) ws out, st⟩ ∧
      p.last = (if op = .halt then ⟨wordsCfg input (some (.finish F.q₀)) ws out, st⟩
        else ⟨wordsCfg input (some .dispatch) ws out, detPdaApply op st⟩) ∧
      ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window 2 := by
  have hsym0 (q : DetPdaState SI SP SF) :
      (detPdaCfgAt (input := input) C ws out q 0).workTapeSymbols C = (detFlagWord op)[0]? := by
    simp [Cfg.workTapeSymbols, detPdaCfgAt, wordsCfg, tapeOfList, hC]
  have hsym1 (q : DetPdaState SI SP SF) :
      (detPdaCfgAt (input := input) C ws out q 1).workTapeSymbols C = (detFlagWord op)[1]? := by
    simp [Cfg.workTapeSymbols, detPdaCfgAt, wordsCfg, tapeOfList, hC]
  have hs_check0 (b0 : Bool) (h0 : (detFlagWord op)[0]? = some b0) (st' : List (Option Bool)) :
      (detPdaMachine I P F C).Step
        ⟨detPdaCfgAt (input := input) C ws out .check0 0, st'⟩
        ⟨detPdaCfgAt (input := input) C ws out (.check1 b0) 1, st'⟩ := by
    simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state, hsym0 .check0, h0,
      AuxPDA.Action.apply?_eq_some_iff]
    exact ⟨_, rfl, st', rfl,
      AuxPDA.Cfg.ext (detPdaMove_apply_cfgAt C ws out .check0 (.check1 b0) 0 .pos .stay).symm rfl⟩
  cases op with
  | halt =>
    have hs : (detPdaMachine I P F C).Step ⟨wordsCfg input (some .check0) ws out, st⟩
        ⟨wordsCfg input (some (.finish F.q₀)) ws out, st⟩ := by
      have hsym0' :
          (wordsCfg input (some (.check0 : DetPdaState SI SP SF)) ws out).workTapeSymbols C =
            none := by
        rw [← detPdaCfgAt_zero C, hsym0 .check0]
        rfl
      have hst0 : (wordsCfg input (some (.check0 : DetPdaState SI SP SF)) ws out).state =
          some .check0 := rfl
      simp only [AuxPDA.Step, detPdaMachine, hst0, hsym0', AuxPDA.Action.apply?_eq_some_iff]
      refine ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext ?_ rfl⟩
      tm_step []
    refine ⟨⟨1, fun i => if i = 0 then ⟨wordsCfg input (some .check0) ws out, st⟩
        else ⟨wordsCfg input (some (.finish F.q₀)) ws out, st⟩, fun i => by fin_cases i; exact hs⟩,
      rfl, rfl, fun c ⟨i, hi⟩ j => ?_⟩
    rw [← hi]
    fin_cases i <;> simp [wordsCfg, mem_window]
  | stay =>
    simpa [detPdaApply] using detPdaRun_check_twoStep I P F C ws out st st false
      (hs_check0 false rfl st) (by
        simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state, hsym1 (.check1 false),
          detFlagWord, AuxPDA.Action.apply?_eq_some_iff]
        exact ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext
          (by simpa using
            (detPdaMove_apply_cfgAt C ws out (.check1 false) .dispatch 1 .neg .stay).symm)
          rfl⟩)
  | pop =>
    cases st with
    | nil => exact absurd rfl (hpop rfl)
    | cons sym tail =>
      simpa [detPdaApply] using detPdaRun_check_twoStep I P F C ws out (sym :: tail) tail false
        (hs_check0 false rfl (sym :: tail)) (by
          simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state, hsym1 (.check1 false),
            detFlagWord, AuxPDA.Cfg.topSym, List.head?_cons, Option.isSome_some, ↓reduceIte,
            AuxPDA.Action.apply?_eq_some_iff]
          exact ⟨_, rfl, tail, rfl, AuxPDA.Cfg.ext
            (by simpa using
              (detPdaMove_apply_cfgAt C ws out (.check1 false) .dispatch 1 .neg .pop).symm)
            rfl⟩)
  | pushDelim =>
    simpa [detPdaApply] using detPdaRun_check_twoStep I P F C ws out st (none :: st) true
      (hs_check0 true rfl st) (by
        simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state, hsym1 (.check1 true),
          detFlagWord, AuxPDA.Action.apply?_eq_some_iff]
        exact ⟨_, rfl, none :: st, rfl, AuxPDA.Cfg.ext
          (by simpa using
            (detPdaMove_apply_cfgAt C ws out (.check1 true) .dispatch 1 .neg (.push none)).symm)
          rfl⟩)
  | pushFalse =>
    simpa [detPdaApply] using
      detPdaRun_check_pushBit I P F C ws out st .pushFalse hC false rfl rfl rfl
  | pushTrue =>
    simpa [detPdaApply] using
      detPdaRun_check_pushBit I P F C ws out st .pushTrue hC true rfl rfl rfl

end NativeDetPda

private structure DetPdaRoutines {α σ : Type} (M : DetPushdownQueryMachine σ) (start : α → σ)
    (enc : α ↪ List Bool) (S : α → ℕ) where
  k : ℕ
  SI : Type
  SP : Option (Option Bool) → Type
  SF : Type
  finiteI : Finite SI
  finiteP : ∀ t, Finite (SP t)
  finiteF : Finite SF
  I : MultiTapeTM k Bool SI
  P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t)
  F : MultiTapeTM k Bool SF
  C : Fin k
  boundary : σ → List Bool → (Fin k → List Bool)
  boundary_flag : ∀ s fl, boundary s fl C = fl
  c : ℕ
  initial_spec : ∀ a, ∃ t, TransformsTapes I
    (fun inp ws => inp = enc a ∧ ws = fun _ => [])
    (fun _ _ ws' e => ws' = boundary (start a) (detFlagWord (M.pdaOp (start a))) ∧ e = [])
    t (c * S a)
  pass_spec : ∀ a s st, M.Reachable (enc a) (start a) s st → M.halted s = false →
    ∀ fl, fl.length ≤ 3 → ∃ t, TransformsTapes (P st.head?)
      (fun inp ws => inp = enc a ∧ ws = boundary s fl)
      (fun _ _ ws' e =>
        let s' := M.next (s, (enc a)[M.query s]?, st.head?)
        ws' = boundary s' (detFlagWord (M.pdaOp s')) ∧ e = []) t (c * S a)
  final_spec : ∀ a s st, M.Reachable (enc a) (start a) s st → ∀ fl, fl.length ≤ 3 → ∃ t,
    TransformsTapes F (fun inp ws => inp = enc a ∧ ws = boundary s fl)
      (fun _ _ _ e => e = [M.accept s]) t (c * S a)

private theorem detPda_smash_win {k : ℕ} {SI SF : Type} {SP : Option (Option Bool) → Type}
    {I : MultiTapeTM k Bool SI} {P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t)}
    {F : MultiTapeTM k Bool SF} {C : Fin k} {input : List Bool} {W : ℕ}
    (p₁ p₂ : (detPdaMachine I P F C).RunPath input) (heq : p₁.last = p₂.head)
    (h₁ : ∀ c ∈ p₁, ∀ i, c.tapes.workTapePos i ∈ window W)
    (h₂ : ∀ c ∈ p₂, ∀ i, c.tapes.workTapePos i ∈ window W) :
    ∀ c ∈ p₁.smash p₂ heq, ∀ i, c.tapes.workTapePos i ∈ window W := by
  intro c hc i
  rcases hc with ⟨j, rfl⟩
  refine j.addCases (m := p₁.length) (n := p₂.length + 1) ?_ ?_
  · intro j₁
    have he : (p₁.smash p₂ heq) (Fin.castAdd (p₂.length + 1) j₁) = p₁ j₁.castSucc := by
      dsimp only [RelSeries.smash]
      exact Fin.addCases_left j₁
    rw [he]
    exact h₁ _ ⟨j₁.castSucc, rfl⟩ i
  · intro j₂
    have he : (p₁.smash p₂ heq) (Fin.natAdd p₁.length j₂) = p₂ j₂ := by
      dsimp only [RelSeries.smash]
      exact Fin.addCases_right j₂
    rw [he]
    exact h₂ _ ⟨j₂, rfl⟩ i

private theorem detPda_lift_transforms {k : ℕ} {SI SF S : Type} {SP : Option (Option Bool) → Type}
    {I : MultiTapeTM k Bool SI} {P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t)}
    {F : MultiTapeTM k Bool SF} {C : Fin k} {D : MultiTapeTM k Bool S}
    {input : List Bool} {ws : Fin k → List Bool} {st : List (Option Bool)} {t s W : ℕ}
    {Pr : List Bool → (Fin k → List Bool) → Prop}
    {Q : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    (φ : Option S → Option (DetPdaState SI SP SF))
    (hstep : ∀ c : Turing.Cfg k Bool S input, ¬c.Halted →
      (detPdaMachine I P F C).Step ⟨c.mapState φ, st⟩ ⟨(D.step c).mapState φ, st⟩)
    (htr : TransformsTapes D Pr Q t s) (hpre : Pr input ws) (hsW : s ≤ W) :
    ∃ (ws' : Fin k → List Bool) (e' : List Bool) (p : (detPdaMachine I P F C).RunPath input),
      Q input ws ws' e' ∧
      p.head = ⟨wordsCfg input (φ (some D.q₀)) ws [], st⟩ ∧
      p.last = ⟨wordsCfg input (φ none) ws' e', st⟩ ∧
      ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window W := by
  obtain ⟨ws', e', hQ, q₀, hq₀h, hq₀l, -, hq₀s⟩ := htr input ws [] hpre
  obtain ⟨q, hqh, hql, -, hqmem⟩ := q₀.exists_running (by rw [hq₀l]; rfl)
  obtain ⟨p, hph, hpl, hppos⟩ := detPda_lift_routine I P F C φ hstep q
  refine ⟨ws', e', p, hQ, ?_, ?_, ?_⟩
  · rw [hph, hqh, hq₀h, mapState_wordsCfg]
  · rw [hpl, hql, hq₀l, mapState_wordsCfg, List.nil_append]
  · have hw := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hq₀h]) hq₀s
    intro c hc i
    obtain ⟨c₀, hc₀, hpos⟩ := hppos c hc
    rw [hpos]
    exact mem_window.mpr ((mem_window.mp (hw c₀ (hqmem c₀ hc₀) i)).trans (by exact_mod_cast hsW))

private theorem detPda_run_one_pass {α σ : Type}
    {M : DetPushdownQueryMachine σ} {start : α → σ} {enc : α ↪ List Bool} {S : α → ℕ}
    (R : DetPdaRoutines M start enc S) (a : α) (N m : ℕ) (_hm : m < N)
    (hvp : M.halted (M.run (enc a) m (start a) []).1 = false ∧
      (M.pdaOp (M.next ((M.run (enc a) m (start a) []).1,
          (enc a)[M.query (M.run (enc a) m (start a) []).1]?,
          (M.run (enc a) m (start a) []).2.head?)) = .pop →
        (M.run (enc a) m (start a) []).2 ≠ []))
    (hnext_halt : m + 1 = N → M.halted (M.run (enc a) (m + 1) (start a) []).1 = true)
    (hnext_live : m + 1 ≠ N → M.halted (M.run (enc a) (m + 1) (start a) []).1 = false) :
    let rm := M.run (enc a) m (start a) []
    let rm1 := M.run (enc a) (m + 1) (start a) []
    ∃ p : (detPdaMachine R.I R.P R.F R.C).RunPath (enc a),
      p.head = ⟨wordsCfg (enc a) (some .dispatch)
        (R.boundary rm.1 (detFlagWord (M.pdaOp rm.1))) [], rm.2⟩ ∧
      p.last = (if m + 1 = N then
          ⟨wordsCfg (enc a) (some (.finish R.F.q₀))
            (R.boundary rm1.1 (detFlagWord (M.pdaOp rm1.1))) [], rm1.2⟩
        else
          ⟨wordsCfg (enc a) (some .dispatch)
            (R.boundary rm1.1 (detFlagWord (M.pdaOp rm1.1))) [], rm1.2⟩) ∧
      ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window (max (R.c * S a) 2) := by
  intro rm rm1
  set W := max (R.c * S a) 2
  have hdisp := detPdaStep_dispatch R.I R.P R.F R.C (input := enc a)
    (R.boundary rm.1 (detFlagWord (M.pdaOp rm.1))) [] rm.2
  obtain ⟨tP, hP⟩ := R.pass_spec a rm.1 rm.2 ⟨m, rfl⟩ hvp.1 _ (detFlagWord_length_le _)
  obtain ⟨wsP, eP, pP, ⟨hwsP, rfl⟩, hpPh, hpPl, hpP_win⟩ :=
    detPda_lift_transforms (detPassMap rm.2.head?)
      (fun c hc => detPdaStep_pass R.I R.P R.F R.C rm.2.head? c hc rm.2)
      hP ⟨rfl, rfl⟩ (le_max_left _ _)
  set s' := M.next (rm.1, (enc a)[M.query rm.1]?, rm.2.head?)
  have hrm1 : rm1 = (s', detPdaApply (M.pdaOp s') rm.2) := by
    dsimp only [rm1]
    rw [M.run_add]
    simp [DetPushdownQueryMachine.run, DetPushdownQueryMachine.step, hvp.1, rm, s']
  obtain ⟨pChk, hpChkh, hpChkl, hpChkw⟩ := detPdaRun_check R.I R.P R.F R.C
    (R.boundary s' (detFlagWord (M.pdaOp s'))) [] rm.2 (M.pdaOp s') (R.boundary_flag _ _) hvp.2
  have hpPh' : pP.head = ⟨wordsCfg (enc a) (some (.pass rm.2.head? (R.P rm.2.head?).q₀))
      (R.boundary rm.1 (detFlagWord (M.pdaOp rm.1))) [], rm.2⟩ := by
    simpa [detPassMap] using hpPh
  have hpPl' : pP.last = pChk.head := by
    rw [hpPl, hwsP, hpChkh]
    rfl
  let pDisp : (detPdaMachine R.I R.P R.F R.C).RunPath (enc a) :=
    ⟨1, ![⟨wordsCfg (enc a) (some .dispatch)
      (R.boundary rm.1 (detFlagWord (M.pdaOp rm.1))) [], rm.2⟩, pP.head],
      fun i => by
        fin_cases i
        exact hpPh' ▸ hdisp⟩
  have hpDisp_win : ∀ c ∈ pDisp, ∀ i, c.tapes.workTapePos i ∈ window W := by
    intro c ⟨j, hj⟩ i
    rw [← hj]
    fin_cases j
    · simp [pDisp, wordsCfg, mem_window]
    · exact hpP_win _ pP.head_mem i
  have hlink : pDisp.last = pP.head := by simp [pDisp, RelSeries.last, Fin.last]
  let pStep1 := pDisp.smash pP hlink
  have hpStep1_win := detPda_smash_win pDisp pP hlink hpDisp_win hpP_win
  have hlink2 : pStep1.last = pChk.head := by
    dsimp only [pStep1]
    rw [RelSeries.last_smash]
    exact hpPl'
  refine ⟨pStep1.smash pChk hlink2,
    by
      dsimp only [pStep1]
      rw [RelSeries.head_smash, RelSeries.head_smash]
      rfl,
    ?_,
    detPda_smash_win pStep1 pChk hlink2 hpStep1_win fun c hc i =>
      mem_window.mpr ((mem_window.mp (hpChkw c hc i)).trans
        (by exact_mod_cast le_max_right (R.c * S a) 2))⟩
  rw [RelSeries.last_smash, hpChkl, hrm1]
  by_cases hdone : m + 1 = N
  · have hhalt' : M.pdaOp s' = .halt := by
      have h := hnext_halt hdone
      rw [show M.run (enc a) (m + 1) (start a) [] =
          (s', detPdaApply (M.pdaOp s') rm.2) from hrm1] at h
      simpa [DetPushdownQueryMachine.halted] using h
    simp [hdone, hhalt', detPdaApply]
  · have hlive' : M.pdaOp s' ≠ .halt := by
      have h := hnext_live hdone
      rw [show M.run (enc a) (m + 1) (start a) [] =
          (s', detPdaApply (M.pdaOp s') rm.2) from hrm1] at h
      simpa [DetPushdownQueryMachine.halted] using h
    simp [hdone, hlive']

private theorem detPdaRoutines_exists_haltingPath {α σ : Type}
    {M : DetPushdownQueryMachine σ} {start : α → σ} {enc : α ↪ List Bool} {S : α → ℕ}
    (R : DetPdaRoutines M start enc S) (a : α) (N : ℕ)
    (hinit : M.pdaOp (start a) = .stay)
    (hvp : ∀ i < N, M.halted (M.run (enc a) i (start a) []).1 = false ∧
      (M.pdaOp (M.next ((M.run (enc a) i (start a) []).1,
          (enc a)[M.query (M.run (enc a) i (start a) []).1]?,
          (M.run (enc a) i (start a) []).2.head?)) = .pop →
        (M.run (enc a) i (start a) []).2 ≠ []))
    (hhalt : M.halted (M.run (enc a) N (start a) []).1 = true) :
    ∃ q : (detPdaMachine R.I R.P R.F R.C).ComputationPath (enc a),
      q.last.Halted ∧ q.space ≤ R.k * (2 * max (R.c * S a) 2 + 1) ∧
      q.last.tapes.output = [M.accept (M.run (enc a) N (start a) []).1] := by
  let mach := detPdaMachine R.I R.P R.F R.C
  set W := max (R.c * S a) 2
  obtain ⟨tI, hI⟩ := R.initial_spec a
  obtain ⟨wsI, eI, pI, ⟨rfl, rfl⟩, hpIh, hpIl, hpI_win⟩ :=
    detPda_lift_transforms detInitMap
      (fun c hc => detPdaStep_init R.I R.P R.F R.C c hc []) hI ⟨rfl, rfl⟩ (le_max_left _ _)
  obtain ⟨pChk0, hpChk0h, hpChk0l, hpChk0w⟩ := detPdaRun_check R.I R.P R.F R.C
    (R.boundary (start a) (detFlagWord (M.pdaOp (start a)))) [] [] (M.pdaOp (start a))
    (R.boundary_flag _ _) (by rw [hinit]; decide)
  have hpIl_eq : pI.last = pChk0.head := by
    rw [hpIl, hpChk0h]
    rfl
  have hpChk0l_eq : pChk0.last =
      ⟨wordsCfg (enc a) (some .dispatch) (R.boundary (start a) (detFlagWord .stay)) [], []⟩ := by
    rw [hpChk0l]
    simp [hinit, detPdaApply]
  have hpasses : ∀ m ≤ N,
      let r_m := M.run (enc a) m (start a) []
      ∃ p : mach.RunPath (enc a),
        p.head = ⟨wordsCfg (enc a) (some .dispatch)
          (R.boundary (start a) (detFlagWord .stay)) [], []⟩ ∧
        p.last = (if m = N then
            ⟨wordsCfg (enc a) (some (.finish R.F.q₀))
              (R.boundary r_m.1 (detFlagWord (M.pdaOp r_m.1))) [], r_m.2⟩
          else
            ⟨wordsCfg (enc a) (some .dispatch)
              (R.boundary r_m.1 (detFlagWord (M.pdaOp r_m.1))) [], r_m.2⟩) ∧
        ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window W := by
    intro m
    induction m with
    | zero =>
      intro _
      by_cases h0N : 0 = N
      · subst h0N
        have h1 : M.halted (start a) = true := hhalt
        simp [DetPushdownQueryMachine.halted, hinit] at h1
      · refine ⟨RelSeries.singleton _ _, rfl, ?_, fun c ⟨j, hj⟩ i => ?_⟩
        · simp [h0N, DetPushdownQueryMachine.run, hinit]
        · rw [← hj]
          fin_cases j
          simp [RelSeries.singleton, wordsCfg, mem_window]
    | succ m ihm =>
      intro hm
      obtain ⟨pPre, hpPreh, hpPrel, hpPrew⟩ := ihm (by omega)
      have hm_ne : m ≠ N := by omega
      simp only [hm_ne, ↓reduceIte] at hpPrel
      obtain ⟨pStep, hpSteph, hpStepl, hpStepw⟩ := detPda_run_one_pass R a N m (by omega)
        (hvp m (by omega)) (fun h => h ▸ hhalt) (fun h => (hvp (m + 1) (by omega)).1)
      exact ⟨pPre.smash pStep (hpPrel.trans hpSteph.symm),
        by rw [RelSeries.head_smash, hpPreh], by rw [RelSeries.last_smash, hpStepl],
        detPda_smash_win pPre pStep _ hpPrew hpStepw⟩
  obtain ⟨pMid, hpMidh, hpMidl, hpMidw⟩ := hpasses N le_rfl
  simp only [↓reduceIte] at hpMidl
  set rN := M.run (enc a) N (start a) []
  obtain ⟨tF, hF⟩ := R.final_spec a rN.1 rN.2 ⟨N, rfl⟩ _ (detFlagWord_length_le _)
  obtain ⟨wsF, eF, pF, rfl, hpFh, hpFl, hpF_win⟩ :=
    detPda_lift_transforms detFinishMap
      (fun c hc => detPdaStep_finish R.I R.P R.F R.C c hc rN.2) hF ⟨rfl, rfl⟩ (le_max_left _ _)
  let p01 := pI.smash pChk0 hpIl_eq
  have h012 : p01.last = pMid.head := by simpa [p01, hpChk0l_eq] using hpMidh.symm
  let p012 := p01.smash pMid h012
  have hAll : p012.last = pF.head := by simpa [p012, hpMidl, detFinishMap] using hpFh.symm
  let pAll := p012.smash pF hAll
  have hp01_win := detPda_smash_win pI pChk0 hpIl_eq hpI_win fun c hc i =>
    mem_window.mpr ((mem_window.mp (hpChk0w c hc i)).trans
      (by exact_mod_cast le_max_right (R.c * S a) 2))
  have hpAll_win := detPda_smash_win p012 pF hAll
    (detPda_smash_win p01 pMid h012 hp01_win hpMidw) hpF_win
  have hpAll_head : pAll.head = mach.initCfg (enc a) := by
    rw [RelSeries.head_smash, RelSeries.head_smash, RelSeries.head_smash, hpIh]
    refine AuxPDA.Cfg.ext ?_ rfl
    simp [mach, detPdaMachine, detInitMap, AuxPDA.initCfg, AuxPDA.Cfg.init, wordsCfg,
      Turing.Cfg.init]
  have hpAll_last : pAll.last = ⟨wordsCfg (enc a) none wsF [M.accept rN.1], rN.2⟩ := by
    rw [RelSeries.last_smash, hpFl]
    rfl
  refine ⟨⟨pAll, hpAll_head⟩, by rw [hpAll_last]; rfl, ?_, by rw [hpAll_last]; rfl⟩
  calc (⟨pAll, hpAll_head⟩ : mach.ComputationPath (enc a)).space
      = ∑ i : Fin R.k, (AuxPDA.RunPath.visitedByTapeHead pAll i).card := rfl
    _ ≤ ∑ _ : Fin R.k, (window W).card := Finset.sum_le_sum fun i _ =>
        Finset.card_le_card fun z hz => by
          obtain ⟨c, hc, rfl⟩ := (AuxPDA.RunPath.mem_visitedByTapeHead pAll).mp hz
          exact hpAll_win c hc i
    _ = R.k * (2 * W + 1) := by simp [card_window]

private noncomputable def encDetPdaOp : DetPdaOp ↪ List Bool :=
  encFinite DetPdaOp

/-- Single pass-step tape transformation for `exists_detPdaRoutines`. -/
private theorem detPdaPass_transforms {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {M : DetPushdownQueryMachine σ} {m kE kN kPE kPN kC : ℕ}
    {SE SN SPE SPN SC : Type}
    {tmE : MultiTapeTM kE Bool SE} {tmN : MultiTapeTM kN Bool SN}
    {tmPE : MultiTapeTM kPE Bool SPE} {tmPN : MultiTapeTM kPN Bool SPN}
    {tmC : MultiTapeTM kC Bool SC}
    {V N W C : Fin (m + 4)} (hVN : V ≠ N) (hVW : V ≠ W) (hNW : N ≠ W) (hVC : V ≠ C)
    {eE : Fin (kE + 2) ↪ Fin (m + 4)} {eN : Fin (kN + 3) ↪ Fin (m + 4)}
    {ePE : Fin (kPE + 2) ↪ Fin (m + 4)} {ePN : Fin (kPN + 3) ↪ Fin (m + 4)}
    {eC : Fin (kC + 3) ↪ Fin (m + 4)}
    {tE sE tN sN : PassState σ × Bool → ℕ} {tPE sPE tPN sPN tC sC : PassState σ → ℕ}
    {L U G Sa : ℕ} {top : Option (Option Bool)} {a : α} {s : σ} {fl : List Bool}
    (hL1 : 1 ≤ L) (hsmall : 100 * (L + 1) + m ≤ U)
    (hG : 1000 * (m + 5) * U ≤ G * Sa)
    (hE₀ : ∀ p : PassState σ × Bool,
      ((tmE.inputFromWord true).extendTapes eE).TransformsTapes
        (fun _ ws => ws = Function.update (fun _ => []) V (encProd (encPass encS) encBool p))
        (fun _ ws ws' e => ws' = ws ∧ e = []) (tE p) (sE p))
    (hN₀ : ∀ p : PassState σ × Bool,
      ((tmN.onWords true).extendTapes eN).TransformsTapes
        (fun _ ws => ws = Function.update (fun _ => []) V (encProd (encPass encS) encBool p))
        (fun _ ws ws' e =>
          ws' = Function.update ws N (delimit (encPass encS (passNext (M.toQM none) p))) ∧
            e = []) (tN p) (sN p))
    (hPE₀ : ∀ p : PassState σ,
      ((tmPE.inputFromWord true).extendTapes ePE).TransformsTapes
        (fun _ ws => ws = Function.update (fun _ => []) V (delimit (encPass encS p)))
        (fun _ ws ws' e => ws' = ws ∧ e = []) (tPE p) (sPE p))
    (hPN₀ : ∀ p : PassState σ,
      ((tmPN.onWords true).extendTapes ePN).TransformsTapes
        (fun _ ws => ws = Function.update (fun _ => []) V (delimit (encPass encS p)))
        (fun _ ws ws' e =>
          ws' = Function.update ws N (delimit (encPass encS (passEnd (M.toQM top) p))) ∧ e = [])
        (tPN p) (sPN p))
    (hC₀ : ∀ p : PassState σ,
      ((tmC.onWords true).extendTapes eC).TransformsTapes
        (fun _ ws => ws = Function.update (fun _ => []) V (delimit (encPass encS p)))
        (fun _ ws ws' e => ws' = Function.update ws C (detFlagWord (M.pdaOp p.1)) ∧ e = [])
        (tC p) (sC p))
    (hlive : M.halted s = false) (hfl : fl.length ≤ 3)
    (hq : ∀ j ≤ (enc a).length,
      (encPass encS (streamState ((s, 0, none) : PassState σ)
        (passNext (M.toQM none)) (enc a) j)).length ≤ L)
    (hq' : (encPass encS ((M.next (s, (enc a)[M.query s]?, top), 0, none) :
        PassState σ)).length ≤ L)
    (hsE_le : ∀ j (hj : j < (enc a).length),
      sE (streamState ((s, 0, none) : PassState σ) (passNext (M.toQM none)) (enc a) j,
        (enc a)[j]) ≤ 3 * U + 4 * L + 2 * (m + 4) + 12)
    (hsN_le : ∀ j (hj : j < (enc a).length),
      sN (streamState ((s, 0, none) : PassState σ) (passNext (M.toQM none)) (enc a) j,
        (enc a)[j]) ≤ 10 * U + 12 * L + 5 * (m + 4) + 28)
    (hsPE_le : sPE (streamState ((s, 0, none) : PassState σ) (passNext (M.toQM none)) (enc a)
        (enc a).length) ≤ 10 * U + 4 * L + 3 * (m + 4) + 12)
    (hsPN_le : sPN (streamState ((s, 0, none) : PassState σ) (passNext (M.toQM none)) (enc a)
        (enc a).length) ≤ 30 * U + 4 * (m + 4) + 20)
    (hsC_le : sC ((M.next (s, (enc a)[M.query s]?, top), 0, none) : PassState σ) ≤
        30 * U + 4 * (m + 4) + 20) :
    ∃ t, TransformsTapes
      (passTM (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
        ((tmE.inputFromWord true).extendTapes eE) ((tmN.onWords true).extendTapes eN)
        ((tmPE.inputFromWord true).extendTapes ePE) ((tmPN.onWords true).extendTapes ePN)
        ((tmC.onWords true).extendTapes eC) V N W C hVN hVW hNW)
      (fun inp ws => inp = enc a ∧
        ws = passTapes V C (delimit (encPass encS ((s, 0, none) : PassState σ))) fl)
      (fun _ _ ws' e =>
        let s' := M.next (s, (enc a)[M.query s]?, top)
        ws' = passTapes V C (delimit (encPass encS ((s', 0, none) : PassState σ)))
          (detFlagWord (M.pdaOp s')) ∧ e = [])
      t (G * Sa) := by
  let q (j : ℕ) := streamState ((s, 0, none) : PassState σ) (passNext (M.toQM none)) (enc a) j
  let s' := M.next (s, (enc a)[M.query s]?, top)
  let q' : PassState σ := (s', 0, none)
  have hend : passEnd (M.toQM top) (q (enc a).length) = q' := by
    have hst := QueryMachine.Simulation.streamState_passNext_length (M.toQM none) (enc a) s
    dsimp only [q]; rw [hst]
    simp [passEnd, QueryMachine.read, DetPushdownQueryMachine.toQM, hlive, s', q']
  have hqn := hq (enc a).length le_rfl
  obtain ⟨T, hT_eq⟩ : ∃ T, T = ∑ j ∈ Finset.range (enc a).length,
      (tE (q j, (enc a).getD j false) + tN (q j, (enc a).getD j false)) := ⟨_, rfl⟩
  have hT (j : ℕ) (hj : j < (enc a).length) :
      tE (q j, (enc a)[j]) + tN (q j, (enc a)[j]) ≤ T := by
    rw [hT_eq, ← List.getD_eq_getElem _ false hj]
    exact Finset.single_le_sum
      (f := fun j => tE (q j, (enc a).getD j false) + tN (q j, (enc a).getD j false))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  clear hT_eq
  have hloop := transformsTapesAt_streamLoop_encoded
    (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
    (fun bit => [bit]) (fun _ => List.cons_ne_nil _ _)
    (fun bit rest => by simp [InputReader.read]) hVN hVW hNW
    ((s, 0, none) : PassState σ) (enc a) (passNext (M.toQM none))
    (fun _ => ([] : List Bool)) hE₀ hN₀
    (roundCost := fun _ => T + 4 * U)
    (sMax := 13 * U + 16 * L + 7 * (m + 4) + 40) (lMax := L)
    (fun j hj => by
      have ht := hT j hj; have h₀ := hq j hj.le; have h₁ := hq (j + 1) hj
      dsimp only [q] at ht h₀ h₁
      simp only [encBool_apply, List.length_singleton]
      linarith only [ht, h₀, h₁, hsmall])
    (fun j hj => by linarith only [hsE_le j hj, hsN_le j hj])
    hq (fun _ _ => by simp only [encBool_apply, List.length_singleton]; exact hL1)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, List.flatMap_singleton'] at hloop
  have hloop' := hloop.imp (fun _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) le_rfl
    (Nat.add_le_add_right
      (Nat.mul_le_mul_left (2 * (m + 4)) (by linarith only [hsmall] : _ ≤ 100 * U)) _)
  have hEe := (hPE₀ (q (enc a).length)).imp (fun _ _ h => h) (fun _ _ _ _ _ h => h) le_rfl hsPE_le
  have hNe := (hPN₀ (q (enc a).length)).imp (fun _ _ h => h)
    (fun _ _ _ _ _ h => by simpa only [hend] using h) le_rfl hsPN_le
  have hCm := (hC₀ q').imp (fun _ _ h => h) (fun _ _ _ _ _ h => h) le_rfl hsC_le
  have h := transformsTapes_passTM hVN hVW hNW hVC (enc a)
    (delimit (encPass encS ((s, 0, none) : PassState σ)))
    (delimit (encPass encS (q (enc a).length))) [] []
    (delimit (encPass encS q')) fl (detFlagWord (M.pdaOp s'))
    (by simpa only [streamEmit_const_nil] using hloop') hEe hNe hCm
  refine ⟨_, h.imp (fun _ _ h => h) (fun _ _ _ _ _ h => by simpa only [List.nil_append] using h)
    le_rfl (le_trans ?_ hG)⟩
  have hMU : 2 * (m + 4) * (100 * U) + 200 * U ≤ 1000 * (m + 5) * U := by
    have heq : 2 * (m + 4) * (100 * U) + 200 * U = (200 * m + 1000) * U := by ring
    exact heq ▸ Nat.mul_le_mul_right _ (by omega)
  have h0 := hq 0 (Nat.zero_le _)
  have hfl' := detFlagWord_length_le (M.pdaOp s')
  simp only [length_delimit]
  linarith only [hMU, hsmall, h0, hqn, hq', hfl, hfl']

/-- Compiled un-embedded subroutines for `exists_detPdaRoutines`. -/
private structure DetPdaRawTMs {α σ : Type} (M : DetPushdownQueryMachine σ) (start : α → σ)
    (enc : α ↪ List Bool) (encS : σ ↪ List Bool) (S : α → ℕ) where
  kI : ℕ
  SI : Type
  finiteI : Finite SI
  tmI : MultiTapeTM kI Bool SI
  cI : ℕ
  cfr : ℕ
  cI' : ℕ
  TI : α → ℕ
  htmI : tmI.ComputesFunTidilyInTimeAndSpace enc (encDelimited (encPass encS))
    (id ∘ fun a => ((start a, 0, none) : PassState σ))
    (fun a => cI * (TI a + 1) + cfr * ((encPass encS (start a, 0, none)).length + 1) +
      cI' * ((encPass encS (start a, 0, none)).length + 1))
    (fun a => cI * (S a + 1) + cfr * ((encPass encS (start a, 0, none)).length + 1) +
      cI' * ((encPass encS (start a, 0, none)).length + 1))
  kE : ℕ
  SE : Type
  finiteE : Finite SE
  tmE : MultiTapeTM kE Bool SE
  cE : ℕ
  htmE : tmE.ComputesFunTidilyInTimeAndSpace (encProd (encPass encS) encBool) encBits
    (Function.const (PassState σ × Bool) []) (fun _ => 2 * cE + 2) (fun _ => 0)
  kN : ℕ
  SN : Type
  finiteN : Finite SN
  tmN : MultiTapeTM kN Bool SN
  cN : ℕ
  cN' : ℕ
  TN : PassState σ × Bool → ℕ
  htmN : tmN.ComputesFunTidilyInTimeAndSpace (encProd (encPass encS) encBool)
    (encDelimited (encPass encS)) (id ∘ passNext (M.toQM none))
    (fun a => cN * (TN a + 1) + cfr * ((encPass encS (passNext (M.toQM none) a)).length + 1) +
      cN' * ((encPass encS (passNext (M.toQM none) a)).length + 1))
    (fun a => cN * ((encProd (encPass encS) encBool a).length + 1) +
      cfr * ((encPass encS (passNext (M.toQM none) a)).length + 1) +
      cN' * ((encPass encS (passNext (M.toQM none) a)).length + 1))
  kF : ℕ
  SF : Type
  finiteF : Finite SF
  tmF : MultiTapeTM kF Bool SF
  cuf : ℕ
  cF : ℕ
  cF' : ℕ
  TF : PassState σ → ℕ
  htmF : tmF.ComputesFunTidilyInTimeAndSpace (encDelimited (encPass encS)) encBits
    (passFinish (M.toQM none) ∘ id)
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) + cF * (TF (id a) + 1) +
      cF' * ((encPass encS (id a)).length + 1))
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) +
      cF * ((encPass encS (id a)).length + 1) + cF' * ((encPass encS (id a)).length + 1))
  kPE : ℕ
  SPE : Type
  finitePE : Finite SPE
  tmPE : MultiTapeTM kPE Bool SPE
  cPE : ℕ
  cPE' : ℕ
  htmPE : tmPE.ComputesFunTidilyInTimeAndSpace (encDelimited (encPass encS)) encBits
    (Function.const (PassState σ) [] ∘ id)
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) + (2 * cPE + 2) +
      cPE' * ((encPass encS (id a)).length + 1))
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) + 0 +
      cPE' * ((encPass encS (id a)).length + 1))
  kPN : Option (Option Bool) → ℕ
  SPN : Option (Option Bool) → Type
  finitePN : ∀ t, Finite (SPN t)
  tmPN : ∀ t, MultiTapeTM (kPN t) Bool (SPN t)
  cPN : Option (Option Bool) → ℕ
  cPN₁ : Option (Option Bool) → ℕ
  cPN' : Option (Option Bool) → ℕ
  TPN : Option (Option Bool) → PassState σ → ℕ
  htmPN : ∀ t, (tmPN t).ComputesFunTidilyInTimeAndSpace (encDelimited (encPass encS))
    (encDelimited (encPass encS)) (id ∘ passEnd (M.toQM t) ∘ id)
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) + cPN t * (TPN t (id a) + 1) +
      cPN₁ t * ((encPass encS (id a)).length + 1) +
      cfr * ((encPass encS ((passEnd (M.toQM t) ∘ id) a)).length + 1) +
      cPN' t * ((encPass encS ((passEnd (M.toQM t) ∘ id) a)).length + 1))
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) +
      cPN t * ((encPass encS (id a)).length + 1) + cPN₁ t * ((encPass encS (id a)).length + 1) +
      cfr * ((encPass encS ((passEnd (M.toQM t) ∘ id) a)).length + 1) +
      cPN' t * ((encPass encS ((passEnd (M.toQM t) ∘ id) a)).length + 1))
  kC : ℕ
  SC : Type
  finiteC : Finite SC
  tmC : MultiTapeTM kC Bool SC
  cC : ℕ
  cC' : ℕ
  TC : PassState σ → ℕ
  htmC : tmC.ComputesFunTidilyInTimeAndSpace (encDelimited (encPass encS)) encBits
    ((fun a : PassState σ => detFlagWord (M.pdaOp a.1)) ∘ id)
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) + cC * (TC (id a) + 1) +
      cC' * ((encPass encS (id a)).length + 1))
    (fun a => cuf * ((encDelimited (encPass encS) a).length + 1) +
      cC * ((encPass encS (id a)).length + 1) + cC' * ((encPass encS (id a)).length + 1))

private theorem compile_detPdaRawTMs {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : DetPushdownQueryMachine σ)
    (hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length)
    (hnext : ∀ top : Option (Option Bool),
      ComputableInSpace (fun p : σ × Option Bool => M.next (p.1, p.2, top))
        (encProd encS (encSilentOption encBool)) encS
        fun p => (encProd encS (encSilentOption encBool) p).length)
    (hpdaOp : ComputableInSpace M.pdaOp encS encDetPdaOp fun s => (encS s).length)
    (haccept : ComputableInSpace M.accept encS encBool fun s => (encS s).length)
    (start : α → σ) (S : α → ℕ) (hstart : ComputableInSpace start enc encS S) :
    Nonempty (DetPdaRawTMs M start enc encS S) := by
  have hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length :=
    (budget_finite (encC := encBool) (fun a : DetPdaOp => decide (a = .halt)) hpdaOp).of_enc_eq
      fun _ => rfl
  have hflag : ComputableInSpace (fun p : PassState σ => detFlagWord (M.pdaOp p.1))
      (encPass encS) encBits fun p => (encPass encS p).length :=
    budget_finite (encC := encBits) detFlagWord (budget_comp_linear hpdaOp (.fst _ _))
  have hstart' : ComputableInSpace (fun a => ((start a, 0, none) : PassState σ)) enc
      (encPass encS) S :=
    (hstart.prod ((ComputableInSpace.constZero 0).prod (.constZero none))).mono_le fun _ => le_rfl
  obtain ⟨TI, cI, hI, -⟩ := Internal.NormalForm.space hstart'
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_const
    (encIn := encProd (encPass encS) encBool) (encOut := encBits) ([] : List Bool)
  obtain ⟨cPE, hPE⟩ := computableInTimeAndSpace_of_const
    (encIn := encPass encS) (encOut := encBits) ([] : List Bool)
  obtain ⟨TN, cN, hN, -⟩ := Internal.NormalForm.space
    (QueryMachine.Simulation.passNext_inSpace (M' := M.toQM none) hquery)
  choose TPN cPN hPN _ using fun t : Option (Option Bool) =>
    Internal.NormalForm.space
      (QueryMachine.Simulation.passEnd_inSpace (M' := M.toQM t) (hnext t) hhalted)
  obtain ⟨TC, cC, hC, -⟩ := Internal.NormalForm.space hflag
  obtain ⟨TF, cF, hF, -⟩ := Internal.NormalForm.space
    (QueryMachine.Simulation.passFinish_inSpace (M' := M.toQM none)
      (haccept.of_enc_eq fun _ => rfl))
  obtain ⟨cfr, hfr⟩ := Internal.NormalForm.linear <| ComputableInDegree.of_delimit (f := id)
    (encIn := encPass encS) (encMid := encDelimited (encPass encS)) fun _ => rfl
  obtain ⟨cuf, huf⟩ := Internal.NormalForm.linear <| ComputableInDegree.of_undelimit (f := id)
    (encIn := encDelimited (encPass encS)) (encMid := encPass encS) fun s => by simp
  obtain ⟨cI', hI'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hfr hI
  obtain ⟨cN', hN'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hfr hN
  obtain ⟨cF', hF'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hF huf
  obtain ⟨cPE', hPE'⟩ := ComputableTidilyInTimeAndSpace.comp_linear
    (ComputableInTimeAndSpace.computableTidilyInTimeAndSpace hPE) huf
  choose cPN₁ hPN₁ using fun t => ComputableTidilyInTimeAndSpace.comp_linear (hPN t) huf
  choose cPN' hPN' using fun t => ComputableTidilyInTimeAndSpace.comp_linear hfr (hPN₁ t)
  obtain ⟨cC', hC'⟩ := ComputableTidilyInTimeAndSpace.comp_linear hC huf
  obtain ⟨kI, SI, hfinI, tmI, htmI⟩ := hI'
  obtain ⟨kE, SE, hfinE, tmE, htmE⟩ := (ComputableInTimeAndSpace.computableTidilyInTimeAndSpace hE)
  obtain ⟨kN, SN, hfinN, tmN, htmN⟩ := hN'
  obtain ⟨kF, SF, hfinF, tmF, htmF⟩ := hF'
  obtain ⟨kPE, SPE, hfinPE, tmPE, htmPE⟩ := hPE'
  choose kPN SPN hfinPN tmPN htmPN using hPN'
  obtain ⟨kC, SC, hfinC, tmC, htmC⟩ := hC'
  exact ⟨{
    kI, SI, finiteI := hfinI, tmI, cI, cfr, cI', TI, htmI
    kE, SE, finiteE := hfinE, tmE, cE, htmE
    kN, SN, finiteN := hfinN, tmN, cN, cN', TN, htmN
    kF, SF, finiteF := hfinF, tmF, cuf, cF, cF', TF, htmF
    kPE, SPE, finitePE := hfinPE, tmPE, cPE, cPE', htmPE
    kPN, SPN, finitePN := hfinPN, tmPN, cPN, cPN₁, cPN', TPN, htmPN
    kC, SC, finiteC := hfinC, tmC, cC, cC', TC, htmC }⟩

/-- Tape-embedded subroutines with unified space parameters `D, L, U, G`. -/
private structure DetPdaEmbeddedTMs {α σ : Type} (M : DetPushdownQueryMachine σ) (start : α → σ)
    (enc : α ↪ List Bool) (encS : σ ↪ List Bool) (S : α → ℕ) where
  raw : DetPdaRawTMs M start enc encS S
  cS : ℕ
  m : ℕ
  V : Fin (m + 4)
  N : Fin (m + 4)
  W : Fin (m + 4)
  C : Fin (m + 4)
  hVN : V ≠ N
  hVW : V ≠ W
  hNW : N ≠ W
  hVC : V ≠ C
  eI : Fin (raw.kI + 1) ↪ Fin (m + 4)
  eE : Fin (raw.kE + 2) ↪ Fin (m + 4)
  eN : Fin (raw.kN + 3) ↪ Fin (m + 4)
  eF : Fin (raw.kF + 2) ↪ Fin (m + 4)
  ePE : Fin (raw.kPE + 2) ↪ Fin (m + 4)
  ePN : ∀ t, Fin (raw.kPN t + 3) ↪ Fin (m + 4)
  eC : Fin (raw.kC + 3) ↪ Fin (m + 4)
  heI : eI (Fin.last raw.kI) = V
  heE : eE (Fin.natAdd raw.kE (0 : Fin 2)) = V
  heN : eN (Fin.natAdd (raw.kN + 1) (0 : Fin 2)) = V
  heN' : eN ((Fin.last raw.kN).castAdd 2) = N
  heF : eF (Fin.natAdd raw.kF (0 : Fin 2)) = V
  hePE : ePE (Fin.natAdd raw.kPE (0 : Fin 2)) = V
  hePN : ∀ t, ePN t (Fin.natAdd (raw.kPN t + 1) (0 : Fin 2)) = V
  hePN' : ∀ t, ePN t ((Fin.last (raw.kPN t)).castAdd 2) = N
  heC : eC (Fin.natAdd (raw.kC + 1) (0 : Fin 2)) = V
  heC' : eC ((Fin.last raw.kC).castAdd 2) = C
  D : ℕ
  G : ℕ
  hD_cfr : raw.cfr ≤ D
  hD_cuf : raw.cuf ≤ D
  hD_cI : raw.cI ≤ D
  hD_cE : raw.cE ≤ D
  hD_cPE : raw.cPE ≤ D
  hD_cN : raw.cN ≤ D
  hD_cF : raw.cF ≤ D
  hD_cC : raw.cC ≤ D
  hD_cI' : raw.cI' ≤ D
  hD_cN' : raw.cN' ≤ D
  hD_cF' : raw.cF' ≤ D
  hD_cPE' : raw.cPE' ≤ D
  hD_cPN : ∀ t, raw.cPN t ≤ D
  hD_cPN₁ : ∀ t, raw.cPN₁ t ≤ D
  hD_cPN' : ∀ t, raw.cPN' t ≤ D
  hD_cC' : raw.cC' ≤ D
  hD_m : m + 100 ≤ D
  hkI_m : raw.kI ≤ m
  hkE_m : raw.kE ≤ m
  hkN_m : raw.kN ≤ m
  hkF_m : raw.kF ≤ m
  hkPE_m : raw.kPE ≤ m
  hkC_m : raw.kC ≤ m
  hkPN_m : ∀ t, raw.kPN t ≤ m
  hG_eq : G = 1000 * (m + 5) * D * (2 * cS + 8)
  hS : ∀ a s st, M.Reachable (enc a) (start a) s st → (encS s).length ≤ cS * S a

private def DetPdaEmbeddedTMs.L {α σ : Type} {M : DetPushdownQueryMachine σ} {start : α → σ}
    {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {S : α → ℕ}
    (E : DetPdaEmbeddedTMs M start enc encS S) (a : α) : ℕ :=
  (2 * E.cS + 7) * S a

private def DetPdaEmbeddedTMs.U {α σ : Type} {M : DetPushdownQueryMachine σ} {start : α → σ}
    {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {S : α → ℕ}
    (E : DetPdaEmbeddedTMs M start enc encS S) (a : α) : ℕ :=
  E.D * (E.L a + 1)

private theorem embed_detPdaRawTMs {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    {M : DetPushdownQueryMachine σ} {start : α → σ} {S : α → ℕ}
    (raw : DetPdaRawTMs M start enc encS S)
    (hsize : ∃ c, ∀ a s st, M.Reachable (enc a) (start a) s st → (encS s).length ≤ c * S a) :
    Nonempty (DetPdaEmbeddedTMs M start enc encS S) := by
  classical
  obtain ⟨cS, hS⟩ := hsize
  let kPNMax := Finset.univ.sup fun t : Option (Option Bool) => raw.kPN t
  let m := raw.kI + raw.kE + raw.kN + raw.kF + raw.kPE + kPNMax + raw.kC + 8
  let V : Fin (m + 4) := ⟨m, by omega⟩
  let N : Fin (m + 4) := ⟨m + 1, by omega⟩
  let W : Fin (m + 4) := ⟨m + 2, by omega⟩
  let C : Fin (m + 4) := ⟨m + 3, by omega⟩
  have ⟨hVN, hVW, hNW, hVC⟩ : V ≠ N ∧ V ≠ W ∧ N ≠ W ∧ V ≠ C := by simp [V, N, W, C, Fin.ext_iff]
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (K := m + 4) (by omega) (Fin.last raw.kI) V
  obtain ⟨eE, heE⟩ := Fin.exists_embedding_eq (K := m + 4) (by omega)
    (Fin.natAdd raw.kE (0 : Fin 2)) V
  obtain ⟨eN, heN, heN'⟩ := Fin.exists_embedding_eq₂ (K := m + 4) (by omega)
    (i := Fin.natAdd (raw.kN + 1) (0 : Fin 2)) (o := (Fin.last raw.kN).castAdd 2)
    (by simp [Fin.ext_iff]) hVN
  obtain ⟨eF, heF⟩ := Fin.exists_embedding_eq (K := m + 4) (by omega)
    (Fin.natAdd raw.kF (0 : Fin 2)) V
  obtain ⟨ePE, hePE⟩ := Fin.exists_embedding_eq (K := m + 4) (by omega)
    (Fin.natAdd raw.kPE (0 : Fin 2)) V
  choose ePN hePN hePN' using fun t : Option (Option Bool) =>
    Fin.exists_embedding_eq₂ (K := m + 4)
      (by have : raw.kPN t ≤ kPNMax := Finset.le_sup (Finset.mem_univ t); omega)
      (i := Fin.natAdd (raw.kPN t + 1) (0 : Fin 2)) (o := (Fin.last (raw.kPN t)).castAdd 2)
      (by simp [Fin.ext_iff]) hVN
  obtain ⟨eC, heC, heC'⟩ := Fin.exists_embedding_eq₂ (K := m + 4) (by omega)
    (i := Fin.natAdd (raw.kC + 1) (0 : Fin 2)) (o := (Fin.last raw.kC).castAdd 2)
    (by simp [Fin.ext_iff]) hVC
  let cPNMax := Finset.univ.sup fun t : Option (Option Bool) =>
    raw.cPN t + raw.cPN₁ t + raw.cPN' t
  let D := raw.cfr + raw.cuf + raw.cI + raw.cE + raw.cPE + raw.cN + raw.cF + raw.cC +
    raw.cI' + raw.cN' + raw.cF' + raw.cPE' + cPNMax + raw.cC' + m + 100
  have hcPN_le (t : Option (Option Bool)) : raw.cPN t + raw.cPN₁ t + raw.cPN' t ≤ cPNMax :=
    Finset.le_sup (f := fun t : Option (Option Bool) => raw.cPN t + raw.cPN₁ t + raw.cPN' t)
      (Finset.mem_univ t)
  exact ⟨{
    raw, cS, m, V, N, W, C, hVN, hVW, hNW, hVC, eI, eE, eN, eF, ePE, ePN, eC
    heI, heE, heN, heN', heF, hePE, hePN, hePN', heC, heC', D
    G := 1000 * (m + 5) * D * (2 * cS + 8)
    hD_cfr := by dsimp only [D]; omega
    hD_cuf := by dsimp only [D]; omega
    hD_cI := by dsimp only [D]; omega
    hD_cE := by dsimp only [D]; omega
    hD_cPE := by dsimp only [D]; omega
    hD_cN := by dsimp only [D]; omega
    hD_cF := by dsimp only [D]; omega
    hD_cC := by dsimp only [D]; omega
    hD_cI' := by dsimp only [D]; omega
    hD_cN' := by dsimp only [D]; omega
    hD_cF' := by dsimp only [D]; omega
    hD_cPE' := by dsimp only [D]; omega
    hD_cPN := fun t => by have := hcPN_le t; dsimp only [D]; omega
    hD_cPN₁ := fun t => by have := hcPN_le t; dsimp only [D]; omega
    hD_cPN' := fun t => by have := hcPN_le t; dsimp only [D]; omega
    hD_cC' := by dsimp only [D]; omega
    hD_m := by dsimp only [D]; omega
    hkI_m := by dsimp only [m]; omega
    hkE_m := by dsimp only [m]; omega
    hkN_m := by dsimp only [m]; omega
    hkF_m := by dsimp only [m]; omega
    hkPE_m := by dsimp only [m]; omega
    hkC_m := by dsimp only [m]; omega
    hkPN_m := fun t => by
      have : raw.kPN t ≤ kPNMax := Finset.le_sup (Finset.mem_univ t)
      dsimp only [m]
      omega
    hG_eq := rfl
    hS }⟩

private theorem DetPdaEmbeddedTMs.hmulU {α σ : Type} {M : DetPushdownQueryMachine σ}
    {start : α → σ} {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {S : α → ℕ}
    (E : DetPdaEmbeddedTMs M start enc encS S) (a : α) {c x : ℕ} (hc : c ≤ E.D) (hx : x ≤ E.L a) :
    c * (x + 1) ≤ E.U a :=
  Nat.mul_le_mul hc (Nat.add_le_add_right hx 1)

private theorem DetPdaEmbeddedTMs.hmulU2 {α σ : Type} {M : DetPushdownQueryMachine σ}
    {start : α → σ} {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {S : α → ℕ}
    (E : DetPdaEmbeddedTMs M start enc encS S) (a : α) {c x : ℕ} (hc : c ≤ E.D) (hx : x ≤ E.L a) :
    c * (2 * x + 1 + 1) ≤ 2 * E.U a := by
  calc c * (2 * x + 1 + 1) ≤ E.D * (2 * (E.L a + 1)) := Nat.mul_le_mul hc (by omega)
    _ = 2 * E.U a := by dsimp only [U]; ring

private theorem DetPdaEmbeddedTMs.hsmallU {α σ : Type} {M : DetPushdownQueryMachine σ}
    {start : α → σ} {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {S : α → ℕ}
    (E : DetPdaEmbeddedTMs M start enc encS S) {a : α} (hS1 : 1 ≤ S a) :
    100 * (E.L a + 1) + E.m ≤ E.U a := by
  have h1 : 1 ≤ E.L a := Nat.mul_pos (by omega) hS1
  calc 100 * (E.L a + 1) + E.m ≤ (E.m + 100) * (E.L a + 1) := by nlinarith
    _ ≤ E.D * (E.L a + 1) := Nat.mul_le_mul_right _ E.hD_m

private theorem DetPdaEmbeddedTMs.hG {α σ : Type} {M : DetPushdownQueryMachine σ}
    {start : α → σ} {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {S : α → ℕ}
    (E : DetPdaEmbeddedTMs M start enc encS S) {a : α} (hS1 : 1 ≤ S a) {r : ℕ}
    (hr : r ≤ 1000 * (E.m + 5)) : r * E.U a ≤ E.G * S a := by
  have hLin : E.L a + 1 ≤ (2 * E.cS + 8) * S a := by dsimp only [L]; linarith
  rw [E.hG_eq]
  dsimp only [U]
  calc r * (E.D * (E.L a + 1)) ≤ 1000 * (E.m + 5) * (E.D * ((2 * E.cS + 8) * S a)) := by gcongr
    _ = 1000 * (E.m + 5) * E.D * (2 * E.cS + 8) * S a := by ring

private theorem DetPdaEmbeddedTMs.hscan {α σ : Type} {M : DetPushdownQueryMachine σ}
    {start : α → σ} {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {S : α → ℕ}
    (E : DetPdaEmbeddedTMs M start enc encS S) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (a : α) (s : σ) (st : List (Option Bool)) (hr : M.Reachable (enc a) (start a) s st)
    (j : ℕ) (hj : j ≤ (enc a).length) :
    (encPass encS (streamState ((s, 0, none) : PassState σ)
      (passNext (M.toQM none)) (enc a) j)).length ≤ E.L a := by
  rw [QueryMachine.Simulation.streamState_passNext _ _ _ hj]
  have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  have hst_len := E.hS a s st hr
  have hcnt := (length_encNat_le_log2 hj).trans (hlog a)
  refine (QueryMachine.Simulation.length_encPass_le encS _).trans ?_
  dsimp only [L]
  nlinarith

private theorem DetPdaEmbeddedTMs.initial_spec {α σ : Type} {M : DetPushdownQueryMachine σ}
    {start : α → σ} {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {S : α → ℕ}
    (E : DetPdaEmbeddedTMs M start enc encS S) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (a : α) :
    ∃ t, TransformsTapes
      ((E.raw.tmI.outputToWord.extendTapes E.eI).seq ((E.raw.tmC.onWords true).extendTapes E.eC))
      (fun inp ws => inp = enc a ∧ ws = fun _ => [])
      (fun _ _ ws' e =>
        ws' = passTapes E.V E.C (delimit (encPass encS ((start a, 0, none) : PassState σ)))
          (detFlagWord (M.pdaOp (start a))) ∧ e = [])
      t (E.G * S a) := by
  have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  have hlen := E.hscan hlog a (start a) [] (M.reachable_init _ _) 0 (Nat.zero_le _)
  simp only [streamState_zero] at hlen
  have hI₀ := (E.raw.htmI a).outputToWord_onTape E.heI
  have hC₀ := (E.raw.htmC ((start a, 0, none) : PassState σ)).onWords_extendTapes true E.heC E.heC'
  have hcont := hC₀.imp
    (Q' := fun _ _ ws' e => ws' = passTapes E.V E.C
      (delimit (encPass encS ((start a, 0, none) : PassState σ)))
      (detFlagWord (M.pdaOp (start a))) ∧ e = [])
    (fun _ _ h => h) (fun _ _ _ _ hw ⟨hw', he⟩ => ⟨by rw [hw', hw]; rfl, he⟩) le_rfl le_rfl
  refine ⟨_, (hI₀.seq_eq hcont).imp (fun _ _ h => h)
    (fun _ _ _ _ _ h => by simpa [passTapes] using h) le_rfl
    (le_trans ?_ (E.hG hS1 (r := 50) (by omega)))⟩
  have hfl := detFlagWord_length_le (M.pdaOp (start a))
  have hcI_le : E.raw.cI * (S a + 1) ≤ E.U a :=
    E.hmulU a E.hD_cI (Nat.le_mul_of_pos_left _ (by omega))
  have h1 := E.hmulU a E.hD_cI' hlen
  have h2 := E.hmulU a E.hD_cfr hlen
  have h3 := E.hmulU a E.hD_cC' hlen
  have h4 := E.hmulU a E.hD_cuf hlen
  have h5 := E.hmulU a E.hD_cC hlen
  have h6 := E.hmulU2 a E.hD_cC' hlen
  have h7 := E.hmulU2 a E.hD_cuf hlen
  have hsmall := E.hsmallU hS1
  have hsub1 : E.m + 4 - (E.raw.kI + 1) ≤ E.m + 4 := Nat.sub_le _ _
  have hsub2 : E.m + 4 - (E.raw.kC + 1 + 2) ≤ E.m + 4 := Nat.sub_le _ _
  simp only [Function.comp_apply, id_eq, encDelimited_apply, length_delimit, encBits_apply]
  linarith only [hlen, hfl, hcI_le, h1, h2, h3, h4, h5, h6, h7, hsmall, hsub1, hsub2,
    E.hkI_m, E.hkC_m]

private theorem DetPdaEmbeddedTMs.pass_spec {α σ : Type} {M : DetPushdownQueryMachine σ}
    {start : α → σ} {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {S : α → ℕ}
    (E : DetPdaEmbeddedTMs M start enc encS S) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (a : α) (s : σ) (st : List (Option Bool)) (hr : M.Reachable (enc a) (start a) s st)
    (hlive : M.halted s = false) (fl : List Bool) (hfl : fl.length ≤ 3) :
    ∃ t, TransformsTapes
      (passTM (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
        ((E.raw.tmE.inputFromWord true).extendTapes E.eE)
        ((E.raw.tmN.onWords true).extendTapes E.eN)
        ((E.raw.tmPE.inputFromWord true).extendTapes E.ePE)
        (((E.raw.tmPN st.head?).onWords true).extendTapes (E.ePN st.head?))
        ((E.raw.tmC.onWords true).extendTapes E.eC) E.V E.N E.W E.C E.hVN E.hVW E.hNW)
      (fun inp ws => inp = enc a ∧
        ws = passTapes E.V E.C (delimit (encPass encS ((s, 0, none) : PassState σ))) fl)
      (fun _ _ ws' e =>
        let s' := M.next (s, (enc a)[M.query s]?, st.head?)
        ws' = passTapes E.V E.C (delimit (encPass encS ((s', 0, none) : PassState σ)))
          (detFlagWord (M.pdaOp s')) ∧ e = [])
      t (E.G * S a) := by
  have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  let s' := M.next (s, (enc a)[M.query s]?, st.head?)
  have hstep_eq : M.step (enc a) s st = (s', detPdaApply (M.pdaOp s') st) := by
    simp only [DetPushdownQueryMachine.step, hlive, Bool.false_eq_true, ↓reduceIte, s']
  have hr' : M.Reachable (enc a) (start a) s' (detPdaApply (M.pdaOp s') st) := by
    simpa [hstep_eq] using M.reachable_step hr
  have hq := E.hscan hlog a s st hr
  have hqn := hq (enc a).length le_rfl
  have hq' : (encPass encS ((s', 0, none) : PassState σ)).length ≤ E.L a := by
    simpa only [streamState_zero] using E.hscan hlog a s' _ hr' 0 (Nat.zero_le _)
  have hsmall := E.hsmallU hS1
  have hend : passEnd (M.toQM st.head?)
      (streamState ((s, 0, none) : PassState σ) (passNext (M.toQM none)) (enc a)
        (enc a).length) = (s', 0, none) := by
    rw [QueryMachine.Simulation.streamState_passNext_length]
    simp [passEnd, QueryMachine.read, DetPushdownQueryMachine.toQM, hlive, s']
  refine detPdaPass_transforms E.hVN E.hVW E.hNW E.hVC (Nat.mul_pos (by omega) hS1) hsmall
    (E.hG hS1 le_rfl) (fun p => (E.raw.htmE p).inputFromWord_extendTapes true E.heE)
    (fun p => (E.raw.htmN p).onWords_extendTapes true E.heN E.heN')
    (fun p => (E.raw.htmPE p).inputFromWord_extendTapes true E.hePE)
    (fun p => (E.raw.htmPN st.head? p).onWords_extendTapes true
      (E.hePN st.head?) (E.hePN' st.head?))
    (fun p => (E.raw.htmC p).onWords_extendTapes true E.heC E.heC')
    hlive hfl hq hq' ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have h₀ := hq j hj.le
    have hsub : E.m + 4 - (E.raw.kE + 2) ≤ E.m + 4 := Nat.sub_le _ _
    rw [length_encProd]
    simp only [encBool_apply, List.length_singleton]
    dsimp only [DetPdaEmbeddedTMs.L] at h₀ hsmall
    linarith only [h₀, hsmall, hsub, E.hkE_m]
  · intro j hj
    have h₀ := hq j hj.le
    have h₁ := hq (j + 1) hj
    have hu1 := E.hmulU a E.hD_cN' h₁
    have hu2 := E.hmulU a E.hD_cfr h₁
    have hu3 : E.raw.cN * (2 * (encPass encS (streamState ((s, 0, none) : PassState σ)
        (passNext (M.toQM none)) (enc a) j)).length + 1 + 1 + 1) ≤ 4 * E.U a := by
      calc _ ≤ E.D * (4 * (E.L a + 1)) := Nat.mul_le_mul E.hD_cN (by linarith only [h₀])
        _ = 4 * E.U a := by dsimp only [U]; ring
    have hsub : E.m + 4 - (E.raw.kN + 1 + 2) ≤ E.m + 4 := Nat.sub_le _ _
    simp only [Function.comp_apply, id_eq, encDelimited_apply, length_delimit,
      ← streamState_succ ((s, 0, none) : PassState σ) _ _ hj]
    rw [length_encProd]
    simp only [encBool_apply, List.length_singleton]
    dsimp only [DetPdaEmbeddedTMs.L] at h₀ h₁ hsmall
    linarith only [h₀, h₁, hu1, hu2, hu3, hsmall, hsub, E.hkN_m]
  · have hu1 := E.hmulU a E.hD_cPE' hqn
    have hu2 := E.hmulU a E.hD_cuf hqn
    have hu3 := E.hmulU2 a E.hD_cPE' hqn
    have hu4 := E.hmulU2 a E.hD_cuf hqn
    have hsub : E.m + 4 - (E.raw.kPE + 2) ≤ E.m + 4 := Nat.sub_le _ _
    simp only [id_eq, encDelimited_apply, length_delimit]
    dsimp only [DetPdaEmbeddedTMs.L] at hqn hsmall
    linarith only [hqn, hu1, hu2, hu3, hu4, hsmall, hsub, E.hkPE_m]
  · have hu1 := E.hmulU a (E.hD_cPN' st.head?) hq'
    have hu2 := E.hmulU a E.hD_cfr hq'
    have hu3 := E.hmulU a (E.hD_cPN₁ st.head?) hqn
    have hu4 := E.hmulU a E.hD_cuf hqn
    have hu5 := E.hmulU a (E.hD_cPN st.head?) hqn
    have hu6 := E.hmulU2 a (E.hD_cPN₁ st.head?) hqn
    have hu7 := E.hmulU2 a E.hD_cuf hqn
    have hsub : E.m + 4 - (E.raw.kPN st.head? + 1 + 2) ≤ E.m + 4 := Nat.sub_le _ _
    simp only [Function.comp_apply, id_eq, encDelimited_apply, length_delimit, hend]
    linarith only [hqn, hq', hu1, hu2, hu3, hu4, hu5, hu6, hu7, hsmall, hsub, E.hkPN_m st.head?]
  · have hfl' := detFlagWord_length_le (M.pdaOp s')
    have hu1 := E.hmulU a E.hD_cC' hq'
    have hu2 := E.hmulU a E.hD_cuf hq'
    have hu3 := E.hmulU a E.hD_cC hq'
    have hu4 := E.hmulU2 a E.hD_cC' hq'
    have hu5 := E.hmulU2 a E.hD_cuf hq'
    have hsub : E.m + 4 - (E.raw.kC + 1 + 2) ≤ E.m + 4 := Nat.sub_le _ _
    simp only [Function.comp_apply, id_eq, encDelimited_apply, length_delimit, encBits_apply]
    linarith only [hq', hfl', hu1, hu2, hu3, hu4, hu5, hsmall, hsub, E.hkC_m]

private theorem DetPdaEmbeddedTMs.final_spec {α σ : Type} {M : DetPushdownQueryMachine σ}
    {start : α → σ} {enc : α ↪ List Bool} {encS : σ ↪ List Bool} {S : α → ℕ}
    (E : DetPdaEmbeddedTMs M start enc encS S) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (a : α) (s : σ) (st : List (Option Bool)) (hr : M.Reachable (enc a) (start a) s st)
    (fl : List Bool) (hfl : fl.length ≤ 3) :
    ∃ t, TransformsTapes
      (((clearWork Bool).extendTapes (tapeEmb E.C)).seq
        ((E.raw.tmF.inputFromWord true).extendTapes E.eF))
      (fun inp ws => inp = enc a ∧
        ws = passTapes E.V E.C (delimit (encPass encS ((s, 0, none) : PassState σ))) fl)
      (fun _ _ _ e => e = [M.accept s]) t (E.G * S a) := by
  have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
  have hlen := E.hscan hlog a s st hr 0 (Nat.zero_le _)
  simp only [streamState_zero] at hlen
  have hclr : TransformsTapes ((clearWork Bool).extendTapes (tapeEmb E.C))
      (fun inp ws => inp = enc a ∧
        ws = passTapes E.V E.C (delimit (encPass encS ((s, 0, none) : PassState σ))) fl)
      (fun _ _ ws' e => ws' = Function.update (fun _ => []) E.V
        (delimit (encPass encS ((s, 0, none) : PassState σ))) ∧ e = [])
      (3 * (fl.length + 1)) (fl.length + 2 + (E.m + 3)) := by
    have hc := (transformsTapes_clearWork (Symbol := Bool) fl).extendTapes (tapeEmb E.C)
    refine hc.imp
      (fun _ ws ⟨_, hws⟩ => by
        rw [hws]
        change passTapes E.V E.C (delimit (encPass encS ((s, 0, none) : PassState σ))) fl E.C = fl
        simp [passTapes])
      (fun _ ws ws' em ⟨_, hws⟩ ⟨⟨h0, hem⟩, hrest⟩ => ⟨funext fun i => ?_, hem⟩) le_rfl le_rfl
    by_cases hi : i = E.C
    · subst hi
      have h0' : ws' E.C = [] := congrFun h0 0
      rw [h0', Function.update_of_ne E.hVC.symm]
    · have hnot : i ∉ Set.range (tapeEmb E.C) := fun ⟨j, hj⟩ => hi (by fin_cases j; exact hj.symm)
      rw [hrest i hnot, hws]
      simp [passTapes, hi]
  have hF₀ := (E.raw.htmF ((s, 0, none) : PassState σ)).inputFromWord_extendTapes true E.heF
  have hF' := hF₀.imp
    (Q' := fun _ _ ws' e => ws' = Function.update (fun _ => []) E.V
      (delimit (encPass encS ((s, 0, none) : PassState σ))) ∧ e = [M.accept s])
    (fun _ _ h => h)
    (fun _ _ _ _ hws ⟨hws', hem⟩ =>
      ⟨hws'.trans hws, by simpa [passFinish, DetPushdownQueryMachine.toQM] using hem⟩)
    le_rfl le_rfl
  refine ⟨_, (hclr.seq_eq hF').imp (fun _ _ h => h)
    (fun _ _ _ _ _ h => by simpa only [List.nil_append] using h.2) le_rfl
    (le_trans ?_ (E.hG hS1 (r := 50) (by omega)))⟩
  have hu1 := E.hmulU a E.hD_cF' hlen
  have hu2 := E.hmulU a E.hD_cuf hlen
  have hu3 := E.hmulU a E.hD_cF hlen
  have hu4 := E.hmulU2 a E.hD_cF' hlen
  have hu5 := E.hmulU2 a E.hD_cuf hlen
  have hsmall := E.hsmallU hS1
  have hsub : E.m + 4 - (E.raw.kF + 2) ≤ E.m + 4 := Nat.sub_le _ _
  simp only [id_eq, encDelimited_apply, length_delimit]
  linarith only [hlen, hfl, hu1, hu2, hu3, hu4, hu5, hsmall, hsub, E.hkF_m]

private theorem exists_detPdaRoutines {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : DetPushdownQueryMachine σ)
    (hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length)
    (hnext : ∀ top : Option (Option Bool),
      ComputableInSpace (fun p : σ × Option Bool => M.next (p.1, p.2, top))
        (encProd encS (encSilentOption encBool)) encS
        fun p => (encProd encS (encSilentOption encBool) p).length)
    (hpdaOp : ComputableInSpace M.pdaOp encS encDetPdaOp fun s => (encS s).length)
    (haccept : ComputableInSpace M.accept encS encBool fun s => (encS s).length)
    (start : α → σ) (S : α → ℕ) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpace start enc encS S)
    (hsize : ∃ c, ∀ a s st, M.Reachable (enc a) (start a) s st → (encS s).length ≤ c * S a) :
    Nonempty (DetPdaRoutines M start enc S) := by
  obtain ⟨raw⟩ := compile_detPdaRawTMs M hquery hnext hpdaOp haccept start S hstart
  obtain ⟨E⟩ := embed_detPdaRawTMs raw hsize
  let : Finite E.raw.SI := E.raw.finiteI
  let : Finite E.raw.SE := E.raw.finiteE
  let : Finite E.raw.SN := E.raw.finiteN
  let : Finite E.raw.SF := E.raw.finiteF
  let : Finite E.raw.SPE := E.raw.finitePE
  let : ∀ t, Finite (E.raw.SPN t) := E.raw.finitePN
  let : Finite E.raw.SC := E.raw.finiteC
  exact ⟨{
    k := E.m + 4
    SI := _
    SP := fun t => _
    SF := _
    finiteI := inferInstance
    finiteP := fun t => by set_option synthInstance.maxSize 1024 in infer_instance
    finiteF := inferInstance
    I := (E.raw.tmI.outputToWord.extendTapes E.eI).seq ((E.raw.tmC.onWords true).extendTapes E.eC)
    P := fun t => passTM
      (⟨(), fun _ bit => (none, some bit)⟩ : InputReader Bool Unit)
      ((E.raw.tmE.inputFromWord true).extendTapes E.eE)
      ((E.raw.tmN.onWords true).extendTapes E.eN)
      ((E.raw.tmPE.inputFromWord true).extendTapes E.ePE)
      (((E.raw.tmPN t).onWords true).extendTapes (E.ePN t))
      ((E.raw.tmC.onWords true).extendTapes E.eC) E.V E.N E.W E.C E.hVN E.hVW E.hNW
    F := ((clearWork Bool).extendTapes (tapeEmb E.C)).seq
      ((E.raw.tmF.inputFromWord true).extendTapes E.eF)
    C := E.C
    boundary := fun s fl =>
      passTapes E.V E.C (delimit (encPass encS ((s, 0, none) : PassState σ))) fl
    boundary_flag := fun _ _ => by simp [passTapes]
    c := E.G
    initial_spec := E.initial_spec hlog
    pass_spec := E.pass_spec hlog
    final_spec := E.final_spec hlog }⟩

private theorem exists_detAuxPDA_decidesInSpace {α σ : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} (M : DetPushdownQueryMachine σ)
    (hquery : ComputableInSpace M.query encS encNat fun s => (encS s).length)
    (hnext : ∀ top : Option (Option Bool),
      ComputableInSpace (fun p : σ × Option Bool => M.next (p.1, p.2, top))
        (encProd encS (encSilentOption encBool)) encS
        fun p => (encProd encS (encSilentOption encBool) p).length)
    (hpdaOp : ComputableInSpace M.pdaOp encS encDetPdaOp fun s => (encS s).length)
    (haccept : ComputableInSpace M.accept encS encBool fun s => (encS s).length)
    (start : α → σ) (S : α → ℕ) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpace start enc encS S)
    (hinit : ∀ a, M.pdaOp (start a) = .stay)
    (hsize : ∃ c, ∀ a s st, M.Reachable (enc a) (start a) s st → (encS s).length ≤ c * S a)
    {A : Set α}
    (hrun : ∀ a, ∃ N,
      (∀ i < N, M.halted (M.run (enc a) i (start a) []).1 = false ∧
        (M.pdaOp (M.next ((M.run (enc a) i (start a) []).1,
            (enc a)[M.query (M.run (enc a) i (start a) []).1]?,
            (M.run (enc a) i (start a) []).2.head?)) = .pop →
          (M.run (enc a) i (start a) []).2 ≠ [])) ∧
      M.halted (M.run (enc a) N (start a) []).1 = true ∧
      (a ∈ A ↔ M.accept (M.run (enc a) N (start a) []).1 = true)) :
    ∃ (k : ℕ) (StackSym State : Type) (_ : Finite StackSym) (_ : Finite State)
      (P : AuxPDA k Bool StackSym State) (C : ℕ),
      P.IsDeterministic ∧ P.DecidesInSpace enc A fun a => C * S a := by
  obtain ⟨R⟩ := exists_detPdaRoutines M hquery hnext hpdaOp haccept start S hlog hstart hsize
  let : Finite R.SI := R.finiteI
  let : ∀ t, Finite (R.SP t) := R.finiteP
  let : Finite R.SF := R.finiteF
  have hdet := detPdaMachine_isDeterministic R.I R.P R.F R.C
  refine ⟨R.k, Option Bool, DetPdaState R.SI R.SP R.SF, inferInstance, inferInstance,
    detPdaMachine R.I R.P R.F R.C, R.k * (2 * R.c + 5), hdet, fun a => ?_, fun a => ?_⟩
  · obtain ⟨N, hvp, hhalt, hacc⟩ := hrun a
    obtain ⟨q, hqH, hqSp, hqOut⟩ := detPdaRoutines_exists_haltingPath R a N (hinit a) hvp hhalt
    obtain ⟨hsp, -, haccP⟩ := hdet.bounds_of_haltingPath q hqH
    have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
    have hle : R.k * (2 * max (R.c * S a) 2 + 1) ≤ R.k * (2 * R.c + 5) * S a := by
      have hm : 2 * max (R.c * S a) 2 + 1 ≤ (2 * R.c + 5) * S a := by
        rcases le_total (R.c * S a) 2 with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith
      calc R.k * (2 * max (R.c * S a) 2 + 1) ≤ R.k * ((2 * R.c + 5) * S a) :=
            Nat.mul_le_mul_left _ hm
        _ = R.k * (2 * R.c + 5) * S a := by ring
    refine ⟨hsp.mono (hqSp.trans hle), hacc.trans ?_⟩
    rw [haccP, hqOut]
    simp
  · obtain ⟨N, hvp, hhalt, -⟩ := hrun a
    obtain ⟨q, hqH, -, -⟩ := detPdaRoutines_exists_haltingPath R a N (hinit a) hvp hhalt
    exact ⟨q.time, (hdet.bounds_of_haltingPath q hqH).2.1⟩

end DetPdaCompiler

/-! ### 5. Lower bound: `P ⊆ DetAuxPDASpace(log₂ n)` via deterministic DFS on the tableau game -/

section LowerBound

/-- Modes of the deterministic DFS evaluator for `LocalValueGame.localMachine`. -/
private inductive DfsMode where
  | descend
  | pushBits
  | pushTag0
  | pushTag1
  | retMode
  | popTag0
  | popV
  | popBits
  | afterPop
  deriving DecidableEq

private instance : Fintype DfsMode where
  elems := {.descend, .pushBits, .pushTag0, .pushTag1, .retMode, .popTag0, .popV, .popBits,
    .afterPop}
  complete x := by cases x <;> simp

/-- Abstract state of the deterministic DFS evaluator (`O(log n)` bits; zero `List Bool` fields). -/
private structure DfsState where
  n : ℕ
  T : ℕ
  w : ℕ
  v : Bool
  o : Option Bool
  savedW : ℕ
  savedV : Bool
  tag0 : Bool
  tag1 : Bool
  ret : Bool
  mode : DfsMode
  op : DetPdaOp

noncomputable section

private enc_structure encDfsState : DfsState where
  n : encNat, T : encNat, w : encNat, v : encBool, o : (encSilentOption encBool),
  savedW : encNat, savedV : encBool, tag0 : encBool, tag1 : encBool, ret : encBool,
  mode : (encFinite DfsMode), op : (encFinite DetPdaOp)

end

/-- Stack bits produced when pushing wire index `w : ℕ` LSB-first onto a stack. -/
private def wireBits : ℕ → List (Option Bool)
  | 0 => []
  | w + 1 => wireBits ((w + 1) / 2) ++ [some (decide ((w + 1) % 2 = 1))]

private theorem wireBits_eq (w : ℕ) (hw : w ≠ 0) :
    wireBits w = wireBits (w / 2) ++ [some (decide (w % 2 = 1))] := by
  cases w with
  | zero => exact absurd rfl hw
  | succ w => rw [wireBits]

section TableauDFS

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
  (tm : MultiTapeTM k Bool State)

private noncomputable def dfsLocalGate (lc : LocalClaim) : Op × List ℕ :=
  gateCode tm lc.length lc.steps (lc.wire - lc.length)

private noncomputable def dfsLocalOutcome (lc : LocalClaim) (r : Option Bool) : Option Bool :=
  outcomeOf (decide (lc.wire < lc.length), r.getD false, (dfsLocalGate tm lc).1, lc.value)

private noncomputable def dfsLocalStepClaim (lc : LocalClaim) (b : Bool) : LocalClaim :=
  ⟨lc.length, lc.steps,
    if b then (dfsLocalGate tm lc).2.reverse.headD 0 else (dfsLocalGate tm lc).2.headD 0,
    if (dfsLocalGate tm lc).1 = .not then !lc.value else lc.value⟩

private noncomputable def dfsLocalNext :
    (LocalClaim × Option Bool) × Option Bool × Bool → LocalClaim × Option Bool
  | ((lc, _), r, b) =>
    match dfsLocalOutcome tm lc r with
    | some v => (lc, some v)
    | none => (dfsLocalStepClaim tm lc b, none)

private noncomputable def dfsLocalUniversal (s : LocalClaim × Option Bool) : Bool :=
  playerOf ((dfsLocalGate tm s.1).1, s.1.value)

private theorem dfsLocalOutcome_eq (x : List Bool) (T w : ℕ) (v : Bool) :
    dfsLocalOutcome tm ⟨x.length, T, w, v⟩ x[w]? = Claim.outcome tm ⟨x, T, w, v⟩ := by
  rw [outcome_eq_outcomeOf, List.headD_eq_head?_getD, List.head?_drop]
  simp only [dfsLocalOutcome, dfsLocalGate, Claim.gate_eq]

private theorem dfsLocalStepClaim_eq (x : List Bool) (T w : ℕ) (v b : Bool) :
    dfsLocalStepClaim tm ⟨x.length, T, w, v⟩ b =
      ⟨x.length, T, (Claim.next tm ⟨x, T, w, v⟩ b).wire,
        (Claim.next tm ⟨x, T, w, v⟩ b).value⟩ := by
  rw [Claim.next_eq]
  simp only [dfsLocalStepClaim, dfsLocalGate, Claim.gate_eq]
  rfl

private theorem dfsLocalUniversal_eq (x : List Bool) (T w : ℕ) (v : Bool) (o : Option Bool) :
    dfsLocalUniversal tm (⟨x.length, T, w, v⟩, o) = Claim.player tm ⟨x, T, w, v⟩ := by
  rw [player_eq_playerOf]
  simp only [dfsLocalUniversal, dfsLocalGate, Claim.gate_eq]

private def DfsWin (x : List Bool) (T w : ℕ) (v : Bool) (o : Option Bool) : Prop :=
  match o with
  | some r => r = true
  | none => MultiTapeATM.WordGame.Wins (update tm (encLocal x))
      (position tm (encLocal x) ⟨x, T, w, v⟩)

private theorem dfsLocalNext_spec {x : List Bool} {T w : ℕ} {v : Bool}
    (hw : w < x.length + numGates k State T) (b : Bool) :
    ∃ w' v' o', w' < x.length + numGates k State T ∧
      dfsLocalNext tm ((⟨x.length, T, w, v⟩, none), x[w]?, b) = (⟨x.length, T, w', v'⟩, o') ∧
      (o' = none → w' < w) ∧
      (DfsWin tm x T w' v' o' ↔
        match Claim.outcome tm ⟨x, T, w, v⟩ with
        | some r => r = true
        | none => MultiTapeATM.WordGame.Wins (update tm (encLocal x))
            (position tm (encLocal x) (Claim.next tm ⟨x, T, w, v⟩ b))) := by
  cases ho : Claim.outcome tm ⟨x, T, w, v⟩ with
  | some r =>
    refine ⟨w, v, some r, hw, ?_, nofun, Iff.rfl⟩
    simp [dfsLocalNext, dfsLocalOutcome_eq, ho]
  | none =>
    have hlt : (Claim.next tm ⟨x, T, w, v⟩ b).wire < w := next_lt ho hw b
    refine ⟨(Claim.next tm ⟨x, T, w, v⟩ b).wire, (Claim.next tm ⟨x, T, w, v⟩ b).value, none,
      hlt.trans hw, ?_, fun _ => hlt, ?_⟩
    · simp [dfsLocalNext, dfsLocalOutcome_eq, ho, dfsLocalStepClaim_eq]
    · have hcn : Claim.next tm ⟨x, T, w, v⟩ b =
          ⟨x, T, (Claim.next tm ⟨x, T, w, v⟩ b).wire,
            (Claim.next tm ⟨x, T, w, v⟩ b).value⟩ :=
        Claim.ext (by rw [Claim.next_eq]) (by rw [Claim.next_eq]) rfl rfl
      simp only [DfsWin]
      rw [← hcn]

private def dfsQuery (st : DfsState) : ℕ :=
  match st.mode with
  | .descend | .afterPop => st.w
  | _ => 0

private noncomputable def dfsNext (p : DfsState × Option Bool × Option (Option Bool)) : DfsState :=
  let st := p.1
  let bIn := p.2.1
  let top := p.2.2
  match st.mode with
  | .descend =>
    match st.o with
    | some r => { st with ret := r, mode := .retMode, op := .stay }
    | none =>
      let nxt := dfsLocalNext tm ((⟨st.n, st.T, st.w, st.v⟩, none), bIn, false)
      { st with
        w := nxt.1.wire
        v := nxt.1.value
        o := nxt.2
        savedW := st.w
        savedV := st.v
        tag0 := false
        tag1 := false
        mode := .pushBits
        op := .pushDelim }
  | .pushBits =>
    if st.savedW = 0 then
      { st with
        mode := .pushTag0
        op := if st.savedV then .pushTrue else .pushFalse }
    else
      { st with
        savedW := st.savedW / 2
        mode := .pushBits
        op := if st.savedW % 2 = 1 then .pushTrue else .pushFalse }
  | .pushTag0 =>
    { st with
      mode := .pushTag1
      op := if st.tag0 then .pushTrue else .pushFalse }
  | .pushTag1 =>
    { st with
      mode := .descend
      op := if st.tag1 then .pushTrue else .pushFalse }
  | .retMode =>
    match top with
    | none => { st with op := .halt }
    | some (some t1) => { st with tag1 := t1, mode := .popTag0, op := .pop }
    | some none => { st with op := .halt }
  | .popTag0 =>
    match top with
    | some (some t0) => { st with tag0 := t0, mode := .popV, op := .pop }
    | _ => { st with op := .halt }
  | .popV =>
    match top with
    | some (some pv) => { st with savedV := pv, savedW := 0, mode := .popBits, op := .pop }
    | _ => { st with op := .halt }
  | .popBits =>
    match top with
    | some (some b) =>
      { st with savedW := 2 * st.savedW + b.toNat, mode := .popBits, op := .pop }
    | some none =>
      { st with
        w := st.savedW
        v := st.savedV
        o := none
        savedW := 0
        mode := .afterPop
        op := .pop }
    | none => { st with op := .halt }
  | .afterPop =>
    if !st.tag1 then
      let nxt := dfsLocalNext tm ((⟨st.n, st.T, st.w, st.v⟩, none), bIn, true)
      { st with
        w := nxt.1.wire
        v := nxt.1.value
        o := nxt.2
        savedW := st.w
        savedV := st.v
        tag0 := st.ret
        tag1 := true
        mode := .pushBits
        op := .pushDelim }
    else
      let u := dfsLocalUniversal tm (⟨st.n, st.T, st.w, st.v⟩, none)
      let r' := if u then (st.tag0 && st.ret) else (st.tag0 || st.ret)
      { st with ret := r', mode := .retMode, op := .stay }

private noncomputable def dfsStart (D n : ℕ) : DfsState where
  n := n
  T := (n + 2) ^ D
  w := outWire k State n ((n + 2) ^ D)
  v := true
  o := none
  savedW := 0
  savedV := false
  tag0 := false
  tag1 := false
  ret := false
  mode := .descend
  op := .stay

private noncomputable def dfsMachine : DetPushdownQueryMachine DfsState where
  init := dfsStart (k := k) (State := State) 0 0
  query := dfsQuery
  next := dfsNext tm
  pdaOp := DfsState.op
  accept := DfsState.ret

private theorem dfsMachine_halted (st : DfsState) :
    (dfsMachine tm).halted st = decide (st.op = DetPdaOp.halt) := rfl

private theorem dfsMachine_query (st : DfsState) : (dfsMachine tm).query st = dfsQuery st := rfl

private theorem dfsMachine_next (p : DfsState × Option Bool × Option (Option Bool)) :
    (dfsMachine tm).next p = dfsNext tm p := rfl

private theorem dfsMachine_pdaOp (st : DfsState) : (dfsMachine tm).pdaOp st = st.op := rfl

/-- Generalized `pushBits` loop over an arbitrary underlying stack `base`. -/
private theorem dfs_pushBits_gen {x : List Bool} {T w : ℕ} {v : Bool} {o : Option Bool}
    {sv t0 t1 ret : Bool} :
    ∀ (sw : ℕ) (op : DetPdaOp) (_ : op ≠ .halt) (base : List (Option Bool)),
      ∃ N,
        (∀ i < N,
          let r := (dfsMachine tm).run x i
            ⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .pushBits, op⟩ base
          (dfsMachine tm).halted r.1 = false ∧
          ((dfsMachine tm).pdaOp ((dfsMachine tm).next (r.1, x[(dfsMachine tm).query r.1]?,
            r.2.head?)) = .pop → r.2 ≠ []) ∧
          r.1.n = x.length ∧ r.1.T = T ∧ r.1.w = w ∧ r.1.savedW ≤ sw) ∧
        (dfsMachine tm).run x N
          ⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .pushBits, op⟩ base =
          (⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .descend,
              if t1 then .pushTrue else .pushFalse⟩,
            some t1 :: some t0 :: some sv :: wireBits sw ++ base) := by
  intro sw
  induction sw using Nat.strong_induction_on with
  | ind sw ih =>
    intro op hop base
    have hlive : (dfsMachine tm).halted
        ⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .pushBits, op⟩ = false := by
      simp [dfsMachine_halted, hop]
    by_cases h0 : sw = 0
    · subst h0
      have hl1 : decide ((if sv then DetPdaOp.pushTrue else .pushFalse) = .halt) = false := by
        cases sv <;> decide
      have hl2 : decide ((if t0 then DetPdaOp.pushTrue else .pushFalse) = .halt) = false := by
        cases t0 <;> decide
      have hs1 : (dfsMachine tm).step x
          ⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .pushBits, op⟩ base =
          (⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .pushTag0,
            if sv then .pushTrue else .pushFalse⟩, some sv :: base) := by
        rw [DetPushdownQueryMachine.step, hlive]
        cases sv <;> simp [dfsMachine_next, dfsMachine_pdaOp, dfsNext, detPdaApply]
      have hs2 : (dfsMachine tm).step x
          ⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .pushTag0,
            if sv then .pushTrue else .pushFalse⟩ (some sv :: base) =
          (⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .pushTag1,
            if t0 then .pushTrue else .pushFalse⟩, some t0 :: some sv :: base) := by
        rw [DetPushdownQueryMachine.step, dfsMachine_halted, hl1]
        cases t0 <;> simp [dfsMachine_next, dfsMachine_pdaOp, dfsNext, detPdaApply]
      have hs3 : (dfsMachine tm).step x
          ⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .pushTag1,
            if t0 then .pushTrue else .pushFalse⟩ (some t0 :: some sv :: base) =
          (⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .descend,
            if t1 then .pushTrue else .pushFalse⟩, some t1 :: some t0 :: some sv :: base) := by
        rw [DetPushdownQueryMachine.step, dfsMachine_halted, hl2]
        cases t1 <;> simp [dfsMachine_next, dfsMachine_pdaOp, dfsNext, detPdaApply]
      refine ⟨3, fun i hi => ?_, ?_⟩
      · have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · refine ⟨hlive, fun hp => ?_, rfl, rfl, rfl, le_rfl⟩
          cases sv <;> simp [DetPushdownQueryMachine.run, dfsMachine_pdaOp, dfsMachine_next,
            dfsNext] at hp
        · simp only [DetPushdownQueryMachine.run, hs1]
          refine ⟨by rw [dfsMachine_halted]; exact hl1, fun hp => ?_, trivial, trivial, trivial,
            le_rfl⟩
          cases t0 <;> simp [dfsMachine_pdaOp, dfsMachine_next, dfsNext] at hp
        · simp only [DetPushdownQueryMachine.run, hs1, hs2]
          refine ⟨by rw [dfsMachine_halted]; exact hl2, fun hp => ?_, trivial, trivial, trivial,
            le_rfl⟩
          cases t1 <;> simp [dfsMachine_pdaOp, dfsMachine_next, dfsNext] at hp
      · simp only [DetPushdownQueryMachine.run, hs1, hs2, hs3, wireBits]
        rfl
    · set b := decide (sw % 2 = 1)
      let op1 : DetPdaOp := if sw % 2 = 1 then .pushTrue else .pushFalse
      have hop1 : op1 ≠ .halt := by dsimp only [op1]; split_ifs <;> decide
      have hst1 : (dfsMachine tm).step x
          ⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .pushBits, op⟩ base =
          (⟨x.length, T, w, v, o, sw / 2, sv, t0, t1, ret, .pushBits, op1⟩, some b :: base) := by
        rw [DetPushdownQueryMachine.step, hlive]
        simp only [Bool.false_eq_true, ↓reduceIte, dfsMachine_next, dfsMachine_pdaOp,
          dfsNext, h0, op1, b]
        congr 1
        by_cases hm : sw % 2 = 1 <;> simp [hm, detPdaApply]
      have hdiv_lt : sw / 2 < sw := Nat.div_lt_self (Nat.pos_of_ne_zero h0) one_lt_two
      obtain ⟨N, hinv, hfin⟩ := ih (sw / 2) hdiv_lt op1 hop1 (some b :: base)
      refine ⟨N + 1, fun i hi => ?_, ?_⟩
      · cases i with
        | zero =>
          refine ⟨hlive, fun hp => ?_, rfl, rfl, rfl, le_rfl⟩
          simp only [DetPushdownQueryMachine.run, dfsMachine_pdaOp, dfsMachine_next, dfsNext,
            h0, ↓reduceIte] at hp
          split_ifs at hp
        | succ i =>
          have hi' := hinv i (by omega)
          simp only [DetPushdownQueryMachine.run, hst1]
          exact ⟨hi'.1, hi'.2.1, hi'.2.2.1, hi'.2.2.2.1, hi'.2.2.2.2.1,
            hi'.2.2.2.2.2.trans hdiv_lt.le⟩
      · rw [DetPushdownQueryMachine.run, hst1, hfin, wireBits_eq sw h0]
        simp [b, List.append_assoc]

/-- Popping `wireBits sw` from stack `wireBits sw ++ base` starting in `popBits` with accumulator
`acc` reconstructs `acc * 2 ^ (wireBits sw).length + sw` (in particular, `sw` when `acc = 0`). -/
private theorem dfs_popBits_gen {x : List Bool} {T w : ℕ} {v : Bool} {o : Option Bool}
    {sv t0 t1 ret : Bool} :
    ∀ (sw acc : ℕ) (op : DetPdaOp) (_ : op ≠ .halt) (base : List (Option Bool)),
      ∃ N,
        (∀ i < N,
          let r := (dfsMachine tm).run x i
            ⟨x.length, T, w, v, o, acc, sv, t0, t1, ret, .popBits, op⟩ (wireBits sw ++ base)
          (dfsMachine tm).halted r.1 = false ∧
          ((dfsMachine tm).pdaOp ((dfsMachine tm).next (r.1, x[(dfsMachine tm).query r.1]?,
            r.2.head?)) = .pop → r.2 ≠ []) ∧
          r.1.n = x.length ∧ r.1.T = T ∧ r.1.w = w ∧
          r.1.savedW ≤ acc * 2 ^ (wireBits sw).length + sw) ∧
        (dfsMachine tm).run x N
          ⟨x.length, T, w, v, o, acc, sv, t0, t1, ret, .popBits, op⟩ (wireBits sw ++ base) =
          (⟨x.length, T, w, v, o, acc * 2 ^ (wireBits sw).length + sw, sv, t0, t1, ret, .popBits,
              if sw = 0 then op else .pop⟩, base) := by
  intro sw
  induction sw using Nat.strong_induction_on with
  | ind sw ih =>
    intro acc op hop base
    by_cases h0 : sw = 0
    · subst h0
      exact ⟨0, fun i hi => by omega, by simp [DetPushdownQueryMachine.run, wireBits]⟩
    · have hdiv_lt : sw / 2 < sw := Nat.div_lt_self (Nat.pos_of_ne_zero h0) one_lt_two
      set b := decide (sw % 2 = 1)
      have hwb : wireBits sw ++ base = wireBits (sw / 2) ++ (some b :: base) := by
        rw [wireBits_eq sw h0, List.append_assoc]
        rfl
      have hlen : (wireBits sw).length = (wireBits (sw / 2)).length + 1 := by
        rw [wireBits_eq sw h0, List.length_append, List.length_singleton]
      obtain ⟨N, hinv, hfin⟩ := ih (sw / 2) hdiv_lt acc op hop (some b :: base)
      let opMid : DetPdaOp := if sw / 2 = 0 then op else .pop
      have hopMid : opMid ≠ .halt := by
        dsimp only [opMid]
        split_ifs
        · exact hop
        · decide
      have hliveMid : (dfsMachine tm).halted
          ⟨x.length, T, w, v, o, acc * 2 ^ (wireBits (sw / 2)).length + sw / 2, sv, t0, t1, ret,
            .popBits, opMid⟩ = false := by
        simp [dfsMachine_halted, hopMid]
      have hval_eq : 2 * (acc * 2 ^ (wireBits (sw / 2)).length + sw / 2) + b.toNat =
          acc * 2 ^ (wireBits sw).length + sw := by
        have hb : b.toNat = sw % 2 := by
          dsimp only [b]
          have : sw % 2 = 0 ∨ sw % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        have hdiv : 2 * (sw / 2) + sw % 2 = sw := Nat.div_add_mod sw 2
        rw [hlen, pow_succ', hb]
        linarith
      have hlast_step : (dfsMachine tm).step x
          ⟨x.length, T, w, v, o, acc * 2 ^ (wireBits (sw / 2)).length + sw / 2, sv, t0, t1, ret,
            .popBits, opMid⟩ (some b :: base) =
          (⟨x.length, T, w, v, o, acc * 2 ^ (wireBits sw).length + sw, sv, t0, t1, ret,
            .popBits, .pop⟩, base) := by
        rw [DetPushdownQueryMachine.step, hliveMid]
        simp only [Bool.false_eq_true, ↓reduceIte, dfsMachine_next, dfsMachine_pdaOp, dfsNext,
          List.head?_cons, detPdaApply, List.tail_cons, hval_eq]
      have hle_mid : acc * 2 ^ (wireBits (sw / 2)).length + sw / 2 ≤
          acc * 2 ^ (wireBits sw).length + sw := by
        have h1 : 2 ^ (wireBits (sw / 2)).length ≤ 2 ^ (wireBits sw).length := by
          rw [hlen, pow_succ']
          omega
        have h2 : acc * 2 ^ (wireBits (sw / 2)).length ≤ acc * 2 ^ (wireBits sw).length :=
          Nat.mul_le_mul_left acc h1
        omega
      refine ⟨N + 1, fun i hi => ?_, ?_⟩
      · rw [hwb]
        by_cases hiN : i < N
        · have hi' := hinv i hiN
          exact ⟨hi'.1, hi'.2.1, hi'.2.2.1, hi'.2.2.2.1, hi'.2.2.2.2.1,
            hi'.2.2.2.2.2.trans hle_mid⟩
        · obtain rfl : i = N := by omega
          rw [hfin]
          exact ⟨hliveMid, fun _ => List.cons_ne_nil _ _, rfl, rfl, rfl, hle_mid⟩
      · rw [hwb, DetPushdownQueryMachine.run_add, hfin]
        change (dfsMachine tm).run x 1
          ⟨x.length, T, w, v, o, acc * 2 ^ (wireBits (sw / 2)).length + sw / 2, sv, t0, t1, ret,
            .popBits, opMid⟩ (some b :: base) = _
        rw [DetPushdownQueryMachine.run, hlast_step]
        simp only [DetPushdownQueryMachine.run, h0, ↓reduceIte]

private theorem dfsRun_of_halted {x : List Bool} {s : DfsState} {st : List (Option Bool)}
    (hh : (dfsMachine tm).halted s = true) :
    ∀ n, (dfsMachine tm).run x n s st = (s, st) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [DetPushdownQueryMachine.run, DetPushdownQueryMachine.step, hh, ↓reduceIte, ih]

private def DfsInv (x : List Bool) (T : ℕ) (r : DfsState × List (Option Bool)) : Prop :=
  (dfsMachine tm).halted r.1 = false ∧
  ((dfsMachine tm).pdaOp ((dfsMachine tm).next (r.1, x[(dfsMachine tm).query r.1]?,
    r.2.head?)) = .pop → r.2 ≠ []) ∧
  r.1.n = x.length ∧ r.1.T = T ∧
  r.1.w < x.length + numGates k State T ∧ r.1.savedW < x.length + numGates k State T

private def DfsTrace (x : List Bool) (T : ℕ)
    (s₁ s₂ : DfsState × List (Option Bool)) : Prop :=
  ∃ N, (∀ i < N, DfsInv tm x T ((dfsMachine tm).run x i s₁.1 s₁.2)) ∧
    (dfsMachine tm).run x N s₁.1 s₁.2 = s₂

private theorem dfsTrace_trans {x : List Bool} {T : ℕ}
    {s₁ s₂ s₃ : DfsState × List (Option Bool)}
    (h₁ : DfsTrace tm x T s₁ s₂) (h₂ : DfsTrace tm x T s₂ s₃) :
    DfsTrace tm x T s₁ s₃ := by
  obtain ⟨N₁, hi₁, hf₁⟩ := h₁
  obtain ⟨N₂, hi₂, hf₂⟩ := h₂
  refine ⟨N₁ + N₂, fun i hi => ?_, by rw [DetPushdownQueryMachine.run_add, hf₁, hf₂]⟩
  by_cases hlt : i < N₁
  · exact hi₁ i hlt
  · obtain ⟨j, rfl⟩ : ∃ j, i = N₁ + j := ⟨i - N₁, by omega⟩
    rw [DetPushdownQueryMachine.run_add, hf₁]
    exact hi₂ j (by omega)

private theorem dfsTrace_step {x : List Bool} {T : ℕ}
    {s₁ s₂ : DfsState × List (Option Bool)}
    (hinv : DfsInv tm x T s₁) (hstep : (dfsMachine tm).step x s₁.1 s₁.2 = s₂) :
    DfsTrace tm x T s₁ s₂ :=
  ⟨1, (fun i hi => by have hi0 : i = 0 := (by omega); subst hi0; exact hinv),
    (by simp only [DetPushdownQueryMachine.run, hstep])⟩

private theorem dfsTrace_pushBits {x : List Bool} {T w sw : ℕ} {v : Bool} {o : Option Bool}
    {sv t0 t1 ret : Bool} {op : DetPdaOp} (hop : op ≠ .halt)
    (hw : w < x.length + numGates k State T) (hsw : sw < x.length + numGates k State T)
    (base : List (Option Bool)) :
    DfsTrace tm x T
      (⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .pushBits, op⟩, base)
      (⟨x.length, T, w, v, o, 0, sv, t0, t1, ret, .descend,
          if t1 then .pushTrue else .pushFalse⟩,
        some t1 :: some t0 :: some sv :: wireBits sw ++ base) := by
  obtain ⟨N, hinv, hfin⟩ := dfs_pushBits_gen (tm := tm) (x := x) (T := T) (w := w) (v := v)
    (o := o) (sv := sv) (t0 := t0) (t1 := t1) (ret := ret) sw op hop base
  refine ⟨N, fun i hi => ?_, hfin⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv i hi
  exact ⟨h1, h2, h3, h4, by rw [h5]; exact hw, h6.trans_lt hsw⟩

private theorem dfsTrace_popFrame {x : List Bool} {T w w' sw' : ℕ} {v' sv t0 t1 ans : Bool}
    {o' : Option Bool} {sv' t0' t1' : Bool}
    (hw : w < x.length + numGates k State T) (hw' : w' < x.length + numGates k State T)
    (hsw' : sw' < x.length + numGates k State T) (st : List (Option Bool)) :
    DfsTrace tm x T
      (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .stay⟩,
        some t1 :: some t0 :: some sv :: wireBits w ++ none :: st)
      (⟨x.length, T, w, sv, none, 0, sv, t0, t1, ans, .afterPop, .pop⟩, st) := by
  have h1 : DfsTrace tm x T
      (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .stay⟩,
        some t1 :: some t0 :: some sv :: wireBits w ++ none :: st)
      (⟨x.length, T, w', v', o', sw', sv', t0', t1, ans, .popTag0, .pop⟩,
        some t0 :: some sv :: wireBits w ++ none :: st) :=
    dfsTrace_step tm ⟨rfl, fun _ => List.cons_ne_nil _ _, rfl, rfl, hw', hsw'⟩
      (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
        dfsNext, detPdaApply])
  have h2 : DfsTrace tm x T
      (⟨x.length, T, w', v', o', sw', sv', t0', t1, ans, .popTag0, .pop⟩,
        some t0 :: some sv :: wireBits w ++ none :: st)
      (⟨x.length, T, w', v', o', sw', sv', t0, t1, ans, .popV, .pop⟩,
        some sv :: wireBits w ++ none :: st) :=
    dfsTrace_step tm ⟨rfl, fun _ => List.cons_ne_nil _ _, rfl, rfl, hw', hsw'⟩
      (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
        dfsNext, detPdaApply])
  have h3 : DfsTrace tm x T
      (⟨x.length, T, w', v', o', sw', sv', t0, t1, ans, .popV, .pop⟩,
        some sv :: wireBits w ++ none :: st)
      (⟨x.length, T, w', v', o', 0, sv, t0, t1, ans, .popBits, .pop⟩,
        wireBits w ++ none :: st) :=
    dfsTrace_step tm ⟨rfl, fun _ => List.cons_ne_nil _ _, rfl, rfl, hw', hsw'⟩
      (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
        dfsNext, detPdaApply])
  have h4 : DfsTrace tm x T
      (⟨x.length, T, w', v', o', 0, sv, t0, t1, ans, .popBits, .pop⟩,
        wireBits w ++ none :: st)
      (⟨x.length, T, w', v', o', w, sv, t0, t1, ans, .popBits, .pop⟩,
        none :: st) := by
    obtain ⟨N, hinv, hfin⟩ := dfs_popBits_gen (tm := tm) (x := x) (T := T) (w := w') (v := v')
      (o := o') (sv := sv) (t0 := t0) (t1 := t1) (ret := ans) w 0 .pop (by decide) (none :: st)
    refine ⟨N, fun i hi => ?_, ?_⟩
    · obtain ⟨ha, hb, hc, hd, he, hf⟩ := hinv i hi
      exact ⟨ha, hb, hc, hd, by rw [he]; exact hw', (by simpa using hf : _ ≤ w).trans_lt hw⟩
    · simpa using hfin
  have h5 : DfsTrace tm x T
      (⟨x.length, T, w', v', o', w, sv, t0, t1, ans, .popBits, .pop⟩, none :: st)
      (⟨x.length, T, w, sv, none, 0, sv, t0, t1, ans, .afterPop, .pop⟩, st) :=
    dfsTrace_step tm ⟨rfl, fun _ => List.cons_ne_nil _ _, rfl, rfl, hw', hw⟩
      (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
        dfsNext, detPdaApply])
  exact dfsTrace_trans tm h1 (dfsTrace_trans tm h2
    (dfsTrace_trans tm h3 (dfsTrace_trans tm h4 h5)))

/-- Base-case transition when descending on an already decided outcome `some r`. -/
private theorem dfsTrace_descend_some {x : List Bool} {T w sw : ℕ} {v r sv t0 t1 ret : Bool}
    {op : DetPdaOp} (hop : op ≠ .halt)
    (hw : w < x.length + numGates k State T) (hsw : sw < x.length + numGates k State T)
    (st : List (Option Bool)) :
    DfsTrace tm x T
      (⟨x.length, T, w, v, some r, sw, sv, t0, t1, ret, .descend, op⟩, st)
      (⟨x.length, T, w, v, some r, sw, sv, t0, t1, r, .retMode, .stay⟩, st) := by
  have hlive : (dfsMachine tm).halted
      ⟨x.length, T, w, v, some r, sw, sv, t0, t1, ret, .descend, op⟩ = false := by
    simp [dfsMachine_halted, hop]
  exact dfsTrace_step tm
    ⟨hlive, fun hp => by simp [dfsMachine_pdaOp, dfsMachine_next, dfsNext] at hp, rfl, rfl, hw, hsw⟩
    (by rw [DetPushdownQueryMachine.step, hlive]
        simp [dfsMachine_next, dfsMachine_pdaOp, dfsNext, detPdaApply])

/-- Stack-frame calling convention: pushing caller frame `(w, v, t0, t1)`, running a stack-balanced
child DFS evaluation, and popping the caller frame lands in `.afterPop` with stack `st`. -/
private theorem dfsTrace_call_child {x : List Bool} {T w w_c w' sw' : ℕ}
    {v v_c v' t0 t1 ret ans sv' t0' t1' : Bool} {o_c o' : Option Bool}
    (hw : w < x.length + numGates k State T) (hwc : w_c < x.length + numGates k State T)
    (hw' : w' < x.length + numGates k State T) (hsw' : sw' < x.length + numGates k State T)
    (st : List (Option Bool))
    (hchild : DfsTrace tm x T
      (⟨x.length, T, w_c, v_c, o_c, 0, v, t0, t1, ret, .descend,
          if t1 then .pushTrue else .pushFalse⟩,
        some t1 :: some t0 :: some v :: wireBits w ++ none :: st)
      (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .stay⟩,
        some t1 :: some t0 :: some v :: wireBits w ++ none :: st)) :
    DfsTrace tm x T
      (⟨x.length, T, w_c, v_c, o_c, w, v, t0, t1, ret, .pushBits, .pushDelim⟩, none :: st)
      (⟨x.length, T, w, v, none, 0, v, t0, t1, ans, .afterPop, .pop⟩, st) :=
  dfsTrace_trans tm
    (dfsTrace_pushBits tm (by decide) hwc hw (none :: st))
    (dfsTrace_trans tm hchild (dfsTrace_popFrame tm hw hw' hsw' st))

/-- Core deterministic DFS correctness invariant on the tableau value game:
evaluating any reachable claim `(⟨x.length, T, w, v⟩, o)` with `w < x.length + numGates`
returns to `retMode` with the **exact same stack** `st`, exact Boolean answer `ans ↔ DfsWin`,
never pops an empty stack, and keeps both `w` and `savedW` strictly below `x.length + numGates`. -/
private theorem dfs_eval_correct {x : List Bool} {T : ℕ} :
    ∀ (rk : ℕ) (w : ℕ) (v : Bool) (o : Option Bool)
      (_ : (if o.isSome then 0 else w + 1) ≤ rk)
      (_ : w < x.length + numGates k State T)
      (sw : ℕ) (_ : sw < x.length + numGates k State T)
      (sv t0 t1 ret : Bool) (op : DetPdaOp) (_ : op ≠ .halt)
      (st : List (Option Bool)),
      ∃ (ans : Bool) (w' : ℕ) (v' : Bool) (o' : Option Bool)
        (sw' : ℕ) (sv' t0' t1' : Bool),
        w' < x.length + numGates k State T ∧
        sw' < x.length + numGates k State T ∧
        DfsTrace tm x T
          (⟨x.length, T, w, v, o, sw, sv, t0, t1, ret, .descend, op⟩, st)
          (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .stay⟩, st) ∧
        (ans = true ↔ DfsWin tm x T w v o) := by
  intro rk
  induction rk with
  | zero =>
    intro w v o hrk hw sw hsw sv t0 t1 ret op hop st
    cases o with
    | none => simp at hrk
    | some r => exact ⟨r, w, v, some r, sw, sv, t0, t1, hw, hsw,
        dfsTrace_descend_some tm hop hw hsw st, Iff.rfl⟩
  | succ m ih =>
    intro w v o hrk hw sw hsw sv t0 t1 ret op hop st
    cases o with
    | some r => exact ⟨r, w, v, some r, sw, sv, t0, t1, hw, hsw,
        dfsTrace_descend_some tm hop hw hsw st, Iff.rfl⟩
    | none =>
      have hlive : (dfsMachine tm).halted
          ⟨x.length, T, w, v, none, sw, sv, t0, t1, ret, .descend, op⟩ = false := by
        simp [dfsMachine_halted, hop]
      have hwm : w ≤ m := by simp at hrk; omega
      obtain ⟨w0, v0, o0, hw0, hnxt0, hdec0, hwin0⟩ :=
        dfsLocalNext_spec (tm := tm) (x := x) (T := T) (v := v) hw false
      have hrk0 : (if o0.isSome then 0 else w0 + 1) ≤ m := by
        cases o0 with | some _ => simp | none => have := hdec0 rfl; simp; omega
      have htr_d0 : DfsTrace tm x T
          (⟨x.length, T, w, v, none, sw, sv, t0, t1, ret, .descend, op⟩, st)
          (⟨x.length, T, w0, v0, o0, w, v, false, false, ret, .pushBits, .pushDelim⟩, none :: st) :=
        dfsTrace_step tm
          ⟨hlive, fun hp => by simp [dfsMachine_pdaOp, dfsMachine_next, dfsNext] at hp,
            rfl, rfl, hw, hsw⟩
          (by rw [DetPushdownQueryMachine.step, hlive]
              simp [dfsMachine_next, dfsMachine_query, dfsMachine_pdaOp, dfsQuery, dfsNext,
                hnxt0, detPdaApply])
      obtain ⟨ans0, w0', v0', o0', sw0', sv0', t00', t10', hw0', hsw0', htr_c0, hans0⟩ :=
        ih w0 v0 o0 hrk0 hw0 0 (Nat.zero_lt_of_lt hw) v false false ret .pushFalse (by decide)
          (some false :: some false :: some v :: wireBits w ++ none :: st)
      have htr_0 := dfsTrace_trans tm htr_d0 (dfsTrace_call_child tm hw hw0 hw0' hsw0' st htr_c0)
      obtain ⟨w1, v1, o1, hw1, hnxt1, hdec1, hwin1⟩ :=
        dfsLocalNext_spec (tm := tm) (x := x) (T := T) (v := v) hw true
      have hrk1 : (if o1.isSome then 0 else w1 + 1) ≤ m := by
        cases o1 with | some _ => simp | none => have := hdec1 rfl; simp; omega
      have htr_d1 : DfsTrace tm x T
          (⟨x.length, T, w, v, none, 0, v, false, false, ans0, .afterPop, .pop⟩, st)
          (⟨x.length, T, w1, v1, o1, w, v, ans0, true, ans0, .pushBits, .pushDelim⟩, none :: st) :=
        dfsTrace_step tm ⟨rfl, fun hp => by simp [dfsMachine_pdaOp, dfsMachine_next, dfsNext] at hp,
          rfl, rfl, hw, Nat.zero_lt_of_lt hw⟩
          (by simp [DetPushdownQueryMachine.step, dfsMachine_halted, dfsMachine_next,
            dfsMachine_query, dfsMachine_pdaOp, dfsQuery, dfsNext, hnxt1, detPdaApply])
      obtain ⟨ans1, w1', v1', o1', sw1', sv1', t01', t11', hw1', hsw1', htr_c1, hans1⟩ :=
        ih w1 v1 o1 hrk1 hw1 0 (Nat.zero_lt_of_lt hw) v ans0 true ans0 .pushTrue (by decide)
          (some true :: some ans0 :: some v :: wireBits w ++ none :: st)
      have htr_1 := dfsTrace_trans tm htr_d1 (dfsTrace_call_child tm hw hw1 hw1' hsw1' st htr_c1)
      set u := dfsLocalUniversal tm (⟨x.length, T, w, v⟩, none)
      set ans := if u then (ans0 && ans1) else (ans0 || ans1)
      have htr_comb : DfsTrace tm x T
          (⟨x.length, T, w, v, none, 0, v, ans0, true, ans1, .afterPop, .pop⟩, st)
          (⟨x.length, T, w, v, none, 0, v, ans0, true, ans, .retMode, .stay⟩, st) :=
        dfsTrace_step tm ⟨rfl, fun hp => by simp [dfsMachine, dfsNext] at hp,
          rfl, rfl, hw, Nat.zero_lt_of_lt hw⟩
          (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
            dfsNext, detPdaApply, u, ans])
      refine ⟨ans, w, v, none, 0, v, ans0, true, hw, Nat.zero_lt_of_lt hw,
        dfsTrace_trans tm htr_0 (dfsTrace_trans tm htr_1 htr_comb), ?_⟩
      cases ho : Claim.outcome tm ⟨x, T, w, v⟩ with
      | some r =>
        rw [ho] at hwin0 hwin1
        simp only [DfsWin, wins_position_terminal ho, ans]
        cases u <;> simp [hans0, hans1, hwin0, hwin1]
      | none =>
        rw [ho] at hwin0 hwin1
        have hu : u = Claim.player tm ⟨x, T, w, v⟩ := dfsLocalUniversal_eq tm x T w v none
        simp only [DfsWin, wins_position_nonterminal ho, ← hu, Bool.forall_bool, Bool.exists_bool,
          ans]
        cases u <;> simp [hans0, hans1, hwin0, hwin1]

private theorem dfsQuery_inSpace :
    ComputableInSpace (dfsMachine tm).query encDfsState encNat
      fun st => (encDfsState st).length := by
  have hst := budget_id (enc := encDfsState) (.refl _)
  have hw := encDfsState_w_budget hst
  have hmode := encDfsState_mode_budget hst
  have hq := budget_finite (encC := encBool)
    (fun m : DfsMode => decide (m = .descend ∨ m = .afterPop)) hmode
  refine (budget_ite hq hw (budget_const 0)).of_enc_eq fun st => ?_
  congr 1
  cases hm : st.mode <;> simp [dfsMachine, dfsQuery, hm]

private theorem dfsOp_inSpace :
    ComputableInSpace (dfsMachine tm).pdaOp encDfsState encDetPdaOp
      fun st => (encDfsState st).length :=
  (encDfsState_op_budget (budget_id (enc := encDfsState) (.refl _))).of_enc_eq fun _ => rfl

private theorem dfsAccept_inSpace :
    ComputableInSpace (dfsMachine tm).accept encDfsState encBool
      fun st => (encDfsState st).length :=
  encDfsState_ret_budget (budget_id (enc := encDfsState) (.refl _))

omit [DecidableEq State] in
private theorem dfsStart_inSpace (enc : α ↪ List Bool) (D : ℕ) :
    ComputableInSpace (fun a => dfsStart (k := k) (State := State) D (enc a).length)
      enc encDfsState (fun a => Nat.log2 (enc a).length + 1) := by
  have hn := inputLength_inSpace enc
  have hT := budget_natPow (budget_natAdd hn (budget_const 2)) D
  have hw := outWire_inSpace (k := k) (State := State) hT hn
  exact encDfsState_mk_budget hn hT hw (budget_const true)
    (budget_const (encB := encSilentOption encBool) none) (budget_const 0)
    (budget_const false) (budget_const false) (budget_const false) (budget_const false)
    (budget_const (encB := encFinite DfsMode) .descend)
    (budget_const (encB := encFinite DetPdaOp) .stay)

private theorem dfsLocalGate_budget {γ : Type} {encIn : γ ↪ List Bool} {Bs : γ → ℕ}
    {f : γ → LocalClaim} (hf : ComputableInSpace f encIn encLocalClaim Bs) :
    ComputableInSpace (fun g => dfsLocalGate tm (f g)) encIn encGate Bs :=
  gateCode_inSpace tm (encLocalClaim_length_budget hf) (encLocalClaim_steps_budget hf)
    (budget_natSub (encLocalClaim_wire_budget hf) (encLocalClaim_length_budget hf))

private theorem dfsLocalStepClaim_budget {γ : Type} {encIn : γ ↪ List Bool} {Bs : γ → ℕ}
    {f : γ → LocalClaim} (hf : ComputableInSpace f encIn encLocalClaim Bs) (b : Bool) :
    ComputableInSpace (fun g => dfsLocalStepClaim tm (f g) b) encIn encLocalClaim Bs := by
  have hgate := dfsLocalGate_budget (tm := tm) hf
  have hsel : ComputableInSpace
      (fun g =>
        if b then (dfsLocalGate tm (f g)).2.reverse.headD 0 else (dfsLocalGate tm (f g)).2.headD 0)
      encIn encNat Bs := by
    cases b
    · simpa using budget_headD 0 (snd' hgate)
    · simpa using budget_headD 0 (budget_comp_linear (listReverse encNat) (snd' hgate))
  exact encLocalClaim_mk_budget (encLocalClaim_length_budget hf) (encLocalClaim_steps_budget hf)
    hsel (budget_finite (fun p : Op × Bool => if p.1 = .not then !p.2 else p.2)
      (budget_prod (fst' hgate) (encLocalClaim_value_budget hf)))

private theorem dfsLocalUniversal_inSpace :
    ComputableInSpace (dfsLocalUniversal tm) encLocalState encBool
      fun s => (encLocalState s).length := by
  have hlc := ComputableInSpace.fst encLocalClaim (encSilentOption encBool)
  exact budget_finite (fun q : Op × Bool => playerOf q)
    (budget_prod (fst' (dfsLocalGate_budget (tm := tm) hlc)) (encLocalClaim_value_budget hlc))

private theorem dfsLocalNext_inSpace :
    ComputableInSpace (dfsLocalNext tm)
      (encProd encLocalState (encProd (encSilentOption encBool) encBool)) encLocalState
      fun p => (encProd encLocalState (encProd (encSilentOption encBool) encBool) p).length := by
  have hs := ComputableInSpace.fst encLocalState (encProd (encSilentOption encBool) encBool)
  have hrc := ComputableInSpace.snd encLocalState (encProd (encSilentOption encBool) encBool)
  have hlc := fst' hs
  have hr := fst' hrc
  have hb := snd' hrc
  have hop := fst' (dfsLocalGate_budget (tm := tm) hlc)
  have hq := budget_prod (budget_natLt (encLocalClaim_wire_budget hlc)
      (encLocalClaim_length_budget hlc))
    (budget_prod (budget_optionGetD false hr) (budget_prod hop (encLocalClaim_value_budget hlc)))
  have hout := budget_finite (encC := encSilentOption encBool) outcomeOf hq
  have hnext := budget_ite hb (dfsLocalStepClaim_budget (tm := tm) hlc true)
    (dfsLocalStepClaim_budget (tm := tm) hlc false)
  exact (budget_ite (budget_optionIsSome hout) (budget_prod hlc hout)
    (budget_prod hnext (budget_const (encB := encSilentOption encBool) none))).of_enc_eq
      fun ⟨⟨lc, _⟩, r, b⟩ => by
        cases b <;> cases h : dfsLocalOutcome tm lc r <;>
          simp [dfsLocalNext, dfsLocalOutcome] at h ⊢ <;> simp [h]

/-- Space bound for the four stack-popping modes (`retMode`, `popTag0`, `popV`, `popBits`) of
`dfsNext` (independent of the simulated Turing machine `tm`). -/
private def dfsPopBranch (top : Option (Option Bool)) (st : DfsState) : DfsState :=
  match st.mode with
  | .retMode => match top with
    | some (some t1) => { st with tag1 := t1, mode := .popTag0, op := .pop }
    | _ => { st with op := .halt }
  | .popTag0 => match top with
    | some (some t0) => { st with tag0 := t0, mode := .popV, op := .pop }
    | _ => { st with op := .halt }
  | .popV => match top with
    | some (some pv) => { st with savedV := pv, savedW := 0, mode := .popBits, op := .pop }
    | _ => { st with op := .halt }
  | .popBits => match top with
    | some (some b) => { st with savedW := 2 * st.savedW + b.toNat, mode := .popBits, op := .pop }
    | some none =>
      { st with
        w := st.savedW
        v := st.savedV
        o := none
        savedW := 0
        mode := .afterPop
        op := .pop }
    | none => { st with op := .halt }
  | _ => st

private theorem dfsPopBranch_inSpace (top : Option (Option Bool)) :
    ComputableInSpace (fun p : DfsState × Option Bool => dfsPopBranch top p.1)
      (encProd encDfsState (encSilentOption encBool)) encDfsState
      fun p => (encProd encDfsState (encSilentOption encBool) p).length := by
  have hst := ComputableInSpace.fst encDfsState (encSilentOption encBool)
  have hn := encDfsState_n_budget hst
  have hT := encDfsState_T_budget hst
  have hw := encDfsState_w_budget hst
  have hv := encDfsState_v_budget hst
  have ho := encDfsState_o_budget hst
  have hsw := encDfsState_savedW_budget hst
  have hsv := encDfsState_savedV_budget hst
  have ht0 := encDfsState_tag0_budget hst
  have ht1 := encDfsState_tag1_budget hst
  have hret := encDfsState_ret_budget hst
  have hmode := encDfsState_mode_budget hst
  let cMode (m : DfsMode) :=
    budget_const (encIn := encProd encDfsState (encSilentOption encBool))
      (encB := encFinite DfsMode)
      (Bs := fun p => (encProd encDfsState (encSilentOption encBool) p).length) m
  let cOp (o : DetPdaOp) :=
    budget_const (encIn := encProd encDfsState (encSilentOption encBool))
      (encB := encFinite DetPdaOp)
      (Bs := fun p => (encProd encDfsState (encSilentOption encBool) p).length) o
  have hhalt := encDfsState_mk_budget hn hT hw hv ho hsw hsv ht0 ht1 hret hmode (cOp .halt)
  have hbr_ret : ComputableInSpace
      (fun p : DfsState × Option Bool => match top with
        | some (some t1) => { p.1 with tag1 := t1, mode := .popTag0, op := .pop }
        | _ => { p.1 with op := .halt })
      (encProd encDfsState (encSilentOption encBool)) encDfsState
      fun p => (encProd encDfsState (encSilentOption encBool) p).length := by
    rcases top with _ | _ | t1
    · exact hhalt
    · exact hhalt
    · exact encDfsState_mk_budget hn hT hw hv ho hsw hsv ht0 (budget_const t1) hret
        (cMode .popTag0) (cOp .pop)
  have hbr_t0 : ComputableInSpace
      (fun p : DfsState × Option Bool => match top with
        | some (some t0) => { p.1 with tag0 := t0, mode := .popV, op := .pop }
        | _ => { p.1 with op := .halt })
      (encProd encDfsState (encSilentOption encBool)) encDfsState
      fun p => (encProd encDfsState (encSilentOption encBool) p).length := by
    rcases top with _ | _ | t0
    · exact hhalt
    · exact hhalt
    · exact encDfsState_mk_budget hn hT hw hv ho hsw hsv (budget_const t0) ht1 hret
        (cMode .popV) (cOp .pop)
  have hbr_pv : ComputableInSpace
      (fun p : DfsState × Option Bool => match top with
        | some (some pv) => { p.1 with savedV := pv, savedW := 0, mode := .popBits, op := .pop }
        | _ => { p.1 with op := .halt })
      (encProd encDfsState (encSilentOption encBool)) encDfsState
      fun p => (encProd encDfsState (encSilentOption encBool) p).length := by
    rcases top with _ | _ | pv
    · exact hhalt
    · exact hhalt
    · exact encDfsState_mk_budget hn hT hw hv ho (budget_const 0) (budget_const pv) ht0 ht1 hret
        (cMode .popBits) (cOp .pop)
  have hbr_bits : ComputableInSpace
      (fun p : DfsState × Option Bool => match top with
        | some (some b) =>
            { p.1 with savedW := 2 * p.1.savedW + b.toNat, mode := .popBits, op := .pop }
        | some none =>
            { p.1 with
              w := p.1.savedW
              v := p.1.savedV
              o := none
              savedW := 0
              mode := .afterPop
              op := .pop }
        | none => { p.1 with op := .halt })
      (encProd encDfsState (encSilentOption encBool)) encDfsState
      fun p => (encProd encDfsState (encSilentOption encBool) p).length := by
    rcases top with _ | _ | b
    · exact hhalt
    · exact encDfsState_mk_budget hn hT hsw hsv
        (budget_const (encB := encSilentOption encBool) none)
        (budget_const 0) hsv ht0 ht1 hret (cMode .afterPop) (cOp .pop)
    · exact encDfsState_mk_budget hn hT hw hv ho
        (budget_natAdd (budget_natMul (budget_const 2) hsw) (budget_const b.toNat))
        hsv ht0 ht1 hret (cMode .popBits) (cOp .pop)
  have isM (q : DfsMode) :=
    budget_finite (encC := encBool) (fun m : DfsMode => decide (m = q)) hmode
  refine (budget_ite (isM .retMode) hbr_ret
    (budget_ite (isM .popTag0) hbr_t0
      (budget_ite (isM .popV) hbr_pv
        (budget_ite (isM .popBits) hbr_bits hst)))).of_enc_eq fun ⟨st, _⟩ => ?_
  congr 1
  cases hm : st.mode <;> rcases top with _ | _ | b <;> simp [dfsPopBranch, hm]

private theorem dfsNext_inSpace (top : Option (Option Bool)) :
    ComputableInSpace (fun p : DfsState × Option Bool => (dfsMachine tm).next (p.1, p.2, top))
      (encProd encDfsState (encSilentOption encBool)) encDfsState
      fun p => (encProd encDfsState (encSilentOption encBool) p).length := by
  have hst := ComputableInSpace.fst encDfsState (encSilentOption encBool)
  have hbIn := ComputableInSpace.snd encDfsState (encSilentOption encBool)
  have hn := encDfsState_n_budget hst
  have hT := encDfsState_T_budget hst
  have hw := encDfsState_w_budget hst
  have hv := encDfsState_v_budget hst
  have ho := encDfsState_o_budget hst
  have hsw := encDfsState_savedW_budget hst
  have hsv := encDfsState_savedV_budget hst
  have ht0 := encDfsState_tag0_budget hst
  have ht1 := encDfsState_tag1_budget hst
  have hret := encDfsState_ret_budget hst
  have hmode := encDfsState_mode_budget hst
  have hls := budget_prod (encLocalClaim_mk_budget hn hT hw hv)
    (budget_const (encB := encSilentOption encBool) none)
  have hnxt0 := budget_comp_linear (dfsLocalNext_inSpace (tm := tm))
    (budget_prod hls (budget_prod hbIn (budget_const false)))
  have hnxt1 := budget_comp_linear (dfsLocalNext_inSpace (tm := tm))
    (budget_prod hls (budget_prod hbIn (budget_const true)))
  have huniv := budget_comp_linear (dfsLocalUniversal_inSpace (tm := tm)) hls
  let cMode (m : DfsMode) :=
    budget_const (encIn := encProd encDfsState (encSilentOption encBool))
      (encB := encFinite DfsMode)
      (Bs := fun p => (encProd encDfsState (encSilentOption encBool) p).length) m
  let cOp (o : DetPdaOp) :=
    budget_const (encIn := encProd encDfsState (encSilentOption encBool))
      (encB := encFinite DetPdaOp)
      (Bs := fun p => (encProd encDfsState (encSilentOption encBool) p).length) o
  have pushOp (f : DfsState × Option Bool → Bool)
      (hf : ComputableInSpace f (encProd encDfsState (encSilentOption encBool)) encBool
        fun p => (encProd encDfsState (encSilentOption encBool) p).length) :=
    budget_finite (encC := encFinite DetPdaOp)
      (fun b : Bool => if b then DetPdaOp.pushTrue else .pushFalse) hf
  have hbr_descend := budget_ite (budget_optionIsSome ho)
    (encDfsState_mk_budget hn hT hw hv ho hsw hsv ht0 ht1 (budget_optionGetD false ho)
      (cMode .retMode) (cOp .stay))
    (encDfsState_mk_budget hn hT (encLocalClaim_wire_budget (fst' hnxt0))
      (encLocalClaim_value_budget (fst' hnxt0)) (snd' hnxt0) hw hv (budget_const false)
      (budget_const false) hret (cMode .pushBits) (cOp .pushDelim))
  have hbr_pushBits := budget_ite (budget_natIsZero hsw)
    (encDfsState_mk_budget hn hT hw hv ho hsw hsv ht0 ht1 hret (cMode .pushTag0) (pushOp _ hsv))
    (encDfsState_mk_budget hn hT hw hv ho (budget_natDiv hsw (budget_const 2)) hsv ht0 ht1 hret
      (cMode .pushBits)
      (pushOp _ (budget_natEq (budget_natMod hsw (budget_const 2)) (budget_const 1))))
  have hbr_pushTag0 :=
    encDfsState_mk_budget hn hT hw hv ho hsw hsv ht0 ht1 hret (cMode .pushTag1) (pushOp _ ht0)
  have hbr_pushTag1 :=
    encDfsState_mk_budget hn hT hw hv ho hsw hsv ht0 ht1 hret (cMode .descend) (pushOp _ ht1)
  have hcombRet := budget_ite huniv (budget_boolAnd ht0 hret) (budget_boolOr ht0 hret)
  have hbr_afterPop := budget_ite ht1
    (encDfsState_mk_budget hn hT hw hv ho hsw hsv ht0 ht1 hcombRet (cMode .retMode) (cOp .stay))
    (encDfsState_mk_budget hn hT (encLocalClaim_wire_budget (fst' hnxt1))
      (encLocalClaim_value_budget (fst' hnxt1)) (snd' hnxt1) hw hv hret (budget_const true) hret
      (cMode .pushBits) (cOp .pushDelim))
  have isM (q : DfsMode) :=
    budget_finite (encC := encBool) (fun m : DfsMode => decide (m = q)) hmode
  have hcomb :=
    budget_ite (isM .descend) hbr_descend
      (budget_ite (isM .pushBits) hbr_pushBits
        (budget_ite (isM .pushTag0) hbr_pushTag0
          (budget_ite (isM .pushTag1) hbr_pushTag1
            (budget_ite (isM .afterPop) hbr_afterPop (dfsPopBranch_inSpace top)))))
  refine hcomb.of_enc_eq fun ⟨st, bIn⟩ => ?_
  congr 1
  cases hm : st.mode with
  | descend => cases ho' : st.o <;> simp [dfsMachine, dfsNext, hm, ho']
  | pushBits => by_cases h0 : st.savedW = 0 <;> simp [dfsMachine, dfsNext, hm, h0]
  | pushTag0 | pushTag1 => simp [dfsMachine, dfsNext, hm]
  | retMode | popTag0 | popV | popBits =>
    rcases top with _ | _ | b <;> simp [dfsMachine, dfsNext, dfsPopBranch, hm]
  | afterPop => cases ht1' : st.tag1 <;> simp [dfsMachine, dfsNext, hm, ht1']

end TableauDFS

/-- Complete halting DFS run deciding the `((x.length + 2) ^ D)`-step tableau of `tm` on `x`. -/
private theorem dfsRun_decides_tableau {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) {D : ℕ} (hD : D ≠ 0) (x : List Bool) :
    let T := (x.length + 2) ^ D
    ∃ N : ℕ,
      (∀ i < N, DfsInv tm x T
        ((dfsMachine tm).run x i (dfsStart (k := k) (State := State) D x.length) [])) ∧
      (dfsMachine tm).halted
        ((dfsMachine tm).run x N (dfsStart (k := k) (State := State) D x.length) []).1 = true ∧
      let sf := ((dfsMachine tm).run x N (dfsStart (k := k) (State := State) D x.length) []).1
      sf.n = x.length ∧ sf.T = T ∧
      sf.w < x.length + numGates k State T ∧ sf.savedW < x.length + numGates k State T ∧
      (OutView.ofList (tm.runFrom (tm.initCfg x) T).output = .one true ↔
        (dfsMachine tm).accept sf = true) := by
  intro T
  have hout_lt : outWire k State x.length T < x.length + numGates k State T := outWire_lt _ _
  obtain ⟨ans, w', v', o', sw', sv', t0', t1', hw', hsw', htr, hans⟩ :=
    dfs_eval_correct tm (outWire k State x.length T + 1) (outWire k State x.length T) true none
      (by simp) hout_lt 0 (Nat.zero_lt_of_lt hout_lt) false false false false .stay (by decide) []
  have htr_halt : DfsTrace tm x T
      (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .stay⟩, [])
      (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .halt⟩, []) :=
    dfsTrace_step tm ⟨rfl, fun hp => by simp [dfsMachine, dfsNext] at hp, rfl, rfl, hw', hsw'⟩
      (by simp [DetPushdownQueryMachine.step, DetPushdownQueryMachine.halted, dfsMachine,
        dfsNext, detPdaApply])
  obtain ⟨N, hinv, hfin⟩ := dfsTrace_trans tm htr htr_halt
  have hfin' : (dfsMachine tm).run x N (dfsStart (k := k) (State := State) D x.length) [] =
      (⟨x.length, T, w', v', o', sw', sv', t0', t1', ans, .retMode, .halt⟩, []) := hfin
  refine ⟨N, hinv, by rw [hfin']; rfl, by rw [hfin'], by rw [hfin'], by rw [hfin']; exact hw',
    by rw [hfin']; exact hsw', ?_⟩
  rw [hfin']
  change OutView.ofList (tm.runFrom (tm.initCfg x) T).output = .one true ↔ ans = true
  rw [hans]
  have h2T : x.length < 2 * T := by
    have := Nat.le_self_pow hD (x.length + 2)
    omega
  exact (wins_position_outWire_iff (encLocal x) h2T).symm

/-- Logarithmic bit-length bound for any `DfsState` reachable during `dfsMachine tm`'s run. -/
private theorem exists_encDfsState_length_le {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) {D : ℕ} (hD : D ≠ 0) :
    ∃ C, ∀ (x : List Bool) (s : DfsState) (st : List (Option Bool)),
      (dfsMachine tm).Reachable x (dfsStart (k := k) (State := State) D x.length) s st →
        (encDfsState s).length ≤ C * (Nat.log2 x.length + 1) := by
  obtain ⟨cL, hcL⟩ := exists_length_le_of_replay_localMachine (tm := tm)
  have hwire_sz (x : List Bool) (T w : ℕ) (hw : w < x.length + numGates k State T) :
      Nat.size w ≤ 8 * Nat.size x.length + 12 * Nat.size T + cL := by
    have h1 := hcL ⟨0, 0, 0, true⟩ x T w true [] hw
    rw [NondeterministicQueryMachine.replay_nil] at h1
    have hlen_w : (encNat w).length = Nat.size w := by simp [encNat_apply, Nat.size_eq_bits_len]
    have hle_w : (encNat w).length ≤ (encLocalState (⟨x.length, T, w, true⟩, none)).length := by
      enc_len [encLocalClaim_apply, encSilentOption_none, encBool_apply, List.length_singleton]
    omega
  let cMode := Finset.univ.sup fun m : DfsMode => (encFinite DfsMode m).length
  let cOp := Finset.univ.sup fun o : DetPdaOp => (encFinite DetPdaOp o).length
  refine ⟨200 * (D + cL + cMode + cOp + 8), fun x s st ⟨n, hn⟩ => ?_⟩
  obtain ⟨N, hinv, hhalt, hfn, hfT, hfw, hfsw, -⟩ := dfsRun_decides_tableau tm hD x
  have hbounds : s.n = x.length ∧ s.T = (x.length + 2) ^ D ∧
      s.w < x.length + numGates k State ((x.length + 2) ^ D) ∧
      s.savedW < x.length + numGates k State ((x.length + 2) ^ D) := by
    by_cases hlt : n < N
    · have h := hinv n hlt
      rw [hn] at h
      exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    · obtain ⟨d, rfl⟩ : ∃ d, n = N + d := ⟨n - N, by omega⟩
      rw [DetPushdownQueryMachine.run_add, dfsRun_of_halted tm hhalt d] at hn
      have hs_eq : s = ((dfsMachine tm).run x N
          (dfsStart (k := k) (State := State) D x.length) []).1 := (Prod.mk.inj hn).1.symm
      rw [hs_eq]
      exact ⟨hfn, hfT, hfw, hfsw⟩
  obtain ⟨hsn, hsT, hsw_lt, hssw_lt⟩ := hbounds
  set L := Nat.log2 x.length + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hT_sz : Nat.size ((x.length + 2) ^ D) ≤ 3 * D * L := by
    have hbase : Nat.size (x.length + 2) ≤ L + 1 := Nat.size_le.mpr (by
      have hlt : x.length < 2 ^ L := Nat.lt_log2_self
      have h2 : 2 ≤ 2 ^ L := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2) hL
      rw [pow_succ]
      omega)
    have hpow := Nat.size_pow_le (x.length + 2) D
    have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD
    nlinarith
  have hsz_n : (encNat s.n).length ≤ L := by
    rw [hsn, encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact Nat.lt_log2_self
  have hsz_T : (encNat s.T).length ≤ 3 * D * L := by
    rw [hsT, encNat_apply, Nat.size_eq_bits_len]
    exact hT_sz
  have hx_sz : Nat.size x.length ≤ L := Nat.size_le.mpr Nat.lt_log2_self
  have hcL_L : cL ≤ cL * L := Nat.le_mul_of_pos_right cL hL
  have hsz_w : (encNat s.w).length ≤ (8 + 36 * D + cL) * L := by
    rw [encNat_apply, Nat.size_eq_bits_len,
      show (8 + 36 * D + cL) * L = 8 * L + 12 * (3 * D * L) + cL * L by ring]
    linarith only [hwire_sz x _ s.w hsw_lt, hx_sz, hT_sz, hcL_L]
  have hsz_sw : (encNat s.savedW).length ≤ (8 + 36 * D + cL) * L := by
    rw [encNat_apply, Nat.size_eq_bits_len,
      show (8 + 36 * D + cL) * L = 8 * L + 12 * (3 * D * L) + cL * L by ring]
    linarith only [hwire_sz x _ s.savedW hssw_lt, hx_sz, hT_sz, hcL_L]
  have ho_len : (encSilentOption encBool s.o).length ≤ 2 := by
    cases s.o <;> simp [encSilentOption_none, encSilentOption_some, encBool_apply]
  have hmode_len : (encFinite DfsMode s.mode).length ≤ cMode :=
    Finset.le_sup (f := fun m : DfsMode => (encFinite DfsMode m).length) (Finset.mem_univ s.mode)
  have hop_len : (encFinite DetPdaOp s.op).length ≤ cOp :=
    Finset.le_sup (f := fun o : DetPdaOp => (encFinite DetPdaOp o).length) (Finset.mem_univ s.op)
  have hlin : 2 * L + 2 * (3 * D * L) + 4 * ((8 + 36 * D + cL) * L) +
      2 * cMode + 2 * cOp + 32 ≤ 200 * (D + cL + cMode + cOp + 8) * L := by
    have hcM : cMode ≤ cMode * L := Nat.le_mul_of_pos_right _ hL
    have hcO : cOp ≤ cOp * L := Nat.le_mul_of_pos_right _ hL
    have h32 : 32 ≤ 32 * L := Nat.le_mul_of_pos_right _ hL
    have heq : 2 * L + 2 * (3 * D * L) + 4 * ((8 + 36 * D + cL) * L) +
        2 * (cMode * L) + 2 * (cOp * L) + 32 * L =
        (150 * D + 4 * cL + 2 * cMode + 2 * cOp + 66) * L := by ring
    have hmul := Nat.mul_le_mul_right L (show 150 * D + 4 * cL + 2 * cMode + 2 * cOp + 66 ≤
      200 * (D + cL + cMode + cOp + 8) by omega)
    omega
  enc_len [encDfsState_apply, encBool_apply, List.length_singleton]

/-- **`P ⊆ DetAuxPDASpace(log₂ n)`** [Cook1971]: every polynomial-time language is decided by a
halting deterministic auxiliary pushdown automaton in `O(log n)` work space. -/
theorem P_subset_DetAuxPDASpace_log : P enc ⊆ DetAuxPDASpace enc Nat.log2 := by
  intro A hA
  obtain ⟨e, c₁, c₂, s, k, State, hfin, tm, htm⟩ := mem_P_iff_exists_mem_DTIME.mp hA
  classical
  let := Fintype.ofFinite State
  set D := e + (c₁ + c₂) + 1
  have hD : D ≠ 0 := by omega
  have hle (n : ℕ) : c₁ * n ^ e + c₂ ≤ (n + 2) ^ D := by
    have hne : n ^ e ≤ (n + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    have hpos : 1 ≤ (n + 2) ^ e := Nat.one_le_pow _ _ (by omega)
    have hpow : c₁ + c₂ ≤ (n + 2) ^ (c₁ + c₂) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
    calc c₁ * n ^ e + c₂ ≤ (c₁ + c₂) * (n + 2) ^ e := by nlinarith
      _ ≤ (n + 2) ^ (c₁ + c₂) * (n + 2) ^ e := Nat.mul_le_mul_right _ hpow
      _ = (n + 2) ^ (e + (c₁ + c₂)) := by rw [← pow_add, add_comm (c₁ + c₂) e]
      _ ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨C₀, hC₀⟩ := exists_encDfsState_length_le tm hD
  obtain ⟨k', StackSym', State', hst', hfin', P, C, hdet, hdec⟩ :=
    exists_detAuxPDA_decidesInSpace (dfsMachine tm)
      (dfsQuery_inSpace tm) (dfsNext_inSpace tm) (dfsOp_inSpace tm) (dfsAccept_inSpace tm)
      (fun a => dfsStart (k := k) (State := State) D (enc a).length)
      (fun a => Nat.log2 (enc a).length + 1) (fun _ => le_rfl)
      (dfsStart_inSpace (k := k) (State := State) enc D) (fun _ => rfl)
      ⟨C₀, fun a s st hr => hC₀ (enc a) s st hr⟩
      (fun a => by
        obtain ⟨N, hinv, hhalt, -, -, -, -, hacc⟩ := dfsRun_decides_tableau tm hD (enc a)
        refine ⟨N, fun i hi => ⟨(hinv i hi).1, (hinv i hi).2.1⟩, hhalt, ?_⟩
        obtain ⟨-, hout⟩ := (htm a).runFrom_of_le (hle (enc a).length)
        have hA_iff : a ∈ A ↔
            OutView.ofList (tm.runFrom (tm.initCfg (enc a)) (((enc a).length + 2) ^ D)).output =
              .one true := by
          rw [hout]
          by_cases h : a ∈ A <;> simp [h, indicator, OutView.ofList]
        exact hA_iff.trans hacc)
  exact ⟨k', StackSym', State', hst', hfin', P, C, C, hdet,
    ⟨fun a => ⟨(hdec.1 a).1.mono (by dsimp only; rw [Nat.mul_add, Nat.mul_one]), (hdec.1 a).2⟩,
      hdec.2⟩⟩

end LowerBound

/-! ### 6. Cook's theorem (1971) headlines -/

/-- **Cook's theorem (1971), deterministic form:**
`DetAuxPDASpace(log₂ n) = P` [Cook1971]. -/
theorem DetAuxPDASpace_log_eq_P : DetAuxPDASpace enc Nat.log2 = P enc :=
  Set.Subset.antisymm ((DetAuxPDASpace_subset_AuxPDASpace Nat.log2).trans AuxPDASpace_log_subset_P)
    P_subset_DetAuxPDASpace_log

/-- **Cook's theorem (1971), nondeterministic form:**
`AuxPDASpace(log₂ n) = P` [Cook1971]. -/
theorem AuxPDASpace_log_eq_P : AuxPDASpace enc Nat.log2 = P enc :=
  Set.Subset.antisymm AuxPDASpace_log_subset_P
    (P_subset_DetAuxPDASpace_log.trans (DetAuxPDASpace_subset_AuxPDASpace Nat.log2))

/-- **Cook's theorem (1971), determinization of logspace auxiliary pushdown automata:**
`DetAuxPDASpace(log₂ n) = AuxPDASpace(log₂ n)` [Cook1971]. -/
theorem DetAuxPDASpace_log_eq_AuxPDASpace_log :
    DetAuxPDASpace enc Nat.log2 = AuxPDASpace enc Nat.log2 :=
  DetAuxPDASpace_log_eq_P.trans AuxPDASpace_log_eq_P.symm

end Cslib.Complexity

