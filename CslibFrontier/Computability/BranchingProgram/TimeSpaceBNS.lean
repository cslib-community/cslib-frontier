/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.BranchingProgram.TimeSpace
public import CslibFrontier.Computability.Circuit.Frontier.NOFFormula
public import CslibFrontier.Computability.Communication.NOF.GeneralizedInnerProduct
public import CslibFrontier.Computability.Complexity.Classes.P
public import Cslib.Computability.Languages.Slice
import CslibFrontier.Computability.Communication.ViewProtocol
import CslibFrontier.Computability.Complexity.Classes.P.Slices
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Babai–Nisan–Szegedy time–space tradeoffs for oblivious branching programs

Unconditional time–space tradeoffs `T = Ω(n log(n / (log n · log W)))` for deterministic and
fixed-schedule randomized oblivious branching programs on an explicit pointer-indexed generalized
inner product language `labeledGIPLang`, after Babai, Nisan, and Szegedy [BabaiNisanSzegedy1992]
and Jukna [Jukna2012]:

1. **Oblivious branching programs and bridges (`ObliviousBP`, `RandomizedObliviousBP`):**
   An `ObliviousBP ι α W T` consists of `T` coordinate-indexed transition layers on `Fin W` states,
   together with explicit semantics-preserving embeddings into `BranchingProgram` of size
   `(T + 1) * W` (`ObliviousBP.toBranchingProgram`) and from `MonoidProgram` over
   `Function.End (Fin W)` (`ObliviousBP.ofMonoidProgram`). A `RandomizedObliviousBP ι α W T` is a
   distribution (`PMF`) over transition tables sharing a fixed oblivious schedule `var : Fin T → ι`.

2. **Epoch chopping + Hall block avoidance → NOF protocol compiler
   (`exists_nof_protocol_of_obliviousBP`):**
   Given an oblivious schedule `var : Fin T → Fin n` on a data coordinate pool `D ⊆ Fin n`, letting
   `d ≥ 1` satisfy `2 * T ≤ (d + 1) * #D`, Markov's inequality leaves `#L ≥ #D / 2` variables read
   at most `d` times. Grouping `L`-steps into `q ≤ 4 * d ^ 2 + 1` contiguous epochs of at most
   `B = #L / (2 * d)` `L`-steps each, greedily assigning epochs to `d + 1` player bags, and invoking
   Hall block avoidance (`Cslib.Circuits.Frontier.exists_disjoint_blocks_avoiding_bags`) produces
   `d + 1` pairwise disjoint blocks `X : Fin (d + 1) → Finset (Fin n)` of size
   `#L / (2 * d * (d + 1))` such that every epoch avoids its owning player's block. Any
   deterministic (resp. `ε`-error randomized) oblivious BP with schedule `var` compiles to a
   `(d + 1)`-party `NOF.Protocol` (resp. `NOF.PublicCoin` protocol) on `X` of depth at most
   `(4 * d ^ 2 + 1) * Nat.clog 2 W`.

3. **Explicit pointer-indexed generalized inner product (`labeledGIPSlice`, `labeledGIPLang ∈ P`):**
   Splitting `n` bits into `half = n / 2` data bits and `n - half` control bits encoding
   `(k, m, pointers)` in binary (`bw = Nat.clog 2 (half + 1) + 1` bits per field), any family of
   `k` disjoint `m`-element data blocks embeds `NOF.gip` directly into `labeledGIPSlice n` whenever
   `2 * bw + k * m * bw ≤ n - half`, while `labeledGIPLang ∈ Complexity.P encBits`.

4. **Babai–Nisan–Szegedy time–space tradeoffs:**
   Combining the compiler with `NOF.Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le` and
   `NOF.PublicCoin.two_mul_lt_four_pow_mul_of_ecomplexityFun_gip_le` yields:
   - Deterministic (`bns_obliviousBP_timeSpace_tradeoff`, and on canonical oblivious
     `BranchingProgram` via `ObliviousBP.ofBranchingProgram` in
     `bns_branchingProgram_timeSpace_tradeoff`):
     `2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W)`.
   - `1 / 3`-error randomized (`bns_randomizedObliviousBP_timeSpace_tradeoff`):
     `2 * m < 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W + 2)`.
   In particular, constant-pass (`T ≤ r * n`) randomized oblivious BPs require exponential width
   `W ≥ 2 ^ Ω(n / (r ^ 3 * 4 ^ r * log n))`, and polynomial width `W ≤ n ^ c` forces superlinear
   time `T = Ω(n * log n)`.

## Main definitions

* `Cslib.BranchingPrograms.ObliviousBP`, `Cslib.BranchingPrograms.ObliviousTransitions`,
  `Cslib.BranchingPrograms.RandomizedObliviousBP`: deterministic and fixed-schedule randomized
  oblivious branching programs.
* `Cslib.BranchingPrograms.ObliviousBP.toBranchingProgram`,
  `Cslib.BranchingPrograms.ObliviousBP.ofBranchingProgram`,
  `Cslib.BranchingPrograms.ObliviousBP.ofMonoidProgram`: bridges to and from canonical
  branching-program models.
* `Cslib.BranchingPrograms.labeledGIPSlice`, `Cslib.BranchingPrograms.labeledGIPLang`: explicit
  pointer-indexed generalized inner product.

## Main results

* `Cslib.BranchingPrograms.ObliviousBP.eval_toBranchingProgram`,
  `Cslib.BranchingPrograms.ObliviousBP.eval_ofBranchingProgram`,
  `Cslib.BranchingPrograms.ObliviousBP.eval_ofMonoidProgram`: semantic equivalence of the bridges.
* `Cslib.BranchingPrograms.exists_epochs_and_blocks_of_schedule`: epoch-chopping and Hall
  block-avoidance decomposition for any oblivious schedule.
* `Cslib.BranchingPrograms.exists_nof_publicCoin_of_randomizedObliviousBP`: compilation of
  fixed-schedule randomized oblivious BPs to `NOF.PublicCoin` protocols.
* `Cslib.BranchingPrograms.labeledGIPLang_mem_P`: `labeledGIPLang ∈ P encBits`.
* `Cslib.BranchingPrograms.bns_obliviousBP_timeSpace_tradeoff`,
  `Cslib.BranchingPrograms.bns_branchingProgram_timeSpace_tradeoff`,
  `Cslib.BranchingPrograms.bns_randomizedObliviousBP_timeSpace_tradeoff`: Babai–Nisan–Szegedy
  deterministic (including canonical `BranchingProgram`) and `1 / 3`-error randomized time–space
  tradeoffs on `labeledGIPSlice`.

## References

* [L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for logspace,
  and time-space trade-offs*][BabaiNisanSzegedy1992]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 15][Jukna2012]
-/

public section

namespace Cslib.BranchingPrograms

open Finset BitString Cslib.Communication Cslib.Probability Cslib.Circuits.Frontier
open Turing.MultiTapeTM

/-! ### 1. Deterministic and fixed-schedule randomized oblivious branching programs -/

/-- A deterministic oblivious branching program of width `W` and length `T` over inputs `ι → α`:
at step `t : Fin T` it queries coordinate `var t` and transitions along `step t (x (var t))`. -/
structure ObliviousBP (ι α : Type*) (W T : ℕ) where
  /-- Coordinate read at each layer (oblivious of input and state). -/
  var : Fin T → ι
  /-- Transition function at each layer and letter. -/
  step : Fin T → α → Fin W → Fin W
  /-- Initial state in `Fin W`. -/
  start : Fin W
  /-- Accepting states at layer `T`. -/
  accept : Fin W → Bool

/-- Run steps `[a, b)` of an `ObliviousBP` on input `x` starting from state `s`. -/
@[expose]
def ObliviousBP.runInterval {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T) (x : ι → α)
    (a b : ℕ) (hb : b ≤ T) (s : Fin W) : Fin W :=
  match b with
  | 0 => s
  | b' + 1 =>
    if a ≤ b' then
      P.step ⟨b', hb⟩ (x (P.var ⟨b', hb⟩)) (P.runInterval x a b' (Nat.le_of_succ_le hb) s)
    else s

/-- Output of an `ObliviousBP` on input `x`. -/
@[expose]
def ObliviousBP.eval {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T) (x : ι → α) : Bool :=
  P.accept (P.runInterval x 0 T le_rfl P.start)

theorem ObliviousBP.runInterval_self {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T)
    (x : ι → α) (a : ℕ) (ha : a ≤ T) (s : Fin W) :
    P.runInterval x a a ha s = s := by
  cases a with
  | zero => rfl
  | succ a' => simp [runInterval]

theorem ObliviousBP.runInterval_succ {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T)
    (x : ι → α) {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ T) (s : Fin W) :
    P.runInterval x a (b + 1) hb s =
      P.step ⟨b, hb⟩ (x (P.var ⟨b, hb⟩)) (P.runInterval x a b (Nat.le_of_succ_le hb) s) := by
  simp [runInterval, hab]

theorem ObliviousBP.runInterval_trans {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T)
    (x : ι → α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T) (s : Fin W) :
    P.runInterval x b c hc (P.runInterval x a b (hbc.trans hc) s) =
      P.runInterval x a c hc s := by
  induction c with
  | zero =>
    have hb0 : b = 0 := Nat.le_zero.mp hbc
    have ha0 : a = 0 := Nat.le_zero.mp (hab.trans hbc)
    subst hb0; subst ha0; rfl
  | succ c' ih =>
    rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
    · rw [runInterval_self]
    · have hbc' : b ≤ c' := Nat.lt_succ_iff.mp hlt
      rw [runInterval_succ P x hbc' hc, runInterval_succ P x (hab.trans hbc') hc,
        ih hbc' (Nat.le_of_succ_le hc)]

theorem ObliviousBP.runInterval_congr {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T)
    {x y : ι → α} {a b : ℕ} (hb : b ≤ T) (s : Fin W)
    (hxy : ∀ t : Fin T, a ≤ t.val → t.val < b → x (P.var t) = y (P.var t)) :
    P.runInterval x a b hb s = P.runInterval y a b hb s := by
  induction b with
  | zero => rfl
  | succ b' ih =>
    simp only [runInterval]
    split_ifs with h
    · rw [hxy ⟨b', hb⟩ h (Nat.lt_succ_self b'),
        ih (Nat.le_of_succ_le hb) fun t ha ht => hxy t ha (Nat.lt_succ_of_lt ht)]
    · rfl

/-- Ranked graph representation of an `ObliviousBP` on `Fin (T + 1) × Fin W`, bridging to canonical
`Cslib.BranchingPrograms.BranchingProgram`. -/
def ObliviousBP.toGraph {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T) :
    BranchingProgram.Graph ι α (Fin (T + 1) × Fin W) where
  start := (⟨0, Nat.zero_lt_succ T⟩, P.start)
  node
    | (t, s) =>
      if h : t.val < T then
        .branch (P.var ⟨t.val, h⟩) fun a => (⟨t.val + 1, Nat.succ_lt_succ h⟩, P.step ⟨t.val, h⟩ a s)
      else
        .sink (P.accept s)
  rank
    | (t, _) => T - t.val
  rank_lt := fun p i next a h => by
    rcases p with ⟨t, s⟩
    dsimp only at h ⊢
    split_ifs at h with hlt
    · cases h
      change T - (t.val + 1) < T - t.val
      omega

/-- Compile an `ObliviousBP ι α W T` to a canonical `BranchingProgram ι α` of size `(T + 1) * W`. -/
noncomputable def ObliviousBP.toBranchingProgram {ι α : Type*} {W T : ℕ}
    (P : ObliviousBP ι α W T) : BranchingProgram ι α :=
  P.toGraph.toBranchingProgram

theorem ObliviousBP.size_toBranchingProgram {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T) :
    P.toBranchingProgram.size = (T + 1) * W := by
  simp only [toBranchingProgram, BranchingProgram.Graph.size_toBranchingProgram,
    Fintype.card_prod, Fintype.card_fin]

theorem ObliviousBP.eval_toBranchingProgram {ι α : Type*} {W T : ℕ} (P : ObliviousBP ι α W T)
    (x : ι → α) : P.toBranchingProgram.eval x = P.eval x := by
  have haux : ∀ k : ℕ, ∀ (t : ℕ) (ht : t ≤ T) (s : Fin W), T - t = k →
      P.toGraph.evalNode x (⟨t, Nat.lt_succ_of_le ht⟩, s) =
        P.accept (P.runInterval x t T le_rfl s) := by
    intro k
    induction k with
    | zero =>
      intro t ht s hk
      have htT : t = T := by omega
      subst htT
      rw [P.runInterval_self x t le_rfl s]
      refine BranchingProgram.Graph.evalNode_sink x
        (v := ((⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)), s)) ?_
      simp [toGraph]
    | succ k ih =>
      intro t ht s hk
      have hlt : t < T := by omega
      have hbr : P.toGraph.node (⟨t, Nat.lt_succ_of_le ht⟩, s) =
          .branch (P.var ⟨t, hlt⟩) fun a =>
            (⟨t + 1, Nat.succ_lt_succ hlt⟩, P.step ⟨t, hlt⟩ a s) := by
        simp [toGraph, hlt]
      rw [BranchingProgram.Graph.evalNode_branch x hbr, ih (t + 1) hlt _ (by omega)]
      have hstep : P.runInterval x t (t + 1) hlt s = P.step ⟨t, hlt⟩ (x (P.var ⟨t, hlt⟩)) s := by
        rw [P.runInterval_succ x le_rfl hlt s, P.runInterval_self]
      rw [← hstep, P.runInterval_trans x (Nat.le_succ t) hlt le_rfl s]
  exact (P.toGraph.eval_toBranchingProgram x).trans
    (haux T 0 (Nat.zero_le T) P.start (Nat.sub_zero T))

/-- Convert a `MonoidProgram` over `Function.End (Fin W)` into an `ObliviousBP` of length
`M.toList.length` computing `accept (M.eval x start)`. -/
def ObliviousBP.ofMonoidProgram {ι α : Type*} {W : ℕ}
    (M : MonoidProgram ι α (Function.End (Fin W))) (start : Fin W) (accept : Fin W → Bool) :
    ObliviousBP ι α W M.toList.length where
  var t := (M.toList.reverse[t.val]'(by rw [List.length_reverse]; exact t.isLt)).var
  step t a := (M.toList.reverse[t.val]'(by rw [List.length_reverse]; exact t.isLt)).select a
  start := start
  accept := accept

theorem ObliviousBP.eval_ofMonoidProgram {ι α : Type*} {W : ℕ}
    (M : MonoidProgram ι α (Function.End (Fin W))) (start : Fin W) (accept : Fin W → Bool)
    (x : ι → α) :
    (ObliviousBP.ofMonoidProgram M start accept).eval x = accept (M.eval x start) := by
  have hrun : ∀ (k : ℕ) (hk : k ≤ M.toList.length) (s : Fin W),
      (ObliviousBP.ofMonoidProgram M start accept).runInterval x 0 k hk s =
        ((M.toList.reverse.take k).reverse.map (·.eval x)).prod s := by
    intro k
    induction k with
    | zero => intro _ s; rfl
    | succ k ih =>
      intro hk s
      rw [ObliviousBP.runInterval_succ _ x (Nat.zero_le k) hk s, ih (Nat.le_of_succ_le hk) s]
      have hlen : k < M.toList.reverse.length := by rw [List.length_reverse]; exact hk
      rw [List.take_succ_eq_append_getElem hlen, List.reverse_append, List.reverse_singleton,
        List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
      rfl
  rw [ObliviousBP.eval, MonoidProgram.eval_eq_prod]
  change accept ((ObliviousBP.ofMonoidProgram M start accept).runInterval x 0 M.toList.length
    le_rfl start) = accept ((M.toList.map (·.eval x)).prod start)
  congr 1
  have h := hrun M.toList.length le_rfl start
  simpa only [List.take_of_length_le
      (by rw [List.length_reverse] : M.toList.reverse.length ≤ M.toList.length),
    List.reverse_reverse] using h

/-- Convert a canonical oblivious `BranchingProgram ι α` with horizon `T`
(`hobl : P.IsOblivious T`) into an `ObliviousBP ι α P.size T` of width `P.size`. -/
noncomputable def ObliviousBP.ofBranchingProgram {ι α : Type*} (P : BranchingProgram ι α)
    (T : ℕ) (hobl : P.IsOblivious T) : ObliviousBP ι α P.size T where
  var := Classical.choose hobl
  step _ a v := match P.stepOf v with
    | .sink _ => v
    | .branch _ next => next a
  start := P.start
  accept v := match P.stepOf v with
    | .sink b => b
    | .branch _ _ => false

/-- Semantic equivalence for `ObliviousBP.ofBranchingProgram`: whenever `P.RunsInTime T` and
`P.IsOblivious T`, the converted `ObliviousBP` computes `P.eval` identically. -/
theorem ObliviousBP.eval_ofBranchingProgram {ι α : Type*} (P : BranchingProgram ι α) (T : ℕ)
    (hrun : P.RunsInTime T) (hobl : P.IsOblivious T) (x : ι → α) :
    (ObliviousBP.ofBranchingProgram P T hobl).eval x = P.eval x := by
  have hsched := Classical.choose_spec hobl
  have hiter : ∀ (t : ℕ) (ht : t ≤ T),
      (ObliviousBP.ofBranchingProgram P T hobl).runInterval x 0 t ht P.start =
        P.iterStep x t P.start := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [ObliviousBP.runInterval_succ _ x (Nat.zero_le t) ht P.start,
        ih (Nat.le_of_succ_le ht)]
      have hstep : P.iterStep x (t + 1) P.start = P.oneStep x (P.iterStep x t P.start) :=
        Function.iterate_succ_apply' (P.oneStep x) t P.start
      rw [hstep]
      change (match P.stepOf (P.iterStep x t P.start) with
          | .sink _ => P.iterStep x t P.start
          | .branch _ next => next (x (Classical.choose hobl ⟨t, ht⟩))) =
        P.oneStep x (P.iterStep x t P.start)
      unfold BranchingProgram.oneStep
      cases hst : P.stepOf (P.iterStep x t P.start) with
      | sink b => rfl
      | branch i next =>
        have hi : i = Classical.choose hobl ⟨t, ht⟩ := hsched x t ht i next hst
        rw [hi]
  rw [ObliviousBP.eval]
  change (match P.stepOf ((ObliviousBP.ofBranchingProgram P T hobl).runInterval x 0 T le_rfl
      P.start) with
    | .sink b => b
    | .branch _ _ => false) = P.eval x
  rw [hiter T le_rfl,
    BranchingProgram.stepOf_iterStep_eq_sink_of_evalTime_le P x T P.start (hrun x)]
  rfl

/-- Transition table and acceptance predicate for a fixed oblivious schedule. -/
structure ObliviousTransitions (α : Type*) (W T : ℕ) where
  /-- Transition function at each layer and letter. -/
  step : Fin T → α → Fin W → Fin W
  /-- Initial state in `Fin W`. -/
  start : Fin W
  /-- Accepting states at layer `T`. -/
  accept : Fin W → Bool

/-- Pair a transition table with a fixed schedule `var` to obtain a deterministic `ObliviousBP`. -/
@[expose]
def ObliviousTransitions.toObliviousBP {ι α : Type*} {W T : ℕ} (var : Fin T → ι)
    (tr : ObliviousTransitions α W T) : ObliviousBP ι α W T :=
  ⟨var, tr.step, tr.start, tr.accept⟩

/-- A fixed-schedule public-coin randomized oblivious branching program of width `W` and length
`T`. -/
structure RandomizedObliviousBP (ι α : Type*) (W T : ℕ) where
  /-- Fixed oblivious variable schedule shared across random coins. -/
  var : Fin T → ι
  /-- Distribution over transition tables. -/
  dist : PMF (ObliviousTransitions α W T)

/-- `R` solves `f` with worst-case error at most `ε` on every input `x`. -/
@[expose]
def RandomizedObliviousBP.Solves {ι α : Type*} {W T : ℕ}
    (R : RandomizedObliviousBP ι α W T) (ε : ℝ) (f : (ι → α) → Bool) : Prop :=
  ∀ x : ι → α,
    PMF.errorProb (fun (tr : ObliviousTransitions α W T) x =>
      f x = (tr.toObliviousBP R.var).eval x) R.dist x ≤ ε

/-! ### 2. Epoch chopping, greedy bag packing, and Hall block avoidance -/

/-- Greedy assignment of `q` items of weight `w e ≤ B` (`∑ w e ≤ Total`) to `r + 1` bags. -/
private noncomputable def greedyAssign {r : ℕ} :
    (q : ℕ) → (Fin q → ℕ) → (Fin (r + 1) → ℕ) × (Fin q → Fin (r + 1))
  | 0, _ => (fun _ => 0, Fin.elim0)
  | q + 1, w =>
    let prev := greedyAssign q (fun e : Fin q => w e.castSucc)
    let load := prev.1
    let j₀ : Fin (r + 1) :=
      Classical.choose (Finset.exists_min_image univ load ⟨0, mem_univ 0⟩)
    (Function.update load j₀ (load j₀ + w (Fin.last q)), Fin.snoc prev.2 j₀)

private theorem greedyAssign_spec {r : ℕ} :
    ∀ (q : ℕ) (w : Fin q → ℕ) (B : ℕ),
      (∀ e : Fin q, w e ≤ B) →
      (∀ j : Fin (r + 1), (greedyAssign (r := r) q w).1 j =
          ∑ e : Fin q with (greedyAssign (r := r) q w).2 e = j, w e) ∧
      (∀ j : Fin (r + 1), (greedyAssign (r := r) q w).1 j ≤
          ((∑ e : Fin q, w e) + r * B) / (r + 1))
  | 0, _, _, _ => ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩
  | q + 1, w, B, hB => by
    obtain ⟨hsum_prev, hbd_prev⟩ := greedyAssign_spec q (fun e : Fin q => w e.castSucc) B
      fun e => hB e.castSucc
    let prev := greedyAssign (r := r) q (fun e : Fin q => w e.castSucc)
    let j₀ : Fin (r + 1) :=
      Classical.choose (Finset.exists_min_image univ prev.1 ⟨0, mem_univ 0⟩)
    have hj₀_min : ∀ j : Fin (r + 1), prev.1 j₀ ≤ prev.1 j :=
      (Classical.choose_spec (Finset.exists_min_image univ prev.1 ⟨0, mem_univ 0⟩)).2 |>
        fun h j => h j (mem_univ j)
    have hsum_all : (∑ j : Fin (r + 1), prev.1 j) = ∑ e : Fin q, w e.castSucc := by
      have h1 : (∑ j : Fin (r + 1), prev.1 j) =
          ∑ j : Fin (r + 1), ∑ e : Fin q with prev.2 e = j, w e.castSucc :=
        sum_congr rfl fun j _ => hsum_prev j
      rw [h1, Finset.sum_fiberwise_of_maps_to (g := prev.2) (fun _ _ => mem_univ _)]
    have hmul_min : (r + 1) * prev.1 j₀ ≤ ∑ e : Fin q, w e.castSucc := by
      rw [← hsum_all]
      calc (r + 1) * prev.1 j₀ = ∑ _j : Fin (r + 1), prev.1 j₀ := by simp
        _ ≤ ∑ j : Fin (r + 1), prev.1 j := sum_le_sum fun j _ => hj₀_min j
    constructor
    · intro j
      have hassign_snd : (greedyAssign (r := r) (q + 1) w).2 = Fin.snoc prev.2 j₀ := rfl
      have hassign_fst : (greedyAssign (r := r) (q + 1) w).1 =
          Function.update prev.1 j₀ (prev.1 j₀ + w (Fin.last q)) := rfl
      rw [hassign_fst, hassign_snd, sum_filter, Fin.sum_univ_castSucc]
      have hcast :
          (∑ e : Fin q,
            if Fin.snoc (α := fun _ => Fin (r + 1)) prev.2 j₀ e.castSucc = j then w e.castSucc
            else 0) = prev.1 j := by
        rw [hsum_prev j, sum_filter]
        exact sum_congr rfl fun e _ => by
          rw [Fin.snoc_castSucc (α := fun _ => Fin (r + 1))]
      simp only [Fin.snoc_last]
      rw [hcast]
      by_cases hj : j = j₀
      · subst hj; simp
      · have hne : j₀ ≠ j := fun h => hj h.symm
        simp [hj, hne]
    · intro j
      dsimp only [greedyAssign]
      rw [Fin.sum_univ_castSucc]
      by_cases hj : j = j₀
      · subst hj
        rw [Function.update_self]
        have hlast : w (Fin.last q) ≤ B := hB (Fin.last q)
        have hmul : (r + 1) * (prev.1 j₀ + w (Fin.last q)) ≤
            (∑ e : Fin q, w e.castSucc) + w (Fin.last q) + r * B := by
          calc (r + 1) * (prev.1 j₀ + w (Fin.last q))
              = (r + 1) * prev.1 j₀ + w (Fin.last q) + r * w (Fin.last q) := by ring
            _ ≤ (∑ e : Fin q, w e.castSucc) + w (Fin.last q) + r * B :=
                Nat.add_le_add (Nat.add_le_add_right hmul_min _) (Nat.mul_le_mul_left r hlast)
        refine (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr ?_
        rw [Nat.succ_eq_add_one, mul_comm]
        exact hmul
      · rw [Function.update_of_ne hj]
        exact (hbd_prev j).trans (Nat.div_le_div_right (by omega))

/-- Markov's inequality for read frequencies: if `2 * T ≤ (d + 1) * #D`, then at least half of `D`
consists of coordinates queried at most `d` times by `var : Fin T → Fin n`. -/
private theorem lightPool_card_ge_half {n T d : ℕ} (var : Fin T → Fin n) (D : Finset (Fin n))
    (hT : 2 * T ≤ (d + 1) * D.card) :
    D.card ≤ 2 * (D.filter fun i => #(univ.filter fun t : Fin T => var t = i) ≤ d).card := by
  classical
  let L := D.filter fun i => #(univ.filter fun t : Fin T => var t = i) ≤ d
  let H := D.filter fun i => ¬ (#(univ.filter fun t : Fin T => var t = i) ≤ d)
  have hH_sum : (d + 1) * H.card ≤ T := by
    calc (d + 1) * H.card
        = ∑ _i ∈ H, (d + 1) := by simp [mul_comm]
      _ ≤ ∑ i ∈ H, #(univ.filter fun t : Fin T => var t = i) :=
          sum_le_sum fun i hi => by
            have := (mem_filter.mp hi).2
            omega
      _ = #(H.biUnion fun i => univ.filter fun t : Fin T => var t = i) := by
          rw [card_biUnion]
          intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro t ha hb
          exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
      _ ≤ T := (card_le_univ _).trans_eq (by simp)
  have hDLH : L.card + H.card = D.card := by
    have hdisj : Disjoint L H := disjoint_filter.mpr fun _ _ h₁ h₂ => h₂ h₁
    rw [← card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp only [L, H, mem_union, mem_filter]
    tauto
  change D.card ≤ 2 * L.card
  have h2H : 2 * H.card ≤ D.card := by
    have hmul : (d + 1) * (2 * H.card) ≤ (d + 1) * D.card := by
      rw [Nat.mul_left_comm]
      exact (Nat.mul_le_mul_left 2 hH_sum).trans hT
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos d)
  omega

/-- Strict monotonicity of the `L`-step prefix count across any `L`-step `a < b`. -/
private theorem prefCount_lt_of_lt {n T : ℕ} (var : Fin T → Fin n) (L : Finset (Fin n))
    {a : Fin T} {b : ℕ} (hab : a.val < b) (haL : var a ∈ L) :
    #(univ.filter fun u : Fin T => u.val < a.val ∧ var u ∈ L) <
      #(univ.filter fun u : Fin T => u.val < b ∧ var u ∈ L) := by
  classical
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.1.trans hab,
    (mem_filter.mp hu).2.2⟩, fun heq => ?_⟩
  have ha_in : a ∈ univ.filter fun u : Fin T => u.val < b ∧ var u ∈ L :=
    mem_filter.mpr ⟨mem_univ _, hab, haL⟩
  rw [← heq] at ha_in
  exact lt_irrefl _ (mem_filter.mp ha_in).2.1

/-- Any window `[c₁, c₂)` where the `L`-step prefix count stays inside `[lo, lo + B)` contains at
most `B` steps reading `L`, because the prefix count strictly increases across every `L`-step. -/
private theorem card_window_steps_le_of_prefCount {n T : ℕ} (var : Fin T → Fin n)
    (L : Finset (Fin n)) (c₁ c₂ lo B : ℕ)
    (hlo : ∀ t : Fin T, c₁ ≤ t.val →
      lo ≤ #(univ.filter fun u : Fin T => u.val < t.val ∧ var u ∈ L))
    (hhi : ∀ t : Fin T, t.val < c₂ → var t ∈ L →
      #(univ.filter fun u : Fin T => u.val < t.val ∧ var u ∈ L) < lo + B) :
    #(univ.filter fun t : Fin T => c₁ ≤ t.val ∧ t.val < c₂ ∧ var t ∈ L) ≤ B := by
  classical
  let prefCount (t : ℕ) : ℕ := #(univ.filter fun u : Fin T => u.val < t ∧ var u ∈ L)
  let S := univ.filter fun t : Fin T => c₁ ≤ t.val ∧ t.val < c₂ ∧ var t ∈ L
  have hinj : Set.InjOn (fun t : Fin T => prefCount t.val - lo) S := fun t₁ ht₁ t₂ ht₂ heq => by
    have hge1 : lo ≤ prefCount t₁.val := hlo t₁ (mem_filter.mp ht₁).2.1
    have hge2 : lo ≤ prefCount t₂.val := hlo t₂ (mem_filter.mp ht₂).2.1
    have hpeq : prefCount t₁.val = prefCount t₂.val := by
      dsimp at heq
      omega
    by_contra hne
    rcases Nat.lt_or_gt.mp (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact (prefCount_lt_of_lt var L hlt (mem_filter.mp ht₁).2.2.2).ne hpeq
    · exact (prefCount_lt_of_lt var L hlt (mem_filter.mp ht₂).2.2.2).ne hpeq.symm
  calc S.card
      = (S.image fun t : Fin T => prefCount t.val - lo).card := (card_image_of_injOn hinj).symm
    _ ≤ (Finset.range B).card := card_le_card fun v hv => by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        obtain ⟨hge, hlt, htL⟩ := (mem_filter.mp ht).2
        have h1 : lo ≤ prefCount t.val := hlo t hge
        have h2 : prefCount t.val < lo + B := hhi t hlt htL
        rw [mem_range]
        omega
    _ = B := card_range B

/-- Every step `t : Fin T` belongs to a unique half-open interval `[cut e, cut (e + 1))` for any
monotone partition `0 = cut 0 ≤ … ≤ cut q = T`. -/
private theorem existsUnique_epoch_of_monotone_cuts {T q : ℕ} (cut : Fin (q + 1) → ℕ)
    (h0 : cut 0 = 0) (hlast : cut (Fin.last q) = T) (hmono : Monotone cut) (t : Fin T) :
    ∃! e : Fin q, cut e.castSucc ≤ t.val ∧ t.val < cut e.succ := by
  classical
  have huniq (e₁ e₂ : Fin q) (h1 : cut e₁.castSucc ≤ t.val ∧ t.val < cut e₁.succ)
      (h2 : cut e₂.castSucc ≤ t.val ∧ t.val < cut e₂.succ) : e₁ = e₂ := by
    by_contra hne
    rcases Nat.lt_or_gt.mp (fun h => hne (Fin.ext h)) with hlt | hlt
    · have := hmono (show e₁.succ ≤ e₂.castSucc from
        Fin.le_def.mpr (by change e₁.val + 1 ≤ e₂.val; omega))
      omega
    · have := hmono (show e₂.succ ≤ e₁.castSucc from
        Fin.le_def.mpr (by change e₂.val + 1 ≤ e₁.val; omega))
      omega
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hq : q = 0 := by omega
    have hl : (Fin.last q : Fin (q + 1)) = 0 := Fin.ext (by simp [hq])
    have hT0 : T = 0 := hlast.symm.trans (hl ▸ h0)
    exact absurd t.isLt (by omega)
  have hne : (univ.filter fun e : Fin q => t.val < cut e.succ).Nonempty :=
    ⟨⟨q - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
      have hl : (⟨q - 1, by omega⟩ : Fin q).succ = Fin.last q := Fin.ext (by dsimp; omega)
      rw [hl, hlast]
      exact t.isLt⟩⟩
  let e₀ := (univ.filter fun e : Fin q => t.val < cut e.succ).min' hne
  have he₀ : cut e₀.castSucc ≤ t.val ∧ t.val < cut e₀.succ := by
    refine ⟨?_, (mem_filter.mp (Finset.min'_mem _ hne)).2⟩
    by_cases h0e : e₀.val = 0
    · rw [show e₀.castSucc = 0 from Fin.ext h0e, h0]
      exact Nat.zero_le _
    · let e_prev : Fin q := ⟨e₀.val - 1, by omega⟩
      have hnot : e_prev ∉ univ.filter fun e : Fin q => t.val < cut e.succ := fun hmem =>
        (Finset.min'_le _ e_prev hmem).not_gt (Fin.lt_def.mpr (by dsimp [e_prev]; omega))
      simp only [mem_filter, mem_univ, true_and, not_lt] at hnot
      rwa [show e_prev.succ = e₀.castSucc from Fin.ext (by dsimp [e_prev]; omega)] at hnot
  exact ⟨e₀, he₀, fun e he => huniq e e₀ he he₀⟩

/-- Chop `Fin T` into `q ≤ 4 * d ^ 2 + 1` contiguous epochs so each epoch contains at most
`B := L.card / (2 * d)` steps reading `L`, given that every coordinate in `L` is read `≤ d` times
and `4 * d ≤ L.card`. -/
private theorem exists_epoch_cuts_of_lightPool {n T d : ℕ} (hd : 1 ≤ d)
    (var : Fin T → Fin n) (L : Finset (Fin n))
    (hL_read : ∀ i ∈ L, #(univ.filter fun t : Fin T => var t = i) ≤ d)
    (hL_ge4d : 4 * d ≤ L.card) :
    let B := L.card / (2 * d)
    ∃ (q : ℕ) (cut : Fin (q + 1) → ℕ),
      q ≤ 4 * d ^ 2 + 1 ∧ cut 0 = 0 ∧ cut (Fin.last q) = T ∧ Monotone cut ∧
      (∀ e : Fin q,
        #(univ.filter fun t : Fin T => cut e.castSucc ≤ t.val ∧ t.val < cut e.succ ∧ var t ∈ L) ≤
          B) ∧
      #(univ.filter fun u : Fin T => u.val < T ∧ var u ∈ L) ≤ d * L.card := by
  classical
  intro B
  have hB_pos : 0 < B := Nat.div_pos (by omega) (by omega)
  let prefCount (t : ℕ) : ℕ := #(univ.filter fun u : Fin T => u.val < t ∧ var u ∈ L)
  have hpref_mono : Monotone prefCount := fun a b hab =>
    card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _,
      lt_of_lt_of_le (mem_filter.mp hu).2.1 hab, (mem_filter.mp hu).2.2⟩
  have hpref_T : prefCount T ≤ d * L.card := by
    have hsub : (univ.filter fun u : Fin T => u.val < T ∧ var u ∈ L) ⊆
        L.biUnion fun i => univ.filter fun u : Fin T => var u = i := fun u hu =>
      mem_biUnion.mpr ⟨var u, (mem_filter.mp hu).2.2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    calc prefCount T ≤ #(L.biUnion fun i => univ.filter fun u : Fin T => var u = i) :=
          card_le_card hsub
      _ ≤ ∑ i ∈ L, #(univ.filter fun u : Fin T => var u = i) := card_biUnion_le
      _ ≤ ∑ _i ∈ L, d := sum_le_sum fun i hi => hL_read i hi
      _ = d * L.card := by simp [mul_comm]
  set q : ℕ := (d * L.card) / B + 1
  have hq_le : q ≤ 4 * d ^ 2 + 1 := by
    have h4dB : L.card ≤ 4 * d * B := by
      have hdiv : 2 * d * B + L.card % (2 * d) = L.card := Nat.div_add_mod L.card (2 * d)
      have hmod := Nat.mod_lt L.card (by omega : 0 < 2 * d)
      have h2dB : 2 * d ≤ 2 * d * B := Nat.le_mul_of_pos_right _ hB_pos
      have h4 : 4 * d * B = 2 * d * B + 2 * d * B := by ring
      omega
    have hdiv_le : (d * L.card) / B ≤ 4 * d ^ 2 :=
      Nat.div_le_of_le_mul ((Nat.mul_le_mul_left d h4dB).trans_eq (by ring))
    omega
  let cutSet (e : Fin (q + 1)) : Finset ℕ :=
    (Finset.range (T + 1)).filter fun t => e.val * B ≤ prefCount t
  let cut (e : Fin (q + 1)) : ℕ :=
    if e.val = q then T else if h : (cutSet e).Nonempty then (cutSet e).min' h else T
  have hcut_le_T (e : Fin (q + 1)) : cut e ≤ T := by
    dsimp only [cut]
    split_ifs with h1 h2
    · exact le_rfl
    · exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (Finset.min'_mem _ h2)).1)
    · exact le_rfl
  have hcut_lt_iff (e : Fin (q + 1)) (t : ℕ) (ht : t < T) :
      t < cut e ↔ prefCount t < e.val * B ∨ e.val = q := by
    dsimp only [cut]
    split_ifs with h1 h2
    · simp [h1, ht]
    · simp only [h1, or_false]
      refine ⟨fun hlt => ?_, fun hlt => ?_⟩
      · by_contra hge
        have hle := Finset.min'_le (cutSet e) t
          (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht.le), not_lt.mp hge⟩)
        omega
      · have hge := (mem_filter.mp (Finset.min'_mem (cutSet e) h2)).2
        by_contra hge_t
        have := hpref_mono (not_lt.mp hge_t)
        omega
    · simp only [h1, or_false, ht, true_iff]
      by_contra hge
      exact h2 ⟨t, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht.le), not_lt.mp hge⟩⟩
  have hcut_0 : cut 0 = 0 := by
    have h0 : 0 ∈ cutSet 0 := mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ T), by simp⟩
    have hq0 : (0 : Fin (q + 1)).val ≠ q := by simp [q]
    dsimp only [cut]
    rw [ite_eq_right hq0, dite_eq_left ⟨0, h0⟩]
    exact Nat.le_zero.mp (Finset.min'_le _ 0 h0)
  have hcut_mono : Monotone cut := fun e₁ e₂ he => by
    by_cases hT2 : cut e₂ = T
    · exact hT2 ▸ hcut_le_T e₁
    · have hlt2 : cut e₂ < T := lt_of_le_of_ne (hcut_le_T e₂) hT2
      by_contra hgt
      have h1 := (hcut_lt_iff e₁ (cut e₂) hlt2).mp (not_le.mp hgt)
      have h2 := (hcut_lt_iff e₂ (cut e₂) hlt2).not.mp (lt_irrefl _)
      push Not at h2
      rcases h1 with hltp | hq1
      · have hmul : e₁.val * B ≤ e₂.val * B := Nat.mul_le_mul_right B he
        omega
      · exact h2.2 (by have := e₂.isLt; omega)
  refine ⟨q, cut, hq_le, hcut_0, by simp [cut], hcut_mono, fun e => ?_, hpref_T⟩
  refine card_window_steps_le_of_prefCount var L (cut e.castSucc) (cut e.succ) (e.val * B) B
    (fun t hge => ?_) (fun t hlt htL => ?_)
  · have hnot := (hcut_lt_iff e.castSucc t.val t.isLt).not.mp (not_lt.mpr hge)
    push Not at hnot
    exact hnot.1
  · change prefCount t.val < e.val * B + B
    rw [show e.val * B + B = (e.val + 1) * B by ring]
    rcases (hcut_lt_iff e.succ t.val t.isLt).mp hlt with hltp | hq1
    · exact hltp
    · have h1 : prefCount t.val < prefCount T := prefCount_lt_of_lt var L t.isLt htL
      have h2 : d * L.card < q * B := by
        dsimp only [q]
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.lt_div_mul_add hB_pos
      have h3 : (e.val + 1) * B = q * B := by
        simpa only [Fin.val_succ] using congrArg (· * B) hq1
      omega

/-- **Epoch chopping + Hall block avoidance for any oblivious schedule**:
given `var : Fin T → Fin n`, a data pool `D : Finset (Fin n)`, and `d ≥ 1` with
`2 * T ≤ (d + 1) * #D` and `8 * d ≤ #D`, there exist `q ≤ 4 * d ^ 2 + 1` contiguous epoch
boundaries `0 = cut 0 ≤ cut 1 ≤ … ≤ cut q = T`, epoch owners `owner : Fin q → Fin (d + 1)`, and
`d + 1` pairwise disjoint blocks `X : Fin (d + 1) → Finset (Fin n)` inside `D` of exact size
`#D / (4 * d * (d + 1))` such that every step `t` in epoch `e` (`cut e ≤ t < cut (e + 1)`) avoids
`X (owner e)`. -/
theorem exists_epochs_and_blocks_of_schedule {n T d : ℕ} (hd : 1 ≤ d)
    (var : Fin T → Fin n) (D : Finset (Fin n))
    (hT : 2 * T ≤ (d + 1) * D.card) (hD : 8 * d ≤ D.card) :
    ∃ (q : ℕ) (cut : Fin (q + 1) → ℕ) (owner : Fin q → Fin (d + 1))
      (X : Fin (d + 1) → Finset (Fin n)),
      q ≤ 4 * d ^ 2 + 1 ∧
      cut 0 = 0 ∧ cut (Fin.last q) = T ∧ Monotone cut ∧
      Pairwise (fun j₁ j₂ => Disjoint (X j₁) (X j₂)) ∧
      (∀ j : Fin (d + 1), X j ⊆ D ∧ (X j).card = D.card / (4 * d * (d + 1))) ∧
      ∀ (e : Fin q) (t : Fin T), cut e.castSucc ≤ t.val → t.val < cut e.succ →
        var t ∉ X (owner e) := by
  classical
  let L : Finset (Fin n) := D.filter fun i => #(univ.filter fun t : Fin T => var t = i) ≤ d
  have hL_card : D.card ≤ 2 * L.card := lightPool_card_ge_half var D hT
  have hL_ge4d : 4 * d ≤ L.card := by omega
  set B : ℕ := L.card / (2 * d)
  obtain ⟨q, cut, hq_le, hcut_0, hcut_last, hcut_mono, hepoch_le, hpref_T⟩ :=
    exists_epoch_cuts_of_lightPool hd var L (fun _ hi => (mem_filter.mp hi).2) hL_ge4d
  let epochSteps (e : Fin q) : Finset (Fin T) :=
    univ.filter fun t : Fin T => cut e.castSucc ≤ t.val ∧ t.val < cut e.succ ∧ var t ∈ L
  let wEpoch (e : Fin q) : ℕ := (epochSteps e).card
  let assign := greedyAssign (r := d) q wEpoch
  let owner : Fin q → Fin (d + 1) := assign.2
  obtain ⟨hload_sum, hload_bd⟩ := greedyAssign_spec (r := d) q wEpoch B hepoch_le
  have huniq_epoch (t : Fin T) :=
    existsUnique_epoch_of_monotone_cuts cut hcut_0 hcut_last hcut_mono t
  have hdisj_epoch (e₁ e₂ : Fin q) (t : Fin T)
      (h1 : cut e₁.castSucc ≤ t.val ∧ t.val < cut e₁.succ)
      (h2 : cut e₂.castSucc ≤ t.val ∧ t.val < cut e₂.succ) : e₁ = e₂ :=
    (huniq_epoch t).unique h1 h2
  have hsum_wEpoch : ∑ e : Fin q, wEpoch e ≤ d * L.card := by
    have hdisj : Pairwise fun e₁ e₂ : Fin q => Disjoint (epochSteps e₁) (epochSteps e₂) :=
      fun e₁ e₂ hne => Finset.disjoint_left.mpr fun t h₁ h₂ =>
        hne (hdisj_epoch e₁ e₂ t ⟨(mem_filter.mp h₁).2.1, (mem_filter.mp h₁).2.2.1⟩
          ⟨(mem_filter.mp h₂).2.1, (mem_filter.mp h₂).2.2.1⟩)
    have hsub : univ.biUnion epochSteps ⊆ univ.filter fun u : Fin T => u.val < T ∧ var u ∈ L :=
      fun t ht => by
        obtain ⟨e, _, hte⟩ := mem_biUnion.mp ht
        exact mem_filter.mpr ⟨mem_univ _, t.isLt, (mem_filter.mp hte).2.2.2⟩
    calc ∑ e : Fin q, wEpoch e
        = (univ.biUnion epochSteps).card := (card_biUnion fun a _ b _ h => hdisj h).symm
      _ ≤ #(univ.filter fun u : Fin T => u.val < T ∧ var u ∈ L) := card_le_card hsub
      _ ≤ d * L.card := hpref_T
  let bags (j : Fin (d + 1)) : Finset (Fin n) :=
    L.filter fun i => ∃ (e : Fin q) (t : Fin T),
      owner e = j ∧ cut e.castSucc ≤ t.val ∧ t.val < cut e.succ ∧ var t = i
  have hread : ∀ i ∈ L, #(univ.filter fun j : Fin (d + 1) => i ∈ bags j) ≤ d := fun i hi => by
    let bagOfStep (t : Fin T) : Fin (d + 1) := owner (Classical.choose (huniq_epoch t).exists)
    have hsurj : Set.SurjOn bagOfStep (univ.filter fun t : Fin T => var t = i)
        (univ.filter fun j : Fin (d + 1) => i ∈ bags j) := fun j hj => by
      obtain ⟨e, t, ho, h1, h2, hvar⟩ := (mem_filter.mp (mem_filter.mp hj).2).2
      refine ⟨t, mem_filter.mpr ⟨mem_univ t, hvar⟩, ?_⟩
      dsimp only [bagOfStep]
      rw [hdisj_epoch (Classical.choose (huniq_epoch t).exists) e t
        (Classical.choose_spec (huniq_epoch t).exists) ⟨h1, h2⟩, ho]
    exact (Finset.card_le_card_of_surjOn bagOfStep hsurj).trans (mem_filter.mp hi).2
  set cap : ℕ := (d * L.card + d * B) / (d + 1)
  have hcap : ∀ j : Fin (d + 1), #(L ∩ bags j) ≤ cap := fun j => by
    let stepsJ : Finset (Fin T) := (univ.filter fun e : Fin q => owner e = j).biUnion epochSteps
    have hsurj :
        Set.SurjOn var (stepsJ : Set (Fin T)) ((L ∩ bags j : Finset (Fin n)) : Set (Fin n)) :=
      fun i hi => by
        obtain ⟨hiL, hib⟩ := mem_inter.mp (Finset.mem_coe.mp hi)
        obtain ⟨e, t, ho, h1, h2, hvar⟩ := (mem_filter.mp hib).2
        exact ⟨t, Finset.mem_coe.mpr (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ e, ho⟩,
          mem_filter.mpr ⟨mem_univ t, h1, h2, hvar.symm ▸ hiL⟩⟩), hvar⟩
    calc #(L ∩ bags j) ≤ stepsJ.card := Finset.card_le_card_of_surjOn var hsurj
      _ ≤ ∑ e : Fin q with owner e = j, (epochSteps e).card := card_biUnion_le
      _ = assign.1 j := (hload_sum j).symm
      _ ≤ ((∑ e : Fin q, wEpoch e) + d * B) / (d + 1) := hload_bd j
      _ ≤ cap := Nat.div_le_div_right (Nat.add_le_add_right hsum_wEpoch _)
  set m₀ : ℕ := D.card / (4 * d * (d + 1))
  have h2dm : 2 * d * (d + 1) * m₀ ≤ L.card := by
    have h1 : 2 * (2 * d * (d + 1) * m₀) ≤ D.card := by
      simpa only [← Nat.mul_assoc] using Nat.mul_div_le D.card (4 * d * (d + 1))
    omega
  have hq_tot : (d + 1) * m₀ ≤ L.card :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * d)).trans
      (by simpa only [Nat.mul_assoc] using h2dm)
  have hq_cap : cap + d * m₀ ≤ L.card := by
    have h2dB : 2 * (d * B) ≤ L.card := by
      simpa only [Nat.mul_assoc] using Nat.mul_div_le L.card (2 * d)
    have hmul : (d * L.card + d * B) + (d * m₀) * (d + 1) ≤ (d + 1) * L.card := by
      have h3 : 2 * ((d * m₀) * (d + 1)) = 2 * d * (d + 1) * m₀ := by ring
      have h4 : 2 * ((d + 1) * L.card) = 2 * (d * L.card) + 2 * L.card := by ring
      omega
    calc cap + d * m₀ = ((d * L.card + d * B) + (d * m₀) * (d + 1)) / (d + 1) :=
          (Nat.add_mul_div_right _ _ (Nat.succ_pos d)).symm
      _ ≤ ((d + 1) * L.card) / (d + 1) := Nat.div_le_div_right hmul
      _ = L.card := Nat.mul_div_right L.card (Nat.succ_pos d)
  obtain ⟨X, hdisj, hX⟩ := exists_disjoint_blocks_avoiding_bags L bags hread hcap hq_tot hq_cap
  refine ⟨q, cut, owner, X, hq_le, hcut_0, hcut_last, hcut_mono, hdisj,
    fun j => ⟨(hX j).1.trans (filter_subset _ _), (hX j).2.1⟩, fun e t h1 h2 hmem => ?_⟩
  exact Finset.disjoint_left.mp (hX (owner e)).2.2 hmem
    (mem_filter.mpr ⟨(hX (owner e)).1 hmem, e, t, rfl, h1, h2, rfl⟩)

/-! ### 3. Compiling deterministic and randomized oblivious BPs to NOF protocols -/

/-- Embed `k`-party bit-strings `Fin k → BitString m` into `BitString n` along pairwise disjoint
blocks `X j` with indexing bijections `β j : Fin m ≃ X j`, filling outside coordinates with `z`. -/
@[expose]
noncomputable def embedPartyBlocks {k n m : ℕ} (X : Fin k → Finset (Fin n))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n) (y : Fin k → BitString m) : BitString n :=
  embedBlocks X z fun j a => y j ((β j).symm a)

/-- Player `pl` reconstructs every bit of `embedPartyBlocks` outside `X pl` from `NOF.view pl y`. -/
private noncomputable def reconstructParty {k n m : ℕ} (X : Fin k → Finset (Fin n))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n) (pl : Fin k)
    (v : NOF.View (fun _ : Fin k => BitString m) pl) (i : Fin n) : Bool :=
  open Classical in
  if h : ∃ j : {j : Fin k // j ≠ pl}, i ∈ X j.val then
    v (Classical.choose h) ((β (Classical.choose h).val).symm ⟨i, Classical.choose_spec h⟩)
  else z i

private theorem reconstructParty_eq_embedPartyBlocks {k n m : ℕ} {X : Fin k → Finset (Fin n)}
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (X j₁) (X j₂))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n) (pl : Fin k) (y : Fin k → BitString m)
    {i : Fin n} (hi : i ∉ X pl) :
    reconstructParty X β z pl (NOF.view pl y) i = embedPartyBlocks X β z y i := by
  classical
  by_cases hex : ∃ j₀ : Fin k, i ∈ X j₀
  · obtain ⟨j₀, hj₀⟩ := hex
    have hne : j₀ ≠ pl := fun heq => hi (heq ▸ hj₀)
    have hex' : ∃ j : {j : Fin k // j ≠ pl}, i ∈ X j.val := ⟨⟨j₀, hne⟩, hj₀⟩
    unfold embedPartyBlocks
    rw [embedBlocks_of_mem hdisj z _ hj₀]
    unfold reconstructParty
    rw [dite_eq_left_of_eq_true (eq_true hex')]
    have hc : (Classical.choose hex').val = j₀ := by
      by_contra hne'
      exact Finset.disjoint_left.mp (hdisj hne') (Classical.choose_spec hex') hj₀
    have hsub : ∀ (c : {j : Fin k // j ≠ pl}) (hmem : i ∈ X c.val) (heq : c.val = j₀),
        NOF.view pl y c ((β c.val).symm ⟨i, hmem⟩) = y j₀ ((β j₀).symm ⟨i, hj₀⟩) := by
      rintro ⟨cval, hcne⟩ hmem rfl
      rfl
    exact hsub (Classical.choose hex') (Classical.choose_spec hex') hc
  · have hnot : ∀ j₀ : Fin k, i ∉ X j₀ := fun j₀ hj₀ => hex ⟨j₀, hj₀⟩
    unfold embedPartyBlocks
    rw [embedBlocks_of_notMem z _ hnot]
    have hne' : ¬ ∃ j : {j : Fin k // j ≠ pl}, i ∈ X j.val := fun ⟨j, hj⟩ => hnot j.val hj
    unfold reconstructParty
    exact dite_eq_right_of_eq_false (eq_false hne')

/-- Compile an `ObliviousBP` across epochs `e, …, q - 1` into a `k`-party deterministic
`NOF.Protocol` writing `Nat.clog 2 W` bits per epoch. -/
private noncomputable def compileObliviousBP {k n m W T q : ℕ} (hW : 1 ≤ W)
    (X : Fin k → Finset (Fin n)) (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n)
    (cut : Fin (q + 1) → ℕ) (hcutT : ∀ e : Fin (q + 1), cut e ≤ T)
    (owner : Fin q → Fin k) (P : ObliviousBP (Fin n) Bool W T) :
    (e : ℕ) → e ≤ q → Fin W → NOF.Protocol (fun _ : Fin k => BitString m) Bool
  | e, _he, s =>
    if hlt : e < q then
      let pl := owner ⟨e, hlt⟩
      let b := Nat.clog 2 W
      ViewProtocol.sendBits pl b
        (fun v =>
          let s' := P.runInterval (reconstructParty X β z pl v)
            (cut ⟨e, Nat.lt_succ_of_lt hlt⟩) (cut ⟨e + 1, Nat.succ_lt_succ hlt⟩)
            (hcutT ⟨e + 1, Nat.succ_lt_succ hlt⟩) s
          (BitString.equivFin b).symm ⟨s'.val,
              lt_of_lt_of_le s'.isLt (Nat.le_pow_clog one_lt_two W)⟩)
        (fun bits =>
          let idx := (BitString.equivFin b bits : ℕ)
          let sNext : Fin W := if h : idx < W then ⟨idx, h⟩ else ⟨0, hW⟩
          compileObliviousBP hW X β z cut hcutT owner P (e + 1) hlt sNext)
    else
      ViewProtocol.output (P.accept s)
termination_by e => q - e

private theorem depth_compileObliviousBP_le {k n m W T q : ℕ} (hW : 1 ≤ W)
    (X : Fin k → Finset (Fin n)) (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n)
    (cut : Fin (q + 1) → ℕ) (hcutT : ∀ e : Fin (q + 1), cut e ≤ T)
    (owner : Fin q → Fin k) (P : ObliviousBP (Fin n) Bool W T) :
    ∀ (e : ℕ) (he : e ≤ q) (s : Fin W),
      (compileObliviousBP hW X β z cut hcutT owner P e he s).depth ≤ (q - e) * Nat.clog 2 W := by
  intro e he s
  induction hrem : q - e generalizing e s with
  | zero =>
    have hge : ¬ e < q := by omega
    rw [compileObliviousBP, dite_eq_right hge]
    simp
  | succ rem ih =>
    have hlt : e < q := by omega
    rw [compileObliviousBP, dite_eq_left hlt]
    refine (ViewProtocol.depth_sendBits_le fun bits =>
      ih (e + 1) hlt _ (by omega)).trans ?_
    have : (rem + 1) * Nat.clog 2 W = Nat.clog 2 W + rem * Nat.clog 2 W := by ring
    omega

private theorem run_compileObliviousBP {k n m W T q : ℕ} (hW : 1 ≤ W)
    {X : Fin k → Finset (Fin n)} (hdisj : Pairwise fun j₁ j₂ => Disjoint (X j₁) (X j₂))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n)
    (cut : Fin (q + 1) → ℕ) (hcutT : ∀ e : Fin (q + 1), cut e ≤ T)
    (hcut_last : cut (Fin.last q) = T) (hcut_mono : Monotone cut)
    (owner : Fin q → Fin k) (P : ObliviousBP (Fin n) Bool W T)
    (havoid : ∀ (e : Fin q) (t : Fin T),
      cut e.castSucc ≤ t.val → t.val < cut e.succ → P.var t ∉ X (owner e))
    (y : Fin k → BitString m) :
    ∀ (e : ℕ) (he : e ≤ q) (s : Fin W),
      (compileObliviousBP hW X β z cut hcutT owner P e he s).run y =
        P.accept (P.runInterval (embedPartyBlocks X β z y)
          (cut ⟨e, Nat.lt_succ_of_le he⟩) T le_rfl s) := by
  intro e he s
  induction hrem : q - e generalizing e s with
  | zero =>
    have heq : e = q := by omega
    subst heq
    rw [compileObliviousBP, dite_eq_right (lt_irrefl e), NOF.Protocol.run, ViewProtocol.run_output]
    have hlast : (⟨e, Nat.lt_succ_self e⟩ : Fin (e + 1)) = Fin.last e := rfl
    rw [hlast, hcut_last, P.runInterval_self]
  | succ rem ih =>
    have hlt : e < q := by omega
    rw [compileObliviousBP, dite_eq_left hlt, NOF.Protocol.run, ViewProtocol.run_sendBits]
    set pl := owner ⟨e, hlt⟩
    set s' := P.runInterval (reconstructParty X β z pl (NOF.view pl y))
      (cut ⟨e, Nat.lt_succ_of_lt hlt⟩) (cut ⟨e + 1, Nat.succ_lt_succ hlt⟩)
      (hcutT ⟨e + 1, Nat.succ_lt_succ hlt⟩) s
    have hsNext : (if h : (BitString.equivFin (Nat.clog 2 W)
          ((BitString.equivFin (Nat.clog 2 W)).symm
            ⟨s'.val, lt_of_lt_of_le s'.isLt (Nat.le_pow_clog one_lt_two W)⟩) : ℕ) < W then
        ⟨(BitString.equivFin (Nat.clog 2 W)
          ((BitString.equivFin (Nat.clog 2 W)).symm
            ⟨s'.val, lt_of_lt_of_le s'.isLt (Nat.le_pow_clog one_lt_two W)⟩) : ℕ), h⟩ else ⟨0,
                hW⟩) =
        s' := by
      simp only [Equiv.apply_symm_apply, Fin.val_mk, s'.isLt, dite_true, Fin.eta]
    dsimp only
    change (compileObliviousBP hW X β z cut hcutT owner P (e + 1) hlt
      (if h : (BitString.equivFin (Nat.clog 2 W)
          ((BitString.equivFin (Nat.clog 2 W)).symm
            ⟨s'.val, lt_of_lt_of_le s'.isLt (Nat.le_pow_clog one_lt_two W)⟩) : ℕ) < W then
        ⟨(BitString.equivFin (Nat.clog 2 W)
          ((BitString.equivFin (Nat.clog 2 W)).symm
            ⟨s'.val, lt_of_lt_of_le s'.isLt (Nat.le_pow_clog one_lt_two W)⟩) : ℕ), h⟩
        else ⟨0, hW⟩)).run y = _
    rw [hsNext, ih (e + 1) hlt s' (by omega)]
    have hs'_eq : s' = P.runInterval (embedPartyBlocks X β z y)
        (cut ⟨e, Nat.lt_succ_of_lt hlt⟩) (cut ⟨e + 1, Nat.succ_lt_succ hlt⟩)
        (hcutT ⟨e + 1, Nat.succ_lt_succ hlt⟩) s :=
      P.runInterval_congr (hcutT ⟨e + 1, Nat.succ_lt_succ hlt⟩) s fun t ha hb =>
        reconstructParty_eq_embedPartyBlocks hdisj β z pl y
          (havoid ⟨e, hlt⟩ t ha hb)
    rw [hs'_eq]
    have hle1 : cut ⟨e, Nat.lt_succ_of_lt hlt⟩ ≤ cut ⟨e + 1, Nat.succ_lt_succ hlt⟩ :=
      hcut_mono (Fin.le_def.mpr (Nat.le_succ e))
    rw [P.runInterval_trans (embedPartyBlocks X β z y) hle1 (hcutT _) le_rfl s]

/-- **Deterministic oblivious BP to NOF protocol compiler** (Babai–Nisan–Szegedy 1992). -/
theorem exists_nof_protocol_of_obliviousBP {k n m W T q : ℕ} (hW : 1 ≤ W)
    {X : Fin k → Finset (Fin n)} (hdisj : Pairwise fun j₁ j₂ => Disjoint (X j₁) (X j₂))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n)
    (cut : Fin (q + 1) → ℕ) (hcut0 : cut 0 = 0) (hcut_last : cut (Fin.last q) = T)
    (hcut_mono : Monotone cut) (owner : Fin q → Fin k) (P : ObliviousBP (Fin n) Bool W T)
    (havoid : ∀ (e : Fin q) (t : Fin T),
      cut e.castSucc ≤ t.val → t.val < cut e.succ → P.var t ∉ X (owner e)) :
    NOF.Protocol.ecomplexityFun (fun y : Fin k → BitString m =>
        P.eval (embedPartyBlocks X β z y)) ≤ (q * Nat.clog 2 W : ℕ) := by
  have hcutT : ∀ e : Fin (q + 1), cut e ≤ T := fun e =>
    hcut_last ▸ hcut_mono (Fin.le_last e)
  rw [ViewProtocol.ecomplexityFun_le_iff]
  refine ⟨compileObliviousBP hW X β z cut hcutT owner P 0 (Nat.zero_le q) P.start,
    funext fun y => ?_,
    (depth_compileObliviousBP_le hW X β z cut hcutT owner P 0 (Nat.zero_le q) P.start).trans
      (by simp)⟩
  change (compileObliviousBP hW X β z cut hcutT owner P 0 (Nat.zero_le q) P.start).run y = _
  rw [run_compileObliviousBP hW hdisj β z cut hcutT hcut_last hcut_mono owner P havoid y 0
    (Nat.zero_le q) P.start]
  change P.accept (P.runInterval (embedPartyBlocks X β z y) (cut 0) T le_rfl P.start) = _
  rw [hcut0]
  rfl

/-- **Fixed-schedule randomized oblivious BP to `NOF.PublicCoin` protocol compiler**:
if `R : RandomizedObliviousBP (Fin n) Bool W T` (`1 ≤ W`) computes `f` with worst-case error `ε`,
then `y ↦ f (embedPartyBlocks X β z y)` has `ε`-error public-coin `k`-party NOF complexity at most
`q * Nat.clog 2 W`. -/
theorem exists_nof_publicCoin_of_randomizedObliviousBP {k n m W T q : ℕ} (hW : 1 ≤ W)
    {X : Fin k → Finset (Fin n)} (hdisj : Pairwise fun j₁ j₂ => Disjoint (X j₁) (X j₂))
    (β : ∀ j : Fin k, Fin m ≃ X j) (z : BitString n)
    (cut : Fin (q + 1) → ℕ) (hcut0 : cut 0 = 0) (hcut_last : cut (Fin.last q) = T)
    (hcut_mono : Monotone cut) (owner : Fin q → Fin k)
    (R : RandomizedObliviousBP (Fin n) Bool W T)
    (havoid : ∀ (e : Fin q) (t : Fin T),
      cut e.castSucc ≤ t.val → t.val < cut e.succ → R.var t ∉ X (owner e))
    {ε : ℝ} {f : BitString n → Bool} (hR : R.Solves ε f) :
    NOF.PublicCoin.ecomplexityFun ε (fun y : Fin k → BitString m =>
        f (embedPartyBlocks X β z y)) ≤ (q * Nat.clog 2 W : ℕ) := by
  have hcutT : ∀ e : Fin (q + 1), cut e ≤ T := fun e =>
    hcut_last ▸ hcut_mono (Fin.le_last e)
  let compile (tr : ObliviousTransitions Bool W T) :
      NOF.Protocol (fun _ : Fin k => BitString m) Bool :=
    compileObliviousBP hW X β z cut hcutT owner (tr.toObliviousBP R.var) 0 (Nat.zero_le q) tr.start
  have hrun (tr : ObliviousTransitions Bool W T) (y : Fin k → BitString m) :
      (compile tr).run y = (tr.toObliviousBP R.var).eval (embedPartyBlocks X β z y) := by
    have h := run_compileObliviousBP hW hdisj β z cut hcutT hcut_last hcut_mono owner
      (tr.toObliviousBP R.var) havoid y 0 (Nat.zero_le q) tr.start
    change (compile tr).run y =
      tr.accept ((tr.toObliviousBP R.var).runInterval (embedPartyBlocks X β z y)
        (cut 0) T le_rfl tr.start) at h
    rw [hcut0] at h
    exact h
  have hdepth (tr : ObliviousTransitions Bool W T) : (compile tr).depth ≤ q * Nat.clog 2 W := by
    simpa only [Nat.sub_zero] using
      depth_compileObliviousBP_le hW X β z cut hcutT owner (tr.toObliviousBP R.var) 0
        (Nat.zero_le q) tr.start
  let μ : NOF.PublicCoin (fun _ : Fin k => BitString m) Bool := R.dist.map compile
  change NOF.PublicCoin.ecomplexity ε
    (fun y b => f (embedPartyBlocks X β z y) = b) Set.univ ≤ (q * Nat.clog 2 W : ℕ)
  rw [ViewProtocol.PublicCoin.ecomplexity_le_iff]
  refine ⟨μ, ViewProtocol.PublicCoin.solves_iff.mpr fun y _ => ?_, ?_⟩
  · -- Error prob of `μ = R.dist.map compile` on `y` equals error prob of `R` on `embed y`.
    rw [ViewProtocol.PublicCoin.errorProb_eq]
    classical
    have herr_eq :
        PMF.errorProb (fun p y => f (embedPartyBlocks X β z y) = p.run y) (R.dist.map compile) y =
          PMF.errorProb (fun (tr : ObliviousTransitions Bool W T) x =>
            f x = (tr.toObliviousBP R.var).eval x) R.dist (embedPartyBlocks X β z y) := by
      simp only [PMF.errorProb, PMF.toOuterMeasure_apply]
      congr 1
      calc
        (∑' p : NOF.Protocol (fun _ : Fin k => BitString m) Bool,
            {a | ¬ f (embedPartyBlocks X β z y) = a.run y}.indicator (R.dist.map compile) p)
          = ∑' p : NOF.Protocol (fun _ : Fin k => BitString m) Bool,
              ∑' tr : ObliviousTransitions Bool W T,
                if p = compile tr ∧ ¬ f (embedPartyBlocks X β z y) = p.run y then
                  R.dist tr else 0 := by
              refine tsum_congr fun p => ?_
              simp only [Set.indicator, Set.mem_ofPred_eq, PMF.map_apply]
              by_cases hp : f (embedPartyBlocks X β z y) = p.run y
              · simp only [hp, not_true_eq_false, ite_false, and_false, tsum_zero]
              · simp only [hp, not_false_eq_true, ite_true, and_true]
        _ = ∑' tr : ObliviousTransitions Bool W T,
              ∑' p : NOF.Protocol (fun _ : Fin k => BitString m) Bool,
                if p = compile tr ∧ ¬ f (embedPartyBlocks X β z y) = p.run y then
                  R.dist tr else 0 :=
              tsum_comm
        _ = ∑' tr : ObliviousTransitions Bool W T,
              {a | ¬ f (embedPartyBlocks X β z y) =
                (a.toObliviousBP R.var).eval (embedPartyBlocks X β z y)}.indicator R.dist tr := by
              refine tsum_congr fun tr => ?_
              rw [tsum_eq_single (compile tr) (fun p hp => by simp [hp])]
              simp only [Set.indicator, Set.mem_ofPred_eq, true_and, hrun tr y]
              by_cases h : f (embedPartyBlocks X β z y) =
                  (ObliviousTransitions.toObliviousBP R.var tr).eval (embedPartyBlocks X β z y)
              · simp [h]
              · simp [h]
    rw [herr_eq]
    exact hR (embedPartyBlocks X β z y)
  · rw [ViewProtocol.PublicCoin.depth_le_iff]
    intro p hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨tr, _, rfl⟩ := hp
    exact_mod_cast hdepth tr

/-! ### 4. Explicit pointer-indexed GIP (`labeledGIPLang`) and BNS time–space tradeoffs -/

/-- Read a `bw`-bit unsigned integer (LSB first) starting at offset `start` in `z : BitString n`. -/
@[expose]
def bpReadBitsNat {n : ℕ} (z : BitString n) (start bw : ℕ) : ℕ :=
  ∑ i : Fin bw, if h : start + i.val < n then (z ⟨start + i.val, h⟩).toNat * 2 ^ i.val else 0

/-- Bit width `bw(n) := Nat.clog 2 (n / 2 + 1) + 1` sufficient to encode indices `< n / 2` and
parameter sizes `≤ n / 2`. -/
@[expose]
def labeledGIPBitWidth (n : ℕ) : ℕ :=
  Nat.clog 2 (n / 2 + 1) + 1

/-- Explicit pointer-indexed generalized inner product on `n` bits:
- bits `0, …, n / 2 - 1` hold the data string `x`;
- bits `n / 2, …, n - 1` hold the control header `k`, `m` (each `bw = labeledGIPBitWidth n` bits)
  followed by `k * m` `bw`-bit indices `idx j r` into `0, …, n / 2 - 1`.
When `1 ≤ n / 2`, `1 ≤ k`, and `n / 2 + 2 * bw + k * m * bw ≤ n`, outputs
`NOF.gip (fun j r => x (idx j r % (n / 2)))`; otherwise outputs `false`. -/
@[expose]
def labeledGIPSlice (n : ℕ) (z : BitString n) : Bool :=
  let half := n / 2
  let bw := labeledGIPBitWidth n
  let k := bpReadBitsNat z half bw
  let m := bpReadBitsNat z (half + bw) bw
  if h : 1 ≤ half ∧ 1 ≤ k ∧ half + 2 * bw + k * m * bw ≤ n then
    NOF.gip (ι := Fin k) (n := m) fun j r =>
      z ⟨bpReadBitsNat z (half + 2 * bw + (j.val * m + r.val) * bw) bw % half,
        lt_of_lt_of_le (Nat.mod_lt _ h.1) (Nat.div_le_self n 2)⟩
  else false

/-- The explicit pointer-indexed generalized inner product language on `List Bool`. -/
@[expose]
def labeledGIPLang : Language Bool :=
  Language.ofSlices labeledGIPSlice

private def labeledGIPReadSlot (w : List Bool) (start : ℕ) : ℕ :=
  BitString.boundedBinaryValue (2 * w.length + 4)
    (((w.drop start).take (labeledGIPBitWidth w.length)).reverse)

private theorem two_pow_labeledGIPBitWidth_le (n : ℕ) :
    2 ^ labeledGIPBitWidth n ≤ 2 * n + 4 := by
  unfold labeledGIPBitWidth
  by_cases h0 : n / 2 = 0
  · rw [h0]
    simp [Nat.clog_one_right]
  · have hgt1 : 1 < n / 2 + 1 := by omega
    have hpos : 0 < Nat.clog 2 (n / 2 + 1) := Nat.clog_pos one_lt_two hgt1
    have hpred : 2 ^ (Nat.clog 2 (n / 2 + 1) - 1) < n / 2 + 1 :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
    have hpow : 2 ^ (Nat.clog 2 (n / 2 + 1) + 1) = 4 * 2 ^ (Nat.clog 2 (n / 2 + 1) - 1) := by
      have : Nat.clog 2 (n / 2 + 1) + 1 = (Nat.clog 2 (n / 2 + 1) - 1) + 2 := by omega
      rw [this, pow_add]
      ring
    omega

private theorem labeledGIPReadSlot_eq (w : List Bool) (start : ℕ) :
    bpReadBitsNat (BitString.ofList w.length w) start (labeledGIPBitWidth w.length) =
      labeledGIPReadSlot w start := by
  set bw := labeledGIPBitWidth w.length
  let s : BitString bw := fun i =>
    if h : start + i.val < w.length then BitString.ofList w.length w ⟨start + i.val, h⟩ else false
  have hbp : bpReadBitsNat (BitString.ofList w.length w) start bw =
      (BitString.equivFin bw s : ℕ) := by
    rw [BitString.val_equivFin_eq_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [s]
    split_ifs <;> simp
  have hlsb : (BitString.equivFin bw s : ℕ) = BitString.lsbValue ((w.drop start).take bw) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [BitString.testBit_lsbValue]
    by_cases hi : i < bw
    · have h1 := BitString.testBit_equivFin s ⟨i, hi⟩
      rw [h1]
      simp only [s, BitString.ofList, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hi, List.getElem?_drop]
      by_cases hlen : start + i < w.length
      · simp only [hlen, dite_true, List.getElem?_eq_getElem hlen, Option.getD_some]
      · simp only [hlen, dite_false, List.getElem?_eq_none (not_lt.mp hlen), Option.getD_none]
    · have hge : bw ≤ i := not_lt.mp hi
      have hlt_pow : (BitString.equivFin bw s : ℕ) < 2 ^ i :=
        (BitString.equivFin bw s).isLt.trans_le (Nat.pow_le_pow_right (by decide) hge)
      have hlen_le : ((w.drop start).take bw).length ≤ i := (List.length_take_le _ _).trans hge
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt_pow, Nat.zero_mod,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen_le, Option.getD_none]
      rfl
  have hle : BitString.lsbValue ((w.drop start).take bw) ≤ 2 * w.length + 4 := by
    rw [← hlsb]
    exact (BitString.equivFin bw s).isLt.le.trans (two_pow_labeledGIPBitWidth_le w.length)
  rw [hbp, hlsb, labeledGIPReadSlot, BitString.boundedBinaryValue_eq,
    ← BitString.lsbValue_eq_binaryValue_reverse, Nat.min_eq_right hle]

private theorem labeledGIPSlice_ofList_eq (w : List Bool) :
    labeledGIPSlice w.length (BitString.ofList w.length w) =
      let half := w.length / 2
      let bw := labeledGIPBitWidth w.length
      let k := labeledGIPReadSlot w half
      let m := labeledGIPReadSlot w (half + bw)
      if decide (1 ≤ half) && decide (1 ≤ k) &&
          decide (half + 2 * bw + k * m * bw ≤ w.length) then
        ((List.range m).map fun r =>
          (List.range k).all fun j =>
            w.getD (labeledGIPReadSlot w (half + 2 * bw + (j * m + r) * bw) % half) false).foldl
              bne false
      else false := by
  set half := w.length / 2
  set bw := labeledGIPBitWidth w.length
  have hprod : ∀ {t : ℕ} (f : Fin t → Bool),
      (∏ i : Fin t, f i) = decide (∀ i : Fin t, f i = true) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro f
      rw [Fin.prod_univ_succ, ih (fun i : Fin t => f i.succ), Bool.mul_eq_and, Bool.eq_iff_iff,
        Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, Fin.forall_fin_succ]
  have hfold : ∀ (r_len : ℕ) (f : ℕ → Bool),
      ((List.range r_len).map f).foldl bne false = parity r_len fun i => f i.val := by
    intro r_len f
    rw [foldl_bne_eq_parity, parity, parityOn_eq_sum, parity, parityOn_eq_sum]
    refine Fintype.sum_equiv (finCongr (by simp only [List.length_map, List.length_range]))
      _ _ fun i => ?_
    simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin, List.getElem_map, List.getElem_range]
  have hk_eq : bpReadBitsNat (BitString.ofList w.length w) half bw = labeledGIPReadSlot w half :=
    labeledGIPReadSlot_eq w half
  have hm_eq : bpReadBitsNat (BitString.ofList w.length w) (half + bw) bw =
      labeledGIPReadSlot w (half + bw) :=
    labeledGIPReadSlot_eq w (half + bw)
  unfold labeledGIPSlice
  dsimp only
  change (if h : 1 ≤ half ∧ 1 ≤ bpReadBitsNat (BitString.ofList w.length w) half bw ∧
      half + 2 * bw + bpReadBitsNat (BitString.ofList w.length w) half bw *
        bpReadBitsNat (BitString.ofList w.length w) (half + bw) bw * bw ≤ w.length then
      NOF.gip (ι := Fin (bpReadBitsNat (BitString.ofList w.length w) half bw))
        (n := bpReadBitsNat (BitString.ofList w.length w) (half + bw) bw) fun j r =>
          BitString.ofList w.length w
            ⟨bpReadBitsNat (BitString.ofList w.length w)
              (half + 2 * bw +
                (j.val * bpReadBitsNat (BitString.ofList w.length w) (half + bw) bw + r.val) * bw)
              bw % half,
              lt_of_lt_of_le (Nat.mod_lt _ h.1) (Nat.div_le_self w.length 2)⟩
    else false) = _
  generalize hk' : bpReadBitsNat (BitString.ofList w.length w) half bw = k₀ at hk_eq ⊢
  generalize hm' : bpReadBitsNat (BitString.ofList w.length w) (half + bw) bw = m₀ at hm_eq ⊢
  subst hk_eq; subst hm_eq
  set k := labeledGIPReadSlot w half
  set m := labeledGIPReadSlot w (half + bw)
  by_cases hcond : 1 ≤ half ∧ 1 ≤ k ∧ half + 2 * bw + k * m * bw ≤ w.length
  · have hbool : (decide (1 ≤ half) && decide (1 ≤ k) &&
        decide (half + 2 * bw + k * m * bw ≤ w.length)) = true := by
      simp only [hcond.1, hcond.2.1, hcond.2.2, decide_true, Bool.and_self]
    rw [dite_eq_left hcond, hbool, ite_eq_left rfl, hfold]
    simp only [NOF.gip, parity, parityOn_eq_sum, hprod]
    refine sum_congr rfl fun r _ => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
    simp only [BitString.ofList, List.mem_range]
    refine ⟨fun hall j hj => ?_, fun hall j => ?_⟩
    · simpa only [bw, labeledGIPReadSlot_eq] using hall ⟨j, hj⟩
    · simpa only [bw, labeledGIPReadSlot_eq] using hall j.val j.isLt
  · have hbool : (decide (1 ≤ half) && decide (1 ≤ k) &&
        decide (half + 2 * bw + k * m * bw ≤ w.length)) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact hcond ⟨ht.1.1, ht.1.2, ht.2⟩
    rw [dite_eq_right hcond, hbool, ite_eq_right Bool.false_ne_true]

/-- **`labeledGIPLang ∈ P encBits`**: the pointer-indexed generalized inner product language is
decidable in deterministic polynomial time. -/
theorem labeledGIPLang_mem_P : (labeledGIPLang : Set (List Bool)) ∈ Complexity.P encBits := by
  refine Complexity.ofSlices_mem_P ?_
  have heq : (fun w : List Bool => labeledGIPSlice w.length (BitString.ofList w.length w)) =
      fun w : List Bool =>
        let half := w.length / 2
        let bw := labeledGIPBitWidth w.length
        let k := labeledGIPReadSlot w half
        let m := labeledGIPReadSlot w (half + bw)
        if decide (1 ≤ half) && decide (1 ≤ k) &&
            decide (half + 2 * bw + k * m * bw ≤ w.length) then
          ((List.range m).map fun r =>
            (List.range k).all fun j =>
              w.getD (labeledGIPReadSlot w (half + 2 * bw + (j * m + r) * bw) % half) false).foldl
                bne false
        else false :=
    funext labeledGIPSlice_ofList_eq
  rw [heq]
  have hbw : ComputableInPolyTime (fun w : List Bool => labeledGIPBitWidth w.length)
      encBits encUnary := by
    have _ : ComputableInPolyTime (fun w : List Bool => Nat.clog 2 (w.length / 2 + 1))
        encBits encUnary := ComputableInPolyTime.binary_clog_two.comp (by polytime)
    polytime [labeledGIPBitWidth]
  have hhalf : ComputableInPolyTime (fun w : List Bool => w.length / 2) encBits encUnary := by
    polytime
  have hreadSlot : ComputableInPolyTime (fun p : List Bool × ℕ => labeledGIPReadSlot p.1 p.2)
      (encProd encBits encUnary) encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput (by polytime)
      (ComputableInPolyTime.bitsReverse.comp <|
        ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput (.fst' .id') (.snd' .id'))
          (hbw.comp (.fst' .id')))
  have hk : ComputableInPolyTime (fun w : List Bool => labeledGIPReadSlot w (w.length / 2))
      encBits encUnary := hreadSlot.comp (ComputableInPolyTime.id'.prod hhalf)
  have hm : ComputableInPolyTime
      (fun w : List Bool => labeledGIPReadSlot w (w.length / 2 + labeledGIPBitWidth w.length))
      encBits encUnary := hreadSlot.comp (ComputableInPolyTime.id'.prod (by polytime))
  have hw : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.1)
      (encProd (encProd encBits encUnary) encUnary) encBits := .fst' (.fst' .id')
  have hstart : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
      q.1.1.length / 2 + 2 * labeledGIPBitWidth q.1.1.length +
        (q.2 * labeledGIPReadSlot q.1.1 (q.1.1.length / 2 + labeledGIPBitWidth q.1.1.length) +
          q.1.2) * labeledGIPBitWidth q.1.1.length)
      (encProd (encProd encBits encUnary) encUnary) encUnary := by
    have _ := hbw.comp hw
    have _ := hm.comp hw
    have _ := hhalf.comp hw
    polytime
  have hget : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
      q.1.1.getD (labeledGIPReadSlot q.1.1 (q.1.1.length / 2 + 2 * labeledGIPBitWidth q.1.1.length +
        (q.2 * labeledGIPReadSlot q.1.1 (q.1.1.length / 2 + labeledGIPBitWidth q.1.1.length) +
          q.1.2) * labeledGIPBitWidth q.1.1.length) % (q.1.1.length / 2)) false)
      (encProd (encProd encBits encUnary) encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput hw
      (ComputableInPolyTime.unary_mod' (hreadSlot.comp (hw.prod hstart)) (hhalf.comp hw))
      false
  have hall : ComputableInPolyTime (fun p : List Bool × ℕ =>
      (List.range (labeledGIPReadSlot p.1 (p.1.length / 2))).all fun j =>
        p.1.getD (labeledGIPReadSlot p.1 (p.1.length / 2 + 2 * labeledGIPBitWidth p.1.length +
          (j * labeledGIPReadSlot p.1 (p.1.length / 2 + labeledGIPBitWidth p.1.length) + p.2) *
            labeledGIPBitWidth p.1.length) % (p.1.length / 2)) false)
      (encProd encBits encUnary) encBool :=
    ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp (hk.comp (.fst' .id'))) hget
  have hbody := ComputableInPolyTime.bitsFoldlWithInput bne
    (ComputableInPolyTime.mapToBitsWithInput
      (f := fun w r =>
        (List.range (labeledGIPReadSlot w (w.length / 2))).all fun j =>
          w.getD (labeledGIPReadSlot w (w.length / 2 + 2 * labeledGIPBitWidth w.length +
            (j * labeledGIPReadSlot w (w.length / 2 + labeledGIPBitWidth w.length) + r) *
              labeledGIPBitWidth w.length) % (w.length / 2)) false)
      (ComputableInPolyTime.range.comp hm) hall)
    (.const false)
  exact ComputableInPolyTime.ite (by polytime) hbody (.const false)

/-- Reading a `bw`-bit unsigned slot from a background string `z` whose bits above `half` encode
`fieldVal : ℕ → ℕ` recovers `fieldVal slot` regardless of the embedded party inputs inside
`{0, …, half - 1}`. -/
private theorem bpReadBitsNat_embedPartyBlocks_slot {k n m : ℕ}
    (X : Fin k → Finset (Fin n)) (β : ∀ j : Fin k, Fin m ≃ X j)
    (hX_half : ∀ j : Fin k, ∀ i ∈ X j, i.val < n / 2)
    (fieldVal : ℕ → ℕ) (y : Fin k → BitString m) (slot : ℕ)
    (hslot : n / 2 + (slot + 1) * labeledGIPBitWidth n ≤ n)
    (hval_lt : fieldVal slot < 2 ^ labeledGIPBitWidth n) :
    let half := n / 2
    let bw := labeledGIPBitWidth n
    let z : BitString n := fun i =>
      if i.val < half then false
      else (fieldVal ((i.val - half) / bw)).testBit ((i.val - half) % bw)
    bpReadBitsNat (embedPartyBlocks X β z y) (half + slot * bw) bw = fieldVal slot := by
  intro half bw z
  have hslot' : half + (slot + 1) * bw ≤ n := hslot
  have hbw_pos : 0 < bw := Nat.succ_pos _
  have hlt (i : Fin bw) : half + slot * bw + i.val < n := by
    rw [Nat.add_mul, Nat.one_mul] at hslot'
    have := i.isLt
    omega
  have hbit (i : Fin bw) :
      embedPartyBlocks X β z y ⟨half + slot * bw + i.val, hlt i⟩ =
        (fieldVal slot).testBit i.val := by
    have hnot : ∀ j : Fin k,
        (⟨half + slot * bw + i.val, hlt i⟩ : Fin n) ∉ X j :=
      fun j hmem => by
        have := hX_half j _ hmem
        dsimp at this
        omega
    unfold embedPartyBlocks
    rw [embedBlocks_of_notMem z _ hnot]
    simp only [z, show ¬ (half + slot * bw + i.val < half) by omega, ite_false]
    have hoff : half + slot * bw + i.val - half = bw * slot + i.val := by
      rw [add_assoc, Nat.add_sub_cancel_left]
      ring
    rw [hoff, Nat.mul_add_div hbw_pos, Nat.div_eq_of_lt i.isLt, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hsum : bpReadBitsNat (embedPartyBlocks X β z y) (half + slot * bw) bw =
      (BitString.equivFin bw ((BitString.equivFin bw).symm ⟨fieldVal slot, hval_lt⟩) : ℕ) := by
    rw [BitString.val_equivFin_eq_sum]
    simp only [bpReadBitsNat, BitString.equivFin_symm_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [hlt i, dite_true, hbit i]
  rw [hsum, Equiv.apply_symm_apply]

/-- Given `k ≥ 1` pairwise disjoint blocks `X : Fin k → Finset (Fin n)` inside `{0, …, n / 2 - 1}`
of size `m` with `k ≤ n / 2`, `m ≤ n / 2`, and `n / 2 + 2 * bw + k * m * bw ≤ n`, there exists a
fixed background assignment `z : BitString n` such that `labeledGIPSlice n` on
`embedPartyBlocks X β z y` equals `NOF.gip y` identically. -/
theorem exists_bg_labeledGIPSlice_eq_gip {k n m : ℕ} (hk : 1 ≤ k)
    (X : Fin k → Finset (Fin n)) (β : ∀ j : Fin k, Fin m ≃ X j)
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (X j₁) (X j₂))
    (hX_half : ∀ j : Fin k, ∀ i ∈ X j, i.val < n / 2)
    (h1half : 1 ≤ n / 2) (hk_le : k ≤ n / 2) (hm_le : m ≤ n / 2)
    (hfit : n / 2 + 2 * labeledGIPBitWidth n + k * m * labeledGIPBitWidth n ≤ n) :
    ∃ z : BitString n, ∀ y : Fin k → BitString m,
      labeledGIPSlice n (embedPartyBlocks X β z y) = NOF.gip y := by
  set half := n / 2
  set bw := labeledGIPBitWidth n
  have hpow : half + 1 ≤ 2 ^ bw :=
    (Nat.le_pow_clog one_lt_two (half + 1)).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  let fieldVal (slot : ℕ) : ℕ :=
    if slot = 0 then k
    else if slot = 1 then m
    else
      let p := slot - 2
      if hp : p < k * m then
        have hmpos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
          subst hm0
          simp at hp
        let j : Fin k :=
          ⟨p / m, (Nat.div_lt_iff_lt_mul hmpos).mpr (by simpa only [mul_comm] using hp)⟩
        let r : Fin m := ⟨p % m, Nat.mod_lt p hmpos⟩
        (β j r).val.val
      else 0
  let z : BitString n := fun i =>
    if i.val < half then false
    else (fieldVal ((i.val - half) / bw)).testBit ((i.val - half) % bw)
  have hread_slot := bpReadBitsNat_embedPartyBlocks_slot X β hX_half fieldVal
  refine ⟨z, fun y => ?_⟩
  have hhalf_lt : half < 2 ^ labeledGIPBitWidth n :=
    lt_of_lt_of_le (Nat.lt_succ_self half) hpow
  have hk_read : bpReadBitsNat (embedPartyBlocks X β z y) half bw = k := by
    have h := hread_slot y 0 (by omega)
      (by simp only [fieldVal, ite_true]; exact lt_of_le_of_lt hk_le hhalf_lt)
    simpa only [zero_mul, add_zero, fieldVal, ite_true] using h
  have hm_read : bpReadBitsNat (embedPartyBlocks X β z y) (half + bw) bw = m := by
    have h10 : (1 : ℕ) ≠ 0 := by decide
    have h := hread_slot y 1 (by omega)
      (by simp only [fieldVal, h10, ite_false, ite_true]; exact lt_of_le_of_lt hm_le hhalf_lt)
    simpa only [one_mul, fieldVal, h10, ite_false, ite_true] using h
  simp only [labeledGIPSlice]
  change (if h : 1 ≤ half ∧ 1 ≤ bpReadBitsNat (embedPartyBlocks X β z y) half bw ∧
      half + 2 * bw + bpReadBitsNat (embedPartyBlocks X β z y) half bw *
        bpReadBitsNat (embedPartyBlocks X β z y) (half + bw) bw * bw ≤ n then _ else false) =
    NOF.gip y
  have hcond : 1 ≤ half ∧ 1 ≤ bpReadBitsNat (embedPartyBlocks X β z y) half bw ∧
      half + 2 * bw + bpReadBitsNat (embedPartyBlocks X β z y) half bw *
        bpReadBitsNat (embedPartyBlocks X β z y) (half + bw) bw * bw ≤ n := by
    rw [hk_read, hm_read]
    exact ⟨h1half, hk, hfit⟩
  rw [dite_eq_left hcond]
  have heq_gip :
      ∀ (k' m' : ℕ) (hk' : k' = k) (hm' : m' = m)
        (hcond' : 1 ≤ half ∧ 1 ≤ k' ∧ half + 2 * bw + k' * m' * bw ≤ n),
      NOF.gip (ι := Fin k') (n := m') (fun j r =>
        embedPartyBlocks X β z y ⟨bpReadBitsNat (embedPartyBlocks X β z y)
          (half + 2 * bw + (j.val * m' + r.val) * bw) bw % half,
          lt_of_lt_of_le (Nat.mod_lt _ hcond'.1) (Nat.div_le_self n 2)⟩) = NOF.gip y := by
    intro k' m' hk' hm' hcond'
    cases hk'
    cases hm'
    congr 1
    funext j r
    set slot := 2 + (j.val * m + r.val)
    have hjm_lt : j.val * m + r.val < k * m :=
      (Nat.add_lt_add_left r.isLt _).trans_le
        ((Nat.succ_mul j.val m).symm.le.trans (Nat.mul_le_mul_right m j.isLt))
    have hslot_val : fieldVal slot = (β j r).val.val := by
      have hsub : slot - 2 = j.val * m + r.val := by omega
      have hdiv : (slot - 2) / m = j.val := by
        rw [hsub, mul_comm, Nat.mul_add_div r.pos, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (slot - 2) % m = r.val := by
        rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hlt_p : slot - 2 < k * m := hsub.symm ▸ hjm_lt
      simp only [fieldVal, show slot ≠ 0 by omega, show slot ≠ 1 by omega, ite_false,
        dite_eq_left hlt_p]
      have hj_eq : (⟨(slot - 2) / m, by rw [hdiv]; exact j.isLt⟩ : Fin k) = j := Fin.ext hdiv
      have hr_eq : (⟨(slot - 2) % m, by rw [hmod]; exact r.isLt⟩ : Fin m) = r := Fin.ext hmod
      rw [hj_eq, hr_eq]
    have hslot_lt_half : fieldVal slot < half := hslot_val ▸ hX_half j _ (β j r).property
    have hslot_fit : half + (slot + 1) * bw ≤ n := by
      have h1 : (slot + 1) * bw = 2 * bw + (j.val * m + r.val + 1) * bw := by
        dsimp [slot]
        ring
      have h3 : (j.val * m + r.val + 1) * bw ≤ k * m * bw := Nat.mul_le_mul_right bw hjm_lt
      omega
    have hstart : half + 2 * bw + (j.val * m + r.val) * bw = half + slot * bw := by
      dsimp [slot]
      ring
    have hidx_eq :
        (⟨bpReadBitsNat (embedPartyBlocks X β z y)
          (half + 2 * bw + (j.val * m + r.val) * bw) bw % half,
          lt_of_lt_of_le (Nat.mod_lt _ hcond'.1) (Nat.div_le_self n 2)⟩ : Fin n) = (β j r).val :=
      Fin.ext (by
        dsimp only
        rw [hstart, hread_slot y slot hslot_fit (hslot_lt_half.trans hhalf_lt),
          Nat.mod_eq_of_lt hslot_lt_half, hslot_val])
    rw [hidx_eq]
    unfold embedPartyBlocks
    rw [embedBlocks_of_mem hdisj z _ (β j r).property, Equiv.symm_apply_apply]
  exact heq_gip _ _ hk_read hm_read hcond

/-- Shared epoch-decomposition and `labeledGIPSlice`-to-`NOF.gip` embedding helper for any
oblivious query schedule `var : Fin T → Fin n` in the BNS regime. -/
private theorem exists_bns_schedule_gip_embedding {n T : ℕ} (var : Fin T → Fin n)
    (hD : 8 * max 1 (2 * T / (n / 2)) ≤ n / 2)
    (hfit_bw : 2 * labeledGIPBitWidth n ≤ n - n / 2) :
    let d := max 1 (2 * T / (n / 2))
    let bw := labeledGIPBitWidth n
    let m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))
    ∃ (q : ℕ) (cut : Fin (q + 1) → ℕ) (owner : Fin q → Fin (d + 1))
      (X' : Fin (d + 1) → Finset (Fin n)) (β : ∀ j : Fin (d + 1), Fin m ≃ X' j)
      (z : BitString n),
      q ≤ 4 * d ^ 2 + 1 ∧
      cut 0 = 0 ∧
      cut (Fin.last q) = T ∧
      Monotone cut ∧
      (Pairwise fun j₁ j₂ => Disjoint (X' j₁) (X' j₂)) ∧
      (∀ (e : Fin q) (t : Fin T),
        cut e.castSucc ≤ t.val → t.val < cut e.succ → var t ∉ X' (owner e)) ∧
      (∀ y : Fin (d + 1) → BitString m,
        labeledGIPSlice n (embedPartyBlocks X' β z y) = NOF.gip y) := by
  intro d bw m
  have hd : 1 ≤ d := le_max_left 1 _
  have h1half : 1 ≤ n / 2 := by omega
  let D : Finset (Fin n) := univ.filter fun i : Fin n => i.val < n / 2
  have hD_card : D.card = n / 2 := by
    have hbij : D.card = (Finset.range (n / 2)).card :=
      Finset.card_bij (fun i _ => i.val)
        (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => ⟨⟨t, lt_of_lt_of_le (mem_range.mp ht) (Nat.div_le_self n 2)⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp ht⟩, rfl⟩)
    rw [hbij, card_range]
  have hT_le : 2 * T ≤ (d + 1) * D.card := by
    rw [hD_card]
    have hdiv : 2 * T / (n / 2) ≤ d := le_max_right 1 _
    have hmul := Nat.mul_le_mul_right (n / 2) hdiv
    have hlt := Nat.lt_div_mul_add (a := 2 * T) h1half
    rw [Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨q, cut, owner, X, hq_le, hcut0, hcut_last, hcut_mono, hdisj, hX, havoid⟩ :=
    exists_epochs_and_blocks_of_schedule hd var D hT_le (hD_card.symm ▸ hD)
  have hm_le_X (j : Fin (d + 1)) : m ≤ (X j).card := by
    rw [(hX j).2, hD_card]
    exact min_le_left _ _
  choose X' hX'_sub hX'_card using fun j => Finset.exists_subset_card_eq (hm_le_X j)
  have hdisj' : Pairwise fun j₁ j₂ => Disjoint (X' j₁) (X' j₂) :=
    fun j₁ j₂ hne => (hdisj hne).mono (hX'_sub j₁) (hX'_sub j₂)
  have hX'_half (j : Fin (d + 1)) (i : Fin n) (hi : i ∈ X' j) : i.val < n / 2 :=
    (mem_filter.mp ((hX j).1 (hX'_sub j hi))).2
  let β (j : Fin (d + 1)) : Fin m ≃ X' j :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX'_card j])).symm
  have hfit : n / 2 + 2 * bw + (d + 1) * m * bw ≤ n := by
    have hm_le2 : m ≤ (n - n / 2 - 2 * bw) / ((d + 1) * bw) := min_le_right _ _
    have hmul : (d + 1) * bw * m ≤ n - n / 2 - 2 * bw :=
      (Nat.mul_le_mul_left ((d + 1) * bw) hm_le2).trans (Nat.mul_div_le _ _)
    have hrew : (d + 1) * m * bw = (d + 1) * bw * m := by ring
    omega
  have hm_le_half : m ≤ n / 2 := (min_le_left _ _).trans (Nat.div_le_self _ _)
  obtain ⟨z, hz⟩ := exists_bg_labeledGIPSlice_eq_gip (Nat.succ_pos d) X' β hdisj' hX'_half
    h1half (by omega) hm_le_half hfit
  exact ⟨q, cut, owner, X', β, z, hq_le, hcut0, hcut_last, hcut_mono, hdisj',
    fun e t h1 h2 hmem => havoid e t h1 h2 (hX'_sub (owner e) hmem), hz⟩

/-- **Babai–Nisan–Szegedy (1992) deterministic oblivious branching program time–space tradeoff**
on `labeledGIPSlice n`: for any deterministic `ObliviousBP (Fin n) Bool W T` (`1 ≤ W`) computing
`labeledGIPSlice n`, setting `d := max 1 (2 * T / (n / 2))`, `bw := labeledGIPBitWidth n`, and
`m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))`, whenever
`8 * d ≤ n / 2` we have `2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W)`. -/
theorem bns_obliviousBP_timeSpace_tradeoff {n W T : ℕ} (hW : 1 ≤ W)
    (P : ObliviousBP (Fin n) Bool W T)
    (hP : ∀ x : BitString n, P.eval x = labeledGIPSlice n x)
    (hD : 8 * max 1 (2 * T / (n / 2)) ≤ n / 2) :
    let d := max 1 (2 * T / (n / 2))
    let bw := labeledGIPBitWidth n
    let m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))
    2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W) := by
  intro d bw m
  by_cases hfit_bw : 2 * bw ≤ n - n / 2
  · obtain ⟨q, cut, owner, X', β, z, hq_le, hcut0, hcut_last, hcut_mono, hdisj', havoid, hz⟩ :=
      exists_bns_schedule_gip_embedding P.var hD hfit_bw
    have hcomp := exists_nof_protocol_of_obliviousBP hW hdisj' β z cut hcut0 hcut_last hcut_mono
      owner P havoid
    have heq : (fun y : Fin (d + 1) → BitString m => P.eval (embedPartyBlocks X' β z y)) =
        NOF.gip := funext fun y => (hP _).trans (hz y)
    rw [heq] at hcomp
    have hbns := NOF.Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le hcomp
    rw [Fintype.card_fin] at hbns
    exact hbns.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_le))
  · have hm0 : m = 0 := by
      have : n - n / 2 - 2 * bw = 0 := by omega
      dsimp only [m]
      rw [this, Nat.zero_div]
      exact Nat.min_eq_right (Nat.zero_le _)
    rw [hm0, mul_zero]; exact Nat.zero_le _

/-- **Babai–Nisan–Szegedy (1992) time–space tradeoff for canonical oblivious `BranchingProgram`**
on `labeledGIPSlice n`: any `P : BranchingProgram (Fin n) Bool` satisfying `P.RunsInTime T` and
`P.IsOblivious T` and computing `labeledGIPSlice n` obeys
`2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 P.size)`. -/
theorem bns_branchingProgram_timeSpace_tradeoff {n T : ℕ}
    (P : BranchingProgram (Fin n) Bool) (hrun : P.RunsInTime T) (hobl : P.IsOblivious T)
    (hP : ∀ x : BitString n, P.eval x = labeledGIPSlice n x)
    (hD : 8 * max 1 (2 * T / (n / 2)) ≤ n / 2) :
    let d := max 1 (2 * T / (n / 2))
    let bw := labeledGIPBitWidth n
    let m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))
    2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 P.size) :=
  bns_obliviousBP_timeSpace_tradeoff (Fin.pos P.start)
    (ObliviousBP.ofBranchingProgram P T hobl)
    (fun x => (ObliviousBP.eval_ofBranchingProgram P T hrun hobl x).trans (hP x)) hD

/-- **Babai–Nisan–Szegedy (1992) `1 / 3`-error randomized oblivious branching program time–space
tradeoff** on `labeledGIPSlice n`: for any fixed-schedule `RandomizedObliviousBP (Fin n) Bool W T`
(`1 ≤ W`) solving `labeledGIPSlice n` with error at most `1 / 3`, setting
`d := max 1 (2 * T / (n / 2))`, `bw := labeledGIPBitWidth n`, and
`m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))`, whenever
`8 * d ≤ n / 2` we have `2 * m < 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W + 2)`. -/
theorem bns_randomizedObliviousBP_timeSpace_tradeoff {n W T : ℕ} (hW : 1 ≤ W)
    (R : RandomizedObliviousBP (Fin n) Bool W T)
    (hR : R.Solves (1 / 3) (labeledGIPSlice n))
    (hD : 8 * max 1 (2 * T / (n / 2)) ≤ n / 2) :
    let d := max 1 (2 * T / (n / 2))
    let bw := labeledGIPBitWidth n
    let m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))
    2 * m < 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W + 2) := by
  intro d bw m
  by_cases hfit_bw : 2 * bw ≤ n - n / 2
  · obtain ⟨q, cut, owner, X', β, z, hq_le, hcut0, hcut_last, hcut_mono, hdisj', havoid, hz⟩ :=
      exists_bns_schedule_gip_embedding R.var hD hfit_bw
    have hcomp := exists_nof_publicCoin_of_randomizedObliviousBP hW hdisj' β z cut hcut0 hcut_last
      hcut_mono owner R havoid hR
    have heq : (fun y : Fin (d + 1) → BitString m =>
        labeledGIPSlice n (embedPartyBlocks X' β z y)) = NOF.gip := funext hz
    rw [heq] at hcomp
    have hbns := NOF.PublicCoin.two_mul_lt_four_pow_mul_of_ecomplexityFun_gip_le hcomp
    rw [Fintype.card_fin] at hbns
    exact lt_of_lt_of_le hbns
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hq_le) 2))
  · have hm0 : m = 0 := by
      have : n - n / 2 - 2 * bw = 0 := by omega
      dsimp only [m]
      rw [this, Nat.zero_div]
      exact Nat.min_eq_right (Nat.zero_le _)
    rw [hm0, mul_zero]
    exact Nat.mul_pos (pow_pos (by decide) _) (Nat.succ_pos _)

end Cslib.BranchingPrograms

