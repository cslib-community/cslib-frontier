/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Probability.Extractor.Trevisan
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impagliazzo–Meka–Zuckerman (FOCS 2012) PRG for general branching programs

This module formalizes the Impagliazzo–Meka–Zuckerman [ImpagliazzoMekaZuckerman2012]
pseudorandom generator for arbitrary-order deterministic branching programs
(`Cslib.BranchingPrograms.BranchingProgram`) of size at most `S` on `n` Boolean inputs, with
explicit seed length `√S · 2 ^ (O(√(log₂(n + S + invEps))))` (`imzSeedLength`), fooling every
size-`S` branching program to within additive error `1 / (invEps + 1)`:

1. **Canonical instance encoding and `MonoidProgram` bridge (`BranchNode`, `encBranchNode`,
   `encBranchingProgramNode`, `BranchingProgramCAPPInstance`, `encBranchingProgramCAPPInstance`,
   `MonoidProgram.toBranchingProgram`):**
   Encodes topological branching programs matching `BranchingProgram.Nodes` verbatim, with a
   bottom-up word-level evaluator `BranchingProgramCAPPInstance.evalBits` proved equivalent to
   `BranchingProgram.eval`, and compiles any finite-monoid program `MonoidProgram (Fin n) Bool M`
   (including Barrington's `Perm (Fin 5)`) into a `BranchingProgram (Fin n) Bool` of size
   `(P.toList.length + 1) * |M|`.
2. **Heavy/light variable split and compressed residual transition summaries:**
   With degree threshold `S / B` (`B = ⌊√S⌋ + 1`), at most `B - 1` variables are heavy. For any
   bucket `B_j` containing at most `t_heavy` heavy variables and at most `M_light` light query
   nodes, fixing all inputs outside `B_j` compresses `P` into a transition summary of at most
   `(M_light + 2) ^ ((2 * M_light + 1) * 2 ^ t_heavy)` possibilities, and `P` depends on at most
   `M_light + t_heavy` variables inside `B_j`.
3. **IMZ12 PRG construction and hybrid fooling proof (`IMZParams`, `encIMZParams`, `imzSeedLength`,
   `imzPRG`, `imzPRGBits`, `imzPRG_fools_branchingProgram`):**
   Partitions `Fin n` into `r = 2 ^ ⌈log₂(B · 2 ^ s_sqrt)⌉` buckets via a `6 * L`-wise independent
   `trinomialPolyHash`, extracts per-bucket `(M_light + t_heavy)`-wise independent hash seeds from
   a shared uniform source `X` using independent seeds `Y_0, …, Y_{r - 1}` of
   `Cslib.Probability.trevisanExtractor`, and proves additive fooling error `≤ 1 / (invEps + 1)`
   via `k`-wise independent bucket concentration (`dens_abs_sum_sub_expect_le`), the min-entropy
   chain rule (`minEntropy_map_conditionalSnd_ge_of_apply_ge`), and `isExtractor_trevisanExtractor`.
4. **Sublinear seed length for subquadratic branching programs
   (`imzSeedLength_le`, `imzSeedLength_sublinear_of_subquadratic`):**
   Establishes `imzSeedLength n S invEps = O(√S · 2 ^ (2 √(log₂(n + S + invEps + 16))) ·
   (log₂(n + S + invEps + 16)) ^ 2)`, which is `o(n)` whenever `S ≤ n ^ (2 - ε)` (`ε > 0`) and
   `invEps ≤ n ^ c`.

## Main definitions

* `Cslib.BranchingPrograms.BranchNode`, `Cslib.BranchingPrograms.encBranchNode`,
  `Cslib.BranchingPrograms.encBranchingProgramNode`,
  `Cslib.BranchingPrograms.BranchingProgramCAPPInstance`,
  `Cslib.BranchingPrograms.encBranchingProgramCAPPInstance`: encoded topological branching-program
  nodes and CAPP instances.
* `Cslib.BranchingPrograms.MonoidProgram.toBranchingProgram`: canonical compilation of finite
  monoid programs to `BranchingProgram`.
* `Cslib.BranchingPrograms.BranchingProgram.queryVar`,
  `Cslib.BranchingPrograms.BranchingProgram.varDegree`, `Cslib.BranchingPrograms.residualSummary`,
  `Cslib.BranchingPrograms.evalFromSummary`: branching-program variable degrees and compressed
  bucket residual transition summaries.
* `Cslib.BranchingPrograms.trevisanBucketHybridOutput`,
  `Cslib.BranchingPrograms.trevisanBucketHybridPMF`: generic Trevisan-extractor bucket hybrid
  parameterized over an arbitrary per-bucket bit map.
* `Cslib.BranchingPrograms.IMZParams`, `Cslib.BranchingPrograms.encIMZParams`,
  `Cslib.BranchingPrograms.imzSeedLength`, `Cslib.BranchingPrograms.imzPRG`,
  `Cslib.BranchingPrograms.imzPRGBits`: IMZ12 PRG parameters, unary parameter encoding, and
  typed/word-level evaluators.

## Main results

* `Cslib.BranchingPrograms.BranchingProgramCAPPInstance.evalBits_eq_eval`: bottom-up evaluation
  agrees with `BranchingProgram.eval`.
* `Cslib.BranchingPrograms.BranchingProgram.sum_varDegree_le`,
  `Cslib.BranchingPrograms.residualSummary_congr_outside`,
  `Cslib.BranchingPrograms.eval_eq_evalFromSummary`,
  `Cslib.BranchingPrograms.card_residualSummary_le`: reusable branching-program bucket compression
  API.
* `Cslib.BranchingPrograms.dens_kWise_heavyBucket_le`,
  `Cslib.BranchingPrograms.dens_kWise_weightedBucket_le`,
  `Cslib.BranchingPrograms.dist_trevisanBucketHybridPMF_succ_le`: shared `k`-wise bucket
  concentration and Trevisan-extractor single-bucket hybrid step.
* `Cslib.BranchingPrograms.imzPRGBits_eq`: executable word-level PRG agrees with `imzPRG`.
* `Cslib.BranchingPrograms.imzPRG_fools_of_bucketSummary`: generic IMZ12 fooling theorem for any
  Boolean function admitting a heavy/light incidence split and bounded-cardinality per-bucket
  residual summaries.
* `Cslib.BranchingPrograms.imzPRG_fools_branchingProgram`: `imzPRG` fools every
  `BranchingProgram (Fin n) Bool` of size `≤ S` within `1 / (invEps + 1)`.
* `Cslib.BranchingPrograms.imzSeedLength_sublinear_of_subquadratic`: sublinear seed length for
  subquadratic `S ≤ n ^ (2 - ε)` and polynomial `invEps ≤ n ^ c`.

## References

* [R. Impagliazzo, R. Meka, D. Zuckerman, *Pseudorandomness from
  Shrinkage*][ImpagliazzoMekaZuckerman2012], FOCS 2012, Theorem 1.3 / Section 4 (locator not
  verified against primary PDF)
* [R. Raz, O. Reingold, S. Vadhan, *Extracting All the Randomness and Reducing the Error in
  Trevisan's Extractors*][RazReingoldVadhan2002], Section 4 (locator not verified against primary
  PDF)
* [L. Trevisan, *Extractors and Pseudorandom Generators*][Trevisan2001], Section 3 (locator not
  verified against primary PDF)
-/

public section

namespace Cslib.BranchingPrograms

open Finset Fintype Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators Cslib.Probability.PMF

/-! ### Section 1: `BranchingProgramCAPPInstance` and `MonoidProgram` bridge -/

section InstanceAndBridge

/-- Internal decision node of an encoded branching program (`BranchingProgramCAPPInstance`),
naming the queried input coordinate and its two strictly earlier successor node indices. -/
structure BranchNode where
  /-- Queried input coordinate `< numInputs`. -/
  var : ℕ
  /-- Successor node index `< nodeIdx` taken when `x[var] = false`. -/
  nextFalse : ℕ
  /-- Successor node index `< nodeIdx` taken when `x[var] = true`. -/
  nextTrue : ℕ
  deriving DecidableEq

/-- Framed binary-natural encoding of a `BranchNode`. -/
enc_structure encBranchNode : BranchNode where
  var : encNat,
  nextFalse : encNat,
  nextTrue : encNat

attribute [fun_prop] encBranchNode_var_polyTime
  encBranchNode_nextFalse_polyTime
  encBranchNode_nextTrue_polyTime
  encBranchNode_mk_polyTime

/-- Framed sum encoding of a single topological branching-program node: `Sum.inl b` for a Boolean
sink `b`, `Sum.inr br` for an internal `BranchNode`. -/
abbrev encBranchingProgramNode : (Bool ⊕ BranchNode) ↪ List Bool :=
  encSum encBool encBranchNode

/-- Encoded general deterministic `BranchingProgram (Fin numInputs) Bool` in topological order
(matching `BranchingProgram.Nodes` verbatim) together with unary `invEps` for `±1/(invEps+1)`
CAPP. -/
structure BranchingProgramCAPPInstance where
  /-- Number of Boolean inputs `n` (`encUnary`). -/
  numInputs : ℕ
  /-- Nodes in topological order: `Sum.inl b` for sink `b`, `Sum.inr br` for an internal
  `BranchNode` with `br.var < numInputs` and `br.nextFalse, br.nextTrue < nodeIdx`. -/
  nodes : List (Bool ⊕ BranchNode)
  /-- Start node index `< nodes.length`. -/
  startNode : ℕ
  /-- Unary inverse-error parameter (`encUnary`), targeting additive error `1 / (invEps + 1)`. -/
  invEps : ℕ
  deriving DecidableEq

/-- Framed unary/list encoding of `BranchingProgramCAPPInstance` (`numInputs` and `invEps` in unary
via `encUnary`, `nodes` via `encList encBranchingProgramNode`, and `startNode` in binary via
`encNat`). -/
enc_structure encBranchingProgramCAPPInstance : BranchingProgramCAPPInstance where
  numInputs : encUnary,
  nodes : (encList encBranchingProgramNode),
  startNode : encNat,
  invEps : encUnary

attribute [fun_prop] encBranchingProgramCAPPInstance_numInputs_polyTime
  encBranchingProgramCAPPInstance_nodes_polyTime
  encBranchingProgramCAPPInstance_startNode_polyTime
  encBranchingProgramCAPPInstance_invEps_polyTime
  encBranchingProgramCAPPInstance_mk_polyTime

/-- A `BranchingProgramCAPPInstance` is well-formed when `startNode` is in bounds and every branch
node queries a valid coordinate `< numInputs` and transitions strictly backward `< k`. -/
@[expose] def BranchingProgramCAPPInstance.WellFormed
    (inst : BranchingProgramCAPPInstance) : Prop :=
  inst.startNode < inst.nodes.length ∧
    ∀ (k : ℕ) (hk : k < inst.nodes.length) (br : BranchNode),
      inst.nodes[k] = Sum.inr br →
        br.var < inst.numInputs ∧ br.nextFalse < k ∧ br.nextTrue < k

/-- Interpret a well-formed `BranchingProgramCAPPInstance` as a canonical
`BranchingProgram (Fin inst.numInputs) Bool` of size `inst.nodes.length`. -/
@[expose] def BranchingProgramCAPPInstance.toBranchingProgram
    (inst : BranchingProgramCAPPInstance) (hwf : inst.WellFormed) :
    BranchingProgram (Fin inst.numInputs) Bool where
  size := inst.nodes.length
  nodes := BranchingProgram.Nodes.ofFn fun k hk =>
    match h : inst.nodes[k] with
    | Sum.inl b => .sink b
    | Sum.inr br =>
      let ⟨hv, hn0, hn1⟩ := hwf.2 k hk br h
      .branch ⟨br.var, hv⟩ fun b => if b then ⟨br.nextTrue, hn1⟩ else ⟨br.nextFalse, hn0⟩
  start := ⟨inst.startNode, hwf.1⟩

@[simp] theorem BranchingProgramCAPPInstance.size_toBranchingProgram
    (inst : BranchingProgramCAPPInstance) (hwf : inst.WellFormed) :
    (inst.toBranchingProgram hwf).size = inst.nodes.length :=
  rfl

/-- Bottom-up table evaluation of `inst.nodes` on a raw bit list `xBits`. -/
@[expose] def BranchingProgramCAPPInstance.evalTable
    (inst : BranchingProgramCAPPInstance) (xBits : List Bool) : List Bool :=
  inst.nodes.foldl
    (fun vals nd =>
      let b : Bool := match nd with
        | Sum.inl out => out
        | Sum.inr br =>
          let nextIdx := if xBits.getD br.var false then br.nextTrue else br.nextFalse
          vals.getD nextIdx false
      vals ++ [b])
    []

/-- Executable word-level evaluation of `BranchingProgramCAPPInstance`. -/
@[expose] def BranchingProgramCAPPInstance.evalBits
    (inst : BranchingProgramCAPPInstance) (xBits : List Bool) : Bool :=
  (inst.evalTable xBits).getD inst.startNode false

/-- Exact satisfying assignment count of `inst` on `BitString inst.numInputs`. -/
@[expose] def BranchingProgramCAPPInstance.satCount (inst : BranchingProgramCAPPInstance) : ℕ :=
  #(Finset.univ.filter fun x : BitString inst.numInputs => inst.evalBits (List.ofFn x) = true)

private theorem evalTable_prefix_spec (inst : BranchingProgramCAPPInstance) (hwf : inst.WellFormed)
    (x : BitString inst.numInputs) :
    ∀ (m : ℕ) (hm : m ≤ inst.nodes.length),
      let vals := (inst.nodes.take m).foldl
        (fun vals nd =>
          let b : Bool := match nd with
            | Sum.inl out => out
            | Sum.inr br =>
              let nextIdx := if (List.ofFn x).getD br.var false then br.nextTrue else br.nextFalse
              vals.getD nextIdx false
          vals ++ [b])
        []
      vals.length = m ∧
      ∀ (k : ℕ) (hk : k < m),
        vals.getD k false =
          (inst.toBranchingProgram hwf).nodes.eval x ⟨k, hk.trans_le hm⟩
  | 0, _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
    obtain ⟨hlen, hvals⟩ := evalTable_prefix_spec inst hwf x m (Nat.le_of_succ_le hm)
    set prev := (inst.nodes.take m).foldl
      (fun vals nd =>
        let b : Bool := match nd with
          | Sum.inl out => out
          | Sum.inr br =>
            let nextIdx := if (List.ofFn x).getD br.var false then br.nextTrue else br.nextFalse
            vals.getD nextIdx false
        vals ++ [b])
      []
    have htake : inst.nodes.take (m + 1) = inst.nodes.take m ++ [inst.nodes[m]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    dsimp only
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set b_m : Bool := match inst.nodes[m]'(by omega) with
      | Sum.inl out => out
      | Sum.inr br =>
        let nextIdx := if (List.ofFn x).getD br.var false then br.nextTrue else br.nextFalse
        prev.getD nextIdx false
    have hlen' : (prev ++ [b_m]).length = m + 1 := by
      rw [List.length_append, List.length_singleton, hlen]
    refine ⟨hlen', fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hk_eq
    · have hget : (prev ++ [b_m]).getD k false = prev.getD k false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen']; omega),
          List.getElem_append_left (by rw [hlen]; exact hlt),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hlt)]
      rw [hget]
      exact hvals k hlt
    · subst hk_eq
      have hget : (prev ++ [b_m]).getD k false = b_m := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen']; omega),
          List.getElem_append_right (by rw [hlen])]
        simp [hlen]
      rw [hget]
      dsimp only [b_m, BranchingProgramCAPPInstance.toBranchingProgram]
      cases hnd : inst.nodes[k]'(by omega) with
      | inl out =>
        have hstep := BranchingProgram.Nodes.eval_ofFn_sink x
          (fun j hj =>
            match h : inst.nodes[j] with
            | Sum.inl b => .sink b
            | Sum.inr br =>
              let ⟨hv, hn0, hn1⟩ := hwf.2 j hj br h
              .branch ⟨br.var, hv⟩ fun b => if b then ⟨br.nextTrue, hn1⟩ else ⟨br.nextFalse, hn0⟩)
          k (by omega) (b := out) (by
            split <;> rename_i heq <;> rw [hnd] at heq <;> cases heq
            rfl)
        exact hstep.symm
      | inr br =>
        have hb := hwf.2 k (by omega) br hnd
        have hstep := BranchingProgram.Nodes.eval_ofFn_branch x
          (fun j hj =>
            match h : inst.nodes[j] with
            | Sum.inl b => .sink b
            | Sum.inr br' =>
              let ⟨hv, hn0, hn1⟩ := hwf.2 j hj br' h
              .branch ⟨br'.var, hv⟩ fun b =>
                if b then ⟨br'.nextTrue, hn1⟩ else ⟨br'.nextFalse, hn0⟩)
          k (by omega) (i := ⟨br.var, hb.1⟩)
          (next := fun b => if b then ⟨br.nextTrue, hb.2.2⟩ else ⟨br.nextFalse, hb.2.1⟩) (by
            split <;> rename_i heq <;> rw [hnd] at heq <;> cases heq
            rfl)
        rw [hstep]
        dsimp only
        have hx : (List.ofFn x).getD br.var false = x ⟨br.var, hb.1⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hb.1])]
          simp
        rw [hx]
        cases x ⟨br.var, hb.1⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hvals br.nextFalse hb.2.1
        · simp only [↓reduceIte]
          exact hvals br.nextTrue hb.2.2

/-- Bottom-up `evalBits` agrees with canonical `BranchingProgram.eval`. -/
theorem BranchingProgramCAPPInstance.evalBits_eq_eval
    (inst : BranchingProgramCAPPInstance) (hwf : inst.WellFormed)
    (x : BitString inst.numInputs) :
    inst.evalBits (List.ofFn x) = (inst.toBranchingProgram hwf).eval x := by
  have h := (evalTable_prefix_spec inst hwf x inst.nodes.length le_rfl).2 inst.startNode hwf.1
  simpa only [BranchingProgramCAPPInstance.evalBits, BranchingProgramCAPPInstance.evalTable,
    List.take_length, BranchingProgram.eval,
    BranchingProgramCAPPInstance.toBranchingProgram] using h

/-- Exact equality between `inst.satCount` and the accepting count of `inst.toBranchingProgram`. -/
theorem BranchingProgramCAPPInstance.satCount_eq (inst : BranchingProgramCAPPInstance)
    (hwf : inst.WellFormed) :
    inst.satCount =
      #(Finset.univ.filter fun x : BitString inst.numInputs =>
        (inst.toBranchingProgram hwf).eval x = true) := by
  simp only [BranchingProgramCAPPInstance.satCount, evalBits_eq_eval inst hwf]

/-- Compile any finite-monoid branching program `P : MonoidProgram (Fin n) Bool M` with accepting
predicate `acc : M → Bool` into a canonical `BranchingProgram (Fin n) Bool` of size
`(P.toList.length + 1) * Fintype.card M`. -/
noncomputable def MonoidProgram.toBranchingProgram {n : ℕ} {M : Type} [Monoid M] [Fintype M]
    (P : MonoidProgram (Fin n) Bool M) (acc : M → Bool) :
    BranchingProgram (Fin n) Bool :=
  let G : BranchingProgram.Graph (Fin n) Bool (Fin (P.toList.length + 1) × M) :=
    { start := (⟨0, Nat.succ_pos _⟩, 1)
      node := fun ⟨pos, g⟩ =>
        if h : pos.val < P.toList.length then
          let inst := P.toList[pos.val]'h
          .branch inst.var fun b => (⟨pos.val + 1, by omega⟩, g * inst.select b)
        else .sink (acc g)
      rank := fun ⟨pos, _⟩ => P.toList.length - pos.val
      rank_lt := fun ⟨pos, g⟩ i next a hnd => by
        by_cases h : pos.val < P.toList.length
        · simp only [dite_eq_left h, BranchingProgram.Step.branch.injEq] at hnd
          rcases hnd with ⟨_, rfl⟩
          dsimp only
          omega
        · simp [dite_eq_right h] at hnd }
  G.toBranchingProgram

/-- Size of `MonoidProgram.toBranchingProgram` is `(P.toList.length + 1) * Fintype.card M`. -/
theorem MonoidProgram.size_toBranchingProgram {n : ℕ} {M : Type} [Monoid M] [Fintype M]
    (P : MonoidProgram (Fin n) Bool M) (acc : M → Bool) :
    (P.toBranchingProgram acc).size = (P.toList.length + 1) * Fintype.card M := by
  simp [MonoidProgram.toBranchingProgram, BranchingProgram.Graph.size_toBranchingProgram]

/-- `MonoidProgram.toBranchingProgram` computes `acc (P.eval x)`. -/
theorem MonoidProgram.eval_toBranchingProgram {n : ℕ} {M : Type} [Monoid M] [Fintype M]
    (P : MonoidProgram (Fin n) Bool M) (acc : M → Bool) (x : BitString n) :
    (P.toBranchingProgram acc).eval x = acc (P.eval x) := by
  let G : BranchingProgram.Graph (Fin n) Bool (Fin (P.toList.length + 1) × M) :=
    { start := (⟨0, Nat.succ_pos _⟩, 1)
      node := fun ⟨pos, g⟩ =>
        if h : pos.val < P.toList.length then
          let inst := P.toList[pos.val]'h
          .branch inst.var fun b => (⟨pos.val + 1, by omega⟩, g * inst.select b)
        else .sink (acc g)
      rank := fun ⟨pos, _⟩ => P.toList.length - pos.val
      rank_lt := fun ⟨pos, g⟩ i next a hnd => by
        by_cases h : pos.val < P.toList.length
        · simp only [dite_eq_left h, BranchingProgram.Step.branch.injEq] at hnd
          rcases hnd with ⟨_, rfl⟩
          dsimp only
          omega
        · simp [dite_eq_right h] at hnd }
  change G.toBranchingProgram.eval x = acc (P.eval x)
  rw [BranchingProgram.Graph.eval_toBranchingProgram]
  have hinv : ∀ (d : ℕ) (hd : d ≤ P.toList.length) (g : M),
      G.evalNode x (⟨P.toList.length - d, by omega⟩, g) =
        acc (g * ((P.toList.drop (P.toList.length - d)).map (fun I => I.eval x)).prod) := by
    intro d
    induction d with
    | zero =>
      intro _ g
      rw [G.evalNode_sink x (b := acc g) (by simp [G])]
      simp
    | succ d ih =>
      intro hd g
      set k := P.toList.length - (d + 1)
      have hk : k < P.toList.length := by omega
      have hk1 : k + 1 = P.toList.length - d := by omega
      have hbr := G.evalNode_branch x
        (v := (⟨k, by omega⟩, g)) (i := (P.toList[k]'hk).var)
        (next := fun b => (⟨k + 1, by omega⟩, g * (P.toList[k]'hk).select b))
        (by simp [G, hk])
      rw [hbr]
      have heq_pos : (⟨k + 1, by omega⟩ : Fin (P.toList.length + 1)) =
          ⟨P.toList.length - d, by omega⟩ := Fin.ext hk1
      rw [heq_pos, ih (by omega) (g * (P.toList[k]'hk).select (x (P.toList[k]'hk).var))]
      have hdrop : P.toList.drop k = (P.toList[k]'hk) :: P.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons hk
      rw [hdrop, hk1, List.map_cons, List.prod_cons, ← mul_assoc]
      rfl
  have h0 := hinv P.toList.length le_rfl 1
  simp only [Nat.sub_self, List.drop_zero, one_mul, ← MonoidProgram.eval_eq_prod] at h0
  exact h0

end InstanceAndBridge

/-! ### Section 2: Node degrees, heavy/light split, and residual transition summaries -/

section ResidualSummary

/-- Extract the step at node `v : Fin s` from `Nodes ι α s`, with successors in `Fin v.val`. -/
private def BranchingProgram.Nodes.stepAt {ι α : Type*} :
    {s : ℕ} → BranchingProgram.Nodes ι α s → (v : Fin s) → BranchingProgram.Step ι α (Fin v.val)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases step (fun w => P.stepAt w) v

private theorem BranchingProgram.Nodes.eval_eq_stepAt {ι α : Type*} (x : ι → α) :
    ∀ {s : ℕ} (P : BranchingProgram.Nodes ι α s) (v : Fin s),
      P.eval x v = match P.stepAt v with
        | .sink b => b
        | .branch i next => P.eval x ((next (x i)).castLT ((next (x i)).isLt.trans v.isLt))
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [BranchingProgram.Nodes.stepAt]
      | branch i next =>
        simp only [BranchingProgram.Nodes.stepAt, Fin.lastCases_last,
          BranchingProgram.Nodes.eval_node_last_branch]
        have hcast : ((next (x i)).castLT ((next (x i)).isLt.trans (Fin.last _).isLt)) =
            (next (x i)).castSucc := rfl
        rw [hcast, BranchingProgram.Nodes.eval_node_castSucc]
    | cast w =>
      simp only [BranchingProgram.Nodes.stepAt, Fin.lastCases_castSucc,
        BranchingProgram.Nodes.eval_node_castSucc]
      rw [eval_eq_stepAt x P w]
      cases h : P.stepAt w with
      | sink b => rfl
      | branch i next =>
        dsimp only
        have hcast : ((next (x i)).castLT ((next (x i)).isLt.trans w.castSucc.isLt)) =
            ((next (x i)).castLT ((next (x i)).isLt.trans w.isLt)).castSucc := rfl
        rw [hcast, BranchingProgram.Nodes.eval_node_castSucc]

/-- Optional variable queried by node `v` of `P`. -/
def BranchingProgram.queryVar {ι α : Type*} (P : BranchingProgram ι α) (v : Fin P.size) :
    Option ι :=
  match P.nodes.stepAt v with
  | .sink _ => none
  | .branch i _ => some i

/-- Number of nodes of `P` that query coordinate `i : Fin n`. -/
@[expose] def BranchingProgram.varDegree {n : ℕ} (P : BranchingProgram (Fin n) Bool) (i : Fin n) :
    ℕ :=
  #(Finset.univ.filter fun v : Fin P.size => P.queryVar v = some i)

/-- The sum of variable degrees is at most `P.size`. -/
theorem BranchingProgram.sum_varDegree_le {n : ℕ} (P : BranchingProgram (Fin n) Bool) :
    ∑ i : Fin n, P.varDegree i ≤ P.size := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i => Finset.univ.filter fun v : Fin P.size => P.queryVar v = some i) := by
    intro i _ j _ hij
    exact Finset.disjoint_filter.mpr fun v _ h1 h2 =>
      hij (Option.some.inj (h1.symm.trans h2))
  calc ∑ i : Fin n, P.varDegree i
      = #(Finset.univ.biUnion fun i : Fin n =>
          Finset.univ.filter fun v : Fin P.size => P.queryVar v = some i) :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ #(Finset.univ : Finset (Fin P.size)) := Finset.card_le_card (Finset.subset_univ _)
    _ = P.size := by simp

/-- Heavy variables of `P` at cutoff `B`: coordinates queried strictly more than `P.size / B`
times. -/
private def BranchingProgram.heavyVars {n : ℕ} (P : BranchingProgram (Fin n) Bool) (B : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => P.size / B < P.varDegree i

/-- Light variables of `P` at cutoff `B`: the complement of `heavyVars P B`. -/
private def BranchingProgram.lightVars {n : ℕ} (P : BranchingProgram (Fin n) Bool) (B : ℕ) :
    Finset (Fin n) :=
  Finset.univ \ P.heavyVars B

/-- At most `B - 1` variables are heavy (strictly fewer than `B` whenever `1 ≤ B`). -/
private theorem BranchingProgram.card_heavyVars_lt {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    {B : ℕ} (hB : 1 ≤ B) :
    #(P.heavyVars B) < B := by
  by_contra hge
  push Not at hge
  have hsum : #(P.heavyVars B) * (P.size / B + 1) ≤ P.size := by
    calc #(P.heavyVars B) * (P.size / B + 1)
        = ∑ _i ∈ P.heavyVars B, (P.size / B + 1) := by simp
      _ ≤ ∑ i ∈ P.heavyVars B, P.varDegree i :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin n, P.varDegree i :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ P.size := P.sum_varDegree_le
  have hlt : P.size < B * (P.size / B + 1) := Nat.lt_mul_div_succ P.size hB
  have hmul : B * (P.size / B + 1) ≤ #(P.heavyVars B) * (P.size / B + 1) :=
    Nat.mul_le_mul_right _ hge
  omega

/-- Every light variable has degree at most `P.size / B`. -/
private theorem BranchingProgram.varDegree_le_of_mem_lightVars {n : ℕ}
    (P : BranchingProgram (Fin n) Bool) (B : ℕ) {i : Fin n} (hi : i ∈ P.lightVars B) :
    P.varDegree i ≤ P.size / B := by
  have hnot := (Finset.mem_sdiff.mp hi).2
  simp only [BranchingProgram.heavyVars, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    at hnot
  exact hnot

/-- Follow deterministic transitions outside `V_j` (using `α` on `H_j` and `x_out` outside
`V_j ∪ H_j`) until reaching either a node in `V_j` or a sink. -/
private def nextStop {n : ℕ} (P : BranchingProgram (Fin n) Bool) (V_j : Finset (Fin P.size))
    (H_j : Finset (Fin n)) (x_out : BitString n) (α : H_j → Bool) (v : Fin P.size) :
    V_j ⊕ Bool :=
  if hv : v ∈ V_j then Sum.inl ⟨v, hv⟩
  else match P.nodes.stepAt v with
    | .sink b => Sum.inr b
    | .branch i next =>
      let bit : Bool := if hi : i ∈ H_j then α ⟨i, hi⟩ else x_out i
      nextStop P V_j H_j x_out α ((next bit).castLT ((next bit).isLt.trans v.isLt))
termination_by v.val
decreasing_by exact (next bit).isLt

/-- Compressed residual transition summary of `P` on bucket `(V_j, H_j)` given outside assignment
`x_out`: maps each heavy-variable assignment `α : H_j → Bool` and each entry point
(`none` = `P.start`, `some (v, b)` = leaving `v ∈ V_j` on bit `b`) to the next stop in
`V_j ⊕ Bool`. -/
def residualSummary {n : ℕ} (P : BranchingProgram (Fin n) Bool) (V_j : Finset (Fin P.size))
    (H_j : Finset (Fin n)) (x_out : BitString n) :
    (H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool :=
  fun α e =>
    match e with
    | none => nextStop P V_j H_j x_out α P.start
    | some (⟨v, _⟩, b) =>
      match P.nodes.stepAt v with
      | .sink out => Sum.inr out
      | .branch _ next =>
        nextStop P V_j H_j x_out α ((next b).castLT ((next b).isLt.trans v.isLt))

/-- `nextStop` depends on `x_out` only at coordinates outside `B_j`, provided every node querying
`B_j \ H_j` lies in `V_j`. -/
private theorem nextStop_congr_outside {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (V_j : Finset (Fin P.size))
    (hV : ∀ v : Fin P.size, ∀ i ∈ B_j, i ∉ H_j → P.queryVar v = some i → v ∈ V_j)
    {x y : BitString n} (hxy : ∀ i ∉ B_j, x i = y i) (α : H_j → Bool) :
    ∀ v : Fin P.size, nextStop P V_j H_j x α v = nextStop P V_j H_j y α v := by
  intro v
  induction hvn : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    subst hvn
    rw [nextStop, nextStop]
    by_cases hv : v ∈ V_j
    · simp [hv]
    · simp only [hv, ↓reduceDIte]
      cases hst : P.nodes.stepAt v with
      | sink b => rfl
      | branch i next =>
        have hbit : (if hi : i ∈ H_j then α ⟨i, hi⟩ else x i) =
            (if hi : i ∈ H_j then α ⟨i, hi⟩ else y i) := by
          by_cases hiH : i ∈ H_j
          · simp [hiH]
          · simp only [hiH, ↓reduceDIte]
            have hiB : i ∉ B_j := by
              intro hmem
              exact hv (hV v i hmem hiH (by simp [BranchingProgram.queryVar, hst]))
            exact hxy i hiB
        dsimp only
        have hfin :
            ((next (if hi : i ∈ H_j then α ⟨i, hi⟩ else x i)).castLT
              ((next _).isLt.trans v.isLt)) =
            ((next (if hi : i ∈ H_j then α ⟨i, hi⟩ else y i)).castLT
              ((next _).isLt.trans v.isLt)) :=
          Fin.ext (by simp only [Fin.val_castLT, hbit])
        rw [hfin]
        set bit := if hi : i ∈ H_j then α ⟨i, hi⟩ else y i
        exact ih (next bit).val (next bit).isLt
          ((next bit).castLT ((next bit).isLt.trans v.isLt)) rfl

/-- `residualSummary` depends only on `x_out` outside `B_j`. -/
theorem residualSummary_congr_outside {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (V_j : Finset (Fin P.size))
    (hV : ∀ v : Fin P.size, ∀ i ∈ B_j, i ∉ H_j → P.queryVar v = some i → v ∈ V_j)
    {x y : BitString n} (hxy : ∀ i ∉ B_j, x i = y i) :
    residualSummary P V_j H_j x = residualSummary P V_j H_j y := by
  funext α e
  cases e with
  | none => exact nextStop_congr_outside P B_j H_j V_j hV hxy α P.start
  | some p =>
    rcases p with ⟨⟨v, hv⟩, b⟩
    dsimp only [residualSummary]
    cases hst : P.nodes.stepAt v with
    | sink out => rfl
    | branch i next => exact nextStop_congr_outside P B_j H_j V_j hV hxy α _

/-- Evaluate a branching program from a compressed `residualSummary` and the bucket bits
`z : B_j → Bool` (recursing on a fuel bound `fuel : ℕ`). -/
private def evalFromSummaryAux {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (hHB : H_j ⊆ B_j) (V_j : Finset (Fin P.size))
    (σ : (H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool) (z : B_j → Bool) :
    ℕ → V_j ⊕ Bool → Bool
  | _, Sum.inr out => out
  | 0, Sum.inl _ => false
  | fuel + 1, Sum.inl ⟨v, hv⟩ =>
    let α : H_j → Bool := fun i => z ⟨i.val, hHB i.property⟩
    match P.nodes.stepAt v with
    | .sink out => out
    | .branch i _ =>
      let bit := if hi : i ∈ B_j then z ⟨i, hi⟩ else false
      evalFromSummaryAux P B_j H_j hHB V_j σ z fuel (σ α (some (⟨v, hv⟩, bit)))

/-- Reconstruct `P.eval x` deterministically from `residualSummary P V_j H_j x` and
`B_j.restrict x`. -/
def evalFromSummary {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (hHB : H_j ⊆ B_j) (V_j : Finset (Fin P.size))
    (σ : (H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool) (z : B_j → Bool) : Bool :=
  let α : H_j → Bool := fun i => z ⟨i.val, hHB i.property⟩
  evalFromSummaryAux P B_j H_j hHB V_j σ z P.size (σ α none)

private theorem eval_eq_evalFromSummaryAux {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (hHB : H_j ⊆ B_j) (V_j : Finset (Fin P.size))
    (hV_in : ∀ v ∈ V_j, ∃ i ∈ B_j, P.queryVar v = some i)
    (x : BitString n) :
    ∀ (v : Fin P.size) (fuel : ℕ), v.val < fuel →
      P.nodes.eval x v =
        evalFromSummaryAux P B_j H_j hHB V_j (residualSummary P V_j H_j x)
          (B_j.restrict x) fuel (nextStop P V_j H_j x (fun i => x i.val) v) := by
  intro v
  induction hvn : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    subst hvn
    intro fuel hfuel
    rw [BranchingProgram.Nodes.eval_eq_stepAt, nextStop]
    by_cases hv : v ∈ V_j
    · simp only [hv, ↓reduceDIte]
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨i₀, hi₀B, hi₀q⟩ := hV_in v hv
      cases hst : P.nodes.stepAt v with
      | sink b => simp [BranchingProgram.queryVar, hst] at hi₀q
      | branch i next =>
        have hii₀ : i = i₀ := Option.some.inj (by simpa [BranchingProgram.queryVar, hst] using hi₀q)
        subst hii₀
        simp only [evalFromSummaryAux, hst, hi₀B, ↓reduceDIte, Finset.restrict,
          residualSummary]
        exact ih (next (x i)).val (next (x i)).isLt
          ((next (x i)).castLT ((next (x i)).isLt.trans v.isLt)) rfl fuel' (by omega)
    · simp only [hv, ↓reduceDIte]
      cases hst : P.nodes.stepAt v with
      | sink b => simp [evalFromSummaryAux]
      | branch i next =>
        have hbit : (if hi : i ∈ H_j then x i else x i) = x i := by split_ifs <;> rfl
        dsimp only
        have hfin :
            ((next (if hi : i ∈ H_j then x i else x i)).castLT
              ((next _).isLt.trans v.isLt)) =
            ((next (x i)).castLT ((next (x i)).isLt.trans v.isLt)) :=
          Fin.ext (by simp only [Fin.val_castLT, hbit])
        rw [hfin]
        exact ih (next (x i)).val (next (x i)).isLt
          ((next (x i)).castLT ((next (x i)).isLt.trans v.isLt)) rfl fuel (by omega)

/-- Exact reconstruction of `P.eval x` from `residualSummary P V_j H_j x` and `B_j.restrict x`. -/
theorem eval_eq_evalFromSummary {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (B_j H_j : Finset (Fin n)) (hHB : H_j ⊆ B_j) (V_j : Finset (Fin P.size))
    (hV_in : ∀ v ∈ V_j, ∃ i ∈ B_j, P.queryVar v = some i)
    (x : BitString n) :
    P.eval x =
      evalFromSummary P B_j H_j hHB V_j (residualSummary P V_j H_j x) (B_j.restrict x) := by
  exact eval_eq_evalFromSummaryAux P B_j H_j hHB V_j hV_in x P.start P.size P.start.isLt

/-- Evaluation of `P` depends only on coordinates with positive degree `0 < P.varDegree i`. -/
private theorem eval_eq_of_eqOn_queried {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    {x y : BitString n} (hxy : ∀ i : Fin n, 0 < P.varDegree i → x i = y i) :
    P.eval x = P.eval y := by
  suffices h : ∀ v : Fin P.size, P.nodes.eval x v = P.nodes.eval y v from h P.start
  intro v
  induction hvn : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    subst hvn
    rw [BranchingProgram.Nodes.eval_eq_stepAt, BranchingProgram.Nodes.eval_eq_stepAt]
    cases hst : P.nodes.stepAt v with
    | sink b => rfl
    | branch i next =>
      dsimp only
      have hpos : 0 < P.varDegree i :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [BranchingProgram.queryVar, hst]⟩⟩
      have hfin :
          ((next (x i)).castLT ((next (x i)).isLt.trans v.isLt)) =
          ((next (y i)).castLT ((next (y i)).isLt.trans v.isLt)) :=
        Fin.ext (by simp only [Fin.val_castLT, hxy i hpos])
      rw [hfin]
      exact ih (next (y i)).val (next (y i)).isLt _ rfl

/-- Cardinality upper bound for the residual summary type. -/
theorem card_residualSummary_le {n : ℕ} (P : BranchingProgram (Fin n) Bool)
    (V_j : Finset (Fin P.size)) (H_j : Finset (Fin n)) :
    Fintype.card ((H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool) =
      (#V_j + 2) ^ ((2 * #V_j + 1) * 2 ^ #H_j) := by
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_bool, Fintype.card_coe, ← pow_mul]
  congr 1
  ring

end ResidualSummary

/-! ### Section 3: IMZ12 parameters, PRG definition, and seed-length bounds -/

section IMZParametersAndPRG

/-- Explicit parameter schedule for the IMZ12 PRG fooling size-`S` branching programs on `n`
Boolean inputs to within `1 / (invEps + 1)`. -/
structure IMZParams where
  /-- Input length `n`. -/
  n : ℕ
  /-- Size bound `S`. -/
  S : ℕ
  /-- Inverse additive error parameter `invEps` (target error `1 / (invEps + 1)`). -/
  invEps : ℕ
  deriving DecidableEq

/-- Framed unary encoding of `IMZParams`, encoding `n`, `S`, and `invEps` in unary (`encUnary`). -/
enc_structure encIMZParams : IMZParams where
  n : encUnary,
  S : encUnary,
  invEps : encUnary

attribute [fun_prop] encIMZParams_n_polyTime
  encIMZParams_S_polyTime
  encIMZParams_invEps_polyTime
  encIMZParams_mk_polyTime

namespace IMZParams

variable (p : IMZParams)

/-- Logarithmic scale `L = ⌊log₂(n + S + invEps + 16)⌋ + 4 ≥ 8`. -/
abbrev logScale : ℕ := Nat.log 2 (p.n + p.S + p.invEps + 16) + 4

/-- Square-root scale `s_sqrt = ⌊√L⌋ + 1 ≥ 3`. -/
abbrev sqrtLog : ℕ := Nat.sqrt p.logScale + 1

/-- Heavy-variable degree cutoff `B = ⌊√S⌋ + 1`. -/
abbrev heavyCutoff : ℕ := Nat.sqrt p.S + 1

/-- Bucket oversampling factor `Q = 2 ^ s_sqrt`. -/
abbrev bucketFactor : ℕ := 2 ^ p.sqrtLog

/-- Log₂ of the bucket count `r_log = ⌈log₂(B · Q)⌉`. -/
abbrev numBucketsLog : ℕ := Nat.clog 2 (p.heavyCutoff * p.bucketFactor)

/-- Exact power-of-2 number of variable buckets `r = 2 ^ r_log`. -/
abbrev numBuckets : ℕ := 2 ^ p.numBucketsLog

/-- Maximum allowed heavy variables per bucket `t_heavy = 2 * s_sqrt + 2`. -/
abbrev heavyCap : ℕ := 2 * p.sqrtLog + 2

/-- Moment order `m_h = 3 * L` for light-variable concentration. -/
private abbrev hashMoment : ℕ := 3 * p.logScale

/-- Independence `k_hash = 6 * L` of the bucket hash `h : Fin n → Fin r`. -/
abbrev hashIndep : ℕ := 6 * p.logScale

/-- Trinomial step for the bucket hash `h : Fin n → Fin (2 ^ r_log)`. -/
abbrev hashTrinStep : ℕ := trinomialStep p.n p.numBucketsLog

/-- Trinomial field degree for the bucket hash `h`. -/
abbrev hashTrinDeg : ℕ := 2 * 3 ^ p.hashTrinStep

/-- Maximum light-variable degree bound `W_max = max 1 (S / B)`. -/
private abbrev lightDegCap : ℕ := max 1 (p.S / p.heavyCutoff)

/-- Light query-node cap per bucket `M_light = max 1 (S / B) * (12 * L + 2)`. -/
abbrev lightNodeCap : ℕ := max 1 (p.S / p.heavyCutoff) * (12 * p.logScale + 2)

/-- Per-bucket independence `K_buck = M_light + t_heavy`. -/
abbrev bucketIndep : ℕ := p.lightNodeCap + p.heavyCap

/-- Trinomial step for each per-bucket hash `g_j : Fin n → Fin 2`. -/
abbrev buckTrinStep : ℕ := trinomialStep p.n 1

/-- Trinomial field degree for each per-bucket hash `g_j`. -/
abbrev buckTrinDeg : ℕ := 2 * 3 ^ p.buckTrinStep

/-- Output length `m_out = K_buck * d_g` of the Trevisan extractor (one per-bucket hash seed). -/
abbrev extOutLen : ℕ := p.bucketIndep * p.buckTrinDeg

/-- Inverse error `invEps_ext = 4 * r * (invEps + 1)` of each Trevisan extraction step. -/
abbrev extInvEps : ℕ := 4 * p.numBuckets * (p.invEps + 1)

/-- Upper bound on the bit-length `log₂ |Σ_j|` of the residual branching-program summary. -/
abbrev leakBits : ℕ :=
  2 ^ p.heavyCap * (2 * p.lightNodeCap + 1) * (Nat.log 2 (p.lightNodeCap + 2) + 1)

/-- Shared source length `m_X` for `X : BitString m_X`. -/
abbrev sourceLen : ℕ :=
  trevisanMinEntReq p.extOutLen p.extInvEps + p.leakBits + (Nat.log 2 p.extInvEps + 1) + 1

/-- Trinomial step for the Reed–Solomon ∘ Hadamard field inside `trevisanExtractor`. -/
abbrev rsTrinStep : ℕ := trevisanRsTrinStep p.extOutLen p.extInvEps p.sourceLen

/-- Per-bucket Trevisan extractor seed length `d_ext`. -/
abbrev extSeedLen : ℕ := trevisanSeedLength p.rsTrinStep

/-- Bucket-hash seed length `k_hash * d_h`. -/
abbrev hashSeedLen : ℕ := p.hashIndep * p.hashTrinDeg

/-- Total IMZ12 seed length `hashSeedLen + sourceLen + r * extSeedLen`. -/
abbrev seedLength : ℕ :=
  p.hashSeedLen + p.sourceLen + p.numBuckets * p.extSeedLen

private theorem eight_le_logScale : 8 ≤ p.logScale := by
  have h16 : 16 ≤ p.n + p.S + p.invEps + 16 := by omega
  have hlog : 4 ≤ Nat.log 2 (p.n + p.S + p.invEps + 16) := by
    rw [Nat.le_log_iff_pow_le one_lt_two (by omega)]
    exact h16
  dsimp only [logScale]
  omega

private theorem lt_two_pow_logScale : 8 * (p.n + p.S + p.invEps + 16) < 2 ^ p.logScale := by
  have hlt := Nat.lt_pow_succ_log_self one_lt_two (p.n + p.S + p.invEps + 16)
  have hpow : 2 ^ p.logScale = 8 * 2 ^ (Nat.log 2 (p.n + p.S + p.invEps + 16) + 1) := by
    dsimp only [logScale]
    rw [show Nat.log 2 (p.n + p.S + p.invEps + 16) + 4 =
        (Nat.log 2 (p.n + p.S + p.invEps + 16) + 1) + 3 by omega, pow_add]
    ring
  rw [hpow]
  omega

private theorem three_le_sqrtLog : 3 ≤ p.sqrtLog := by
  have h8 := p.eight_le_logScale
  have hsq : 2 ≤ Nat.sqrt p.logScale := by
    rw [Nat.le_sqrt]; omega
  dsimp only [sqrtLog]; omega

private theorem logScale_lt_sq_sqrtLog : p.logScale < p.sqrtLog ^ 2 := by
  dsimp only [sqrtLog]
  rw [sq]
  exact Nat.lt_succ_sqrt p.logScale

private theorem two_mul_sqrtLog_le_logScale : 2 * p.sqrtLog ≤ p.logScale := by
  have h8 := p.eight_le_logScale
  dsimp only [sqrtLog]
  by_cases h4 : 4 ≤ Nat.sqrt p.logScale
  · have hsq := Nat.sqrt_le p.logScale
    nlinarith
  · omega

private theorem heavyCap_le_hashIndep : p.heavyCap ≤ p.hashIndep := by
  have h2 := p.two_mul_sqrtLog_le_logScale
  have h8 := p.eight_le_logScale
  dsimp only [heavyCap, hashIndep]; omega

private theorem heavyCutoff_mul_le_numBuckets : p.heavyCutoff * p.bucketFactor ≤ p.numBuckets :=
  Nat.le_pow_clog one_lt_two _

private theorem numBuckets_le_two_mul : p.numBuckets ≤ 2 * (p.heavyCutoff * p.bucketFactor) :=
  Nat.pow_clog_le_mul one_lt_two (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)).ne'

private theorem numBuckets_le_two_pow : p.numBuckets ≤ 2 ^ (p.logScale + p.sqrtLog) := by
  have h1 := p.numBuckets_le_two_mul
  have hB : p.heavyCutoff ≤ p.S + 1 := by
    dsimp only [heavyCutoff]
    have := Nat.sqrt_le_self p.S
    omega
  have hS : 2 * (p.S + 1) ≤ 2 ^ p.logScale := by
    have := p.lt_two_pow_logScale
    omega
  calc p.numBuckets ≤ 2 * (p.heavyCutoff * p.bucketFactor) := h1
    _ = (2 * p.heavyCutoff) * 2 ^ p.sqrtLog := by dsimp only [bucketFactor]; ring
    _ ≤ 2 ^ p.logScale * 2 ^ p.sqrtLog := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (p.logScale + p.sqrtLog) := (pow_add 2 _ _).symm

private theorem one_le_extOutLen : 1 ≤ p.extOutLen := by
  dsimp only [extOutLen]
  have h1 : 1 ≤ p.bucketIndep := by dsimp only [bucketIndep, heavyCap]; omega
  have h2 : 1 ≤ p.buckTrinDeg := by
    dsimp only [buckTrinDeg]
    have : 1 ≤ 3 ^ p.buckTrinStep := Nat.one_le_pow _ 3 (by decide)
    omega
  exact Nat.mul_pos h1 h2

private theorem lightDegCap_le_heavyCutoff : p.lightDegCap ≤ p.heavyCutoff := by
  dsimp only [lightDegCap, heavyCutoff]
  refine max_le (Nat.succ_pos _) ?_
  have hlt : p.S < (Nat.sqrt p.S + 1) * (Nat.sqrt p.S + 1) := Nat.lt_succ_sqrt p.S
  have hdiv : p.S / (Nat.sqrt p.S + 1) < Nat.sqrt p.S + 1 := Nat.div_lt_of_lt_mul hlt
  omega

end IMZParams

/-- Explicit IMZ12 seed length `s_seed(n, S, invEps)` (`= √S · 2^{O(√(log(n + S + invEps)))}`). -/
@[expose] def imzSeedLength (n S invEps : ℕ) : ℕ :=
  (IMZParams.mk n S invEps).seedLength

/-- Unpack a flat bit string of length `k * d` into `k` `d`-bit integers `< 2 ^ d`. -/
private abbrev unpackWordsEquiv (k d : ℕ) : BitString (k * d) ≃ (Fin k → Fin (2 ^ d)) :=
  BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => BitString.equivFin d)

private abbrev unpackFinVec {k d : ℕ} (s : BitString (k * d)) : Fin k → Fin (2 ^ d) :=
  unpackWordsEquiv k d s

private theorem imzSeedLength_eq_add (p : IMZParams) :
    imzSeedLength p.n p.S p.invEps = p.hashSeedLen + p.sourceLen + p.numBuckets * p.extSeedLen := by
  cases p
  rfl

/-- Split a typed IMZ12 seed into `(h_seed, X, Y_0..Y_{r-1})`. -/
private def imzSeedSplitEquiv (p : IMZParams) :
    BitString (imzSeedLength p.n p.S p.invEps) ≃
      (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg)) ×
      BitString p.sourceLen ×
      (Fin p.numBuckets → BitString p.extSeedLen) :=
  (Equiv.cast (congrArg BitString (imzSeedLength_eq_add p))).trans
    ((((Fin.appendEquiv (p.hashSeedLen + p.sourceLen) (p.numBuckets * p.extSeedLen)).symm.trans
      (Equiv.prodCongr (Fin.appendEquiv p.hashSeedLen p.sourceLen).symm (Equiv.refl _))).trans
      (Equiv.prodAssoc _ _ _)).trans
      (Equiv.prodCongr (unpackWordsEquiv p.hashIndep p.hashTrinDeg)
        (Equiv.prodCongr (Equiv.refl _) BitString.blocksEquiv)))

/-- Per-bucket `K_buck`-wise independent Boolean hash evaluated from an `extOutLen`-bit seed. -/
private noncomputable def imzBucketHash (p : IMZParams)
    (seed : BitString p.extOutLen) (i : Fin p.n) : Bool :=
  let coeffs := unpackFinVec (k := p.bucketIndep) (d := p.buckTrinDeg) seed
  decide ((trinomialPolyHash p.buckTrinStep p.bucketIndep p.n 1 coeffs i).val = 1)

/-- `imzBucketHash p` is an exact `p.bucketIndep`-wise independent Boolean hash on `Fin p.n`. -/
private theorem isKWiseIndependentHash_imzBucketHash (p : IMZParams) :
    IsKWiseIndependentHash p.bucketIndep (imzBucketHash p) := by
  have hbase := isKWiseIndependentHash_trinomialPolyHash (t := p.buckTrinStep)
    (k := p.bucketIndep) (U := p.n) (M := 1)
    (le_two_pow_trinomialDeg p.n 1) (le_trinomialDeg p.n 1)
  have hseed := hbase.comp_seedEquiv (unpackWordsEquiv p.bucketIndep p.buckTrinDeg)
  have heq : (fun s i =>
      ((BitString.equivFin 1).symm.trans (Equiv.funUnique (Fin 1) Bool))
        (trinomialPolyHash p.buckTrinStep p.bucketIndep p.n 1 (unpackFinVec s) i)) =
      imzBucketHash p := by
    funext s i
    dsimp only [imzBucketHash]
    generalize trinomialPolyHash p.buckTrinStep p.bucketIndep p.n 1 (unpackFinVec s) i = v
    fin_cases v <;> decide
  simpa only [heq] using hseed.map_equiv ((BitString.equivFin 1).symm.trans
    (Equiv.funUnique (Fin 1) Bool))

/-- Evaluate the IMZ12 generator from its decomposed components `(h_seed, X, Y)`. -/
private noncomputable def imzPRGOfParts (p : IMZParams)
    (h_seed : Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg))
    (X : BitString p.sourceLen)
    (Y : Fin p.numBuckets → BitString p.extSeedLen) : BitString p.n :=
  fun i =>
    let j : Fin p.numBuckets :=
      trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog h_seed i
    let Z_j : BitString p.extOutLen :=
      trevisanExtractor p.rsTrinStep p.sourceLen p.extOutLen X (Y j)
    imzBucketHash p Z_j i

/-- **The Impagliazzo–Meka–Zuckerman (FOCS 2012) PRG** on typed bit strings. -/
noncomputable def imzPRG (n S invEps : ℕ) :
    BitString (imzSeedLength n S invEps) → BitString n :=
  fun s =>
    let p := IMZParams.mk n S invEps
    let ⟨h_seed, X, Y⟩ := imzSeedSplitEquiv p s
    imzPRGOfParts p h_seed X Y

/-- Executable word-level IMZ12 PRG returning an `n`-bit `List Bool` from raw seed bits. -/
@[expose] def imzPRGBits (n S invEps : ℕ) (seedBits : List Bool) : List Bool :=
  let p := IMZParams.mk n S invEps
  let hCoeffs := bitListToCodes p.hashTrinDeg p.hashIndep (seedBits.take p.hashSeedLen)
  let xBits := (seedBits.drop p.hashSeedLen).take p.sourceLen
  let yAll := seedBits.drop (p.hashSeedLen + p.sourceLen)
  (List.range n).map fun i =>
    let j := (trinomialHorner p.hashTrinStep hCoeffs i) % p.numBuckets
    let yjBits := (yAll.drop (j * p.extSeedLen)).take p.extSeedLen
    let zjBits := trevisanExtractorBits p.rsTrinStep p.sourceLen p.extOutLen xBits yjBits
    let gCoeffs := bitListToCodes p.buckTrinDeg p.bucketIndep zjBits
    decide ((trinomialHorner p.buckTrinStep gCoeffs i) % 2 = 1)

private theorem trinomialHorner_eq_val_trinomialPolyEval (t k U : ℕ)
    (hU : U ≤ 2 ^ (2 * 3 ^ t))
    (c : Fin k → Fin (2 ^ (2 * 3 ^ t))) (u : Fin U) :
    trinomialHorner t (List.ofFn fun j : Fin k => (c j).val) u.val =
      (trinomialPolyEval t k U c u).val := by
  have hcoeffs_lt : ∀ x ∈ List.ofFn (fun j : Fin k => (c j).val), x < 2 ^ (2 * 3 ^ t) := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact (c j).isLt
  have hu_lt : u.val < 2 ^ (2 * 3 ^ t) := u.isLt.trans_le hU
  have hlt := trinomialHorner_lt t _ u.val hcoeffs_lt hu_lt
  have hmk := mk_polyOfCode_trinomialHorner t (List.ofFn fun j : Fin k => (c j).val) u.val
  have hlen : (List.ofFn fun j : Fin k => (c j).val).length = k := List.length_ofFn
  have hmk_eq :
      AdjoinRoot.mk (trinomial t) (polyOfCode (trinomialHorner t
        (List.ofFn fun j : Fin k => (c j).val) u.val)) =
        polynomialHash (fun j => (TrinomialField.equivFin t).symm (c j))
          (AdjoinRoot.mk (trinomial t) (polyOfCode u.val)) := by
    rw [hmk, polynomialHash]
    refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun j _ => ?_
    simp only [finCongr_apply, Fin.val_cast, List.getElem_ofFn,
      TrinomialField.equivFin_symm_eq_mk_polyOfCode]
    rfl
  have hfin := TrinomialField.val_equivFin_mk_polyOfCode t hlt
  rw [hmk_eq] at hfin
  exact hfin.symm

private theorem bitListToCodes_ofFn_eq (k d : ℕ) (s : BitString (k * d)) :
    bitListToCodes d k (List.ofFn s) = List.ofFn fun j : Fin k => (unpackFinVec s j).val := by
  refine List.ext_getElem (by simp [bitListToCodes]) fun j hj1 _ => ?_
  have hj : j < k := by simpa [bitListToCodes] using hj1
  simp only [bitListToCodes, List.getElem_map, List.getElem_range, List.getElem_ofFn, unpackFinVec]
  exact (congrArg BitString.lsbValue (BitString.listBlock_ofFn s ⟨j, hj⟩)).trans
    (BitString.lsbValue_ofFn _)

/-- Executable `imzPRGBits` agrees bit-for-bit with typed `imzPRG`. -/
theorem imzPRGBits_eq (n S invEps : ℕ) (s : BitString (imzSeedLength n S invEps)) :
    imzPRGBits n S invEps (List.ofFn s) = List.ofFn (imzPRG n S invEps s) := by
  set p := IMZParams.mk n S invEps
  have hseed : imzSeedLength n S invEps =
      p.hashSeedLen + p.sourceLen + p.numBuckets * p.extSeedLen := rfl
  let sh : BitString p.hashSeedLen := fun i => s ⟨i.val, by rw [hseed]; omega⟩
  let sx : BitString p.sourceLen := fun i =>
    s ⟨p.hashSeedLen + i.val, by rw [hseed]; omega⟩
  let sy : BitString (p.numBuckets * p.extSeedLen) := fun i =>
    s ⟨p.hashSeedLen + p.sourceLen + i.val, by rw [hseed]; omega⟩
  have htake_h : (List.ofFn s).take p.hashSeedLen = List.ofFn sh := by
    refine List.ext_getElem (by
      simp only [List.length_take, List.length_ofFn, hseed]; omega)
      fun i _ _ => by simp only [List.getElem_take, List.getElem_ofFn, sh]
  have hx_eq : ((List.ofFn s).drop p.hashSeedLen).take p.sourceLen = List.ofFn sx := by
    refine List.ext_getElem (by
      simp only [List.length_take, List.length_drop, List.length_ofFn, hseed]; omega)
      fun i _ _ => by simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, sx]
  have hy_eq : (List.ofFn s).drop (p.hashSeedLen + p.sourceLen) = List.ofFn sy := by
    refine List.ext_getElem (by
      simp only [List.length_drop, List.length_ofFn, hseed]; omega)
      fun i _ _ => by simp only [List.getElem_drop, List.getElem_ofFn, sy]
  refine List.ext_getElem (by simp [imzPRGBits]) fun i hi1 hi2 => ?_
  have hi : i < n := by simpa [imzPRGBits] using hi1
  simp only [imzPRGBits, List.getElem_map, List.getElem_range, List.getElem_ofFn, imzPRG]
  change decide
      ((trinomialHorner p.buckTrinStep
        (bitListToCodes p.buckTrinDeg p.bucketIndep
          (trevisanExtractorBits p.rsTrinStep p.sourceLen p.extOutLen
            (((List.ofFn s).drop p.hashSeedLen).take p.sourceLen)
            ((((List.ofFn s).drop (p.hashSeedLen + p.sourceLen)).drop
              (((trinomialHorner p.hashTrinStep
                (bitListToCodes p.hashTrinDeg p.hashIndep ((List.ofFn s).take p.hashSeedLen)) i) %
                p.numBuckets) * p.extSeedLen)).take p.extSeedLen))) i) % 2 = 1) =
    imzBucketHash p
      (trevisanExtractor p.rsTrinStep p.sourceLen p.extOutLen
        (imzSeedSplitEquiv p s).2.1
        ((imzSeedSplitEquiv p s).2.2
          (trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog
            (imzSeedSplitEquiv p s).1 ⟨i, hi⟩))) ⟨i, hi⟩
  have hh_eq : (imzSeedSplitEquiv p s).1 = unpackFinVec sh := rfl
  have hx_split : (imzSeedSplitEquiv p s).2.1 = sx := rfl
  have hj_val :
      (trinomialHorner p.hashTrinStep
        (bitListToCodes p.hashTrinDeg p.hashIndep ((List.ofFn s).take p.hashSeedLen)) i) %
        p.numBuckets =
      (trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog
        (unpackFinVec sh) ⟨i, hi⟩).val := by
    rw [htake_h, bitListToCodes_ofFn_eq,
      trinomialHorner_eq_val_trinomialPolyEval p.hashTrinStep p.hashIndep p.n
        (le_two_pow_trinomialDeg p.n p.numBucketsLog) (unpackFinVec sh) ⟨i, hi⟩]
    rfl
  set j : Fin p.numBuckets :=
    trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog (unpackFinVec sh) ⟨i, hi⟩
  have hyj : (((List.ofFn s).drop (p.hashSeedLen + p.sourceLen)).drop
      (j.val * p.extSeedLen)).take p.extSeedLen =
      List.ofFn ((imzSeedSplitEquiv p s).2.2 j) := by
    rw [hy_eq]
    exact BitString.listBlock_ofFn sy j
  rw [hh_eq, hx_split, hx_eq, hj_val, hyj, trevisanExtractorBits_eq, bitListToCodes_ofFn_eq,
    trinomialHorner_eq_val_trinomialPolyEval p.buckTrinStep p.bucketIndep p.n
      (le_two_pow_trinomialDeg p.n 1) _ ⟨i, hi⟩]
  rfl

end IMZParametersAndPRG

/-! ### Section 4: IMZ12 hybrid fooling proof -/

section IMZFooling

/-- Union bound for heavy-element bucket overflow under a `k`-wise independent hash family:
the fraction of seeds placing strictly more than `t ≤ k` elements of `H` in any single bucket of
`Fin r` is at most `r * (#H / r) ^ t`. -/
theorem dens_kWise_heavyBucket_le {Ω : Type*} [Fintype Ω]
    {n r k : ℕ} (hr : 0 < r) {h : Ω → Fin n → Fin r} (hh : IsKWiseIndependentHash k h)
    (H : Finset (Fin n)) {t : ℕ} (ht : t ≤ k) :
    (dens {hs : Ω | ∃ j : Fin r, t < #(H ∩ Finset.univ.filter fun i => h hs i = j)} : ℝ) ≤
      (r : ℝ) * ((#H : ℝ) / (r : ℝ)) ^ t := by
  classical
  have hsub :
      (Finset.univ.filter fun hs =>
        ∃ j : Fin r, t < #(H ∩ Finset.univ.filter fun i => h hs i = j)) ⊆
      (Finset.univ : Finset (Fin r)).biUnion fun j =>
        (H.powersetCard t).biUnion fun T =>
          Finset.univ.filter fun hs => T.restrict (h hs) = fun _ => j := by
    intro hs hhs
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hhs).2
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hj)
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr
        ⟨hTsub.trans Finset.inter_subset_left, hTcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
    funext ⟨i, hi⟩
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hTsub hi)).2).2
  have hcard_pow : #(H.powersetCard t) ≤ (#H) ^ t := by
    rw [Finset.card_powersetCard]
    have h1 : (#H).choose t * t.factorial ≤ (#H) ^ t := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow #H t
    exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos t)).trans h1
  have hdens_T (j : Fin r) (T : Finset (Fin n)) (hT : #T = t) :
      (dens {hs : Ω | T.restrict (h hs) = fun _ => j} : ℝ) = ((r : ℝ) ^ t)⁻¹ := by
    have hd := hh.dens_filter_restrict_eq (hT.le.trans ht) (fun _ => j)
    rw [hT, Fintype.card_fin] at hd
    have hcast : (dens {hs : Ω | T.restrict (h hs) = fun _ => j} : ℝ) =
        (((r : ℚ≥0) ^ t)⁻¹ : ℚ≥0) := by exact_mod_cast hd
    simpa using hcast
  have hunion_q :
      dens (Finset.univ.filter fun hs =>
        ∃ j : Fin r, t < #(H ∩ Finset.univ.filter fun i => h hs i = j)) ≤
      ∑ j : Fin r, ∑ T ∈ H.powersetCard t,
        dens {hs : Ω | T.restrict (h hs) = fun _ => j} :=
    (dens_le_dens hsub).trans
      (dens_biUnion_le.trans (Finset.sum_le_sum fun _ _ => dens_biUnion_le))
  have hreal :
      (dens {hs : Ω | ∃ j : Fin r,
        t < #(H ∩ Finset.univ.filter fun i => h hs i = j)} : ℝ) ≤
      ∑ j : Fin r, ∑ T ∈ H.powersetCard t,
        (dens {hs : Ω | T.restrict (h hs) = fun _ => j} : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hunion_q
    simpa only [NNRat.cast_sum] using hcast
  refine hreal.trans ?_
  have hinner (j : Fin r) :
      ∑ T ∈ H.powersetCard t, (dens {hs : Ω | T.restrict (h hs) = fun _ => j} : ℝ) ≤
        ((#H : ℝ) / (r : ℝ)) ^ t := by
    calc ∑ T ∈ H.powersetCard t, (dens {hs : Ω | T.restrict (h hs) = fun _ => j} : ℝ)
        = ∑ _T ∈ H.powersetCard t, ((r : ℝ) ^ t)⁻¹ :=
          Finset.sum_congr rfl fun T hT => hdens_T j T (Finset.mem_powersetCard.mp hT).2
      _ = (#(H.powersetCard t) : ℝ) * ((r : ℝ) ^ t)⁻¹ := by simp
      _ ≤ ((#H : ℝ) ^ t) * ((r : ℝ) ^ t)⁻¹ := by gcongr; exact_mod_cast hcard_pow
      _ = ((#H : ℝ) / (r : ℝ)) ^ t := by rw [div_pow, div_eq_mul_inv]
  calc ∑ j : Fin r, ∑ T ∈ H.powersetCard t,
          (dens {hs : Ω | T.restrict (h hs) = fun _ => j} : ℝ)
      ≤ ∑ _j : Fin r, ((#H : ℝ) / (r : ℝ)) ^ t := Finset.sum_le_sum fun j _ => hinner j
    _ = (r : ℝ) * ((#H : ℝ) / (r : ℝ)) ^ t := by simp

/-- Moment-concentration union bound for weighted bucket sums under a `(2 * m)`-wise independent
hash family: if weights `w i ≤ W` on `S` have per-bucket mean `(∑ i ∈ S, w i) / (W * r) ≤ μ_mean`,
`μ_mean ≤ μ`, `m ≤ μ`, and `W * (μ_mean + 4 * μ) ≤ cap`, then the fraction of seeds where any
bucket exceeds `cap` is at most `r * (2 * (1 / 2) ^ m)`. -/
theorem dens_kWise_weightedBucket_le {Ω : Type*} [Fintype Ω]
    {n r m W cap : ℕ} (hr : 0 < r) (hm : 1 ≤ m) (hW : 1 ≤ W)
    {h : Ω → Fin n → Fin r} (hh : IsKWiseIndependentHash (2 * m) h)
    (S : Finset (Fin n)) (w : Fin n → ℕ) (hw : ∀ i ∈ S, w i ≤ W)
    {μ_mean μ : ℝ} (hmean : (∑ i ∈ S, (w i : ℝ)) / ((W : ℝ) * (r : ℝ)) ≤ μ_mean)
    (hmean_le : μ_mean ≤ μ) (hm_le : (m : ℝ) ≤ μ)
    (hcap : (W : ℝ) * (μ_mean + 4 * μ) ≤ (cap : ℝ)) :
    (dens {hs : Ω | ∃ j : Fin r, cap < ∑ i ∈ S with h hs i = j, w i} : ℝ) ≤
      (r : ℝ) * (2 * ((1 : ℝ) / 2) ^ m) := by
  classical
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hμ_pos : (0 : ℝ) < μ := (by exact_mod_cast hm : (0 : ℝ) < (m : ℝ)).trans_le hm_le
  have hbucket (j : Fin r) :
      (dens {hs : Ω | cap < ∑ i ∈ S with h hs i = j, w i} : ℝ) ≤
        2 * ((1 : ℝ) / 2) ^ m := by
    let g (i : Fin n) (y : Fin r) : ℝ := if y = j then (w i : ℝ) / (W : ℝ) else 0
    have hg : ∀ i ∈ S, ∀ y, g i y ∈ Set.Icc (0 : ℝ) 1 := by
      intro i hi y
      dsimp only [g]
      split_ifs
      · refine ⟨by positivity, ?_⟩
        rw [div_le_one hW_pos]
        exact_mod_cast hw i hi
      · exact ⟨le_rfl, zero_le_one⟩
    have hexp_g (i : Fin n) : (𝔼 y : Fin r, g i y) = (w i : ℝ) / ((W : ℝ) * (r : ℝ)) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      dsimp only [g]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_div]
    have hmean_g : ∑ i ∈ S, (𝔼 y : Fin r, g i y) ≤ μ_mean := by
      simpa only [hexp_g, ← Finset.sum_div] using hmean
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hconc := dens_abs_sum_sub_expect_le (m := m) hm hh S g hg
      (μ := μ) (hmean_g.trans hmean_le) (by linarith) (a := 4 * μ) (by positivity)
    have hsub_ev :
        (Finset.univ.filter fun hs => cap < ∑ i ∈ S with h hs i = j, w i) ⊆
        Finset.univ.filter fun hs =>
          4 * μ ≤ |∑ i ∈ S, (g i (h hs i) - 𝔼 y, g i y)| := by
      intro hs hhs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hgt : (cap : ℝ) < ((∑ i ∈ S with h hs i = j, w i : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hhs).2
      have hsum_g : ∑ i ∈ S, g i (h hs i) =
          ((∑ i ∈ S with h hs i = j, w i : ℕ) : ℝ) / (W : ℝ) := by
        simp only [g, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_div,
          Nat.cast_sum]
      have hgt_div : μ_mean + 4 * μ < ∑ i ∈ S, g i (h hs i) := by
        rw [hsum_g, lt_div_iff₀ hW_pos]
        linarith
      rw [Finset.sum_sub_distrib]
      exact (by linarith : 4 * μ ≤ (∑ i ∈ S, g i (h hs i)) - ∑ i ∈ S, 𝔼 y, g i y).trans
        (le_abs_self _)
    refine ((by exact_mod_cast dens_le_dens hsub_ev : _ ≤ _).trans hconc).trans ?_
    have hfrac : 3 * (m : ℝ) * μ / (4 * μ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    gcongr
  have hsub_u :
      (Finset.univ.filter fun hs => ∃ j : Fin r, cap < ∑ i ∈ S with h hs i = j, w i) ⊆
      (Finset.univ : Finset (Fin r)).biUnion fun j =>
        Finset.univ.filter fun hs => cap < ∑ i ∈ S with h hs i = j, w i := by
    intro hs hhs
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hhs).2
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hq := (dens_le_dens hsub_u).trans dens_biUnion_le
  have hr_cast :
      (dens {hs : Ω | ∃ j : Fin r, cap < ∑ i ∈ S with h hs i = j, w i} : ℝ) ≤
      ∑ j : Fin r, (dens {hs : Ω | cap < ∑ i ∈ S with h hs i = j, w i} : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hq
    simpa only [NNRat.cast_sum] using hcast
  calc _ ≤ ∑ _j : Fin r, (2 * ((1 : ℝ) / 2) ^ m) :=
          hr_cast.trans (Finset.sum_le_sum fun j _ => hbucket j)
    _ = (r : ℝ) * (2 * ((1 : ℝ) / 2) ^ m) := by simp

private def GoodHash (p : IMZParams) (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ)
    (lightCap : ℕ) (h : Fin p.n → Fin p.numBuckets) : Prop :=
  (∀ j : Fin p.numBuckets,
    #(H ∩ Finset.univ.filter (fun i => h i = j)) ≤ p.heavyCap) ∧
  (∀ j : Fin p.numBuckets,
    ∑ i ∈ (Finset.univ \ H) with h i = j, deg i ≤ lightCap)

private instance instDecidableGoodHash (p : IMZParams) (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ)
    (lightCap : ℕ) (h : Fin p.n → Fin p.numBuckets) : Decidable (GoodHash p H deg lightCap h) := by
  unfold GoodHash
  infer_instance

/-- Failure probability of the heavy-variable bucket bound under a `k_hash`-wise independent
hash. -/
private theorem dens_badHeavy_le (p : IMZParams) (H : Finset (Fin p.n))
    (hH_lt : #H < p.heavyCutoff) :
    (dens {hs : Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg) |
      ∃ j : Fin p.numBuckets,
        p.heavyCap < #(H ∩
          Finset.univ.filter fun i =>
            trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog hs i = j)} : ℝ) ≤
      1 / (8 * (p.invEps + 1 : ℝ)) := by
  set h := trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog
  have hh : IsKWiseIndependentHash p.hashIndep h :=
    isKWiseIndependentHash_trinomialPolyHash (le_two_pow_trinomialDeg p.n p.numBucketsLog)
      (le_trinomialDeg p.n p.numBucketsLog)
  set t := p.heavyCap
  have hunion := dens_kWise_heavyBucket_le (Nat.two_pow_pos _) hh H p.heavyCap_le_hashIndep
  have hr_pos : (0 : ℝ) < (p.numBuckets : ℝ) := by positivity
  have hQ_pos : (0 : ℝ) < (p.bucketFactor : ℝ) := by positivity
  have hH_div : (#H : ℝ) / (p.numBuckets : ℝ) ≤ 1 / (p.bucketFactor : ℝ) := by
    rw [div_le_div_iff₀ hr_pos hQ_pos, one_mul]
    have h1 : #H * p.bucketFactor ≤ p.heavyCutoff * p.bucketFactor :=
      Nat.mul_le_mul_right _ hH_lt.le
    exact_mod_cast h1.trans p.heavyCutoff_mul_le_numBuckets
  have hexp_le : p.logScale + p.sqrtLog + p.logScale ≤ p.sqrtLog * t := by
    have hsq := p.logScale_lt_sq_sqrtLog
    dsimp only [t, IMZParams.heavyCap]
    nlinarith [p.three_le_sqrtLog]
  have hpow_bound : p.numBuckets * 2 ^ p.logScale ≤ p.bucketFactor ^ t := by
    calc p.numBuckets * 2 ^ p.logScale
        ≤ 2 ^ (p.logScale + p.sqrtLog) * 2 ^ p.logScale :=
          Nat.mul_le_mul_right _ p.numBuckets_le_two_pow
      _ = 2 ^ (p.logScale + p.sqrtLog + p.logScale) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (p.sqrtLog * t) := Nat.pow_le_pow_right two_pos hexp_le
      _ = p.bucketFactor ^ t := by dsimp only [IMZParams.bucketFactor]; rw [pow_mul]
  have h8 : 8 * (p.invEps + 1) ≤ 2 ^ p.logScale := by
    have := p.lt_two_pow_logScale
    omega
  calc _ ≤ (p.numBuckets : ℝ) * (((#H : ℝ) / (p.numBuckets : ℝ)) ^ t) := hunion
    _ ≤ (p.numBuckets : ℝ) * ((1 / (p.bucketFactor : ℝ)) ^ t) := by gcongr
    _ = (p.numBuckets : ℝ) / (p.bucketFactor : ℝ) ^ t := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ 1 / (8 * (p.invEps + 1 : ℝ)) := by
        rw [div_le_div_iff₀ (pow_pos hQ_pos t) (by positivity), one_mul]
        have hnat : p.numBuckets * (8 * (p.invEps + 1)) ≤ p.bucketFactor ^ t :=
          (Nat.mul_le_mul_left _ h8).trans hpow_bound
        exact_mod_cast hnat

/-- Failure probability of the light-node bucket bound under a `k_hash`-wise independent hash. -/
private theorem dens_badLight_le (p : IMZParams) (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ)
    (W lightCap : ℕ) (hW_pos : 1 ≤ W)
    (hw : ∀ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ W)
    (hsum_le : ∑ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ 2 * p.heavyCutoff * W)
    (hW_cap : W * (12 * p.logScale + 2) ≤ lightCap) :
    (dens {hs : Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg) |
      ∃ j : Fin p.numBuckets,
        lightCap < ∑ i ∈ (Finset.univ \ H) with
          trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog hs i = j,
          deg i} : ℝ) ≤
      1 / (8 * (p.invEps + 1 : ℝ)) := by
  set h := trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog
  have hh : IsKWiseIndependentHash (2 * p.hashMoment) h := by
    have h6 : 2 * p.hashMoment = p.hashIndep := by
      dsimp only [IMZParams.hashMoment, IMZParams.hashIndep]; ring
    rw [h6]
    exact isKWiseIndependentHash_trinomialPolyHash (le_two_pow_trinomialDeg p.n p.numBucketsLog)
      (le_trinomialDeg p.n p.numBucketsLog)
  set Lvars := (Finset.univ : Finset (Fin p.n)) \ H
  have hmean : (∑ i ∈ Lvars, (deg i : ℝ)) / ((W : ℝ) * (p.numBuckets : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hr_ge : p.heavyCutoff ≤ p.numBuckets :=
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans p.heavyCutoff_mul_le_numBuckets
    have hnat : ∑ i ∈ Lvars, deg i ≤ 2 * (W * p.numBuckets) := by
      calc ∑ i ∈ Lvars, deg i ≤ 2 * p.heavyCutoff * W := hsum_le
        _ ≤ 2 * p.numBuckets * W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr_ge)
        _ = 2 * (W * p.numBuckets) := by ring
    exact_mod_cast hnat
  have hm_ge : 2 ≤ p.hashMoment := by
    have := p.eight_le_logScale; dsimp only [IMZParams.hashMoment]; omega
  have hcap : (W : ℝ) * ((2 : ℝ) + 4 * (p.hashMoment : ℝ)) ≤ (lightCap : ℝ) := by
    have hm_eq : p.hashMoment = 3 * p.logScale := rfl
    have hnat : W * (2 + 4 * p.hashMoment) ≤ lightCap := by
      rw [hm_eq]
      exact (show W * (2 + 4 * (3 * p.logScale)) = W * (12 * p.logScale + 2) by ring).le.trans
        hW_cap
    exact_mod_cast hnat
  have hunion := dens_kWise_weightedBucket_le (Nat.two_pow_pos _) (by omega) hW_pos
    hh Lvars deg hw hmean (by exact_mod_cast hm_ge) le_rfl hcap
  refine hunion.trans ?_
  rw [one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h8 : 8 * (p.invEps + 1) ≤ 2 ^ p.logScale := by
    have := p.lt_two_pow_logScale; omega
  have hexp : p.logScale + p.sqrtLog + 1 + p.logScale ≤ 3 * p.logScale := by
    have h2 := p.two_mul_sqrtLog_le_logScale
    have h8L := p.eight_le_logScale
    omega
  have hnat : p.numBuckets * 2 * (8 * (p.invEps + 1)) ≤ 2 ^ p.hashMoment := by
    calc p.numBuckets * 2 * (8 * (p.invEps + 1))
        ≤ (2 ^ (p.logScale + p.sqrtLog) * 2 ^ 1) * 2 ^ p.logScale :=
          Nat.mul_le_mul (Nat.mul_le_mul_right 2 p.numBuckets_le_two_pow) h8
      _ = 2 ^ (p.logScale + p.sqrtLog + 1 + p.logScale) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (3 * p.logScale) := Nat.pow_le_pow_right two_pos hexp
  exact_mod_cast hnat

/-- Combined good-hash bound: a random `trinomialPolyHash` fails `GoodHash p H deg lightCap` with
density at most `1 / (4 * (p.invEps + 1))`. -/
private theorem dens_not_goodHash_le (p : IMZParams) (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ)
    (W lightCap : ℕ) (hH_lt : #H < p.heavyCutoff) (hW_pos : 1 ≤ W)
    (hw : ∀ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ W)
    (hsum_le : ∑ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ 2 * p.heavyCutoff * W)
    (hW_cap : W * (12 * p.logScale + 2) ≤ lightCap) :
    (dens {hs : Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg) |
      ¬ GoodHash p H deg lightCap
          (trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog hs)} : ℝ) ≤
      1 / (4 * (p.invEps + 1 : ℝ)) := by
  classical
  set h := trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog
  have hsub :
      (Finset.univ.filter fun hs => ¬ GoodHash p H deg lightCap (h hs)) ⊆
        (Finset.univ.filter fun hs =>
          ∃ j : Fin p.numBuckets,
            p.heavyCap < #(H ∩ Finset.univ.filter fun i => h hs i = j)) ∪
        (Finset.univ.filter fun hs =>
          ∃ j : Fin p.numBuckets,
            lightCap < ∑ i ∈ (Finset.univ \ H) with h hs i = j, deg i) := by
    intro hs hhs
    have hnot := (Finset.mem_filter.mp hhs).2
    simp only [GoodHash, not_and_or, not_forall, not_le] at hnot
    rcases hnot with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hq := (dens_le_dens hsub).trans (dens_union_le _ _)
  have hreal :
      (dens {hs | ¬ GoodHash p H deg lightCap (h hs)} : ℝ) ≤
        (dens {hs | ∃ j : Fin p.numBuckets,
          p.heavyCap < #(H ∩ Finset.univ.filter fun i => h hs i = j)} : ℝ) +
        (dens {hs | ∃ j : Fin p.numBuckets,
          lightCap < ∑ i ∈ (Finset.univ \ H) with h hs i = j, deg i} : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hq
    simpa only [NNRat.cast_add] using hcast
  have h1 : (dens {hs | ∃ j : Fin p.numBuckets,
      p.heavyCap < #(H ∩ Finset.univ.filter fun i => h hs i = j)} : ℝ) ≤
      1 / (8 * (p.invEps + 1 : ℝ)) := dens_badHeavy_le p H hH_lt
  have h2 : (dens {hs | ∃ j : Fin p.numBuckets,
      lightCap < ∑ i ∈ (Finset.univ \ H) with h hs i = j, deg i} : ℝ) ≤
      1 / (8 * (p.invEps + 1 : ℝ)) := dens_badLight_le p H deg W lightCap hW_pos hw hsum_le hW_cap
  have hsum_eq : (1 : ℝ) / (8 * (p.invEps + 1 : ℝ)) + 1 / (8 * (p.invEps + 1 : ℝ)) =
      1 / (4 * (p.invEps + 1 : ℝ)) := by
    field_simp; ring
  linarith

/-- Generic bucket-hybrid output for a bucket map `h : Fin n → Fin r` and per-bucket bit map
`bucketEval : Fin r → BitString extOutLen → Fin n → Bool`: buckets `< t` use fresh uniform strings
`U j`, while buckets `≥ t` use `trevisanExtractor rsTrinStep sourceLen extOutLen X (Y j)`. -/
@[expose] noncomputable def trevisanBucketHybridOutput {n r rsTrinStep sourceLen extOutLen : ℕ}
    (h : Fin n → Fin r) (bucketEval : Fin r → BitString extOutLen → Fin n → Bool) (t : ℕ)
    (X : BitString sourceLen) (Y : Fin r → BitString (trevisanSeedLength rsTrinStep))
    (U : Fin r → BitString extOutLen) : BitString n :=
  fun i =>
    let j := h i
    let vec :=
      if j.val < t then U j
      else trevisanExtractor rsTrinStep sourceLen extOutLen X (Y j)
    bucketEval j vec i

/-- Output distribution of `eval : BitString n → Bool` on `trevisanBucketHybridOutput`. -/
@[expose] noncomputable def trevisanBucketHybridPMF {n r extOutLen : ℕ}
    (rsTrinStep sourceLen : ℕ) (eval : BitString n → Bool) (h : Fin n → Fin r)
    (bucketEval : Fin r → BitString extOutLen → Fin n → Bool) (t : ℕ) : PMF Bool :=
  (PMF.uniformOfFintype (BitString sourceLen ×
    (Fin r → BitString (trevisanSeedLength rsTrinStep)) ×
    (Fin r → BitString extOutLen))).map
      fun ⟨X, Y, U⟩ => eval (trevisanBucketHybridOutput h bucketEval t X Y U)

/-- Generic IMZ12 hybrid step `t → t + 1` parameterized over the per-bucket evaluation map
`bucketEval`: given a residual summary `Summary` of cardinality `≤ 2 ^ leakBits` determining
`eval x` from outside-`B_j` bits together with `B_j.restrict x`, replacing bucket `j = ⟨t, ht⟩`'s
`trevisanExtractor` output with fresh uniform bits shifts `trevisanBucketHybridPMF` by at most
`2 / extInvEps`. -/
theorem dist_trevisanBucketHybridPMF_succ_le
    {n r rsTrinStep sourceLen extOutLen extInvEps minEntReq leakBits : ℕ}
    (hExtOut : 1 ≤ extOutLen) (hInvEps : 1 ≤ extInvEps)
    (hTrin : rsTrinStep = trinomialStep (16 * (sourceLen + 1) * extInvEps ^ 2 * extOutLen ^ 2) 1)
    (hMinEnt : minEntReq = 3 * extOutLen + 3 * (Nat.log 2 (extInvEps * extOutLen + 2) + 1) + 6)
    (hSrc : sourceLen = minEntReq + leakBits + (Nat.log 2 extInvEps + 1) + 1)
    (eval : BitString n → Bool) (h : Fin n → Fin r)
    (bucketEval : Fin r → BitString extOutLen → Fin n → Bool)
    {t : ℕ} (ht : t < r)
    {Summary : Type} [Fintype Summary] [Nonempty Summary]
    (leak : BitString n → Summary)
    (evalFrom : Summary → ((Finset.univ.filter fun i : Fin n => h i = ⟨t, ht⟩) → Bool) → Bool)
    (hcard_S : Fintype.card Summary ≤ 2 ^ leakBits)
    (hleak_out : ∀ x y : BitString n,
      (∀ i ∉ Finset.univ.filter (fun i : Fin n => h i = ⟨t, ht⟩), x i = y i) →
      leak x = leak y)
    (heval_from : ∀ x : BitString n,
      eval x = evalFrom (leak x) ((Finset.univ.filter fun i : Fin n => h i = ⟨t, ht⟩).restrict x)) :
    dist (trevisanBucketHybridPMF rsTrinStep sourceLen eval h bucketEval t)
      (trevisanBucketHybridPMF rsTrinStep sourceLen eval h bucketEval (t + 1)) ≤
      2 / (extInvEps : ℝ) := by
  let j : Fin r := ⟨t, ht⟩
  let B_j : Finset (Fin n) := Finset.univ.filter fun i => h i = j
  classical
  set extSeedLen : ℕ := trevisanSeedLength rsTrinStep
  set ε_ext : ℝ := 1 / (extInvEps : ℝ)
  have hinv_pos : (0 : ℝ) < (extInvEps : ℝ) := by exact_mod_cast hInvEps
  have hε_pos : 0 < ε_ext := by positivity
  have hext : IsExtractor (trevisanExtractor rsTrinStep sourceLen extOutLen)
      (minEntReq : ℝ) ε_ext := by
    rw [hTrin, hMinEnt]
    exact isExtractor_trevisanExtractor_of_params hExtOut hInvEps
  let Yrest := {a : Fin r // a ≠ j} → BitString extSeedLen
  let Urest := {a : Fin r // a ≠ j} → BitString extOutLen
  let Env := Yrest × Urest
  let eY : (Fin r → BitString extSeedLen) ≃ BitString extSeedLen × Yrest :=
    { toFun := fun Y => (Y j, fun a => Y a.val)
      invFun := fun ⟨yj, yr⟩ a => if h : a = j then yj else yr ⟨a, h⟩
      left_inv := fun Y => funext fun a => by by_cases h : a = j <;> simp [h]
      right_inv := fun ⟨yj, yr⟩ => Prod.ext (by simp) (funext fun ⟨a, ha⟩ => by simp [ha]) }
  let eU : (Fin r → BitString extOutLen) ≃ BitString extOutLen × Urest :=
    { toFun := fun U => (U j, fun a => U a.val)
      invFun := fun ⟨uj, ur⟩ a => if h : a = j then uj else ur ⟨a, h⟩
      left_inv := fun U => funext fun a => by by_cases h : a = j <;> simp [h]
      right_inv := fun ⟨uj, ur⟩ => Prod.ext (by simp) (funext fun ⟨a, ha⟩ => by simp [ha]) }
  let eAll : (BitString sourceLen × (Fin r → BitString extSeedLen) ×
      (Fin r → BitString extOutLen)) ≃
      Env × BitString sourceLen × BitString extSeedLen × BitString extOutLen :=
    { toFun := fun ⟨X, Y, U⟩ => (((eY Y).2, (eU U).2), X, (eY Y).1, (eU U).1)
      invFun := fun ⟨⟨yr, ur⟩, X, yj, uj⟩ => (X, eY.symm (yj, yr), eU.symm (uj, ur))
      left_inv := fun ⟨X, Y, U⟩ => by simp
      right_inv := fun ⟨⟨yr, ur⟩, X, yj, uj⟩ => by simp }
  let outBits (env : Env) (X : BitString sourceLen) : BitString n := fun i =>
    if hne : h i ≠ j then
      let vec := if (h i).val < t then env.2 ⟨h i, hne⟩
        else trevisanExtractor rsTrinStep sourceLen extOutLen X (env.1 ⟨h i, hne⟩)
      bucketEval (h i) vec i
    else false
  let leakFn (env : Env) (X : BitString sourceLen) : Summary := leak (outBits env X)
  let evalWith (σ : Summary) (vec_j : BitString extOutLen) : Bool :=
    evalFrom σ (B_j.restrict (bucketEval j vec_j))
  have hhyb_t (env : Env) (X : BitString sourceLen)
      (yj : BitString extSeedLen) (uj : BitString extOutLen) :
      eval (trevisanBucketHybridOutput h bucketEval t X (eY.symm (yj, env.1))
          (eU.symm (uj, env.2))) =
        evalWith (leakFn env X) (trevisanExtractor rsTrinStep sourceLen extOutLen X yj) := by
    rw [heval_from]
    have hsum_eq :
        leak (trevisanBucketHybridOutput h bucketEval t X (eY.symm (yj, env.1))
            (eU.symm (uj, env.2))) = leakFn env X := by
      refine hleak_out _ _ fun i hiB => ?_
      have hne : h i ≠ j := by simpa [B_j] using hiB
      dsimp only [trevisanBucketHybridOutput, outBits, eY, eU, Equiv.coe_fn_symm_mk]
      rw [dite_eq_left hne]
      simp only [hne, ↓reduceDIte]
    have hres_eq :
        B_j.restrict (trevisanBucketHybridOutput h bucketEval t X (eY.symm (yj, env.1))
            (eU.symm (uj, env.2))) =
          B_j.restrict (bucketEval j (trevisanExtractor rsTrinStep sourceLen extOutLen X yj)) := by
      funext ⟨i, hi⟩
      have heq : h i = j := (Finset.mem_filter.mp hi).2
      dsimp only [Finset.restrict, trevisanBucketHybridOutput, eY, Equiv.coe_fn_symm_mk]
      simp only [heq, j, lt_irrefl, ↓reduceIte, ↓reduceDIte]
    rw [hsum_eq, hres_eq]
  have hhyb_t1 (env : Env) (X : BitString sourceLen)
      (yj : BitString extSeedLen) (uj : BitString extOutLen) :
      eval (trevisanBucketHybridOutput h bucketEval (t + 1) X (eY.symm (yj, env.1))
          (eU.symm (uj, env.2))) =
        evalWith (leakFn env X) uj := by
    rw [heval_from]
    have hsum_eq :
        leak (trevisanBucketHybridOutput h bucketEval (t + 1) X (eY.symm (yj, env.1))
            (eU.symm (uj, env.2))) = leakFn env X := by
      refine hleak_out _ _ fun i hiB => ?_
      have hne : h i ≠ j := by simpa [B_j] using hiB
      have hlt_iff : (h i).val < t + 1 ↔ (h i).val < t := by
        have hval_ne : (h i).val ≠ t := fun hv => hne (Fin.ext hv)
        omega
      dsimp only [trevisanBucketHybridOutput, outBits, eY, eU, Equiv.coe_fn_symm_mk]
      rw [dite_eq_left hne]
      simp only [hne, ↓reduceDIte, hlt_iff]
    have hres_eq :
        B_j.restrict (trevisanBucketHybridOutput h bucketEval (t + 1) X (eY.symm (yj, env.1))
            (eU.symm (uj, env.2))) = B_j.restrict (bucketEval j uj) := by
      funext ⟨i, hi⟩
      have heq : h i = j := (Finset.mem_filter.mp hi).2
      dsimp only [Finset.restrict, trevisanBucketHybridOutput, eU, Equiv.coe_fn_symm_mk]
      simp only [heq, j, Nat.lt_succ_self, ↓reduceIte, ↓reduceDIte]
    rw [hsum_eq, hres_eq]
  have hper_env (env : Env) :
      dist
        ((PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
          (PMF.uniformOfFintype (BitString extSeedLen)).map fun yj =>
            evalWith (leakFn env X) (trevisanExtractor rsTrinStep sourceLen extOutLen X yj))
        ((PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
          (PMF.uniformOfFintype (BitString extOutLen)).map fun uj =>
            evalWith (leakFn env X) uj) ≤ 2 / (extInvEps : ℝ) := by
    set J : PMF (Summary × BitString sourceLen) :=
      (PMF.uniformOfFintype (BitString sourceLen)).map fun X => (leakFn env X, X)
    set μ : PMF Summary := J.map Prod.fst
    let pK (σ : Summary) : PMF Bool :=
      ((PMF.conditionalSnd J σ).bind fun X =>
        (PMF.uniformOfFintype (BitString extSeedLen)).map
          fun yj => trevisanExtractor rsTrinStep sourceLen extOutLen X yj).map (evalWith σ)
    let qK (σ : Summary) : PMF Bool :=
      (PMF.uniformOfFintype (BitString extOutLen)).map (evalWith σ)
    have hL_eq :
        ((PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
          (PMF.uniformOfFintype (BitString extSeedLen)).map fun yj =>
            evalWith (leakFn env X) (trevisanExtractor rsTrinStep sourceLen extOutLen X yj)) =
        μ.bind pK := by
      have hrec := (PMF.bind_conditionalSnd J).symm
      have h1 : μ.bind pK = (μ.bind fun σ => (PMF.conditionalSnd J σ).map (σ, ·)).bind
          fun ⟨σ, X⟩ => (PMF.uniformOfFintype (BitString extSeedLen)).map fun yj =>
            evalWith σ (trevisanExtractor rsTrinStep sourceLen extOutLen X yj) := by
        simp only [pK, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      rw [h1, ← hrec]
      simp only [J, PMF.bind_map, Function.comp_def]
    have hR_eq :
        ((PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
          (PMF.uniformOfFintype (BitString extOutLen)).map fun uj =>
            evalWith (leakFn env X) uj) = μ.bind qK := by
      simp only [μ, J, qK, PMF.map_comp, PMF.bind_map, Function.comp_def]
    rw [hL_eq, hR_eq]
    set G : Set Summary := {σ | ε_ext / (Fintype.card Summary : ℝ) ≤ (μ σ).toReal}
    have hbad : (μ.toOuterMeasure Gᶜ).toReal ≤ ε_ext := by
      have hcompl : Gᶜ = {σ | (μ σ).toReal < ε_ext / (Fintype.card Summary : ℝ)} := by
        ext σ
        simp [G, not_le]
      rw [hcompl]
      exact PMF.toOuterMeasure_badLeak_le μ hε_pos.le
    have hgood_σ : ∀ σ ∈ G, σ ∈ μ.support → dist (pK σ) (qK σ) ≤ ε_ext := by
      intro σ hσG _
      have hchain := PMF.minEntropy_map_conditionalSnd_ge_of_apply_ge J id hε_pos
        (k := (sourceLen : ℝ)) (by
          have hJ2 : (J.map Prod.snd).map id = PMF.uniformOfFintype (BitString sourceLen) := by
            simp only [J, PMF.map_comp, Function.comp_def, id_eq]
            exact PMF.map_id _
          rw [hJ2, PMF.minEntropy_uniformOfFintype]
          simp [Real.logb_pow, Real.logb_self_eq_one])
        hσG
      rw [PMF.map_id] at hchain
      have hmin_ge : (minEntReq : ℝ) ≤ PMF.minEntropy (PMF.conditionalSnd J σ) := by
        have h1 : Real.logb 2 (Fintype.card Summary : ℝ) ≤ (leakBits : ℝ) := by
          have hpos : (0 : ℝ) < (Fintype.card Summary : ℝ) := by exact_mod_cast Fintype.card_pos
          have hcard_r : (Fintype.card Summary : ℝ) ≤ ((2 ^ leakBits : ℕ) : ℝ) :=
            Nat.cast_le.mpr hcard_S
          have hle := Real.logb_le_logb_of_le one_lt_two hpos hcard_r
          rwa [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
            mul_one] at hle
        have h2 : Real.logb 2 ε_ext⁻¹ ≤ (Nat.log 2 extInvEps + 1 : ℝ) := by
          have heq : ε_ext⁻¹ = (extInvEps : ℝ) := by simp [ε_ext]
          rw [heq]
          have hlt : (extInvEps : ℝ) ≤ ((2 ^ (Nat.log 2 extInvEps + 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.lt_pow_succ_log_self one_lt_two extInvEps).le
          have hle := Real.logb_le_logb_of_le one_lt_two hinv_pos hlt
          rwa [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
            mul_one, Nat.cast_add, Nat.cast_one] at hle
        have hsrc_r : (sourceLen : ℝ) = (minEntReq : ℝ) + (leakBits : ℝ) +
            ((Nat.log 2 extInvEps : ℝ) + 1) + 1 := by
          rw [hSrc]
          push_cast
          ring
        linarith
      exact (PMF.dist_map_le _ _ (evalWith σ)).trans (hext _ hmin_ge)
    have hdist := PMF.dist_bind_le_of_compl_le μ pK qK G hε_pos.le hbad hgood_σ
    calc dist (μ.bind pK) (μ.bind qK) ≤ ε_ext + ε_ext := hdist
      _ = 2 / (extInvEps : ℝ) := by
          dsimp only [ε_ext]
          ring
  have hdecomp (k : ℕ) :
      trevisanBucketHybridPMF rsTrinStep sourceLen eval h bucketEval k =
        (PMF.uniformOfFintype Env).bind fun env =>
          (PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
            (PMF.uniformOfFintype (BitString extSeedLen)).bind fun yj =>
              (PMF.uniformOfFintype (BitString extOutLen)).map fun uj =>
                eval (trevisanBucketHybridOutput h bucketEval k X
                  (eY.symm (yj, env.1)) (eU.symm (uj, env.2))) := by
    rw [trevisanBucketHybridPMF, ← PMF.uniformOfFintype_map_equiv eAll.symm, PMF.map_comp,
      ← PMF.uniformOfFintype_prod, PMF.map_bind]
    refine congrArg ((PMF.uniformOfFintype Env).bind ·) (funext fun ⟨yr, ur⟩ => ?_)
    simp only [PMF.map_comp, Function.comp_def]
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    refine congrArg ((PMF.uniformOfFintype (BitString sourceLen)).bind ·) (funext fun X => ?_)
    simp only [PMF.map_comp, Function.comp_def]
    rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, eAll, Equiv.coe_fn_symm_mk]
  have hL_env :
      trevisanBucketHybridPMF rsTrinStep sourceLen eval h bucketEval t =
        (PMF.uniformOfFintype Env).bind fun env =>
          (PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
            (PMF.uniformOfFintype (BitString extSeedLen)).map fun yj =>
              evalWith (leakFn env X) (trevisanExtractor rsTrinStep sourceLen extOutLen X yj) := by
    rw [hdecomp t]
    refine congrArg ((PMF.uniformOfFintype Env).bind ·) (funext fun env =>
      congrArg ((PMF.uniformOfFintype (BitString sourceLen)).bind ·) (funext fun X => ?_))
    change (PMF.uniformOfFintype (BitString extSeedLen)).bind _ =
      (PMF.uniformOfFintype (BitString extSeedLen)).bind fun yj =>
        PMF.pure (evalWith (leakFn env X) (trevisanExtractor rsTrinStep sourceLen extOutLen X yj))
    refine congrArg ((PMF.uniformOfFintype (BitString extSeedLen)).bind ·) (funext fun yj => ?_)
    simp_rw [hhyb_t env X yj]
    exact PMF.bind_const _ _
  have hR_env :
      trevisanBucketHybridPMF rsTrinStep sourceLen eval h bucketEval (t + 1) =
        (PMF.uniformOfFintype Env).bind fun env =>
          (PMF.uniformOfFintype (BitString sourceLen)).bind fun X =>
            (PMF.uniformOfFintype (BitString extOutLen)).map fun uj =>
              evalWith (leakFn env X) uj := by
    rw [hdecomp (t + 1)]
    refine congrArg ((PMF.uniformOfFintype Env).bind ·) (funext fun env =>
      congrArg ((PMF.uniformOfFintype (BitString sourceLen)).bind ·) (funext fun X => ?_))
    simp_rw [hhyb_t1 env X]
    exact PMF.bind_const _ _
  rw [hL_env, hR_env]
  refine (PMF.dist_bind_le_of_compl_le (PMF.uniformOfFintype Env) _ _ Set.univ (δ := 0)
    (by positivity) (by simp) fun env _ _ => hper_env env).trans_eq (zero_add _)

/-- Hybrid `t` (`0 ≤ t ≤ r`) for a fixed bucket map `h`: buckets `< t` use fresh uniform
`extOutLen`-bit seeds `U_a`, while buckets `≥ t` use `trevisanExtractor X (Y_a)`. -/
private noncomputable def imzHybridOutput (p : IMZParams) (h : Fin p.n → Fin p.numBuckets)
    (t : ℕ) (X : BitString p.sourceLen)
    (Y : Fin p.numBuckets → BitString p.extSeedLen)
    (U : Fin p.numBuckets → BitString p.extOutLen) : BitString p.n :=
  trevisanBucketHybridOutput h (fun _ seed i => imzBucketHash p seed i) t X Y U

/-- Output distribution of `f` on `imzHybridOutput p h t`. -/
private noncomputable def imzHybridPMF (p : IMZParams) (f : BitString p.n → Bool)
    (h : Fin p.n → Fin p.numBuckets) (t : ℕ) : PMF Bool :=
  trevisanBucketHybridPMF p.rsTrinStep p.sourceLen f h (fun _ seed i => imzBucketHash p seed i)
    t

/-- On a good bucket map `h`, the final hybrid `imzHybridPMF p f h p.numBuckets` (independent
`K_buck`-wise independent seeds per bucket) has the exact same distribution as `f` on uniform
inputs whenever `f` depends only on `H ∪ {i | 0 < deg i}` and `lightCap ≤ p.lightNodeCap`. -/
private theorem imzHybridPMF_final_eq_uniform (p : IMZParams) (f : BitString p.n → Bool)
    (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ) (lightCap : ℕ)
    (hlightCap_le : lightCap ≤ p.lightNodeCap)
    (hdep : ∀ x y : BitString p.n, (∀ i, i ∈ H ∨ 0 < deg i → x i = y i) → f x = f y)
    (h : Fin p.n → Fin p.numBuckets) (hgood : GoodHash p H deg lightCap h) :
    imzHybridPMF p f h p.numBuckets =
      (PMF.uniformOfFintype (BitString p.n)).map f := by
  classical
  -- Each bucket `j` queries at most `K_buck = lightNodeCap + heavyCap` coordinates.
  let Q (j : Fin p.numBuckets) : Finset (Fin p.n) :=
    Finset.univ.filter fun i => h i = j ∧ (i ∈ H ∨ 0 < deg i)
  have hQ_card (j : Fin p.numBuckets) : #(Q j) ≤ p.bucketIndep := by
    have hsub : Q j ⊆
        (H ∩ Finset.univ.filter fun i => h i = j) ∪
        (((Finset.univ : Finset (Fin p.n)) \ H).filter fun i => h i = j ∧ 0 < deg i) := by
      intro i hi
      obtain ⟨hij, hactive⟩ := (Finset.mem_filter.mp hi).2
      by_cases hH : i ∈ H
      · exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hH⟩, hij, hactive.resolve_left hH⟩)
    have hlight_card :
        #(((Finset.univ : Finset (Fin p.n)) \ H).filter fun i => h i = j ∧ 0 < deg i) ≤
          lightCap := by
      calc #(((Finset.univ : Finset (Fin p.n)) \ H).filter fun i => h i = j ∧ 0 < deg i)
          = ∑ _i ∈ ((Finset.univ : Finset (Fin p.n)) \ H).filter
              (fun i => h i = j ∧ 0 < deg i), 1 := by simp
        _ ≤ ∑ i ∈ ((Finset.univ : Finset (Fin p.n)) \ H).filter
              (fun i => h i = j ∧ 0 < deg i), deg i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.2
        _ ≤ ∑ i ∈ (Finset.univ \ H) with h i = j, deg i :=
            Finset.sum_le_sum_of_subset fun i hi =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.1⟩
        _ ≤ lightCap := hgood.2 j
    calc #(Q j) ≤ #(H ∩ Finset.univ.filter fun i => h i = j) +
            #(((Finset.univ : Finset (Fin p.n)) \ H).filter fun i => h i = j ∧ 0 < deg i) :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ p.heavyCap + lightCap := Nat.add_le_add (hgood.1 j) hlight_card
      _ ≤ p.heavyCap + p.lightNodeCap := Nat.add_le_add_left hlightCap_le _
      _ = p.bucketIndep := add_comm _ _
  -- Show both sides agree on every Boolean outcome `b` by comparing `toReal` expectations.
  ext b
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  have hmap_expect {α : Type} [Fintype α] [Nonempty α] (g : α → Bool) :
      (((PMF.uniformOfFintype α).map g) b).toReal = 𝔼 u : α, if g u = b then (1 : ℝ) else 0 := by
    rw [Cslib.Probability.PMF.map_apply_toReal, Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_eq_mul_inv]
    by_cases heq : g u = b
    · simp [heq]
    · simp [heq, Ne.symm heq]
  have hLHS :
      (imzHybridPMF p f h p.numBuckets b).toReal =
        𝔼 U : Fin p.numBuckets → BitString p.extOutLen,
          if f (fun i => imzBucketHash p (U (h i)) i) = b then (1 : ℝ) else 0 := by
    have hdrop : imzHybridPMF p f h p.numBuckets =
        (PMF.uniformOfFintype (Fin p.numBuckets → BitString p.extOutLen)).map
          fun U => f (fun i => imzBucketHash p (U (h i)) i) := by
      rw [imzHybridPMF, trevisanBucketHybridPMF, ← PMF.uniformOfFintype_prod, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      have hinner (X : BitString p.sourceLen) :
          ((PMF.uniformOfFintype ((Fin p.numBuckets → BitString p.extSeedLen) ×
            (Fin p.numBuckets → BitString p.extOutLen))).map
              fun pYU => f (imzHybridOutput p h p.numBuckets X pYU.1 pYU.2)) =
          (PMF.uniformOfFintype (Fin p.numBuckets → BitString p.extOutLen)).map
            fun U => f (fun i => imzBucketHash p (U (h i)) i) := by
        rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
        simp only [PMF.map_comp, Function.comp_def]
        have hstep (Y : Fin p.numBuckets → BitString p.extSeedLen) :
            ((PMF.uniformOfFintype (Fin p.numBuckets → BitString p.extOutLen)).map
              fun U => f (imzHybridOutput p h p.numBuckets X Y U)) =
            (PMF.uniformOfFintype (Fin p.numBuckets → BitString p.extOutLen)).map
              fun U => f (fun i => imzBucketHash p (U (h i)) i) := by
          congr 1
          funext U
          congr 1
          funext i
          simp [imzHybridOutput, trevisanBucketHybridOutput, (h i).isLt]
        exact (congrArg ((PMF.uniformOfFintype _).bind ·) (funext hstep)).trans (PMF.bind_const _ _)
      exact (congrArg ((PMF.uniformOfFintype _).bind ·) (funext hinner)).trans (PMF.bind_const _ _)
    rw [hdrop]
    exact hmap_expect (α := Fin p.numBuckets → BitString p.extOutLen)
      (fun U => f (fun i => imzBucketHash p (U (h i)) i))
  rw [hLHS, hmap_expect (α := BitString p.n) f]
  -- Replace buckets `0, 1, …, r - 1` one by one with true uniform bits on `Q j`.
  let mix (k : ℕ) (U : Fin p.numBuckets → BitString p.extOutLen) (x : BitString p.n) :
      BitString p.n :=
    fun i => if (h i).val < k then x i else imzBucketHash p (U (h i)) i
  have hstep_k (k : ℕ) (hk : k < p.numBuckets) :
      (𝔼 U : Fin p.numBuckets → BitString p.extOutLen, 𝔼 x : BitString p.n,
        if f (mix k U x) = b then (1 : ℝ) else 0) =
      (𝔼 U : Fin p.numBuckets → BitString p.extOutLen, 𝔼 x : BitString p.n,
        if f (mix (k + 1) U x) = b then (1 : ℝ) else 0) := by
    set j : Fin p.numBuckets := ⟨k, hk⟩
    let eU : (Fin p.numBuckets → BitString p.extOutLen) ≃
        BitString p.extOutLen × ({a : Fin p.numBuckets // a ≠ j} → BitString p.extOutLen) :=
      { toFun := fun U => (U j, fun a => U a.val)
        invFun := fun ⟨uj, ur⟩ a => if h : a = j then uj else ur ⟨a, h⟩
        left_inv := fun U => funext fun a => by by_cases h : a = j <;> simp [h]
        right_inv := fun ⟨uj, ur⟩ => Prod.ext (by simp) (funext fun ⟨a, ha⟩ => by simp [ha]) }
    let eX : BitString p.n ≃ (Q j → Bool) × ({i : Fin p.n // i ∉ Q j} → Bool) :=
      { toFun := fun x => (fun i => x i.val, fun i => x i.val)
        invFun := fun ⟨xq, xr⟩ i => if hi : i ∈ Q j then xq ⟨i, hi⟩ else xr ⟨i, hi⟩
        left_inv := fun x => funext fun i => by by_cases hi : i ∈ Q j <;> simp [hi]
        right_inv := fun ⟨xq, xr⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
          (funext fun ⟨i, hi⟩ => by simp [hi]) }
    rw [Fintype.expect_equiv eU _ (fun q => 𝔼 x : BitString p.n,
        if f (mix k (eU.symm q) x) = b then (1 : ℝ) else 0) (fun U => by simp),
      Fintype.expect_equiv eU _ (fun q => 𝔼 x : BitString p.n,
        if f (mix (k + 1) (eU.symm q) x) = b then (1 : ℝ) else 0) (fun U => by simp),
      Fintype.expect_prod_type, Fintype.expect_prod_type]
    conv_lhs => rw [Finset.expect_comm]
    conv_rhs => rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun ur _ => ?_
    have hex (m : ℕ) (uj : BitString p.extOutLen) :
        (𝔼 x : BitString p.n, if f (mix m (eU.symm (uj, ur)) x) = b then (1 : ℝ) else 0) =
          𝔼 xq : Q j → Bool, 𝔼 xr : {i : Fin p.n // i ∉ Q j} → Bool,
            if f (mix m (eU.symm (uj, ur)) (eX.symm (xq, xr))) = b then (1 : ℝ) else 0 := by
      rw [Fintype.expect_equiv eX _
        (fun q => if f (mix m (eU.symm (uj, ur)) (eX.symm q)) = b then (1 : ℝ) else 0)
        (fun x => by simp), Fintype.expect_prod_type]
    simp_rw [hex]
    conv_lhs => rw [Finset.expect_comm]
    conv_rhs => rw [Finset.expect_comm]
    have hswap (F : BitString p.extOutLen → (Q j → Bool) → ({i : Fin p.n // i ∉ Q j} → Bool) → ℝ) :
        (𝔼 xq, 𝔼 uj, 𝔼 xr, F uj xq xr) = 𝔼 xr, 𝔼 uj, 𝔼 xq, F uj xq xr := by
      calc (𝔼 xq, 𝔼 uj, 𝔼 xr, F uj xq xr)
          = 𝔼 xq, 𝔼 xr, 𝔼 uj, F uj xq xr :=
            Finset.expect_congr rfl fun _ _ => Finset.expect_comm Finset.univ Finset.univ _
        _ = 𝔼 xr, 𝔼 xq, 𝔼 uj, F uj xq xr := Finset.expect_comm Finset.univ Finset.univ _
        _ = 𝔼 xr, 𝔼 uj, 𝔼 xq, F uj xq xr :=
            Finset.expect_congr rfl fun _ _ => Finset.expect_comm Finset.univ Finset.univ _
    rw [hswap, hswap]
    refine Finset.expect_congr rfl fun xr _ => ?_
    let evalQ (y : Q j → Bool) : ℝ :=
      if f (fun i =>
        if hiQ : i ∈ Q j then y ⟨i, hiQ⟩
        else if (h i).val < k then xr ⟨i, hiQ⟩
        else if hne : h i ≠ j then imzBucketHash p (ur ⟨h i, hne⟩) i
        else false) = b then (1 : ℝ) else 0
    have hL_pt (uj : BitString p.extOutLen) (xq : Q j → Bool) :
        (if f (mix k (eU.symm (uj, ur)) (eX.symm (xq, xr))) = b then (1 : ℝ) else 0) =
          evalQ ((Q j).restrict (imzBucketHash p uj)) := by
      dsimp only [evalQ]
      congr 1
      refine congrArg (· = b) (hdep _ _ fun i hact => ?_)
      by_cases hij : h i = j
      · have hiQ : i ∈ Q j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hact⟩
        simp [mix, hiQ, hij, j, eU, Finset.restrict]
      · have hiQ : i ∉ Q j := fun hmem => hij (Finset.mem_filter.mp hmem).2.1
        simp only [mix, hiQ, ↓reduceDIte, hij, ne_eq, not_false_eq_true, eX, eU,
          Equiv.coe_fn_symm_mk]
    have hR_pt (uj : BitString p.extOutLen) (xq : Q j → Bool) :
        (if f (mix (k + 1) (eU.symm (uj, ur)) (eX.symm (xq, xr))) = b then (1 : ℝ) else 0) =
          evalQ xq := by
      dsimp only [evalQ]
      congr 1
      refine congrArg (· = b) (hdep _ _ fun i hact => ?_)
      by_cases hij : h i = j
      · have hiQ : i ∈ Q j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hact⟩
        have hlt : (h i).val < k + 1 := by
          rw [hij]
          exact Nat.lt_succ_self k
        simp [mix, hiQ, hlt, eX]
      · have hiQ : i ∉ Q j := fun hmem => hij (Finset.mem_filter.mp hmem).2.1
        have hlt_iff : (h i).val < k + 1 ↔ (h i).val < k := by
          have : (h i).val ≠ k := fun hv => hij (Fin.ext hv)
          omega
        simp only [mix, hiQ, ↓reduceDIte, hij, ne_eq, not_false_eq_true, hlt_iff, eX, eU,
          Equiv.coe_fn_symm_mk]
    simp_rw [hL_pt, hR_pt, Fintype.expect_const]
    exact (isKWiseIndependentHash_imzBucketHash p).expect_restrict (hQ_card j) evalQ
  have hchain : ∀ k ≤ p.numBuckets,
      (𝔼 U : Fin p.numBuckets → BitString p.extOutLen, 𝔼 x : BitString p.n,
        if f (mix 0 U x) = b then (1 : ℝ) else 0) =
      (𝔼 U : Fin p.numBuckets → BitString p.extOutLen, 𝔼 x : BitString p.n,
        if f (mix k U x) = b then (1 : ℝ) else 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (hstep_k k (by omega))
  have h0_eq :
      (𝔼 U : Fin p.numBuckets → BitString p.extOutLen,
        if f (fun i => imzBucketHash p (U (h i)) i) = b then (1 : ℝ) else 0) =
      (𝔼 U : Fin p.numBuckets → BitString p.extOutLen, 𝔼 x : BitString p.n,
        if f (mix 0 U x) = b then (1 : ℝ) else 0) := by
    refine Finset.expect_congr rfl fun U _ => ?_
    simp [mix]
  have hr_eq :
      (𝔼 U : Fin p.numBuckets → BitString p.extOutLen, 𝔼 x : BitString p.n,
        if f (mix p.numBuckets U x) = b then (1 : ℝ) else 0) =
      (𝔼 x : BitString p.n, if f x = b then (1 : ℝ) else 0) := by
    have hpt (U : Fin p.numBuckets → BitString p.extOutLen) (x : BitString p.n) :
        mix p.numBuckets U x = x := funext fun i => by simp [mix, (h i).isLt]
    simp_rw [hpt, Fintype.expect_const]
  exact h0_eq.trans ((hchain p.numBuckets le_rfl).trans hr_eq)

/-- **Generic IMZ12 bucket-summary fooling theorem:** for any `p : IMZParams` and any Boolean
function `f : BitString p.n → Bool` admitting a heavy-variable set `H` (`#H < p.heavyCutoff`),
coordinate incidence weights `deg` bounded by `W` on `Hᶜ` with total light weight
`≤ 2 * p.heavyCutoff * W`, a light-bucket cap `lightCap` with `W * (12 * p.logScale + 2) ≤ lightCap`
and `lightCap ≤ p.lightNodeCap`, dependence only on `H ∪ {i | 0 < deg i}`, and per-bucket residual
summaries of cardinality `≤ 2 ^ p.leakBits` on every good hash `h`, the unmodified `imzPRG` fools
`f` to within additive error `1 / (p.invEps + 1)`. -/
theorem imzPRG_fools_of_bucketSummary (p : IMZParams) (f : BitString p.n → Bool)
    (H : Finset (Fin p.n)) (deg : Fin p.n → ℕ) (W lightCap : ℕ)
    (hH_lt : #H < p.heavyCutoff) (hW_pos : 1 ≤ W)
    (hdeg_light : ∀ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ W)
    (hsum_light : ∑ i ∈ (Finset.univ : Finset (Fin p.n)) \ H, deg i ≤ 2 * p.heavyCutoff * W)
    (hW_cap : W * (12 * p.logScale + 2) ≤ lightCap)
    (hlightCap_le : lightCap ≤ p.lightNodeCap)
    (hdep : ∀ x y : BitString p.n, (∀ i, i ∈ H ∨ 0 < deg i → x i = y i) → f x = f y)
    (hsummary : ∀ (h : Fin p.n → Fin p.numBuckets),
      (∀ j : Fin p.numBuckets, #(H ∩ Finset.univ.filter fun i => h i = j) ≤ p.heavyCap) →
      (∀ j : Fin p.numBuckets, ∑ i ∈ (Finset.univ \ H) with h i = j, deg i ≤ lightCap) →
      ∀ j : Fin p.numBuckets,
        ∃ (Summary : Type) (_ : Fintype Summary) (_ : Nonempty Summary)
          (leak : BitString p.n → Summary)
          (evalFrom : Summary → ((Finset.univ.filter fun i : Fin p.n => h i = j) → Bool) → Bool),
          Fintype.card Summary ≤ 2 ^ p.leakBits ∧
          (∀ x y : BitString p.n,
            (∀ i ∉ Finset.univ.filter (fun i => h i = j), x i = y i) → leak x = leak y) ∧
          (∀ x : BitString p.n,
            f x = evalFrom (leak x) ((Finset.univ.filter fun i => h i = j).restrict x))) :
    |((Finset.univ.filter fun s => f (imzPRG p.n p.S p.invEps s) = true).card : ℝ) /
        (2 ^ imzSeedLength p.n p.S p.invEps : ℝ) -
      ((Finset.univ.filter fun x => f x = true).card : ℝ) / (2 ^ p.n : ℝ)| ≤
      1 / (p.invEps + 1 : ℝ) := by
  classical
  have hL_pmf :
      ((Finset.univ.filter fun s => f (imzPRG p.n p.S p.invEps s) = true).card : ℝ) /
          (2 ^ imzSeedLength p.n p.S p.invEps : ℝ) =
        (((PMF.uniformOfFintype (BitString (imzSeedLength p.n p.S p.invEps))).map
          fun s => f (imzPRG p.n p.S p.invEps s)) true).toReal := by
    rw [Cslib.Probability.PMF.map_apply_toReal]
    have hcard : (Fintype.card (BitString (imzSeedLength p.n p.S p.invEps)) : ℝ) =
        (2 ^ imzSeedLength p.n p.S p.invEps : ℝ) := by
      simp
    rw [← hcard, div_eq_mul_inv]
    have hsum :
        (∑ s : BitString (imzSeedLength p.n p.S p.invEps),
          if true = f (imzPRG p.n p.S p.invEps s) then
            ((PMF.uniformOfFintype (BitString (imzSeedLength p.n p.S p.invEps))) s).toReal else 0) =
        ((Finset.univ.filter fun s : BitString (imzSeedLength p.n p.S p.invEps) =>
          f (imzPRG p.n p.S p.invEps s) = true).card : ℝ) *
          (Fintype.card (BitString (imzSeedLength p.n p.S p.invEps)) : ℝ)⁻¹ := by
      have hcongr :
          (Finset.univ.filter fun s : BitString (imzSeedLength p.n p.S p.invEps) =>
            true = f (imzPRG p.n p.S p.invEps s)) =
          Finset.univ.filter fun s : BitString (imzSeedLength p.n p.S p.invEps) =>
            f (imzPRG p.n p.S p.invEps s) = true := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact eq_comm
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hcongr]
      simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
    exact hsum.symm
  have hR_pmf :
      ((Finset.univ.filter fun x => f x = true).card : ℝ) / (2 ^ p.n : ℝ) =
        (((PMF.uniformOfFintype (BitString p.n)).map f) true).toReal := by
    rw [Cslib.Probability.PMF.map_apply_toReal]
    have hcard : (Fintype.card (BitString p.n) : ℝ) = (2 ^ p.n : ℝ) := by simp
    rw [← hcard, div_eq_mul_inv]
    have hcongr :
        (Finset.univ.filter fun x : BitString p.n => true = f x) =
        Finset.univ.filter fun x : BitString p.n => f x = true := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hcongr]
    simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  rw [hL_pmf, hR_pmf, ← Cslib.Probability.PMF.dist_bool]
  set h := trinomialPolyHash p.hashTrinStep p.hashIndep p.n p.numBucketsLog
  have hmix :
      (PMF.uniformOfFintype (BitString (imzSeedLength p.n p.S p.invEps))).map
          (fun s => f (imzPRG p.n p.S p.invEps s)) =
        (PMF.uniformOfFintype (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg))).bind
          fun hs => imzHybridPMF p f (h hs) 0 := by
    rw [← PMF.uniformOfFintype_map_equiv (imzSeedSplitEquiv p).symm, PMF.map_comp,
      ← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun hs => ?_)
    rw [imzHybridPMF, trevisanBucketHybridPMF]
    have hdrop :
        (PMF.uniformOfFintype (BitString p.sourceLen ×
          (Fin p.numBuckets → BitString p.extSeedLen) ×
          (Fin p.numBuckets → BitString p.extOutLen))).map
            (fun ⟨X, Y, U⟩ => f (imzHybridOutput p (h hs) 0 X Y U)) =
        (PMF.uniformOfFintype (BitString p.sourceLen ×
          (Fin p.numBuckets → BitString p.extSeedLen))).map
            (fun ⟨X, Y⟩ => f (imzPRGOfParts p hs X Y)) := by
      conv_lhs => rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      conv_rhs => rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      refine congrArg _ (funext fun X => ?_)
      rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      change ((PMF.uniformOfFintype (Fin p.numBuckets → BitString p.extSeedLen)).bind _) =
        (PMF.uniformOfFintype (Fin p.numBuckets → BitString p.extSeedLen)).bind fun Y =>
          PMF.pure (f (imzPRGOfParts p hs X Y))
      refine congrArg _ (funext fun Y => ?_)
      have hconst (U : Fin p.numBuckets → BitString p.extOutLen) :
          f (imzHybridOutput p (h hs) 0 X Y U) = f (imzPRGOfParts p hs X Y) :=
        congrArg f (funext fun i => by
          simp only [imzHybridOutput, trevisanBucketHybridOutput, imzPRGOfParts,
            Nat.not_lt_zero, ↓reduceIte, h])
      simp only [hconst]
      exact PMF.bind_const _ _
    have hdrop' :
        (PMF.uniformOfFintype (BitString p.sourceLen ×
          (Fin p.numBuckets → BitString (trevisanSeedLength p.rsTrinStep)) ×
          (Fin p.numBuckets → BitString p.extOutLen))).map
            (fun ⟨X, Y, U⟩ => f (trevisanBucketHybridOutput (h hs)
              (fun _ seed i => imzBucketHash p seed i) 0 X Y U)) =
        (PMF.uniformOfFintype (BitString p.sourceLen ×
          (Fin p.numBuckets → BitString p.extSeedLen))).map
            (fun ⟨X, Y⟩ => f (imzPRGOfParts p hs X Y)) := hdrop
    rw [hdrop']
    refine congrArg (fun g => PMF.map g _) (funext fun ⟨X, Y⟩ => ?_)
    dsimp only [imzPRG]
    rw [(imzSeedSplitEquiv p).apply_symm_apply]
  rw [hmix]
  set U_f := (PMF.uniformOfFintype (BitString p.n)).map f
  have hconst_R : U_f =
      (PMF.uniformOfFintype (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg))).bind fun _ => U_f :=
    (PMF.bind_const _ _).symm
  rw [hconst_R]
  set G_h : Set (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg)) :=
    {hs | GoodHash p H deg lightCap (h hs)}
  have hbad_h :
      ((PMF.uniformOfFintype (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg))).toOuterMeasure
        G_hᶜ).toReal ≤ 1 / (4 * (p.invEps + 1 : ℝ)) := by
    have hdens_eq :
        ((PMF.uniformOfFintype (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg))).toOuterMeasure
          G_hᶜ).toReal = (dens {hs | ¬ GoodHash p H deg lightCap (h hs)} : ℝ) := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        Set.mem_compl_iff, G_h, Set.mem_ofPred_eq, dens, div_eq_mul_inv,
        NNRat.cast_mul, NNRat.cast_inv, NNRat.cast_natCast]
    rw [hdens_eq]
    exact dens_not_goodHash_le p H deg W lightCap hH_lt hW_pos hdeg_light hsum_light hW_cap
  have hinv_ge1 : 1 ≤ p.extInvEps := by
    dsimp only [IMZParams.extInvEps]; have := Nat.two_pow_pos p.numBucketsLog; nlinarith
  have hgood_h : ∀ hs ∈ G_h,
      hs ∈ (PMF.uniformOfFintype (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg))).support →
      dist (imzHybridPMF p f (h hs) 0) U_f ≤ 1 / (2 * (p.invEps + 1 : ℝ)) := by
    intro hs hhs _
    have htele : ∀ k ≤ p.numBuckets,
        dist (imzHybridPMF p f (h hs) 0) (imzHybridPMF p f (h hs) k) ≤
          (k : ℝ) * (2 / (p.extInvEps : ℝ)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (by omega)
        have hkt : k < p.numBuckets := Nat.lt_of_succ_le hk
        obtain ⟨Summary, _, _, leak, evalFrom, hcard_S, hleak_out, heval_from⟩ :=
          hsummary (h hs) hhs.1 hhs.2 ⟨k, hkt⟩
        have h2 : dist (imzHybridPMF p f (h hs) k) (imzHybridPMF p f (h hs) (k + 1)) ≤
            2 / (p.extInvEps : ℝ) :=
          dist_trevisanBucketHybridPMF_succ_le p.one_le_extOutLen hinv_ge1 rfl rfl rfl
            f (h hs) (fun _ seed i => imzBucketHash p seed i) hkt
            leak evalFrom hcard_S hleak_out heval_from
        calc dist (imzHybridPMF p f (h hs) 0) (imzHybridPMF p f (h hs) (k + 1))
            ≤ dist (imzHybridPMF p f (h hs) 0) (imzHybridPMF p f (h hs) k) +
                dist (imzHybridPMF p f (h hs) k) (imzHybridPMF p f (h hs) (k + 1)) :=
              dist_triangle _ _ _
          _ ≤ (k : ℝ) * (2 / (p.extInvEps : ℝ)) + 2 / (p.extInvEps : ℝ) := add_le_add h1 h2
          _ = ((k + 1 : ℕ) : ℝ) * (2 / (p.extInvEps : ℝ)) := by
              rw [Nat.cast_succ]; ring
    have hfinal := htele p.numBuckets le_rfl
    rw [imzHybridPMF_final_eq_uniform p f H deg lightCap hlightCap_le hdep (h hs) hhs] at hfinal
    refine hfinal.trans_eq ?_
    dsimp only [IMZParams.extInvEps]
    have hr_pos : (p.numBuckets : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hdist_total := PMF.dist_bind_le_of_compl_le
    (PMF.uniformOfFintype (Fin p.hashIndep → Fin (2 ^ p.hashTrinDeg)))
    (fun hs => imzHybridPMF p f (h hs) 0) (fun _ => U_f) G_h (by positivity) hbad_h hgood_h
  refine hdist_total.trans ?_
  have hpos : (0 : ℝ) < (p.invEps + 1 : ℝ) := by positivity
  have hcalc : 1 / (4 * (p.invEps + 1 : ℝ)) + 1 / (2 * (p.invEps + 1 : ℝ)) =
      3 / (4 * (p.invEps + 1 : ℝ)) := by field_simp; ring
  rw [hcalc, div_le_div_iff₀ (by positivity) hpos]
  linarith

/-- **Impagliazzo–Meka–Zuckerman (FOCS 2012, Theorem 1.3) PRG fooling theorem:**
for every `n S invEps : ℕ` and every deterministic `BranchingProgram (Fin n) Bool` of size `≤ S`,
`imzPRG n S invEps` fools `P` to within additive error `1 / (invEps + 1)`. -/
theorem imzPRG_fools_branchingProgram (n S invEps : ℕ)
    (P : BranchingProgram (Fin n) Bool) (hS : P.size ≤ S) :
    |((Finset.univ.filter fun s => P.eval (imzPRG n S invEps s) = true).card : ℝ) /
        (2 ^ imzSeedLength n S invEps : ℝ) -
      ((Finset.univ.filter fun x => P.eval x = true).card : ℝ) / (2 ^ n : ℝ)| ≤
      1 / (invEps + 1 : ℝ) := by
  classical
  let p := IMZParams.mk n S invEps
  have hH_lt : #(P.heavyVars p.heavyCutoff) < p.heavyCutoff :=
    P.card_heavyVars_lt (Nat.succ_pos _)
  have hW_pos : 1 ≤ p.lightDegCap := le_max_left _ _
  have hlight_eq : (Finset.univ : Finset (Fin n)) \ P.heavyVars p.heavyCutoff =
      P.lightVars p.heavyCutoff := rfl
  have hdeg_light : ∀ i ∈ (Finset.univ : Finset (Fin n)) \ P.heavyVars p.heavyCutoff,
      P.varDegree i ≤ p.lightDegCap := fun i hi =>
    (P.varDegree_le_of_mem_lightVars p.heavyCutoff hi).trans
      ((Nat.div_le_div_right hS).trans (le_max_right _ _))
  have hsum_light : ∑ i ∈ (Finset.univ : Finset (Fin n)) \ P.heavyVars p.heavyCutoff,
      P.varDegree i ≤ 2 * p.heavyCutoff * p.lightDegCap := by
    have hlt := Nat.lt_mul_div_succ p.S (Nat.succ_pos (Nat.sqrt p.S))
    have h2 : p.S / p.heavyCutoff ≤ p.lightDegCap := le_max_right _ _
    have h3 : p.S / p.heavyCutoff + 1 ≤ 2 * p.lightDegCap := by omega
    have hsum_deg : ∑ i ∈ P.lightVars p.heavyCutoff, P.varDegree i ≤ p.S :=
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans P.sum_varDegree_le).trans hS
    calc ∑ i ∈ P.lightVars p.heavyCutoff, P.varDegree i ≤ p.S := hsum_deg
      _ ≤ p.heavyCutoff * (p.S / p.heavyCutoff + 1) := hlt.le
      _ ≤ p.heavyCutoff * (2 * p.lightDegCap) := Nat.mul_le_mul_left _ h3
      _ = 2 * p.heavyCutoff * p.lightDegCap := by ring
  refine imzPRG_fools_of_bucketSummary p P.eval (P.heavyVars p.heavyCutoff) P.varDegree
    p.lightDegCap p.lightNodeCap hH_lt hW_pos hdeg_light hsum_light le_rfl le_rfl
    (fun _ _ hxy => eval_eq_of_eqOn_queried P fun i hpos => hxy i (Or.inr hpos))
    fun h hH_good hL_good j => ?_
  set B_j : Finset (Fin n) := Finset.univ.filter fun i => h i = j
  set H_j : Finset (Fin n) := P.heavyVars p.heavyCutoff ∩ B_j
  set V_j : Finset (Fin P.size) :=
    Finset.univ.filter fun v => ∃ i ∈ P.lightVars p.heavyCutoff ∩ B_j, P.queryVar v = some i
  have hHB : H_j ⊆ B_j := Finset.inter_subset_right
  have hH_card : #H_j ≤ p.heavyCap := hH_good j
  have hV_card : #V_j ≤ p.lightNodeCap := by
    have hsub : V_j ⊆ (P.lightVars p.heavyCutoff ∩ B_j).biUnion fun i =>
        Finset.univ.filter fun v : Fin P.size => P.queryVar v = some i := by
      intro v hv
      obtain ⟨i, hi, hq⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
    calc #V_j ≤ #((P.lightVars p.heavyCutoff ∩ B_j).biUnion fun i =>
            Finset.univ.filter fun v : Fin P.size => P.queryVar v = some i) :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ P.lightVars p.heavyCutoff ∩ B_j, P.varDegree i := Finset.card_biUnion_le
      _ = ∑ i ∈ P.lightVars p.heavyCutoff with h i = j, P.varDegree i := by
          congr 1; ext i; simp [B_j]
      _ ≤ p.lightNodeCap := hL_good j
  have hV_in : ∀ v ∈ V_j, ∃ i ∈ B_j, P.queryVar v = some i := by
    intro v hv
    obtain ⟨i, hi, hq⟩ := (Finset.mem_filter.mp hv).2
    exact ⟨i, (Finset.mem_inter.mp hi).2, hq⟩
  have hV_cover : ∀ v : Fin P.size, ∀ i ∈ B_j, i ∉ H_j → P.queryVar v = some i → v ∈ V_j := by
    intro v i hiB hiH hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Finset.mem_inter.mpr ⟨?_, hiB⟩, hq⟩
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun hmem => hiH (Finset.mem_inter.mpr ⟨hmem, hiB⟩)⟩
  have hcard_S :
      Fintype.card ((H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool) ≤ 2 ^ p.leakBits := by
    rw [card_residualSummary_le]
    have h1 : (#V_j + 2) ^ ((2 * #V_j + 1) * 2 ^ #H_j) ≤
        (p.lightNodeCap + 2) ^ ((2 * p.lightNodeCap + 1) * 2 ^ p.heavyCap) :=
      (Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos hH_card)))
    have h2 : p.lightNodeCap + 2 ≤ 2 ^ (Nat.log 2 (p.lightNodeCap + 2) + 1) :=
      (Nat.lt_pow_succ_log_self one_lt_two _).le
    calc (#V_j + 2) ^ ((2 * #V_j + 1) * 2 ^ #H_j)
        ≤ (2 ^ (Nat.log 2 (p.lightNodeCap + 2) + 1)) ^
            ((2 * p.lightNodeCap + 1) * 2 ^ p.heavyCap) := h1.trans (Nat.pow_le_pow_left h2 _)
      _ = 2 ^ p.leakBits := by rw [← pow_mul]; dsimp only [IMZParams.leakBits]; congr 1; ring
  exact ⟨(H_j → Bool) → Option (V_j × Bool) → V_j ⊕ Bool, inferInstance,
    ⟨fun _ _ => Sum.inr false⟩, residualSummary P V_j H_j, evalFromSummary P B_j H_j hHB V_j,
    hcard_S, fun _ _ hxy => residualSummary_congr_outside P B_j H_j V_j hV_cover hxy,
    eval_eq_evalFromSummary P B_j H_j hHB V_j hV_in⟩

/-! ### Section 5: Explicit upper bound and sublinearity of `imzSeedLength` -/

private theorem imz_hashSeedLen_le (p : IMZParams) :
    p.hashSeedLen ≤ 36 * p.logScale ^ 2 := by
  have h8 : 8 ≤ p.logScale := p.eight_le_logScale
  have h2s : 2 * p.sqrtLog ≤ p.logScale := p.two_mul_sqrtLog_le_logScale
  have hlog_n : Nat.clog 2 (max p.n 2) ≤ p.logScale := by
    have hle : max p.n 2 ≤ 2 ^ p.logScale := by
      have := p.lt_two_pow_logScale; omega
    exact (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
  have hr_log_le : p.numBucketsLog ≤ 2 * p.logScale := by
    have hle : p.heavyCutoff * p.bucketFactor ≤ 2 ^ (2 * p.logScale) := by
      have h1 := p.heavyCutoff_mul_le_numBuckets.trans p.numBuckets_le_two_pow
      exact h1.trans (Nat.pow_le_pow_right two_pos (by omega))
    exact (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
  have hdh_le : p.hashTrinDeg ≤ 6 * p.logScale := by
    have h1 := trinomialDeg_le_three_mul p.n p.numBucketsLog
    dsimp only [trinomialDeg] at h1
    dsimp only [IMZParams.hashTrinDeg, IMZParams.hashTrinStep]; omega
  dsimp only [IMZParams.hashSeedLen, IMZParams.hashIndep]
  calc 6 * p.logScale * p.hashTrinDeg ≤ 6 * p.logScale * (6 * p.logScale) :=
        Nat.mul_le_mul_left _ hdh_le
    _ = 36 * p.logScale ^ 2 := by ring

private theorem imz_lightNodeCap_le (p : IMZParams) :
    p.lightNodeCap ≤ 14 * p.heavyCutoff * p.logScale := by
  have h8 : 8 ≤ p.logScale := p.eight_le_logScale
  dsimp only [IMZParams.lightNodeCap]
  calc p.lightDegCap * (12 * p.logScale + 2)
      ≤ p.heavyCutoff * (14 * p.logScale) :=
        Nat.mul_le_mul p.lightDegCap_le_heavyCutoff (by omega)
    _ = 14 * p.heavyCutoff * p.logScale := by ring

private theorem imz_extOutLen_le (p : IMZParams) :
    p.extOutLen ≤ 48 * p.heavyCutoff * p.logScale ^ 2 := by
  have h8 : 8 ≤ p.logScale := p.eight_le_logScale
  have h2s : 2 * p.sqrtLog ≤ p.logScale := p.two_mul_sqrtLog_le_logScale
  have h1B : 1 ≤ p.heavyCutoff := Nat.succ_pos _
  have hlog_n : Nat.clog 2 (max p.n 2) ≤ p.logScale := by
    have hle : max p.n 2 ≤ 2 ^ p.logScale := by
      have := p.lt_two_pow_logScale; omega
    exact (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
  have hdg_le : p.buckTrinDeg ≤ 3 * p.logScale := by
    have h1 := trinomialDeg_le_three_mul p.n 1
    dsimp only [trinomialDeg] at h1
    dsimp only [IMZParams.buckTrinDeg, IMZParams.buckTrinStep]; omega
  have hM_le := imz_lightNodeCap_le p
  have hK_le : p.bucketIndep ≤ 16 * p.heavyCutoff * p.logScale := by
    dsimp only [IMZParams.bucketIndep, IMZParams.heavyCap]
    have h1 : 2 * p.sqrtLog + 2 ≤ 2 * p.logScale := by omega
    have h2 : 2 * p.logScale ≤ 2 * p.heavyCutoff * p.logScale := by
      have := Nat.mul_le_mul_right p.logScale (Nat.mul_le_mul_left 2 h1B)
      simpa only [mul_assoc, one_mul] using this
    linarith
  dsimp only [IMZParams.extOutLen]
  calc p.bucketIndep * p.buckTrinDeg
      ≤ (16 * p.heavyCutoff * p.logScale) * (3 * p.logScale) := Nat.mul_le_mul hK_le hdg_le
    _ = 48 * p.heavyCutoff * p.logScale ^ 2 := by ring

private theorem imz_extInvEps_le_pow (p : IMZParams) :
    p.extInvEps ≤ 2 ^ (3 * p.logScale) := by
  have h2s : 2 * p.sqrtLog ≤ p.logScale := p.two_mul_sqrtLog_le_logScale
  dsimp only [IMZParams.extInvEps]
  have h4 : 4 * (p.invEps + 1) ≤ 2 ^ p.logScale := by
    have := p.lt_two_pow_logScale; omega
  calc 4 * p.numBuckets * (p.invEps + 1)
      = p.numBuckets * (4 * (p.invEps + 1)) := by ring
    _ ≤ 2 ^ (p.logScale + p.sqrtLog) * 2 ^ p.logScale :=
        Nat.mul_le_mul p.numBuckets_le_two_pow h4
    _ = 2 ^ (p.logScale + p.sqrtLog + p.logScale) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (3 * p.logScale) := Nat.pow_le_pow_right two_pos (by omega)

private theorem imz_extOutLen_add_two_le_pow (p : IMZParams) :
    p.extOutLen + 2 ≤ 2 ^ (3 * p.logScale) := by
  have h8 : 8 ≤ p.logScale := p.eight_le_logScale
  have h1B : 1 ≤ p.heavyCutoff := Nat.succ_pos _
  have hmout_le := imz_extOutLen_le p
  have hB2 : p.heavyCutoff ≤ 2 ^ p.logScale := by
    have := p.lt_two_pow_logScale; have := Nat.sqrt_le_self p.S
    dsimp only [IMZParams.heavyCutoff]; omega
  have hL2 : 64 * p.logScale ^ 2 ≤ 2 ^ (2 * p.logScale) := by
    have hpow : ∀ k : ℕ, 8 ≤ k → 8 * k ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk8 : 8 ≤ k
        · have := ih hk8; rw [pow_succ]; omega
        · have hk7 : k = 7 := by omega
          subst hk7; norm_num
    have h1 := hpow p.logScale h8
    calc 64 * p.logScale ^ 2 = (8 * p.logScale) * (8 * p.logScale) := by ring
      _ ≤ 2 ^ p.logScale * 2 ^ p.logScale := Nat.mul_le_mul h1 h1
      _ = 2 ^ (2 * p.logScale) := by rw [← pow_add, two_mul]
  have hBL1 : 1 ≤ p.heavyCutoff * p.logScale ^ 2 :=
    Nat.mul_pos h1B (Nat.one_le_pow 2 _ (by omega))
  calc p.extOutLen + 2 ≤ 48 * p.heavyCutoff * p.logScale ^ 2 + 2 := Nat.add_le_add_right hmout_le 2
    _ ≤ p.heavyCutoff * (64 * p.logScale ^ 2) := by linarith
    _ ≤ 2 ^ p.logScale * 2 ^ (2 * p.logScale) := Nat.mul_le_mul hB2 hL2
    _ = 2 ^ (3 * p.logScale) := by
        rw [← pow_add, show p.logScale + 2 * p.logScale = 3 * p.logScale by ring]

private theorem imz_leakBits_le (p : IMZParams) :
    p.leakBits ≤ 480 * p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 := by
  have h8 : 8 ≤ p.logScale := p.eight_le_logScale
  have h1B : 1 ≤ p.heavyCutoff := Nat.succ_pos _
  have hM_le := imz_lightNodeCap_le p
  have hlog_M : Nat.log 2 (p.lightNodeCap + 2) + 1 ≤ 4 * p.logScale := by
    have hB2 : p.heavyCutoff ≤ 2 ^ p.logScale := by
      have := p.lt_two_pow_logScale; have := Nat.sqrt_le_self p.S
      dsimp only [IMZParams.heavyCutoff]; omega
    have hL2 : 16 * p.logScale ≤ 2 ^ p.logScale := by
      have hpow : ∀ k : ℕ, 8 ≤ k → 16 * k ≤ 2 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk8 : 8 ≤ k
          · have := ih hk8; rw [pow_succ]; omega
          · have hk7 : k = 7 := by omega
            subst hk7; norm_num
      exact hpow p.logScale h8
    have hBL1 : 1 ≤ p.heavyCutoff * p.logScale := Nat.mul_pos h1B (by omega)
    have hM2 : p.lightNodeCap + 2 < 2 ^ (4 * p.logScale) := by
      calc p.lightNodeCap + 2 ≤ 14 * p.heavyCutoff * p.logScale + 2 := Nat.add_le_add_right hM_le 2
        _ ≤ p.heavyCutoff * (16 * p.logScale) := by linarith
        _ ≤ 2 ^ p.logScale * 2 ^ p.logScale := Nat.mul_le_mul hB2 hL2
        _ = 2 ^ (2 * p.logScale) := by rw [← pow_add, two_mul]
        _ < 2 ^ (4 * p.logScale) := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hle := Nat.log_lt_of_lt_pow (by omega) hM2
    omega
  have hBL1 : 1 ≤ p.heavyCutoff * p.logScale := Nat.mul_pos h1B (by omega)
  have h2m : 2 * p.lightNodeCap + 1 ≤ 30 * p.heavyCutoff * p.logScale := by linarith
  dsimp only [IMZParams.leakBits, IMZParams.heavyCap]
  calc 2 ^ (2 * p.sqrtLog + 2) * (2 * p.lightNodeCap + 1) * (Nat.log 2 (p.lightNodeCap + 2) + 1)
      ≤ (4 * 2 ^ (2 * p.sqrtLog)) * (30 * p.heavyCutoff * p.logScale) * (4 * p.logScale) := by
        have hpow : 2 ^ (2 * p.sqrtLog + 2) = 4 * 2 ^ (2 * p.sqrtLog) := by rw [pow_add]; ring
        rw [hpow]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h2m) hlog_M
    _ = 480 * p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 := by ring

private theorem imz_sourceLen_le (p : IMZParams) :
    p.sourceLen ≤ 700 * p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 := by
  have h8 : 8 ≤ p.logScale := p.eight_le_logScale
  have h1B : 1 ≤ p.heavyCutoff := Nat.succ_pos _
  have hmout_le := imz_extOutLen_le p
  have hleak_le := imz_leakBits_le p
  have hinv_le_pow := imz_extInvEps_le_pow p
  have hmout_pow := imz_extOutLen_add_two_le_pow p
  have hinv_pos : 1 ≤ p.extInvEps := by
    dsimp only [IMZParams.extInvEps]
    have := Nat.two_pow_pos p.numBucketsLog
    nlinarith
  have hlog_inv : Nat.log 2 p.extInvEps + 1 ≤ 3 * p.logScale + 1 :=
    Nat.add_le_add_right ((Nat.log_mono_right hinv_le_pow).trans_eq (Nat.log_pow one_lt_two _)) 1
  have hlog_prod : Nat.log 2 (p.extInvEps * p.extOutLen + 2) + 1 ≤ 6 * p.logScale + 1 := by
    have hmul2 : p.extInvEps * p.extOutLen + 2 ≤ p.extInvEps * (p.extOutLen + 2) := by
      have h2 : 2 ≤ p.extInvEps * 2 := Nat.le_mul_of_pos_left 2 hinv_pos
      rw [Nat.mul_add]
      exact Nat.add_le_add_left h2 _
    have hle : p.extInvEps * p.extOutLen + 2 ≤ 2 ^ (6 * p.logScale) := by
      calc p.extInvEps * p.extOutLen + 2
          ≤ p.extInvEps * (p.extOutLen + 2) := hmul2
        _ ≤ 2 ^ (3 * p.logScale) * 2 ^ (3 * p.logScale) := Nat.mul_le_mul hinv_le_pow hmout_pow
        _ = 2 ^ (6 * p.logScale) := by
            rw [← pow_add, show 3 * p.logScale + 3 * p.logScale = 6 * p.logScale by ring]
    exact Nat.add_le_add_right ((Nat.log_mono_right hle).trans_eq (Nat.log_pow one_lt_two _)) 1
  have h2pow : 1 ≤ 2 ^ (2 * p.sqrtLog) := Nat.two_pow_pos _
  have hBL2 : p.logScale ≤ p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 := by
    calc p.logScale ≤ p.logScale * p.logScale := Nat.le_mul_self _
      _ = 1 * 1 * p.logScale ^ 2 := by ring
      _ ≤ p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h1B h2pow)
  have h1_le : 1 ≤ p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 := le_trans (by omega) hBL2
  have hmout_2 : p.extOutLen ≤ 48 * (p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2) := by
    calc p.extOutLen ≤ 48 * p.heavyCutoff * p.logScale ^ 2 := hmout_le
      _ ≤ 48 * p.heavyCutoff * p.logScale ^ 2 * 2 ^ (2 * p.sqrtLog) :=
          Nat.le_mul_of_pos_right _ h2pow
      _ = 48 * (p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2) := by ring
  have hleak_2 : p.leakBits ≤ 480 * (p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2) :=
    hleak_le.trans_eq (by ring)
  have hsrc_sum : ∀ m_o lgP lk lgE L U : ℕ,
      m_o ≤ 48 * U → lgP ≤ 6 * L + 1 → lk ≤ 480 * U → lgE ≤ 3 * L + 1 →
      L ≤ U → 1 ≤ U →
      3 * m_o + 3 * lgP + 6 + lk + lgE + 1 ≤ 700 * U := by
    intro _ _ _ _ _ _ _ _ _ _ _ _; omega
  exact (hsrc_sum p.extOutLen (Nat.log 2 (p.extInvEps * p.extOutLen + 2) + 1) p.leakBits
    (Nat.log 2 p.extInvEps + 1) p.logScale
    (p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2)
    hmout_2 hlog_prod hleak_2 hlog_inv hBL2 h1_le).trans_eq (by ring)

private theorem imz_extSeedLen_le (p : IMZParams) :
    p.extSeedLen ≤ 28800 * p.logScale ^ 2 := by
  have h8 : 8 ≤ p.logScale := p.eight_le_logScale
  have h2s : 2 * p.sqrtLog ≤ p.logScale := p.two_mul_sqrtLog_le_logScale
  have h1B : 1 ≤ p.heavyCutoff := Nat.succ_pos _
  have hsource_le := imz_sourceLen_le p
  have hinv_le_pow := imz_extInvEps_le_pow p
  have hmout_pow := imz_extOutLen_add_two_le_pow p
  have hsrc_pow : 16 * (p.sourceLen + 1) ≤ 2 ^ (8 * p.logScale) := by
    have hB2 : p.heavyCutoff ≤ 2 ^ p.logScale := by
      have := p.lt_two_pow_logScale; have := Nat.sqrt_le_self p.S
      dsimp only [IMZParams.heavyCutoff]; omega
    have h2s_pow : 2 ^ (2 * p.sqrtLog) ≤ 2 ^ p.logScale :=
      Nat.pow_le_pow_right two_pos h2s
    have hL2 : 16 * 701 * p.logScale ^ 2 ≤ 2 ^ (6 * p.logScale) := by
      have haux : ∀ L : ℕ, 8 ≤ L → 16 * 701 * L ^ 2 ≤ 2 ^ (6 * L) := by
        intro L hL
        have hpow : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
        have h28 : 16 * 701 ≤ 2 ^ (2 * L) := by
          have : 2 ^ 14 ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right two_pos (by omega)
          omega
        calc 16 * 701 * L ^ 2 = 16 * 701 * (L * L) := by rw [sq]
          _ ≤ 2 ^ (2 * L) * (2 ^ L * 2 ^ L) :=
              Nat.mul_le_mul h28 (Nat.mul_le_mul hpow hpow)
          _ = 2 ^ (4 * L) := by rw [← pow_add, ← pow_add]; congr 1; omega
          _ ≤ 2 ^ (6 * L) := Nat.pow_le_pow_right two_pos (by omega)
      exact haux p.logScale h8
    have h1_term : 1 ≤ p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 :=
      Nat.mul_pos (Nat.mul_pos h1B (Nat.two_pow_pos _)) (Nat.one_le_pow 2 _ (by omega))
    have haux : ∀ s U : ℕ, s ≤ 700 * U → 1 ≤ U → 16 * (s + 1) ≤ 16 * 701 * U := by
      intro s U hs h1; omega
    have hsrc1 : 16 * (p.sourceLen + 1) ≤
        p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * (16 * 701 * p.logScale ^ 2) := by
      calc 16 * (p.sourceLen + 1)
          ≤ 16 * 701 * (p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2) :=
            haux p.sourceLen _ (hsource_le.trans_eq (by ring)) h1_term
        _ = p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * (16 * 701 * p.logScale ^ 2) := by ring
    calc 16 * (p.sourceLen + 1)
        ≤ p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * (16 * 701 * p.logScale ^ 2) := hsrc1
      _ ≤ 2 ^ p.logScale * 2 ^ p.logScale * 2 ^ (6 * p.logScale) :=
          Nat.mul_le_mul (Nat.mul_le_mul hB2 h2s_pow) hL2
      _ = 2 ^ (8 * p.logScale) := by
          rw [← pow_add, ← pow_add,
            show p.logScale + p.logScale + 6 * p.logScale = 8 * p.logScale by ring]
  have hinv2 : p.extInvEps ^ 2 ≤ 2 ^ (6 * p.logScale) := by
    calc p.extInvEps ^ 2 ≤ (2 ^ (3 * p.logScale)) ^ 2 := Nat.pow_le_pow_left hinv_le_pow 2
      _ = 2 ^ (6 * p.logScale) := by
          rw [← pow_mul, show 3 * p.logScale * 2 = 6 * p.logScale by ring]
  have hmout2 : p.extOutLen ^ 2 ≤ 2 ^ (6 * p.logScale) := by
    calc p.extOutLen ^ 2 ≤ (2 ^ (3 * p.logScale)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.le_trans (Nat.le_add_right _ 2) hmout_pow) 2
      _ = 2 ^ (6 * p.logScale) := by
          rw [← pow_mul, show 3 * p.logScale * 2 = 6 * p.logScale by ring]
  have hbig : 16 * (p.sourceLen + 1) * p.extInvEps ^ 2 * p.extOutLen ^ 2 ≤
      2 ^ (20 * p.logScale) := by
    calc 16 * (p.sourceLen + 1) * p.extInvEps ^ 2 * p.extOutLen ^ 2
        ≤ 2 ^ (8 * p.logScale) * 2 ^ (6 * p.logScale) * 2 ^ (6 * p.logScale) :=
          Nat.mul_le_mul (Nat.mul_le_mul hsrc_pow hinv2) hmout2
      _ = 2 ^ (20 * p.logScale) := by
          rw [← pow_add, ← pow_add,
            show 8 * p.logScale + 6 * p.logScale + 6 * p.logScale = 20 * p.logScale by ring]
  have htr : ∀ M L : ℕ, 8 ≤ L → M ≤ 2 ^ (20 * L) → 2 * 3 ^ trinomialStep M 1 ≤ 60 * L := by
    intro M L hL hM
    have h1 := trinomialDeg_le_three_mul M 1
    dsimp only [trinomialDeg] at h1
    have hclog : Nat.clog 2 (max M 2) ≤ 20 * L := by
      refine (Nat.clog_le_iff_le_pow one_lt_two).mpr (max_le hM ?_)
      have : 2 ^ 1 ≤ 2 ^ (20 * L) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    omega
  have hrs_deg_le : 2 * 3 ^ p.rsTrinStep ≤ 60 * p.logScale := htr _ p.logScale h8 hbig
  have heq : p.extSeedLen = 8 * (2 * 3 ^ p.rsTrinStep) ^ 2 := by
    dsimp only [IMZParams.extSeedLen, trevisanSeedLength, trevisanBlockSize]; ring
  rw [heq]
  calc 8 * (2 * 3 ^ p.rsTrinStep) ^ 2
      ≤ 8 * (60 * p.logScale) ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hrs_deg_le 2)
    _ = 28800 * p.logScale ^ 2 := by ring

/-- Explicit polynomial-in-`√S` and `2^{O(√log)}` upper bound on `imzSeedLength n S invEps`. -/
theorem imzSeedLength_le (n S invEps : ℕ) :
    let L := Nat.log 2 (n + S + invEps + 16) + 4
    imzSeedLength n S invEps ≤
      2 ^ 18 * (Nat.sqrt S + 1) * 2 ^ (2 * (Nat.sqrt L + 1)) * L ^ 2 := by
  let p := IMZParams.mk n S invEps
  dsimp only [imzSeedLength, IMZParams.seedLength]
  have h1B : 1 ≤ p.heavyCutoff := Nat.succ_pos _
  have hhashSeed := imz_hashSeedLen_le p
  have hsource_le := imz_sourceLen_le p
  have hextSeed_le := imz_extSeedLen_le p
  have hr_ext_le : p.numBuckets * p.extSeedLen ≤
      57600 * p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 := by
    have hQ_le : p.bucketFactor ≤ 2 ^ (2 * p.sqrtLog) :=
      Nat.pow_le_pow_right two_pos (by omega)
    calc p.numBuckets * p.extSeedLen
        ≤ (2 * (p.heavyCutoff * p.bucketFactor)) * (28800 * p.logScale ^ 2) :=
          Nat.mul_le_mul p.numBuckets_le_two_mul hextSeed_le
      _ ≤ (2 * (p.heavyCutoff * 2 ^ (2 * p.sqrtLog))) * (28800 * p.logScale ^ 2) := by
          gcongr
      _ = 57600 * p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 := by ring
  have h1pow : 1 ≤ p.heavyCutoff * 2 ^ (2 * p.sqrtLog) :=
    Nat.mul_pos h1B (Nat.two_pow_pos (2 * p.sqrtLog))
  have hhash_2 : p.hashSeedLen ≤ 36 * p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 := by
    calc p.hashSeedLen ≤ 36 * p.logScale ^ 2 := hhashSeed
      _ ≤ 36 * p.logScale ^ 2 * (p.heavyCutoff * 2 ^ (2 * p.sqrtLog)) :=
          Nat.le_mul_of_pos_right _ h1pow
      _ = 36 * p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 := by ring
  have hsum : p.hashSeedLen + p.sourceLen + p.numBuckets * p.extSeedLen ≤
      58336 * p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2 := by
    have hadd : ∀ a b c U : ℕ, a ≤ 36 * U → b ≤ 700 * U → c ≤ 57600 * U →
        a + b + c ≤ 58336 * U := by
      intro _ _ _ _ _ _ _; omega
    exact (hadd p.hashSeedLen p.sourceLen (p.numBuckets * p.extSeedLen)
      (p.heavyCutoff * 2 ^ (2 * p.sqrtLog) * p.logScale ^ 2)
      (hhash_2.trans_eq (by ring)) (hsource_le.trans_eq (by ring))
      (hr_ext_le.trans_eq (by ring))).trans_eq (by ring)
  have hconst : 58336 ≤ 2 ^ 18 := by norm_num
  exact hsum.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hconst)))

/-- **Sublinear seed length for subquadratic branching programs:**
for every `ε > 0`, polynomial inverse-error exponent `c : ℕ`, and linear slope `α > 0`, eventually
for all large `n`, `imzSeedLength n ⌊n ^ (2 - ε)⌋₊ (n ^ c) ≤ α * n` (i.e., seed length `o(n)`, so
enumerating all seeds runs in `2 ^ (o(n))` time; in fact the proof bounds the seed length by
`2 ^ 21 * n ^ (1 - min (ε / 4) (1 / 4))`). -/
theorem imzSeedLength_sublinear_of_subquadratic {ε : ℝ} (hε : 0 < ε) (c : ℕ) :
    ∀ α : ℝ, 0 < α → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (imzSeedLength n (Nat.floor ((n : ℝ) ^ (2 - ε))) (n ^ c) : ℝ) ≤ α * (n : ℝ) := by
  intro α hα
  -- Set `δ := min (ε / 4) (1 / 4) > 0`; then `√S ≤ n ^ (1 - 2 δ)`,
  -- while `2 ^ (2 √L + 2) * L ^ 2 = o(n ^ δ)`.
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_eps : 4 * δ ≤ ε := by
    have := min_le_left (ε / 4) (1 / 4)
    linarith
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  -- Use `Filter.Tendsto` of `(Real.log x) ^ k / x ^ α → 0` via standard `isLittleO_log_rpow_atTop`.
  have hlim_log : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (δ / 4))
      Filter.atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < δ / 4 by positivity)).tendsto_div_nhds_zero
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hlim_log.eventually (Iio_mem_nhds
    (show (0 : ℝ) < (δ / (16 * ((c + 4 : ℕ) : ℝ))) by positivity)))
  -- Pick `n₀` large enough that `2 ^ 21 / α ≤ n ^ δ` and `16 * (c + 4) / δ ^ 2 ≤ log₂ n`.
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hδ_pos).eventually (Filter.eventually_ge_atTop ((2 : ℝ) ^ 21 / α)))
  let M₂ : ℕ := Nat.ceil (16 * ((c + 4 : ℕ) : ℝ) / δ ^ 2) + 1
  let n₀ : ℕ := max (max (Nat.ceil X₀ + 2) (Nat.ceil N₁ + 2)) (max (2 ^ M₂) 16)
  refine ⟨n₀, fun n hn => ?_⟩
  have hn_right : max (2 ^ M₂) 16 ≤ n := le_trans (le_max_right _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn_right
  have hnM₂ : 2 ^ M₂ ≤ n := le_trans (le_max_left _ _) hn_right
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnX : X₀ ≤ (n : ℝ) := by
    have h1 : Nat.ceil X₀ ≤ n := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
      omega
    exact (Nat.le_ceil X₀).trans (by exact_mod_cast h1)
  have hnN : N₁ ≤ (n : ℝ) := by
    have h1 : Nat.ceil N₁ ≤ n := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
      omega
    exact (Nat.le_ceil N₁).trans (by exact_mod_cast h1)
  set S := Nat.floor ((n : ℝ) ^ (2 - ε))
  set L := Nat.log 2 (n + S + n ^ c + 16) + 4
  have hS_le_r : (S : ℝ) ≤ (n : ℝ) ^ (2 - ε) := Nat.floor_le (by positivity)
  have hS_le_n2 : S ≤ n ^ 2 := by
    have h1 : (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h2 : (S : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      simpa [Real.rpow_natCast] using hS_le_r.trans h1
    exact_mod_cast h2
  have hsum_le : n + S + n ^ c + 16 ≤ 4 * n ^ (c + 2) := by
    have hn_le : n ≤ n ^ (c + 2) := Nat.le_self_pow (by omega) n
    have hn2_le : n ^ 2 ≤ n ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hnc_le : n ^ c ≤ n ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h16_le : 16 ≤ n ^ (c + 2) := hn16.trans hn_le
    omega
  have hlog2_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos]
    have : ((16 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    norm_num at this ⊢
    linarith
  have hL_le : (L : ℝ) ≤ ((c + 4 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) := by
    have hlog_raw : (Nat.log 2 (n + S + n ^ c + 16) : ℝ) ≤
        ((c + 2 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) + 2 := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 (n + S + n ^ c + 16) : ℝ) ≤ 4 * (n : ℝ) ^ (c + 2 : ℕ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega)).trans hsum_le
      have h2 := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr h1
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        show Real.logb 2 4 = 2 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one one_lt_two]
          ring] at h2
      linarith
    dsimp only [L]
    push_cast at hlog_raw ⊢
    linarith
  have hlog2_eq : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h
      linarith
    nlinarith [Real.log_nonneg hn1]
  have hL_log : (L : ℝ) ≤ 2 * ((c + 4 : ℕ) : ℝ) * Real.log (n : ℝ) := by
    nlinarith
  have hlog_small : Real.log (n : ℝ) / (n : ℝ) ^ (δ / 4) < δ / (16 * ((c + 4 : ℕ) : ℝ)) :=
    hX₀ (n : ℝ) hnX
  have hL_rpow : (L : ℝ) ≤ (δ / 8) * (n : ℝ) ^ (δ / 4) := by
    have hmul : Real.log (n : ℝ) < (δ / (16 * ((c + 4 : ℕ) : ℝ))) * (n : ℝ) ^ (δ / 4) :=
      (div_lt_iff₀ (by positivity)).mp hlog_small
    have hc4_pos : (0 : ℝ) < ((c + 4 : ℕ) : ℝ) := by positivity
    calc (L : ℝ) ≤ 2 * ((c + 4 : ℕ) : ℝ) * Real.log (n : ℝ) := hL_log
      _ ≤ 2 * ((c + 4 : ℕ) : ℝ) * ((δ / (16 * ((c + 4 : ℕ) : ℝ))) * (n : ℝ) ^ (δ / 4)) := by
          gcongr
      _ = (δ / 8) * (n : ℝ) ^ (δ / 4) := by
          field_simp
          ring
  -- Bound `L ^ 2 ≤ n ^ (δ / 2)` and `2 ^ (2 * (√L + 1)) ≤ 4 * n ^ (δ / 2)`.
  have hL_sq : (L : ℝ) ^ 2 ≤ (n : ℝ) ^ (δ / 2) := by
    have h1 : (L : ℝ) ≤ (n : ℝ) ^ (δ / 4) := by
      have : δ / 8 ≤ 1 := by linarith
      nlinarith [Real.rpow_pos_of_pos hn_pos (δ / 4)]
    calc (L : ℝ) ^ 2 ≤ ((n : ℝ) ^ (δ / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = (n : ℝ) ^ (δ / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          congr 1
          ring
  have h2sqrt_le : (2 : ℝ) ^ (2 * (Nat.sqrt L + 1) : ℕ) ≤ 4 * (n : ℝ) ^ (δ / 2) := by
    have hlog2_geM : 16 * ((c + 4 : ℕ) : ℝ) / δ ^ 2 ≤ Real.logb 2 (n : ℝ) := by
      have hM : (M₂ : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos, Real.rpow_natCast]
        exact_mod_cast hnM₂
      have hceil_base := Nat.le_ceil (16 * ((c + 4 : ℕ) : ℝ) / δ ^ 2)
      have hceil : 16 * ((c + 4 : ℕ) : ℝ) / δ ^ 2 ≤ (M₂ : ℝ) :=
        hceil_base.trans (Nat.cast_le.mpr (Nat.le_succ _))
      exact hceil.trans hM
    have hsq_bound : (2 * (Nat.sqrt L : ℝ)) ^ 2 ≤ ((δ / 2) * Real.logb 2 (n : ℝ)) ^ 2 := by
      have hsqrt_sq : (Nat.sqrt L : ℝ) ^ 2 ≤ (L : ℝ) := by
        have hnat : Nat.sqrt L * Nat.sqrt L ≤ L := Nat.sqrt_le L
        have hr : ((Nat.sqrt L * Nat.sqrt L : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnat
        push_cast at hr
        nlinarith
      have hmul : 16 * ((c + 4 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) * δ ^ 2 :=
        (div_le_iff₀ (by positivity)).mp hlog2_geM
      have h4L : 4 * (L : ℝ) ≤ (δ ^ 2 / 4) * (Real.logb 2 (n : ℝ)) ^ 2 := by
        have hlog_pos : 0 ≤ Real.logb 2 (n : ℝ) := by linarith
        nlinarith [hL_le, hmul]
      nlinarith
    have hlin : (2 * (Nat.sqrt L : ℝ)) ≤ (δ / 2) * Real.logb 2 (n : ℝ) := by
      have h1 : 0 ≤ (2 * (Nat.sqrt L : ℝ)) := by positivity
      have h2 : 0 ≤ (δ / 2) * Real.logb 2 (n : ℝ) := by nlinarith
      nlinarith
    have hpow_le : (2 : ℝ) ^ (2 * Nat.sqrt L : ℕ) ≤ (n : ℝ) ^ (δ / 2) := by
      calc (2 : ℝ) ^ (2 * Nat.sqrt L : ℕ)
          = (2 : ℝ) ^ (2 * (Nat.sqrt L : ℝ)) := by
            rw [← Real.rpow_natCast]
            push_cast
            rfl
        _ ≤ (2 : ℝ) ^ ((δ / 2) * Real.logb 2 (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlin
        _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (δ / 2) := by
            rw [mul_comm, Real.rpow_mul (by norm_num)]
        _ = (n : ℝ) ^ (δ / 2) := by rw [Real.rpow_logb two_pos (by norm_num) hn_pos]
    calc (2 : ℝ) ^ (2 * (Nat.sqrt L + 1) : ℕ)
        = 4 * (2 : ℝ) ^ (2 * Nat.sqrt L : ℕ) := by
          rw [mul_add, pow_add]
          norm_num
          ring
      _ ≤ 4 * (n : ℝ) ^ (δ / 2) := by gcongr
  have hsqrtS_le : (Nat.sqrt S + 1 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 2 * δ) := by
    have hsqrt_sq : (Nat.sqrt S : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 - 2 * δ)) ^ 2 := by
      have hnat : Nat.sqrt S * Nat.sqrt S ≤ S := Nat.sqrt_le S
      have hr : (Nat.sqrt S : ℝ) ^ 2 ≤ (S : ℝ) := by
        have hcast : ((Nat.sqrt S * Nat.sqrt S : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        nlinarith
      have hexp : (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ (2 - 4 * δ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hsq : ((n : ℝ) ^ (1 - 2 * δ)) ^ 2 = (n : ℝ) ^ (2 - 4 * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1
        ring
      rw [hsq]
      exact hr.trans (hS_le_r.trans hexp)
    have hsqrt_le : (Nat.sqrt S : ℝ) ≤ (n : ℝ) ^ (1 - 2 * δ) := by
      have h1 : 0 ≤ (Nat.sqrt S : ℝ) := by positivity
      have h2 : 0 ≤ (n : ℝ) ^ (1 - 2 * δ) := by positivity
      nlinarith
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * δ) :=
      Real.one_le_rpow hn1 (by linarith)
    linarith
  have hseed_base : (imzSeedLength n S (n ^ c) : ℝ) ≤
      (2 : ℝ) ^ 18 * (Nat.sqrt S + 1 : ℝ) * (2 : ℝ) ^ (2 * (Nat.sqrt L + 1) : ℕ) * (L : ℝ) ^ 2 := by
    exact_mod_cast imzSeedLength_le n S (n ^ c)
  have hn_delta : (2 : ℝ) ^ 21 ≤ α * (n : ℝ) ^ δ := by
    have h := (div_le_iff₀ hα).mp (hN₁ (n : ℝ) hnN)
    linarith
  calc (imzSeedLength n S (n ^ c) : ℝ)
      ≤ (2 : ℝ) ^ 18 * (Nat.sqrt S + 1 : ℝ) * (2 : ℝ) ^ (2 * (Nat.sqrt L + 1) : ℕ) * (L : ℝ) ^ 2 :=
        hseed_base
    _ ≤ (2 : ℝ) ^ 18 * (2 * (n : ℝ) ^ (1 - 2 * δ)) * (4 * (n : ℝ) ^ (δ / 2)) *
          (n : ℝ) ^ (δ / 2) := by
        gcongr
    _ = (2 : ℝ) ^ 21 * ((n : ℝ) ^ (1 - 2 * δ) * (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2)) := by ring
    _ = (2 : ℝ) ^ 21 * (n : ℝ) ^ (1 - δ) := by
        congr 1
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1
        ring
    _ ≤ (α * (n : ℝ) ^ δ) * (n : ℝ) ^ (1 - δ) := by gcongr
    _ = α * (n : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hn_pos,
          show δ + (1 - δ) = (1 : ℝ) by ring, Real.rpow_one]

end IMZFooling

end Cslib.BranchingPrograms

