/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.OracleIteration
import CslibFrontier.Computability.Circuit.Boolean.Iteration.Selection
import Mathlib.Tactic.Ring

/-!
# Mass production for commuting oracle iterations

Consider the actual state transition `oracleStep F A U`: compute an address, read a fixed
Boolean table, and apply the update selected by the answer. If the two updates commute,
after `t` answers every possible state is `U false ^[t-j] (U true ^[j] x)` for some `j ≤ t`.
The exponentially many answer histories therefore merge into a quadratic grid.

The compiler prepares the whole grid with shared orbit prefixes, retaining its state wires
alongside the addresses. One mass-production circuit evaluates the table on all addresses.
A Boolean recurrence marks the single grid vertex reached at each depth, and the existing
record-selection circuit returns the corresponding final state. The proof constructs all three
parts; it assumes no decision tree, branching program, or compiler certificate from the caller.

For `q` steps, the rectangular grid has `(q + 1) ^ 2` entries. Preparing its states costs
`q * (q + 2) * s`, where each update has ordinary circuit size at most `s`. Address computation
costs `(q + 1) ^ 2 * a`. Routing costs at most `2 + 4 * q * (q + 1) + 4 * n * (q + 1)`,
where `n` is the state width. The rectangle deliberately includes unused vertices so that the
construction uses the native block layout and retained-orbit API without a second graph model.

This is an original quantitative consequence of existing Boolean mass production and the
standard merging of histories with the same update counts. It does not assert publication
priority. The result concerns nonconstant gates in nonuniform circuits, with a fixed table,
free constants, and unrestricted wiring. Commutativity is global; no injectivity or
permutation hypothesis is needed. The state width and address length are independent.

## Main results

* `Cslib.Circuits.Boolean.MassProduction.ecomplexityFrom_oracleStep_iterate_le_of_commute`:
  a quadratic-grid bound for any number of commuting adaptive oracle steps.
-/

public section

namespace Cslib.Circuits.Boolean.MassProduction

private def oracleGrid {n : ℕ} (U : Bool → BitString n → BitString n) (q : ℕ)
    (x : BitString n) (k : Fin ((q + 1) * (q + 1))) : BitString n :=
  (U false)^[(finProdFinEquiv.symm k).1.val]
    ((U true)^[(finProdFinEquiv.symm k).2.val] x)

private def oracleGridPrepare {n L : ℕ} (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n) (q : ℕ) (x : BitString n) :
    BitString (((q + 1) * (q + 1)) * n + ((q + 1) * (q + 1)) * L) :=
  Fin.append (BitString.blocksEquiv.symm (oracleGrid U q x))
    (BitString.blocksEquiv.symm (fun k => A (oracleGrid U q x k)))

private theorem complexity_oracleGridPrepare_le {n L a s : ℕ}
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n)
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    complexity interpretation (oracleGridPrepare A U q) ≤
      q * (q + 2) * s + ((q + 1) * (q + 1)) * a := by
  obtain ⟨c₀, hc₀, hs₀⟩ := complexity_le_iff.mp (hU false)
  obtain ⟨c₁, hc₁, hs₁⟩ := complexity_le_iff.mp (hU true)
  obtain ⟨ca, hca, hsa⟩ := complexity_le_iff.mp hA
  have he₀ : c₀.eval interpretation = U false := funext hc₀
  have he₁ : c₁.eval interpretation = U true := funext hc₁
  have hea : ca.eval interpretation = A := funext hca
  let gridWires : Set (BooleanFunction n) :=
    ⋃ i : Fin (q + 1), ⋃ j : Fin (q + 1),
      Set.range fun bit x => (U false)^[i.val] ((U true)^[j.val] x) bit
  have hgridBase : Synthesis interpretation (inputs n) gridWires
      (q * c₁.size + (q + 1) * (q * c₀.size)) := by
    simpa only [gridWires, he₀, he₁, id_eq] using
      Synthesis.orbitGrid (I := interpretation) (s := inputs n) c₀ c₁ id
        (fun bit => ⟨bit, rfl⟩) q q
  have hgridCost : q * c₁.size + (q + 1) * (q * c₀.size) ≤ q * (q + 2) * s := by
    calc
      _ ≤ q * s + (q + 1) * (q * s) := Nat.add_le_add
        (Nat.mul_le_mul_left q hs₁)
        (Nat.mul_le_mul_left (q + 1) (Nat.mul_le_mul_left q hs₀))
      _ = _ := by ring
  have hgrid : Synthesis interpretation (inputs n) gridWires (q * (q + 2) * s) :=
    hgridBase.mono Set.Subset.rfl Set.Subset.rfl hgridCost
  have hgridMem (k : Fin ((q + 1) * (q + 1))) (bit : Fin n) :
      (fun x => oracleGrid U q x k bit) ∈ gridWires := by
    refine Set.mem_iUnion.mpr ⟨(finProdFinEquiv.symm k).1, ?_⟩
    exact Set.mem_iUnion.mpr ⟨(finProdFinEquiv.symm k).2, bit, rfl⟩
  let addressWires := fun k : Fin ((q + 1) * (q + 1)) =>
    Set.range fun bit x => A (oracleGrid U q x k) bit
  have haddress : Synthesis interpretation (inputs n ∪ gridWires)
      (⋃ k, addressWires k) (((q + 1) * (q + 1)) * a) := by
    have hrow (k : Fin ((q + 1) * (q + 1))) :
        Synthesis interpretation (inputs n ∪ gridWires) (addressWires k) a := by
      have h : Synthesis interpretation (inputs n ∪ gridWires) (addressWires k) ca.size := by
        simpa only [hea] using
          Synthesis.circuit (I := interpretation) (s := inputs n ∪ gridWires) ca
            (fun bit x => oracleGrid U q x k bit) (fun bit => Or.inr (hgridMem k bit))
      exact h.mono Set.Subset.rfl Set.Subset.rfl hsa
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
      Synthesis.iUnion addressWires (fun _ => a) hrow
  have houtputs :
      Set.range (fun bit x => oracleGridPrepare A U q x bit) ⊆
        gridWires ∪ ⋃ k, addressWires k := by
    rintro _ ⟨bit, rfl⟩
    refine Fin.addCases (fun p => ?_) (fun p => ?_) bit
    · simp only [oracleGridPrepare, Fin.append_left, BitString.blocksEquiv_symm_apply]
      exact Or.inl (hgridMem (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    · simp only [oracleGridPrepare, Fin.append_right, BitString.blocksEquiv_symm_apply]
      exact Or.inr (Set.mem_iUnion.mpr
        ⟨(finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2, rfl⟩)
  exact complexity_le_iff.mpr
    ((hgrid.comp haddress).mono Set.Subset.rfl houtputs le_rfl).exists_circuit_outputs

private def gridWalkCount (Y : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
      let j := gridWalkCount Y t
      if Y (t - j) j then j + 1 else j

private theorem gridWalkCount_le (Y : ℕ → ℕ → Bool) (t : ℕ) :
    gridWalkCount Y t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    dsimp only [gridWalkCount]
    split <;> omega

private def gridFlags (Y : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, j => decide (j = 0)
  | t + 1, j =>
      (gridFlags Y t j && !(Y (t - j) j)) ||
        if j = 0 then false
        else gridFlags Y t (j - 1) && Y (t - (j - 1)) (j - 1)

private theorem gridFlags_eq (Y : ℕ → ℕ → Bool) (t j : ℕ) :
    gridFlags Y t j = decide (j = gridWalkCount Y t) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [gridFlags, ih, gridWalkCount]
    by_cases ha : Y (t - gridWalkCount Y t) (gridWalkCount Y t) = false
    · by_cases hj : j = gridWalkCount Y t
      · subst j
        by_cases hz : gridWalkCount Y t = 0
        · simp_all
        · have hp : gridWalkCount Y t - 1 ≠ gridWalkCount Y t := by omega
          simp_all
      · by_cases hz : j = 0
        · simp_all
        · by_cases hp : j - 1 = gridWalkCount Y t
          · simp_all
          · simp_all
    · have hb : Y (t - gridWalkCount Y t) (gridWalkCount Y t) = true :=
        Bool.eq_true_of_not_eq_false ha
      by_cases hj : j = gridWalkCount Y t
      · subst j
        have hn : gridWalkCount Y t ≠ gridWalkCount Y t + 1 := by omega
        by_cases hz : gridWalkCount Y t = 0
        · simp_all
        · have hp : gridWalkCount Y t - 1 ≠ gridWalkCount Y t := by omega
          simp_all
      · by_cases hz : j = 0
        · simp_all
        · by_cases hp : j - 1 = gridWalkCount Y t
          · have hs : j = gridWalkCount Y t + 1 := by omega
            simp_all
          · have hs : j ≠ gridWalkCount Y t + 1 := by omega
            simp_all

private def gridAnswer (q n : ℕ)
    (y : BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1)))
    (i j : ℕ) : Bool :=
  if hi : i < q + 1 then
    if hj : j < q + 1 then
      y (Fin.natAdd ((q + 1) * (q + 1) * n)
        (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)))
    else false
  else false

private def gridRecord (q n : ℕ)
    (y : BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1)))
    (j : Fin (q + 1)) : BitString n :=
  fun bit => y (Fin.castAdd ((q + 1) * (q + 1))
    (finProdFinEquiv
      (finProdFinEquiv
        (⟨q - j.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, j), bit)))

private def gridRoute (q n : ℕ) :
    BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1)) → BitString n :=
  fun y => Iteration.chooseRecord
    (fun j : Fin (q + 1) => gridFlags (gridAnswer q n y) q j.val)
    (gridRecord q n y) (fun _ => false) (q + 1)

private theorem gridRoute_spec (q n : ℕ)
    (y : BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1))) :
    gridRoute q n y = gridRecord q n y
      ⟨gridWalkCount (gridAnswer q n y) q,
        Nat.lt_succ_of_le (gridWalkCount_le _ _)⟩ := by
  let k : Fin (q + 1) :=
    ⟨gridWalkCount (gridAnswer q n y) q, Nat.lt_succ_of_le (gridWalkCount_le _ _)⟩
  obtain ⟨j, _, hj, he⟩ := Iteration.chooseRecord_spec
    (fun j : Fin (q + 1) => gridFlags (gridAnswer q n y) q j.val)
    (gridRecord q n y) (fun _ => false) (q + 1)
    ⟨k, k.isLt, by simp [gridFlags_eq, k]⟩
  have hjk : j = k := Fin.ext (of_decide_eq_true (by simpa only [gridFlags_eq] using hj))
  simpa only [gridRoute, hjk, k] using he

private theorem synthesis_gridFlags {m : ℕ} (q : ℕ)
    (Y : BitString m → ℕ → ℕ → Bool) (s : Set (BooleanFunction m))
    (hY : ∀ i ≤ q, ∀ j ≤ q, (fun x => Y x i j) ∈ s)
    (hconst : ∀ b : Bool, (fun _ : BitString m => b) ∈ s) :
    Synthesis interpretation s
      (Set.range fun j : Fin (q + 1) => fun x => gridFlags (Y x) q j.val)
      (4 * q * (q + 1)) := by
  let stages := fun t => Set.range fun j : Fin (q + 1) =>
    fun x => gridFlags (Y x) t j.val
  have hzero : stages 0 ⊆ s := by
    rintro _ ⟨j, rfl⟩
    exact hconst (decide (j.val = 0))
  have hstep (t : ℕ) (ht : t < q) :
      Synthesis interpretation (s ∪ Synthesis.stages stages t) (stages (t + 1))
        ((q + 1) * 4) := by
    let src := s ∪ Synthesis.stages stages t
    have hav (j : Fin (q + 1)) : (fun x => gridFlags (Y x) t j.val) ∈ src :=
      Or.inr (Synthesis.subset_stages stages le_rfl ⟨j, rfl⟩)
    have hanswer (i j : ℕ) (hi : i ≤ q) (hj : j ≤ q) :
        (fun x => Y x i j) ∈ src := Or.inl (hY i hi j hj)
    have hbit (j : Fin (q + 1)) :
        Synthesis interpretation src {fun x => gridFlags (Y x) (t + 1) j.val} 4 := by
      have hleft : Synthesis interpretation src
          {fun x => gridFlags (Y x) t j.val && !(Y x (t - j.val) j.val)} 2 := by
        simpa only [Nat.zero_add] using
          (Synthesis.of_mem (hav j)).and
            (Synthesis.of_mem (hanswer (t - j.val) j.val (by omega) (by omega))).not
      have hright : Synthesis interpretation src
          {fun x => if j.val = 0 then false
            else gridFlags (Y x) t (j.val - 1) && Y x (t - (j.val - 1)) (j.val - 1)} 1 := by
        by_cases hj : j.val = 0
        · simpa only [hj, ite_true] using
            (Synthesis.of_mem (show (fun _ : BitString m => false) ∈ src from
              Or.inl (hconst false))).mono Set.Subset.rfl Set.Subset.rfl (by decide : 0 ≤ 1)
        · let prev : Fin (q + 1) := ⟨j.val - 1, by omega⟩
          simpa only [hj, ite_false, prev, Nat.zero_add] using
            (Synthesis.of_mem (hav prev)).and
              (Synthesis.of_mem (hanswer (t - (j.val - 1)) (j.val - 1)
                (by omega) (by omega)))
      simpa only [gridFlags] using hleft.or hright
    simpa only [stages, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul] using
      Synthesis.family (I := interpretation) (s := src)
        (fun j : Fin (q + 1) => fun x => gridFlags (Y x) (t + 1) j.val)
        (fun _ => 4) hbit
  have h := (Synthesis.steps stages ((q + 1) * 4) q hzero hstep).mono
    Set.Subset.rfl (Synthesis.subset_stages stages le_rfl) le_rfl
  convert h using 1
  ring

private theorem complexity_gridRoute_le (q n : ℕ) :
    complexity interpretation (gridRoute q n) ≤
      2 + 4 * q * (q + 1) + 4 * n * (q + 1) := by
  let N := (q + 1) * (q + 1) * n + (q + 1) * (q + 1)
  let constants : Set (BooleanFunction N) := {fun _ => false, fun _ => true}
  let src := inputs N ∪ constants
  have hconst : Synthesis interpretation (inputs N) constants 2 := by
    simpa [constants] using
      (Synthesis.const (s := inputs N) true).union (Synthesis.const false)
  have hc (b : Bool) : (fun _ : BitString N => b) ∈ src := by
    cases b <;> simp [src, constants]
  have hY (i : ℕ) (hi : i ≤ q) (j : ℕ) (hj : j ≤ q) :
      (fun x => gridAnswer q n x i j) ∈ src := by
    simp only [gridAnswer, dite_eq_left (Nat.lt_succ_of_le hi),
      dite_eq_left (Nat.lt_succ_of_le hj)]
    exact Or.inl ⟨_, rfl⟩
  have hflags := synthesis_gridFlags q (gridAnswer q n) src hY hc
  let flags := fun x j => gridFlags (gridAnswer q n x) q (j : Fin (q + 1)).val
  let ready := src ∪ Set.range fun j : Fin (q + 1) => fun x => flags x j
  have hselect := Iteration.synthesis_chooseRecord ready flags (gridRecord q n)
    (fun _ _ => false)
    (fun j => Or.inr ⟨j, rfl⟩)
    (fun j bit => Or.inl (Or.inl ⟨_, rfl⟩))
    (fun _ => Or.inl (hc false))
  obtain ⟨c, hcomp, hsize⟩ := (hconst.trans (hflags.trans hselect)).exists_circuit_outputs
  have hcomp' : c.Computes interpretation (gridRoute q n) := hcomp
  refine (complexity_le_of_computes c hcomp').trans (hsize.trans_eq ?_)
  ring

private theorem gridWalk_oracleStep {n L : ℕ} (F : BooleanFunction L)
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n)
    (hcomm : Function.Commute (U false) (U true)) (q : ℕ) (x : BitString n)
    (Y : ℕ → ℕ → Bool)
    (hY : ∀ i ≤ q, ∀ j ≤ q, Y i j = F (A ((U false)^[i] ((U true)^[j] x)))) :
    (U false)^[q - gridWalkCount Y q] ((U true)^[gridWalkCount Y q] x) =
      (oracleStep F A U)^[q] x := by
  have h (t : ℕ) : t ≤ q →
      (U false)^[t - gridWalkCount Y t] ((U true)^[gridWalkCount Y t] x) =
        (oracleStep F A U)^[t] x := by
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hc := gridWalkCount_le Y t
      have ih' := ih (by omega)
      have ha : Y (t - gridWalkCount Y t) (gridWalkCount Y t) =
          F (A ((oracleStep F A U)^[t] x)) := by
        rw [hY (t - gridWalkCount Y t) (by omega) (gridWalkCount Y t) (by omega), ih']
      cases hb : Y (t - gridWalkCount Y t) (gridWalkCount Y t) with
      | false =>
        have hfalse : F (A ((oracleStep F A U)^[t] x)) = false := ha.symm.trans hb
        simp only [gridWalkCount, hb, Bool.false_eq_true, ite_false]
        calc
          _ = U false ((U false)^[t - gridWalkCount Y t]
              ((U true)^[gridWalkCount Y t] x)) := by
            rw [show t + 1 - gridWalkCount Y t = (t - gridWalkCount Y t) + 1 by omega,
              Function.iterate_succ_apply']
          _ = U false ((oracleStep F A U)^[t] x) := congrArg (U false) ih'
          _ = (oracleStep F A U)^[t + 1] x := by
            rw [Function.iterate_succ_apply', oracleStep, hfalse]
      | true =>
        have htrue : F (A ((oracleStep F A U)^[t] x)) = true := ha.symm.trans hb
        simp only [gridWalkCount, hb, ite_true, Nat.add_sub_add_right]
        calc
          _ = (U false)^[t - gridWalkCount Y t]
              (U true ((U true)^[gridWalkCount Y t] x)) := by
            rw [Function.iterate_succ_apply']
          _ = U true ((U false)^[t - gridWalkCount Y t]
              ((U true)^[gridWalkCount Y t] x)) :=
            (hcomm.iterate_left (t - gridWalkCount Y t)) _
          _ = U true ((oracleStep F A U)^[t] x) := congrArg (U true) ih'
          _ = (oracleStep F A U)^[t + 1] x := by
            rw [Function.iterate_succ_apply', oracleStep, htrue]
  exact h q le_rfl

private theorem gridRoute_oracleStep {n L : ℕ} (F : BooleanFunction L)
    (A : BitString n → BitString L) (U : Bool → BitString n → BitString n)
    (hcomm : Function.Commute (U false) (U true)) (q : ℕ) (x : BitString n)
    (y : BitString ((q + 1) * (q + 1) * n + (q + 1) * (q + 1)))
    (hstates : ∀ (i j : Fin (q + 1)) (bit : Fin n),
      y (Fin.castAdd ((q + 1) * (q + 1))
        (finProdFinEquiv (finProdFinEquiv (i, j), bit))) =
          ((U false)^[i.val] ((U true)^[j.val] x)) bit)
    (hanswers : ∀ i j : Fin (q + 1),
      y (Fin.natAdd ((q + 1) * (q + 1) * n) (finProdFinEquiv (i, j))) =
        F (A ((U false)^[i.val] ((U true)^[j.val] x)))) :
    gridRoute q n y = (oracleStep F A U)^[q] x := by
  rw [gridRoute_spec]
  calc
    _ = (U false)^[q - gridWalkCount (gridAnswer q n y) q]
        ((U true)^[gridWalkCount (gridAnswer q n y) q] x) := by
      funext bit
      exact hstates _ _ bit
    _ = _ := gridWalk_oracleStep F A U hcomm q x (gridAnswer q n y) fun i hi j hj => by
      simp only [gridAnswer, dite_eq_left (Nat.lt_succ_of_le hi),
        dite_eq_left (Nat.lt_succ_of_le hj)]
      exact hanswers _ _


/-- Compile `q` actual adaptive queries using a quadratic batch when the two state updates
commute on every state. The proof shares all ordinary state prefixes, evaluates one batch of
fixed-table queries, and routes to the actual final state. The address and update budgets count
all gates; the conclusion charges only nonconstant gates. -/
theorem ecomplexityFrom_oracleStep_iterate_le_of_commute {n L a s : ℕ}
    (F : BooleanFunction L) (A : BitString n → BitString L)
    (U : Bool → BitString n → BitString n)
    (hcomm : Function.Commute (U false) (U true))
    (hA : complexity interpretation A ≤ a)
    (hU : ∀ b, complexity interpretation (U b) ≤ s) (q : ℕ) :
    ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q] id ≤
      massComplexity F ((q + 1) * (q + 1)) +
        (q * (q + 2) * s + (q + 1) * (q + 1) * a +
          (2 + 4 * q * (q + 1) + 4 * n * (q + 1)) : ℕ) := by
  have heval (x : BitString n) :
      gridRoute q n (Fin.append
        (oracleGridPrepare A U q x ∘ Fin.castAdd ((q + 1) * (q + 1) * L))
        (directProduct F ((q + 1) * (q + 1))
          (oracleGridPrepare A U q x ∘ Fin.natAdd ((q + 1) * (q + 1) * n)))) =
        (oracleStep F A U)^[q] x := by
    apply gridRoute_oracleStep F A U hcomm q x
    · intro i j bit
      simp only [oracleGridPrepare, Function.comp_def, Fin.append_left,
        BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, oracleGrid]
    · intro i j
      simp only [Fin.append_right, directProduct]
      congr 1
      funext bit
      simp only [BitString.block_apply, Function.comp_def, oracleGridPrepare,
        Fin.append_right, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, oracleGrid]
  have h := ecomplexityFrom_table_le F (oracleGridPrepare A U q) (gridRoute q n)
  simp only [heval] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact_mod_cast Nat.add_le_add (complexity_oracleGridPrepare_le A U hA hU q)
    (complexity_gridRoute_le q n)

end Cslib.Circuits.Boolean.MassProduction
