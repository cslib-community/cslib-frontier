/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Defs
import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Algebra
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.FieldTheory.Finite.Basic

/-!
# Internal online-echelon functional model and ghost-basis invariants

Internal online row-echelon functional model (`EchelonState`, `reduceRowNat`, `insertRowNat`,
`accumGroupNat`, `processGroupNat`, `processLayerNat`), binary modular exponentiation
(`modPowAux`), canonical echelon invariant (`EchelonShape`), pivot-count monotonicity
(`pivotCount`), and ghost-basis invariant (`GhostBasisInv`) for
`Cslib.Algorithms.WordRAM.ROABP`.

Imported privately by `Compression`, `Subroutines`, `Execution`, `PolyTime`, and
`SparseRazShpilka` so none of these internal structures or lemmas enter
`CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka`'s public API.

## Implementation notes

* `EchelonState w` bundles the active-pivot indicator `has : Fin w → ℕ` and basis matrix
  `mat : Matrix (Fin w) (Fin w) ℕ`, replacing anonymous pairs `(has, U)`.
* `GroupedCellTerm.InBounds`, `GroupedCellTerm.Valid`, `EchelonShape`, `ReduceRowSpec`,
  `GhostBasis`, and `GhostBasisInv` are documented `Prop`-valued `structure`s so proofs access
  invariants by field name rather than positional conjunction projections.
-/

public section

namespace Cslib.Algorithms.WordRAM.ROABP.Internal

open Cslib.Algorithms.WordRAM.ROABP MvPolynomial

/-! ## Grouped cell terms and echelon state -/

/-- A state-compressed, residue-reduced sparse term within a single active-exponent group. -/
structure GroupedCellTerm where
  /-- Compressed source state index `< effWidth`. -/
  row : ℕ
  /-- Compressed target state index `< effWidth`. -/
  col : ℕ
  /-- Reduced residue coefficient `< modulus`. -/
  coeff : ℕ
  deriving DecidableEq, Repr

/-- Index bounds for a grouped cell term against effective width `w`. -/
structure GroupedCellTerm.InBounds (w : ℕ) (t : GroupedCellTerm) : Prop where
  /-- Compressed source state index lies below `w`. -/
  row_lt : t.row < w
  /-- Compressed target state index lies below `w`. -/
  col_lt : t.col < w

/-- Full validity of a grouped cell term against effective width `w` and modulus `p`. -/
structure GroupedCellTerm.Valid (w p : ℕ) (t : GroupedCellTerm) : Prop extends t.InBounds w where
  /-- Reduced residue coefficient lies below `p`. -/
  coeff_lt : t.coeff < p

/-- Compressed layer list of grouped terms by distinct active exponent. -/
@[expose] def groupedLayerTerms (p : ℕ) (states : List ℕ) (terms : List SparseNatCellTerm) :
    List (List GroupedCellTerm) :=
  (layerActiveExps terms).map fun e =>
    (terms.filter fun t => decide (t.exp = e)).map fun t =>
      { row := states.idxOf t.row, col := states.idxOf t.col, coeff := t.coeff % p }

/-- Online row-echelon basis state `(has, mat)` of width `w` over `ℕ` (residues modulo `p`). -/
structure EchelonState (w : ℕ) where
  /-- Pivot presence indicator (`1` if column `c` has a pivot row, `0` otherwise). -/
  has : Fin w → ℕ
  /-- Row-echelon matrix whose active row `c` has leading `1` in column `c`. -/
  mat : Matrix (Fin w) (Fin w) ℕ

/-- Empty echelon basis with no active pivots. -/
@[expose] def EchelonState.zero (w : ℕ) : EchelonState w where
  has _ := 0
  mat := 0

/-- Initial echelon basis for `e_src`: pivot at `src` with row `e_src`. -/
@[expose] def EchelonState.init (w src : ℕ) : EchelonState w where
  has c := if c.val = src then 1 else 0
  mat := Matrix.of fun i j => if i.val = src ∧ j.val = src then 1 else 0

/-! ## Binary modular exponentiation -/

/-- Binary modular exponentiation `res * base ^ exp % p` matching the WordRAM loop. -/
@[expose] def modPowAux (p : ℕ) (base exp res : ℕ) : ℕ :=
  if exp = 0 then res
  else
    let res' := if exp &&& 1 = 1 then (res * base) % p else res
    modPowAux p ((base * base) % p) (exp >>> 1) res'
termination_by exp
decreasing_by
  simp only [Nat.shiftRight_eq_div_pow, pow_one]
  omega

theorem modPowAux_eq {p : ℕ} (hp : 1 < p) :
    ∀ (exp base res : ℕ), res < p →
      modPowAux p base exp res = (res * base ^ exp) % p := by
  intro exp
  induction exp using Nat.strong_induction_on with
  | _ exp ih =>
    intro base res hres
    rw [modPowAux]
    by_cases h0 : exp = 0
    · subst h0
      simpa using (Nat.mod_eq_of_lt hres).symm
    · simp only [h0, ↓reduceIte]
      have hhalf : exp >>> 1 < exp := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one]
        omega
      have hbit : exp &&& 1 = exp % 2 := Nat.and_one_is_mod exp
      have hdiv : exp >>> 1 = exp / 2 := by simp [Nat.shiftRight_eq_div_pow]
      set res' := if exp &&& 1 = 1 then (res * base) % p else res
      have hres' : res' < p := by
        dsimp only [res']
        split_ifs
        · exact Nat.mod_lt _ (by omega)
        · exact hres
      change modPowAux p (base * base % p) (exp >>> 1) res' = res * base ^ exp % p
      rw [ih (exp >>> 1) hhalf ((base * base) % p) res' hres', ← ZMod.natCast_eq_natCast_iff']
      have hexp : exp = 2 * (exp / 2) + exp % 2 := (Nat.div_add_mod exp 2).symm
      dsimp only [res']
      rw [hbit, hdiv]
      rcases Nat.mod_two_eq_zero_or_one exp with he | ho
      · simp only [he, Nat.zero_ne_one, ↓reduceIte, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow]
        conv_rhs => rw [hexp, he, add_zero, mul_comm 2, pow_mul, sq]
        ring
      · simp only [ho, ↓reduceIte, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow]
        conv_rhs => rw [hexp, ho, pow_succ, mul_comm 2, pow_mul, sq]
        ring

theorem modPowAux_lt {p : ℕ} (hp : 1 < p) (base exp res : ℕ) (hres : res < p) :
    modPowAux p base exp res < p := by
  rw [modPowAux_eq hp exp base res hres]
  exact Nat.mod_lt _ (by omega)

theorem zmod_mul_modPowAux_eq_one {p a : ℕ} (hprime : p.Prime)
    (ha0 : 0 < a) (hap : a < p) :
    (a : ZMod p) * ((modPowAux p a (p - 2) 1 : ℕ) : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hprime⟩
  have hp1 : 1 < p := hprime.one_lt
  rw [modPowAux_eq hp1 (p - 2) a 1 hp1, one_mul, ZMod.natCast_mod, Nat.cast_pow]
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h
    exact (Nat.le_of_dvd ha0 hdvd).not_gt hap
  have hexp : p - 2 + 1 = p - 1 := by
    have := hprime.two_le
    omega
  rw [← pow_succ', hexp]
  simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (a : ZMod p) ha_ne

/-! ## Pure functional model of online-echelon sparse Raz–Shpilka -/

/-- One pivot-elimination step reducing `row` by pivot row `c` of `st`. -/
@[expose] def reduceRowStep (p : ℕ) {w : ℕ} (st : EchelonState w)
    (row : Fin w → ℕ) (c : Fin w) : Fin w → ℕ :=
  if st.has c = 1 then
    let factor := row c
    let negF := (p - factor) % p
    fun j => (row j + negF * st.mat c j) % p
  else row

/-- Reduce a row vector against all existing pivot rows in `st` in column order. -/
@[expose] def reduceRowNat (p : ℕ) {w : ℕ} (st : EchelonState w)
    (row : Fin w → ℕ) : Fin w → ℕ :=
  (List.finRange w).foldl (reduceRowStep p st) row

/-- First nonzero coordinate of `row`, if any. -/
@[expose] def firstNonzero? (w : ℕ) (row : Fin w → ℕ) : Option (Fin w) :=
  (List.finRange w).find? fun c => decide (row c ≠ 0)

/-- Insert one row into the online row-echelon basis `st` modulo `p`. -/
@[expose] def insertRowNat (p : ℕ) {w : ℕ} (st : EchelonState w)
    (row : Fin w → ℕ) : EchelonState w :=
  let r := reduceRowNat p st row
  match firstNonzero? w r with
  | none => st
  | some piv =>
    let inv := modPowAux p (r piv) (p - 2) 1
    { has := Function.update st.has piv 1
      mat := Matrix.of fun i j => if i = piv then (r j * inv) % p else st.mat i j }

/-- Accumulate `W = currU * C_{r, g} (mod p)` from the grouped sparse terms of one
exponent group. -/
@[expose] def accumGroupNat (p : ℕ) {w : ℕ} (currU : Matrix (Fin w) (Fin w) ℕ)
    (terms : List GroupedCellTerm) : Matrix (Fin w) (Fin w) ℕ :=
  terms.foldl (fun W t =>
    Matrix.of fun u j =>
      if t.col = j.val then
        if hrow : t.row < w then
          (W u j + (currU u ⟨t.row, hrow⟩ * t.coeff) % p) % p
        else W u j
      else W u j) 0

/-- Insert all `w` rows of `W` into `st` in index order. -/
@[expose] def insertAllRowsNat (p : ℕ) {w : ℕ} (W : Matrix (Fin w) (Fin w) ℕ)
    (st : EchelonState w) : EchelonState w :=
  (List.finRange w).foldl (fun s u => insertRowNat p s (fun j => W u j)) st

/-- Process one exponent group of a layer: form `W` and insert all `w` rows into `nextState`. -/
@[expose] def processGroupNat (p : ℕ) {w : ℕ} (currU : Matrix (Fin w) (Fin w) ℕ)
    (nextState : EchelonState w) (terms : List GroupedCellTerm) : EchelonState w :=
  insertAllRowsNat p (accumGroupNat p currU terms) nextState

/-- Process one complete layer by folding `processGroupNat` over its exponent groups. -/
@[expose] def processLayerNat (p : ℕ) {w : ℕ} (currState : EchelonState w)
    (groups : List (List GroupedCellTerm)) : EchelonState w :=
  groups.foldl (processGroupNat p currState.mat) (EchelonState.zero w)

/-- Internal functional online-echelon PIT decider over active-state-compressed, exponent-grouped
layers. Exported opaquely as `Cslib.Algorithms.WordRAM.ROABP.sparseRazShpilkaDecide`. -/
@[expose] def echelonDecide (inst : ModSparseROABP) : Bool :=
  let states := inst.activeStates
  let w := states.length
  let src' := states.idxOf inst.src
  let snk' := states.idxOf inst.snk
  let groupsList := inst.layers.map (groupedLayerTerms inst.modulus states)
  let finalState := groupsList.foldl (processLayerNat inst.modulus) (EchelonState.init w src')
  (List.finRange w).all fun u =>
    if hsnk : snk' < w then decide (finalState.mat u ⟨snk', hsnk⟩ = 0) else true

/-! ## Echelon shape, pivot counts, and row-reduction correctness -/

section EchelonInvariants

variable {p w : ℕ}

/-- Structural echelon-basis invariant over `ZMod p` for `st : EchelonState w`. -/
structure EchelonShape (p : ℕ) {w : ℕ} (st : EchelonState w) : Prop where
  /-- Each indicator entry is `0` or `1`. -/
  has_le : ∀ c, st.has c ≤ 1
  /-- Every matrix entry is a canonical residue `< p`. -/
  mat_lt : ∀ i j, st.mat i j < p
  /-- Every active pivot row has `1` on the diagonal. -/
  diag_one : ∀ c, st.has c = 1 → st.mat c c = 1
  /-- Every active pivot row vanishes strictly left of its pivot column. -/
  lower_zero : ∀ c, st.has c = 1 → ∀ j : Fin w, j.val < c.val → st.mat c j = 0
  /-- Every inactive row is identically zero. -/
  inactive_zero : ∀ c, st.has c = 0 → ∀ j : Fin w, st.mat c j = 0

/-- Number of active pivot rows in `has`. -/
@[expose] def pivotCount {w : ℕ} (has : Fin w → ℕ) : ℕ :=
  (Finset.univ.filter fun c : Fin w => has c = 1).card

theorem pivotCount_le (has : Fin w → ℕ) : pivotCount has ≤ w := by
  unfold pivotCount
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin w)) (fun c => has c = 1)

theorem pivotCount_update_one {has : Fin w → ℕ} {piv : Fin w} (h0 : has piv = 0) :
    pivotCount (Function.update has piv 1) = pivotCount has + 1 := by
  have hmem : piv ∉ Finset.univ.filter fun c : Fin w => has c = 1 := by simp [h0]
  have heq : (Finset.univ.filter fun c : Fin w => Function.update has piv 1 c = 1) =
      insert piv (Finset.univ.filter fun c : Fin w => has c = 1) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hcp : c = piv
    · subst hcp
      simp
    · simp [hcp]
  rw [pivotCount, heq, Finset.card_insert_of_notMem hmem, pivotCount]

theorem echelonShape_zero (hp : 0 < p) : EchelonShape p (EchelonState.zero w) where
  has_le _ := Nat.zero_le 1
  mat_lt _ _ := hp
  diag_one _ h := by simp [EchelonState.zero] at h
  lower_zero _ h := by simp [EchelonState.zero] at h
  inactive_zero _ _ _ := rfl

theorem echelonShape_init (hp1 : 1 < p) (src : ℕ) :
    EchelonShape p (EchelonState.init w src) where
  has_le c := by
    dsimp only [EchelonState.init]
    split_ifs <;> omega
  mat_lt i j := by
    dsimp only [EchelonState.init, Matrix.of_apply]
    split_ifs <;> omega
  diag_one c hc := by
    dsimp only [EchelonState.init] at hc ⊢
    have hcs : c.val = src := by
      by_cases h : c.val = src
      · exact h
      · simp [h] at hc
    simp [hcs]
  lower_zero c hc j hj := by
    dsimp only [EchelonState.init] at hc ⊢
    have hcs : c.val = src := by
      by_cases h : c.val = src
      · exact h
      · simp [h] at hc
    have hne : j.val ≠ src := by omega
    simp [hne]
  inactive_zero c hc j := by
    dsimp only [EchelonState.init] at hc ⊢
    have hne : c.val ≠ src := fun h => by simp [h] at hc
    simp [hne]

theorem reduceRowStep_lt {st : EchelonState w}
    {row : Fin w → ℕ} (hrow : ∀ j, row j < p) (c : Fin w) :
    ∀ j, reduceRowStep p st row c j < p := by
  intro j
  unfold reduceRowStep
  split_ifs
  · exact Nat.mod_lt _ (Nat.zero_lt_of_lt (hrow c))
  · exact hrow j

/-- Postcondition for reducing `row` against the first `k` pivot columns of `st`. -/
structure ReduceRowSpec (p : ℕ) {w : ℕ} (st : EchelonState w)
    (row r : Fin w → ℕ) (k : ℕ) : Prop where
  /-- Every entry of the reduced row lies below `p`. -/
  lt : ∀ j, r j < p
  /-- Active pivot columns below `k` have been eliminated. -/
  zero_active : ∀ c : Fin w, c.val < k → st.has c = 1 → r c = 0
  /-- `row` equals `r` plus a linear combination of active pivot rows below `k`. -/
  exists_comb : ∃ lam : Fin w → ZMod p,
    (∀ c, (c.val ≥ k ∨ st.has c = 0) → lam c = 0) ∧
    ∀ j : Fin w, (row j : ZMod p) =
      (r j : ZMod p) + ∑ c : Fin w, lam c * (st.mat c j : ZMod p)

private theorem reduceRowStep_self_zero {st : EchelonState w}
    (hsh : EchelonShape p st) {r₀ : Fin w → ℕ} (hr_lt : ∀ j, r₀ j < p)
    {c₀ : Fin w} (hc0 : st.has c₀ = 1) :
    reduceRowStep p st r₀ c₀ c₀ = 0 := by
  simp only [reduceRowStep, hc0, ↓reduceIte, hsh.diag_one c₀ hc0, mul_one]
  by_cases hrz : r₀ c₀ = 0
  · simp [hrz]
  · have hlt : r₀ c₀ < p := hr_lt c₀
    have hmod : (p - r₀ c₀) % p = p - r₀ c₀ := Nat.mod_eq_of_lt (by omega)
    have hsum : r₀ c₀ + (p - r₀ c₀) = p := Nat.add_sub_of_le hlt.le
    rw [hmod, hsum, Nat.mod_self]

private theorem reduceRowStep_cast_zmod {st : EchelonState w} {r₀ : Fin w → ℕ}
    (hr_lt : ∀ j, r₀ j < p) {c₀ : Fin w} (hc0 : st.has c₀ = 1) (j : Fin w) :
    (reduceRowStep p st r₀ c₀ j : ZMod p) =
      (r₀ j : ZMod p) - (r₀ c₀ : ZMod p) * (st.mat c₀ j : ZMod p) := by
  simp only [reduceRowStep, hc0, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  rw [Nat.cast_sub (hr_lt c₀).le, ZMod.natCast_self, zero_sub]
  ring

private theorem sum_update_mul_mat {st : EchelonState w} {lam : Fin w → ZMod p}
    {c₀ : Fin w} (hlam0 : lam c₀ = 0) (v : ZMod p) (j : Fin w) :
    (∑ c : Fin w, Function.update lam c₀ v c * (st.mat c j : ZMod p)) =
      v * (st.mat c₀ j : ZMod p) + ∑ c : Fin w, lam c * (st.mat c j : ZMod p) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), Function.update_self]
  conv_rhs =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), hlam0, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]

private theorem foldl_reduceRowStep_spec {st : EchelonState w}
    (hsh : EchelonShape p st) {row : Fin w → ℕ} (hrow : ∀ j, row j < p) :
    ∀ k ≤ w,
      ReduceRowSpec p st row (((List.finRange w).take k).foldl (reduceRowStep p st) row) k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨hrow, fun c hc => absurd hc (Nat.not_lt_zero _),
      ⟨fun _ => 0, fun _ _ => rfl, fun j => by simp⟩⟩
  | succ k ih =>
    intro hk
    have hklt : k < w := by omega
    obtain ⟨hr_lt, hr_zero, lam, hlam_supp, hlam_eq⟩ := ih (Nat.le_of_succ_le hk)
    let c₀ : Fin w := ⟨k, hklt⟩
    have htake : (List.finRange w).take (k + 1) = (List.finRange w).take k ++ [c₀] := by
      rw [List.take_succ_eq_append_getElem (by simp [hklt])]
      simp [c₀]
    set r₀ := ((List.finRange w).take k).foldl (reduceRowStep p st) row
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change ReduceRowSpec p st row (reduceRowStep p st r₀ c₀) (k + 1)
    -- Verify residue bounds, elimination of active columns `< k + 1`, and updated combination.
    refine ⟨reduceRowStep_lt hr_lt c₀, ?_, ?_⟩
    · intro c hc hhas
      by_cases hc0 : st.has c₀ = 1
      · by_cases hcc : c = c₀
        · subst hcc
          exact reduceRowStep_self_zero hsh hr_lt hc0
        · have hclt : c.val < k := by
            have : c.val ≠ k := fun h => hcc (Fin.ext h)
            omega
          simp [reduceRowStep, hc0, hr_zero c hclt hhas, hsh.lower_zero c₀ hc0 c hclt]
      · have hclt : c.val < k := by
          have : c.val ≠ k := fun h => hc0 ((Fin.ext h.symm : c₀ = c) ▸ hhas)
          omega
        simp [reduceRowStep, hc0, hr_zero c hclt hhas]
    · by_cases hc0 : st.has c₀ = 1
      · refine ⟨Function.update lam c₀ (r₀ c₀ : ZMod p), ?_, fun j => ?_⟩
        · intro c hc
          by_cases hcc : c = c₀
          · subst hcc
            rcases hc with hge | hz
            · exact absurd (Nat.lt_succ_self k) (Nat.not_lt.mpr hge)
            · omega
          · rw [Function.update_of_ne hcc]
            apply hlam_supp
            rcases hc with hge | hz
            · exact Or.inl (by omega)
            · exact Or.inr hz
        · rw [hlam_eq j, reduceRowStep_cast_zmod hr_lt hc0 j,
            sum_update_mul_mat (hlam_supp c₀ (Or.inl le_rfl))]
          ring
      · refine ⟨lam, fun c hc => hlam_supp c ?_, fun j => ?_⟩
        · rcases hc with hge | hz
          · by_cases hcc : c = c₀
            · subst hcc
              exact Or.inl le_rfl
            · exact Or.inl (by omega)
          · exact Or.inr hz
        · simp only [reduceRowStep, hc0, ↓reduceIte]
          exact hlam_eq j

theorem reduceRowNat_spec {st : EchelonState w}
    (hsh : EchelonShape p st) {row : Fin w → ℕ} (hrow : ∀ j, row j < p) :
    ReduceRowSpec p st row (reduceRowNat p st row) w := by
  have h := foldl_reduceRowStep_spec hsh hrow w le_rfl
  have htake : (List.finRange w).take w = List.finRange w := List.take_of_length_le (by simp)
  simpa only [reduceRowNat, htake] using h

theorem firstNonzero?_eq_none_iff (r : Fin w → ℕ) :
    firstNonzero? w r = none ↔ ∀ j : Fin w, r j = 0 := by
  simp only [firstNonzero?, List.find?_eq_none, List.mem_finRange, true_implies,
    decide_eq_true_eq, not_not]

theorem firstNonzero?_eq_some_spec {r : Fin w → ℕ} {piv : Fin w}
    (h : firstNonzero? w r = some piv) :
    r piv ≠ 0 ∧ ∀ j : Fin w, j.val < piv.val → r j = 0 := by
  unfold firstNonzero? at h
  obtain ⟨h1, pfx, sfx, heq, hfalse⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨of_decide_eq_true h1, fun j hj => ?_⟩
  by_contra hne
  have hjmem : j ∈ pfx := by
    have hjfin : j ∈ List.finRange w := List.mem_finRange j
    rw [heq] at hjfin
    simp only [List.mem_append, List.mem_cons] at hjfin
    rcases hjfin with hjp | rfl | hjs
    · exact hjp
    · omega
    · have hpfx_len : pfx.length = piv.val := by
        have hlt : pfx.length < (List.finRange w).length := by
          rw [heq]
          simp
        have hget' : (List.finRange w)[pfx.length]'hlt = piv := by simp [heq]
        simp only [List.getElem_finRange] at hget'
        exact congrArg Fin.val hget'
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hjs
      have hlt2 : pfx.length + 1 + idx < (List.finRange w).length := by
        rw [heq]
        simp
        omega
      have hget2 : (List.finRange w)[pfx.length + 1 + idx]'hlt2 = j := by
        have hidx_bound : pfx.length + 1 + idx < (pfx ++ piv :: sfx).length := by
          simp
          omega
        have hget_app : (pfx ++ piv :: sfx)[pfx.length + 1 + idx]'hidx_bound = sfx[idx] := by
          rw [List.getElem_append_right (by omega)]
          have hsub : pfx.length + 1 + idx - pfx.length = idx + 1 := by omega
          simp [hsub]
        simpa [heq, hidx_eq] using hget_app
      simp only [List.getElem_finRange] at hget2
      have hval : pfx.length + 1 + idx = j.val := congrArg Fin.val hget2
      omega
  exact hne (by simpa using hfalse j hjmem)

theorem echelonShape_insertPivot (hprime : p.Prime) {st : EchelonState w}
    (hsh : EchelonShape p st) {r : Fin w → ℕ} {piv : Fin w} (hr_lt : ∀ j, r j < p)
    (hrpiv_ne : r piv ≠ 0) (hr_before : ∀ j < piv, r j = 0) :
    EchelonShape p
      { has := Function.update st.has piv 1
        mat := Matrix.of fun i j =>
          if i = piv then (r j * modPowAux p (r piv) (p - 2) 1) % p else st.mat i j } := by
  have hp1 : 1 < p := hprime.one_lt
  have hinv_mul : (r piv : ZMod p) * (modPowAux p (r piv) (p - 2) 1 : ZMod p) = 1 :=
    zmod_mul_modPowAux_eq_one hprime (Nat.pos_of_ne_zero hrpiv_ne) (hr_lt piv)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : c = piv
    · rw [hc]
      simp
    · simpa [Function.update_of_ne hc] using hsh.has_le c
  · intro i j
    simp only [Matrix.of_apply]
    split_ifs
    · exact Nat.mod_lt _ hprime.pos
    · exact hsh.mat_lt i j
  · intro c hc
    by_cases hcp : c = piv
    · subst hcp
      simp only [Matrix.of_apply, ↓reduceIte]
      have h1 : ((r c * modPowAux p (r c) (p - 2) 1 % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] using hinv_mul
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
      rw [Nat.mod_mod, Nat.mod_eq_of_lt hp1] at hmod
      exact hmod
    · simp only [Function.update_of_ne hcp] at hc
      simp only [Matrix.of_apply, hcp, ↓reduceIte]
      exact hsh.diag_one c hc
  · intro c hc j hj
    by_cases hcp : c = piv
    · subst hcp
      simp only [Matrix.of_apply, ↓reduceIte, hr_before j hj, zero_mul, Nat.zero_mod]
    · simp only [Function.update_of_ne hcp] at hc
      simp only [Matrix.of_apply, hcp, ↓reduceIte]
      exact hsh.lower_zero c hc j hj
  · intro c hc j
    dsimp only at hc ⊢
    have hcp : c ≠ piv := fun h => by
      rw [h, Function.update_self] at hc
      exact Nat.one_ne_zero hc
    simp only [Function.update_of_ne hcp] at hc
    simp only [Matrix.of_apply, hcp, ↓reduceIte]
    exact hsh.inactive_zero c hc j

theorem echelonShape_insertRowNat (hprime : p.Prime) {st : EchelonState w}
    (hsh : EchelonShape p st) {row : Fin w → ℕ} (hrow : ∀ j, row j < p) :
    EchelonShape p (insertRowNat p st row) ∧
    pivotCount st.has ≤ pivotCount (insertRowNat p st row).has ∧
    (match firstNonzero? w (reduceRowNat p st row) with
      | none => pivotCount (insertRowNat p st row).has = pivotCount st.has
      | some _ => pivotCount (insertRowNat p st row).has = pivotCount st.has + 1) := by
  obtain ⟨hr_lt, hr_zero, _⟩ := reduceRowNat_spec hsh hrow
  set r := reduceRowNat p st row
  cases hfn : firstNonzero? w r with
  | none =>
    dsimp only [insertRowNat]
    rw [hfn]
    exact ⟨hsh, le_rfl, rfl⟩
  | some piv =>
    obtain ⟨hrpiv_ne, hr_before⟩ := firstNonzero?_eq_some_spec hfn
    have hpiv0 : st.has piv = 0 := by
      have hle := hsh.has_le piv
      by_contra hne
      exact hrpiv_ne (hr_zero piv piv.isLt (by omega))
    have hcnt := pivotCount_update_one hpiv0
    dsimp only [insertRowNat]
    rw [hfn]
    dsimp only
    exact ⟨echelonShape_insertPivot hprime hsh hr_lt hrpiv_ne hr_before, by omega, hcnt⟩

theorem echelonShape_foldl_insertRowNat (hprime : p.Prime)
    {W : Matrix (Fin w) (Fin w) ℕ} (hW_lt : ∀ u j, W u j < p)
    (us : List (Fin w)) {st : EchelonState w} (hsh : EchelonShape p st) :
    EchelonShape p (us.foldl (fun s u => insertRowNat p s (fun j => W u j)) st) ∧
      pivotCount st.has ≤
        pivotCount (us.foldl (fun s u => insertRowNat p s (fun j => W u j)) st).has := by
  induction us generalizing st with
  | nil => exact ⟨hsh, le_rfl⟩
  | cons u us ih =>
    obtain ⟨hsh', hle', _⟩ := echelonShape_insertRowNat hprime hsh (hW_lt u)
    obtain ⟨hsh'', hle''⟩ := ih hsh'
    exact ⟨hsh'', hle'.trans hle''⟩

theorem accumGroupNat_spec (hp : 0 < p) (currU : Matrix (Fin w) (Fin w) ℕ)
    (terms : List GroupedCellTerm) (ht : ∀ t ∈ terms, t.InBounds w) :
    (∀ u j, accumGroupNat p currU terms u j < p) ∧
    ∀ u j : Fin w,
      (accumGroupNat p currU terms u j : ZMod p) =
        ∑ q : Fin w, (currU u q : ZMod p) *
          ((terms.map fun t =>
            if t.row = q.val ∧ t.col = j.val then (t.coeff : ZMod p) else 0).sum) := by
  induction terms using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ _ => hp, fun _ _ => by simp [accumGroupNat]⟩
  | append_singleton terms t ih =>
    have ht_prev : ∀ x ∈ terms, x.InBounds w :=
      fun x hx => ht x (List.mem_append_left _ hx)
    have ht_cur : t.InBounds w := ht t (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hprev_lt, hprev_eq⟩ := ih ht_prev
    have hstep : accumGroupNat p currU (terms ++ [t]) =
        Matrix.of fun u j =>
          if t.col = j.val then
            if hrow : t.row < w then
              (accumGroupNat p currU terms u j +
                (currU u ⟨t.row, hrow⟩ * t.coeff) % p) % p
            else accumGroupNat p currU terms u j
          else accumGroupNat p currU terms u j := by
      simp [accumGroupNat]
    rw [hstep]
    refine ⟨?_, ?_⟩
    · intro u j
      simp only [Matrix.of_apply]
      split_ifs
      · exact Nat.mod_lt _ hp
      · exact hprev_lt u j
      · exact hprev_lt u j
    · intro u j
      simp only [Matrix.of_apply, ht_cur.row_lt, ↓reduceDIte]
      have hterm_sum :
          (∑ q : Fin w, (currU u q : ZMod p) *
            (((terms ++ [t]).map fun x =>
              if x.row = q.val ∧ x.col = j.val then (x.coeff : ZMod p) else 0).sum)) =
          (∑ q : Fin w, (currU u q : ZMod p) *
            ((terms.map fun x =>
              if x.row = q.val ∧ x.col = j.val then (x.coeff : ZMod p) else 0).sum)) +
          if t.col = j.val then
            (currU u ⟨t.row, ht_cur.row_lt⟩ : ZMod p) * (t.coeff : ZMod p)
          else 0 := by
        simp_rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        by_cases hj : t.col = j.val
        · simp only [hj, and_true, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨t.row, ht_cur.row_lt⟩]
          · simp
          · intro q _ hq
            have hne : t.row ≠ q.val := fun h => hq (Fin.ext h.symm)
            simp [hne]
          · simp
        · simp [hj]
      rw [hterm_sum, ← hprev_eq u j]
      by_cases hj : t.col = j.val
      · simp only [hj, ↓reduceIte]
        rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul]
      · simp only [hj, ↓reduceIte, add_zero]

theorem echelonShape_processGroupNat (hprime : p.Prime)
    {currU : Matrix (Fin w) (Fin w) ℕ} {g : List GroupedCellTerm}
    (hg : ∀ t ∈ g, t.InBounds w) {st : EchelonState w} (hsh : EchelonShape p st) :
    EchelonShape p (processGroupNat p currU st g) ∧
      pivotCount st.has ≤ pivotCount (processGroupNat p currU st g).has :=
  echelonShape_foldl_insertRowNat hprime (accumGroupNat_spec hprime.pos currU g hg).1
    (List.finRange w) hsh

theorem echelonShape_foldl_processGroupNat (hprime : p.Prime)
    {currU : Matrix (Fin w) (Fin w) ℕ} {gs : List (List GroupedCellTerm)}
    (hgs : ∀ g ∈ gs, ∀ t ∈ g, t.InBounds w) {st : EchelonState w} (hsh : EchelonShape p st) :
    EchelonShape p (gs.foldl (processGroupNat p currU) st) ∧
      pivotCount st.has ≤ pivotCount (gs.foldl (processGroupNat p currU) st).has := by
  induction gs generalizing st with
  | nil => exact ⟨hsh, le_rfl⟩
  | cons g gs ih =>
    obtain ⟨hsh', hle'⟩ := echelonShape_processGroupNat hprime (hgs g List.mem_cons_self) hsh
    obtain ⟨hsh'', hle''⟩ := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) hsh'
    exact ⟨hsh'', hle'.trans hle''⟩

end EchelonInvariants

/-! ## Ghost-basis invariant across rows, groups, and layers -/

section GhostBasisSection

variable {p n w : ℕ}

/-- Witness predicate stating that `b` is a linearly independent ghost basis supported on `S`,
contained in the span of `spanSet`, and representing `target` via the active rows of `st`. -/
structure GhostBasis {p n w : ℕ} (S : Set (Fin n)) (st : EchelonState w)
    (target : Fin w → MvPolynomial (Fin n) (ZMod p))
    (spanSet : Set (MvPolynomial (Fin n) (ZMod p)))
    (b : Fin w → MvPolynomial (Fin n) (ZMod p)) : Prop where
  /-- Every active basis element is supported on `S`. -/
  supported : ∀ c, st.has c = 1 → b c ∈ supported (ZMod p) S
  /-- Every active basis element lies in the span of `spanSet`. -/
  mem_span : ∀ c, st.has c = 1 → b c ∈ Submodule.span (ZMod p) spanSet
  /-- Active basis elements are linearly independent over `ZMod p`. -/
  linearIndependent : LinearIndependent (ZMod p) (fun c : {c : Fin w // st.has c = 1} => b c.val)
  /-- Each coordinate `target q` is reconstructed from `st.mat` and `b`. -/
  target_eq : ∀ q : Fin w,
    target q = ∑ c : Fin w, if st.has c = 1 then (st.mat c q : ZMod p) • b c else 0

/-- Combined echelon + ghost-basis invariant for a running vector `target`. -/
structure GhostBasisInv {p n w : ℕ} (S : Set (Fin n)) (st : EchelonState w)
    (target : Fin w → MvPolynomial (Fin n) (ZMod p))
    (spanSet : Set (MvPolynomial (Fin n) (ZMod p))) : Prop where
  /-- The echelon matrix `st` is in reduced pivot form. -/
  shape : EchelonShape p st
  /-- There exists a ghost basis representing `target`. -/
  exists_basis : ∃ b : Fin w → MvPolynomial (Fin n) (ZMod p), GhostBasis S st target spanSet b

private theorem insertRowNat_zero_row {st : EchelonState w} :
    insertRowNat p st (fun _ => 0) = st := by
  have hred : reduceRowNat p st (fun _ => 0) = fun _ => 0 := by
    have hstep : ∀ (xs : List (Fin w)),
        xs.foldl (reduceRowStep p st) (fun _ => 0) = fun _ => 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons c cs ih =>
        have h0 : reduceRowStep p st (fun _ => 0) c = fun _ => 0 := by
          funext j
          unfold reduceRowStep
          split_ifs
          · simp
          · rfl
        rw [List.foldl_cons, h0, ih]
    exact hstep (List.finRange w)
  simp only [insertRowNat, hred]
  have hnone : firstNonzero? w (fun _ => 0) = none :=
    (firstNonzero?_eq_none_iff _).mpr fun _ => rfl
  rw [hnone]

private theorem coeff_eq_zero_of_add_smul_eq_zero [Fact p.Prime]
    {S : Set (MvPolynomial (Fin n) (ZMod p))}
    {v q : MvPolynomial (Fin n) (ZMod p)} {c : ZMod p}
    (hv : v ∈ Submodule.span (ZMod p) S) (hq : q ∉ Submodule.span (ZMod p) S)
    (h : v + c • q = 0) : c = 0 := by
  by_contra hne
  have h1 : c • q = -v := eq_neg_of_add_eq_zero_right h
  have hq_eq : q = (-c⁻¹) • v := by
    calc q = c⁻¹ • (c • q) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (-c⁻¹) • v := by rw [h1, smul_neg, neg_smul]
  exact hq (hq_eq ▸ Submodule.smul_mem _ _ hv)

private theorem linearIndependent_insertPivot [Fact p.Prime]
    {has : Fin w → ℕ} {piv : Fin w} (hpiv0 : has piv = 0)
    {b : Fin w → MvPolynomial (Fin n) (ZMod p)}
    {spanSet : Set (MvPolynomial (Fin n) (ZMod p))}
    {qpoly : MvPolynomial (Fin n) (ZMod p)} {lam : Fin w → ZMod p} {rpiv : ZMod p}
    (hrpiv_ne : rpiv ≠ 0)
    (hb_span : ∀ c, has c = 1 → b c ∈ Submodule.span (ZMod p) spanSet)
    (hb_ind : LinearIndependent (ZMod p) (fun c : {c : Fin w // has c = 1} => b c.val))
    (hq_ind : qpoly ∉ Submodule.span (ZMod p) spanSet) :
    LinearIndependent (ZMod p)
      (fun c : {c : Fin w // Function.update has piv 1 c = 1} =>
        if c.val = piv then rpiv • qpoly else b c.val + lam c.val • qpoly) := by
  let has' := Function.update has piv 1
  let b' : Fin w → MvPolynomial (Fin n) (ZMod p) := fun c =>
    if c = piv then rpiv • qpoly else b c + lam c • qpoly
  rw [Fintype.linearIndependent_iff]
  intro α hα
  let pivSub : {c : Fin w // has' c = 1} := ⟨piv, by simp [has']⟩
  have hne_piv : ∀ c : {c : Fin w // has c = 1}, c.val ≠ piv := fun c h => by
    have hcp := c.property
    rw [h, hpiv0] at hcp
    exact Nat.zero_ne_one hcp
  let oldToNew : {c : Fin w // has c = 1} → {c : Fin w // has' c = 1} :=
    fun c => ⟨c.val, by simp [has', hne_piv c, c.property]⟩
  -- Separate the new pivot `pivSub` from the old active indices and split off the `qpoly` term.
  have hbij : (∑ c ∈ Finset.univ.erase pivSub, α c • b' c.val) =
      ∑ c : {c : Fin w // has c = 1}, α (oldToNew c) • b' (oldToNew c).val := by
    refine (Finset.sum_bij (fun c _ => oldToNew c) ?_ ?_ ?_ fun _ _ => rfl).symm
    · intro c _
      exact Finset.mem_erase.mpr
        ⟨fun heq => hne_piv c (congrArg Subtype.val heq), Finset.mem_univ _⟩
    · intro _ _ _ _ h
      exact Subtype.ext (congrArg (fun x : {c : Fin w // has' c = 1} => x.val) h)
    · intro c hc
      have hne : c.val ≠ piv := fun h => (Finset.mem_erase.mp hc).left (Subtype.ext h)
      have hc1 : has c.val = 1 := by
        have hcp := c.property
        simpa [has', hne] using hcp
      exact ⟨⟨c.val, hc1⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pivSub), hbij] at hα
  have hα' :
      (∑ c : {c : Fin w // has c = 1}, α (oldToNew c) • b c.val) +
        (α pivSub * rpiv + ∑ c : {c : Fin w // has c = 1}, α (oldToNew c) * lam c.val) • qpoly =
        0 := by
    have h1 : ∀ c : {c : Fin w // has c = 1},
        α (oldToNew c) • b' (oldToNew c).val =
          α (oldToNew c) • b c.val + (α (oldToNew c) * lam c.val) • qpoly := fun c => by
      simp [b', oldToNew, hne_piv c, smul_add, smul_smul]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_smul] at hα
    have hpiv_term : α pivSub • b' pivSub.val = (α pivSub * rpiv) • qpoly := by
      simp [b', pivSub, smul_smul]
    rw [hpiv_term] at hα
    rw [add_smul, ← hα]
    abel
  -- Since `qpoly ∉ span spanSet`, its scalar coefficient vanishes, then `hb_ind` kills all others.
  have hmem_span : (∑ c : {c : Fin w // has c = 1}, α (oldToNew c) • b c.val) ∈
      Submodule.span (ZMod p) spanSet :=
    Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hb_span c.val c.property)
  have hqcoeff0 := coeff_eq_zero_of_add_smul_eq_zero hmem_span hq_ind hα'
  rw [hqcoeff0, zero_smul, add_zero] at hα'
  have hold0 : ∀ c : {c : Fin w // has c = 1}, α (oldToNew c) = 0 :=
    Fintype.linearIndependent_iff.mp hb_ind (fun c => α (oldToNew c)) hα'
  have hpiv0_α : α pivSub = 0 :=
    (mul_eq_zero.mp (by simpa [hold0] using hqcoeff0)).resolve_right hrpiv_ne
  intro c
  by_cases hcp : c.val = piv
  · exact (Subtype.ext hcp : c = pivSub) ▸ hpiv0_α
  · have hc1 : has c.val = 1 := by
      have hprop := c.property
      simpa [has', hcp] using hprop
    exact (Subtype.ext rfl : c = oldToNew ⟨c.val, hc1⟩) ▸ hold0 ⟨c.val, hc1⟩

private theorem sum_insertPivot_eq [Fact p.Prime]
    {st : EchelonState w} (hhas_le : ∀ c, st.has c ≤ 1)
    {piv : Fin w} (hpiv0 : st.has piv = 0)
    {b : Fin w → MvPolynomial (Fin n) (ZMod p)} {qpoly : MvPolynomial (Fin n) (ZMod p)}
    {r : Fin w → ℕ} {inv : ℕ} (hinv_mul : (r piv : ZMod p) * (inv : ZMod p) = 1)
    {lam : Fin w → ZMod p} (hlam_zero : ∀ c, st.has c = 0 → lam c = 0)
    {j : Fin w} {rowj : ZMod p}
    (hlam_eq : rowj = (r j : ZMod p) + ∑ c : Fin w, lam c * (st.mat c j : ZMod p)) :
    (∑ c : Fin w, if st.has c = 1 then (st.mat c j : ZMod p) • b c else 0) + rowj • qpoly =
      ∑ c : Fin w,
        if Function.update st.has piv 1 c = 1 then
          ((if c = piv then (r j * inv) % p else st.mat c j : ℕ) : ZMod p) •
            (if c = piv then (r piv : ZMod p) • qpoly else b c + lam c • qpoly)
        else 0 := by
  rw [hlam_eq, add_smul, Finset.sum_smul]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ piv)]
  have hpiv_rhs :
      (if Function.update st.has piv 1 piv = 1 then
          ((if piv = piv then (r j * inv) % p else st.mat piv j : ℕ) : ZMod p) •
            (if piv = piv then (r piv : ZMod p) • qpoly else b piv + lam piv • qpoly)
        else 0) = (r j : ZMod p) • qpoly := by
    simp only [Function.update_self, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, smul_smul]
    congr 1
    calc (r j : ZMod p) * (inv : ZMod p) * (r piv : ZMod p)
        = (r j : ZMod p) * ((r piv : ZMod p) * (inv : ZMod p)) := by ring
      _ = (r j : ZMod p) := by rw [hinv_mul, mul_one]
  rw [hpiv_rhs]
  have hrest :
      (∑ c ∈ Finset.univ.erase piv,
        if Function.update st.has piv 1 c = 1 then
          ((if c = piv then (r j * inv) % p else st.mat c j : ℕ) : ZMod p) •
            (if c = piv then (r piv : ZMod p) • qpoly else b c + lam c • qpoly)
        else 0) =
      (∑ c : Fin w, if st.has c = 1 then (st.mat c j : ZMod p) • b c else 0) +
        ∑ c : Fin w, (lam c * (st.mat c j : ZMod p)) • qpoly := by
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ piv)]
    have hpiv_lhs :
        ((if st.has piv = 1 then (st.mat piv j : ZMod p) • b piv else 0) +
          (lam piv * (st.mat piv j : ZMod p)) • qpoly) = 0 := by
      simp [hpiv0, hlam_zero piv hpiv0]
    rw [hpiv_lhs, zero_add]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hne : c ≠ piv := Finset.ne_of_mem_erase hc
    simp only [Function.update_of_ne hne, hne, ↓reduceIte]
    by_cases h1 : st.has c = 1
    · simp only [h1, ↓reduceIte, smul_add, smul_smul, mul_comm]
    · have hc0 : st.has c = 0 := by
        have := hhas_le c
        omega
      simp [h1, hlam_zero c hc0]
  rw [hrest]
  abel

private theorem ghostBasisInv_insertRow (hprime : p.Prime) {S : Set (Fin n)}
    {st : EchelonState w}
    {target : Fin w → MvPolynomial (Fin n) (ZMod p)}
    {spanSet : Set (MvPolynomial (Fin n) (ZMod p))}
    {row : Fin w → ℕ} (hrow : ∀ j, row j < p)
    {qpoly : MvPolynomial (Fin n) (ZMod p)} (hq_supp : qpoly ∈ supported (ZMod p) S)
    (hq_ind : qpoly ∉ Submodule.span (ZMod p) spanSet)
    (hinv : GhostBasisInv S st target spanSet) :
    GhostBasisInv S (insertRowNat p st row)
      (fun j => target j + (row j : ZMod p) • qpoly)
      (insert qpoly spanSet) := by
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hsh, b, hb⟩ := hinv
  obtain ⟨hr_lt, hr_zero, lam, hlam_supp, hlam_eq⟩ := reduceRowNat_spec hsh hrow
  have hlam_zero : ∀ c, st.has c = 0 → lam c = 0 := fun c hc => hlam_supp c (Or.inr hc)
  set r := reduceRowNat p st row
  have hsub : Submodule.span (ZMod p) spanSet ≤ Submodule.span (ZMod p) (insert qpoly spanSet) :=
    Submodule.span_mono (Set.subset_insert _ _)
  have hq_mem : qpoly ∈ Submodule.span (ZMod p) (insert qpoly spanSet) :=
    Submodule.subset_span (Set.mem_insert _ _)
  cases hfn : firstNonzero? w r with
  | none =>
    -- Dependent row: absorb `lam c • qpoly` into the existing ghost basis without adding a pivot.
    have hr0 : ∀ j, r j = 0 := (firstNonzero?_eq_none_iff r).mp hfn
    dsimp only [insertRowNat]
    rw [hfn]
    refine ⟨hsh, fun c => b c + lam c • qpoly,
      fun c hc => Subalgebra.add_mem _ (hb.supported c hc) (Subalgebra.smul_mem _ hq_supp _),
      fun c hc => Submodule.add_mem _ (hsub (hb.mem_span c hc)) (Submodule.smul_mem _ _ hq_mem),
      ?_, fun j => ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro α hα
      have hsplit :
          (∑ c : {c : Fin w // st.has c = 1}, α c • b c.val) +
            (∑ c : {c : Fin w // st.has c = 1}, α c * lam c.val) • qpoly = 0 := by
        simpa only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul] using hα
      have hmem_span : (∑ c : {c : Fin w // st.has c = 1}, α c • b c.val) ∈
          Submodule.span (ZMod p) spanSet :=
        Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hb.mem_span c.val c.property)
      have hcoeff0 := coeff_eq_zero_of_add_smul_eq_zero hmem_span hq_ind hsplit
      rw [hcoeff0, zero_smul, add_zero] at hsplit
      exact Fintype.linearIndependent_iff.mp hb.linearIndependent α hsplit
    · rw [hb.target_eq j, hlam_eq j, hr0 j, Nat.cast_zero, zero_add, Finset.sum_smul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : st.has c = 1
      · simp only [hc, ↓reduceIte, smul_add, smul_smul, mul_comm]
      · have hc0 : st.has c = 0 := by
          have := hsh.has_le c
          omega
        simp [hc, hlam_zero c hc0]
  | some piv =>
    -- Independent row: normalize at `piv` and extend the ghost basis with `(r piv) • qpoly`.
    obtain ⟨hrpiv_ne, hr_before⟩ := firstNonzero?_eq_some_spec hfn
    have hpiv0 : st.has piv = 0 := by
      have hle := hsh.has_le piv
      by_contra hne
      exact hrpiv_ne (hr_zero piv piv.isLt (by omega))
    have hinv_mul : (r piv : ZMod p) * (modPowAux p (r piv) (p - 2) 1 : ZMod p) = 1 :=
      zmod_mul_modPowAux_eq_one hprime (Nat.pos_of_ne_zero hrpiv_ne) (hr_lt piv)
    have hrpiv_zmod_ne : (r piv : ZMod p) ≠ 0 := fun h =>
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hrpiv_ne)
        ((ZMod.natCast_eq_zero_iff (r piv) p).mp h)).not_gt (hr_lt piv)
    dsimp only [insertRowNat]
    rw [hfn]
    refine ⟨echelonShape_insertPivot hprime hsh hr_lt hrpiv_ne hr_before,
      fun c => if c = piv then (r piv : ZMod p) • qpoly else b c + lam c • qpoly,
      fun c hc => ?_, fun c hc => ?_,
      linearIndependent_insertPivot hpiv0 hrpiv_zmod_ne hb.mem_span hb.linearIndependent hq_ind,
      fun j => by
        dsimp only [Matrix.of_apply]
        rw [hb.target_eq j]
        exact sum_insertPivot_eq hsh.has_le hpiv0 hinv_mul hlam_zero (hlam_eq j)⟩
    · by_cases hcp : c = piv
      · subst hcp
        simpa using Subalgebra.smul_mem _ hq_supp (r c : ZMod p)
      · simp only [Function.update_of_ne hcp] at hc
        simpa [hcp] using
          Subalgebra.add_mem _ (hb.supported c hc) (Subalgebra.smul_mem _ hq_supp _)
    · by_cases hcp : c = piv
      · subst hcp
        simpa using Submodule.smul_mem _ _ hq_mem
      · simp only [Function.update_of_ne hcp] at hc
        simpa [hcp] using
          Submodule.add_mem _ (hsub (hb.mem_span c hc)) (Submodule.smul_mem _ _ hq_mem)

private theorem sum_fin_lt_succ {M : Type*} [AddCommMonoid M] {m k : ℕ} (hk : k < m)
    (f : Fin m → M) :
    (∑ i : Fin m, if i.val < k + 1 then f i else 0) =
      (∑ i : Fin m, if i.val < k then f i else 0) + f ⟨k, hk⟩ := by
  let x₀ : Fin m := ⟨k, hk⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
  simp only [x₀, Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i.val ≠ k := fun h => (Finset.mem_erase.mp hi).left (Fin.ext h)
  have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
  simp [hiff]

private theorem rowSet_insert_eq {l m : ℕ} {currHas : Fin w → ℕ}
    {baseSet : Set ({u : Fin w // currHas u = 1} × Fin l)} {g₀ : Fin l}
    {hmlt : m < w} (hu1 : currHas ⟨m, hmlt⟩ = 1) :
    insert ((⟨⟨m, hmlt⟩, hu1⟩ : {u : Fin w // currHas u = 1}), g₀)
        (baseSet ∪ {pair | pair.snd = g₀ ∧ pair.fst.val.val < m}) =
      baseSet ∪ {pair | pair.snd = g₀ ∧ pair.fst.val.val < m + 1} := by
  ext pair
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | h | ⟨hg, hu⟩)
    · exact Or.inr ⟨rfl, Nat.lt_succ_self m⟩
    · exact Or.inl h
    · exact Or.inr ⟨hg, Nat.lt_succ_of_lt hu⟩
  · rintro (h | ⟨hg, hu⟩)
    · exact Or.inr (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
      · exact Or.inr (Or.inr ⟨hg, hlt⟩)
      · exact Or.inl (Prod.ext (Subtype.ext (Fin.ext heq)) hg)

private theorem rowSet_skip_inactive {l m : ℕ} {currHas : Fin w → ℕ}
    {baseSet : Set ({u : Fin w // currHas u = 1} × Fin l)} {g₀ : Fin l}
    {hmlt : m < w} (hu0 : currHas ⟨m, hmlt⟩ = 0) :
    baseSet ∪ {pair | pair.snd = g₀ ∧ pair.fst.val.val < m + 1} =
      baseSet ∪ {pair | pair.snd = g₀ ∧ pair.fst.val.val < m} := by
  ext pair
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  refine or_congr_right (and_congr_right fun _ => ?_)
  have hne : pair.fst.val.val ≠ m := fun h => by
    have h1 := pair.fst.property
    have hval : pair.fst.val = ⟨m, hmlt⟩ := Fin.ext h
    rw [hval, hu0] at h1
    exact Nat.zero_ne_one h1
  omega

private theorem accumGroupNat_row_eq_zero_of_inactive (hp : 0 < p)
    {curr : EchelonState w} (hsh : EchelonShape p curr)
    {terms : List GroupedCellTerm} (hterms : ∀ t ∈ terms, t.InBounds w)
    {u₀ : Fin w} (hu0 : curr.has u₀ = 0) :
    (fun j => accumGroupNat p curr.mat terms u₀ j) = fun _ => 0 := by
  obtain ⟨hW_lt, hW_eq⟩ := accumGroupNat_spec hp curr.mat terms hterms
  funext j
  have hz : (accumGroupNat p curr.mat terms u₀ j : ZMod p) = 0 := by
    rw [hW_eq u₀ j]
    exact Finset.sum_eq_zero fun q _ => by
      rw [hsh.inactive_zero u₀ hu0 q, Nat.cast_zero, zero_mul]
  exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) (hW_lt u₀ j)

private theorem processGroupNat_spec {l : ℕ} (hprime : p.Prime)
    {S : Set (Fin n)} {v : Fin n} {curr : EchelonState w} (hsh : EchelonShape p curr)
    {qBasis : {u : Fin w // curr.has u = 1} × Fin l → MvPolynomial (Fin n) (ZMod p)}
    {qFull : Fin l → Fin w → MvPolynomial (Fin n) (ZMod p)}
    (hq_eq : ∀ (u : {u : Fin w // curr.has u = 1}) (g : Fin l), qBasis (u, g) = qFull g u.val)
    (hq_supp : ∀ g u, curr.has u = 1 → qFull g u ∈ supported (ZMod p) (insert v S))
    (hq_ind : LinearIndependent (ZMod p) qBasis)
    {g₀ : Fin l} {terms : List GroupedCellTerm} (hterms : ∀ t ∈ terms, t.InBounds w)
    {st₀ : EchelonState w}
    {baseTarget : Fin w → MvPolynomial (Fin n) (ZMod p)}
    {baseSet : Set ({u : Fin w // curr.has u = 1} × Fin l)}
    (hdisj : ∀ u : {u : Fin w // curr.has u = 1}, (u, g₀) ∉ baseSet)
    (hprev : GhostBasisInv (insert v S) st₀ baseTarget (qBasis '' baseSet)) :
    GhostBasisInv (insert v S) (processGroupNat p curr.mat st₀ terms)
      (fun j => baseTarget j +
        ∑ u : Fin w, if curr.has u = 1 then
          (accumGroupNat p curr.mat terms u j : ZMod p) • qFull g₀ u else 0)
      (qBasis '' (baseSet ∪ {pair | pair.snd = g₀})) := by
  have : Fact p.Prime := ⟨hprime⟩
  set W := accumGroupNat p curr.mat terms
  have hW_lt : ∀ u j, W u j < p := (accumGroupNat_spec hprime.pos curr.mat terms hterms).1
  let rowSet (m : ℕ) : Set ({u : Fin w // curr.has u = 1} × Fin l) :=
    baseSet ∪ {pair | pair.snd = g₀ ∧ pair.fst.val.val < m}
  let rowTarget (m : ℕ) (j : Fin w) : MvPolynomial (Fin n) (ZMod p) :=
    baseTarget j +
      ∑ u : Fin w, if u.val < m then
        (if curr.has u = 1 then (W u j : ZMod p) • qFull g₀ u else 0) else 0
  -- Induct over the `w` rows of `W`: active rows extend the ghost basis, inactive rows are zero.
  have hrowLoop : ∀ m ≤ w,
      GhostBasisInv (insert v S)
        (((List.finRange w).take m).foldl (fun st u => insertRowNat p st (fun j => W u j)) st₀)
        (rowTarget m) (qBasis '' rowSet m) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hset : rowSet 0 = baseSet := by
        ext pair
        simp [rowSet]
      have htar : rowTarget 0 = baseTarget := by
        funext j
        simp [rowTarget]
      simpa [hset, htar] using hprev
    | succ m ihm =>
      intro hm
      have hmlt : m < w := by omega
      have hih := ihm (Nat.le_of_succ_le hm)
      let u₀ : Fin w := ⟨m, hmlt⟩
      have htake_u : (List.finRange w).take (m + 1) = (List.finRange w).take m ++ [u₀] := by
        rw [List.take_succ_eq_append_getElem (by simp [hmlt])]
        simp [u₀]
      rw [htake_u, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hu1 : curr.has u₀ = 1
      · let x₀ : {u : Fin w // curr.has u = 1} × Fin l := (⟨u₀, hu1⟩, g₀)
        have hx_notMem : x₀ ∉ rowSet m := by
          rintro (h1 | ⟨_, h2⟩)
          · exact hdisj ⟨u₀, hu1⟩ h1
          · exact (Nat.lt_irrefl m) h2
        have hstep := ghostBasisInv_insertRow hprime (hW_lt u₀)
          (hq_eq ⟨u₀, hu1⟩ g₀ ▸ hq_supp g₀ u₀ hu1) (hq_ind.notMem_span_image hx_notMem) hih
        have hset_eq : insert (qBasis x₀) (qBasis '' rowSet m) = qBasis '' rowSet (m + 1) := by
          rw [← Set.image_insert_eq]
          exact congrArg (qBasis '' ·) (rowSet_insert_eq hu1)
        have htar_eq : (fun j => rowTarget m j + (W u₀ j : ZMod p) • qBasis x₀) =
            rowTarget (m + 1) := by
          funext j
          simp only [rowTarget, hq_eq, x₀, sum_fin_lt_succ hmlt, u₀, hu1, ↓reduceIte]
          rw [add_assoc]
        rwa [hset_eq, htar_eq] at hstep
      · have hu0 : curr.has u₀ = 0 := by
          have := hsh.has_le u₀
          omega
        have hW0 : (fun j => W u₀ j) = fun _ => 0 :=
          accumGroupNat_row_eq_zero_of_inactive hprime.pos hsh hterms hu0
        rw [hW0, insertRowNat_zero_row]
        have hset_eq : rowSet (m + 1) = rowSet m := rowSet_skip_inactive hu0
        have htar_eq : rowTarget (m + 1) = rowTarget m := by
          funext j
          simp only [rowTarget, sum_fin_lt_succ hmlt, u₀, hu0, zero_ne_one, ↓reduceIte, add_zero]
        simpa only [hset_eq, htar_eq] using hih
  have hres := hrowLoop w le_rfl
  have htake_w : (List.finRange w).take w = List.finRange w := List.take_of_length_le (by simp)
  have hset_w : rowSet w = baseSet ∪ {pair | pair.snd = g₀} := by
    ext pair
    simp [rowSet]
  have htar_w : rowTarget w = fun j => baseTarget j +
      ∑ u : Fin w, if curr.has u = 1 then (W u j : ZMod p) • qFull g₀ u else 0 := by
    funext j
    simp [rowTarget]
  simpa only [processGroupNat, insertAllRowsNat, htake_w, hset_w, htar_w] using hres

/-- Multivariate layer matrix reconstructed from grouped compressed terms and distinct exponents. -/
@[expose] noncomputable def groupedLayerMvMatrix (p n w : ℕ) (v : Fin n) (exps : List ℕ)
    (groups : Fin exps.length → List GroupedCellTerm) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) (ZMod p)) :=
  Matrix.of fun r c =>
    ∑ g : Fin exps.length,
      (((groups g).map fun t =>
        if t.row = r.val ∧ t.col = c.val then (t.coeff : ZMod p) else 0).sum •
        (X v : MvPolynomial (Fin n) (ZMod p)) ^ exps[g.val])

private theorem groupSet_union_singleton {α : Type*} {l k : ℕ} (hklt : k < l) :
    ({pair : α × Fin l | pair.snd.val < k} ∪ {pair | pair.snd = ⟨k, hklt⟩}) =
      {pair : α × Fin l | pair.snd.val < k + 1} := by
  ext pair
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact Nat.lt_succ_of_lt h
    · rw [h]
      exact Nat.lt_succ_self k
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (Fin.ext heq)

theorem processLayerNat_spec (hprime : p.Prime)
    {S : Set (Fin n)} {v : Fin n} (hv : v ∉ S)
    {curr : EchelonState w} {vec : Fin w → MvPolynomial (Fin n) (ZMod p)}
    (hinv : GhostBasisInv S curr vec Set.univ)
    (exps : List ℕ) (hexps : exps.Nodup)
    (groups : Fin exps.length → List GroupedCellTerm)
    (hgroups : ∀ g, ∀ t ∈ groups g, t.InBounds w) :
    GhostBasisInv (insert v S) (processLayerNat p curr (List.ofFn groups))
      (fun j => ∑ q : Fin w, vec q * groupedLayerMvMatrix p n w v exps groups q j) Set.univ := by
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hsh, b, hb⟩ := hinv
  let active : Type := {u : Fin w // curr.has u = 1}
  let qFull : Fin exps.length → Fin w → MvPolynomial (Fin n) (ZMod p) :=
    fun g u => b u * (X v : MvPolynomial (Fin n) (ZMod p)) ^ exps[g.val]
  let qBasis : active × Fin exps.length → MvPolynomial (Fin n) (ZMod p) :=
    fun pair => qFull pair.snd pair.fst.val
  let eAct : active ≃ Fin (Fintype.card active) := Fintype.equivFin active
  -- Active-exponent independence establishes linear independence of `qBasis`.
  have hq_ind : LinearIndependent (ZMod p) qBasis := by
    have hq_ind_fin := linearIndependent_mul_X_pow_of_notMem hv
      (fun i => hb.supported (eAct.symm i).val (eAct.symm i).property)
      (hb.linearIndependent.comp eAct.symm eAct.symm.injective) hexps
    let eProd : active × Fin exps.length ≃ Fin (Fintype.card active) × Fin exps.length :=
      Equiv.prodCongr eAct (Equiv.refl _)
    simpa [qBasis, qFull, eProd, Function.comp_def] using hq_ind_fin.comp eProd eProd.injective
  have hq_supp : ∀ g u, curr.has u = 1 → qFull g u ∈ supported (ZMod p) (insert v S) :=
    fun _ u hu => Subalgebra.mul_mem _
      (MvPolynomial.supported_mono (Set.subset_insert v S) (hb.supported u hu))
      (Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr (Set.mem_insert v S)) _)
  let groupSet (k : ℕ) : Set (active × Fin exps.length) := {pair | pair.snd.val < k}
  let groupTarget (k : ℕ) (j : Fin w) : MvPolynomial (Fin n) (ZMod p) :=
    ∑ g : Fin exps.length, if g.val < k then
      ∑ u : Fin w, if curr.has u = 1 then
        (accumGroupNat p curr.mat (groups g) u j : ZMod p) • qFull g u else 0 else 0
  -- Induct over exponent groups `0 .. exps.length`.
  have hgroupLoop : ∀ k ≤ exps.length,
      GhostBasisInv (insert v S)
        (((List.ofFn groups).take k).foldl (processGroupNat p curr.mat) (EchelonState.zero w))
        (groupTarget k) (qBasis '' groupSet k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, List.foldl_nil]
      refine ⟨echelonShape_zero hprime.pos, fun _ => 0,
        fun _ h => by simp [EchelonState.zero] at h,
        fun _ h => by simp [EchelonState.zero] at h,
        Fintype.linearIndependent_iff.mpr fun _ _ c => by
          have h := c.property
          simp [EchelonState.zero] at h,
        fun j => by simp [groupTarget, EchelonState.zero]⟩
    | succ k ih =>
      intro hk
      have hklt : k < exps.length := by omega
      let g₀ : Fin exps.length := ⟨k, hklt⟩
      have htake : (List.ofFn groups).take (k + 1) = (List.ofFn groups).take k ++ [groups g₀] := by
        rw [List.take_succ_eq_append_getElem (by simp [hklt])]
        simp [g₀]
      have hstep := processGroupNat_spec hprime hsh (g₀ := g₀) (fun _ _ => rfl) hq_supp hq_ind
        (hgroups g₀)
        (fun _ h => Nat.lt_irrefl k (show k < k from h))
        (ih (Nat.le_of_succ_le hk))
      have htar_k1 : (fun j => groupTarget k j +
          ∑ u : Fin w, if curr.has u = 1 then
            (accumGroupNat p curr.mat (groups g₀) u j : ZMod p) • qFull g₀ u else 0) =
          groupTarget (k + 1) := by
        funext j
        simp only [groupTarget, sum_fin_lt_succ hklt, g₀]
      have hset_k1 : groupSet k ∪ {pair | pair.snd = g₀} = groupSet (k + 1) :=
        groupSet_union_singleton hklt
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simpa only [active, hset_k1, htar_k1] using hstep
  -- Match the final group sum to the matrix-vector product `vec * groupedLayerMvMatrix`.
  have hfinal := hgroupLoop exps.length le_rfl
  have htake_all : (List.ofFn groups).take exps.length = List.ofFn groups :=
    List.take_of_length_le (by simp)
  dsimp only [processLayerNat]
  rw [htake_all] at hfinal
  obtain ⟨hsh', b', hb'⟩ := hfinal
  refine ⟨hsh', b', hb'.supported, fun _ _ => Submodule.subset_span (Set.mem_univ _),
    hb'.linearIndependent, fun j => ?_⟩
  rw [← hb'.target_eq j]
  simp only [groupTarget, Fin.is_lt, ↓reduceIte, groupedLayerMvMatrix, Matrix.of_apply, qFull]
  simp_rw [hb.target_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hWg := (accumGroupNat_spec hprime.pos curr.mat (groups g) (hgroups g)).right
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : curr.has u = 1
  · simp only [hu, ↓reduceIte, hWg u j, Finset.sum_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [smul_eq_C_mul, map_mul]
    ring
  · simp [hu]

theorem ghostBasisInv_init {src : ℕ} (hprime : p.Prime)
    (hsrc_lt : src < w) {S : Set (Fin n)} :
    GhostBasisInv (p := p) S (EchelonState.init w src)
      (fun j => if (⟨src, hsrc_lt⟩ : Fin w) = j then 1 else 0) Set.univ := by
  refine ⟨echelonShape_init hprime.one_lt src, fun _ => 1,
    fun _ _ => one_mem _, fun _ _ => Submodule.subset_span (Set.mem_univ _), ?_, fun j => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro α hα c
    have huniq : ∀ x : {c : Fin w // (EchelonState.init w src).has c = 1},
        x = ⟨⟨src, hsrc_lt⟩, by simp [EchelonState.init]⟩ := fun x => by
      have hx := x.property
      dsimp only [EchelonState.init] at hx
      have hxv : x.val.val = src := by
        by_cases h : x.val.val = src
        · exact h
        · simp [h] at hx
      exact Subtype.ext (Fin.ext hxv)
    rw [Finset.sum_eq_single c (fun x _ hxc => (hxc ((huniq x).trans (huniq c).symm)).elim)
      (fun hc => (hc (Finset.mem_univ c)).elim)] at hα
    simpa [smul_eq_C_mul] using hα
  · rw [Finset.sum_eq_single ⟨src, hsrc_lt⟩]
    · by_cases hj : (⟨src, hsrc_lt⟩ : Fin w) = j
      · subst hj
        simp [EchelonState.init]
      · have hne : j.val ≠ src := fun h => hj (Fin.ext h.symm)
        simp [hj, hne, EchelonState.init]
    · intro c _ hc
      have hne : c.val ≠ src := fun h => hc (Fin.ext h)
      simp [EchelonState.init, hne]
    · simp

end GhostBasisSection

/-! ## Active-state and partition helpers -/

theorem activeStates_nodup (inst : ModSparseROABP) : inst.activeStates.Nodup :=
  List.nodup_eraseDupsBy_eq _

theorem mem_activeStates_iff (inst : ModSparseROABP) (x : ℕ) :
    x ∈ inst.activeStates ↔
      x = inst.src ∨ x = inst.snk ∨ ∃ L ∈ inst.layers, ∃ t ∈ L, x = t.row ∨ x = t.col := by
  simp only [ModSparseROABP.activeStates, List.mem_eraseDupsBy_eq, List.mem_cons,
    List.mem_flatMap, List.mem_flatten, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | ⟨t, ⟨L, hL, ht⟩, htc⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨L, hL, t, ht, htc⟩)
  · rintro (rfl | rfl | ⟨L, hL, t, ht, htc⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨t, ⟨L, hL, ht⟩, htc⟩)

theorem activeStates_src_lt (inst : ModSparseROABP) :
    inst.activeStates.idxOf inst.src < inst.activeStates.length :=
  List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst inst.src).mpr (Or.inl rfl))

theorem activeStates_snk_lt (inst : ModSparseROABP) :
    inst.activeStates.idxOf inst.snk < inst.activeStates.length :=
  List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst inst.snk).mpr (Or.inr (Or.inl rfl)))

theorem activeStates_lt_width {inst : ModSparseROABP} (hwf : inst.WellFormed) :
    ∀ x ∈ inst.activeStates, x < inst.width := by
  intro x hx
  rcases (mem_activeStates_iff inst x).mp hx with rfl | rfl | ⟨L, hL, t, ht, rfl | rfl⟩
  · exact hwf.src_lt
  · exact hwf.snk_lt
  · exact (hwf.terms_lt L hL t ht).1
  · exact (hwf.terms_lt L hL t ht).2

private theorem list_sum_zipWith_add {M : Type*} [AddCommMonoid M] :
    ∀ (xs ys : List M), xs.length = ys.length →
      (List.zipWith (· + ·) xs ys).sum = xs.sum + ys.sum
  | [], [], _ => by simp
  | x :: xs, y :: ys, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons,
      list_sum_zipWith_add xs ys (by simpa using h)]
    ac_rfl

private theorem list_sum_ite_eq_of_nodup {β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (a : β) (v : M) :
    ∀ (keys : List β), keys.Nodup → a ∈ keys →
      (keys.map fun k => if a = k then v else 0).sum = v
  | [], _, hmem => by simp at hmem
  | k :: ks, hnd, hmem => by
    obtain ⟨hk_not, hks⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | ha_ks
    · simp only [↓reduceIte]
      have h0 : (ks.map fun k' => if a = k' then v else 0).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hx
          have hne : a ≠ k' := fun h => hk_not (h ▸ hk')
          simp [hne]
      rw [h0, add_zero]
    · have hne : a ≠ k := fun h => hk_not (h ▸ ha_ks)
      simp only [hne, ↓reduceIte, zero_add]
      exact list_sum_ite_eq_of_nodup a v ks hks ha_ks

theorem list_sum_partition_by_key {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (key : α → β) (f : α → M) (keys : List β) (hkeys : keys.Nodup) :
    ∀ (L : List α), (∀ a ∈ L, key a ∈ keys) →
      (L.map f).sum =
        (keys.map fun k => ((L.filter fun a => decide (key a = k)).map f).sum).sum := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.sum_nil, List.filter_nil]
    symm
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl
  | cons a as ih =>
    intro hmem
    have ha_mem : key a ∈ keys := hmem a List.mem_cons_self
    have has_mem : ∀ x ∈ as, key x ∈ keys := fun x hx => hmem x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, ih has_mem]
    have hsplit : (keys.map fun k =>
        (((a :: as).filter fun x => decide (key x = k)).map f).sum) =
      List.zipWith (· + ·)
        (keys.map fun k => if key a = k then f a else 0)
        (keys.map fun k => ((as.filter fun x => decide (key x = k)).map f).sum) := by
      refine List.ext_getElem (by simp) fun i hi1 _ => ?_
      have hi : i < keys.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_zipWith, List.filter_cons]
      by_cases hka : key a = keys[i]
      · simp [hka]
      · simp [hka]
    rw [hsplit, list_sum_zipWith_add _ _ (by simp),
      list_sum_ite_eq_of_nodup (key a) (f a) keys hkeys ha_mem]

private theorem list_map_const_one_sum {α : Type*} (xs : List α) :
    (xs.map fun _ => (1 : ℕ)).sum = xs.length := by
  induction xs with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

theorem sum_group_lengths_eq (p : ℕ) (states : List ℕ) (L : List SparseNatCellTerm) :
    ((groupedLayerTerms p states L).map List.length).sum = L.length := by
  have hpart := list_sum_partition_by_key (fun t : SparseNatCellTerm => t.exp) (fun _ => (1 : ℕ))
    (layerActiveExps L) (List.nodup_eraseDupsBy_eq _) L
    (fun t ht => (List.mem_eraseDupsBy_eq).mpr (List.mem_map_of_mem ht))
  rw [← list_map_const_one_sum L, hpart]
  simp only [groupedLayerTerms, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, List.length_map]
  exact (list_map_const_one_sum _).symm

private theorem le_foldl_max : ∀ (ys : List ℕ) (u : ℕ), u ≤ ys.foldl max u
  | [], _ => le_rfl
  | b :: bs, u => (le_max_left u b).trans (le_foldl_max bs (max u b))

theorem foldl_max_ge_of_mem : ∀ (xs : List ℕ) (acc x : ℕ),
    x ∈ xs → x ≤ xs.foldl max acc
  | [], _, _, h => by simp at h
  | a :: xs, acc, x, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact (le_max_right acc x).trans (le_foldl_max xs (max acc x))
    · exact foldl_max_ge_of_mem xs (max acc a) x hmem

end Cslib.Algorithms.WordRAM.ROABP.Internal
