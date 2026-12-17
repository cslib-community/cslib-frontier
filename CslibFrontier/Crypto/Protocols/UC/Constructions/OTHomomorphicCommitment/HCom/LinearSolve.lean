/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SetupCheck
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time GF(2) affine solver and uniform sampler for `HCom.linSol`

Implements word-level reduced row echelon Gaussian elimination over `𝔽₂` together with a uniform
affine-subspace sampler compatible with `Cslib.Crypto.Protocols.UC.HCom.linSol`, its exact
finite-uniformity proof, and uniform `ComputableInPolyTime` / `IsPPTOn` certificates with unary
unknown width `c`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HCom.gf2Solve`: Gaussian-elimination affine solver returning
  `some (particular, basis)` when consistent and `none` otherwise.
* `Cslib.Crypto.Protocols.UC.HCom.gf2SolveBitString`: typed `BitString c` wrapper over
  `BitString c × Bool` equations.
* `Cslib.Crypto.Protocols.UC.HCom.sampleGF2Affine`,
  `Cslib.Crypto.Protocols.UC.HCom.sampleGF2AffineBitString`,
  `Cslib.Crypto.Protocols.UC.HCom.sampleLinSol`: polynomial-time uniform samplers for `linSol`.
* `Cslib.Crypto.Protocols.UC.HCom.encGF2AffineEqs`: encoding of word-level `𝔽₂` linear equation
  lists `(row, rhs)`.

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.gf2SolveBitString_isSome_iff_nonempty`: solver consistency
  matches `(linSol c eqs).Nonempty`.
* `Cslib.Crypto.Protocols.UC.HCom.mem_linSol_iff_exists_selector_of_gf2SolveBitString`: exact
  bijective parameterization of `linSol c eqs` by bit selectors over the basis.
* `Cslib.Crypto.Protocols.UC.HCom.eval_sampleLinSol`: exact equality with
  `PMF.uniformOfFinset (linSol c eqs) hne`.
* `Cslib.Crypto.Protocols.UC.HCom.computableInPolyTime_gf2Solve`,
  `Cslib.Crypto.Protocols.UC.HCom.isPPTOn_sampleGF2Affine`,
  `Cslib.Crypto.Protocols.UC.HCom.isPPTOn_sampleLinSolWord`: uniform polynomial-time and strict
  PPT certificates when `c` is encoded in unary.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Cslib.BitString Cslib.Probability Turing.MultiTapeTM

section Executable

/-- Normalize a bit list to exact width `c` by padding with `false` or truncating. -/
def gf2NormRow (c : ℕ) (word : List Bool) : List Bool :=
  (word ++ List.replicate c false).take c

/-- Clear every active pivot column from `(row, rhs)` using the current RREF pivot list. -/
def gf2ReduceRow (pivs : List (ℕ × List Bool × Bool)) (row : List Bool) (rhs : Bool) :
    List Bool × Bool :=
  pivs.foldl
    (fun (curRow, curRhs) (col, prow, prhs) =>
      if curRow.getD col false then (curRow.zipWith Bool.xor prow, curRhs ^^ prhs)
      else (curRow, curRhs))
    (row, rhs)

/-- Find the least coordinate `< c` where `row` has a `true` entry, if any. -/
def gf2FindPivot? (c : ℕ) (row : List Bool) : Option ℕ :=
  (List.range c).find? fun p => row.getD p false

/-- Clear column `p` from every existing RREF pivot row using the new normalized pivot
`(cur, curRhs)`. -/
def gf2ElimCol (p : ℕ) (cur : List Bool) (curRhs : Bool)
    (pivs : List (ℕ × List Bool × Bool)) : List (ℕ × List Bool × Bool) :=
  pivs.map fun (col, prow, prhs) =>
    if prow.getD p false then (col, prow.zipWith Bool.xor cur, prhs ^^ curRhs)
    else (col, prow, prhs)

/-- Process one linear equation in the RREF state machine (`none` denotes inconsistency). -/
def gf2Step (c : ℕ) (state : Option (List (ℕ × List Bool × Bool))) (eq : List Bool × Bool) :
    Option (List (ℕ × List Bool × Bool)) :=
  state.elim none fun pivs =>
    let reduced := gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2
    (gf2FindPivot? c reduced.1).elim
      (if reduced.2 then none else some pivs)
      fun p => some ((p, reduced.1, reduced.2) :: gf2ElimCol p reduced.1 reduced.2 pivs)

/-- Fold all equations in `eqs` through `gf2Step`. -/
def gf2Run (c : ℕ) (eqs : List (List Bool × Bool)) : Option (List (ℕ × List Bool × Bool)) :=
  eqs.foldl (gf2Step c) (some [])

/-- List all free variable indices `< c` omitted from the pivot columns of `pivs`. -/
def gf2FreeCols (c : ℕ) (pivs : List (ℕ × List Bool × Bool)) : List ℕ :=
  (List.range c).filter fun f => !(pivs.any fun (col, _) => col == f)

/-- Read off the zero-free-variable particular solution vector of width `c` from an RREF table. -/
def gf2Particular (c : ℕ) (pivs : List (ℕ × List Bool × Bool)) : List Bool :=
  (List.range c).map fun i =>
    (pivs.find? fun (col, _) => col == i).elim false fun (_, _, prhs) => prhs

/-- Construct the RREF kernel basis vector corresponding to free column `f`. -/
def gf2BasisVec (c : ℕ) (pivs : List (ℕ × List Bool × Bool)) (f : ℕ) : List Bool :=
  (List.range c).map fun i =>
    if i == f then true
    else (pivs.find? fun (col, _) => col == i).elim false fun (_, prow, _) =>
      prow.getD f false

/-- Extract the RREF kernel basis of width `c` from `pivs`. -/
def gf2Basis (c : ℕ) (pivs : List (ℕ × List Bool × Bool)) : List (List Bool) :=
  (gf2FreeCols c pivs).map (gf2BasisVec c pivs)

/-- Solve a `GF(2)` system of equations in `c` unknowns, returning `some (particular, basis)` when
consistent and `none` when inconsistent. -/
def gf2Solve (c : ℕ) (eqs : List (List Bool × Bool)) : Option (List Bool × List (List Bool)) :=
  (gf2Run c eqs).map fun pivs => (gf2Particular c pivs, gf2Basis c pivs)

/-- Solve a `BitString c × Bool` equation list via `gf2Solve`. -/
def gf2SolveBitString (c : ℕ) (eqs : List (BitString c × Bool)) :
    Option (BitString c × List (BitString c)) :=
  (gf2Solve c (eqs.map fun (a, t) => (List.ofFn a, t))).map fun (x0, basis) =>
    (ofList c x0, basis.map (ofList c))

/-- Number of free-variable random bits needed to sample uniformly from `gf2Solve c eqs`. -/
def gf2BasisLen (c : ℕ) (eqs : List (List Bool × Bool)) : ℕ :=
  (gf2Solve c eqs).elim 0 fun (_, basis) => basis.length

/-- Evaluate a seeded affine combination determined by `gf2Solve c eqs`. -/
def sampleGF2AffineWithSeed (c : ℕ) (eqs : List (List Bool × Bool)) (seed : List Bool) :
    Option (List Bool) :=
  (gf2Solve c eqs).map fun (x0, basis) => x0.zipWith Bool.xor (listXorSelected c seed basis)

/-- Sample uniformly from the affine solution space of `eqs` in word form (`none` iff empty). -/
noncomputable def sampleGF2Affine (c : ℕ) (eqs : List (List Bool × Bool)) :
    ProbComp (Option (List Bool)) :=
  sampleGF2AffineWithSeed c eqs <$> sampleList (gf2BasisLen c eqs)

/-- Sample uniformly from `linSol c eqs`, returning `none` if the solution set is empty. -/
noncomputable def sampleGF2AffineBitString (c : ℕ) (eqs : List (BitString c × Bool)) :
    ProbComp (Option (BitString c)) :=
  Option.map (ofList c) <$> sampleGF2Affine c (eqs.map fun p => (List.ofFn p.1, p.2))

/-- Sample uniformly in word form from the affine solution space (`List.replicate c false` when
empty). -/
noncomputable def sampleLinSolWord (c : ℕ) (eqs : List (List Bool × Bool)) : ProbComp (List Bool) :=
  (·.getD (List.replicate c false)) <$> sampleGF2Affine c eqs

/-- Sample uniformly from `linSol c eqs`, falling back to `0` when the solution set is empty. -/
noncomputable def sampleLinSol (c : ℕ) (eqs : List (BitString c × Bool)) : ProbComp (BitString c) :=
  (·.getD 0) <$> sampleGF2AffineBitString c eqs

end Executable

/-! ### Correctness and uniform distribution proofs -/

section Correctness

private structure RrefInv (c : ℕ) (pivs : List (ℕ × List Bool × Bool)) : Prop where
  nodup_cols : (pivs.map Prod.fst).Nodup
  col_lt : ∀ piv ∈ pivs, piv.1 < c
  row_len : ∀ piv ∈ pivs, piv.2.1.length = c
  pivot_true : ∀ piv ∈ pivs, piv.2.1.getD piv.1 false = true
  other_false : ∀ piv ∈ pivs, ∀ piv' ∈ pivs, piv'.1 ≠ piv.1 → piv'.2.1.getD piv.1 false = false

private def SolvesPivs {c : ℕ} (pivs : List (ℕ × List Bool × Bool)) (x : BitString c) : Prop :=
  ∀ piv ∈ pivs, listDot piv.2.1 (List.ofFn x) = piv.2.2

private def SolvesWordEqs (c : ℕ) (eqs : List (List Bool × Bool)) (x : BitString c) : Prop :=
  ∀ eq ∈ eqs, ofList c eq.1 ⬝ᵥ x = eq.2

private def StateInv (c : ℕ) (eqs : List (List Bool × Bool)) :
    Option (List (ℕ × List Bool × Bool)) → Prop
  | none => ∀ x : BitString c, ¬ SolvesWordEqs c eqs x
  | some pivs => RrefInv c pivs ∧ ∀ x : BitString c, SolvesPivs pivs x ↔ SolvesWordEqs c eqs x

private lemma listDot_eq_dotProduct {c : ℕ} {row : List Bool}
    (h : row.length = c) (x : BitString c) :
    listDot row (List.ofFn x) = ofList c row ⬝ᵥ x := by
  calc listDot row (List.ofFn x)
      = listDot (List.ofFn (ofList c row)) (List.ofFn x) := by rw [ofFn_ofList h]
    _ = ofList c row ⬝ᵥ x := listDot_ofFn _ _

private lemma gf2NormRow_length (c : ℕ) (word : List Bool) :
    (gf2NormRow c word).length = c := by
  simp [gf2NormRow]

private lemma gf2FindPivot?_spec {c p : ℕ} {row : List Bool} (h : gf2FindPivot? c row = some p) :
    p < c ∧ row.getD p false = true := by
  rcases (List.find?_eq_some_iff_append.mp h) with ⟨hpt, l₁, l₂, hl, _⟩
  have hpMem : p ∈ List.range c := hl ▸ by simp
  exact ⟨List.mem_range.mp hpMem, hpt⟩

private lemma gf2NormRow_eq_ofFn_ofList (c : ℕ) (word : List Bool) :
    gf2NormRow c word = List.ofFn (ofList c word) :=
  (ofFn_ofList_eq_take c word).symm

private lemma listDot_gf2NormRow_ofFn {c : ℕ} (word : List Bool) (x : BitString c) :
    listDot (gf2NormRow c word) (List.ofFn x) = ofList c word ⬝ᵥ x := by
  rw [gf2NormRow_eq_ofFn_ofList, listDot_ofFn]

private lemma getD_zipWith_xor (u v : List Bool) (h : u.length = v.length) (i : ℕ) :
    (u.zipWith Bool.xor v).getD i false = (u.getD i false ^^ v.getD i false) := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < u.length
  · have hiv : i < v.length := h ▸ hi
    have hzi : i < (u.zipWith Bool.xor v).length := by simp [hi, hiv]
    simp [hi, hiv]
  · have hiv : ¬ i < v.length := h ▸ hi
    have hzi : ¬ i < (u.zipWith Bool.xor v).length := by simp [hi]
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (Nat.le_of_not_lt hiv),
      List.getElem?_eq_none (Nat.le_of_not_lt hzi)]

private def reduceStep (acc : List Bool × Bool) (piv : ℕ × List Bool × Bool) : List Bool × Bool :=
  if acc.1.getD piv.1 false then (acc.1.zipWith Bool.xor piv.2.1, acc.2 ^^ piv.2.2) else acc

private lemma reduceStep_spec {c : ℕ} {pivs seen todo : List (ℕ × List Bool × Bool)}
    {piv : ℕ × List Bool × Bool} (hr : RrefInv c pivs) (heq : seen ++ piv :: todo = pivs)
    {acc : List Bool × Bool} (hlen : acc.1.length = c)
    (hzero : ∀ q ∈ seen, acc.1.getD q.1 false = false) :
    (reduceStep acc piv).1.length = c ∧
      (∀ q ∈ seen ++ [piv], (reduceStep acc piv).1.getD q.1 false = false) ∧
      (∀ x : BitString c, SolvesPivs pivs x →
        (listDot (reduceStep acc piv).1 (List.ofFn x) = (reduceStep acc piv).2 ↔
          listDot acc.1 (List.ofFn x) = acc.2)) := by
  have hpiv : piv ∈ pivs := heq ▸ by simp
  have hpivLen : piv.2.1.length = c := hr.row_len piv hpiv
  refine ⟨?_, ?_, ?_⟩
  · dsimp [reduceStep]
    split_ifs <;> simp [hlen, hpivLen]
  · intro q hq
    have hqPivs : q ∈ pivs := by
      rw [← heq]
      rcases List.mem_append.mp hq with h | h
      · exact List.mem_append_left _ h
      · simp_all
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · have hneq : piv.1 ≠ q.1 := by
        have hcat := hr.nodup_cols
        rw [← heq, List.map_append, List.nodup_append] at hcat
        intro hcol
        have hqMem : q.1 ∈ seen.map Prod.fst := List.mem_map.mpr ⟨q, hq, rfl⟩
        have hpMem : piv.1 ∈ (piv :: todo).map Prod.fst := List.mem_map.mpr ⟨piv, by simp, rfl⟩
        rw [← hcol] at hqMem
        exact hcat.2.2 piv.1 hqMem piv.1 hpMem rfl
      have hzq := hzero q hq
      dsimp [reduceStep]
      split_ifs
      · dsimp only
        rw [getD_zipWith_xor _ _ (hlen.trans hpivLen.symm), hzq,
          hr.other_false q hqPivs piv hpiv hneq]
        rfl
      · exact hzq
    · dsimp [reduceStep]
      split_ifs with hbit
      · dsimp only
        rw [getD_zipWith_xor _ _ (hlen.trans hpivLen.symm), hbit, hr.pivot_true q hqPivs]
        rfl
      · simp only [Bool.not_eq_true] at hbit
        exact hbit
  · intro x hx
    dsimp [reduceStep]
    split_ifs
    · rw [listDot_zipWith_xor (hlen.trans hpivLen.symm), hx piv hpiv]
      simp [Bool.add_eq_xor]
    · rfl

private lemma gf2ReduceRow_spec {c : ℕ} (pivs : List (ℕ × List Bool × Bool)) (hr : RrefInv c pivs)
    (row : List Bool) (hrow : row.length = c) (rhs : Bool) :
    let res := gf2ReduceRow pivs row rhs
    res.1.length = c ∧
      (∀ piv ∈ pivs, res.1.getD piv.1 false = false) ∧
      (∀ x : BitString c, SolvesPivs pivs x →
        (listDot res.1 (List.ofFn x) = res.2 ↔ listDot row (List.ofFn x) = rhs)) := by
  have hfold : ∀ (seen todo : List (ℕ × List Bool × Bool)) (acc : List Bool × Bool),
      seen ++ todo = pivs → acc.1.length = c →
      (∀ q ∈ seen, acc.1.getD q.1 false = false) →
      (∀ x : BitString c, SolvesPivs pivs x →
        (listDot acc.1 (List.ofFn x) = acc.2 ↔ listDot row (List.ofFn x) = rhs)) →
      let res := todo.foldl reduceStep acc
      res.1.length = c ∧ (∀ q ∈ pivs, res.1.getD q.1 false = false) ∧
        (∀ x : BitString c, SolvesPivs pivs x →
          (listDot res.1 (List.ofFn x) = res.2 ↔ listDot row (List.ofFn x) = rhs)) := by
    intro seen todo
    induction todo generalizing seen with
    | nil =>
      intro acc heq hlen hzero hdot
      rw [List.append_nil] at heq
      subst heq
      exact ⟨hlen, hzero, hdot⟩
    | cons piv todo ih =>
      intro acc heq hlen hzero hdot
      have hs := reduceStep_spec hr heq hlen hzero
      simpa only [List.foldl_cons] using
        ih (seen ++ [piv]) (reduceStep acc piv) (by simpa [List.append_assoc] using heq)
          hs.1 hs.2.1 fun x hx => (hs.2.2 x hx).trans (hdot x hx)
  exact hfold [] pivs (row, rhs) rfl hrow (fun _ h => by simp at h) (fun _ _ => Iff.rfl)

private lemma rrefInv_step_cons {c p : ℕ} {cur : List Bool} {curRhs : Bool}
    {pivs : List (ℕ × List Bool × Bool)} (hr : RrefInv c pivs) (hp : p < c)
    (hcurLen : cur.length = c) (hcurP : cur.getD p false = true)
    (hcurZero : ∀ q ∈ pivs, cur.getD q.1 false = false) :
    RrefInv c ((p, cur, curRhs) :: gf2ElimCol p cur curRhs pivs) := by
  have hpNotMem : p ∉ pivs.map Prod.fst := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
    exact absurd (hcurP ▸ hcurZero q hq) (by decide)
  have hmapFst : (gf2ElimCol p cur curRhs pivs).map Prod.fst = pivs.map Prod.fst := by
    simp only [gf2ElimCol, List.map_map, Function.comp_def]
    congr 1
    funext q
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_cons, hmapFst]
    exact List.nodup_cons.mpr ⟨hpNotMem, hr.nodup_cols⟩
  · intro q hq
    simp only [List.mem_cons, gf2ElimCol, List.mem_map] at hq
    rcases hq with rfl | ⟨q₀, hq₀, hqq₀⟩
    · exact hp
    · split_ifs at hqq₀ <;> subst hqq₀ <;> exact hr.col_lt q₀ hq₀
  · intro q hq
    simp only [List.mem_cons, gf2ElimCol, List.mem_map] at hq
    rcases hq with rfl | ⟨q₀, hq₀, hqq₀⟩
    · exact hcurLen
    · split_ifs at hqq₀ <;> subst hqq₀
      · simp [hr.row_len q₀ hq₀, hcurLen]
      · exact hr.row_len q₀ hq₀
  · intro q hq
    simp only [List.mem_cons, gf2ElimCol, List.mem_map] at hq
    rcases hq with rfl | ⟨q₀, hq₀, hqq₀⟩
    · exact hcurP
    · split_ifs at hqq₀ <;> subst hqq₀
      · dsimp only
        rw [getD_zipWith_xor _ _ ((hr.row_len q₀ hq₀).trans hcurLen.symm),
          hr.pivot_true q₀ hq₀, hcurZero q₀ hq₀]
        rfl
      · exact hr.pivot_true q₀ hq₀
  · intro q hq q' hq' hne
    simp only [List.mem_cons, gf2ElimCol, List.mem_map] at hq hq'
    rcases hq with rfl | ⟨q₀, hq₀, hqq₀⟩
    · rcases hq' with rfl | ⟨q'₀, hq'₀, hqq'₀⟩
      · exact absurd rfl hne
      · split_ifs at hqq'₀ with hbit <;> subst hqq'₀
        · dsimp only
          rw [getD_zipWith_xor _ _ ((hr.row_len q'₀ hq'₀).trans hcurLen.symm), hbit, hcurP]
          rfl
        · simpa only [Bool.not_eq_true] using hbit
    · have hq1 : q.1 = q₀.1 := by split_ifs at hqq₀ <;> subst hqq₀ <;> rfl
      rcases hq' with rfl | ⟨q'₀, hq'₀, hqq'₀⟩
      · rw [hq1]
        exact hcurZero q₀ hq₀
      · have hne' : q'₀.1 ≠ q₀.1 := by
          split_ifs at hqq'₀ <;> subst hqq'₀ <;> simpa only [hq1] using hne
        rw [hq1]
        split_ifs at hqq'₀ <;> subst hqq'₀
        · dsimp only
          rw [getD_zipWith_xor _ _ ((hr.row_len q'₀ hq'₀).trans hcurLen.symm),
            hr.other_false q₀ hq₀ q'₀ hq'₀ hne', hcurZero q₀ hq₀]
          rfl
        · exact hr.other_false q₀ hq₀ q'₀ hq'₀ hne'

private lemma gf2Step_stateInv_noPivot {c : ℕ} {eqs : List (List Bool × Bool)}
    {pivs : List (ℕ × List Bool × Bool)} (hr : RrefInv c pivs)
    (hequiv : ∀ x : BitString c, SolvesPivs pivs x ↔ SolvesWordEqs c eqs x)
    (eq : List Bool × Bool)
    (hfp : gf2FindPivot? c (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).1 = none) :
    StateInv c (eqs ++ [eq])
      (if (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).2 then none else some pivs) := by
  have hred := gf2ReduceRow_spec pivs hr (gf2NormRow c eq.1) (gf2NormRow_length c eq.1) eq.2
  rcases hred with ⟨hcurLen, _, hcurDot⟩
  have hrowZero : ∀ i : Fin c,
      (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).1.getD i.val false = false := by
    intro i
    have hnone := List.find?_eq_none.mp hfp i.val (List.mem_range.mpr i.isLt)
    simpa only [Bool.not_eq_true] using hnone
  have hdotFalse (x : BitString c) :
      listDot (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).1 (List.ofFn x) = false := by
    have hz : (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).1 = List.ofFn (0 : BitString c) := by
      apply List.ext_getElem
      · simpa using hcurLen
      intro i hi hi'
      have hiC : i < c := hcurLen ▸ hi
      have hget : (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).1[i] =
          (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).1.getD i false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hget, hrowZero ⟨i, hiC⟩, List.getElem_ofFn]
      rfl
    rw [hz, listDot_ofFn]
    simp [Bool.zero_eq_false]
  cases hrem : (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hr, fun x => ?_⟩
    rw [hequiv x]
    constructor
    · intro hx e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hx e he
      · have hpivs : SolvesPivs pivs x := (hequiv x).mpr hx
        rw [← listDot_gf2NormRow_ofFn, ← hcurDot x hpivs, hdotFalse x, hrem]
    · intro hx e he
      exact hx e (List.mem_append_left _ he)
  · simp only [↓reduceIte]
    intro x hx
    have hpivs : SolvesPivs pivs x :=
      (hequiv x).mpr fun e he => hx e (List.mem_append_left _ he)
    have heqDot : ofList c eq.1 ⬝ᵥ x = eq.2 := hx eq (by simp)
    rw [← listDot_gf2NormRow_ofFn, ← hcurDot x hpivs, hdotFalse x, hrem] at heqDot
    cases heqDot

private lemma gf2Step_stateInv_pivot {c p : ℕ} {eqs : List (List Bool × Bool)}
    {pivs : List (ℕ × List Bool × Bool)} (hr : RrefInv c pivs)
    (hequiv : ∀ x : BitString c, SolvesPivs pivs x ↔ SolvesWordEqs c eqs x)
    (eq : List Bool × Bool)
    (hfp : gf2FindPivot? c (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).1 = some p) :
    let red := gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2
    StateInv c (eqs ++ [eq]) (some ((p, red.1, red.2) :: gf2ElimCol p red.1 red.2 pivs)) := by
  intro red
  have hred := gf2ReduceRow_spec pivs hr (gf2NormRow c eq.1) (gf2NormRow_length c eq.1) eq.2
  rcases hred with ⟨hcurLen, hcurZero, hcurDot⟩
  obtain ⟨hpLt, hpTrue⟩ := gf2FindPivot?_spec hfp
  refine ⟨rrefInv_step_cons hr hpLt hcurLen hpTrue hcurZero, fun x => ?_⟩
  constructor
  · intro hx
    have hcurSol : listDot red.1 (List.ofFn x) = red.2 :=
      hx (p, red.1, red.2) (List.mem_cons_self ..)
    have hpivs : SolvesPivs pivs x := by
      intro q hq
      by_cases hbit : q.2.1.getD p false
      · have hmem : (q.1, q.2.1.zipWith Bool.xor red.1, q.2.2 ^^ red.2) ∈
            gf2ElimCol p red.1 red.2 pivs := by
          rw [gf2ElimCol, List.mem_map]
          exact ⟨q, hq, by simp only [hbit, ↓reduceIte]⟩
        have hsol := hx _ (List.mem_cons_of_mem _ hmem)
        rw [listDot_zipWith_xor ((hr.row_len q hq).trans hcurLen.symm), hcurSol] at hsol
        simpa [Bool.add_eq_xor] using hsol
      · have hmem : q ∈ gf2ElimCol p red.1 red.2 pivs := by
          rw [gf2ElimCol, List.mem_map]
          exact ⟨q, hq, by simp only [hbit, Bool.false_eq_true, ↓reduceIte]⟩
        exact hx q (List.mem_cons_of_mem _ hmem)
    have hword := (hequiv x).mp hpivs
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hword e he
    · rw [← listDot_gf2NormRow_ofFn, ← hcurDot x hpivs]
      exact hcurSol
  · intro hx
    have hpivs : SolvesPivs pivs x := (hequiv x).mpr fun e he => hx e (List.mem_append_left _ he)
    have hcurSol : listDot red.1 (List.ofFn x) = red.2 := by
      rw [hcurDot x hpivs, listDot_gf2NormRow_ofFn]
      exact hx eq (by simp)
    intro q hq
    simp only [List.mem_cons, gf2ElimCol, List.mem_map] at hq
    rcases hq with rfl | ⟨q₀, hq₀, hqq₀⟩
    · exact hcurSol
    · split_ifs at hqq₀ <;> subst hqq₀
      · rw [listDot_zipWith_xor ((hr.row_len q₀ hq₀).trans hcurLen.symm), hpivs q₀ hq₀,
          hcurSol, Bool.add_eq_xor]
      · exact hpivs q₀ hq₀

private lemma gf2Step_stateInv (c : ℕ) (eqs : List (List Bool × Bool))
    (st : Option (List (ℕ × List Bool × Bool))) (eq : List Bool × Bool)
    (hst : StateInv c eqs st) : StateInv c (eqs ++ [eq]) (gf2Step c st eq) := by
  cases st with
  | none =>
    intro x hx
    exact hst x fun e he => hx e (List.mem_append_left _ he)
  | some pivs =>
    rcases hst with ⟨hr, hequiv⟩
    simp only [gf2Step, Option.elim]
    cases hfp : gf2FindPivot? c (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).1 with
    | none => exact gf2Step_stateInv_noPivot hr hequiv eq hfp
    | some p => exact gf2Step_stateInv_pivot hr hequiv eq hfp

private lemma gf2Run_stateInv (c : ℕ) (eqs : List (List Bool × Bool)) :
    StateInv c eqs (gf2Run c eqs) := by
  have hfold : ∀ (seen todo : List (List Bool × Bool))
      (st : Option (List (ℕ × List Bool × Bool))),
      StateInv c seen st → StateInv c (seen ++ todo) (todo.foldl (gf2Step c) st) := by
    intro seen todo
    induction todo generalizing seen with
    | nil =>
      intro st h
      simpa using h
    | cons eq todo ih =>
      intro st h
      simpa [List.foldl_cons, List.append_assoc] using
        ih (seen ++ [eq]) (gf2Step c st eq) (gf2Step_stateInv c seen st eq h)
  have hbase : StateInv c [] (some []) := by
    refine ⟨⟨by simp, by simp, by simp, by simp, by simp⟩, fun _ => ?_⟩
    simp [SolvesPivs, SolvesWordEqs]
  simpa [gf2Run] using hfold [] eqs (some []) hbase

private lemma find?_eq_some_of_mem_nodup {c : ℕ} {pivs : List (ℕ × List Bool × Bool)}
    (hr : RrefInv c pivs) {q : ℕ × List Bool × Bool} (hq : q ∈ pivs) :
    pivs.find? (fun piv => piv.1 == q.1) = some q := by
  induction pivs with
  | nil => simp at hq
  | cons p ps ih =>
    have hrTail : RrefInv c ps :=
      ⟨(List.nodup_cons.mp hr.nodup_cols).2,
        fun a ha => hr.col_lt a (List.mem_cons_of_mem _ ha),
        fun a ha => hr.row_len a (List.mem_cons_of_mem _ ha),
        fun a ha => hr.pivot_true a (List.mem_cons_of_mem _ ha),
        fun a ha b hb => hr.other_false a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    rcases List.mem_cons.mp hq with rfl | hmem
    · simp
    · have hneq : (p.1 == q.1) = false := by
        have hnot := (List.nodup_cons.mp hr.nodup_cols).1
        have hmemFst : q.1 ∈ ps.map Prod.fst := List.mem_map.mpr ⟨q, hmem, rfl⟩
        exact beq_false_of_ne fun h => hnot (h ▸ hmemFst)
      simp [hneq, ih hrTail hmem]

private lemma find?_eq_none_of_not_mem {pivs : List (ℕ × List Bool × Bool)} {i : ℕ}
    (hi : i ∉ pivs.map Prod.fst) : pivs.find? (fun piv => piv.1 == i) = none :=
  List.find?_eq_none.mpr fun piv hpiv => by
    simp only [beq_iff_eq]
    intro h
    exact hi (List.mem_map.mpr ⟨piv, hpiv, h⟩)

private lemma gf2FreeCols_nodup (c : ℕ) (pivs : List (ℕ × List Bool × Bool)) :
    (gf2FreeCols c pivs).Nodup :=
  List.Nodup.filter _ List.nodup_range

private lemma mem_gf2FreeCols_iff (c : ℕ) (pivs : List (ℕ × List Bool × Bool)) (f : ℕ) :
    f ∈ gf2FreeCols c pivs ↔ f < c ∧ f ∉ pivs.map Prod.fst := by
  simp only [gf2FreeCols, List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.any_eq_false, beq_iff_eq, List.mem_map, not_exists, not_and]

private lemma gf2Particular_length (c : ℕ) (pivs : List (ℕ × List Bool × Bool)) :
    (gf2Particular c pivs).length = c := by
  simp [gf2Particular]

private lemma gf2BasisVec_length (c : ℕ) (pivs : List (ℕ × List Bool × Bool)) (f : ℕ) :
    (gf2BasisVec c pivs f).length = c := by
  simp [gf2BasisVec]

private lemma gf2Basis_lengths (c : ℕ) (pivs : List (ℕ × List Bool × Bool)) :
    ∀ b ∈ gf2Basis c pivs, b.length = c := by
  intro b hb
  rcases List.mem_map.mp hb with ⟨f, _, rfl⟩
  exact gf2BasisVec_length c pivs f

private lemma gf2Basis_length (c : ℕ) (pivs : List (ℕ × List Bool × Bool)) :
    (gf2Basis c pivs).length = (gf2FreeCols c pivs).length := by
  simp [gf2Basis]

private lemma gf2Particular_solves {c : ℕ} {pivs : List (ℕ × List Bool × Bool)}
    (hr : RrefInv c pivs) :
    SolvesPivs pivs (ofList c (gf2Particular c pivs)) := by
  intro piv hpiv
  have hx0 (i : Fin c) : ofList c (gf2Particular c pivs) i =
      (pivs.find? fun q => q.1 == i.val).elim false fun q => q.2.2 := by
    simp [ofList, gf2Particular, i.isLt]
  have hdot : listDot piv.2.1 (List.ofFn (ofList c (gf2Particular c pivs))) =
      ∑ i : Fin c, ofList c piv.2.1 i * ofList c (gf2Particular c pivs) i :=
    listDot_eq_dotProduct (hr.row_len piv hpiv) _
  rw [hdot, Finset.sum_eq_single ⟨piv.1, hr.col_lt piv hpiv⟩]
  · have hpi : ofList c piv.2.1 ⟨piv.1, hr.col_lt piv hpiv⟩ = true := by
      simpa [ofList] using hr.pivot_true piv hpiv
    simp [hpi, hx0, find?_eq_some_of_mem_nodup hr hpiv, Bool.mul_eq_and]
  · intro i _ hi
    have hne : i.val ≠ piv.1 := fun h => hi (Fin.ext h)
    by_cases hmem : i.val ∈ pivs.map Prod.fst
    · rcases List.mem_map.mp hmem with ⟨q, hq, hq1⟩
      have hqf : ofList c piv.2.1 i = false := by
        simpa [ofList, hq1] using hr.other_false q hq piv hpiv (hq1 ▸ hne).symm
      simp [hqf, Bool.mul_eq_and, Bool.zero_eq_false]
    · simp [hx0 i, find?_eq_none_of_not_mem hmem, Bool.mul_eq_and, Bool.zero_eq_false]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma gf2BasisVec_kernel {c : ℕ} {pivs : List (ℕ × List Bool × Bool)} (hr : RrefInv c pivs)
    {f : ℕ} (hfLt : f < c) (hfFree : f ∉ pivs.map Prod.fst) :
    ∀ piv ∈ pivs, listDot piv.2.1 (List.ofFn (ofList c (gf2BasisVec c pivs f))) = false := by
  intro piv hpiv
  let vf := ofList c (gf2BasisVec c pivs f)
  have hvf (i : Fin c) : vf i =
      if i.val == f then true
      else (pivs.find? fun q => q.1 == i.val).elim false fun q => q.2.1.getD f false := by
    simp [vf, ofList, gf2BasisVec, i.isLt]
  have hpivNe : piv.1 ≠ f := fun h => hfFree (List.mem_map.mpr ⟨piv, hpiv, h⟩)
  have hdot : listDot piv.2.1 (List.ofFn vf) = ∑ i : Fin c, ofList c piv.2.1 i * vf i :=
    listDot_eq_dotProduct (hr.row_len piv hpiv) vf
  let ip : Fin c := ⟨piv.1, hr.col_lt piv hpiv⟩
  let ifree : Fin c := ⟨f, hfLt⟩
  have hipNe : ip ≠ ifree := fun h => hpivNe (congrArg Fin.val h)
  have hother (i : Fin c) (hip : i ≠ ip) (hif : i ≠ ifree) : ofList c piv.2.1 i * vf i = false := by
    have hifVal : i.val ≠ f := fun h => hif (Fin.ext h)
    have hipVal : i.val ≠ piv.1 := fun h => hip (Fin.ext h)
    by_cases hmem : i.val ∈ pivs.map Prod.fst
    · rcases List.mem_map.mp hmem with ⟨q, hq, hq1⟩
      have hqf : ofList c piv.2.1 i = false := by
        simpa [ofList, hq1] using hr.other_false q hq piv hpiv (hq1 ▸ hipVal).symm
      simp [hqf, Bool.mul_eq_and]
    · simp [hvf i, hifVal, find?_eq_none_of_not_mem hmem, Bool.mul_eq_and]
  rw [hdot, ← Finset.add_sum_erase _ _ (Finset.mem_univ ip),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hipNe.symm, Finset.mem_univ ifree⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase ip).erase ifree, ofList c piv.2.1 x * vf x = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have hx1 := Finset.mem_erase.mp hx
      have hx2 := Finset.mem_erase.mp hx1.2
      simpa [Bool.zero_eq_false] using hother x hx2.1 hx1.1
  rw [hrest, add_zero]
  have hpVal : ofList c piv.2.1 ip * vf ip = piv.2.1.getD f false := by
    have hpi : ofList c piv.2.1 ip = true := by simpa [ofList, ip] using hr.pivot_true piv hpiv
    have hvfip : vf ip = piv.2.1.getD f false := by
      simp [hvf ip, ip, hpivNe, find?_eq_some_of_mem_nodup hr hpiv]
    simp [hpi, hvfip, Bool.mul_eq_and]
  have hfVal : ofList c piv.2.1 ifree * vf ifree = piv.2.1.getD f false := by
    have hvfFree : vf ifree = true := by simp [hvf ifree, ifree]
    simp [ofList, ifree, hvfFree, Bool.mul_eq_and]
  rw [hpVal, hfVal]
  simp [Bool.add_eq_xor]

private def linComb {c k : ℕ} (x0 : BitString c) (masks : Fin k → BitString c)
    (sel : BitString k) : BitString c :=
  x0 + ∑ i : Fin k, if sel i then masks i else 0

private lemma linComb_encode_left_inv {c : ℕ} {pivs : List (ℕ × List Bool × Bool)}
    (sel : BitString (gf2Basis c pivs).length) :
    ∀ i : Fin (gf2FreeCols c pivs).length,
      (linComb (ofList c (gf2Particular c pivs))
        (fun j => ofList c (gf2Basis c pivs)[j]) sel)
        ⟨(gf2FreeCols c pivs)[i.val],
          ((mem_gf2FreeCols_iff c pivs _).mp (List.getElem_mem i.isLt)).1⟩ =
        sel (Fin.cast (gf2Basis_length c pivs).symm i) := by
  intro i
  let free := gf2FreeCols c pivs
  let basis := gf2Basis c pivs
  let x0 := ofList c (gf2Particular c pivs)
  let masks : Fin basis.length → BitString c := fun j => ofList c basis[j]
  let fi := free[i]
  have hfiSpec := (mem_gf2FreeCols_iff c pivs fi).mp (List.getElem_mem i.isLt)
  let cfi : Fin c := ⟨fi, hfiSpec.1⟩
  have hx0 : x0 cfi = false := by
    simp [x0, ofList, gf2Particular, hfiSpec.1, find?_eq_none_of_not_mem hfiSpec.2, cfi]
  have hlen := gf2Basis_length c pivs
  let j₀ : Fin basis.length := Fin.cast hlen.symm i
  have hsum : (∑ j : Fin basis.length, (if sel j then masks j else 0)) cfi = sel j₀ := by
    have heval (f : Fin basis.length → BitString c) :
        (∑ j : Fin basis.length, f j) cfi = ∑ j : Fin basis.length, f j cfi := by
      simp [Finset.sum_apply]
    rw [heval, Finset.sum_eq_single j₀]
    · have hj0Val : j₀.val = i.val := rfl
      have hget : basis[j₀.val] = gf2BasisVec c pivs fi := by
        simp [basis, gf2Basis, hj0Val, fi, free]
      have hmask : masks j₀ cfi = true := by
        simp [masks, hget, ofList, gf2BasisVec, cfi, hfiSpec.1]
      by_cases hsel : sel j₀ <;> simp [hsel, hmask, Bool.zero_eq_false]
    · intro j _ hj
      have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
      have hjFree : j.val < free.length := hlen ▸ j.isLt
      have hget : basis[j.val] = gf2BasisVec c pivs free[j.val] := by
        simp [basis, gf2Basis, free]
      have hneFree : fi ≠ free[j.val] := fun h =>
        hne ((gf2FreeCols_nodup c pivs).getElem_inj_iff.mp h.symm)
      have hmask : masks j cfi = false := by
        simp [masks, hget, ofList, gf2BasisVec, cfi, hfiSpec.1, hneFree,
          find?_eq_none_of_not_mem hfiSpec.2]
      by_cases hsel : sel j <;> simp [hsel, hmask, Bool.zero_eq_false]
    · intro h
      exact absurd (Finset.mem_univ _) h
  change x0 cfi + (∑ j : Fin basis.length, if sel j then masks j else 0) cfi = sel j₀
  rw [hx0, hsum, Bool.add_eq_xor, Bool.false_xor]

private lemma linComb_solvesPivs {c : ℕ} {pivs : List (ℕ × List Bool × Bool)} (hr : RrefInv c pivs)
    (sel : BitString (gf2Basis c pivs).length) :
    let x0 := ofList c (gf2Particular c pivs)
    let masks : Fin (gf2Basis c pivs).length → BitString c := fun i => ofList c (gf2Basis c pivs)[i]
    SolvesPivs pivs (linComb x0 masks sel) := by
  intro x0 masks piv hpiv
  let b := gf2Basis c pivs
  have hcomb : listDot piv.2.1 (List.ofFn (linComb x0 masks sel)) =
      ofList c piv.2.1 ⬝ᵥ linComb x0 masks sel :=
    listDot_eq_dotProduct (hr.row_len piv hpiv) _
  have hx0Dot : ofList c piv.2.1 ⬝ᵥ x0 = piv.2.2 := by
    rw [← listDot_eq_dotProduct (hr.row_len piv hpiv)]
    exact gf2Particular_solves hr piv hpiv
  have hmaskDot (j : Fin b.length) : ofList c piv.2.1 ⬝ᵥ masks j = false := by
    have hmem : b[j] ∈ gf2Basis c pivs := List.getElem_mem j.isLt
    rcases List.mem_map.mp hmem with ⟨f, hf, hfeq⟩
    have hfSpec := (mem_gf2FreeCols_iff c pivs f).mp hf
    have hkern := gf2BasisVec_kernel hr hfSpec.1 hfSpec.2 piv hpiv
    rw [← listDot_eq_dotProduct (hr.row_len piv hpiv)]
    simpa [masks, b, hfeq] using hkern
  rw [hcomb, linComb, dotProduct_add, hx0Dot, dotProduct_sum]
  have hsumZero : ∑ i : Fin b.length, ofList c piv.2.1 ⬝ᵥ (if sel i then masks i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      by_cases hsel : sel i
      · simpa [hsel, Bool.zero_eq_false] using hmaskDot i
      · simp [hsel]
  rw [hsumZero, add_zero]

private lemma linComb_encode_right_inv {c : ℕ} {pivs : List (ℕ × List Bool × Bool)}
    (hr : RrefInv c pivs) {x : BitString c} (hx : SolvesPivs pivs x) :
    let free := gf2FreeCols c pivs
    let basis := gf2Basis c pivs
    let x0 := ofList c (gf2Particular c pivs)
    let masks : Fin basis.length → BitString c := fun i => ofList c basis[i]
    let sel : BitString basis.length := fun i =>
      x ⟨free[i.val]'(gf2Basis_length c pivs ▸ i.isLt),
        ((mem_gf2FreeCols_iff c pivs _).mp
          (List.getElem_mem (gf2Basis_length c pivs ▸ i.isLt))).1⟩
    linComb x0 masks sel = x := by
  intro free basis x0 masks sel
  set y := linComb x0 masks sel
  have hy : SolvesPivs pivs y := linComb_solvesPivs hr sel
  have hdiffFree (f : ℕ) (hf : f ∈ free) :
      (x + y) ⟨f, ((mem_gf2FreeCols_iff c pivs f).mp hf).1⟩ = false := by
    rcases List.getElem_of_mem hf with ⟨i, hi, rfl⟩
    have hyi := linComb_encode_left_inv sel ⟨i, hi⟩
    have hagree : y ⟨free[i], ((mem_gf2FreeCols_iff c pivs free[i]).mp hf).1⟩ =
        x ⟨free[i], ((mem_gf2FreeCols_iff c pivs free[i]).mp hf).1⟩ := by
      simpa only [y, free, sel, Fin.val_cast] using hyi
    simp [hagree, Bool.add_eq_xor]
  funext i
  have hdiffZero : (x i ^^ y i) = false → x i = y i := by
    cases x i <;> cases y i <;> simp
  apply Eq.symm
  apply hdiffZero
  by_cases hpivMem : i.val ∈ pivs.map Prod.fst
  · rcases List.mem_map.mp hpivMem with ⟨piv, hpiv, hpiv1⟩
    have hxDot : ofList c piv.2.1 ⬝ᵥ x = piv.2.2 := by
      rw [← listDot_eq_dotProduct (hr.row_len piv hpiv)]
      exact hx piv hpiv
    have hyDot : ofList c piv.2.1 ⬝ᵥ y = piv.2.2 := by
      rw [← listDot_eq_dotProduct (hr.row_len piv hpiv)]
      exact hy piv hpiv
    have hsumZero : ofList c piv.2.1 ⬝ᵥ (x + y) = false := by
      rw [dotProduct_add, hxDot, hyDot, Bool.add_eq_xor, Bool.xor_self]
    have hsumExpand : ofList c piv.2.1 ⬝ᵥ (x + y) =
        ∑ r : Fin c, ofList c piv.2.1 r * (x + y) r := rfl
    rw [hsumExpand, Finset.sum_eq_single i] at hsumZero
    · have hgetTrue : ofList c piv.2.1 i = true := by
        simpa [ofList, hpiv1] using hr.pivot_true piv hpiv
      simpa [hgetTrue, Bool.mul_eq_and, Bool.add_eq_xor] using hsumZero
    · intro r _ hri
      have hne : r.val ≠ piv.1 := fun h => hri (Fin.ext (hpiv1 ▸ h))
      by_cases hrFree : r.val ∉ pivs.map Prod.fst
      · have hmem : r.val ∈ free := (mem_gf2FreeCols_iff c pivs r.val).mpr ⟨r.isLt, hrFree⟩
        simp [show (x + y) r = false from hdiffFree r.val hmem, Bool.mul_eq_and, Bool.zero_eq_false]
      · simp only [not_not] at hrFree
        rcases List.mem_map.mp hrFree with ⟨q, hq, hq1⟩
        have hrf : ofList c piv.2.1 r = false := by
          simpa [ofList, hq1] using hr.other_false q hq piv hpiv (hq1 ▸ hne).symm
        simp [hrf, Bool.mul_eq_and, Bool.zero_eq_false]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hmem : i.val ∈ free := (mem_gf2FreeCols_iff c pivs i.val).mpr ⟨i.isLt, hpivMem⟩
    exact hdiffFree i.val hmem

private lemma gf2Solve_spec (c : ℕ) (eqs : List (List Bool × Bool)) :
    match gf2Solve c eqs with
    | none => ∀ x : BitString c, ¬ SolvesWordEqs c eqs x
    | some sol =>
      ∃ (_ : sol.1.length = c) (_ : ∀ b ∈ sol.2, b.length = c)
        (hs : ∀ sel : BitString sol.2.length,
          SolvesWordEqs c eqs (linComb (ofList c sol.1) (fun i => ofList c sol.2[i]) sel)),
        Function.Bijective fun sel : BitString sol.2.length =>
          (⟨linComb (ofList c sol.1) (fun i => ofList c sol.2[i]) sel, hs sel⟩ :
            {x : BitString c // SolvesWordEqs c eqs x}) := by
  have hrun := gf2Run_stateInv c eqs
  cases h : gf2Run c eqs with
  | none =>
    simp only [gf2Solve, h, Option.map_none]
    simpa [h, StateInv] using hrun
  | some pivs =>
    simp only [gf2Solve, h, Option.map_some]
    rw [h] at hrun
    rcases hrun with ⟨hr, hequiv⟩
    have hs : ∀ sel : BitString (gf2Basis c pivs).length,
        SolvesWordEqs c eqs
          (linComb (ofList c (gf2Particular c pivs))
            (fun i => ofList c (gf2Basis c pivs)[i]) sel) :=
      fun sel => (hequiv _).mp (linComb_solvesPivs hr sel)
    refine ⟨gf2Particular_length c pivs, gf2Basis_lengths c pivs, hs, ?_⟩
    constructor
    · intro sel₁ sel₂ hEq
      have hEq' : linComb (ofList c (gf2Particular c pivs))
            (fun i => ofList c (gf2Basis c pivs)[i]) sel₁ =
          linComb (ofList c (gf2Particular c pivs))
            (fun i => ofList c (gf2Basis c pivs)[i]) sel₂ :=
        congrArg Subtype.val hEq
      funext j
      have hlen := gf2Basis_length c pivs
      let jf : Fin (gf2FreeCols c pivs).length := Fin.cast hlen j
      have hj := congrArg (fun z : BitString c =>
        z ⟨(gf2FreeCols c pivs)[jf.val],
          ((mem_gf2FreeCols_iff c pivs _).mp (List.getElem_mem jf.isLt)).1⟩) hEq'
      have h1 := linComb_encode_left_inv sel₁ jf
      have h2 := linComb_encode_left_inv sel₂ jf
      have hc : Fin.cast hlen.symm jf = j := rfl
      simpa only [h1, h2, hc] using hj
    · rintro ⟨x, hx⟩
      have hlen := gf2Basis_length c pivs
      refine ⟨fun i =>
        x ⟨(gf2FreeCols c pivs)[i.val]'(hlen ▸ i.isLt),
          ((mem_gf2FreeCols_iff c pivs _).mp (List.getElem_mem (hlen ▸ i.isLt))).1⟩, ?_⟩
      ext : 1
      exact linComb_encode_right_inv hr ((hequiv x).mpr hx)

private lemma solvesWordEqs_iff_mem_linSol (c : ℕ) (eqs : List (List Bool × Bool))
    (x : BitString c) :
    SolvesWordEqs c eqs x ↔ x ∈ linSol c (eqs.map fun p => (ofList c p.1, p.2)) := by
  rw [mem_linSol_iff]
  constructor
  · intro h p hp
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    exact h e he
  · intro h e he
    exact h (ofList c e.1, e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)

private lemma solvesWordEqs_map_ofFn_iff_mem_linSol (c : ℕ) (eqs : List (BitString c × Bool))
    (x : BitString c) :
    SolvesWordEqs c (eqs.map fun p => (List.ofFn p.1, p.2)) x ↔ x ∈ linSol c eqs := by
  rw [mem_linSol_iff]
  constructor
  · intro h e he
    simpa only [ofList_ofFn] using h (List.ofFn e.1, e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
  · intro h e he
    rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
    simpa only [ofList_ofFn] using h p hp

/-- `gf2Solve c eqs` returns `some _` if and only if the normalized system has a solution. -/
theorem gf2Solve_isSome_iff_nonempty (c : ℕ) (eqs : List (List Bool × Bool)) :
    (gf2Solve c eqs).isSome ↔
      (linSol c (eqs.map fun p => (ofList c p.1, p.2))).Nonempty := by
  have hspec := gf2Solve_spec c eqs
  cases h : gf2Solve c eqs with
  | none =>
    simp only [h] at hspec
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Finset.not_nonempty_iff_eq_empty,
      Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact hspec x ((solvesWordEqs_iff_mem_linSol c eqs x).mpr hx)
  | some sol =>
    simp only [h] at hspec
    rcases hspec with ⟨_, _, hs, _⟩
    simp only [Option.isSome_some, true_iff]
    exact ⟨_, (solvesWordEqs_iff_mem_linSol c eqs _).mp (hs fun _ => false)⟩

/-- `gf2SolveBitString c eqs` returns `some _` if and only if `linSol c eqs` is nonempty. -/
theorem gf2SolveBitString_isSome_iff_nonempty (c : ℕ) (eqs : List (BitString c × Bool)) :
    (gf2SolveBitString c eqs).isSome ↔ (linSol c eqs).Nonempty := by
  have heqs : (eqs.map fun p => (List.ofFn p.1, p.2)).map (fun p => (ofList c p.1, p.2)) = eqs := by
    simp [List.map_map, Function.comp_def]
  rw [gf2SolveBitString, Option.isSome_map, gf2Solve_isSome_iff_nonempty, heqs]

/-- When `gf2SolveBitString c eqs = some (x0, basis)`, `linSol c eqs` is in exact bijection with
Boolean selector combinations over `basis`. -/
theorem mem_linSol_iff_exists_selector_of_gf2SolveBitString {c : ℕ}
    {eqs : List (BitString c × Bool)} {x0 : BitString c} {basis : List (BitString c)}
    (hsolve : gf2SolveBitString c eqs = some (x0, basis)) (x : BitString c) :
    x ∈ linSol c eqs ↔
      ∃ sel : BitString basis.length,
        x = x0 + ∑ i : Fin basis.length, if sel i then basis[i] else 0 := by
  simp only [gf2SolveBitString, Option.map_eq_some_iff] at hsolve
  rcases hsolve with ⟨sol, hsol, hpair⟩
  have hspec := gf2Solve_spec c (eqs.map fun p => (List.ofFn p.1, p.2))
  rw [hsol] at hspec
  rcases hspec with ⟨_, _, hs, hbij⟩
  obtain ⟨hx0, hbasis⟩ := Prod.mk.inj hpair
  subst hx0 hbasis
  have hlenEq : sol.2.length = (sol.2.map (ofList c)).length := by simp
  constructor
  · intro hx
    have hx' := (solvesWordEqs_map_ofFn_iff_mem_linSol c eqs x).mpr hx
    obtain ⟨sel, hsel⟩ := hbij.2 ⟨x, hx'⟩
    have hselVal : linComb (ofList c sol.1) (fun i => ofList c sol.2[i]) sel = x :=
      congrArg Subtype.val hsel
    refine ⟨fun i => sel (Fin.cast hlenEq.symm i), ?_⟩
    rw [← hselVal, linComb]
    congr 1
    refine Finset.sum_equiv (finCongr hlenEq) (fun _ => by simp) fun i _ => ?_
    simp [Fin.cast]
  · rintro ⟨sel, rfl⟩
    let sel' : BitString sol.2.length := fun i => sel (Fin.cast hlenEq i)
    have hselEq : linComb (ofList c sol.1) (fun i => ofList c sol.2[i]) sel' =
        ofList c sol.1 +
          ∑ i : Fin (sol.2.map (ofList c)).length,
            if sel i then (sol.2.map (ofList c))[i] else 0 := by
      rw [linComb]
      congr 1
      refine Finset.sum_equiv (finCongr hlenEq) (fun _ => by simp) fun i _ => ?_
      simp [sel', Fin.cast]
    rw [← hselEq]
    exact (solvesWordEqs_map_ofFn_iff_mem_linSol c eqs _).mp (hs sel')

/-- When `gf2SolveBitString c eqs = some (x0, basis)`, `linSol c eqs` has cardinality
`2 ^ basis.length`. -/
theorem card_linSol_eq_of_gf2SolveBitString {c : ℕ} {eqs : List (BitString c × Bool)}
    {x0 : BitString c} {basis : List (BitString c)}
    (hsolve : gf2SolveBitString c eqs = some (x0, basis)) :
    (linSol c eqs).card = 2 ^ basis.length := by
  simp only [gf2SolveBitString, Option.map_eq_some_iff] at hsolve
  rcases hsolve with ⟨sol, hsol, hpair⟩
  have hspec := gf2Solve_spec c (eqs.map fun p => (List.ofFn p.1, p.2))
  rw [hsol] at hspec
  rcases hspec with ⟨_, _, hs, hbij⟩
  obtain ⟨_, hbasis⟩ := Prod.mk.inj hpair
  subst hbasis
  let e1 := Equiv.ofBijective _ hbij
  let e2 : {x : BitString c // SolvesWordEqs c (eqs.map fun p => (List.ofFn p.1, p.2)) x} ≃
      {x : BitString c // x ∈ linSol c eqs} :=
    Equiv.subtypeEquivRight (solvesWordEqs_map_ofFn_iff_mem_linSol c eqs)
  have hcard : Fintype.card (BitString sol.2.length) =
      Fintype.card {x : BitString c // x ∈ linSol c eqs} :=
    Fintype.card_congr (e1.trans e2)
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
  exact hcard.symm.trans (congrArg (2 ^ ·) (List.length_map (ofList c)).symm)

private lemma sampleGF2AffineWithSeed_of_some {c : ℕ} {sol : List Bool × List (List Bool)}
    (hlen1 : sol.1.length = c) (hlen2 : ∀ b ∈ sol.2, b.length = c)
    (sel : BitString sol.2.length) :
    sol.1.zipWith Bool.xor (listXorSelected c (List.ofFn sel) sol.2) =
      List.ofFn (linComb (ofList c sol.1) (fun i => ofList c sol.2[i]) sel) := by
  let masks : Fin sol.2.length → BitString c := fun i => ofList c sol.2[i]
  have hbasis : sol.2 = List.ofFn fun i : Fin sol.2.length => List.ofFn (masks i) := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have hbi := ofFn_ofList (hlen2 sol.2[i] (List.getElem_mem hi))
    simp [masks, hbi]
  have hxor := listXorSelected_eq_ofFn_sum sel masks
  rw [← hbasis] at hxor
  rw [hxor, linComb, ofFn_add, ofFn_ofList hlen1]

/-- On a consistent word system, `sampleGF2Affine c eqs` returns `some (List.ofFn x)` with `x`
distributed uniformly on `linSol`. -/
theorem eval_sampleGF2Affine_of_nonempty {c : ℕ} {eqs : List (List Bool × Bool)}
    (hne : (linSol c (eqs.map fun p => (ofList c p.1, p.2))).Nonempty) :
    ProbComp.eval (sampleGF2Affine c eqs) =
      (Probability.PMF.uniformOfFinset
        (linSol c (eqs.map fun p => (ofList c p.1, p.2))) hne).map
          fun x => some (List.ofFn x) := by
  have hsome := (gf2Solve_isSome_iff_nonempty c eqs).mpr hne
  obtain ⟨sol, hsol⟩ := Option.isSome_iff_exists.mp hsome
  have hspec := gf2Solve_spec c eqs
  rw [hsol] at hspec
  rcases hspec with ⟨hlen1, hlen2, hs, hbij⟩
  let A := linSol c (eqs.map fun p => (ofList c p.1, p.2))
  let toSub : {x : BitString c // SolvesWordEqs c eqs x} ≃ {x : BitString c // x ∈ A} :=
    Equiv.subtypeEquivRight fun x => solvesWordEqs_iff_mem_linSol c eqs x
  let f : BitString sol.2.length → {x : BitString c // x ∈ A} := fun sel =>
    toSub ⟨linComb (ofList c sol.1) (fun i => ofList c sol.2[i]) sel, hs sel⟩
  have hfBij : Function.Bijective f := toSub.bijective.comp hbij
  have _ : Nonempty {x : BitString c // x ∈ A} := hne.to_subtype
  have hlen : gf2BasisLen c eqs = sol.2.length := by simp [gf2BasisLen, hsol]
  rw [sampleGF2Affine, hlen, ProbComp.eval_map, eval_sampleList, uniformList, PMF.map_comp]
  have hfun : (fun w : List Bool => sampleGF2AffineWithSeed c eqs w) ∘ List.ofFn =
      fun sel : BitString sol.2.length => some (List.ofFn (f sel).val) := by
    funext sel
    simp [sampleGF2AffineWithSeed, hsol, f, toSub,
      sampleGF2AffineWithSeed_of_some hlen1 hlen2 sel]
  rw [hfun]
  have hcomp : (PMF.uniformOfFintype (BitString sol.2.length)).map
        (fun sel => some (List.ofFn (f sel).val)) =
      ((PMF.uniformOfFintype (BitString sol.2.length)).map f).map
        (fun x => some (List.ofFn x.val)) := by
    rw [PMF.map_comp]
    rfl
  have hf : (PMF.uniformOfFintype (BitString sol.2.length)).map f =
      PMF.uniformOfFintype {x : BitString c // x ∈ A} := by
    simpa [Equiv.coe_ofBijective] using
      Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective f hfBij)
  rw [hcomp, hf]
  have hval : ((PMF.uniformOfFintype {x : BitString c // x ∈ A}).map
        (fun x => some (List.ofFn x.val))) =
      ((PMF.uniformOfFintype {x : BitString c // x ∈ A}).map Subtype.val).map
        (fun x => some (List.ofFn x)) := by
    rw [PMF.map_comp]
    rfl
  rw [hval, Probability.PMF.uniformOfFintype_finset_map_val A]

/-- On an inconsistent word system, `sampleGF2Affine c eqs` deterministically returns `none`. -/
theorem eval_sampleGF2Affine_eq_pure_none {c : ℕ} {eqs : List (List Bool × Bool)}
    (he : linSol c (eqs.map fun p => (ofList c p.1, p.2)) = ∅) :
    ProbComp.eval (sampleGF2Affine c eqs) = PMF.pure none := by
  have hnone : gf2Solve c eqs = none := by
    by_contra h
    rcases Option.ne_none_iff_exists'.mp h with ⟨sol, hsol⟩
    have hne := (gf2Solve_isSome_iff_nonempty c eqs).mp (by simp [hsol])
    rw [he] at hne
    exact Finset.not_nonempty_empty hne
  simp [sampleGF2Affine, gf2BasisLen, sampleGF2AffineWithSeed, hnone, sampleList]

/-- On a consistent `BitString c × Bool` system, `sampleGF2AffineBitString c eqs` returns
`some x` distributed uniformly on `linSol c eqs`. -/
theorem eval_sampleGF2AffineBitString_of_nonempty {c : ℕ} {eqs : List (BitString c × Bool)}
    (hne : (linSol c eqs).Nonempty) :
    ProbComp.eval (sampleGF2AffineBitString c eqs) =
      (Probability.PMF.uniformOfFinset (linSol c eqs) hne).map some := by
  let eqsW := eqs.map fun p => (List.ofFn p.1, p.2)
  have heqsW : eqsW.map (fun p => (ofList c p.1, p.2)) = eqs := by
    simp [eqsW, List.map_map, Function.comp_def]
  have hneW : (linSol c (eqsW.map fun p => (ofList c p.1, p.2))).Nonempty := by
    simpa only [heqsW] using hne
  have heval := eval_sampleGF2Affine_of_nonempty hneW
  rw [sampleGF2AffineBitString, ProbComp.eval_map]
  change (ProbComp.eval (sampleGF2Affine c eqsW)).map (Option.map (ofList c)) = _
  rw [heval, PMF.map_comp]
  have hmap : Option.map (ofList c) ∘ (fun x : BitString c => some (List.ofFn x)) = some := by
    funext x
    simp
  rw [hmap]
  have hfin : Probability.PMF.uniformOfFinset (linSol c (eqsW.map fun p => (ofList c p.1, p.2)))
      hneW = Probability.PMF.uniformOfFinset (linSol c eqs) hne := by
    ext x
    simp [Probability.PMF.uniformOfFinset_apply, heqsW]
  rw [hfin]

/-- On an inconsistent `BitString c × Bool` system, `sampleGF2AffineBitString c eqs`
deterministically returns `none`. -/
theorem eval_sampleGF2AffineBitString_eq_pure_none {c : ℕ} {eqs : List (BitString c × Bool)}
    (he : linSol c eqs = ∅) :
    ProbComp.eval (sampleGF2AffineBitString c eqs) = PMF.pure none := by
  let eqsW := eqs.map fun p => (List.ofFn p.1, p.2)
  have heqsW : eqsW.map (fun p => (ofList c p.1, p.2)) = eqs := by
    simp [eqsW, List.map_map, Function.comp_def]
  have heW : linSol c (eqsW.map fun p => (ofList c p.1, p.2)) = ∅ := by
    simpa only [heqsW] using he
  rw [sampleGF2AffineBitString, ProbComp.eval_map]
  change (ProbComp.eval (sampleGF2Affine c eqsW)).map (Option.map (ofList c)) = _
  rw [eval_sampleGF2Affine_eq_pure_none heW, PMF.pure_map]
  rfl

/-- `sampleLinSolWord c eqs` has the finite uniform distribution on `linSol` pushed forward
along `List.ofFn`. -/
theorem eval_sampleLinSolWord {c : ℕ} {eqs : List (List Bool × Bool)}
    (hne : (linSol c (eqs.map fun p => (ofList c p.1, p.2))).Nonempty) :
    ProbComp.eval (sampleLinSolWord c eqs) =
      (Probability.PMF.uniformOfFinset
        (linSol c (eqs.map fun p => (ofList c p.1, p.2))) hne).map List.ofFn := by
  rw [sampleLinSolWord, ProbComp.eval_map, eval_sampleGF2Affine_of_nonempty hne, PMF.map_comp]
  rfl

/-- `sampleLinSol c eqs` evaluates to `Probability.PMF.uniformOfFinset (linSol c eqs) hne`. -/
theorem eval_sampleLinSol {c : ℕ} {eqs : List (BitString c × Bool)}
    (hne : (linSol c eqs).Nonempty) :
    ProbComp.eval (sampleLinSol c eqs) = Probability.PMF.uniformOfFinset (linSol c eqs) hne := by
  rw [sampleLinSol, ProbComp.eval_map, eval_sampleGF2AffineBitString_of_nonempty hne, PMF.map_comp]
  have hid : ((fun o : Option (BitString c) => o.getD 0) ∘ some) = id := rfl
  rw [hid, PMF.map_id]

end Correctness

/-! ### Uniform polynomial-time and strict PPT certificates -/

section Complexity

open Turing.MultiTapeTM.ComputableInPolyTime

/-- Encoding of word-level `𝔽₂` linear equation lists `(row, rhs)`. -/
abbrev encGF2AffineEqs : List (List Bool × Bool) ↪ List Bool :=
  encList (encProd encBits encBool)

private abbrev RrefTable := List (ℕ × List Bool × Bool)

private abbrev encRrefRow : (ℕ × List Bool × Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits encBool)

private abbrev encRrefTable : RrefTable ↪ List Bool :=
  encList encRrefRow

private abbrev encRrefState : Option RrefTable ↪ List Bool :=
  encSilentOption encRrefTable

private abbrev encWordSystem : (ℕ × List (List Bool × Bool)) ↪ List Bool :=
  encProd encUnary (encList (encProd encBits encBool))

private lemma rrefInv_step {c : ℕ} {pivs : RrefTable} (hr : RrefInv c pivs)
    (eq : List Bool × Bool) :
    match gf2Step c (some pivs) eq with
    | none => True
    | some pivs' => RrefInv c pivs' := by
  simp only [gf2Step, Option.elim]
  have hred := gf2ReduceRow_spec pivs hr (gf2NormRow c eq.1) (gf2NormRow_length c eq.1) eq.2
  rcases hred with ⟨hcurLen, hcurZero, _⟩
  cases hfp : gf2FindPivot? c (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).1 with
  | none =>
    dsimp [Option.elim]
    cases (gf2ReduceRow pivs (gf2NormRow c eq.1) eq.2).2 <;> simp [hr]
  | some p =>
    dsimp [Option.elim]
    obtain ⟨hpLt, hpTrue⟩ := gf2FindPivot?_spec hfp
    exact rrefInv_step_cons hr hpLt hcurLen hpTrue hcurZero

private lemma length_encRrefState_le {c : ℕ} {st : Option RrefTable}
    (hinv : match st with | none => True | some pivs => RrefInv c pivs) :
    (encRrefState st).length ≤ c * (8 * c + 7) + 1 := by
  refine length_encOption_le encRrefTable fun pivs hpivs => ?_
  subst hpivs
  have hr : RrefInv c pivs := hinv
  have hcols : (pivs.map Prod.fst).length ≤ c := by
    have hsub : (pivs.map Prod.fst).toFinset ⊆ Finset.range c := by
      intro j hj
      rw [List.mem_toFinset, List.mem_map] at hj
      rcases hj with ⟨q, hq, rfl⟩
      exact Finset.mem_range.mpr (hr.col_lt q hq)
    calc (pivs.map Prod.fst).length
        = (pivs.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hr.nodup_cols).symm
      _ ≤ (Finset.range c).card := Finset.card_le_card hsub
      _ = c := Finset.card_range c
  have hlen : pivs.length ≤ c := by simpa using hcols
  have hlist := length_encList_le_mul encRrefRow (b := 4 * c + 3) hlen fun q hq => by
    have hlt := hr.col_lt q hq
    have hrlen := hr.row_len q hq
    simp only [encRrefRow, length_encProd, encUnary_apply, encBits_apply, encBool_apply,
      List.length_replicate, List.length_singleton, hrlen]
    omega
  exact hlist.trans_eq (by ring)

private lemma computableInPolyTime_gf2NormRow :
    ComputableInPolyTime (fun p : ℕ × List Bool => gf2NormRow p.1 p.2)
      (encProd encUnary encBits) encBits := by
  polytime [gf2NormRow]

private lemma computableInPolyTime_gf2ReduceRow :
    ComputableInPolyTime (fun p : RrefTable × List Bool × Bool => gf2ReduceRow p.1 p.2.1 p.2.2)
      (encProd encRrefTable (encProd encBits encBool)) (encProd encBits encBool) := by
  let step : List Bool × Bool → ℕ × List Bool × Bool → List Bool × Bool :=
    fun acc piv =>
      if acc.1.getD piv.1 false then (acc.1.zipWith Bool.xor piv.2.1, acc.2 ^^ piv.2.2) else acc
  have hstep : ComputableInPolyTime (fun p : (List Bool × Bool) × (ℕ × List Bool × Bool) =>
      step p.1 p.2)
      (encProd (encProd encBits encBool) encRrefRow) (encProd encBits encBool) := by
    polytime [step]
  let encIn := encProd encRrefTable (encProd encBits encBool)
  refine (foldl_inv (encIn := encIn) (encA := encRrefRow)
    (encB := encProd encBits encBool) (encL := encRrefTable)
    (list := Prod.fst) (init := fun p => (p.2.1, p.2.2)) (step := step)
    (fst encRrefTable (encProd encBits encBool))
    (snd encRrefTable (encProd encBits encBool))
    hstep (fun p acc => acc.1.length ≤ p.2.1.length) (fun _ => le_rfl) ?_
    (size := fun p => (encIn p).length) PolyBounded.self ?_).of_enc_eq fun _ => rfl
  · intro p acc q _ hacc
    dsimp [step]
    split_ifs
    · simp only [List.length_zipWith]
      exact (Nat.min_le_left _ _).trans hacc
    · exact hacc
  · intro p acc hacc
    have h1 : (encProd encBits encBool acc).length ≤ (encProd encBits encBool p.2).length := by
      simp only [length_encProd, encBits_apply, encBool_apply, List.length_singleton]
      omega
    exact h1.trans (length_le_encProd_right encRrefTable (encProd encBits encBool) p)

private lemma computableInPolyTime_gf2FindPivot? :
    ComputableInPolyTime (fun p : ℕ × List Bool => gf2FindPivot? p.1 p.2)
      (encProd encUnary encBits) (encSilentOption encUnary) := by
  polytime [gf2FindPivot?]

private lemma computableInPolyTime_gf2ElimCol :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × RrefTable =>
        gf2ElimCol p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encBits) encBool) encRrefTable) encRrefTable := by
  polytime [gf2ElimCol]

private lemma computableInPolyTime_gf2Step :
    ComputableInPolyTime
      (fun p : (ℕ × Option RrefTable) × (List Bool × Bool) => gf2Step p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encRrefState) (encProd encBits encBool)) encRrefState := by
  let encIn := encProd (encProd encUnary encRrefState) (encProd encBits encBool)
  have hc : ComputableInPolyTime (fun p : (ℕ × Option RrefTable) × (List Bool × Bool) => p.1.1)
      encIn encUnary := (fst _ _).fst'
  have hst : ComputableInPolyTime (fun p : (ℕ × Option RrefTable) × (List Bool × Bool) => p.1.2)
      encIn encRrefState := (fst _ _).snd'
  have heq : ComputableInPolyTime (fun p : (ℕ × Option RrefTable) × (List Bool × Bool) => p.2)
      encIn (encProd encBits encBool) := snd _ _
  refine optionElimWithInput hst (.const none) ?_
  let encMid := encProd encIn encRrefTable
  have hc' := hc.comp (fst encIn encRrefTable)
  have heq' := heq.comp (fst encIn encRrefTable)
  have hpivs := snd encIn encRrefTable
  have hnorm := computableInPolyTime_gf2NormRow.comp (hc'.prod heq'.fst')
  have hred := computableInPolyTime_gf2ReduceRow.comp (hpivs.prod (hnorm.prod heq'.snd'))
  have hfp := computableInPolyTime_gf2FindPivot?.comp (hc'.prod hred.fst')
  have hnone := ite' hred.snd' (.const none) ((optionSome encRrefTable).comp hpivs)
  have hcol := snd encMid encUnary
  have hred' := hred.comp (fst encMid encUnary)
  have hcons := (cons encRrefRow).comp
    ((hcol.prod (hred'.fst'.prod hred'.snd')).prod
      (computableInPolyTime_gf2ElimCol.comp
        (((hcol.prod hred'.fst').prod hred'.snd').prod (hpivs.comp (fst encMid encUnary)))))
  exact (optionElimWithInput hfp hnone ((optionSome encRrefTable).comp hcons)).of_enc_eq
    fun _ => rfl

private lemma computableInPolyTime_gf2Run_raw :
    ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) => gf2Run p.1 p.2)
      encWordSystem encRrefState := by
  let inv : (ℕ × List (List Bool × Bool)) → Option RrefTable → Prop := fun p st =>
    match st with | none => True | some pivs => RrefInv p.1 pivs
  have hinvBase : ∀ p : ℕ × List (List Bool × Bool), inv p (some []) :=
    fun _ => ⟨by simp, by simp, by simp, by simp, by simp⟩
  have hinvStep : ∀ p st eq, eq ∈ p.2 → inv p st → inv p (gf2Step p.1 st eq) := by
    intro p st eq _ hst
    cases st with
    | none => dsimp [inv, gf2Step]
    | some pivs => exact rrefInv_step hst eq
  have hsize : PolyBounded (fun p : ℕ × List (List Bool × Bool) => (encWordSystem p).length)
      (fun p => p.1 * (8 * p.1 + 7) + 1) := by
    have hfst : ∀ p : ℕ × List (List Bool × Bool), p.1 ≤ (encWordSystem p).length := by
      intro p
      have h := length_le_encProd_left encUnary (encList (encProd encBits encBool)) p
      simpa [encUnary_apply] using h
    refine PolyBounded.of_forall_le 9 2 fun p => ?_
    have hc := hfst p
    nlinarith
  exact foldlWith_inv (par := Prod.fst) (list := Prod.snd)
    (init := fun _ => some []) (step := gf2Step)
    (fst encUnary (encList (encProd encBits encBool)))
    (snd encUnary (encList (encProd encBits encBool)))
    (.const (some [])) computableInPolyTime_gf2Step inv hinvBase hinvStep hsize
    (fun p st hst => length_encRrefState_le hst)

private lemma computableInPolyTime_gf2Particular :
    ComputableInPolyTime (fun p : ℕ × RrefTable => gf2Particular p.1 p.2)
      (encProd encUnary encRrefTable) encBits := by
  polytime [gf2Particular]

private lemma computableInPolyTime_gf2FreeCols :
    ComputableInPolyTime (fun p : ℕ × RrefTable => gf2FreeCols p.1 p.2)
      (encProd encUnary encRrefTable) (encList encUnary) := by
  polytime [gf2FreeCols]

private lemma computableInPolyTime_gf2BasisVec :
    ComputableInPolyTime (fun p : (ℕ × RrefTable) × ℕ => gf2BasisVec p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encRrefTable) encUnary) encBits := by
  polytime [gf2BasisVec]

private lemma computableInPolyTime_gf2Basis :
    ComputableInPolyTime (fun p : ℕ × RrefTable => gf2Basis p.1 p.2)
      (encProd encUnary encRrefTable) (encList encBits) := by
  have _ := computableInPolyTime_gf2FreeCols
  have _ := computableInPolyTime_gf2BasisVec
  polytime [gf2Basis]

private lemma computableInPolyTime_gf2Solve_raw :
    ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) => gf2Solve p.1 p.2)
      encWordSystem (encSilentOption (encProd encBits (encList encBits))) := by
  have _ := computableInPolyTime_gf2Run_raw
  have _ := computableInPolyTime_gf2Particular
  have _ := computableInPolyTime_gf2Basis
  polytime [gf2Solve]

/-- Evaluate `gf2Solve` in uniform polynomial time with unary column width `c`. -/
@[fun_prop]
theorem computableInPolyTime_gf2Solve {α : Type} {encode : α ↪ List Bool}
    {c : α → ℕ} {eqs : α → List (List Bool × Bool)}
    (hc : ComputableInPolyTime c encode encUnary)
    (heqs : ComputableInPolyTime eqs encode encGF2AffineEqs) :
    ComputableInPolyTime (fun a => gf2Solve (c a) (eqs a)) encode
      (encSilentOption (encProd encBits (encList encBits))) :=
  computableInPolyTime_gf2Solve_raw.comp (hc.prod heqs)

/-- Compute the random-seed bit count `gf2BasisLen` in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_gf2BasisLen {α : Type} {encode : α ↪ List Bool}
    {c : α → ℕ} {eqs : α → List (List Bool × Bool)}
    (hc : ComputableInPolyTime c encode encUnary)
    (heqs : ComputableInPolyTime eqs encode encGF2AffineEqs) :
    ComputableInPolyTime (fun a => gf2BasisLen (c a) (eqs a)) encode encUnary := by
  polytime [gf2BasisLen]

/-- Compute `sampleGF2AffineWithSeed` in uniform polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_sampleGF2AffineWithSeed {α : Type} {encode : α ↪ List Bool}
    {c : α → ℕ} {eqs : α → List (List Bool × Bool)} {seed : α → List Bool}
    (hc : ComputableInPolyTime c encode encUnary)
    (heqs : ComputableInPolyTime eqs encode encGF2AffineEqs)
    (hseed : ComputableInPolyTime seed encode encBits) :
    ComputableInPolyTime (fun a => sampleGF2AffineWithSeed (c a) (eqs a) (seed a))
      encode (encSilentOption encBits) := by
  polytime [sampleGF2AffineWithSeed]

/-- `sampleGF2Affine` runs in uniform strict probabilistic polynomial time when `c` is unary. -/
theorem isPPTOn_sampleGF2Affine {α : Type} {encode : α ↪ List Bool}
    {c : α → ℕ} {eqs : α → List (List Bool × Bool)}
    (hc : ComputableInPolyTime c encode encUnary)
    (heqs : ComputableInPolyTime eqs encode encGF2AffineEqs) :
    IsPPTOn encode (encSilentOption encBits) (fun a => sampleGF2Affine (c a) (eqs a)) :=
  IsPPTOn.of_seeded (by polytime)
    (by polytime : ComputableInPolyTime
      (fun p : α × List Bool => sampleGF2AffineWithSeed (c p.1) (eqs p.1) p.2)
      (encProd encode encBits) (encSilentOption encBits))

/-- `sampleLinSolWord` runs in uniform strict probabilistic polynomial time when `c` is unary. -/
theorem isPPTOn_sampleLinSolWord {α : Type} {encode : α ↪ List Bool}
    {c : α → ℕ} {eqs : α → List (List Bool × Bool)}
    (hc : ComputableInPolyTime c encode encUnary)
    (heqs : ComputableInPolyTime eqs encode encGF2AffineEqs) :
    IsPPTOn encode encBits (fun a => sampleLinSolWord (c a) (eqs a)) := by
  have hget : ComputableInPolyTime
      (fun p : α × List Bool => (sampleGF2AffineWithSeed (c p.1) (eqs p.1) p.2).getD
        (List.replicate (c p.1) false))
      (encProd encode encBits) encBits := by
    polytime
  simpa only [sampleLinSolWord, sampleGF2Affine, Functor.map_map] using
    IsPPTOn.of_seeded (by polytime) hget

end Complexity

end Cslib.Crypto.Protocols.UC.HCom
