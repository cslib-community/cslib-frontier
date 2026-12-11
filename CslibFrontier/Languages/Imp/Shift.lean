/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Languages.Imp.Semantics
import Mathlib.Computability.Primrec.List

/-!
# Variable Shifting and Cantor Pairing Macros in IMP

This module defines variable-index shifting (`shiftStmt`) with state framing (`State.dropVars`,
`State.splice`), proves semantic correctness and primitive recursiveness of shifting, and
constructs `IMP` statement macros for Cantor pairing (`stmtPair`) and unpairing (`stmtUnpair`).

## Main definitions

* `Cslib.Languages.Imp.State.dropVars`, `State.splice`: state framing operations.
* `Cslib.Languages.Imp.shiftStmt`: variable shifting of statements by `k`.
* `Cslib.Languages.Imp.stmtPair`, `stmtUnpair`: `IMP` Cantor pairing and unpairing macros.

## Main results

* `Cslib.Languages.Imp.evalStmt_shiftStmt_iff`: operational correctness and framing of
  `shiftStmt`.
* `Cslib.Languages.Imp.primrec_shiftStmt`: primitive recursiveness of `shiftStmt`.
* `Cslib.Languages.Imp.evalStmt_stmtPair`, `evalStmt_stmtUnpair`: correctness of the
  Cantor pairing and unpairing macros.
-/

public section

namespace Cslib.Languages.Imp

/-! ### Variable shifting and state framing -/

/-- Drop the first `k` variables from a state (`(σ.dropVars k).get v = σ.get (v + k)`). -/
def State.dropVars (σ : State) (k : ℕ) : State :=
  ⟨σ.vals.drop k, by
    intro hlast
    cases h : σ.vals.drop k with
    | nil => simp [h] at hlast
    | cons y ys =>
      have hlen : k < σ.vals.length := by
        by_contra hle
        have : σ.vals.drop k = [] := List.drop_eq_nil_of_le (not_lt.1 hle)
        simp [this] at h
      have hlast_eq : (σ.vals.drop k).getLast? = σ.vals.getLast? := by
        rw [List.getLast?_drop]
        have : ¬σ.vals.length ≤ k := not_le.2 hlen
        simp [this]
      exact σ.no_trailing_zero (hlast_eq.symm.trans hlast)⟩

/-- Reading variable `v` in `σ.dropVars k` reads variable `v + k` in `σ`. -/
@[simp]
theorem State.get_dropVars (σ : State) (k v : ℕ) : (σ.dropVars k).get v = σ.get (v + k) := by
  simp [State.dropVars, State.get, List.getD_eq_getElem?_getD, List.getElem?_drop, add_comm]

/-- Splice two states at index `k`: variables `< k` come from `σ`, variables `≥ k` from `τ`. -/
def State.splice (k : ℕ) (σ τ : State) : State :=
  let n := k + τ.vals.length
  let l := (List.range n).map fun v ↦ if v < k then σ.get v else τ.get (v - k)
  State.ofList l

/-- Reading a variable `< k` in `State.splice k σ τ` returns `σ.get v`. -/
theorem State.get_splice_lt {k v : ℕ} (h : v < k) (σ τ : State) :
    (State.splice k σ τ).get v = σ.get v := by
  rw [State.splice, State.get_ofList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega)]
  simp [h]

/-- Reading a variable `≥ k` in `State.splice k σ τ` returns `τ.get (v - k)`. -/
theorem State.get_splice_ge {k v : ℕ} (h : k ≤ v) (σ τ : State) :
    (State.splice k σ τ).get v = τ.get (v - k) := by
  rw [State.splice, State.get_ofList]
  by_cases hlt : v < k + τ.vals.length
  · have hnot : ¬v < k := not_lt.2 h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp [hnot]
  · have hge : τ.vals.length ≤ v - k := by omega
    have hnone1 : (List.range (k + τ.vals.length))[v]? = none :=
      List.getElem?_eq_none (by simp only [List.length_range]; omega)
    have hnone2 : τ.vals[v - k]? = none := List.getElem?_eq_none hge
    simp [State.get, List.getD_eq_getElem?_getD, hnone1, hnone2]

/-- Dropping `k` variables from `State.splice k σ τ` recovers `τ`. -/
@[simp]
theorem State.dropVars_splice (k : ℕ) (σ τ : State) :
    (State.splice k σ τ).dropVars k = τ := by
  apply State.ext_get
  intro v
  rw [State.get_dropVars, State.get_splice_ge (by omega)]
  simp

/-- Splicing `σ` with `σ.dropVars k` recovers `σ`. -/
@[simp]
theorem State.splice_dropVars (k : ℕ) (σ : State) :
    State.splice k σ (σ.dropVars k) = σ := by
  apply State.ext_get
  intro v
  by_cases h : v < k
  · exact State.get_splice_lt h σ _
  · rw [State.get_splice_ge (not_lt.1 h), State.get_dropVars]
    congr 1
    omega

private theorem splice_splice (k : ℕ) (σ τ π : State) :
    State.splice k (State.splice k σ τ) π = State.splice k σ π := by
  apply State.ext_get
  intro v
  by_cases hv : v < k
  · rw [State.get_splice_lt hv, State.get_splice_lt hv, State.get_splice_lt hv]
  · rw [State.get_splice_ge (not_lt.1 hv), State.get_splice_ge (not_lt.1 hv)]

private def shiftAExp (k : ℕ) : AExp → AExp
  | .zero => .zero
  | .one => .one
  | .var v => .var (v + k)
  | .add e₁ e₂ => .add (shiftAExp k e₁) (shiftAExp k e₂)
  | .sub e₁ e₂ => .sub (shiftAExp k e₁) (shiftAExp k e₂)
  | .mul e₁ e₂ => .mul (shiftAExp k e₁) (shiftAExp k e₂)
  | .div e₁ e₂ => .div (shiftAExp k e₁) (shiftAExp k e₂)

private def shiftBExp (k : ℕ) : BExp → BExp
  | .tt => .tt
  | .ff => .ff
  | .not b => .not (shiftBExp k b)
  | .and b₁ b₂ => .and (shiftBExp k b₁) (shiftBExp k b₂)
  | .lt e₁ e₂ => .lt (shiftAExp k e₁) (shiftAExp k e₂)
  | .eq e₁ e₂ => .eq (shiftAExp k e₁) (shiftAExp k e₂)

/-- Shift all variable indices in a statement by `k`. -/
def shiftStmt (k : ℕ) : Stmt → Stmt
  | .assign v e => .assign (v + k) (shiftAExp k e)
  | .seq s₁ s₂ => .seq (shiftStmt k s₁) (shiftStmt k s₂)
  | .ifThen b s => .ifThen (shiftBExp k b) (shiftStmt k s)
  | .whileDo b s => .whileDo (shiftBExp k b) (shiftStmt k s)

@[simp]
private theorem evalAExp_shiftAExp (k : ℕ) (σ : State) (e : AExp) :
    evalAExp σ (shiftAExp k e) = evalAExp (σ.dropVars k) e := by
  induction e with
  | zero | one => rfl
  | var _ => simp [shiftAExp, evalAExp]
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | div _ _ ih₁ ih₂ =>
    simp [shiftAExp, evalAExp, ih₁, ih₂]

@[simp]
private theorem evalBExp_shiftBExp (k : ℕ) (σ : State) (b : BExp) :
    evalBExp σ (shiftBExp k b) = evalBExp (σ.dropVars k) b := by
  induction b with
  | tt | ff => rfl
  | not _ ih => simp [shiftBExp, evalBExp, ih]
  | and _ _ ih₁ ih₂ => simp [shiftBExp, evalBExp, ih₁, ih₂]
  | lt _ _ | eq _ _ => simp [shiftBExp, evalBExp]

private theorem splice_set (k : ℕ) (σ τ : State) (v : ℕ) (z : ℤ) :
    State.splice k σ (τ.set v z) = (State.splice k σ τ).set (v + k) z := by
  apply State.ext_get
  intro w
  by_cases hlt : w < k
  · have hne : w ≠ v + k := by omega
    rw [State.get_splice_lt hlt, State.get_set_ne _ hne, State.get_splice_lt hlt]
  · have hge : k ≤ w := not_lt.1 hlt
    rw [State.get_splice_ge hge]
    by_cases hw : w = v + k
    · subst hw
      simp
    · have hw' : w - k ≠ v := by omega
      rw [State.get_set_ne _ hw', State.get_set_ne _ hw, State.get_splice_ge hge]

private theorem execStmt_shiftStmt (k fuel : ℕ) (s : Stmt) (σ : State) :
    execStmt fuel (shiftStmt k s) σ =
      (execStmt fuel s (σ.dropVars k)).map (State.splice k σ) := by
  induction fuel generalizing s σ with
  | zero => rfl
  | succ fuel ih =>
    have continueShift (t : Stmt) (τ : State) :
        execStmt fuel (shiftStmt k t) (State.splice k σ τ) =
          (execStmt fuel t τ).map (State.splice k σ) := by
      have hsplice : State.splice k (State.splice k σ τ) = State.splice k σ :=
        funext (splice_splice k σ τ)
      rw [ih t, State.dropVars_splice, hsplice]
    cases s with
    | assign v e =>
      simp only [shiftStmt, execStmt, evalAExp_shiftAExp, Option.map_some,
        splice_set, State.splice_dropVars]
    | seq s₁ s₂ =>
      simp only [shiftStmt, execStmt, ih s₁]
      cases execStmt fuel s₁ (σ.dropVars k) with
      | none => rfl
      | some τ => exact continueShift s₂ τ
    | ifThen b s =>
      simp only [shiftStmt, execStmt, evalBExp_shiftBExp]
      split
      · exact ih s σ
      · simp only [Option.map_some, State.splice_dropVars]
    | whileDo b s =>
      simp only [shiftStmt, execStmt, evalBExp_shiftBExp]
      split
      · rw [ih s]
        cases execStmt fuel s (σ.dropVars k) with
        | none => rfl
        | some τ => exact continueShift (.whileDo b s) τ
      · simp only [Option.map_some, State.splice_dropVars]

/-- Soundness of variable shifting: executing `shiftStmt k s` preserves every variable `< k`
and executes `s` on the shifted state `dropVars k`. -/
theorem evalStmt_shiftStmt_iff (k : ℕ) {s : Stmt} {σ π : State} :
    EvalStmt (shiftStmt k s) σ π ↔
      EvalStmt s (σ.dropVars k) (π.dropVars k) ∧ ∀ v < k, π.get v = σ.get v := by
  simp only [evalStmt_iff_exists_execStmt, execStmt_shiftStmt, Option.map_eq_some_iff]
  constructor
  · rintro ⟨fuel, τ, hτ, rfl⟩
    exact ⟨⟨fuel, by simpa only [State.dropVars_splice] using hτ⟩,
      fun _ hv ↦ State.get_splice_lt hv _ _⟩
  · rintro ⟨⟨fuel, h⟩, hpres⟩
    refine ⟨fuel, π.dropVars k, h, State.ext_get fun v ↦ ?_⟩
    by_cases hv : v < k
    · rw [State.get_splice_lt hv, hpres v hv]
    · rw [State.get_splice_ge (not_lt.1 hv), State.get_dropVars]
      congr 1
      omega

private theorem primrec₂_denumerable_rec {α : Type} [Denumerable α] (f : ℕ → α → α)
    (decode : ℕ → α) (hdec : decode = Denumerable.ofNat α)
    (default : α) (off d : ℕ)
    (step : ℕ → ℕ → ℕ → ℕ → α → α → α → α)
    (hstep : ∀ {γ : Type} [Primcodable γ]
        {fk flen fq fr : γ → ℕ} {fv0 fv1 fv2 : γ → α},
        Primrec fk → Primrec flen → Primrec fq → Primrec fr →
        Primrec fv0 → Primrec fv1 → Primrec fv2 →
        Primrec fun x ↦ step (fk x) (flen x) (fq x) (fr x) (fv0 x) (fv1 x) (fv2 x))
    (hrec : ∀ k n (v0 v1 v2 : α),
      ((n - off) / d < n → v0 = f k (decode ((n - off) / d)) ∧
        v1 = f k (decode ((n - off) / d).unpair.1) ∧
        v2 = f k (decode ((n - off) / d).unpair.2)) →
      f k (decode n) = step k n ((n - off) / d) ((n - off) % d) v0 v1 v2) :
    Primrec₂ f := by
  subst hdec
  have hgetD (k n i : ℕ) (hi : i < n) :
      ((List.range n).map fun j ↦ f k (Denumerable.ofNat α j)).getD i default =
        f k (Denumerable.ofNat α i) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]
  have hlen : Primrec (fun p : ℕ × List α ↦ p.2.length) := Primrec.list_length.comp Primrec.snd
  have hm := Primrec.nat_sub.comp hlen (Primrec.const off)
  have hq := Primrec.nat_div.comp hm (Primrec.const d)
  have hr := Primrec.nat_mod.comp hm (Primrec.const d)
  have hg : Primrec₂ fun (k : ℕ) (prev : List α) ↦
      let len := prev.length
      let q := (len - off) / d
      some (step k len q ((len - off) % d)
        (prev.getD q default) (prev.getD q.unpair.1 default) (prev.getD q.unpair.2 default)) :=
    Primrec.option_some.comp <| hstep Primrec.fst hlen hq hr
      ((Primrec.list_getD default).comp Primrec.snd hq)
      ((Primrec.list_getD default).comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq)))
      ((Primrec.list_getD default).comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq)))
  have hnat : Primrec₂ fun (k n : ℕ) ↦ f k (Denumerable.ofNat α n) := by
    refine Primrec.nat_strong_rec _ hg fun k n ↦ ?_
    simp only [List.length_map, List.length_range]
    refine congrArg some (hrec k n _ _ _ fun hq_lt ↦ ⟨hgetD _ _ _ hq_lt, ?_, ?_⟩).symm
    · exact hgetD _ _ _ (((n - off) / d).unpair_left_le.trans_lt hq_lt)
    · exact hgetD _ _ _ (((n - off) / d).unpair_right_le.trans_lt hq_lt)
  exact (hnat.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun ⟨k, x⟩ ↦ by
    rw [Denumerable.ofNat_encode]

private theorem primrec_shiftAExp : Primrec₂ shiftAExp := by
  refine primrec₂_denumerable_rec shiftAExp decodeAExp rfl .zero 2 5
    (fun k len q r _ v1 v2 ↦
      if len = 0 then .zero
      else if len = 1 then .one
      else if r = 0 then .var (q + k)
      else if r = 1 then .add v1 v2
      else if r = 2 then .sub v1 v2
      else if r = 3 then .mul v1 v2
      else .div v1 v2)
    (fun hk hlen hq hr _ hv1 hv2 ↦
      Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const AExp.zero) <|
      Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) (Primrec.const AExp.one) <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
        (primrec_aexp_var.comp (Primrec.nat_add.comp hq hk)) <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (primrec_aexp_add.comp hv1 hv2) <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (primrec_aexp_sub.comp hv1 hv2) <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) (primrec_aexp_mul.comp hv1 hv2)
        (primrec_aexp_div.comp hv1 hv2)) ?_
  intro k n v0 v1 v2 hv
  match n with
  | 0 | 1 => simp [decodeAExp, shiftAExp]
  | m + 2 =>
    obtain ⟨-, rfl, rfl⟩ := hv (by omega)
    have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
    simp only [decodeAExp, Nat.add_sub_cancel]
    generalize m % 5 = r at hlt
    match r with
    | 0 | 1 | 2 | 3 | 4 => simp [shiftAExp]
    | _ + 5 => omega

private theorem primrec_shiftBExp : Primrec₂ shiftBExp := by
  refine primrec₂_denumerable_rec shiftBExp decodeBExp rfl .ff 2 4
    (fun k len q r bq b1 b2 ↦
      let a1 := shiftAExp k (decodeAExp q.unpair.1)
      let a2 := shiftAExp k (decodeAExp q.unpair.2)
      if len = 0 then .tt
      else if len = 1 then .ff
      else if r = 0 then .not bq
      else if r = 1 then .and b1 b2
      else if r = 2 then .lt a1 a2
      else .eq a1 a2)
    (fun hk hlen hq hr hbq hb1 hb2 ↦
      let ha1 := primrec_shiftAExp.comp hk
        ((Primrec.ofNat (α := AExp)).comp (Primrec.fst.comp (Primrec.unpair.comp hq)))
      let ha2 := primrec_shiftAExp.comp hk
        ((Primrec.ofNat (α := AExp)).comp (Primrec.snd.comp (Primrec.unpair.comp hq)))
      Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const BExp.tt) <|
      Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1)) (Primrec.const BExp.ff) <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (primrec_bexp_not.comp hbq) <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (primrec_bexp_and.comp hb1 hb2) <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (primrec_bexp_lt.comp ha1 ha2)
        (primrec_bexp_eq.comp ha1 ha2)) ?_
  intro k n v0 v1 v2 hv
  match n with
  | 0 | 1 => simp [decodeBExp, shiftBExp]
  | m + 2 =>
    obtain ⟨rfl, rfl, rfl⟩ := hv (by omega)
    have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
    simp only [decodeBExp, Nat.add_sub_cancel]
    generalize m % 4 = r at hlt
    match r with
    | 0 | 1 | 2 | 3 => simp [shiftBExp]
    | _ + 4 => omega

/-- Primitive recursiveness of `shiftStmt`. -/
theorem primrec_shiftStmt : Primrec₂ shiftStmt := by
  refine primrec₂_denumerable_rec shiftStmt decodeStmt rfl Stmt.noop 0 4
    (fun k _ q r _ s1 s2 ↦
      let b1 := shiftBExp k (decodeBExp q.unpair.1)
      if r = 0 then .assign (q.unpair.1 + k) (shiftAExp k (decodeAExp q.unpair.2))
      else if r = 1 then .seq s1 s2
      else if r = 2 then .ifThen b1 s2
      else .whileDo b1 s2)
    (fun hk _ hq hr _ hs1 hs2 ↦
      let hq1 := Primrec.fst.comp (Primrec.unpair.comp hq)
      let hq2 := Primrec.snd.comp (Primrec.unpair.comp hq)
      let ha2 := primrec_shiftAExp.comp hk ((Primrec.ofNat (α := AExp)).comp hq2)
      let hb1 := primrec_shiftBExp.comp hk ((Primrec.ofNat (α := BExp)).comp hq1)
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
        (primrec_stmt_assign.comp (Primrec.nat_add.comp hq1 hk) ha2) <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (primrec_stmt_seq.comp hs1 hs2) <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (primrec_stmt_ifThen.comp hb1 hs2)
        (primrec_stmt_whileDo.comp hb1 hs2)) ?_
  intro k n v0 v1 v2 hv
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  rw [decodeStmt]
  split
  · next h0 => simp [h0, shiftStmt]
  · next h1 =>
    obtain ⟨-, rfl, rfl⟩ := hv (by omega)
    simp [h1, shiftStmt]
  · next h2 =>
    obtain ⟨-, -, rfl⟩ := hv (by omega)
    simp [h2, shiftStmt]
  · next h3 =>
    have h3' : n % 4 = 3 := by omega
    obtain ⟨-, -, rfl⟩ := hv (by omega)
    simp [h3', shiftStmt]

/-! ### IMP gadgets for Cantor pairing and unpairing -/

/-- `IMP` statement computing `outVar := Nat.pair aVar bVar`
(for distinct `outVar ≠ aVar, bVar`). -/
def stmtPair (aVar bVar outVar : ℕ) : Stmt :=
  .seq
    (.assign outVar (.add (.add (.mul (.var aVar) (.var aVar)) (.var aVar)) (.var bVar)))
    (.ifThen (.lt (.var aVar) (.var bVar))
      (.assign outVar (.add (.mul (.var bVar) (.var bVar)) (.var aVar))))

/-- Correctness of `stmtPair`. -/
theorem evalStmt_stmtPair {aVar bVar outVar : ℕ} (ha : outVar ≠ aVar) (hb : outVar ≠ bVar)
    {σ : State} {a b : ℕ} (hσa : σ.get aVar = a) (hσb : σ.get bVar = b) :
    EvalStmt (stmtPair aVar bVar outVar) σ (σ.set outVar (Nat.pair a b : ℤ)) := by
  have h1 : EvalStmt
      (.assign outVar (.add (.add (.mul (.var aVar) (.var aVar)) (.var aVar)) (.var bVar)))
      σ (σ.set outVar ((a * a + a + b : ℕ) : ℤ)) := by
    have he : evalAExp σ (.add (.add (.mul (.var aVar) (.var aVar)) (.var aVar)) (.var bVar)) =
        ((a * a + a + b : ℕ) : ℤ) := by
      simp [evalAExp, hσa, hσb]
    rw [← he]
    exact EvalStmt.assign _ _ σ
  set τ := σ.set outVar ((a * a + a + b : ℕ) : ℤ)
  have hτa : τ.get aVar = a := by rw [State.get_set_ne σ ha.symm, hσa]
  have hτb : τ.get bVar = b := by rw [State.get_set_ne σ hb.symm, hσb]
  by_cases hlt : a < b
  · have hb_true : evalBExp τ (.lt (.var aVar) (.var bVar)) = true := by
      simp [evalBExp, evalAExp, hτa, hτb, hlt]
    have h2 : EvalStmt (.assign outVar (.add (.mul (.var bVar) (.var bVar)) (.var aVar)))
        τ (σ.set outVar (Nat.pair a b : ℤ)) := by
      have he : evalAExp τ (.add (.mul (.var bVar) (.var bVar)) (.var aVar)) =
          (Nat.pair a b : ℤ) := by
        simp [evalAExp, hτa, hτb, Nat.pair, hlt]
      rw [← State.set_set_same σ outVar ((a * a + a + b : ℕ) : ℤ), ← he]
      exact EvalStmt.assign _ _ τ
    exact EvalStmt.seq h1 (EvalStmt.ifTrue hb_true h2)
  · have hb_false : evalBExp τ (.lt (.var aVar) (.var bVar)) = false := by
      simp [evalBExp, evalAExp, hτa, hτb, hlt]
    have hEq : τ = σ.set outVar (Nat.pair a b : ℤ) := by
      simp [τ, Nat.pair, hlt]
    rw [← hEq]
    exact EvalStmt.seq h1 (EvalStmt.ifFalse hb_false)

/-- `IMP` statement computing `(lVar, rVar) := Nat.unpair inVar` using scratch `sVar`. -/
def stmtUnpair (inVar lVar rVar sVar : ℕ) : Stmt :=
  let rem := AExp.sub (.var inVar) (.mul (.var sVar) (.var sVar))
  .seq (.assign sVar .zero) <|
  .seq (.whileDo
      (.lt (.mul (.add (.var sVar) .one) (.add (.var sVar) .one)) (.add (.var inVar) .one))
      (.assign sVar (.add (.var sVar) .one))) <|
  .seq (.assign lVar (.var sVar)) <|
  .seq (.assign rVar (.sub rem (.var sVar))) <|
  .ifThen (.lt rem (.var sVar))
    (.seq (.assign lVar rem) (.assign rVar (.var sVar)))

private theorem evalStmt_sqrtLoop {inVar sVar : ℕ} (his : sVar ≠ inVar)
    {σ : State} {n : ℕ} (hσ : σ.get inVar = n) {k : ℕ} (hk : k ≤ Nat.sqrt n) :
    EvalStmt
      (.whileDo
        (.lt (.mul (.add (.var sVar) .one) (.add (.var sVar) .one)) (.add (.var inVar) .one))
        (.assign sVar (.add (.var sVar) .one)))
      (σ.set sVar (k : ℤ))
      (σ.set sVar (Nat.sqrt n : ℤ)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    have hkEq : k = Nat.sqrt n := by omega
    subst hkEq
    apply EvalStmt.whileFalse
    have hgt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
      simpa [sq] using Nat.lt_succ_sqrt' n
    have hgetIn : (σ.set sVar (Nat.sqrt n : ℤ)).get inVar = n := by
      rw [State.get_set_ne σ his.symm, hσ]
    simp only [evalBExp, evalAExp, State.get_set_self, hgetIn, decide_eq_false_iff_not, not_lt]
    exact_mod_cast (show n + 1 ≤ (Nat.sqrt n + 1) * (Nat.sqrt n + 1) by omega)
  | succ d ih =>
    have hlt : k + 1 ≤ Nat.sqrt n := by omega
    have hsq : (k + 1) * (k + 1) ≤ n := Nat.le_sqrt.1 hlt
    have hgetIn : (σ.set sVar (k : ℤ)).get inVar = n := by
      rw [State.get_set_ne σ his.symm, hσ]
    have hb : evalBExp (σ.set sVar (k : ℤ))
        (.lt (.mul (.add (.var sVar) .one) (.add (.var sVar) .one)) (.add (.var inVar) .one)) =
        true := by
      simp only [evalBExp, evalAExp, State.get_set_self, hgetIn, decide_eq_true_eq]
      exact_mod_cast (show (k + 1) * (k + 1) < n + 1 by omega)
    have hstep : EvalStmt (.assign sVar (.add (.var sVar) .one))
        (σ.set sVar (k : ℤ)) (σ.set sVar ((k + 1 : ℕ) : ℤ)) := by
      simpa [evalAExp] using EvalStmt.assign sVar (.add (.var sVar) .one) (σ.set sVar (k : ℤ))
    exact EvalStmt.whileTrue hb hstep (ih hlt (by omega))

/-- Correctness of `stmtUnpair`. -/
theorem evalStmt_stmtUnpair {inVar lVar rVar sVar : ℕ}
    (hil : lVar ≠ inVar) (hir : rVar ≠ inVar) (his : sVar ≠ inVar)
    (hls : sVar ≠ lVar) (hrs : sVar ≠ rVar)
    {σ : State} {n : ℕ} (hσ : σ.get inVar = n) :
    EvalStmt (stmtUnpair inVar lVar rVar sVar) σ
      (((σ.set sVar (Nat.sqrt n : ℤ)).set lVar (n.unpair.1 : ℤ)).set rVar (n.unpair.2 : ℤ)) := by
  let rem := AExp.sub (.var inVar) (.mul (.var sVar) (.var sVar))
  set s := Nat.sqrt n
  set σs := σ.set sVar (s : ℤ)
  set σl := σs.set lVar (s : ℤ)
  set σr := σl.set rVar (((n : ℤ) - (s : ℤ) * (s : ℤ)) - (s : ℤ))
  have hs_sq : s * s ≤ n := Nat.sqrt_le n
  have hσr_s : σr.get sVar = s := by
    simp [σr, σl, σs, State.get_set_ne _ hrs, State.get_set_ne _ hls]
  have hrem_val : evalAExp σr rem = ((n - s * s : ℕ) : ℤ) := by
    simp only [rem, evalAExp, σr, σl, σs, State.get_set_ne _ hir.symm, State.get_set_ne _ hil.symm,
      State.get_set_ne _ his.symm, State.get_set_ne _ hrs, State.get_set_ne _ hls,
      State.get_set_self, hσ]
    omega
  have hb_eq : evalBExp σr (.lt rem (.var sVar)) = decide (n - s * s < s) := by
    rw [evalBExp, hrem_val, evalAExp, hσr_s]
    simp
  have h3 : EvalStmt (.assign lVar (.var sVar)) σs σl := by
    simpa [evalAExp, σs] using EvalStmt.assign lVar (.var sVar) σs
  have h4 : EvalStmt (.assign rVar (.sub rem (.var sVar))) σl σr := by
    simpa [rem, evalAExp, σl, σs, State.get_set_ne _ hil.symm, State.get_set_ne _ his.symm,
      State.get_set_ne _ hls, hσ] using EvalStmt.assign rVar (.sub rem (.var sVar)) σl
  refine EvalStmt.seq (EvalStmt.assign sVar .zero σ)
    (EvalStmt.seq (evalStmt_sqrtLoop his hσ (Nat.zero_le s))
      (EvalStmt.seq h3 (EvalStmt.seq h4 ?_)))
  by_cases hlt : n - s * s < s
  · have hu : n.unpair = (n - s * s, s) := by simp [Nat.unpair, s, hlt]
    set σl' := σr.set lVar ((n - s * s : ℕ) : ℤ)
    have hEq : σl'.set rVar (evalAExp σl' (.var sVar)) =
        (σs.set lVar (n.unpair.1 : ℤ)).set rVar (n.unpair.2 : ℤ) := by
      rw [evalAExp, State.get_set_ne σr hls, hσr_s, hu]
      apply State.ext_get
      intro v
      by_cases hvr : v = rVar
      · simp [hvr]
      · by_cases hvl : v = lVar
        · subst hvl
          simp [σl', State.get_set_ne _ hvr]
        · simp [σl', σr, σl, State.get_set_ne _ hvr, State.get_set_ne _ hvl]
    exact EvalStmt.ifTrue (by simpa [hlt] using hb_eq) (EvalStmt.seq
      (by simpa [σl', hrem_val] using EvalStmt.assign lVar rem σr)
      (hEq ▸ EvalStmt.assign rVar (.var sVar) σl'))
  · have hu : n.unpair = (s, n - s * s - s) := by simp [Nat.unpair, s, hlt]
    have hEq : σr = (σs.set lVar (n.unpair.1 : ℤ)).set rVar (n.unpair.2 : ℤ) := by
      rw [hu]
      dsimp only [σr, σl]
      congr 1
      rw [← Int.natCast_mul]
      omega
    exact hEq ▸ EvalStmt.ifFalse (by simpa [hlt] using hb_eq)

end Cslib.Languages.Imp
