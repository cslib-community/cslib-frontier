/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ProofSystem.Resolution
public import CslibFrontier.Logics.Propositional.ExtendedFrege.FormulaCircuit
public import CslibFrontier.Logics.Propositional.ExtendedFrege.Reflection
public import CslibFrontier.Logics.Propositional.ExtendedFrege.ResolutionReflection
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Resolution Verifier Circuit Family and Reflection-Based `EF` Simulation of Resolution

Bridges the explicit `O((n + m + s + 1) ^ 8)` Extended Frege (`EF`) proofs of `RFN(Resolution)`
(`EF.derivableInSize_rfnResolution`) and the formula-to-De-Morgan-circuit compiler
(`EF.compileFormula`, `EF.exists_frege_circuitExt_imp_compileFormula`) to Cook–Reckhow
`Resolution.proofSystem`:

1. Compaction and forward-reversal lemmas for `CNF.IsProof` (`CNF.IsProof.exists_cons_nil`,
   `Clause.relabel_resolvent_of_injOn`, `CNF.IsProof.compact`, `CNF.IsProof.forward_step`,
   `EF.eval_resProofValidFormula_of_isProof`).
2. An explicit sound, complete, polynomial-size De Morgan verifier circuit family
   `EF.resVerifierCircuitFamily : EF.VerifierCircuitFamily Resolution.proofSystem` compiling
   `resProofValidFormula` via `EF.compileFormula`.
3. Explicit polynomial-size `EF` proofs of `rfnFormula (resVerifierCircuit n m L)`
   (`EF.hasPolyReflection_resVerifierCircuitFamily`), yielding
   `EF.proofSystem_simulates_resolution : EF.proofSystem.Simulates Resolution.proofSystem` via
   `EF.proofSystem_simulates_of_hasPolyReflection`.

## Main definitions

* `Cslib.Logic.PL.EF.resVerifierCircuit`: explicit De Morgan verifier circuit compiling
  `resProofValidFormula`.
* `Cslib.Logic.PL.EF.resVerifierCircuitFamily`: `EF.VerifierCircuitFamily Resolution.proofSystem`.

## Main results

* `Cslib.Logic.PL.EF.resVerifierCircuit_sound`, `Cslib.Logic.PL.EF.resVerifierCircuit_size_le`,
  `Cslib.Logic.PL.EF.exists_witnessPoly_resVerifierCircuit_complete`: soundness, quintic circuit
  size bound, and completeness of `resVerifierCircuit`.
* `Cslib.Logic.PL.EF.hasPolyReflection_resVerifierCircuitFamily`: `HasPolyReflection` for
  `resVerifierCircuitFamily`.
* `Cslib.Logic.PL.EF.proofSystem_simulates_resolution`:
  `EF.proofSystem.Simulates Resolution.proofSystem`.
-/

public section

namespace Cslib.Logic.PL

/-! ### Resolution proof compaction, truncation, and forward-order encoding -/

/-- Truncate any Resolution refutation (`[] ∈ ls`) so the empty clause is its last (head) line. -/
theorem CNF.IsProof.exists_cons_nil {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls : List (Clause V)} (h : φ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ ls', φ.IsProof ([] :: ls') ∧ ls'.length + 1 ≤ ls.length := by
  induction h with
  | nil => cases hnil
  | mem hprev hc ih =>
    rcases List.mem_cons.1 hnil with rfl | h'
    · exact ⟨_, hprev.mem hc, le_rfl⟩
    · obtain ⟨ls', h', hlen⟩ := ih h'
      exact ⟨ls', h', by simp only [List.length_cons]; omega⟩
  | resolvent v hprev h₁ h₂ hv₁ hv₂ ih =>
    rcases List.mem_cons.1 hnil with heq | h'
    · exact ⟨_, heq ▸ hprev.resolvent v h₁ h₂ hv₁ hv₂, le_rfl⟩
    · obtain ⟨ls', h', hlen⟩ := ih h'
      exact ⟨ls', h', by simp only [List.length_cons]; omega⟩

/-- Relabelling along a map injective on all variables of `c₁, c₂` and `v` commutes with
`Clause.resolvent`. -/
theorem Clause.relabel_resolvent_of_injOn {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} {c₁ c₂ : Clause V} {v : V}
    (h₁ : ∀ l ∈ c₁, l.1 ≠ v → f l.1 ≠ f v)
    (h₂ : ∀ l ∈ c₂, l.1 ≠ v → f l.1 ≠ f v) :
    (c₁.resolvent c₂ v).relabel f = (c₁.relabel f).resolvent (c₂.relabel f) (f v) := by
  have hfilt : ∀ (c : Clause V) (b : Bool),
      (∀ l ∈ c, l.1 ≠ v → f l.1 ≠ f v) →
      (c.filter (· ≠ (v, b))).map (Prod.map f id) =
        (c.map (Prod.map f id)).filter (· ≠ (f v, b)) := by
    intro c b hc
    induction c with
    | nil => rfl
    | cons l cs ih =>
      have hih := ih fun x hx => hc x (List.mem_cons_of_mem _ hx)
      have hiff : (l ≠ (v, b)) ↔ (Prod.map f id l ≠ (f v, b)) := by
        rcases l with ⟨u, a⟩
        simp only [Prod.map, id_eq, ne_eq, Prod.mk.injEq]
        refine ⟨fun h ⟨hfu, ha⟩ => ?_, fun h ⟨hu, ha⟩ => h ⟨congrArg f hu, ha⟩⟩
        by_cases hu : u = v
        · exact h ⟨hu, ha⟩
        · exact hc (u, a) List.mem_cons_self hu hfu
      by_cases hl : l ≠ (v, b)
      · simp only [List.filter_cons, List.map_cons, decide_eq_true hl, decide_eq_true (hiff.1 hl),
          ↓reduceIte, hih]
      · simp only [List.filter_cons, List.map_cons, decide_eq_false hl,
          decide_eq_false (fun h => hl (hiff.2 h)), Bool.false_eq_true, ↓reduceIte, hih]
  simp only [Clause.resolvent, Clause.relabel, List.map_append]
  rw [hfilt c₁ true h₁, hfilt c₂ false h₂]

/-- Compaction (`φ.compact = φ.relabel φ.vars.idxOf`) preserves Resolution proofs. -/
theorem CNF.IsProof.compact {φ : CNF ℕ} {ls : List (Clause ℕ)} (h : φ.IsProof ls) :
    φ.compact.IsProof (ls.map (Clause.relabel φ.vars.idxOf)) := by
  have hinj : ∀ u v, u ∈ φ.vars → v ∈ φ.vars → φ.vars.idxOf u = φ.vars.idxOf v → u = v := by
    intro u v hu hv heq
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
    rw [← h1, ← h2]
    congr 1
  induction h with
  | nil => exact .nil
  | mem hprev hc ih => exact ih.mem (List.mem_map_of_mem hc)
  | @resolvent ls₀ c₁ c₂ v hprev h₁ h₂ hv₁ hv₂ ih =>
    have hv_mem : v ∈ φ.vars := hprev.fst_mem_vars h₁ hv₁
    have hres := Clause.relabel_resolvent_of_injOn (f := φ.vars.idxOf) (c₁ := c₁) (c₂ := c₂)
      (v := v)
      (fun l hl hne heq => hne (hinj l.1 v (hprev.fst_mem_vars h₁ hl) hv_mem heq))
      (fun l hl hne heq => hne (hinj l.1 v (hprev.fst_mem_vars h₂ hl) hv_mem heq))
    rw [List.map_cons, hres]
    exact ih.resolvent (φ.vars.idxOf v) (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      (List.mem_map.2 ⟨(v, true), hv₁, rfl⟩) (List.mem_map.2 ⟨(v, false), hv₂, rfl⟩)

/-- Every line `k` of the forward reversal `ls.reverse` of a Resolution proof `φ.IsProof ls` is
either an input clause of `φ` or the resolvent of two strictly earlier lines `a, b < k`. -/
theorem CNF.IsProof.forward_step {φ : CNF ℕ} {ls : List (Clause ℕ)} (h : φ.IsProof ls) :
    ∀ k (hk : k < ls.reverse.length),
      ls.reverse[k] ∈ φ ∨
      ∃ (a b : ℕ) (ha : a < k) (hb : b < k) (v : ℕ),
        (v, true) ∈ ls.reverse[a]'(ha.trans hk) ∧
        (v, false) ∈ ls.reverse[b]'(hb.trans hk) ∧
        ls.reverse[k] = (ls.reverse[a]'(ha.trans hk)).resolvent
          (ls.reverse[b]'(hb.trans hk)) v := by
  induction h with
  | nil => intro k hk; simp at hk
  | @mem ls₀ c hprev hc ih =>
    intro k hk
    revert hk
    rw [List.reverse_cons]
    intro hk
    by_cases hlt : k < ls₀.reverse.length
    · rw [List.getElem_append_left hlt]
      rcases ih k hlt with hmem | ⟨a, b, ha, hb, v, hv₁, hv₂, hres⟩
      · exact Or.inl hmem
      · refine Or.inr ⟨a, b, ha, hb, v, ?_, ?_, ?_⟩
        · simpa only [List.getElem_append_left (ha.trans hlt)] using hv₁
        · simpa only [List.getElem_append_left (hb.trans hlt)] using hv₂
        · simpa only [List.getElem_append_left (ha.trans hlt),
            List.getElem_append_left (hb.trans hlt)] using hres
    · have hkeq : k = ls₀.reverse.length := by
        simp only [List.length_append, List.length_singleton] at hk; omega
      subst hkeq
      simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        using Or.inl hc
  | @resolvent ls₀ c₁ c₂ v hprev h₁ h₂ hv₁ hv₂ ih =>
    intro k hk
    revert hk
    rw [List.reverse_cons]
    intro hk
    by_cases hlt : k < ls₀.reverse.length
    · rw [List.getElem_append_left hlt]
      rcases ih k hlt with hmem | ⟨a, b, ha, hb, w, hw₁, hw₂, hres⟩
      · exact Or.inl hmem
      · refine Or.inr ⟨a, b, ha, hb, w, ?_, ?_, ?_⟩
        · simpa only [List.getElem_append_left (ha.trans hlt)] using hw₁
        · simpa only [List.getElem_append_left (hb.trans hlt)] using hw₂
        · simpa only [List.getElem_append_left (ha.trans hlt),
            List.getElem_append_left (hb.trans hlt)] using hres
    · have hkeq : k = ls₀.reverse.length := by
        simp only [List.length_append, List.length_singleton] at hk; omega
      subst hkeq
      obtain ⟨a, ha, ha_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₁)
      obtain ⟨b, hb, hb_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₂)
      refine Or.inr ⟨a, b, ha, hb, v, ?_, ?_, ?_⟩
      · simpa only [List.getElem_append_left ha, ha_eq] using hv₁
      · simpa only [List.getElem_append_left hb, hb_eq] using hv₂
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          List.getElem_append_left ha, List.getElem_append_left hb, ha_eq, hb_eq]

namespace EF

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Encoding Frege Formula

/-- Under the literal-bit encoding of a valid Resolution refutation `φ.IsProof ([] :: ls')` on
variables `< n`, `resProofValidFormula n m s hs` evaluates to `true`. -/
theorem eval_resProofValidFormula_of_isProof {n m : ℕ} {φ : CNF ℕ} {ls' : List (Clause ℕ)}
    (hlen : φ.length = m) (hvars : ∀ v ∈ φ.vars, v < n) (hpf : φ.IsProof ([] :: ls')) :
    let fwd := ([] :: ls').reverse
    let s := fwd.length
    have hs : 0 < s := by simp [s, fwd]
    let α₀ : ResRFNVar n m s → Bool := fun
      | .posInit j i => decide ((i.val, true) ∈ φ.getD j.val [])
      | .negInit j i => decide ((i.val, false) ∈ φ.getD j.val [])
      | .posLine t i => decide ((i.val, true) ∈ fwd.getD t.val [])
      | .negLine t i => decide ((i.val, false) ∈ fwd.getD t.val [])
      | _ => false
    (resProofValidFormula n m s hs).eval α₀ = true := by
  intro fwd s hs α₀
  have hgetD_fwd : ∀ t : Fin s, fwd.getD t.val [] = fwd[t.val]'t.isLt := fun t => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt]; rfl
  have hgetD_φ : ∀ j : Fin m, φ.getD j.val [] = φ[j.val]'(hlen ▸ j.isLt) := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ j.isLt)]; rfl
  simp only [resProofValidFormula, Proposition.eval_and_bool, Bool.and_eq_true, eval_andList,
    List.all_eq_true, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun t => ?_, ?_⟩
  · simp only [resStepValidFormula, Proposition.eval_or_bool, Bool.or_eq_true, eval_orList,
      List.any_eq_true, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
    rcases hpf.forward_step t.val t.isLt with hmem | ⟨a, b, ha, hb, v, hv₁, _, hres⟩
    · left
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨_, ⟨⟨j, hlen ▸ hj⟩, rfl⟩, (eval_resSameClause _ _ _ _ α₀).2 fun i => ?_⟩
      simp only [α₀, hgetD_φ, hgetD_fwd, hj_eq]
      exact ⟨fun h => h, fun h => h⟩
    · right
      have hv_lt : v < n := hvars v (hpf.fst_mem_vars (List.mem_reverse.1 (List.getElem_mem _)) hv₁)
      refine ⟨_, ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨v, hv_lt⟩, rfl⟩,
        (eval_resIsResolventOf _ _ _ _ _ _ _ α₀).2 ?_⟩
      have hsubA : ∀ l ∈ fwd[a]'(ha.trans t.isLt), l ≠ (v, true) → l ∈ fwd[t.val] := fun l hl hne =>
        hres ▸ Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩)
      have hsubB : ∀ l ∈ fwd[b]'(hb.trans t.isLt), l ≠ (v, false) → l ∈ fwd[t.val] :=
        fun l hl hne => hres ▸ Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩)
      simp only [α₀, hgetD_fwd, decide_eq_true_eq]
      refine ⟨fun h => hsubA _ h (by simp), fun h => hsubB _ h (by simp), fun i hi => ?_⟩
      have hne : i.val ≠ v := fun h => hi (Fin.ext h)
      exact ⟨fun h => hsubA _ h fun he => hne (Prod.mk.inj he).1,
        fun h => hsubA _ h fun he => hne (Prod.mk.inj he).1,
        fun h => hsubB _ h fun he => hne (Prod.mk.inj he).1,
        fun h => hsubB _ h fun he => hne (Prod.mk.inj he).1⟩
  · refine (eval_resEmptyLineFormula _ α₀).2 fun i => ?_
    have hlast : fwd[s - 1]'(Nat.sub_lt hs Nat.one_pos) = [] := by
      have hlen_eq : s - 1 = ls'.reverse.length := by simp [s, fwd]
      simp only [fwd, List.reverse_cons, hlen_eq, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_cons_zero]
    have hget := hgetD_fwd ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
    simp only [α₀, hget, hlast]
    simp

/-! ### Explicit Resolution verifier circuit family -/

/-- Auxiliary arithmetic bound `2 * (L / (2 * n)) * n ≤ L`. -/
theorem mul_div_mul_le (n L : ℕ) : 2 * (L / (2 * n)) * n ≤ L := by
  have h1 := Nat.div_mul_le_self L (2 * n)
  have h2 : 2 * (L / (2 * n)) * n = L / (2 * n) * (2 * n) := by ring
  omega

/-- Input-wire index map embedding clause and proof-line literal-bit atoms of
`ResRFNVar n m (L / (2 * n))` into the `2 * m * n + L` input wires of `resVerifierCircuit n m L`
(`posInit`/`negInit` into the `2 * m * n` matrix bits, `posLine`/`negLine` into the `L` witness
bits); unused `val` and extension atoms (which never appear in `resProofValidFormula`) default to
wire `0`. -/
@[expose] def resInputIdx (n m L : ℕ) (hn : 0 < n) (hL : 2 * n ≤ L) :
    ResRFNVar n m (L / (2 * n)) → Fin (2 * m * n + L)
  | .posInit j i => Fin.castAdd L ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩
  | .negInit j i => Fin.castAdd L ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩
  | .posLine t i => Fin.natAdd (2 * m * n)
      ⟨2 * (t.val * n + i.val), (matPosIdx_lt t i).trans_le (mul_div_mul_le n L)⟩
  | .negLine t i => Fin.natAdd (2 * m * n)
      ⟨2 * (t.val * n + i.val) + 1, (matNegIdx_lt t i).trans_le (mul_div_mul_le n L)⟩
  | .val _ | .extValid | .extSat | .extLine _ => ⟨0, by omega⟩

/-- Injective variable embedding `ResRFNVar n m (L / (2 * n)) → RFNVar n m L` matching `rfnWire` on
all matrix/proof input bits and mapping `extValid`, `extSat`, `extLine t` into `RFNVar.ext`. -/
@[expose] def resToRfn (n m L : ℕ) : ResRFNVar n m (L / (2 * n)) → RFNVar n m L
  | .posInit j i => .pos j i
  | .negInit j i => .neg j i
  | .posLine t i => .proofBit
      ⟨2 * (t.val * n + i.val), (matPosIdx_lt t i).trans_le (mul_div_mul_le n L)⟩
  | .negLine t i => .proofBit
      ⟨2 * (t.val * n + i.val) + 1, (matNegIdx_lt t i).trans_le (mul_div_mul_le n L)⟩
  | .val i => .val i
  | .extValid => .ext 0
  | .extSat => .ext 1
  | .extLine t => .ext (t.val + 2)

/-- `resToRfn n m L` is injective. -/
theorem resToRfn_injective (n m L : ℕ) : Function.Injective (resToRfn n m L) := by
  have hpair : ∀ (t₁ t₂ : Fin (L / (2 * n))) (i₁ i₂ : Fin n),
      t₁.val * n + i₁.val = t₂.val * n + i₂.val → t₁ = t₂ ∧ i₁ = i₂ := fun t₁ t₂ i₁ i₂ hq => by
    have hn : 0 < n := Nat.zero_lt_of_lt i₁.isLt
    have hq1 : (t₁.val * n + i₁.val) / n = t₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt i₁.isLt, add_zero]
    have hq2 : (t₂.val * n + i₂.val) / n = t₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt i₂.isLt, add_zero]
    have ht : t₁ = t₂ := Fin.ext (by rw [← hq1, hq, hq2])
    subst ht
    exact ⟨rfl, Fin.ext (by omega)⟩
  intro a b h
  cases a <;> cases b <;>
    simp only [resToRfn, RFNVar.pos.injEq, RFNVar.neg.injEq, RFNVar.val.injEq,
      RFNVar.proofBit.injEq, RFNVar.ext.injEq, Fin.mk.injEq, reduceCtorEq] at h <;>
    first
    | rfl
    | omega
    | (rcases h with ⟨rfl, rfl⟩; rfl)
    | (rename_i t₁ i₁ t₂ i₂; obtain ⟨rfl, rfl⟩ := hpair t₁ t₂ i₁ i₂ (by omega); rfl)
    | exact congrArg ResRFNVar.extLine (Fin.ext (by omega))

/-- `rfnWire` evaluated on `resInputIdx` agrees with `resToRfn` on every atom of
`resProofValidFormula`. -/
theorem rfnWire_resInputIdx {n m L g : ℕ} (hn : 0 < n) (hL : 2 * n ≤ L)
    {v : ResRFNVar n m (L / (2 * n))} (hv : v ∈ (resProofValidFormula n m (L / (2 * n))
      (Nat.div_pos hL (by omega))).atoms) :
    rfnWire (n := n) (m := m) (L := L) (g := g) (.input (resInputIdx n m L hn hL v)) =
      resToRfn n m L v := by
  have hbit := isResBitVar_of_mem_atoms_proofValid hv
  cases v with
  | posInit j i =>
    simp only [resInputIdx, resToRfn, rfnWire, Fin.val_castAdd, matPosIdx_lt j i, ↓reduceDIte,
      show (2 * (j.val * n + i.val)) % 2 = 0 by omega,
      show (2 * (j.val * n + i.val)) / 2 = j.val * n + i.val by omega, ↓reduceIte,
      show (j.val * n + i.val) / n = j.val by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt,
          add_zero],
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  | negInit j i =>
    simp only [resInputIdx, resToRfn, rfnWire, Fin.val_castAdd, matNegIdx_lt j i, ↓reduceDIte,
      show (2 * (j.val * n + i.val) + 1) % 2 ≠ 0 by omega,
      show (2 * (j.val * n + i.val) + 1) / 2 = j.val * n + i.val by omega, ↓reduceIte,
      show (j.val * n + i.val) / n = j.val by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt,
          add_zero],
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  | posLine t i =>
    simp only [resInputIdx, resToRfn, rfnWire, Fin.val_natAdd,
      show ¬ (2 * m * n + 2 * (t.val * n + i.val) < 2 * m * n) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left]
  | negLine t i =>
    simp only [resInputIdx, resToRfn, rfnWire, Fin.val_natAdd,
      show ¬ (2 * m * n + (2 * (t.val * n + i.val) + 1) < 2 * m * n) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left]
  | val _ | extValid | extSat | extLine _ => cases hbit

/-- **Explicit De Morgan verifier circuit for Resolution**: for `0 < n` and `2 * n ≤ L`, compiles
`resProofValidFormula n m (L / (2 * n))` into a De Morgan circuit on `(mbits, w)` checking that `w`
encodes a valid `L / (2 * n)`-line Resolution refutation of the bit-matrix CNF `mbits`; for
`n = 0, 0 < m` (where every encoded clause is empty), outputs `true`; otherwise outputs `false`. -/
@[expose] def resVerifierCircuit (n m L : ℕ) : Circuit Boolean.signature (2 * m * n + L) 1 :=
  if hn : 0 < n then
    if hL : 2 * n ≤ L then
      compileFormula ((resProofValidFormula n m (L / (2 * n)) (Nat.div_pos hL (by omega))).subst
        (var ∘ resInputIdx n m L hn hL))
    else
      constFalseCircuit (2 * m * n + L)
  else if 0 < m then
    constTrueCircuit (2 * m * n + L)
  else
    constFalseCircuit (2 * m * n + L)

/-- Soundness of `resVerifierCircuit n m L` for all `n, m, L`. -/
theorem resVerifierCircuit_sound (n m L : ℕ) :
    IsSoundVerifierCircuit n m L (resVerifierCircuit n m L) := by
  intro mbits w hacc
  unfold resVerifierCircuit at hacc
  split_ifs at hacc with hn hL hm
  · rw [eval_compileFormula, Frege.eval_subst_bool] at hacc
    intro ⟨α, hα⟩
    let s := L / (2 * n)
    have hs : 0 < s := Nat.div_pos hL (by omega)
    let σ : ResRFNVar n m s → Bool := fun
      | .val i => α i.val
      | v => Fin.append mbits w (resInputIdx n m L hn hL v)
    have hPV_true : (resProofValidFormula n m s hs).eval σ = true := by
      have heq : (resProofValidFormula n m s hs).eval σ =
          (resProofValidFormula n m s hs).eval
            (fun v => (var (resInputIdx n m L hn hL v)).eval (Fin.append mbits w)) := by
        refine Proposition.eval_congr fun v hv => ?_
        have hbit := isResBitVar_of_mem_atoms_proofValid hv
        cases v with
        | posInit _ _ | negInit _ _ | posLine _ _ | negLine _ _ => rfl
        | val _ | extValid | extSat | extLine _ => cases hbit
      rw [heq]; exact hacc
    have hCS_true : (resCnfSatFormula n m s).eval σ = true := by
      let σr : RFNVar n m L → Bool := fun
        | .pos j i => mbits ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩
        | .neg j i => mbits ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩
        | .val i => α i.val
        | _ => false
      have hsat_rfn := eval_cnfSatFormula σr
      have hmbits_eq : (fun idx : Fin (2 * m * n) =>
          let j : Fin m := ⟨idx.val / 2 / n, matIdx_div_lt idx.isLt⟩
          let i : Fin n := ⟨idx.val / 2 % n, Nat.mod_lt _ (pos_of_lt_matLen idx.isLt)⟩
          if idx.val % 2 = 0 then σr (.pos j i) else σr (.neg j i)) = mbits := by
        funext idx
        have hq := Nat.div_add_mod (idx.val / 2) n
        have hcomm : (idx.val / 2 / n) * n = n * (idx.val / 2 / n) := Nat.mul_comm _ _
        have h2 := Nat.div_add_mod idx.val 2
        by_cases he : idx.val % 2 = 0 <;>
          (simp only [he, ↓reduceIte, σr]; congr 1; apply Fin.ext; dsimp only; omega)
      rw [hmbits_eq] at hsat_rfn
      have hα_agree : (matrixBitsToCNF n m mbits).eval
          (fun v => if hv : v < n then σr (.val ⟨v, hv⟩) else false) =
          (matrixBitsToCNF n m mbits).eval α := by
        simp only [matrixBitsToCNF, CNF.eval, List.all_map]
        refine List.all_congr rfl fun j => ?_
        simp only [Function.comp_def, Clause.eval, List.any_flatMap]
        refine List.any_congr rfl fun i => ?_
        cases mbits ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩ <;>
          cases mbits ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩ <;>
          simp [Literal.eval, i.isLt, σr]
      rw [hα_agree, hα] at hsat_rfn
      have hcs_eq : (resCnfSatFormula n m s).eval σ = (cnfSatFormula n m L).eval σr := by
        simp only [resCnfSatFormula, cnfSatFormula, eval_andList, List.all_map]
        refine List.all_congr rfl fun j => ?_
        simp only [Function.comp_def, resClauseSatOf, clauseSatFormula, eval_orList, List.any_map]
        refine List.any_congr rfl fun i => ?_
        simp only [Proposition.eval_or_bool, Proposition.eval_and_bool, Proposition.neg,
          Proposition.eval_imp_bool, Proposition.eval_bot_bool, Proposition.eval_atom_bool,
          σ, σr, resInputIdx, Fin.append_left]
      rw [hcs_eq, hsat_rfn]
    have htaut := eval_rfnResolution_eq_true hs σ
    simp only [rfnResolution, Proposition.eval_imp_bool, Proposition.eval_bot_bool, hPV_true,
      hCS_true] at htaut
    cases htaut
  · exact Bool.noConfusion ((rfl : (constFalseCircuit _).eval _ _ 0 = false).symm.trans hacc)
  · intro ⟨α, hα⟩
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [matrixBitsToCNF, CNF.eval, List.all_map, List.all_eq_true, List.mem_finRange,
      true_implies] at hα
    have h0 := hα ⟨0, hm⟩
    simp [Clause.eval] at h0
  · exact Bool.noConfusion ((rfl : (constFalseCircuit _).eval _ _ 0 = false).symm.trans hacc)

/-- Polynomial size bound `≤ 120 * (n + m + L + 1) ^ 5 + 1` on `resVerifierCircuit n m L`. -/
theorem resVerifierCircuit_size_le (n m L : ℕ) :
    (resVerifierCircuit n m L).size ≤
      (.C 120 * (.X + 1) ^ 5 + 1 : Polynomial ℕ).eval (n + m + L) := by
  unfold resVerifierCircuit
  split_ifs with hn hL hm
  · have h1 := size_compileFormula_le ((resProofValidFormula n m (L / (2 * n))
      (Nat.div_pos hL (by omega))).subst (var ∘ resInputIdx n m L hn hL))
    rw [Frege.size_subst_var_eq] at h1
    have h2 := size_resProofValidFormula_le n m (L / (2 * n)) (Nat.div_pos hL (by omega))
    have harg : n + m + L / (2 * n) + 1 ≤ n + m + L + 1 := by
      have := Nat.div_le_self L (2 * n); omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    have h3 := Nat.mul_le_mul_left 120 (Nat.pow_le_pow_left harg 5)
    omega
  · simp only [constFalseCircuit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; omega
  · simp only [constTrueCircuit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; omega
  · simp only [constFalseCircuit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; omega

/-- Completeness of `resVerifierCircuit` for `Resolution.proofSystem`: every `Resolution` proof
string `π` admits a polynomial-length witness bitstring `w` accepted by `resVerifierCircuit`. -/
theorem exists_witnessPoly_resVerifierCircuit_complete :
    ∃ witnessPoly : Polynomial ℕ, ∀ (n m : ℕ) (π : List Bool),
      (Resolution.proofSystem π).compact.length = m →
      (∀ v ∈ (Resolution.proofSystem π).compact.vars, v < n) →
      ∃ (L : ℕ) (w : BitString L), L ≤ witnessPoly.eval (n + m + π.length) ∧
        (resVerifierCircuit n m L).eval Boolean.interpretation
          (Fin.append (cnfMatrixBits n m (Resolution.proofSystem π).compact) w) 0 = true := by
  obtain ⟨cL, dL, hLlen⟩ := (Resolution.encProofCert_lines_polyTime
    Resolution.proofCertDecoder.computableInPolyTime).polyBounded_length.exists_le
  let qLine : Polynomial ℕ := .C cL * (.X + 1) ^ dL + 1
  refine ⟨2 * .X * qLine, fun n m π hlen hvars => ?_⟩
  let φ : CNF ℕ := Resolution.proofSystem π
  have hex : ∃ ls : List (Clause ℕ), φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ qLine.eval π.length := by
    let cert := Resolution.proofCertDecoder.decode π
    have hφ_eq : φ = Resolution.evalCert cert := Resolution.proofSystem_apply π
    rw [hφ_eq, Resolution.evalCert]
    split_ifs with hck
    · obtain ⟨hpf, hnil⟩ := Resolution.isProof_of_checkCert hck
      refine ⟨(cert.lines.map Resolution.ResLine.clause).reverse, hpf, hnil, ?_⟩
      have hs : ((cert.lines.map Resolution.ResLine.clause).reverse).length ≤
          (encList Resolution.encResLine cert.lines).length := by
        simp only [List.length_reverse, List.length_map]
        exact length_le_length_encList Resolution.encResLine cert.lines
      have hL' : (encList Resolution.encResLine cert.lines).length ≤ cL * (π.length + 1) ^ dL := by
        simpa [cert, encBits_apply] using hLlen π
      simp only [qLine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      exact hs.trans (hL'.trans (Nat.le_succ _))
    · refine ⟨[[]], CNF.IsProof.nil.mem List.mem_cons_self, List.mem_cons_self, ?_⟩
      simp only [List.length_singleton, qLine, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      omega
  obtain ⟨ls, hpf, hnil, hls_le⟩ := hex
  obtain ⟨ls', hpf', hlen'⟩ := hpf.compact.exists_cons_nil (List.mem_map.2 ⟨[], hnil, rfl⟩)
  rw [List.length_map] at hlen'
  by_cases hn : 0 < n
  · let fwd : List (Clause ℕ) := ([] :: ls').reverse
    let s : ℕ := fwd.length
    have hs : 0 < s := by simp [s, fwd]
    have hs_le : s ≤ qLine.eval π.length :=
      (show s ≤ ls.length by simpa [s, fwd] using hlen').trans hls_le
    let Lw : ℕ := 2 * s * n
    have hLw_ge : 2 * n ≤ Lw := by
      simpa using Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hs)
    have hLw_div : Lw / (2 * n) = s := by
      have heq : Lw = s * (2 * n) := by dsimp only [Lw]; ring
      rw [heq, Nat.mul_div_cancel _ (by omega)]
    let w : BitString Lw := cnfMatrixBits n s fwd
    refine ⟨Lw, w, ?_, ?_⟩
    · have h1 : 2 * n * s ≤ 2 * (n + m + π.length) * qLine.eval (n + m + π.length) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega))
          (hs_le.trans (qLine.eval_mono (by omega)))
      have h2 : Lw = 2 * n * s := by dsimp only [Lw]; ring
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega
    · simp only [resVerifierCircuit, hn, hLw_ge, ↓reduceDIte, eval_compileFormula,
        Frege.eval_subst_bool]
      have heval := eval_resProofValidFormula_of_isProof (n := n) (m := m) hlen hvars hpf'
      dsimp only [fwd, s] at heval ⊢
      have hstep : ∀ (s' : ℕ) (hs' : 0 < s') (heqs : Lw / (2 * n) = s')
          (fIn : ResRFNVar n m s' → Fin (2 * m * n + Lw)),
          (∀ j i, fIn (.posInit j i) = Fin.castAdd Lw ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩) →
          (∀ j i, fIn (.negInit j i) =
            Fin.castAdd Lw ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩) →
          (∀ (t : Fin s') (i : Fin n),
            (fIn (.posLine t i)).val = 2 * m * n + 2 * (t.val * n + i.val)) →
          (∀ (t : Fin s') (i : Fin n),
            (fIn (.negLine t i)).val = 2 * m * n + (2 * (t.val * n + i.val) + 1)) →
          (resProofValidFormula n m s' hs').eval
            (fun v => (var (fIn v)).eval (Fin.append (cnfMatrixBits n m φ.compact) w)) = true := by
        intro s' hs' heqs fIn hpi hni hpl hnl
        have hs_eq : s' = fwd.length := heqs.symm.trans hLw_div
        subst hs_eq
        rw [← heval]
        refine Proposition.eval_congr fun v hv => ?_
        have hbit := isResBitVar_of_mem_atoms_proofValid hv
        cases v with
        | posInit j i =>
          simpa only [Proposition.eval_atom_bool, hpi, Fin.append_left, φ] using
            cnfMatrixBits_pos φ.compact j i
        | negInit j i =>
          simpa only [Proposition.eval_atom_bool, hni, Fin.append_left, φ] using
            cnfMatrixBits_neg φ.compact j i
        | posLine t i =>
          have hfi : fIn (.posLine t i) = Fin.natAdd (2 * m * n)
              ⟨2 * (t.val * n + i.val), matPosIdx_lt t i⟩ := Fin.ext (hpl t i)
          simpa only [Proposition.eval_atom_bool, hfi, Fin.append_right, w] using
            cnfMatrixBits_pos (n := n) (m := s) fwd t i
        | negLine t i =>
          have hfi : fIn (.negLine t i) = Fin.natAdd (2 * m * n)
              ⟨2 * (t.val * n + i.val) + 1, matNegIdx_lt t i⟩ := Fin.ext (hnl t i)
          simpa only [Proposition.eval_atom_bool, hfi, Fin.append_right, w] using
            cnfMatrixBits_neg (n := n) (m := s) fwd t i
        | val _ | extValid | extSat | extLine _ => cases hbit
      exact hstep (Lw / (2 * n)) (Nat.div_pos hLw_ge (by omega)) rfl (resInputIdx n m Lw hn hLw_ge)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => by simp [resInputIdx]) (fun _ _ => by simp [resInputIdx])
  · have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : φ.compact = [] := List.eq_nil_of_length_eq_zero (hlen.trans (by omega))
      exact (hpf'.derives List.mem_cons_self).not_satisfiable ⟨fun _ => false, by simp [hm0]⟩
    refine ⟨0, Fin.elim0, Nat.zero_le _, ?_⟩
    simp only [resVerifierCircuit, hn, hm_pos, ↓reduceDIte, ↓reduceIte]
    rfl

/-- **Explicit sound polynomial-size verifier circuit family for `Resolution.proofSystem`**:
compiles `resProofValidFormula` into a De Morgan circuit family whose witness length is polynomial
in `n + m + |π|` and whose circuit size is bounded by `120 * (n + m + L + 1) ^ 5 + 1`. -/
noncomputable def resVerifierCircuitFamily :
    VerifierCircuitFamily Resolution.proofSystem where
  circuit := resVerifierCircuit
  sizePoly := .C 120 * (.X + 1) ^ 5 + 1
  witnessPoly := Classical.choose exists_witnessPoly_resVerifierCircuit_complete
  size_le := resVerifierCircuit_size_le
  sound := resVerifierCircuit_sound
  complete := Classical.choose_spec exists_witnessPoly_resVerifierCircuit_complete

/-- The `circuit` field of `resVerifierCircuitFamily` is `resVerifierCircuit`. -/
@[simp] theorem resVerifierCircuitFamily_circuit :
    resVerifierCircuitFamily.circuit = resVerifierCircuit := by
  unfold resVerifierCircuitFamily; rfl

/-- The `sizePoly` field of `resVerifierCircuitFamily` is `120 * (X + 1) ^ 5 + 1`. -/
@[simp] theorem resVerifierCircuitFamily_sizePoly :
    resVerifierCircuitFamily.sizePoly = .C 120 * (.X + 1) ^ 5 + 1 := by
  unfold resVerifierCircuitFamily; rfl

/-! ### Polynomial-size `EF` proofs of `rfnFormula (resVerifierCircuit n m L)` and simulation -/

private theorem size_cnfSatFormula_quad_le (n m L : ℕ) :
    (cnfSatFormula n m L).size ≤ 30 * (n + m + L + 1) ^ 2 := by
  have h1 := size_cnfSatFormula_le n m L
  let N := n + m + L + 1
  have hmN : m ≤ N := by dsimp only [N]; omega
  have hnN : n ≤ N := by dsimp only [N]; omega
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  change (cnfSatFormula n m L).size ≤ 30 * N ^ 2
  nlinarith

/-- Reflection proof for the constant-`false` 1-gate verifier circuit in `O((n + m + L + 1) ^ 2)`
`EF` symbols. -/
theorem derivableInSize_rfnFormula_constFalse :
    ∃ C : ℕ, ∀ (n m L : ℕ),
      DerivableInSize ([] : List (Formula (RFNVar n m L)))
        (rfnFormula (constFalseCircuit (2 * m * n + L))) (C * (n + m + L + 1) ^ 2) := by
  obtain ⟨Cext, hCext⟩ := exists_frege_ext_gate_expected
  let ψcf : Formula (Fin 3) :=
    imp (imp (var 0) (Formula.iff (var 1) ⊥)) (imp (var 0) (imp (var 1) (imp (var 2) ⊥)))
  have hψcf : ∀ σ : Fin 3 → Bool, ψcf.eval σ = true := fun σ => by
    simp only [ψcf, Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_bot_bool, Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl
  let Ccf := Frege.tautBound 3 ψcf.size
  refine ⟨31 * Ccf + 40 * Cext + 200, fun n m L => ?_⟩
  let N := n + m + L + 1
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by dsimp only [N]; omega)
  let pF : Program Boolean.signature (2 * m * n + L) (0 + 1) :=
    Program.empty.gate ⟨.const false, Fin.elim0⟩
  let wF : Wire (2 * m * n + L) (0 + 1) → RFNVar n m L := rfnWire
  let HF := andList (circuitExtLines wF pF)
  let outF : Formula (RFNVar n m L) := var (wF (.gate (Fin.last 0)))
  obtain ⟨Lext, hLext, hmext, hszext⟩ := hCext
    (.empty : Program Boolean.signature (2 * m * n + L) 0)
    ⟨.const false, Fin.elim0⟩ pF wF le_rfl (.refl _) ⊥
    (fun _ => by simp [eval_gateFormula, Boolean.interpretation])
    (fun u hu => by simp [Proposition.atoms] at hu) (by simp [Proposition.size])
  change imp HF (Formula.iff outF ⊥) ∈ Lext at hmext
  have hHF_sz : HF.size ≤ 15 := size_andList_circuitExtLines_le wF pF
  have hCS_sz : (cnfSatFormula n m L).size ≤ 30 * N ^ 2 := size_cnfSatFormula_quad_le n m L
  obtain ⟨Lf, hLf, hmf, hszf⟩ := Frege.derivesIn_tautSubst (Γ := []) ψcf hψcf
    ![HF, outF, cnfSatFormula n m L] (M := 30 * N ^ 2) (fun i => by
    fin_cases i
    · exact hHF_sz.trans (by omega)
    · change outF.size ≤ 30 * N ^ 2; have : outF.size = 1 := rfl; omega
    · exact hCS_sz)
  have hmf' : imp (imp HF (Formula.iff outF ⊥))
      (imp HF (imp outF (imp (cnfSatFormula n m L) ⊥))) ∈ Lf := hmf
  obtain ⟨Lfin, hLfin, hmfin, hszfin⟩ :=
    Frege.DerivesIn.dMp ⟨Lf, hLf, hmf', le_rfl⟩ ⟨Lext, hLext, hmext, le_rfl⟩
  refine ⟨Lfin, hLfin.toEF _, hmfin, ?_⟩
  have h1 : proofSize Lf ≤ 31 * Ccf * N ^ 2 := by
    have hmul : Ccf * (31 * N ^ 2) = 31 * Ccf * N ^ 2 := by rw [← mul_assoc, Nat.mul_comm Ccf 31]
    exact (hszf.trans (Nat.mul_le_mul_left Ccf (by omega : 30 * N ^ 2 + 1 ≤ 31 * N ^ 2))).trans
      hmul.le
  have h2 : proofSize Lext ≤ 40 * Cext * N ^ 2 := by
    rw [mul_assoc] at hszext
    have hmul : Cext * (40 * N ^ 2) = 40 * Cext * N ^ 2 := by rw [← mul_assoc, Nat.mul_comm Cext 40]
    exact (hszext.trans (Nat.mul_le_mul_left Cext
      (by omega : (1 + 1) * (HF.size + 1) ≤ 40 * N ^ 2))).trans hmul.le
  have h3 : (imp HF (imp outF (imp (cnfSatFormula n m L) ⊥))).size ≤ 200 * N ^ 2 := by
    simp only [Proposition.size, outF]; omega
  have hring : 31 * Ccf * N ^ 2 + 40 * Cext * N ^ 2 + 200 * N ^ 2 =
      (31 * Ccf + 40 * Cext + 200) * N ^ 2 := by ring
  change proofSize Lfin ≤ (31 * Ccf + 40 * Cext + 200) * N ^ 2
  omega

/-- Reflection proof for the `n = 0, 0 < m` constant-`true` verifier circuit (where every encoded
clause is empty, so `cnfSatFormula 0 m L` begins with `⊥`) in `O((m + L + 1) ^ 2)` `EF` symbols. -/
theorem derivableInSize_rfnFormula_constTrue_zero :
    ∃ C : ℕ, ∀ (m L : ℕ), 0 < m →
      DerivableInSize ([] : List (Formula (RFNVar 0 m L)))
        (rfnFormula (constTrueCircuit (2 * m * 0 + L))) (C * (m + L + 1) ^ 2) := by
  let ψct : Formula (Fin 3) := imp (var 0) (imp (var 1) (imp (.and ⊥ (var 2)) ⊥))
  have hψct : ∀ σ : Fin 3 → Bool, ψct.eval σ = true := fun σ => by
    simp only [ψct, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_bot_bool, Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl
  let Cct := Frege.tautBound 3 ψct.size
  refine ⟨31 * Cct, fun m L hm => ?_⟩
  let N := m + L + 1
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by dsimp only [N]; omega)
  let V := constTrueCircuit (2 * m * 0 + L)
  let H := andList (circuitExtLines (rfnWire (n := 0) (m := m) (L := L) (g := V.size)) V.program)
  let outA : Formula (RFNVar 0 m L) := var (rfnWire (V.outputs 0))
  let tailIdx : List (Fin m) := (List.finRange (m - 1)).map fun j : Fin (m - 1) =>
    ⟨j.val + 1, by omega⟩
  let tailCS := andList (tailIdx.map (clauseSatFormula (n := 0) (m := m) (L := L)))
  have hCS_eq : cnfSatFormula 0 m L = .and ⊥ tailCS := by
    have hfr : List.finRange m = ⟨0, hm⟩ :: tailIdx := by
      apply List.ext_getElem (by simp [tailIdx]; omega)
      intro k _ _
      cases k with
      | zero => simp
      | succ k => simp [tailIdx]
    have hcl0 : clauseSatFormula (n := 0) (m := m) (L := L) ⟨0, hm⟩ = ⊥ := by
      simp [clauseSatFormula, orList]
    simp only [cnfSatFormula, hfr, List.map_cons, andList, hcl0, tailCS]
  have hCS_sz : (cnfSatFormula 0 m L).size ≤ 30 * N ^ 2 := by
    simpa [N] using size_cnfSatFormula_quad_le 0 m L
  have htail_sz : tailCS.size ≤ 30 * N ^ 2 := by
    have : (cnfSatFormula 0 m L).size = 1 + tailCS.size + 1 := by
      rw [hCS_eq]; simp [Proposition.size]
    omega
  have hH_sz : H.size ≤ 15 := size_andList_circuitExtLines_le _ _
  obtain ⟨Lt, hLt, hmt, hszt⟩ := Frege.derivesIn_tautSubst (Γ := []) ψct hψct ![H, outA, tailCS]
    (M := 30 * N ^ 2) (fun i => by
    fin_cases i
    · exact hH_sz.trans (by omega)
    · change outA.size ≤ 30 * N ^ 2; have : outA.size = 1 := rfl; omega
    · exact htail_sz)
  refine ⟨Lt, hLt.toEF _, ?_, ?_⟩
  · change imp H (imp outA (imp (cnfSatFormula 0 m L) ⊥)) ∈ Lt
    rw [hCS_eq]
    exact hmt
  · have hmul : Cct * (31 * N ^ 2) = 31 * Cct * N ^ 2 := by
      rw [← mul_assoc, Nat.mul_comm Cct 31]
    exact (hszt.trans (Nat.mul_le_mul_left Cct (by omega : 30 * N ^ 2 + 1 ≤ 31 * N ^ 2))).trans
      hmul.le

/-- Embed an `EF` proof of `rfnResolution n m (L / (2 * n)) hs` into the `RFNVar n m L` atom
namespace targeting `rfnFormula V`, preserving symbol size and routing fresh extension atoms into
`RFNVar.ext`. -/
theorem exists_ef_proof_rfnResolution_on_rfnVar {n m L : ℕ} (hn : 0 < n) (hL : 2 * n ≤ L)
    (V : Circuit Boolean.signature (2 * m * n + L) 1) {B : ℕ}
    (hRfn : DerivableInSize ([] : List (Formula (ResRFNVar n m (L / (2 * n)))))
      (rfnResolution n m (L / (2 * n)) (Nat.div_pos hL (by omega))) B) :
    ∃ L', IsProof ([] : List (Formula (RFNVar n m L))) (rfnFormula V) L' ∧
      imp ((resProofValidFormula n m (L / (2 * n)) (Nat.div_pos hL (by omega))).subst
          (var ∘ resToRfn n m L)) (imp (cnfSatFormula n m L) ⊥) ∈ L' ∧
      proofSize L' ≤ B := by
  let s := L / (2 * n)
  have hs : 0 < s := Nat.div_pos hL (by omega)
  obtain ⟨Lrfn, hLrfn, hmRfn, hszRfn⟩ := hRfn
  let fMap := resToRfn n m L
  let fMap' : ResRFNVar n m s → RFNVar n m L := fun v =>
    if v ∈ (rfnResolution n m s hs).atoms then fMap v else .ext (v.toNat + 10)
  have hfMap_not_ext : ∀ v ∈ (rfnResolution n m s hs).atoms, ∀ k : ℕ, fMap v ≠ .ext k := by
    intro v hv k heq
    have hbase : isResBaseVar v = true := by
      simp only [rfnResolution, Proposition.atoms, List.append_nil, List.mem_append] at hv
      exact hv.elim (isResBaseVar_of_mem_atoms_proofValid (hs := hs))
        isResBaseVar_of_mem_atoms_cnfSat
    cases v with
    | posInit _ _ | negInit _ _ | posLine _ _ | negLine _ _ | val _ =>
      simp only [fMap, resToRfn] at heq; cases heq
    | extValid | extSat | extLine _ => cases hbase
  have hfInj' : Function.Injective fMap' := by
    intro a b h
    by_cases ha : a ∈ (rfnResolution n m s hs).atoms <;>
      by_cases hb : b ∈ (rfnResolution n m s hs).atoms <;>
      simp only [fMap', ha, hb, ↓reduceIte, RFNVar.ext.injEq] at h
    · exact resToRfn_injective n m L h
    · exact absurd h (hfMap_not_ext a ha _)
    · exact absurd h.symm (hfMap_not_ext b hb _)
    · exact ResRFNVar.toNat_injective (by omega)
  have hrfnWire_not_ext : ∀ (u : Wire (2 * m * n + L) V.size) (k : ℕ), rfnWire u ≠ .ext k := by
    intro u k heq
    cases u with
    | gate _ => simp only [rfnWire] at heq; cases heq
    | input idx =>
      simp only [rfnWire] at heq
      split_ifs at heq
  have hext_not_rfnV : ∀ k : ℕ, RFNVar.ext k ∉ (rfnFormula V).atoms := by
    intro k hk
    simp only [rfnFormula, Proposition.atoms, List.append_nil, List.mem_append,
      mem_atoms_andList_iff, List.mem_singleton] at hk
    rcases hk with ⟨χ, hχ, hχk⟩ | hkOut | hkCS
    · obtain ⟨u, hu⟩ := mem_range_of_mem_atoms_circuitExtLines hχ hχk
      exact hrfnWire_not_ext u k hu.symm
    · exact hrfnWire_not_ext (V.outputs 0) k hkOut.symm
    · simp only [cnfSatFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
        true_and] at hkCS
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hkCS
      simp only [clauseSatFormula, mem_atoms_orList_iff, List.mem_map, List.mem_finRange,
        true_and] at hj
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hj
      simp only [Proposition.atoms, List.append_nil, List.mem_append, List.mem_singleton] at hi
      rcases hi with (h | h) | (h | h) <;> cases h
  have hLrfn_tgt : IsProof [] (rfnFormula V) (Lrfn.map (Proposition.subst (var ∘ fMap'))) := by
    have hmem_var : ∀ (ψ : Formula (ResRFNVar n m s)) (v : ResRFNVar n m s),
        fMap' v ∈ (ψ.subst (var ∘ fMap')).atoms → v ∈ ψ.atoms := by
      intro ψ v hv
      obtain ⟨a, ha, hva⟩ := (Frege.mem_atoms_subst_iff _ _ _).1 hv
      simp only [Function.comp_apply, Proposition.atoms, List.mem_singleton] at hva
      exact hfInj' hva ▸ ha
    clear hmRfn hszRfn
    induction hLrfn with
    | nil => exact .nil
    | hyp _ hψ _ => cases hψ
    | ax _ hax ih => exact ih.ax (Frege.IsAxiom.subst _ hax)
    | mp _ h₁ h₂ ih => exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
    | @ext L₀ v ψ _ hvψ _ hvtgt hvL ih =>
      simp only [List.map_cons, Frege.subst_iff]
      refine ih.ext (fun h => hvψ (hmem_var ψ v h)) (by simp) ?_ fun χ' hχ' h => ?_
      · dsimp only [fMap']
        split_ifs with h
        · exact absurd h hvtgt
        · exact hext_not_rfnV _
      · obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hχ'
        exact hvL χ hχ (hmem_var χ v h)
  have hCS_map : (resCnfSatFormula n m s).subst (var ∘ fMap) = cnfSatFormula n m L := by
    simp only [resCnfSatFormula, cnfSatFormula, subst_andList, List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [resClauseSatOf, clauseSatFormula, subst_orList, List.map_map, Function.comp_def]
    rfl
  have hRfn_tgt : (rfnResolution n m s hs).subst (var ∘ fMap') =
      imp ((resProofValidFormula n m s hs).subst (var ∘ fMap)) (imp (cnfSatFormula n m L) ⊥) := by
    rw [Frege.subst_congr (ρ₂ := var ∘ fMap)
      (fun v hv => by simp only [Function.comp_apply, fMap', hv, ↓reduceIte])]
    change imp ((resProofValidFormula n m s hs).subst (var ∘ fMap))
      (imp ((resCnfSatFormula n m s).subst (var ∘ fMap)) ⊥) = _
    rw [hCS_map]
  refine ⟨Lrfn.map (Proposition.subst (var ∘ fMap')), hLrfn_tgt,
    hRfn_tgt ▸ List.mem_map_of_mem hmRfn, by rw [Frege.proofSize_map_var]; exact hszRfn⟩

/-- Main-branch (`0 < n`, `2 * n ≤ L`) polynomial-size `EF` proof of
`rfnFormula (resVerifierCircuit n m L)` in `O((n + m + L + 1) ^ 15)` symbols. -/
theorem derivableInSize_rfnFormula_resMain :
    ∃ C : ℕ, ∀ (n m L : ℕ) (hn : 0 < n) (hL : 2 * n ≤ L),
      DerivableInSize ([] : List (Formula (RFNVar n m L)))
        (rfnFormula (compileFormula ((resProofValidFormula n m (L / (2 * n))
          (Nat.div_pos hL (by omega))).subst (var ∘ resInputIdx n m L hn hL))))
        (C * (n + m + L + 1) ^ 15) := by
  obtain ⟨Crfn, hCrfn⟩ := derivableInSize_rfnResolution
  obtain ⟨Ccmp, hCcmp⟩ := exists_frege_circuitExt_imp_compileFormula
  let ψcomp : Formula (Fin 4) :=
    imp (imp (var 0) (imp (var 1) (var 2)))
      (imp (imp (var 2) (imp (var 3) ⊥))
        (imp (var 0) (imp (var 1) (imp (var 3) ⊥))))
  have hψcomp : ∀ σ : Fin 4 → Bool, ψcomp.eval σ = true := fun σ => by
    simp only [ψcomp, Proposition.eval_imp_bool, Proposition.eval_bot_bool,
      Proposition.eval_atom_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl
  let Ccomp := Frege.tautBound 4 ψcomp.size
  refine ⟨Crfn + 300000 * Ccmp + 3000 * Ccomp + 20000, fun n m L hn hL => ?_⟩
  let N := n + m + L + 1
  let s := L / (2 * n)
  have hs : 0 < s := Nat.div_pos hL (by omega)
  let ψ_in : Formula (Fin (2 * m * n + L)) :=
    (resProofValidFormula n m s hs).subst (var ∘ resInputIdx n m L hn hL)
  let V := compileFormula ψ_in
  let w : Wire (2 * m * n + L) V.size → RFNVar n m L := rfnWire
  obtain ⟨Lcmp, hLcmp, hmCmp, hszCmp⟩ := hCcmp ψ_in w
  obtain ⟨Lrfn, hLrfn, hmRfn, hszRfn⟩ :=
    exists_ef_proof_rfnResolution_on_rfnVar hn hL V (hCrfn n m s hs)
  have hPV_map : ψ_in.subst (var ∘ fun i => w (.input i)) =
      (resProofValidFormula n m s hs).subst (var ∘ resToRfn n m L) := by
    dsimp only [ψ_in]
    rw [Frege.subst_subst]
    exact Frege.subst_congr fun v hv => by
      simp only [Function.comp_apply, Proposition.subst, w, rfnWire_resInputIdx hn hL hv]
  rw [hPV_map] at hmCmp
  let H := andList (circuitExtLines w V.program)
  let outA : Formula (RFNVar n m L) := var (w (V.outputs 0))
  let PV_m : Formula (RFNVar n m L) := (resProofValidFormula n m s hs).subst (var ∘ resToRfn n m L)
  let CS_m : Formula (RFNVar n m L) := cnfSatFormula n m L
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN1_15 : 1 ≤ N ^ 15 := Nat.one_le_pow _ _ hN1
  have hN2_15 : N ^ 2 ≤ N ^ 15 := Nat.pow_le_pow_right hN1 (by omega)
  have hN5_15 : N ^ 5 ≤ N ^ 15 := Nat.pow_le_pow_right hN1 (by omega)
  have hN8_15 : N ^ 8 ≤ N ^ 15 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
  have hNs : n + m + s + 1 ≤ N :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_self L (2 * n)) (n + m)) 1
  have hPV_raw : (resProofValidFormula n m s hs).size ≤ 60 * N ^ 5 :=
    (size_resProofValidFormula_le n m s hs).trans
      (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left hNs 5))
  have hPV_sz : PV_m.size ≤ 60 * N ^ 5 := (Frege.size_subst_var_eq ..).trans_le hPV_raw
  have hψ_sz : ψ_in.size ≤ 60 * N ^ 5 := (Frege.size_subst_var_eq ..).trans_le hPV_raw
  have hV_sz : V.size ≤ 120 * N ^ 5 := (size_compileFormula_le ψ_in).trans (by omega)
  have hH_sz : H.size ≤ 1500 * N ^ 5 :=
    (size_andList_circuitExtLines_le w V.program).trans (by omega)
  have hCS_sz : CS_m.size ≤ 30 * N ^ 2 := size_cnfSatFormula_quad_le n m L
  let Mcomp := 1500 * N ^ 5
  obtain ⟨Lco, hLco, hmCo, hszCo⟩ := Frege.derivesIn_tautSubst (Γ := []) ψcomp hψcomp
    ![H, outA, PV_m, CS_m] (M := Mcomp) (fun i => by
    fin_cases i
    · exact hH_sz
    · exact h1N5.trans (Nat.le_mul_of_pos_left _ (by decide))
    · exact hPV_sz.trans (by omega)
    · have : 30 * N ^ 2 ≤ 30 * N ^ 5 := Nat.mul_le_mul_left 30 (Nat.pow_le_pow_right hN1 (by omega))
      exact hCS_sz.trans (by omega))
  have hmCo' : imp (imp H (imp outA PV_m))
      (imp (imp PV_m (imp CS_m ⊥)) (imp H (imp outA (imp CS_m ⊥)))) ∈ Lco := hmCo
  obtain ⟨M', hM', -, hM'_sz, hM'_mem⟩ :=
    EF.IsProof.cut_frege (Γ := []) (Δ := []) (hLcmp.append hLco) hLrfn (by simp)
  have hmp1 := hM'.mp (hM'_mem _ (List.mem_append_right _ hmCmp))
    (hM'_mem _ (List.mem_append_left _ hmCo'))
  have hmp2 := hmp1.mp (List.mem_cons_of_mem _ (List.mem_append_right _ hmRfn)) List.mem_cons_self
  refine ⟨_, hmp2, List.mem_cons_self, ?_⟩
  have hLrfn_le : proofSize Lrfn ≤ Crfn * N ^ 15 :=
    hszRfn.trans (Nat.mul_le_mul_left Crfn ((Nat.pow_le_pow_left hNs 8).trans hN8_15))
  have hLcmp_le : proofSize Lcmp ≤ 300000 * Ccmp * N ^ 15 := by
    have hcube : (ψ_in.size + 1) ^ 3 ≤ 300000 * N ^ 15 :=
      ((Nat.pow_le_pow_left (by omega : ψ_in.size + 1 ≤ 61 * N ^ 5) 3).trans
        (by rw [mul_pow, ← pow_mul])).trans (Nat.mul_le_mul_right _ (by omega))
    have hmul : Ccmp * (300000 * N ^ 15) = 300000 * Ccmp * N ^ 15 := by
      rw [← mul_assoc, Nat.mul_comm Ccmp 300000]
    exact (hszCmp.trans (Nat.mul_le_mul_left Ccmp hcube)).trans hmul.le
  have hLco_le : proofSize Lco ≤ 3000 * Ccomp * N ^ 15 := by
    have h1 : Mcomp + 1 ≤ 3000 * N ^ 15 := by dsimp only [Mcomp]; omega
    have hmul : Ccomp * (3000 * N ^ 15) = 3000 * Ccomp * N ^ 15 := by
      rw [← mul_assoc, Nat.mul_comm Ccomp 3000]
    exact (hszCo.trans (Nat.mul_le_mul_left Ccomp h1)).trans hmul.le
  have hM'_le : proofSize M' ≤ proofSize Lco + proofSize Lcmp :=
    hM'_sz.trans (proofSize_append _ _).le
  have hhead : (imp (imp PV_m (imp CS_m ⊥)) (imp H (imp outA (imp CS_m ⊥)))).size +
      (imp H (imp outA (imp CS_m ⊥))).size ≤ 20000 * N ^ 15 := by
    have hCS_le' : CS_m.size ≤ 30 * N ^ 15 := hCS_sz.trans (Nat.mul_le_mul_left 30 hN2_15)
    have hPV_le' : PV_m.size ≤ 60 * N ^ 15 := hPV_sz.trans (Nat.mul_le_mul_left 60 hN5_15)
    have hH_le' : H.size ≤ 1500 * N ^ 15 := hH_sz.trans (Nat.mul_le_mul_left 1500 hN5_15)
    simp only [Proposition.size, outA]
    omega
  have hring : Crfn * N ^ 15 + 300000 * Ccmp * N ^ 15 + 3000 * Ccomp * N ^ 15 + 20000 * N ^ 15 =
      (Crfn + 300000 * Ccmp + 3000 * Ccomp + 20000) * N ^ 15 := by ring
  simp only [proofSize_cons, proofSize_append]
  change _ ≤ (Crfn + 300000 * Ccmp + 3000 * Ccomp + 20000) * N ^ 15
  clear * - hM'_le hLrfn_le hLcmp_le hLco_le hhead hring
  omega

/-- **Explicit polynomial-size `EF` reflection for `resVerifierCircuitFamily`**: proves
`HasPolyReflection resVerifierCircuitFamily` directly by composing the `Frege` circuit-equivalence
bridge (`exists_frege_circuitExt_imp_compileFormula`) with the explicit polynomial-size `EF` proof
of `RFN(Resolution)` (`derivableInSize_rfnResolution`). -/
theorem hasPolyReflection_resVerifierCircuitFamily :
    HasPolyReflection resVerifierCircuitFamily := by
  obtain ⟨Cmain, hCmain⟩ := derivableInSize_rfnFormula_resMain
  obtain ⟨Ccf, hCcf⟩ := derivableInSize_rfnFormula_constFalse
  obtain ⟨Cct, hCct⟩ := derivableInSize_rfnFormula_constTrue_zero
  let Cbig := Cmain + Ccf + Cct
  refine ⟨.C Cbig * (.X + 1) ^ 15, fun n m L => ?_⟩
  let N := n + m + L + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hN2_15 : N ^ 2 ≤ N ^ 15 := Nat.pow_le_pow_right hN1 (by omega)
  have hpoly_eq : (.C Cbig * (.X + 1) ^ 15 : Polynomial ℕ).eval (n + m + L) = Cbig * N ^ 15 := by
    simp [N]
  rw [hpoly_eq]
  change DerivableInSize ([] : List (Formula (RFNVar n m L)))
    (rfnFormula (resVerifierCircuit n m L)) (Cbig * N ^ 15)
  have hmono : ∀ {φ : Formula (RFNVar n m L)} {b₁ b₂ : ℕ},
      DerivableInSize [] φ b₁ → b₁ ≤ b₂ → DerivableInSize [] φ b₂ :=
    fun ⟨L', h1, h2, h3⟩ hle => ⟨L', h1, h2, h3.trans hle⟩
  unfold resVerifierCircuit
  split_ifs with hn hL hm
  · exact hmono (hCmain n m L hn hL) (Nat.mul_le_mul_right _ (by dsimp only [Cbig]; omega))
  · exact hmono (hCcf n m L) (Nat.mul_le_mul (by dsimp only [Cbig]; omega) hN2_15)
  · have hn0 : n = 0 := by omega
    subst hn0
    exact hmono (hCct m L hm) (by
      simpa only [N, zero_add] using Nat.mul_le_mul (by dsimp only [Cbig]; omega) hN2_15)
  · exact hmono (hCcf n m L) (Nat.mul_le_mul (by dsimp only [Cbig]; omega) hN2_15)

/-- **Extended Frege simulates Resolution via propositional reflection**:
`EF.proofSystem.Simulates Resolution.proofSystem`, derived directly from the general
reflection-implies-simulation theorem (`proofSystem_simulates_of_hasPolyReflection`) instantiated on
`resVerifierCircuitFamily` and `hasPolyReflection_resVerifierCircuitFamily`. -/
theorem proofSystem_simulates_resolution :
    EF.proofSystem.Simulates Resolution.proofSystem :=
  proofSystem_simulates_of_hasPolyReflection resVerifierCircuitFamily
    hasPolyReflection_resVerifierCircuitFamily

end EF

end Cslib.Logic.PL
