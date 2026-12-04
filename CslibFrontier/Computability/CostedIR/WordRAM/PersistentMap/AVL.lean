/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Repr
import CslibFrontier.Computability.WordRAM.Call

/-!
# Persistent AVL map ordering, lookups, and comparator realizations for `CostedIR`

Layers `CostedIR`-specific `(eqE, ltE)` BST ordering (`MapAVL.Ordered`, `MapAVL.Valid`), pure
BST lookup (`MapAVL.get`), the capacity-indexed logarithmic height bound
(`MapAVL.height_le_two_mul_bitLength`), and the compiled comparator code/certificate contracts
(`OrdCode`, `OrdRealization`) onto
the shared `MapAVL` model and `MapAVL.Rep` 6-word arena layout defined in
`CslibFrontier/Computability/CostedIR/WordRAM/Repr.lean`, reusing `AVLTree.HeightConsistent`,
`AVLTree.Balanced`, and `AVLTree.fib_height_le_numNodes_add_one` from
`CslibFrontier/DataStructure/AVLTree/Basic.lean`. Balanced path-copying `mSet` lives in
`PersistentMap.{Balance, Set}`; follow-up `Expr` compilation is tracked under #2205.

## Main definitions

- `MapAVL.Ordered`, `MapAVL.Valid`: BST ordering with respect to `ltE`, and combined validity with
  `AVLTree.HeightConsistent` and `AVLTree.Balanced`.
- `MapAVL.get`: pure BST lookup on `MapAVL` using `(eqE, ltE)`.
- `OrdCode`: width-independent comparator register indices and compiled `(eqCode, ltCode)`.
- `OrdRealization`: certified Word-RAM comparator contract extending `OrdCode` for `(eqE, ltE)`.

## Main results

- `MapAVL.height_le_two_mul_bitLength`: logarithmic AVL height bound
  `t.cachedHeight ≤ 2 * RAM.bitLength cap` for `t.numNodes ≤ cap`, derived from
  `AVLTree.fib_height_le_numNodes_add_one`.
- `MapAVL.Ordered.mapWellFormed`, `MapAVL.Ordered.get_eq_mapLookup`: `MapWellFormed` and lookup
  agreement with `mapLookup` under `LawfulMapOrd`.
- `MapAVL.Rep.to_valRep`: lifting `MapAVL.Rep` and `Ordered` to `ValRep (.map cap k v)`.
- `OrdRealization.callBank_execWithin`: shared register-bank comparator call lemma used by `mGet`
  and `mSet`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM
open Cslib.DataStructure (AVLTree)

/-! ## 1. Height Bounds for `MapAVL` -/

namespace MapAVL

section Structure

variable {α β : Type}

private theorem height_le_two_mul_log {t : MapAVL α β}
    (hc : t.HeightConsistent) (hb : t.Balanced) :
    t.cachedHeight ≤ 2 * Nat.log 2 (t.numNodes + 1) :=
  Nat.le_two_mul_log_of_fib_le (AVLTree.fib_height_le_numNodes_add_one hc hb)

/-- Capacity-indexed height bound: `t.numNodes ≤ cap` implies
`t.cachedHeight ≤ 2 * RAM.bitLength cap`. -/
theorem height_le_two_mul_bitLength {t : MapAVL α β}
    (hc : t.HeightConsistent) (hb : t.Balanced) {cap : ℕ} (hcap : t.numNodes ≤ cap) :
    t.cachedHeight ≤ 2 * RAM.bitLength cap := by
  have hlog : Nat.log 2 (t.numNodes + 1) ≤ RAM.bitLength cap := by
    have h1 : t.numNodes + 1 ≤ 2 ^ RAM.bitLength cap :=
      (Nat.add_le_add_right hcap 1).trans (RAM.lt_two_pow_bitLength cap)
    exact (Nat.log_mono_right h1).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
  exact (height_le_two_mul_log hc hb).trans (Nat.mul_le_mul_left 2 hlog)

end Structure

/-! ## 2. Strict-Ordered Trees and Lookups -/

section Ordered

variable {B : Type} {S : SortInterp B} {O : OpSig B} {k v : Ty B}
  {OI : OpsInterp S O} {eqE ltE : Expr O [k, k] .bool}

/-- Strict BST ordering of `t` with respect to `ltE`. -/
@[expose] def Ordered (OI : OpsInterp S O) (ltE : Expr O [k, k] .bool) :
    MapAVL (k.denote S) (v.denote S) → Prop
  | .nil => True
  | .node (k₀, _) _ l r =>
      Ordered OI ltE l ∧ Ordered OI ltE r ∧
      (∀ p ∈ toList l, ltE.eval OI (.cons p.1 (.cons k₀ .nil)) = true) ∧
      (∀ p ∈ toList r, ltE.eval OI (.cons k₀ (.cons p.1 .nil)) = true)

/-- Combined BST-ordering, cached-height, and AVL-balance validity invariant. -/
@[expose] def Valid (OI : OpsInterp S O) (ltE : Expr O [k, k] .bool)
    (t : MapAVL (k.denote S) (v.denote S)) : Prop :=
  Ordered OI ltE t ∧ t.HeightConsistent ∧ t.Balanced

private theorem Ordered.pairwise_lt (hord : LawfulMapOrd OI eqE ltE) :
    ∀ {t : MapAVL (k.denote S) (v.denote S)}, Ordered OI ltE t →
      (toList t).Pairwise fun a b => ltE.eval OI (.cons a.1 (.cons b.1 .nil)) = true
  | .nil, _ => .nil
  | .node _ _ l r, ⟨hol, hor, hl, hr⟩ => by
    rw [toList_node, List.pairwise_append]
    refine ⟨Ordered.pairwise_lt hord hol, List.pairwise_cons.2 ⟨hr, Ordered.pairwise_lt hord hor⟩,
      fun a ha b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hl a ha
    · exact hord.lt_trans _ _ _ (hl a ha) (hr b hb)

private theorem Ordered.pairwise_eq_false (hord : LawfulMapOrd OI eqE ltE)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : Ordered OI ltE t) :
    (toList t).Pairwise fun a b => eqE.eval OI (.cons a.1 (.cons b.1 .nil)) = false :=
  (ht.pairwise_lt hord).imp hord.lt_not_eq

private theorem Ordered.pairwise_ne (hord : LawfulMapOrd OI eqE ltE)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : Ordered OI ltE t) :
    (toList t).Pairwise fun a b => a.1 ≠ b.1 :=
  (ht.pairwise_eq_false hord).imp fun {a _} h heq => by
    have := hord.eq_refl a.1; rw [← heq] at h; exact Bool.false_ne_true (h.symm.trans this)

/-- Every `Ordered` tree within capacity satisfies `MapWellFormed` under `LawfulMapOrd`. -/
theorem Ordered.mapWellFormed (hord : LawfulMapOrd OI eqE ltE) {cap : ℕ}
    {t : MapAVL (k.denote S) (v.denote S)} (ht : Ordered OI ltE t) (hcap : t.numNodes ≤ cap) :
    MapWellFormed OI cap eqE (toList t) :=
  ⟨numNodes_eq_length_toList t ▸ hcap, ht.pairwise_eq_false hord⟩

/-- Pure BST lookup on `MapAVL` using `(eqE, ltE)`. -/
@[expose] def get (OI : OpsInterp S O) (eqE ltE : Expr O [k, k] .bool) (key : k.denote S) :
    MapAVL (k.denote S) (v.denote S) → Option (v.denote S)
  | .nil => none
  | .node (k₀, v₀) _ l r =>
    if eqE.eval OI (.cons k₀ (.cons key .nil)) then some v₀
    else if ltE.eval OI (.cons key (.cons k₀ .nil)) then get OI eqE ltE key l
    else get OI eqE ltE key r

/-- On an `Ordered` tree under `LawfulMapOrd`, `MapAVL.get` equals `mapLookup` on its in-order
list. -/
theorem Ordered.get_eq_mapLookup (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S) :
    ∀ {t : MapAVL (k.denote S) (v.denote S)}, Ordered OI ltE t →
      get OI eqE ltE key t = mapLookup OI eqE (toList t) key
  | .nil, _ => rfl
  | .node (k₀, v₀) _ l r, ⟨hol, hor, hl, hr⟩ => by
    rw [get, toList_node, mapLookup_append, mapLookup_cons]
    by_cases heq : eqE.eval OI (.cons k₀ (.cons key .nil)) = true
    · have hl0 := mapLookup_eq_none_of_lt hord fun p hp => by
        have h' := hl p hp; rwa [hord.lt_congr_right p.1 k₀ key heq] at h'
      simp [heq, hl0]
    · have heqf : eqE.eval OI (.cons k₀ (.cons key .nil)) = false :=
        Bool.eq_false_iff.2 heq
      by_cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil)) = true
      · have hr0 := mapLookup_eq_none_of_gt hord fun p hp => hord.lt_trans _ _ _ hlt (hr p hp)
        simp [heqf, hlt, hr0, Ordered.get_eq_mapLookup hord key hol]
      · have hgt : ltE.eval OI (.cons k₀ (.cons key .nil)) = true := by
          rcases hord.trichotomy key k₀ with h | h | h
          · exact absurd h hlt
          · exact absurd ((hord.eq_symm _ _).trans h) heq
          · exact h
        have hl0 := mapLookup_eq_none_of_lt hord fun p hp => hord.lt_trans _ _ _ (hl p hp) hgt
        simp [heqf, hlt, hl0, Ordered.get_eq_mapLookup hord key hor]

end Ordered

/-! ## 3. Lifting `MapAVL.Rep` to `ValRep (.map ...)` -/

section ArenaRep

/-- Every represented `Ordered` tree within capacity (`t.numNodes ≤ cap`) satisfies
`ValRep (.map cap k v)`. -/
theorem Rep.to_valRep {B : Type} {S : SortInterp B} {O : OpSig B} {w hp cap : ℕ}
    {mem : ℕ → ℕ} {BRep : BaseRepr S w} {OI : OpsInterp S O} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (hord : LawfulMapOrd OI eqE ltE)
    {t : MapAVL (k.denote S) (v.denote S)} {ptr : ℕ}
    (ht : Ordered OI ltE t) (hcap : t.numNodes ≤ cap)
    (hm : Rep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) t ptr) :
    ValRep BRep hp mem (.map cap k v) (toList t) ptr :=
  ⟨numNodes_eq_length_toList t ▸ hcap, ht.pairwise_ne hord, t.cachedHeight, ⟨t, hm, rfl, rfl⟩⟩

end ArenaRep

end MapAVL

/-! ## 4. Compiled Comparator Contract (`OrdCode`, `OrdRealization`) -/

/-- Width-independent compiled comparator register indices and code for persistent map routines,
decoupling code generation (`mGetCode`, `mSetCode`) from width-indexed execution certificates
(`#2205`). -/
structure OrdCode (r : ℕ) where
  /-- Register holding the first key operand. -/
  lhsReg : Fin r
  /-- Register holding the second key operand. -/
  rhsReg : Fin r
  /-- Register receiving the Boolean result (`1` for `true`, `0` for `false`). -/
  resReg : Fin r
  /-- Register holding the append-only arena frontier `hp`. -/
  hpReg : Fin r
  /-- Register holding constant `1`. -/
  oneReg : Fin r
  /-- Compiled equality routine. -/
  eqCode : Code .standard r
  /-- Compiled strict-order routine. -/
  ltCode : Code .standard r

/-- Certified Word-RAM realization of a map key comparator `(eqE, ltE : Expr O [k, k] .bool)`
under `OI : OpsInterp S O` and `BRep : BaseRepr S w`.

**Register framing convention:** `eq_exec` and `lt_exec` omit an explicit caller-register frame
clause because `eqCode` and `ltCode` own their private register bank `Fin r`; callers embed a
realization at an offset `Fin.natAdd base` into a larger machine register file and obtain
preservation of every register outside the bank via `Cslib.WordRAM.Code.preserves_rename_of_offset`
or `Cslib.WordRAM.Code.preserves_rename_of_forall_ne`. -/
structure OrdRealization {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) {w : ℕ} (BRep : BaseRepr S w) {k : Ty B}
    (eqE ltE : Expr O [k, k] .bool) (r : ℕ) extends OrdCode r where
  /-- The four input registers `(hpReg, oneReg, lhsReg, rhsReg)` are pairwise distinct. -/
  inputs_nodup : (List.ofFn ![hpReg, oneReg, lhsReg, rhsReg]).Nodup
  /-- Instruction bound for `eqCode`. -/
  eqTime : ℕ
  /-- Instruction bound for `ltCode`. -/
  ltTime : ℕ
  /-- Arena word allocation bound for `eqCode`. -/
  eqSpace : ℕ
  /-- Arena word allocation bound for `ltCode`. -/
  ltSpace : ℕ
  /-- `eqCode` is deterministic (`rand`-free). -/
  eq_isRandFree : eqCode.IsRandFree
  /-- `ltCode` is deterministic (`rand`-free). -/
  lt_isRandFree : ltCode.IsRandFree
  /-- `eqCode` does not inspect the physical word width `w`. -/
  eq_not_readsWidth : ¬eqCode.ReadsWidth
  /-- `ltCode` does not inspect the physical word width `w`. -/
  lt_not_readsWidth : ¬ltCode.ReadsWidth
  /-- Execution certificate for `eqCode`. -/
  eq_exec : ∀ (x : Data r) (a b : k.denote S) (W : ℕ),
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    k.Fits S W a →
    k.Fits S W b →
    W + eqE.cost ≤ w →
    ValRep BRep (x.regs hpReg) x.mem k a (x.regs lhsReg) →
    ValRep BRep (x.regs hpReg) x.mem k b (x.regs rhsReg) →
    Fits w (x.regs hpReg + eqSpace) →
    ∃ y, ExecWithin w eqCode x y eqTime ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + eqSpace ∧
      y.regs resReg = (if eqE.eval OI (.cons a (.cons b .nil)) then 1 else 0)
  /-- Execution certificate for `ltCode`. -/
  lt_exec : ∀ (x : Data r) (a b : k.denote S) (W : ℕ),
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    k.Fits S W a →
    k.Fits S W b →
    W + ltE.cost ≤ w →
    ValRep BRep (x.regs hpReg) x.mem k a (x.regs lhsReg) →
    ValRep BRep (x.regs hpReg) x.mem k b (x.regs rhsReg) →
    Fits w (x.regs hpReg + ltSpace) →
    ∃ y, ExecWithin w ltCode x y ltTime ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + ltSpace ∧
      y.regs resReg = (if ltE.eval OI (.cons a (.cons b .nil)) then 1 else 0)

private theorem callOrd_setup {w base rOrd : ℕ} (hpReg oneReg lhsReg rhsReg : Fin rOrd)
    (hp one lhsR rhsR : Fin (base + rOrd)) (x : Data (base + rOrd))
    (hnd : (List.ofFn ![hpReg, oneReg, lhsReg, rhsReg]).Nodup)
    (hone0 : one.val < base) (hlhs0 : lhsR.val < base) (hrhs0 : rhsR.val < base) :
    let f : Fin rOrd → Fin (base + rOrd) := Fin.natAdd base
    let rHp := f hpReg; let rOne := f oneReg; let rLhs := f lhsReg; let rRhs := f rhsReg
    ∃ x₁ x₂ x₃ x₄,
      Exec (B := .standard) w (.op (.copy rHp hp)) x x₁ 1 ∧
      Exec (B := .standard) w (.op (.copy rOne one)) x₁ x₂ 1 ∧
      Exec (B := .standard) w (.op (.copy rLhs lhsR)) x₂ x₃ 1 ∧
      Exec (B := .standard) w (.op (.copy rRhs rhsR)) x₃ x₄ 1 ∧
      x₄.mem = x.mem ∧ x₄.regs rHp = x.regs hp ∧ x₄.regs rOne = x.regs one ∧
      x₄.regs rLhs = x.regs lhsR ∧ x₄.regs rRhs = x.regs rhsR ∧
      ∀ j : Fin (base + rOrd), j.val < base → x₄.regs j = x.regs j := by
  intro f rHp rOne rLhs rRhs
  have hf : Function.Injective f := Fin.natAdd_injective rOrd base
  have hfinj := List.nodup_ofFn.1 hnd
  have hne : ∀ (u : Fin rOrd) (j : Fin (base + rOrd)), j.val < base → f u ≠ j := by
    intro u j hj h; have := congrArg Fin.val h; simp [f, Fin.natAdd] at this; omega
  have hdiff : ∀ (a b : Fin 4), a ≠ b →
      f (![hpReg, oneReg, lhsReg, rhsReg] a) ≠ f (![hpReg, oneReg, lhsReg, rhsReg] b) :=
    fun a b hab e => hab (hfinj (hf e))
  set x₁ := x.set rHp (x.regs hp)
  set x₂ := x₁.set rOne (x₁.regs one)
  set x₃ := x₂.set rLhs (x₂.regs lhsR)
  set x₄ := x₃.set rRhs (x₃.regs rhsR)
  have hx₁k : ∀ j, j ≠ rHp → x₁.regs j = x.regs j := fun j hj => by
    simp [x₁, Function.update_of_ne hj]
  have hx₂k : ∀ j, j ≠ rOne → x₂.regs j = x₁.regs j := fun j hj => by
    simp [x₂, Function.update_of_ne hj]
  have hx₃k : ∀ j, j ≠ rLhs → x₃.regs j = x₂.regs j := fun j hj => by
    simp [x₃, Function.update_of_ne hj]
  have hx₄k : ∀ j, j ≠ rRhs → x₄.regs j = x₃.regs j := fun j hj => by
    simp [x₄, Function.update_of_ne hj]
  refine ⟨x₁, x₂, x₃, x₄, Exec.copy, Exec.copy, Exec.copy, Exec.copy, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx₄k rHp (hdiff 0 3 (by decide)), hx₃k rHp (hdiff 0 2 (by decide)),
      hx₂k rHp (hdiff 0 1 (by decide))]
    simp [x₁]
  · rw [hx₄k rOne (hdiff 1 3 (by decide)), hx₃k rOne (hdiff 1 2 (by decide))]
    simpa [x₂] using hx₁k one (hne hpReg one hone0).symm
  · rw [hx₄k rLhs (hdiff 2 3 (by decide))]
    simpa [x₃] using (hx₂k lhsR (hne oneReg lhsR hlhs0).symm).trans
      (hx₁k lhsR (hne hpReg lhsR hlhs0).symm)
  · simp [x₄, hx₃k _ (hne lhsReg rhsR hrhs0).symm, hx₂k _ (hne oneReg rhsR hrhs0).symm,
      hx₁k _ (hne hpReg rhsR hrhs0).symm]
  · intro j hj
    exact (hx₄k j (hne rhsReg j hj).symm).trans ((hx₃k j (hne lhsReg j hj).symm).trans
      ((hx₂k j (hne oneReg j hj).symm).trans (hx₁k j (hne hpReg j hj).symm)))

private theorem callBank_execWithin_aux {B : Type} {S : SortInterp B}
    {w base rOrd W space T : ℕ} {BRep : BaseRepr S w} {k : Ty B}
    (code : Code .standard rOrd) (hpReg oneReg lhsReg rhsReg resReg : Fin rOrd)
    (hp one lhsR rhsR cmp : Fin (base + rOrd)) (a b : k.denote S) (bVal : Bool)
    (x : Data (base + rOrd))
    (hnd : (List.ofFn ![hpReg, oneReg, lhsReg, rhsReg]).Nodup)
    (hhp0 : hp.val < base) (hone0 : one.val < base) (hlhs0 : lhsR.val < base)
    (hrhs0 : rhsR.val < base) (hhpCmp : hp ≠ cmp)
    (hpos : 1 ≤ x.regs hp) (hone : x.regs one = 1)
    (haFits : k.Fits S W a) (hbFits : k.Fits S W b) (hSpace : Fits w (x.regs hp + space))
    (haRep : ValRep BRep (x.regs hp) x.mem k a (x.regs lhsR))
    (hbRep : ValRep BRep (x.regs hp) x.mem k b (x.regs rhsR))
    (hspec : ∀ (z : Data rOrd),
      1 ≤ z.regs hpReg → z.regs oneReg = 1 → k.Fits S W a → k.Fits S W b →
      ValRep BRep (z.regs hpReg) z.mem k a (z.regs lhsReg) →
      ValRep BRep (z.regs hpReg) z.mem k b (z.regs rhsReg) →
      Fits w (z.regs hpReg + space) →
      ∃ y, ExecWithin w code z y T ∧
        PrefixFrame (z.regs hpReg) (z.regs hpReg) (y.regs hpReg) z.mem y.mem ∧
        y.regs hpReg ≤ z.regs hpReg + space ∧
        y.regs resReg = (if bVal then 1 else 0)) :
    let f : Fin rOrd → Fin (base + rOrd) := Fin.natAdd base
    let rHp := f hpReg; let rOne := f oneReg; let rLhs := f lhsReg
    let rRhs := f rhsReg; let rRes := f resReg
    let seg : Code .standard (base + rOrd) := ram[
      rHp ← hp; rOne ← one; rLhs ← lhsR; rRhs ← rhsR;
      ⟪code.rename f⟫;
      hp ← rHp; cmp ← rRes ]
    ∃ y, ExecWithin w seg x y (T + 6) ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      y.regs hp ≤ x.regs hp + space ∧
      y.regs cmp = (if bVal then 1 else 0) ∧
      ∀ j : Fin (base + rOrd), j.val < base → j ≠ hp → j ≠ cmp → y.regs j = x.regs j := by
  intro f rHp rOne rLhs rRhs rRes seg
  have hf : Function.Injective f := Fin.natAdd_injective rOrd base
  have hne : ∀ (u : Fin rOrd) (j : Fin (base + rOrd)), j.val < base → f u ≠ j := by
    intro u j hj h; have := congrArg Fin.val h; simp [f, Fin.natAdd] at this; omega
  obtain ⟨x₁, x₂, x₃, x₄, hp1, hp2, hp3, hp4, hx₄m, hx₄hp, hx₄one, hx₄lhs, hx₄rhs, hx₄low⟩ :=
    callOrd_setup (w := w) hpReg oneReg lhsReg rhsReg hp one lhsR rhsR x hnd hone0 hlhs0 hrhs0
  have hcallee : ∃ b, ExecWithin w code (x₄.comap f) b T ∧
      PrefixFrame (x.regs hp) (x.regs hp) (b.regs hpReg) x.mem b.mem ∧
      b.regs hpReg ≤ x.regs hp + space ∧ b.regs resReg = (if bVal then 1 else 0) := by
    simpa only [f, Data.comap_regs, Data.comap_mem, hx₄m, hx₄hp] using hspec (x₄.comap f)
      (by simpa [f, Data.comap_regs, hx₄hp] using hpos)
      (by simpa [f, Data.comap_regs, hx₄one] using hone) haFits hbFits
      (by simpa [f, Data.comap_regs, Data.comap_mem, hx₄m, hx₄hp, hx₄lhs] using haRep)
      (by simpa [f, Data.comap_regs, Data.comap_mem, hx₄m, hx₄hp, hx₄rhs] using hbRep)
      (by simpa [f, Data.comap_regs, hx₄hp] using hSpace)
  obtain ⟨y, hy, hres⟩ := ExecWithin.call hf hp4.within hcallee
    (prep := (.op (.copy rRhs rhsR)))
    (cont := ram[ hp ← rHp; cmp ← rRes ])
    (Q := fun b => PrefixFrame (x.regs hp) (x.regs hp) (b.regs hpReg) x.mem b.mem ∧
      b.regs hpReg ≤ x.regs hp + space ∧ b.regs resReg = (if bVal then 1 else 0))
    (R := fun y => PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      y.regs hp ≤ x.regs hp + space ∧ y.regs cmp = (if bVal then 1 else 0) ∧
      ∀ j : Fin (base + rOrd), j.val < base → j ≠ hp → j ≠ cmp → y.regs j = x.regs j)
    (fun b ⟨hextB, hspB, hresB⟩ hbkeep => by
      set x₆ := b.set hp (b.regs rHp)
      set y := x₆.set cmp (x₆.regs rRes)
      have hyhp : y.regs hp = b.regs rHp := by
        simp only [y, Data.set_regs, Function.update_of_ne hhpCmp, Function.update_self, x₆]
      have hneRes : rRes ≠ hp := hne resReg hp hhp0
      have hycmp : y.regs cmp = b.regs rRes := by
        simp only [y, Data.set_regs, Function.update_self, x₆, Function.update_of_ne hneRes]
      exact ⟨y, (Exec.copy.seq Exec.copy).within,
        by simpa only [hyhp, y, x₆, Data.set_mem, Data.comap_regs, Data.comap_mem] using hextB,
        by simpa only [hyhp, Data.comap_regs] using hspB,
        by simpa only [hycmp, Data.comap_regs] using hresB,
        fun j hj jhp jcmp => by
          simp only [y, Data.set_regs, Function.update_of_ne jcmp, x₆, Function.update_of_ne jhp]
          exact (hbkeep j fun u => hne u j hj).trans (hx₄low j hj)⟩)
  exact ⟨y, (hp1.within.seq (hp2.within.seq (hp3.within.seq hy))).mono (by omega), hres⟩

/-- Shared helper for calling an `OrdRealization` comparator (`isEq = true` for `eqCode`,
`isEq = false` for `ltCode`) in an offset register bank `Fin.natAdd base`, charging `T + 6`
instructions, framing `mem` via `PrefixFrame`, writing the Boolean output into `cmp`, and
preserving all other low registers `< base`. -/
theorem OrdRealization.callBank_execWithin {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w base rOrd W : ℕ} {BRep : BaseRepr S w} {k : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd) (isEq : Bool)
    (hp one lhsR rhsR cmp : Fin (base + rOrd)) (a b : k.denote S) (x : Data (base + rOrd))
    (hhp0 : hp.val < base) (hone0 : one.val < base) (hlhs0 : lhsR.val < base)
    (hrhs0 : rhsR.val < base) (hhpCmp : hp ≠ cmp)
    (hpos : 1 ≤ x.regs hp) (hone : x.regs one = 1)
    (haFits : k.Fits S W a) (hbFits : k.Fits S W b)
    (hW : W + cond isEq eqE.cost ltE.cost ≤ w)
    (hSpace : Fits w (x.regs hp + cond isEq R.eqSpace R.ltSpace))
    (haRep : ValRep BRep (x.regs hp) x.mem k a (x.regs lhsR))
    (hbRep : ValRep BRep (x.regs hp) x.mem k b (x.regs rhsR)) :
    let f : Fin rOrd → Fin (base + rOrd) := Fin.natAdd base
    let rHp := f R.hpReg; let rOne := f R.oneReg; let rLhs := f R.lhsReg
    let rRhs := f R.rhsReg; let rRes := f R.resReg
    let seg : Code .standard (base + rOrd) := ram[
      rHp ← hp; rOne ← one; rLhs ← lhsR; rRhs ← rhsR;
      ⟪(cond isEq R.eqCode R.ltCode).rename f⟫;
      hp ← rHp; cmp ← rRes ]
    let bVal := cond isEq (eqE.eval OI (.cons a (.cons b .nil)))
      (ltE.eval OI (.cons a (.cons b .nil)))
    ∃ y, ExecWithin w seg x y (cond isEq R.eqTime R.ltTime + 6) ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      y.regs hp ≤ x.regs hp + cond isEq R.eqSpace R.ltSpace ∧
      y.regs cmp = (if bVal then 1 else 0) ∧
      ∀ j : Fin (base + rOrd), j.val < base → j ≠ hp → j ≠ cmp → y.regs j = x.regs j := by
  cases isEq
  · exact callBank_execWithin_aux R.ltCode R.hpReg R.oneReg R.lhsReg R.rhsReg R.resReg
      hp one lhsR rhsR cmp a b _ x R.inputs_nodup hhp0 hone0 hlhs0 hrhs0 hhpCmp hpos hone
      haFits hbFits hSpace haRep hbRep fun z h1 h2 h3 h4 h5 h6 h7 =>
        R.lt_exec z a b W h1 h2 h3 h4 hW h5 h6 h7
  · exact callBank_execWithin_aux R.eqCode R.hpReg R.oneReg R.lhsReg R.rhsReg R.resReg
      hp one lhsR rhsR cmp a b _ x R.inputs_nodup hhp0 hone0 hlhs0 hrhs0 hhpCmp hpos hone
      haFits hbFits hSpace haRep hbRep fun z h1 h2 h3 h4 h5 h6 h7 =>
        R.eq_exec z a b W h1 h2 h3 h4 hW h5 h6 h7

end Cslib.Computability.CostedIR
