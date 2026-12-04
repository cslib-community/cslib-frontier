/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.AVL
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.FinIndex

/-!
# Persistent AVL map lookup for `CostedIR` on the word RAM

Implements and verifies `mGetCode`, the logarithmic-depth persistent BST lookup over `MapAVL.Rep`
in the append-only bump arena (`PersistentMap.AVL`), parameterized by an `OrdRealization`
for a comparator `(eqE, ltE)` satisfying `LawfulMapOrd`. Follow-up balanced path-copying `mSet` and
`Expr` compilation are tracked under #2205.

## Main definitions

- `mGetHpReg`, `mGetResReg`, `mGetRootReg`, `mGetKeyReg`, `mGetZeroReg`, `mGetOneReg`: caller
  register indices of `mGetCode` on `Fin (11 + rOrd)`.
- `mGetTimeBudget`: instruction upper bound `(2 * RAM.bitLength cap) * (eqTime + ltTime + 22) + 4`.
- `mGetSpaceBudget`: arena-word upper bound `(2 * RAM.bitLength cap) * (eqSpace + ltSpace) + 1`.
- `mGetCode`: compiled Word-RAM persistent AVL lookup routine.

## Main results

- `mGet_preserves`, `mGet_not_readsWidth`, `mGet_isRandFree`: register-preservation, width
  independence, and randomness-freeness of `mGetCode`.
- `mGet_execWithin`: execution certificate showing `mGetCode` terminates within `mGetTimeBudget`
  instructions and `mGetSpaceBudget` arena words, extends memory via `PrefixFrame`, and returns
  `ValRep (.opt v)` for `mapLookup OI eqE t.toList key`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM
open Cslib.DataStructure (AVLTree)

/-! ## 1. Framing Helpers -/

section Helpers

private theorem ValRep.frame_eq {B : Type} {S : SortInterp B} {w hp hp' ptr₀ ptr₁ : ℕ}
    {mem mem' : ℕ → ℕ} {BRep : BaseRepr S w} {t : Ty B} {a : t.denote S}
    (hext : PrefixFrame hp hp hp' mem mem') (hptr : ptr₁ = ptr₀)
    (ha : ValRep BRep hp mem t a ptr₀) : ValRep BRep hp' mem' t a ptr₁ :=
  hptr ▸ ValRep.frame hext ha

private theorem MapAVL.Rep.frame_eq {B : Type} {S : SortInterp B} {w hp hp' ptr₀ ptr₁ : ℕ}
    {mem mem' : ℕ → ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {t : MapAVL (k.denote S) (v.denote S)}
    (hext : PrefixFrame hp hp hp' mem mem') (hptr : ptr₁ = ptr₀)
    (ht : MapAVL.Rep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) t ptr₀) :
    MapAVL.Rep w hp' mem' (ValRep BRep hp' mem' k) (ValRep BRep hp' mem' v) t ptr₁ :=
  hptr ▸ ht.frame hext (fun _ _ => ValRep.frame hext) (fun _ _ => ValRep.frame hext)

private theorem copy_preserves {B : Basis} {r : ℕ} {d s j : Fin r} (h : d ≠ j) :
    (Code.op (B := B) (.copy d s)).Preserves j := by
  simp [Code.Preserves, Op.dest, h]

end Helpers

/-! ## 2. Persistent AVL Lookup (`mGetCode`) -/

section MapGet

/-- `mGetCode` frontier register index. -/
@[expose] def mGetHpReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨0, by omega⟩
/-- `mGetCode` output register index (receives `.opt v` pointer). -/
@[expose] def mGetResReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨1, by omega⟩
/-- `mGetCode` input map-root register index. -/
@[expose] def mGetRootReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨2, by omega⟩
/-- `mGetCode` input key register index. -/
@[expose] def mGetKeyReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨3, by omega⟩
/-- `mGetCode` constant-`0` register index. -/
@[expose] def mGetZeroReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨4, by omega⟩
/-- `mGetCode` constant-`1` register index. -/
@[expose] def mGetOneReg (rOrd : ℕ) : Fin (11 + rOrd) := ⟨5, by omega⟩

private def mGetCur (rOrd : ℕ) : Fin (11 + rOrd) := ⟨6, by omega⟩
private def mGetCurPtr (rOrd : ℕ) : Fin (11 + rOrd) := ⟨7, by omega⟩
private def mGetNodeK (rOrd : ℕ) : Fin (11 + rOrd) := ⟨8, by omega⟩
private def mGetNodeV (rOrd : ℕ) : Fin (11 + rOrd) := ⟨9, by omega⟩
private def mGetCmp (rOrd : ℕ) : Fin (11 + rOrd) := ⟨10, by omega⟩

local macro "fin_get" : tactic =>
  `(tactic| (try dsimp only [mGetHpReg, mGetResReg, mGetRootReg, mGetKeyReg, mGetZeroReg,
    mGetOneReg, mGetCur, mGetCurPtr, mGetNodeK, mGetNodeV, mGetCmp]) <;>
    (first | fin_index |
      (simp (discharger := omega) only [Fin.ext_iff, ne_eq, Fin.val_natAdd, Fin.val_mk,
        Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt] <;> omega)))

/-- Instruction upper bound for `mGetCode` at capacity `cap` and comparator times
`(eqTime, ltTime)`. -/
@[expose] def mGetTimeBudget (cap eqTime ltTime : ℕ) : ℕ :=
  (2 * RAM.bitLength cap) * (eqTime + ltTime + 22) + 4

/-- Arena-word upper bound for `mGetCode` at capacity `cap` and comparator spaces
`(eqSpace, ltSpace)`. -/
@[expose] def mGetSpaceBudget (cap eqSpace ltSpace : ℕ) : ℕ :=
  (2 * RAM.bitLength cap) * (eqSpace + ltSpace) + 1

/-- Compiled persistent AVL map lookup routine on `Fin (11 + rOrd)`. -/
@[expose] def mGetCode {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd : ℕ} {BRep : BaseRepr S w} {k : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd) :
    Code .standard (11 + rOrd) :=
  let hp := mGetHpReg rOrd; let res := mGetResReg rOrd; let root := mGetRootReg rOrd
  let key := mGetKeyReg rOrd; let zero := mGetZeroReg rOrd; let one := mGetOneReg rOrd
  let cur : Fin (11 + rOrd) := ⟨6, by omega⟩
  let curPtr : Fin (11 + rOrd) := ⟨7, by omega⟩
  let nodeK : Fin (11 + rOrd) := ⟨8, by omega⟩
  let nodeV : Fin (11 + rOrd) := ⟨9, by omega⟩
  let cmp : Fin (11 + rOrd) := ⟨10, by omega⟩
  let fOrd : Fin rOrd → Fin (11 + rOrd) := Fin.natAdd 11
  let rHp := fOrd R.hpReg; let rOne := fOrd R.oneReg; let rLhs := fOrd R.lhsReg
  let rRhs := fOrd R.rhsReg; let rRes := fOrd R.resReg
  let body : Code .standard (11 + rOrd) := ram[
    nodeK ← *curPtr;
    rHp ← hp; rOne ← one; rLhs ← nodeK; rRhs ← key;
    ⟪R.eqCode.rename fOrd⟫;
    hp ← rHp; cmp ← rRes;
    if cmp = one then [
      ⟪readField nodeV curPtr cur 1⟫;
      ⟪allocWords hp res cur one ![nodeV]⟫;
      curPtr ← zero
    ] else [
      rHp ← hp; rOne ← one; rLhs ← key; rRhs ← nodeK;
      ⟪R.ltCode.rename fOrd⟫;
      hp ← rHp; cmp ← rRes;
      if cmp = one then [
        ⟪readField curPtr curPtr cur 2⟫
      ] else [
        ⟪readField curPtr curPtr cur 3⟫
      ]
    ] ]
  ram[ res ← zero;
       curPtr ← root;
       while zero < curPtr do [ ⟪body⟫ ] ]

private def mGetLoopBody {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd : ℕ} {BRep : BaseRepr S w} {k : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd) :
    Code .standard (11 + rOrd) :=
  match mGetCode R with
  | .seq _ (.seq _ (.loop _ body)) => body
  | _ => .skip

private theorem mGetCode_eq {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd : ℕ} {BRep : BaseRepr S w} {k : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd) :
    let res := mGetResReg rOrd; let root := mGetRootReg rOrd
    let zero := mGetZeroReg rOrd; let curPtr := mGetCurPtr rOrd
    mGetCode R = ram[ res ← zero;
      curPtr ← root;
      while zero < curPtr do [ ⟪mGetLoopBody R⟫ ] ] := rfl

/-- `mGetCode R` preserves the caller input registers `(root, key, zero, one)`. -/
theorem mGet_preserves {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd : ℕ} {BRep : BaseRepr S w} {k : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd) :
    (mGetCode R).Preserves (mGetRootReg rOrd) ∧
      (mGetCode R).Preserves (mGetKeyReg rOrd) ∧
      (mGetCode R).Preserves (mGetZeroReg rOrd) ∧
      (mGetCode R).Preserves (mGetOneReg rOrd) := by
  have hbody : ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 →
      (mGetLoopBody R).Preserves j := by
    intro j hj
    dsimp only [mGetLoopBody, mGetCode]
    have hlow : j.val < 11 ∨ 11 + rOrd ≤ j.val := by
      rcases hj with rfl | rfl | rfl | rfl <;>
        exact Or.inl (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by decide))
    have hf : ∀ a : Fin rOrd, Fin.natAdd 11 a ≠ j := fun a h => by
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd] at this
      omega
    have hneq : j ≠ mGetHpReg rOrd ∧ j ≠ mGetResReg rOrd ∧ j ≠ mGetCur rOrd ∧
        j ≠ mGetCurPtr rOrd ∧ j ≠ mGetNodeK rOrd ∧ j ≠ mGetNodeV rOrd ∧ j ≠ mGetCmp rOrd := by
      rcases hj with rfl | rfl | rfl | rfl <;>
        exact ⟨(by fin_get), (by fin_get), (by fin_get), (by fin_get),
          (by fin_get), (by fin_get), (by fin_get)⟩
    rcases hneq with ⟨j0, j1, j6, j7, j8, j9, j10⟩
    dsimp only [mGetCur, mGetCurPtr, mGetNodeK, mGetNodeV, mGetCmp] at j6 j7 j8 j9 j10
    refine ⟨by simp [Code.Preserves, Op.dest, j8.symm], copy_preserves (hf R.hpReg),
      copy_preserves (hf R.oneReg), copy_preserves (hf R.lhsReg), copy_preserves (hf R.rhsReg),
      Code.preserves_rename_of_offset R.eqCode (Fin.natAdd 11) (fun _ => rfl) j hlow,
      copy_preserves j0.symm, copy_preserves j10.symm,
      ⟨⟨readField_preserves _ _ _ 1 j9 j6,
        allocWords_preserves _ _ _ _ ![_] j0 j1 j6,
        copy_preserves j7.symm⟩,
       ⟨copy_preserves (hf R.hpReg), copy_preserves (hf R.oneReg),
        copy_preserves (hf R.lhsReg), copy_preserves (hf R.rhsReg),
        Code.preserves_rename_of_offset R.ltCode (Fin.natAdd 11) (fun _ => rfl) j hlow,
        copy_preserves j0.symm, copy_preserves j10.symm,
        ⟨readField_preserves _ _ _ 2 j7 j6, readField_preserves _ _ _ 3 j7 j6⟩⟩⟩⟩
  refine ⟨⟨copy_preserves (by fin_get), copy_preserves (by fin_get), hbody _ (Or.inl (by fin_get))⟩,
    ⟨copy_preserves (by fin_get), copy_preserves (by fin_get),
      hbody _ (Or.inr (Or.inl (by fin_get)))⟩,
    ⟨copy_preserves (by fin_get), copy_preserves (by fin_get),
      hbody _ (Or.inr (Or.inr (Or.inl (by fin_get))))⟩,
    ⟨copy_preserves (by fin_get), copy_preserves (by fin_get),
      hbody _ (Or.inr (Or.inr (Or.inr (by fin_get))))⟩⟩

/-- `mGetCode R` does not inspect the physical word width `w`. -/
theorem mGet_not_readsWidth {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd : ℕ} {BRep : BaseRepr S w} {k : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd) :
    ¬(mGetCode R).ReadsWidth := by
  have heq : ¬(R.eqCode.rename (Fin.natAdd 11)).ReadsWidth :=
    mt (Code.readsWidth_rename _ _).mp R.eq_not_readsWidth
  have hlt : ¬(R.ltCode.rename (Fin.natAdd 11)).ReadsWidth :=
    mt (Code.readsWidth_rename _ _).mp R.lt_not_readsWidth
  simp [mGetCode, Code.ReadsWidth, Op.ReadsWidth, heq, hlt,
    readField_not_readsWidth, allocWords_not_readsWidth]

/-- `mGetCode R` is deterministic (`rand`-free). -/
theorem mGet_isRandFree {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd : ℕ} {BRep : BaseRepr S w} {k : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd) :
    (mGetCode R).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
   Code.isRandFree_rename _ R.eq_isRandFree, trivial, trivial,
   ⟨⟨readField_isRandFree .., allocWords_isRandFree .., trivial⟩,
    ⟨trivial, trivial, trivial, trivial, Code.isRandFree_rename _ R.lt_isRandFree, trivial, trivial,
     ⟨readField_isRandFree .., readField_isRandFree ..⟩⟩⟩⟩

private theorem callOrd_setup {w base rOrd : ℕ} (hpReg oneReg lhsReg rhsReg : Fin rOrd)
    (hp one lhsR rhsR : Fin (base + rOrd)) (x : Data (base + rOrd))
    (hnd : (List.ofFn ![hpReg, oneReg, lhsReg, rhsReg]).Nodup)
    (hone0 : one.val < base) (hlhs0 : lhsR.val < base) (hrhs0 : rhsR.val < base) :
    let f : Fin rOrd → Fin (base + rOrd) := Fin.natAdd base
    let rHp := f hpReg; let rOne := f oneReg; let rLhs := f lhsReg; let rRhs := f rhsReg
    let seg : Code .standard (base + rOrd) := ram[ rHp ← hp; rOne ← one; rLhs ← lhsR; rRhs ← rhsR ]
    ∃ x₄, Exec w seg x x₄ 4 ∧
      x₄.mem = x.mem ∧ x₄.regs rHp = x.regs hp ∧ x₄.regs rOne = x.regs one ∧
      x₄.regs rLhs = x.regs lhsR ∧ x₄.regs rRhs = x.regs rhsR ∧
      ∀ j : Fin (base + rOrd), j.val < base → x₄.regs j = x.regs j := by
  intro f rHp rOne rLhs rRhs seg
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
  refine ⟨x₄, Exec.copy.seq (Exec.copy.seq (Exec.copy.seq Exec.copy)), rfl, ?_, ?_, ?_, ?_, ?_⟩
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

private theorem callOrd_execWithin {B : Type} {S : SortInterp B} {w base rOrd W space T : ℕ}
    {BRep : BaseRepr S w} {k : Ty B}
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
  obtain ⟨x₄, hpre, hx₄m, hx₄hp, hx₄one, hx₄lhs, hx₄rhs, hx₄low⟩ :=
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
  obtain ⟨y, hy, hres⟩ := ExecWithin.call hf hpre.within hcallee
    (prep := ram[ rHp ← hp; rOne ← one; rLhs ← lhsR; rRhs ← rhsR ])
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
  have hy' : ExecWithin w seg x y (4 + T + (1 + 1)) := by
    rw [ExecWithin.seq_assoc] at hy
    obtain ⟨z₁, _, _, ha, h₁, ht₁⟩ := ExecWithin.seq_iff.1 hy
    rw [ExecWithin.seq_assoc] at h₁
    obtain ⟨z₂, _, _, hb, h₂, ht₂⟩ := ExecWithin.seq_iff.1 h₁
    rw [ExecWithin.seq_assoc] at h₂
    exact (ha.seq (hb.seq h₂)).mono (by omega)
  exact ⟨y, hy'.mono (by omega), hres⟩

private theorem callMGetOrd {B : Type} {S : SortInterp B} {w rOrd W space T : ℕ}
    {BRep : BaseRepr S w} {k : Ty B}
    (code : Code .standard rOrd) (hpReg oneReg lhsReg rhsReg resReg : Fin rOrd)
    (lhsR rhsR : Fin (11 + rOrd)) (a b : k.denote S) (bVal : Bool) (x : Data (11 + rOrd))
    (hnd : (List.ofFn ![hpReg, oneReg, lhsReg, rhsReg]).Nodup)
    (hlhs0 : lhsR.val < 11) (hrhs0 : rhsR.val < 11)
    (hpos : 1 ≤ x.regs 0) (hone : x.regs 5 = 1)
    (haFits : k.Fits S W a) (hbFits : k.Fits S W b) (hSpace : Fits w (x.regs 0 + space))
    (haRep : ValRep BRep (x.regs 0) x.mem k a (x.regs lhsR))
    (hbRep : ValRep BRep (x.regs 0) x.mem k b (x.regs rhsR))
    (hspec : ∀ (z : Data rOrd),
      1 ≤ z.regs hpReg → z.regs oneReg = 1 → k.Fits S W a → k.Fits S W b →
      ValRep BRep (z.regs hpReg) z.mem k a (z.regs lhsReg) →
      ValRep BRep (z.regs hpReg) z.mem k b (z.regs rhsReg) →
      Fits w (z.regs hpReg + space) →
      ∃ y, ExecWithin w code z y T ∧
        PrefixFrame (z.regs hpReg) (z.regs hpReg) (y.regs hpReg) z.mem y.mem ∧
        y.regs hpReg ≤ z.regs hpReg + space ∧
        y.regs resReg = (if bVal then 1 else 0)) :
    let hp := mGetHpReg rOrd; let one := mGetOneReg rOrd; let cmp := mGetCmp rOrd
    let f : Fin rOrd → Fin (11 + rOrd) := Fin.natAdd 11
    let rHp := f hpReg; let rOne := f oneReg; let rLhs := f lhsReg
    let rRhs := f rhsReg; let rRes := f resReg
    let seg : Code .standard (11 + rOrd) := ram[
      rHp ← hp; rOne ← one; rLhs ← lhsR; rRhs ← rhsR;
      ⟪code.rename f⟫;
      hp ← rHp; cmp ← rRes ]
    ∃ y, ExecWithin w seg x y (T + 6) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + space ∧
      y.regs 10 = (if bVal then 1 else 0) ∧
      ∀ j : Fin (11 + rOrd), j.val < 11 → j ≠ 0 → j ≠ 10 → y.regs j = x.regs j := by
  have hg0 : mGetHpReg rOrd = 0 := by fin_get
  have hg5 : mGetOneReg rOrd = 5 := by fin_get
  have hg10 : mGetCmp rOrd = 10 := by fin_get
  simpa only [hg0, hg10] using callOrd_execWithin code hpReg oneReg lhsReg rhsReg resReg
    (mGetHpReg rOrd) (mGetOneReg rOrd) lhsR rhsR (mGetCmp rOrd) a b bVal x hnd
    (by fin_get) (by fin_get) hlhs0 hrhs0 (by fin_get)
    (by rw [hg0]; exact hpos) (by rw [hg5]; exact hone) haFits hbFits
    (by rw [hg0]; exact hSpace) (by rw [hg0]; exact haRep) (by rw [hg0]; exact hbRep) hspec

private theorem mGetLoop_step_eq {B : Type} {S : SortInterp B} {w rOrd : ℕ}
    {BRep : BaseRepr S w} {k v : Ty B}
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    (x₂ : Data (11 + rOrd)) (hpos : 1 ≤ x₂.regs 0) (hzero : x₂.regs 4 = 0)
    (hone : x₂.regs 5 = 1) (hSpace : Fits w (x₂.regs 0 + 1))
    (hcur₂ : MapAVL.Rep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) (.node (k₀, v₀) h l r) (x₂.regs 7)) :
    let hp := mGetHpReg rOrd; let res := mGetResReg rOrd; let zero := mGetZeroReg rOrd
    let one := mGetOneReg rOrd; let cur := mGetCur rOrd; let curPtr := mGetCurPtr rOrd
    let nodeV := mGetNodeV rOrd
    let body : Code .standard (11 + rOrd) := ram[
      ⟪readField nodeV curPtr cur 1⟫;
      ⟪allocWords hp res cur one ![nodeV]⟫;
      curPtr ← zero ]
    ∃ y, Exec w body x₂ y 9 ∧ y.regs 0 = x₂.regs 0 + 1 ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      ValRep BRep (y.regs 0) y.mem (.opt v) (some v₀) (y.regs 1) ∧ y.regs 7 = 0 ∧
      ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 → y.regs j = x₂.regs j := by
  cases hcur₂ with
  | node _ hbd _ _ _ _ hcell _ hv0 _ _ =>
    have hg0 : mGetHpReg rOrd = 0 := by fin_get
    have hg1 : mGetResReg rOrd = 1 := by fin_get
    have hg4 : mGetZeroReg rOrd = 4 := by fin_get
    have hg5 : mGetOneReg rOrd = 5 := by fin_get
    have hg7 : mGetCurPtr rOrd = 7 := by fin_get
    obtain ⟨x₃, hx₃, hx₃v, hx₃m, hx₃r⟩ := readField_exec (mGetNodeV rOrd) (mGetCurPtr rOrd)
      (mGetCur rOrd) 1 x₂ (by fin_get) (by rw [hg7]; exact hSpace.of_le (by omega))
    have h0x₃ : x₃.regs 0 = x₂.regs 0 := hx₃r 0 (by fin_get) (by fin_get)
    have h5x₃ : x₃.regs 5 = 1 := (hx₃r 5 (by fin_get) (by fin_get)).trans hone
    have hcell1 := hcell 1
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hcell1
    obtain ⟨x₄, hx₄, hx₄hp, hext₄, hx₄opt, hx₄r⟩ :=
      ValRep.allocWords_some (mGetHpReg rOrd) (mGetResReg rOrd) (mGetCur rOrd) (mGetOneReg rOrd)
        (mGetNodeV rOrd) x₃ (h0x₃ ▸ hpos) (by fin_get) (by fin_get) (by fin_get) (by fin_get)
        (by fin_get) (by fin_get) (by rw [hg5]; exact h5x₃) (h0x₃ ▸ hSpace)
        (by rw [hg0, hx₃m, h0x₃, hx₃v, hg7, hcell1]; exact hv0)
    rw [hg0] at hx₄hp hext₄ hx₄opt
    rw [hg1] at hx₄opt
    set y := x₄.set (mGetCurPtr rOrd) (x₄.regs (mGetZeroReg rOrd))
    have h0ne7 : (0 : Fin (11 + rOrd)) ≠ mGetCurPtr rOrd := by fin_get
    have h1ne7 : (1 : Fin (11 + rOrd)) ≠ mGetCurPtr rOrd := by fin_get
    have hy_keep : ∀ j : Fin (11 + rOrd), j ≠ mGetCurPtr rOrd → y.regs j = x₄.regs j :=
      fun j hj => by simp [y, Function.update_of_ne hj]
    refine ⟨y, hx₃.seq (hx₄.seq Exec.copy), by simp [y, Function.update_of_ne h0ne7, hx₄hp, h0x₃],
      by simpa only [y, Data.set_regs, Data.set_mem, Function.update_of_ne h0ne7, h0x₃, hx₃m]
        using hext₄,
      by simpa only [y, Data.set_regs, Data.set_mem, Function.update_of_ne h0ne7,
        Function.update_of_ne h1ne7] using hx₄opt,
      by simp [y, hg7, hg4, (hx₄r 4 (by fin_get) (by fin_get) (by fin_get)).trans
        ((hx₃r 4 (by fin_get) (by fin_get)).trans hzero)],
      fun j hj => ?_⟩
    rcases hj with rfl | rfl | rfl | rfl <;>
      exact (hy_keep _ (by fin_get)).trans
        ((hx₄r _ (by fin_get) (by fin_get) (by fin_get)).trans (hx₃r _ (by fin_get) (by fin_get)))

private theorem mGetLoop_step_ne_branch {w rOrd : ℕ} (b : Bool) (x₃ : Data (11 + rOrd))
    (hfit : Fits w (x₃.regs (mGetCurPtr rOrd) + if b then 2 else 3))
    (hcond : if b then Cond.Holds (.eq (mGetCmp rOrd) (mGetOneReg rOrd)) x₃
      else ¬Cond.Holds (.eq (mGetCmp rOrd) (mGetOneReg rOrd)) x₃) :
    let cur := mGetCur rOrd; let curPtr := mGetCurPtr rOrd
    ∃ y, ExecWithin w (Code.branch (.eq (mGetCmp rOrd) (mGetOneReg rOrd))
        (readField curPtr curPtr cur 2) (readField curPtr curPtr cur 3)) x₃ y 5 ∧
      y.regs 0 = x₃.regs 0 ∧ y.regs 1 = x₃.regs 1 ∧ y.mem = x₃.mem ∧
      y.regs 7 = x₃.mem (x₃.regs 7 + if b then 2 else 3) ∧
      ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 → y.regs j = x₃.regs j := by
  have hg7 : mGetCurPtr rOrd = 7 := by fin_get
  obtain ⟨y, hy, hyptr, hymem, hyr⟩ := readField_exec (mGetCurPtr rOrd) (mGetCurPtr rOrd)
    (mGetCur rOrd) (if b then 2 else 3) x₃ (by fin_get) hfit
  have hbranch : ExecWithin w (Code.branch (.eq (mGetCmp rOrd) (mGetOneReg rOrd))
      (readField (mGetCurPtr rOrd) (mGetCurPtr rOrd) (mGetCur rOrd) 2)
      (readField (mGetCurPtr rOrd) (mGetCurPtr rOrd) (mGetCur rOrd) 3)) x₃ y 5 := by
    cases b <;> dsimp at hcond hy
    · exact (ExecWithin.branch_neg hcond hy.within).mono (by omega)
    · exact (ExecWithin.branch_pos hcond hy.within).mono (by omega)
  refine ⟨y, hbranch, hyr 0 (by fin_get) (by fin_get), hyr 1 (by fin_get) (by fin_get), hymem,
    by simpa only [hg7] using hyptr, fun j hj => ?_⟩
  rcases hj with rfl | rfl | rfl | rfl <;> exact hyr _ (by fin_get) (by fin_get)

private theorem mGetLoop_step_ne {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    (key : k.denote S) (x₂ : Data (11 + rOrd))
    (hpos : 1 ≤ x₂.regs 0) (hone : x₂.regs 5 = 1)
    (hW : W + max eqE.cost ltE.cost ≤ w) (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x₂.regs 0 + R.ltSpace))
    (hkeyRep : ValRep BRep (x₂.regs 0) x₂.mem k key (x₂.regs 3))
    (hk0Rep : ValRep BRep (x₂.regs 0) x₂.mem k k₀ (x₂.regs 8))
    (hcur₂ : MapAVL.Rep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
      (ValRep BRep (x₂.regs 0) x₂.mem v) (.node (k₀, v₀) h l r) (x₂.regs 7)) :
    let hp := mGetHpReg rOrd; let keyR := mGetKeyReg rOrd; let one := mGetOneReg rOrd
    let cur := mGetCur rOrd; let curPtr := mGetCurPtr rOrd; let nodeK := mGetNodeK rOrd
    let cmp := mGetCmp rOrd; let fOrd : Fin rOrd → Fin (11 + rOrd) := Fin.natAdd 11
    let rHp := fOrd R.hpReg; let rOne := fOrd R.oneReg; let rLhs := fOrd R.lhsReg
    let rRhs := fOrd R.rhsReg; let rRes := fOrd R.resReg
    let body : Code .standard (11 + rOrd) := ram[
      rHp ← hp; rOne ← one; rLhs ← keyR; rRhs ← nodeK;
      ⟪R.ltCode.rename fOrd⟫; hp ← rHp; cmp ← rRes;
      if cmp = one then [ ⟪readField curPtr curPtr cur 2⟫ ]
      else [ ⟪readField curPtr curPtr cur 3⟫ ] ]
    ∃ y, ExecWithin w body x₂ y (R.ltTime + 11) ∧
      PrefixFrame (x₂.regs 0) (x₂.regs 0) (y.regs 0) x₂.mem y.mem ∧
      y.regs 0 ≤ x₂.regs 0 + R.ltSpace ∧ y.regs 1 = x₂.regs 1 ∧
      MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
        (ValRep BRep (y.regs 0) y.mem v)
        (if ltE.eval OI (.cons key (.cons k₀ .nil)) then l else r) (y.regs 7) ∧
      ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 → y.regs j = x₂.regs j := by
  have hg5 : mGetOneReg rOrd = 5 := by fin_get
  have hg7 : mGetCurPtr rOrd = 7 := by fin_get
  have hg10 : mGetCmp rOrd = 10 := by fin_get
  obtain ⟨x₃, hx₃, hext₃, hsp₃, hcmp₃, hx₃keep⟩ :=
    callMGetOrd R.ltCode R.hpReg R.oneReg R.lhsReg R.rhsReg R.resReg
      (mGetKeyReg rOrd) (mGetNodeK rOrd) key k₀ (ltE.eval OI (.cons key (.cons k₀ .nil))) x₂
      R.inputs_nodup (by fin_get) (by fin_get) hpos hone hkFits hk0Fits hSpace
      (by simpa [show mGetKeyReg rOrd = 3 from by fin_get] using hkeyRep)
      (by simpa [show mGetNodeK rOrd = 8 from by fin_get] using hk0Rep)
      (fun z zp z1 ha hb har hbr hs => R.lt_exec z key k₀ W zp z1 ha hb (by omega) har hbr hs)
  have hcur₃ := MapAVL.Rep.frame_eq hext₃
    (hx₃keep 7 (by fin_get) (by fin_get) (by fin_get)) hcur₂
  cases hcur₃ with
  | node _ hbd₃ _ _ _ _ hcell₃ _ _ hl₃ hr₃ =>
    have hfitPtr₃ : Fits w (x₃.regs 7 + 3) := (hSpace.of_le (by omega)).of_le (by omega)
    have hx₃_5 : x₃.regs 5 = 1 := (hx₃keep 5 (by fin_get) (by fin_get) (by fin_get)).trans hone
    have hcond : if hlt : ltE.eval OI (.cons key (.cons k₀ .nil)) then
        Cond.Holds (.eq (mGetCmp rOrd) (mGetOneReg rOrd)) x₃
      else ¬Cond.Holds (.eq (mGetCmp rOrd) (mGetOneReg rOrd)) x₃ := by
      cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil)) <;>
        simp [Cond.Holds, hg10, hg5, hcmp₃, hlt, hx₃_5]
    have hfitB : Fits w (x₃.regs (mGetCurPtr rOrd) +
        if ltE.eval OI (.cons key (.cons k₀ .nil)) then 2 else 3) := by
      rw [hg7]
      cases ltE.eval OI (.cons key (.cons k₀ .nil)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hfitPtr₃
      · exact hfitPtr₃.of_le (by omega)
    obtain ⟨y, hy, hy0, hy1, hymem, hy7, hykeep⟩ :=
      mGetLoop_step_ne_branch (ltE.eval OI (.cons key (.cons k₀ .nil))) x₃ hfitB (by
        cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil)) <;>
          simpa [hlt] using hcond)
    refine ⟨y, ?_, by simpa only [hy0, hymem] using hext₃, by rw [hy0]; exact hsp₃,
      hy1.trans (hx₃keep 1 (by fin_get) (by fin_get) (by fin_get)), ?_, fun j hj =>
        (hykeep j hj).trans ?_⟩
    · apply ExecWithin.mono
      · have hx₃' := hx₃
        simp only [← ExecWithin.seq_assoc] at hx₃' ⊢
        exact hx₃'.seq hy
      · omega
    · cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil))
      · have hc3 := hcell₃ 3
        simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hc3
        simpa [hlt, hy0, hymem, hy7, hc3] using hr₃
      · have hc2 := hcell₃ 2
        simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod] at hc2
        simpa [hlt, hy0, hymem, hy7, hc2] using hl₃
    · rcases hj with rfl | rfl | rfl | rfl <;>
        exact hx₃keep _ (by fin_get) (by fin_get) (by fin_get)

private theorem mGetLoop_step_eqCheck {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    (key : k.denote S) (x : Data (11 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hone : x.regs 5 = 1)
    (hW : W + max eqE.cost ltE.cost ≤ w) (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x.regs 0 + R.eqSpace + R.ltSpace + 1))
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hcur : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (.node (k₀, v₀) h l r) (x.regs 7)) :
    let hp := mGetHpReg rOrd; let keyR := mGetKeyReg rOrd; let one := mGetOneReg rOrd
    let curPtr := mGetCurPtr rOrd; let nodeK := mGetNodeK rOrd; let cmp := mGetCmp rOrd
    let fOrd : Fin rOrd → Fin (11 + rOrd) := Fin.natAdd 11
    let rHp := fOrd R.hpReg; let rOne := fOrd R.oneReg; let rLhs := fOrd R.lhsReg
    let rRhs := fOrd R.rhsReg; let rRes := fOrd R.resReg
    let pre : Code .standard (11 + rOrd) := ram[
      nodeK ← *curPtr;
      rHp ← hp; rOne ← one; rLhs ← nodeK; rRhs ← keyR;
      ⟪R.eqCode.rename fOrd⟫; hp ← rHp; cmp ← rRes ]
    ∃ x₂, ExecWithin w pre x x₂ (R.eqTime + 7) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (x₂.regs 0) x.mem x₂.mem ∧
      x₂.regs 0 ≤ x.regs 0 + R.eqSpace ∧
      x₂.regs 10 = (if eqE.eval OI (.cons k₀ (.cons key .nil)) then 1 else 0) ∧
      ValRep BRep (x₂.regs 0) x₂.mem k k₀ (x₂.regs 8) ∧
      MapAVL.Rep w (x₂.regs 0) x₂.mem (ValRep BRep (x₂.regs 0) x₂.mem k)
        (ValRep BRep (x₂.regs 0) x₂.mem v) (.node (k₀, v₀) h l r) (x₂.regs 7) ∧
      ∀ j : Fin (11 + rOrd), j.val < 11 → j ≠ 0 → j ≠ 8 → j ≠ 10 → x₂.regs j = x.regs j := by
  have hg3 : mGetKeyReg rOrd = 3 := by fin_get
  have hg7 : mGetCurPtr rOrd = 7 := by fin_get
  have hg8 : mGetNodeK rOrd = 8 := by fin_get
  cases hcur with
  | node _ _ _ _ _ _ hcell hk0Rep _ _ _ =>
    set x₁ := x.set (mGetNodeK rOrd) (x.mem (x.regs (mGetCurPtr rOrd)))
    have h0 := hcell 0
    simp only [Block.read, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_zero,
      Matrix.cons_val_zero] at h0
    have hx₁k0 : ValRep BRep (x₁.regs 0) x₁.mem k k₀ (x₁.regs 8) := by
      simp only [x₁, Data.set_regs, Data.set_mem,
        Function.update_of_ne (by fin_get : (0 : Fin (11 + rOrd)) ≠ mGetNodeK rOrd),
        ← hg8, Function.update_self, hg7, h0]
      exact hk0Rep
    have hx₁keep : ∀ j : Fin (11 + rOrd), j ≠ 8 → x₁.regs j = x.regs j := fun j hj => by
      simp [x₁, Function.update_of_ne (by rwa [hg8] : j ≠ mGetNodeK rOrd)]
    obtain ⟨x₂, hx₂, hext₂, hsp₂, hcmp₂, hx₂keep⟩ :=
      callMGetOrd R.eqCode R.hpReg R.oneReg R.lhsReg R.rhsReg R.resReg
        (mGetNodeK rOrd) (mGetKeyReg rOrd) k₀ key (eqE.eval OI (.cons k₀ (.cons key .nil))) x₁
        R.inputs_nodup (by fin_get) (by fin_get)
        (by rw [hx₁keep 0 (by fin_get)]; exact hpos) ((hx₁keep 5 (by fin_get)).trans hone)
        hk0Fits hkFits (by rw [hx₁keep 0 (by fin_get)]; exact hSpace.of_le (by omega))
        (by rw [hg8]; exact hx₁k0)
        (by rw [hx₁keep 0 (by fin_get), hg3, hx₁keep 3 (by fin_get)]; exact hkeyRep)
        (fun z zp z1 ha hb har hbr hs => R.eq_exec z k₀ key W zp z1 ha hb (by omega) har hbr hs)
    have hext₂' : PrefixFrame (x.regs 0) (x.regs 0) (x₂.regs 0) x.mem x₂.mem := by
      simpa only [hx₁keep 0 (by fin_get), show x₁.mem = x.mem from rfl] using hext₂
    have hx₂keep' : ∀ j : Fin (11 + rOrd), j.val < 11 → j ≠ 0 → j ≠ 8 → j ≠ 10 →
        x₂.regs j = x.regs j := fun j hj j0 j8 j10 =>
      (hx₂keep j hj j0 j10).trans (hx₁keep j j8)
    refine ⟨x₂, (Exec.load.within.seq hx₂).mono (by omega), hext₂',
      by simpa only [hx₁keep 0 (by fin_get)] using hsp₂, hcmp₂,
      ValRep.frame_eq hext₂ (hx₂keep 8 (by fin_get) (by fin_get) (by fin_get)) hx₁k0,
      MapAVL.Rep.frame_eq hext₂' (hx₂keep' 7 (by fin_get) (by fin_get) (by fin_get)
        (by fin_get)) (.node (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) hcell hk0Rep (by assumption) (by assumption)
          (by assumption)),
      hx₂keep'⟩

private theorem mGetLoop_step {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ} {l r : MapAVL (k.denote S) (v.denote S)}
    (key : k.denote S) (x : Data (11 + rOrd))
    (hpos : 1 ≤ x.regs 0) (hzero : x.regs 4 = 0) (hone : x.regs 5 = 1)
    (hW : W + max eqE.cost ltE.cost ≤ w) (hkFits : k.Fits S W key) (hk0Fits : k.Fits S W k₀)
    (hSpace : Fits w (x.regs 0 + R.eqSpace + R.ltSpace + 1))
    (hkeyRep : ValRep BRep (x.regs 0) x.mem k key (x.regs 3))
    (hcur : MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) (.node (k₀, v₀) h l r) (x.regs 7)) :
    (eqE.eval OI (.cons k₀ (.cons key .nil)) = true →
      ∃ y, ExecWithin w (mGetLoopBody R) x y (R.eqTime + 18) ∧
        PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + R.eqSpace + 1 ∧
        ValRep BRep (y.regs 0) y.mem (.opt v) (some v₀) (y.regs 1) ∧ y.regs 7 = 0 ∧
        ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 → y.regs j = x.regs j) ∧
    (eqE.eval OI (.cons k₀ (.cons key .nil)) = false →
      ∃ y, ExecWithin w (mGetLoopBody R) x y (R.eqTime + R.ltTime + 20) ∧
        PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
        y.regs 0 ≤ x.regs 0 + R.eqSpace + R.ltSpace ∧ y.regs 1 = x.regs 1 ∧
        MapAVL.Rep w (y.regs 0) y.mem (ValRep BRep (y.regs 0) y.mem k)
          (ValRep BRep (y.regs 0) y.mem v)
          (if ltE.eval OI (.cons key (.cons k₀ .nil)) then l else r) (y.regs 7) ∧
        ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 → y.regs j = x.regs j) := by
  have hg5 : mGetOneReg rOrd = 5 := by fin_get
  have hg10 : mGetCmp rOrd = 10 := by fin_get
  obtain ⟨x₂, hx₂, hext₂', hsp2', hcmp₂, hx₂k0, hcur₂, hx₂keep'⟩ :=
    mGetLoop_step_eqCheck R key x hpos hone hW hkFits hk0Fits hSpace hkeyRep hcur
  have h0_2 : 1 ≤ x₂.regs 0 := hext₂'.le.trans' hpos
  have h4_2 : x₂.regs 4 = 0 :=
    (hx₂keep' 4 (by fin_get) (by fin_get) (by fin_get) (by fin_get)).trans hzero
  have h5_2 : x₂.regs 5 = 1 :=
    (hx₂keep' 5 (by fin_get) (by fin_get) (by fin_get) (by fin_get)).trans hone
  have hkeep₂ : ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 →
      x₂.regs j = x.regs j := fun j hj => by
    rcases hj with rfl | rfl | rfl | rfl <;>
      exact hx₂keep' _ (by fin_get) (by fin_get) (by fin_get) (by fin_get)
  let branchCode := match mGetLoopBody R with
    | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ b))))))) => b
    | _ => .skip
  have hseq : ∀ {y t₂ T}, ExecWithin w branchCode x₂ y t₂ → R.eqTime + 7 + t₂ ≤ T →
      ExecWithin w (mGetLoopBody R) x y T := by
    intro y t₂ T hy ht
    have hx₂' := hx₂
    simp only [branchCode, mGetLoopBody, mGetCode, ← ExecWithin.seq_assoc] at hx₂' hy ⊢
    exact (hx₂'.seq hy).mono (by omega)
  constructor
  · intro heq
    have hcmpC : Cond.Holds (.eq (mGetCmp rOrd) (mGetOneReg rOrd)) x₂ := by
      simp [Cond.Holds, hg10, hg5, hcmp₂, heq, h5_2]
    obtain ⟨y, hy, hy0, hext, hopt, hy7, hykeep⟩ :=
      mGetLoop_step_eq x₂ h0_2 h4_2 h5_2 (hSpace.of_le (by omega)) hcur₂
    have hbr : ExecWithin w branchCode x₂ y 11 := by
      dsimp only [branchCode, mGetLoopBody, mGetCode]
      exact (ExecWithin.branch_pos hcmpC hy.within).mono (by omega)
    exact ⟨y, hseq hbr (by omega), by simpa only [hy0] using hext₂'.trans_frontier hext,
      by omega, hopt, hy7, fun j hj => (hykeep j hj).trans (hkeep₂ j hj)⟩
  · intro heqf
    have hcmpC : ¬Cond.Holds (.eq (mGetCmp rOrd) (mGetOneReg rOrd)) x₂ := by
      simp [Cond.Holds, hg10, hg5, hcmp₂, heqf, h5_2]
    obtain ⟨y, hy, hext, hsp, hy1, hchild, hykeep⟩ := mGetLoop_step_ne R key x₂ h0_2 h5_2
      hW hkFits hk0Fits (hSpace.of_le (by omega))
      (ValRep.frame_eq hext₂' (hkeep₂ 3 (Or.inr (Or.inl rfl))) hkeyRep) hx₂k0 hcur₂
    have hbr : ExecWithin w branchCode x₂ y (R.ltTime + 13) := by
      dsimp only [branchCode, mGetLoopBody, mGetCode]
      exact (ExecWithin.branch_neg hcmpC hy).mono (by omega)
    exact ⟨y, hseq hbr (by omega), hext₂'.trans_frontier hext, by omega,
      hy1.trans (hx₂keep' 1 (by fin_get) (by fin_get) (by fin_get) (by fin_get)), hchild,
      fun j hj => (hykeep j hj).trans (hkeep₂ j hj)⟩

private def MGetLoopInv {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (key : k.denote S) (cur : MapAVL (k.denote S) (v.denote S)) : Prop :=
  ∀ (x : Data (11 + rOrd)),
    1 ≤ x.regs 0 → x.regs 1 = 0 → x.regs 4 = 0 → x.regs 5 = 1 →
    W + max eqE.cost ltE.cost ≤ w → k.Fits S W key →
    (∀ p ∈ MapAVL.toList cur, k.Fits S W p.1) → cur.HeightConsistent →
    Fits w (x.regs 0 + cur.cachedHeight * (R.eqSpace + R.ltSpace) + 1) →
    ValRep BRep (x.regs 0) x.mem k key (x.regs 3) →
    MapAVL.Rep w (x.regs 0) x.mem (ValRep BRep (x.regs 0) x.mem k)
      (ValRep BRep (x.regs 0) x.mem v) cur (x.regs 7) →
    ∃ y, ExecWithin w (.loop (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) (mGetLoopBody R)) x y
        (cur.cachedHeight * (R.eqTime + R.ltTime + 22) + 2) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y.regs 0) x.mem y.mem ∧
      y.regs 0 ≤ x.regs 0 + cur.cachedHeight * (R.eqSpace + R.ltSpace) + 1 ∧
      ValRep BRep (y.regs 0) y.mem (.opt v) (MapAVL.get OI eqE ltE key cur) (y.regs 1)

private theorem mGetLoop_descend {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (key : k.denote S) {k₀ : k.denote S} {v₀ : v.denote S} {h : ℕ}
    {l r ch : MapAVL (k.denote S) (v.denote S)} {x y₁ : Data (11 + rOrd)}
    (hcond : Cond.Holds (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) x)
    (hy₁ : ExecWithin w (mGetLoopBody R) x y₁ (R.eqTime + R.ltTime + 20))
    (hext₁ : PrefixFrame (x.regs 0) (x.regs 0) (y₁.regs 0) x.mem y₁.mem)
    (hsp₁ : y₁.regs 0 ≤ x.regs 0 + R.eqSpace + R.ltSpace)
    (hpos : 1 ≤ x.regs 0) (hres : x.regs 1 = 0) (hzero : x.regs 4 = 0) (hone : x.regs 5 = 1)
    (hy1 : y₁.regs 1 = x.regs 1)
    (hykeep : ∀ j : Fin (11 + rOrd), j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 → y₁.regs j = x.regs j)
    (hW : W + max eqE.cost ltE.cost ≤ w) (hkFits : k.Fits S W key)
    (hSpace : Fits w (x.regs 0 +
      (max l.cachedHeight r.cachedHeight * (R.eqSpace + R.ltSpace) + (R.eqSpace + R.ltSpace)) + 1))
    (hkRep₁ : ValRep BRep (y₁.regs 0) y₁.mem k key (y₁.regs 3))
    (ih : MGetLoopInv (W := W) R key ch) (hm : ch.cachedHeight ≤ max l.cachedHeight r.cachedHeight)
    (hc : ch.HeightConsistent) (hchKeys : ∀ p ∈ MapAVL.toList ch, k.Fits S W p.1)
    (hchRep : MapAVL.Rep w (y₁.regs 0) y₁.mem (ValRep BRep (y₁.regs 0) y₁.mem k)
      (ValRep BRep (y₁.regs 0) y₁.mem v) ch (y₁.regs 7))
    (hgetEq : MapAVL.get OI eqE ltE key (.node (k₀, v₀) h l r) = MapAVL.get OI eqE ltE key ch) :
    ∃ y₂, ExecWithin w (.loop (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) (mGetLoopBody R)) x y₂
        (max l.cachedHeight r.cachedHeight * (R.eqTime + R.ltTime + 22) +
          (R.eqTime + R.ltTime + 22) + 2) ∧
      PrefixFrame (x.regs 0) (x.regs 0) (y₂.regs 0) x.mem y₂.mem ∧
      y₂.regs 0 ≤ x.regs 0 +
        (max l.cachedHeight r.cachedHeight * (R.eqSpace + R.ltSpace) + (R.eqSpace + R.ltSpace)) +
        1 ∧
      ValRep BRep (y₂.regs 0) y₂.mem (.opt v)
        (MapAVL.get OI eqE ltE key (.node (k₀, v₀) h l r)) (y₂.regs 1) := by
  have htm := Nat.mul_le_mul_right (R.eqTime + R.ltTime + 22) hm
  have hsm := Nat.mul_le_mul_right (R.eqSpace + R.ltSpace) hm
  obtain ⟨y₂, hy₂, hext₂, hsp₂, hopt⟩ := ih y₁ (hext₁.le.trans' hpos) (hy1.trans hres)
    ((hykeep 4 (Or.inr (Or.inr (Or.inl rfl)))).trans hzero)
    ((hykeep 5 (Or.inr (Or.inr (Or.inr rfl)))).trans hone) hW hkFits hchKeys hc
    (hSpace.of_le (by omega)) hkRep₁ hchRep
  have hy₂' : ExecWithin w (.loop (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) (mGetLoopBody R))
      y₁ y₂ (max l.cachedHeight r.cachedHeight * (R.eqTime + R.ltTime + 22) + 2) :=
    hy₂.mono (by omega)
  exact ⟨y₂, (ExecWithin.loop_iter hcond hy₁ hy₂').mono (by omega),
    hext₁.trans_frontier hext₂, by omega, hgetEq ▸ hopt⟩

private theorem mGetLoop_execWithin {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (key : k.denote S) (cur : MapAVL (k.denote S) (v.denote S)) :
    MGetLoopInv (W := W) R key cur := by
  have ⟨hg4, hg7⟩ : mGetZeroReg rOrd = 4 ∧ mGetCurPtr rOrd = 7 := ⟨by fin_get, by fin_get⟩
  induction cur with
  | nil =>
    intro x _ hres hzero _ _ _ _ _ _ _ hcur
    have hx7 : x.regs 7 = 0 := by cases h7 : x.regs 7 <;> [rfl; (rw [h7] at hcur; cases hcur)]
    exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.Holds, hg4, hg7, hzero, hx7])).mono
      (by omega), PrefixFrame.refl le_rfl, by omega, hres⟩
  | node kv h l r ihl ihr =>
    rcases kv with ⟨k₀, v₀⟩
    intro x hpos hres hzero hone hW hkFits hkeys ⟨hh, hcl, hcr⟩ hSpace hkeyRep hcur
    simp only [AVLTree.cachedHeight_node, hh, Nat.add_comm 1, Nat.succ_mul] at hSpace ⊢
    have h1 : 1 ≤ x.regs 7 := by
      generalize hp7 : x.regs 7 = ptr at hcur; cases hcur with | node h1 => exact hp7 ▸ h1
    have hcond : Cond.Holds (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) x := by
      simp only [Cond.Holds, hg4, hg7, hzero]; omega
    obtain ⟨hStepEq, hStepNe⟩ := mGetLoop_step R key x hpos hzero hone hW hkFits
      (hkeys (k₀, v₀) (by simp)) (hSpace.of_le (by omega)) hkeyRep hcur
    by_cases heq : eqE.eval OI (.cons k₀ (.cons key .nil)) = true
    · obtain ⟨y, hy, hext, hsp, hopt, hy7, hykeep⟩ := hStepEq heq
      have hdone : ¬Cond.Holds (.lt (mGetZeroReg rOrd) (mGetCurPtr rOrd)) y := by
        simp [Cond.Holds, hg4, hg7, (hykeep 4 (Or.inr (Or.inr (Or.inl rfl)))).trans hzero, hy7]
      exact ⟨y, (ExecWithin.loop_once hcond hy hdone).mono (by omega), hext, by omega,
        by simpa [MapAVL.get, heq] using hopt⟩
    · have heqf : eqE.eval OI (.cons k₀ (.cons key .nil)) = false := Bool.eq_false_iff.2 heq
      obtain ⟨y₁, hy₁, hext₁, hsp₁, hy1, hchild, hykeep⟩ := hStepNe heqf
      have hkRep₁ := ValRep.frame_eq hext₁ (hykeep 3 (Or.inr (Or.inl rfl))) hkeyRep
      cases hlt : ltE.eval OI (.cons key (.cons k₀ .nil)) <;>
        simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hchild
      · exact mGetLoop_descend R key hcond hy₁ hext₁ hsp₁ hpos hres hzero hone hy1 hykeep hW hkFits
          hSpace hkRep₁ ihr (le_max_right _ _) hcr (fun p hp => hkeys p (by simp [hp])) hchild
          (by simp [MapAVL.get, heqf, hlt])
      · exact mGetLoop_descend R key hcond hy₁ hext₁ hsp₁ hpos hres hzero hone hy1 hykeep hW hkFits
          hSpace hkRep₁ ihl (le_max_left _ _) hcl (fun p hp => hkeys p (by simp [hp])) hchild
          (by simp [MapAVL.get, heqf, hlt])

/-- Execute `mGetCode R` within `mGetTimeBudget cap R.eqTime R.ltTime` instructions and
`mGetSpaceBudget cap R.eqSpace R.ltSpace` arena words, returning `ValRep (.opt v)` for
`mapLookup OI eqE (MapAVL.toList t) key`. -/
theorem mGet_execWithin {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {w rOrd cap W : ℕ} {BRep : BaseRepr S w} {k v : Ty B}
    {eqE ltE : Expr O [k, k] .bool} (R : OrdRealization OI BRep eqE ltE rOrd)
    (hord : LawfulMapOrd OI eqE ltE) (key : k.denote S)
    {t : MapAVL (k.denote S) (v.denote S)} (ht : MapAVL.Valid OI ltE t) (hcap : t.numNodes ≤ cap)
    (x : Data (11 + rOrd))
    (hpos : 1 ≤ x.regs (mGetHpReg rOrd)) (hzero : x.regs (mGetZeroReg rOrd) = 0)
    (hone : x.regs (mGetOneReg rOrd) = 1) (hW : W + max eqE.cost ltE.cost ≤ w)
    (hkFits : k.Fits S W key) (hkeys : ∀ p ∈ MapAVL.toList t, k.Fits S W p.1)
    (hSpace : Fits w (x.regs (mGetHpReg rOrd) + mGetSpaceBudget cap R.eqSpace R.ltSpace))
    (hkeyRep : ValRep BRep (x.regs (mGetHpReg rOrd)) x.mem k key (x.regs (mGetKeyReg rOrd)))
    (htRep : MapAVL.Rep w (x.regs (mGetHpReg rOrd)) x.mem
      (ValRep BRep (x.regs (mGetHpReg rOrd)) x.mem k)
      (ValRep BRep (x.regs (mGetHpReg rOrd)) x.mem v) t (x.regs (mGetRootReg rOrd))) :
    ∃ y, ExecWithin w (mGetCode R) x y (mGetTimeBudget cap R.eqTime R.ltTime) ∧
      PrefixFrame (x.regs (mGetHpReg rOrd)) (x.regs (mGetHpReg rOrd)) (y.regs (mGetHpReg rOrd))
        x.mem y.mem ∧
      y.regs (mGetHpReg rOrd) ≤ x.regs (mGetHpReg rOrd) + mGetSpaceBudget cap R.eqSpace R.ltSpace ∧
      ValRep BRep (y.regs (mGetHpReg rOrd)) y.mem (.opt v)
        (mapLookup OI eqE (MapAVL.toList t) key) (y.regs (mGetResReg rOrd)) := by
  have hg0 : mGetHpReg rOrd = 0 := by fin_get
  have hg1 : mGetResReg rOrd = 1 := by fin_get
  have hg2 : mGetRootReg rOrd = 2 := by fin_get
  have hg3 : mGetKeyReg rOrd = 3 := by fin_get
  have hg4 : mGetZeroReg rOrd = 4 := by fin_get
  have hg5 : mGetOneReg rOrd = 5 := by fin_get
  have hg7 : mGetCurPtr rOrd = 7 := by fin_get
  rw [hg0] at hpos hSpace hkeyRep htRep
  rw [hg4] at hzero
  rw [hg5] at hone
  rw [hg3] at hkeyRep
  rw [hg2] at htRep
  have hhBd : t.cachedHeight ≤ 2 * RAM.bitLength cap :=
    MapAVL.height_le_two_mul_bitLength ht.2.1 ht.2.2 hcap
  set x₁ := x.set (mGetResReg rOrd) (x.regs (mGetZeroReg rOrd))
  set x₂ := x₁.set (mGetCurPtr rOrd) (x₁.regs (mGetRootReg rOrd))
  have hpre : Exec w (Code.seq (B := .standard) (.op (.copy (mGetResReg rOrd) (mGetZeroReg rOrd)))
      (.op (.copy (mGetCurPtr rOrd) (mGetRootReg rOrd)))) x x₂ 2 := Exec.copy.seq Exec.copy
  have hx₂m : x₂.mem = x.mem := rfl
  have hx₂0 : x₂.regs 0 = x.regs 0 := by
    simp [x₂, x₁, Function.update_of_ne (by fin_get : (0 : Fin (11 + rOrd)) ≠ mGetCurPtr rOrd),
      Function.update_of_ne (by fin_get : (0 : Fin (11 + rOrd)) ≠ mGetResReg rOrd)]
  have hx₂1 : x₂.regs 1 = 0 := by
    simp [x₂, x₁, Function.update_of_ne (by fin_get : (1 : Fin (11 + rOrd)) ≠ mGetCurPtr rOrd),
      hg1, hg4, hzero]
  have hx₂3 : x₂.regs 3 = x.regs 3 := by
    simp [x₂, x₁, Function.update_of_ne (by fin_get : (3 : Fin (11 + rOrd)) ≠ mGetCurPtr rOrd),
      Function.update_of_ne (by fin_get : (3 : Fin (11 + rOrd)) ≠ mGetResReg rOrd)]
  have hx₂4 : x₂.regs 4 = 0 := by
    simp [x₂, x₁, Function.update_of_ne (by fin_get : (4 : Fin (11 + rOrd)) ≠ mGetCurPtr rOrd),
      Function.update_of_ne (by fin_get : (4 : Fin (11 + rOrd)) ≠ mGetResReg rOrd), hzero]
  have hx₂5 : x₂.regs 5 = 1 := by
    simp [x₂, x₁, Function.update_of_ne (by fin_get : (5 : Fin (11 + rOrd)) ≠ mGetCurPtr rOrd),
      Function.update_of_ne (by fin_get : (5 : Fin (11 + rOrd)) ≠ mGetResReg rOrd), hone]
  have hx₂7 : x₂.regs 7 = x.regs 2 := by
    simp [x₂, x₁, hg7, hg2,
      Function.update_of_ne (by fin_get : (2 : Fin (11 + rOrd)) ≠ mGetResReg rOrd)]
  have hSp' : Fits w (x₂.regs 0 + t.cachedHeight * (R.eqSpace + R.ltSpace) + 1) :=
    hSpace.of_le (by rw [hx₂0]; simp only [mGetSpaceBudget]; nlinarith)
  obtain ⟨y, hy, hext, hsp, hopt⟩ := mGetLoop_execWithin R key t x₂ (hx₂0 ▸ hpos) hx₂1 hx₂4 hx₂5
    hW hkFits hkeys ht.2.1 hSp' (by simpa [hx₂0, hx₂3, hx₂m] using hkeyRep)
    (by simpa [hx₂0, hx₂7, hx₂m] using htRep)
  rw [hg0, hg1]
  refine ⟨y, by simpa only [mGetCode_eq, ExecWithin.seq_assoc] using
      (hpre.within.seq hy).mono (by simp only [mGetTimeBudget]; nlinarith),
    by simpa only [hx₂0, hx₂m] using hext, ?_, ?_⟩
  · simp only [mGetSpaceBudget]; rw [hx₂0] at hsp; nlinarith
  · rw [← MapAVL.Ordered.get_eq_mapLookup hord key ht.1]; exact hopt

end MapGet

end Cslib.Computability.CostedIR
