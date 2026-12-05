/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Realize

/-!
# Certified Word-RAM list subroutines for `CostedIR` compilation

Provides deterministic, width-blind Word-RAM list routines over the 3-word `ListRep` layout of
`CslibFrontier/Computability/CostedIR/WordRAM/Repr.lean`:

* `popConsCode`: pops the head of a nonempty `ListRep` in `src` and conses it onto `acc` (`≤ 18`
  instructions, `3` arena words).
* `revTakeIntoCode`: pops up to `rem` elements from `src` and conses them onto `acc` (reversing
  the taken prefix onto `acc`) while decrementing `rem` to `rem - xs.length`, in
  `≤ 23 * min xs.length k + 6` instructions and `3 * min xs.length k` arena words. Used by
  `take`, `appendL`, and `foldrB` compilation.
* `revCode`: reverses a `ListRep` in `src` into `acc` in `≤ 20 * xs.length + 3` instructions and
  `3 * xs.length` arena words.
* `loadInputListCode`: builds the `ListRep` of `xs : List ℕ` directly from `Data.init xs` in a
  single backward pass (`≤ 19 * xs.length + 7` instructions and `3 * xs.length` arena words above
  the input segment `0 .. xs.length`).

## Main definitions

- `popConsCode`: pop head of `src` and cons onto `acc`.
- `revTakeIntoCode`: bounded reverse-take onto an accumulator list.
- `revCode`: linear-time list reversal.
- `loadInputListInit`, `loadInputListCode`: linear-time `Data.init xs` loader into `ListRep`.

## Main results

- `popConsCode_preserves`, `popConsCode_not_readsWidth`, `popConsCode_isRandFree`: frame,
  width-blindness, and determinism of `popConsCode`.
- `revTakeIntoCode_preserves`, `revTakeIntoCode_not_readsWidth`, `revTakeIntoCode_isRandFree`,
  `revTakeIntoCode_execWithin`: frame, width-blindness, determinism, and execution certificate for
  `revTakeIntoCode`.
- `revCode_preserves`, `revCode_not_readsWidth`, `revCode_isRandFree`, `revCode_execWithin`:
  frame, width-blindness, determinism, and execution certificate for `revCode`.
- `loadInputListCode_not_readsWidth`, `loadInputListCode_isRandFree`,
  `loadInputListCode_execWithin`: width-blindness, determinism, and execution certificate for
  `loadInputListCode`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM

section ListRoutines

variable {r : ℕ}

/-- Pop the head of a nonempty `ListRep` in `src`, advance `src` to its tail, and cons the popped
element onto `acc` (`≤ 18` instructions, `3` arena words). -/
@[expose] def popConsCode (hp src acc hd len cur zero one : Fin r) : Code .standard r :=
  ram[ hd ← *src; ⟪readAt cur src src one⟫; ⟪allocCons hp acc len cur zero one hd acc⟫ ]

/-- `popConsCode` preserves every register outside `{hp, src, acc, hd, len, cur}`. -/
theorem popConsCode_preserves (hp src acc hd len cur zero one : Fin r) {j : Fin r}
    (h1 : j ≠ hp) (h2 : j ≠ src) (h3 : j ≠ acc) (h4 : j ≠ hd) (h5 : j ≠ len) (h6 : j ≠ cur) :
    (popConsCode hp src acc hd len cur zero one).Preserves j :=
  ⟨by simp [Code.Preserves, Op.dest, h4.symm],
   ⟨by simp [Code.Preserves, Op.dest, Op.bin, h6.symm], by simp [Code.Preserves, Op.dest, h2.symm]⟩,
   allocCons_preserves hp acc len cur zero one hd acc h1 h3 h5 h6⟩

/-- `popConsCode` never reads the physical word width `w`. -/
theorem popConsCode_not_readsWidth (hp src acc hd len cur zero one : Fin r) :
    ¬(popConsCode hp src acc hd len cur zero one).ReadsWidth := by
  simp [popConsCode, readAt, Code.ReadsWidth, Op.ReadsWidth, Op.bin, allocCons_not_readsWidth]

/-- `popConsCode` is deterministic (`rand`-free). -/
theorem popConsCode_isRandFree (hp src acc hd len cur zero one : Fin r) :
    (popConsCode hp src acc hd len cur zero one).IsRandFree :=
  ⟨trivial, ⟨trivial, trivial⟩, allocCons_isRandFree hp acc len cur zero one hd acc⟩

private theorem popCons_step {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    {t : Ty B} {P : ℕ → (ℕ → ℕ) → t.denote S → ℕ → Prop}
    (hPframe : ∀ {hp hp' mem mem' x p}, PrefixFrame hp hp hp' mem mem' →
      ValRep BRep hp mem t x p → P hp mem x p → P hp' mem' x p)
    {a : t.denote S} {xs' ys' : List (t.denote S)}
    (hp src acc hd len cur zero one : Fin r)
    (hdist : List.Nodup [hp, src, acc, hd, len, cur, zero, one])
    (x : Data r) (hpos : 1 ≤ x.regs hp) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hsrc : ValRep BRep (x.regs hp) x.mem (.list t) (a :: xs') (x.regs src))
    (hacc : ValRep BRep (x.regs hp) x.mem (.list t) ys' (x.regs acc))
    (hsrcP : ListMapValid x.mem (P (x.regs hp) x.mem) (a :: xs') (x.regs src))
    (haccP : ListMapValid x.mem (P (x.regs hp) x.mem) ys' (x.regs acc))
    (hfitHp : Fits w (x.regs hp + 3)) (hfitLen : Fits w (ys'.length + 1)) :
    ∃ y, ExecWithin w (popConsCode hp src acc hd len cur zero one) x y 18 ∧
      y.regs hp = x.regs hp + 3 ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.list t) xs' (y.regs src) ∧
      ValRep BRep (y.regs hp) y.mem (.list t) (a :: ys') (y.regs acc) ∧
      ListMapValid y.mem (P (y.regs hp) y.mem) xs' (y.regs src) ∧
      ListMapValid y.mem (P (y.regs hp) y.mem) (a :: ys') (y.regs acc) ∧
      ∀ j, j ≠ hp → j ≠ src → j ≠ acc → j ≠ hd → j ≠ len → j ≠ cur → y.regs j = x.regs j := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hhp_src, hhp_acc, hhp_hd, hhp_len, hhp_cur, hhp_z, hhp_o⟩,
    ⟨hsrc_acc, hsrc_hd, hsrc_len, hsrc_cur, hsrc_z, hsrc_o⟩,
    ⟨hacc_hd, hacc_len, hacc_cur, hacc_z, hacc_o⟩,
    ⟨hhd_len, hhd_cur, hhd_z, hhd_o⟩, ⟨hlen_cur, hlen_z, hlen_o⟩,
    ⟨hcur_z, hcur_o⟩, -, -⟩ := hdist
  obtain ⟨he1, hhdRep⟩ := ValRep.load_head (BRep := BRep) hd src x hsrc
  have htlInfo : x.regs src + 1 ≤ x.regs hp ∧
      ValRep BRep (x.regs hp) x.mem (.list t) xs' (x.mem (x.regs src + 1)) :=
    match hsrc with
    | .cons (tlPtr := tlPtr) _ hb _ _ hcell _ htl => by
      have h1 : x.mem (x.regs src + 1) = tlPtr := by
        simpa [Block.Realizes, Block.read] using hcell 1
      exact ⟨by omega, h1 ▸ htl⟩
  set x₁ := x.set hd (x.mem (x.regs src))
  have hx₁hp : x₁.regs hp = x.regs hp := by simp [x₁, Function.update_of_ne hhp_hd]
  have hx₁src : x₁.regs src = x.regs src := by simp [x₁, Function.update_of_ne hsrc_hd]
  have hx₁one : x₁.regs one = 1 := by simp [x₁, Function.update_of_ne hhd_o.symm, hone]
  obtain ⟨x₂, he2, hx₂mem, hx₂src, hx₂regs⟩ := ValMapValid.load_offset1 src src cur one x₁ hx₁one
    (hfitHp.of_le (by rw [hx₁src]; omega))
  have hx₂src' : x₂.regs src = x.mem (x.regs src + 1) := by simpa [x₁, hx₁src] using hx₂src
  have hx₂hp : x₂.regs hp = x.regs hp := by rw [hx₂regs hp hhp_src hhp_cur, hx₁hp]
  have hx₂z : x₂.regs zero = 0 := by
    rw [hx₂regs zero hsrc_z.symm hcur_z.symm]; simp [x₁, Function.update_of_ne hhd_z.symm, hzero]
  have hx₂o : x₂.regs one = 1 := by rw [hx₂regs one hsrc_o.symm hcur_o.symm, hx₁one]
  have hx₂hd : x₂.regs hd = x.mem (x.regs src) := by
    rw [hx₂regs hd hsrc_hd.symm hhd_cur]; simp [x₁]
  have hx₂acc : x₂.regs acc = x.regs acc := by
    rw [hx₂regs acc hsrc_acc.symm hacc_cur]; simp [x₁, Function.update_of_ne hacc_hd]
  have hx₂mem' : x₂.mem = x.mem := hx₂mem
  obtain ⟨x₃, he3, hx₃hp, hext, haccRep, hx₃m0, hx₃m1, hx₃regs⟩ :=
    ValMapValid.allocCons (BRep := BRep) hp acc len cur zero one hd acc x₂ (by omega) hcur_o.symm
      hlen_o.symm hhp_cur hhp_len hacc_cur hacc_o hhp_acc.symm hhd_cur hhd_len hacc_cur hacc_len
      hlen_cur hx₂z hx₂o (hx₂hp ▸ hfitHp) hfitLen (by simpa [hx₂hp, hx₂mem', hx₂hd] using hhdRep)
      (by simpa [hx₂hp, hx₂mem', hx₂acc] using hacc)
  have hframe : ∀ j, j ≠ hp → j ≠ src → j ≠ acc → j ≠ hd → j ≠ len → j ≠ cur →
      x₃.regs j = x.regs j := fun j h1 h2 h3 h4 h5 h6 => by
    rw [hx₃regs j h1 h3 h5 h6, hx₂regs j h2 h6]; simp [x₁, Function.update_of_ne h4]
  have hext' : PrefixFrame (x.regs hp) (x.regs hp) (x₃.regs hp) x.mem x₃.mem := by
    simpa [hx₂hp, hx₂mem'] using hext
  have hx₃src : x₃.regs src = x.mem (x.regs src + 1) :=
    (hx₃regs src hhp_src.symm hsrc_acc hsrc_len hsrc_cur).trans hx₂src'
  refine ⟨x₃, he1.within.seq (he2.within.seq he3), hx₃hp.trans (by rw [hx₂hp]),
    (hframe zero hhp_z.symm hsrc_z.symm hacc_z.symm hhd_z.symm hlen_z.symm
      hcur_z.symm).trans hzero,
    (hframe one hhp_o.symm hsrc_o.symm hacc_o.symm hhd_o.symm hlen_o.symm
      hcur_o.symm).trans hone,
    hext', hx₃src ▸ ValRep.frame hext' htlInfo.2, haccRep, ?_, ?_, hframe⟩
  · rw [hx₃src]
    exact ListMapValid.frame hext' (fun _ _ hr hp' => hPframe hext' hr hp') htlInfo.2 hsrcP.2
  · refine ⟨by rw [hx₃m0, hx₂hd]; exact hPframe hext' hhdRep hsrcP.1, ?_⟩
    rw [hx₃m1, hx₂acc]
    exact ListMapValid.frame hext' (fun _ _ hr hp' => hPframe hext' hr hp') hacc haccP

/-! ## 1. Bounded Reverse-Take (`revTakeIntoCode`) -/

/-- Pop up to `rem` elements from `ListRep` pointer `src` and prepend them onto `acc`, leaving
`rem - src.length` in `rem` and `src = 0` upon exit. -/
@[expose] def revTakeIntoCode (hp src rem acc hd len cur zero one : Fin r) : Code .standard r :=
  ram[
    while zero < src do [
      if rem = zero then [ src ← #0 ]
      else [
        ⟪popConsCode hp src acc hd len cur zero one⟫;
        rem ← rem - one
      ]
    ]
  ]

/-- `revTakeIntoCode` preserves every register outside `{hp, src, rem, acc, hd, len, cur}`. -/
theorem revTakeIntoCode_preserves (hp src rem acc hd len cur zero one : Fin r) {j : Fin r}
    (h1 : j ≠ hp) (h2 : j ≠ src) (h3 : j ≠ rem) (h4 : j ≠ acc) (h5 : j ≠ hd) (h6 : j ≠ len)
    (h7 : j ≠ cur) : (revTakeIntoCode hp src rem acc hd len cur zero one).Preserves j :=
  ⟨by simp [Code.Preserves, Op.dest, h2.symm],
   popConsCode_preserves hp src acc hd len cur zero one h1 h2 h4 h5 h6 h7,
   by simp [Code.Preserves, Op.dest, Op.bin, h3.symm]⟩

/-- `revTakeIntoCode` never reads the physical word width `w`. -/
theorem revTakeIntoCode_not_readsWidth (hp src rem acc hd len cur zero one : Fin r) :
    ¬(revTakeIntoCode hp src rem acc hd len cur zero one).ReadsWidth := by
  simp [revTakeIntoCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, popConsCode_not_readsWidth]

/-- `revTakeIntoCode` is deterministic (`rand`-free). -/
theorem revTakeIntoCode_isRandFree (hp src rem acc hd len cur zero one : Fin r) :
    (revTakeIntoCode hp src rem acc hd len cur zero one).IsRandFree :=
  ⟨trivial, popConsCode_isRandFree hp src acc hd len cur zero one, trivial⟩

private theorem revTakeInto_step {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    {t : Ty B} {P : ℕ → (ℕ → ℕ) → t.denote S → ℕ → Prop}
    (hPframe : ∀ {hp hp' mem mem' x p}, PrefixFrame hp hp hp' mem mem' →
      ValRep BRep hp mem t x p → P hp mem x p → P hp' mem' x p)
    {a : t.denote S} {xs' ys' : List (t.denote S)} {m : ℕ}
    (hp src rem acc hd len cur zero one : Fin r)
    (hdist : List.Nodup [hp, src, rem, acc, hd, len, cur, zero, one])
    (x : Data r) (hpos : 1 ≤ x.regs hp) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hrem : x.regs rem = m + 1) (hfitRem : Fits w m)
    (hsrc : ValRep BRep (x.regs hp) x.mem (.list t) (a :: xs') (x.regs src))
    (hacc : ValRep BRep (x.regs hp) x.mem (.list t) ys' (x.regs acc))
    (hsrcP : ListMapValid x.mem (P (x.regs hp) x.mem) (a :: xs') (x.regs src))
    (haccP : ListMapValid x.mem (P (x.regs hp) x.mem) ys' (x.regs acc))
    (hfitHp : Fits w (x.regs hp + 3)) (hfitLen : Fits w (ys'.length + 1)) :
    ∃ y, ExecWithin w
      (ram[ ⟪popConsCode hp src acc hd len cur zero one⟫; rem ← rem - one ]) x y 19 ∧
      y.regs hp = x.regs hp + 3 ∧ y.regs rem = m ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.list t) xs' (y.regs src) ∧
      ValRep BRep (y.regs hp) y.mem (.list t) (a :: ys') (y.regs acc) ∧
      ListMapValid y.mem (P (y.regs hp) y.mem) xs' (y.regs src) ∧
      ListMapValid y.mem (P (y.regs hp) y.mem) (a :: ys') (y.regs acc) := by
  have hnodup8 : List.Nodup [hp, src, acc, hd, len, cur, zero, one] :=
    hdist.sublist (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨_, hhp_rem, _⟩, ⟨hsrc_rem, _⟩,
    ⟨hrem_acc, hrem_hd, hrem_len, hrem_cur, hrem_z, hrem_o⟩, _⟩ := hdist
  obtain ⟨x₃, he, hx₃hp, hx₃z, hx₃o, hext, hsrc', hacc', hsrcP', haccP', hframe⟩ :=
    popCons_step (P := P) hPframe hp src acc hd len cur zero one hnodup8 x hpos hzero hone hsrc
      hacc hsrcP haccP hfitHp hfitLen
  have hx₃rem : x₃.regs rem = m + 1 :=
    (hframe rem hhp_rem.symm hsrc_rem.symm hrem_acc hrem_hd hrem_len hrem_cur).trans hrem
  have hsub : Fits w (BinOp.sub.eval (x₃.regs rem) (x₃.regs one)) := by
    simpa [BinOp.eval, hx₃rem, hx₃o] using hfitRem
  set x₄ := x₃.set rem (BinOp.sub.eval (x₃.regs rem) (x₃.regs one))
  have hx₄hp : x₄.regs hp = x.regs hp + 3 := by simp [x₄, Function.update_of_ne hhp_rem, hx₃hp]
  refine ⟨x₄, he.seq (Exec.bin (f := .sub) (d := rem) hsub).within,
    hx₄hp, by simp [x₄, BinOp.eval, hx₃rem, hx₃o],
    by simp [x₄, Function.update_of_ne hrem_z.symm, hx₃z],
    by simp [x₄, Function.update_of_ne hrem_o.symm, hx₃o],
    by simpa [x₄, Function.update_of_ne hhp_rem, hx₃hp] using hext,
    by simpa [x₄, Function.update_of_ne hhp_rem, hx₃hp, Function.update_of_ne hsrc_rem] using hsrc',
    by simpa [x₄, Function.update_of_ne hhp_rem, hx₃hp, Function.update_of_ne hrem_acc.symm]
      using hacc',
    by simpa [x₄, Function.update_of_ne hhp_rem, hx₃hp, Function.update_of_ne hsrc_rem]
      using hsrcP',
    by simpa [x₄, Function.update_of_ne hhp_rem, hx₃hp, Function.update_of_ne hrem_acc.symm]
      using haccP'⟩

/-- Execute `revTakeIntoCode` in `≤ 23 * min xs.length k + 6` instructions, reversing the first
`min xs.length k` elements of `xs` onto `ys`, leaving `k - xs.length` in `rem`, advancing `hp`
by `3 * min xs.length k` arena words, and preserving any prefix-frame-monotone element invariant
`P` along the list chains. -/
theorem revTakeIntoCode_execWithin {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    {t : Ty B} {P : ℕ → (ℕ → ℕ) → t.denote S → ℕ → Prop}
    (hPframe : ∀ {hp hp' mem mem' x p}, PrefixFrame hp hp hp' mem mem' →
      ValRep BRep hp mem t x p → P hp mem x p → P hp' mem' x p)
    {xs ys : List (t.denote S)} {k : ℕ}
    (hp src rem acc hd len cur zero one : Fin r)
    (hdist : List.Nodup [hp, src, rem, acc, hd, len, cur, zero, one])
    (x : Data r) (hpos : 1 ≤ x.regs hp) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hrem : x.regs rem = k) (hfitK : Fits w k)
    (hsrc : ValRep BRep (x.regs hp) x.mem (.list t) xs (x.regs src))
    (hacc : ValRep BRep (x.regs hp) x.mem (.list t) ys (x.regs acc))
    (hsrcP : ListMapValid x.mem (P (x.regs hp) x.mem) xs (x.regs src))
    (haccP : ListMapValid x.mem (P (x.regs hp) x.mem) ys (x.regs acc))
    (hfitHp : Fits w (x.regs hp + 3 * min xs.length k))
    (hfitLen : Fits w (ys.length + min xs.length k)) :
    ∃ y, ExecWithin w (revTakeIntoCode hp src rem acc hd len cur zero one) x y
        (23 * min xs.length k + 6) ∧
      y.regs hp = x.regs hp + 3 * min xs.length k ∧
      y.regs rem = k - xs.length ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.list t) ((xs.take k).reverse ++ ys) (y.regs acc) ∧
      ListMapValid y.mem (P (y.regs hp) y.mem) ((xs.take k).reverse ++ ys) (y.regs acc) := by
  have hdist' := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist'
  obtain ⟨⟨hhp_src, -⟩, ⟨hsrc_rem, hsrc_acc, -, -, -, hsrc_z, hsrc_o⟩, _⟩ := hdist'
  let targetHp := x.regs hp + 3 * min xs.length k
  let I : Data r → Prop := fun st =>
    ∃ (xs' ys' : List (t.denote S)),
      1 ≤ st.regs hp ∧ st.regs zero = 0 ∧ st.regs one = 1 ∧ st.regs rem ≤ k ∧
      PrefixFrame (x.regs hp) (x.regs hp) (st.regs hp) x.mem st.mem ∧
      st.regs hp + 3 * min xs'.length (st.regs rem) = targetHp ∧
      ys'.length + min xs'.length (st.regs rem) = ys.length + min xs.length k ∧
      st.regs rem - xs'.length = k - xs.length ∧
      (xs'.take (st.regs rem)).reverse ++ ys' = (xs.take k).reverse ++ ys ∧
      ValRep BRep (st.regs hp) st.mem (.list t) xs' (st.regs src) ∧
      ValRep BRep (st.regs hp) st.mem (.list t) ys' (st.regs acc) ∧
      ListMapValid st.mem (P (st.regs hp) st.mem) xs' (st.regs src) ∧
      ListMapValid st.mem (P (st.regs hp) st.mem) ys' (st.regs acc)
  let Φ : Data r → ℕ := fun st =>
    if st.regs src = 0 then 0 else 23 * ((targetHp - st.regs hp) / 3) + 4
  have hbody : ∀ st, I st → (Cond.lt zero src).Holds st →
      ∃ st' T, ExecWithin w (ram[
        if rem = zero then [ src ← #0 ]
        else [ ⟪popConsCode hp src acc hd len cur zero one⟫; rem ← rem - one ] ]) st st' T ∧
        I st' ∧ T + 2 + Φ st' ≤ Φ st := by
    intro st ⟨xs', ys', hpos', hz', ho', hremLe, hext', hhp', hlen', hrem', hrev',
      hsrc', hacc', hsrcP', haccP'⟩ hcond
    have hsrcNe : st.regs src ≠ 0 := by simp [Cond.Holds, hz'] at hcond; omega
    by_cases hr0 : st.regs rem = 0
    · refine ⟨st.set src 0, 2,
        ExecWithin.branch_pos (by simp [Cond.Holds, hr0, hz']) (ExecWithin.const (fits_zero w)),
        ⟨[], ys', by simp [Function.update_of_ne hhp_src, hpos'],
          by simp [Function.update_of_ne hsrc_z.symm, hz'],
          by simp [Function.update_of_ne hsrc_o.symm, ho'],
          by simp [Function.update_of_ne hsrc_rem.symm, hremLe],
          by simpa [Function.update_of_ne hhp_src] using hext',
          by simpa [Function.update_of_ne hhp_src, Function.update_of_ne hsrc_rem.symm, hr0]
              using hhp',
          by simpa [Function.update_of_ne hsrc_rem.symm, hr0] using hlen',
          by simpa [Function.update_of_ne hsrc_rem.symm, hr0] using hrem',
          by simpa [Function.update_of_ne hsrc_rem.symm, hr0] using hrev',
          by simp only [Data.set_regs, Data.set_mem, Function.update_self, ValRep]; exact .nil,
          by simpa [Function.update_of_ne hhp_src, Function.update_of_ne hsrc_acc.symm]
              using hacc',
          trivial,
          by simpa [Function.update_of_ne hhp_src, Function.update_of_ne hsrc_acc.symm]
              using haccP'⟩,
        by simp [Φ, hsrcNe]⟩
    · cases xs' with
      | nil =>
        generalize hpEq : st.regs src = p at hsrc' hsrcNe
        cases hsrc'; exact absurd rfl hsrcNe
      | cons a xs'' =>
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        have hstep1 : st.regs hp + 3 * (min xs''.length m + 1) = targetHp := by
          simp [hm] at hhp'; omega
        obtain ⟨y, hy, hyhp, hyrem, hyz, hyo, hext'', hsrc'', hacc'', hsrcP'', haccP''⟩ :=
          revTakeInto_step (BRep := BRep) (P := P) hPframe hp src rem acc hd len cur zero one
            hdist st hpos' hz' ho' hm (hfitK.of_le (by omega)) hsrc' hacc' hsrcP' haccP'
            (hfitHp.of_le (by simp [targetHp] at hstep1; omega))
            (hfitLen.of_le (by simp [hm] at hlen'; omega))
        refine ⟨y, 21, ExecWithin.branch_neg (by simp [Cond.Holds, hr0, hz']) hy,
          ⟨xs'', a :: ys', by omega, hyz, hyo, by omega, hext'.trans_frontier hext'',
            by rw [hyhp, hyrem]; omega,
            by rw [hyrem]; simp [hm] at hlen' ⊢; omega,
            by rw [hyrem]; simp [hm] at hrem' ⊢; omega,
            by rw [hyrem]; simpa [hm, List.take_succ_cons, List.reverse_cons, List.append_assoc]
              using hrev',
            hsrc'', hacc'', hsrcP'', haccP''⟩, ?_⟩
        have hq1 : (targetHp - st.regs hp) / 3 = min xs''.length m + 1 := by omega
        have hq2 : (targetHp - y.regs hp) / 3 = min xs''.length m := by omega
        simp only [Φ, hsrcNe, ↓reduceIte, hq1, hq2]
        split_ifs <;> omega
  have hI0 : I x := ⟨xs, ys, hpos, hzero, hone, by omega, PrefixFrame.refl le_rfl,
    by simp [targetHp, hrem], by simp [hrem], by simp [hrem], by simp [hrem], hsrc, hacc,
    hsrcP, haccP⟩
  obtain ⟨y, hy, ⟨xs', ys', -, hyz, hyo, -, hext, hhp, -, hrem', hrev, hsrc', hacc', -, haccP'⟩,
      hstop⟩ :=
    ExecWithin.loop_potential I Φ hbody hI0
  have hsrc0 : y.regs src = 0 := by simp [Cond.Holds, hyz] at hstop; omega
  have hxs0 : xs' = [] := by
    generalize hpEq : y.regs src = p at hsrc' hsrc0
    cases hsrc' with | nil => rfl | cons hpos' _ _ _ _ _ _ => omega
  subst hxs0
  have hphi : Φ x + 2 ≤ 23 * min xs.length k + 6 := by
    simp only [Φ, targetHp]; split_ifs <;> omega
  simp only [List.take_nil, List.reverse_nil, List.nil_append] at hrev
  exact ⟨y, hy.mono hphi, by simpa [targetHp] using hhp, by simpa using hrem', hyz, hyo, hext,
    hrev ▸ hacc', hrev ▸ haccP'⟩

/-! ## 2. Linear-Time List Reversal (`revCode`) -/

/-- Reverse a `ListRep` pointer `src` into `acc` (starting from `acc ← 0`), leaving `src = 0`. -/
@[expose] def revCode (hp src acc hd len cur zero one : Fin r) : Code .standard r :=
  ram[
    acc ← #0;
    while zero < src do [
      ⟪popConsCode hp src acc hd len cur zero one⟫
    ]
  ]

/-- `revCode` preserves every register outside `{hp, src, acc, hd, len, cur}`. -/
theorem revCode_preserves (hp src acc hd len cur zero one : Fin r) {j : Fin r}
    (h1 : j ≠ hp) (h2 : j ≠ src) (h3 : j ≠ acc) (h4 : j ≠ hd) (h5 : j ≠ len) (h6 : j ≠ cur) :
    (revCode hp src acc hd len cur zero one).Preserves j :=
  ⟨by simp [Code.Preserves, Op.dest, h3.symm],
   popConsCode_preserves hp src acc hd len cur zero one h1 h2 h3 h4 h5 h6⟩

/-- `revCode` never reads the physical word width `w`. -/
theorem revCode_not_readsWidth (hp src acc hd len cur zero one : Fin r) :
    ¬(revCode hp src acc hd len cur zero one).ReadsWidth := by
  simp [revCode, Code.ReadsWidth, Op.ReadsWidth, popConsCode_not_readsWidth]

/-- `revCode` is deterministic (`rand`-free). -/
theorem revCode_isRandFree (hp src acc hd len cur zero one : Fin r) :
    (revCode hp src acc hd len cur zero one).IsRandFree :=
  ⟨trivial, popConsCode_isRandFree hp src acc hd len cur zero one⟩

/-- Execute `revCode` in `≤ 20 * xs.length + 3` instructions, writing `xs.reverse` into `acc`,
advancing `hp` by `3 * xs.length` arena words, and preserving any prefix-frame-monotone element
invariant `P` along the list chain. -/
theorem revCode_execWithin {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    {t : Ty B} {P : ℕ → (ℕ → ℕ) → t.denote S → ℕ → Prop}
    (hPframe : ∀ {hp hp' mem mem' x p}, PrefixFrame hp hp hp' mem mem' →
      ValRep BRep hp mem t x p → P hp mem x p → P hp' mem' x p)
    {xs : List (t.denote S)}
    (hp src acc hd len cur zero one : Fin r)
    (hdist : List.Nodup [hp, src, acc, hd, len, cur, zero, one])
    (x : Data r) (hpos : 1 ≤ x.regs hp) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hsrc : ValRep BRep (x.regs hp) x.mem (.list t) xs (x.regs src))
    (hsrcP : ListMapValid x.mem (P (x.regs hp) x.mem) xs (x.regs src))
    (hfitHp : Fits w (x.regs hp + 3 * xs.length))
    (hfitLen : Fits w xs.length) :
    ∃ y, ExecWithin w (revCode hp src acc hd len cur zero one) x y (20 * xs.length + 3) ∧
      y.regs hp = x.regs hp + 3 * xs.length ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.list t) xs.reverse (y.regs acc) ∧
      ListMapValid y.mem (P (y.regs hp) y.mem) xs.reverse (y.regs acc) := by
  have hdist' := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist'
  obtain ⟨⟨hhp_src, hhp_acc, -⟩, ⟨hsrc_acc, -⟩, ⟨-, -, -, hacc_z, hacc_o⟩, _⟩ := hdist'
  set x₀ := x.set acc 0
  have he0 : ExecWithin (B := .standard) w (.op (.const acc 0)) x x₀ 1 :=
    ExecWithin.const (fits_zero w)
  let targetHp := x.regs hp + 3 * xs.length
  let I : Data r → Prop := fun st =>
    ∃ (xs' ys' : List (t.denote S)),
      1 ≤ st.regs hp ∧ st.regs zero = 0 ∧ st.regs one = 1 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (st.regs hp) x.mem st.mem ∧
      st.regs hp + 3 * xs'.length = targetHp ∧
      ys'.length + xs'.length = xs.length ∧
      xs'.reverse ++ ys' = xs.reverse ∧
      ValRep BRep (st.regs hp) st.mem (.list t) xs' (st.regs src) ∧
      ValRep BRep (st.regs hp) st.mem (.list t) ys' (st.regs acc) ∧
      ListMapValid st.mem (P (st.regs hp) st.mem) xs' (st.regs src) ∧
      ListMapValid st.mem (P (st.regs hp) st.mem) ys' (st.regs acc)
  let μ : Data r → ℕ := fun st => (targetHp - st.regs hp) / 3
  have hbody : ∀ st, I st → (Cond.lt zero src).Holds st →
      ∃ st', ExecWithin w (popConsCode hp src acc hd len cur zero one) st st' 18 ∧
        I st' ∧ μ st' < μ st := by
    intro st ⟨xs', ys', hpos', hz', ho', hext', hhp', hlen', hrev',
      hsrc', hacc', hsrcP', haccP'⟩ hcond
    have hsrcNe : st.regs src ≠ 0 := by simp [Cond.Holds, hz'] at hcond; omega
    cases xs' with
    | nil =>
      generalize hpEq : st.regs src = p at hsrc' hsrcNe
      cases hsrc'; exact absurd rfl hsrcNe
    | cons a xs'' =>
      obtain ⟨y, hy, hyhp, hyz, hyo, hext'', hsrc'', hacc'', hsrcP'', haccP'', -⟩ :=
        popCons_step (P := P) hPframe hp src acc hd len cur zero one hdist st hpos' hz' ho'
          hsrc' hacc' hsrcP' haccP'
          (hfitHp.of_le (by simp [targetHp] at hhp'; omega))
          (hfitLen.of_le (by simp at hlen'; omega))
      refine ⟨y, hy, ⟨xs'', a :: ys', by omega, hyz, hyo, hext'.trans_frontier hext'',
        by rw [hyhp]; simp at hhp' ⊢; omega, by simp at hlen' ⊢; omega,
        by simpa [List.reverse_cons, List.append_assoc] using hrev',
        hsrc'', hacc'', hsrcP'', haccP''⟩, ?_⟩
      simp only [μ, hyhp]; simp at hhp'; omega
  have hx₀hp : x₀.regs hp = x.regs hp := by simp [x₀, Function.update_of_ne hhp_acc]
  have hI0 : I x₀ := ⟨xs, [], by rw [hx₀hp]; exact hpos,
    by simp [x₀, Function.update_of_ne hacc_z.symm, hzero],
    by simp [x₀, Function.update_of_ne hacc_o.symm, hone],
    by simpa [x₀, hx₀hp] using (PrefixFrame.refl (F := x.regs hp) (hp := x.regs hp)
      (mem := x.mem) le_rfl),
    by simp [targetHp, hx₀hp], by simp, by simp,
    by simpa [x₀, hx₀hp, Function.update_of_ne hsrc_acc] using hsrc,
    by simp only [x₀, Data.set_regs, Data.set_mem, Function.update_self, ValRep]; exact .nil,
    by simpa [x₀, hx₀hp, Function.update_of_ne hsrc_acc] using hsrcP, trivial⟩
  obtain ⟨y, hy, ⟨xs', ys', -, hyz, hyo, hext, hhp, -, hrev, hsrc', hacc', -, haccP'⟩, hstop⟩ :=
    ExecWithin.loop_invariant I μ hbody hI0
  have hsrc0 : y.regs src = 0 := by simp [Cond.Holds, hyz] at hstop; omega
  have hxs0 : xs' = [] := by
    generalize hpEq : y.regs src = p at hsrc' hsrc0
    cases hsrc' with | nil => rfl | cons hpos' _ _ _ _ _ _ => omega
  subst hxs0
  have hmu : 1 + (μ x₀ * (18 + 2) + 2) ≤ 20 * xs.length + 3 := by
    simp only [μ, targetHp, hx₀hp]; omega
  simp only [List.reverse_nil, List.nil_append] at hrev
  exact ⟨y, (he0.seq hy).mono hmu, by simpa [targetHp] using hhp, hyz, hyo, hext,
    hrev ▸ hacc', hrev ▸ haccP'⟩

/-! ## 3. Loading `Data.init xs` into a `ListRep` (`loadInputListCode`) -/

/-- Preamble of `loadInputListCode`: initialize `zero ← 0`, `one ← 1`, `idx ← *zero`,
`hp ← idx + 1`, and `dst ← 0`. -/
@[expose] def loadInputListInit (hp dst idx zero one : Fin r) : Code .standard r :=
  ram[ zero ← #0; one ← #1; idx ← *zero; hp ← idx + one; dst ← #0 ]

/-- Initialize `zero ← 0`, `one ← 1`, `hp ← xs.length + 1`, and construct `ListRep` of `xs` in
`dst` by reading `Data.init xs` backwards from `mem[xs.length]` down to `mem[1]`. -/
@[expose] def loadInputListCode (hp dst idx hd len cur zero one : Fin r) : Code .standard r :=
  ram[
    ⟪loadInputListInit hp dst idx zero one⟫;
    while zero < idx do [
      hd ← *idx;
      ⟪allocCons hp dst len cur zero one hd dst⟫;
      idx ← idx - one
    ]
  ]

/-- `loadInputListCode` never reads the physical word width `w`. -/
theorem loadInputListCode_not_readsWidth (hp dst idx hd len cur zero one : Fin r) :
    ¬(loadInputListCode hp dst idx hd len cur zero one).ReadsWidth := by
  simp [loadInputListCode, loadInputListInit, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
    allocCons_not_readsWidth]

/-- `loadInputListCode` is deterministic (`rand`-free). -/
theorem loadInputListCode_isRandFree (hp dst idx hd len cur zero one : Fin r) :
    (loadInputListCode hp dst idx hd len cur zero one).IsRandFree :=
  ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial,
    allocCons_isRandFree hp dst len cur zero one hd dst, trivial⟩

private theorem loadInputList_init {w : ℕ} (hp dst idx hd len cur zero one : Fin r)
    (hdist : List.Nodup [hp, dst, idx, hd, len, cur, zero, one]) (xs : List ℕ)
    (hfit : Fits w (xs.length + 1)) :
    ∃ x₅, ExecWithin w (loadInputListInit hp dst idx zero one)
      (Data.init xs : Data r) x₅ 5 ∧
      x₅.regs zero = 0 ∧ x₅.regs one = 1 ∧ x₅.regs idx = xs.length ∧
      x₅.regs hp = xs.length + 1 ∧ x₅.regs dst = 0 ∧ x₅.mem = (Data.init xs : Data r).mem := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hhp_dst, hhp_idx, -, -, -, hhp_z, hhp_o⟩, ⟨hdst_idx, -, -, -, hdst_z, hdst_o⟩,
    ⟨-, -, -, hidx_z, hidx_o⟩, _, _, _, hz_o, _⟩ := hdist
  set x₁ := (Data.init xs : Data r).set zero 0
  set x₂ := x₁.set one 1
  set x₃ := x₂.set idx (x₂.mem (x₂.regs zero))
  set x₄ := x₃.set hp (BinOp.add.eval (x₃.regs idx) (x₃.regs one))
  set x₅ := x₄.set dst 0
  have hx₂z : x₂.regs zero = 0 := by simp [x₂, x₁, Function.update_of_ne hz_o]
  have hx₃idx : x₃.regs idx = xs.length := by simp [x₃, hx₂z, x₂, x₁]
  have hx₃o : x₃.regs one = 1 := by simp [x₃, x₂, Function.update_of_ne hidx_o.symm]
  have hadd : Fits w (BinOp.add.eval (x₃.regs idx) (x₃.regs one)) := by
    simpa [BinOp.eval, hx₃idx, hx₃o] using hfit
  have he := (ExecWithin.const (d := zero) (fits_zero w)).seq
    ((ExecWithin.const (d := one) (hfit.of_le (by omega))).seq
    ((ExecWithin.load (d := idx) (a := zero)).seq
    ((Exec.bin (f := .add) (d := hp) hadd).within.seq
      (ExecWithin.const (d := dst) (fits_zero w)))))
  refine ⟨x₅, he, ?_, ?_, ?_, ?_, by simp [x₅], rfl⟩
  · simp [x₅, x₄, x₃, Function.update_of_ne hdst_z.symm, Function.update_of_ne hhp_z.symm,
      Function.update_of_ne hidx_z.symm, hx₂z]
  · simp [x₅, x₄, Function.update_of_ne hdst_o.symm, Function.update_of_ne hhp_o.symm, hx₃o]
  · simp [x₅, x₄, Function.update_of_ne hdst_idx.symm, Function.update_of_ne hhp_idx.symm, hx₃idx]
  · simp [x₅, x₄, Function.update_of_ne hhp_dst, BinOp.eval, hx₃idx, hx₃o]

/-- Execute `loadInputListCode` from `Data.init xs` in `≤ 19 * xs.length + 7` instructions,
building `ValRep (BRep w) (y.regs hp) y.mem (.list .nat) xs (y.regs dst)` at frontier
`y.regs hp = 4 * xs.length + 1`. -/
theorem loadInputListCode_execWithin {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    (hp dst idx hd len cur zero one : Fin r)
    (hdist : List.Nodup [hp, dst, idx, hd, len, cur, zero, one]) (xs : List ℕ)
    (hin : InputFits w xs) (hfitHp : Fits w (4 * xs.length + 1)) :
    ∃ y, ExecWithin w (loadInputListCode hp dst idx hd len cur zero one) (Data.init xs) y
        (19 * xs.length + 7) ∧
      y.regs hp = 4 * xs.length + 1 ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧
      ValRep BRep (y.regs hp) y.mem (.list .nat) xs (y.regs dst) := by
  have hdist' := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist'
  obtain ⟨⟨hhp_dst, hhp_idx, hhp_hd, hhp_len, hhp_cur, hhp_z, hhp_o⟩,
    ⟨hdst_idx, hdst_hd, hdst_len, hdst_cur, hdst_z, hdst_o⟩,
    ⟨hidx_hd, hidx_len, hidx_cur, hidx_z, hidx_o⟩,
    ⟨hhd_len, hhd_cur, hhd_z, hhd_o⟩, ⟨hlen_cur, hlen_z, hlen_o⟩,
    ⟨hcur_z, hcur_o⟩, _, _⟩ := hdist'
  obtain ⟨x₅, heInit, hx₅z, hx₅o, hx₅idx, hx₅hp, hx₅dst, hx₅mem⟩ :=
    loadInputList_init hp dst idx hd len cur zero one hdist xs (hfitHp.of_le (by omega))
  let I : Data r → Prop := fun st =>
    st.regs idx ≤ xs.length ∧ st.regs zero = 0 ∧ st.regs one = 1 ∧
    st.regs hp = xs.length + 1 + 3 * (xs.length - st.regs idx) ∧
    PrefixFrame (xs.length + 1) (xs.length + 1) (st.regs hp) (Data.init xs : Data r).mem st.mem ∧
    ValRep BRep (st.regs hp) st.mem (.list .nat) (xs.drop (st.regs idx)) (st.regs dst)
  have hbody : ∀ st, I st → (Cond.lt zero idx).Holds st →
      ∃ st', ExecWithin w (ram[ hd ← *idx; ⟪allocCons hp dst len cur zero one hd dst⟫;
          idx ← idx - one ]) st st' 17 ∧ I st' ∧ st'.regs idx < st.regs idx := by
    intro st ⟨hle, hz, ho, hhp, hext, hrep⟩ hcond
    have hposIdx : 0 < st.regs idx := by simpa [Cond.Holds, hz] using hcond
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hposIdx)
    have hmLt : m < xs.length := by omega
    have hmemIdx : st.mem (st.regs idx) = xs[m] := by
      rw [hext.read_eq (by omega), hm, Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hmLt, Option.getD_some]
    set s₁ := st.set hd (st.mem (st.regs idx))
    have hs₁hp : s₁.regs hp = st.regs hp := by simp [s₁, Function.update_of_ne hhp_hd]
    have hs₁z : s₁.regs zero = 0 := by simp [s₁, Function.update_of_ne hhd_z.symm, hz]
    have hs₁o : s₁.regs one = 1 := by simp [s₁, Function.update_of_ne hhd_o.symm, ho]
    have hs₁hd : ValRep BRep (s₁.regs hp) s₁.mem .nat xs[m] (s₁.regs hd) :=
      ⟨by simp [s₁, hmemIdx], hin.2 xs[m] (List.getElem_mem hmLt)⟩
    have hlenDrop : (xs.drop (st.regs idx)).length + 1 ≤ xs.length := by
      rw [List.length_drop]; omega
    obtain ⟨s₂, heCons, hs₂hp, hext2, hrep2, hs₂regs⟩ := ValRep.allocCons_execWithin (BRep := BRep)
      (t := .nat) (xs := xs.drop (st.regs idx)) hp dst len cur zero one hd dst s₁ (by omega)
      hcur_o.symm hlen_o.symm hhp_cur hhp_len hdst_cur hdst_o hhp_dst.symm hhd_cur hhd_len
      hdst_cur hdst_len hlen_cur hs₁z hs₁o (hfitHp.of_le (by omega)) (hin.1.of_le hlenDrop) hs₁hd
      (by simpa [s₁, hs₁hp, Function.update_of_ne hdst_hd] using hrep)
    have hs₂idx : s₂.regs idx = m + 1 := by
      rw [hs₂regs idx hhp_idx.symm hdst_idx.symm hidx_len hidx_cur]
      simp [s₁, Function.update_of_ne hidx_hd, hm]
    have hs₂o : s₂.regs one = 1 := by
      rw [hs₂regs one hhp_o.symm hdst_o.symm hlen_o.symm hcur_o.symm, hs₁o]
    have hsub : Fits w (BinOp.sub.eval (s₂.regs idx) (s₂.regs one)) := by
      simpa [BinOp.eval, hs₂idx, hs₂o] using hin.1.of_le (by omega)
    set s₃ := s₂.set idx (BinOp.sub.eval (s₂.regs idx) (s₂.regs one))
    have hs₃idx : s₃.regs idx = m := by simp [s₃, BinOp.eval, hs₂idx, hs₂o]
    have hs₃hp : s₃.regs hp = st.regs hp + 3 := by
      simp [s₃, Function.update_of_ne hhp_idx, hs₂hp, hs₁hp]
    refine ⟨s₃, (ExecWithin.load.seq (heCons.seq (Exec.bin (f := .sub) (d := idx) hsub).within)),
      ⟨by omega, by simp [s₃, Function.update_of_ne hidx_z.symm,
          hs₂regs zero hhp_z.symm hdst_z.symm hlen_z.symm hcur_z.symm, hs₁z],
        by simp [s₃, Function.update_of_ne hidx_o.symm, hs₂o], by omega,
        hext.trans_frontier
          (by simpa [s₃, Function.update_of_ne hhp_idx, hs₁hp, s₁] using hext2), ?_⟩, by omega⟩
    have hdrop : xs[m] :: xs.drop (m + 1) = xs.drop m := List.cons_getElem_drop_succ (h := hmLt)
    rw [hs₃idx, hs₃hp]
    simpa [s₃, hs₂hp, hs₁hp, Function.update_of_ne hdst_idx, hm, hdrop] using hrep2
  have hI5 : I x₅ := ⟨by omega, hx₅z, hx₅o, by omega,
    by rw [hx₅hp, hx₅mem]; exact PrefixFrame.refl le_rfl,
    by rw [hx₅idx, List.drop_length, hx₅dst]; simp only [ValRep]; exact .nil⟩
  obtain ⟨y, hy, ⟨-, hyz, hyo, hyhp, -, hyrep⟩, hstop⟩ :=
    ExecWithin.loop_invariant I (fun st => st.regs idx) hbody hI5
  have hidx0 : y.regs idx = 0 := by simp [Cond.Holds, hyz] at hstop; omega
  have htime : 5 + (x₅.regs idx * (17 + 2) + 2) ≤ 19 * xs.length + 7 := by rw [hx₅idx]; omega
  refine ⟨y, (heInit.seq hy).mono htime, by omega, hyz, hyo, by simpa [hidx0] using hyrep⟩

end ListRoutines

end Cslib.Computability.CostedIR
