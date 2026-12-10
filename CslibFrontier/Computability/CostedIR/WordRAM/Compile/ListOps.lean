/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Realize
import CslibFrontier.Computability.WordRAM.SymbolicExec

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
- `loadInputListCode`: linear-time `Data.init xs` loader into `ListRep`.

## Main results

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

private theorem popConsCode_preserves (hp src acc hd len cur zero one : Fin r) {j : Fin r}
    (h1 : j ≠ hp) (h2 : j ≠ src) (h3 : j ≠ acc) (h4 : j ≠ hd) (h5 : j ≠ len) (h6 : j ≠ cur) :
    (popConsCode hp src acc hd len cur zero one).Preserves j :=
  ⟨by simp [Code.Preserves, Op.dest, h4.symm],
   ⟨by simp [Code.Preserves, Op.dest, Op.bin, h6.symm], by simp [Code.Preserves, Op.dest, h2.symm]⟩,
   allocCons_preserves hp acc len cur zero one hd acc h1 h3 h5 h6⟩

private theorem popConsCode_not_readsWidth (hp src acc hd len cur zero one : Fin r) :
    ¬(popConsCode hp src acc hd len cur zero one).ReadsWidth := by
  simp [popConsCode, readAt, Code.ReadsWidth, Op.ReadsWidth, Op.bin, allocCons_not_readsWidth]

private theorem popConsCode_isRandFree (hp src acc hd len cur zero one : Fin r) :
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
  have hx₁ : ∀ j, j ≠ hd → x₁.regs j = x.regs j := fun _ h => Data.set_regs_of_ne h _
  obtain ⟨x₂, he2, hx₂mem, hx₂src, hx₂regs⟩ := readAt_offset1_exec src src cur one x₁
    ((hx₁ one hhd_o.symm).trans hone) (hfitHp.of_le (by rw [hx₁ src hsrc_hd]; omega))
  have hx₂src' : x₂.regs src = x.mem (x.regs src + 1) := by rw [hx₂src, hx₁ src hsrc_hd]; rfl
  have hx₂hp : x₂.regs hp = x.regs hp := (hx₂regs hp hhp_src hhp_cur).trans (hx₁ hp hhp_hd)
  have hx₂hd : x₂.regs hd = x.mem (x.regs src) :=
    (hx₂regs hd hsrc_hd.symm hhd_cur).trans (Data.set_regs_self x hd _)
  have hx₂acc : x₂.regs acc = x.regs acc :=
    (hx₂regs acc hsrc_acc.symm hacc_cur).trans (hx₁ acc hacc_hd)
  obtain ⟨x₃, he3, hx₃hp, hext, haccRep, hx₃m0, hx₃m1, hx₃regs⟩ :=
    ValRep.allocCons_execWithin (BRep := BRep) hp acc len cur zero one hd acc x₂ (by omega)
      hcur_o.symm hlen_o.symm hhp_cur hhp_len hacc_cur hacc_o hhp_acc.symm hhd_cur hhd_len hacc_cur
      hacc_len hlen_cur
      ((hx₂regs zero hsrc_z.symm hcur_z.symm).trans ((hx₁ zero hhd_z.symm).trans hzero))
      ((hx₂regs one hsrc_o.symm hcur_o.symm).trans ((hx₁ one hhd_o.symm).trans hone))
      (hx₂hp ▸ hfitHp) hfitLen (by rw [hx₂hp, hx₂mem, hx₂hd]; exact hhdRep)
      (by rw [hx₂hp, hx₂mem, hx₂acc]; exact hacc)
  have hframe : ∀ j, j ≠ hp → j ≠ src → j ≠ acc → j ≠ hd → j ≠ len → j ≠ cur →
      x₃.regs j = x.regs j := fun j h1 h2 h3 h4 h5 h6 =>
    (hx₃regs j h1 h3 h5 h6).trans ((hx₂regs j h2 h6).trans (hx₁ j h4))
  have hext' : PrefixFrame (x.regs hp) (x.regs hp) (x₃.regs hp) x.mem x₃.mem := by
    simpa only [x₁, Data.set_mem, hx₂hp, hx₂mem] using hext
  have hx₃src : x₃.regs src = x.mem (x.regs src + 1) :=
    (hx₃regs src hhp_src.symm hsrc_acc hsrc_len hsrc_cur).trans hx₂src'
  refine ⟨x₃, he1.within.seq (he2.within.seq he3), by rw [hx₃hp, hx₂hp],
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
  have hx₄ : ∀ j, j ≠ rem → x₄.regs j = x₃.regs j := fun _ h => Data.set_regs_of_ne h _
  have hx₄hp : x₄.regs hp = x.regs hp + 3 := (hx₄ hp hhp_rem).trans hx₃hp
  refine ⟨x₄, he.seq (Exec.bin (f := .sub) (d := rem) hsub).within, hx₄hp,
    by rw [Data.set_regs_self, BinOp.eval, hx₃rem, hx₃o]; omega,
    (hx₄ zero hrem_z.symm).trans hx₃z, (hx₄ one hrem_o.symm).trans hx₃o,
    hx₄ hp hhp_rem ▸ hext, hx₄ hp hhp_rem ▸ hx₄ src hsrc_rem ▸ hsrc',
    hx₄ hp hhp_rem ▸ hx₄ acc hrem_acc.symm ▸ hacc',
    hx₄ hp hhp_rem ▸ hx₄ src hsrc_rem ▸ hsrcP', hx₄ hp hhp_rem ▸ hx₄ acc hrem_acc.symm ▸ haccP'⟩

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
    have hsrcNe : st.regs src ≠ 0 := by
      simp only [Cond.Holds, hz'] at hcond
      omega
    by_cases hr0 : st.regs rem = 0
    · have hst : ∀ j, j ≠ src → (st.set src 0).regs j = st.regs j :=
        fun _ h => Data.set_regs_of_ne h 0
      refine ⟨st.set src 0, 2,
        ExecWithin.branch_pos (by simp [Cond.Holds, hr0, hz']) (ExecWithin.const (fits_zero w)),
        ⟨[], ys', hst hp hhp_src ▸ hpos', hst zero hsrc_z.symm ▸ hz', hst one hsrc_o.symm ▸ ho',
          hst rem hsrc_rem.symm ▸ hremLe, hst hp hhp_src ▸ hext',
          by simpa [hst hp hhp_src, hst rem hsrc_rem.symm, hr0] using hhp',
          by simpa [hst rem hsrc_rem.symm, hr0] using hlen',
          by simpa [hst rem hsrc_rem.symm, hr0] using hrem',
          by simpa [hst rem hsrc_rem.symm, hr0] using hrev',
          (Data.set_regs_self st src 0).symm ▸ .nil,
          hst hp hhp_src ▸ hst acc hsrc_acc.symm ▸ hacc', trivial,
          hst hp hhp_src ▸ hst acc hsrc_acc.symm ▸ haccP'⟩,
        by simp [Φ, hsrcNe]⟩
    · cases xs' with
      | nil =>
        generalize hpEq : st.regs src = p at hsrc' hsrcNe
        cases hsrc'
        exact absurd rfl hsrcNe
      | cons a xs'' =>
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        have hstep1 : st.regs hp + 3 * (min xs''.length m + 1) = targetHp := by
          simp only [hm, List.length_cons, Nat.succ_min_succ] at hhp'
          exact hhp'
        have hlen1 : ys'.length + (min xs''.length m + 1) = ys.length + min xs.length k := by
          simpa only [hm, List.length_cons, Nat.succ_min_succ] using hlen'
        obtain ⟨y, hy, hyhp, hyrem, hyz, hyo, hext'', hsrc'', hacc'', hsrcP'', haccP''⟩ :=
          revTakeInto_step (BRep := BRep) (P := P) hPframe hp src rem acc hd len cur zero one
            hdist st hpos' hz' ho' hm (hfitK.of_le (by omega)) hsrc' hacc' hsrcP' haccP'
            (hfitHp.of_le (by omega)) (hfitLen.of_le (by omega))
        refine ⟨y, 21, ExecWithin.branch_neg (by simp [Cond.Holds, hr0, hz']) hy,
          ⟨xs'', a :: ys', by omega, hyz, hyo, by omega, hext'.trans_frontier hext'',
            by omega, by simp only [List.length_cons, hyrem]; omega,
            by simpa only [hm, List.length_cons, Nat.succ_sub_succ_eq_sub, hyrem] using hrem',
            by simpa [hyrem, hm, List.take_succ_cons, List.reverse_cons, List.append_assoc]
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
  have hsrc0 : y.regs src = 0 := by
    simp only [Cond.Holds, hyz] at hstop
    omega
  have hxs0 : xs' = [] := by
    generalize hpEq : y.regs src = p at hsrc' hsrc0
    cases hsrc' with | nil => rfl | cons hpos' _ _ _ _ _ _ => omega
  subst hxs0
  have hphi : Φ x + 2 ≤ 23 * min xs.length k + 6 := by
    simp only [Φ, targetHp]
    split_ifs <;> omega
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
    have hsrcNe : st.regs src ≠ 0 := by
      simp only [Cond.Holds, hz'] at hcond
      omega
    cases xs' with
    | nil =>
      generalize hpEq : st.regs src = p at hsrc' hsrcNe
      cases hsrc'
      exact absurd rfl hsrcNe
    | cons a xs'' =>
      have hlenC : (a :: xs'').length = xs''.length + 1 := rfl
      obtain ⟨y, hy, hyhp, hyz, hyo, hext'', hsrc'', hacc'', hsrcP'', haccP'', -⟩ :=
        popCons_step (P := P) hPframe hp src acc hd len cur zero one hdist st hpos' hz' ho'
          hsrc' hacc' hsrcP' haccP' (hfitHp.of_le (by omega)) (hfitLen.of_le (by omega))
      exact ⟨y, hy, ⟨xs'', a :: ys', by omega, hyz, hyo, hext'.trans_frontier hext'',
        by omega, by simp only [List.length_cons] at hlen' ⊢; omega,
        by simpa [List.reverse_cons, List.append_assoc] using hrev',
        hsrc'', hacc'', hsrcP'', haccP''⟩, by dsimp only [μ]; omega⟩
  have hx₀ : ∀ j, j ≠ acc → x₀.regs j = x.regs j := fun _ h => Data.set_regs_of_ne h 0
  have hx₀hp : x₀.regs hp = x.regs hp := hx₀ hp hhp_acc
  have hI0 : I x₀ := ⟨xs, [], hx₀hp ▸ hpos, hx₀ zero hacc_z.symm ▸ hzero,
    hx₀ one hacc_o.symm ▸ hone, hx₀hp ▸ PrefixFrame.refl le_rfl, by simp [targetHp, hx₀hp],
    by simp, by simp, hx₀hp ▸ hx₀ src hsrc_acc ▸ hsrc, (Data.set_regs_self x acc 0).symm ▸ .nil,
    hx₀hp ▸ hx₀ src hsrc_acc ▸ hsrcP, trivial⟩
  obtain ⟨y, hy, ⟨xs', ys', -, hyz, hyo, hext, hhp, -, hrev, hsrc', hacc', -, haccP'⟩, hstop⟩ :=
    ExecWithin.loop_invariant I μ hbody hI0
  have hsrc0 : y.regs src = 0 := by
    simp only [Cond.Holds, hyz] at hstop
    omega
  have hxs0 : xs' = [] := by
    generalize hpEq : y.regs src = p at hsrc' hsrc0
    cases hsrc' with | nil => rfl | cons hpos' _ _ _ _ _ _ => omega
  subst hxs0
  have hmu : 1 + (μ x₀ * (18 + 2) + 2) ≤ 20 * xs.length + 3 := by
    dsimp only [μ, targetHp]
    omega
  simp only [List.reverse_nil, List.nil_append] at hrev
  exact ⟨y, (he0.seq hy).mono hmu, by simpa [targetHp] using hhp, hyz, hyo, hext,
    hrev ▸ hacc', hrev ▸ haccP'⟩

/-! ## 3. Loading `Data.init xs` into a `ListRep` (`loadInputListCode`) -/

private def loadInputListInit (hp dst idx zero one : Fin r) : Code .standard r :=
  ram[ zero ← #0; one ← #1; idx ← *zero; hp ← idx + one; dst ← #0 ]

/-- Initialize `zero ← 0`, `one ← 1`, `hp ← xs.length + 1`, and construct `ListRep` of `xs` in
`dst` by reading `Data.init xs` backwards from `mem[xs.length]` down to `mem[1]`. -/
def loadInputListCode (hp dst idx hd len cur zero one : Fin r) : Code .standard r :=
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
  apply WP.exists_execWithin
  dsimp only [loadInputListInit]
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  wram_exec [hfit1, hfit, Data.init_mem_zero]
  wram_simp [Data.init_mem_zero]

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
    have hs₁ : ∀ j, j ≠ hd → s₁.regs j = st.regs j := fun _ h => Data.set_regs_of_ne h _
    have hs₁hd : ValRep BRep (s₁.regs hp) s₁.mem .nat xs[m] (s₁.regs hd) :=
      ⟨(Data.set_regs_self st hd _).trans hmemIdx, hin.2 xs[m] (List.getElem_mem hmLt)⟩
    have hlenDrop : (xs.drop (st.regs idx)).length + 1 ≤ xs.length := by
      rw [List.length_drop]
      omega
    have hs₁hp : s₁.regs hp = st.regs hp := hs₁ hp hhp_hd
    obtain ⟨s₂, heCons, hs₂hp, hext2, hrep2, -, -, hs₂regs⟩ := ValRep.allocCons_execWithin
      (BRep := BRep) (t := .nat) (xs := xs.drop (st.regs idx)) hp dst len cur zero one hd dst s₁
      (by omega) hcur_o.symm hlen_o.symm hhp_cur hhp_len hdst_cur hdst_o
      hhp_dst.symm hhd_cur hhd_len hdst_cur hdst_len hlen_cur
      ((hs₁ zero hhd_z.symm).trans hz) ((hs₁ one hhd_o.symm).trans ho)
      (hfitHp.of_le (by omega)) (hin.1.of_le hlenDrop) hs₁hd
      (hs₁hp ▸ hs₁ dst hdst_hd ▸ hrep)
    have hs₂idx : s₂.regs idx = m + 1 :=
      (hs₂regs idx hhp_idx.symm hdst_idx.symm hidx_len hidx_cur).trans
        ((hs₁ idx hidx_hd).trans hm)
    have hs₂o : s₂.regs one = 1 :=
      (hs₂regs one hhp_o.symm hdst_o.symm hlen_o.symm hcur_o.symm).trans
        ((hs₁ one hhd_o.symm).trans ho)
    have hsub : Fits w (BinOp.sub.eval (s₂.regs idx) (s₂.regs one)) := by
      simpa [BinOp.eval, hs₂idx, hs₂o] using hin.1.of_le (by omega)
    set s₃ := s₂.set idx (BinOp.sub.eval (s₂.regs idx) (s₂.regs one))
    have hs₃ : ∀ j, j ≠ idx → s₃.regs j = s₂.regs j := fun _ h => Data.set_regs_of_ne h _
    have hs₃idx : s₃.regs idx = m := by
      rw [Data.set_regs_self, BinOp.eval, hs₂idx, hs₂o]
      omega
    have hs₃hp : s₃.regs hp = st.regs hp + 3 :=
      (hs₃ hp hhp_idx).trans (hs₂hp.trans (hs₁hp ▸ rfl))
    refine ⟨s₃, ExecWithin.load.seq (heCons.seq (Exec.bin (f := .sub) (d := idx) hsub).within),
      ⟨by omega, (hs₃ zero hidx_z.symm).trans
          ((hs₂regs zero hhp_z.symm hdst_z.symm hlen_z.symm hcur_z.symm).trans
            ((hs₁ zero hhd_z.symm).trans hz)),
        (hs₃ one hidx_o.symm).trans hs₂o, by omega,
        hext.trans_frontier (hs₃ hp hhp_idx ▸ hs₁hp ▸ hext2), ?_⟩, by omega⟩
    rw [hs₃idx, ← List.cons_getElem_drop_succ (h := hmLt), hs₃ hp hhp_idx, hs₃ dst hdst_idx]
    simpa only [s₃, Data.set_mem, hm] using hrep2
  have hI5 : I x₅ := ⟨by omega, hx₅z, hx₅o, by omega,
    hx₅hp ▸ hx₅mem ▸ PrefixFrame.refl le_rfl,
    by simpa only [hx₅idx, List.drop_length, hx₅dst, ValRep] using ListRep.nil⟩
  obtain ⟨y, hy, ⟨-, hyz, hyo, hyhp, -, hyrep⟩, hstop⟩ :=
    ExecWithin.loop_invariant I (fun st => st.regs idx) hbody hI5
  have hidx0 : y.regs idx = 0 := by
    simp only [Cond.Holds, hyz] at hstop
    omega
  have htime : 5 + (x₅.regs idx * (17 + 2) + 2) ≤ 19 * xs.length + 7 := by omega
  refine ⟨y, (heInit.seq hy).mono htime, by omega, hyz, hyo, by simpa [hidx0] using hyrep⟩

end ListRoutines

end Cslib.Computability.CostedIR
