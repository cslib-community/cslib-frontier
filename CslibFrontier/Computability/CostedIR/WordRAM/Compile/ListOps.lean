/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.WordRAM.Realize
import CslibFrontier.Computability.WordRAM.SymbolicExec -- shake: keep

/-!
# Certified Word-RAM list subroutines for `CostedIR` compilation

Provides deterministic, width-blind Word-RAM list routines over the 3-word `ListRep` layout of
`CslibFrontier/Computability/CostedIR/WordRAM/Repr.lean`:

* `revTakeIntoCode`: pops up to `rem` elements from `src` and conses them onto `acc` (reversing
  the taken prefix onto `acc`) while decrementing `rem` to `rem - xs.length`, in
  `≤ 23 * min xs.length k + 6` instructions and `3 * min xs.length k` arena words. Used by
  `take` compilation.
* `revIntoCode`: pops every element of a `ListRep` in `src` and conses it onto `acc` (producing
  `xs.reverse ++ ys`) in `≤ 20 * xs.length + 2` instructions and `3 * xs.length` arena words.
  Used by `take`, `appendL`, `mapB`, and `foldrB` compilation.
* `loadInputListCode`: builds the `ListRep` of `xs : List ℕ` directly from `Data.init xs` in a
  single backward pass (`≤ 19 * xs.length + 7` instructions and `3 * xs.length` arena words above
  the input segment `0 .. xs.length`).

## Main definitions

- `revTakeIntoCode`: bounded reverse-take onto an accumulator list.
- `revIntoCode`: linear-time list reversal onto an accumulator list.
- `loadInputListCode`: linear-time `Data.init xs` loader into `ListRep`.

## Main results

- `revTakeIntoCode_preserves`, `revTakeIntoCode_not_readsWidth`, `revTakeIntoCode_isRandFree`,
  `revTakeIntoCode_execWithin`: frame, width-blindness, determinism, and execution certificate for
  `revTakeIntoCode`.
- `revIntoCode_preserves`, `revIntoCode_not_readsWidth`, `revIntoCode_isRandFree`,
  `revIntoCode_execWithin`: frame, width-blindness, determinism, and execution certificate for
  `revIntoCode`.
- `loadInputListCode_not_readsWidth`, `loadInputListCode_isRandFree`,
  `loadInputListCode_execWithin`: width-blindness, determinism, and execution certificate for
  `loadInputListCode`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.WordRAM

section ListRoutines

variable {r : ℕ}

private def popConsCode (hp src acc hd len cur zero one : Fin r) : Code .standard r :=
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

private theorem listRep_eq_nil_of_zero {B : Type} {S : SortInterp B} {w hp : ℕ}
    {BRep : BaseRepr S w} {mem : ℕ → ℕ} {t : Ty B} {xs : List (t.denote S)} {p : ℕ}
    (h : ValRep BRep hp mem (.list t) xs p) (hp0 : p = 0) : xs = [] := by
  cases h with
  | nil => rfl
  | cons hpos => omega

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
  obtain ⟨hbound, hhdRep, htlRep⟩ :
      x.regs src + 1 ≤ x.regs hp ∧
      ValRep BRep (x.regs hp) x.mem t a (x.mem (x.regs src)) ∧
      ValRep BRep (x.regs hp) x.mem (.list t) xs' (x.mem (x.regs src + 1)) :=
    match hsrc with
    | .cons (hdW := hdW) (tlPtr := tlPtr) _ hb _ _ hcell hhd htl => by
      have h0 : x.mem (x.regs src) = hdW := by simpa [Block.Realizes, Block.read] using hcell 0
      have h1 : x.mem (x.regs src + 1) = tlPtr := by
        simpa [Block.Realizes, Block.read] using hcell 1
      exact ⟨by omega, h0 ▸ hhd, h1 ▸ htl⟩
  apply WP.exists_execWithin
  dsimp only [popConsCode, readAt]
  wram_exec [hone, hsrc_hd, hhd_o.symm, hsrc_cur, hcur_o.symm]
  refine WP.name fun x₂ hx₂ => ?_
  have hx₂regs : ∀ j, j ≠ src → j ≠ cur → j ≠ hd → x₂.regs j = x.regs j := fun j h1 h2 h3 => by
    rw [hx₂]; wram_simp [h1, h2, h3]
  have hx₂hp : x₂.regs hp = x.regs hp := hx₂regs hp hhp_src hhp_cur hhp_hd
  have hx₂mem : x₂.mem = x.mem := by rw [hx₂]; rfl
  have hx₂src : x₂.regs src = x.mem (x.regs src + 1) := by
    rw [hx₂, Data.set_regs_self]
  have hx₂hd : x₂.regs hd = x.mem (x.regs src) := by
    rw [hx₂, Data.set_regs_of_ne hsrc_hd.symm, Data.set_regs_of_ne hhd_cur, Data.set_regs_self]
  have hx₂acc : x₂.regs acc = x.regs acc := hx₂regs acc hsrc_acc.symm hacc_cur hacc_hd
  obtain ⟨x₃, he3, hx₃hp, hext, haccRep, hx₃m0, hx₃m1, hx₃regs⟩ :=
    ValRep.allocCons_execWithin (BRep := BRep) hp acc len cur zero one hd acc x₂ (by omega)
      hcur_o.symm hlen_o.symm hhp_cur hhp_len hacc_cur hacc_o hhp_acc.symm hhd_cur hhd_len hacc_cur
      hacc_len hlen_cur ((hx₂regs zero hsrc_z.symm hcur_z.symm hhd_z.symm).trans hzero)
      ((hx₂regs one hsrc_o.symm hcur_o.symm hhd_o.symm).trans hone)
      (hx₂hp ▸ hfitHp) hfitLen (hx₂hp ▸ hx₂mem ▸ hx₂hd ▸ hhdRep)
      (hx₂hp ▸ hx₂mem ▸ hx₂acc ▸ hacc)
  have hext' : PrefixFrame (x.regs hp) (x.regs hp) (x₃.regs hp) x.mem x₃.mem :=
    hx₂hp ▸ hx₂mem ▸ hext
  have hframe : ∀ j, j ≠ hp → j ≠ src → j ≠ acc → j ≠ hd → j ≠ len → j ≠ cur →
      x₃.regs j = x.regs j := fun j h1 h2 h3 h4 h5 h6 =>
    (hx₃regs j h1 h3 h5 h6).trans (hx₂regs j h2 h6 h4)
  have hx₃src : x₃.regs src = x.mem (x.regs src + 1) :=
    (hx₃regs src hhp_src.symm hsrc_acc hsrc_len hsrc_cur).trans hx₂src
  refine WP.of_execWithin he3 ⟨by omega, by rw [hx₃hp, hx₂hp],
    (hframe zero hhp_z.symm hsrc_z.symm hacc_z.symm hhd_z.symm hlen_z.symm hcur_z.symm).trans hzero,
    (hframe one hhp_o.symm hsrc_o.symm hacc_o.symm hhd_o.symm hlen_o.symm hcur_o.symm).trans hone,
    hext', hx₃src ▸ ValRep.frame hext' htlRep, haccRep,
    hx₃src ▸ ListMapValid.frame hext' (fun _ _ hr hp' => hPframe hext' hr hp') htlRep hsrcP.2,
    ⟨by rw [hx₃m0, hx₂hd]; exact hPframe hext' hhdRep hsrcP.1,
     by
      rw [hx₃m1, hx₂acc]
      exact ListMapValid.frame hext' (fun _ _ hr hp' => hPframe hext' hr hp') hacc haccP⟩,
    hframe⟩

/-! ## 1. Bounded Reverse-Take (`revTakeIntoCode`) -/

/-- Pop up to `rem` elements from `ListRep` pointer `src` and prepend them onto `acc`, leaving
`rem - src.length` in `rem` and `src = 0` upon exit. -/
def revTakeIntoCode (hp src rem acc hd len cur zero one : Fin r) : Code .standard r :=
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
  have hnodup8 : List.Nodup [hp, src, acc, hd, len, cur, zero, one] := hdist.sublist (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hdist
  obtain ⟨⟨hhp_src, hhp_rem, -⟩, ⟨hsrc_rem, hsrc_acc, -, -, -, hsrc_z, hsrc_o⟩,
    ⟨hrem_acc, hrem_hd, hrem_len, hrem_cur, hrem_z, hrem_o⟩, _⟩ := hdist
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
    have hsrcNe : st.regs src ≠ 0 := by simp only [Cond.Holds, hz'] at hcond; omega
    by_cases hr0 : st.regs rem = 0
    · have hstHp : (st.set src 0).regs hp = st.regs hp := by wram_simp [hhp_src]
      have hstRem : (st.set src 0).regs rem = 0 := by wram_simp [hsrc_rem.symm, hr0]
      have hstAcc : (st.set src 0).regs acc = st.regs acc := by wram_simp [hsrc_acc.symm]
      refine ⟨st.set src 0, 2,
        ExecWithin.branch_pos (by simp [Cond.Holds, hr0, hz']) (ExecWithin.const (fits_zero w)),
        ⟨[], ys', hstHp ▸ hpos', by wram_simp [hsrc_z.symm, hz'], by wram_simp [hsrc_o.symm, ho'],
          by rw [hstRem]; omega, hstHp ▸ hext', by simpa [hstHp, hstRem, hr0] using hhp',
          by simpa [hstRem, hr0] using hlen', by simpa [hstRem, hr0] using hrem',
          by simpa [hstRem, hr0] using hrev', by wram_simp [ValRep, ListRep.nil],
          hstHp ▸ hstAcc ▸ hacc', trivial, hstHp ▸ hstAcc ▸ haccP'⟩,
        by simp [Φ, hsrcNe]⟩
    · cases xs' with
      | nil => exact absurd (by generalize st.regs src = p at hsrc'; cases hsrc'; rfl) hsrcNe
      | cons a xs'' =>
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        simp only [hm, List.length_cons, Nat.succ_min_succ] at hhp' hlen'
        obtain ⟨x₃, he, hx₃hp, hx₃z, hx₃o, hext'', hsrc'', hacc'', hsrcP'', haccP'', hframe⟩ :=
          popCons_step (P := P) hPframe hp src acc hd len cur zero one hnodup8 st hpos' hz' ho'
            hsrc' hacc' hsrcP' haccP' (by fits) (by fits)
        have hx₃rem : x₃.regs rem = m + 1 :=
          (hframe rem hhp_rem.symm hsrc_rem.symm hrem_acc hrem_hd hrem_len hrem_cur).trans hm
        obtain ⟨y, hy⟩ : ∃ y, ExecWithin w
            (ram[ ⟪popConsCode hp src acc hd len cur zero one⟫; rem ← rem - one ]) st y 19 ∧
            I y ∧ 21 + 2 + Φ y ≤ Φ st := by
          apply WP.exists_execWithin
          apply WP.seq
          refine WP.of_execWithin he ?_
          wram_exec [hx₃rem, hx₃o]
          have hyHp : (x₃.set rem m).regs hp = x₃.regs hp := by wram_simp [hhp_rem]
          have hySrc : (x₃.set rem m).regs src = x₃.regs src := by wram_simp [hsrc_rem]
          have hyAcc : (x₃.set rem m).regs acc = x₃.regs acc := by wram_simp [hrem_acc.symm]
          have hyRem : (x₃.set rem m).regs rem = m := by wram_simp
          refine ⟨⟨xs'', a :: ys', by omega, by wram_simp [hrem_z.symm, hx₃z],
            by wram_simp [hrem_o.symm, hx₃o], by omega, hyHp ▸ hext'.trans_frontier hext'',
            by omega, by simp only [List.length_cons, hyRem]; omega,
            by simpa only [hm, List.length_cons, Nat.succ_sub_succ_eq_sub, hyRem] using hrem',
            by simpa [hyRem, hm, List.take_succ_cons, List.reverse_cons, List.append_assoc]
              using hrev',
            hyHp ▸ hySrc ▸ hsrc'', hyHp ▸ hyAcc ▸ hacc'',
            hyHp ▸ hySrc ▸ hsrcP'', hyHp ▸ hyAcc ▸ haccP''⟩, ?_⟩
          have hq1 : (targetHp - st.regs hp) / 3 = min xs''.length m + 1 := by omega
          have hq2 : (targetHp - (x₃.set rem m).regs hp) / 3 = min xs''.length m := by omega
          simp only [Φ, hsrcNe, ↓reduceIte, hq1, hq2]
          split_ifs <;> omega
        exact ⟨y, 21, ExecWithin.branch_neg (by simp [Cond.Holds, hr0, hz']) hy.1, hy.2⟩
  have hI0 : I x := ⟨xs, ys, hpos, hzero, hone, by omega, PrefixFrame.refl le_rfl,
    by simp [targetHp, hrem], by simp [hrem], by simp [hrem], by simp [hrem], hsrc, hacc,
    hsrcP, haccP⟩
  obtain ⟨y, hy, ⟨xs', ys', -, hyz, hyo, -, hext, hhp, -, hrem', hrev, hsrc', hacc', -, haccP'⟩,
      hstop⟩ := ExecWithin.loop_potential I Φ hbody hI0
  have hxs0 := listRep_eq_nil_of_zero hsrc' (by simp only [Cond.Holds, hyz] at hstop; omega)
  subst hxs0
  have hphi : Φ x + 2 ≤ 23 * min xs.length k + 6 := by
    simp only [Φ, targetHp]
    split_ifs <;> omega
  simp only [List.take_nil, List.reverse_nil, List.nil_append] at hrev
  exact ⟨y, hy.mono hphi, by simpa [targetHp] using hhp, by simpa using hrem', hyz, hyo, hext,
    hrev ▸ hacc', hrev ▸ haccP'⟩

/-! ## 2. Linear-Time List Reversal onto Accumulator (`revIntoCode`) -/

/-- Pop every element from `ListRep` pointer `src` and prepend it onto `acc`, leaving `src = 0`
and `xs.reverse ++ ys` in `acc` (`≤ 20 * xs.length + 2` instructions, `3 * xs.length` arena words).
-/
def revIntoCode (hp src acc hd len cur zero one : Fin r) : Code .standard r :=
  ram[
    while zero < src do [
      ⟪popConsCode hp src acc hd len cur zero one⟫
    ]
  ]

/-- `revIntoCode` preserves every register outside `{hp, src, acc, hd, len, cur}`. -/
theorem revIntoCode_preserves (hp src acc hd len cur zero one : Fin r) {j : Fin r}
    (h1 : j ≠ hp) (h2 : j ≠ src) (h3 : j ≠ acc) (h4 : j ≠ hd) (h5 : j ≠ len) (h6 : j ≠ cur) :
    (revIntoCode hp src acc hd len cur zero one).Preserves j :=
  popConsCode_preserves hp src acc hd len cur zero one h1 h2 h3 h4 h5 h6

/-- `revIntoCode` never reads the physical word width `w`. -/
theorem revIntoCode_not_readsWidth (hp src acc hd len cur zero one : Fin r) :
    ¬(revIntoCode hp src acc hd len cur zero one).ReadsWidth := by
  simp [revIntoCode, Code.ReadsWidth, popConsCode_not_readsWidth]

/-- `revIntoCode` is deterministic (`rand`-free). -/
theorem revIntoCode_isRandFree (hp src acc hd len cur zero one : Fin r) :
    (revIntoCode hp src acc hd len cur zero one).IsRandFree :=
  popConsCode_isRandFree hp src acc hd len cur zero one

/-- Execute `revIntoCode` in `≤ 20 * xs.length + 2` instructions, prepending `xs.reverse` onto
`ys` in `acc`, advancing `hp` by `3 * xs.length` arena words, and preserving any
prefix-frame-monotone element invariant `P` along the list chains. -/
theorem revIntoCode_execWithin {B : Type} {S : SortInterp B} {w : ℕ} {BRep : BaseRepr S w}
    {t : Ty B} {P : ℕ → (ℕ → ℕ) → t.denote S → ℕ → Prop}
    (hPframe : ∀ {hp hp' mem mem' x p}, PrefixFrame hp hp hp' mem mem' →
      ValRep BRep hp mem t x p → P hp mem x p → P hp' mem' x p)
    {xs ys : List (t.denote S)}
    (hp src acc hd len cur zero one : Fin r)
    (hdist : List.Nodup [hp, src, acc, hd, len, cur, zero, one])
    (x : Data r) (hpos : 1 ≤ x.regs hp) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hsrc : ValRep BRep (x.regs hp) x.mem (.list t) xs (x.regs src))
    (hacc : ValRep BRep (x.regs hp) x.mem (.list t) ys (x.regs acc))
    (hsrcP : ListMapValid x.mem (P (x.regs hp) x.mem) xs (x.regs src))
    (haccP : ListMapValid x.mem (P (x.regs hp) x.mem) ys (x.regs acc))
    (hfitHp : Fits w (x.regs hp + 3 * xs.length))
    (hfitLen : Fits w (ys.length + xs.length)) :
    ∃ y, ExecWithin w (revIntoCode hp src acc hd len cur zero one) x y (20 * xs.length + 2) ∧
      y.regs hp = x.regs hp + 3 * xs.length ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.list t) (xs.reverse ++ ys) (y.regs acc) ∧
      ListMapValid y.mem (P (y.regs hp) y.mem) (xs.reverse ++ ys) (y.regs acc) := by
  let targetHp := x.regs hp + 3 * xs.length
  let I : Data r → Prop := fun st =>
    ∃ (xs' ys' : List (t.denote S)),
      1 ≤ st.regs hp ∧ st.regs zero = 0 ∧ st.regs one = 1 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (st.regs hp) x.mem st.mem ∧
      st.regs hp + 3 * xs'.length = targetHp ∧
      ys'.length + xs'.length = ys.length + xs.length ∧
      xs'.reverse ++ ys' = xs.reverse ++ ys ∧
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
    have hsrcNe : st.regs src ≠ 0 := by simp only [Cond.Holds, hz'] at hcond; omega
    cases xs' with
    | nil => exact absurd (by generalize st.regs src = p at hsrc'; cases hsrc'; rfl) hsrcNe
    | cons a xs'' =>
      have hlenC : (a :: xs'').length = xs''.length + 1 := rfl
      obtain ⟨y, hy, hyhp, hyz, hyo, hext'', hsrc'', hacc'', hsrcP'', haccP'', -⟩ :=
        popCons_step (P := P) hPframe hp src acc hd len cur zero one hdist st hpos' hz' ho'
          hsrc' hacc' hsrcP' haccP' (by fits) (by fits)
      exact ⟨y, hy, ⟨xs'', a :: ys', by omega, hyz, hyo, hext'.trans_frontier hext'',
        by omega, by simp only [List.length_cons] at hlen' ⊢; omega,
        by simpa [List.reverse_cons, List.append_assoc] using hrev',
        hsrc'', hacc'', hsrcP'', haccP''⟩, by dsimp only [μ]; omega⟩
  have hI0 : I x := ⟨xs, ys, hpos, hzero, hone, PrefixFrame.refl le_rfl, rfl, rfl, rfl,
    hsrc, hacc, hsrcP, haccP⟩
  obtain ⟨y, hy, ⟨xs', ys', -, hyz, hyo, hext, hhp, -, hrev, hsrc', hacc', -, haccP'⟩, hstop⟩ :=
    ExecWithin.loop_invariant I μ hbody hI0
  have hxs0 := listRep_eq_nil_of_zero hsrc' (by simp only [Cond.Holds, hyz] at hstop; omega)
  subst hxs0
  have hmu : μ x * (18 + 2) + 2 ≤ 20 * xs.length + 2 := by dsimp only [μ, targetHp]; omega
  simp only [List.reverse_nil, List.nil_append] at hrev
  exact ⟨y, hy.mono hmu, by simpa [targetHp] using hhp, hyz, hyo, hext,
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
  have hfit1 : Fits w 1 := by fits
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
    loadInputList_init (w := w) hp dst idx hd len cur zero one hdist xs (by fits)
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
    have hlenDrop : (xs.drop (st.regs idx)).length + 1 ≤ xs.length := by
      rw [List.length_drop]; omega
    have hin1 := hin.1
    apply WP.exists_execWithin
    wram_exec
    refine WP.name fun s₁ hs₁ => ?_
    obtain ⟨s₂, heCons, hs₂hp, hext2, hrep2, -, -, hs₂regs⟩ := ValRep.allocCons_execWithin
      (BRep := BRep) (t := .nat) (xs := xs.drop (st.regs idx)) hp dst len cur zero one hd dst s₁
      (by wram_simp [hs₁, hhp_hd, hhp]; omega) hcur_o.symm hlen_o.symm hhp_cur hhp_len hdst_cur
      hdst_o hhp_dst.symm hhd_cur hhd_len hdst_cur hdst_len hlen_cur
      (by wram_simp [hs₁, hhd_z.symm, hz]) (by wram_simp [hs₁, hhd_o.symm, ho])
      (by wram_simp [hs₁, hhp_hd, hhp]; fits) (by fits)
      ⟨by wram_simp [hs₁, hmemIdx], hin.2 xs[m] (List.getElem_mem hmLt)⟩
      (by wram_simp [hs₁, hhp_hd, hdst_hd, hrep])
    have hs₂idx : s₂.regs idx = m + 1 := by
      rw [hs₂regs idx hhp_idx.symm hdst_idx.symm hidx_len hidx_cur, hs₁]; wram_simp [hidx_hd, hm]
    have hs₂z : s₂.regs zero = 0 := by
      rw [hs₂regs zero hhp_z.symm hdst_z.symm hlen_z.symm hcur_z.symm, hs₁]
      wram_simp [hhd_z.symm, hz]
    have hs₂o : s₂.regs one = 1 := by
      rw [hs₂regs one hhp_o.symm hdst_o.symm hlen_o.symm hcur_o.symm, hs₁]
      wram_simp [hhd_o.symm, ho]
    have hs₂hp' : s₂.regs hp = st.regs hp + 3 := by wram_simp [hs₂hp, hs₁, hhp_hd]
    refine WP.of_execWithin heCons ?_
    wram_exec [hs₂idx, hs₂o]
    refine ⟨⟨by wram_simp; omega, by wram_simp [hidx_z.symm, hs₂z],
      by wram_simp [hidx_o.symm, hs₂o], by wram_simp [hhp_idx, hs₂hp', hhp, hm]; omega,
      hext.trans_frontier (by wram_simp [hhp_idx, hs₁, hhp_hd] at hext2 ⊢; exact hext2), ?_⟩,
      by wram_simp; omega⟩
    wram_simp [hhp_idx, hdst_idx]
    rw [← List.cons_getElem_drop_succ (h := hmLt)]
    simpa only [hm] using hrep2
  have hI5 : I x₅ := ⟨by omega, hx₅z, hx₅o, by omega,
    hx₅hp ▸ hx₅mem ▸ PrefixFrame.refl le_rfl,
    by simpa only [hx₅idx, List.drop_length, hx₅dst, ValRep] using ListRep.nil⟩
  obtain ⟨y, hy, ⟨-, hyz, hyo, hyhp, -, hyrep⟩, hstop⟩ :=
    ExecWithin.loop_invariant I (fun st => st.regs idx) hbody hI5
  have hidx0 : y.regs idx = 0 := by simp only [Cond.Holds, hyz] at hstop; omega
  have htime : 5 + (x₅.regs idx * (17 + 2) + 2) ≤ 19 * xs.length + 7 := by omega
  exact ⟨y, (heInit.seq hy).mono htime, by omega, hyz, hyo, by simpa [hidx0] using hyrep⟩

end ListRoutines

end Cslib.Computability.CostedIR
