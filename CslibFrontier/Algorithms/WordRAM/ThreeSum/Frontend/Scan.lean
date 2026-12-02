/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Frontend.Select
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop

/-!
# Compact native frontend scans

Each pass reads both canonical keys and their full multiplicities. It appends only selected
keys to a disjoint destination. The singleton-zero arrays are written separately, so empty
input needs no exceptional semantics.

## Main definitions

* `Scan.program`: charged compact selection from the radix output.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Frontend.Scan

open Cslib.WordRAM Select

/-- Key pointer, count pointer and number of distinct keys. -/
abbrev keys : Fin 48 := 20
@[inherit_doc keys] abbrev counts : Fin 48 := 21
@[inherit_doc keys] abbrev len : Fin 48 := 22
/-- Output pointer, input cursor and output length. -/
abbrev dst : Fin 48 := 23
@[inherit_doc dst] abbrev idx : Fin 48 := 24
@[inherit_doc dst] abbrev out : Fin 48 := 25
/-- Address scratch. -/
abbrev addr : Fin 48 := 26

/-- Load one full key/count pair, compute its selection, optionally append, and advance. -/
def body : Code .standard 48 :=
  .seq (ram[ addr ← keys + idx; key ← *addr; addr ← counts + idx; count ← *addr ])
    (.seq Select.program (ram[
      if take = one then [ addr ← dst + out; *addr ← key; out ← out + one ]
        else [ addr ← addr ]; idx ← idx + one ]))

/-- Reset both cursors and scan all distinct keys. -/
def program : Code .standard 48 :=
  .seq (ram[ idx ← #0; out ← #0 ]) (.loop (.lt idx len) body)

/-- One charged compacting iteration. -/
theorem step {w : ℕ} (x : Data 48)
    (hz : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (h3 : x.regs three = 3) (h4 : x.regs four = 4) (h5 : x.regs five = 5)
    (hsmall : Fits w 5)
    (hkaddr : Fits w (x.regs keys + x.regs idx))
    (hcaddr : Fits w (x.regs counts + x.regs idx))
    (hdaddr : Fits w (x.regs dst + x.regs out))
    (hi : Fits w (x.regs idx + 1)) (ho : Fits w (x.regs out + 1))
    (hkey : Fits w (x.mem (x.regs keys + x.regs idx)))
    (habs : x.mem (x.regs keys + x.regs idx) / 2 ≤ 2 * x.regs magnitude)
    (hfit : Fits w (4 * x.regs magnitude + 2))
    (hdouble : Fits w (2 * x.mem (x.regs keys + x.regs idx))) :
    let p := (x.mem (x.regs keys + x.regs idx), x.mem (x.regs counts + x.regs idx))
    let k := Math.keep (x.regs magnitude) (x.regs beta) (x.regs beta')
      (x.regs digit) (x.regs mode) p
    ∃ y, ExecWithin w body x y 41 ∧
      y.regs idx = x.regs idx + 1 ∧ y.regs out = x.regs out + k.toNat ∧
      y.mem = (if k then Function.update x.mem (x.regs dst + x.regs out)
        (Math.value (x.regs mode) p.1) else x.mem) := by
  dsimp only
  have hv : Fits w (Math.value (x.regs mode) (x.mem (x.regs keys + x.regs idx))) := by
    dsimp only [Math.value, Math.twice]
    split_ifs
    · exact hdouble.of_le (Nat.sub_le _ _)
    · exact hkey
  refine WP.exists_execWithin ?_
  wram_exec [body]
  wram_call (Select.exec _ ..) framed [hz, h1, h2, h3, h4, h5] with v m ⟨hut, hyk, hym⟩
  wram_exec [hut, hyk, hym, h1, hv] <;>
  · wram_simp [hyk, hym]
    cases hk : Math.keep (x.regs magnitude) (x.regs beta) (x.regs beta')
      (x.regs digit) (x.regs mode)
      (x.mem (x.regs keys + x.regs idx), x.mem (x.regs counts + x.regs idx)) <;>
      simp_all

/-- Complete compact scan, with arbitrary old output/scratch memory and an exact memory frame.
The source key/count blocks precede the output; their contents and all caller registers that
the body does not write are retained. -/
theorem exec {w : ℕ} (rs : List (ℕ × ℕ)) (x : Data 48)
    (hn : x.regs len = rs.length)
    (hz : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (h3 : x.regs three = 3) (h4 : x.regs four = 4) (h5 : x.regs five = 5)
    (hk : Block.HoldsList (x.regs keys) (rs.map Prod.fst) x.mem)
    (hc : Block.HoldsList (x.regs counts) (rs.map Prod.snd) x.mem)
    (hkey : ∀ p ∈ rs, Fits w p.1)
    (habs : ∀ p ∈ rs, p.1 / 2 ≤ 2 * x.regs magnitude)
    (hdouble : ∀ p ∈ rs, Fits w (2 * p.1))
    (hfit : Fits w (4 * x.regs magnitude + 2)) (hsmall : Fits w 5)
    (hka : Fits w (x.regs keys + rs.length))
    (hca : Fits w (x.regs counts + rs.length))
    (hda : Fits w (x.regs dst + rs.length + 1))
    (hkd : x.regs keys + rs.length ≤ x.regs dst)
    (hcd : x.regs counts + rs.length ≤ x.regs dst) :
    ∃ y, ExecWithin w program x y (43 * rs.length + 4) ∧
      Block.HoldsList (x.regs dst)
        (Math.select (x.regs magnitude) (x.regs beta) (x.regs beta')
          (x.regs digit) (x.regs mode) rs) y.mem ∧
      y.regs out = (Math.select (x.regs magnitude) (x.regs beta) (x.regs beta')
          (x.regs digit) (x.regs mode) rs).length ∧
      Modifies (Block.mk (x.regs dst) rs.length).footprint x.mem y.mem ∧
      (∀ j, body.Preserves j → y.regs j = x.regs j) := by
  let selected (i : ℕ) := Math.select (x.regs magnitude) (x.regs beta) (x.regs beta')
    (x.regs digit) (x.regs mode) (rs.take i)
  have hselected (i : ℕ) : (selected i).length ≤ min i rs.length :=
    (Math.length_select_le _ _ _ _ _ _).trans_eq List.length_take
  refine WP.exists_execWithin ?_
  wram_exec [program]
  wram_fold (fun rest y =>
      y.regs idx + rest.length = rs.length ∧
      y.regs out = (selected (y.regs idx)).length ∧
      Block.HoldsList (x.regs dst) (selected (y.regs idx)) y.mem ∧
      Modifies (Block.mk (x.regs dst) rs.length).footprint x.mem y.mem)
    over (List.replicate rs.length ()) cost (fun _ => 41)
  case init =>
    wram_simp [selected, Math.select, List.take_zero, List.filter_nil, List.map_nil,
      List.length_nil, Block.holdsList_nil]
    exact ⟨List.length_replicate, Modifies.refl _ _⟩
  case exit => rintro v m ⟨hi, -⟩; omega
  case step =>
    rintro _ as v m ⟨hi, hout, hacc, hframe⟩
    have hilt : v idx < rs.length := by omega
    refine ⟨by omega, ?_⟩
    have hlow (a : ℕ) (ha : a < x.regs dst) : m a = x.mem a :=
      hframe a (by simp only [Block.mem_footprint, Block.Owns]; omega)
    have hgetk : m (x.regs keys + v idx) = rs[v idx].1 := by
      rw [hlow _ (by omega)]
      exact (hk.get _ (by simpa using hilt)).trans (List.getElem_map _)
    have hgetc : m (x.regs counts + v idx) = rs[v idx].2 := by
      rw [hlow _ (by omega)]
      exact (hc.get _ (by simpa using hilt)).trans (List.getElem_map _)
    have hu : v out ≤ v idx := hout ▸ (hselected _).trans (min_le_left _ _)
    wram_call (step _ (by wram_simp [hz]) (by wram_simp [h1]) (by wram_simp [h2])
        (by wram_simp [h3]) (by wram_simp [h4]) (by wram_simp [h5]) hsmall
        (by wram_simp; exact hka.of_le (by omega)) (by wram_simp; exact hca.of_le (by omega))
        (by wram_simp; fits) (by wram_simp; fits) (by wram_simp; fits)
        (by wram_simp [hgetk]; exact hkey _ (List.getElem_mem hilt))
        (by wram_simp [hgetk]; exact habs _ (List.getElem_mem hilt))
        (by wram_simp; exact hfit)
        (by wram_simp [hgetk]; exact hdouble _ (List.getElem_mem hilt)))
      with z ⟨hzi, hzo, hzm⟩
    wram_simp [hgetk, hgetc] at hzi hzo hzm
    let k := Math.keep (x.regs magnitude) (x.regs beta) (x.regs beta')
      (x.regs digit) (x.regs mode) rs[v idx]
    change z.regs out = v out + k.toNat at hzo
    change z.mem = (if k then Function.update m (x.regs dst + v out)
      (Math.value (x.regs mode) rs[v idx].1) else m) at hzm
    have hsuc : selected (v idx + 1) = selected (v idx) ++
        (if k then [Math.value (x.regs mode) rs[v idx].1] else []) := by
      simp only [selected, List.take_succ_eq_append_getElem hilt, Math.select, List.filter_append,
        List.map_append, List.filter_cons, List.filter_nil]
      split_ifs <;> rfl
    refine ⟨le_rfl, by omega, ?_, ?_, ?_⟩
    · rw [hzi, hsuc, List.length_append, hzo, hout]; cases k <;> simp
    · rw [hzi, hsuc, hzm]
      by_cases htake : k = true
      · simp only [htake, ↓reduceIte, hout]; exact hacc.append_one _
      · simpa only [htake, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hacc
    · intro a hnot
      have hne : a ≠ x.regs dst + v out := fun ha =>
        hnot (by simp only [Block.mem_footprint, Block.Owns]; omega)
      rw [hzm]
      split_ifs <;> simp only [Function.update_of_ne hne, hframe a hnot]
  case post =>
    rintro v m ⟨hi, hout, hacc, hframe⟩
    rw [hi] at hout hacc
    refine ⟨by simp only [List.map_const', List.sum_replicate, List.length_replicate,
        Nat.nsmul_eq_mul]; omega,
      by simpa only [selected, List.take_length] using hacc,
      by simpa only [selected, List.take_length] using hout, hframe, fun j hj => ?_⟩
    have hji : j ≠ idx := fun h => (by decide : ¬body.Preserves idx) (h ▸ hj)
    have hjo : j ≠ out := fun h => (by decide : ¬body.Preserves out) (h ▸ hj)
    rw [Data.havoc_regs_of_preserves hj]; wram_simp [hji, hjo]

end Cslib.Algorithms.WordRAM.ThreeSum.Frontend.Scan
