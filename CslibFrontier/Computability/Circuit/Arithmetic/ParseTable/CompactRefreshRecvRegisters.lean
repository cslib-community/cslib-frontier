/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactRefreshRegisters
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftReceivedWidths

/-!
# Compact registers of a refresh map

A refresh of a numbered binary level `L` (`RefreshNumbering`) restores each port `v` of the
refreshed level with a grouped port map. A compact head computes the data of that map with a
register program (`Recipe.CompactReg`). `RefreshNumbering.emitRefreshHidRegs` emits the
registers of the hidden word at `v`; this module emits the remaining ones, reading the widths of
the old darts (`midReg`) and the refresh words of the region of `v` (`refWordReg`) from registers
that are already in the program:

* the number of copies of the region, and the grid direction of each of its ties;
* the restored width of each of the `d₀ + d₀` oriented half-wires at `v`, and its offset in the
  received word;
* the offset of each tie segment of the outgoing and of the incoming external bundle at `v`: the
  offset of the bundle in the received word plus the widths of the old darts before the segment.

The outgoing external bundle is the half-wire `.inl (slots (.inl ()))` and the incoming one is
`.inr (slots (.inl ()))`. The number of emitted registers depends only on `p` and `d₀`, and every
emitted instruction is `CompactReg.Bounded` once the registers it reads are.

## Main definitions

* `RefreshNumbering.RefreshRecvRegs`: the emitted registers and the extended program.
* `RefreshNumbering.emitRefreshRecvRegs`: emit the copy count, tie directions, restored widths,
  received offsets and bundle tie offsets of a restored port.
* `RefreshNumbering.refreshRecvRegCount`: the number of registers it appends
  (`RefreshNumbering.emitRefreshRecvRegs_length`).

## Main results

* `RefreshNumbering.emitRefreshRecvRegs_bounded`: the emitted instructions and the returned
  registers are bounded.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap BundlePlan.NativeRegionAdmission

variable {D : Type} {n p r d₀ pad : ℕ} (L : Level n (2 ^ p) (p + r))
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v)
  (slots : Slot D pad ≃ Fin d₀)

/-- The registers emitted for the refresh map of a restored port with `2 ^ p` slots and `d₀`
restored slots, and the extended program. -/
structure RefreshRecvRegs (p d₀ : ℕ) where
  /-- The number of copies of the region. -/
  copiesR : ℕ
  /-- The grid direction of each tie of the region, in `tieEnum` order. -/
  dirRegs : Fin (tieEnum (2 ^ p)).length → ℕ
  /-- The restored width of each oriented half-wire. -/
  restoredW : Fin (d₀ + d₀) → ℕ
  /-- The offset of each oriented half-wire in the received word. -/
  recvOff : Fin (d₀ + d₀) → ℕ
  /-- The received offset of each tie segment of the outgoing external bundle. -/
  outTieOff : Fin (2 ^ p) → ℕ
  /-- The received offset of each tie segment of the incoming external bundle. -/
  incTieOff : Fin (2 ^ p) → ℕ
  /-- The program after these registers. -/
  prog : List CompactReg

/-- The instruction computing the restored width of the oriented half-wire `s` at `v`, given the
register `copiesR` holding the number of copies of the region. An external bundle sums the
registers `midReg` of its old darts; an expander slot adds `power` times the number of copies to
its index word, held in register `refWordReg`; a padding slot is `0`. -/
@[expose] def refreshRestoredReg (power copiesR : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (s : Fin (d₀ + d₀)) : CompactReg :=
  match (output L ports hn nl slots).edges.symm
      ((L.refresh ports hn nl slots).halfArc v (finSumFinEquiv.symm s)) with
  | (vp, .inl ()) => .sum (List.ofFn fun k : Fin (2 ^ p) => midReg ((input L).edges.symm (vp, k)))
  | ((_, pIdx), .inr (.inl dir)) => .linear copiesR power (refWordReg pIdx dir)
  | (_, .inr (.inr _)) => .const 0

/-- The number of registers `emitRefreshRecvRegs` appends: the copy count, the tie directions,
the restored widths and received offsets of the `d₀ + d₀` half-wires, and the tie offsets of the
two external bundles. -/
@[expose] def refreshRecvRegCount (p d₀ : ℕ) : ℕ :=
  1 + (tieEnum (2 ^ p)).length + (d₀ + d₀) + (d₀ + d₀) + 2 ^ p + 2 ^ p

variable (res power : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
  (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
  (prog : List CompactReg)

/-- Emit the registers of the refresh map of the restored port `v`, where `midReg` gives the
register holding the width of each old dart and `refWordReg` the register holding each refresh
word of the region of `v`: the number of copies of the region, the grid direction of each tie,
the restored width and the received offset of each oriented half-wire, and the received offset of
each tie segment of the outgoing and of the incoming external bundle. -/
@[expose] def emitRefreshRecvRegs : RefreshRecvRegs p d₀ :=
  let here := (output L ports hn nl slots).nodes.symm v
  let r6 := emitRegionCopies L res power here.1 midReg prog
  let r7 := emitFinRegs
    (fun idx : Fin (tieEnum (2 ^ p)).length =>
      .gridDir (midReg (planTieArc L here.1 ((tieEnum (2 ^ p))[idx]))) r6.1 power) r6.2
  let r8 := emitFinRegs (refreshRestoredReg L ports hn nl slots power r6.1 v midReg refWordReg)
    r7.2
  let r9 := emitFinRegs
    (fun s : Fin (d₀ + d₀) =>
      .sum (List.ofFn fun i : Fin s.val => r8.1 (Fin.castLE s.isLt.le i))) r8.2
  let r10 := emitFinRegs
    (fun j : Fin (2 ^ p) =>
      .sum (r9.1 (finSumFinEquiv (.inl (slots (.inl ())))) ::
        List.ofFn fun j' : Fin j.val =>
          midReg ((input L).edges.symm (here, Fin.castLE j.isLt.le j')))) r9.2
  let r11 := emitFinRegs
    (fun j : Fin (2 ^ p) =>
      let idx := (arrival L ((base L).symm here)).symm j
      .sum (r9.1 (finSumFinEquiv (.inr (slots (.inl ())))) ::
        List.ofFn fun j' : Fin idx.val =>
          midReg ((input L).edges.symm ((base L).symm here, Fin.castLE idx.isLt.le j'))))
    r10.2
  ⟨r6.1, r7.1, r8.1, r9.1, r10.1, r11.1, r11.2⟩

/-- `emitRefreshRecvRegs` only appends to the program. -/
theorem emitRefreshRecvRegs_prefix :
    prog <+: (emitRefreshRecvRegs L ports hn nl slots res power v midReg refWordReg prog).prog := by
  simp only [emitRefreshRecvRegs, emitRegionCopies, emitReg, emitFinRegs, List.append_assoc]
  exact List.prefix_append ..

/-- `emitRefreshRecvRegs` appends `refreshRecvRegCount p d₀` registers. -/
theorem emitRefreshRecvRegs_length :
    (emitRefreshRecvRegs L ports hn nl slots res power v midReg refWordReg prog).prog.length =
      prog.length + refreshRecvRegCount p d₀ := by
  unfold emitRefreshRecvRegs emitRegionCopies refreshRecvRegCount
  simp only [emitFinRegs_length, emitReg, List.length_append, List.length_singleton]
  ring

/-- The restored-width registers lie inside the extended program. -/
theorem emitRefreshRecvRegs_restoredW_lt (s : Fin (d₀ + d₀)) :
    (emitRefreshRecvRegs L ports hn nl slots res power v midReg refWordReg prog).restoredW s <
      (emitRefreshRecvRegs L ports hn nl slots res power v midReg refWordReg prog).prog.length := by
  simp only [emitRefreshRecvRegs, emitFinRegs, List.length_append, List.length_ofFn]
  omega

/-- Appending the refresh-map instructions to a bounded program keeps it bounded, and the
returned registers are at most `M`, when the registers of the old darts incident to the region of
`v` are at most `M`, the refresh-word registers `refWordReg k d` with `k` the port of `v` or
`ports.neighbor k d` the port of `v` are at most `M`, the number of ties and `d₀ + d₀ - 1` are
at most `L'`, `res * power` and `power` are at most `M`, and the emitted registers, which lie
below `prog.length + refreshRecvRegCount p d₀`, are at most `M`. -/
theorem emitRefreshRecvRegs_bounded {M L' B : ℕ} (hp : ∀ g ∈ prog, g.Bounded M L' B)
    (hmid : ∀ a ∈ incidentArcs L {((output L ports hn nl slots).nodes.symm v).1}, midReg a ≤ M)
    (href : ∀ k d, (k = ((output L ports hn nl slots).nodes.symm v).2 ∨
      ports.neighbor k d = ((output L ports hn nl slots).nodes.symm v).2) → refWordReg k d ≤ M)
    (hties : (tieEnum (2 ^ p)).length ≤ L')
    (hwires : d₀ + d₀ ≤ L' + 1) (hcop : res * power ≤ M) (hpow : power ≤ M)
    (hM : prog.length + refreshRecvRegCount p d₀ ≤ M + 1) :
    let rcv := emitRefreshRecvRegs L ports hn nl slots res power v midReg refWordReg prog
    (∀ g ∈ rcv.prog, g.Bounded M L' B) ∧ rcv.copiesR ≤ M ∧ (∀ i, rcv.dirRegs i ≤ M) ∧
      (∀ s, rcv.restoredW s ≤ M) ∧ (∀ s, rcv.recvOff s ≤ M) ∧ (∀ j, rcv.outTieOff j ≤ M) ∧
      ∀ j, rcv.incTieOff j ≤ M := by
  have hl11 := (emitRefreshRecvRegs_length L ports hn nl slots res power v midReg refWordReg
    prog).trans_le hM
  unfold emitRefreshRecvRegs at hl11 ⊢
  extract_lets here r6 r7 r8 r9 r10 r11 at hl11
  have hL : 2 ^ p ≤ L' := by
    refine le_trans ?_ hties
    simp only [tieEnum, List.length_ofFn]
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos p)).trans (Nat.le_mul_of_pos_left _ two_pos)
  have hle {q : List CompactReg} {i : ℕ} (hi : i < q.length) (hq : q <+: r11.2) : i ≤ M :=
    Nat.lt_succ_iff.mp (hi.trans_le (hq.length_le.trans hl11))
  have h10 : r10.2 <+: r11.2 := emitFinRegs_prefix ..
  have h9 : r9.2 <+: r11.2 := (emitFinRegs_prefix ..).trans h10
  have h8 : r8.2 <+: r11.2 := (emitFinRegs_prefix ..).trans h9
  have h7 : r7.2 <+: r11.2 := (emitFinRegs_prefix ..).trans h8
  have h6 : r6.2 <+: r11.2 := (emitFinRegs_prefix ..).trans h7
  have hcopies : r6.1 ≤ M := hle (emitReg_lt ..) h6
  have hrest (s) : r8.1 s ≤ M := hle (emitFinRegs_lt ..) h8
  have hoff (s) : r9.1 s ≤ M := hle (emitFinRegs_lt ..) h9
  have hinc {vp : (Fin n × BitString r) × Fin (2 ^ p)} (hv : vp = here ∨ base L vp = here)
      (k : Fin (2 ^ p)) : midReg ((input L).edges.symm (vp, k)) ≤ M :=
    hmid _ (by
      simp only [incidentArcs, Set.mem_ofPred_eq, Equiv.apply_symm_apply, Set.mem_singleton_iff]
      exact hv.imp (congrArg Prod.fst) (congrArg Prod.fst))
  have hp7 : ∀ g ∈ r7.2, g.Bounded M L' B := emitFinRegs_bounded _ _
    (emitRegionCopies_bounded L res power here.1 midReg prog hp
      (fun a => hmid _ (demandOrder_symm_mem_incidentArcs L here.1 a)) hties hcop)
    fun idx => ⟨hmid _ (demandOrder_symm_mem_incidentArcs L here.1 _), hcopies, hpow⟩
  have hp8 : ∀ g ∈ r8.2, g.Bounded M L' B := emitFinRegs_bounded _ _ hp7 fun s => by
    have hv := halfArc_incident L ports hn nl slots v (finSumFinEquiv.symm s)
    unfold refreshRestoredReg
    dsimp only at hv ⊢
    cases ha : (output L ports hn nl slots).edges.symm
      ((L.refresh ports hn nl slots).halfArc v (finSumFinEquiv.symm s)) with
    | mk vp sl =>
      rw [ha] at hv
      rcases sl with ⟨⟩ | dir | _
      · exact .sum_ofFn hL (hinc hv)
      · refine ⟨hcopies, hpow, href _ _ ?_⟩
        rcases hv with h | h
        · exact .inl (congrArg Prod.snd h)
        · exact .inr (by
            simpa [PortRefresh.route, RotationMap.neighbor_def] using congrArg Prod.snd h)
      · exact Nat.zero_le _
  have hp9 : ∀ g ∈ r9.2, g.Bounded M L' B := emitFinRegs_bounded _ _ hp8 fun s =>
    .sum_ofFn (by have := s.isLt; omega) fun _ => hrest _
  have hp10 : ∀ g ∈ r10.2, g.Bounded M L' B := emitFinRegs_bounded _ _ hp9 fun j =>
    .sum_cons_ofFn (j.isLt.trans_le hL) (hoff _) fun _ => hinc (.inl rfl) _
  refine ⟨emitFinRegs_bounded _ _ hp10 fun j =>
    .sum_cons_ofFn (((arrival L ((base L).symm here)).symm j).isLt.trans_le hL) (hoff _)
      fun _ => hinc (.inr (Equiv.apply_symm_apply ..)) _,
    hcopies, fun i => hle (emitFinRegs_lt ..) h7, hrest, hoff,
    fun j => hle (emitFinRegs_lt ..) h10, fun j => hle (emitFinRegs_lt ..) (List.prefix_refl _)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
