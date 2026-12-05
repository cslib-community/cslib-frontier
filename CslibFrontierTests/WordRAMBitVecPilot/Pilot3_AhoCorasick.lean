/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontierTests.WordRAMBitVecPilot.SymbolicExec
import CslibFrontier.Algorithms.WordRAM.AhoCorasick.Phase3Mem

/-!
# Pilot 3: Aho–Corasick Failure-Link Transition Step (`Phase4Step.lean`) under Syntactic `BitVec w`

Ports `CslibFrontier/Algorithms/WordRAM/AhoCorasick/Phase4Step.lean` (`exec_computeFailCond`,
`exec_failLoop`, `exec_stepCode`) against the **exact same** pure trie/BFS models (`Input`,
`PTrie`, `PBFS`, `nextMove`, `IsNode`) from `Phase3Mem`.

## What this pilot measures (Arithmetic / 2D Matrix Indexing / Pure `ℕ` Graph Model)

Unlike Pilot 1 (bitwise/div/mod) and Pilot 2 (mixed bitwise + memory), Aho–Corasick Phase 4 uses
almost exclusively `*` and `+` for 2D array indexing (`trieBase + rState * sigma + r5`) against a
pure `ℕ` graph/automaton specification (`PTrie`, `PBFS`). This represents the hardest / most common
pattern (~80% of `cslib-frontier`'s 436 `wram_exec` files).

* **Automation finding:** Without `OfNatBridge` in `bv_wram_simps`, `exec_computeFailCond` bloated
  from 16 proof lines to 62; with `OfNatBridge`, it drops to 27 lines (including 7 lines of local
  `Code.Preserves` proofs), `failHop` and `finalStep` match the original 3-line `wram_exec` shape.
* **Residual friction:** `+` and `*` still require overflow checks; reading `T.trie u c` from
  memory needs `T.trie u c < 2 ^ w`; loop invariants carry `.toNat` projections; and conditional
  `bv_toNat_ofNat_of_lt` invokes `omega` over `hlo` unless operand bounds are pre-cached (`5.15s`
  vs `3.11s` original).
-/

namespace CslibFrontierTests.WordRAMBitVecPilot.Pilot3_AhoCorasick

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.Algorithms.WordRAM.AhoCorasick (Input PTrie PBFS layout_order wordBound_eq_outBase)

/-! ## Registers and Code (identical instruction-for-instruction to `AhoCorasick/Code.lean`) -/

abbrev sigma : Fin 26 := 0
abbrev trieBase : Fin 26 := 7
abbrev failBase : Fin 26 := 9
abbrev zero : Fin 26 := 16
abbrev one : Fin 26 := 17
abbrev rState : Fin 26 := 18
abbrev r1 : Fin 26 := 19
abbrev r2 : Fin 26 := 20
abbrev r3 : Fin 26 := 21
abbrev r5 : Fin 26 := 23
abbrev r6 : Fin 26 := 24
abbrev r7 : Fin 26 := 25

def computeFailCond : Code standardSignature 26 :=
  .seq (.op (.const r7 0))
    (.branch (.lt zero rState)
      (.seq
        (.seq (.op (.bin .mul r6 rState sigma))
          (.seq (.op (.bin .add r6 r6 r5))
            (.seq (.op (.bin .add r6 trieBase r6))
              (.op (.load r6 r6)))))
        (.branch (.lt zero r6)
          (.op (.const r7 0))
          (.op (.const r7 1))))
      (.op (.const r7 0)))

def failHop : Code standardSignature 26 :=
  .seq (.op (.bin .add r6 failBase rState)) (.op (.load rState r6))

def finalStep : Code standardSignature 26 :=
  .seq (.op (.bin .mul r6 rState sigma))
    (.seq (.op (.bin .add r6 r6 r5))
      (.seq (.op (.bin .add r6 trieBase r6))
        (.op (.load rState r6))))

def stepCode : Code standardSignature 26 :=
  .seq computeFailCond
    (.seq (.loop (.lt zero r7) (.seq failHop computeFailCond)) finalStep)

/-! ## Layout and memory invariants under `BitVec w` -/

/-- Pinned read-only layout registers (subset needed by Phase 4). -/
structure LayoutInv (inp : Input) {w : ℕ} (x : Data w 26) : Prop where
  h_sigma : x.regs sigma = BitVec.ofNat w inp.alphabetSize
  h_trieBase : x.regs trieBase = BitVec.ofNat w inp.trieBase
  h_failBase : x.regs failBase = BitVec.ofNat w inp.failBase
  h_zero : x.regs zero = 0
  h_one : x.regs one = BitVec.ofNat w 1

theorem LayoutInv.of_preserves {inp : Input} {w T : ℕ} {c : Code standardSignature 26}
    {x y : Data w 26} (hL : LayoutInv inp x) (he : ExecWithin .totalNat w c x y T)
    (hs : c.Preserves sigma) (ht : c.Preserves trieBase) (hf : c.Preserves failBase)
    (hz : c.Preserves zero) (ho : c.Preserves one) : LayoutInv inp y :=
  ⟨(he.regs_eq hs).trans hL.h_sigma, (he.regs_eq ht).trans hL.h_trieBase,
    (he.regs_eq hf).trans hL.h_failBase, (he.regs_eq hz).trans hL.h_zero,
    (he.regs_eq ho).trans hL.h_one⟩

/-- Memory invariant for trie and failure tables on `BitVec w → BitVec w`. -/
structure BFSMem (inp : Input) (T : PTrie) (B : PBFS) {w : ℕ}
    (mem : BitVec w → BitVec w) : Prop where
  trie_cell : ∀ u < inp.maxS, ∀ c < inp.alphabetSize,
    mem (BitVec.ofNat w (inp.trieBase + u * inp.alphabetSize + c)) = BitVec.ofNat w (T.trie u c)
  fail_cell : ∀ u < inp.maxS,
    mem (BitVec.ofNat w (inp.failBase + u)) = BitVec.ofNat w (B.fail u)

/-! ## Helper arithmetic bounds -/

private theorem lt_of_le_outBase {inp : Input} {w v : ℕ} (hw : inp.wordBound < 2 ^ w)
    (hv : v ≤ inp.outBase) : v < 2 ^ w := by
  have := wordBound_eq_outBase inp; omega

private theorem alphabetSize_lt_two_pow {inp : Input} {w : ℕ} (hw : inp.wordBound < 2 ^ w) :
    inp.alphabetSize < 2 ^ w := by
  have hlo := layout_order inp
  have hmul : inp.alphabetSize ≤ inp.maxS * inp.alphabetSize :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact lt_of_le_outBase hw (by omega)

private theorem matrix_cell_bounds {inp : Input} {w base u c : ℕ} (hw : inp.wordBound < 2 ^ w)
    (hu : u < inp.maxS) (hc : c < inp.alphabetSize)
    (hbase : base + inp.maxS * inp.alphabetSize ≤ inp.outBase) :
    u * inp.alphabetSize < 2 ^ w ∧ u * inp.alphabetSize + c < 2 ^ w ∧
      base + (u * inp.alphabetSize + c) < 2 ^ w := by
  have hoff_lt : u * inp.alphabetSize + c < inp.maxS * inp.alphabetSize :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hc
  have hcell := lt_of_le_outBase hw ((Nat.add_lt_add_left hoff_lt base).le.trans hbase)
  exact ⟨by omega, by omega, hcell⟩

/-! ## Ported Phase 4 theorems -/

private theorem exec_computeFailCond (inp : Input) (w : ℕ) (hw : inp.wordBound < 2 ^ w)
    {T : PTrie} {B : PBFS} {x : Data w 26}
    (hL : LayoutInv inp x) (hM : BFSMem inp T B x.mem)
    (hu : (x.regs rState).toNat < inp.maxS) (ha : (x.regs r5).toNat < inp.alphabetSize)
    (htrie_lt : T.trie (x.regs rState).toNat (x.regs r5).toNat < 2 ^ w) :
    ∃ y, ExecWithin .totalNat w computeFailCond x y 9 ∧
      LayoutInv inp y ∧
      y.mem = x.mem ∧
      y.regs rState = x.regs rState ∧
      y.regs r1 = x.regs r1 ∧
      y.regs r2 = x.regs r2 ∧
      y.regs r3 = x.regs r3 ∧
      y.regs r5 = x.regs r5 ∧
      y.regs r7 =
        BitVec.ofNat w (if 0 < (x.regs rState).toNat ∧
          T.trie (x.regs rState).toNat (x.regs r5).toNat = 0 then 1 else 0) := by
  have hlo := layout_order inp
  have hwb := wordBound_eq_outBase inp
  have hf1 : 1 < 2 ^ w := lt_of_le_outBase hw (by omega)
  have hsig_lt : inp.alphabetSize < 2 ^ w := alphabetSize_lt_two_pow hw
  obtain ⟨hf_m, hf_a, hf_t⟩ := matrix_cell_bounds (base := inp.trieBase) hw hu ha (by lia)
  have ht_read : x.mem (BitVec.ofNat w (inp.trieBase +
      ((x.regs rState).toNat * inp.alphabetSize + (x.regs r5).toNat))) =
      BitVec.ofNat w (T.trie (x.regs rState).toNat (x.regs r5).toNat) := by
    rw [← Nat.add_assoc]; exact hM.trie_cell _ hu _ ha
  have hpres : ∀ r : Fin 26, r = sigma ∨ r = trieBase ∨ r = failBase ∨ r = zero ∨ r = one →
      computeFailCond.Preserves r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [computeFailCond, Code.Preserves]
  refine (WP.exists_execWithin ?_).imp fun y ⟨he, hy⟩ =>
    ⟨he, hL.of_preserves he (hpres _ (Or.inl rfl)) (hpres _ (Or.inr (Or.inl rfl)))
      (hpres _ (Or.inr (Or.inr (Or.inl rfl)))) (hpres _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (hpres _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), hy⟩
  unfold computeFailCond
  by_cases hupos : 0 < (x.regs rState).toNat
  · bv_wram_exec [hL.h_sigma, hL.h_trieBase, hL.h_zero, hupos, ht_read, hf1, hf_m, hf_a, hf_t]
    all_goals exact ⟨by bv_wram_simp, by bv_wram_simp, by bv_wram_simp, by bv_wram_simp,
      by bv_wram_simp, by bv_wram_simp, by bv_wram_simp; split_ifs <;> first | rfl | omega⟩
  · bv_wram_exec [hL.h_zero, hupos]
    exact ⟨by bv_wram_simp, by bv_wram_simp, by bv_wram_simp, by bv_wram_simp,
      by bv_wram_simp, by bv_wram_simp, by bv_wram_simp; simp [hupos]⟩

private theorem exec_failLoop (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : inp.wordBound < 2 ^ w) :
    ∀ (d : ℕ) (x : Data w 26),
      LayoutInv inp x →
      BFSMem inp inp.trie inp.bfs x.mem →
      (x.regs rState).toNat < inp.trie.numStates →
      inp.trie.depth (x.regs rState).toNat = d →
      (x.regs r5).toNat < inp.alphabetSize →
      x.regs r7 = BitVec.ofNat w
        (if 0 < (x.regs rState).toNat ∧
          inp.trie.trie (x.regs rState).toNat (x.regs r5).toNat = 0 then 1 else 0) →
      ∃ y, ∃ u_exit < inp.trie.numStates,
        ExecWithin .totalNat w (.loop (.lt zero r7) (.seq failHop computeFailCond))
          x y (13 * (d - inp.trie.depth u_exit) + 2) ∧
        LayoutInv inp y ∧
        y.mem = x.mem ∧
        y.regs rState = BitVec.ofNat w u_exit ∧
        inp.trie.depth u_exit ≤ d ∧
        ¬(0 < u_exit ∧ inp.trie.trie u_exit (x.regs r5).toNat = 0) ∧
        nextMove inp.patterns (inp.trie.strOf u_exit) (x.regs r5).toNat =
          nextMove inp.patterns (inp.trie.strOf (x.regs rState).toNat) (x.regs r5).toNat ∧
        y.regs r1 = x.regs r1 ∧
        y.regs r2 = x.regs r2 ∧
        y.regs r3 = x.regs r3 ∧
        y.regs r5 = x.regs r5 := by
  intro d
  obtain ⟨hT, hT_maxS, _, _, _⟩ := inp.trie_spec hvalid
  have hchar := inp.char_iff hvalid
  have hB := inp.bfs_spec hvalid
  have hlo := layout_order inp
  have hwb := wordBound_eq_outBase inp
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hL hM hu_lt hd_eq ha_lt hr7
    set u := (x.regs rState).toNat
    set c := (x.regs r5).toNat
    by_cases hgo : 0 < u ∧ inp.trie.trie u c = 0
    · obtain ⟨hupos, ht0⟩ := hgo
      have hc : (Cond.lt zero r7).Holds x := by
        bv_wram_simp [Cond.holds_lt, hL.h_zero, hr7, hupos, ht0]; decide
      obtain ⟨hfu_lt, hfu_str, hfu_depth⟩ := hB.fail_spec u hu_lt hupos
      have hu_maxS : u < inp.maxS := lt_of_lt_of_le hu_lt hT_maxS
      have hfu_maxS : inp.bfs.fail u < inp.maxS := lt_of_lt_of_le hfu_lt hT_maxS
      have hfu_w : inp.bfs.fail u < 2 ^ w := lt_of_le_outBase hw (by omega)
      have hf_read : x.mem (BitVec.ofNat w (inp.failBase + (x.regs rState).toNat)) =
          BitVec.ofNat w (inp.bfs.fail u) := hM.fail_cell u hu_maxS
      have hhop : ∃ x₁, ExecWithin .totalNat w failHop x x₁ 2 ∧
          x₁.regs rState = BitVec.ofNat w (inp.bfs.fail u) ∧
          x₁.regs r1 = x.regs r1 ∧ x₁.regs r2 = x.regs r2 ∧ x₁.regs r3 = x.regs r3 ∧
          x₁.regs r5 = x.regs r5 ∧ x₁.mem = x.mem := WP.exists_execWithin <| by
        unfold failHop
        bv_wram_exec [hL.h_failBase, hf_read]
        exact ⟨by bv_wram_simp, by bv_wram_simp, by bv_wram_simp, by bv_wram_simp,
          by bv_wram_simp, by bv_wram_simp⟩
      obtain ⟨x₁, he_hop, hs1, h11, h21, h31, h51, hm1⟩ := hhop
      have hs1_nat : (x₁.regs rState).toNat = inp.bfs.fail u := by
        rw [hs1, bv_toNat_ofNat_of_lt hfu_w]
      have h51_nat : (x₁.regs r5).toNat = c := congrArg BitVec.toNat h51
      have hL₁ : LayoutInv inp x₁ :=
        hL.of_preserves he_hop
          (by simp +decide [failHop, Code.Preserves])
          (by simp +decide [failHop, Code.Preserves])
          (by simp +decide [failHop, Code.Preserves])
          (by simp +decide [failHop, Code.Preserves])
          (by simp +decide [failHop, Code.Preserves])
      have htrie_fu_lt : inp.trie.trie (x₁.regs rState).toNat (x₁.regs r5).toNat < 2 ^ w := by
        rw [hs1_nat, h51_nat]
        have := hT.trie_lt (inp.bfs.fail u) hfu_lt c ha_lt
        exact lt_of_le_outBase hw (by omega)
      obtain ⟨x₂, he_cond, hL₂, hm2, hs2, h12, h22, h32, h52, hr7_2⟩ :=
        exec_computeFailCond inp w hw hL₁ (hm1 ▸ hM) (hs1_nat ▸ hfu_maxS) (h51_nat ▸ ha_lt)
          htrie_fu_lt
      have hs2_nat : (x₂.regs rState).toNat = inp.bfs.fail u := by
        rw [hs2, hs1_nat]
      have h52_nat : (x₂.regs r5).toNat = c := by rw [h52, h51_nat]
      have hfu_d_lt : inp.trie.depth (inp.bfs.fail u) < d := by rwa [← hd_eq]
      obtain ⟨y, u_exit, hu_ex_lt, he_tl, hLy, hmy, hsy, hd_ex, hstop_ex, hnm_ex,
        h1y, h2y, h3y, h5y⟩ :=
        ih (inp.trie.depth (inp.bfs.fail u)) hfu_d_lt x₂ hL₂ (hm2 ▸ hm1 ▸ hM)
          (hs2_nat ▸ hfu_lt) (by rw [hs2_nat]) (h52_nat ▸ ha_lt)
          (by rw [hs2_nat, h52_nat, ← hs1_nat, ← h51_nat]; exact hr7_2)
      rw [h52_nat] at hstop_ex hnm_ex
      rw [hs2_nat] at hnm_ex
      have hnot_node : ¬IsNode inp.patterns (inp.trie.strOf u ++ [c]) :=
        fun his => absurd ((hchar u hu_lt c ha_lt).1 his) (by omega)
      have hnm_step :
          nextMove inp.patterns (inp.trie.strOf u) c =
            nextMove inp.patterns (inp.trie.strOf (inp.bfs.fail u)) c :=
        hfu_str ▸ nextMove_of_not_isNode hnot_node (hT.str_ne_nil u hupos hu_lt)
      refine ⟨y, u_exit, hu_ex_lt,
        (ExecWithin.loop_iter hc (he_hop.seq he_cond) he_tl).mono (by omega),
        hLy, hmy.trans (hm2.trans hm1), hsy, by omega, hstop_ex, hnm_ex.trans hnm_step.symm,
        h1y.trans (h12.trans h11), h2y.trans (h22.trans h21),
        h3y.trans (h32.trans h31), h5y.trans (h52.trans h51)⟩
    · have hstop : ¬(Cond.lt zero r7).Holds x := by
        simp only [Cond.holds_lt, hL.h_zero, hr7, hgo, ↓reduceIte]; exact BitVec.lt_irrefl _
      have hru : x.regs rState = BitVec.ofNat w u := by
        apply BitVec.eq_of_toNat_eq; rw [bv_toNat_ofNat_of_lt (x.regs rState).isLt]
      exact ⟨x, u, hu_lt,
        (ExecWithin.loop_exit hstop).mono (by rw [hd_eq, Nat.sub_self]),
        hL, rfl, hru, le_of_eq hd_eq, hgo, rfl, rfl, rfl, rfl, rfl⟩

/-- Full port of `AhoCorasick.exec_stepCode` proving the exact same amortized bound against
`PTrie` / `PBFS` / `nextMove`. -/
theorem exec_stepCode (inp : Input) (w : ℕ) (hvalid : inp.Valid)
    (hw : inp.wordBound < 2 ^ w) (x : Data w 26)
    (hL : LayoutInv inp x)
    (hM : BFSMem inp inp.trie inp.bfs x.mem)
    (hu_lt : (x.regs rState).toNat < inp.trie.numStates)
    (ha_lt : (x.regs r5).toNat < inp.alphabetSize) :
    ∃ y, ∃ u' < inp.trie.numStates,
      ExecWithin .totalNat w stepCode x y
        (13 * (inp.trie.depth (x.regs rState).toNat + 1 - inp.trie.depth u') + 15) ∧
      LayoutInv inp y ∧
      y.mem = x.mem ∧
      y.regs rState = BitVec.ofNat w u' ∧
      inp.trie.strOf u' =
        nextMove inp.patterns (inp.trie.strOf (x.regs rState).toNat) (x.regs r5).toNat ∧
      inp.trie.depth u' ≤ inp.trie.depth (x.regs rState).toNat + 1 ∧
      y.regs r1 = x.regs r1 ∧
      y.regs r2 = x.regs r2 ∧
      y.regs r3 = x.regs r3 ∧
      y.regs r5 = x.regs r5 := by
  obtain ⟨hT, hT_maxS, hnode, _, _⟩ := inp.trie_spec hvalid
  have hchar := inp.char_iff hvalid
  have hlo := layout_order inp
  have htrie0_lt : inp.trie.trie (x.regs rState).toNat (x.regs r5).toNat < 2 ^ w := by
    have := hT.trie_lt _ hu_lt _ ha_lt; exact lt_of_le_outBase hw (by omega)
  obtain ⟨x₁, he_c0, hL₁, hm1, hs1, h11, h21, h31, h51, hr7_1⟩ :=
    exec_computeFailCond inp w hw hL hM (lt_of_lt_of_le hu_lt hT_maxS) ha_lt htrie0_lt
  obtain ⟨x₂, u_ex, hu_ex_lt, he_fl, hL₂, hm2, hs2, hd_ex, hstop_ex, hnm_ex,
    h12, h22, h32, h52⟩ :=
    exec_failLoop inp w hvalid hw (inp.trie.depth (x.regs rState).toNat) x₁ hL₁ (hm1 ▸ hM)
      (by rw [hs1]; exact hu_lt) (by rw [hs1]) (by rw [h51]; exact ha_lt)
      (by rw [hs1, h51]; exact hr7_1)
  rw [h51] at hstop_ex
  rw [h51, hs1] at hnm_ex
  have hwb := wordBound_eq_outBase inp
  set a := (x.regs r5).toNat
  set u' := inp.trie.trie u_ex a
  have hu'_lt : u' < inp.trie.numStates := hT.trie_lt u_ex hu_ex_lt a ha_lt
  have hu_ex_maxS : u_ex < inp.maxS := lt_of_lt_of_le hu_ex_lt hT_maxS
  have hsig_lt : inp.alphabetSize < 2 ^ w := alphabetSize_lt_two_pow hw
  have ht_read : x₂.mem (BitVec.ofNat w (inp.trieBase + (u_ex * inp.alphabetSize + a))) =
      BitVec.ofNat w u' := by
    rw [hm2, hm1, ← Nat.add_assoc]; exact hM.trie_cell u_ex hu_ex_maxS a ha_lt
  obtain ⟨hf_m, hf_a, hf_t⟩ :=
    matrix_cell_bounds (base := inp.trieBase) hw hu_ex_maxS ha_lt (by lia)
  obtain ⟨y, he_fin, hsy, h1y, h2y, h3y, h5y, hmy⟩ :
      ∃ y, ExecWithin .totalNat w finalStep x₂ y 4 ∧
        y.regs rState = BitVec.ofNat w u' ∧ y.regs r1 = x₂.regs r1 ∧ y.regs r2 = x₂.regs r2 ∧
        y.regs r3 = x₂.regs r3 ∧ y.regs r5 = x₂.regs r5 ∧ y.mem = x₂.mem :=
    WP.exists_execWithin <| by
      unfold finalStep
      bv_wram_exec [hL₂.h_sigma, hL₂.h_trieBase, hs2, h52, h51, ht_read, a, hf_m, hf_a, hf_t]
      exact ⟨by bv_wram_simp, by bv_wram_simp, by bv_wram_simp, by bv_wram_simp,
        by bv_wram_simp, by bv_wram_simp⟩
  have hLy : LayoutInv inp y :=
    hL₂.of_preserves he_fin
      (by simp +decide [finalStep, Code.Preserves])
      (by simp +decide [finalStep, Code.Preserves])
      (by simp +decide [finalStep, Code.Preserves])
      (by simp +decide [finalStep, Code.Preserves])
      (by simp +decide [finalStep, Code.Preserves])
  obtain ⟨hu'_str, hu'_depth⟩ :
      inp.trie.strOf u' = nextMove inp.patterns (inp.trie.strOf u_ex) a ∧
        inp.trie.depth u' ≤ inp.trie.depth u_ex + 1 := by
    rcases hT.trie_spec u_ex hu_ex_lt a ha_lt with h0 | ⟨_, hstr⟩
    · obtain rfl : u_ex = 0 := by omega
      have hnot_node : ¬IsNode inp.patterns ([] ++ [a]) := fun his =>
        absurd ((hchar 0 hT.one_le a ha_lt).1 (by rwa [hT.str_zero])) (by omega)
      simp only [u', h0, hT.str_zero, hT.depth_zero,
        nextMove_of_not_isNode_of_eq_nil hnot_node rfl, Nat.zero_le, and_self]
    · refine ⟨hstr.trans (nextMove_of_isNode (hstr ▸ hnode u' hu'_lt)).symm, ?_⟩
      rw [hT.depth_eq u' hu'_lt, hstr, List.length_append, List.length_singleton,
        ← hT.depth_eq u_ex hu_ex_lt]
  exact ⟨y, u', hu'_lt, (he_c0.seq (he_fl.seq he_fin)).mono (by omega),
    hLy, hmy.trans (hm2.trans hm1), hsy, hu'_str.trans hnm_ex, by omega,
    h1y.trans (h12.trans h11), h2y.trans (h22.trans h21),
    h3y.trans (h32.trans h31), h5y.trans (h52.trans h51)⟩

end CslibFrontierTests.WordRAMBitVecPilot.Pilot3_AhoCorasick
