/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.HashChainAuth
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Tests for Lamport Hash-Chain (S/KEY) and TESLA Broadcast Authentication

Executable `decide` checks, anti-replay and short-cycle witnesses, `ProbComp` preimage-inversion
reduction checks, and TESLA completeness, security dichotomy, and late-packet forgery boundaries for
`Cslib.Crypto.Protocols.HashChainAuth`:

1. **S/KEY single-step, multi-skip, and multi-step completeness (`hStep11`):**
   `authenticateSeq` walks `initState hStep11 0 5` down to `⟨0, 5⟩`, while `verifyNext_otp`,
   `verifySkip_otp`, `advanceNext`, `advanceSkip`, and `DecidableEq (VerifierState _)` match by
   `decide`.
2. **Anti-replay and short-cycle counterexample (`hStep11` vs `hCycle7`):**
   `ChainAcyclic hStep11 0 9` blocks replaying consumed tokens or the root anchor via
   `not_verifySkip_replay`, whereas `hCycle7` (`0 → 1 → 2 → 3 → 1`) preserves prefix acyclicity
   up to `n = 3` yet allows replaying both the anchor and previously spent tokens.
3. **Deterministic and `ProbComp` preimage reductions:**
   `preimage_of_verifySkip` and `probComp_verifySkip_le_preimage` on a concrete coin-flipping
   `ProbComp (ZMod 11)` forger (`(2 : ℝ≥0∞)⁻¹`).
4. **TESLA completeness, forgery dichotomy, and late-packet forgery:**
   honest broadcast authentication (`teslaAuthenticate_makePacket`), injective-chain MAC reduction
   (`tesla_of_injective`), non-injective second-preimage witness (`hCycle7`), and late-packet
   rejection (`tesla_late_packet_rejected`) contrasted with post-disclosure message forgery.
-/

namespace CslibFrontierTests.Crypto.Protocols.HashChainAuth

open Cslib
open Cslib.Crypto.Protocols.HashChainAuth
open scoped ENNReal

public section

/-- Bijective `10`-cycle transition `x ↦ 2 * x + 1` on `ZMod 11` (`0 → 1 → 3 → 7 → 4 → 9 → 8 → 6
→ 2 → 5 → 0`). -/
@[expose] def hStep11 (x : ZMod 11) : ZMod 11 :=
  2 * x + 1

/-- Non-injective transition on `ZMod 7` with prefix `0 → 1 → 2 → 3` and cycle `3 → 1`. -/
@[expose] def hCycle7 (x : ZMod 7) : ZMod 7 :=
  if x = 3 then 1 else x + 1

/-- Concrete MAC over `ZMod 11`. -/
@[expose] def mac11 (k m : ZMod 11) : ZMod 11 :=
  k * m + 3

/-- Concrete MAC over `ZMod 7`. -/
@[expose] def mac7 (k m : ZMod 7) : ZMod 7 :=
  2 * k + m

/-- TESLA key-disclosure schedule `i ↦ 10 * i`. -/
@[expose] def discloseSch (i : ℕ) : ℕ :=
  10 * i

/-- Coin-flipping `ProbComp (ZMod 11)` forger outputting `otp hStep11 0 5 3` on heads and `0` on
tails. -/
@[expose] noncomputable def forgerProg11 : ProbComp (ZMod 11) :=
  (fun b : Fin 2 => if b.val = 0 then otp hStep11 0 5 3 else 0) <$> ProbComp.unifFin 1

/-- S/KEY single-step, multi-skip, and 5-step completeness over `ZMod 11`, exercising
`VerifierState` `DecidableEq`, `initState`, `advanceNext`, `advanceSkip`, and `authenticateSeq`. -/
theorem skey_completeness_and_state_decide :
    initState hStep11 0 5 = ⟨anchor hStep11 0 5, 0⟩ ∧
      anchor hStep11 0 5 = (9 : ZMod 11) ∧
      verifyNext hStep11 (initState hStep11 0 5) (otp hStep11 0 5 1) = true ∧
      advanceNext (otp hStep11 0 5 1) (initState hStep11 0 5) = ⟨4, 1⟩ ∧
      verifySkip hStep11 ⟨otp hStep11 0 5 1, 1⟩ 3 (otp hStep11 0 5 4) = true ∧
      advanceSkip 3 (otp hStep11 0 5 4) ⟨otp hStep11 0 5 1, 1⟩ = ⟨1, 4⟩ ∧
      authenticateSeq hStep11 (initState hStep11 0 5)
          ((List.range 5).map fun k => otp hStep11 0 5 (k + 1)) =
        some ⟨0, 5⟩ := by
  refine ⟨rfl, by decide,
    verifyNext_otp hStep11 0 (n := 5) (s := 0) (by decide),
    by decide,
    verifySkip_otp hStep11 0 (n := 5) (s := 1) (skip := 3) (by decide) (by decide),
    by decide,
    ?_⟩
  simpa only [initState, anchor, otp, Nat.zero_add, Nat.sub_self, chain,
    Function.iterate_zero_apply] using authenticateSeq_otp hStep11 0 5 5 0 (by decide)

/-- Anti-replay under `ChainAcyclic hStep11 0 9` contrasted with short-cycle replay on `hCycle7`
(`0 → 1 → 2 → 3 → 1`). -/
theorem antiReplay_and_cycle_counterexample_decide :
    ChainAcyclic hStep11 0 9 ∧
      verifySkip hStep11 ⟨otp hStep11 0 5 3, 3⟩ 2 (otp hStep11 0 5 2) = false ∧
      verifySkip hStep11 ⟨otp hStep11 0 5 2, 2⟩ 1 (otp hStep11 0 5 0) = false ∧
      ChainAcyclic hCycle7 0 3 ∧
      verifySkip hCycle7 ⟨otp hCycle7 0 3 0, 0⟩ 3 (otp hCycle7 0 3 0) = true ∧
      verifySkip hCycle7 ⟨otp hCycle7 0 3 2, 2⟩ 2 (otp hCycle7 0 3 1) = true := by
  have hacyc11 : ChainAcyclic hStep11 0 9 := by
    have hfin : ∀ a b : Fin 10, a.val < b.val →
        chain hStep11 0 a.val ≠ chain hStep11 0 b.val := by
      decide
    intro a b hab hbm
    exact hfin ⟨a, by omega⟩ ⟨b, Nat.lt_succ_of_le hbm⟩ hab
  have hacyc7 : ChainAcyclic hCycle7 0 3 := by
    have hfin : ∀ a b : Fin 4, a.val < b.val →
        chain hCycle7 0 a.val ≠ chain hCycle7 0 b.val := by
      decide
    intro a b hab hbm
    exact hfin ⟨a, by omega⟩ ⟨b, Nat.lt_succ_of_le hbm⟩ hab
  refine ⟨hacyc11,
    not_verifySkip_replay hStep11 0 (n := 5) (m := 9) (s := 3) (i' := 2) (skip := 2)
      (by decide) (by decide) (by decide) hacyc11,
    not_verifySkip_replay hStep11 0 (n := 5) (m := 9) (s := 2) (i' := 0) (skip := 1)
      (by decide) (by decide) (by decide) hacyc11,
    hacyc7, by decide, by decide⟩

/-- Deterministic preimage extraction (`preimage_of_verifySkip`) and randomized `ProbComp`
reduction (`probComp_verifySkip_le_preimage`) with exact `(2 : ℝ≥0∞)⁻¹` success probability. -/
theorem preimage_reduction_and_probComp_bound :
    hStep11 (hStep11^[3 - 1] (otp hStep11 0 5 4)) = otp hStep11 0 5 1 ∧
      ((PMF.pure (otp hStep11 0 5 4)).map (verifySkip hStep11 ⟨otp hStep11 0 5 1, 1⟩ 3)) true ≤
        (((PMF.pure (otp hStep11 0 5 4)).map (hStep11^[3 - 1])).map fun w =>
          decide (hStep11 w = otp hStep11 0 5 1)) true ∧
      (ProbComp.eval (verifySkip hStep11 ⟨otp hStep11 0 5 0, 0⟩ 3 <$> forgerProg11)) true =
        (2 : ℝ≥0∞)⁻¹ ∧
      (ProbComp.eval (verifySkip hStep11 ⟨otp hStep11 0 5 0, 0⟩ 3 <$> forgerProg11)) true ≤
        (ProbComp.eval
          ((fun w => decide (hStep11 w = otp hStep11 0 5 0)) <$>
            (hStep11^[3 - 1] <$> forgerProg11))) true := by
  have hdet :
      hStep11 (hStep11^[3 - 1] (otp hStep11 0 5 4)) = otp hStep11 0 5 1 :=
    (preimage_of_verifySkip hStep11 ⟨otp hStep11 0 5 1, 1⟩ 3 (otp hStep11 0 5 4)
      (verifySkip_otp hStep11 0 (n := 5) (s := 1) (skip := 3) (by decide) (by decide))).right
  have hmap :
      ProbComp.eval (verifySkip hStep11 ⟨otp hStep11 0 5 0, 0⟩ 3 <$> forgerProg11) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin 2)).map (fun b : Fin 2 =>
          verifySkip hStep11 ⟨otp hStep11 0 5 0, 0⟩ 3
            (if b.val = 0 then otp hStep11 0 5 3 else 0)) := by
    rw [ProbComp.eval_map, forgerProg11, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_comp]
    rfl
  have hlhs :
      (ProbComp.eval (verifySkip hStep11 ⟨otp hStep11 0 5 0, 0⟩ 3 <$> forgerProg11)) true =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [hmap, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
    have h0 :
        verifySkip hStep11 ⟨otp hStep11 0 5 0, 0⟩ 3 (otp hStep11 0 5 3) = true := by
      decide
    have h1 : verifySkip hStep11 ⟨otp hStep11 0 5 0, 0⟩ 3 0 = false := by
      decide
    simp only [Fin.val_zero, ↓reduceIte, h0, Fin.val_one, Nat.one_ne_zero, h1,
      Bool.true_eq_false, add_zero, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fin]
    norm_num
  exact ⟨hdet,
    pmf_map_verifySkip_le_preimage hStep11 ⟨otp hStep11 0 5 1, 1⟩ 3 (PMF.pure (otp hStep11 0 5 4)),
    hlhs,
    probComp_verifySkip_le_preimage hStep11 ⟨otp hStep11 0 5 0, 0⟩ 3 forgerProg11⟩

/-- TESLA completeness (`teslaAuthenticate_makePacket`), injective-chain reduction
(`tesla_of_injective`), non-injective second-preimage witness (`hCycle7`), and late-packet
rejection contrasted with post-disclosure forgery (`t ≥ discloseSch 4`). -/
theorem tesla_completeness_dichotomy_and_late_forgery :
    teslaAuthenticate hStep11 mac11 discloseSch 1 (otp hStep11 0 5 1) 35
        (teslaMakePacket mac11 4 (otp hStep11 0 5 4) 6) (otp hStep11 0 5 4) = true ∧
      teslaMakePacket mac11 4 (otp hStep11 0 5 4) 6 = ⟨4, 6, 9⟩ ∧
      teslaBufferOk discloseSch 35 (teslaMakePacket mac11 4 (otp hStep11 0 5 4) 6) = true ∧
      teslaBufferOk discloseSch 40 (teslaMakePacket mac11 4 (otp hStep11 0 5 4) 9) = false ∧
      (∀ (pkt : Packet (ZMod 11) (ZMod 11)) (k : ZMod 11), pkt.interval ≤ 5 →
        teslaAuthenticate hStep11 mac11 discloseSch 1 (otp hStep11 0 5 1) 35 pkt k = true →
        mac11 (otp hStep11 0 5 pkt.interval) pkt.msg = pkt.tag) ∧
      ((3 : ZMod 7) ≠ otp hCycle7 0 2 2 ∧
        hCycle7 3 = otp hCycle7 0 2 1 ∧
        teslaAuthenticate hCycle7 mac7 discloseSch 0 (otp hCycle7 0 2 0) 15
          (teslaMakePacket mac7 2 3 5) 3 = true ∧
        ∃ m < 2, hCycle7^[m] (3 : ZMod 7) ≠ otp hCycle7 0 2 (2 - m) ∧
          hCycle7 (hCycle7^[m] 3) = otp hCycle7 0 2 (2 - m - 1)) ∧
      teslaAuthenticate hStep11 mac11 discloseSch 1 (otp hStep11 0 5 1) 40
          (teslaMakePacket mac11 4 (otp hStep11 0 5 4) 9) (otp hStep11 0 5 4) = false ∧
      (teslaVerifyKey hStep11 1 (otp hStep11 0 5 1) 4 (otp hStep11 0 5 4) &&
        decide (mac11 (otp hStep11 0 5 4) (teslaMakePacket mac11 4 (otp hStep11 0 5 4) 9).msg =
          (teslaMakePacket mac11 4 (otp hStep11 0 5 4) 9).tag)) = true := by
  have hinj11 : Function.Injective hStep11 := by
    intro a b hab
    have hfin : ∀ x y : ZMod 11, hStep11 x = hStep11 y → x = y := by decide
    exact hfin a b hab
  have hcol : ∃ m < 2, hCycle7^[m] (3 : ZMod 7) ≠ otp hCycle7 0 2 (2 - m) ∧
      hCycle7 (hCycle7^[m] 3) = otp hCycle7 0 2 (2 - m - 1) := by
    have hdiv := tesla_forgery_dichotomy hCycle7 mac7 discloseSch 0 (n := 2) (j := 0)
      (arrivalTime := 15) (teslaMakePacket mac7 2 3 5) 3 (by decide) (by decide)
    rcases hdiv.right with hmac | ⟨_, _, hcol⟩
    · exact absurd hmac (by decide)
    · exact hcol
  refine ⟨teslaAuthenticate_makePacket hStep11 mac11 discloseSch 0 (n := 5) (j := 1)
      (interval := 4) (arrivalTime := 35) (by decide) (by decide) (by decide) 6,
    by decide, by decide, by decide,
    fun pkt k hle hauth =>
      match tesla_of_injective hStep11 hinj11 mac11 discloseSch 0 pkt k hle hauth with
      | ⟨_, _, hmac⟩ => hmac,
    ⟨by decide, by decide, by decide, hcol⟩,
    tesla_late_packet_rejected hStep11 mac11 discloseSch 1 (otp hStep11 0 5 1)
      (teslaMakePacket mac11 4 (otp hStep11 0 5 4) 9) (otp hStep11 0 5 4) (by decide),
    by decide⟩

end

end CslibFrontierTests.Crypto.Protocols.HashChainAuth
