/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.ECK.Defs
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.DiscreteLog
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop1
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3State
import CslibFrontier.Crypto.Protocols.AKE.ECK.Lazy
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.Negligible

/-!
# Extended Canetti–Krawczyk (eCK) authenticated key exchange security proof

Re-exports the multi-session `CKFresh` and `ECKFresh` predicates, separation theorems, active
single-session-pair eCK security game, `splitDH` protocol, and certified 4-slot DDH reduction
`splitDHToDDH` from `CslibFrontier.Crypto.Protocols.AKE.ECK.Defs`, and proves the concrete eCK
advantage bound `eckAdvantage_splitDH_le` and asymptotic security theorem `eckSecure_splitDH` from
`F.toPrimeOrderGroupFamily.DDH setup`.

Mathematical background context: R. Canetti and H. Krawczyk, *Analysis of Key-Exchange Protocols
and Their Use for Building Secure Channels*, EUROCRYPT 2001; B. LaMacchia, K. Lauter, and
A. Mityagin, *Stronger Security of Authenticated Key Exchange*, ProvSec 2007; compare
[BonehShoup2023], §21.9, pp. 885–888.

## Main results

* `Cslib.Crypto.Protocols.AKE.eckAdvantage_splitDH_le`: concrete eCK advantage bound
  `≤ ∑ slot : Fin 4, Adv_DDH(splitDHToDDH F slot adversary) + 16 / 2 ^ n`.
* `Cslib.Crypto.Protocols.AKE.eckSecure_splitDH`: asymptotic `ECKSecure` of `splitDH F` from
  `F.toPrimeOrderGroupFamily.DDH setup`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6, Definition 10.8, pp. 410–411) and
  Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Exact per-slot coupling between `eckPreChallenger` (with presampled exponents) and
`eckSimLazyHandler` (with `dW = if ideal then uniform else pure (α * β)`). -/
private theorem eckPreChallenger_couple_lazy (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (slot : Fin 4) (e0 e1 e2 e3 e4 e5 : ℕ) (α β : ZMod (F.order d))
    (ideal : Bool) (prog : ProbOracleComp (fun _ : ECKOp × List Bool => List Bool) Bool) :
    let ex := eckSlotExps slot α.val β.val e0 e1 e2 e3 e4 e5
    let dU := PMF.uniformOfFintype (ZMod (F.order d))
    let dW := if ideal then dU else PMF.pure (α * β)
    (ProbOracleComp.runWith
      (eckPreChallenger F d ex.a₁ ex.a₂ ex.b₁ ex.b₂
        (PMF.pure (ex.x₁, ex.x₂)) (PMF.pure (ex.y₁, ex.y₂)) dU ideal) prog {}).map
        (fun out => out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot)) =
    (ProbOracleComp.runWith
      (eckSimLazyHandler F n d slot (F.encode d (α • F.generator d))
        (F.encode d (β • F.generator d)) e0 e1 e2 e3 e4 e5 dW) prog {}).map
        (fun out => out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
          (eckSlot out.2.st == slot)) := by
  intro ex dU dW
  let Fp := F.toPrimeOrderGroupFamily
  let uW := F.encode d (α • F.generator d)
  let vW := F.encode d (β • F.generator d)
  let c0 : ECKSimCtx Fp := ⟨n, d, slot, uW, vW, [], e0, e1, e2, e3, e4, e5⟩
  let h1 := eckPreChallenger F d ex.a₁ ex.a₂ ex.b₁ ex.b₂
    (PMF.pure (ex.x₁, ex.x₂)) (PMF.pure (ex.y₁, ex.y₂)) dU ideal
  let h2 := eckSimLazyHandler F n d slot uW vW e0 e1 e2 e3 e4 e5 dW
  let post1 (out : Bool × ECKState) : Bool :=
    out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot)
  let post2 (out : Bool × ECKSimState) : Bool :=
    out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
      (eckSlot out.2.st == slot)
  let dead1 (s : ECKState) : Prop :=
    (s.aliceInit = true → s.aliceShare = eckCtxShareA Fp c0) ∧
    (s.bobResponded = true → s.bobShare = eckCtxShareB Fp c0) ∧
    match slot with
    | ⟨0, _⟩ => s.corruptA = true ∨ s.corruptB = true
    | ⟨1, _⟩ => s.corruptB = true ∨ s.ephRevealA = true ∨
        (s.tested = true ∧ s.testRole = .right ∧ s.bobResponded = true ∧
          s.bobPeerShare ≠ eckCtxShareA Fp c0)
    | ⟨2, _⟩ => s.corruptA = true ∨ s.ephRevealB = true ∨
        (s.tested = true ∧ s.testRole = .left ∧ s.aliceFinished = true ∧
          s.alicePeerShare ≠ eckCtxShareB Fp c0)
    | ⟨3, _⟩ => s.ephRevealA = true ∨ s.ephRevealB = true ∨
        (s.tested = true ∧ s.testRole = .left ∧ s.aliceFinished = true ∧
          s.alicePeerShare ≠ eckCtxShareB Fp c0) ∨
        (s.tested = true ∧ s.testRole = .right ∧ s.bobResponded = true ∧
          s.bobPeerShare ≠ eckCtxShareA Fp c0)
  let dead2 (ds : ECKSimState) : Prop := ds.aborted = true
  let rel (s : ECKState) (ds : ECKSimState) : Prop :=
    ds.aborted = false ∧
    s.aliceInit = ds.st.aliceInit ∧ s.aliceFinished = ds.st.aliceFinished ∧
    s.aliceShare = ds.st.aliceShare ∧ s.alicePeerShare = ds.st.alicePeerShare ∧
    s.bobResponded = ds.st.bobResponded ∧ s.bobPeerShare = ds.st.bobPeerShare ∧
    s.bobShare = ds.st.bobShare ∧
    s.corruptA = ds.st.corruptA ∧ s.corruptB = ds.st.corruptB ∧
    s.ephRevealA = ds.st.ephRevealA ∧ s.ephRevealB = ds.st.ephRevealB ∧
    s.tested = ds.st.tested ∧ s.testRole = ds.st.testRole ∧
    (s.aliceInit = true → s.aliceShare = eckCtxShareA Fp c0 ∧
      s.aliceEph = encECKExpPair ⟨ex.x₁, ex.x₂⟩ ∧
      ((slot = 0 ∨ slot = 2) → ds.st.aliceEph = s.aliceEph)) ∧
    (s.bobResponded = true → s.bobShare = eckCtxShareB Fp c0 ∧
      s.bobEph = encECKExpPair ⟨ex.y₁, ex.y₂⟩ ∧
      ((slot = 0 ∨ slot = 1) → ds.st.bobEph = s.bobEph) ∧
      F.isElem (d, (decECKSharePair.decode s.bobPeerShare).fst) = true ∧
      F.isElem (d, (decECKSharePair.decode s.bobPeerShare).snd) = true ∧
      s.bobKey = combineFour Fp d
        (F.smul (d, ex.b₁, F.smul (d, ex.a₁, F.encode d (F.generator d))))
        (F.smul (d, ex.b₂, (decECKSharePair.decode s.bobPeerShare).fst))
        (F.smul (d, ex.y₁, F.smul (d, ex.a₂, F.encode d (F.generator d))))
        (F.smul (d, ex.y₂, (decECKSharePair.decode s.bobPeerShare).snd))) ∧
    (s.aliceFinished = true →
      F.isElem (d, (decECKSharePair.decode s.alicePeerShare).fst) = true ∧
      F.isElem (d, (decECKSharePair.decode s.alicePeerShare).snd) = true ∧
      s.aliceKey = combineFour Fp d
        (F.smul (d, ex.a₁, F.smul (d, ex.b₁, F.encode d (F.generator d))))
        (F.smul (d, ex.x₁, F.smul (d, ex.b₂, F.encode d (F.generator d))))
        (F.smul (d, ex.a₂, (decECKSharePair.decode s.alicePeerShare).fst))
        (F.smul (d, ex.x₂, (decECKSharePair.decode s.alicePeerShare).snd)))
  have hPkEq :
      encECKSharePair ⟨F.smul (d, ex.a₁, F.encode d (F.generator d)),
        F.smul (d, ex.a₂, F.encode d (F.generator d))⟩ = eckCtxPkA Fp c0 ∧
      encECKSharePair ⟨F.smul (d, ex.b₁, F.encode d (F.generator d)),
        F.smul (d, ex.b₂, F.encode d (F.generator d))⟩ = eckCtxPkB Fp c0 ∧
      encECKSharePair ⟨F.smul (d, ex.x₁, F.encode d (F.generator d)),
        F.smul (d, ex.x₂, F.encode d (F.generator d))⟩ = eckCtxShareA Fp c0 ∧
      encECKSharePair ⟨F.smul (d, ex.y₁, F.encode d (F.generator d)),
        F.smul (d, ex.y₂, F.encode d (F.generator d))⟩ = eckCtxShareB Fp c0 := by
    fin_cases slot
    all_goals
      simp only [Fp, ex, eckSlotExps, eckCtxPkA, eckCtxPkB, eckCtxShareA, eckCtxShareB, c0, uW, vW,
        F.smul_encode, ZMod.natCast_zmod_val]
      exact ⟨rfl, rfl, rfl, rfl⟩
  have hH1Mono (q : ECKOp × List Bool) (s : ECKState)
      (hShA : s.aliceInit = true → s.aliceShare = eckCtxShareA Fp c0)
      (hShB : s.bobResponded = true → s.bobShare = eckCtxShareB Fp c0)
      (a : List Bool) (s' : ECKState) (hm : (a, s') ∈ (h1 q s).support) :
      (s'.aliceInit = true → s'.aliceShare = eckCtxShareA Fp c0) ∧
      (s'.bobResponded = true → s'.bobShare = eckCtxShareB Fp c0) ∧
      (s.corruptA = true → s'.corruptA = true) ∧ (s.corruptB = true → s'.corruptB = true) ∧
      (s.ephRevealA = true → s'.ephRevealA = true) ∧
      (s.ephRevealB = true → s'.ephRevealB = true) ∧
      (s.tested = true → s'.tested = true ∧ s'.testRole = s.testRole) ∧
      (s.aliceFinished = true → s'.aliceFinished = true ∧ s'.alicePeerShare = s.alicePeerShare) ∧
      (s.bobResponded = true → s'.bobResponded = true ∧ s'.bobPeerShare = s.bobPeerShare) := by
    rcases q with ⟨op, req⟩
    cases op <;> simp only [h1, eckPreChallenger] at hm
    · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
      exact ⟨hShA, hShB, id, id, id, id, fun ht => ⟨ht, rfl⟩,
        fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩
    · split_ifs at hm
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
        exact ⟨hShA, hShB, id, id, id, id, fun ht => ⟨ht, rfl⟩,
          fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩
      · simp only [PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩
        exact ⟨fun _ => hPkEq.2.2.1, hShB, id, id, id, id, fun ht => ⟨ht, rfl⟩,
          fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩
    · split_ifs at hm with hbr hv
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
        exact ⟨hShA, hShB, id, id, id, id, fun ht => ⟨ht, rfl⟩,
          fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩
      · simp only [PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩
        exact ⟨hShA, fun _ => hPkEq.2.2.2, id, id, id, id, fun ht => ⟨ht, rfl⟩,
          fun h => ⟨h, rfl⟩, fun hb => (hbr hb).elim⟩
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
        exact ⟨hShA, hShB, id, id, id, id, fun ht => ⟨ht, rfl⟩,
          fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩
    · split_ifs at hm with hg hv
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
        exact ⟨hShA, hShB, id, id, id, id, fun ht => ⟨ht, rfl⟩,
          fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
        have hnf : s.aliceFinished = false := by cases hf : s.aliceFinished <;> simp_all
        exact ⟨hShA, hShB, id, id, id, id, fun ht => ⟨ht, rfl⟩,
          fun hf => (Bool.false_ne_true (hnf.symm.trans hf)).elim, fun h => ⟨h, rfl⟩⟩
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
        exact ⟨hShA, hShB, id, id, id, id, fun ht => ⟨ht, rfl⟩,
          fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩
    · cases hro : decRole.decode req <;>
        (simp only [hro, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
         exact ⟨hShA, hShB, fun h => by first | rfl | exact h,
           fun h => by first | rfl | exact h, id, id, fun ht => ⟨ht, rfl⟩,
           fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩)
    · cases hro : decRole.decode req <;>
        (simp only [hro] at hm; split_ifs at hm <;>
          (simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
           exact ⟨hShA, hShB, id, id, fun h => by first | rfl | exact h,
             fun h => by first | rfl | exact h, fun ht => ⟨ht, rfl⟩,
             fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩))
    · by_cases hst : s.tested = true
      · rw [ite_eq_left hst] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
        exact ⟨hShA, hShB, id, id, id, id, fun ht => ⟨ht, rfl⟩,
          fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩
      · rw [ite_eq_right hst] at hm
        cases hro : decRole.decode req <;>
          (simp only [hro] at hm; split_ifs at hm
           all_goals first
             | (simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
                exact ⟨hShA, hShB, id, id, id, id, fun ht => (hst ht).elim,
                  fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩)
             | (rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
                exact ⟨hShA, hShB, id, id, id, id, fun ht => (hst ht).elim,
                  fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩))
  have hRealKeyA (s : ECKState)
      (hKey : s.aliceKey = combineFour Fp d
        (F.smul (d, ex.a₁, F.smul (d, ex.b₁, F.encode d (F.generator d))))
        (F.smul (d, ex.x₁, F.smul (d, ex.b₂, F.encode d (F.generator d))))
        (F.smul (d, ex.a₂, (decECKSharePair.decode s.alicePeerShare).fst))
        (F.smul (d, ex.x₂, (decECKSharePair.decode s.alicePeerShare).snd)))
      (hMatch : (slot = 2 ∨ slot = 3) → s.alicePeerShare = eckCtxShareB Fp c0) :
      s.aliceKey = eckCtxAliceKey Fp
        ⟨n, d, slot, uW, vW, F.encode d ((α * β) • F.generator d), e0, e1, e2, e3, e4, e5⟩
        (decECKSharePair.decode s.alicePeerShare) := by
    have hFin4 : ((0 : Fin 4) == 0) = true ∧ ((1 : Fin 4) == 0) = false ∧
        ((1 : Fin 4) == 1) = true ∧ ((2 : Fin 4) == 0) = false ∧ ((2 : Fin 4) == 1) = false ∧
        ((2 : Fin 4) == 2) = true ∧ ((3 : Fin 4) == 0) = false ∧ ((3 : Fin 4) == 1) = false ∧
        ((3 : Fin 4) == 2) = false := by decide
    have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by fin_cases slot <;> simp
    rw [hKey]
    rcases hsl with rfl | rfl | rfl | rfl
    · simp only [Fp, ex, eckSlotExps, eckCtxAliceKey, hFin4, ↓reduceIte, F.smul_encode,
        ZMod.natCast_zmod_val, smul_smul, mul_comm]
    · simp only [Fp, ex, eckSlotExps, eckCtxAliceKey, hFin4, Bool.false_eq_true, ↓reduceIte,
        F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
    · have hm := hMatch (Or.inl rfl)
      simp only [Fp, hm, eckCtxShareB, c0, hFin4, Bool.false_eq_true, ↓reduceIte,
        decECKSharePair.decode_enc, ex, eckSlotExps, eckCtxAliceKey, vW, F.smul_encode,
        ZMod.natCast_zmod_val, smul_smul, mul_comm]
    · have hm := hMatch (Or.inr rfl)
      simp only [Fp, hm, eckCtxShareB, c0, hFin4, Bool.false_eq_true, ↓reduceIte,
        decECKSharePair.decode_enc, ex, eckSlotExps, eckCtxAliceKey, vW, F.smul_encode,
        ZMod.natCast_zmod_val, smul_smul, mul_comm]
  have hRealKeyB (s : ECKState)
      (hKey : s.bobKey = combineFour Fp d
        (F.smul (d, ex.b₁, F.smul (d, ex.a₁, F.encode d (F.generator d))))
        (F.smul (d, ex.b₂, (decECKSharePair.decode s.bobPeerShare).fst))
        (F.smul (d, ex.y₁, F.smul (d, ex.a₂, F.encode d (F.generator d))))
        (F.smul (d, ex.y₂, (decECKSharePair.decode s.bobPeerShare).snd)))
      (hMatch : (slot = 1 ∨ slot = 3) → s.bobPeerShare = eckCtxShareA Fp c0) :
      s.bobKey = eckCtxBobKey Fp
        ⟨n, d, slot, uW, vW, F.encode d ((α * β) • F.generator d), e0, e1, e2, e3, e4, e5⟩
        (decECKSharePair.decode s.bobPeerShare) := by
    have hFin4 : ((0 : Fin 4) == 0) = true ∧ ((1 : Fin 4) == 0) = false ∧
        ((1 : Fin 4) == 1) = true ∧ ((2 : Fin 4) == 0) = false ∧ ((2 : Fin 4) == 1) = false ∧
        ((2 : Fin 4) == 2) = true ∧ ((3 : Fin 4) == 0) = false ∧ ((3 : Fin 4) == 1) = false ∧
        ((3 : Fin 4) == 2) = false := by decide
    have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by fin_cases slot <;> simp
    rw [hKey]
    rcases hsl with rfl | rfl | rfl | rfl
    · simp only [Fp, ex, eckSlotExps, eckCtxBobKey, hFin4, ↓reduceIte, F.smul_encode,
        ZMod.natCast_zmod_val, smul_smul, mul_comm]
    · have hm := hMatch (Or.inl rfl)
      simp only [Fp, hm, eckCtxShareA, c0, hFin4, Bool.false_eq_true, ↓reduceIte,
        decECKSharePair.decode_enc, ex, eckSlotExps, eckCtxBobKey, uW, F.smul_encode,
        ZMod.natCast_zmod_val, smul_smul, mul_comm]
    · simp only [Fp, ex, eckSlotExps, eckCtxBobKey, hFin4, Bool.false_eq_true, ↓reduceIte,
        F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm]
    · have hm := hMatch (Or.inr rfl)
      simp only [Fp, hm, eckCtxShareA, c0, hFin4, Bool.false_eq_true, ↓reduceIte,
        decECKSharePair.decode_enc, ex, eckSlotExps, eckCtxBobKey, uW, F.smul_encode,
        ZMod.natCast_zmod_val, smul_smul, mul_comm]
  refine runWith_map_eq_of_rel_dead h1 h2 rel dead1 dead2 post1 post2 ?_ ?_ ?_ ?_ ?_ ?_
    prog {} {} ?_
  · intro b s ds hr
    obtain ⟨h0, h1, h2, h4, h5, h6, h8, h9, h10, h11, h12, h13, h14, h15, _⟩ := hr
    simp only [post1, post2, eckFreshBool, eckSlot, h0, Bool.not_false, Bool.and_true,
      h1, h2, h4, h5, h6, h8, h9, h10, h11, h12, h13, h14, h15]
  · intro b s ⟨hShA, hShB, hdead⟩
    simp only [post1]
    by_cases hSlot : eckSlot s = slot
    · have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by fin_cases slot <;> simp
      rcases hsl with rfl | rfl | rfl | rfl
      · rcases hdead with hc | hc
        · cases hcB : s.corruptB <;> simp [eckSlot, hc, hcB] at hSlot
        · cases hcA : s.corruptA <;> simp [eckSlot, hc, hcA] at hSlot
      · have hAB : s.corruptA = true ∧ s.corruptB = false := by
          cases hcA : s.corruptA <;> cases hcB : s.corruptB <;> simp [eckSlot, hcA, hcB] at hSlot ⊢
        obtain ⟨hcA, hcB⟩ := hAB
        rcases hdead with hcB' | heA | ⟨_, htr, _, hne⟩
        · exact absurd hcB' (by simp [hcB])
        · cases htr : s.testRole <;> simp [eckFreshBool, htr, hcA, heA]
        · cases hai : s.aliceInit with
          | false => simp [eckFreshBool, htr, hai, hcA]
          | true =>
            have hne' : (s.bobPeerShare == s.aliceShare) = false :=
              beq_false_of_ne (by rw [hShA hai]; exact hne)
            simp [eckFreshBool, htr, hai, hne', hcA]
      · have hAB : s.corruptA = false ∧ s.corruptB = true := by
          cases hcA : s.corruptA <;> cases hcB : s.corruptB <;> simp [eckSlot, hcA, hcB] at hSlot ⊢
        obtain ⟨hcA, hcB⟩ := hAB
        rcases hdead with hcA' | heB | ⟨_, htr, _, hne⟩
        · exact absurd hcA' (by simp [hcA])
        · cases htr : s.testRole <;> simp [eckFreshBool, htr, hcB, heB]
        · cases hbr : s.bobResponded with
          | false => simp [eckFreshBool, htr, hbr, hcB]
          | true =>
            have hne' : (s.alicePeerShare == s.bobShare) = false :=
              beq_false_of_ne (by rw [hShB hbr]; exact hne)
            simp [eckFreshBool, htr, hbr, hne', hcB]
      · have hAB : s.corruptA = true ∧ s.corruptB = true := by
          cases hcA : s.corruptA <;> cases hcB : s.corruptB <;> simp [eckSlot, hcA, hcB] at hSlot ⊢
        obtain ⟨hcA, hcB⟩ := hAB
        rcases hdead with heA | heB | ⟨_, htr, _, hne⟩ | ⟨_, htr, _, hne⟩
        · cases htr : s.testRole <;> simp [eckFreshBool, htr, hcA, heA]
        · cases htr : s.testRole <;> simp [eckFreshBool, htr, hcB, heB]
        · cases hbr : s.bobResponded with
          | false => simp [eckFreshBool, htr, hbr, hcB]
          | true =>
            have hne' : (s.alicePeerShare == s.bobShare) = false :=
              beq_false_of_ne (by rw [hShB hbr]; exact hne)
            simp [eckFreshBool, htr, hbr, hne', hcB]
        · cases hai : s.aliceInit with
          | false => simp [eckFreshBool, htr, hai, hcA]
          | true =>
            have hne' : (s.bobPeerShare == s.aliceShare) = false :=
              beq_false_of_ne (by rw [hShA hai]; exact hne)
            simp [eckFreshBool, htr, hai, hne', hcA]
    · rw [beq_false_of_ne hSlot, Bool.and_false]
  · intro b ds hab; simp [post2, dead2, hab]
  · intro q s ⟨hShA, hShB, hdead⟩ a s' hm
    obtain ⟨hShA', hShB', hcA, hcB, heA, heB, htm, hfm, hbm⟩ := hH1Mono q s hShA hShB a s' hm
    refine ⟨hShA', hShB', ?_⟩
    fin_cases slot
    · rcases hdead with h | h
      · exact Or.inl (hcA h)
      · exact Or.inr (hcB h)
    · rcases hdead with h | h | ⟨ht, htr, hbr, hne⟩
      · exact Or.inl (hcB h)
      · exact Or.inr (Or.inl (heA h))
      · obtain ⟨ht', htr'⟩ := htm ht
        obtain ⟨hbr', hbp'⟩ := hbm hbr
        exact Or.inr (Or.inr ⟨ht', htr'.trans htr, hbr', hbp'.symm ▸ hne⟩)
    · rcases hdead with h | h | ⟨ht, htr, haf, hne⟩
      · exact Or.inl (hcA h)
      · exact Or.inr (Or.inl (heB h))
      · obtain ⟨ht', htr'⟩ := htm ht
        obtain ⟨haf', hap'⟩ := hfm haf
        exact Or.inr (Or.inr ⟨ht', htr'.trans htr, haf', hap'.symm ▸ hne⟩)
    · rcases hdead with h | h | ⟨ht, htr, haf, hne⟩ | ⟨ht, htr, hbr, hne⟩
      · exact Or.inl (heA h)
      · exact Or.inr (Or.inl (heB h))
      · obtain ⟨ht', htr'⟩ := htm ht
        obtain ⟨haf', hap'⟩ := hfm haf
        exact Or.inr (Or.inr (Or.inl ⟨ht', htr'.trans htr, haf', hap'.symm ▸ hne⟩))
      · obtain ⟨ht', htr'⟩ := htm ht
        obtain ⟨hbr', hbp'⟩ := hbm hbr
        exact Or.inr (Or.inr (Or.inr ⟨ht', htr'.trans htr, hbr', hbp'.symm ▸ hne⟩))
  · intro q ds hab a ds' hm
    dsimp only [dead2] at hab
    simp only [h2, eckSimLazyHandler, hab, ↓reduceIte, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hm
    rw [hm.2]; exact hab
  · rintro ⟨op, req⟩ s ds hr
    obtain ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, hcA, hcB, heA, heB, ht, htr,
      hAI, hBR, hAF⟩ := hr
    have hab' : ¬ ds.aborted = true := by simp [hab]
    have hSame : rel s ds :=
      ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, hcA, hcB, heA, heB, ht, htr, hAI, hBR, hAF⟩
    let hDet := @eckStep_det (List Bool) ECKState ECKSimState rel dead1 dead2
      (h1 (op, req) s) (h2 (op, req) ds)
    let hDeadDet := @eckStep_dead (List Bool) ECKState ECKSimState rel dead1 dead2
      (h1 (op, req) s) (h2 (op, req) ds)
    cases op with
    | getParams =>
      exact hDet (encECKPublic Fp ⟨d, eckCtxPkA Fp c0, eckCtxPkB Fp c0⟩) s ds
        (by simp only [h1, eckPreChallenger, hPkEq.1, hPkEq.2.1]; rfl)
        (by simp only [h2, eckSimLazyHandler, ite_eq_right hab']; rfl) hSame
    | sendInit =>
      by_cases hi : s.aliceInit = true
      · exact hDet [] s ds (by simp only [h1, eckPreChallenger, hi, ↓reduceIte])
          (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', ite_eq_left (h1i ▸ hi)]) hSame
      · refine hDet (eckCtxShareA Fp c0) _ _
          (by simp only [h1, eckPreChallenger, ite_eq_right hi, PMF.pure_map, hPkEq.2.2.1]; rfl)
          (by simp only [h2, eckSimLazyHandler, ite_eq_right hab',
            ite_eq_right (h1i ▸ hi)]; rfl) ?_
        refine ⟨hab, rfl, h1f, rfl, h1p, h2r, h2p, h2s, hcA, hcB, heA, heB, ht, htr,
          fun _ => ⟨rfl, rfl, fun h02 => ?_⟩, hBR, hAF⟩
        rcases h02 with rfl | rfl <;> rfl
    | sendRespond =>
      by_cases hb : s.bobResponded = true
      · exact hDet (encECKRespondReply ⟨[], false⟩) s ds
          (by simp only [h1, eckPreChallenger, hb, ↓reduceIte])
          (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', ite_eq_left (h2r ▸ hb)]) hSame
      · by_cases hv : (encECKSharePair (decECKSharePair.decode req) == req &&
            F.isElem (d, (decECKSharePair.decode req).fst) &&
            F.isElem (d, (decECKSharePair.decode req).snd)) = true
        · have hv' := hv
          simp only [Bool.and_eq_true] at hv'
          refine hDet (encECKRespondReply ⟨eckCtxShareB Fp c0, true⟩) _ _
            (by simp only [h1, eckPreChallenger, ite_eq_right hb, ite_eq_left hv, PMF.pure_map,
              hPkEq.2.2.2]; rfl)
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab',
              ite_eq_right (h2r ▸ hb), ite_eq_left hv]; rfl) ?_
          refine ⟨hab, h1i, h1f, h1s, h1p, rfl, rfl, rfl, hcA, hcB, heA, heB, ht, htr,
            hAI, fun _ => ⟨rfl, rfl, fun h01 => ?_, hv'.1.2, hv'.2, rfl⟩, hAF⟩
          rcases h01 with rfl | rfl <;> rfl
        · exact hDet (encECKRespondReply ⟨[], false⟩) s ds
            (by simp only [h1, eckPreChallenger, ite_eq_right hb, ite_eq_right hv])
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab',
              ite_eq_right (h2r ▸ hb), ite_eq_right hv]) hSame
    | sendFinish =>
      by_cases hg : (!s.aliceInit || s.aliceFinished) = true
      · exact hDet (encBool false) s ds (by simp only [h1, eckPreChallenger, hg, ↓reduceIte])
          (by simp only [h2, eckSimLazyHandler, ite_eq_right hab',
            ite_eq_left (h1i ▸ h1f ▸ hg)]) hSame
      · have hai : s.aliceInit = true := by cases h : s.aliceInit <;> simp_all
        have hephA := (hAI hai).2.1
        by_cases hv : (encECKSharePair (decECKSharePair.decode req) == req &&
            F.isElem (d, (decECKSharePair.decode req).fst) &&
            F.isElem (d, (decECKSharePair.decode req).snd)) = true
        · have hv' := hv
          simp only [Bool.and_eq_true] at hv'
          refine hDet (encBool true) _ _
            (by simp only [h1, eckPreChallenger, ite_eq_right hg, ite_eq_left hv]; rfl)
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab',
              ite_eq_right (h1i ▸ h1f ▸ hg), ite_eq_left hv]; rfl) ?_
          refine ⟨hab, h1i, rfl, h1s, rfl, h2r, h2p, h2s, hcA, hcB, heA, heB, ht, htr,
            hAI, hBR, fun _ => ⟨hv'.1.2, hv'.2, by simp only [Fp, hephA, decECKExpPair.decode_enc]⟩⟩
        · exact hDet (encBool false) s ds
            (by simp only [h1, eckPreChallenger, ite_eq_right hg, ite_eq_right hv])
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab',
              ite_eq_right (h1i ▸ h1f ▸ hg), ite_eq_right hv]) hSame
    | corrupt =>
      cases hro : decRole.decode req with
      | left =>
        fin_cases slot
        · exact hDeadDet (s₁' := { s with corruptA := true })
            (s₂' := { ds with aborted := true })
            (by simp only [h1, eckPreChallenger, hro]; rfl)
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro]; rfl)
            ⟨fun hi => (hAI hi).1, fun hb => (hBR hb).1, Or.inl rfl⟩ rfl
        · refine hDet (encECKExpPair ⟨e0, e1⟩) _ _
            (by simp only [h1, eckPreChallenger, hro, ex, eckSlotExps]; rfl)
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro]; rfl) ?_
          exact ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, rfl, hcB, heA, heB, ht, htr,
            hAI, hBR, hAF⟩
        · exact hDeadDet (s₁' := { s with corruptA := true })
            (s₂' := { ds with aborted := true })
            (by simp only [h1, eckPreChallenger, hro]; rfl)
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro]; rfl)
            ⟨fun hi => (hAI hi).1, fun hb => (hBR hb).1, Or.inl rfl⟩ rfl
        · refine hDet (encECKExpPair ⟨e0, e1⟩) _ _
            (by simp only [h1, eckPreChallenger, hro, ex, eckSlotExps]; rfl)
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro]; rfl) ?_
          exact ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, rfl, hcB, heA, heB, ht, htr,
            hAI, hBR, hAF⟩
      | right =>
        fin_cases slot
        · exact hDeadDet (s₁' := { s with corruptB := true })
            (s₂' := { ds with aborted := true })
            (by simp only [h1, eckPreChallenger, hro]; rfl)
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro]; rfl)
            ⟨fun hi => (hAI hi).1, fun hb => (hBR hb).1, Or.inr rfl⟩ rfl
        · exact hDeadDet (s₁' := { s with corruptB := true })
            (s₂' := { ds with aborted := true })
            (by simp only [h1, eckPreChallenger, hro]; rfl)
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro]; rfl)
            ⟨fun hi => (hAI hi).1, fun hb => (hBR hb).1, Or.inl rfl⟩ rfl
        · refine hDet (encECKExpPair ⟨e1, e2⟩) _ _
            (by simp only [h1, eckPreChallenger, hro, ex, eckSlotExps]; rfl)
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro]; rfl) ?_
          exact ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, hcA, rfl, heA, heB, ht, htr,
            hAI, hBR, hAF⟩
        · refine hDet (encECKExpPair ⟨e2, e3⟩) _ _
            (by simp only [h1, eckPreChallenger, hro, ex, eckSlotExps]; rfl)
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro]; rfl) ?_
          exact ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, hcA, rfl, heA, heB, ht, htr,
            hAI, hBR, hAF⟩
    | ephemeralReveal =>
      cases hro : decRole.decode req with
      | left =>
        by_cases hi : s.aliceInit = true
        · have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by fin_cases slot <;> simp
          rcases hsl with rfl | rfl | rfl | rfl
          · have hephEq := (hAI hi).2.2 (Or.inl rfl)
            refine hDet s.aliceEph _ _
              (by simp only [h1, eckPreChallenger, hro, ite_eq_left hi]; rfl)
              (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro,
                ite_eq_left (h1i ▸ hi)]; exact congrArg PMF.pure (Prod.ext hephEq rfl)) ?_
            exact ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, hcA, hcB, rfl, heB, ht, htr,
              hAI, hBR, hAF⟩
          · exact hDeadDet (s₁' := { s with ephRevealA := true })
              (s₂' := { ds with aborted := true })
              (by simp only [h1, eckPreChallenger, hro, ite_eq_left hi]; rfl)
              (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro,
                ite_eq_left (h1i ▸ hi)]; rfl)
              ⟨fun h => (hAI h).1, fun hb => (hBR hb).1, Or.inr (Or.inl rfl)⟩ rfl
          · have hephEq := (hAI hi).2.2 (Or.inr rfl)
            refine hDet s.aliceEph _ _
              (by simp only [h1, eckPreChallenger, hro, ite_eq_left hi]; rfl)
              (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro,
                ite_eq_left (h1i ▸ hi)]; exact congrArg PMF.pure (Prod.ext hephEq rfl)) ?_
            exact ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, hcA, hcB, rfl, heB, ht, htr,
              hAI, hBR, hAF⟩
          · exact hDeadDet (s₁' := { s with ephRevealA := true })
              (s₂' := { ds with aborted := true })
              (by simp only [h1, eckPreChallenger, hro, ite_eq_left hi]; rfl)
              (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro,
                ite_eq_left (h1i ▸ hi)]; rfl)
              ⟨fun h => (hAI h).1, fun hb => (hBR hb).1, Or.inl rfl⟩ rfl
        · exact hDet [] s ds (by simp only [h1, eckPreChallenger, hro, ite_eq_right hi])
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro,
              ite_eq_right (h1i ▸ hi)]) hSame
      | right =>
        by_cases hb : s.bobResponded = true
        · have hsl : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by fin_cases slot <;> simp
          rcases hsl with rfl | rfl | rfl | rfl
          · have hephEq := (hBR hb).2.2.1 (Or.inl rfl)
            refine hDet s.bobEph _ _
              (by simp only [h1, eckPreChallenger, hro, ite_eq_left hb]; rfl)
              (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro,
                ite_eq_left (h2r ▸ hb)]; exact congrArg PMF.pure (Prod.ext hephEq rfl)) ?_
            exact ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, hcA, hcB, heA, rfl, ht, htr,
              hAI, hBR, hAF⟩
          · have hephEq := (hBR hb).2.2.1 (Or.inr rfl)
            refine hDet s.bobEph _ _
              (by simp only [h1, eckPreChallenger, hro, ite_eq_left hb]; rfl)
              (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro,
                ite_eq_left (h2r ▸ hb)]; exact congrArg PMF.pure (Prod.ext hephEq rfl)) ?_
            exact ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, hcA, hcB, heA, rfl, ht, htr,
              hAI, hBR, hAF⟩
          · exact hDeadDet (s₁' := { s with ephRevealB := true })
              (s₂' := { ds with aborted := true })
              (by simp only [h1, eckPreChallenger, hro, ite_eq_left hb]; rfl)
              (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro,
                ite_eq_left (h2r ▸ hb)]; rfl)
              ⟨fun h => (hAI h).1, fun h => (hBR h).1, Or.inr (Or.inl rfl)⟩ rfl
          · exact hDeadDet (s₁' := { s with ephRevealB := true })
              (s₂' := { ds with aborted := true })
              (by simp only [h1, eckPreChallenger, hro, ite_eq_left hb]; rfl)
              (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro,
                ite_eq_left (h2r ▸ hb)]; rfl)
              ⟨fun h => (hAI h).1, fun h => (hBR h).1, Or.inr (Or.inl rfl)⟩ rfl
        · exact hDet [] s ds (by simp only [h1, eckPreChallenger, hro, ite_eq_right hb])
            (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', hro,
              ite_eq_right (h2r ▸ hb)]) hSame
    | test =>
      by_cases hst : s.tested = true
      · exact hDet [] s ds (by simp [h1, eckPreChallenger, hst])
          (by simp [h2, eckSimLazyHandler, hab, ht ▸ hst]) hSame
      · cases hro : decRole.decode req with
        | left =>
          by_cases hf : s.aliceFinished = true
          · by_cases hm : ((slot == 2 || slot == 3) &&
                s.alicePeerShare != eckCtxShareB Fp c0) = true
            · right
              have hm' := hm
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hm'
              have hDeadS : dead1 { s with tested := true, testRole := .left } := by
                refine ⟨fun hi => (hAI hi).1, fun hb => (hBR hb).1, ?_⟩
                rcases hm'.1 with rfl | rfl
                · exact Or.inr (Or.inr ⟨rfl, rfl, hf, hm'.2⟩)
                · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hf, hm'.2⟩))
              refine ⟨fun a' s' hmem => ?_, fun a' ds' hmem => ?_⟩
              · simp only [h1, eckPreChallenger, ite_eq_right hst, hro, ite_eq_left hf] at hmem
                cases ideal
                · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
                    Prod.mk.injEq] at hmem
                  rw [hmem.2]; exact hDeadS
                · simp only [↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨_, _, _, rfl⟩; exact hDeadS
              · have hm2 : ((slot == 2 || slot == 3) &&
                    ds.st.alicePeerShare != eckCtxShareB Fp c0) = true := h1p ▸ hm
                simp only [h2, eckSimLazyHandler, ite_eq_right hab', ite_eq_right (ht ▸ hst), hro,
                  ite_eq_left (h1f ▸ hf)] at hmem
                rw [ite_eq_left hm2] at hmem
                simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
                rw [hmem.2]
            · have hMatch : (slot = 2 ∨ slot = 3) → s.alicePeerShare = eckCtxShareB Fp c0 := by
                intro h23; by_contra hne
                have htru : ((slot == 2 || slot == 3) &&
                    s.alicePeerShare != eckCtxShareB Fp c0) = true := by
                  rcases h23 with rfl | rfl <;> simp [bne_iff_ne, hne]
                exact hm htru
              have hm2 : ¬ ((slot == 2 || slot == 3) &&
                  ds.st.alicePeerShare != eckCtxShareB Fp c0) = true := h1p ▸ hm
              obtain ⟨he1, he2, hkeyA⟩ := hAF hf
              let s' : ECKState := { s with tested := true, testRole := .left }
              let ds' : ECKSimState :=
                { ds with st := { ds.st with tested := true, testRole := .left } }
              have hr' : rel s' ds' :=
                ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, hcA, hcB, heA, heB, rfl, rfl,
                  hAI, hBR, hAF⟩
              cases ideal with
              | false =>
                have hk := hRealKeyA s hkeyA hMatch
                dsimp only [Fp] at hk
                exact hDet (encSilentOption encBits (some s.aliceKey)) s' ds'
                  (by simp only [h1, eckPreChallenger, ite_eq_right hst, hro, ite_eq_left hf,
                    Bool.false_eq_true, ↓reduceIte, s'])
                  (by
                    simp only [h2, eckSimLazyHandler, ite_eq_right hab', ite_eq_right (ht ▸ hst),
                      hro, ite_eq_left (h1f ▸ hf)]
                    rw [ite_eq_right hm2]
                    simp only [dW, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
                    refine congrArg PMF.pure (Prod.ext ?_ rfl)
                    rw [← h1p, ← hk]) hr'
              | true =>
                have hLaw : (dU.map fun γ => eckCtxAliceKey F.toPrimeOrderGroupFamily
                    ⟨n, d, slot, uW, vW, F.encode d (γ • F.generator d), e0, e1, e2, e3, e4, e5⟩
                      (decECKSharePair.decode s.alicePeerShare)) =
                    (dU.map fun γ => F.encode d (γ • F.generator d)) :=
                  (map_eckCtxKey_uniform F n d slot uW vW e0 e1 e2 e3 e4 e5
                    (decECKSharePair.decode s.alicePeerShare) he1 he2).1
                left
                refine ⟨(dU.map fun γ => F.encode d (γ • F.generator d)).map fun k =>
                    (encSilentOption encBits (some k), s', ds'), ?_, ?_, fun a' x y hmem => ?_⟩
                · simp only [h1, eckPreChallenger, ite_eq_right hst, hro, ite_eq_left hf,
                    ↓reduceIte, PMF.map_comp, Function.comp_def, s']
                · simp only [h2, eckSimLazyHandler, ite_eq_right hab', ite_eq_right (ht ▸ hst),
                    hro, ite_eq_left (h1f ▸ hf)]
                  rw [ite_eq_right hm2]
                  simp only [dW, ↓reduceIte, ds']
                  rw [PMF.map_comp,
                    show (fun t : List Bool × ECKState × ECKSimState => (t.1, t.2.2)) ∘
                      (fun k => (encSilentOption encBits (some k), s',
                        { ds with st := { ds.st with tested := true, testRole := .left } })) =
                      fun k => (encSilentOption encBits (some k),
                        { ds with st := { ds.st with tested := true, testRole := .left } }) from
                      rfl, ← hLaw, PMF.map_comp]
                  simp only [Function.comp_def, ← h1p]
                · rw [PMF.mem_support_map_iff] at hmem
                  rcases hmem with ⟨_, _, heq⟩; cases heq; exact Or.inl hr'
          · exact hDet [] s ds
              (by simp only [h1, eckPreChallenger, ite_eq_right hst, hro, ite_eq_right hf])
              (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', ite_eq_right (ht ▸ hst),
                hro, ite_eq_right (h1f ▸ hf)]) hSame
        | right =>
          by_cases hb : s.bobResponded = true
          · by_cases hm : ((slot == 1 || slot == 3) &&
                s.bobPeerShare != eckCtxShareA Fp c0) = true
            · right
              have hm' := hm
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hm'
              have hDeadS : dead1 { s with tested := true, testRole := .right } := by
                refine ⟨fun hi => (hAI hi).1, fun h => (hBR h).1, ?_⟩
                rcases hm'.1 with rfl | rfl
                · exact Or.inr (Or.inr ⟨rfl, rfl, hb, hm'.2⟩)
                · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hb, hm'.2⟩))
              refine ⟨fun a' s' hmem => ?_, fun a' ds' hmem => ?_⟩
              · simp only [h1, eckPreChallenger, ite_eq_right hst, hro, ite_eq_left hb] at hmem
                cases ideal
                · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
                    Prod.mk.injEq] at hmem
                  rw [hmem.2]; exact hDeadS
                · simp only [↓reduceIte, PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
                  rcases hmem with ⟨_, _, _, rfl⟩; exact hDeadS
              · have hm2 : ((slot == 1 || slot == 3) &&
                    ds.st.bobPeerShare != eckCtxShareA Fp c0) = true := h2p ▸ hm
                simp only [h2, eckSimLazyHandler, ite_eq_right hab', ite_eq_right (ht ▸ hst), hro,
                  ite_eq_left (h2r ▸ hb)] at hmem
                rw [ite_eq_left hm2] at hmem
                simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
                rw [hmem.2]
            · have hMatch : (slot = 1 ∨ slot = 3) → s.bobPeerShare = eckCtxShareA Fp c0 := by
                intro h13; by_contra hne
                have htru : ((slot == 1 || slot == 3) &&
                    s.bobPeerShare != eckCtxShareA Fp c0) = true := by
                  rcases h13 with rfl | rfl <;> simp [bne_iff_ne, hne]
                exact hm htru
              have hm2 : ¬ ((slot == 1 || slot == 3) &&
                  ds.st.bobPeerShare != eckCtxShareA Fp c0) = true := h2p ▸ hm
              obtain ⟨_, _, _, he1, he2, hkeyB⟩ := hBR hb
              let s' : ECKState := { s with tested := true, testRole := .right }
              let ds' : ECKSimState :=
                { ds with st := { ds.st with tested := true, testRole := .right } }
              have hr' : rel s' ds' :=
                ⟨hab, h1i, h1f, h1s, h1p, h2r, h2p, h2s, hcA, hcB, heA, heB, rfl, rfl,
                  hAI, hBR, hAF⟩
              cases ideal with
              | false =>
                have hk := hRealKeyB s hkeyB hMatch
                dsimp only [Fp] at hk
                exact hDet (encSilentOption encBits (some s.bobKey)) s' ds'
                  (by simp only [h1, eckPreChallenger, ite_eq_right hst, hro, ite_eq_left hb,
                    Bool.false_eq_true, ↓reduceIte, s'])
                  (by
                    simp only [h2, eckSimLazyHandler, ite_eq_right hab', ite_eq_right (ht ▸ hst),
                      hro, ite_eq_left (h2r ▸ hb)]
                    rw [ite_eq_right hm2]
                    simp only [dW, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
                    refine congrArg PMF.pure (Prod.ext ?_ rfl)
                    rw [← h2p, ← hk]) hr'
              | true =>
                have hLaw : (dU.map fun γ => eckCtxBobKey F.toPrimeOrderGroupFamily
                    ⟨n, d, slot, uW, vW, F.encode d (γ • F.generator d), e0, e1, e2, e3, e4, e5⟩
                      (decECKSharePair.decode s.bobPeerShare)) =
                    (dU.map fun γ => F.encode d (γ • F.generator d)) :=
                  (map_eckCtxKey_uniform F n d slot uW vW e0 e1 e2 e3 e4 e5
                    (decECKSharePair.decode s.bobPeerShare) he1 he2).2
                left
                refine ⟨(dU.map fun γ => F.encode d (γ • F.generator d)).map fun k =>
                    (encSilentOption encBits (some k), s', ds'), ?_, ?_, fun a' x y hmem => ?_⟩
                · simp only [h1, eckPreChallenger, ite_eq_right hst, hro, ite_eq_left hb,
                    ↓reduceIte, PMF.map_comp, Function.comp_def, s']
                · simp only [h2, eckSimLazyHandler, ite_eq_right hab', ite_eq_right (ht ▸ hst),
                    hro, ite_eq_left (h2r ▸ hb)]
                  rw [ite_eq_right hm2]
                  simp only [dW, ↓reduceIte, ds']
                  rw [PMF.map_comp,
                    show (fun t : List Bool × ECKState × ECKSimState => (t.1, t.2.2)) ∘
                      (fun k => (encSilentOption encBits (some k), s',
                        { ds with st := { ds.st with tested := true, testRole := .right } })) =
                      fun k => (encSilentOption encBits (some k),
                        { ds with st := { ds.st with tested := true, testRole := .right } }) from
                      rfl, ← hLaw, PMF.map_comp]
                  simp only [Function.comp_def, ← h2p]
                · rw [PMF.mem_support_map_iff] at hmem
                  rcases hmem with ⟨_, _, heq⟩; cases heq; exact Or.inl hr'
          · exact hDet [] s ds
              (by simp only [h1, eckPreChallenger, ite_eq_right hst, hro, ite_eq_right hb])
              (by simp only [h2, eckSimLazyHandler, ite_eq_right hab', ite_eq_right (ht ▸ hst),
                hro, ite_eq_right (h2r ▸ hb)]) hSame
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp, by simp, by simp⟩

/-! ### Concrete advantage bound and asymptotic eCK security -/

/-- **Concrete active eCK security bound for `splitDH`**: the active single-session-pair eCK
advantage of any adversary is bounded by the sum of the four slot DDH advantages of
`splitDHToDDH F slot adversary` plus `16 / 2 ^ n` exponent-sampling error. -/
theorem eckAdvantage_splitDH_le (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (adversary : ECKAdversary) (n : ℕ) :
    eckAdvantage F.toPrimeOrderGroupFamily (splitDH F) setup adversary n ≤
      ∑ slot : Fin 4,
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame setup (splitDHToDDH F slot adversary) n)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup (splitDHToDDH F slot adversary) n) +
      16 / (2 : ℝ≥0) ^ n := by
  let Fp := F.toPrimeOrderGroupFamily
  -- 1. Partition `eckGame` into 4 slot subgames via `eckSlot`.
  let slotGame (ideal : Bool) (slot : Fin 4) : Game :=
    (setup n).bind fun d =>
      (ProbComp.eval ((splitDH F).staticKeyGen n d)).bind fun (pkA, skA) =>
        (ProbComp.eval ((splitDH F).staticKeyGen n d)).bind fun (pkB, skB) =>
          (ProbOracleComp.runWith (eckChallenger Fp (splitDH F) n d pkA skA pkB skB ideal)
            (adversary n []) {}).map fun out =>
              out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot)
  have hPart (ideal : Bool) :
      (Game.succProbability (eckGame Fp (splitDH F) setup ideal adversary n) : ℝ) =
        ∑ slot : Fin 4, (Game.succProbability (slotGame ideal slot) : ℝ) := by
    have hENN : eckGame Fp (splitDH F) setup ideal adversary n true =
        ∑ slot : Fin 4, slotGame ideal slot true := by
      simp only [eckGame, slotGame, PMF.bind_apply, PMF.map_apply]
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine tsum_congr fun d => ?_
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine congrArg _ (tsum_congr fun kA => ?_)
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine congrArg _ (tsum_congr fun kB => ?_)
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine congrArg _ (tsum_congr fun ⟨b, s⟩ => ?_)
      cases hb : b && s.tested && eckFreshBool s with
      | false => simp
      | true =>
        rw [Finset.sum_eq_single (eckSlot s)]
        · simp
        · intro sl _ hne
          have hne' : (eckSlot s == sl) = false := beq_false_of_ne (Ne.symm hne)
          simp [hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hR := congrArg ENNReal.toReal hENN
    rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hR
    simpa only [Game.coe_succProbability] using hR
  -- 2. Per-slot bound: `Adv(slotGame false slot, slotGame true slot) ≤ Adv_DDH + 4 / 2 ^ n`.
  have hPerSlot (slot : Fin 4) :
      Game.advantage (slotGame false slot) (slotGame true slot) ≤
        Game.advantage
          (Fp.ddhRealGame setup (splitDHToDDH F slot adversary) n)
          (Fp.ddhRandomGame setup (splitDHToDDH F slot adversary) n) +
        4 / (2 : ℝ≥0) ^ n := by
    have hSlotEq (ideal : Bool) :
        slotGame ideal slot = (setup n).bind fun d =>
          let dS := ProbComp.eval (Fp.sampleExp n d)
          let dU := PMF.uniformOfFintype (ZMod (F.order d))
          dS.bind fun e0 => dS.bind fun e1 => dS.bind fun e2 =>
            dS.bind fun e3 => dS.bind fun e4 => dS.bind fun e5 =>
              dS.bind fun u => dS.bind fun v =>
                let ex := eckSlotExps slot u v e0 e1 e2 e3 e4 e5
                (ProbOracleComp.runWith
                  (eckPreChallenger F d ex.a₁ ex.a₂ ex.b₁ ex.b₂
                    (PMF.pure (ex.x₁, ex.x₂)) (PMF.pure (ex.y₁, ex.y₂)) dU ideal)
                  (adversary n []) {}).map fun out =>
                    out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot) := by
      simp only [slotGame]
      refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
      have hKGen : ProbComp.eval ((splitDH F).staticKeyGen n d) =
          (ProbComp.eval (Fp.sampleExp n d)).bind fun s₁ =>
            (ProbComp.eval (Fp.sampleExp n d)).bind fun s₂ =>
              PMF.pure
                (encECKSharePair ⟨F.smul (d, s₁, F.encode d (F.generator d)),
                  F.smul (d, s₂, F.encode d (F.generator d))⟩,
                 encECKExpPair ⟨s₁, s₂⟩) := by
        simp only [splitDH, ProbComp.eval_bind, ProbComp.eval_pure]; rfl
      simp only [hKGen, PMF.bind_bind, PMF.pure_bind]
      have hPre (a₁ a₂ b₁ b₂ : ℕ) :
          (ProbOracleComp.runWith
            (eckChallenger Fp (splitDH F) n d
              (encECKSharePair ⟨F.smul (d, a₁, F.encode d (F.generator d)),
                F.smul (d, a₂, F.encode d (F.generator d))⟩)
              (encECKExpPair ⟨a₁, a₂⟩)
              (encECKSharePair ⟨F.smul (d, b₁, F.encode d (F.generator d)),
                F.smul (d, b₂, F.encode d (F.generator d))⟩)
              (encECKExpPair ⟨b₁, b₂⟩) ideal)
            (adversary n []) {}).map
              (fun out => out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot)) =
          (ProbComp.eval (Fp.sampleExp n d)).bind fun x₁ =>
            (ProbComp.eval (Fp.sampleExp n d)).bind fun x₂ =>
              (ProbComp.eval (Fp.sampleExp n d)).bind fun y₁ =>
                (ProbComp.eval (Fp.sampleExp n d)).bind fun y₂ =>
                  (ProbOracleComp.runWith
                    (eckPreChallenger F d a₁ a₂ b₁ b₂
                      (PMF.pure (x₁, x₂)) (PMF.pure (y₁, y₂))
                      (PMF.uniformOfFintype (ZMod (F.order d))) ideal)
                    (adversary n []) {}).map fun out =>
                      out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot) := by
        rw [eckPreChallenger_eq_eckChallenger F n d a₁ a₂ b₁ b₂ ideal,
          eckPreChallenger_presample_xy]
        simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
        rfl
      have hStep1 :
          ((ProbComp.eval (Fp.sampleExp n d)).bind fun a₁ =>
            (ProbComp.eval (Fp.sampleExp n d)).bind fun a₂ =>
              (ProbComp.eval (Fp.sampleExp n d)).bind fun b₁ =>
                (ProbComp.eval (Fp.sampleExp n d)).bind fun b₂ =>
                  (ProbOracleComp.runWith
                    (eckChallenger Fp (splitDH F) n d
                      (encECKSharePair ⟨F.smul (d, a₁, F.encode d (F.generator d)),
                        F.smul (d, a₂, F.encode d (F.generator d))⟩)
                      (encECKExpPair ⟨a₁, a₂⟩)
                      (encECKSharePair ⟨F.smul (d, b₁, F.encode d (F.generator d)),
                        F.smul (d, b₂, F.encode d (F.generator d))⟩)
                      (encECKExpPair ⟨b₁, b₂⟩) ideal)
                    (adversary n []) {}).map fun out =>
                      out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot)) =
          ((ProbComp.eval (Fp.sampleExp n d)).bind fun a₁ =>
            (ProbComp.eval (Fp.sampleExp n d)).bind fun a₂ =>
              (ProbComp.eval (Fp.sampleExp n d)).bind fun b₁ =>
                (ProbComp.eval (Fp.sampleExp n d)).bind fun b₂ =>
                  (ProbComp.eval (Fp.sampleExp n d)).bind fun x₁ =>
                    (ProbComp.eval (Fp.sampleExp n d)).bind fun x₂ =>
                      (ProbComp.eval (Fp.sampleExp n d)).bind fun y₁ =>
                        (ProbComp.eval (Fp.sampleExp n d)).bind fun y₂ =>
                          (ProbOracleComp.runWith
                            (eckPreChallenger F d a₁ a₂ b₁ b₂
                              (PMF.pure (x₁, x₂)) (PMF.pure (y₁, y₂))
                              (PMF.uniformOfFintype (ZMod (F.order d))) ideal)
                            (adversary n []) {}).map fun out =>
                              out.1 && out.2.tested && eckFreshBool out.2 &&
                                (eckSlot out.2 == slot)) :=
        congrArg _ (funext fun a₁ => congrArg _ (funext fun a₂ =>
          congrArg _ (funext fun b₁ => congrArg _ (funext fun b₂ => hPre a₁ a₂ b₁ b₂))))
      rw [hStep1]
      let dS := ProbComp.eval (Fp.sampleExp n d)
      have s2 (f : ℕ → ℕ → ℕ → Game) :
          (dS.bind fun x => dS.bind fun y₁ => dS.bind fun y₂ => f x y₁ y₂) =
          (dS.bind fun y₁ => dS.bind fun y₂ => dS.bind fun x => f x y₁ y₂) :=
        (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun _ => PMF.bind_comm _ _ _))
      have s3 (f : ℕ → ℕ → ℕ → ℕ → Game) :
          (dS.bind fun x => dS.bind fun y₁ => dS.bind fun y₂ => dS.bind fun y₃ => f x y₁ y₂ y₃) =
          (dS.bind fun y₁ => dS.bind fun y₂ => dS.bind fun y₃ =>
            dS.bind fun x => f x y₁ y₂ y₃) :=
        (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun _ => s2 _))
      have s4 (f : ℕ → ℕ → ℕ → ℕ → ℕ → Game) :
          (dS.bind fun x => dS.bind fun y₁ => dS.bind fun y₂ => dS.bind fun y₃ =>
            dS.bind fun y₄ => f x y₁ y₂ y₃ y₄) =
          (dS.bind fun y₁ => dS.bind fun y₂ => dS.bind fun y₃ => dS.bind fun y₄ =>
            dS.bind fun x => f x y₁ y₂ y₃ y₄) :=
        (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun _ => s3 _))
      have s5 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Game) :
          (dS.bind fun x => dS.bind fun y₁ => dS.bind fun y₂ => dS.bind fun y₃ =>
            dS.bind fun y₄ => dS.bind fun y₅ => f x y₁ y₂ y₃ y₄ y₅) =
          (dS.bind fun y₁ => dS.bind fun y₂ => dS.bind fun y₃ => dS.bind fun y₄ =>
            dS.bind fun y₅ => dS.bind fun x => f x y₁ y₂ y₃ y₄ y₅) :=
        (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun _ => s4 _))
      have s6 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Game) :
          (dS.bind fun x => dS.bind fun y₁ => dS.bind fun y₂ => dS.bind fun y₃ =>
            dS.bind fun y₄ => dS.bind fun y₅ => dS.bind fun y₆ => f x y₁ y₂ y₃ y₄ y₅ y₆) =
          (dS.bind fun y₁ => dS.bind fun y₂ => dS.bind fun y₃ => dS.bind fun y₄ =>
            dS.bind fun y₅ => dS.bind fun y₆ => dS.bind fun x => f x y₁ y₂ y₃ y₄ y₅ y₆) :=
        (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun _ => s5 _))
      have s7 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Game) :
          (dS.bind fun x => dS.bind fun y₁ => dS.bind fun y₂ => dS.bind fun y₃ =>
            dS.bind fun y₄ => dS.bind fun y₅ => dS.bind fun y₆ => dS.bind fun y₇ =>
              f x y₁ y₂ y₃ y₄ y₅ y₆ y₇) =
          (dS.bind fun y₁ => dS.bind fun y₂ => dS.bind fun y₃ => dS.bind fun y₄ =>
            dS.bind fun y₅ => dS.bind fun y₆ => dS.bind fun y₇ => dS.bind fun x =>
              f x y₁ y₂ y₃ y₄ y₅ y₆ y₇) :=
        (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun _ => s6 _))
      fin_cases slot
      · rw [s7]; exact congrArg _ (funext fun _ => s6 _)
      · exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          (congrArg _ (funext fun _ => s3 _)).trans (s4 _))))
      · exact congrArg _ (funext fun _ => (s6 _).trans (congrArg _ (funext fun _ =>
          congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg _ (funext fun _ => s2 _))))))
      · exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.bind_comm _ _ _)))))
    have hDDHEq (isRand : Bool) :
        (if isRand then Fp.ddhRandomGame setup (splitDHToDDH F slot adversary) n
         else Fp.ddhRealGame setup (splitDHToDDH F slot adversary) n) =
        (setup n).bind fun d =>
          let dS := ProbComp.eval (Fp.sampleExp n d)
          let dU := PMF.uniformOfFintype (ZMod (F.order d))
          dS.bind fun e0 => dS.bind fun e1 => dS.bind fun e2 =>
            dS.bind fun e3 => dS.bind fun e4 => dS.bind fun e5 =>
              dU.bind fun α => dU.bind fun β =>
                let dW := if isRand then dU else PMF.pure (α * β)
                (ProbOracleComp.runWith
                  (eckSimLazyHandler F n d slot (F.encode d (α • F.generator d))
                    (F.encode d (β • F.generator d)) e0 e1 e2 e3 e4 e5 dW)
                  (adversary n []) {}).map fun out =>
                    out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
                      (eckSlot out.2.st == slot) := by
      cases isRand with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, PrimeOrderGroupFamily.ddhRealGame,
          Game.withSetup, eval_ddhRealExperiment, splitDHToDDH, ProbComp.eval_bind,
          ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map,
          Function.comp_def]
        refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
        -- Commute `e0..e5` outside `α, β`, then apply `eckSimStep_eq_lazy`.
        have hMove (μ₁ μ₂ : PMF (ZMod (F.order d))) (dS : PMF ℕ)
            (f : ZMod (F.order d) → ZMod (F.order d) → ℕ → Game) :
            (μ₁.bind fun α => μ₂.bind fun β => dS.bind fun e => f α β e) =
            (dS.bind fun e => μ₁.bind fun α => μ₂.bind fun β => f α β e) := by
          conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
          rw [PMF.bind_comm]
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e0 => ?_)
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e1 => ?_)
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e2 => ?_)
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e3 => ?_)
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e4 => ?_)
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e5 => ?_)
        refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun β => ?_))
        simpa only [PMF.map, Function.comp_def] using
          eckSimStep_eq_lazy F n d slot (F.encode d (α • F.generator d))
            (F.encode d (β • F.generator d)) e0 e1 e2 e3 e4 e5 (α * β) (adversary n [])
      | true =>
        simp only [↓reduceIte, PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup,
          eval_ddhRandomExperiment, splitDHToDDH, ProbComp.eval_bind, ProbComp.eval_pure,
          ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map, Function.comp_def]
        refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
        have hMove (μ₁ μ₂ μ₃ : PMF (ZMod (F.order d))) (dS : PMF ℕ)
            (f : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → ℕ → Game) :
            (μ₁.bind fun α => μ₂.bind fun β => μ₃.bind fun γ => dS.bind fun e => f α β γ e) =
            (dS.bind fun e => μ₁.bind fun α => μ₂.bind fun β => μ₃.bind fun γ => f α β γ e) := by
          conv_lhs => arg 2; ext α; arg 2; ext β; rw [PMF.bind_comm]
          conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
          rw [PMF.bind_comm]
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e0 => ?_)
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e1 => ?_)
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e2 => ?_)
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e3 => ?_)
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e4 => ?_)
        rw [hMove]; refine congrArg (PMF.bind _) (funext fun e5 => ?_)
        refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun β => ?_))
        have hLazy := eckSimLazy_presample_w F n d slot (F.encode d (α • F.generator d))
          (F.encode d (β • F.generator d)) e0 e1 e2 e3 e4 e5
          (PMF.uniformOfFintype (ZMod (F.order d))) (adversary n [])
        have hEq : (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun γ =>
            (ProbOracleComp.runWith (fun q ds => PMF.pure (eckSimStep F
              ⟨n, d, slot, F.encode d (α • F.generator d), F.encode d (β • F.generator d),
                F.encode d (γ • F.generator d), e0, e1, e2, e3, e4, e5⟩ q ds))
              (adversary n []) {}).map fun out =>
                out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
                  (eckSlot out.2.st == slot)) =
            (ProbOracleComp.runWith
              (eckSimLazyHandler F n d slot (F.encode d (α • F.generator d))
                (F.encode d (β • F.generator d)) e0 e1 e2 e3 e4 e5
                (PMF.uniformOfFintype (ZMod (F.order d))))
              (adversary n []) {}).map fun out =>
                out.1 && !out.2.aborted && out.2.st.tested && eckFreshBool out.2.st &&
                  (eckSlot out.2.st == slot) := by
          rw [hLazy, PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun γ => ?_)
          exact eckSimStep_eq_lazy F n d slot (F.encode d (α • F.generator d))
            (F.encode d (β • F.generator d)) e0 e1 e2 e3 e4 e5 γ (adversary n [])
        simpa only [PMF.map, Function.comp_def] using hEq
    -- Hop `slotGame false slot ≈ ddhReal` and `slotGame true slot ≈ ddhRand` (`≤ 2/2^n` each).
    have hHalf (ideal : Bool) :
        Game.advantage (slotGame ideal slot)
          (if ideal then Fp.ddhRandomGame setup (splitDHToDDH F slot adversary) n
           else Fp.ddhRealGame setup (splitDHToDDH F slot adversary) n) ≤ 2 / (2 : ℝ≥0) ^ n := by
      rw [hSlotEq ideal, hDDHEq ideal]
      refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
      refine Game.advantage_bind_le_nnreal _ _ _ fun e0 => ?_
      refine Game.advantage_bind_le_nnreal _ _ _ fun e1 => ?_
      refine Game.advantage_bind_le_nnreal _ _ _ fun e2 => ?_
      refine Game.advantage_bind_le_nnreal _ _ _ fun e3 => ?_
      refine Game.advantage_bind_le_nnreal _ _ _ fun e4 => ?_
      refine Game.advantage_bind_le_nnreal _ _ _ fun e5 => ?_
      have hLHS : ((ProbComp.eval (Fp.sampleExp n d)).bind fun u =>
            (ProbComp.eval (Fp.sampleExp n d)).bind fun v =>
              let ex := eckSlotExps slot u v e0 e1 e2 e3 e4 e5
              (ProbOracleComp.runWith
                (eckPreChallenger F d ex.a₁ ex.a₂ ex.b₁ ex.b₂
                  (PMF.pure (ex.x₁, ex.x₂)) (PMF.pure (ex.y₁, ex.y₂))
                  (PMF.uniformOfFintype (ZMod (F.order d))) ideal)
                (adversary n []) {}).map fun out =>
                  out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot)) =
          ((ProbComp.eval (Fp.sampleExp n d)).bind fun u =>
            (ProbComp.eval (Fp.sampleExp n d)).bind fun v =>
              let ex := eckSlotExps slot (u : ZMod (F.order d)).val (v : ZMod (F.order d)).val
                e0 e1 e2 e3 e4 e5
              (ProbOracleComp.runWith
                (eckPreChallenger F d ex.a₁ ex.a₂ ex.b₁ ex.b₂
                  (PMF.pure (ex.x₁, ex.x₂)) (PMF.pure (ex.y₁, ex.y₂))
                  (PMF.uniformOfFintype (ZMod (F.order d))) ideal)
                (adversary n []) {}).map fun out =>
                  out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot)) := by
        refine PMF.bind_congr_on_support _ _ _ fun u hu =>
          PMF.bind_congr_on_support _ _ _ fun v hv => ?_
        have hu' : (u : ZMod (F.order d)).val = u := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Fp.lt_order_of_mem_support_sampleExp hu)]
        have hv' : (v : ZMod (F.order d)).val = v := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Fp.lt_order_of_mem_support_sampleExp hv)]
        rw [hu', hv']
      rw [hLHS]
      have hCouple := fun α β => eckPreChallenger_couple_lazy F n d slot e0 e1 e2 e3 e4 e5 α β
        ideal (adversary n [])
      have hAdv := Fp.advantage_bind_sampleExp_pair_le n d fun α β =>
        let ex := eckSlotExps slot α.val β.val e0 e1 e2 e3 e4 e5
        (ProbOracleComp.runWith
          (eckPreChallenger F d ex.a₁ ex.a₂ ex.b₁ ex.b₂
            (PMF.pure (ex.x₁, ex.x₂)) (PMF.pure (ex.y₁, ex.y₂))
            (PMF.uniformOfFintype (ZMod (F.order d))) ideal)
          (adversary n []) {}).map fun out =>
            out.1 && out.2.tested && eckFreshBool out.2 && (eckSlot out.2 == slot)
      simpa only [hCouple] using hAdv
    have h0 := hHalf false
    have h1 := hHalf true
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    simp only [↓reduceIte] at h1
    have hT := (Game.advantage_triangle (slotGame false slot)
      (Fp.ddhRealGame setup (splitDHToDDH F slot adversary) n) (slotGame true slot)).trans
      (add_le_add le_rfl (Game.advantage_triangle
        (Fp.ddhRealGame setup (splitDHToDDH F slot adversary) n)
        (Fp.ddhRandomGame setup (splitDHToDDH F slot adversary) n) (slotGame true slot)))
    rw [Game.advantage_comm (Fp.ddhRandomGame setup (splitDHToDDH F slot adversary) n)
      (slotGame true slot)] at hT
    refine hT.trans ((add_le_add h0 (add_le_add le_rfl h1)).trans (le_of_eq ?_))
    have h22 : (2 : ℝ≥0) / 2 ^ n + 2 / 2 ^ n = 4 / 2 ^ n := by
      rw [← add_div]; congr 1; norm_num
    rw [← h22]; ring
  -- 3. Combine the 4 slot bounds via triangle inequality on `Fin 4`.
  rw [eckAdvantage, eckRealGame, eckIdealGame, ← NNReal.coe_le_coe, Game.coe_advantage,
    hPart false, hPart true, ← Finset.sum_sub_distrib, NNReal.coe_add, NNReal.coe_sum]
  calc |∑ slot : Fin 4, _|
    _ ≤ ∑ slot : Fin 4, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ slot : Fin 4,
          ((Game.advantage
            (Fp.ddhRealGame setup (splitDHToDDH F slot adversary) n)
            (Fp.ddhRandomGame setup (splitDHToDDH F slot adversary) n) : ℝ) +
            (4 : ℝ) / (2 : ℝ) ^ n) := by
        refine Finset.sum_le_sum fun slot _ => ?_
        have h := NNReal.coe_le_coe.mpr (hPerSlot slot)
        simpa only [Game.coe_advantage, NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow,
          NNReal.coe_ofNat] using h
    _ = (∑ slot : Fin 4, (Game.advantage
          (Fp.ddhRealGame setup (splitDHToDDH F slot adversary) n)
          (Fp.ddhRandomGame setup (splitDHToDDH F slot adversary) n) : ℝ)) +
          ((16 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
        ring

/-- **Asymptotic eCK security of `splitDH`**: if `F.toPrimeOrderGroupFamily.DDH setup` holds,
then `splitDH F` satisfies `ECKSecure`. -/
theorem eckSecure_splitDH (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup) :
    ECKSecure F.toPrimeOrderGroupFamily (splitDH F) setup := by
  intro adversary hadv
  have hSlot (slot : Fin 4) : Negligible fun n =>
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame setup (splitDHToDDH F slot adversary) n)
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup (splitDHToDDH F slot adversary) n) :=
    hDDH _ (isPPT_splitDHToDDH F slot adversary hadv)
  have hSum : Negligible fun n =>
      (∑ slot : Fin 4,
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame setup (splitDHToDDH F slot adversary) n)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup (splitDHToDDH F slot adversary) n)) +
        16 / (2 : ℝ≥0) ^ n := by
    have h4 : Negligible fun n =>
        ∑ slot : Fin 4,
          Game.advantage
            (F.toPrimeOrderGroupFamily.ddhRealGame setup (splitDHToDDH F slot adversary) n)
            (F.toPrimeOrderGroupFamily.ddhRandomGame setup (splitDHToDDH F slot adversary) n) := by
      let f (slot : Fin 4) (n : ℕ) : ℝ≥0 :=
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame setup (splitDHToDDH F slot adversary) n)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup (splitDHToDDH F slot adversary) n)
      have hEq : (fun n => ∑ slot : Fin 4, f slot n) =
          fun n => f 0 n + f 1 n + f 2 n + f 3 n := by
        funext n; simp [Fin.sum_univ_four, add_assoc]
      change Negligible fun n => ∑ slot : Fin 4, f slot n
      rw [hEq]
      exact (((hSlot 0).add (hSlot 1)).add (hSlot 2)).add (hSlot 3)
    have hErr : Negligible fun n => (16 : ℝ≥0) / 2 ^ n := by
      have hEq : (fun n => (16 : ℝ≥0) / 2 ^ n) = fun n => (16 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ n) := by
        funext n; rw [mul_one_div]
      rw [hEq]
      negligible
    exact h4.add hErr
  exact negligible_of_le hSum fun n => eckAdvantage_splitDH_le F setup adversary n

end Cslib.Crypto.Protocols.AKE
