/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HashSig.XMSS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD

/-!
# Stateful EUF-CMA Security of XMSS (RFC 8391 Section 4)

This module proves concrete stateful `q`-query `EUF-CMA` security reductions for RFC 8391 `XMSS`
on top of `XMSS.lean` and `WOTSPlus.lean`, including the `PRF` leaf-seed derivation hop and
fixed-parameter strict-PPT efficiency certificates:

1. **Stateful `q`-query `EUF-CMA` games:** `xmssEufCmaGame` (independent uniform leaf keys) and
   `xmssEufCmaGameWithSeed` (leaf keys derived from a master `SK_SEED` via `deriveLeafSKsFromSeed`),
   signing sequentially on unused leaves `0, …, q - 1` (`q ≤ 2 ^ h`).
2. **Explicit reductions and concrete bounds:**
   * `xmss_eufCma_bound` bounds `xmssEufCmaGame` by `xmssTCRGame` (`H_msg` / `ltree` / Merkle
     `randHash` collisions via `xmssTCRFinder`) plus the sum of per-leaf one-time WOTS+ forgery
     probabilities (`xmssWOTSForgerAt`).
   * `xmss_eufCma_concrete_bound` chains `wotsPlus_oneTime_eufCma_bound` from `WOTSPlus.lean`.
   * `xmss_withSeed_eufCma_bound` adds the `PRF` distinguishing advantage (`xmssPRFDistinguisher`)
     between `xmssSeedPRFReal` and `xmssSeedPRFRand`.
3. **Strict-PPT efficiency certificates:** `isPPTOn_xmssPRFDistinguisher`,
   `isPPTOn_xmssTCRFinder`, and `isPPT_xmssWOTSForgerAt`.

## References

* A. Huelsing, D. Butin, S. Gazdag, J. Rijneveld, and A. Mohaisen, *XMSS: eXtended Merkle
  Signature Scheme*, IETF RFC 8391 (May 2018), Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.HashSig

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Typed fixed-size XMSS signature `(idx, r, wotsSig, authPath)` used in security experiments. -/
@[ext]
structure XMSSFixedSig (params : XMSSParams) where
  /-- Leaf index `idx : Fin (2 ^ h)`. -/
  idx : Fin (2 ^ params.h)
  /-- `n`-byte message randomizer `r`. -/
  r : FixedBytes params.wots.n
  /-- WOTS+ signature (`len` blocks of `n` bytes). -/
  wotsSig : Fin params.wots.len → FixedBytes params.wots.n
  /-- Authentication path (`h` blocks of `n` bytes). -/
  authPath : Fin params.h → FixedBytes params.wots.n
  deriving DecidableEq

/-- Framed encoding of `XMSSFixedSig`. -/
enc_structure encXMSSFixedSig (params : XMSSParams) : XMSSFixedSig params where
  idx : (encFinEnum (Fin (2 ^ params.h))),
  r : (encFixedBytes params.wots.n),
  wotsSig : (encFixedBytesVec params.wots.len params.wots.n),
  authPath : (encFixedBytesVec params.h params.wots.n)

private theorem finite_xmssFixedSig (params : XMSSParams) : Finite (XMSSFixedSig params) :=
  Finite.of_injective (fun s : XMSSFixedSig params => (s.idx, s.r, s.wotsSig, s.authPath))
    fun a b h => by cases a; cases b; simp_all

/-- Convert an `XMSSFixedSig` to a byte-list `XMSSSignature`. -/
@[expose] def XMSSFixedSig.toByteSig {params : XMSSParams} (s : XMSSFixedSig params) :
    XMSSSignature params :=
  ⟨s.idx.val, s.r.toList, ⟨toByteListVec s.wotsSig, toByteListVec s.authPath⟩⟩

/-- Canonical encoding of all `2 ^ h` leaf WOTS+ secret keys of an XMSS tree. -/
abbrev encXMSSLeafSKs (params : XMSSParams) :
    (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ↪ List Bool :=
  encFinFn (2 ^ params.h) (encFixedBytesVec params.wots.len params.wots.n)

private theorem eval_sampleXMSSLeafSKs_update (params : XMSSParams) (u : Fin (2 ^ params.h)) :
    ProbComp.eval (do
      let skU ← sampleFixedBytesVec params.wots.len params.wots.n
      let other ← sampleXMSSLeafSKs params
      return Function.update other u skU) =
    ProbComp.eval (sampleXMSSLeafSKs params) :=
  eval_sampleVec_update (sampleFixedBytesVec params.wots.len params.wots.n)
    (fun _ => zeroFixedBytes params.wots.n) u

private theorem isPPTOn_sampleXMSSLeafSKs {γ : Type} (encIn : γ ↪ List Bool) (params : XMSSParams) :
    IsPPTOn encIn (encXMSSLeafSKs params) (fun _ => sampleXMSSLeafSKs params) := by
  have hrep : IsPPTOn encIn (encList (encFixedBytesVec params.wots.len params.wots.n))
      (fun _ => OracleComp.replicate (2 ^ params.h)
        (sampleFixedBytesVec params.wots.len params.wots.n)) :=
    (isPPTOn_sampleFixedBytesVec encIn params.wots.len params.wots.n).replicate
      (ComputableInPolyTime.const (2 ^ params.h))
  have hvec : ComputableInPolyTime
      (fun (xs : List (Fin params.wots.len → FixedBytes params.wots.n))
          (u : Fin (2 ^ params.h)) =>
        xs.getD u.val (fun _ => zeroFixedBytes params.wots.n))
      (encList (encFixedBytesVec params.wots.len params.wots.n)) (encXMSSLeafSKs params) :=
    ComputableInPolyTime.finFn fun _ => by realize_ppt
  exact hrep.map hvec

/-- Fixed-size XMSS Merkle root from `FixedBytes` WOTS+ public keys. -/
@[expose] def xmssTreeRootFixed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed : FixedBytes params.wots.n)
    (wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) :
    FixedBytes params.wots.n :=
  let leaves :=
    xmssHonestLeaves spec params seed.toList layer tree (fun u => toByteListVec (wotsPKs u))
  have hs : seed.toList.length = spec.n := by rw [FixedBytes.length_toList, hspec]
  have hlv : ∀ u, (leaves u).length = spec.n := fun u =>
    ltree_length spec params.wots
      (fun i => by simp only [toByteListVec, FixedBytes.length_toList, hspec]) hs _
  FixedBytes.ofListExact (xmssTreeRoot spec params seed.toList layer tree leaves)
    ((xmssNode_length spec params hs layer tree hlv ..).trans hspec)

/-- Fixed-size XMSS authentication path from `FixedBytes` WOTS+ public keys. -/
@[expose] def xmssAuthPathFixed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed : FixedBytes params.wots.n)
    (wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (idx : Fin (2 ^ params.h)) : Fin params.h → FixedBytes params.wots.n := fun l =>
  let leaves :=
    xmssHonestLeaves spec params seed.toList layer tree (fun u => toByteListVec (wotsPKs u))
  have hs : seed.toList.length = spec.n := by rw [FixedBytes.length_toList, hspec]
  have hlv : ∀ u, (leaves u).length = spec.n := fun u =>
    ltree_length spec params.wots
      (fun i => by simp only [toByteListVec, FixedBytes.length_toList, hspec]) hs _
  FixedBytes.ofListExact (xmssAuthPath spec params seed.toList layer tree leaves idx l)
    ((xmssNode_length spec params hs layer tree hlv ..).trans hspec)

/-- Fixed-size per-leaf WOTS+ public keys `pk_0, …, pk_{2^h - 1}` for an XMSS tree. -/
@[expose] def xmssHonestWotsPKsFixed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed : FixedBytes params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) :
    Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n := fun u =>
  wotsGenPKFixed spec.toWOTSHashSpec params.wots hspec (leafSKs u) seed
    (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)

/-- Fixed-size per-leaf message randomizer `r = PRF(SK_PRF, toByte(idx, 32))`. -/
@[expose] def xmssLeafRandomizer (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (skPRF : FixedBytes params.wots.n)
    (idx : Fin (2 ^ params.h)) : FixedBytes params.wots.n :=
  FixedBytes.ofListExact (spec.prf skPRF.toList (natToFixedBytesBE 32 idx.val).toList)
    ((spec.prf_length _ _ (by rw [FixedBytes.length_toList, hspec])
      (FixedBytes.length_toList _)).trans hspec)

/-- Fixed-size randomized message digest `H_msg(r || root || toByte(idx, n), M)`. -/
@[expose] def xmssMessageDigestFixed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (r root : FixedBytes params.wots.n)
    (idx : Fin (2 ^ params.h)) (msg : List Byte) : FixedBytes params.wots.n :=
  FixedBytes.ofListExact (xmssMessageDigest spec params r.toList root.toList idx.val msg)
    ((xmssMessageDigest_length spec params hspec (FixedBytes.length_toList r)
      (FixedBytes.length_toList root) idx.val msg).trans hspec)

/-- Modify byte 0 of an `n`-byte block (`x ↦ flipFirstByte x ≠ x` whenever `0 < n`). -/
@[expose] def flipFirstByte {n : ℕ} (x : FixedBytes n) : FixedBytes n :=
  fun i => if i.val = 0 then (if x i = 0 then 1 else 0) else x i

private theorem flipFirstByte_ne {n : ℕ} (hn : 0 < n) (x : FixedBytes n) :
    x ≠ flipFirstByte x := by
  intro h
  have h0 : x ⟨0, hn⟩ = flipFirstByte x ⟨0, hn⟩ := congrFun h ⟨0, hn⟩
  simp only [flipFirstByte, ↓reduceIte] at h0
  by_cases hz : x ⟨0, hn⟩ = 0
  · simp only [hz, ↓reduceIte] at h0
    exact absurd h0 (by decide)
  · simp only [hz, ↓reduceIte] at h0

/-- Adaptive `q`-query stateful XMSS forger: receives `(root, SEED)`, iteratively submits chosen
messages to the stateful XMSS signing oracle (signing leaves `0, …, q - 1` strictly in order), and
outputs a forgery `(m*, sig*)`. -/
structure XMSSStatefulForger (params : XMSSParams) (State : Type) where
  /-- Initialize internal state from `(root, SEED)`. -/
  init : FixedBytes params.wots.n → FixedBytes params.wots.n → ProbComp State
  /-- Produce the next chosen message `m_r` to sign. -/
  queryMsg : State → ProbComp (List Byte × State)
  /-- Absorb the returned XMSS signature `sig_r`. -/
  receiveSig : State → XMSSFixedSig params → ProbComp State
  /-- Output forgery `(m*, sig*)`. -/
  finish : State → ProbComp (List Byte × XMSSFixedSig params)

/-- Uniform strict-PPT admissibility for an `XMSSStatefulForger`. -/
structure XMSSStatefulForger.IsPPT {params : XMSSParams} {State : Type}
    (encState : State ↪ List Bool) (A : XMSSStatefulForger params State) : Prop where
  /-- `init` is strict PPT on `(root, SEED)`. -/
  init : IsPPTOn (encProd (encFixedBytes params.wots.n) (encFixedBytes params.wots.n)) encState
    (fun p => A.init p.1 p.2)
  /-- `queryMsg` is strict PPT. -/
  queryMsg : IsPPTOn encState (encProd encByteString encState) A.queryMsg
  /-- `receiveSig` is strict PPT. -/
  receiveSig : IsPPTOn (encProd encState (encXMSSFixedSig params)) encState
    (fun p => A.receiveSig p.1 p.2)
  /-- `finish` is strict PPT. -/
  finish : IsPPTOn encState (encProd encByteString (encXMSSFixedSig params)) A.finish

/-- Canonical encoding of a per-leaf query table `(used, msgs)` for `2 ^ h` XMSS leaves. -/
abbrev encXMSSQueryLog (params : XMSSParams) :
    ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) ↪ List Bool :=
  encProd (encFinFn (2 ^ params.h) encBool) (encFinFn (2 ^ params.h) encByteString)

/-- Empty XMSS query table (no leaves queried yet). -/
@[expose] def emptyXMSSLog (params : XMSSParams) :
    (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte) :=
  (fun _ => false, fun _ => [])

/-- Run `steps` sequential stateful XMSS signing rounds starting at leaf `start`, recording queried
messages in the per-leaf table `(used, msgs)`. -/
@[expose] noncomputable def runXMSSRounds (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed skPRF : FixedBytes params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    {State : Type} (A : XMSSStatefulForger params State) :
    (start steps : ℕ) → start + steps ≤ 2 ^ params.h →
    State → ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) →
    ProbComp (State × ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)))
  | _, 0, _, st, log => pure (st, log)
  | start, s + 1, hbound, st, log => do
      let (msg, st₁) ← A.queryMsg st
      let idxFin : Fin (2 ^ params.h) := ⟨start, by omega⟩
      let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
      let r := xmssLeafRandomizer spec params hspec skPRF idxFin
      let digest := xmssMessageDigestFixed spec params hspec r root idxFin msg
      let otsADRS := ADRS.ots layer tree ⟨start, lt_trans (by omega) params.h_lt⟩ 0 0 0
      let wotsSig := wotsSignFixed spec.toWOTSHashSpec params.wots hspec (leafSKs idxFin) digest
        seed otsADRS
      let authPath := xmssAuthPathFixed spec params hspec layer tree seed wotsPKs idxFin
      let st₂ ← A.receiveSig st₁ ⟨idxFin, r, wotsSig, authPath⟩
      let log' := (Function.update log.1 idxFin true, Function.update log.2 idxFin msg)
      runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A (start + 1) s
        (by omega) st₂ log'

private theorem eval_runXMSSRounds_add (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed skPRF : FixedBytes params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    {State : Type} (A : XMSSStatefulForger params State) (start s₁ s₂ : ℕ)
    (hbound : start + (s₁ + s₂) ≤ 2 ^ params.h) (st : State)
    (log : (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) :
    ProbComp.eval (runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
        start (s₁ + s₂) hbound st log) =
      ProbComp.eval (do
        let (st₁, log₁) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
          start s₁ (by omega) st log
        runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
          (start + s₁) s₂ (by omega) st₁ log₁) := by
  induction s₁ generalizing start st log with
  | zero => simp [runXMSSRounds]
  | succ s₁ ih =>
    have hadd : s₁ + 1 + s₂ = (s₁ + s₂) + 1 := by omega
    conv_lhs => rw [show runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
        start (s₁ + 1 + s₂) hbound st log = runXMSSRounds spec params hspec layer tree seed skPRF
        leafSKs wotsPKs A start ((s₁ + s₂) + 1) (by omega) st log by congr 1]
    simp only [runXMSSRounds, ProbComp.eval_bind, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨msg, st₁⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun st₂ _ => ?_
    simpa only [ProbComp.eval_bind, Nat.add_assoc, Nat.add_comm 1 s₁] using
      ih (start + 1) (by omega) st₂ _

private theorem runXMSSRounds_update_of_not_mem (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed skPRF : FixedBytes params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    {State : Type} (A : XMSSStatefulForger params State) (u : Fin (2 ^ params.h))
    (skU : Fin params.wots.len → FixedBytes params.wots.n)
    (start steps : ℕ) (hbound : start + steps ≤ 2 ^ params.h)
    (hnot : u.val < start ∨ start + steps ≤ u.val) (st : State)
    (log : (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) :
    runXMSSRounds spec params hspec layer tree seed skPRF (Function.update leafSKs u skU) wotsPKs A
        start steps hbound st log =
      runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
        start steps hbound st log := by
  induction steps generalizing start st log with
  | zero => rfl
  | succ s ih =>
    have hne : (⟨start, by omega⟩ : Fin (2 ^ params.h)) ≠ u := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp only [runXMSSRounds, Function.update_of_ne hne]
    congr 1; funext ⟨msg, st₁⟩; congr 1; funext st₂
    exact ih (start + 1) (by omega) (by omega) st₂ _

private theorem log_preserved_of_runXMSSRounds {spec : XMSSHashSpec} {params : XMSSParams}
    {hspec : spec.n = params.wots.n} {layer : Fin (2 ^ 32)} {tree : Fin (2 ^ 64)}
    {seed skPRF : FixedBytes params.wots.n}
    {leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n}
    {wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n}
    {State : Type} {A : XMSSStatefulForger params State} {start steps : ℕ}
    {hbound : start + steps ≤ 2 ^ params.h} {st st' : State}
    {log log' : (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)}
    (hsupp : (st', log') ∈ (ProbComp.eval (runXMSSRounds spec params hspec layer tree seed skPRF
      leafSKs wotsPKs A start steps hbound st log)).support) :
    ∀ u : Fin (2 ^ params.h), u.val < start → log'.1 u = log.1 u ∧ log'.2 u = log.2 u := by
  induction steps generalizing start st log with
  | zero =>
    simp only [runXMSSRounds, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hsupp
    intro u _; rw [hsupp.2]; exact ⟨rfl, rfl⟩
  | succ s ih =>
    simp only [runXMSSRounds, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsupp
    obtain ⟨⟨msg, st₁⟩, _, st₂, _, hrest⟩ := hsupp
    intro u hu
    have hne : u ≠ (⟨start, by omega⟩ : Fin (2 ^ params.h)) := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hprev := ih hrest u (by omega)
    simpa only [Function.update_of_ne hne] using hprev

/-- Freshness predicate: `mStar` was never queried on any signed leaf. -/
@[expose] def xmssFresh (params : XMSSParams)
    (log : (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte))
    (mStar : List Byte) : Bool :=
  decide (∀ u : Fin (2 ^ params.h), log.1 u = true → log.2 u ≠ mStar)

/-- Execute the stateful `q`-query XMSS `EUF-CMA` body for a given `(leafSKs, seed, skPRF)` tuple,
returning the win bit `Bool`. -/
@[expose] noncomputable def xmssEufCmaBody (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (seed skPRF : FixedBytes params.wots.n) : ProbComp Bool := do
  let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
  let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
  let st₀ ← A.init root seed
  let (st, log) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A 0 q
    (by omega) st₀ (emptyXMSSLog params)
  let (mStar, sigStar) ← A.finish st
  return xmssFresh params log mStar &&
    xmssVerify spec params hspec layer tree ⟨root.toList, seed.toList⟩ mStar sigStar.toByteSig

/-- Stateful `q`-query `EUF-CMA` game for XMSS with independent uniform `leafSKs` (`q ≤ 2 ^ h`). -/
@[expose] noncomputable def xmssEufCmaGame (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) : Game :=
  ProbComp.eval do
    let leafSKs ← sampleXMSSLeafSKs params
    let seed ← sampleFixedBytes params.wots.n
    let skPRF ← sampleFixedBytes params.wots.n
    xmssEufCmaBody spec params hspec layer tree q hq A leafSKs seed skPRF

/-- Stateful `q`-query `EUF-CMA` game for XMSS with `SK_SEED`-derived leaf secret keys
(`deriveLeafSKsFromSeed`, RFC 8391 Section 4.1.7). -/
@[expose] noncomputable def xmssEufCmaGameWithSeed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) : Game :=
  ProbComp.eval do
    let skSeed ← sampleFixedBytes params.wots.n
    let leafSKs := deriveLeafSKsFromSeed spec params hspec layer tree skSeed
    let seed ← sampleFixedBytes params.wots.n
    let skPRF ← sampleFixedBytes params.wots.n
    xmssEufCmaBody spec params hspec layer tree q hq A leafSKs seed skPRF

/-- Real side of the XMSS leaf-key `PRF` indistinguishability game: gives `D` leaf keys derived
from a uniform master `skSeed` via `deriveLeafSKsFromSeed`. -/
@[expose] noncomputable def xmssSeedPRFReal (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (D : (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) → ProbComp Bool) :
    Game :=
  ProbComp.eval do
    let skSeed ← sampleFixedBytes params.wots.n
    D (deriveLeafSKsFromSeed spec params hspec layer tree skSeed)

/-- Ideal (random) side of the XMSS leaf-key `PRF` indistinguishability game: gives `D`
independent uniform leaf keys `sampleXMSSLeafSKs`. -/
@[expose] noncomputable def xmssSeedPRFRand (params : XMSSParams)
    (D : (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) → ProbComp Bool) :
    Game :=
  ProbComp.eval do
    let leafSKs ← sampleXMSSLeafSKs params
    D leafSKs

/-- Explicit `PRF` distinguisher `D_prf(A)`: runs `xmssEufCmaBody` on the supplied `leafSKs` and
returns whether `A` produces a valid forgery. -/
@[expose] noncomputable def xmssPRFDistinguisher (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) :
    (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) → ProbComp Bool :=
  fun leafSKs => do
    let seed ← sampleFixedBytes params.wots.n
    let skPRF ← sampleFixedBytes params.wots.n
    xmssEufCmaBody spec params hspec layer tree q hq A leafSKs seed skPRF

/-- XMSS target-collision game (`H_msg` or `randHash` collision under sampled `(seed, skPRF,
leafSKs)`). -/
@[expose] noncomputable def xmssTCRGame (spec : XMSSHashSpec) (params : XMSSParams)
    (B : FixedBytes params.wots.n × FixedBytes params.wots.n ×
        (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) →
      ProbComp XMSSCollision) : Game :=
  ProbComp.eval do
    let leafSKs ← sampleXMSSLeafSKs params
    let seed ← sampleFixedBytes params.wots.n
    let skPRF ← sampleFixedBytes params.wots.n
    let col ← B (seed, skPRF, leafSKs)
    return col.wins spec seed.toList

/-- Deterministic XMSS collision extractor from `(seed, skPRF, leafSKs, log, m*, sig*)`: checks
first for an `H_msg` collision against the message queried at leaf `sig*.idx`, and otherwise
extracts an `ltree` or Merkle `randHash` collision via `extractXMSSNodeCollision`. -/
def xmssExtractCollision (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed skPRF : FixedBytes params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (log : (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte))
    (mStar : List Byte) (sigStar : XMSSFixedSig params) : XMSSCollision :=
  let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
  let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
  let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
  let rU := xmssLeafRandomizer spec params hspec skPRF sigStar.idx
  let mU := log.2 sigStar.idx
  let digestU := xmssMessageDigestFixed spec params hspec rU root sigStar.idx mU
  if log.1 sigStar.idx && decide (digestStar = digestU) then
    let idxBytes := (natToFixedBytesBE params.wots.n sigStar.idx.val).toList
    ⟨true, ADRS.hashTree layer tree 0 0 0,
      sigStar.r.toList ++ root.toList ++ idxBytes, mStar,
      rU.toList ++ root.toList ++ idxBytes, mU⟩
  else
    let otsADRS := ADRS.ots layer tree ⟨sigStar.idx.val, lt_trans sigStar.idx.isLt params.h_lt⟩
      0 0 0
    let candPK := wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec sigStar.wotsSig)
      digestStar.toList (FixedBytes.length_toList digestStar) seed.toList otsADRS
    extractXMSSNodeCollision spec params seed.toList layer tree
      (fun u => toByteListVec (wotsPKs u)) sigStar.idx candPK (toByteListVec sigStar.authPath)

/-- Explicit XMSS TCR reduction `B_tcr(A)`: runs `A` in the stateful game and applies
`xmssExtractCollision`. -/
@[expose] noncomputable def xmssTCRFinder (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) :
    FixedBytes params.wots.n × FixedBytes params.wots.n ×
        (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) →
      ProbComp XMSSCollision := fun ⟨seed, skPRF, leafSKs⟩ => do
  let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
  let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
  let st₀ ← A.init root seed
  let (st, log) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A 0 q
    (by omega) st₀ (emptyXMSSLog params)
  let (mStar, sigStar) ← A.finish st
  return xmssExtractCollision spec params hspec layer tree seed skPRF leafSKs log mStar sigStar

/-- Internal state carried between Stage 1 and Stage 2 of `xmssWOTSForgerAt`. -/
structure XMSSToWOTSForgerState (params : XMSSParams) (State : Type) where
  /-- Sampled sibling-leaf WOTS+ secret keys. -/
  otherSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n
  /-- Sampled `SK_PRF` key. -/
  skPRF : FixedBytes params.wots.n
  /-- Saved stateful adversary state after leaf `u`'s query (when `u < q`). -/
  advState : State
  /-- Pre-computed forged digest `M'*` (when `u ≥ q`). -/
  precomputedDigest : FixedBytes params.wots.n
  /-- Pre-computed WOTS+ signature `sig*.wotsSig` (when `u ≥ q`). -/
  precomputedSig : Fin params.wots.len → FixedBytes params.wots.n

section
variable {State : Type}

/-- Framed encoding of `XMSSToWOTSForgerState`. -/
enc_structure encXMSSToWOTSForgerState (params : XMSSParams)
    (encState : State ↪ List Bool) : XMSSToWOTSForgerState params State where
  otherSKs : (encXMSSLeafSKs params),
  skPRF : (encFixedBytes params.wots.n),
  advState : encState,
  precomputedDigest : (encFixedBytes params.wots.n),
  precomputedSig : (encFixedBytesVec params.wots.len params.wots.n)

end

/-- Explicit per-leaf WOTS+ one-time forger `B_wots(u, A)` reducing an XMSS forgery at leaf `u` to
`wotsOneTimeEufCmaGame` at `ADRS.ots layer tree u 0 0 0`. -/
@[expose] noncomputable def xmssWOTSForgerAt (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) (u : Fin (2 ^ params.h)) {State : Type}
    (A : XMSSStatefulForger params State) :
    WOTSOneTimeForger params.wots (XMSSToWOTSForgerState params State) where
  chooseMsg pkU seed := do
    let otherSKs ← sampleXMSSLeafSKs params
    let skPRF ← sampleFixedBytes params.wots.n
    let wotsPKs :=
      Function.update (xmssHonestWotsPKsFixed spec params hspec layer tree seed otherSKs) u pkU
    let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
    let st₀ ← A.init root seed
    if hu : u.val < q then
      let (stU, _) ← runXMSSRounds spec params hspec layer tree seed skPRF otherSKs wotsPKs A
        0 u.val (by omega) st₀ (emptyXMSSLog params)
      let (mU, stAfterQ) ← A.queryMsg stU
      let rU := xmssLeafRandomizer spec params hspec skPRF u
      let digestU := xmssMessageDigestFixed spec params hspec rU root u mU
      return (digestU, ⟨otherSKs, skPRF, stAfterQ, zeroFixedBytes _, fun _ => zeroFixedBytes _⟩)
    else
      let (stEnd, _) ← runXMSSRounds spec params hspec layer tree seed skPRF otherSKs wotsPKs A
        0 q (by omega) st₀ (emptyXMSSLog params)
      let (mStar, sigStar) ← A.finish stEnd
      let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
      return (flipFirstByte digestStar, ⟨otherSKs, skPRF, stEnd, digestStar, sigStar.wotsSig⟩)
  forge pkU seed st σU :=
    if hu : u.val < q then do
      let wotsPKs :=
        Function.update (xmssHonestWotsPKsFixed spec params hspec layer tree seed st.otherSKs) u pkU
      let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
      let rU := xmssLeafRandomizer spec params hspec st.skPRF u
      let authU := xmssAuthPathFixed spec params hspec layer tree seed wotsPKs u
      let stNext ← A.receiveSig st.advState ⟨u, rU, σU, authU⟩
      let (stEnd, _) ← runXMSSRounds spec params hspec layer tree seed st.skPRF st.otherSKs wotsPKs
        A (u.val + 1) (q - 1 - u.val) (by omega) stNext (emptyXMSSLog params)
      let (mStar, sigStar) ← A.finish stEnd
      let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
      return (digestStar, sigStar.wotsSig)
    else
      pure (st.precomputedDigest, st.precomputedSig)

private theorem xmssHonestWotsPKsFixed_update (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed : FixedBytes params.wots.n)
    (otherSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (u : Fin (2 ^ params.h)) (skU : Fin params.wots.len → FixedBytes params.wots.n) :
    Function.update (xmssHonestWotsPKsFixed spec params hspec layer tree seed otherSKs) u
        (wotsGenPKFixed spec.toWOTSHashSpec params.wots hspec skU seed
          (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)) =
      xmssHonestWotsPKsFixed spec params hspec layer tree seed
        (Function.update otherSKs u skU) := by
  funext v
  by_cases hv : v = u
  · subst hv; simp only [Function.update_self, xmssHonestWotsPKsFixed]
  · simp only [Function.update_of_ne hv, xmssHonestWotsPKsFixed]

private theorem eval_wotsGame_xmssWOTSForgerAt_lt (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) (u : Fin (2 ^ params.h)) (hu : u.val < q)
    {State : Type} (A : XMSSStatefulForger params State) :
    wotsOneTimeEufCmaGame spec.toWOTSHashSpec params.wots hspec
        (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
        (xmssWOTSForgerAt spec params hspec layer tree q hq u A) =
      ProbComp.eval (do
        let leafSKs ← sampleXMSSLeafSKs params
        let seed ← sampleFixedBytes params.wots.n
        let skPRF ← sampleFixedBytes params.wots.n
        let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
        let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
        let st₀ ← A.init root seed
        let (stU, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
          0 u.val (by omega) st₀ (emptyXMSSLog params)
        let (mU, stAfterQ) ← A.queryMsg stU
        let rU := xmssLeafRandomizer spec params hspec skPRF u
        let digestU := xmssMessageDigestFixed spec params hspec rU root u mU
        let otsADRS := ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0
        let σU := wotsSignFixed spec.toWOTSHashSpec params.wots hspec (leafSKs u) digestU seed
          otsADRS
        let stNext ← A.receiveSig stAfterQ
          ⟨u, rU, σU, xmssAuthPathFixed spec params hspec layer tree seed wotsPKs u⟩
        let (stEnd, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
          (u.val + 1) (q - 1 - u.val) (by omega) stNext (emptyXMSSLog params)
        let (mStar, sigStar) ← A.finish stEnd
        let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
        return decide (digestStar ≠ digestU) &&
          wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u)) digestStar.toList
            (toByteListVec sigStar.wotsSig) seed.toList otsADRS) := by
  let otsADRS := ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0
  let body : (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) →
      FixedBytes params.wots.n → PMF Bool := fun leafSKs seed =>
    ProbComp.eval (do
      let skPRF ← sampleFixedBytes params.wots.n
      let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
      let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
      let st₀ ← A.init root seed
      let (stU, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
        0 u.val (by omega) st₀ (emptyXMSSLog params)
      let (mU, stAfterQ) ← A.queryMsg stU
      let rU := xmssLeafRandomizer spec params hspec skPRF u
      let digestU := xmssMessageDigestFixed spec params hspec rU root u mU
      let σU := wotsSignFixed spec.toWOTSHashSpec params.wots hspec (leafSKs u) digestU seed
        otsADRS
      let stNext ← A.receiveSig stAfterQ
        ⟨u, rU, σU, xmssAuthPathFixed spec params hspec layer tree seed wotsPKs u⟩
      let (stEnd, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
        (u.val + 1) (q - 1 - u.val) (by omega) stNext (emptyXMSSLog params)
      let (mStar, sigStar) ← A.finish stEnd
      let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
      return decide (digestStar ≠ digestU) &&
        wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u)) digestStar.toList
          (toByteListVec sigStar.wotsSig) seed.toList otsADRS)
  rw [ProbComp.eval_bind]
  have hcomm : (ProbComp.eval (sampleXMSSLeafSKs params)).bind
      (fun leafSKs => (ProbComp.eval (sampleFixedBytes params.wots.n)).bind (body leafSKs)) =
      (ProbComp.eval (sampleFixedBytes params.wots.n)).bind
      (fun seed => (ProbComp.eval (sampleXMSSLeafSKs params)).bind fun leafSKs =>
        body leafSKs seed) := PMF.bind_comm _ _ _
  have hrhs : ProbComp.eval (do
        let leafSKs ← sampleXMSSLeafSKs params
        let seed ← sampleFixedBytes params.wots.n
        let skPRF ← sampleFixedBytes params.wots.n
        let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
        let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
        let st₀ ← A.init root seed
        let (stU, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
          0 u.val (by omega) st₀ (emptyXMSSLog params)
        let (mU, stAfterQ) ← A.queryMsg stU
        let rU := xmssLeafRandomizer spec params hspec skPRF u
        let digestU := xmssMessageDigestFixed spec params hspec rU root u mU
        let σU := wotsSignFixed spec.toWOTSHashSpec params.wots hspec (leafSKs u) digestU seed
          otsADRS
        let stNext ← A.receiveSig stAfterQ
          ⟨u, rU, σU, xmssAuthPathFixed spec params hspec layer tree seed wotsPKs u⟩
        let (stEnd, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
          (u.val + 1) (q - 1 - u.val) (by omega) stNext (emptyXMSSLog params)
        let (mStar, sigStar) ← A.finish stEnd
        let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
        return decide (digestStar ≠ digestU) &&
          wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u)) digestStar.toList
            (toByteListVec sigStar.wotsSig) seed.toList otsADRS) =
      (ProbComp.eval (sampleXMSSLeafSKs params)).bind
        (fun leafSKs => (ProbComp.eval (sampleFixedBytes params.wots.n)).bind (body leafSKs)) := by
    simp only [body, ProbComp.eval_bind]
  rw [← ProbComp.eval_bind, hrhs, hcomm]
  simp only [wotsOneTimeEufCmaGame, xmssWOTSForgerAt, hu, ↓reduceDIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
  conv_rhs => rw [← eval_sampleXMSSLeafSKs_update params u]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun skU _ =>
    PMF.bind_congr_on_support _ _ _ fun otherSKs _ => ?_
  have hpk := xmssHonestWotsPKsFixed_update spec params hspec layer tree seed otherSKs u skU
  simp only [body, hpk, Function.update_self, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun skPRF _ =>
    PMF.bind_congr_on_support _ _ _ fun st₀ _ => ?_
  rw [runXMSSRounds_update_of_not_mem spec params hspec layer tree seed skPRF otherSKs _ A u skU
    0 u.val (by omega) (by omega)]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨stU, _⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨mU, stAfterQ⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun stNext _ => ?_
  rw [runXMSSRounds_update_of_not_mem spec params hspec layer tree seed skPRF otherSKs _ A u skU
    (u.val + 1) (q - 1 - u.val) (by omega) (by omega)]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨stEnd, _⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨mStar, sigStar⟩ _ => ?_
  simp only [xmssHonestWotsPKsFixed, Function.update_self, otsADRS]

private theorem eval_wotsGame_xmssWOTSForgerAt_ge (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) (u : Fin (2 ^ params.h)) (hu : ¬ u.val < q)
    {State : Type} (A : XMSSStatefulForger params State) :
    wotsOneTimeEufCmaGame spec.toWOTSHashSpec params.wots hspec
        (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
        (xmssWOTSForgerAt spec params hspec layer tree q hq u A) =
      ProbComp.eval (do
        let leafSKs ← sampleXMSSLeafSKs params
        let seed ← sampleFixedBytes params.wots.n
        let skPRF ← sampleFixedBytes params.wots.n
        let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
        let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
        let st₀ ← A.init root seed
        let (stEnd, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
          0 q (by omega) st₀ (emptyXMSSLog params)
        let (mStar, sigStar) ← A.finish stEnd
        let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
        return wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u))
          digestStar.toList (toByteListVec sigStar.wotsSig) seed.toList
          (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)) := by
  let otsADRS := ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0
  let body : (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) →
      FixedBytes params.wots.n → PMF Bool := fun leafSKs seed =>
    ProbComp.eval (do
      let skPRF ← sampleFixedBytes params.wots.n
      let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
      let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
      let st₀ ← A.init root seed
      let (stEnd, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
        0 q (by omega) st₀ (emptyXMSSLog params)
      let (mStar, sigStar) ← A.finish stEnd
      let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
      return wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u))
        digestStar.toList (toByteListVec sigStar.wotsSig) seed.toList otsADRS)
  have hcomm : (ProbComp.eval (sampleXMSSLeafSKs params)).bind
      (fun leafSKs => (ProbComp.eval (sampleFixedBytes params.wots.n)).bind (body leafSKs)) =
      (ProbComp.eval (sampleFixedBytes params.wots.n)).bind
      (fun seed => (ProbComp.eval (sampleXMSSLeafSKs params)).bind fun leafSKs =>
        body leafSKs seed) := PMF.bind_comm _ _ _
  have hrhs : ProbComp.eval (do
        let leafSKs ← sampleXMSSLeafSKs params
        let seed ← sampleFixedBytes params.wots.n
        let skPRF ← sampleFixedBytes params.wots.n
        let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
        let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
        let st₀ ← A.init root seed
        let (stEnd, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
          0 q (by omega) st₀ (emptyXMSSLog params)
        let (mStar, sigStar) ← A.finish stEnd
        let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
        return wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u))
          digestStar.toList (toByteListVec sigStar.wotsSig) seed.toList otsADRS) =
      (ProbComp.eval (sampleXMSSLeafSKs params)).bind
        (fun leafSKs => (ProbComp.eval (sampleFixedBytes params.wots.n)).bind (body leafSKs)) := by
    simp only [body, ProbComp.eval_bind]
  rw [hrhs, hcomm]
  simp only [wotsOneTimeEufCmaGame, xmssWOTSForgerAt, hu, ↓reduceDIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
  conv_rhs => rw [← eval_sampleXMSSLeafSKs_update params u]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun skU _ =>
    PMF.bind_congr_on_support _ _ _ fun otherSKs _ => ?_
  have hpk := xmssHonestWotsPKsFixed_update spec params hspec layer tree seed otherSKs u skU
  simp only [body, hpk, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun skPRF _ =>
    PMF.bind_congr_on_support _ _ _ fun st₀ _ => ?_
  rw [runXMSSRounds_update_of_not_mem spec params hspec layer tree seed skPRF otherSKs _ A u skU
    0 q (by omega) (by omega)]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨stEnd, _⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨mStar, sigStar⟩ _ => ?_
  have hne := flipFirstByte_ne params.wots.n_pos
    (xmssMessageDigestFixed spec params hspec sigStar.r
      (xmssTreeRootFixed spec params hspec layer tree seed
        (xmssHonestWotsPKsFixed spec params hspec layer tree seed
          (Function.update otherSKs u skU))) sigStar.idx mStar)
  simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and, xmssHonestWotsPKsFixed,
    Function.update_self, otsADRS]

private theorem xmss_leaf_prob_le_wots (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State)
    (u : Fin (2 ^ params.h)) :
    (ProbComp.eval (do
      let leafSKs ← sampleXMSSLeafSKs params
      let seed ← sampleFixedBytes params.wots.n
      let skPRF ← sampleFixedBytes params.wots.n
      let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
      let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
      let st₀ ← A.init root seed
      let (st, log) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
        0 q (by omega) st₀ (emptyXMSSLog params)
      let (mStar, sigStar) ← A.finish st
      let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
      let rU := xmssLeafRandomizer spec params hspec skPRF sigStar.idx
      let digestU :=
        xmssMessageDigestFixed spec params hspec rU root sigStar.idx (log.2 sigStar.idx)
      let otsADRS := ADRS.ots layer tree ⟨sigStar.idx.val, lt_trans sigStar.idx.isLt params.h_lt⟩
        0 0 0
      return decide (sigStar.idx = u ∧
        (log.1 sigStar.idx = true → digestStar ≠ digestU) ∧
        wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec sigStar.wotsSig)
          digestStar.toList (FixedBytes.length_toList digestStar) seed.toList otsADRS =
          toByteListVec (wotsPKs sigStar.idx)))) true ≤
    wotsOneTimeEufCmaGame spec.toWOTSHashSpec params.wots hspec
      (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
      (xmssWOTSForgerAt spec params hspec layer tree q hq u A) true := by
  by_cases hu : u.val < q
  · rw [eval_wotsGame_xmssWOTSForgerAt_lt spec params hspec layer tree q hq u hu A]
    simp only [ProbComp.eval_bind]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun leafSKs => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun seed => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun skPRF => mul_le_mul_of_nonneg_left ?_ zero_le
    set wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
    set root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun st₀ => mul_le_mul_of_nonneg_left ?_ zero_le
    have hsplit : q = u.val + (1 + (q - 1 - u.val)) := by omega
    have hr := eval_runXMSSRounds_add spec params hspec layer tree seed skPRF leafSKs wotsPKs A
      0 u.val (1 + (q - 1 - u.val)) (by omega) st₀ (emptyXMSSLog params)
    have hrr : ProbComp.eval (runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs
        A 0 q (by omega) st₀ (emptyXMSSLog params)) =
        ProbComp.eval (do
          let (stU, logU) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs
            A 0 u.val (by omega) st₀ (emptyXMSSLog params)
          let (mU, stAfterQ) ← A.queryMsg stU
          let rU := xmssLeafRandomizer spec params hspec skPRF u
          let digestU := xmssMessageDigestFixed spec params hspec rU root u mU
          let otsADRS := ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0
          let σU := wotsSignFixed spec.toWOTSHashSpec params.wots hspec (leafSKs u) digestU seed
            otsADRS
          let stNext ← A.receiveSig stAfterQ
            ⟨u, rU, σU, xmssAuthPathFixed spec params hspec layer tree seed wotsPKs u⟩
          runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A (u.val + 1)
            (q - 1 - u.val) (by omega) stNext
            (Function.update logU.1 u true, Function.update logU.2 u mU)) := by
      have heq : runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A 0 q
          (by omega) st₀ (emptyXMSSLog params) = runXMSSRounds spec params hspec layer tree seed
          skPRF leafSKs wotsPKs A 0 (u.val + (1 + (q - 1 - u.val))) (by omega) st₀
          (emptyXMSSLog params) := by congr 1
      rw [heq, hr]
      simp only [ProbComp.eval_bind]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨stU, logU⟩ _ => ?_
      have hr2 := eval_runXMSSRounds_add spec params hspec layer tree seed skPRF leafSKs wotsPKs A
        u.val 1 (q - 1 - u.val) (by omega) stU logU
      simpa only [Nat.zero_add, runXMSSRounds, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind] using hr2
    rw [hrr]
    simp only [ProbComp.eval_bind, PMF.bind_bind]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨stU, logU⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨mU, stAfterQ⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun stNext => mul_le_mul_of_nonneg_left ?_ zero_le
    have hlogDrop : ∀ {start steps} {hb : start + steps ≤ 2 ^ params.h} {st}
        {log₁ log₂ : (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)},
        (ProbComp.eval (runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
          start steps hb st log₁)).map Prod.fst =
        (ProbComp.eval (runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
          start steps hb st log₂)).map Prod.fst := by
      intro start steps hb st log₁ log₂
      induction steps generalizing start st log₁ log₂ with
      | zero => simp [runXMSSRounds]
      | succ s ih =>
        simp only [runXMSSRounds, ProbComp.eval_bind, PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨m, s₁⟩ _ =>
          PMF.bind_congr_on_support _ _ _ fun s₂ _ => ih
    let rU := xmssLeafRandomizer spec params hspec skPRF u
    let digestU := xmssMessageDigestFixed spec params hspec rU root u mU
    let otsADRS := ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0
    have hrhsMap :
        (ProbComp.eval (runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
            (u.val + 1) (q - 1 - u.val) (by omega) stNext (emptyXMSSLog params))).bind
          (fun p => (ProbComp.eval (A.finish p.1)).bind fun q =>
            let dS := xmssMessageDigestFixed spec params hspec q.2.r root q.2.idx q.1
            PMF.pure (decide (dS ≠ digestU) &&
              wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u)) dS.toList
                (toByteListVec q.2.wotsSig) seed.toList otsADRS)) =
        (ProbComp.eval (runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
            (u.val + 1) (q - 1 - u.val) (by omega) stNext
            (Function.update logU.1 u true, Function.update logU.2 u mU))).bind
          (fun p => (ProbComp.eval (A.finish p.1)).bind fun q =>
            let dS := xmssMessageDigestFixed spec params hspec q.2.r root q.2.idx q.1
            PMF.pure (decide (dS ≠ digestU) &&
              wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u)) dS.toList
                (toByteListVec q.2.wotsSig) seed.toList otsADRS)) := by
      have h1 := congrArg (fun d => d.bind fun stEnd =>
        (ProbComp.eval (A.finish stEnd)).bind fun q =>
          let dS := xmssMessageDigestFixed spec params hspec q.2.r root q.2.idx q.1
          PMF.pure (decide (dS ≠ digestU) &&
            wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u)) dS.toList
              (toByteListVec q.2.wotsSig) seed.toList otsADRS))
        (hlogDrop (start := u.val + 1) (steps := q - 1 - u.val) (hb := by omega) (st := stNext)
          (log₁ := emptyXMSSLog params)
          (log₂ := (Function.update logU.1 u true, Function.update logU.2 u mU)))
      simpa only [PMF.bind_map, Function.comp_def] using h1
    simp only [ProbComp.eval_pure]
    rw [hrhsMap, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨stEnd, logEnd⟩ => ?_
    by_cases hsupp : (stEnd, logEnd) ∈
        (ProbComp.eval (runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
          (u.val + 1) (q - 1 - u.val) (by omega) stNext
          (Function.update logU.1 u true, Function.update logU.2 u mU))).support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hpres := log_preserved_of_runXMSSRounds hsupp u (by omega)
      simp only [Function.update_self] at hpres
      simp only [PMF.bind_apply]
      refine tsum_le_tsum fun ⟨mStar, sigStar⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
      set dS := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
      by_cases hw : sigStar.idx = u ∧
          (logEnd.1 sigStar.idx = true →
            dS ≠ xmssMessageDigestFixed spec params hspec
              (xmssLeafRandomizer spec params hspec skPRF sigStar.idx) root sigStar.idx
              (logEnd.2 sigStar.idx)) ∧
          wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec sigStar.wotsSig)
            dS.toList (FixedBytes.length_toList dS) seed.toList
            (ADRS.ots layer tree ⟨sigStar.idx.val, lt_trans sigStar.idx.isLt params.h_lt⟩ 0 0 0) =
            toByteListVec (wotsPKs sigStar.idx)
      · rcases hw with ⟨hqEq, hneD, hpkEq⟩
        have hneDig : dS ≠ digestU := by
          have h1 := hneD (by rw [hqEq]; exact hpres.1)
          simpa only [hqEq, hpres.2, digestU, rU] using h1
        have hver : wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u))
            dS.toList (toByteListVec sigStar.wotsSig) seed.toList otsADRS = true := by
          simp only [wotsVerify, FixedBytes.length_toList, ↓reduceDIte, decide_eq_true_eq]
          exact ⟨fun _ => FixedBytes.length_toList _, by simpa only [hqEq, otsADRS] using hpkEq⟩
        have hd : decide (sigStar.idx = u ∧
            (logEnd.1 sigStar.idx = true →
              dS ≠ xmssMessageDigestFixed spec params hspec
                (xmssLeafRandomizer spec params hspec skPRF sigStar.idx) root sigStar.idx
                (logEnd.2 sigStar.idx)) ∧
            wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec sigStar.wotsSig)
              dS.toList (FixedBytes.length_toList dS) seed.toList
              (ADRS.ots layer tree ⟨sigStar.idx.val, lt_trans sigStar.idx.isLt params.h_lt⟩ 0 0 0) =
              toByteListVec (wotsPKs sigStar.idx)) = true :=
          decide_eq_true ⟨hqEq, hneD, hpkEq⟩
        rw [hd]
        simp only [hneDig, ne_eq, not_false_eq_true, decide_true, hver, Bool.and_self, le_refl]
      · simp only [hw, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    · have h0 : ProbComp.eval (runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs
          A (u.val + 1) (q - 1 - u.val) (by omega) stNext
          (Function.update logU.1 u true, Function.update logU.2 u mU)) (stEnd, logEnd) = 0 := by
        simpa only [PMF.mem_support_iff, not_not] using hsupp
      simp only [h0, zero_mul, le_refl]
  · rw [eval_wotsGame_xmssWOTSForgerAt_ge spec params hspec layer tree q hq u hu A]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
    refine tsum_le_tsum fun leafSKs => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun seed => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun skPRF => mul_le_mul_of_nonneg_left ?_ zero_le
    set wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
    set root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
    refine tsum_le_tsum fun st₀ => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun ⟨stEnd, logEnd⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun ⟨mStar, sigStar⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    set dS := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
    by_cases hw : sigStar.idx = u ∧
        (logEnd.1 sigStar.idx = true →
          dS ≠ xmssMessageDigestFixed spec params hspec
            (xmssLeafRandomizer spec params hspec skPRF sigStar.idx) root sigStar.idx
            (logEnd.2 sigStar.idx)) ∧
        wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec sigStar.wotsSig)
          dS.toList (FixedBytes.length_toList dS) seed.toList
          (ADRS.ots layer tree ⟨sigStar.idx.val, lt_trans sigStar.idx.isLt params.h_lt⟩ 0 0 0) =
          toByteListVec (wotsPKs sigStar.idx)
    · rcases hw with ⟨hqEq, _, hpkEq⟩
      have hver : wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u))
          dS.toList (toByteListVec sigStar.wotsSig) seed.toList
          (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0) = true := by
        simp only [wotsVerify, FixedBytes.length_toList, ↓reduceDIte, decide_eq_true_eq]
        exact ⟨fun _ => FixedBytes.length_toList _, by simpa only [hqEq] using hpkEq⟩
      simp only [hver, PMF.pure_apply_self, PMF.coe_le_one]
    · simp only [hw, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

/-- **Stateful XMSS `EUF-CMA` reduction theorem (RFC 8391 Section 4.1)**: for independent leaf
keys, the forgery probability of any `q`-query adaptive stateful XMSS adversary (`q ≤ 2 ^ h`) is
bounded by the `H_msg`/L-tree/Merkle target-collision probability of `xmssTCRFinder` plus the sum
of the per-leaf one-time WOTS+ forgery probabilities of `xmssWOTSForgerAt`. -/
theorem xmss_eufCma_bound (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) :
    Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A) ≤
      Game.succProbability
        (xmssTCRGame spec params (xmssTCRFinder spec params hspec layer tree q hq A)) +
      ∑ u : Fin (2 ^ params.h),
        Game.succProbability (wotsOneTimeEufCmaGame spec.toWOTSHashSpec params.wots hspec
          (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
          (xmssWOTSForgerAt spec params hspec layer tree q hq u A)) := by
  have hsum :
      (Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A) : ℝ≥0∞) ≤
      (Game.succProbability
        (xmssTCRGame spec params (xmssTCRFinder spec params hspec layer tree q hq A)) : ℝ≥0∞) +
      ∑ u : Fin (2 ^ params.h),
        (Game.succProbability (wotsOneTimeEufCmaGame spec.toWOTSHashSpec params.wots hspec
          (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
          (xmssWOTSForgerAt spec params hspec layer tree q hq u A)) : ℝ≥0∞) := by
    simp only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    have hwotsSum :
        (∑ u : Fin (2 ^ params.h), (ProbComp.eval (do
          let leafSKs ← sampleXMSSLeafSKs params
          let seed ← sampleFixedBytes params.wots.n
          let skPRF ← sampleFixedBytes params.wots.n
          let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
          let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
          let st₀ ← A.init root seed
          let (st, log) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
            0 q (by omega) st₀ (emptyXMSSLog params)
          let (mStar, sigStar) ← A.finish st
          let digestStar :=
            xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
          let rU := xmssLeafRandomizer spec params hspec skPRF sigStar.idx
          let digestU :=
            xmssMessageDigestFixed spec params hspec rU root sigStar.idx (log.2 sigStar.idx)
          let otsADRS :=
            ADRS.ots layer tree ⟨sigStar.idx.val, lt_trans sigStar.idx.isLt params.h_lt⟩ 0 0 0
          return decide (sigStar.idx = u ∧
            (log.1 sigStar.idx = true → digestStar ≠ digestU) ∧
            wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec sigStar.wotsSig)
              digestStar.toList (FixedBytes.length_toList digestStar) seed.toList otsADRS =
              toByteListVec (wotsPKs sigStar.idx)))) true) ≤
        ∑ u : Fin (2 ^ params.h), wotsOneTimeEufCmaGame spec.toWOTSHashSpec params.wots hspec
          (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
          (xmssWOTSForgerAt spec params hspec layer tree q hq u A) true :=
      Finset.sum_le_sum fun u _ => xmss_leaf_prob_le_wots spec params hspec layer tree q hq A u
    refine le_trans ?_ (add_le_add le_rfl hwotsSum)
    have hswap : ∀ {α : Type} {k : ℕ} (f : Fin k → α → ℝ≥0∞),
        (∑ u : Fin k, ∑' x : α, f u x) = ∑' x : α, ∑ u : Fin k, f u x := fun f => by
      classical
      have h : ∀ (s : Finset (Fin _)),
          (∑ u ∈ s, ∑' x, f u x) = ∑' x, ∑ u ∈ s, f u x := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp only [Finset.sum_insert ha, ih, tsum_add]
      exact h Finset.univ
    simp only [xmssEufCmaGame, xmssEufCmaBody, xmssTCRGame, xmssTCRFinder, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
    rw [hswap, ← tsum_add]
    refine tsum_le_tsum fun leafSKs => ?_
    simp_rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [hswap, ← tsum_add]
    refine tsum_le_tsum fun seed => ?_
    simp_rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [hswap, ← tsum_add]
    refine tsum_le_tsum fun skPRF => ?_
    simp_rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [hswap, ← tsum_add]
    refine tsum_le_tsum fun st₀ => ?_
    simp_rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [hswap, ← tsum_add]
    refine tsum_le_tsum fun ⟨st, log⟩ => ?_
    simp_rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [hswap, ← tsum_add]
    refine tsum_le_tsum fun ⟨mStar, sigStar⟩ => ?_
    simp_rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    set wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
    set root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
    set digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
    set rU := xmssLeafRandomizer spec params hspec skPRF sigStar.idx
    set digestU := xmssMessageDigestFixed spec params hspec rU root sigStar.idx (log.2 sigStar.idx)
    set otsADRS := ADRS.ots layer tree ⟨sigStar.idx.val, lt_trans sigStar.idx.isLt params.h_lt⟩
      0 0 0
    set candPK := wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec sigStar.wotsSig)
      digestStar.toList (FixedBytes.length_toList digestStar) seed.toList otsADRS
    by_cases hwin : xmssFresh params log mStar = true ∧
        xmssVerify spec params hspec layer tree ⟨root.toList, seed.toList⟩ mStar
          sigStar.toByteSig = true
    · simp only [hwin.1, hwin.2, Bool.and_self, PMF.pure_apply_self]
      by_cases hmsgCol : log.1 sigStar.idx = true ∧ digestStar = digestU
      · have hneM : mStar ≠ log.2 sigStar.idx := by
          have hf := of_decide_eq_true (by simpa only [xmssFresh] using hwin.1)
          exact (hf sigStar.idx hmsgCol.1).symm
        have hcol : (xmssExtractCollision spec params hspec layer tree seed skPRF leafSKs log
            mStar sigStar).wins spec seed.toList = true := by
          have hcondTrue : (log.1 sigStar.idx && decide (digestStar = digestU)) = true := by
            simp only [hmsgCol.1, hmsgCol.2, decide_true, Bool.and_self]
          unfold xmssExtractCollision
          dsimp only [wotsPKs, root, digestStar, rU, digestU] at hcondTrue
          simp only [hcondTrue, ↓reduceIte, XMSSCollision.wins, decide_eq_true_eq]
          refine ⟨fun heq => hneM (Prod.mk.inj heq).2, ?_⟩
          have h1 : digestStar.toList = xmssMessageDigest spec params sigStar.r.toList root.toList
              sigStar.idx.val mStar := FixedBytes.toList_ofListExact _ _
          have h2 : digestU.toList = xmssMessageDigest spec params rU.toList root.toList
              sigStar.idx.val (log.2 sigStar.idx) := FixedBytes.toList_ofListExact _ _
          have heq := h1.symm.trans ((congrArg FixedBytes.toList hmsgCol.2).trans h2)
          simpa only [xmssMessageDigest, root, rU, wotsPKs] using heq
        simp only [hcol, PMF.pure_apply_self, le_self_add]
      · by_cases hpk : candPK = toByteListVec (wotsPKs sigStar.idx)
        · have hneD : log.1 sigStar.idx = true → digestStar ≠ digestU := fun h1 h2 =>
            hmsgCol ⟨h1, h2⟩
          have hd : decide (sigStar.idx = sigStar.idx ∧
              (log.1 sigStar.idx = true → digestStar ≠ digestU) ∧
              candPK = toByteListVec (wotsPKs sigStar.idx)) = true :=
            decide_eq_true ⟨rfl, hneD, hpk⟩
          have h1 : (1 : ℝ≥0∞) ≤ ∑ u : Fin (2 ^ params.h),
              (PMF.pure (decide (sigStar.idx = u ∧
                (log.1 sigStar.idx = true → digestStar ≠ digestU) ∧
                candPK = toByteListVec (wotsPKs sigStar.idx)))) true := by
            calc (1 : ℝ≥0∞) = (PMF.pure (decide (sigStar.idx = sigStar.idx ∧
                  (log.1 sigStar.idx = true → digestStar ≠ digestU) ∧
                  candPK = toByteListVec (wotsPKs sigStar.idx)))) true := by
                  rw [hd, PMF.pure_apply_self]
              _ ≤ _ := Finset.single_le_sum
                  (f := fun u : Fin (2 ^ params.h) =>
                    (PMF.pure (decide (sigStar.idx = u ∧
                      (log.1 sigStar.idx = true → digestStar ≠ digestU) ∧
                      candPK = toByteListVec (wotsPKs sigStar.idx)))) true)
                  (fun _ _ => zero_le) (Finset.mem_univ sigStar.idx)
          exact h1.trans le_add_self
        · have hcondFalse : (log.1 sigStar.idx && decide (digestStar = digestU)) = false := by
            cases h1 : log.1 sigStar.idx
            · rfl
            · have h2 : digestStar ≠ digestU := fun heq => hmsgCol ⟨h1, heq⟩
              simp only [Bool.true_and, decide_eq_false h2]
          have hroot :
              let ltADRS := ADRS.ltree layer tree
                ⟨sigStar.idx.val, lt_trans sigStar.idx.isLt params.h_lt⟩ 0 0 0
              let leaves : Fin (2 ^ params.h) → List Byte := fun u =>
                ltree spec params.wots (toByteListVec (wotsPKs u)) seed.toList
                  (ADRS.ltree layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
              xmssRootFromLeaf spec params seed.toList layer tree sigStar.idx
                (ltree spec params.wots candPK seed.toList ltADRS)
                (toByteListVec sigStar.authPath) =
                xmssTreeRoot spec params seed.toList layer tree leaves := by
            have hv := hwin.2
            have hlen : sigStar.r.toList.length = params.wots.n ∧
                root.toList.length = params.wots.n ∧ seed.toList.length = params.wots.n :=
              ⟨FixedBytes.length_toList _, FixedBytes.length_toList _, FixedBytes.length_toList _⟩
            simp only [xmssVerify, XMSSFixedSig.toByteSig, sigStar.idx.isLt, hlen, and_self,
              ↓reduceDIte] at hv
            have hve := (of_decide_eq_true hv).2.2
            have hdigL : digestStar.toList =
                xmssMessageDigest spec params sigStar.r.toList root.toList sigStar.idx.val mStar :=
              FixedBytes.toList_ofListExact _ _
            have hpkCongr : ∀ {d₁ d₂ : List Byte} (h₁ : d₁.length = params.wots.n)
                (h₂ : d₂.length = params.wots.n), d₁ = d₂ →
                wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec sigStar.wotsSig) d₁
                  h₁ seed.toList otsADRS =
                wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec sigStar.wotsSig) d₂
                  h₂ seed.toList otsADRS := fun _ _ h => by subst h; rfl
            have hpkEq := hpkCongr (FixedBytes.length_toList digestStar)
              ((xmssMessageDigest_length spec params hspec hlen.1 hlen.2.1 sigStar.idx.val
                mStar).trans hspec) hdigL
            have hrootL : root.toList = xmssTreeRoot spec params seed.toList layer tree
                (fun u => ltree spec params.wots (toByteListVec (wotsPKs u)) seed.toList
                  (ADRS.ltree layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)) :=
              FixedBytes.toList_ofListExact _ _
            have hfin : (⟨sigStar.idx.val, sigStar.idx.isLt⟩ : Fin (2 ^ params.h)) = sigStar.idx :=
              rfl
            simpa only [xmssRootFromSig, candPK, hpkEq, otsADRS, hfin] using
              hve.trans hrootL
          have hcol : (xmssExtractCollision spec params hspec layer tree seed skPRF leafSKs log
              mStar sigStar).wins spec seed.toList = true := by
            unfold xmssExtractCollision
            dsimp only [wotsPKs, root, digestStar, rU, digestU] at hcondFalse
            simp only [hcondFalse, Bool.false_eq_true, ↓reduceIte]
            exact extractXMSSNodeCollision_spec spec params
              (by rw [FixedBytes.length_toList, hspec]) layer tree
              (fun u i => by rw [toByteListVec, FixedBytes.length_toList, hspec]) sigStar.idx
              (fun i => chain_length spec.toWOTSHashSpec
                (by rw [toByteListVec, FixedBytes.length_toList, hspec])
                (by rw [FixedBytes.length_toList, hspec]) _ _ _ _)
              (fun l => by rw [toByteListVec, FixedBytes.length_toList, hspec]) hpk hroot
          simp only [hcol, PMF.pure_apply_self, le_self_add]
    · have hfalse : (xmssFresh params log mStar &&
          xmssVerify spec params hspec layer tree ⟨root.toList, seed.toList⟩ mStar
            sigStar.toByteSig) = false := by
        cases hf : xmssFresh params log mStar
        · rfl
        · cases hv : xmssVerify spec params hspec layer tree ⟨root.toList, seed.toList⟩ mStar
              sigStar.toByteSig
          · rfl
          · exact absurd ⟨hf, hv⟩ hwin
      simp only [hfalse, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  exact_mod_cast hsum

/-- **End-to-end concrete XMSS `EUF-CMA` security theorem (independent leaf keys)**: chains
`xmss_eufCma_bound` with `wotsPlus_oneTime_eufCma_bound` from `WOTSPlus.lean`. -/
theorem xmss_eufCma_concrete_bound (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) :
    Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A) ≤
      Game.succProbability
        (xmssTCRGame spec params (xmssTCRFinder spec params hspec layer tree q hq A)) +
      ∑ u : Fin (2 ^ params.h),
        (((params.wots.len * (params.wots.w - 1) : ℕ) : ℝ≥0) *
            Game.succProbability (wotsChainInversionGame spec.toWOTSHashSpec params.wots hspec
              (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
              (wotsChainInverter spec.toWOTSHashSpec params.wots hspec
                (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
                (xmssWOTSForgerAt spec params hspec layer tree q hq u A))) +
          Game.succProbability (wotsChainTCRGame spec.toWOTSHashSpec params.wots
            (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
            (wotsChainTCRFinder spec.toWOTSHashSpec params.wots hspec
              (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
              (xmssWOTSForgerAt spec params hspec layer tree q hq u A)))) :=
  (xmss_eufCma_bound spec params hspec layer tree q hq A).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun u _ =>
      wotsPlus_oneTime_eufCma_bound spec.toWOTSHashSpec params.wots hspec
        (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
        (xmssWOTSForgerAt spec params hspec layer tree q hq u A)))

/-- **Full RFC 8391 XMSS `EUF-CMA` security theorem with `SK_SEED` derivation (`PRF` hop)**:
bounds `xmssEufCmaGameWithSeed` by the `PRF` distinguishing advantage of `xmssPRFDistinguisher`
plus the `H_msg`/L-tree/Merkle `TCR` probability and the per-leaf WOTS+ bounds. -/
theorem xmss_withSeed_eufCma_bound (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) :
    Game.succProbability (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A) ≤
      Game.advantage
        (xmssSeedPRFReal spec params hspec layer tree
          (xmssPRFDistinguisher spec params hspec layer tree q hq A))
        (xmssSeedPRFRand params (xmssPRFDistinguisher spec params hspec layer tree q hq A)) +
      Game.succProbability
        (xmssTCRGame spec params (xmssTCRFinder spec params hspec layer tree q hq A)) +
      ∑ u : Fin (2 ^ params.h),
        Game.succProbability (wotsOneTimeEufCmaGame spec.toWOTSHashSpec params.wots hspec
          (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
          (xmssWOTSForgerAt spec params hspec layer tree q hq u A)) := by
  have hreal : xmssSeedPRFReal spec params hspec layer tree
      (xmssPRFDistinguisher spec params hspec layer tree q hq A) =
      xmssEufCmaGameWithSeed spec params hspec layer tree q hq A := rfl
  have hrand : xmssSeedPRFRand params (xmssPRFDistinguisher spec params hspec layer tree q hq A) =
      xmssEufCmaGame spec params hspec layer tree q hq A := rfl
  have hhop : Game.succProbability (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A) ≤
      Game.advantage
        (xmssSeedPRFReal spec params hspec layer tree
          (xmssPRFDistinguisher spec params hspec layer tree q hq A))
        (xmssSeedPRFRand params (xmssPRFDistinguisher spec params hspec layer tree q hq A)) +
      Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A) := by
    rw [hreal, hrand]
    have hcoe : (Game.succProbability (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A) :
        ℝ) ≤ (Game.advantage (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A)
          (xmssEufCmaGame spec params hspec layer tree q hq A) : ℝ) +
        (Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A) : ℝ) := by
      rw [Game.coe_advantage]
      linarith [le_abs_self ((Game.succProbability
        (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A) : ℝ) -
        Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A))]
    exact_mod_cast hcoe
  calc Game.succProbability (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A)
      ≤ Game.advantage _ _ +
          Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A) := hhop
    _ ≤ Game.advantage _ _ + (Game.succProbability _ + ∑ u, Game.succProbability _) :=
        add_le_add le_rfl (xmss_eufCma_bound spec params hspec layer tree q hq A)
    _ = _ := (add_assoc _ _ _).symm

private theorem computableInPolyTime_xmssDigest (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n)
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString) :
    ComputableInPolyTime
      (fun p : (FixedBytes params.wots.n × FixedBytes params.wots.n × Fin (2 ^ params.h)) ×
          List Byte => xmssMessageDigestFixed spec params hspec p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encFixedBytes params.wots.n)
        (encProd (encFixedBytes params.wots.n) (encFinEnum (Fin (2 ^ params.h))))) encByteString)
      (encFixedBytes params.wots.n) := by
  let encB := encFixedBytes params.wots.n
  let encPre := encProd encB (encProd encB (encFinEnum (Fin (2 ^ params.h))))
  let encDom := encProd encPre encByteString
  have hKey : ComputableInPolyTime
      (fun t : FixedBytes params.wots.n × FixedBytes params.wots.n × Fin (2 ^ params.h) =>
        t.1.toList ++ t.2.1.toList ++ (natToFixedBytesBE params.wots.n t.2.2.val).toList)
      encPre encByteString := ComputableInPolyTime.of_finite _
  have hRaw : ComputableInPolyTime
      (fun p : (FixedBytes params.wots.n × FixedBytes params.wots.n × Fin (2 ^ params.h)) ×
          List Byte =>
        xmssMessageDigest spec params p.1.1.toList p.1.2.1.toList p.1.2.2.val p.2)
      encDom encByteString :=
    hHMsg.comp ((hKey.comp (ComputableInPolyTime.fst encPre encByteString)).prod
      (ComputableInPolyTime.snd encPre encByteString))
  refine ComputableInPolyTime.finFn fun i => ?_
  have hget : ComputableInPolyTime
      (fun p : (FixedBytes params.wots.n × FixedBytes params.wots.n × Fin (2 ^ params.h)) ×
          List Byte =>
        (xmssMessageDigest spec params p.1.1.toList p.1.2.1.toList p.1.2.2.val p.2).getD i.val 0)
      encDom (encFinEnum Byte) := by realize_ppt
  exact hget.of_enc_eq fun p => congrArg (encFinEnum Byte) (by
    have hlen := (xmssMessageDigest_length spec params hspec (FixedBytes.length_toList p.1.1)
      (FixedBytes.length_toList p.1.2.1) p.1.2.2.val p.2).trans hspec
    have h2 : (FixedBytes.ofListExact _ hlen).toList.getD i.val 0 =
        FixedBytes.ofListExact _ hlen i := by
      rw [List.getD_eq_getElem _ _ (by rw [FixedBytes.length_toList]; exact i.isLt)]
      simp [FixedBytes.toList]
    unfold xmssMessageDigestFixed
    rw [← h2, FixedBytes.toList_ofListExact])

private theorem isPPTOn_runXMSSRounds (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : XMSSStatefulForger params State} (hA : A.IsPPT encState)
    (start steps : ℕ) (hbound : start + steps ≤ 2 ^ params.h) :
    IsPPTOn
      (encProd (encProd (encProd (encFixedBytes params.wots.n) (encFixedBytes params.wots.n))
          (encProd (encXMSSLeafSKs params) (encXMSSLeafSKs params)))
        (encProd encState (encXMSSQueryLog params)))
      (encProd encState (encXMSSQueryLog params))
      (fun p => runXMSSRounds spec params hspec layer tree p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 A
        start steps hbound p.2.1 p.2.2) := by
  have : Finite (XMSSFixedSig params) := finite_xmssFixedSig params
  let encB := encFixedBytes params.wots.n
  let encL := encXMSSLeafSKs params
  let encCtx := encProd (encProd encB encB) (encProd encL encL)
  let encLog := encXMSSQueryLog params
  let encIn := encProd encCtx (encProd encState encLog)
  induction steps generalizing start with
  | zero => exact (ComputableInPolyTime.snd encCtx (encProd encState encLog)).isPPTOn
  | succ s ih =>
    let idxFin : Fin (2 ^ params.h) := ⟨start, by omega⟩
    let encS1 := encProd encIn (encProd encByteString encState)
    let encS2 := encProd encS1 encState
    have hInCtx := ComputableInPolyTime.fst encCtx (encProd encState encLog)
    have hInR := ComputableInPolyTime.snd encCtx (encProd encState encLog)
    have hInSt := (ComputableInPolyTime.fst encState encLog).comp hInR
    have hInLog := (ComputableInPolyTime.snd encState encLog).comp hInR
    have hS1toIn := ComputableInPolyTime.fst encIn (encProd encByteString encState)
    have hS1toQ := ComputableInPolyTime.snd encIn (encProd encByteString encState)
    have hS1toMsg := (ComputableInPolyTime.fst encByteString encState).comp hS1toQ
    have hS1toSt1 := (ComputableInPolyTime.snd encByteString encState).comp hS1toQ
    have hDig := computableInPolyTime_xmssDigest spec params hspec hHMsg
    have hPre : ComputableInPolyTime
        (fun c : (FixedBytes params.wots.n × FixedBytes params.wots.n) ×
            (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
            (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) =>
          (xmssLeafRandomizer spec params hspec c.1.2 idxFin,
            xmssTreeRootFixed spec params hspec layer tree c.1.1 c.2.2, idxFin))
        encCtx (encProd encB (encProd encB (encFinEnum (Fin (2 ^ params.h))))) :=
      ComputableInPolyTime.of_finite _
    have hMkSig : ComputableInPolyTime
        (fun t : ((FixedBytes params.wots.n × FixedBytes params.wots.n) ×
            (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
            (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)) ×
            FixedBytes params.wots.n =>
          let r := xmssLeafRandomizer spec params hspec t.1.1.2 idxFin
          let otsADRS := ADRS.ots layer tree ⟨start, lt_trans (by omega) params.h_lt⟩ 0 0 0
          let ws := wotsSignFixed spec.toWOTSHashSpec params.wots hspec (t.1.2.1 idxFin) t.2
            t.1.1.1 otsADRS
          let ap := xmssAuthPathFixed spec params hspec layer tree t.1.1.1 t.1.2.2 idxFin
          (⟨idxFin, r, ws, ap⟩ : XMSSFixedSig params))
        (encProd encCtx encB) (encXMSSFixedSig params) := ComputableInPolyTime.of_finite _
    have hCtx1 := hInCtx.comp hS1toIn
    have hRecvIn : ComputableInPolyTime
        (fun p : (((FixedBytes params.wots.n × FixedBytes params.wots.n) ×
              (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
              (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)) ×
            State × ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte))) ×
            (List Byte × State) =>
          let root := xmssTreeRootFixed spec params hspec layer tree p.1.1.1.1 p.1.1.2.2
          let r := xmssLeafRandomizer spec params hspec p.1.1.1.2 idxFin
          let digest := xmssMessageDigestFixed spec params hspec r root idxFin p.2.1
          let otsADRS := ADRS.ots layer tree ⟨start, lt_trans (by omega) params.h_lt⟩ 0 0 0
          let ws := wotsSignFixed spec.toWOTSHashSpec params.wots hspec (p.1.1.2.1 idxFin) digest
            p.1.1.1.1 otsADRS
          let ap := xmssAuthPathFixed spec params hspec layer tree p.1.1.1.1 p.1.1.2.2 idxFin
          (p.2.2, (⟨idxFin, r, ws, ap⟩ : XMSSFixedSig params)))
        encS1 (encProd encState (encXMSSFixedSig params)) :=
      hS1toSt1.prod (hMkSig.comp (hCtx1.prod (hDig.comp ((hPre.comp hCtx1).prod hS1toMsg))))
    have hNextIn : ComputableInPolyTime
        (fun p : ((((FixedBytes params.wots.n × FixedBytes params.wots.n) ×
              (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
              (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)) ×
            State × ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte))) ×
            (List Byte × State)) × State =>
          (p.1.1.1, p.2,
            (Function.update p.1.1.2.2.1 idxFin true,
             Function.update p.1.1.2.2.2 idxFin p.1.2.1)))
        encS2 encIn := by
      have h2to1 := ComputableInPolyTime.fst encS1 encState
      have h2toIn := hS1toIn.comp h2to1
      have h2toMsg := hS1toMsg.comp h2to1
      have h2toLog := hInLog.comp h2toIn
      have h2toUsed := (ComputableInPolyTime.fst (encFinFn (2 ^ params.h) encBool)
        (encFinFn (2 ^ params.h) encByteString)).comp h2toLog
      have h2toMsgs := (ComputableInPolyTime.snd (encFinFn (2 ^ params.h) encBool)
        (encFinFn (2 ^ params.h) encByteString)).comp h2toLog
      have hUpdUsed : ComputableInPolyTime
          (fun f : Fin (2 ^ params.h) → Bool => Function.update f idxFin true)
          (encFinFn (2 ^ params.h) encBool) (encFinFn (2 ^ params.h) encBool) :=
        ComputableInPolyTime.of_finite _
      have hUpdMsgs : ComputableInPolyTime
          (fun p : (Fin (2 ^ params.h) → List Byte) × List Byte =>
            Function.update p.1 idxFin p.2)
          (encProd (encFinFn (2 ^ params.h) encByteString) encByteString)
          (encFinFn (2 ^ params.h) encByteString) :=
        ComputableInPolyTime.finFn fun j => by
          by_cases hj : j = idxFin
          · subst hj
            exact (ComputableInPolyTime.snd (encFinFn (2 ^ params.h) encByteString)
              encByteString).of_enc_eq fun p => congrArg encByteString (by simp)
          · exact ((ComputableInPolyTime.finFn_apply encByteString j).comp
              (ComputableInPolyTime.fst (encFinFn (2 ^ params.h) encByteString)
                encByteString)).of_enc_eq fun p =>
              congrArg encByteString (by simp [Function.update_of_ne hj])
      exact (hInCtx.comp h2toIn).prod ((ComputableInPolyTime.snd encS1 encState).prod
        ((hUpdUsed.comp h2toUsed).prod (hUpdMsgs.comp (h2toMsgs.prod h2toMsg))))
    have hrun := (hA.queryMsg.preprocess hInSt).keep_input.bind
      ((hA.receiveSig.preprocess hRecvIn).keep_input.bind
        ((ih (start + 1) (by omega)).preprocess hNextIn))
    refine hrun.congr fun p => ?_
    simp only [runXMSSRounds, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]
    rfl

private theorem computableInPolyTime_xmssFresh (params : XMSSParams) :
    ComputableInPolyTime
      (fun p : ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) × List Byte =>
        xmssFresh params p.1 p.2)
      (encProd (encXMSSQueryLog params) encByteString) encBool := by
  let encLog := encXMSSQueryLog params
  let encDom := encProd encLog encByteString
  have hLog := ComputableInPolyTime.fst encLog encByteString
  have hMsg := ComputableInPolyTime.snd encLog encByteString
  have hUsed := (ComputableInPolyTime.fst (encFinFn (2 ^ params.h) encBool)
    (encFinFn (2 ^ params.h) encByteString)).comp hLog
  have hMsgs := (ComputableInPolyTime.snd (encFinFn (2 ^ params.h) encBool)
    (encFinFn (2 ^ params.h) encByteString)).comp hLog
  have hEq : ComputableInPolyTime (fun p : List Byte × List Byte => decide (p.1 = p.2))
      (encProd encByteString encByteString) encBool := by realize_ppt
  have hEach : ComputableInPolyTime
      (fun p : ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) × List Byte =>
        fun u : Fin (2 ^ params.h) =>
          !(p.1.1 u) || !(decide (p.1.2 u = p.2)))
      encDom (encFinFn (2 ^ params.h) encBool) :=
    ComputableInPolyTime.finFn fun u => by
      have hU := (ComputableInPolyTime.finFn_apply encBool u).comp hUsed
      have hM := (ComputableInPolyTime.finFn_apply encByteString u).comp hMsgs
      have hNe := hEq.comp (hM.prod hMsg)
      have hOr : ComputableInPolyTime (fun b : Bool × Bool => !b.1 || !b.2)
          (encProd encBool encBool) encBool := ComputableInPolyTime.of_finite _
      exact hOr.comp (hU.prod hNe)
  have hAll : ComputableInPolyTime
      (fun f : Fin (2 ^ params.h) → Bool => decide (∀ u : Fin (2 ^ params.h), f u = true))
      (encFinFn (2 ^ params.h) encBool) encBool := ComputableInPolyTime.of_finite _
  exact (hAll.comp hEach).of_enc_eq fun p => congrArg encBool (by
    simp only [Function.comp_def, xmssFresh]
    refine decide_eq_decide.mpr ?_
    constructor
    · intro h u
      cases hu : p.1.1 u
      · simp
      · have hne := h u hu
        simp [decide_eq_false hne]
    · intro h u hu heq
      have h1 := h u
      simp only [hu, heq, decide_true, Bool.not_true, Bool.or_self] at h1
      exact Bool.false_ne_true h1)

/-- **Fixed-parameter strict-PPT efficiency certificate for `xmssPRFDistinguisher`**. -/
theorem isPPTOn_xmssPRFDistinguisher (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : XMSSStatefulForger params State} (hA : A.IsPPT encState) :
    IsPPTOn (encXMSSLeafSKs params) encBool
      (xmssPRFDistinguisher spec params hspec layer tree q hq A) := by
  have : Finite (XMSSFixedSig params) := finite_xmssFixedSig params
  let encB := encFixedBytes params.wots.n
  let encL := encXMSSLeafSKs params
  let encLog := encXMSSQueryLog params
  let encSig := encXMSSFixedSig params
  let encS1 := encProd (encProd encL encB) encB
  let encS2 := encProd encS1 encState
  let encS3 := encProd encS2 (encProd encState encLog)
  have hInitIn : ComputableInPolyTime
      (fun p : ((Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
          FixedBytes params.wots.n) × FixedBytes params.wots.n =>
        let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree p.1.2 p.1.1
        (xmssTreeRootFixed spec params hspec layer tree p.1.2 wotsPKs, p.1.2))
      encS1 (encProd encB encB) := ComputableInPolyTime.of_finite _
  have hRunIn : ComputableInPolyTime
      (fun p : (((Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
          FixedBytes params.wots.n) × FixedBytes params.wots.n) × State =>
        let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree p.1.1.2 p.1.1.1
        (((p.1.1.2, p.1.2), (p.1.1.1, wotsPKs)), (p.2, emptyXMSSLog params)))
      encS2 (encProd (encProd (encProd encB encB) (encProd encL encL))
        (encProd encState encLog)) := by
    have hCtx : ComputableInPolyTime
        (fun p : ((Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
            FixedBytes params.wots.n) × FixedBytes params.wots.n =>
          let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree p.1.2 p.1.1
          ((p.1.2, p.2), (p.1.1, wotsPKs)))
        encS1 (encProd (encProd encB encB) (encProd encL encL)) := ComputableInPolyTime.of_finite _
    exact (hCtx.comp (ComputableInPolyTime.fst encS1 encState)).prod
      ((ComputableInPolyTime.snd encS1 encState).prod
        (ComputableInPolyTime.const (encIn := encS2) (encOut := encLog) (emptyXMSSLog params)))
  have hFinIn := (ComputableInPolyTime.fst encState encLog).comp
    (ComputableInPolyTime.snd encS2 (encProd encState encLog))
  let fPost : ((((Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
          FixedBytes params.wots.n) × FixedBytes params.wots.n) × State) ×
        (State × ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte))) →
      (List Byte × XMSSFixedSig params) → Bool := fun s out =>
    let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree s.1.1.1.2 s.1.1.1.1
    let root := xmssTreeRootFixed spec params hspec layer tree s.1.1.1.2 wotsPKs
    xmssFresh params s.2.2 out.1 &&
      xmssVerify spec params hspec layer tree ⟨root.toList, s.1.1.1.2.toList⟩ out.1
        out.2.toByteSig
  have hPost : ComputableInPolyTime (fun p => fPost p.1 p.2)
      (encProd encS3 (encProd encByteString encSig)) encBool := by
    have h3 := ComputableInPolyTime.fst encS3 (encProd encByteString encSig)
    have hOut := ComputableInPolyTime.snd encS3 (encProd encByteString encSig)
    have hS1 := (ComputableInPolyTime.fst encS1 encState).comp
      ((ComputableInPolyTime.fst encS2 (encProd encState encLog)).comp h3)
    have hLog := (ComputableInPolyTime.snd encState encLog).comp
      ((ComputableInPolyTime.snd encS2 (encProd encState encLog)).comp h3)
    have hMStar := (ComputableInPolyTime.fst encByteString encSig).comp hOut
    have hSig := (ComputableInPolyTime.snd encByteString encSig).comp hOut
    have hFr := (computableInPolyTime_xmssFresh params).comp (hLog.prod hMStar)
    have hDig := computableInPolyTime_xmssDigest spec params hspec hHMsg
    have hPre : ComputableInPolyTime
        (fun t : (((Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
            FixedBytes params.wots.n) × FixedBytes params.wots.n) × XMSSFixedSig params =>
          let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree t.1.1.2 t.1.1.1
          let root := xmssTreeRootFixed spec params hspec layer tree t.1.1.2 wotsPKs
          (t.2.r, root, t.2.idx))
        (encProd encS1 encSig) (encProd encB (encProd encB (encFinEnum (Fin (2 ^ params.h))))) :=
      ComputableInPolyTime.of_finite _
    have hDStar := hDig.comp ((hPre.comp (hS1.prod hSig)).prod hMStar)
    have hVerFin : ComputableInPolyTime
        (fun t : ((((Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
            FixedBytes params.wots.n) × FixedBytes params.wots.n) × XMSSFixedSig params) ×
            FixedBytes params.wots.n =>
          let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree t.1.1.1.2 t.1.1.1.1
          let root := xmssTreeRootFixed spec params hspec layer tree t.1.1.1.2 wotsPKs
          decide (xmssRootFromSig spec params layer tree t.1.2.idx t.2.toList
            (FixedBytes.length_toList t.2) ⟨toByteListVec t.1.2.wotsSig,
              toByteListVec t.1.2.authPath⟩ t.1.1.1.2.toList = root.toList))
        (encProd (encProd encS1 encSig) encB) encBool := ComputableInPolyTime.of_finite _
    have hAnd : ComputableInPolyTime (fun b : Bool × Bool => b.1 && b.2)
        (encProd encBool encBool) encBool := ComputableInPolyTime.of_finite _
    exact (hAnd.comp (hFr.prod (hVerFin.comp ((hS1.prod hSig).prod hDStar)))).of_enc_eq fun p =>
      congrArg encBool (by
        simp only [Function.comp_def, fPost, xmssVerify, XMSSFixedSig.toByteSig, p.2.2.idx.isLt,
          FixedBytes.length_toList, true_and, ↓reduceDIte]
        congr 1
        refine decide_eq_decide.mpr ?_
        have hdigEq : (xmssMessageDigestFixed spec params hspec p.2.2.r
            (xmssTreeRootFixed spec params hspec layer tree p.1.1.1.1.2
              (xmssHonestWotsPKsFixed spec params hspec layer tree p.1.1.1.1.2 p.1.1.1.1.1))
            p.2.2.idx p.2.1).toList =
            xmssMessageDigest spec params p.2.2.r.toList
              (xmssTreeRootFixed spec params hspec layer tree p.1.1.1.1.2
                (xmssHonestWotsPKsFixed spec params hspec layer tree p.1.1.1.1.2
                  p.1.1.1.1.1)).toList
              p.2.2.idx.val p.2.1 := FixedBytes.toList_ofListExact _ _
        have hrc : ∀ {d₁ d₂ : List Byte} (h₁ : d₁.length = params.wots.n)
            (h₂ : d₂.length = params.wots.n), d₁ = d₂ →
            xmssRootFromSig spec params layer tree p.2.2.idx d₁ h₁
              ⟨toByteListVec p.2.2.wotsSig, toByteListVec p.2.2.authPath⟩ p.1.1.1.1.2.toList =
            xmssRootFromSig spec params layer tree p.2.2.idx d₂ h₂
              ⟨toByteListVec p.2.2.wotsSig, toByteListVec p.2.2.authPath⟩ p.1.1.1.1.2.toList :=
          fun _ _ h => by subst h; rfl
        have hlen2 : (xmssMessageDigest spec params p.2.2.r.toList
            (xmssTreeRootFixed spec params hspec layer tree p.1.1.1.1.2
              (xmssHonestWotsPKsFixed spec params hspec layer tree p.1.1.1.1.2
                p.1.1.1.1.1)).toList
            p.2.2.idx.val p.2.1).length = params.wots.n :=
          (xmssMessageDigest_length spec params hspec (FixedBytes.length_toList _)
            (FixedBytes.length_toList _) p.2.2.idx.val p.2.1).trans hspec
        rw [hrc (FixedBytes.length_toList _) hlen2 hdigEq]
        exact ⟨fun h => h.2.2, fun h =>
          ⟨fun _ => FixedBytes.length_toList _, fun _ => FixedBytes.length_toList _, h⟩⟩)
  have hrun := (isPPTOn_sampleFixedBytes encL params.wots.n).keep_input.bind
    ((isPPTOn_sampleFixedBytes (encProd encL encB) params.wots.n).keep_input.bind
      ((hA.init.preprocess hInitIn).keep_input.bind
        (((isPPTOn_runXMSSRounds spec params hspec layer tree hHMsg hA 0 q (by omega)).preprocess
            hRunIn).keep_input.bind
          ((hA.finish.preprocess hFinIn).map_with (f := fPost) hPost))))
  refine hrun.congr fun leafSKs => ?_
  simp only [xmssPRFDistinguisher, xmssEufCmaBody, fPost, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun seed _ =>
    PMF.bind_congr_on_support _ _ _ fun skPRF _ =>
      PMF.bind_congr_on_support _ _ _ fun st₀ _ =>
        PMF.bind_congr_on_support _ _ _ fun ⟨st, log⟩ _ => ?_
  rw [PMF.map]; simp only [ProbComp.eval_pure, Function.comp_def]

/-- **Fixed-parameter strict-PPT efficiency certificate for `xmssTCRFinder`**. -/
theorem isPPTOn_xmssTCRFinder (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : XMSSStatefulForger params State} (hA : A.IsPPT encState) :
    IsPPTOn
      (encProd (encFixedBytes params.wots.n)
        (encProd (encFixedBytes params.wots.n) (encXMSSLeafSKs params)))
      encXMSSCollision (xmssTCRFinder spec params hspec layer tree q hq A) := by
  have : Finite (XMSSFixedSig params) := finite_xmssFixedSig params
  let encB := encFixedBytes params.wots.n
  let encL := encXMSSLeafSKs params
  let encLog := encXMSSQueryLog params
  let encSig := encXMSSFixedSig params
  let encIn := encProd encB (encProd encB encL)
  let encS1 := encProd encIn encState
  let encS2 := encProd encS1 (encProd encState encLog)
  have hInitIn : ComputableInPolyTime
      (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) =>
        let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree p.1 p.2.2
        (xmssTreeRootFixed spec params hspec layer tree p.1 wotsPKs, p.1))
      encIn (encProd encB encB) := ComputableInPolyTime.of_finite _
  have hRunIn : ComputableInPolyTime
      (fun p : (FixedBytes params.wots.n × FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)) × State =>
        let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree p.1.1 p.1.2.2
        (((p.1.1, p.1.2.1), (p.1.2.2, wotsPKs)), (p.2, emptyXMSSLog params)))
      encS1 (encProd (encProd (encProd encB encB) (encProd encL encL))
        (encProd encState encLog)) := by
    have hCtx : ComputableInPolyTime
        (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n ×
            (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) =>
          let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree p.1 p.2.2
          ((p.1, p.2.1), (p.2.2, wotsPKs)))
        encIn (encProd (encProd encB encB) (encProd encL encL)) := ComputableInPolyTime.of_finite _
    exact (hCtx.comp (ComputableInPolyTime.fst encIn encState)).prod
      ((ComputableInPolyTime.snd encIn encState).prod
        (ComputableInPolyTime.const (encIn := encS1) (encOut := encLog) (emptyXMSSLog params)))
  have hFinIn := (ComputableInPolyTime.fst encState encLog).comp
    (ComputableInPolyTime.snd encS1 (encProd encState encLog))
  let fPost : ((FixedBytes params.wots.n × FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)) × State) ×
        (State × ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte))) →
      (List Byte × XMSSFixedSig params) → XMSSCollision := fun s out =>
    xmssExtractCollision spec params hspec layer tree s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.2.2 out.1 out.2
  have hPost : ComputableInPolyTime (fun p => fPost p.1 p.2)
      (encProd encS2 (encProd encByteString encSig)) encXMSSCollision := by
    let encDom := encProd encS2 (encProd encByteString encSig)
    have h2 := ComputableInPolyTime.fst encS2 (encProd encByteString encSig)
    have hOut := ComputableInPolyTime.snd encS2 (encProd encByteString encSig)
    have hIn := (ComputableInPolyTime.fst encIn encState).comp
      ((ComputableInPolyTime.fst encS1 (encProd encState encLog)).comp h2)
    have hLog := (ComputableInPolyTime.snd encState encLog).comp
      ((ComputableInPolyTime.snd encS1 (encProd encState encLog)).comp h2)
    have hUsed := (ComputableInPolyTime.fst (encFinFn (2 ^ params.h) encBool)
      (encFinFn (2 ^ params.h) encByteString)).comp hLog
    have hMsgs := (ComputableInPolyTime.snd (encFinFn (2 ^ params.h) encBool)
      (encFinFn (2 ^ params.h) encByteString)).comp hLog
    have hMStar := (ComputableInPolyTime.fst encByteString encSig).comp hOut
    have hSig := (ComputableInPolyTime.snd encByteString encSig).comp hOut
    have hIdx : ComputableInPolyTime (fun s : XMSSFixedSig params => s.idx)
        encSig (encFinEnum (Fin (2 ^ params.h))) := ComputableInPolyTime.of_finite _
    have hIdxP := hIdx.comp hSig
    have hMU := ComputableInPolyTime.finFn_apply' hMsgs hIdxP
    have hUsedU := ComputableInPolyTime.finFn_apply' hUsed hIdxP
    have hDig := computableInPolyTime_xmssDigest spec params hspec hHMsg
    have hPreStar : ComputableInPolyTime
        (fun t : (FixedBytes params.wots.n × FixedBytes params.wots.n ×
            (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)) ×
            XMSSFixedSig params =>
          let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree t.1.1 t.1.2.2
          let root := xmssTreeRootFixed spec params hspec layer tree t.1.1 wotsPKs
          (t.2.r, root, t.2.idx))
        (encProd encIn encSig) (encProd encB (encProd encB (encFinEnum (Fin (2 ^ params.h))))) :=
      ComputableInPolyTime.of_finite _
    have hPreU : ComputableInPolyTime
        (fun t : (FixedBytes params.wots.n × FixedBytes params.wots.n ×
            (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)) ×
            XMSSFixedSig params =>
          let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree t.1.1 t.1.2.2
          let root := xmssTreeRootFixed spec params hspec layer tree t.1.1 wotsPKs
          (xmssLeafRandomizer spec params hspec t.1.2.1 t.2.idx, root, t.2.idx))
        (encProd encIn encSig) (encProd encB (encProd encB (encFinEnum (Fin (2 ^ params.h))))) :=
      ComputableInPolyTime.of_finite _
    have hDStar := hDig.comp ((hPreStar.comp (hIn.prod hSig)).prod hMStar)
    have hDU := hDig.comp ((hPreU.comp (hIn.prod hSig)).prod hMU)
    have hCondFin : ComputableInPolyTime
        (fun t : Bool × FixedBytes params.wots.n × FixedBytes params.wots.n =>
          t.1 && decide (t.2.1 = t.2.2))
        (encProd encBool (encProd encB encB)) encBool := ComputableInPolyTime.of_finite _
    have hCond := hCondFin.comp (hUsedU.prod (hDStar.prod hDU))
    have hBr1 : ComputableInPolyTime
        (fun p : (((FixedBytes params.wots.n × FixedBytes params.wots.n ×
              (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)) × State) ×
            (State × ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)))) ×
            (List Byte × XMSSFixedSig params) =>
          let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree p.1.1.1.1 p.1.1.1.2.2
          let root := xmssTreeRootFixed spec params hspec layer tree p.1.1.1.1 wotsPKs
          let rU := xmssLeafRandomizer spec params hspec p.1.1.1.2.1 p.2.2.idx
          let idxBytes := (natToFixedBytesBE params.wots.n p.2.2.idx.val).toList
          (⟨true, ADRS.hashTree layer tree 0 0 0,
            p.2.2.r.toList ++ root.toList ++ idxBytes, p.2.1,
            rU.toList ++ root.toList ++ idxBytes, p.1.2.2.2 p.2.2.idx⟩ : XMSSCollision))
        encDom encXMSSCollision := by
      have hKeys : ComputableInPolyTime
          (fun t : (FixedBytes params.wots.n × FixedBytes params.wots.n ×
              (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)) ×
              XMSSFixedSig params =>
            let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree t.1.1 t.1.2.2
            let root := xmssTreeRootFixed spec params hspec layer tree t.1.1 wotsPKs
            let rU := xmssLeafRandomizer spec params hspec t.1.2.1 t.2.idx
            let idxBytes := (natToFixedBytesBE params.wots.n t.2.idx.val).toList
            (t.2.r.toList ++ root.toList ++ idxBytes, rU.toList ++ root.toList ++ idxBytes))
          (encProd encIn encSig) (encProd encByteString encByteString) :=
        ComputableInPolyTime.of_finite _
      have hMk : ComputableInPolyTime
          (fun t : (List Byte × List Byte) × (List Byte × List Byte) =>
            (⟨true, ADRS.hashTree layer tree 0 0 0, t.1.1, t.2.1, t.1.2, t.2.2⟩ : XMSSCollision))
          (encProd (encProd encByteString encByteString) (encProd encByteString encByteString))
          encXMSSCollision := by realize_ppt
      exact hMk.comp ((hKeys.comp (hIn.prod hSig)).prod (hMStar.prod hMU))
    have hBr2 : ComputableInPolyTime
        (fun t : ((FixedBytes params.wots.n × FixedBytes params.wots.n ×
            (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)) ×
            XMSSFixedSig params) × FixedBytes params.wots.n =>
          let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree t.1.1.1 t.1.1.2.2
          let otsADRS := ADRS.ots layer tree
            ⟨t.1.2.idx.val, lt_trans t.1.2.idx.isLt params.h_lt⟩ 0 0 0
          let candPK := wotsPKFromSig spec.toWOTSHashSpec params.wots
            (toByteListVec t.1.2.wotsSig) t.2.toList (FixedBytes.length_toList t.2)
            t.1.1.1.toList otsADRS
          extractXMSSNodeCollision spec params t.1.1.1.toList layer tree
            (fun u => toByteListVec (wotsPKs u)) t.1.2.idx candPK (toByteListVec t.1.2.authPath))
        (encProd (encProd encIn encSig) encB) encXMSSCollision := ComputableInPolyTime.of_finite _
    exact (ComputableInPolyTime.ite hCond hBr1 (hBr2.comp ((hIn.prod hSig).prod hDStar))).of_enc_eq
      fun p => congrArg encXMSSCollision (by
        simp only [Function.comp_def, fPost, xmssExtractCollision])
  have hrun := (hA.init.preprocess hInitIn).keep_input.bind
    (((isPPTOn_runXMSSRounds spec params hspec layer tree hHMsg hA 0 q (by omega)).preprocess
        hRunIn).keep_input.bind
      ((hA.finish.preprocess hFinIn).map_with (f := fPost) hPost))
  refine hrun.congr fun ⟨seed, skPRF, leafSKs⟩ => ?_
  simp only [xmssTCRFinder, fPost, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
    Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun st₀ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨st, log⟩ _ => ?_
  rw [PMF.map]; simp only [ProbComp.eval_pure, Function.comp_def]

/-- **Fixed-parameter strict-PPT efficiency certificate for `xmssWOTSForgerAt`**. -/
theorem isPPT_xmssWOTSForgerAt (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) (u : Fin (2 ^ params.h))
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : XMSSStatefulForger params State} (hA : A.IsPPT encState) :
    (xmssWOTSForgerAt spec params hspec layer tree q hq u A).IsPPT
      (encXMSSToWOTSForgerState params encState) := by
  have : Finite (XMSSFixedSig params) := finite_xmssFixedSig params
  let B := FixedBytes params.wots.n
  let PK := Fin params.wots.len → B
  let L := Fin (2 ^ params.h) → PK
  let Log := (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)
  let Sig := XMSSFixedSig params
  let St := XMSSToWOTSForgerState params State
  let encB := encFixedBytes params.wots.n
  let encPK := encFixedBytesVec params.wots.len params.wots.n
  let encL := encXMSSLeafSKs params
  let encLog := encXMSSQueryLog params
  let encSig := encXMSSFixedSig params
  let encSt := encXMSSToWOTSForgerState params encState
  let mkPKs (seed : B) (other : L) (pkU : PK) : L :=
    Function.update (xmssHonestWotsPKsFixed spec params hspec layer tree seed other) u pkU
  have hDig := computableInPolyTime_xmssDigest spec params hspec hHMsg
  have hWSig : ComputableInPolyTime (fun s : Sig => s.wotsSig) encSig encPK :=
    ComputableInPolyTime.of_finite _
  refine ⟨?_, ?_⟩
  · -- Stage 1: chooseMsg
    let S1 := ((PK × B) × L) × B
    let encIn := encProd encPK encB
    let encS1 := encProd (encProd encIn encL) encB
    let encS2 := encProd encS1 encState
    let encS3 := encProd encS2 (encProd encState encLog)
    have hInitIn : ComputableInPolyTime
        (fun p : S1 =>
          (xmssTreeRootFixed spec params hspec layer tree p.1.1.2 (mkPKs p.1.1.2 p.1.2 p.1.1.1),
            p.1.1.2))
        encS1 (encProd encB encB) := ComputableInPolyTime.of_finite _
    have hCtx : ComputableInPolyTime
        (fun p : S1 => ((p.1.1.2, p.2), (p.1.2, mkPKs p.1.1.2 p.1.2 p.1.1.1)))
        encS1 (encProd (encProd encB encB) (encProd encL encL)) := ComputableInPolyTime.of_finite _
    have hRunIn := (hCtx.comp (ComputableInPolyTime.fst encS1 encState)).prod
      ((ComputableInPolyTime.snd encS1 encState).prod
        (ComputableInPolyTime.const (encIn := encS2) (encOut := encLog) (emptyXMSSLog params)))
    have hStEnd := (ComputableInPolyTime.fst encState encLog).comp
      (ComputableInPolyTime.snd encS2 (encProd encState encLog))
    have hPair : ComputableInPolyTime (fun p : S1 => (p.1.2, p.2)) encS1 (encProd encL encB) :=
      ComputableInPolyTime.of_finite _
    by_cases hu : u.val < q
    · let fPost : ((S1 × State) × (State × Log)) → (List Byte × State) → B × St := fun s out =>
        let root := xmssTreeRootFixed spec params hspec layer tree s.1.1.1.1.2
          (mkPKs s.1.1.1.1.2 s.1.1.1.2 s.1.1.1.1.1)
        (xmssMessageDigestFixed spec params hspec
          (xmssLeafRandomizer spec params hspec s.1.1.2 u) root u out.1,
          ⟨s.1.1.1.2, s.1.1.2, out.2, zeroFixedBytes _, fun _ => zeroFixedBytes _⟩)
      have hPost : ComputableInPolyTime (fun p => fPost p.1 p.2)
          (encProd encS3 (encProd encByteString encState)) (encProd encB encSt) := by
        have hS1 : ComputableInPolyTime
            (fun p : ((S1 × State) × (State × Log)) × (List Byte × State) => p.1.1.1)
            (encProd encS3 (encProd encByteString encState)) encS1 := by realize_ppt
        have hPreU : ComputableInPolyTime
            (fun p : S1 => (xmssLeafRandomizer spec params hspec p.2 u,
              xmssTreeRootFixed spec params hspec layer tree p.1.1.2 (mkPKs p.1.1.2 p.1.2 p.1.1.1),
              u))
            encS1 (encProd encB (encProd encB (encFinEnum (Fin (2 ^ params.h))))) :=
          ComputableInPolyTime.of_finite _
        have hMk : ComputableInPolyTime
            (fun t : (L × B) × State =>
              (⟨t.1.1, t.1.2, t.2, zeroFixedBytes _, fun _ => zeroFixedBytes _⟩ : St))
            (encProd (encProd encL encB) encState) encSt := by realize_ppt
        have hOut := ComputableInPolyTime.snd encS3 (encProd encByteString encState)
        exact ((hDig.comp ((hPreU.comp hS1).prod
            ((ComputableInPolyTime.fst encByteString encState).comp hOut))).prod
          (hMk.comp ((hPair.comp hS1).prod
            ((ComputableInPolyTime.snd encByteString encState).comp hOut)))).of_enc_eq fun _ => rfl
      have hrun := (isPPTOn_sampleXMSSLeafSKs encIn params).keep_input.bind
        ((isPPTOn_sampleFixedBytes (encProd encIn encL) params.wots.n).keep_input.bind
          ((hA.init.preprocess hInitIn).keep_input.bind
            (((isPPTOn_runXMSSRounds spec params hspec layer tree hHMsg hA 0 u.val
                (by omega)).preprocess hRunIn).keep_input.bind
              ((hA.queryMsg.preprocess hStEnd).map_with (f := fPost) hPost))))
      refine hrun.congr fun ⟨pkU, seed⟩ => ?_
      simp only [xmssWOTSForgerAt, hu, ↓reduceDIte, fPost, mkPKs, ProbComp.eval_bind,
        ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, ProbComp.eval_pure,
        Function.comp_def]
    · let fPost : ((S1 × State) × (State × Log)) → (List Byte × Sig) → B × St := fun s out =>
        let root := xmssTreeRootFixed spec params hspec layer tree s.1.1.1.1.2
          (mkPKs s.1.1.1.1.2 s.1.1.1.2 s.1.1.1.1.1)
        let dS := xmssMessageDigestFixed spec params hspec out.2.r root out.2.idx out.1
        (flipFirstByte dS, ⟨s.1.1.1.2, s.1.1.2, s.2.1, dS, out.2.wotsSig⟩)
      have hPost : ComputableInPolyTime (fun p => fPost p.1 p.2)
          (encProd encS3 (encProd encByteString encSig)) (encProd encB encSt) := by
        have hS1 : ComputableInPolyTime
            (fun p : ((S1 × State) × (State × Log)) × (List Byte × Sig) => p.1.1.1)
            (encProd encS3 (encProd encByteString encSig)) encS1 := by realize_ppt
        have hSt2 : ComputableInPolyTime
            (fun p : ((S1 × State) × (State × Log)) × (List Byte × Sig) => p.1.2.1)
            (encProd encS3 (encProd encByteString encSig)) encState := by realize_ppt
        have hMStar : ComputableInPolyTime
            (fun p : ((S1 × State) × (State × Log)) × (List Byte × Sig) => p.2.1)
            (encProd encS3 (encProd encByteString encSig)) encByteString := by realize_ppt
        have hSig : ComputableInPolyTime
            (fun p : ((S1 × State) × (State × Log)) × (List Byte × Sig) => p.2.2)
            (encProd encS3 (encProd encByteString encSig)) encSig := by realize_ppt
        have hPreS : ComputableInPolyTime
            (fun t : S1 × Sig => (t.2.r,
              xmssTreeRootFixed spec params hspec layer tree t.1.1.1.2
                (mkPKs t.1.1.1.2 t.1.1.2 t.1.1.1.1), t.2.idx))
            (encProd encS1 encSig)
            (encProd encB (encProd encB (encFinEnum (Fin (2 ^ params.h))))) :=
          ComputableInPolyTime.of_finite _
        have hDS := hDig.comp ((hPreS.comp (hS1.prod hSig)).prod hMStar)
        have hFlip : ComputableInPolyTime (fun x : B => flipFirstByte x) encB encB :=
          ComputableInPolyTime.of_finite _
        have hMk : ComputableInPolyTime
            (fun t : (L × B) × State × B × PK => (⟨t.1.1, t.1.2, t.2.1, t.2.2.1, t.2.2.2⟩ : St))
            (encProd (encProd encL encB) (encProd encState (encProd encB encPK))) encSt := by
          realize_ppt
        exact ((hFlip.comp hDS).prod
          (hMk.comp ((hPair.comp hS1).prod (hSt2.prod (hDS.prod (hWSig.comp hSig)))))).of_enc_eq
          fun _ => rfl
      have hrun := (isPPTOn_sampleXMSSLeafSKs encIn params).keep_input.bind
        ((isPPTOn_sampleFixedBytes (encProd encIn encL) params.wots.n).keep_input.bind
          ((hA.init.preprocess hInitIn).keep_input.bind
            (((isPPTOn_runXMSSRounds spec params hspec layer tree hHMsg hA 0 q
                (by omega)).preprocess hRunIn).keep_input.bind
              ((hA.finish.preprocess hStEnd).map_with (f := fPost) hPost))))
      refine hrun.congr fun ⟨pkU, seed⟩ => ?_
      simp only [xmssWOTSForgerAt, hu, ↓reduceDIte, fPost, mkPKs, ProbComp.eval_bind,
        ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, ProbComp.eval_pure,
        Function.comp_def]
      rfl
  · -- Stage 2: forge
    let InT := PK × B × St × PK
    let FT := PK × B × L × B × PK
    let encIn := encProd encPK (encProd encB (encProd encSt encPK))
    let encF := encProd encPK (encProd encB (encProd encL (encProd encB encPK)))
    by_cases hu : u.val < q
    · have hFinIn : ComputableInPolyTime
          (fun p : InT => (p.1, p.2.1, p.2.2.1.otherSKs, p.2.2.1.skPRF, p.2.2.2)) encIn encF := by
        realize_ppt
      have hAdv : ComputableInPolyTime (fun p : InT => p.2.2.1.advState) encIn encState := by
        realize_ppt
      have hMkSigU : ComputableInPolyTime
          (fun t : FT => (⟨u, xmssLeafRandomizer spec params hspec t.2.2.2.1 u, t.2.2.2.2,
            xmssAuthPathFixed spec params hspec layer tree t.2.1
              (mkPKs t.2.1 t.2.2.1 t.1) u⟩ : Sig))
          encF encSig := ComputableInPolyTime.of_finite _
      have hRecvIn := hAdv.prod (hMkSigU.comp hFinIn)
      let encS1 := encProd encIn encState
      let encS2 := encProd encS1 (encProd encState encLog)
      have hCtx : ComputableInPolyTime
          (fun t : FT => ((t.2.1, t.2.2.2.1), (t.2.2.1, mkPKs t.2.1 t.2.2.1 t.1)))
          encF (encProd (encProd encB encB) (encProd encL encL)) := ComputableInPolyTime.of_finite _
      have hRunIn := (hCtx.comp (hFinIn.comp (ComputableInPolyTime.fst encIn encState))).prod
        ((ComputableInPolyTime.snd encIn encState).prod
          (ComputableInPolyTime.const (encIn := encS1) (encOut := encLog) (emptyXMSSLog params)))
      have hStEnd := (ComputableInPolyTime.fst encState encLog).comp
        (ComputableInPolyTime.snd encS1 (encProd encState encLog))
      let fPost : ((InT × State) × (State × Log)) → (List Byte × Sig) → B × PK := fun s out =>
        let root := xmssTreeRootFixed spec params hspec layer tree s.1.1.2.1
          (mkPKs s.1.1.2.1 s.1.1.2.2.1.otherSKs s.1.1.1)
        (xmssMessageDigestFixed spec params hspec out.2.r root out.2.idx out.1, out.2.wotsSig)
      have hPost : ComputableInPolyTime (fun p => fPost p.1 p.2)
          (encProd encS2 (encProd encByteString encSig)) (encProd encB encPK) := by
        have hF := hFinIn.comp ((ComputableInPolyTime.fst encIn encState).comp
          ((ComputableInPolyTime.fst encS1 (encProd encState encLog)).comp
            (ComputableInPolyTime.fst encS2 (encProd encByteString encSig))))
        have hOut := ComputableInPolyTime.snd encS2 (encProd encByteString encSig)
        have hMStar := (ComputableInPolyTime.fst encByteString encSig).comp hOut
        have hSig := (ComputableInPolyTime.snd encByteString encSig).comp hOut
        have hPreS : ComputableInPolyTime
            (fun t : FT × Sig => (t.2.r,
              xmssTreeRootFixed spec params hspec layer tree t.1.2.1
                (mkPKs t.1.2.1 t.1.2.2.1 t.1.1), t.2.idx))
            (encProd encF encSig)
            (encProd encB (encProd encB (encFinEnum (Fin (2 ^ params.h))))) :=
          ComputableInPolyTime.of_finite _
        exact ((hDig.comp ((hPreS.comp (hF.prod hSig)).prod hMStar)).prod
          (hWSig.comp hSig)).of_enc_eq fun _ => rfl
      have hrun := (hA.receiveSig.preprocess hRecvIn).keep_input.bind
        (((isPPTOn_runXMSSRounds spec params hspec layer tree hHMsg hA (u.val + 1)
            (q - 1 - u.val) (by omega)).preprocess hRunIn).keep_input.bind
          ((hA.finish.preprocess hStEnd).map_with (f := fPost) hPost))
      refine hrun.congr fun ⟨pkU, seed, st, σU⟩ => ?_
      simp only [xmssWOTSForgerAt, hu, ↓reduceDIte, fPost, mkPKs, ProbComp.eval_bind,
        ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, ProbComp.eval_pure,
        Function.comp_def]
      rfl
    · have hDet : ComputableInPolyTime
          (fun p : InT => (p.2.2.1.precomputedDigest, p.2.2.1.precomputedSig))
          encIn (encProd encB encPK) := by realize_ppt
      refine hDet.isPPTOn.congr fun ⟨pkU, seed, st, σU⟩ => ?_
      simp only [xmssWOTSForgerAt, hu, ↓reduceDIte]

end Cslib.Crypto.Protocols.HashSig
